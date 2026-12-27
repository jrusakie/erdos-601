#!/usr/bin/env python3
"""Certification steps for one tier of the distribution. Python 3.11+, POSIX.

    python3 -I -B checks/certify.py --tier core --out DIR STEP...

Steps, in the order used by verify.sh:

    sources       manifest of the distribution, pins, module list, lexical screen
    statement     textual comparison with the official Formal Conjectures file
    build         `lake build` from source; refuses an existing build directory
    buildlog      the checks of `build` applied to a log given with --log
    declarations  axioms of every project declaration (needs a build)
    bridge        Lean elaborates the official text against the project (needs a build)
    tamper        altered logs and altered copies of the distribution must be refused (no Lean)
    controls      altered statements, proofs, dependencies and exports must be refused (needs a build)
    kernels       further checkers on the export, if the tier names any (needs --proof)
    plan          with --write: the module and theorem lists, from the sources
    summary       table of the results found in --out
    collect       copy of the evidence to evidence/<tier>, with local paths replaced

Everything specific to a tier (project directory, library, root module, headline
theorems, names in the statement, mutations) is data in tiers/<tier>.json and
tiers/<tier>.plan.json. The two-kernel export check, the module replays and the
fresh replay are in audit.py, which reads the same plan. `plan --write`
regenerates the plan from the tier file and the sources. Every external command is
recorded with its times and memory in commands.jsonl in the output directory.
"""
from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import audit  # noqa: E402
from audit import Rejected, code_only, digest, module_arg, need, payload, read, scan, sha  # noqa: E402

PINS = read(HERE / "pins.json")
SUMS = ROOT / "SHA256SUMS"
# Not part of the distributed inventory.
OUTSIDE = {".git", ".lake", "__pycache__"}
KNOWN_WARNINGS = {
    "unused-section-variable": r"automatically included section variable\(s\) unused in theorem",
    "unused-simp-argument": r"This simp argument is unused",
    "module-system": r"imports `[^`]+` from package `[^`]+`, which is designed for use with the module system",
    "deprecated": r"has been deprecated",
    "unused-variable": r"Variable name `[^`]+` is not explicitly referenced",
    "unused-tactic": r"Unused tactic linter|this tactic is never executed",
    "style": r"(?:^|: )Try this: |linter\.",
}


class Tier:
    def __init__(self, name: str, project: Path | None = None):
        need(re.fullmatch(r"[a-z]+", name), "invalid tier name")
        self.name = name
        self.data = read(ROOT / f"tiers/{name}.json")
        self.project = (project or ROOT / self.data["project"]).resolve()
        # One Lake library or a list of them. The root module must import every module of the tier.
        libraries = self.data["library"]
        self.libraries = [libraries] if isinstance(libraries, str) else libraries
        self.root = self.data["root"]
        self.plan_file = ROOT / f"tiers/{name}.plan.json"

    @property
    def plan(self):
        return audit.validate_plan(read(self.plan_file))

    def objects(self) -> Path:
        return self.project / ".lake/build/lib/lean"


def toolchain(args) -> Path:
    tool = args.bin_dir or Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
    if not args.bin_dir and not tool.is_dir() and shutil.which("lean"):
        prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT / "lean", check=True,
                                capture_output=True, text=True).stdout.strip()
        tool = Path(prefix) / "bin"
    need((tool / "lean").is_file(), "Lean toolchain not found; use --bin-dir")
    return tool.resolve()


def environment(args, tier: Tier, extra=()) -> dict:
    env = {k: os.environ[k] for k in ("HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
    libraries = sorted((tier.project / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env.update(PATH=str(toolchain(args)) + os.pathsep + os.defpath, LEAN_NUM_THREADS="1", NO_COLOR="1",
               LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, [*extra, tier.objects(), *libraries])))
    return env


LEDGER: list[Path] = []


def measured(cmd, cwd, env, log: Path, expected=0):
    """Run one command, write its complete output to log and return resources."""
    begun, start = audit.stamp(), time.monotonic()
    with log.open("wb") as f:
        proc = subprocess.Popen([str(c) for c in cmd], cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=f, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    text = log.read_text(encoding="utf-8", errors="replace")
    row = dict(command=" ".join(Path(c).name if os.sep in str(c) else str(c) for c in map(str, cmd)),
               exit=proc.returncode, seconds=round(time.monotonic() - start, 2),
               cpu_seconds=round(usage.ru_utime + usage.ru_stime, 2),
               largest_process_rss_bytes=int(usage.ru_maxrss) * (1 if sys.platform == "darwin" else 1024),
               log=log.name, log_sha256=sha(log))
    for ledger in LEDGER:
        with ledger.open("a", encoding="utf-8") as f:
            f.write(json.dumps(dict(row, log=log.relative_to(ledger.parent).as_posix(), started=begun,
                                    finished=audit.stamp()), sort_keys=True, ensure_ascii=False) + "\n")
    if expected is not None and proc.returncode != expected:
        print(text[-3000:], file=sys.stderr)
        raise Rejected(f"{log.stem}: exit {proc.returncode}, expected {expected}")
    return text, row


def squeeze(text: str) -> str:
    return " ".join(text.split())


# --- sources ---------------------------------------------------------------

def distributed() -> list[str]:
    rows = []
    for base, folders, names in os.walk(ROOT):
        folders[:] = sorted(d for d in folders if d not in OUTSIDE)
        for d in folders:
            need(not (Path(base) / d).is_symlink(), "symlink in the distribution: " + d)
        for n in names:
            p = Path(base) / n
            rel = p.relative_to(ROOT).as_posix()
            if rel == "SHA256SUMS" or n == ".DS_Store":
                continue
            need(p.is_file() and not p.is_symlink(), "not a regular file: " + rel)
            rows.append(rel)
    return sorted(rows)


CODE = {".lean", ".py", ".sh", ".json", ".toml", ".yml", ".in"}


def screen_distribution(files: list[str]):
    """No local path in any file, binary or not, and no e-mail address in code. The documents may
    give the author's address."""
    path = re.compile(r"/(?:Users|home)/[A-Za-z0-9_.-]+/")
    address = re.compile(r"[A-Za-z0-9_.+-]+@[A-Za-z0-9-]+\.(?:com|org|net|es)\b")
    for rel in files:
        # The licence files of others are reproduced unchanged, with the addresses they contain.
        if Path(rel).name in ("LICENSE", "AUTHORS"):
            continue
        text = (ROOT / rel).read_bytes().decode("utf-8", errors="replace")
        need(not path.search(text), f"local path in {rel}")
        need(Path(rel).suffix not in CODE or not address.search(text), f"e-mail address in {rel}")


def sums_text() -> str:
    return "".join(f"{sha(ROOT / rel)}  {rel}\n" for rel in distributed())


def check_sums():
    listed = {}
    for line in SUMS.read_text(encoding="utf-8").splitlines():
        value, rel = line.split("  ", 1)
        need(rel not in listed, "duplicate entry in SHA256SUMS")
        listed[rel] = value
    actual = distributed()
    need(sorted(listed) == actual,
         f"SHA256SUMS: missing {sorted(set(listed) - set(actual))[:3]} extra {sorted(set(actual) - set(listed))[:3]}")
    for rel in actual:
        need(sha(ROOT / rel) == listed[rel], "SHA-256 mismatch: " + rel)
    screen_distribution(actual)
    return len(actual)


def check_pins(project: Path):
    need((project / "lean-toolchain").read_text().strip() == PINS["toolchain"], "different Lean toolchain")
    manifest = read(project / "lake-manifest.json")
    found = {p["name"]: p["rev"] for p in manifest["packages"]}
    need(found == PINS["packages"], "dependency revision differs from the pin: "
         + ", ".join(sorted(n for n in set(found) | set(PINS["packages"])
                            if found.get(n) != PINS["packages"].get(n))))
    need(all(p["type"] == "git" for p in manifest["packages"]), "a dependency is not pinned by commit")
    lakefile = (project / "lakefile.toml").read_text(encoding="utf-8")
    need(re.findall(r'(?m)^rev = "([^"]+)"$', lakefile) == [PINS["packages"]["mathlib"]],
         "dependency revision differs from the pin: lakefile.toml")
    return found


def check_checkouts(project: Path):
    """The dependency trees in use must be at the pinned commits, without local changes to .lean files."""
    for name, rev in PINS["packages"].items():
        tree = project / ".lake/packages" / name
        env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
        git = ["git", "-c", "safe.directory=*", "-C", str(tree)]
        head = subprocess.run([*git, "rev-parse", "HEAD"], capture_output=True, text=True, env=env)
        need(head.returncode == 0 and head.stdout.strip() == rev, "dependency checkout differs from the pin: " + name)
        dirty = subprocess.run([*git, "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True, env=env)
        need(dirty.returncode == 0 and not dirty.stdout.strip(), "modified dependency checkout: " + name)


def lean_sources(project: Path) -> dict[str, Path]:
    found = {}
    for base, folders, names in os.walk(project):
        folders[:] = sorted(d for d in folders if d not in {".lake", ".git"})
        for n in sorted(names):
            if n.endswith(".lean"):
                p = Path(base) / n
                need(p.is_file() and not p.is_symlink(), "invalid Lean source " + n)
                found[".".join(p.relative_to(project).with_suffix("").parts)] = p
    return dict(sorted(found.items()))


def step_sources(args, tier, out):
    files = check_sums()
    pins = check_pins(tier.project)
    plan, found = tier.plan, lean_sources(tier.project)
    need(tier.plan_file.read_text(encoding="utf-8") == make_plan(tier), "the plan does not match the sources")
    audit.exact(list(found), plan["modules"], "Lean sources")
    for module, path in found.items():
        scan(path.read_text(encoding="utf-8"), module, plan.get("tokens", {}).get(module, ()))
    body = "".join(f"{sha(p)}  {m}\n" for m, p in found.items())
    lines = sum(p.read_bytes().count(b"\n") for p in found.values())
    print(f"SOURCES OK files={files} modules={len(found)} lines={lines} "
          f"inventory={digest(body.encode())}")
    return dict(distributed_files=files, modules=len(found), lines=lines,
                inventory_sha256=digest(body.encode()), packages=pins)


# --- statement -------------------------------------------------------------

def official_text() -> str:
    raw = (ROOT / PINS["official"]["file"]).read_bytes()
    need(digest(raw) == PINS["official"]["sha256"], "official statement: SHA-256 mismatch")
    return raw.decode()


def block(text: str, start: str) -> str:
    """The declaration beginning with `start`, up to its `:= by` or the next blank line."""
    need(text.count(start) == 1, "not found exactly once: " + start)
    body = text[text.index(start):].split("\n\n")[0]
    return squeeze(re.split(r":=\s+by\b|:=\s+[a-z_.]+$", body)[0] if start.startswith("theorem") else body)


def step_statement(args, tier, out):
    text = official_text()
    rows = []
    for item in tier.data["statement"]["textual"]:
        path = tier.project / item["file"]
        need(path.resolve().is_relative_to(tier.project), "statement file outside the project")
        wanted = block(text, item["official"])
        have = squeeze(code_only(path.read_text(encoding="utf-8")))
        need(have.count(wanted) == 1, f"{item['file']}: text differs from the official `{item['official']}`")
        rows.append(dict(file=item["file"], declaration=item["official"], normalized_sha256=digest(wanted.encode())))
        print("STATEMENT OK", item["file"], item["official"])
    return rows


def step_bridge(args, tier, out):
    """Elaborate the official predicate and statements, closing them with project constants.

    An official statement without explicit universes is polymorphic. If the tier lists it
    under "universe_zero" it is taken at level 0, which the generated file shows."""
    text, names = official_text(), tier.data["statement"]["lean"]
    zero = set(names.get("universe_zero", []))

    def at_level(key, stated):
        return re.sub(r"HasPathOrIndepSetOfType(?!\.\{)", "HasPathOrIndepSetOfType.{0}", stated) if key in zero else stated

    ch = "(ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1)"
    start = "def HasPathOrIndepSetOfType"
    lines = [f"import {module_arg(tier.root)}", "", "open Cardinal Ordinal SimpleGraph", "namespace Official", "",
             "universe u", "", text[text.index(start):].split("\n\n")[0], ""]
    for n in names["predicates"]:
        lines += [f"example (α : Ordinal.{{0}}) : HasPathOrIndepSetOfType α ↔ {n} α := Iff.rfl", ""]
    blank = "def erdos_601.answer : Ordinal.{0} → Prop := by sorry"
    need(text.count(blank) == 1, "official answer slot")
    need(("answer" in names) == ("erdos_601" in names["theorems"]), "answer and erdos_601 go together")
    if "answer" in names:
        lines += [blank.replace("by sorry", names["answer"]), ""]
    made = []
    for key, term in sorted(names["theorems"].items()):
        head = f"theorem {key} :"
        need(text.count(head) == 1, "official statement " + key)
        stated = text[text.index(head) + len(head):].split("\n\n")[0]
        stated = re.split(r":=\s+by\b|:=\s+at_omega_aux", stated)[0].strip()
        made.append(key)
        lines += [f"theorem {key} :\n    {at_level(key, stated)} :=\n  {term}", ""]
    for key, term in sorted(names.get("refuted_under_ch", {}).items()):
        head = f"theorem {key} :"
        need(text.count(head) == 1, "official statement " + key)
        stated = re.split(r":=\s+by\b", text[text.index(head) + len(head):].split("\n\n")[0])[0].strip()
        made.append(key + ".refuted_under_ch")
        lines += [f"theorem {key}.refuted_under_ch {ch} :\n    ¬ ({at_level(key, stated)}) :=\n  {term} ch", ""]
    lines += ["end Official", ""] + [f"#print axioms Official.{m}" for m in made]
    source = out / "Bridge.lean"
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    log, row = measured([toolchain(args) / "lean", "-j1", "-DwarningAsError=true", source], out,
                        environment(args, tier), out / "bridge.log")
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", squeeze(log))
    audit.exact([n for n, _ in reports], ["Official." + m for m in made], "bridge theorems")
    for n, axioms in reports:
        need(set(axioms.split(", ")) <= audit.ALLOWED, "axiom not permitted in " + n)
    need(re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]", "", squeeze(log)).strip() == "", "unexpected bridge output")
    print("BRIDGE OK", len(names["predicates"]), "predicates,", len(made), "official statements")
    return dict(row, predicates=names["predicates"], statements=made, source_sha256=sha(source))


# --- build -----------------------------------------------------------------

def step_build(args, tier, out):
    need(not (tier.project / ".lake/build").exists(), "project objects already exist; the build must start clean")
    check_pins(tier.project)
    check_checkouts(tier.project)
    env = environment(args, tier)
    env.pop("LEAN_PATH")
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    text, row = measured(["lake", "build", "--no-ansi", *tier.libraries], tier.project, env, out / "build.log")
    return dict(row, jobs=args.jobs, **check_build(tier, text, row["seconds"]))


def step_buildlog(args, tier, out):
    """Apply the checks of the build step to the log of a build that has already ended.
    It runs nothing, so its result says that the log was given, not observed."""
    need(args.log and args.log.is_file(), "--log is required")
    text = args.log.read_text(encoding="utf-8")
    if args.log.resolve() != (out / "build.log"):
        shutil.copyfile(args.log, out / "build.log")
    return dict(check_build(tier, text, None), from_recorded_log=True, log_sha256=sha(args.log))


def check_build(tier, text, seconds):
    need(re.search(r"(?m)^Build completed successfully \((\d+) jobs\)\.$", text), "incomplete build log")
    modules = set(tier.plan["modules"])
    built = {}
    for m, status in re.findall(r"(?m)^. \[\d+/\d+\] (?:Built|Replayed) ([^\s(]+)(.*)$", text):
        m = m.replace("«", "").replace("»", "")
        if m in modules:
            need(m not in built, "module built twice: " + m)
            built[m] = status
    replayed = len(re.findall(r"(?m)^. \[\d+/\d+\] Replayed ", text))
    audit.exact(list(built), tier.plan["modules"], "modules built from source")
    need(replayed == 0, "a project module was not built from source")
    need("sorry" not in text, "incomplete proof reported by the build")
    need(not re.search(r"(?m)^error", text), "error in the build log")
    counts, unknown = {}, []
    for warning in re.findall(r"(?m)^warning: (.*)$", text):
        kind = next((k for k, rx in KNOWN_WARNINGS.items() if re.search(rx, warning)), None)
        counts[kind] = counts.get(kind, 0) + 1
        if kind is None:
            unknown.append(warning[:200])
    need(not unknown, f"unexpected warning: {unknown[:3]}")
    allowed = set(tier.data["allowed_warnings"])
    need(set(counts) <= allowed, f"warning class not allowed in this tier: {sorted(set(counts) - allowed)}")
    print(f"BUILD OK modules={len(built)} replayed=0 seconds={seconds} "
          f"warnings={sum(counts.values())} {json.dumps(counts, sort_keys=True)}")
    return dict(modules_built=len(built), modules_replayed=replayed, warnings=counts,
                total_lake_jobs=int(re.search(r"successfully \((\d+) jobs", text)[1]))


# --- declarations ----------------------------------------------------------

def list_declarations(args, tier, out, modules, extra=(), tag="declarations", expected=0):
    names, table = out / (tag + ".modules.txt"), out / (tag + ".tsv")
    names.write_text("".join(m + "\n" for m in modules), encoding="utf-8")
    source = out / (tag.capitalize() + ".lean")
    source.write_text((HERE / "Declarations.lean.in").read_text(encoding="utf-8")
                      .replace("@ROOT@", module_arg(tier.root)), encoding="utf-8")
    env = environment(args, tier, extra)
    env.update(AUDIT601_MODULES=str(names), AUDIT601_DECLARATIONS=str(table))
    return measured([toolchain(args) / "lean", "-j1", "-DwarningAsError=true", source], out, env,
                    out / (tag + ".log"), expected), table


def table_rows(text: str) -> list[str]:
    rows = text.splitlines()
    need(text.endswith("\n") and rows[-1] == f"END\t{len(rows) - 1}", "empty or incomplete declaration table")
    return sorted(rows[:-1])


def check_declarations(tier, log, table) -> list[list[str]]:
    need(log == "", "unexpected output of the declaration audit")
    split = [r.split("\t") for r in table_rows(table)]
    present = {n for _, n, kind, _ in split if kind == "theorem"}
    missing = sorted(set(tier.plan["targets"]) - present)
    need(not missing, f"missing headline theorem {missing[:3]}")
    need({m for m, *_ in split} <= set(tier.plan["modules"]), "declaration of an unknown module")
    for _, name, _, axioms in split:
        need(set(axioms.split(", ")) - {""} <= set(audit.ALLOWED), "axiom not permitted, used by " + name)
    return split


def step_declarations(args, tier, out):
    plan = tier.plan
    (text, row), table = list_declarations(args, tier, out, plan["modules"])
    split = check_declarations(tier, text, table.read_text(encoding="utf-8"))
    table.write_text("".join("\t".join(r) + "\n" for r in split), encoding="utf-8")
    kinds, sets = {}, {}
    for _, _, kind, axioms in split:
        kinds[kind] = kinds.get(kind, 0) + 1
        sets[axioms or "none"] = sets.get(axioms or "none", 0) + 1
    # Lean generates some lemmas, such as f.congr_simp, once in every module that needs them.
    names = len({n for _, n, _, _ in split})
    print(f"DECLARATIONS OK {len(split)} ({names} distinct names) in {len(plan['modules'])} modules, "
          f"{kinds['theorem']} theorems, {len(plan['targets'])} headline, axioms within {sorted(audit.ALLOWED)}")
    return dict(row, declarations=len(split), distinct_names=names, kinds=dict(sorted(kinds.items())),
                axiom_sets=dict(sorted(sets.items())), table_sha256=sha(table))


# --- negative controls -----------------------------------------------------

def edited(text: str, old: str, new: str, name: str) -> str:
    need(text.count(old) == 1, f"control {name}: text to alter must occur once")
    return text.replace(old, new)


class Controls:
    """Altered inputs that must be refused for the stated reason."""

    def __init__(self, out):
        self.out, self.results, self.failures = out, [], []

    @contextlib.contextmanager
    def control(self, name):
        """Report a control that did not behave as required and go on with the others. The step fails at the end."""
        try:
            yield
        except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
            self.failures.append(name)
            print("CONTROL FAILED", name, "|", type(error).__name__, error)

    def record(self, name, reason, detail):
        detail = detail.replace(str(self.out), "<OUT>").replace(str(ROOT), "<ROOT>")
        self.results.append(dict(control=name, rejected_because=reason, detail=detail))
        print("REJECTED AS EXPECTED", name, "|", reason)

    def refuse(self, name, reason, action):
        with self.control(name):
            try:
                action()
            except Rejected as error:
                need(re.search(reason, str(error)), f"rejected for another reason: {error}")
                self.record(name, reason, str(error)[:300])
            else:
                raise Rejected("not detected")

    def finish(self, title, note=""):
        need(not self.failures, f"{len(self.failures)} negative controls failed: {self.failures}")
        print(title, "OK", len(self.results), "rejections" + note)


def step_tamper(args, tier, out):
    """Controls that need no Lean: altered logs and altered copies of the distribution."""
    work = out / "tamper"
    work.mkdir()
    tests = Controls(out)
    log = args.log or out / "build.log"
    if log.is_file():
        text = log.read_text(encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            check_build(tier, text, None)
        entry = re.search(r"(?m)^. \[\d+/\d+\] Built " + re.escape(tier.root) + r" .*\n", text)[0]
        cases = {"empty build log": ("", "incomplete build log"),
                 "truncated build log": (text[:text.rindex("Build completed")], "incomplete build log"),
                 "build log without one module": (text.replace(entry, ""), "modules built from source"),
                 "build log with a module not built": (text.replace(entry, entry.replace(" Built ", " Replayed ")),
                                                       "a project module was not built from source"),
                 "build log with an error": ("error: x.lean:1:1: control\n" + text, "error in the build log"),
                 "build log with an unknown warning": ("warning: control\n" + text, "unexpected warning")}
        for name, (altered, reason) in cases.items():
            tests.refuse(name, reason, lambda: check_build(tier, altered, None))
    table = out / "declarations.tsv"
    if table.is_file():
        rows = table.read_text(encoding="utf-8")
        whole = rows + f"END\t{len(rows.splitlines())}\n"
        check_declarations(tier, "", whole)
        target = next(r for r in rows.splitlines(True) if r.split("\t")[1] == tier.plan["targets"][0])
        fewer = whole.replace(target, "").replace(f"END\t{len(rows.splitlines())}", f"END\t{len(rows.splitlines()) - 1}")
        cases = {"empty declaration table": ("", "", "empty or incomplete declaration table"),
                 "truncated declaration table": ("", rows, "empty or incomplete declaration table"),
                 "declaration table cut within a line": ("", whole[:-3], "empty or incomplete declaration table"),
                 "declaration table without a headline theorem": ("", fewer, "missing headline theorem"),
                 "declaration table with another axiom": (
                     "", whole.replace(target, target.rstrip("\n") + ", sorryAx\n"), "axiom not permitted"),
                 "declaration audit with a message": ("error: control\n", whole, "unexpected output")}
        for name, (message, altered, reason) in cases.items():
            tests.refuse(name, reason, lambda: check_declarations(tier, message, altered))

    # verify.sh --sources on copies of the distribution.
    def distribution(name, alter, reason):
        with tests.control(name):
            copy = work / re.sub(r"\W+", "-", name)
            for rel in [*distributed(), "SHA256SUMS"]:
                (copy / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(ROOT / rel, copy / rel)
            alter(copy)
            text, row = measured(["bash", "verify.sh", "--sources", "--tier", tier.name, "--out", work / (copy.name + "-out")],
                                 copy, dict(os.environ), work / (copy.name + ".log"), None if reason else 0)
            if reason:
                need(row["exit"] == 1 and "VERIFICATION OK" not in text, f"verify.sh exit {row['exit']}")
                need(re.search(reason, text), f"rejected for another reason: {text[-300:]}")
                tests.record(name, reason, squeeze(text)[-300:])
            else:
                need("VERIFICATION OK" in text, "the unaltered copy was refused: " + text[-300:])
                print("ACCEPTED", name)
            shutil.rmtree(copy)

    def flip(path, position):
        raw = bytearray(path.read_bytes())
        raw[position] ^= 1
        path.write_bytes(raw)

    source = tier.data["headline_modules"][0].replace(".", "/") + ".lean"
    source = (tier.project / source).relative_to(ROOT).as_posix()
    distribution("unaltered distribution", lambda c: None, None)
    distribution("altered byte in a distributed file", lambda c: flip(c / source, 100),
                 "SHA-256 mismatch: " + re.escape(source))
    distribution("altered line of SHA256SUMS", lambda c: flip(c / "SHA256SUMS", 0), "SHA-256 mismatch: ")
    distribution("missing file", lambda c: (c / source).unlink(), r"SHA256SUMS: missing \['" + re.escape(source))
    distribution("extra file", lambda c: (c / "control.txt").write_text("x\n"), r"extra \['control.txt'\]")
    tests.finish("TAMPER", ("" if log.is_file() else "; no build log given") + ("" if table.is_file() else "; no declaration table"))
    return dict(rejections=len(tests.results), build_log=log.is_file(), declaration_table=table.is_file(),
                controls=tests.results)


def step_controls(args, tier, out):
    work = out / "controls"
    work.mkdir()
    lean, tests = toolchain(args) / "lean", Controls(out)
    control, record, refuse = tests.control, tests.record, tests.refuse

    def compile_copy(name, file, text, expected=None):
        folder = work / re.sub(r"\W+", "-", name)
        if any("." in m for m in tier.plan["modules"]):
            # Lean looks for all modules A.* where it finds the first directory A.
            # Hard links: the altered file is unlinked first, so the original object is not touched.
            shutil.copytree(tier.objects(), folder, copy_function=os.link)
            (folder / file).with_suffix(".olean").unlink(missing_ok=True)
        else:
            folder.mkdir()
        (folder / file).parent.mkdir(parents=True, exist_ok=True)
        (folder / file).write_text(text, encoding="utf-8")
        log, row = measured([lean, "-j1", "-o", Path(file).with_suffix(".olean"), file], folder,
                            environment(args, tier, [folder]), folder / "compile.log", expected)
        return folder, log, row["exit"]

    # Statements written out in the tier file. The theorem of the project must prove the original
    # wording and must not prove the altered one. This does not depend on the text of the proofs.
    restated = tier.data.get("restated", [])
    if restated:
        def restate(kind):
            text = [f"import {module_arg(tier.root)}", "", *tier.data["restated_header"], ""]
            spans = []
            for i, item in enumerate(restated):
                begin = len(text) + 1
                if "open" in item:
                    text += [f"open {item['open']} in"]
                text += [f"/-- {item['name']} -/", f"theorem control{i} : {item[kind]} :=",
                         f"  {item.get('altered_term', item['term']) if kind == 'altered' else item['term']}", ""]
                spans.append((begin, len(text)))
            source = work / f"Restated{kind.capitalize()}.lean"
            source.write_text("\n".join(text), encoding="utf-8")
            log, row = measured([lean, "-j1", "-DwarningAsError=true", source], work, environment(args, tier),
                                source.with_suffix(".log"), None)
            errors = [(int(m[1]), m[2]) for m in re.finditer(
                r"(?ms)^\S*Restated\w+\.lean:(\d+):\d+: error[^:]*: (.*?)(?=^\S*Restated\w+\.lean:\d+:|\Z)", log)]
            return row["exit"], log, [[e for line, e in errors if a <= line <= b] for a, b in spans], len(errors)

        code, log, _, _ = restate("original")
        need(code == 0 and log == "", "the project does not prove a statement as written: " + log[:400])
        print("ACCEPTED", len(restated), "statements as written in the tier file")
        code, log, errors, total = restate("altered")
        need(code == 1 and total == len(restated), f"altered statements: {total} errors, Lean exit {code}")
        for item, found in zip(restated, errors):
            with control(item["name"]):
                need(len(found) == 1 and re.search(item["expect"], found[0]),
                     f"rejected for another reason: {found[:1]}")
                record(item["name"], item["expect"], squeeze(found[0])[:300])

    # Positive control: the same procedure accepts the unaltered file.
    need(restated or tier.data["mutations"], "the tier defines no altered statement")
    if tier.data["mutations"]:
        first = tier.data["mutations"][0]["file"]
        compile_copy("unaltered copy", first, (tier.project / first).read_text(encoding="utf-8"), 0)
        print("ACCEPTED unaltered copy")

    # Altered statements and definitions in the source: Lean must refuse the original proof.
    for item in tier.data["mutations"]:
        with control(item["name"]):
            source = (tier.project / item["file"]).read_text(encoding="utf-8")
            folder, log, code = compile_copy(item["name"], item["file"],
                                             edited(source, item["old"], item["new"], item["name"]))
            if "consumer" in item:
                # The altered definition is accepted by itself. A proof that uses it must fail.
                need(code == 0, f"control {item['name']}: Lean exit {code} on the altered definition")
                (folder / item["consumer"]).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(tier.project / item["consumer"], folder / item["consumer"])
                log, row = measured([lean, "-j1", item["consumer"]], folder, environment(args, tier, [folder]),
                                    folder / "consumer.log", None)
                code = row["exit"]
            need(code == 1, f"control {item['name']}: Lean exit {code}")
            if "expect_in" in item:
                # The first error must lie in the proof that reads the altered definition.
                line = int(re.search(r"\.lean:(\d+):\d+: error", log)[1])
                text = (folder / item["file"]).read_text(encoding="utf-8").splitlines()
                owner = next((m[1] for row in reversed(text[:line])
                              if (m := re.match(r"(?:theorem|def|lemma|instance)\s+(\S+)", row))), None)
                need(owner in item["expect_in"], f"control {item['name']}: the first error is in {owner}")
            found = re.search(item["expect"], log)
            need(found, f"control {item['name']}: rejected for another reason: {log[:400]}")
            record(item["name"], item["expect"], squeeze(log)[:300])

    # Unproved or postulated facts: refused by the source screen and, separately,
    # by the axiom audit of the compiled object.
    root_file = Path(*tier.root.split(".")).with_suffix(".lean").as_posix()
    root_text = (tier.project / root_file).read_text(encoding="utf-8")
    modules = tier.plan["modules"]
    planted = {
        "sorry": ("\ntheorem auditControl : (1 : Nat) = 2 := by sorry\n", r"forbidden source token .* sorry",
                  r"axiom sorryAx is not permitted, used by auditControl"),
        "extra axiom": ("\naxiom auditControl : (1 : Nat) = 2\n", r"forbidden source token .* axiom",
                        r"axiom declared in the project: auditControl"),
        "native_decide": ("\ntheorem auditControl : 10 ^ 9 % 7 = 6 := by native_decide\n",
                          r"forbidden source token .* native_decide",
                          r"(axiom .* is not permitted, used by|axiom declared in the project).*auditControl"),
    }
    for name, (addition, lexical, semantic) in planted.items():
        with control(name):
            refuse(name + ", source screen", lexical, lambda: scan(root_text + addition, tier.root))
            folder, log, code = compile_copy(name, root_file, root_text + addition, 0)
            (text, row), _ = list_declarations(args, tier, folder, modules, [folder], "audited", None)
            need(row["exit"] == 1 and re.search(semantic, squeeze(text)), f"control {name}: axiom audit missed it: {text[:300]}")
            record(name + ", axiom audit", semantic, squeeze(text)[:300].replace(str(folder), "<COPY>"))

    # A headline theorem that is not there.
    for target in tier.data["missing_controls"]:
        with control("missing " + target["old"][:60]):
            title = "missing declaration " + re.search(r"theorem (\S+)", target["old"])[1]
            source = edited((tier.project / target["file"]).read_text(encoding="utf-8"), target["old"], target["new"], title)
            folder, log, code = compile_copy(title, target["file"], source, 0)
            (text, row), table = list_declarations(args, tier, folder, modules, [folder], "audited", 0)
            altered = table.read_text(encoding="utf-8")
            refuse(title, r"missing headline theorem", lambda: check_declarations(tier, text, altered))

    # Altered pins.
    with control("altered pins"):
        pinned = work / "pins"
        pinned.mkdir()
        for n in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(tier.project / n, pinned / n)
        check_pins(pinned)
        manifest = (pinned / "lake-manifest.json").read_text(encoding="utf-8")
        revision = PINS["packages"]["batteries"]
        (pinned / "lake-manifest.json").write_text(
            manifest.replace(revision, ("0" if revision[0] != "0" else "1") + revision[1:]), encoding="utf-8")
        refuse("altered dependency hash", r"dependency revision differs from the pin: batteries", lambda: check_pins(pinned))
    # The export: truncated in the middle of a line, and at a line boundary.
    proof = args.proof
    if proof:
        with control("truncated export"):
            need(proof.is_file(), "missing proof export")
            targets = tier.plan["targets"]
            size = proof.stat().st_size
            cut = work / "truncated.ndjson"
            with proof.open("rb") as f, cut.open("wb") as g:
                shutil.copyfileobj(f, g)
                g.truncate(size - 7)
            refuse("truncated export", r"truncated export line", lambda: audit.export_info(cut, targets))
            log, row = measured([toolchain(args) / "leanchecker", "--from-export", cut], out,
                                environment(args, tier), work / "truncated-kernel.log", None)
            need(row["exit"] != 0 and "accepts the solution" not in log, "leanchecker accepted a truncated export")
            record("truncated export, leanchecker", f"exit {row['exit']}", squeeze(log)[:200])
            with proof.open("rb") as f:
                f.seek(max(0, size - (1 << 24)))
                tail = f.read()
            last = size - len(tail) + tail.rindex(b"\n", 0, len(tail) - 1) + 1
            with cut.open("r+b") as g:
                g.truncate(last)
            refuse("export without its last declaration", r"missing theorem", lambda: audit.export_info(cut, targets))
            cut.unlink()
    for folder in work.iterdir():
        if folder.is_dir():
            for obj in folder.rglob("*.olean*"):
                obj.unlink()
    tests.finish("CONTROLS", "" if proof else " (no export given: truncation not tested)")
    return dict(rejections=len(tests.results), export_tested=bool(proof), controls=tests.results)


def step_kernels(args, tier, out):
    """Further checkers of the same Lean release, on the export already accepted by the first two."""
    need(args.proof and args.proof.is_file(), "--proof is required")
    rows = []
    for name in tier.data["extra_kernels"]:
        tool = toolchain(args) / name
        need(tool.is_file(), "this toolchain does not include " + name)
        text, row = measured([tool, "--jobs=1", args.proof], out, environment(args, tier), out / f"{name}.log")
        print(f"KERNEL OK {name} exit 0 in {row['seconds']} s: {squeeze(text)[-200:]}")
        rows.append(dict(row, tool_sha256=sha(tool), export_sha256=sha(args.proof)))
    return rows


def plan_data(tier, modules, headline):
    data = dict(root=tier.root, modules=modules, targets=sorted(headline), axioms=sorted(audit.ALLOWED))
    if "replay_modules" in tier.data:
        data["replay"] = tier.data["replay_modules"]
    if "allowed_tokens" in tier.data:
        data["tokens"] = tier.data["allowed_tokens"]
    return audit.validate_plan(data)


def make_plan(tier) -> str:
    """The plan as text, from the tier file and the sources: every module, and every public theorem
    written in the headline modules. The declaration audit checks that each one is a theorem in the
    compiled project. Lemmas generated by Lean are not headline theorems."""
    found = lean_sources(tier.project)
    headline = set(tier.data.get("extra_targets", []))
    for module in tier.data["headline_modules"]:
        space = []
        for line in code_only(found[module].read_text(encoding="utf-8")).splitlines():
            if m := re.match(r"(?:(?:noncomputable|public)\s+)*(namespace|section|mutual|end)\b\s*(\S*)", line):
                if m[1] == "end":
                    space.pop()
                else:
                    space.append(m[2] if m[1] == "namespace" else "")
            elif m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected\s+)?theorem\s+([^\s:({\[]+)", line):
                headline.add(".".join([x for x in space if x] + [m[1]]))
    return json.dumps(plan_data(tier, list(found), headline), ensure_ascii=False, indent=1) + "\n"


def step_plan(args, tier, out):
    need(args.write, "plan writes the file: use --write. The step `sources` compares it")
    tier.plan_file.write_text(make_plan(tier), encoding="utf-8")
    print("PLAN WRITTEN", len(tier.plan["modules"]), "modules", len(tier.plan["targets"]), "headline theorems")
    return dict(modules=len(tier.plan["modules"]), targets=len(tier.plan["targets"]))


# --- summary and evidence --------------------------------------------------

def step_summary(args, tier, out):
    """Collect the results present in --out. Missing steps are listed as not run."""
    names = ("sources", "statement", "build", "declarations", "bridge", "kernels", "tamper", "controls")
    results = {n: read(out / f"{n}.json") if (out / f"{n}.json").is_file() else None for n in names}
    found = out / "audit/report.json"
    replay = complete = None
    if found.is_file():
        complete = read(out / "audit/complete.json")
        report, info = read(found), read(out / "audit/export.json")
        steps = [json.loads(line) for line in audit.lines(out / "audit/steps.jsonl")]
        cost = lambda rows: dict(seconds=round(sum(r["seconds"] for r in rows), 1),
                                 largest_rss_bytes=max(r["peak_rss_bytes"] for r in rows))
        ordinary = [r for r in steps if r["step"].startswith("ordinary-")]
        replay = dict(status=report["status"], closure=report["closure"], targets=len(report["targets"]),
                      export_bytes=info["bytes"], export_sha256=info["sha256"], axioms=info["axioms"],
                      modules_replayed_alone=len(ordinary), ordinary=cost(ordinary),
                      steps={r["step"]: dict(exit=r["exit"], **cost([r])) for r in steps if r not in ordinary},
                      negative_checks=sorted(read(out / "audit/controls.json")["parser_rejections"]),
                      complete=complete, report_sha256=sha(found))
    results["audit"] = replay
    b, d = results["build"], results["declarations"]
    rows = [("sources", results["sources"] and f"{results['sources']['modules']} modules, "
             f"{results['sources']['lines']} lines, inventory `{results['sources']['inventory_sha256']}`"),
            ("statement text", results["statement"] and f"{len(results['statement'])} official declarations"),
            ("build", b and f"{b['modules_built']} modules from source, {b['modules_replayed']} replayed, "
             + ("from the recorded log of the build" if b.get("from_recorded_log") else f"exit {b['exit']}, {b['seconds']} s, "
                f"largest process {b['largest_process_rss_bytes']} bytes")),
            ("declarations", d and f"{d['declarations']} declarations, {d['kinds']['theorem']} of them theorems, axioms within propext, Classical.choice, Quot.sound"),
            ("statement bridge", results["bridge"] and f"{len(results['bridge']['statements'])} official statements elaborated"),
            ("export and kernels", replay and f"{replay['status']}: leanchecker and Nanoda accepted the same "
             f"{replay['closure']} declarations; export `{replay['export_sha256']}`"),
            ("further checkers", results["kernels"] and "; ".join(
                f"{Path(k['log']).stem} exit {k['exit']}, {k['seconds']} s, {k['largest_process_rss_bytes']} bytes"
                for k in results["kernels"])),
            ("module replays", replay and f"{replay['modules_replayed_alone']} modules, {replay['ordinary']['seconds']} s in total"),
            ("fresh replay", replay and "fresh" in replay["steps"] and f"exit {replay['steps']['fresh']['exit']}, "
             f"{replay['steps']['fresh']['seconds']} s, {replay['steps']['fresh']['largest_rss_bytes']} bytes"),
            ("complete export", complete and f"{complete['declarations']} declarations, {complete['project_declarations']} "
             f"of them from the project, accepted by both kernels; export `{complete['sha256']}`"),
            ("altered logs and files", results["tamper"] and f"{results['tamper']['rejections']} rejections"),
            ("negative controls", results["controls"] and f"{results['controls']['rejections']} rejections"
             + (f" and {len(replay['negative_checks'])} tests of the validator" if replay else ""))]
    body = [f"# Verification summary: {tier.name}", "", "| Check | Result |", "|---|---|"]
    body += [f"| {name} | {text or 'not run'} |" for name, text in rows]
    (out / "SUMMARY.md").write_text("\n".join(body) + "\n", encoding="utf-8")
    print("\n".join(body[2:]))
    return results


KEEP = ("SUMMARY.md", "summary.json", "commands.jsonl", "kernels.json", "con-ron.log", "con-leche.log", "build.log", "declarations.tsv", "Bridge.lean", "bridge.log",
        "tamper.json", "controls.json",
        "audit/REPORT.md", "audit/steps.jsonl", "audit/axioms.json", "audit/export.json", "audit/inputs.json",
        "audit/tools.json", "audit/platform.json", "audit/controls.json", "audit/inventory.log", "audit/kernel.log",
        "audit/nanoda.log", "audit/nanoda.pp", "audit/deny-axiom.log", "audit/changed-kernel.log",
        "audit/changed-nanoda.log", "audit/complete.json", "audit/complete-kernel.log",
        "audit/complete-nanoda.log", "audit/fresh.log", "audit/sessions.jsonl", "audit/report.json")


def step_collect(args, tier, out):
    """Copy the evidence worth shipping to evidence/<tier>, replacing local paths by placeholders."""
    dest = ROOT / "evidence" / tier.name
    need(not dest.exists(), f"evidence/{tier.name} already exists")
    places = [(str(out), "<OUT>"), (str(tier.project), "<PROJECT>"), (str(toolchain(args)), "<TOOLCHAIN>"),
              (str(ROOT), "<ROOT>"), (str(Path.home()), "<HOME>")]
    originals = []
    for rel in KEEP:
        source = out / rel
        if not source.is_file():
            continue
        raw = source.read_bytes()
        text = raw.decode("utf-8")
        for old, new in places:
            text = text.replace(old, new)
        need(Path.home().name not in text, "local user name in " + rel)
        target = dest / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        originals.append(f"{digest(raw)}  {rel}\n")
    replays = sorted((out / "audit").glob("ordinary-*.log"))
    if replays:
        (dest / "audit/ordinary.log").write_text("".join(p.read_text(encoding="utf-8") for p in replays), encoding="utf-8")
    (dest / "ORIGINALS.sha256").write_text("".join(sorted(originals, key=lambda s: s.split("  ")[1])), encoding="utf-8")
    print("COLLECTED", len(originals), "files in", dest.relative_to(ROOT))
    return dict(files=len(originals))


STEPS = dict(sources=step_sources, statement=step_statement, build=step_build, buildlog=step_buildlog, declarations=step_declarations,
             bridge=step_bridge, tamper=step_tamper, controls=step_controls, kernels=step_kernels, plan=step_plan, summary=step_summary, collect=step_collect)


def main() -> int:
    sys.stdout.reconfigure(line_buffering=True)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("steps", nargs="+", choices=[*STEPS, "sums"])
    parser.add_argument("--tier", default="core")
    parser.add_argument("--project", type=Path, help="Lake project, if not the one in the tier file")
    parser.add_argument("--out", type=Path, help="new or existing directory for logs, outside the project")
    parser.add_argument("--bin-dir", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--jobs", type=int, default=1, help="parallel Lean processes in the build")
    parser.add_argument("--proof", type=Path, help="proof.ndjson produced by audit.py, for the truncation controls")
    parser.add_argument("--log", type=Path, help="with buildlog: the recorded log of `lake build`")
    parser.add_argument("--write", action="store_true", help="with plan or sums: rewrite the file")
    args = parser.parse_args()
    try:
        need(sys.version_info >= (3, 11) and os.name == "posix", "requires Python 3.11+ on a POSIX system")
        if args.steps == ["sums"]:
            if args.write:
                screen_distribution(distributed())
                SUMS.write_text(sums_text(), encoding="utf-8")
            print("SHA256SUMS OK", check_sums(), "files")
            return 0
        tier = Tier(args.tier, args.project)
        need(args.out, "--out is required")
        out = args.out.resolve()
        need(not out.is_relative_to(tier.project), "--out must be outside the Lean project")
        out.mkdir(parents=True, exist_ok=True)
        LEDGER.append(out / "commands.jsonl")
        for name in args.steps:
            result = STEPS[name](args, tier, out)
            name = "build" if name == "buildlog" else name
            (out / f"{name}.json").write_bytes(payload(result))
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("REJECTED", type(error).__name__ if not isinstance(error, Rejected) else "", error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
