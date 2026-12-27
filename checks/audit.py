#!/usr/bin/env python3
"""Offline verification after a clean Lean 4.36.0 build. Python 3.11+, POSIX.

Run from the distribution root. No package installation, network access, build
or editing of proof sources. The only output is a new evidence directory.
See AUDIT.md for the evidence format, trust boundary and replay instructions.
"""
from __future__ import annotations

import argparse
from array import array
from concurrent.futures import ThreadPoolExecutor
import math
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / "Inventory.lean.in"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
TOOL_NAMES = ("lean", "leanchecker", "leanexport", "nanoda_bin")
ALLOWED = frozenset({"propext", "Classical.choice", "Quot.sound"})
VERSION = {"format": {"version": "3.1.0"}, "exporter": {"name": "lean4export", "version": "3.1.0"},
           "lean": {"version": "4.36.0", "githash": LEAN_COMMIT}}
NAME = re.compile(r"[^\W\d][\w']*(?:\.(?:[^\W\d][\w']*|\d+))*")
BAD = re.compile(
    r"(?<![\w'!?])(?:sorry|sorryAx|admit|axiom|postulate|unsafe|partial|extern|"
    r"native_decide|bv_decide|implemented_by|csimp|skipKernelTC|ofReduceBool|"
    r"ofReduceNat|trustCompiler|reduceBool|reduceNat|addDeclWithoutChecking|"
    r"builtin_initialize|initialize|run_cmd|run_elab|macro|macro_rules|elab|"
    r"elab_rules|run_tac|syntax|declare_syntax_cat|#eval|native|setEnv|modifyEnv|addDecl|registerBuiltinAttribute|"
    r"loadPlugin|loadDynlib|debug)(?![\w'!?])"
)
# Tokens that a plan may permit in named modules. A macro only abbreviates source text: what it
# produces is elaborated and checked like any other proof.
PERMITTABLE = frozenset({"macro"})
AX_LINE = re.compile(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
META = "report.json"
CHECKSUM = "report.sha256"


class Paused(Exception):
    """The run stops here on request and can be continued with --resume."""


class Rejected(ValueError):
    """An expected verification failure. Never disable checks via Python -O."""


def need(ok, msg):
    if not ok:
        raise Rejected(msg)


def exact(items, required, label):
    actual = list(items)
    missing = set(required) - set(actual)
    extra = set(actual) - set(required)
    need(actual, f"{label}: empty")
    need(len(actual) == len(set(actual)), f"{label}: duplicate")
    need(not missing and not extra,
         f"{label}: missing {len(missing)} {list(missing)[:3]} extra {len(extra)} {list(extra)[:3]}")


def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="microseconds")


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def digest(b):
    return hashlib.sha256(b).hexdigest()


def pin(path, expected, what):
    need(sha(path) == expected, f"{what}: SHA-256 mismatch")


def payload(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def write(path, data):
    with Path(path).open("xb") as f:
        f.write(payload(data))


def unique(fields):
    result = {}
    for key, value in fields:
        need(key not in result, "duplicate JSON key " + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique)


def lines(path):
    raw = Path(path).read_text(encoding="utf-8")
    need(raw and raw.endswith("\n"), f"{Path(path).name}: empty or incomplete")
    return raw.splitlines()


def validate_plan(spec):
    need(isinstance(spec, dict) and set(spec) - {"replay", "tokens"} == {"root", "modules", "targets", "axioms"},
         "expected root, modules, targets and axioms in the plan")
    for field in ("modules", "targets", "axioms"):
        ns = spec[field]
        need(isinstance(ns, list) and all(isinstance(n, str) and NAME.fullmatch(n) for n in ns),
             "invalid Lean name in " + field)
        exact(ns, ns, "plan " + field)
    need(spec["root"] in spec["modules"], "missing root module")
    need(not any(piece.isdecimal() for t in spec["targets"] for piece in t.split(".")),
         "targets must use ordinary identifiers")
    exact(spec["axioms"], ALLOWED, "plan axioms")
    if "replay" in spec:
        chosen = spec["replay"]
        need(isinstance(chosen, list) and chosen and set(chosen) <= set(spec["modules"]) - set(facades(spec["modules"])),
             "replay must list project modules whose name is not a prefix of others")
        exact(chosen, chosen, "plan replay")
    for module, tokens in spec.get("tokens", {}).items():
        need(module in spec["modules"] and tokens and set(tokens) <= PERMITTABLE, "token exception for " + module)
    return spec


def code_only(src):
    """Conservative lexical screen. Lean comments nest. Keep strings visible."""
    text = list(src)
    i = depth = 0
    string = False
    while i < len(src):
        if not depth and string:
            if src[i] == "\\":
                i += 2
                continue
            if src[i] == '"':
                string = False
        elif src.startswith("/-", i):
            depth += 1
            text[i:i+2] = "  "
            i += 2
            continue
        elif depth and src.startswith("-/", i):
            depth -= 1
            text[i:i+2] = "  "
            i += 2
            continue
        elif depth:
            if src[i] != "\n":
                text[i] = " "
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
            text[i:j] = " " * (j-i)
            i = j
            continue
        elif src[i] == '"':
            string = True
        i += 1
    need(depth == 0 and not string, "unterminated comment or string")
    return "".join(text)


def scan(src, origin, permitted=()):
    code = code_only(src)
    found = next((m for m in BAD.finditer(code) if m.group() not in permitted), None)
    if found:
        row = code.count("\n", 0, found.start()) + 1
        raise Rejected(f"forbidden source token {origin}:{row} {found.group()}")
    need(not re.search(r"[\u202a-\u202e\u2066-\u2069]", src), "directional control in " + origin)


def inventory(project, spec):
    lib = project / ".lake/build/lib/lean"
    need(lib.is_dir(), "missing compiled Lean library")
    pins = {}
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        f = project / name
        need(f.is_file() and not f.is_symlink(), "invalid project file " + name)
        pins[name] = sha(f)
    need((project / "lean-toolchain").read_text().strip() == TOOLCHAIN, "different Lean toolchain")
    sources = {}
    for base, directories, filenames in os.walk(project):
        base = Path(base)
        directories[:] = [n for n in directories if n not in {".lake", ".git"}]
        for name in directories:
            need(not (base/name).is_symlink(), "symlink in Lean sources")
        for name in filenames:
            p = base / name
            if p.suffix != ".lean":
                continue
            need(p.is_file() and not p.is_symlink(), "invalid Lean source " + name)
            rel = p.relative_to(project)
            module = ".".join(rel.with_suffix("").parts)
            need(module not in sources and rel.as_posix() == module.replace(".", "/") + ".lean",
                 "ambiguous module source " + module)
            scan(p.read_text(encoding="utf-8"), str(rel), spec.get("tokens", {}).get(module, ()))
            sources[module] = sha(p)
    exact(sources, spec["modules"], "Lean sources")
    objects, sides = {}, {}
    for base, directories, filenames in os.walk(lib):
        base = Path(base)
        for name in directories:
            need(not (base/name).is_symlink(), "symlink in Lean objects")
        for name in filenames:
            suffix = next((s for s in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
                           if name.endswith(s)), None)
            if not suffix:
                continue
            p = base / name
            need(not p.is_symlink() and p.is_file() and p.stat().st_size, "invalid Lean object " + name)
            rel = p.relative_to(lib).as_posix()
            mod = rel.removesuffix(suffix).replace("/", ".")
            need(mod in sources and rel == mod.replace(".", "/") + suffix, "unexpected object " + rel)
            if suffix == ".olean":
                need(mod not in objects, "duplicate object " + mod)
                objects[mod] = sha(p)
            else:
                sides[rel] = sha(p)
    exact(objects, spec["modules"], "compiled modules")
    return dict(pins=pins, sources=sources, objects=objects, sidecars=sides)


def paths(args):
    tool = args.bin_dir or Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin"
    if not args.bin_dir and not tool.is_dir() and shutil.which("lean"):
        tool = Path(shutil.which("lean")).resolve().parent
    tool = tool.resolve()
    for exe in TOOL_NAMES:
        need((tool/exe).is_file() and os.access(tool/exe, os.X_OK), "missing executable " + str(tool/exe))
    pkg = (args.packages or (args.lean_dir / ".lake/packages")).resolve()
    # Each official replay scans the search path. Put the largest libraries
    # first to reduce repeated realpath lookups on monolithic Mathlib builds.
    priorities = {"mathlib": 0, "formal_conjectures": 1, "batteries": 2, "aesop": 3}
    libraries = [p.resolve() for p in sorted(pkg.glob("*/.lake/build/lib/lean"),
                 key=lambda p: (priorities.get(p.parents[3].name, 4), str(p))) if p.is_dir()]
    search = [(args.lean_dir / ".lake/build/lib/lean").resolve(), *libraries]
    env = {k: os.environ[k] for k in ("HOME", "TMPDIR", "TMP", "TEMP", "LANG", "LC_ALL") if k in os.environ}
    env.update(PATH=str(tool)+os.pathsep+os.defpath, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, search)), RAYON_NUM_THREADS="1", OMP_NUM_THREADS="1",
               RUST_BACKTRACE="0", NO_COLOR="1", AUDIT601_OUTPUT=str(args.out))
    return tool, env


class ProcessLog:
    """Wait for each child separately, including per-command RSS on macOS and Linux."""
    def __init__(self, base, out, env):
        self.base = base
        self.out = out
        self.env = env
        self.entries = []
        self.kept = {}

    def resume(self, cmds):
        """Keep the recorded steps of an interrupted run with the same inputs. A log without
        a ledger row belongs to a step whose result is unknown, so that step runs again."""
        ledger = self.out / "steps.jsonl"
        self.entries = [json.loads(s, object_pairs_hook=unique) for s in lines(ledger)]
        names = [r["step"] for r in self.entries]
        need(names == list(cmds)[:len(names)], "the recorded steps are not a prefix of this plan")
        if "complete-export" in names:
            name_all(cmds, self.out)
        for row in self.entries:
            cmd, code, _, _ = cmds[row["step"]]
            need(row["argv"] == list(map(str, cmd)) and row["exit"] == code, "different step " + row["step"])
            pin(self.out / row["log"], row["sha256"], row["step"])
        self.kept = {r["step"]: r for r in self.entries}
        for name in cmds:
            if name not in self.kept:
                (self.out / (name+".log")).unlink(missing_ok=True)
        with (self.out / "sessions.jsonl").open("a", encoding="utf-8") as f:
            f.write(json.dumps(dict(resumed_after=names[-1], steps_kept=len(names)), sort_keys=True)+"\n")
        print("RESUME", len(names), "recorded steps kept, last", names[-1], flush=True)

    def append(self, row):
        self.entries.append(row)
        with (self.out / "steps.jsonl").open("a", encoding="utf-8") as f:
            f.write(json.dumps(row, sort_keys=True, ensure_ascii=False)+"\n")

    def run_many(self, cmds, jobs):
        """Independent steps. The ledger keeps the order of the command table."""
        def one(item):
            tag, params = item
            row = []
            return self.run(tag, *params, defer=row), row
        texts = []
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for text, row in pool.map(one, cmds):
                if row:
                    self.append(row[0])
                texts.append(text)
        return texts

    def run(self, tag, argv, expected=0, stdin=None, export=None, defer=None):
        if tag in self.kept:
            return (self.out / (tag+".log")).read_text(encoding="utf-8")
        cmd = [str(x) for x in argv]
        print("BEGIN", tag, flush=True)
        target = self.out / (tag+".log")
        begin = stamp()
        started = time.monotonic()
        inbound = open(stdin or os.devnull, "rb")
        with inbound, target.open("xb") as log:
            sink = export.open("xb") if export else log
            try:
                proc = subprocess.Popen(cmd, cwd=self.base, env=self.env, stdin=inbound,
                                        stdout=sink, stderr=log, start_new_session=True)
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                except BaseException:
                    try:
                        os.killpg(proc.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    proc.wait()
                    raise
                proc.returncode = os.waitstatus_to_exitcode(status)
            finally:
                if export:
                    sink.close()
            if export and not proc.returncode and log.tell() == 0:
                log.write(f"EXPORT {export.name} bytes={export.stat().st_size} sha256={sha(export)}\n".encode())
        end = stamp()
        elapsed = round(time.monotonic()-started, 6)
        rss = int(usage.ru_maxrss) * (1 if sys.platform == "darwin" else 1024)
        row = dict(step=tag, cwd=str(self.base), argv=cmd, started=begin, finished=end,
                   seconds=elapsed, exit=proc.returncode, user_seconds=round(usage.ru_utime, 6),
                   system_seconds=round(usage.ru_stime, 6), peak_rss_bytes=rss,
                   log=target.name, bytes=target.stat().st_size, sha256=sha(target))
        if stdin:
            row.update(stdin=stdin.name, stdin_sha256=sha(stdin))
        if export:
            row.update(stdout=export.name, stdout_sha256=sha(export))
        if defer is None:
            self.append(row)
        else:
            defer.append(row)
        print("EXIT", tag, proc.returncode, elapsed, "s", rss, "RSS bytes", flush=True)
        if proc.returncode != expected:
            with target.open("rb") as f:
                f.seek(max(0, row["bytes"]-1500))
                print(f.read().decode(errors="replace"), file=sys.stderr)
            raise Rejected(f"{tag}: exit {proc.returncode}, expected {expected}")
        return target.read_text(encoding="utf-8")


def kind_rows(x):
    if set(x) == {"inductive"}:
        for label, kind in (("types", "ind"), ("ctors", "ctor"), ("recs", "rec")):
            for d in x["inductive"][label]:
                yield kind, d
    else:
        need(len(x) == 1, "bad export declaration")
        kind, d = next(iter(x.items()))
        need(kind in ("axiom", "quot", "def", "opaque", "thm"), f"unknown declaration kind {kind}")
        yield kind, d


def expr_parts(x):
    for key, fields in (("app", ("fn", "arg")), ("lam", ("type", "body")),
                        ("forallE", ("type", "body")), ("letE", ("type", "value", "body")),
                        ("proj", ("struct",))):
        if key in x:
            return [x[key][k] for k in fields]
    need(set(x) & {"bvar", "sort", "const", "natVal", "strVal"}, "unknown selected expression")
    return []


def axiom_names(ns, where):
    values = list(ns)
    need(len(values) == len(set(values)) and set(values) <= ALLOWED, f"forbidden or duplicate axiom in {where}")
    return sorted(values)


def rendered(name):
    return ".".join(map(str, name))


def required_decls(decls, targets):
    for n in targets:
        key = tuple(n.split("."))
        need(key in decls and decls[key][0] == "thm", "missing theorem " + n)


def export_info(source, targets, selected=None):
    """Stream the closure. Select the complete type and proof expression DAG
    for the requested theorems only, retaining the original NDJSON rows/IDs.
    The selection is compared by Lean against its loaded kernel environment.
    Both positive replays consume the FULL unmodified file.
    """
    offsets = array("Q")
    defs = array("Q", [0])
    names = [()]
    indices = set()
    declarations, references, axioms = {}, {}, []
    wanted = {tuple(n.split(".")): n for n in targets}
    bad = {"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.reduceBool", "Lean.reduceNat",
           "Lean.trustCompiler", "Lean.addDeclWithoutChecking"}
    false_id = control = None
    levels = 0
    start = 0
    with source.open("rb") as f:
        for line in f:
            pos = start
            start += len(line)
            need(line.endswith(b"\n"), "truncated export line")
            obj = json.loads(line)
            if pos == 0:
                need(obj == {"meta": VERSION}, "exporter, Lean release or format mismatch")
            elif "ie" in obj:
                need(obj["ie"] == len(offsets) and len(obj) == 2, "wrong expression ID")
                offsets.append(pos)
                if "const" in obj and names[obj["const"]["name"]] == ("False",):
                    false_id = obj["ie"]
            elif "il" in obj:
                levels += 1
                need(obj["il"] == levels, "wrong level ID")
                defs.append(pos)
            elif "in" in obj:
                need(obj["in"] == len(names), "wrong name ID")
                value = obj.get("str", obj.get("num"))
                stem = names[value["pre"]]
                names.append(stem + (value["str"] if "str" in value else value["i"],))
                defs.append(pos)
            else:
                for kind, d in kind_rows(obj):
                    name = names[d["name"]]
                    need(name and name not in declarations, "duplicate export declaration")
                    need(not d.get("isUnsafe", False) and d.get("safety", "safe") == "safe",
                         "unsafe or partial declaration " + rendered(name))
                    need(rendered(name) not in bad, "forbidden dependency " + rendered(name))
                    declarations[name] = (kind, len(d["levelParams"]))
                    if kind == "axiom":
                        axioms.append(rendered(name))
                    if name in wanted:
                        need(kind == "thm", "target is not a theorem " + wanted[name])
                        indices.update((d["type"], d["value"]))
                        defs.append(pos)
                        references[wanted[name]] = {k: d[k] for k in ("type", "value")}
                        if false_id is not None and d["type"] != false_id and control is None:
                            control = dict(target=wanted[name], offset=pos, old=d["type"], new=false_id)
        need(start > 0 and offsets and declarations, "empty export")
        required_decls(declarations, targets)
        need(control and axioms, "missing False or axiom control in the proof closure")
        axiom_names(axioms, "export")
        todo = list(indices)
        used = set()
        while todo:
            i = todo.pop()
            if i in used:
                continue
            need(0 <= i < len(offsets), "bad selected expression reference")
            pos = offsets[i]
            f.seek(pos)
            obj = json.loads(f.readline())
            need(obj.get("ie") == i, "selected expression ID mismatch")
            used.add(i)
            defs.append(pos)
            for child in expr_parts(obj):
                need(0 <= child < i, "expression is not acyclic")
                if child not in used:
                    todo.append(child)
        h = hashlib.sha256()
        out = selected.open("xb") if selected else None
        try:
            for pos in sorted(defs):
                f.seek(pos)
                line = f.readline()
                h.update(line)
                if out:
                    out.write(line)
        finally:
            if out:
                out.close()
    info = dict(metadata=VERSION, bytes=start, sha256=sha(source), names=len(names)-1, levels=levels,
                expressions=len(offsets), declarations=len(declarations), axioms=sorted(axioms),
                targets=references, selected_sha256=h.hexdigest(), selected_expressions=len(used),
                wrong_type=control)
    return declarations, info


def mutate_type(source, dest, control):
    pos = control["offset"]
    h = hashlib.sha256()
    def emit(b):
        h.update(b)
        if dest is not None:
            dest.write(b)
    with source.open("rb") as f:
        left = pos
        while left:
            buf = f.read(min(left, 1 << 20))
            need(buf, "truncated mutation input")
            emit(buf)
            left -= len(buf)
        line = f.readline()
        old = json.loads(line)
        need(old["thm"]["type"] == control["old"] != control["new"], "bad mutation selector")
        new = line.replace(b'"type":'+str(control["old"]).encode(),
                           b'"type":'+str(control["new"]).encode(), 1)
        old["thm"]["type"] = control["new"]
        need(json.loads(new) == old and new != line, "mutation must change exactly one type field")
        emit(new)
        while buf := f.read(1 << 20):
            emit(buf)
    return h.hexdigest()


def module_arg(module):
    # Lean module components are strings, including decimal filenames.
    return ".".join(f"«{p}»" if p.isdecimal() else p for p in module.split("."))


def check_replay(log, mod, fresh=False):
    data = log.splitlines()
    need(log.endswith("\n") and data, "empty or incomplete replay")
    if fresh:
        need(data == [f"replaying {module_arg(mod)} with --fresh"], "incomplete fresh replay")
    else:
        actual = []
        for line in data:
            need(line.startswith("replaying "), "unrecognized ordinary replay output " + line[:120])
            n = re.sub(r"«([0-9]+)»", r"\1", line[len("replaying "):])
            actual.append(n)
        exact(actual, mod, "ordinary replay")


def parse_check(log, spec):
    ax, roots, summary = {}, {}, []
    need(log.endswith("\n"), "empty or incomplete declaration log")
    # Lean wraps long lists at commas. Only rejoin an actual permitted
    # axiom token followed by a comma or closing bracket. No line is discarded.
    log = re.sub(r",\n (?=(?:Classical\.choice|Quot\.sound|propext)(?:,|\]))", ", ", log)
    for line in log.splitlines():
        if line.startswith("TARGET\t"):
            _, n, mod, what = line.split("\t")
            need(n not in roots and mod in spec["modules"] and what == "type+proof", "invalid target line")
            roots[n] = mod
        elif line.startswith("INVENTORY "):
            summary.append(line)
        else:
            m = AX_LINE.fullmatch(line)
            need(m, "unknown inventory diagnostic " + line[:180])
            n, names = m.groups()
            need(n not in ax, "duplicate axiom report")
            ax[n] = axiom_names(names.split(", ") if names else [], n)
    exact(roots, spec["targets"], "matched target statements")
    exact(ax, spec["targets"], "axiom reports")
    need(len(summary) == 1, "missing inventory completion")
    return roots, ax, summary[0]


def is_companion(name):
    """Unsafe code that the compiler adds to a recursive declaration or an inductive type."""
    return name[-1] == "_unsafe_rec" or name[-2:] == ("ctorIdx", "_impl")


def check_companions(auto, local):
    """Each companion belongs to a checked declaration of the same module. That is a theorem when a
    recursive instance has a propositional class as its type."""
    for companion, owner in auto:
        name = companion[:-1]
        need(name in local and local[name][0] == owner and local[name][1] in ("def", "thm") and (name, owner) not in auto,
             "missing checked declaration for compiler companion " + rendered(name))


def check_inventory(out, spec, log, declarations, export):
    modules = set(spec["modules"])
    roots, ax, completion = parse_check(log, spec)
    local, copies, compiler, count = {}, set(), [], 0
    auto = set()
    for row in lines(out/"local.tsv"):
        raw, m, kind, safety, axioms = row.split("\t")
        name = tuple(json.loads(raw))
        deps = axiom_names(json.loads(axioms), raw)
        need(m in modules and kind in ("thm", "def", "opaque", "ind", "ctor", "rec"), "unknown local declaration")
        need((name, m) not in copies, "same module declared a name twice")
        copies.add((name, m))
        if name in local:
            need(kind == "thm" and local[name][1:] == (kind, deps), "nonidentical local copies")
        else:
            local[name] = (m, kind, deps)
        if safety != "checked":
            need(safety == "compiler" and kind == "def" and name not in declarations and is_companion(name),
                 "untrusted local declaration " + raw)
            auto.add((name, m))
            compiler.append(raw)
        count += 1
    check_companions(auto, local)
    closure = {}
    for row in lines(out/"closure.tsv"):
        raw, m, kind, levels = row.split("\t")
        name = tuple(json.loads(raw))
        need(name not in closure and m, "ambiguous declaration in closure")
        closure[name] = (kind, int(levels))
        if m in modules:
            need((name, m) in copies, "local dependency with incorrect origin")
    exact(closure, declarations, "logical closure")
    need(closure == declarations, "export declaration kind or universe arity changed")
    for n in spec["targets"]:
        name = tuple(n.split("."))
        need((name, roots[n]) in copies and local[name][1:] == ("thm", ax[n]),
             "target or axiom disagreement " + n)
        need(name in closure, "target outside logical closure " + n)
    need(sorted(set().union(*ax.values())) == export["axioms"], "closure vs target axiom disagreement")
    required = (f"INVENTORY modules={len(modules)} local={len(local)} occurrences={count} "
                f"closure={len(closure)} targets={len(roots)}")
    need(completion == required, "incomplete declaration inventory")
    return dict(local=len(local), occurrences=count, compiler=compiler, closure=len(closure),
                modules=len(modules), target_modules=roots, target_axioms=ax)


def check_kernel(log, negative=None):
    good = "Lean default kernel accepts the solution"
    if negative:
        need(good not in log and
             log.startswith(f"Lean default kernel rejects the solution: while replaying declaration '{negative}':\n")
             and "(kernel) declaration type mismatch" in log
             and re.search(r"but it is expected to have type\s+False\s*\Z", log),
             "unexpected kernel rejection")
    else:
        need(log == good + "\n", "empty or invalid Lean kernel result")


def check_nano(log, n, pp, targets, axioms):
    need(log == f"Checked {n} declarations with no errors\n", "invalid Nanoda count or completion")
    need(pp.endswith("\n") and len(re.findall(r":=\s+_(?=\n\n|\n\Z)", pp)) == len(targets),
         "incomplete Nanoda pretty print")
    names = re.findall(r"^theorem\s+([^\s.]+(?:\.[^\s.{]+)*)(?=\.?\{|\s)", pp, re.M)
    exact(names, targets, "Nanoda theorem names")
    posts = re.findall(r"^axiom\s+([^\s.]+(?:\.[^\s.{]+)*)(?=\.?\{|\s)", pp, re.M)
    need(sorted(posts) == sorted(axioms), "Nanoda postulates mismatch")


def check_bad_nano(log, denied=None):
    need("declarations with no errors" not in log, "unexpected Nanoda success")
    if denied:
        need(f'Error: export file declares unpermitted axiom "{denied}"' in log, "wrong axiom rejection")
    else:
        need("panicked at " in log and "assertion failed: self.def_eq(u, v)" in log,
             "unexpected Nanoda type rejection")



def nano_config(out, targets=(), denied=None):
    """No implicit Nanoda defaults for axioms, output, or concurrency."""
    data = dict(use_stdin=True, num_threads=1, stack_size_bytes=1073741824,
                permitted_axioms=sorted(ALLOWED - {denied}), unsafe_permit_all_axioms=False,
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                pp_declars=list(targets), unknown_pp_declar_hard_error=True,
                print_axioms=bool(targets), pp_to_stdout=False, print_success_message=True,
                pp_options=dict(proofs=False, universes=False, explicit=False, indent=2, width=155))
    if targets:
        data["pp_output_path"] = str(out/"nanoda.pp")
    return data


def prepare(args, spec, inputs, tools, env):
    probe = TEMPLATE.read_text(encoding="utf-8").replace("@ROOT@", module_arg(spec["root"])).replace(
        "@AXIOMS@", "\n".join("#print axioms " + n for n in spec["targets"]))
    return {
        "Inventory.lean": probe.encode(),
        "modules.txt": ("\n".join(spec["modules"]) + "\n").encode(),
        "targets.txt": ("\n".join(spec["targets"]) + "\n").encode(),
        "plan.json": args.plan.read_bytes(),
        "inputs.json": payload(inputs),
        "tools.json": payload(tools),
        "platform.json": payload(dict(system=sys.platform, machine=platform.machine(), python=platform.python_version(),
                                       runtime=platform.python_implementation())),
        "environment.json": payload({k: env[k] for k in (
            "PATH", "LEAN_NUM_THREADS", "LEAN_ABORT_ON_PANIC", "LEAN_PATH", "RAYON_NUM_THREADS",
            "OMP_NUM_THREADS", "RUST_BACKTRACE", "NO_COLOR", "AUDIT601_OUTPUT")}),
        "nanoda.json": payload(nano_config(args.out, spec["targets"])),
        "changed.json": payload(nano_config(args.out)),
    }


def facades(modules):
    """Modules whose name is a proper prefix of another one. leanchecker reads its
    argument as a prefix, so these cannot be replayed on their own: Lean 4.36.0
    exits with a segmentation fault (139) when one call selects several modules.
    They are covered by the fresh replay of the root."""
    known = set(modules)
    return sorted({".".join(n.split(".")[:j]) for n in known for j in range(1, n.count(".")+1)} & known)


def replayed(spec):
    """Modules replayed on their own: those chosen in the plan, or all that can be."""
    grouped = set(facades(spec["modules"]))
    return spec.get("replay") or [n for n in spec["modules"] if n not in grouped]


def lean_literal(name):
    """A name in the form read by leanexport. Quoting a component does not change the name."""
    return ".".join(str(c) if isinstance(c, int) else c if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", c)
                    else "«" + c + "»" for c in name)


def project_names(out):
    """Every project declaration found in the compiled modules, apart from the compiler's companions."""
    return sorted({tuple(json.loads(row.split("\t")[0])) for row in lines(out/"local.tsv")
                   if row.split("\t")[3] == "checked"}, key=lean_literal)


def name_all(cmds, out):
    """The arguments of the complete export are known once the inventory has run."""
    argv = cmds["complete-export"][0]
    argv[argv.index("--")+1:] = map(lean_literal, project_names(out))


def commands(tool, out, spec, skip):
    """(command line, expected exit, stdin, export path) in execution order."""
    src = out / "proof.ndjson"
    wrong = out / "wrong-type.ndjson"
    ctl = tool / "leanchecker"
    nano = tool / "nanoda_bin"
    whole = out / "complete.ndjson"
    ordinary = {f"ordinary-{i:04d}": ([ctl, "-v", module_arg(n)], 0, None, None)
                for i, n in enumerate(replayed(spec), 1)}
    fresh = {} if skip else {"fresh": ([ctl, "-v", "--fresh", module_arg(spec["root"])], 0, None, None)}
    return {
        "version": ([tool/"lean", "--version"], 0, None, None),
        "export": ([tool/"leanexport", module_arg(spec["root"]), "--", *spec["targets"]], 0, None, src),
        "inventory": ([tool/"lean", "-j1", "-DwarningAsError=true", out/"Inventory.lean"], 0, None, None),
        "kernel": ([ctl, "--from-export", src], 0, None, None),
        "nanoda": ([nano, out/"nanoda.json"], 0, src, None),
        "deny-axiom": ([nano, out/"denied.json"], 1, src, None),
        "changed-kernel": ([ctl, "--from-export", wrong], 1, None, None),
        "changed-nanoda": ([nano, out/"changed.json"], 101, wrong, None),
        "complete-export": ([tool/"leanexport", module_arg(spec["root"]), "--"], 0, None, whole),
        "complete-kernel": ([ctl, "--from-export", whole], 0, None, None),
        "complete-nanoda": ([nano, out/"changed.json"], 0, whole, None),
        **fresh, **ordinary,
    }


def check_version(log):
    need(re.fullmatch(r"Lean \(version 4\.36\.0, [^,\n]+, commit " + LEAN_COMMIT + r", Release\)\n", log),
         "different Lean 4.36.0 build")


def check_export_log(log, info, name="proof.ndjson"):
    expected = f'EXPORT {name} bytes={info["bytes"]} sha256={info["sha256"]}\n'
    need(log == expected, "export diagnostics or incomplete export receipt")


def check_complete(names, declarations):
    missing = [lean_literal(n) for n in names if n not in declarations]
    need(names and not missing, f"project declaration missing from the complete export: {missing[:3]}")
    # The file holds every checked project declaration with everything it uses.
    unsafe = [rendered(n) for n in declarations if is_companion(n)]
    need(not unsafe, f"a checked declaration depends on a compiler companion: {unsafe[:3]}")


def check_records(records, cmds, args, data, altered_sha, whole_sha):
    streams = {"proof.ndjson": data["sha256"], "wrong-type.ndjson": altered_sha, "complete.ndjson": whole_sha}
    need([r["step"] for r in records] == list(cmds), "incomplete or reordered step ledger")
    last = overlap = None
    names = list(cmds)
    cmds_after = dict(zip(names, names[1:]))
    for row in records:
        name = row["step"]
        cmd, code, stdin, output = cmds[name]
        need(row["argv"] == list(map(str, cmd)) and row["cwd"] == str(args.lean_dir),
             "wrong command recorded for " + name)
        need(type(row["exit"]) is int and row["exit"] == code, "unexpected return code for " + name)
        path = args.out / (name+".log")
        need(row["log"] == path.name and row["bytes"] == path.stat().st_size > 0,
             "missing or incomplete log for " + name)
        pin(path, row["sha256"], name)
        start = dt.datetime.fromisoformat(row["started"])
        end = dt.datetime.fromisoformat(row["finished"])
        need(start.tzinfo and end.tzinfo and end >= start and (last is None or start >= last),
             "inconsistent UTC timestamps for " + name)
        # Ordinary replays may overlap each other, but nothing else.
        if name.startswith("ordinary-"):
            overlap = end if overlap is None else max(overlap, end)
            following = cmds_after.get(name)
            if following is None or not following.startswith("ordinary-"):
                last = overlap
        else:
            last = end
        for field in ("seconds", "user_seconds", "system_seconds", "peak_rss_bytes"):
            value = row[field]
            if value is None and "recovered" in row and field in ("user_seconds", "system_seconds"):
                continue
            need(type(value) in (float, int) and math.isfinite(value) and value >= 0,
                 "missing resource accounting for " + name)
        need(row["peak_rss_bytes"] > 0 and row["seconds"] > 0, "invalid resource accounting for " + name)
        if stdin:
            need(row["stdin"] == stdin.name and row["stdin_sha256"] == streams[stdin.name], "wrong stdin " + name)
        if output:
            need(row["stdout"] == output.name and row["stdout_sha256"] == streams[output.name],
                 "wrong export output")


def self_check(spec, decls, info, inv, logs, pp, records, cmds, args, changed, whole):
    """Use actual captured evidence as the basis for negative parser tests."""
    passed = {}
    def reject(scenario, reason, fn, *parameters):
        try:
            fn(*parameters)
        except Rejected as e:
            need(reason in str(e), f"{scenario} rejected for the wrong reason: {e}")
            passed[scenario] = reason
        else:
            raise Rejected("adversarial test missed: " + scenario)
    n = spec["targets"][0]
    m = replayed(spec)
    names = project_names(args.out)
    reject("incomplete project export", "missing from the complete export", check_complete, names,
           set(names[1:]))
    reject("dependence on a compiler companion", "depends on a compiler companion", check_complete, names,
           {*names, (*names[0], "_unsafe_rec")})
    reject("companion without a checked declaration", "missing checked declaration", check_companions,
           {(("control", "_unsafe_rec"), m[0])}, {})
    small = dict(decls)
    del small[tuple(n.split("."))]
    reject("missing target", "missing theorem", required_decls, small, spec["targets"])
    reject("forbidden postulate", "forbidden or duplicate axiom", axiom_names,
           info["axioms"] + ["sorryAx"], n)
    reject("permissive plan", "plan axioms", validate_plan, dict(spec, axioms=sorted(ALLOWED | {"sorryAx"})))
    for word in ("sorry", "admit", "axiom", "unsafe", "native_decide", "Lean.ofReduceBool"):
        reject("source " + word, "forbidden source token", scan, "/- /-ok-/ -/\n" + word, "control")
    reject("empty replay", "empty or incomplete replay", check_replay, "", m)
    reject("incomplete replay", "ordinary replay", check_replay,
           logs["ordinary"].split("\n", 1)[1] if len(m) > 1 else "replaying X\n", m)
    reject("replay missing line terminator", "empty or incomplete replay", check_replay, logs["ordinary"][:-1], m)
    reject("duplicate replay", "duplicate", check_replay, logs["ordinary"]*2, m)
    reject("unexpected replay diagnostic", "unrecognized ordinary replay output", check_replay,
           logs["ordinary"]+"Error\n", m)
    reject("empty declaration log", "empty or incomplete declaration log", parse_check, "", spec)
    reject("truncated declaration log", "empty or incomplete declaration log", parse_check, logs["inventory"][:-1], spec)
    reject("empty fresh replay", "empty or incomplete replay", check_replay, "", spec["root"], True)
    if "fresh" in logs:
        reject("ordinary for fresh", "incomplete fresh replay", check_replay,
               f'replaying {spec["root"]}\n', spec["root"], True)
    reject("missing declaration record", "matched target statements", parse_check,
           "".join(row for row in logs["inventory"].splitlines(True) if not row.startswith("TARGET\t"+n+"\t")), spec)
    reject("missing axiom report", "axiom reports", parse_check,
           "".join(row for row in logs["inventory"].splitlines(True) if not row.startswith("'"+n+"' ")), spec)
    reject("no inventory footer", "missing inventory completion", parse_check,
           "".join(row for row in logs["inventory"].splitlines(True) if not row.startswith("INVENTORY ")), spec)
    reject("invalid export receipt", "incomplete export receipt", check_export_log, logs["export"][:-2], info)
    reject("empty kernel", "invalid Lean kernel result", check_kernel, "")
    reject("accepted then failed", "invalid Lean kernel result", check_kernel,
           logs["kernel"] + "Quotient post-check rejects the solution\n")
    reject("wrong Nanoda count", "invalid Nanoda count", check_nano, logs["nanoda"], inv["closure"]+1,
           pp, spec["targets"], info["axioms"])
    reject("missing Nanoda print", "incomplete Nanoda pretty print", check_nano, logs["nanoda"],
           inv["closure"], "", spec["targets"], info["axioms"])
    reject("unexpected process exit", "unexpected return code", check_records,
           [dict(records[0], exit=1), *records[1:]], cmds, args, info, changed, whole["sha256"])
    reject("incorrect output fingerprint", "SHA-256 mismatch", check_records,
           [dict(records[0], sha256="0"*64), *records[1:]], cmds, args, info, changed, whole["sha256"])
    reject("incomplete steps", "step ledger", check_records, records[:-1], cmds, args, info, changed, whole["sha256"])
    reject("mismatched hash", "SHA-256 mismatch", pin, args.out/"proof.ndjson", changed, "proof")
    return passed



def markdown(status, spec, info, inv, checks, records, mutation, denied, sessions, project, everything, whole):
    recovered = [r["step"] for r in records if "recovered" in r]
    def code(t):
        return "`"+str(t)+"`"
    body = [
        "# Local verification report",
        "",
        "**"+status+"**",
        "",
        f'Root {code(spec["root"])}. {inv["modules"]} local modules, {inv["local"]} local declarations,'
        f' {inv["occurrences"]} declaration occurrences and {len(spec["targets"])} target theorems.',
        f'Lean and Nanoda accepted the same {inv["closure"]} declarations in the proof closure.',
        f'Full export SHA-256 {code(info["sha256"])}.',
        "",
        "The generated inventory compares each target type and proof with the compiled environment",
        "up to the normalization described in AUDIT.md.",
        f"A second export contains all {project} project declarations and what they use, {everything} in total.",
        f"Lean and Nanoda accepted it. SHA-256 {code(whole['sha256'])}.",
        f"{len(replayed(spec))} of the {len(spec['modules'])} modules were also replayed against their imports,"
        " one process each.",
        "The fresh replay covers the root with its imports." if status == "PASS"
        else "**The fresh replay from an empty environment was not run.**",
        *(f"The run was interrupted and resumed after {code(s['resumed_after'])}, keeping {s['steps_kept']} recorded steps."
          for s in sessions),
        *([f"For {len(recovered)} steps, {code(recovered[0])} to {code(recovered[-1])}, the ledger row was rebuilt from"
           " the console log of the interrupted driver. CPU time is missing there."] if recovered else []),
        "",
        "## Targets",
        "",
        "| Theorem | Defining module | Axioms |",
        "|---|---|---|",
    ]
    for n in spec["targets"]:
        postulates = ", ".join(map(code, inv["target_axioms"][n])) or "none"
        body.append(f'| {code(n)} | {code(inv["target_modules"][n])} | {postulates} |')
    body += [
        "",
        "## Negative controls",
        "",
        f'Both replay checkers rejected an export with the conclusion of {code(info["wrong_type"]["target"])}'
        f' changed to {code("False")}. Mutated SHA-256 {code(mutation)}.',
        f'Nanoda rejected the original export when permission for {code(denied)} was removed.',
        f'{len(checks)} additional validator tests rejected deliberately invalid evidence or source snippets.',
        "",
        "## Recorded commands",
        "",
        "| Step | Exit | Elapsed seconds | Peak RSS bytes |",
        "|---|---:|---:|---:|",
    ]
    for r in records:
        body.append(f'| [{r["step"]}]({r["log"]}) | {r["exit"]} | {r["seconds"]:.3f} | {r["peak_rss_bytes"]} |')
    body += [
        "",
        "The three negative replay steps have deliberately nonzero exit codes.",
        "Full arguments, timings and stream hashes are recorded in [steps.jsonl](steps.jsonl).",
        "The run does not confer external acceptance, mathematical priority or a prize.",
        "",
    ]
    return "\n".join(body).encode()


def artifacts(out):
    rows = {}
    for p in out.iterdir():
        need(p.is_file() and not p.is_symlink() and p.stat().st_size > 0, "invalid evidence file " + p.name)
        if p.name not in (META, CHECKSUM):
            rows[p.name] = {"bytes":p.stat().st_size, "sha256":sha(p)}
    return rows


def review_seal(args):
    out = args.out
    claimed = sha(out/META)
    need((out/CHECKSUM).read_bytes() == f"{claimed}  {META}\n".encode(), "report SHA-256 mismatch")
    if args.expect_report_sha256:
        need(claimed == args.expect_report_sha256, "report differs from external SHA-256")
    report = read(out/META)
    need(report["artifacts"] == artifacts(out), "evidence SHA-256 or file list mismatch")
    return report


def run(args):
    spec = validate_plan(read(args.plan))
    out = args.out
    review = args.review
    need(not out.is_relative_to(args.lean_dir),
         "evidence directory must be outside Lean project")
    need(args.jobs >= 1, "invalid number of jobs")
    if review:
        original = review_seal(args)
    else:
        need(not args.expect_report_sha256, "external digest is for --review only")
        if args.resume:
            need(not (out/META).exists(), "nothing to resume: the report exists")
            for name in (META, CHECKSUM, "export.json", "inventory.json", "complete.json", "axioms.json", "controls.json", "REPORT.md"):
                (out/name).unlink(missing_ok=True)
        out.mkdir(parents=True, exist_ok=args.resume)
    tool, env = paths(args)
    tools = {n:sha(tool/n) for n in TOOL_NAMES}
    inputs = inventory(args.lean_dir, spec)
    fixed = prepare(args, spec, inputs, tools, env)
    code_pins = {f.name: sha(f) for f in (Path(__file__).resolve(), TEMPLATE)}
    for name, blob in fixed.items():
        if not review and not args.resume:
            with (out / name).open("xb") as f:
                f.write(blob)
        pin(out/name, digest(blob), name)
    cmds = commands(tool, out, spec, args.skip_fresh)
    session = ProcessLog(args.lean_dir, out, env)
    if args.resume:
        need(not review, "--resume and --review exclude each other")
        session.resume(cmds)
    done = session.kept
    logs = {}
    def execute(name):
        if review:
            result = (out / (name+".log")).read_text(encoding="utf-8")
        else:
            result = session.run(name, *cmds[name])
        logs[name] = result
        return result

    def milestone(name):
        """Called once the result of a step has been validated."""
        if args.pause_after == name:
            raise Paused(name)

    check_version(execute("version"))
    source, reduced = out/"proof.ndjson", out/"selected.ndjson"
    receipt = execute("export")
    if "inventory" not in done and args.resume:
        reduced.unlink(missing_ok=True)
    decls, info = export_info(source, spec["targets"], None if review or "inventory" in done else reduced)
    check_export_log(receipt, info)
    pin(reduced, info["selected_sha256"], "selected expressions")
    inv = check_inventory(out, spec, execute("inventory"), decls, info)
    pin(source, info["sha256"], "kernel input")
    check_kernel(execute("kernel"))
    if not review and "nanoda" not in done:
        (out/"nanoda.pp").unlink(missing_ok=True)
        (out/"nanoda.pp").touch(exist_ok=False)
    nano = execute("nanoda")
    pp = (out/"nanoda.pp").read_text(encoding="utf-8")
    check_nano(nano, inv["closure"], pp, spec["targets"], info["axioms"])

    denied = "propext" if "propext" in info["axioms"] else info["axioms"][0]
    disallow = nano_config(out, denied=denied)
    if not review and "deny-axiom" not in done:
        (out/"denied.json").unlink(missing_ok=True)
        write(out/"denied.json", disallow)
    pin(out/"denied.json", digest(payload(disallow)), "denied configuration")
    check_bad_nano(execute("deny-axiom"), denied)
    changed = out/"wrong-type.ndjson"
    control = info["wrong_type"]
    kept = review or "changed-nanoda" in done
    if kept:
        altered_sha = mutate_type(source, None, control)
        changed.unlink(missing_ok=True)
    else:
        changed.unlink(missing_ok=True)
        with changed.open("xb") as f:
            altered_sha = mutate_type(source, f, control)
        pin(changed, altered_sha, "altered input")
    need(altered_sha != info["sha256"], "negative export failed to change")
    check_kernel(execute("changed-kernel"), control["target"])
    check_bad_nano(execute("changed-nanoda"))
    if not kept:
        pin(changed, altered_sha, "altered input after replay")
        changed.unlink()
    milestone("changed-nanoda")
    # Every declaration of the project, whether or not a headline theorem uses it, is checked from
    # an empty environment by both kernels.
    name_all(cmds, out)
    receipt = execute("complete-export")
    complete = out/"complete.ndjson"
    everything, whole = export_info(complete, spec["targets"])
    check_export_log(receipt, whole, complete.name)
    names = project_names(out)
    check_complete(names, everything)
    need(set(decls) <= set(everything), "the complete export omits part of the headline closure")
    check_kernel(execute("complete-kernel"))
    need(execute("complete-nanoda") == f"Checked {len(everything)} declarations with no errors\n",
         "invalid Nanoda count for the complete export")
    milestone("complete-nanoda")
    # Run the long phase only after the proof streams and negative controls
    # have succeeded. Each module has its own process.
    if not args.skip_fresh:
        check_replay(execute("fresh"), spec["root"], fresh=True)
        milestone("fresh")
    tags = [tag for tag in cmds if tag.startswith("ordinary-")]
    if review:
        ordinary = [execute(tag) for tag in tags]
    else:
        ordinary = session.run_many([(tag, cmds[tag]) for tag in tags], args.jobs)
        logs.update(zip(tags, ordinary))
    for tag, text in zip(tags, ordinary):
        check_replay(text, [cmds[tag][0][-1].replace("«", "").replace("»", "")])
    leaves = replayed(spec)
    logs["ordinary"] = "".join(ordinary)
    check_replay(logs["ordinary"], leaves)
    records = [json.loads(s, object_pairs_hook=unique) for s in lines(out/"steps.jsonl")]
    check_records(records, cmds, args, info, altered_sha, whole["sha256"])
    if not review:
        need(records == session.entries, "step ledger changed during run")
    checks = self_check(spec, decls, info, inv, logs, pp, records, cmds, args, altered_sha, whole)
    pauses = out/"sessions.jsonl"
    sessions = [json.loads(s) for s in lines(pauses)] if pauses.exists() else []
    status = "PASS_WITHOUT_FRESH" if args.skip_fresh else "PASS"
    details = {
        "export.json": payload(info),
        "inventory.json": payload(inv),
        "complete.json": payload(dict(project_declarations=len(names), declarations=len(everything),
                                      bytes=whole["bytes"], sha256=whole["sha256"], axioms=whole["axioms"])),
        "axioms.json": payload(inv["target_axioms"]),
        "controls.json": payload(dict(denied=denied, changed=control, mutated_sha256=altered_sha,
                                      parser_rejections=checks)),
        "REPORT.md": markdown(status, spec, info, inv, checks, records, altered_sha, denied, sessions, len(names), len(everything), whole),
    }
    for name, data in details.items():
        if not review:
            with (out/name).open("xb") as f:
                f.write(data)
        pin(out/name, digest(data), name)
    for name, data in fixed.items():
        pin(out/name, digest(data), name)
    pin(source, info["sha256"], "proof after replay")
    pin(reduced, info["selected_sha256"], "selected expressions after replay")
    if not review:
        need(inputs == inventory(args.lean_dir, spec), "Lean inputs changed during run")
        for n in TOOL_NAMES:
            pin(tool/n, tools[n], n)
        for p in (Path(__file__).resolve(), TEMPLATE):
            pin(p, code_pins[p.name], p.name)
        pin(args.plan, digest(fixed["plan.json"]), "plan")
    files = artifacts(out)
    expected = set(fixed) | set(details) | {k+".log" for k in cmds} | {
        "steps.jsonl", "proof.ndjson", "complete.ndjson", "selected.ndjson", "nanoda.pp", "denied.json", "local.tsv", "closure.tsv"}
    if sessions:
        expected.add(pauses.name)
    exact(files, expected, "evidence files")
    report = dict(format=1, status=status, root=spec["root"], modules=inv["modules"],
                  targets=spec["targets"], closure=inv["closure"], target_axioms=inv["target_axioms"],
                  steps=list(cmds), started=records[0]["started"], finished=records[-1]["finished"],
                  verification_code=code_pins, toolchain=TOOLCHAIN, artifacts=files)
    if review:
        need(original == report, "report does not match reconstructed evidence")
    else:
        write(out/META, report)
        with (out/CHECKSUM).open("xb") as f:
            f.write(f"{sha(out/META)}  {META}\n".encode())
    print("REVIEW" if review else "AUDIT", status, sha(out/META), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", required=True, type=Path, help="already built Lean project")
    parser.add_argument("--plan", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path, help="new directory outside Lean sources")
    parser.add_argument("--bin-dir", type=Path, help="Lean 4.36.0 bin directory")
    parser.add_argument("--packages", type=Path, help="default is LEAN_DIR/.lake/packages")
    parser.add_argument("--jobs", type=int, default=1, help="parallel ordinary module replays")
    parser.add_argument("--skip-fresh", action="store_true",
                        help="omit the replay from an empty environment; the status says so")
    parser.add_argument("--pause-after", choices=["changed-nanoda", "complete-nanoda", "fresh"],
                        help="stop with exit code 0 after this step; continue with --resume")
    parser.add_argument("--resume", action="store_true",
                        help="continue an interrupted run in --out; inputs must be unchanged")
    parser.add_argument("--review", action="store_true", help="validate logs and fingerprints without replay")
    parser.add_argument("--expect-report-sha256", help="externally retained lowercase report digest on review")
    args = parser.parse_args()
    args.lean_dir, args.plan, args.out = args.lean_dir.resolve(), args.plan.resolve(), args.out.resolve()
    try:
        need(sys.version_info >= (3, 11) and sys.platform in ("linux", "darwin"), "requires Python 3.11+ on Linux or macOS")
        run(args)
    except Paused as step:
        print("AUDIT PAUSED after", step, flush=True)
    except (ValueError, KeyError, TypeError, IndexError, OSError, subprocess.SubprocessError) as e:
        print("REJECTED", str(e), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

