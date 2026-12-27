#!/usr/bin/env python3
"""Accept or refuse the result of verify.sh as a complete run from a clean copy. Python 3.11+.

    python3 -I -B checks/accept.py --out DIR --log FILE [--mode full|quick]
    python3 -I -B checks/accept.py --self-test --out DIR --log FILE [--mode full|quick]

DIR is the output directory of verify.sh, with all its files, and FILE a copy of its terminal output. verify.sh stops
at the first failure. This script does not rely on that. It reads the results again and requires every step of the
mode, with the expected exit codes and numbers. It computes the hashes of the Lean sources of this copy, of the logs, of
the table of declarations and of all files of the audit, and compares them with those in the results. The dependencies,
the plan and the scripts of the audit must be those of this copy. A run with
--reuse-build or --no-fresh is refused, whatever it prints.
With --self-test each requirement is violated once in a copy of the results, and every copy must be refused.
"""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Numbers of negative controls. A change of the controls has to be repeated here.
CONTROLS, TAMPER, VALIDATOR = 37, 16, 33
MUST_PASS = ("version", "export", "inventory", "kernel", "nanoda", "complete-export", "complete-kernel", "complete-nanoda", "fresh")
MUST_FAIL = {"deny-axiom": 1, "changed-kernel": 1, "changed-nanoda": 101}


class Refused(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Refused(why)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        while block := f.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def inventory(project):
    """The hash that verify.sh prints for the Lean sources."""
    found = {}
    for base, folders, names in os.walk(project):
        folders[:] = [d for d in folders if d not in {".lake", ".git"}]
        for p in (Path(base) / n for n in names if n.endswith(".lean")):
            found[".".join(p.relative_to(project).with_suffix("").parts)] = p
    return hashlib.sha256("".join(f"{sha(p)}  {m}\n" for m, p in sorted(found.items())).encode()).hexdigest()


def read_files(out):
    """What is really there: sources, logs, table, and the files and the ledger of the audit."""
    files = {p.name: sha(p) for p in out.iterdir() if p.is_file()}
    pins = json.loads((ROOT / "checks/pins.json").read_text(encoding="utf-8"))["packages"]
    found = dict(sources=inventory(ROOT / "lean"), packages=pins, files=files, audit=None, listed=None, report=None,
                 seal=None, used=None, here=None, ledger=[])
    audit = out / "audit"
    if (audit / "report.json").is_file():
        found["audit"] = {p.name: dict(bytes=p.stat().st_size, sha256=sha(p)) for p in audit.iterdir()
                          if p.name not in ("report.json", "report.sha256")}
        read = lambda p: json.loads(p.read_text(encoding="utf-8"))
        report, seal = read(audit / "report.json"), audit / "report.sha256"
        found["report"], found["listed"] = sha(audit / "report.json"), report["artifacts"]
        found["seal"] = seal.read_text(encoding="utf-8") if seal.is_file() else None
        found["used"] = [report["verification_code"], read(audit / "plan.json"), read(audit / "inputs.json")["pins"]]
        found["here"] = [{n: sha(ROOT / "checks" / n) for n in ("audit.py", "Inventory.lean.in")}, read(ROOT / "tiers/core.plan.json"),
                         {n: sha(ROOT / "lean" / n) for n in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}]
        rows = map(json.loads, (audit / "steps.jsonl").read_text(encoding="utf-8").splitlines())
        found["ledger"] = [(r["step"], r["exit"]) for r in rows]
    return found


def accept(s, log, mode, tier, plan, found):
    def recorded(row):
        need(row.get("log") and found["files"].get(row["log"]) == row["log_sha256"], f"hash of {row.get('log')}")

    last = [x for x in log.splitlines() if x.startswith("VERIFICATION OK")]
    fresh = 1 if mode == "full" else 0
    need(len(last) == 1 and re.fullmatch(rf"VERIFICATION OK tier=core mode={mode} fresh={fresh} logs=.+", last[0]),
         "last line of verify.sh")
    n = len(plan["modules"])
    need(s["sources"] and s["sources"]["modules"] == n, "sources")
    need(s["sources"]["inventory_sha256"] == found["sources"], "the results belong to other Lean sources")
    need(s["sources"]["packages"] == found["packages"], "the results belong to other dependencies")
    need(s["statement"] and len(s["statement"]) == len(tier["statement"]["textual"]), "statement text")
    b = s["build"]
    need(b and not b.get("from_recorded_log") and b.get("exit") == 0, "build from source in this run")
    need(b["modules_built"] == n and b["modules_replayed"] == 0, "modules built")
    need(set(b["warnings"]) <= set(tier["allowed_warnings"]), "warnings")
    recorded(b)
    d = s["declarations"]
    need(d and d["exit"] == 0 and d["declarations"] > 0, "declarations")
    recorded(d)
    need(found["files"].get("declarations.tsv") == d["table_sha256"], "hash of the table of declarations")
    used = {a for k in d["axiom_sets"] if k != "none" for a in k.split(", ")}
    need(used <= AXIOMS and sum(d["axiom_sets"].values()) == d["declarations"], "axioms of the declarations")
    br = s["bridge"]
    wanted = len(tier["statement"]["lean"]["theorems"]) + len(tier["statement"]["lean"].get("refuted_under_ch", {}))
    need(br and br["exit"] == 0 and len(br["statements"]) == wanted, "statement bridge")
    recorded(br)
    if mode != "full":
        return
    a = s["audit"]
    need(a and a["status"] == "PASS" and a["targets"] == len(plan["targets"]), "exports")
    need(a["report_sha256"] == found["report"], "hash of the audit report")
    need(found["seal"] == f"{found['report']}  report.json\n", "report.sha256")
    need(found["audit"] and found["audit"] == found["listed"], "files of the audit")
    need(found["used"] == found["here"], "the audit used another plan, other scripts or other dependencies")
    need(set(a["steps"]) == {*MUST_PASS, *MUST_FAIL}, "list of steps")
    for step in MUST_PASS:
        need(a["steps"][step]["exit"] == 0, step)
    for step, code in MUST_FAIL.items():
        need(a["steps"][step]["exit"] == code, step)
    ledger = {k: e for k, e in found["ledger"] if not k.startswith("ordinary-")}
    need(ledger == {k: v["exit"] for k, v in a["steps"].items()}, "ledger of the audit")
    replays = [e for k, e in found["ledger"] if k.startswith("ordinary-")]
    need(set(a["axioms"]) <= AXIOMS and set(a["complete"]["axioms"]) <= AXIOMS, "axioms of the exports")
    need(a["complete"]["project_declarations"] == d["distinct_names"] - d["kinds"].get("compiler", 0), "complete export")
    need(a["modules_replayed_alone"] == len(plan["replay"]) and replays == [0] * len(plan["replay"]), "module replays")
    need(len(a["negative_checks"]) == VALIDATOR, "tests of the validator")
    k = s["kernels"]
    need(k and [Path(x["log"]).stem for x in k] == tier["extra_kernels"] and all(x["exit"] == 0 for x in k), "further checkers")
    need(all(x["export_sha256"] == a["export_sha256"] for x in k), "export read by the further checkers")
    for x in k:
        recorded(x)
    for key, count in (("controls", CONTROLS), ("tamper", TAMPER)):
        need(s[key] and s[key]["rejections"] == count and len(s[key]["controls"]) == count, key)
    need(s["controls"]["export_tested"], "controls on the export")


def violations(mode):
    """(name, change) for the results, for the terminal output and for the files."""
    def put(value, *path):
        def change(s):
            for p in path[:-1]:
                s = s[p]
            s[path[-1]] = value
        return change
    data = [("no sources", put(None, "sources")), ("fewer modules", put(1, "sources", "modules")), ("no build", put(None, "build")), ("recorded build", put(True, "build", "from_recorded_log")),
            ("failed build", put(1, "build", "exit")), ("replayed module", put(1, "build", "modules_replayed")),
            ("missing module", put(1, "build", "modules_built")), ("unknown warning", put({"other": 1}, "build", "warnings")),
            ("no declarations", put(None, "declarations")), ("another axiom", put({"sorryAx": 5010}, "declarations", "axiom_sets")),
            ("no bridge", put(None, "bridge")), ("missing statement", put([], "bridge", "statements")),
            ("no statement text", put([], "statement"))]
    text = [("no last line", lambda t: t.replace("VERIFICATION OK", "")), ("other mode", lambda t: t.replace(f"mode={mode} ", "mode=other ")),
            ("line twice", lambda t: t + "\nVERIFICATION OK tier=core")]
    files = [("other Lean sources", put("0" * 64, "sources")), ("other dependencies", put({}, "packages")), ("other table", put("0" * 64, "files", "declarations.tsv")),
             ("no table", lambda f: f["files"].pop("declarations.tsv"))]
    files += [("other " + x, put("0" * 64, "files", x)) for x in ("build.log", "declarations.log", "bridge.log")]
    if mode == "full":
        data += [("no audit", put(None, "audit")), ("status", put("FAIL", "audit", "status")), ("fewer theorems", put(1, "audit", "targets")),
                 ("other report", put("0" * 64, "audit", "report_sha256")), ("extra axiom in the export", put(["sorryAx"], "audit", "axioms")),
                 ("incomplete export", put(1, "audit", "complete", "project_declarations")),
                 ("fewer replays", put(0, "audit", "modules_replayed_alone")),
                 ("no validator tests", put([], "audit", "negative_checks")),
                 ("no further checker", put(None, "kernels")), ("further checker failed", put(1, "kernels", 0, "exit")),
                 ("further checker on another file", put("0" * 64, "kernels", 0, "export_sha256")),
                 ("fewer controls", put(CONTROLS - 1, "controls", "rejections")), ("no controls", put(None, "controls")),
                 ("fewer altered files", put(TAMPER - 1, "tamper", "rejections")), ("no altered files", put(None, "tamper")),
                 ("export not tested", put(False, "controls", "export_tested"))]
        data += [("failed " + x, put(1, "audit", "steps", x, "exit")) for x in MUST_PASS]
        data += [("accepted " + x, put(0, "audit", "steps", x, "exit")) for x in MUST_FAIL]
        data += [("missing " + x, lambda s, x=x: s["audit"]["steps"].pop(x)) for x in (*MUST_PASS, *MUST_FAIL)]
        text += [("no fresh replay", lambda t: t.replace("fresh=1", "fresh=0"))]
        files += [("other report file", put("0" * 64, "report")), ("other report.sha256", put("", "seal")),
                  ("other scripts", put({}, "used", 0)), ("other plan", put({}, "used", 1)), ("other pins", put({}, "used", 2)), ("other log of a further checker", put("0" * 64, "files", "con-ron.log")),
                  ("other kernel log", put("0" * 64, "audit", "kernel.log", "sha256")), ("other complete export", put(1, "audit", "complete.ndjson", "bytes")),
                  ("no log of the fresh replay", lambda f: f["audit"].pop("fresh.log")), ("additional file", put({}, "audit", "x.log")),
                  ("failed step in the ledger", lambda f: f["ledger"].append(("fresh", 1))),
                  ("failed module replay", lambda f: f["ledger"].append(("ordinary-0001", 139)))]
    return data, text, files


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--log", type=Path, required=True)
    p.add_argument("--mode", choices=("full", "quick"), default="full")
    p.add_argument("--self-test", action="store_true")
    a = p.parse_args()
    tier, plan = (json.loads((ROOT / f"tiers/core{x}.json").read_text(encoding="utf-8")) for x in ("", ".plan"))
    s, log = json.loads((a.out / "summary.json").read_text(encoding="utf-8")), a.log.read_text(encoding="utf-8")
    found = read_files(a.out)
    try:
        accept(s, log, a.mode, tier, plan, found)
    except Refused as e:
        print(f"REFUSED: {e}", file=sys.stderr)
        return 1
    if a.self_test:
        def changed(x, change):
            x = copy.deepcopy(x)
            change(x)
            return x
        data, text, files = violations(a.mode)
        cases = [(name, changed(s, change), log, found) for name, change in data]
        cases += [(name, s, change(log), found) for name, change in text]
        cases += [(name, s, log, changed(found, change)) for name, change in files]
        for name, c, t, f in cases:
            try:
                accept(c, t, a.mode, tier, plan, f)
            except Refused as e:
                print(f"REFUSED AS EXPECTED {name}: {e}")
            else:
                print(f"NOT REFUSED: {name}", file=sys.stderr)
                return 1
        print(f"SELF-TEST OK {len(cases)} refusals")
    d = s["declarations"]
    print(f"RESULT ACCEPTED mode={a.mode} modules={len(plan['modules'])} declarations={d['declarations']} "
          f"theorems={d['kinds']['theorem']} headline={len(plan['targets'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
