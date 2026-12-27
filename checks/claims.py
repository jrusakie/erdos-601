#!/usr/bin/env python3
"""Check the names in CLAIMS.md against the Lean sources and the recorded table of declarations.

    python3 -I -B checks/claims.py [CLAIMS.md] [LEAN_DIR ...]

Every table row must have five cells: statement, hypotheses, Lean theorem, file, coverage. Every Lean name must be declared in one
of the files of its row. Names are compared with their namespaces, and the prefixes `RaylessOrdinals.` and `Interna.` may be omitted.
If evidence/core/declarations.tsv is present, the name must also occur there for the module of the file, with no axioms other
than the three standard ones. This compares names only. Whether the statements agree is for the reader. Exit code 0 if there is no problem.
"""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
claims = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parent / "CLAIMS.md"
roots = [Path(p) for p in sys.argv[2:]] or [here.parent / "lean"]
recorded = here.parent / "evidence/core/declarations.tsv"
COVERAGE = re.compile(r"(full in models|full|partial|paper only|addition)\b")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
OPEN = re.compile(r"^\s*(namespace|(?:noncomputable\s+)?section|mutual)\b\s*([\w.']*)")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|def|abbrev|structure|class|inductive|lemma|instance)\s+([\w.']+)")


def declared(text):
    """Full names of the declarations of a file."""
    names, stack = set(), []
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        if m := OPEN.match(line):
            stack.append(m[2] if m[1] == "namespace" else "")
        elif re.match(r"^\s*end\b\s*[\w.']*\s*$", line) and stack:
            stack.pop()
        elif m := DECL.match(line):
            names.add(".".join([s for s in stack if s] + [m[1]]))
    return names


table = {}
if recorded.is_file():
    for row in recorded.read_text(encoding="utf-8").splitlines():
        cells = row.split("\t")
        if len(cells) == 4:
            table[cells[0], cells[1]] = set(filter(None, cells[3].split(", ")))

bad = checked = paper_only = 0
for number, line in enumerate(claims.read_text(encoding="utf-8").splitlines(), 1):
    if not line.startswith("|"):
        continue
    cells = [c.strip() for c in re.split(r"(?<!\\)\|", line.strip())[1:-1]]
    if len(cells) != 5:
        print(f"line {number}: {len(cells)} cells instead of 5")
        bad += 1
        continue
    if cells[3] == "File" or set(cells[0]) <= set("-: "):
        continue
    if not cells[1] or not COVERAGE.match(cells[4]) or (cells[2] == "Paper only") != cells[4].startswith("paper only"):
        print(f"line {number}: hypotheses or coverage missing or inconsistent")
        bad += 1
    if cells[2] == "Paper only":
        paper_only += 1
        continue
    names = re.findall(r"`([^`]+)`", cells[2])
    files = [f for f in re.findall(r"`([^`]+)`", cells[3]) if f.endswith(".lean")]
    if not names or not files:
        print(f"line {number}: no theorem or no file")
        bad += 1
        continue
    known = {}
    for f in files:
        found = [r / f for r in roots if (r / f).is_file()]
        if not found:
            print(f"line {number}: file not found: {f}")
            bad += 1
        else:
            known |= {n: f[:-5].replace("/", ".") for n in declared(found[0].read_text(encoding="utf-8"))}
    for name in names:
        checked += 1
        full = [n for n in (name, "RaylessOrdinals." + name, "Interna." + name) if n in known]
        if not full:
            print(f"line {number}: {name} is not declared in {', '.join(files)}")
            bad += 1
        elif table and not table.get((known[full[0]], full[0]), {"missing"}) <= STANDARD:
            print(f"line {number}: {full[0]} is not in the recorded table of declarations, or uses another axiom")
            bad += 1
print(f"{checked} names checked, {paper_only} rows without a formal counterpart, "
      f"recorded table {'used' if table else 'not present'}, {bad} problems")
sys.exit(bool(bad) or not checked)
