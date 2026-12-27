# Reproducing the Lean verification

This file describes the state at the publication of version 2.0. Nothing in it is an estimate.

| | |
|---|---|
| Repository | <https://github.com/jrusakie/erdos-601> |
| Runs of the public workflow | Made after publication, so this file cannot contain their results. They are listed at <https://github.com/jrusakie/erdos-601/actions/workflows/lean.yml>. The report of a full run that passed is attached to the release of the version |
| Local run | PASS, 27 December 2026, one uninterrupted full run from a clean copy, see [below](#recorded-run) |
| Runs on other machines before publication | None |

## Contents

`lean/` is one Lake project. Its root `lean/Erdos601.lean` imports two parts.

- `RaylessOrdinals` proves the theorems about ordinals and graphs. The definitions used in the theorems of Table 1 of the
  paper are in `RaylessOrdinals/Basic.lean`, except `rankOf` in `RaylessOrdinals/SuccessorAux.lean` and `expansionCost` in
  `RaylessOrdinals/Thinning.lean`, and those of the criterion, `Evades` and `Predictable` in `RaylessOrdinals/Evasion.lean`,
  `UniversalFamily` in `RaylessOrdinals/UniversalFamily.lean` and `Dominated` in `RaylessOrdinals/Clocks.lean`. The auxiliary lemmas in `CLAIMS.md` use further definitions, see the table in `AUDIT.md`.
  `RaylessOrdinals/OfficialStatement.lean` repeats the predicate and statements of Formal Conjectures, gives the answer `erdos_601.answer` and proves `erdos_601` with it.
- `Interna` proves the consistency statements about two sentences of set theory, defined in
  `Interna/Sentencias.lean`. `Interna/Fidelidad.lean` proves that these sentences, read in Mathlib's universe of
  sets, are `RaylessOrdinals.Universal` and the existence of a cardinal with `RaylessOrdinals.ErdosRelation`.
  This part uses the framework in `OAI`, `Puente`, `Positiva` and `Erdos1176`. See `NOTICE`.

Only modules imported by the root are distributed. `tiers/core.json` holds the configuration of the checks and
`tiers/core.plan.json` lists every module and headline theorem.

## Running it

Requirements: Linux or macOS, Python 3.11 or newer, git, elan, and network access for the Lean toolchain and the
official Mathlib cache.

```sh
bash verify.sh --sources    # hashes, pins, module list, source screen, statement text
bash verify.sh --quick      # the above, build from source, axioms of every declaration, statement bridge
bash verify.sh --full       # the above, exports with two kernels, negative controls, replays
```

A successful full run ends with exit code 0 and the line `VERIFICATION OK tier=core mode=full fresh=1`. Runs with `--reuse-build` or
`--no-fresh` leave out part of the procedure and do not count as full runs from a clean copy. The script refuses to start if the project already
has a build directory. `--jobs N` sets the number of parallel Lean processes in the build and in the module
replays. The default is 1. In the recorded run the largest process of the build reached 5.9 GB of resident memory, and steps that run
alone reached 5.7 GB. These numbers include mapped Mathlib files that processes share. On a machine with 16 GB use at most `--jobs 2`.

The whole sequence from a new copy, with the terminal output kept in a file outside the copy:

```sh
bash verify.sh --sources
python3 -I -B checks/claims.py
bash verify.sh --full --jobs 2 --out ../out 2>&1 | tee ../verify.log
grep -Fq 'VERIFICATION OK tier=core mode=full fresh=1' ../verify.log
python3 -I -B checks/accept.py --self-test --out ../out --log ../verify.log
```

`checks/accept.py` reads the results again and requires every step with its exit code and the number of controls. It computes the hashes of the Lean
sources of this copy, of the logs of the build, the declarations, the statement bridge and `con-ron`, of the table of declarations, and of all files in `audit/`, and compares them
with the hashes in the results. The commits of the dependencies, the plan and the scripts used by the audit must be those of this copy.
So it needs the complete output directory. With `--self-test` it also has to refuse altered copies of these results.

## The workflow

`.github/workflows/lean.yml` starts only by hand, on `ubuntu-24.04`, with read access to the contents and with actions fixed by commit. For the full run set
`full` to true and `target_ref` to the 40-character hash of the commit. The workflow then

- stops if the hash is missing or differs from the commit that was checked out, and records the commit that contains the workflow file,
- requires, before any download, that there is no `.lake`, `.dev`, `.olean`, `.ilean` or exported file and no Mathlib cache,
- compares `lean/spec/601.lean.txt` byte by byte with the file in the repository of Formal Conjectures at the pinned commit,
- downloads the toolchain and the official Mathlib cache, and no other cache (`use-github-cache: "false"`, `use-mathlib-cache: "true"`),
- requires that `lean/.lake/build` does not exist, runs `verify.sh --full --jobs 2` and then `checks/accept.py --self-test`.

The full run is meant for a public repository, where GitHub gives `ubuntu-24.04` 4 processors and 16 GB of memory. In a private repository the
same label gives 2 processors and 8 GB, which has not been tested. Version 1.0 passed the full run of this workflow
([run 52036940357](https://github.com/jrusakie/erdos-601/actions/runs/52036940357)). Version 2.0 had not been run there before its publication. The hash of an export may differ from the recorded one there, and the workflow does not require equality.

GitHub deletes the logs and the uploaded report after some time. A run that is cited should therefore be kept outside the page of the run, with its number, attempt and commit,
as a file of the release or in `evidence/` in a later commit.

## Compiling the paper

The distributed PDF was made from `paper/` with Tectonic 0.17.0, without other files:

```sh
mkdir -p ../paper-build
(cd paper && SOURCE_DATE_EPOCH=1798329600 tectonic -X compile main.tex --outdir ../../paper-build)
cmp ../paper-build/main.pdf paper/601.pdf
```

`SOURCE_DATE_EPOCH` fixes the date in the file, 27 December 2026. Two compilations in different directories on the author's computer gave identical
files. Tectonic uses the XeTeX engine and downloads the packages it needs. Other TeX systems have not been tried.

## Versions

| Component | Version |
|---|---|
| Lean | 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Other packages | commits in `checks/pins.json`, equal to those in `lean/lake-manifest.json` |
| Formal Conjectures, `601.lean` | commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`, SHA-256 `954a766a6773167982821c721563a3e356e21ce57662de270957564b8a92495b` |
| `openai/math` | commit `d8a83e95f2784780115951f4e26343f0de305676` |

`leanchecker`, `leanexport`, `nanoda_bin` and `con-ron` are the programs included in the Lean 4.36.0 release.

## What is checked

1. **Sources.** `SHA256SUMS` lists every distributed file. Extra, missing or altered files are rejected, and so are
   local paths. Directories named `.git`, `.lake` and `__pycache__` and files named `.DS_Store` are not examined. A new copy must not
   contain them. Dependency revisions must equal the pins in the lakefile, the manifest and the checked-out trees.
   A lexical screen rejects `sorry`, `admit`, `axiom`, `native_decide` and similar tokens. The only exception is
   the token `macro` in four modules named in `tiers/core.json`, where it abbreviates sequences of tactics.
2. **Statement.** The predicate and the statements of `erdos_601` and of two of its variants must coincide, up to white space, with the unmodified Formal
   Conjectures file in `lean/spec/`, where the answer of `erdos_601` is `erdos_601.answer`. Lean then elaborates the official text and closes it with theorems of the
   project.
3. **Build.** Every project module must be compiled in this run. The log may contain only the classes of warnings
   listed in `tiers/core.json`. Lean's notice about the module system prevents the use of `lake build --wfail`.
4. **Axioms.** The transitive axioms of every declaration of the project, not only of the headline theorems, must
   be among `propext`, `Classical.choice` and `Quot.sound`. The count is one row per module and name. Lean
   generates the lemmas `congr_simp` of `Interna.cap`, `Interna.sdif` and `Interna.sect` in two modules each, so
   there are three distinct names fewer than rows.
5. **Headline export.** `leanexport` writes the proofs of the headline theorems. `leanchecker` and Nanoda must
   accept the same file from an empty environment, and Nanoda must report the number of declarations obtained
   independently from the compiled environment.
6. **Negative controls.** Altered inputs must be refused for the stated reason.
   - Statements and proofs, for both parts of the project: changed conclusion, removed hypothesis, exchanged
     quantifiers, wrong argument, altered sentence, `sorry`, additional axiom, `native_decide`, missing theorem.
   - Dependencies and exports: altered dependency commit, truncated export, conclusion replaced by `False` in the
     export, `propext` removed from the permitted axioms.
   - Logs: empty, truncated or altered logs of the build, the declaration audit, the kernels and the replays.
   - Distribution: altered byte, altered line of `SHA256SUMS`, missing file, extra file, each given to
     `verify.sh --sources` in a copy.
7. **Complete export.** A second file contains every declaration of the project, except the functions generated by the
   compiler, and everything it uses, whether or not a headline theorem depends on it. Both kernels must accept it from an empty environment.
8. **Fresh replay.** `leanchecker --fresh Erdos601` replays the root with all its imports, Mathlib included, from
   an empty environment.
9. **Module replays.** `leanchecker` replays the modules listed under `replay` in the plan against their imports,
   one process per module. The other modules are not replayed one by one. Their declarations are covered by
   items 7 and 8.
10. **Further checker.** `con-ron` checks the headline export.

Items 7 and 8 are the decisive checks for the project as a whole. `checks/AUDIT.md` describes items 5, 7, 8 and 9
in detail.

## Recorded run

Status `PASS`. This is **one uninterrupted run** of `verify.sh --full` on a new copy of the distribution, on 27 December 2026. The copy had no compiled file of the
project. The objects of Mathlib and the other packages had been downloaded before from the official cache with `lake exe cache get`, and were copied into it.

| Command | Time (CET) | Exit | Wall time (s) |
|---|---|---|---|
| `verify.sh --full --jobs 5` | 27 December, 04:59:13 to 06:39:23 | 0 | 6,010 |

All 180 modules were built from source in this run. `checks/accept.py --self-test` accepts its results. The inventory of the Lean sources has the SHA-256
`6b00b655da9661d6c1c02927c5b1dec773ce0cee213f6c58602ce529b132fb68`, and the table of declarations `219cd67c6f0cab73867fcd6951b0382fd5db470d6ddc7090ceb09451cacb6db4`.

### Numbers

| Quantity | Value |
|---|---|
| Modules, lines of Lean | 180, 37,225 |
| Declarations | 5,377 rows, 5,374 distinct names |
| Theorems among them | 3,632 rows, 3,629 distinct names |
| Headline theorems | 459 |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Warnings in the build | 104: 52 unused section variables, 31 unused variables, 14 notices about the module system, 7 unused `simp` arguments |
| Headline export | 17,407 declarations, 143,977,783 bytes, SHA-256 `8cda476392ccd36cb514009074a082a5c29431ef567d7afb4816a9b17927f09b` |
| Complete export | 19,129 declarations, 5,331 of them from the project, 165,748,713 bytes, SHA-256 `fa227017f3640bd4fd32b9397a25fe9aa666253cd490dc6d8adb6a90c85d2501` |
| Negative controls refused | 37 on statements, proofs, axioms, pins and exports, 16 on logs and files, 3 runs of a kernel on an altered export or with a smaller set of axioms, 33 tests of the validator of the exports and replays. None was accepted |

How the declarations are counted:

- A *row* is a pair of a module and a declaration name. Lean generates the lemma `congr_simp` of `Interna.cap`, `Interna.sdif` and `Interna.sect`
  in more than one module. So there are 3 names fewer than rows.
- 43 rows are functions generated by the compiler, which are not checked by the kernel and on which no checked declaration depends. The complete export
  contains the other 5,331 names.
- The two exports also contain everything on which the exported declarations depend, in Lean and Mathlib. This gives the numbers 17,407 and 19,129.
- `con-ron` reports 16,299 accepted declarations for the headline export. It counts by its own rules, so that this number is not
  comparable with 17,407.

### Steps

Machine: Apple M5 Pro, 15 cores, 24 GB of memory, macOS 27.2.1. Other programs ran at the same time, so the times are upper bounds for this machine.
The memory is the largest resident set of one process, as reported by the system. It includes mapped Mathlib files that processes share.

| Step | Exit | Wall time (s) | Largest process (GB) |
|---|---|---|---|
| clean build (lake build, 5 jobs) | 0 | 2,482.9 | 5.91 |
| axioms of every declaration | 0 | 76.4 | 4.49 |
| statement bridge | 0 | 12.4 | 5.75 |
| headline export (leanexport) | 0 | 26.0 | 5.43 |
| inventory of the compiled environment | 0 | 81.0 | 3.68 |
| headline export, leanchecker | 0 | 24.7 | 1.12 |
| headline export, Nanoda | 0 | 11.3 | 1.26 |
| propext not permitted, Nanoda (must fail) | 1 | 0.0 | 0.00 |
| altered conclusion, leanchecker (must fail) | 1 | 24.0 | 1.11 |
| altered conclusion, Nanoda (must fail) | 101 | 6.8 | 1.36 |
| complete export (leanexport) | 0 | 106.3 | 3.56 |
| complete export, leanchecker | 0 | 31.4 | 1.10 |
| complete export, Nanoda | 0 | 15.2 | 1.25 |
| `leanchecker --fresh Erdos601` | 0 | 1,930.5 | 4.82 |
| leanchecker RaylessOrdinals.Main | 0 | 35.9 | 4.89 |
| leanchecker RaylessOrdinals.Successor | 0 | 35.9 | 4.88 |
| leanchecker RaylessOrdinals.Threshold | 0 | 35.9 | 4.88 |
| leanchecker RaylessOrdinals.Singular | 0 | 35.9 | 4.89 |
| leanchecker RaylessOrdinals.Complete | 0 | 35.9 | 4.89 |
| leanchecker RaylessOrdinals.EvasionNecessary | 0 | 90.2 | 3.11 |
| leanchecker RaylessOrdinals.EvasionSufficient | 0 | 90.2 | 3.10 |
| leanchecker RaylessOrdinals.Answer | 0 | 90.2 | 3.11 |
| leanchecker RaylessOrdinals.Dichotomy | 0 | 90.2 | 3.11 |
| leanchecker RaylessOrdinals.OfficialStatement | 0 | 90.1 | 3.11 |
| leanchecker Interna.Sentencias | 0 | 212.6 | 2.11 |
| leanchecker Interna.Fuerza | 0 | 212.6 | 2.12 |
| leanchecker Interna.Fidelidad | 0 | 212.6 | 2.11 |
| leanchecker Interna.Final | 0 | 212.6 | 2.11 |
| leanchecker Interna.Equiconsistencia | 0 | 212.5 | 2.11 |
| leanchecker Interna.Independencia | 0 | 117.5 | 2.43 |
| headline export, con-ron | 0 | 32.3 | 1.97 |

### Records

- `evidence/core/` contains the logs of the run. Local paths are replaced by
  `<OUT>`, `<PROJECT>`, `<TOOLCHAIN>`, `<ROOT>` and `<HOME>`, and `ORIGINALS.sha256` gives the hashes before this replacement.
- `evidence/core/audit/REPORT.md` is the final report of the exports and replays. Its sentence `The run was interrupted and resumed` refers to the planned
  pause in which `verify.sh` runs the negative controls. It occurs in every full run. The SHA-256 of `report.json` before the replacement of paths is
  `47e2dc34814b52140bd48149b27e22064260456fc6d5c78ed32c204391dd471f`.
- `evidence/results.json` contains the numbers above. The two exports are not included because of their size.
- `evidence/certified-tree.sha256` lists `lean/`, `tiers/`, `.github/`, `verify.sh` and `checks/`, except `checks/claims.py`, which only reads `CLAIMS.md`, as they were in the run. All files
  of the list are distributed unchanged. The paper, the documents and `evidence/` were completed after the run and take no part in it.
- The records of version 1.0, among them those of a rejected attempt, are in its commit `975468d82434338153b6269dd2d972e1d773cbe8`.

## Limitations

- The Mathlib object files come from the official cache and are not rebuilt here. The two exports and the fresh
  replay check their declarations again, the exports only as far as the project uses them.
- Nanoda and `con-ron` are separate kernel implementations, but they read a file written by `leanexport` and come
  with the same Lean release. The `lean4lean` program in that release cannot read the release's own compiled files
  (`incompatible header`) and was not used.
- On the machine of the recorded run `leanchecker` 4.36.0 ends with a segmentation fault (exit 139) when one call
  selects two or more modules, also for modules of Mathlib. Replays cannot be grouped for this reason. The
  complete export replaces them.
- The lexical screen helps the reader and gives no logical guarantee.
- Lean checks proofs. Whether the definitions express the intended mathematics must be judged by reading them.
- Before publication this version had not been verified on Linux, by the CI workflow, or by a third party.
