# The export and replay checks

`audit.py` is the post-build check. `verify.sh --full` runs it after verifying the manifest and pins,
building the project in a clean tree and auditing every declaration. This file describes the script and how to
call it alone. Keep the tree unchanged during verification. Use Python 3.11 or newer on Linux or macOS and the release build of Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The four programs used here are `lean`, `leanchecker`,
`leanexport` and `nanoda_bin` from that toolchain. The runner uses only the Python standard library.
It does not run Lake, install packages, contact a network service or modify the Lean sources.

## Running from the distribution root

Choose an absent directory outside the Lean project on a filesystem with room for the proof stream and a
temporary copy.

```sh
base=$(mktemp -d)
out="$base/verification"
python3 -I -B checks/audit.py --lean-dir lean --plan tiers/core.plan.json --out "$out"
```

With the default flags, require exit status zero and the final line `AUDIT PASS` followed by a lowercase
SHA-256 digest. Retain the digest separately. It authenticates the bytes of `report.json` only to someone
who obtained that digest through a trusted channel. The adjacent `report.sha256` is a convenience for detecting
accidental changes. No published or third-party verification status follows from a local run.

The default binary directory is `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`. Use `--bin-dir DIR`
to select a different location for that toolchain. The default package directory is `lean/.lake/packages`.
Use `--packages DIR` for a separate, prevalidated Lake package cache. Each subprocess gets a restricted
environment and one worker. `--jobs N` runs up to N module replays at the same time. All other steps run alone. The program fails on missing tools, mismatched source or object inventories,
unexpected diagnostics, a failed replay or a negative control that fails to detect the intended error.
An interrupted or rejected run may leave partial logs. Start the next attempt in another new directory.

To examine the sealed evidence **on the original host and paths**, keep the original binaries, compiled
project, code, package locations and Python runtime available. Substitute the retained digest below.

```sh
python3 -I -B checks/audit.py --lean-dir lean --plan tiers/core.plan.json --out "$out" \
    --review --expect-report-sha256 "$retained_digest"
```

Repeat any `--bin-dir` or `--packages` options. This reads the evidence, reconstructs the exported inventory
and the mutation digest, verifies the command ledger and applies the validators again. It runs no kernels.
Another host can perform a fresh build and audit with its own paths. Logs and timing-dependent report hashes
will differ. With `--skip-fresh` the replay from an empty environment is omitted and the status is
`PASS_WITHOUT_FRESH`. Repeat the flag during a review of such a run. `--resume` continues an interrupted run.
The inputs, tools and recorded logs must be unchanged, a step without a recorded result runs again, and the
report says that the run was resumed. `--pause-after STEP` stops with exit code 0 once that step has been
validated, so that `verify.sh` can run the source-level controls before the long replays.

## What is checked

1. **Plan and files.** The plan has four required fields. `root` is a local module importing the full project.
   `modules` lists every local module, including the root and any empty import facade. `targets` lists the fully
   qualified local theorem names to export. The permitted `axioms` are exactly `propext`, `Classical.choice`
   and `Quot.sound`. Duplicate fields or names fail. The runner compares the plan against all local `.lean`
   sources outside `.git` and `.lake` and all `.olean` files in the local library. It records SHA-256 digests
   of sources, objects, object sidecars, IR files when present, the Lake manifest, lakefile and toolchain file.
   It checks the inputs again after replay. A lexical screen rejects selected escape hatches, placeholders,
   nonstandard declarations, native proof shortcuts and directional control characters. Comments may nest.
   This screen supplements the logical checks and has no sandboxing function.

2. **Export and declarations.** The official exporter processes the single root with exactly the target list
   after `--`. Its unmodified NDJSON output is `proof.ndjson`. The validator checks the metadata, identifiers,
   declaration kinds, universe arities, exact target presence and axiom set. It selects the type and proof
   expression DAGs of the targets for comparison with the compiled environment. This smaller stream,
   `selected.ndjson`, preserves the original rows and identifiers. Both positive kernels consume the full stream.

   The generated `Inventory.lean` imports the root and runs separately from the proof. It lists every local
   declaration occurrence in `local.tsv` and checks transitive axioms with `Lean.collectAxioms`. A second
   occurrence of a theorem is allowed only with identical names, universes, mutual group, type and proof.
   The compiler generates unsafe companions named `_unsafe_rec`, and `ctorIdx._impl` for inductive types. They
   are recorded separately, and each must belong to a checked definition or theorem of the same module. It is a
   theorem for a recursive instance of a propositional class. No checked project declaration depends on a
   companion: none occurs in the headline closure or in the complete export (item 5). No local axiom is permitted.

   For each target the helper checks the owning module, declaration kind, name, universe parameters, mutual
   group, type and proof. For the last two it uses `Lean.Expr.eqv` after stripping metadata and the optimization
   flag on let expressions. The exporter can share alpha-equivalent nodes with different binder names and
   implicitness annotations. This is a comparison of the represented terms at that level of detail.
   Separately, `#print axioms` must agree with the per-target records. The union must equal the axiom
   list in the full export. Each target may depend on fewer than three axioms.

   Starting with the targets, the helper traverses logical dependencies in the loaded environment, including
   types, proof terms, opaque bodies, literal support, inductive packages, recursors, rules and quotient
   constants. `closure.tsv` gives the resulting names, modules, kinds and universe arities. Its exact inventory
   of names, kinds and arities must agree with the complete export. Name fragments are stored as strings or
   numbers to avoid a display-name collision. For non-target declarations the comparison concerns this
   inventory. Their proof checking is performed by the replays.

3. **Two kernels on one stream.** `leanchecker --from-export` must accept the proof in an empty Lean
   environment and exit zero. The Rust kernel Nanoda receives the same bytes via standard input, with
   unpermitted axioms treated as hard errors. Its accepted declaration count must match the independent
   traversal. The theorem names and axiom names in `nanoda.pp` must match the lists above. Nanoda is an
   independent kernel implementation. It shares the input stream and is bundled with the same Lean release.

4. **Negative controls.** Nanoda must reject the original stream after removal of a used axiom from the
   permitted set. The runner also copies the stream and changes exactly one target conclusion to the existing
   expression for `False`. The Lean kernel must report a declaration type mismatch for that target.
   Nanoda must fail the definitional equality check on the changed stream. The diagnostic and exit code
   are checked in both cases. The temporary copy is removed after both rejections. `controls.json` records
   the modified target, byte offset, old and new expression IDs and SHA-256 of the altered bytes. The
   validator also tests missing targets, disallowed postulates, invalid source snippets, incomplete or
   duplicate logs, missing reports, wrong counts, return codes and hashes against captured evidence.
   This control suite requires a closure containing `False` and at least one of the permitted axioms.

5. **Complete export.** A second call of the exporter names every project declaration found in the compiled
   modules, except these companions of the compiler. The validator checks that none is missing from
   `complete.ndjson`, that the file contains the whole headline closure and that its axioms are permitted. The
   Lean kernel and Nanoda must accept the file from an empty environment, and the count reported by Nanoda must
   equal the number of declarations in the file. This covers the modules that no headline theorem uses.

6. **Compiled modules.** `leanchecker -v` replays modules against their imports, one process per module. The
   optional plan field `replay` selects them. Without it every module is replayed. The runner verifies the exact
   output and checks that no selected module was skipped or covered twice. `leanchecker` reads its argument as a
   prefix, and on the machine used for the recorded run version 4.36.0 ends with a segmentation fault (exit 139)
   whenever one call selects two or more modules. This also happens with modules of Mathlib. Replays are therefore
   not grouped, and a module whose name is a proper prefix of another one, such as the root of a library, has no
   replay of its own. Finally `leanchecker -v --fresh` imports the unique root and replays its loaded environment
   from scratch. The fresh log must name that root and the process must exit zero. The exit code is essential in
   each case.

The optional plan field `tokens` permits the token `macro` in named modules. No other exception to the lexical
screen can be expressed.

## Evidence and scope

`REPORT.md` summarizes the result and `axioms.json` gives a direct per-target lookup. `steps.jsonl` records
each external command, working directory, arguments, UTC start and end, elapsed and CPU seconds, peak RSS in
bytes as reported by `wait4`, process exit status, log size and stream hashes. Each log contains both output
channels except the export. For that step stdout is the NDJSON file, stderr must be empty, and `export.log`
contains a generated byte-count and hash receipt. `report.json` lists the expected evidence files and digests,
the verifier source digests, status, target list and count of checked declarations.

The trusted inputs include the reviewed plan and its mathematical correspondence to the question, the clean
build procedure, dependency selection, toolchain and host. This post-build runner cannot establish their
provenance on its own. Reviewing a report checks its internal consistency and fingerprints. Replaying a clean
build is the independent reproduction step.

The design follows the verification scripts of the earlier releases for problems #1176 and #1189.
The relevant implementation details are in [LeanChecker](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean)
and [LeanExport](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean).

