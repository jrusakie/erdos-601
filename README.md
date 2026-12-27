# Erdős Problem #601: rayless graphs on ordinals and ω-Erdős cardinals

For a nonzero limit ordinal α let P(α) say that every graph with vertex set α has an infinite path or an independent set of
order type α. The path is an injective sequence of vertices and need not be increasing. The independent set must have order
type exactly α. Problem #601 asks for which α this holds. Erdős, Hajnal and Milner conjectured that it holds for all of them.

We determine the exact consistency strength of the universal assertion in Erdős #601. We also give a criterion for each
nonzero limit ordinal under GCH. The Lean development proves the equiconsistency as a statement about formal derivations.
The general answer slot in Formal Conjectures remains open in this development.

## What is claimed

Three assertions have to be kept apart.

1. **The main question: for which nonzero limit ordinals α does P(α) hold?** This work answers it only under GCH, by the
   criterion in item 3. Atharva gave two criteria in ZFC that apply to every limit ordinal (December 2026), two further
   equivalents in ZFC were made public in the same month (Section 1 of the paper), and we do not give another one. The term `erdos_601.answer` in Formal Conjectures is not filled.
2. **The universal assertion U: P(α) holds for every nonzero limit ordinal α.** An ω-Erdős cardinal is a cardinal θ with
   θ → (ω)^{<ω}₂.
   - *Upper bound.* If θ is ω-Erdős, then U holds after adding θ Cohen reals. So Con(ZFC + "there is an ω-Erdős
     cardinal") implies Con(ZFC + U).
   - *Lower bound.* If U holds, then there is an ω-Erdős cardinal in L. So Con(ZFC + U) implies Con(ZFC + "there is an
     ω-Erdős cardinal").
   - *Not provable.* ZFC does not prove U, if ZFC is consistent. This was known: U fails under CH.
   - *Not refutable.* ZFC does not refute U if and only if ZFC + "there is an ω-Erdős cardinal" is consistent.

   This is a theorem about consistency. It does not prove U in ZFC. The consistency of ω-Erdős cardinals cannot be proved in
   ZFC and is a hypothesis wherever it is used.
3. **The criterion under GCH.** Assume GCH. Then P(α) holds if and only if, for every exponent δ in the Cantor normal form of
   α such that κ = |δ| is regular and uncountable, the ordinal e with δ = κe + r, r < κ, is finite or not obstructed at κ
   (Theorem 5.13). Being obstructed is a condition on ranks of functions modulo finite sets (Definition 5.1). For α < ω₂ it gives
   α < ω₁^{ω+2}. For larger α the values of these ranks can depend on further axioms.
   Without GCH, the case of a regular uncountable κ needs κ^{<κ} = κ, and only for the failure of P (Theorem 5.7).

Proved in ZFC without further hypotheses: P(α) for all nonzero limit α < ω₁^{ω+2}. P(κ^e·q) for regular uncountable κ, 0 < q < κ
and e > 0, if e is finite or not obstructed at κ. The implication from U to 2^{ℵₙ} ≥ ℵₙ₊₂ for all n < ω.

**Known before.** The positive theorem below ω₁^{ω+2} is due to Erdős, Hajnal and Milner. Larson derived P(α) for all limit
α < 2^{ℵ₀} from Martin's axiom and found failures under GCH, Baumgartner and Larson found failures under ◇, and Atharva under CH.
So P(ω₁^{ω+2}) was known to be independent of ZFC, and U was known to be unprovable. The case of exponents of singular cardinality
in item 3 is a theorem of Atharva. Systems of sets as in Section 5 go back to Erdős, Hajnal and Milner (1970), and
bounds for them by ranks modulo an ideal to their paper of 1978. Section 1 of the paper describes which parts of the argument were known.

## Short route for a referee

| Question | Where to look |
|---|---|
| Is P(α) the predicate of the problem? | [`lean/spec/601.lean.txt`](lean/spec/601.lean.txt) is the unmodified file of Formal Conjectures. The predicate is repeated in [`lean/RaylessOrdinals/Basic.lean`](lean/RaylessOrdinals/Basic.lean) and compared in [`lean/RaylessOrdinals/OfficialStatement.lean`](lean/RaylessOrdinals/OfficialStatement.lean) |
| Are the sentences `UNI` and `ERD` right? | [`lean/Interna/Sentencias.lean`](lean/Interna/Sentencias.lean) defines them and translates them in every model of ZFC. [`lean/Interna/Fidelidad.lean`](lean/Interna/Fidelidad.lean) proves that in Mathlib's sets they mean `RaylessOrdinals.Universal` and the existence of an ω-Erdős cardinal |
| What are `ZFC`, `Consistent` and `Proves`? | [`lean/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean`](lean/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean) (the axioms, one by one), [`lean/Erdos1176/Proof/Sentence.lean`](lean/Erdos1176/Proof/Sentence.lean) (`ZFC`), [`lean/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`](lean/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean) (derivations, `Consistent`), [`lean/Interna/Independencia.lean`](lean/Interna/Independencia.lean) (`Proves`) |
| Equiconsistency, both directions | [`lean/Interna/Final.lean`](lean/Interna/Final.lean) (`Interna.relative_consistency`) and [`lean/Interna/Fuerza.lean`](lean/Interna/Fuerza.lean) (`Interna.erd_L_of_uni`, `Interna.equiconsistency_UNI_ERD`) |
| Not provable, not refutable | [`lean/Interna/Equiconsistencia.lean`](lean/Interna/Equiconsistencia.lean) (`Interna.consistent_not_UNI`) and [`lean/Interna/Independencia.lean`](lean/Interna/Independencia.lean) (`Interna.not_proves_UNI`, `Interna.not_refutes_UNI_iff`) |
| The criterion | Definitions `RankGE` and `Obstruction` in [`lean/RaylessOrdinals/Basic.lean`](lean/RaylessOrdinals/Basic.lean). Theorems in [`lean/RaylessOrdinals/Main.lean`](lean/RaylessOrdinals/Main.lean) (`classification`), [`lean/RaylessOrdinals/Singular.lean`](lean/RaylessOrdinals/Singular.lean) (`positive_of_singular`), [`lean/RaylessOrdinals/Complete.lean`](lean/RaylessOrdinals/Complete.lean) (`positive_iff_of_gch`) |
| What is not formalized? | Table 2 of the paper and the column "Coverage" of [`CLAIMS.md`](CLAIMS.md) |

In the paper, read Section 1 for the statements, Sections 2 to 4 for the upper bound, Sections 4.2, 5.1 to 5.3, 6 and 7 for the lower bound, all of
Section 5 for the criterion, and Section 8 for the relation to Lean.

In Lean, the constructible universe of a model is presented as a structure on the ordinals of the model. Its identification with the usual L is proved
in Section 8 of the paper and not in Lean. The equiconsistency does not depend on it.

## Main formal statements

```lean
-- lean/Interna/Final.lean, lean/Interna/Fuerza.lean, lean/Interna/Equiconsistencia.lean
theorem Interna.relative_consistency : Consistent (ZFC ∪ {ERD}) → Consistent (ZFC ∪ {UNI})
theorem Interna.equiconsistency_UNI_ERD : Consistent (ZFC ∪ {ERD}) ↔ Consistent (ZFC ∪ {UNI})
theorem Interna.consistent_not_UNI : Consistent ZFC → Consistent (ZFC ∪ {UNI.neg})

-- lean/Interna/Independencia.lean
theorem Interna.not_proves_UNI : ¬ Proves ZFC UNI
theorem Interna.not_refutes_UNI_iff : ¬ Proves ZFC UNI.neg ↔ Consistent (ZFC ∪ {ERD})

-- lean/RaylessOrdinals/Complete.lean
theorem RaylessOrdinals.positive_iff_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔
      ∀ p ∈ CNF ω α, p.1.card.IsRegular → ℵ₀ < p.1.card → ω ≤ p.1 / p.1.card.ord →
        ¬ Obstruction p.1.card (p.1 / p.1.card.ord)
```

The theorem `not_proves_UNI` has no hypothesis because Lean's type theory proves that ZFC is consistent. The relative version is
`consistent_not_UNI`.

## Contents

| | |
|---|---|
| [`paper/601.pdf`](paper/601.pdf), `paper/*.tex` | The paper, with complete proofs of the main theorems |
| `lean/RaylessOrdinals/` | The theorems of ZFC, in Lean 4 with Mathlib |
| `lean/Interna/` | The equiconsistency, as a theorem about formal derivations from ZFC |
| `lean/OAI/`, `lean/Puente/`, `lean/Positiva/`, `lean/Erdos1176/` | First-order logic, forcing and L, from earlier projects, see [`NOTICE`](NOTICE) |
| [`CLAIMS.md`](CLAIMS.md) | For each statement of the paper: page, hypotheses, Lean theorem, file and coverage |
| [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) | How to check everything, and the recorded results |
| [`AUDIT.md`](AUDIT.md) | Internal reviews, the errors they found, and what remains unchecked |
| `verify.sh`, `checks/`, `evidence/` | The verification scripts and the records of the verification |
| [`docs/GUIA.md`](docs/GUIA.md) | An explanation in Spanish for non-specialists |

## Checking

```sh
bash verify.sh --sources # hashes, pins, sources and statement text, without Lean
bash verify.sh --quick   # build from source, axioms of all declarations, statement comparison
bash verify.sh --full    # the complete procedure, see REPRODUCIBILITY.md
```

`--full` includes `--quick`. Each of the two needs a copy without `lean/.lake/build`, so run only one of them, or use a new copy for the second.

## Status

The work was prepared with extensive AI assistance: OpenAI Codex with GPT-6.3 Astra in a first phase, then Claude Opus 5.6
(last section of the paper). The author directed the project and has not independently verified the proofs. No human expert has reviewed the
work, and no external report exists. No claim of priority is made. Before publication the Lean verification had been run only on the author's
computer, in two phases on 26 and 27 December 2026. Runs of the public workflow come after publication, so this text cannot record their results. They are
listed on the page [Actions](https://github.com/jrusakie/erdos-601/actions/workflows/lean.yml) of the repository. No third party is known to have repeated the verification
([`REPRODUCIBILITY.md`](REPRODUCIBILITY.md)).

Licence: Apache License 2.0 ([`LICENSE`](LICENSE)). [`NOTICE`](NOTICE) names the files of third parties.

Juan Rusakiewicz Serna, Independent Researcher, Spain, juan@rusakiewicz.com, ORCID [0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689)
