# Erdős Problem #601: rayless graphs on ordinals, predictable ordinals and ω-Erdős cardinals

For a nonzero limit ordinal α let P(α) say that every graph with vertex set α has an infinite path or an independent set of
order type α. The path is an injective sequence of vertices and need not be increasing. The independent set must have order
type exactly α. Problem #601 asks for which α this holds. Erdős, Hajnal and Milner conjectured that it holds for all of them.

**The answer given here** is a theorem of ZFC, without further hypotheses:

> P(α) holds if and only if no term ω^δ of the Cantor normal form of α is *predictable*.

It is a simplified variant of criteria that Atharva published in December 2026, see [Credit](#credit). It is formalized in Lean 4 as the
statement `erdos_601` of Formal Conjectures, with the answer slot filled. Atharva's criteria were published with Lean formalizations for the same statement,
so this is not the first answer that fills the slot.

An infinite ordinal b of cardinality κ is *predictable* if there are finite sequences w(y) of ordinals below κ, for y < b, such that

- no infinite sequence has all its finite initial segments among the initial segments of the w(y), and
- for every function g from the finite sequences of ordinals below κ to κ, the set of all y for which g guesses *no* term of w(y) from the preceding
  terms has order type less than b.

The definition speaks of finite sequences and guessing functions, and not of graphs, paths or independent sets. It has the same logical form as the
failure of P: there is an object of size κ such that for all functions of a certain kind a set of indices has small order type. It is a characterization, and not a procedure that
decides P(α) for a given α (Remark 5.9 of the paper).

## What is claimed

Three assertions have to be kept apart.

1. **For which nonzero limit ordinals α does P(α) hold?** The criterion above characterizes them in ZFC (Theorem 5.6). It is relative to the universe
   in which it is evaluated. It is not a list of ordinals, and there can be no list that is correct in all models, since P(ω₁^{ω+2}) is
   independent of ZFC. Whether a criterion of this kind is the answer that Erdős had in mind is a matter of judgment.
2. **Does P(α) hold for every nonzero limit ordinal α?** Call this U. It is not decided by ZFC, and we determine its strength:
   Con(ZFC + U) if and only if Con(ZFC + "there is an ω-Erdős cardinal"). An ω-Erdős cardinal is a cardinal θ with θ → (ω)^{<ω}₂.
   This is a theorem about consistency. It neither proves nor refutes U. That ZFC does not prove U was known. That it does not refute U can be shown only
   relative to the consistency of these cardinals.
3. **What is the value of P(α) for a given α?** The criterion is evaluated in these cases.
   - *In ZFC.* P(ω^δ), δ > 0, holds if δ is countable, if |δ| is singular (Atharva), if |δ| < 𝔡 or |δ| < cov(𝒩) (both Atharva, the second
     one is quoted and not proved here), and if κ = |δ| is regular uncountable
     and ω^δ is below κ^{λ+2} for κ = λ⁺, or below κ^κ for a limit cardinal κ (ordinal powers).
   - *Below ω₂.* Either P(α) holds for all nonzero limit ordinals α < ω₂, or it holds exactly for those below ω₁^{ω+2} (Atharva). The first case
     occurs if 𝔡 > ℵ₁ or cov(𝒩) > ℵ₁, and the second one if cof(𝒩) = ℵ₁, in particular under CH.
   - *Under GCH.* For every α the value is given by a condition on ranks of functions modulo finite sets (Theorem 7.12).

## Credit

- **The criterion.** Atharva gave two criteria in ZFC that apply to every limit ordinal
  ([first](https://github.com/atharva4567/erdos-601-ordinal-graphs), [second](https://github.com/atharva4567/erdos-601-rayless-graphs), December 2026). Theorem 5.6 is a variant of them and is
  not independent of them. The first one is a single condition on finite words with descending labels, stated with an ideal of sets of words. The second one has two
  conditions, a prediction principle T_κ and a score. In our variant predictors take the place of the ideal, and T_κ is not needed as a separate condition, since the sequences form a
  well-founded family. The gain is a short definition, and shorter proofs.
  In other respects the second criterion says more, see Section 1 of the paper.
- **Singular cardinals and the ordinals below ω₂.** The theorem on exponents of singular cardinality, the dichotomy below ω₂ and the case |α| < 𝔡 are due to Atharva,
  and P(ω₁^{ω+2}) under 𝔡 > ℵ₁ is due to Larson (1986). Our proofs use the ideas of Atharva's second preprint and are shorter.
- **Other equivalents in ZFC** were published in the same month by Tharunekam and in two contributions to `open-math-agents`. The paper cites them.
- **Known before.** The positive theorem below ω₁^{ω+2} is due to Erdős, Hajnal and Milner (1970). Larson derived P(α) for all limit α < 2^{ℵ₀}
  from Martin's axiom and found failures under GCH, Baumgartner and Larson found failures under ◇, and Atharva under CH.
- **What we have not found in the literature.** The equiconsistency in item 2, the failures of P under cof(𝒩) = ℵ₁, and the criterion under GCH in terms of ranks. We make no claim of priority.

Section 1 of the paper describes the relation to earlier work in detail.

## Short route for a referee

| Question | Where to look |
|---|---|
| Is P(α) the predicate of the problem, and is `erdos_601` the official statement? | [`lean/spec/601.lean.txt`](lean/spec/601.lean.txt) is the unmodified file of Formal Conjectures. The predicate and the statement are repeated in [`lean/RaylessOrdinals/OfficialStatement.lean`](lean/RaylessOrdinals/OfficialStatement.lean). `checks/certify.py` compares the texts and lets Lean elaborate the official one |
| Is the answer a restatement of P? | Read `Evades` and `Predictable` in [`lean/RaylessOrdinals/Evasion.lean`](lean/RaylessOrdinals/Evasion.lean) (two definitions, 15 lines) and `erdos_601.answer`. For examples, `erdos_601.answer_of_lt` and `erdos_601.not_answer_of_ch`. For what it decides, item 3 above |
| The proof of the criterion | Sections 4 and 5 of the paper, 7 pages. In Lean [`EvasionSufficient.lean`](lean/RaylessOrdinals/EvasionSufficient.lean), [`EvasionNecessary.lean`](lean/RaylessOrdinals/EvasionNecessary.lean), [`Singular.lean`](lean/RaylessOrdinals/Singular.lean), [`Answer.lean`](lean/RaylessOrdinals/Answer.lean) |
| Below ω₂ | Section 8 of the paper, [`Dichotomy.lean`](lean/RaylessOrdinals/Dichotomy.lean) |
| Under GCH | Section 7 of the paper, [`Complete.lean`](lean/RaylessOrdinals/Complete.lean) (`positive_iff_of_gch`) |
| Are the sentences `UNI` and `ERD` right? | [`lean/Interna/Sentencias.lean`](lean/Interna/Sentencias.lean) defines them and translates them in every model of ZFC. [`lean/Interna/Fidelidad.lean`](lean/Interna/Fidelidad.lean) proves that in Mathlib's sets they mean `RaylessOrdinals.Universal` and the existence of an ω-Erdős cardinal |
| What are `ZFC`, `Consistent` and `Proves`? | [`lean/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean`](lean/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean) (the axioms, one by one), [`lean/Erdos1176/Proof/Sentence.lean`](lean/Erdos1176/Proof/Sentence.lean) (`ZFC`), [`lean/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`](lean/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean) (derivations, `Consistent`), [`lean/Interna/Independencia.lean`](lean/Interna/Independencia.lean) (`Proves`) |
| Equiconsistency, both directions | [`lean/Interna/Final.lean`](lean/Interna/Final.lean) (`Interna.relative_consistency`) and [`lean/Interna/Fuerza.lean`](lean/Interna/Fuerza.lean) (`Interna.erd_L_of_uni`, `Interna.equiconsistency_UNI_ERD`) |
| What is not formalized? | Table 2 of the paper and the column "Coverage" of [`CLAIMS.md`](CLAIMS.md) |

## Main formal statements

```lean
-- lean/RaylessOrdinals/Evasion.lean. `Ix κ` is the type of the ordinals below κ, `<+:` means "is an initial segment of"
def Evades {A : Type v} (g : List A → A) (v : List A) : Prop :=
  ∀ (u : List A) (a : A), u ++ [a] <+: v → g u ≠ a

def Predictable (κ : Cardinal.{u}) (b : Ordinal.{u}) : Prop :=
  ∃ w : b.ToType → List (Ix κ),
    (¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ y, List.ofFn (fun i : Fin n => f i) <+: w y) ∧
    ∀ g : List (Ix κ) → Ix κ, typeLT {y | Evades g (w y)} < b

-- lean/RaylessOrdinals/OfficialStatement.lean, the statement of Formal Conjectures
def erdos_601.answer : Ordinal.{0} → Prop := fun α =>
  ∀ p ∈ CNF ω α, ¬ Predictable (ω ^ p.1).card (ω ^ p.1)

theorem erdos_601 :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α → (HasPathOrIndepSetOfType α ↔ erdos_601.answer α)

-- lean/RaylessOrdinals/Dichotomy.lean
theorem RaylessOrdinals.dichotomy :
    (∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card ≤ ℵ₁ → HasPathOrIndepSetOfType α) ∨
      ∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card ≤ ℵ₁ →
        (HasPathOrIndepSetOfType α ↔ α < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2))

-- lean/Interna/Fuerza.lean, lean/Interna/Independencia.lean
theorem Interna.equiconsistency_UNI_ERD : Consistent (ZFC ∪ {ERD}) ↔ Consistent (ZFC ∪ {UNI})
theorem Interna.not_proves_UNI : ¬ Proves ZFC UNI
theorem Interna.not_refutes_UNI_iff : ¬ Proves ZFC UNI.neg ↔ Consistent (ZFC ∪ {ERD})
```

"In ZFC" refers to the written proofs. Lean checks the theorems about ordinals in its own type theory, which is stronger than ZFC. The theorem `not_proves_UNI`
has no hypothesis because Lean proves that ZFC is consistent. The relative version is `Interna.consistent_not_UNI`. The constructible universe of a model is presented as
a structure on the ordinals of the model. Its identification with the usual L is proved in Section 11 of the paper and not in Lean, and the equiconsistency does not depend on it.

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

Version 2.0. Version 1.0 contained the equiconsistency and the criterion under GCH, and left the answer slot of `erdos_601` open.

The work was prepared with extensive AI assistance: OpenAI Codex with GPT-6.3 Astra in a first phase, then Claude Opus 5.6
(last section of the paper). The author directed the project and has not independently verified the proofs. No human expert has reviewed the
work. Before publication this version had been verified only on the author's computer, on 27 December 2026, in one uninterrupted run from a clean copy.
Runs of the public workflow come after publication, so this text cannot record their results. They are
listed on the page [Actions](https://github.com/jrusakie/erdos-601/actions/workflows/lean.yml) of the repository. No third party is known to have repeated the verification
([`REPRODUCIBILITY.md`](REPRODUCIBILITY.md)).

Licence: Apache License 2.0 ([`LICENSE`](LICENSE)). [`NOTICE`](NOTICE) names the files of third parties.

Juan Rusakiewicz Serna, Independent Researcher, Spain, juan@rusakiewicz.com, ORCID [0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689)
