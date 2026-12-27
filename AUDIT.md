# Internal audit

These checks were made by AI systems on 26 and 27 December 2026. The readers of all rounds were subagents of Claude Opus 5.6, the model that also wrote
the present proofs, the Lean code and the text. They are not independent of each other and do not replace refereeing by a human expert. No human expert has
reviewed the project.

"Refute" below means that the reader was asked to find the first step that is not justified. Rounds 1 to 9 concern version 1.0, and
the numbers of sections, theorems and tables in these rows and in the list of errors of version 1.0 are those of that version. The other numbers are those of the present version.

## Rounds

| Round | What was read | Readers | Result |
|---|---|---|---|
| 1 | The first written proofs (upper bound, lower bound, continuum ℵ₂, measurable cardinals, inaccessible cardinals), an earlier Lean development, novelty and bibliography | 7, one per part, asked to refute | Nothing refuted. Five parts needed repairs in the text |
| 2 | Sections 2–5 during formalization | the subagents that wrote the Lean modules | No gap in the mathematics. Two sentences added in Section 3 |
| 3 | The first complete manuscript | 5, one per part | "Correct after minor repairs" in all five parts, 44 remarks, all processed |
| 4 | The revised manuscript, the new Sections 5.4 and 5.5, and all claims about Lean and about earlier work | 3 | "Correct after minor repairs" in all three parts, 26 remarks, all processed. No mathematical error was found |
| 5 | The corrected manuscript and the documents, by readers who had not seen the earlier rounds | 3 | "Correct after minor repairs" in all three parts, 16 remarks, all processed. No mathematical error was found. Two omitted verifications were added (end of Section 5.3, coding of L in Section 7), and four false or unqualified sentences in the guide and in the list of claims were corrected |
| 6 | The edition with separated claims: Sections 1–4 and 6, Sections 2, 5 and 7, the types of the theorems named in the paper in each of the two Lean libraries, the workflow, and the public record of the problem | 6 | The readers found no unjustified inference in Sections 1–7, granting the cited theorems, no vacuous formal statement, and no difference between the formal statements and the text beyond those listed in `CLAIMS.md`. 31 remarks on the text, the attributions, the list of claims and the workflow, all processed |
| 7 | The assembled distribution: the mathematics as a whole, the formal statements and their definitions, the attributions against the sources, reproducibility from a copy, and the documents, by readers with different roles | 6 | No mathematical error was found. 56 remarks, 17 of them important. These concern missing credits, a gap in the list of definitions to be trusted, the identification of the formal structure with L, which was explained only for a different rule, a sentence of the README that was false for e = 0, a remark missing in `CLAIMS.md` and Table 2, unclear statements on human review, on novelty and on the criteria of Atharva, dead links in the PDF, and an acceptance script that did not compare the results with the files. All were processed |
| 8 | Only what had changed after round 7: the new passages of the paper and their sources, the documents against the records, the acceptance script, the guide | 3 | No mathematical error was found. 16 remarks, 4 of them important: an incomplete attribution introduced after round 7, in three places, and an acceptance script that refused output directories with a space in the name. All were processed |
| 9 | After the first publication (commit `d5f6510`): a summary of the work against the published files, the distribution from the point of view of an external referee, and new claims by others | 3 | No mathematical error was found. 17 remarks, 10 of them important, most of them on the summary. In the distribution two other equivalents of P(α) in ZFC and a preprint of Yu were not cited, and the paper said that some papers could not be consulted although four of them are free on the pages of the publishers. All were processed |
| 10 | Version 2: a note with the proofs of the criterion in ZFC (Sections 4 and 5 of the present paper), before it was formalized | 1, asked to refute | The theorems and their proofs are correct. Two corollaries were false as stated, one in one case, and one step needed a further sentence (see below) |
| 11 | Version 2: Sections 1, 2, 4, 5, the new part of 7, and 8, by a reader who had not seen round 10. All proofs in these sections were reconstructed by hand | 1 | No false statement in a theorem and no gap that needs a new idea. 21 remarks, all processed. The important ones: the paper gave Larson (1986) too little credit at ω₁^{ω+2}, called the criteria of Atharva the first ones without support, and did not credit the antecedent of universal families |
| 12 | Version 2: the formal statements of the new theorems and their definitions against the paper, the question whether the answer is one, the credit, the documents, and the consistency of Sections 3, 6, 9 and 10 with the rest, by a hostile reader | 1 | The formal statements agree with the paper. No false theorem was found. 16 remarks, all processed. Two were false sentences in the documents: that the answer is not constant, which is proved only under CH, and on what the comparison with the first criterion of Atharva is based. Two concerned credit: it was not said that the criteria of Atharva had been published with formalizations for the same statement, and that the first of them is already a single condition |

Sections 3, 6, 9 and 10 are those of version 1.0 with new numbers and one new sentence in Section 3. Their proofs were read in rounds 1 to 9.

## Errors that were found and corrected

### In version 2, before its publication

* The note of round 10 said that ω₁^{ω+1} is the least predictable ordinal at ω₁ under CH. It is ω₁^{ω+2}, since ω₁·ω₁^{ω+1} = ω₁^{ω+1}.
* The same note stated the comparison with obstructed exponents for κ^η·q with q ≤ κ. It holds for 0 < q < κ, and fails for q = κ.
* In the proof for singular cardinals the data of a stage must contain the answers of the earlier stages. This was not said.
* The first draft of Section 8 said that the theorem on |α| < 𝔡 improves the theorem of Larson at ω₁^{ω+2}. There it is the same theorem, since a scale of type ω₁ exists if and only if 𝔡 = ℵ₁.
* The first draft presented "a single condition" as the gain over both criteria of Atharva. The first of them is already a single condition.
* The negative control that renames `erdos_601` could not work, because two theorems in the same file used it. The two theorems now use `positive_iff_not_predictable`.
* The first draft did not say that a map with the property of a universal family occurs in the second preprint of Atharva for κ = ω₁.

### In version 1.0

*In the mathematics.*

* A first proof of the upper bound applied a Lean theorem about `Type 0` inside a generic extension. That step is not meaningful. The consistency
  statement now has a direct proof in ZFC and forcing (Sections 3 and 4) and a separate formal proof about derivations (`Interna`).
* A product forcing proposed at first had an unjustified preservation step. It was replaced by one ccc forcing.
* Several formal statements used as intermediate goals were wrong and were corrected before being proved: four were false or vacuous for the empty
  set (`Into.cmp`, `Erd.inf`, `realize_ERD`, `free_L`), and two collapse lemmas were false in one direction (`collapse_lw`, `collapse_lw_top`).
* The example of a coding of L by ordinals in Section 7 did not satisfy the rule (7.1) as first written.

*In what was claimed.*

* An earlier draft of the documents presented the work as a solution of the problem as stated. In version 1.0 the question "for which α" was answered only
  under GCH, and its documents separated the general question, the universal assertion and the criterion under GCH. The present version has a criterion for the general question in ZFC.
* A draft of Section 8 said that derivations are translated step by step. The formal proof uses soundness in all countable models and the completeness theorem.
* A draft explained the difference between 3,373 and 3,376 theorems by a correction of the checking script. The two numbers count names and rows of the
  same table (`REPRODUCIBILITY.md`, Numbers).
* The first list of formal counterparts did not say that Theorems 3.3 (a) and 4.10 (b) are formalized only for θ⁺ Cohen reals and only in parts that are
  combined inside another proof.

*In the attributions.*

* The first version credited the failure of P(ω₁^{ω+2}) to the wrong paper of Larson, described the criterion of Atharva
  inaccurately, used two different definitions of "ω-Erdős cardinal", and cited the wrong theorem number for Jensen's covering theorem.
* A later version attributed one criterion to two projects of Atharva. They contain two different criteria. The theorem of Atharva on the null covering number,
  the conjecture as published by Erdős in 1981, and the question of Baumgartner and Larson about CH were not mentioned.
* Until round 7 the paper did not cite the work of Erdős, Hajnal and Milner (1978) on set systems with covering properties, which contains the forerunners of
  Lemma 4.8 and Theorem 5.2 for another ideal. It credited Lemma 4.6 to the wrong preprint of Atharva, did not name the source of Lemma 4.8, described
  the score in Atharva's second criterion by a representation and not by its definition, and did not cite Devlin (1973) and Galvin–Hajnal (1975). The first correction
  credited such systems only to the paper of 1978. They already occur in Theorem 3 of the paper of 1970.

*In the verification.*

* A rule of `checks/audit.py` rejected the function `_unsafe_rec` that the compiler generates for `Puente.smallTp`, because this recursive instance is a
  theorem and not a definition. The rule now accepts checked definitions and theorems of the same module and requires in addition that no checked
  declaration depends on such a function. Both parts have a negative control. The rejected run is kept in `evidence/rejected-attempt/`.
* The workflow accepted a request for a full run without a commit hash, and it did not check the numbers of controls. Both are now required (`checks/accept.py`).
* A first version of `checks/accept.py` accepted results whose logs or tables had been altered, and results of other Lean sources. It now computes the hashes
  of the sources, of the logs, of the table and of all files of the audit, and compares them with the results.
* Section 8 explained the identification of the formal constructible structure with L only for a rule that differs from the formal one. The README gave the positive
  theorem for P(κ^e·q) without its hypotheses, and so it was false for e = 0.
* The paper and `REPRODUCIBILITY.md` said that the complete export contains every declaration of the project. It contains all except the functions generated by the compiler, 36 in version 1.0.
* 15 internal links of the PDF led nowhere.

## What the formal verification covers

`CLAIMS.md` lists the correspondence with page, hypotheses, Lean theorem, file and coverage. The criterion (Theorem 5.6), the statement `erdos_601` with the answer, the dichotomy below ω₂,
the criterion under GCH and the equiconsistency are formalized completely. Without a complete formal counterpart are

* Theorem 1.4 (a) for exactly θ Cohen reals over V, Theorem 3.3 (a) and Theorem 6.10 (b) for other numbers of Cohen reals than θ⁺. The formal version always adds
  θ⁺, and it derives Free(θ⁺) from θ → (ω)^{<ω}₂. This suffices for the equiconsistency,
* Proposition 3.2 as a statement on forcing, and Lemma 9.4 with the same θ,
* the theorem of Bartoszyński by which cof(𝒩) = ℵ₁ is equivalent to the existence of ℵ₁ slaloms that capture all functions. Lean proves the failure of P(α) from the slaloms (Theorem 8.2 (a)),
* the first proof of Theorem 9.5, by the covering theorem and 0^♯, and Lemma 9.6, which belongs to it,
* Remark 9.7 (ZFC + U proves Con(ZFC)), Proposition 9.8 (measurable cardinals), and the comparisons with other work in Remarks 5.8, 5.9 and 10.7,
* the identification of the formal constructible structure with the usual L (Section 11 of the paper). The equiconsistency does not depend on it.

## What a reader has to trust

Lean checks that the proofs prove the formal statements. That these say what the paper says has to be judged by reading the following definitions.

| Statements | Definitions |
|---|---|
| `erdos_601` | `HasPathOrIndepSetOfType` in `RaylessOrdinals/Basic.lean`, which `checks/certify.py` compares with the text of Formal Conjectures. `Evades` and `Predictable` in `RaylessOrdinals/Evasion.lean`, and `erdos_601.answer` in `RaylessOrdinals/OfficialStatement.lean`. `Ix κ` in `RaylessOrdinals/Basic.lean`, the type of the ordinals below κ. The definitions on forcing and on models of ZFC do not occur |
| `positive_iff_not_predictable`, `universal_iff_not_predictable`, `not_positive_of_predictable`, `predictable_of_not_positive` | The same definitions |
| `dichotomy` | `HasPathOrIndepSetOfType` only |
| `positive_of_not_dominated`, `not_threshold_of_slaloms`, `universalFamily_iff_not_threshold` | `HasPathOrIndepSetOfType`, `Ix κ` and `Evades`, and in addition `Dominated` in `RaylessOrdinals/Clocks.lean` and `UniversalFamily` in `RaylessOrdinals/UniversalFamily.lean`. The slaloms are written out in the statement |
| The four consistency theorems (`relative_consistency`, `equiconsistency_UNI_ERD`, `not_proves_UNI`, `not_refutes_UNI_iff`) and `consistent_not_UNI` | The language, derivations and `Consistent` in `OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`. The axioms and the abbreviations (ordinal, injection and others) in `OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean`. `ZFC`, the bounded quantifiers, ω and adjacency in `Erdos1176/Proof/Sentence.lean`. `Proves` in `Interna/Independencia.lean`. `UNI` and `ERD` in `Interna/Sentencias.lean`. The forcing relation, L and `ZFSet` occur only in the proofs |
| `erd_derives_forceable` | In addition `forceable` in `Puente/Traduccion.lean` and `BasicFormula` in `OAI/SetTheory/PartitionConsistency/Forcing/ForcingQuotient.lean` |
| `realize_UNI`, `realize_ERD` | In addition `SetModel` in `Puente/Lectura.lean`, the coded sets in `Puente/`, and `Interna/{Universal,Base}.lean` |
| `consistent_UNI_of_erdosRelation`, the theorems of `Fidelidad` | In addition `RaylessOrdinals/Basic.lean` and, for `Fidelidad`, Mathlib's `ZFSet` |
| `Final.uni_ext`, `erd_L_of_uni` and the theorems on L | In addition the definitions in `Puente/` and in `Interna/{Universal,Base,Marco,Enunciado,CubreL,Cardinal,OrdenCk}.lean`. For `Final.uni_ext`, `mac_ext` and `free_ext` also the generic filters, the forcing relation and the extension in `OAI/SetTheory/PartitionConsistency/Forcing/ForcingQuotient.lean`. That the structure on the ordinals is the usual L is proved in Section 11 of the paper and is not formalized |
| The other theorems of ZFC in Table 1 of the paper | `RaylessOrdinals/Basic.lean`, `Evades` and `Predictable` in `RaylessOrdinals/Evasion.lean`, `UniversalFamily` in `RaylessOrdinals/UniversalFamily.lean`, `Dominated` and the definitions on clocks in `RaylessOrdinals/Clocks.lean`, `rankOf` in `RaylessOrdinals/SuccessorAux.lean` and `expansionCost` in `RaylessOrdinals/Thinning.lean` |
| The auxiliary lemmas in `CLAIMS.md` | In addition the definitions named in the statements, among them those in `CohenAux2.lean` (Lemma 3.1), `Descent.lean` (Lemma 6.8), `AscentAux.lean` (Lemma 7.3), `Guessing.lean` and `Schedule.lean` (Lemmas 5.2 and 5.3), `Layers.lean`, `Clocks.lean`, `Pools.lean` and `Domination.lean` (Section 8), all in `RaylessOrdinals/` |

Mathlib's definitions (`Ordinal`, `typeLT`, `SimpleGraph`, `CNF`, `Cardinal.IsRegular` and others) are trusted as well.

The answer in `erdos_601` is true for all limit ordinals below ω₁^{ω+2} (`erdos_601.answer_of_lt`), and under CH it is false at ω₁^{ω+2} (`erdos_601.not_answer_of_ch`). So under CH it is
not constant on the limit ordinals. In a universe in which U holds it is true at all of them.

For `UNI` and `ERD` there are three checks. They are translated in an arbitrary model of ZFC (`realize_UNI`, `realize_ERD`). They are translated in Mathlib's `ZFSet` and
shown to be equivalent to `RaylessOrdinals.Universal` and to the existence of a cardinal with `RaylessOrdinals.ErdosRelation` (`Fidelidad.lean`). The predicate P(α) is compared
with the text of Formal Conjectures by definitional equality (`OfficialStatement.lean`).

## What remains unchecked

* No human expert has reviewed the paper or the formal statements.
* Before publication the verification had been run on one computer only, in one uninterrupted run from a clean copy. A run by a third party is not known (`REPRODUCIBILITY.md`).
* Not read at first hand: Larson 1986, 1987, 1990, 2006 and Baumgartner–Larson 1990. Their results are quoted from reviews and later papers. All except the first are free on the pages of the publishers, but automated access was refused. The same
  holds for Bartoszyński 1984, Blass 2010, Shelah's paper 420, Devlin 1973, Devlin–Paris 1973, Devlin–Jensen 1975, Galvin–Hajnal 1975, Jung 1969, Kanamori 2003, Magidor 1990, Silver 1970 and Silver 1971, which are
  cited for standard facts.
  The comments in `paper/refs.bib` say for each entry what was read.
* The cited theorems themselves have not been checked. Jensen's covering theorem, the theory of 0^♯ and Koepke's theorems are used only in the parts without formal counterpart, and the theorem of Bartoszyński only to
  express the hypothesis of Theorem 8.2 (a) by cof(𝒩). The formal proofs do not use a cited theorem as a hypothesis.
* The recent projects of Atharva, Tharunekam, Yu and Lee and the two contributions to `open-math-agents` were read as far as the comments in `paper/refs.bib` say. Their Lean code was not rebuilt here. The second preprint of Atharva was read
  for version 2. The accompanying Lean code of Atharva was not opened for version 2. The comparison of the criteria in Sections 1, 4 and 5 rests
  on the preprint for the second criterion, and on the README, the formal statement and the registry abstract for the first one.
* The search for earlier work was bounded (web, arXiv, Zenodo, GitHub, Palomar, the problem pages, the bibliography). It did not include MathSciNet, and it cannot exclude
  unpublished or unindexed work. No claim of priority is made.
* Whether a criterion relative to the universe is what the question "for which α" asks for is not a mathematical question. The paper explains in Remark 5.9 what the criterion gives and what it does not give.
