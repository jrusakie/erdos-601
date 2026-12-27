# Internal audit

These checks were made by AI systems on 26 and 27 December 2026. The readers of all rounds were subagents of Claude Opus 5.6, the model that also wrote
the present proofs, the Lean code and the text. They are not independent of each other and do not replace refereeing by a human expert. No human expert has
reviewed the project.

"Refute" below means that the reader was asked to find the first step that is not justified.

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

## Errors that were found and corrected

*In the mathematics.*

* A first proof of the upper bound applied a Lean theorem about `Type 0` inside a generic extension. That step is not meaningful. The consistency
  statement now has a direct proof in ZFC and forcing (Sections 3 and 4) and a separate formal proof about derivations (`Interna`).
* A product forcing proposed at first had an unjustified preservation step. It was replaced by one ccc forcing.
* Several formal statements used as intermediate goals were wrong and were corrected before being proved: four were false or vacuous for the empty
  set (`Into.cmp`, `Erd.inf`, `realize_ERD`, `free_L`), and two collapse lemmas were false in one direction (`collapse_lw`, `collapse_lw_top`).
* The example of a coding of L by ordinals in Section 7 did not satisfy the rule (7.1) as first written.

*In what was claimed.*

* An earlier draft of the documents presented the work as a solution of the problem as stated. The question "for which α" is answered here only
  under GCH. The documents now separate the general question, the universal assertion and the criterion under GCH.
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
* The paper and `REPRODUCIBILITY.md` said that the complete export contains every declaration of the project. It contains all except 36 functions generated by the compiler.
* 15 internal links of the PDF led nowhere.

## What the formal verification covers

`CLAIMS.md` lists the correspondence with page, hypotheses, Lean theorem, file and coverage. Without a complete formal counterpart are

* Theorem 1.1 (a) for exactly θ Cohen reals over V, Theorem 3.3 (a) and Theorem 4.10 (b) for other numbers of Cohen reals than θ⁺. The formal version always adds
  θ⁺, and it derives Free(θ⁺) from θ → (ω)^{<ω}₂. This suffices for the equiconsistency,
* Proposition 3.2 as a statement on forcing, and Lemma 6.4 with the same θ,
* the first proof of Theorem 6.5, by the covering theorem and 0^♯, and Lemma 6.6, which belongs to it,
* Remark 6.7 (ZFC + U proves Con(ZFC)), Proposition 6.8 (measurable cardinals) and Remark 7.7 (a comment on the proof in Section 7),
* the identification of the formal constructible structure with the usual L (Section 8 of the paper). The equiconsistency does not depend on it.

## What a reader has to trust

Lean checks that the proofs prove the formal statements. That these say what the paper says has to be judged by reading the following definitions.

| Statements | Definitions |
|---|---|
| The four consistency theorems (`relative_consistency`, `equiconsistency_UNI_ERD`, `not_proves_UNI`, `not_refutes_UNI_iff`) and `consistent_not_UNI` | The language, derivations and `Consistent` in `OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean`. The axioms and the abbreviations (ordinal, injection and others) in `OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean`. `ZFC`, the bounded quantifiers, ω and adjacency in `Erdos1176/Proof/Sentence.lean`. `Proves` in `Interna/Independencia.lean`. `UNI` and `ERD` in `Interna/Sentencias.lean`. The forcing relation, L and `ZFSet` occur only in the proofs |
| `erd_derives_forceable` | In addition `forceable` in `Puente/Traduccion.lean` and `BasicFormula` in `OAI/SetTheory/PartitionConsistency/Forcing/ForcingQuotient.lean` |
| `realize_UNI`, `realize_ERD` | In addition `SetModel` in `Puente/Lectura.lean`, the coded sets in `Puente/`, and `Interna/{Universal,Base}.lean` |
| `consistent_UNI_of_erdosRelation`, the theorems of `Fidelidad` | In addition `RaylessOrdinals/Basic.lean` and, for `Fidelidad`, Mathlib's `ZFSet` |
| `Final.uni_ext`, `erd_L_of_uni` and the theorems on L | In addition the definitions in `Puente/` and in `Interna/{Universal,Base,Marco,Enunciado,CubreL,Cardinal,OrdenCk}.lean`. For `Final.uni_ext`, `mac_ext` and `free_ext` also the generic filters, the forcing relation and the extension in `OAI/SetTheory/PartitionConsistency/Forcing/ForcingQuotient.lean`. That the structure on the ordinals is the usual L is proved in Section 8 of the paper and is not formalized |
| The theorems of ZFC in Table 1 of the paper | `RaylessOrdinals/Basic.lean`, `rankOf` in `RaylessOrdinals/SuccessorAux.lean` and `expansionCost` in `RaylessOrdinals/Thinning.lean` |
| The auxiliary lemmas in `CLAIMS.md` | In addition `CohenAux2.lean` (Lemma 3.1), `Descent.lean` (Lemma 4.8), `AscentAux.lean` (Lemma 5.3) and `GraphAux.lean` (Lemma 5.5), all in `RaylessOrdinals/` |

Mathlib's definitions (`Ordinal`, `typeLT`, `SimpleGraph`, `CNF`, `Cardinal.IsRegular` and others) are trusted as well.

For `UNI` and `ERD` there are three checks. They are translated in an arbitrary model of ZFC (`realize_UNI`, `realize_ERD`). They are translated in Mathlib's `ZFSet` and
shown to be equivalent to `RaylessOrdinals.Universal` and to the existence of a cardinal with `RaylessOrdinals.ErdosRelation` (`Fidelidad.lean`). The predicate P(α) is compared
with the text of Formal Conjectures by definitional equality (`OfficialStatement.lean`).

## What remains unchecked

* No human expert has reviewed the paper or the formal statements.
* Before publication the verification had been run in two phases on one computer. An uninterrupted run is made by the public workflow, after publication. A run by a third party is not known (`REPRODUCIBILITY.md`).
* Not read at first hand: Larson 1986, 1987, 1990, 2006 and Baumgartner–Larson 1990. Their results are quoted from reviews and later papers. All except the first are free on the pages of the publishers, but automated access was refused. The same
  holds for Devlin 1973, Devlin–Paris 1973, Devlin–Jensen 1975, Galvin–Hajnal 1975, Jung 1969, Kanamori 2003, Magidor 1990, Silver 1970 and Silver 1971, which are
  cited for standard facts.
  The comments in `paper/refs.bib` say for each entry what was read.
* The cited theorems themselves have not been checked. Jensen's covering theorem, the theory of 0^♯ and Koepke's theorems are used only in the parts without formal counterpart.
  The formal proofs do not use a cited theorem as a hypothesis.
* The recent projects of Atharva, Tharunekam, Yu and Lee and the two contributions to `open-math-agents` were read as far as the comments in `paper/refs.bib` say. Their Lean code was not rebuilt here.
* The search for earlier work was bounded (web, arXiv, Zenodo, GitHub, Palomar, the problem pages, the bibliography). It did not include MathSciNet, and it cannot exclude
  unpublished or unindexed work. No claim of priority is made.
* The paper quotes the theorem of Atharva on exponents of singular cardinality in its ZFC form in Sections 1 and 5.4 and does not prove it in that form. It proves
  the case that is needed under GCH (Theorem 5.10).
