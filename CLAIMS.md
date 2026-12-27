# Claims of the paper and Lean theorems

Numbers and pages refer to `paper/601.pdf`, and file names are relative to `lean/`. In the tables for `RaylessOrdinals` and `Interna` the prefix with
this name is omitted. All theorems listed here depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

**The three assertions of the introduction.**

1. *For which α does P(α) hold?* `Official.erdos_601` is the statement of Formal Conjectures with the answer `Official.erdos_601.answer`: no term of the
   Cantor normal form of α is predictable. This is a theorem of ZFC, without further hypotheses. The answer is a condition on finite sequences and
   predictors, evaluated in the universe in which one works. It is not a list of ordinals.
2. *The universal assertion U.* `Interna.equiconsistency_UNI_ERD` determines its consistency strength, `Interna.not_proves_UNI` and
   `Interna.not_refutes_UNI_iff` say when it can be proved or refuted. None of them proves U.
3. *The value for given α.* Below ω₂: `dichotomy`, `positive_of_not_dominated`, `not_threshold_of_slaloms`. Under GCH: `positive_iff_of_gch`.

**Coverage.** The last column has one of these values.

- *full*: the Lean theorem states what the paper states. Differences in form are mentioned.
- *full in models*: the Lean theorem is about every model `N` of ZFC whose underlying type is in Lean's lowest universe (`Puente.SetModel N`, `N : Type`),
  well founded or not, and about sets and well-orders of `N`. This is the form that is needed for statements about derivations, where countable models suffice.
- *partial*: a special case or a part.
- *paper only*: there is no formal counterpart.
- *addition*: a Lean theorem that the paper does not state.

`checks/claims.py` checks that every theorem named here is declared in the file given in its row and occurs in the recorded table of
declarations. It does not compare statements. That comparison has to be made by reading. The columns "Hypotheses" and "Coverage" record the result
of such a reading by AI systems. No human expert has checked them.

## The criterion

| Paper | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| Theorem 5.6 (p. 15) and Theorem 1.1 (p. 2) | α a nonzero limit | `positive_iff_not_predictable` | `RaylessOrdinals/Answer.lean` | full |
| The same as the statement `erdos_601` of Formal Conjectures, with the answer filled in | α a nonzero limit in universe 0, as in Formal Conjectures | `Official.erdos_601`, `Official.erdos_601.answer` | `RaylessOrdinals/OfficialStatement.lean` | full |
| The answer is true for all limit ordinals below ω₁^{ω+2}, and under CH it is false at ω₁^{ω+2} | for the second theorem: CH | `Official.erdos_601.answer_of_lt`, `Official.erdos_601.not_answer_of_ch` | `RaylessOrdinals/OfficialStatement.lean` | full. Stated in Section 11 of the paper |
| Definition 4.1 (p. 9), evasion and predictable ordinals | definition | `Evades`, `Predictable` | `RaylessOrdinals/Evasion.lean` | full. Lists take the place of finite sequences. In Lean κ and b may also be finite. This case plays no role in the theorems on P(α) |
| Lemma 4.2 (p. 9) | κ regular uncountable, m < ω, 0 < q < κ | `not_predictable_of_finite` | `RaylessOrdinals/Answer.lean` | full |
| Theorem 4.3 (p. 9), from sequences to graphs | κ infinite, \|V\| ≤ κ, no infinite branch | `exists_graph_of_sequences` | `RaylessOrdinals/EvasionSufficient.lean` | full |
| Theorem 4.4 (a) (p. 10) | κ infinite, \|b\| ≤ κ | `exists_rayless_of_evasion`, `not_positive_of_predictable` | `RaylessOrdinals/EvasionSufficient.lean` | full |
| Theorem 4.4 (b) (p. 10) | κ regular uncountable, 0 < \|b\| ≤ κ, P(κ·b) fails | `predictable_of_not_positive` | `RaylessOrdinals/EvasionNecessary.lean` | full |
| Corollary 4.5 (p. 11) | κ regular uncountable, 0 < \|b\| ≤ κ. For the implications (2) ⟹ (3) ⟹ (1): κ infinite | `positive_ord_mul_iff`, `predictable_ord_mul_iff`, `Predictable.ord_mul`, `not_positive_ord_mul_of_predictable` | `RaylessOrdinals/Answer.lean`, `RaylessOrdinals/EvasionSufficient.lean` | full |
| Corollary 4.6 (p. 12) | κ regular uncountable, 0 < n < ω, 0 < q < κ | `positive_of_finite_exponent` | `RaylessOrdinals/Main.lean` | full |
| Theorem 5.1 (p. 12), \|δ\| singular | \|δ\| an uncountable cardinal that is not regular | `positive_of_singular` | `RaylessOrdinals/Singular.lean` | full |
| Lemma 5.2 (p. 12), club guessing | τ regular infinite | `exists_guessing` | `RaylessOrdinals/Guessing.lean` | full |
| Lemma 5.3 (p. 12), schedules | τ regular infinite, λ_i > τ⁺⁺ regular | `exists_schedule` | `RaylessOrdinals/Schedule.lean` | full |
| Lemma 5.4 (p. 13) and Lemma 5.5 (p. 13) | λ regular uncountable, fewer than λ sets. κ singular for the bound on the number of pieces | `NormalOrder.thin_family`, `exists_expansion`, `expansionCost_lt` | `RaylessOrdinals/Thinning.lean` | full. In Lean Lemma 5.5 is stated for sets of type at least ω^η |
| Corollary 5.7 (p. 15) | none | `universal_iff_not_predictable` | `RaylessOrdinals/Answer.lean` | full |
| Remark 5.8 (p. 15), the form with δ = κ + δ′ | α a nonzero limit | `positive_iff` | `RaylessOrdinals/Answer.lean` | partial: the equivalence is formalized, the comparison with the criterion of Atharva is not |
| Remark 5.9 (p. 15), what kind of answer this is | a comment | Paper only | | paper only |

## Ordinals below ω₂

| Paper | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| Theorem 8.1 (p. 24) and Theorem 1.2 (p. 2), the dichotomy | none | `dichotomy` | `RaylessOrdinals/Dichotomy.lean` | full. α < ω₂ is written as \|α\| ≤ ℵ₁ |
| Theorem 8.1 (p. 24), the equivalences | none. The statements concern ordinals of size at most ℵ₁ | `universalFamily_of_not_positive`, `universalFamily_of_predictable_any`, `predictable_aleph_one_iff`, `UniversalFamily.exists_rayless`, `universalFamily_iff_not_threshold`, `strong_failure` | `RaylessOrdinals/Dichotomy.lean` | full, as separate theorems |
| Theorem 8.2 (a) (p. 25) and Theorem 1.2 (p. 2), second case | ℵ₁ slaloms capture every function from ω to ω | `universalFamily_of_slaloms`, `not_threshold_of_slaloms` | `RaylessOrdinals/Slaloms.lean`, `RaylessOrdinals/Dichotomy.lean` | partial: that the hypothesis is equivalent to cof(𝒩) = ℵ₁ is a cited theorem of Bartoszyński |
| Theorem 8.2 (b) (p. 25) and Theorem 1.2 (p. 2), first case | no dominating family of size κ (𝔡 > κ). For the statement on predictable ordinals: κ uncountable | `dominated_of_predictable`, `positive_of_not_dominated` | `RaylessOrdinals/Dichotomy.lean` | full. `Dominated` uses bounds at all places, which for infinite κ is equivalent to bounds at almost all places |
| Lemma 8.3 (p. 25) | β < ω₂ | `exists_layers` | `RaylessOrdinals/Layers.lean` | full |
| Lemma 8.4 (p. 27) | as in the paper | `Clocks.exists_intervals` | `RaylessOrdinals/Clocks.lean` | full |
| Lemma 8.5 (p. 27) | 𝔡 > κ | `Clocks.common_witness`, `exists_common_witness` | `RaylessOrdinals/Clocks.lean` | full |
| Lemma 8.6 (p. 27) | 𝔡 > κ, \|ω^η\| ≤ κ | `exists_chain_bound` | `RaylessOrdinals/Clocks.lean` | full. In Lean for infinite sequences of clocks, which is equivalent |
| Lemma 8.7 (p. 28) | κ regular uncountable, η > 0 | `exists_pools` | `RaylessOrdinals/Pools.lean` | full |
| Proposition 8.8 (p. 29) | κ regular uncountable, \|ω^η\| ≤ κ | `dominated_of_sequences` | `RaylessOrdinals/Domination.lean` | full, as the contrapositive |
| Section 8.5, the selector | some ω^η of size at most ℵ₁ is predictable at ℵ₁, 𝔡 = ℵ₁ | `universalFamily_of_predictable` | `RaylessOrdinals/Search.lean` | full |
| P(ω₁^{ω+2}) in the form of Formal Conjectures fails | ℵ₁ slaloms as above | `Official.not_omega_1_omega_plus_2_of_slaloms` | `RaylessOrdinals/Dichotomy.lean` | addition |

## The consistency strength of U

| Paper | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| Theorem 1.4 (p. 3), Con(ZFC + ω-Erdős) ⟹ Con(ZFC + U) | none | `Interna.relative_consistency` | `Interna/Final.lean` | full |
| Theorem 1.4 (p. 3), the equivalence | none | `Interna.equiconsistency_UNI_ERD` | `Interna/Fuerza.lean` | full |
| Theorem 1.4 (a) (p. 3), as a derivation from ZFC and ERD: some preordered set forces UNI | none | `Interna.erd_derives_forceable` | `Interna/Final.lean` | partial: the statement does not name the set. In the proof it is Fn(θ⁺, 2) |
| Theorem 1.4 (a) (p. 3), for generic extensions | M a model of ZFC, θ → (ω)^{<ω}₂ in M for a set of M, K its successor cardinal in M, G generic over M for Fn(K, 2) | `Interna.Final.uni_ext` | `Interna/Final.lean` | partial: θ⁺ Cohen reals and not θ |
| Theorem 1.4 (a) (p. 3), for exactly θ Cohen reals over V | θ → (ω)^{<ω}₂ | Paper only | | paper only |
| Theorem 1.4 (b) (p. 3) | N a model of ZFC and U | `Interna.erd_L_of_uni` | `Interna/Fuerza.lean` | partial: full in models for the constructible structure on the ordinals of N. That this is the usual L is proved in Section 11 of the paper and not in Lean |
| Section 1, ZFC does not prove U, relative form | Con(ZFC) | `Interna.consistent_not_UNI` | `Interna/Equiconsistencia.lean` | full |
| Section 1, ZFC does not prove U | none in Lean, which proves Con(ZFC) by the model `ZFSet`. In the paper: ZFC is consistent | `Interna.not_proves_UNI` | `Interna/Independencia.lean` | full |
| Section 1, ZFC does not refute U if and only if ZFC + ω-Erdős is consistent | none for the equivalence | `Interna.not_refutes_UNI`, `Interna.not_refutes_UNI_iff` | `Interna/Independencia.lean` | full |
| An ω-Erdős cardinal in Mathlib's universe gives Con(ZFC + U) | θ a cardinal of Mathlib with `ErdosRelation θ` | `Interna.consistent_UNI_of_erdosRelation` | `Interna/Independencia.lean` | addition |

## The sentences

| Claim | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| The sentences for U and for the existence of an ω-Erdős cardinal | definitions | `Interna.UNI`, `Interna.ERD` | `Interna/Sentencias.lean` | full. `ERD` speaks of a set X with X → (ω)^{<ω}₂ and not of a cardinal |
| Their meaning in an arbitrary model | N a model of ZFC | `Interna.realize_UNI`, `Interna.realize_ERD` | `Interna/Sentencias.lean` | full in models |
| Their meaning in Mathlib's universe of sets | none | `Interna.Fidelidad.realize_UNI_iff`, `Interna.Fidelidad.realize_ERD_iff` | `Interna/Fidelidad.lean` | full: equivalent to `Universal` and to ∃ θ, `ErdosRelation θ` |
| Comparison with Formal Conjectures | none | `RaylessOrdinals.Official.universal_iff` | `RaylessOrdinals/OfficialStatement.lean` | full. `IsSuccLimit` excludes 0 |

## Further theorems of ZFC

| Paper | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| P(α), Section 1 | definition | `HasPathOrIndepSetOfType`, `Universal`, `ErdosRelation` | `RaylessOrdinals/Basic.lean` | full. The first one is the text of Formal Conjectures |
| Definition 2.1 (p. 6), normal orders | definition | `NormalOrder` | `RaylessOrdinals/Basic.lean` | full |
| Lemma 2.2 (p. 6), normal orders | G rayless | `exists_normalOrder`, `NormalOrder.rayless` | `RaylessOrdinals/Forest.lean` | full |
| Lemma 2.3 (p. 6), finite sums | α a nonzero limit | `positive_iff_terms`, `positive_of_powers` | `RaylessOrdinals/Sums.lean` | full |
| Lemma 3.1 (p. 7) | type ω^γ with γ > 0, all elements open for p | `Cohen.exists_good` | `RaylessOrdinals/CohenAux2.lean` | full |
| Proposition 3.2 (p. 7), full antichains from generic functions | Martin's axiom for Fn(l, 2) and l dense sets | `Cohen.exists_antichain_power` | `RaylessOrdinals/Cohen.lean` | partial: a consequence of Martin's axiom, not a statement about forcing |
| Theorem 3.3 (a) (p. 8), χ Cohen reals | N a model of ZFC, K the successor cardinal of T in N, G generic over N for Fn(K, 2), sets of size at most T | `Interna.mac_ext`, `Interna.good_small`, `Interna.exists_NO`, `Interna.good_of_ind` | `Interna/Martin.lean`, `Interna/Pequeno.lean`, `Interna/Normal.lean`, `Interna/Pegar.lean` | partial: χ = θ⁺ and \|α\| ≤ θ. Four steps, for which there is no separate combined theorem: Martin's axiom in the extension, antichains for the types ω^δ, normal orders, finite sums. The last three are combined in `Interna.uni_of` |
| Theorem 3.3 (b) (p. 8) | μ ≥ ℵ₀, Martin's axiom for μ dense subsets of Fn(μ, 2), α a nonzero limit, \|α\| ≤ μ | `positive_of_cohenMA`, `positive_of_countable` | `RaylessOrdinals/Cohen.lean` | full |
| Definition 6.1 (p. 15), free sequences | definition | `Free` | `RaylessOrdinals/Basic.lean` | full. Lists take the place of finite sequences |
| Ranks modulo finite sets, Section 6.2, and F_θ | definition. `rankOf` is meaningful only for uncountable index sets | `RankGE`, `rankOf` | `RaylessOrdinals/Basic.lean`, `RaylessOrdinals/SuccessorAux.lean` | full |
| Lemma 6.2 (p. 16), ω-Erdős ⟹ Free | θ → (ω)^{<ω}₂ | `free_of_erdos` | `RaylessOrdinals/Erdos.lean` | full |
| Lemma 6.3 (p. 16) | Free(θ) | `no_rank_of_free` | `RaylessOrdinals/NoRank.lean` | full |
| Lemma 6.4 (p. 17) | as in the paper | `RankGE.absorb` | `RaylessOrdinals/Jump.lean` | full |
| Lemma 6.5 (p. 17) | θ > ℵ₀ | `jump_of_not_free`, `free_iff`, `free_iff_rankOf` | `RaylessOrdinals/Jump.lean`, `RaylessOrdinals/FreeSequences.lean`, `RaylessOrdinals/Successor.lean` | full |
| Lemma 6.6 (p. 17), parallel antichains | κ regular uncountable | `parallel_antichains` | `RaylessOrdinals/Antichains.lean` | full |
| Corollary 6.7 (p. 18) | κ regular uncountable, 0 < q < κ | `setMapping_of_negative` | `RaylessOrdinals/Criterion.lean` | full |
| Lemma 6.8 (p. 18) | κ regular uncountable | `Descent.rankGE_lexp`, `rank_of_setMapping` | `RaylessOrdinals/Descent.lean` | full |
| Theorem 6.9 (p. 19) and Theorem 1.5 (a) (p. 3), P(ω^δ) | Free(θ), δ ≥ θ | `positive_of_free` | `RaylessOrdinals/Main.lean` | full |
| Theorem 6.10 (a) (p. 19) and Theorem 1.5 (a) (p. 3), second part | Free(θ) | `universal_iff_of_free` | `RaylessOrdinals/Main.lean` | full |
| Theorem 6.10 (b) (p. 19), combinatorial part | Free(θ), Martin's axiom for Fn(l, 2) and l dense sets for all infinite l < θ | `universal_of_free_of_cohenMA` | `RaylessOrdinals/Main.lean` | partial: no forcing in this theorem |
| Theorem 6.10 (b) (p. 19), preservation of Free | M a model of ZFC, K the successor cardinal of T in M, Free(K) in M, G generic over M for Fn(K, 2) | `Interna.free_ext` | `Interna/Conserva.lean` | partial: Free(θ⁺) and χ = θ⁺ |
| Definition 7.1 (p. 19) | definition | `SetMapping`, `Obstruction` | `RaylessOrdinals/Basic.lean` | full. In Lean e may be finite in the definition, but all theorems assume ω ≤ e |
| Theorem 7.2 (p. 20), rank criterion | κ regular uncountable, e ≥ ω. Only for (b): \|e\| ≤ κ | `obstruction_of_setMapping`, `setMapping_of_obstruction` | `RaylessOrdinals/Descent.lean`, `RaylessOrdinals/Ascent.lean` | full |
| Lemma 7.3 (p. 20) | κ regular uncountable, bounds on the exponent as in the paper | `Ascent.exists_map_of_rank` | `RaylessOrdinals/AscentAux2.lean` | full |
| Definition 7.4 (p. 21), universal families | definition | `UniversalFamily` | `RaylessOrdinals/UniversalFamily.lean` | full. In Lean κ may also be finite. This case plays no role in the theorems on P(α) |
| Lemma 7.5 (p. 21) | κ infinite with a universal family | `UniversalFamily.exists_graph`, `UniversalFamily.predictable` | `RaylessOrdinals/UniversalFamily.lean` | full |
| Lemma 7.6 (p. 21) | κ regular uncountable, κ^{<κ} = κ | `universalFamily_of_power_le` | `RaylessOrdinals/UniversalFamily.lean` | full |
| Theorem 7.7 (p. 22), the graph | κ regular uncountable, κ^{<κ} = κ | `exists_graph` | `RaylessOrdinals/UniversalFamily.lean` | full |
| Corollary 7.8 (p. 22) | κ regular uncountable, κ^{<κ} = κ | `SetMapping.mul`, `SetMapping.negative` | `RaylessOrdinals/Criterion.lean`, `RaylessOrdinals/UniversalFamily.lean` | full |
| Theorem 7.9 (p. 22), classification | κ regular uncountable, κ^{<κ} = κ, ω ≤ e, \|e\| ≤ κ, 0 < q < κ | `classification` | `RaylessOrdinals/Main.lean` | full |
| Theorem 7.9 (p. 22), P(κ^e·q) without a hypothesis on powers | κ regular uncountable, 0 < q < κ, e not obstructed or e finite and positive | `positive_of_not_obstruction`, `positive_of_finite_exponent` | `RaylessOrdinals/Main.lean` | full |
| Corollary 7.10 (p. 22) and Theorem 1.3 (a), (b) (p. 3) | θ > ℵ₀, 2^θ = θ⁺, ω ≤ e, \|e\| ≤ θ⁺, 0 < q < θ⁺, and the two kinds of exponents of the text | `positive_iff_rankOf_of_limit`, `positive_iff_rankOf_of_succ` | `RaylessOrdinals/Successor.lean` | full |
| Corollary 7.11 (p. 23) and Theorem 1.3 (p. 3), κ = ω₁, positive part | 0 < e ≤ ω + 1, 0 < q < ω₁ | `positive_below` | `RaylessOrdinals/Main.lean` | full |
| Corollary 7.11 (p. 23) and Theorem 1.3 (p. 3), κ = ω₁, equivalence | CH, 0 < e < ω₂, 0 < q < ω₁ | `positive_iff_of_ch` | `RaylessOrdinals/Main.lean` | full |
| P(α) for limit α < ω₁^{ω+2} | α a nonzero limit | `positive_of_lt_threshold` | `RaylessOrdinals/Threshold.lean` | full |
| P(α) ⟺ α < ω₁^{ω+2} for limit α < ω₂ | CH | `positive_iff_lt_threshold` | `RaylessOrdinals/Threshold.lean` | full |
| κ^e·q is predictable if and only if e is obstructed, end of Section 7.2 | κ regular uncountable, κ^{<κ} = κ, ω ≤ e, \|e\| ≤ κ, 0 < q < κ | `predictable_iff_obstruction` | `RaylessOrdinals/Answer.lean` | full |
| Theorem 7.12 (p. 23), the criterion under GCH | 2^θ = θ⁺ for all infinite θ, α a nonzero limit | `positive_iff_of_gch` | `RaylessOrdinals/Complete.lean` | full. The Lean statement writes e as the quotient of δ by κ |
| Lemma 7.13 (p. 24) | A infinite, \|A\| > \|c\|, f ≤ c on A | `not_rankGE_of_le` | `RaylessOrdinals/LeastCandidates.lean` | full. In Lean I = A, and the form in the paper follows by restriction |
| Proposition 7.14 (p. 24) | κ = λ⁺ with λ infinite, or κ a regular uncountable limit cardinal | `not_predictable_of_lt_succ`, `not_predictable_of_lt_limit` | `RaylessOrdinals/LeastCandidates.lean` | full |
| Proposition 9.1 (p. 31) and Theorem 1.5 (b) (p. 3) | θ > ℵ₀, 2^θ = θ⁺, Free(θ) fails | `negative_of_not_free` | `RaylessOrdinals/Main.lean` | full for θ > ℵ₀. For θ = ℵ₀ see the next row |
| Proposition 9.1 (p. 31) for θ = ℵ₀, with b = ω | CH | `negative_of_ch` | `RaylessOrdinals/Main.lean` | full |
| Lemma 9.2 (p. 31) | θ ≥ ℵ₀, Free(θ⁺) | `free_of_free_succ`, `not_free_aleph` | `RaylessOrdinals/Threshold.lean` | full |
| Corollary 9.3 (p. 31), Free(θ) | U, θ > ℵ₀, 2^θ = θ⁺ | `free_of_universal` | `RaylessOrdinals/Main.lean` | full for θ > ℵ₀. For θ = ℵ₀ the hypotheses contradict each other by the next row |
| Corollary 9.3 (p. 31) and Theorem 1.5 (p. 3), 2^{ℵₙ} ≥ ℵₙ₊₂ | U | `aleph_add_two_le_power` | `RaylessOrdinals/Threshold.lean` | full |

## The constructible universe

| Paper | Hypotheses | Lean | File | Coverage |
|---|---|---|---|---|
| Lemma 9.4 (p. 31), Step 1 | M a model of ZFC, some nonempty well-ordered set of M has free sequences | `free_L` | `Interna/BajaL.lean` | partial: in models, and in the conclusion the well-ordered set of L need not be the given one. This suffices for Theorem 9.5 |
| Lemma 9.4 (p. 31), Steps 2 and 3 | N a model of ZFC and V = L, Free(T) for a nonempty well-ordered set T of N | `erd_of_free_cst` | `Interna/ErdosL.lean` | full in models |
| Theorem 9.5 (p. 32), first proof | Jensen's covering theorem and the theory of 0^♯ are cited | Paper only | | paper only. The theorem itself is `Interna.erd_L_of_uni` |
| Lemma 9.6 (p. 32), 2^{ℶ_ω} = (ℶ_ω)⁺ | 0^♯ does not exist. The covering theorem is cited | Paper only | | paper only |
| Remark 9.7 (p. 33), ZFC + U proves Con(ZFC) | facts about inaccessible cardinals in L are cited | Paper only | | paper only |
| Proposition 9.8 (p. 33), measurable cardinals | 2^{ℵ_ω} = ℵ_{ω+1}. Theorems of Koepke are cited | Paper only | | paper only |
| Theorem 10.1 (p. 34), covering | N a model of ZFC, no nonempty well-ordered set of L has free sequences in L, θ a limit ordinal with 2^{ℵ₀} < \|θ\| | `exists_cover` | `Interna/Cubierta.lean` | full in models. The text assumes that θ is a strong limit cardinal |
| Lemma 10.2 (a), (b) (p. 35) | as in Section 10 | `chi_of_not`, `exists_min` | `Interna/Minimo.lean` | full in models |
| Section 10, choice of X ≺ H_ρ and of the embedding j | N a model of ZFC | `exists_cap` | `Interna/Captura.lean` | full in models. The elementary submodel is replaced by the finitely many properties of j that are used |
| Lemma 10.3 (p. 35), lifting | an embedding j as given by `exists_cap` | `exists_lev` | `Interna/Levanta.lean` | full in models |
| Lemma 10.4 (p. 36) | an embedding j as given by `exists_cap` | `Cubierta.cover_large`, `cover_of_lev` | `Interna/Cubierta.lean`, `Interna/Levanta.lean` | full in models |
| Lemma 10.5 (p. 37), fixed point | an embedding j as given by `exists_cap` | `lev_fix` | `Interna/Fijo.lean` | full in models |
| Lemma 10.6 (p. 37), the tree | Free fails for a nonempty well-ordered set | `exists_alg` | `Interna/Arbol.lean` | full in models |
| End of Section 10 | as in Section 10 | `exists_no_move` | `Interna/Punto.lean` | full in models |
| Remark 10.7 (p. 38), the critical sequence | as in Section 10 | Paper only | | paper only. A comment that is not used in a proof |
| 2^θ = θ⁺ from covering, end of the proof of Theorem 9.5 in Section 10 | the conclusion of Theorem 10.1 for θ, θ a strong limit of cofinality ω | `pow_of_cover` | `Interna/Cardinal.lean` | full in models |

The theorems on Section 10 are stated for codings of formulas, hulls and levels that differ in form from those of the text. They have been compared with the
text by AI systems, and in less detail than the other tables. The statement that matters for the result is `Interna.erd_L_of_uni`, which can be read without them.
