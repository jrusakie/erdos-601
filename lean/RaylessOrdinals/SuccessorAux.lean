import RaylessOrdinals.Rank

/-!
# The rank of a function on an uncountable set

On an uncountable index set the relation "`g i < f i` for all but finitely many `i`" is well
founded, every function has bounded rank, and `RankGE f a` says that `a` is at most the largest
ordinal `rankOf f` with this property.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- Unfolding of the rank relation. -/
theorem rankGE_iff {A : Type v} {f : A → Ordinal.{u}} {a : Ordinal.{u}} :
    RankGE f a ↔ ∀ b < a, ∃ g : A → Ordinal.{u}, {i | ¬ g i < f i}.Finite ∧ RankGE g b := by
  refine ⟨fun ⟨g, less, rank⟩ b hb => ⟨g b hb, less b hb, rank b hb⟩, fun h => ?_⟩
  choose g less rank using h
  exact ⟨g, less, rank⟩

/-- On an uncountable set there is no infinite sequence of functions that decreases modulo finite
sets. -/
theorem no_descending_seq {A : Type v} [Uncountable A] (f : ℕ → A → Ordinal.{u}) :
    ¬ ∀ n, {i | ¬ f (n + 1) i < f n i}.Finite := by
  intro h
  have hc : (⋃ n, {i | ¬ f (n + 1) i < f n i}).Countable :=
    countable_iUnion fun n => (h n).countable
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ n, {i | ¬ f (n + 1) i < f n i} := by
    by_contra hn
    exact not_countable_univ (hc.mono fun i _ => not_not.1 (not_exists.1 hn i))
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hi
  exact not_strictAnti_of_wellFoundedLT (fun n => f n i) (strictAnti_nat_of_succ_lt hi)

/-- If `f` has rank at least every ordinal, so has some function below `f`. -/
theorem exists_unbounded_below {A : Type u} {f : A → Ordinal.{u}} (h : ∀ a, RankGE f a) :
    ∃ g : A → Ordinal.{u}, {i | ¬ g i < f i}.Finite ∧ ∀ a, RankGE g a := by
  have step : ∀ a : Ordinal.{u}, ∃ g : ∀ i, Iic (f i),
      {i | ¬ (g i : Ordinal.{u}) < f i}.Finite ∧ RankGE (fun i => (g i : Ordinal.{u})) a := by
    intro a
    obtain ⟨g, hg, hr⟩ := rankGE_iff.1 (h (a + 1)) a (Order.lt_add_one_iff.2 le_rfl)
    refine ⟨fun i => ⟨min (g i) (f i), mem_Iic.2 (min_le_right _ _)⟩,
      hg.subset fun i hi hlt => hi ?_,
      hr.mono (hg.subset fun i hi hlt => hi ?_) le_rfl⟩
    · exact (min_le_left _ _).trans_lt hlt
    · exact le_min le_rfl hlt.le
  choose G hG hr using step
  by_contra hno
  have hb : ∀ g : ∀ i, Iic (f i), ∃ b, ∀ a, G a = g → a < b := by
    intro g
    by_contra hg
    push Not at hg
    obtain ⟨a₀, ha₀, -⟩ := hg 0
    refine hno ⟨fun i => g i, ha₀ ▸ hG a₀, fun a => ?_⟩
    obtain ⟨a', ha', hle⟩ := hg a
    exact (ha' ▸ hr a').mono (by simp) hle
  choose B hB using hb
  obtain ⟨c, hc⟩ := bddAbove_of_small (s := range B)
  exact (hB (G c) c rfl).not_ge (hc (mem_range_self _))

/-- On an uncountable set no function has rank at least every ordinal. -/
theorem exists_not_rankGE {A : Type u} [Uncountable A] (f : A → Ordinal.{u}) :
    ∃ a, ¬ RankGE f a := by
  by_contra h
  push Not at h
  let next : {g : A → Ordinal.{u} // ∀ a, RankGE g a} → {g : A → Ordinal.{u} // ∀ a, RankGE g a} :=
    fun g => ⟨(exists_unbounded_below g.2).choose, (exists_unbounded_below g.2).choose_spec.2⟩
  refine no_descending_seq (fun n => (next^[n] ⟨f, h⟩).1) fun n => ?_
  simp only [Function.iterate_succ_apply']
  exact (exists_unbounded_below (next^[n] ⟨f, h⟩).2).choose_spec.1

/-- The rank of `f` modulo finite sets: the largest `a` with `RankGE f a` if the index set is
uncountable (and a junk value otherwise). -/
noncomputable def rankOf {A : Type u} (f : A → Ordinal.{u}) : Ordinal.{u} :=
  sSup {a | RankGE f a}

/-- On an uncountable set `RankGE f a` holds exactly for the ordinals `a` up to `rankOf f`. -/
theorem rankGE_iff_le_rankOf {A : Type u} [Uncountable A] {f : A → Ordinal.{u}}
    {a : Ordinal.{u}} : RankGE f a ↔ a ≤ rankOf f := by
  obtain ⟨c, hc⟩ := exists_not_rankGE f
  have hbdd : BddAbove {a | RankGE f a} := by
    refine ⟨c, fun a ha => ?_⟩
    by_contra hlt
    exact hc (RankGE.mono ha (by simp) (not_le.1 hlt).le)
  refine ⟨fun h => le_csSup hbdd h, fun h => rankGE_iff.2 fun b hb => ?_⟩
  obtain ⟨a', ha', hlt⟩ := exists_lt_of_lt_csSup
    ⟨0, rankGE_iff.2 fun b hb => absurd hb not_lt_zero⟩ (hb.trans_le h)
  exact rankGE_iff.1 ha' b hlt

/-- The value of a constant function on an uncountable set is at most its rank. -/
theorem le_rankOf_const {A : Type u} [Uncountable A] (b : Ordinal.{u}) :
    b ≤ rankOf fun _ : A => b := by
  rw [← rankGE_iff_le_rankOf]
  induction b using WellFoundedLT.induction with
  | ind b ih => exact rankGE_iff.2 fun c hc => ⟨fun _ => c, by simp [hc], ih c hc⟩

end RaylessOrdinals
