import RaylessOrdinals.Basic

/-!
# Closure points

Bounded sets and closure points in a regular uncountable cardinal `κ`. For every function `g` from
finite sequences to points there are arbitrarily large `β` such that `g` maps the finite sequences
of points below `β` to points below `β` (`exists_closed_list`).
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

namespace Closure

/-- A set of fewer than `κ` points below a regular cardinal `κ` has a strict upper bound. -/
theorem exists_strict_bound {κ : Cardinal.{u}} (hκ : κ.IsRegular) {s : Set (Ix κ)} (hs : #s < κ) :
    ∃ c, ∀ x ∈ s, x < c := by
  refine not_isCofinal_iff.mp fun h => ?_
  have := Order.cof_le h
  rw [Ordinal.cof_toType, hκ.cof_ord] at this
  exact this.not_gt hs

/-- There are fewer than `κ` finite sequences of points below a given point. -/
theorem mk_list_Iio_lt {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (c : Ix κ) : #(List (Iio c)) < κ := by
  have h := Cardinal.mk_Iio_lt c (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rw [Cardinal.mk_ord_toType] at h
  exact (Cardinal.mk_list_le_max _).trans_lt (max_lt hunc h)

/-- Above every point `b` below the regular uncountable cardinal `κ` there is a point `β` such that
`g` maps the finite sequences of points below `β` to points below `β`. -/
theorem exists_closed_list {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (g : List (Ix κ) → Ix κ) (b : Ix κ) :
    ∃ β, b < β ∧ ∀ s : List (Ix κ), (∀ x ∈ s, x < β) → g s < β := by
  have : NoMaxOrder (Ix κ) := Cardinal.noMaxOrder hunc.le
  have step : ∀ c : Ix κ, ∃ c', c < c' ∧ ∀ s : List (Ix κ), (∀ x ∈ s, x < c) → g s < c' := by
    intro c
    obtain ⟨d, hd⟩ := exists_strict_bound hκ
      ((Cardinal.mk_range_le (f := fun s : List (Iio c) => g (s.map Subtype.val))).trans_lt
        (mk_list_Iio_lt hunc c))
    obtain ⟨c', hc'⟩ := exists_gt (max c d)
    refine ⟨c', (le_max_left _ _).trans_lt hc', fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ : s ∈ range (List.map (Subtype.val : Iio c → _)) := by
      rw [range_list_map_coe]
      exact hs
    exact (hd _ ⟨t, rfl⟩).trans ((le_max_right _ _).trans_lt hc')
  choose next lt_next bound using step
  let s : ℕ → Ix κ := fun n => next^[n] b
  have hs : ∀ n, s (n + 1) = next (s n) := fun n => Function.iterate_succ_apply' next n b
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by rw [hs]; exact (lt_next _).le
  obtain ⟨c, hc⟩ := exists_strict_bound hκ (s := range s)
    ((Cardinal.mk_le_aleph0_iff.mpr (countable_range s).to_subtype).trans_lt hunc)
  obtain ⟨β, hβ, least⟩ := (wellFounded_lt (α := Ix κ)).has_min {c | ∀ n, s n < c}
    ⟨c, fun n => hc _ ⟨n, rfl⟩⟩
  refine ⟨β, hβ 0, fun l hl => ?_⟩
  have : ∃ n, ∀ x ∈ l, x < s n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨n, hn⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have h : ¬ ∀ n, s n < x := fun h => least x h (hl x List.mem_cons_self)
      obtain ⟨m, hm⟩ := not_forall.mp h
      refine ⟨max n (m + 1), fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ((not_lt.1 hm).trans_lt (by rw [hs]; exact lt_next _)).trans_le
          (mono (le_max_right _ _))
      · exact (hn y hy).trans_le (mono (le_max_left _ _))
  obtain ⟨n, hn⟩ := this
  refine lt_trans ?_ (hβ (n + 1))
  rw [hs]
  exact bound _ _ hn

end Closure

end RaylessOrdinals
