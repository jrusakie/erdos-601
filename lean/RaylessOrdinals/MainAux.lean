import RaylessOrdinals.Rank

/-!
# Auxiliary facts for the main theorems

Cardinal and ordinal arithmetic, transfer of ranks between index sets, ranks on countable index
sets, and the uncountability of cardinals with free sequences.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A cardinal with free sequences is uncountable. -/
theorem Free.aleph0_lt {θ : Cardinal.{u}} (h : Free θ) : ℵ₀ < θ := by
  by_contra hθ
  have hc : Countable (Ix θ) := by
    rw [← mk_le_aleph0_iff, mk_ord_toType]
    exact not_lt.1 hθ
  obtain ⟨z, -, hz⟩ := h (fun _ => univ) fun _ => countable_univ
  exact hz 0 [] (by simp) (mem_univ _)

/-- `ω ^ κ = κ` for uncountable cardinals. -/
theorem omega0_opow_ord {κ : Cardinal.{u}} (h : ℵ₀ < κ) : ω ^ κ.ord = κ.ord :=
  (isPrincipal_opow_iff_omega0_opow_eq_self (by rwa [lt_ord, card_omega0])).1
    (isPrincipal_opow_ord h.le)

/-- `κ ^ e = ω ^ (κ * e)` for uncountable cardinals. -/
theorem ord_opow {κ : Cardinal.{u}} (h : ℵ₀ < κ) (e : Ordinal.{u}) :
    κ.ord ^ e = ω ^ (κ.ord * e) := by
  rw [opow_mul, omega0_opow_ord h]

/-- `ω ^ r < κ` for `r < κ` and uncountable cardinals `κ`. -/
theorem omega0_opow_lt_ord {κ : Cardinal.{u}} (h : ℵ₀ < κ) {r : Ordinal.{u}} (hr : r < κ.ord) :
    ω ^ r < κ.ord :=
  isPrincipal_opow_ord h.le (by rwa [lt_ord, card_omega0]) hr

/-- Powers of an infinite cardinal with a nonzero exponent are limit ordinals. -/
theorem isSuccLimit_ord_opow {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) {e : Ordinal.{u}} (he : e ≠ 0) :
    Order.IsSuccLimit (κ.ord ^ e) :=
  isSuccLimit_opow_left (isSuccLimit_ord h) he

/-- The size of the ordinal power `κ ^ e` for `|e| ≤ κ`. -/
theorem card_ord_opow_le {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) {e : Ordinal.{u}} (he : e.card ≤ κ) :
    (κ.ord ^ e).card ≤ κ := by
  refine (card_opow_le _ _).trans (max_le h (max_le ?_ he))
  rw [card_ord]

/-- If `2 ^ θ = θ⁺`, then `κ = θ⁺` satisfies `κ ^ x ≤ κ` for `x < κ`. -/
theorem succ_power_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hpow : 2 ^ θ = Order.succ θ)
    (x : Cardinal.{u}) (hx : x < Order.succ θ) : Order.succ θ ^ x ≤ Order.succ θ := by
  have hx' : x ≤ θ := Order.lt_succ_iff.1 hx
  calc Order.succ θ ^ x ≤ Order.succ θ ^ θ :=
        power_le_power_left (Order.bot_lt_succ θ).ne' hx'
    _ = Order.succ θ := by rw [← hpow, ← power_mul, mul_eq_self hθ]

/-- Transfer of a rank to an index set of smaller size. -/
theorem RankGE.exists_comp {A B : Type v} {f : A → Ordinal.{u}} {a : Ordinal.{u}}
    (h : RankGE f a) (hBA : #B ≤ #A) :
    ∃ j : B → A, Function.Injective j ∧ RankGE (f ∘ j) a := by
  obtain ⟨j⟩ := hBA
  exact ⟨j, j.injective, h.comp j j.injective⟩

/-- The rank of a constant function does not decrease when the index set becomes smaller. -/
theorem RankGE.const_of_card_le {A B : Type v} {b a : Ordinal.{u}}
    (h : RankGE (fun _ : A => b) a) (hBA : #B ≤ #A) : RankGE (fun _ : B => b) a := by
  obtain ⟨j, -, hj⟩ := h.exists_comp hBA
  exact hj

/-- A finite-to-one function into `ω` has rank at least every ordinal. -/
theorem RankGE.of_finite_fibers {A : Type v} (a : Ordinal.{u}) (h : A → ℕ)
    (hf : ∀ n, {i | h i = n}.Finite) : RankGE (fun i => (h i : Ordinal.{u})) a := by
  induction a using WellFoundedLT.induction generalizing h with
  | ind a ih =>
    refine ⟨fun b _ i => ((h i - 1 : ℕ) : Ordinal.{u}), fun b _ => ?_, fun b hb => ih b hb _ ?_⟩
    · refine (hf 0).subset fun i hi => ?_
      simp only [mem_ofPred_eq, Nat.cast_lt] at hi ⊢
      omega
    · intro n
      refine ((hf 0).union (hf (n + 1))).subset fun i hi => ?_
      simp only [mem_union, mem_ofPred_eq] at hi ⊢
      omega

/-- On a countable index set every constant function with an infinite value has rank at least every
ordinal. -/
theorem RankGE.const_of_countable {A : Type v} [Countable A] {b : Ordinal.{u}} (hb : ω ≤ b)
    (a : Ordinal.{u}) : RankGE (fun _ : A => b) a := by
  obtain ⟨h, hh⟩ := exists_injective_nat A
  refine (RankGE.of_finite_fibers a h fun n => ?_).mono ?_ le_rfl
  · exact Set.Subsingleton.finite fun i hi j hj => hh (hi.trans hj.symm)
  · convert finite_empty using 1
    ext i
    simpa using ((natCast_lt_omega0 (h i)).le.trans hb)

/-- On an infinite index set no function with values below a finite `n` has rank at least `n`. -/
theorem not_rankGE_nat {A : Type v} [Infinite A] {f : A → Ordinal.{u}} {n : ℕ}
    (hf : ∀ i, f i < n) : ¬ RankGE f n := fun h => by
  have := h.finite
  simp only [not_le.2 (hf _), not_false_eq_true, ofPred_true] at this
  exact infinite_univ this

end RaylessOrdinals
