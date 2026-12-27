import RaylessOrdinals.Basic

/-!
# Elementary properties of ranks modulo finite sets
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- Monotonicity of the rank. -/
theorem RankGE.mono {A : Type v} {f g : A → Ordinal.{u}} {a b : Ordinal.{u}} (h : RankGE f a)
    (hfg : {i | ¬ f i ≤ g i}.Finite) (hba : b ≤ a) : RankGE g b := by
  obtain ⟨k, less, rank⟩ := h
  refine ⟨fun c hc => k c (hc.trans_le hba), fun c hc => ?_, fun c hc => rank c _⟩
  refine ((less c (hc.trans_le hba)).union hfg).subset fun i hi => ?_
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hi (hn.1.trans_le hn.2)

/-- The rank can be pulled back along injections. -/
theorem RankGE.comp {A B : Type v} {f : A → Ordinal.{u}} {a : Ordinal.{u}} (h : RankGE f a)
    (j : B → A) (hj : Function.Injective j) : RankGE (f ∘ j) a := by
  induction h with
  | intro g less _ ih =>
    exact ⟨fun c hc => g c hc ∘ j, fun c hc => (less c hc).preimage hj.injOn, ih⟩

/-- On an infinite set only functions with almost all values at least `n` have rank at least the
finite number `n`. -/
theorem RankGE.finite {A : Type v} {f : A → Ordinal.{u}} {n : ℕ} (h : RankGE f n) :
    {i | ¬ (n : Ordinal.{u}) ≤ f i}.Finite := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, less, rank⟩ := h
    have hn : (n : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by
      exact_mod_cast Nat.lt_succ_self n
    refine ((ih (rank n hn)).union (less n hn)).subset fun i hi => ?_
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
    refine hi ?_
    rw [Nat.cast_add, Nat.cast_one, Order.add_one_le_iff]
    exact hc.1.trans_lt hc.2

/-- A successor step: if a constant function `b` has rank above `b`, so does `b + 1`. -/
theorem RankGE.const_succ {A : Type v} {b : Ordinal.{u}}
    (h : RankGE (fun _ : A => b) (b + 1)) : RankGE (fun _ : A => b + 1) (b + 1 + 1) := by
  refine ⟨fun _ _ _ => b, fun c hc => ?_, fun c hc => h.mono (by simp) ?_⟩
  · simp
  · exact Order.lt_add_one_iff.1 hc

end RaylessOrdinals
