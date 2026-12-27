import RaylessOrdinals.Main

/-!
# The statement in Formal Conjectures

The definition `Official.HasPathOrIndepSetOfType` and the statements marked "official" are copied
from `FormalConjectures/ErdosProblems/601.lean` at commit
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` (Google LLC and contributors, Apache License 2.0). The
complete file is `spec/601.lean.txt`, and `checks/certify.py` compares the two texts.

Formal Conjectures leaves the answer to `erdos_601` open. Nothing here fills that slot.
-/

open Cardinal Ordinal SimpleGraph

namespace RaylessOrdinals.Official

universe u

def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

/-- The predicate of this library is the official one, by definition. -/
theorem hasPathOrIndepSetOfType_iff (α : Ordinal.{u}) :
    HasPathOrIndepSetOfType α ↔ RaylessOrdinals.HasPathOrIndepSetOfType α :=
  Iff.rfl

/-- `Universal`, at universe level `0`, is the official statement `erdos_601.variants.universal`,
by definition. -/
theorem universal_iff :
    (∀ α : Ordinal.{0}, Order.IsSuccLimit α → HasPathOrIndepSetOfType α) ↔ Universal.{0} :=
  Iff.rfl

/-- The exponent in the official statement `omega_1_omega_plus_2` is written with `ω_ 1`, here with
the initial ordinal of `ℵ₁`. -/
theorem omega_1_omega_plus_2_iff :
    HasPathOrIndepSetOfType (ω_ 1 ^ (ω + 2) : Ordinal.{u}) ↔
      RaylessOrdinals.HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) := by
  rw [ord_aleph]
  exact Iff.rfl

/-- The continuum hypothesis refutes the official statement `omega_1_omega_plus_2`. -/
theorem not_omega_1_omega_plus_2_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) :
    ¬ HasPathOrIndepSetOfType (ω_ 1 ^ (ω + 2) : Ordinal.{u}) :=
  fun h => negative_of_ch hCH (omega_1_omega_plus_2_iff.1 h)

/-- The continuum hypothesis refutes the official statement `erdos_601.variants.universal`. -/
theorem not_universal_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{0}) = ℵ₁) :
    ¬ ∀ α : Ordinal.{0}, Order.IsSuccLimit α → HasPathOrIndepSetOfType α :=
  fun h => not_ch_of_universal (universal_iff.1 h) hCH

/-- The official statement `at_omega`. -/
theorem at_omega : HasPathOrIndepSetOfType ω :=
  positive_of_countable isSuccLimit_omega0 card_omega0.le

/-- The official statement `erdos_hajnal_milner_1970`, proved here in `ZFC` from the
classification at `ℵ₁`. -/
theorem erdos_hajnal_milner_1970 :
    ∀ α : Ordinal.{0},
      Order.IsSuccLimit α →
      α < ω_ 1 ^ (ω + 2) →
      HasPathOrIndepSetOfType α := by
  intro α hα hlt
  refine positive_of_powers hα fun δ hδ0 hle => ?_
  have h1 : (ℵ₀ : Cardinal.{0}) < ℵ₁ := aleph0_lt_aleph_one
  have hω1 : (ℵ₁ : Cardinal.{0}).ord ≠ 0 := (isSuccLimit_ord h1.le).ne_bot
  have hr : δ % (ℵ₁ : Cardinal.{0}).ord < (ℵ₁ : Cardinal.{0}).ord := mod_lt _ hω1
  have key : ω ^ δ = (ℵ₁ : Cardinal.{0}).ord ^ (δ / (ℵ₁ : Cardinal.{0}).ord) *
      ω ^ (δ % (ℵ₁ : Cardinal.{0}).ord) := by
    rw [ord_opow h1, ← opow_add, div_add_mod]
  rcases eq_or_ne (δ / (ℵ₁ : Cardinal.{0}).ord) 0 with h0 | h0
  · refine positive_of_countable (isSuccLimit_opow_left isSuccLimit_omega0 hδ0.ne') ?_
    rw [key, h0, opow_zero, one_mul]
    rw [← Order.lt_succ_iff, succ_aleph0]
    exact lt_ord.1 (omega0_opow_lt_ord h1 hr)
  · rw [key]
    refine positive_below (pos_iff_ne_zero.2 h0) ?_ (opow_pos _ omega0_pos)
      (omega0_opow_lt_ord h1 hr)
    have hpow : (ℵ₁ : Cardinal.{0}).ord ^ (δ / (ℵ₁ : Cardinal.{0}).ord) <
        (ℵ₁ : Cardinal.{0}).ord ^ (ω + 2) := by
      refine lt_of_le_of_lt ?_ (hle.trans_lt (by rwa [ord_aleph]))
      rw [key]
      exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    have hlt' := (opow_lt_opow_iff_right
      (one_lt_ord_aleph_one : 1 < (ℵ₁ : Cardinal.{0}).ord)).1 hpow
    have h2 : (ω : Ordinal.{0}) + 2 = ω + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
    rw [h2] at hlt'
    exact Order.lt_add_one_iff.1 hlt'

end RaylessOrdinals.Official
