import RaylessOrdinals.Singular
import RaylessOrdinals.Threshold

/-!
# The complete classification under the generalized continuum hypothesis

`P(α)` holds for a limit ordinal `α` if and only if no exponent `δ` in the Cantor normal form of
`α` with `κ = |δ|` regular and uncountable has an infinite obstructed quotient `δ / κ`. Exponents of
countable size are covered by `positive_of_countable`, those of singular size by
`positive_of_singular`, and those of regular uncountable size by `classification`. The hypothesis
is used only for the two instances of cardinal arithmetic proved first.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### Cardinal arithmetic -/

/-- Under the generalized continuum hypothesis `a ^ b ≤ m⁺` for `a, b ≤ m`. -/
theorem power_le_succ_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {a b m : Cardinal.{u}} (hm : ℵ₀ ≤ m) (ha : a ≤ m) (hb : b ≤ m) : a ^ b ≤ Order.succ m := by
  calc a ^ b ≤ m ^ b := power_le_power_right ha
    _ ≤ m ^ m := power_le_power_left (aleph0_pos.trans_le hm).ne' hb
    _ = Order.succ m := by rw [power_self_eq hm, gch m hm]

/-- Under the generalized continuum hypothesis `κ ^ x ≤ κ` for regular uncountable `κ` and
`x < κ`. -/
theorem regular_power_le_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) (x : Cardinal.{u}) (hx : x < κ) :
    κ ^ x ≤ κ := by
  induction x using Cardinal.inductionOn with | _ X
  have hb : ∀ a : Ix κ, #(X → Iio a) ≤ κ := by
    intro a
    have hm : max ℵ₀ (max #(Iio a) #X) < κ := max_lt hunc (max_lt (mk_Iio_ix_lt a) hx)
    rw [← power_def]
    exact (power_le_succ_of_gch gch (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))).trans (Order.succ_le_of_lt hm)
  have hsurj : Function.Surjective
      (fun p : (Σ a : Ix κ, X → Iio a) => fun y => (p.2 y : Ix κ)) := by
    intro f
    obtain ⟨a, ha⟩ := Descent.exists_gt_of_card_lt hκ (S := range f) (mk_range_le.trans_lt hx)
    exact ⟨⟨a, fun y => ⟨f y, ha _ (mem_range_self y)⟩⟩, rfl⟩
  calc κ ^ #X = #(X → Ix κ) := by rw [← power_def, mk_ord_toType]
    _ ≤ #(Σ a : Ix κ, X → Iio a) := mk_le_of_surjective hsurj
    _ = Cardinal.sum fun a : Ix κ => #(X → Iio a) := mk_sigma _
    _ ≤ Cardinal.sum fun _ : Ix κ => κ := sum_le_sum _ _ hb
    _ = κ := by rw [sum_const', mk_ord_toType, mul_eq_self hunc.le]

/-- Under the generalized continuum hypothesis `m ^ cof κ < κ` for singular `κ` and `m < κ`. -/
theorem singular_power_lt_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular) (m : Cardinal.{u}) (hm : m < κ) :
    m ^ κ.ord.cof < κ := by
  have hs := IsSingular.of_not_isRegular hunc.le hsing
  have hlt : max ℵ₀ (max m κ.ord.cof) < κ := max_lt hunc (max_lt hm hs.cof_ord_lt)
  exact (power_le_succ_of_gch gch (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (hs.isSuccLimit.succ_lt hlt)

/-! ### The classification -/

/-- Classification of the principal ordinals `ω ^ δ` under the generalized continuum
hypothesis. -/
theorem positive_opow_iff_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {δ : Ordinal.{u}} (hδ : 0 < δ) :
    HasPathOrIndepSetOfType (ω ^ δ) ↔
      (δ.card.IsRegular → ℵ₀ < δ.card → ω ≤ δ / δ.card.ord →
        ¬ Obstruction δ.card (δ / δ.card.ord)) := by
  rcases le_or_gt δ.card ℵ₀ with hc | hunc
  · refine iff_of_true ?_ fun _ h => absurd h hc.not_gt
    refine positive_of_countable (isSuccLimit_opow_left isSuccLimit_omega0 hδ.ne') ?_
    exact (card_opow_le _ _).trans (max_le le_rfl (max_le card_omega0.le hc))
  by_cases hreg : δ.card.IsRegular
  · have hκ0 : δ.card.ord ≠ 0 := hreg.ord_pos.ne'
    have he0 : 0 < δ / δ.card.ord := (Ordinal.div_pos hκ0).2 (ord_card_le δ)
    have hr := omega0_opow_lt_ord hunc (mod_lt δ hκ0)
    have hq0 : (0 : Ordinal.{u}) < ω ^ (δ % δ.card.ord) := opow_pos _ omega0_pos
    have hcard : (δ / δ.card.ord).card ≤ δ.card :=
      card_le_card (div_le_of_le_mul (Ordinal.le_mul_right _ hreg.ord_pos))
    have key : ω ^ δ = δ.card.ord ^ (δ / δ.card.ord) * ω ^ (δ % δ.card.ord) := by
      rw [ord_opow hunc, ← opow_add, div_add_mod]
    rcases lt_or_ge (δ / δ.card.ord) ω with hfin | hinf
    · refine iff_of_true ?_ fun _ _ h => absurd h hfin.not_ge
      obtain ⟨n, hn⟩ := lt_omega0.1 hfin
      rw [key, hn]
      rw [hn] at he0
      exact positive_of_finite_exponent hreg hunc (by exact_mod_cast he0) hq0 hr
    · have h := classification hreg hunc (regular_power_le_of_gch gch hreg hunc) hinf hcard hq0 hr
      rw [key]
      exact (not_iff_comm.1 h).symm.trans ⟨fun h _ _ _ => h, fun h => h hreg hunc hinf⟩
  · exact iff_of_true
      (positive_of_singular hunc hreg (singular_power_lt_of_gch gch hunc hreg) rfl)
      fun h => absurd h hreg

/-- Complete classification under the generalized continuum hypothesis: `P(α)` holds if and only
if, for every exponent `δ` of the Cantor normal form of `α` such that `κ = |δ|` is regular and
uncountable, the quotient `δ / κ` is finite or not obstructed at `κ`. -/
theorem positive_iff_of_gch (gch : ∀ θ : Cardinal.{u}, ℵ₀ ≤ θ → 2 ^ θ = Order.succ θ)
    {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔
      ∀ p ∈ CNF ω α, p.1.card.IsRegular → ℵ₀ < p.1.card → ω ≤ p.1 / p.1.card.ord →
        ¬ Obstruction p.1.card (p.1 / p.1.card.ord) :=
  (positive_iff_terms hα).trans
    (forall₂_congr fun p hp => positive_opow_iff_of_gch gch (pos_of_mem_CNF hα p hp))

end RaylessOrdinals
