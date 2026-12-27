import RaylessOrdinals.EvasionNecessary
import RaylessOrdinals.EvasionSufficient
import RaylessOrdinals.Singular
import RaylessOrdinals.Threshold

/-!
# The criterion in `ZFC`

`P(α)` holds for a limit ordinal `α` if and only if no term `ω ^ δ` of the Cantor normal form of `α`
is predictable at its cardinality (`positive_iff_not_predictable`). The criterion does not mention
graphs, and no cardinal arithmetic is assumed.

It is a simplified variant of two criteria that Atharva published in December 2026. The paper
describes the relation between them.

The three ingredients are `not_positive_of_predictable`, `predictable_of_not_positive` for terms of
regular size, and the positive theorem for terms of singular size. In a second form
(`positive_iff`) the exponents `δ = κ + δ'` with `κ = |δ|` uncountable are tested with the shorter
ordinal `ω ^ δ'`. The corollaries compare predictability with the rank obstruction and determine the
first predictable ordinal at `ℵ₁` under the continuum hypothesis.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### The criterion -/

/-- `ω ^ (κ + δ) = κ * ω ^ δ` for uncountable cardinals `κ`. -/
theorem omega0_opow_ord_add {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (δ : Ordinal.{u}) :
    ω ^ (κ.ord + δ) = κ.ord * ω ^ δ := by
  rw [opow_add, omega0_opow_ord hunc]

/-- The size of `ω ^ δ` for `|δ| ≤ κ`. -/
theorem card_omega0_opow_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {δ : Ordinal.{u}}
    (hδ : δ.card ≤ κ) : (ω ^ δ).card ≤ κ :=
  (card_opow_le _ _).trans (max_le hκ (max_le (card_omega0.le.trans hκ) hδ))

/-- For regular uncountable `κ` and `1 ≤ |b| ≤ κ`, `P(κ * b)` holds if and only if `b` is not
predictable at `κ`. -/
theorem positive_ord_mul_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {b : Ordinal.{u}} (hb : 0 < b) (hbκ : b.card ≤ κ) :
    HasPathOrIndepSetOfType (κ.ord * b) ↔ ¬ Predictable κ b :=
  ⟨fun h hp => not_positive_ord_mul_of_predictable hunc.le hbκ hp h,
    fun h => by_contra fun hn => h (predictable_of_not_positive hκ hunc hb hbκ hn)⟩

/-- For regular uncountable `κ` and `1 ≤ |b| ≤ κ`, `κ * b` is predictable at `κ` if and only if `b`
is. -/
theorem predictable_ord_mul_iff {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {b : Ordinal.{u}} (hb : 0 < b) (hbκ : b.card ≤ κ) :
    Predictable κ (κ.ord * b) ↔ Predictable κ b := by
  refine ⟨fun h => predictable_of_not_positive hκ hunc hb hbκ ?_, fun h => h.ord_mul hκ.pos⟩
  refine not_positive_of_predictable hunc.le ?_ h
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hbκ).trans (mul_eq_self hunc.le).le

/-- If `κ > ℵ₀` is not regular and `|δ| ≤ κ`, then `P(ω ^ (κ + δ))` holds. -/
theorem positive_ord_add_of_singular {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    {δ : Ordinal.{u}} (hδ : δ.card ≤ κ) : HasPathOrIndepSetOfType (ω ^ (κ.ord + δ)) :=
  positive_of_singular hunc hsing (by rw [card_add, card_ord, add_eq_left hunc.le hδ])

/-- Nothing of the form `ω ^ δ` with `|δ| ≤ κ` is predictable at a singular cardinal `κ`. -/
theorem not_predictable_of_singular {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    {δ : Ordinal.{u}} (hδ : δ.card ≤ κ) : ¬ Predictable κ (ω ^ δ) := by
  intro h
  refine not_positive_ord_mul_of_predictable hunc.le (card_omega0_opow_le hunc.le hδ) h ?_
  rw [← omega0_opow_ord_add hunc]
  exact positive_ord_add_of_singular hunc hsing hδ

/-- For every uncountable cardinal `κ` and `|δ| ≤ κ`, `P(ω ^ (κ + δ))` holds if and only if
`ω ^ δ` is not predictable at `κ`. -/
theorem positive_opow_ord_add_iff {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) {δ : Ordinal.{u}}
    (hδ : δ.card ≤ κ) :
    HasPathOrIndepSetOfType (ω ^ (κ.ord + δ)) ↔ ¬ Predictable κ (ω ^ δ) := by
  by_cases hreg : κ.IsRegular
  · rw [omega0_opow_ord_add hunc]
    exact positive_ord_mul_iff hreg hunc (opow_pos _ omega0_pos)
      (card_omega0_opow_le hunc.le hδ)
  · exact iff_of_true (positive_ord_add_of_singular hunc hreg hδ)
      (not_predictable_of_singular hunc hreg hδ)

/-- The size of `ω ^ δ` for uncountable `δ`. -/
theorem card_omega0_opow {δ : Ordinal.{u}} (hunc : ℵ₀ < δ.card) : (ω ^ δ).card = δ.card :=
  (card_omega0_opow_le hunc.le le_rfl).antisymm (card_le_card (right_le_opow δ one_lt_omega0))

/-- The complete criterion in `ZFC` for the principal ordinals: `P(ω ^ δ)` holds if and only if
`ω ^ δ` is not predictable at its cardinality. -/
theorem positive_opow_iff_not_predictable {δ : Ordinal.{u}} (hδ : 0 < δ) :
    HasPathOrIndepSetOfType (ω ^ δ) ↔ ¬ Predictable (ω ^ δ).card (ω ^ δ) := by
  have hinf : ℵ₀ ≤ (ω ^ δ).card := by
    rw [← card_omega0]
    exact card_le_card (left_le_opow ω hδ)
  refine ⟨fun h hp => not_positive_of_predictable hinf le_rfl hp h, fun h => ?_⟩
  rcases le_or_gt δ.card ℵ₀ with hc | hunc
  · exact positive_of_countable (isSuccLimit_opow_left isSuccLimit_omega0 hδ.ne')
      (card_omega0_opow_le le_rfl hc)
  · rw [card_omega0_opow hunc] at h
    have key := Ordinal.add_sub_cancel_of_le (ord_card_le δ)
    rw [← key]
    refine (positive_opow_ord_add_iff hunc (card_le_card (sub_le_self _ _))).2 fun hp => h ?_
    have := hp.ord_mul (aleph0_pos.trans hunc)
    rwa [← omega0_opow_ord_add hunc, key] at this

/-- The complete criterion in `ZFC`: `P(α)` holds for a limit ordinal `α` if and only if no term
`ω ^ δ` of the Cantor normal form of `α` is predictable at its cardinality. -/
theorem positive_iff_not_predictable {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔
      ∀ p ∈ CNF ω α, ¬ Predictable (ω ^ p.1).card (ω ^ p.1) :=
  (positive_iff_terms hα).trans
    (forall₂_congr fun p hp => positive_opow_iff_not_predictable (pos_of_mem_CNF hα p hp))

/-- The criterion for the principal ordinals in terms of the exponent. -/
theorem positive_opow_iff {δ : Ordinal.{u}} (hδ : 0 < δ) :
    HasPathOrIndepSetOfType (ω ^ δ) ↔
      (ℵ₀ < δ.card → ¬ Predictable δ.card (ω ^ (δ - δ.card.ord))) := by
  rcases le_or_gt δ.card ℵ₀ with hc | hunc
  · exact iff_of_true (positive_of_countable (isSuccLimit_opow_left isSuccLimit_omega0 hδ.ne')
      (card_omega0_opow_le le_rfl hc)) fun h => absurd h hc.not_gt
  · have h := positive_opow_ord_add_iff hunc (card_le_card (sub_le_self δ δ.card.ord))
    rw [Ordinal.add_sub_cancel_of_le (ord_card_le δ)] at h
    exact h.trans ⟨fun h _ => h, fun h => h hunc⟩

/-- The second form of the criterion: `P(α)` holds for a limit ordinal `α` if and only if, for every
exponent `δ` of the Cantor normal form of `α` such that `κ = |δ|` is uncountable, `ω ^ δ'` is not
predictable at `κ`, where `δ = κ + δ'`. -/
theorem positive_iff {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔
      ∀ p ∈ CNF ω α, ℵ₀ < p.1.card → ¬ Predictable p.1.card (ω ^ (p.1 - p.1.card.ord)) :=
  (positive_iff_terms hα).trans
    (forall₂_congr fun p hp => positive_opow_iff (pos_of_mem_CNF hα p hp))

/-- The universal statement says that no infinite ordinal is predictable at its cardinality. -/
theorem universal_iff_not_predictable :
    Universal.{u} ↔ ∀ b : Ordinal.{u}, ω ≤ b → ¬ Predictable b.card b := by
  refine ⟨fun hU b hb hp => ?_, fun h α hα => (positive_iff_not_predictable hα).2 fun p hp =>
    h _ (left_le_opow ω (pos_of_mem_CNF hα p hp))⟩
  have hinf : ℵ₀ ≤ b.card := by
    rw [← card_omega0]
    exact card_le_card hb
  exact not_positive_ord_mul_of_predictable hinf le_rfl hp
    (hU _ (isSuccLimit_mul_left (isSuccLimit_ord hinf) (omega0_pos.trans_le hb)))

/-! ### Cardinals at which nothing is predictable -/

/-- The ordinal `0` is not predictable at an infinite cardinal. -/
theorem Predictable.pos {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {b : Ordinal.{u}}
    (h : Predictable κ b) : 0 < b := by
  obtain ⟨w, -, hg⟩ := h
  have hne : Nonempty (Ix κ) := by
    rw [← mk_ne_zero_iff, mk_ord_toType]
    exact (aleph0_pos.trans_le hκ).ne'
  exact pos_iff_ne_zero.2 fun h0 => not_lt_zero ((hg fun _ => hne.some).trans_eq h0)

/-- Nothing countable is predictable at `ℵ₀`. -/
theorem not_predictable_of_countable {b : Ordinal.{u}} (hb : b.card ≤ ℵ₀) :
    ¬ Predictable ℵ₀ b := by
  intro h
  refine not_positive_ord_mul_of_predictable le_rfl hb h (positive_of_countable
    (isSuccLimit_mul_left (isSuccLimit_ord le_rfl) (h.pos le_rfl)) ?_)
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hb).trans aleph0_mul_aleph0.le

/-- Nothing of the form `ω ^ δ` with countable `δ` is predictable at `ℵ₀`. -/
theorem not_predictable_aleph0 {δ : Ordinal.{u}} (hδ : δ.card ≤ ℵ₀) :
    ¬ Predictable ℵ₀ (ω ^ δ) :=
  not_predictable_of_countable (card_omega0_opow_le le_rfl hδ)

/-! ### Predictability and the rank obstruction -/

/-- The size of short multiples of powers of `κ`. -/
theorem card_ord_opow_mul_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {η q : Ordinal.{u}}
    (hη : η.card ≤ κ) (hq : q < κ.ord) : (κ.ord ^ η * q).card ≤ κ := by
  rw [card_mul]
  exact (mul_le_mul' (card_ord_opow_le hκ hη) (lt_ord.1 hq).le).trans (mul_eq_self hκ).le

/-- An infinite power of `κ` absorbs a factor `κ` on the left. -/
theorem ord_mul_opow_mul {κ : Cardinal.{u}} {η : Ordinal.{u}} (hη : ω ≤ η) (q : Ordinal.{u}) :
    κ.ord * (κ.ord ^ η * q) = κ.ord ^ η * q := by
  rw [← mul_assoc, ← opow_one_add, one_add_of_omega0_le hη]

/-- Short multiples of finite powers of a regular uncountable cardinal are not predictable. -/
theorem not_predictable_of_finite {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η q : Ordinal.{u}} (hη : η < ω) (hq0 : 0 < q) (hq : q < κ.ord) :
    ¬ Predictable κ (κ.ord ^ η * q) := by
  obtain ⟨n, rfl⟩ := lt_omega0.1 hη
  intro h
  refine not_positive_ord_mul_of_predictable hunc.le (card_ord_opow_mul_le hunc.le ?_ hq) h ?_
  · rw [card_nat]
    exact (natCast_lt_aleph0.trans hunc).le
  · have hP := positive_of_finite_exponent hκ hunc (n := 1 + n) (by omega) hq0 hq
    rwa [Nat.cast_add, Nat.cast_one, opow_one_add, mul_assoc] at hP

/-- If `κ ^ η * q` is predictable at the regular uncountable cardinal `κ`, for `ω ≤ η` and
`0 < q < κ`, then the exponent `η = 1 + η` is obstructed at `κ`. This holds in `ZFC`. -/
theorem obstruction_of_predictable {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η q : Ordinal.{u}} (hη : ω ≤ η) (hcard : η.card ≤ κ) (hq0 : 0 < q) (hq : q < κ.ord)
    (h : Predictable κ (κ.ord ^ η * q)) : Obstruction κ η := by
  by_contra hO
  refine not_positive_ord_mul_of_predictable hunc.le (card_ord_opow_mul_le hunc.le hcard hq) h ?_
  rw [ord_mul_opow_mul hη]
  exact positive_of_not_obstruction hκ hunc hη hq0 hq hO

/-- If `κ^{<κ} = κ`, predictability of short multiples of infinite powers of `κ` is the rank
obstruction. -/
theorem predictable_iff_obstruction {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {η q : Ordinal.{u}} (hη : ω ≤ η)
    (hcard : η.card ≤ κ) (hq0 : 0 < q) (hq : q < κ.ord) :
    Predictable κ (κ.ord ^ η * q) ↔ Obstruction κ η := by
  refine ⟨obstruction_of_predictable hκ hunc hη hcard hq0 hq, fun h => ?_⟩
  refine predictable_of_not_positive hκ hunc
    (mul_pos (opow_pos _ hκ.ord_pos) hq0) (card_ord_opow_mul_le hunc.le hcard hq) ?_
  rw [ord_mul_opow_mul hη]
  exact (classification hκ hunc hpow hη hcard hq0 hq).2 h

/-! ### The first uncountable cardinal -/

/-- The exponent `ω + 2` has size at most `ℵ₁`. -/
theorem card_omega0_add_two_le : ((ω : Ordinal.{u}) + 2).card ≤ ℵ₁ := by
  rw [card_add, card_ofNat, card_omega0]
  exact (add_le_of_le le_rfl le_rfl (natCast_lt_aleph0 (n := 2)).le).trans
    aleph0_lt_aleph_one.le

/-- In `ZFC` no ordinal below `ω₁ ^ (ω + 2)` is predictable at `ℵ₁`. -/
theorem not_predictable_of_lt_threshold {b : Ordinal.{u}}
    (hb : b < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) : ¬ Predictable ℵ₁ b := by
  intro h
  have hunc : ℵ₀ < (ℵ₁ : Cardinal.{u}) := aleph0_lt_aleph_one
  refine not_positive_ord_mul_of_predictable hunc.le
    ((card_le_card hb.le).trans (card_ord_opow_le hunc.le card_omega0_add_two_le)) h
    (positive_of_lt_threshold (isSuccLimit_mul_left (isSuccLimit_ord hunc.le) (h.pos hunc.le)) ?_)
  have hω : ω ≤ (ω : Ordinal.{u}) + 2 := le_self_add
  have habs := ord_mul_opow_mul (κ := ℵ₁) hω 1
  rw [mul_one] at habs
  rw [← habs]
  exact (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 ord_aleph_one_ne_zero)).2 hb

/-- In `ZFC` the ordinal `ω₁ ^ (ω + 1)` is not predictable at `ℵ₁`. -/
theorem not_predictable_opow_omega0_add_one :
    ¬ Predictable ℵ₁ ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 1)) :=
  not_predictable_of_lt_threshold ((opow_lt_opow_iff_right one_lt_ord_aleph_one).2 (by simp))

/-- Under the continuum hypothesis `ω₁ ^ (ω + 2)` is predictable at `ℵ₁`. By
`not_predictable_of_lt_threshold` it is the least predictable ordinal at `ℵ₁`. -/
theorem predictable_threshold_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) :
    Predictable ℵ₁ ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) := by
  have h := (predictable_iff_obstruction isRegular_aleph_one aleph0_lt_aleph_one
    (aleph_one_power_le hCH) le_self_add card_omega0_add_two_le zero_lt_one
    one_lt_ord_aleph_one).2 (obstruction_aleph_one (by simp))
  rwa [mul_one] at h

/-- Martin's axiom for `ℵ₁` dense sets of finite partial functions implies that no ordinal of size
at most `ℵ₁` is predictable at `ℵ₁`. -/
theorem not_predictable_of_cohenMA (hMA : CohenMA (ℵ₁ : Cardinal.{u})) {b : Ordinal.{u}}
    (hb : b.card ≤ ℵ₁) : ¬ Predictable ℵ₁ b := by
  intro h
  have hunc : ℵ₀ < (ℵ₁ : Cardinal.{u}) := aleph0_lt_aleph_one
  refine not_positive_ord_mul_of_predictable hunc.le hb h (positive_of_cohenMA_aleph_one hMA
    (isSuccLimit_mul_left (isSuccLimit_ord hunc.le) (h.pos hunc.le)) ?_)
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hb).trans (mul_eq_self hunc.le).le

/-- Martin's axiom for `ℵ₁` dense sets of finite partial functions implies that `ω₁ ^ (ω + 2)` is
not predictable at `ℵ₁`. -/
theorem not_predictable_threshold_of_cohenMA (hMA : CohenMA (ℵ₁ : Cardinal.{u})) :
    ¬ Predictable ℵ₁ ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) :=
  not_predictable_of_cohenMA hMA
    (card_ord_opow_le aleph0_lt_aleph_one.le card_omega0_add_two_le)

end RaylessOrdinals
