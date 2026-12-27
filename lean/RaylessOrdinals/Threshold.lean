import RaylessOrdinals.Main

/-!
# The threshold at `ω₁ ^ (ω + 2)` and the cardinals `ℵₙ`

`P(α)` holds in `ZFC` for all limit ordinals `α < ω₁ ^ (ω + 2)`. Among the limit ordinals of size
at most `ℵ₁` these are all under the continuum hypothesis, while Martin's axiom for `ℵ₁` dense sets
of finite partial functions gives `P(α)` for all of them. No `ℵₙ` has free sequences, so the
universal statement implies `2 ^ ℵₙ ≥ ℵₙ₊₂` for all finite `n`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### The threshold -/

/-- The first uncountable ordinal is not zero. -/
theorem ord_aleph_one_ne_zero : (ℵ₁ : Cardinal.{u}).ord ≠ 0 :=
  (zero_lt_one.trans one_lt_ord_aleph_one).ne'

/-- Division of the exponent by `ω₁`: `ω ^ δ = ω₁ ^ e * ω ^ r` for `δ = ω₁ * e + r`. -/
theorem omega0_opow_eq (δ : Ordinal.{u}) :
    ω ^ δ = (ℵ₁ : Cardinal.{u}).ord ^ (δ / (ℵ₁ : Cardinal.{u}).ord) *
      ω ^ (δ % (ℵ₁ : Cardinal.{u}).ord) := by
  rw [ord_opow aleph0_lt_aleph_one, ← opow_add, div_add_mod]

/-- `P(α)` holds in `ZFC` for all limit ordinals `α < ω₁ ^ (ω + 2)`. -/
theorem positive_of_lt_threshold {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (h : α < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) : HasPathOrIndepSetOfType α := by
  refine positive_of_powers hα fun δ hδ0 hδ => ?_
  have hunc : ℵ₀ < (ℵ₁ : Cardinal.{u}) := aleph0_lt_aleph_one
  have hr : δ % (ℵ₁ : Cardinal.{u}).ord < (ℵ₁ : Cardinal.{u}).ord := mod_lt _ ord_aleph_one_ne_zero
  rcases eq_or_ne (δ / (ℵ₁ : Cardinal.{u}).ord) 0 with he | he
  · have hlt : δ < (ℵ₁ : Cardinal.{u}).ord := by
      have hd := div_add_mod δ (ℵ₁ : Cardinal.{u}).ord
      rw [he, mul_zero, zero_add] at hd
      exact hd ▸ hr
    refine positive_of_countable (isSuccLimit_opow_left isSuccLimit_omega0 hδ0.ne') ?_
    rw [← Order.lt_succ_iff, succ_aleph0]
    exact lt_ord.1 (omega0_opow_lt_ord hunc hlt)
  · rw [omega0_opow_eq δ]
    refine positive_below (pos_iff_ne_zero.2 he) ?_ (opow_pos _ omega0_pos)
      (omega0_opow_lt_ord hunc hr)
    have hlt : δ < (ℵ₁ : Cardinal.{u}).ord * (ω + 2) := by
      rw [← opow_lt_opow_iff_right one_lt_omega0, ← ord_opow hunc]
      exact hδ.trans_lt h
    have he2 := (lt_mul_iff_div_lt ord_aleph_one_ne_zero).1 hlt
    rwa [← one_add_one_eq_two, ← add_assoc, Order.lt_add_one_iff] at he2

/-- Under the continuum hypothesis `ω₁ ^ (ω + 2)` is the exact threshold for limit ordinals of size
at most `ℵ₁`. -/
theorem positive_iff_lt_threshold (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hcard : α.card ≤ ℵ₁) :
    HasPathOrIndepSetOfType α ↔ α < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
  refine ⟨fun hP => ?_, positive_of_lt_threshold hα⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hunc : ℵ₀ < (ℵ₁ : Cardinal.{u}) := aleph0_lt_aleph_one
  have h0 : α ≠ 0 := hα.ne_bot
  have hδ : (ℵ₁ : Cardinal.{u}).ord * (ω + 2) ≤ log ω α := by
    rw [← opow_le_iff_le_log one_lt_omega0 h0, ← ord_opow hunc]
    exact hlt
  have he : ω + 2 ≤ log ω α / (ℵ₁ : Cardinal.{u}).ord :=
    (mul_le_iff_le_div ord_aleph_one_ne_zero).1 hδ
  have hle : log ω α / (ℵ₁ : Cardinal.{u}).ord ≤ α :=
    (div_le_of_le_mul (Ordinal.le_mul_right _ (pos_iff_ne_zero.2 ord_aleph_one_ne_zero))).trans
      ((right_le_opow _ one_lt_omega0).trans (opow_log_le_self ω h0))
  have hmem : (log ω α, α / ω ^ log ω α) ∈ CNF ω α := by
    rw [CNF.ne_zero h0]
    exact List.mem_cons_self
  have hp : HasPathOrIndepSetOfType (ω ^ log ω α) := (positive_iff_terms hα).1 hP _ hmem
  rw [omega0_opow_eq (log ω α)] at hp
  have hω : (0 : Ordinal.{u}) < ω + 2 := omega0_pos.trans_le le_self_add
  have hlt' : (ω : Ordinal.{u}) + 1 < ω + 2 := by simp
  have he' := (positive_iff_of_ch hCH (hω.trans_le he) ((card_le_card hle).trans hcard)
    (opow_pos _ omega0_pos) (omega0_opow_lt_ord hunc (mod_lt _ ord_aleph_one_ne_zero))).1 hp
  exact (he.trans he').not_gt hlt'

/-- Martin's axiom for `ℵ₁` dense sets of finite partial functions gives `P(α)` for all limit
ordinals of size at most `ℵ₁`. -/
theorem positive_of_cohenMA_aleph_one (h : CohenMA (ℵ₁ : Cardinal.{u})) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hcard : α.card ≤ ℵ₁) : HasPathOrIndepSetOfType α :=
  positive_of_cohenMA aleph0_lt_aleph_one.le h hα hcard

/-! ### Free sequences at successors -/

/-- Free sequences at `θ⁺` give free sequences at `θ`. -/
theorem free_of_free_succ {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (h : Free (Order.succ θ)) :
    Free θ := by
  by_contra hn
  have hcard : ∀ a : Ix (Order.succ θ), #(Iio a) ≤ θ := fun a =>
    Order.lt_succ_iff.1 (mk_Iio_ix_lt a)
  rcases hθ.eq_or_lt with rfl | hlt
  · obtain ⟨a, ha⟩ := no_rank_of_free h (ω + 1)
    have : Countable (Iio a) := mk_le_aleph0_iff.1 (hcard a)
    exact ha (fun _ => ω) (fun _ => Order.lt_add_one_iff.2 le_rfl)
      (RankGE.const_of_countable le_rfl _)
  · obtain ⟨b, -, -, hb⟩ := jump_of_not_free hlt hn
    obtain ⟨a, ha⟩ := no_rank_of_free h (b + 1)
    refine ha (fun _ => b) (fun _ => Order.lt_add_one_iff.2 le_rfl) (hb.const_of_card_le ?_)
    rw [mk_ord_toType]
    exact hcard a

/-- No `ℵₙ` with finite `n` has free sequences. -/
theorem not_free_aleph (n : ℕ) : ¬ Free (ℵ_ (n : Ordinal.{u})) := by
  induction n with
  | zero =>
    intro h
    have h' := h.aleph0_lt
    rw [Nat.cast_zero, aleph_zero] at h'
    exact lt_irrefl _ h'
  | succ n ih =>
    intro h
    rw [Nat.cast_add, Nat.cast_one, ← succ_aleph] at h
    exact ih (free_of_free_succ (aleph0_le_aleph _) h)

/-! ### The continuum function below `ℵ_ω` -/

/-- The universal statement refutes `2 ^ ℵₙ = ℵₙ₊₁` for every finite `n`. -/
theorem power_ne_of_universal (hU : Universal.{u}) (n : ℕ) :
    2 ^ (ℵ_ (n : Ordinal.{u})) ≠ ℵ_ (n + 1 : Ordinal.{u}) := by
  intro hpow
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, zero_add, aleph_zero] at hpow
    exact not_ch_of_universal hU hpow
  · refine not_free_aleph n (free_of_universal hU (aleph0_lt_aleph.2 ?_) ?_)
    · exact_mod_cast hn
    · rw [succ_aleph]
      exact hpow

/-- The universal statement implies `ℵₙ₊₂ ≤ 2 ^ ℵₙ` for every finite `n`. -/
theorem aleph_add_two_le_power (hU : Universal.{u}) (n : ℕ) :
    ℵ_ (n + 2 : Ordinal.{u}) ≤ 2 ^ (ℵ_ (n : Ordinal.{u})) := by
  have h1 : ℵ_ (n + 1 : Ordinal.{u}) ≤ 2 ^ (ℵ_ (n : Ordinal.{u})) := by
    rw [← succ_aleph]
    exact Order.succ_le_of_lt (cantor _)
  rw [← one_add_one_eq_two, ← add_assoc, ← succ_aleph]
  exact Order.succ_le_of_lt (lt_of_le_of_ne h1 (power_ne_of_universal hU n).symm)

end RaylessOrdinals
