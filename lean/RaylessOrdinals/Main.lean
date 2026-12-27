import RaylessOrdinals.Criterion
import RaylessOrdinals.UniversalFamily
import RaylessOrdinals.Descent
import RaylessOrdinals.Ascent
import RaylessOrdinals.FreeSequences
import RaylessOrdinals.Cohen
import RaylessOrdinals.MainAux

/-!
# Main theorems

Positivity above a cardinal with free sequences, the reduction of the universal statement, the
classification of short multiples of powers, and the consequences under the continuum hypothesis.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-! ### Positivity above a cardinal with free sequences -/

/-- There is no finite set mapping on the ordinal `1`. -/
theorem not_setMapping_one {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : ¬ SetMapping κ 1 := by
  rintro ⟨F, hF⟩
  have hinf : Infinite (Ix κ) := by rwa [infinite_iff, mk_ord_toType]
  have hne : Nonempty (1 : Ordinal.{u}).ToType := by
    rw [← mk_ne_zero_iff, mk_toType, card_one]
    exact one_ne_zero
  obtain ⟨x⟩ := hne
  refine (F x).finite_toSet.not_infinite ?_
  convert infinite_univ (α := Ix κ)
  refine eq_univ_of_forall fun i => ?_
  by_contra hi
  have h0 := type_eq_zero_iff_isEmpty.1 (Order.lt_one_iff.1 (hF i))
  exact h0.elim ⟨x, hi⟩

/-- If some set `J` of size less than `κ` carries no function into `η` of rank at least `η`, then
`P(κ * (κ ^ η * q))` holds for `0 < q < κ`. -/
theorem positive_of_no_rank {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η q : Ordinal.{u}} (hq0 : 0 < q) (hq : q < κ.ord) {J : Type u} (hJ : #J < κ)
    (h : ∀ w : J → Ordinal.{u}, (∀ i, w i < η) → ¬ RankGE w η) :
    HasPathOrIndepSetOfType (κ.ord * (κ.ord ^ η * q)) := by
  by_contra hP
  have hS := setMapping_of_negative hκ hunc hq0 hq hP
  rcases eq_or_ne η 0 with rfl | h0
  · rw [opow_zero] at hS
    exact not_setMapping_one hunc.le hS
  · obtain ⟨w, hw, hr⟩ := rank_of_setMapping hκ hunc (pos_iff_ne_zero.2 h0) hS
    obtain ⟨j⟩ : Nonempty (J ↪ Ix κ) := by
      rw [← Cardinal.le_def, mk_ord_toType]
      exact hJ.le
    refine h (fun x => w (j x)) (fun x => hw _) ?_
    exact (hr (range j) (mk_range_le.trans_lt hJ)).comp (fun x => ⟨j x, mem_range_self x⟩)
      fun x y hxy => j.injective (congrArg Subtype.val hxy)

/-- Proper initial segments of `θ` have size less than `θ`. -/
theorem mk_Iio_ix_lt {θ : Cardinal.{u}} (a : Ix θ) : #(Iio a) < θ := by
  have := mk_Iio_lt a (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at this

/-- If `Free θ` holds, then `P(ω ^ δ)` holds for every `δ ≥ θ`. -/
theorem positive_of_free {θ : Cardinal.{u}} (h : Free θ) {δ : Ordinal.{u}} (hδ : θ.ord ≤ δ) :
    HasPathOrIndepSetOfType (ω ^ δ) := by
  have hθ := h.aleph0_lt
  have hθ0 : θ.ord ≠ 0 := (isSuccLimit_ord hθ.le).ne_bot
  have hr : δ % θ.ord < θ.ord := mod_lt _ hθ0
  have hg : 0 < δ / θ.ord := (Ordinal.div_pos hθ0).2 hδ
  rcases isRegular_or_isSingular hθ.le with hreg | hsing
  · obtain ⟨a, ha⟩ := no_rank_of_free h (δ / θ.ord - 1)
    have key : ω ^ δ = θ.ord * (θ.ord ^ (δ / θ.ord - 1) * ω ^ (δ % θ.ord)) := by
      rw [← mul_assoc, ← opow_one_add, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 hg),
        ord_opow hθ, ← opow_add, div_add_mod]
    rw [key]
    exact positive_of_no_rank hreg hθ (opow_pos _ omega0_pos) (omega0_opow_lt_ord hθ hr)
      (mk_Iio_ix_lt a) ha
  · obtain ⟨a, ha⟩ := no_rank_of_free h (θ.ord * (δ / θ.ord))
    set l : Cardinal.{u} := max ℵ₀ (max #(Iio a) (δ % θ.ord).card) with hl
    have hlθ : l < θ := max_lt hθ (max_lt (mk_Iio_ix_lt a) (lt_ord.1 hr))
    have hκθ : Order.succ l < θ := hsing.isSuccLimit.succ_lt hlθ
    have hκ : (Order.succ l).IsRegular := isRegular_succ (le_max_left _ _)
    have hunc : ℵ₀ < Order.succ l := Order.lt_succ_iff.2 (le_max_left _ _)
    have hrκ : δ % θ.ord < (Order.succ l).ord :=
      lt_ord.2 (Order.lt_succ_iff.2 ((le_max_right _ _).trans (le_max_right _ _)))
    have hJ : #(Iio a) < Order.succ l :=
      Order.lt_succ_iff.2 ((le_max_left _ _).trans (le_max_right _ _))
    have habs : (Order.succ l).ord * (θ.ord * (δ / θ.ord)) = θ.ord * (δ / θ.ord) := by
      rw [← mul_assoc, isPrincipal_mul_iff_mul_left_eq.1 (isPrincipal_mul_ord hθ.le) _
        hκ.ord_pos (ord_lt_ord.2 hκθ)]
    have hω : ω ≤ θ.ord * (δ / θ.ord) :=
      (omega0_le_ord.2 hθ.le).trans (Ordinal.le_mul_left _ hg)
    have key : ω ^ δ = (Order.succ l).ord *
        ((Order.succ l).ord ^ (θ.ord * (δ / θ.ord)) * ω ^ (δ % θ.ord)) := by
      rw [← mul_assoc, ← opow_one_add, one_add_of_omega0_le hω, ord_opow hunc, habs, ← opow_add,
        div_add_mod]
    rw [key]
    exact positive_of_no_rank hκ hunc (opow_pos _ omega0_pos) (omega0_opow_lt_ord hunc hrκ) hJ ha

/-- Under `Free θ` the universal statement reduces to limit ordinals below `θ`. -/
theorem universal_iff_of_free {θ : Cardinal.{u}} (h : Free θ) :
    Universal.{u} ↔ ∀ α : Ordinal.{u}, α < θ.ord → Order.IsSuccLimit α →
      HasPathOrIndepSetOfType α := by
  refine ⟨fun hU α _ hα => hU α hα, fun H α hα => positive_of_powers hα fun δ hδ0 _ => ?_⟩
  rcases le_or_gt θ.ord δ with hδ | hδ
  · exact positive_of_free h hδ
  · exact H _ (omega0_opow_lt_ord h.aleph0_lt hδ)
      (isSuccLimit_opow_left isSuccLimit_omega0 hδ0.ne')

/-- The combinatorial core of the consistency proof. -/
theorem universal_of_free_of_cohenMA {θ : Cardinal.{u}} (h : Free θ)
    (hMA : ∀ l : Cardinal.{u}, ℵ₀ ≤ l → l < θ → CohenMA l) : Universal.{u} := by
  refine (universal_iff_of_free h).2 fun α hα hlim => ?_
  have hl : ℵ₀ ≤ α.card := by
    rw [← ord_le, ord_aleph0]
    exact omega0_le_of_isSuccLimit hlim
  exact positive_of_cohenMA hl (hMA _ hl (lt_ord.1 hα)) hlim le_rfl

/-! ### The classification -/

/-- The part of the classification that holds in `ZFC`: if `e ≥ ω` is not obstructed at the regular
uncountable cardinal `κ`, then `P(κ ^ e * q)` holds for `0 < q < κ`. -/
theorem positive_of_not_obstruction {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {e q : Ordinal.{u}} (he : ω ≤ e) (hq0 : 0 < q) (hq : q < κ.ord) (h : ¬ Obstruction κ e) :
    HasPathOrIndepSetOfType (κ.ord ^ e * q) := by
  by_contra hP
  rw [← one_add_of_omega0_le he, opow_one_add, mul_assoc] at hP
  exact h (obstruction_of_setMapping hκ hunc he (setMapping_of_negative hκ hunc hq0 hq hP))

/-- Classification of short multiples of powers of a regular `κ` with `κ^{<κ} = κ`. -/
theorem classification {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {e q : Ordinal.{u}} (he : ω ≤ e)
    (hcard : e.card ≤ κ) (hq0 : 0 < q) (hq : q < κ.ord) :
    ¬ HasPathOrIndepSetOfType (κ.ord ^ e * q) ↔ Obstruction κ e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hO
    exact h (positive_of_not_obstruction hκ hunc he hq0 hq hO)
  · have hS := setMapping_of_obstruction hκ hunc he hcard h
    refine (hS.mul hκ hunc (omega0_pos.trans_le he) hq0 hq).negative hκ hunc hpow ?_
    rw [card_mul]
    exact (mul_le_mul' (card_ord_opow_le hunc.le hcard) (lt_ord.1 hq).le).trans
      (mul_eq_self hunc.le).le

/-- Short multiples of finite powers are positive in `ZFC`. -/
theorem positive_of_finite_exponent {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {n : ℕ} (hn : 0 < n) {q : Ordinal.{u}} (hq0 : 0 < q) (hq : q < κ.ord) :
    HasPathOrIndepSetOfType (κ.ord ^ (n : Ordinal.{u}) * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [Nat.cast_add, Nat.cast_one, opow_one_add, mul_assoc]
  refine positive_of_no_rank hκ hunc hq0 hq (J := ULift.{u} ℕ) (by simpa using hunc) ?_
  exact fun w hw => not_rankGE_nat hw

/-! ### The lower bound -/

/-- The combinatorial core of the lower bound. -/
theorem negative_of_not_free {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) (hpow : 2 ^ θ = Order.succ θ)
    (h : ¬ Free θ) : ∃ b : Ordinal.{u}, ω ≤ b ∧ b.card ≤ θ ∧
      ¬ HasPathOrIndepSetOfType ((Order.succ θ).ord ^ (b + 2)) := by
  obtain ⟨b, hb, hcard, hr⟩ := jump_of_not_free hθ h
  refine ⟨b, hb, hcard, ?_⟩
  have hκ : (Order.succ θ).IsRegular := isRegular_succ hθ.le
  have hunc : ℵ₀ < Order.succ θ := hθ.trans (Order.lt_succ θ)
  have he : b + 2 = b + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  have hcard' : (b + 2).card ≤ Order.succ θ := by
    rw [card_add, card_ofNat]
    exact (add_le_of_le hθ.le hcard ((natCast_lt_aleph0 (n := 2)).le.trans hθ.le)).trans
      (Order.le_succ θ)
  have hO : Obstruction (Order.succ θ) (b + 2) := by
    refine Or.inr ⟨b + 1, he, fun hlim => ?_, fun A hA => ?_⟩
    · exact absurd hlim (Order.not_isSuccLimit_add_one b)
    · refine hr.const_succ.const_of_card_le ?_
      rw [mk_ord_toType]
      exact Order.lt_succ_iff.1 hA
  have hωe : ω ≤ b + 2 := hb.trans le_self_add
  exact (setMapping_of_obstruction hκ hunc hωe hcard' hO).negative hκ hunc
    (succ_power_le hθ.le hpow) (card_ord_opow_le hunc.le hcard')

/-- The universal statement implies `Free θ` whenever `2 ^ θ = θ⁺`. -/
theorem free_of_universal (hU : Universal.{u}) {θ : Cardinal.{u}} (hθ : ℵ₀ < θ)
    (hpow : 2 ^ θ = Order.succ θ) : Free θ := by
  by_contra h
  obtain ⟨b, hb, -, hn⟩ := negative_of_not_free hθ hpow h
  refine hn (hU _ (isSuccLimit_ord_opow (hθ.le.trans (Order.le_succ θ)) ?_))
  exact ((omega0_pos.trans_le hb).trans_le le_self_add).ne'

/-! ### The first uncountable cardinal -/

/-- Under the continuum hypothesis `ℵ₁ ^ x ≤ ℵ₁` for `x < ℵ₁`. -/
theorem aleph_one_power_le (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) (x : Cardinal.{u}) (hx : x < ℵ₁) :
    (ℵ₁ : Cardinal.{u}) ^ x ≤ ℵ₁ := by
  rw [← succ_aleph0] at *
  exact succ_power_le le_rfl hCH x hx

/-- `1 < ω₁`, in the form used for the multiplier `q = 1`. -/
theorem one_lt_ord_aleph_one : 1 < (ℵ₁ : Cardinal.{u}).ord := by
  rw [lt_ord, card_one]
  exact one_lt_aleph0.trans aleph0_lt_aleph_one

/-- The exponents `ω` and `ω + 1` are not obstructed at `ℵ₁`. -/
theorem not_obstruction_aleph_one {e : Ordinal.{u}} (h0 : ω ≤ e) (he : e ≤ ω + 1) :
    ¬ Obstruction (ℵ₁ : Cardinal.{u}) e := by
  rintro (⟨δ, hδ, hδe, w, hw, hr⟩ | ⟨b, rfl, hb, -⟩)
  · have hδω : δ = ω := by
      refine le_antisymm ?_ (omega0_le_of_isSuccLimit hδ)
      rcases hδe with rfl | ⟨rfl, -⟩
      · rcases he.lt_or_eq with h | rfl
        · exact Order.lt_add_one_iff.1 h
        · exact absurd hδ (Order.not_isSuccLimit_add_one ω)
      · exact Order.lt_add_one_iff.1 ((Order.lt_add_one_iff.2 le_rfl).trans_le he)
    subst hδω
    choose n hn using fun i => lt_omega0.1 (hw i)
    have hunc : Uncountable (Ix (ℵ₁ : Cardinal.{u})) := by
      rw [← aleph0_lt_mk_iff, mk_ord_toType]
      exact aleph0_lt_aleph_one
    obtain ⟨⟨m⟩, hm⟩ := exists_uncountable_fiber (fun i => ULift.up.{u} (n i)) (by simp)
    let j : ℕ → Ix (ℵ₁ : Cardinal.{u}) := fun k => (Infinite.natEmbedding _ k :
      (fun i => ULift.up.{u} (n i)) ⁻¹' {ULift.up m})
    have hj : Function.Injective j :=
      Subtype.val_injective.comp (Infinite.natEmbedding _).injective
    have hjm : ∀ k, n (j k) = m := fun k => congrArg ULift.down (Infinite.natEmbedding _ k :
      (fun i => ULift.up.{u} (n i)) ⁻¹' {ULift.up m}).2
    have hA : #(range j) < ℵ₁ := (countable_range j).le_aleph0.trans_lt aleph0_lt_aleph_one
    have hinf : Infinite (range j) := (infinite_range_of_injective hj).to_subtype
    refine not_rankGE_nat (n := m + 1) ?_
      ((hr (range j) hA).mono (g := fun i : range j => w i) (by simp)
        (natCast_lt_omega0 (m + 1)).le)
    rintro ⟨_, k, rfl⟩
    rw [hn, hjm, Nat.cast_lt]
    exact Nat.lt_succ_self m
  · have hbω : b = ω := by
      refine le_antisymm (Order.lt_add_one_iff.1 ((Order.lt_add_one_iff.2 le_rfl).trans_le he)) ?_
      by_contra hb
      obtain ⟨k, rfl⟩ := lt_omega0.1 (not_le.1 hb)
      exact h0.not_gt (by exact_mod_cast natCast_lt_omega0 (k + 1))
    subst hbω
    exact absurd (hb isSuccLimit_omega0) (by simp)

/-- `P(ω₁ ^ e * q)` holds in `ZFC` for `0 < e ≤ ω + 1` and `0 < q < ω₁`. -/
theorem positive_below {e q : Ordinal.{u}} (h0 : 0 < e) (he : e ≤ ω + 1) (hq0 : 0 < q)
    (hq : q < (ℵ₁ : Cardinal.{u}).ord) :
    HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ e * q) := by
  rcases lt_or_ge e ω with hω | hω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hω
    exact positive_of_finite_exponent isRegular_aleph_one aleph0_lt_aleph_one
      (by exact_mod_cast h0) hq0 hq
  · exact positive_of_not_obstruction isRegular_aleph_one aleph0_lt_aleph_one hω hq0 hq
      (not_obstruction_aleph_one hω he)

/-- All infinite exponents above `ω + 1` are obstructed at `ℵ₁`. -/
theorem obstruction_aleph_one {e : Ordinal.{u}} (he : ω + 1 < e) :
    Obstruction (ℵ₁ : Cardinal.{u}) e := by
  have hA : ∀ A : Set (Ix (ℵ₁ : Cardinal.{u})), #A < ℵ₁ → Countable A := fun A hA => by
    rwa [← mk_le_aleph0_iff, ← Order.lt_succ_iff, succ_aleph0]
  rcases zero_or_succ_or_isSuccLimit e with rfl | ⟨b, rfl⟩ | hlim
  · exact absurd he not_lt_zero
  · rw [← Order.succ_eq_add_one, Order.succ_lt_succ_iff] at he
    by_cases hb : Order.IsSuccLimit b ∧ b.cof < ℵ₁
    · refine Or.inl ⟨b, hb.1, Or.inr ⟨Order.succ_eq_add_one b, hb.2⟩, fun _ => ω, fun _ => he, ?_⟩
      intro A h
      have := hA A h
      exact RankGE.const_of_countable le_rfl b
    · refine Or.inr ⟨b, Order.succ_eq_add_one b, fun h => not_lt.1 fun h' => hb ⟨h, h'⟩, ?_⟩
      intro A h
      have := hA A h
      exact RankGE.const_of_countable he.le _
  · refine Or.inl ⟨e, hlim, Or.inl rfl, fun _ => ω, fun _ => le_self_add.trans_lt he, ?_⟩
    intro A h
    have := hA A h
    exact RankGE.const_of_countable le_rfl e

/-- Under the continuum hypothesis `P(ω₁ ^ e * q)` holds if and only if `e ≤ ω + 1`, for
`0 < e < ω₂` and `0 < q < ω₁`. -/
theorem positive_iff_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) {e q : Ordinal.{u}} (h0 : 0 < e)
    (hcard : e.card ≤ ℵ₁) (hq0 : 0 < q) (hq : q < (ℵ₁ : Cardinal.{u}).ord) :
    HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ e * q) ↔ e ≤ ω + 1 := by
  refine ⟨fun h => ?_, fun h => positive_below h0 h hq0 hq⟩
  by_contra he
  rw [not_le] at he
  exact (classification isRegular_aleph_one aleph0_lt_aleph_one (aleph_one_power_le hCH)
    (le_self_add.trans he.le) hcard hq0 hq).2 (obstruction_aleph_one he) h

/-- Under the continuum hypothesis `P(ω₁ ^ (ω + 2))` fails. -/
theorem negative_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) :
    ¬ HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) := by
  have hlt : (ω : Ordinal.{u}) + 1 < ω + 2 := by simp
  have hcard : ((ω : Ordinal.{u}) + 2).card ≤ ℵ₁ := by
    rw [card_add, card_ofNat, card_omega0]
    exact (add_le_of_le le_rfl le_rfl (natCast_lt_aleph0 (n := 2)).le).trans
      aleph0_lt_aleph_one.le
  have h := (positive_iff_of_ch hCH (bot_lt_of_lt hlt) hcard zero_lt_one
    one_lt_ord_aleph_one).not.2 hlt.not_ge
  rwa [mul_one] at h

/-- Under the continuum hypothesis `P(ω₁ ^ e)` holds for `0 < e ≤ ω + 1`. -/
theorem positive_below_of_ch (hCH : 2 ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) {e : Ordinal.{u}} (h0 : 0 < e)
    (he : e ≤ ω + 1) : HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ e) := by
  have hcard : e.card ≤ ℵ₁ := by
    refine (card_le_card he).trans ?_
    rw [card_add, card_one, card_omega0]
    exact (add_le_of_le le_rfl le_rfl one_lt_aleph0.le).trans aleph0_lt_aleph_one.le
  have h := (positive_iff_of_ch hCH h0 hcard zero_lt_one one_lt_ord_aleph_one).2 he
  rwa [mul_one] at h

/-- The universal statement refutes the continuum hypothesis. -/
theorem not_ch_of_universal (hU : Universal.{u}) : 2 ^ (ℵ₀ : Cardinal.{u}) ≠ ℵ₁ := fun hCH =>
  negative_of_ch hCH (hU _ (isSuccLimit_ord_opow aleph0_lt_aleph_one.le
    (omega0_pos.trans_le le_self_add).ne'))

end RaylessOrdinals
