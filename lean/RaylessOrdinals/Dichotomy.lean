import RaylessOrdinals.Domination
import RaylessOrdinals.Search
import RaylessOrdinals.Slaloms
import RaylessOrdinals.Layers
import RaylessOrdinals.OfficialStatement

/-!
# One bit decides everything below `ω₂`

In `ZFC`, either `P(α)` holds for all limit ordinals `α` of size at most `ℵ₁`, or it holds exactly
for those below `ω₁ ^ (ω + 2)`. The first case is `P(ω₁ ^ (ω + 2))`, and the second case is the
existence of a universal family at `ℵ₁`.

If some ordinal of size at most `ℵ₁` is predictable at `ℵ₁`, then some `ω ^ η` is, there is a
dominating family of size `ℵ₁`, and there is a universal family. A universal family and the finite
set mappings of Erdős, Hajnal and Milner give, on every ordinal `β` of size at most `ℵ₁`, sequences
such that every predictor is evaded only on a set of type less than `ω₁ ^ (ω + 2)`. By
`exists_rayless_of_evasion` they give a rayless graph on `β` whose independent sets have types less
than `ω₁ ^ (ω + 2)`.

The step to a dominating family works at every regular uncountable cardinal. So `P(α)` holds for
all limit ordinals of size less than the dominating number (`positive_of_not_dominated`).

The dichotomy and the last theorem are due to Atharva. For `ω₁ ^ (ω + 2)` the last theorem is due to
Larson.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### Below the dominating number -/

/-- A dominating family of size `μ ≤ κ` can be enumerated with `κ` indices. -/
theorem Dominated.mono {μ κ : Cardinal.{u}} (hμ : μ ≠ 0) (h : μ ≤ κ) (hD : Dominated μ) :
    Dominated κ := by
  obtain ⟨D, hD⟩ := hD
  have hne : Nonempty (Ix μ) := by rwa [← mk_ne_zero_iff, mk_ord_toType]
  obtain ⟨e⟩ : Nonempty (Ix μ ↪ Ix κ) := by
    rwa [← Cardinal.le_def, mk_ord_toType, mk_ord_toType]
  refine ⟨fun i => D (Function.invFun e i), fun f => ?_⟩
  obtain ⟨i, hi⟩ := hD f
  refine ⟨e i, fun n => ?_⟩
  show f n ≤ D (Function.invFun e (e i)) n
  rw [Function.leftInverse_invFun e.injective i]
  exact hi n

/-- If there is no dominating family of size `κ`, then `P(α)` holds for all limit ordinals `α` of
size at most `κ`. -/
theorem positive_of_not_dominated {κ : Cardinal.{u}} (hD : ¬ Dominated κ) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hcard : α.card ≤ κ) : HasPathOrIndepSetOfType α := by
  refine positive_of_powers hα fun δ hδ0 hδ => (positive_opow_iff hδ0).2 fun hunc hp => ?_
  by_cases hreg : δ.card.IsRegular
  · obtain ⟨w, -, hw⟩ := hp
    exact hD ((dominated_of_sequences hreg hunc (card_le_card (sub_le_self _ _)) w hw).mono
      hreg.pos.ne' ((card_le_card ((right_le_opow δ one_lt_omega0).trans hδ)).trans hcard))
  · exact not_predictable_of_singular hunc hreg (card_le_card (sub_le_self _ _)) hp

/-- If some ordinal of size at most `κ` is predictable at the uncountable cardinal `κ`, then there
is a dominating family of size `κ`. -/
theorem dominated_of_predictable {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) {b : Ordinal.{u}}
    (hbκ : b.card ≤ κ) (h : Predictable κ b) : Dominated κ := by
  by_contra hD
  refine not_positive_ord_mul_of_predictable hunc.le hbκ h (positive_of_not_dominated hD
    (isSuccLimit_mul_left (isSuccLimit_ord hunc.le) (h.pos hunc.le)) ?_)
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hbκ).trans (mul_eq_self hunc.le).le

/-! ### Consequences of a universal family -/

/-- A universal family at `ℵ₁` gives sequences on every ordinal `β` of size at most `ℵ₁` such that
every predictor is evaded only on a set of type less than `ω₁ ^ (ω + 2)`. This bound does not depend
on `β`. -/
theorem UniversalFamily.exists_sequences_lt_threshold (h : UniversalFamily (ℵ₁ : Cardinal.{u}))
    {β : Ordinal.{u}} (hβ : β.card ≤ ℵ₁) :
    ∃ w : β.ToType → List (Ix (ℵ₁ : Cardinal.{u})),
      (¬ ∃ f : ℕ → Ix (ℵ₁ : Cardinal.{u}), ∀ n : ℕ, ∃ y,
        List.ofFn (fun i : Fin n => f i) <+: w y) ∧
      ∀ g : List (Ix (ℵ₁ : Cardinal.{u})) → Ix (ℵ₁ : Cardinal.{u}),
        typeLT {y | Evades g (w y)} < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
  obtain ⟨F, hF⟩ := exists_layers hβ
  obtain ⟨w, branch, hw⟩ := h.exists_sequences F
  refine ⟨w, branch, fun g => ?_⟩
  obtain ⟨i, hi⟩ := hw g
  exact (SetTypes.type_le_of_strictMono (fun y : {y | Evades g (w y)} => (y : β.ToType))
    (fun _ _ hxy => hxy) fun y => hi y y.2).trans_lt (hF i)

/-- A universal family at `ℵ₁` makes all ordinals of size at most `ℵ₁` from `ω₁ ^ (ω + 2)` on
predictable. -/
theorem UniversalFamily.predictable_of_threshold_le (h : UniversalFamily (ℵ₁ : Cardinal.{u}))
    {β : Ordinal.{u}} (hβ : β.card ≤ ℵ₁) (hle : (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) ≤ β) :
    Predictable ℵ₁ β := by
  obtain ⟨w, branch, hw⟩ := h.exists_sequences_lt_threshold hβ
  exact ⟨w, branch, fun g => (hw g).trans_le hle⟩

/-- A universal family at `ℵ₁` gives on every ordinal of size at most `ℵ₁` a rayless graph in which
all independent sets have types less than `ω₁ ^ (ω + 2)`. -/
theorem UniversalFamily.exists_rayless (h : UniversalFamily (ℵ₁ : Cardinal.{u})) {β : Ordinal.{u}}
    (hβ : β.card ≤ ℵ₁) :
    ∃ G : SimpleGraph β.ToType, Rayless G ∧
      ∀ s : Set β.ToType, G.IsIndepSet s → typeLT s < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
  obtain ⟨w, branch, hw⟩ := h.exists_sequences_lt_threshold hβ
  exact exists_rayless_of_evasion aleph0_lt_aleph_one.le hβ w branch hw

/-! ### A universal family from a single failure -/

/-- If `P(α)` fails for a limit ordinal `α` of size at most `ℵ₁`, then some `ω ^ η` of size at most
`ℵ₁` is predictable at `ℵ₁`. -/
theorem exists_predictable_of_not_positive {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (hcard : α.card ≤ ℵ₁) (h : ¬ HasPathOrIndepSetOfType α) :
    ∃ η : Ordinal.{u}, η.card ≤ ℵ₁ ∧ Predictable ℵ₁ (ω ^ η) := by
  by_contra! hn
  refine h (positive_of_powers hα fun δ hδ0 hδ => (positive_opow_iff hδ0).2 fun hunc => ?_)
  have hδc : δ.card ≤ ℵ₁ :=
    (card_le_card ((right_le_opow δ one_lt_omega0).trans hδ)).trans hcard
  have key : δ.card = ℵ₁ := hδc.antisymm (by rw [← succ_aleph0]; exact Order.succ_le_of_lt hunc)
  rw [key]
  exact hn _ ((card_le_card (sub_le_self _ _)).trans hδc)

/-- If `P(α)` fails for some limit ordinal `α` of size at most `ℵ₁`, then there is a universal
family at `ℵ₁`. -/
theorem universalFamily_of_not_positive {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (hcard : α.card ≤ ℵ₁) (h : ¬ HasPathOrIndepSetOfType α) :
    UniversalFamily (ℵ₁ : Cardinal.{u}) := by
  obtain ⟨η, hη, hp⟩ := exists_predictable_of_not_positive hα hcard h
  obtain ⟨w, -, hw⟩ := id hp
  exact universalFamily_of_predictable hη hp
    (dominated_of_sequences isRegular_aleph_one aleph0_lt_aleph_one hη w hw)

/-- If some ordinal of size at most `ℵ₁` is predictable at `ℵ₁`, then there is a universal family at
`ℵ₁`. -/
theorem universalFamily_of_predictable_any {b : Ordinal.{u}} (hb : b.card ≤ ℵ₁)
    (h : Predictable ℵ₁ b) : UniversalFamily (ℵ₁ : Cardinal.{u}) := by
  have hunc : ℵ₀ < (ℵ₁ : Cardinal.{u}) := aleph0_lt_aleph_one
  refine universalFamily_of_not_positive
    (isSuccLimit_mul_left (isSuccLimit_ord hunc.le) (h.pos hunc.le)) ?_
    (not_positive_ord_mul_of_predictable hunc.le hb h)
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hb).trans (mul_eq_self hunc.le).le

/-- The ordinals of size at most `ℵ₁` that are predictable at `ℵ₁`: none if there is no universal
family, and exactly those from `ω₁ ^ (ω + 2)` on if there is one. -/
theorem predictable_aleph_one_iff {b : Ordinal.{u}} (hb : b.card ≤ ℵ₁) :
    Predictable ℵ₁ b ↔
      UniversalFamily (ℵ₁ : Cardinal.{u}) ∧ (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) ≤ b :=
  ⟨fun h => ⟨universalFamily_of_predictable_any hb h,
    not_lt.1 fun hlt => not_predictable_of_lt_threshold hlt h⟩,
    fun h => h.1.predictable_of_threshold_le hb h.2⟩

/-! ### The dichotomy -/

/-- `ω₁ ^ (ω + 2)` is a limit ordinal. -/
theorem isSuccLimit_threshold : Order.IsSuccLimit ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) :=
  isSuccLimit_ord_opow aleph0_lt_aleph_one.le (omega0_pos.trans_le le_self_add).ne'

/-- `ω₁ ^ (ω + 2)` has size at most `ℵ₁`. -/
theorem card_threshold_le : ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)).card ≤ ℵ₁ :=
  card_ord_opow_le aleph0_lt_aleph_one.le card_omega0_add_two_le

/-- There is a universal family at `ℵ₁` if and only if `P(ω₁ ^ (ω + 2))` fails. -/
theorem universalFamily_iff_not_threshold :
    UniversalFamily (ℵ₁ : Cardinal.{u}) ↔
      ¬ HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) := by
  refine ⟨fun h hP => ?_, universalFamily_of_not_positive isSuccLimit_threshold card_threshold_le⟩
  obtain ⟨G, hG, hs⟩ := h.exists_rayless card_threshold_le
  obtain hp | ⟨s, hsi, hst⟩ := hP G
  · exact hG hp
  · exact (hs s hsi).ne hst

/-- If `P(ω₁ ^ (ω + 2))` fails, then every ordinal `β` of size at most `ℵ₁` carries a rayless graph
in which all independent sets have types less than `ω₁ ^ (ω + 2)`. -/
theorem strong_failure
    (h : ¬ HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2))) (β : Ordinal.{u})
    (hβ : β.card ≤ ℵ₁) :
    ∃ G : SimpleGraph β.ToType, Rayless G ∧
      ∀ s : Set β.ToType, G.IsIndepSet s → typeLT s < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) :=
  (universalFamily_iff_not_threshold.2 h).exists_rayless hβ

/-- `P(ω₁ ^ (ω + 2))` decides `P(α)` for all limit ordinals `α` of size at most `ℵ₁`. -/
theorem dichotomy_iff :
    HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) ↔
      ∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card ≤ ℵ₁ → HasPathOrIndepSetOfType α := by
  refine ⟨fun h α hα hcard => ?_, fun h => h _ isSuccLimit_threshold card_threshold_le⟩
  by_contra hn
  exact universalFamily_iff_not_threshold.1 (universalFamily_of_not_positive hα hcard hn) h

/-- If `P(ω₁ ^ (ω + 2))` fails, then among the limit ordinals `α` of size at most `ℵ₁` the property
`P(α)` holds exactly for those below `ω₁ ^ (ω + 2)`. -/
theorem positive_iff_of_not_threshold
    (h : ¬ HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2))) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hcard : α.card ≤ ℵ₁) :
    HasPathOrIndepSetOfType α ↔ α < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
  refine ⟨fun hP => ?_, positive_of_lt_threshold hα⟩
  obtain ⟨G, hG, hs⟩ := strong_failure h α hcard
  obtain hp | ⟨s, hsi, hst⟩ := hP G
  · exact absurd hp hG
  · exact hst ▸ hs s hsi

/-- One bit decides everything below `ω₂`: either `P(α)` holds for all limit ordinals `α` of size at
most `ℵ₁`, or it holds exactly for those below `ω₁ ^ (ω + 2)`. -/
theorem dichotomy :
    (∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card ≤ ℵ₁ → HasPathOrIndepSetOfType α) ∨
      ∀ α : Ordinal.{u}, Order.IsSuccLimit α → α.card ≤ ℵ₁ →
        (HasPathOrIndepSetOfType α ↔ α < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) :=
  (em _).imp dichotomy_iff.1 fun h _ => positive_iff_of_not_threshold h

/-! ### Slaloms -/

/-- If `ℵ₁` slaloms capture all functions from `ℕ` to `ℕ`, then `P(ω₁ ^ (ω + 2))` fails. -/
theorem not_threshold_of_slaloms (S : Ix (ℵ₁ : Cardinal.{u}) → ℕ → Finset ℕ)
    (hS : ∀ i n, (S i n).card ≤ n + 1) (hcov : ∀ x : ℕ → ℕ, ∃ i, ∀ n, x n ∈ S i n) :
    ¬ HasPathOrIndepSetOfType ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) :=
  universalFamily_iff_not_threshold.1 (universalFamily_of_slaloms S hS hcov)

/-- If `ℵ₁` slaloms capture all functions from `ℕ` to `ℕ`, then the official statement
`omega_1_omega_plus_2` is false. -/
theorem Official.not_omega_1_omega_plus_2_of_slaloms (S : Ix (ℵ₁ : Cardinal.{u}) → ℕ → Finset ℕ)
    (hS : ∀ i n, (S i n).card ≤ n + 1) (hcov : ∀ x : ℕ → ℕ, ∃ i, ∀ n, x n ∈ S i n) :
    ¬ Official.HasPathOrIndepSetOfType (ω_ 1 ^ (ω + 2) : Ordinal.{u}) :=
  fun h => not_threshold_of_slaloms S hS hcov (Official.omega_1_omega_plus_2_iff.1 h)

end RaylessOrdinals
