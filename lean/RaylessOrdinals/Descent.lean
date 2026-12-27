import RaylessOrdinals.Rank
import RaylessOrdinals.DescentAux

/-!
# From finite set mappings to functions of large rank

For a finite set mapping `F` with labels below a regular uncountable cardinal `κ` let `M i` be the
set of points `x` with `i ∉ F x`. The exponents of the leading terms in base `κ` of the types of
the sets `M i` form a function of large rank modulo finite sets on every small set of labels. This
yields the necessity of the rank obstruction.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Descent

/-- The leading exponent in base `κ` of the type of a set. It is `0` for the empty set. -/
noncomputable def lexp (κ : Cardinal.{u}) {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (X : Set α) : Ordinal.{u} :=
  Ordinal.log κ.ord (typeLT X)

/-- The whole space has the same type as the ambient well-order. -/
theorem typeLT_univ {α : Type u} [LinearOrder α] [WellFoundedLT α] :
    typeLT (univ : Set α) = typeLT α :=
  OrderIso.Set.univ.ordinalType_congr

/-- The set of points whose finite set of labels omits `i`. -/
def omitSet {α : Type u} {L : Type v} (F : α → Finset L) (i : L) : Set α := {x | i ∉ F x}

/-- An infinite initial ordinal is larger than `1`. -/
theorem one_lt_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) : 1 < κ.ord := by
  rw [lt_ord, card_one]
  exact one_lt_aleph0.trans_le hκ.aleph0_le

/-- A set of type less than `κ ^ w` has leading exponent at most `w`. -/
theorem lexp_le_of_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Type u} [LinearOrder α]
    [WellFoundedLT α] {X : Set α} {w : Ordinal.{u}} (h : typeLT X < κ.ord ^ w) :
    lexp κ X ≤ w := by
  have := Ordinal.log_mono_right κ.ord h.le
  rwa [log_opow (one_lt_ord hκ)] at this

/-- The leading exponent of a nonempty set of type less than `κ ^ w` is less than `w`. -/
theorem lexp_lt_of_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Type u} [LinearOrder α]
    [WellFoundedLT α] {X : Set α} (hX : X.Nonempty) {w : Ordinal.{u}}
    (h : typeLT X < κ.ord ^ w) : lexp κ X < w := by
  have := hX.to_subtype
  exact (lt_opow_iff_log_lt (one_lt_ord hκ) (type_ne_zero_of_nonempty _)).1 h

/-- The type of a set is less than the next power of `κ` after its leading exponent. -/
theorem typeLT_lt_lexp {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Type u} [LinearOrder α]
    [WellFoundedLT α] (X : Set α) : typeLT X < κ.ord ^ lexp κ X * κ.ord := by
  rw [← opow_add_one]
  exact lt_opow_succ_log_self (one_lt_ord hκ) _

/-- **Descent lemma.** Let `F` assign finite sets of labels to the points of a well-ordered set.
If `J` has type `κ ^ σ` and `A` is a set of fewer than `κ` labels, then the leading exponents of
the sets `{x ∈ J | i ∉ F x}`, `i ∈ A`, form a function of rank at least `σ`. -/
theorem rankGE_lexp {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α L : Type u} [LinearOrder α]
    [WellFoundedLT α] (F : α → Finset L) {A : Set L} (hA : #A < κ) (σ : Ordinal.{u}) :
    ∀ J : Set α, typeLT J = κ.ord ^ σ →
      RankGE (fun i : A => lexp κ (omitSet F i ∩ J)) σ := by
  induction σ using WellFoundedLT.induction with
  | ind σ ih =>
  intro J hJ
  have key : ∀ b < σ, ∃ g : A → Ordinal.{u},
      {i | ¬ g i < lexp κ (omitSet F i ∩ J)}.Finite ∧ RankGE g b := by
    intro b hb
    have hle : κ.ord ^ b * typeLT (Ix κ) ≤ typeLT J := by
      rw [type_toType, hJ, ← opow_add_one]
      exact opow_le_opow_right hκ.ord_pos (Order.add_one_le_of_lt hb)
    obtain ⟨B, hB, hBJ, hBt⟩ := exists_blocks hle
    obtain ⟨ξ, hξ⟩ := exists_common_notMem hκ hA fun i : A =>
      card_large_blocks_lt hB (typeLT_lt_lexp hκ (omitSet F i ∩ J))
    simp only [mem_ofPred_eq, not_le] at hξ
    refine ⟨_, ?_, ih b hb (B ξ) (hBt ξ)⟩
    have hne : (B ξ).Nonempty := by
      rw [← nonempty_coe_sort, ← type_ne_zero_iff_nonempty (r := (· < ·)), hBt]
      exact opow_ne_zero _ hκ.ord_pos.ne'
    obtain ⟨x, hx⟩ := hne
    refine ((F x).finite_toSet.preimage Subtype.val_injective.injOn).subset fun i hi => ?_
    by_contra hiF
    have hmem : x ∈ omitSet F i ∩ B ξ := ⟨hiF, hx⟩
    refine hi (lexp_lt_of_lt hκ ⟨x, hmem⟩ ?_)
    have := hξ i
    rwa [inter_assoc, inter_eq_self_of_subset_right (hBJ ξ)] at this
  choose g hg hr using key
  exact RankGE.intro g hg hr

/-- A finite set mapping on a power of a regular cardinal `κ` gives functions of large rank on all
small sets of labels. Uncountability of `κ` is not needed. -/
theorem rank_of_setMapping_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {η : Ordinal.{u}} (h0 : 0 < η) (h : SetMapping κ (κ.ord ^ η)) :
    ∃ w : Ix κ → Ordinal.{u}, (∀ i, w i < η) ∧
      ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) η := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun i => lexp κ (omitSet F i), fun i => ?_, fun A hA => ?_⟩
  · exact lt_log_of_lt_opow h0.ne' (hF i)
  · have := rankGE_lexp hκ F hA η univ (by rw [typeLT_univ, type_toType])
    simpa only [inter_univ] using this

/-- The case of the necessity of the obstruction in which the exponent is the successor of a limit
ordinal of small cofinality. -/
theorem rank_of_setMapping_succ {κ : Cardinal.{u}} (hκ : κ.IsRegular) {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hcof : δ.cof < κ) (h : SetMapping κ (κ.ord ^ (δ + 1))) :
    ∃ w : Ix κ → Ordinal.{u}, (∀ i, w i < δ) ∧
      ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) δ := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨B, hB, -, hBt⟩ := exists_blocks (ι := Ix κ) (J := (univ : Set (κ.ord ^ (δ + 1)).ToType))
    (γ := κ.ord ^ δ) (by rw [typeLT_univ, type_toType, type_toType, opow_add_one])
  have hw : ∀ i, ∃ w < δ, #{ξ | κ.ord ^ w ≤ typeLT (omitSet F i ∩ B ξ : Set _)} < κ := fun i =>
    exists_exponent hκ hB hδ hcof (by rw [← opow_add_one]; exact hF i)
  choose w hwδ hwc using hw
  refine ⟨w, hwδ, fun A hA => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_common_notMem hκ hA fun i : A => hwc i
  simp only [mem_ofPred_eq, not_le] at hξ
  exact (rankGE_lexp hκ F hA δ (B ξ) (hBt ξ)).mono
    (finite_empty.subset fun i hi => hi (lexp_le_of_lt hκ (hξ i))) le_rfl

end Descent

/-- A finite set mapping on a power of `κ` gives functions of large rank on all small sets of
labels. -/
theorem rank_of_setMapping {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η : Ordinal.{u}} (h0 : 0 < η) (h : SetMapping κ (κ.ord ^ η)) :
    ∃ w : Ix κ → Ordinal.{u}, (∀ i, w i < η) ∧
      ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) η := by
  have _ := hunc
  exact Descent.rank_of_setMapping_regular hκ h0 h

/-- The rank obstruction is necessary (in `ZFC`). -/
theorem obstruction_of_setMapping {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {e : Ordinal.{u}} (he : ω ≤ e) (h : SetMapping κ (κ.ord ^ e)) : Obstruction κ e := by
  have h0 : 0 < e := omega0_pos.trans_le he
  obtain ⟨v, hv, hrank⟩ := rank_of_setMapping hκ hunc h0 h
  rcases zero_or_succ_or_isSuccLimit e with rfl | ⟨b, rfl⟩ | hlim
  · exact absurd h0 (lt_irrefl _)
  · by_cases hb : Order.IsSuccLimit b ∧ b.cof < κ
    · exact Or.inl ⟨b, hb.1, Or.inr ⟨rfl, hb.2⟩, Descent.rank_of_setMapping_succ hκ hb.1 hb.2 h⟩
    · refine Or.inr ⟨b, rfl, fun hl => not_lt.1 fun hc => hb ⟨hl, hc⟩, fun A hA => ?_⟩
      exact (hrank A hA).mono
        (finite_empty.subset fun i hi => hi (Order.lt_succ_iff.1 (hv i))) le_rfl
  · exact Or.inl ⟨e, hlim, Or.inl rfl, v, hv, hrank⟩

end RaylessOrdinals
