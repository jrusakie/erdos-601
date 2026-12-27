import RaylessOrdinals.Basic

/-!
# Consecutive blocks in well-ordered sets

Lower bounds for the order type of a set that meets many consecutive blocks, and the resulting
statements on the number of blocks that a set of small type can meet in a set of large type.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.Descent

universe u v

/-- A family of sets is consecutive if every element of an earlier member lies below every
element of a later member. -/
def Consecutive {ι : Type u} {α : Type v} [LT ι] [LT α] (B : ι → Set α) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y

/-- If consecutive subsets of `N` indexed by `ι` have type at least `γ`, then `N` has type at
least `γ * typeLT ι`. -/
theorem mul_le_typeLT_of_blocks {ι α : Type u} [LinearOrder ι] [WellFoundedLT ι] [LinearOrder α]
    [WellFoundedLT α] {B : ι → Set α} (hB : Consecutive B) {γ : Ordinal.{u}}
    (hγ : ∀ i, γ ≤ typeLT (B i)) {N : Set α} (hN : ∀ i, B i ⊆ N) :
    γ * typeLT ι ≤ typeLT N := by
  have hg : ∀ i, Nonempty (((· < ·) : γ.ToType → γ.ToType → Prop) ↪r
      ((· < ·) : B i → B i → Prop)) := by
    intro i
    rw [← type_le_iff', type_toType]
    exact hγ i
  let g := fun i => (hg i).some
  have key : typeLT (ι ×ₗ γ.ToType) ≤ typeLT N := by
    rw [type_le_iff']
    refine ⟨RelEmbedding.ofMonotone
      (fun p => ⟨(g (ofLex p).1 (ofLex p).2 : α), hN _ (g (ofLex p).1 (ofLex p).2).2⟩) ?_⟩
    intro p q hpq
    rcases (Prod.Lex.lt_iff).1 hpq with h | ⟨h, h'⟩
    · exact hB h _ (g _ _).2 _ (g _ _).2
    · obtain ⟨⟨i, x⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨j, y⟩, rfl⟩ := toLex.surjective q
      simp only [ofLex_toLex] at h h'
      subst h
      exact (g i).map_rel_iff.2 h'
  rwa [type_lt_prod_lex, type_toType] at key

/-- A set of type at least `γ * typeLT ι` contains consecutive sets of type `γ` indexed
by `ι`. -/
theorem exists_blocks {ι α : Type u} [LinearOrder ι] [WellFoundedLT ι] [LinearOrder α]
    [WellFoundedLT α] {J : Set α} {γ : Ordinal.{u}} (h : γ * typeLT ι ≤ typeLT J) :
    ∃ B : ι → Set α, Consecutive B ∧ (∀ i, B i ⊆ J) ∧ ∀ i, typeLT (B i) = γ := by
  have h' : typeLT (ι ×ₗ γ.ToType) ≤ typeLT J := by rwa [type_lt_prod_lex, type_toType]
  rw [type_le_iff'] at h'
  obtain ⟨f⟩ := h'
  let e : ι → γ.ToType → α := fun i x => (f (toLex (i, x)) : α)
  have he : ∀ i, StrictMono (e i) := by
    intro i x y hxy
    exact f.map_rel_iff.2 ((Prod.Lex.lt_iff).2 (Or.inr ⟨rfl, hxy⟩))
  refine ⟨fun i => range (e i), ?_, ?_, ?_⟩
  · rintro i j hij _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact f.map_rel_iff.2 ((Prod.Lex.lt_iff).2 (Or.inl hij))
  · rintro i _ ⟨x, rfl⟩
    exact (f _).2
  · intro i
    exact ((he i).orderIso (e i)).ordinalType_congr.symm.trans (type_toType γ)

/-- A subset of `κ` with at least `κ` elements has type at least `κ`. -/
theorem ord_le_typeLT {κ : Cardinal.{u}} {S : Set (Ix κ)} (hS : κ ≤ #S) :
    κ.ord ≤ typeLT S := by
  rw [ord_le, card_type]
  exact hS

/-- If `N` has type less than `γ * κ`, then it meets fewer than `κ` of the members of a consecutive
family indexed by `κ` in a set of type at least `γ`. -/
theorem card_large_blocks_lt {κ : Cardinal.{u}} {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {B : Ix κ → Set α} (hB : Consecutive B) {N : Set α} {γ : Ordinal.{u}}
    (hN : typeLT N < γ * κ.ord) : #{ξ | γ ≤ typeLT (N ∩ B ξ : Set α)} < κ := by
  by_contra! hS
  refine hN.not_ge ((mul_le_mul_right (ord_le_typeLT hS) γ).trans ?_)
  exact mul_le_typeLT_of_blocks
    (B := fun ξ : {ξ | γ ≤ typeLT (N ∩ B ξ : Set α)} => N ∩ B ξ)
    (fun i j hij x hx y hy => hB hij x hx.2 y hy.2) (fun i => i.2) (fun i => inter_subset_left)

/-- Fewer than `κ` elements of a regular cardinal `κ` have a strict upper bound. -/
theorem exists_gt_of_card_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) {S : Set (Ix κ)}
    (hS : #S < κ) : ∃ z, ∀ x ∈ S, x < z := by
  by_contra! h
  have hc : IsCofinal S := fun z => h z
  have := Order.cof_le hc
  rw [cof_toType, hκ.cof_ord] at this
  exact this.not_gt hS

/-- Fewer than `κ` subsets of size less than `κ` do not cover the regular cardinal `κ`. -/
theorem exists_common_notMem {κ : Cardinal.{u}} (hκ : κ.IsRegular) {A : Type u} (hA : #A < κ)
    {S : A → Set (Ix κ)} (hS : ∀ i, #(S i) < κ) : ∃ ξ, ∀ i, ξ ∉ S i := by
  have hsmall := (card_iUnion_lt_iff_forall_of_isRegular hκ hA).2 hS
  by_contra! hall
  rw [eq_univ_of_forall fun ξ => mem_iUnion.2 (hall ξ), mk_univ, mk_ord_toType] at hsmall
  exact hsmall.false

/-- Transfinite iteration of a function on a regular cardinal `κ`: there is `h : κ → κ` with
`g (h i) ≤ h j` for `i < j`. -/
theorem exists_iterate {κ : Cardinal.{u}} (hκ : κ.IsRegular) (g : Ix κ → Ix κ) :
    ∃ h : Ix κ → Ix κ, ∀ i j, i < j → g (h i) ≤ h j := by
  have key : ∀ (j : Ix κ) (p : ∀ i, i < j → Ix κ), ∃ z, ∀ i hi, g (p i hi) ≤ z := by
    intro j p
    have hc : #(range fun i : Iio j => g (p i i.2)) < κ :=
      mk_range_le.trans_lt (by simpa using mk_Iio_lt j (by simp))
    obtain ⟨z, hz⟩ := exists_gt_of_card_lt hκ hc
    exact ⟨z, fun i hi => (hz _ ⟨⟨i, hi⟩, rfl⟩).le⟩
  choose c hc using key
  let h : Ix κ → Ix κ := (wellFounded_lt (α := Ix κ)).fix fun j p => c j p
  refine ⟨h, fun i j hij => ?_⟩
  have : h j = c j fun i _ => h i := WellFounded.fix_eq _ _ _
  rw [this]
  exact hc j (fun i _ => h i) i hij

/-- Let `δ` be a limit ordinal of cofinality less than the regular cardinal `κ`. If `N` has type
less than `κ ^ δ * κ`, then there is one exponent `w < δ` such that `N` meets fewer than `κ` of
the members of a consecutive family in a set of type at least `κ ^ w`. -/
theorem exists_exponent {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Type u} [LinearOrder α]
    [WellFoundedLT α] {B : Ix κ → Set α} (hB : Consecutive B) {N : Set α} {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (hcof : δ.cof < κ) (hN : typeLT N < κ.ord ^ δ * κ.ord) :
    ∃ w < δ, #{ξ | κ.ord ^ w ≤ typeLT (N ∩ B ξ : Set α)} < κ := by
  by_contra! hS
  have step : ∀ z : Ix κ, ∃ z', κ.ord ^ δ ≤ typeLT (N ∩ ⋃ ξ ∈ Ico z z', B ξ : Set α) := by
    intro z
    obtain ⟨C, hC, hCcard⟩ := Order.exists_cof_eq δ.ToType
    rw [cof_toType] at hCcard
    have hx : ∀ c : C, ∃ ξ, z ≤ ξ ∧
        κ.ord ^ (ToType.mk.symm c.1 : Ordinal) ≤ typeLT (N ∩ B ξ : Set α) := by
      intro c
      by_contra! hlt
      refine (hS _ (ToType.mk.symm c.1).2).not_gt ((mk_le_mk_of_subset ?_).trans_lt
        (by simpa using mk_Iio_lt z (by simp)))
      intro ξ hξ
      by_contra hz
      exact (hlt ξ (not_lt.1 hz)).not_ge hξ
    choose x hzx hxt using hx
    obtain ⟨z', hz'⟩ := exists_gt_of_card_lt hκ (mk_range_le.trans_lt (hCcard ▸ hcof) :
      #(range x) < κ)
    refine ⟨z', (opow_le_of_isSuccLimit hκ.ord_pos.ne' hδ).2 fun w hw => ?_⟩
    obtain ⟨c, hcC, hwc⟩ := hC (ToType.mk ⟨w, hw⟩)
    refine le_trans ?_ ((hxt ⟨c, hcC⟩).trans (type_mono ?_))
    · refine opow_le_opow_right hκ.ord_pos ?_
      have hle : (⟨w, hw⟩ : Iio δ) ≤ ToType.mk.symm c := by
        simpa using ToType.mk.symm.monotone hwc
      exact hle
    · exact inter_subset_inter_right _ (subset_biUnion_of_mem (u := B)
        (show x ⟨c, hcC⟩ ∈ Ico z z' from ⟨hzx _, hz' _ ⟨_, rfl⟩⟩))
  choose g hg using step
  obtain ⟨h, hh⟩ := exists_iterate hκ g
  refine hN.not_ge ?_
  have := mul_le_typeLT_of_blocks (N := N) (γ := κ.ord ^ δ)
    (B := fun i : Ix κ => N ∩ ⋃ ξ ∈ Ico (h i) (g (h i)), B ξ) ?_ (fun i => hg _)
    (fun i => inter_subset_left)
  · rwa [type_toType] at this
  · rintro i j hij x ⟨-, hx⟩ y ⟨-, hy⟩
    simp only [mem_iUnion, exists_prop] at hx hy
    obtain ⟨ξ, hξ, hx⟩ := hx
    obtain ⟨ζ, hζ, hy⟩ := hy
    exact hB (hξ.2.trans_le ((hh i j hij).trans hζ.1)) x hx y hy

end RaylessOrdinals.Descent
