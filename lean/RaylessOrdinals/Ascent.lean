import RaylessOrdinals.Rank
import RaylessOrdinals.AscentAux2

/-!
# Sufficiency of the rank obstruction

If the exponent `e` is obstructed at the regular uncountable cardinal `κ` and `|e| ≤ κ`, then there
is a finite set mapping on `κ ^ e`. The three cases of the proof are `setMapping_succ`,
`setMapping_limit` and `setMapping_smallCof`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Ascent

variable {κ : Cardinal.{u}}

/-- The second clause of the obstruction gives a set mapping. -/
theorem setMapping_succ (hκ : κ.IsRegular) {b : Ordinal.{u}} (hω : ω ≤ b)
    (hcard : (b + 1).card ≤ κ) (hcof : Order.IsSuccLimit b → κ ≤ b.cof)
    (h : ∀ A : Set (Ix κ), #A < κ → RankGE (fun _ : A => b) (b + 1)) :
    SetMapping κ (κ.ord ^ (b + 1)) := by
  have hκ0 := hκ.aleph0_le
  have h1 := one_lt_ord hκ0
  have hb0 : κ ≤ (κ.ord ^ b).cof := by
    rcases zero_or_succ_or_isSuccLimit b with rfl | ⟨c, rfl⟩ | hl
    · exact absurd hω omega0_pos.not_ge
    · exact le_cof_opow_succ hκ c
    · exact le_cof_opow_limit hκ hl (hcof hl)
  have hlt : κ.ord ^ b < κ.ord ^ (b + 1) := (opow_lt_opow_iff_right h1).2 (lt_add_one b)
  suffices ∃ F : Ordinal.{u} → Finset (Ix κ),
      ∀ i, TypeBelow {x | x < κ.ord ^ (b + 1) ∧ i ∉ F x} (κ.ord ^ (b + 1)) by
    obtain ⟨F, hF⟩ := this
    exact setMapping_of_typeBelow F hF
  refine exists_diagonal hκ (σ := fun _ => κ.ord ^ b) (lt_of_le_of_lt zero_le (lt_add_one b))
    hcard (fun _ => hlt) (fun _ => isPrincipal_ord_opow hκ0 b) (fun _ => hb0)
    (isPrincipal_ord_opow hκ0 _) (le_cof_opow_succ hκ b) ?_
  intro c hc ν hν
  have hcb : κ.ord ^ c ≤ κ.ord ^ b := (opow_le_opow_iff_right h1).2 (Order.lt_add_one_iff.1 hc)
  obtain ⟨E, hE⟩ := exists_blockMap hκ hω ((card_le_card le_self_add).trans hcard)
    (h _ (mk_labelsBelow_lt hν))
  obtain ⟨G, hG⟩ := exists_extend E
  refine ⟨G, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · exact (hE ⟨i, hi⟩).mono (fun x hx => ⟨hx.1.trans_le hcb, hG x ⟨i, hi⟩ hx.2⟩) le_rfl
  · refine (fits_of_subset ?_).typeBelow hlt
    exact fun x hx => hx.1.trans_le hcb

/-- The first clause of the obstruction gives a set mapping if the limit ordinal has large
cofinality. -/
theorem setMapping_limit (hκ : κ.IsRegular) {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hcard : δ.card ≤ κ) (hcof : κ ≤ δ.cof) (w : Ix κ → Ordinal.{u}) (hw : ∀ i, w i < δ)
    (h : ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) δ) :
    SetMapping κ (κ.ord ^ δ) := by
  have hκ0 := hκ.aleph0_le
  have h1 := one_lt_ord hκ0
  have hw2 : ∀ i, w i + 2 = w i + 1 + 1 := fun i => by rw [add_assoc, one_add_one_eq_two]
  suffices ∃ F : Ordinal.{u} → Finset (Ix κ),
      ∀ i, TypeBelow {x | x < κ.ord ^ δ ∧ i ∉ F x} (κ.ord ^ δ) by
    obtain ⟨F, hF⟩ := this
    exact setMapping_of_typeBelow F hF
  refine exists_diagonal hκ (σ := fun i => κ.ord ^ (w i + 2)) hδ.bot_lt hcard
    (fun i => (opow_lt_opow_iff_right h1).2 (hδ.add_natCast_lt (hw i) 2))
    (fun _ => isPrincipal_ord_opow hκ0 _)
    (fun i => by rw [hw2]; exact le_cof_opow_succ hκ _) (isPrincipal_ord_opow hκ0 _)
    (le_cof_opow_limit hκ hδ hcof) ?_
  intro b hb ν hν
  have hr : RankGE (fun i : labelsBelow κ ν => w i) b :=
    (h _ (mk_labelsBelow_lt hν)).mono (by simp) hb.le
  obtain ⟨E, hE⟩ := exists_map_of_rank hκ b _ ((card_le_card hb.le).trans hcard) hr
  obtain ⟨G, hG⟩ := exists_extend E
  refine ⟨G, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · exact (hE ⟨i, hi⟩).mono (fun x hx => ⟨hx.1, hG x ⟨i, hi⟩ hx.2⟩) le_rfl
  · refine (fits_of_subset ?_).typeBelow ((opow_lt_opow_iff_right h1).2 hb)
    exact fun x hx => hx.1

/-- A function from `κ` to a limit ordinal of cofinality less than `κ` is bounded on a set of
size `κ`. -/
theorem exists_large_bounded (hκ : κ.IsRegular) {δ : Ordinal.{u}} (hcof : δ.cof < κ)
    (w : Ix κ → Ordinal.{u}) (hw : ∀ i, w i < δ) : ∃ c < δ, κ ≤ #{i | w i ≤ c} := by
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq δ.ToType
  rw [cof_toType] at hsc
  choose f hfs hf using fun i => hs (ToType.mk ⟨w i, hw i⟩)
  obtain ⟨t, ht⟩ := infinite_pigeonhole_card (fun i => (⟨f i, hfs i⟩ : s)) κ (by simp)
    hκ.aleph0_le (by rwa [hκ.cof_ord, hsc])
  refine ⟨t.1.toOrd.1, t.1.toOrd.2, ht.trans (mk_le_mk_of_subset ?_)⟩
  rintro i rfl
  have := hf i
  rw [← OrderIso.le_symm_apply] at this
  exact this

/-- A function that is bounded by `c` on a set of size `κ` can be replaced by the constant
function `c`. -/
theorem rank_const_of_large_bounded {δ c : Ordinal.{u}} (w : Ix κ → Ordinal.{u})
    (h : ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) δ)
    (hc : κ ≤ #{i | w i ≤ c}) (A : Set (Ix κ)) (hA : #A < κ) :
    RankGE (fun _ : A => c) δ := by
  obtain ⟨j⟩ : Nonempty (A ↪ {i | w i ≤ c}) := hA.le.trans hc
  have h' := h (range fun a => (j a).1) (mk_range_le.trans_lt hA)
  refine (h'.comp (fun a : A => ⟨(j a).1, mem_range_self a⟩) ?_).mono ?_ le_rfl
  · intro a b hab
    exact j.injective (Subtype.ext (Subtype.mk.inj hab))
  · refine finite_empty.subset fun a ha => ha ?_
    exact (j a).2

/-- The recursive construction for a constant function of large rank. The bound for the type of the
set of points omitting a label does not depend on the exponent `a`. -/
theorem exists_map_of_const (hκ : κ.IsRegular) {δ c : Ordinal.{u}}
    (h : ∀ A : Set (Ix κ), #A < κ → RankGE (fun _ : A => c) δ) (a : Ordinal.{u}) :
    a ≤ δ + 1 → a.card ≤ κ → ∃ F : Ordinal.{u} → Finset (Ix κ),
      ∀ i, TypeBelow {x | x < κ.ord ^ a ∧ i ∉ F x} (κ.ord ^ (c + 3)) := by
  classical
  have hκ0 := hκ.aleph0_le
  have h1 := one_lt_ord hκ0
  have h2 : c + 2 = c + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  have h3 : c + 3 = c + 2 + 1 := by rw [add_assoc, two_add_one_eq_three]
  have h23 : κ.ord ^ (c + 2) < κ.ord ^ (c + 3) := by
    rw [h3]
    exact (opow_lt_opow_iff_right h1).2 (lt_add_one _)
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro haδ hcard
    rcases eq_or_ne a 0 with rfl | h0
    · refine ⟨fun _ => ∅, fun i => Fits.typeBelow (σ := 1) (fits_of_subset ?_) ?_⟩
      · rintro x ⟨hx, -⟩
        simpa using hx
      · refine lt_of_le_of_lt ?_ h23
        exact Order.one_le_iff_pos.2 (ord_opow_pos hκ0 _)
    · refine exists_diagonal hκ (σ := fun _ => κ.ord ^ (c + 2)) (pos_iff_ne_zero.2 h0) hcard
        (fun _ => h23) (fun _ => isPrincipal_ord_opow hκ0 _)
        (fun i => by rw [h2]; exact le_cof_opow_succ hκ _) (isPrincipal_ord_opow hκ0 _)
        (by rw [h3]; exact le_cof_opow_succ hκ _) fun b hb ν hν => ?_
      have hbδ : b ≤ δ := Order.lt_add_one_iff.1 (hb.trans_le haδ)
      have hbκ : b.card ≤ κ := (card_le_card hb.le).trans hcard
      obtain ⟨F, hF⟩ := ih b hb (hb.le.trans haδ) hbκ
      have hr : RankGE (fun _ : labelsBelow κ ν => c) b :=
        (h _ (mk_labelsBelow_lt hν)).mono (by simp) hbδ
      obtain ⟨E, hE⟩ := exists_map_of_rank hκ b _ hbκ hr
      obtain ⟨G, hG⟩ := exists_extend E
      refine ⟨fun x => G x ∪ F x, fun i => ⟨fun hi => ?_, ?_⟩⟩
      · exact (hE ⟨i, hi⟩).mono (fun x hx =>
          ⟨hx.1, hG x ⟨i, hi⟩ fun h => hx.2 (Finset.mem_union_left _ h)⟩) le_rfl
      · exact (hF i).mono (fun x hx => ⟨hx.1, fun h => hx.2 (Finset.mem_union_right _ h)⟩) le_rfl

/-- The first clause of the obstruction gives a set mapping if the limit ordinal has small
cofinality. -/
theorem setMapping_smallCof (hκ : κ.IsRegular) {δ e : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hcof : δ.cof < κ) (hδe : δ ≤ e) (he : e ≤ δ + 1) (hcard : e.card ≤ κ)
    (w : Ix κ → Ordinal.{u}) (hw : ∀ i, w i < δ)
    (h : ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) δ) :
    SetMapping κ (κ.ord ^ e) := by
  obtain ⟨c, hc, hlarge⟩ := exists_large_bounded hκ hcof w hw
  obtain ⟨F, hF⟩ := exists_map_of_const hκ (rank_const_of_large_bounded w h hlarge) e he hcard
  refine setMapping_of_typeBelow F fun i => (hF i).mono subset_rfl ?_
  exact (opow_le_opow_iff_right (one_lt_ord hκ.aleph0_le)).2
    ((hδ.add_natCast_lt hc 3).le.trans hδe)

end Ascent

open Ascent in
/-- The rank obstruction is sufficient for a finite set mapping (in `ZFC`). The hypothesis that `κ`
is uncountable is not used in the proof. -/
theorem setMapping_of_obstruction {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {e : Ordinal.{u}} (he : ω ≤ e) (hcard : e.card ≤ κ) (h : Obstruction κ e) :
    SetMapping κ (κ.ord ^ e) := by
  rcases h with ⟨δ, hδ, hor, w, hw, h⟩ | ⟨b, rfl, hcof, h⟩
  · rcases le_or_gt κ δ.cof with hc | hc
    · rcases hor with rfl | ⟨-, hc'⟩
      · exact setMapping_limit hκ hδ hcard hc w hw h
      · exact absurd hc' hc.not_gt
    · rcases hor with rfl | ⟨rfl, -⟩
      · exact setMapping_smallCof hκ hδ hc le_rfl le_self_add hcard w hw h
      · exact setMapping_smallCof hκ hδ hc le_self_add le_rfl hcard w hw h
  · refine setMapping_succ hκ ?_ hcard hcof h
    by_contra! hb
    exact (isSuccLimit_omega0.succ_lt hb).not_ge he

end RaylessOrdinals
