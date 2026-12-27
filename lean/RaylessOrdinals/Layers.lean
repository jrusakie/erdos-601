import RaylessOrdinals.Evasion
import RaylessOrdinals.SumsAux
import RaylessOrdinals.AscentAux2
import RaylessOrdinals.MainAux

/-!
# Finite set mappings with a uniform bound

For every ordinal `β` of size at most `ℵ₁` there is a map from `β` to the finite subsets of `ω₁`
such that every label is omitted only on a set of type less than `ω₁ ^ (ω + 2)`. This is due to
Erdős, Hajnal and Milner. The bound does not depend on `β`. The countably many labels below `ν`
have a finite-to-one function into `ω`, and such a function has rank at least every ordinal.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

open Ascent in
/-- The recursive construction on the powers of `ω₁`. -/
theorem exists_layers_opow (a : Ordinal.{u}) : a.card ≤ ℵ₁ →
    ∃ F : Ordinal.{u} → Finset (Ix (ℵ₁ : Cardinal.{u})),
      ∀ i, TypeBelow {x | x < (ℵ₁ : Cardinal.{u}).ord ^ a ∧ i ∉ F x}
        ((ℵ₁ : Cardinal.{u}).ord ^ (ω + 2)) := by
  classical
  have hκ : (ℵ₁ : Cardinal.{u}).IsRegular := isRegular_aleph_one
  have hκ0 := hκ.aleph0_le
  have h1 := one_lt_ord hκ0
  have h2 : (ω + 2 : Ordinal.{u}) = ω + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  have h12 : (ℵ₁ : Cardinal.{u}).ord ^ (ω + 1) < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
    rw [h2]
    exact (opow_lt_opow_iff_right h1).2 (lt_add_one _)
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro hcard
    rcases eq_or_ne a 0 with rfl | h0
    · refine ⟨fun _ => ∅, fun i => Fits.typeBelow (σ := 1) (fits_of_subset ?_) ?_⟩
      · rintro x ⟨hx, -⟩
        simpa using hx
      · exact (Order.one_le_iff_pos.2 (ord_opow_pos hκ0 _)).trans_lt h12
    · refine exists_diagonal hκ (σ := fun _ => (ℵ₁ : Cardinal.{u}).ord ^ (ω + 1))
        (pos_iff_ne_zero.2 h0) hcard (fun _ => h12) (fun _ => isPrincipal_ord_opow hκ0 _)
        (fun _ => le_cof_opow_succ hκ _) (isPrincipal_ord_opow hκ0 _)
        (by rw [h2]; exact le_cof_opow_succ hκ _) fun b hb ν hν => ?_
      have hbκ : b.card ≤ ℵ₁ := (card_le_card hb.le).trans hcard
      obtain ⟨F, hF⟩ := ih b hb hbκ
      have : Countable (labelsBelow ℵ₁ ν) := by
        rw [← mk_le_aleph0_iff, ← Order.lt_succ_iff, succ_aleph0]
        exact mk_labelsBelow_lt hν
      obtain ⟨t, ht⟩ := exists_injective_nat (labelsBelow (ℵ₁ : Cardinal.{u}) ν)
      obtain ⟨E, hE⟩ := exists_map_of_rank hκ b _ hbκ (RankGE.of_finite_fibers b t fun n =>
        Set.Subsingleton.finite fun i hi j hj => ht (hi.trans hj.symm))
      obtain ⟨G, hG⟩ := exists_extend E
      refine ⟨fun x => G x ∪ F x, fun i => ⟨fun hi => ?_, ?_⟩⟩
      · refine (hE ⟨i, hi⟩).mono (fun x hx =>
          ⟨hx.1, hG x ⟨i, hi⟩ fun h => hx.2 (Finset.mem_union_left _ h)⟩) ?_
        refine (opow_le_opow_iff_right h1).2 (le_trans ?_ le_self_add)
        exact_mod_cast (natCast_lt_omega0 (t ⟨i, hi⟩ + 2)).le
      · exact (hF i).mono (fun x hx => ⟨hx.1, fun h => hx.2 (Finset.mem_union_right _ h)⟩) le_rfl

/-- A finite set mapping on any ordinal of size at most `ℵ₁` such that every label is omitted only
on a set of type less than `ω₁ ^ (ω + 2)` (Erdős, Hajnal and Milner). -/
theorem exists_layers {β : Ordinal.{u}} (hβ : β.card ≤ ℵ₁) :
    ∃ F : β.ToType → Finset (Ix (ℵ₁ : Cardinal.{u})),
      ∀ i, typeLT {y | i ∉ F y} < (ℵ₁ : Cardinal.{u}).ord ^ (ω + 2) := by
  obtain ⟨F, hF⟩ := exists_layers_opow β hβ
  have hle : β ≤ (ℵ₁ : Cardinal.{u}).ord ^ β :=
    right_le_opow β (Ascent.one_lt_ord isRegular_aleph_one.aleph0_le)
  refine ⟨fun x => F x.toOrd.1, fun i => ?_⟩
  obtain ⟨σ, hσ, f, hf, hb⟩ := hF i
  refine lt_of_le_of_lt ?_ hσ
  rw [← type_toType σ, type_le_iff']
  have hmem : ∀ x : {x : β.ToType | i ∉ F x.toOrd.1},
      x.1.toOrd.1 ∈ {x | x < (ℵ₁ : Cardinal.{u}).ord ^ β ∧ i ∉ F x} :=
    fun x => ⟨x.1.toOrd.2.trans_le hle, x.2⟩
  refine ⟨RelEmbedding.ofMonotone (fun x => ToType.mk ⟨f x.1.toOrd.1, hb _ (hmem x)⟩) ?_⟩
  intro x y hxy
  rw [OrderIso.lt_iff_lt]
  exact hf (hmem x) (hmem y) (ToType.mk.symm.lt_iff_lt.2 hxy)

end RaylessOrdinals
