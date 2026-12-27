import RaylessOrdinals.Main
import RaylessOrdinals.SuccessorAux

/-!
# Successor cardinals

For an uncountable cardinal `θ` the rank obstruction at `κ = θ⁺` is expressed through the ranks of
the constant functions on `θ`. Together with the classification this decides `P(κ ^ e * q)` when
`2 ^ θ = θ⁺`. The last section restates the results in terms of the rank `rankOf` of the constant
functions.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A function from `θ⁺` to a limit ordinal `δ` is bounded by some `c < δ` on a set of size `θ`. -/
theorem exists_bounded_on_large {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {δ : Ordinal.{u}}
    (w : Ix (Order.succ θ) → Ordinal.{u}) (hw : ∀ i, w i < δ) :
    ∃ c < δ, ∃ A : Set (Ix (Order.succ θ)), #A = θ ∧ ∀ i ∈ A, w i ≤ c := by
  have hκ : (Order.succ θ).IsRegular := isRegular_succ hθ
  have hle : θ ≤ #(Ix (Order.succ θ)) := by
    rw [mk_ord_toType]
    exact Order.le_succ θ
  rcases lt_or_ge θ δ.cof with hcof | hcof
  · obtain ⟨A, hA⟩ := le_mk_iff_exists_set.1 hle
    have hsup : ⨆ i : A, w i < δ := iSup_lt_of_lt_cof (by rwa [hA]) fun i => hw i
    exact ⟨_, hsup, A, hA, fun i hi => Ordinal.le_iSup (fun i : A => w i) ⟨i, hi⟩⟩
  · obtain ⟨S, hS, hScard⟩ := Order.exists_cof_eq (α := δ.ToType)
    rw [cof_toType] at hScard
    choose f hfS hf using fun i => hS (ToType.mk ⟨w i, hw i⟩)
    obtain ⟨a, ha⟩ := infinite_pigeonhole_card (fun i => (⟨f i, hfS i⟩ : S)) (Order.succ θ)
      (by rw [mk_ord_toType]) hκ.aleph0_le
      (by rw [hκ.cof_ord, hScard]; exact Order.lt_succ_iff.2 hcof)
    obtain ⟨A, hAsub, hA⟩ := le_mk_iff_exists_subset.1 ((Order.le_succ θ).trans ha)
    refine ⟨(ToType.mk.symm a.1 : Iio δ), (ToType.mk.symm a.1).2, A, hA, fun i hi => ?_⟩
    have hia : f i = a.1 := congrArg Subtype.val (hAsub hi)
    have := ToType.mk.symm.monotone (hf i)
    rw [hia, OrderIso.symm_apply_apply] at this
    exact this

/-- Subsets of `θ⁺` of size less than `θ⁺` are not larger than `θ`. -/
theorem mk_le_mk_ix {θ : Cardinal.{u}} {A : Set (Ix (Order.succ θ))} (hA : #A < Order.succ θ) :
    #A ≤ #(Ix θ) := by
  rw [mk_ord_toType]
  exact Order.lt_succ_iff.1 hA

/-- The obstruction at `θ⁺` for a limit ordinal `δ`, and for `δ + 1` if the cofinality of the limit
ordinal `δ` is at most `θ`: some constant function on `θ` with a value below `δ` has rank at least
`δ`. -/
theorem obstruction_succ_limit_iff {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {δ e : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (he : e = δ ∨ e = δ + 1 ∧ δ.cof ≤ θ) :
    Obstruction (Order.succ θ) e ↔ ∃ c < δ, RankGE (fun _ : Ix θ => c) δ := by
  constructor
  · rintro (⟨δ', hδ', he', w, hw, hr⟩ | ⟨b, hb, hcof, -⟩)
    · obtain rfl : δ' = δ := by
        rcases he with rfl | ⟨rfl, -⟩ <;> rcases he' with h | ⟨h, -⟩
        · exact h.symm
        · exact absurd (h ▸ hδ) (Order.not_isSuccLimit_add_one _)
        · exact absurd (h ▸ hδ') (Order.not_isSuccLimit_add_one _)
        · exact (Order.succ_injective h).symm
      obtain ⟨c, hc, A, hA, hwA⟩ := exists_bounded_on_large hθ w hw
      refine ⟨c, hc, RankGE.const_of_card_le (A := A) ?_ (by rw [mk_ord_toType, hA])⟩
      refine (hr A (by rw [hA]; exact Order.lt_succ θ)).mono ?_ le_rfl
      convert finite_empty using 1
      ext i
      simpa using hwA i i.2
    · rcases he with rfl | ⟨rfl, hcof'⟩
      · exact absurd (hb ▸ hδ) (Order.not_isSuccLimit_add_one _)
      · obtain rfl := Order.succ_injective hb
        exact absurd (Order.succ_le_iff.1 (hcof hδ)) hcof'.not_gt
  · rintro ⟨c, hc, hr⟩
    refine Or.inl ⟨δ, hδ, he.imp_right fun h => ⟨h.1, Order.lt_succ_iff.2 h.2⟩, fun _ => c,
      fun _ => hc, fun A hA => hr.const_of_card_le (mk_le_mk_ix hA)⟩

/-- The obstruction at `θ⁺` for all other exponents `b + 1`: the constant function `b` on `θ` has
rank above `b`. -/
theorem obstruction_succ_iff {θ : Cardinal.{u}} {b : Ordinal.{u}}
    (hb : Order.IsSuccLimit b → θ < b.cof) :
    Obstruction (Order.succ θ) (b + 1) ↔ RankGE (fun _ : Ix θ => b) (b + 1) := by
  constructor
  · rintro (⟨δ, hδ, h | ⟨h, hcof⟩, -⟩ | ⟨b', h, -, hr⟩)
    · exact absurd (h ▸ hδ) (Order.not_isSuccLimit_add_one _)
    · obtain rfl := Order.succ_injective h
      exact absurd (hb hδ) (Order.lt_succ_iff.1 hcof).not_gt
    · obtain rfl := Order.succ_injective h
      have hle : θ ≤ #(Ix (Order.succ θ)) := by
        rw [mk_ord_toType]
        exact Order.le_succ θ
      obtain ⟨A, hA⟩ := le_mk_iff_exists_set.1 hle
      exact (hr A (by rw [hA]; exact Order.lt_succ θ)).const_of_card_le
        (by rw [mk_ord_toType, hA])
  · intro h
    exact Or.inr ⟨b, rfl, fun hlim => Order.succ_le_of_lt (hb hlim),
      fun A hA => h.const_of_card_le (mk_le_mk_ix hA)⟩

/-- Let `2 ^ θ = θ⁺ = κ`, let `δ` be a limit ordinal, and let `e = δ`, or `e = δ + 1` where the
cofinality of `δ` is at most `θ`. Then `P(κ ^ e * q)` holds if and only if every constant function
on `θ` with a value below `δ` has rank less than `δ`. -/
theorem positive_iff_of_limit {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) (hpow : 2 ^ θ = Order.succ θ)
    {δ e q : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (he : e = δ ∨ e = δ + 1 ∧ δ.cof ≤ θ)
    (hcard : e.card ≤ Order.succ θ) (hq0 : 0 < q) (hq : q < (Order.succ θ).ord) :
    HasPathOrIndepSetOfType ((Order.succ θ).ord ^ e * q) ↔
      ∀ c < δ, ¬ RankGE (fun _ : Ix θ => c) δ := by
  have hω : ω ≤ e := by
    rcases he with rfl | ⟨rfl, -⟩
    · exact omega0_le_of_isSuccLimit hδ
    · exact (omega0_le_of_isSuccLimit hδ).trans le_self_add
  rw [← not_iff_not, classification (isRegular_succ hθ.le) (hθ.trans (Order.lt_succ θ))
    (succ_power_le hθ.le hpow) hω hcard hq0 hq, obstruction_succ_limit_iff hθ.le hδ he]
  push Not
  rfl

/-- Let `2 ^ θ = θ⁺ = κ` and let `b ≥ ω` be a successor ordinal or a limit ordinal of cofinality
greater than `θ`. Then `P(κ ^ (b + 1) * q)` holds if and only if the constant function `b` on `θ`
has rank `b`. -/
theorem positive_iff_of_succ {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) (hpow : 2 ^ θ = Order.succ θ)
    {b q : Ordinal.{u}} (hω : ω ≤ b) (hb : Order.IsSuccLimit b → θ < b.cof)
    (hcard : b.card ≤ Order.succ θ) (hq0 : 0 < q) (hq : q < (Order.succ θ).ord) :
    HasPathOrIndepSetOfType ((Order.succ θ).ord ^ (b + 1) * q) ↔
      ¬ RankGE (fun _ : Ix θ => b) (b + 1) := by
  have hκ : ℵ₀ < Order.succ θ := hθ.trans (Order.lt_succ θ)
  have hcard' : (b + 1).card ≤ Order.succ θ := by
    rw [card_add, card_one]
    exact add_le_of_le hκ.le hcard (one_lt_aleph0.trans hκ).le
  rw [← not_iff_not, not_not, classification (isRegular_succ hθ.le) hκ
    (succ_power_le hθ.le hpow) (hω.trans le_self_add) hcard' hq0 hq, obstruction_succ_iff hb]

/-! ### Formulation with the rank of constant functions -/

/-- The index set of an uncountable cardinal is uncountable. -/
theorem uncountable_ix {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) : Uncountable (Ix θ) := by
  rwa [← aleph0_lt_mk_iff, mk_ord_toType]

/-- For uncountable `θ`, `Free θ` says that every constant function on `θ` has its value as rank. -/
theorem free_iff_rankOf {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) :
    Free θ ↔ ∀ b : Ordinal.{u}, rankOf (fun _ : Ix θ => b) = b := by
  have := uncountable_ix hθ
  rw [free_iff hθ]
  refine forall_congr' fun b => ?_
  rw [rankGE_iff_le_rankOf, not_le, Order.lt_add_one_iff]
  exact ⟨fun h => h.antisymm (le_rankOf_const b), fun h => h.le⟩

/-- The first part of the successor case, for `e = δ` and for `e = δ + 1` with `δ` of cofinality at
most `θ`. -/
theorem positive_iff_rankOf_of_limit {θ : Cardinal.{u}} (hθ : ℵ₀ < θ)
    (hpow : 2 ^ θ = Order.succ θ) {δ e q : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (he : e = δ ∨ e = δ + 1 ∧ δ.cof ≤ θ) (hcard : e.card ≤ Order.succ θ) (hq0 : 0 < q)
    (hq : q < (Order.succ θ).ord) :
    HasPathOrIndepSetOfType ((Order.succ θ).ord ^ e * q) ↔
      ∀ c < δ, rankOf (fun _ : Ix θ => c) < δ := by
  have := uncountable_ix hθ
  rw [positive_iff_of_limit hθ hpow hδ he hcard hq0 hq]
  simp only [rankGE_iff_le_rankOf, not_le]

/-- The second part of the successor case, for all other infinite exponents `b + 1`. -/
theorem positive_iff_rankOf_of_succ {θ : Cardinal.{u}} (hθ : ℵ₀ < θ)
    (hpow : 2 ^ θ = Order.succ θ) {b q : Ordinal.{u}} (hω : ω ≤ b)
    (hb : Order.IsSuccLimit b → θ < b.cof) (hcard : b.card ≤ Order.succ θ) (hq0 : 0 < q)
    (hq : q < (Order.succ θ).ord) :
    HasPathOrIndepSetOfType ((Order.succ θ).ord ^ (b + 1) * q) ↔
      rankOf (fun _ : Ix θ => b) = b := by
  have := uncountable_ix hθ
  rw [positive_iff_of_succ hθ hpow hω hb hcard hq0 hq, rankGE_iff_le_rankOf, not_le,
    Order.lt_add_one_iff]
  exact ⟨fun h => h.antisymm (le_rankOf_const b), fun h => h.le⟩

end RaylessOrdinals
