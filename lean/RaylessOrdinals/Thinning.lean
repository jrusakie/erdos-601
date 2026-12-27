import RaylessOrdinals.Main

/-!
# Thinning and expansion

Two tools for exponents of singular cardinality. Fewer than `l` sets of size at least `l`, where
`l` is regular and uncountable, contain pairwise disjoint sets of size `l` whose union is an
antichain of a given normal order (`NormalOrder.thin_family`). A set of type at least `ω ^ η`,
`η > κ`, has at most `max ℵ₀ (cof η)` subsets of types at least `ω ^ ξ`, `κ ≤ ξ < η`, such that a
set which is large in each of them is large in the whole set (`exists_expansion`).
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### Thinning -/

/-- A set of size at least `l` has a subset of size `l` in which all but finitely many points have
fewer than `l` successors. -/
theorem NormalOrder.exists_tame {V : Type u} {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) {X : Set V} (hX : l ≤ #X) :
    ∃ X' ⊆ X, #X' = l ∧ ∃ C : Set V, C.Finite ∧ ∀ x ∉ C, #{y | y ∈ X' ∧ r x y} < l := by
  by_cases h : ∃ x, l ≤ #{y | y ∈ X ∧ r x y}
  · obtain ⟨x₀, hx₀, hmin⟩ :=
      (Cohen.wellFounded_flip hr).has_min {x | l ≤ #{y | y ∈ X ∧ r x y}} h
    obtain ⟨X', hX', hcard⟩ := le_mk_iff_exists_subset.1 hx₀
    refine ⟨X', fun y hy => (hX' hy).1, hcard, insert x₀ {b | r b x₀},
      (hr.finite_below x₀).insert x₀, fun x hx => ?_⟩
    by_contra! hle
    obtain ⟨y, hy, hxy⟩ : Nonempty {y | y ∈ X' ∧ r x y} :=
      mk_ne_zero_iff.1 (aleph0_pos.trans_le (hl.trans hle)).ne'
    rcases hr.chain_below hxy (hX' hy).2 with rfl | h1 | h1
    · exact hx (mem_insert _ _)
    · exact hx (mem_insert_of_mem _ h1)
    · exact hmin x (hle.trans (mk_le_mk_of_subset fun y hy => ⟨(hX' hy.1).1, hy.2⟩)) h1
  · push Not at h
    obtain ⟨X', hX', hcard⟩ := le_mk_iff_exists_subset.1 hX
    refine ⟨X', hX', hcard, ∅, finite_empty, fun x _ => ?_⟩
    have hsub : {y | y ∈ X' ∧ r x y} ⊆ {y | y ∈ X ∧ r x y} := fun y hy => ⟨hX' hy.1, hy.2⟩
    exact (mk_le_mk_of_subset hsub).trans_lt (h x)

/-- Thinning. Fewer than `l` sets of size at least `l`, where `l` is regular and uncountable,
contain pairwise disjoint sets of size `l` whose union is an antichain. -/
theorem NormalOrder.thin_family {V : Type u} {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {l : Cardinal.{u}} (hl : l.IsRegular) (hunc : ℵ₀ < l)
    {T : Type u} (hT : #T < l) (X : T → Set V) (hX : ∀ t, l ≤ #(X t)) :
    ∃ Z : T → Set V, (∀ t, Z t ⊆ X t) ∧ (∀ t, #(Z t) = l) ∧
      (∀ s t, s ≠ t → Disjoint (Z s) (Z t)) ∧
      ∀ s t, ∀ a ∈ Z s, ∀ b ∈ Z t, ¬ r a b := by
  choose X' hX' hcard C hCfin hC using fun t => hr.exists_tame hunc.le (hX t)
  have hClt : #(⋃ t, C t) < l :=
    (card_iUnion_lt_iff_forall_of_isRegular hl hT).2 fun t =>
      (hCfin t).lt_aleph0.trans hunc
  obtain ⟨w, wo, hw⟩ := Cardinal.exists_ord_eq (Ix l × T)
  have hle : #(Ix l × T) ≤ l := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact (mul_le_mul' le_rfl hT.le).trans (mul_eq_self hunc.le).le
  have hseg : ∀ p : Ix l × T, #{q // w q p} < l := fun p => by
    have := Cardinal.card_typein_lt (r := w) p hw
    exact (show #{q // w q p} < #(Ix l × T) by simpa using this).trans_le hle
  -- one step of the recursion
  have key : ∀ (p : Ix l × T) (g : {q // w q p} → V), ∃ x ∈ X' p.2, x ∉ ⋃ t, C t ∧
      ∀ q, g q ∉ ⋃ t, C t → x ≠ g q ∧ ¬ r x (g q) ∧ ¬ r (g q) x := by
    intro p g
    let B : {q // w q p} → Set V := fun q =>
      {x | x ∈ X' p.2 ∧ g q ∉ ⋃ t, C t ∧ (x = g q ∨ r x (g q) ∨ r (g q) x)}
    have hB : ∀ q, #(B q) < l := by
      intro q
      by_cases hq : g q ∈ ⋃ t, C t
      · have : IsEmpty (B q) := ⟨fun x => x.2.2.1 hq⟩
        rw [mk_eq_zero]
        exact aleph0_pos.trans hunc
      · have hsub : B q ⊆ insert (g q) {b | r b (g q)} ∪ {y | y ∈ X' p.2 ∧ r (g q) y} := by
          rintro x ⟨hx, -, h | h | h⟩
          exacts [.inl (.inl h), .inl (.inr h), .inr ⟨hx, h⟩]
        refine (mk_le_mk_of_subset hsub).trans_lt ((mk_union_le _ _).trans_lt
          (add_lt_of_lt hunc.le ?_ (hC p.2 _ fun h => hq (mem_iUnion.2 ⟨_, h⟩))))
        exact ((hr.finite_below (g q)).insert (g q)).lt_aleph0.trans hunc
    have hBlt : #((⋃ t, C t) ∪ ⋃ q, B q : Set V) < l :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hunc.le hClt
        ((card_iUnion_lt_iff_forall_of_isRegular hl (hseg p)).2 hB))
    obtain ⟨x, hx, hxB⟩ : ∃ x ∈ X' p.2, x ∉ (⋃ t, C t) ∪ ⋃ q, B q := by
      by_contra! hc
      exact ((mk_le_mk_of_subset hc).trans_lt hBlt).ne (hcard p.2)
    refine ⟨x, hx, fun h => hxB (.inl h), fun q hq => ?_⟩
    have hxq : ¬ (x = g q ∨ r x (g q) ∨ r (g q) x) := fun h =>
      hxB (.inr (mem_iUnion.2 ⟨q, hx, hq, h⟩))
    push Not at hxq
    exact hxq
  choose c hcX hcC hc using key
  let f : Ix l × T → V := wo.wf.fix fun p g => c p fun q => g q.1 q.2
  have hf : ∀ p, f p = c p fun q => f q.1 := fun p => wo.wf.fix_eq _ p
  have hfC : ∀ p, f p ∉ ⋃ t, C t := fun p => by rw [hf p]; exact hcC _ _
  have hstep : ∀ q p, w q p → f p ≠ f q ∧ ¬ r (f p) (f q) ∧ ¬ r (f q) (f p) := by
    intro q p hqp
    have := hc p (fun q => f q.1) ⟨q, hqp⟩ (hfC q)
    rwa [← hf p] at this
  have hinj : Function.Injective f := by
    intro p q he
    rcases trichotomous_of w p q with h | h | h
    · exact absurd he.symm (hstep p q h).1
    · exact h
    · exact absurd he (hstep q p h).1
  refine ⟨fun t => range fun i => f (i, t), ?_, ?_, ?_, ?_⟩
  · rintro t _ ⟨i, rfl⟩
    refine hX' t ?_
    change f (i, t) ∈ X' t
    rw [hf (i, t)]
    exact hcX (i, t) _
  · intro t
    rw [mk_range_eq _ fun i j h => (Prod.ext_iff.1 (hinj h)).1, mk_ord_toType]
  · intro s t hst
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    exact hst (Prod.ext_iff.1 (hinj h)).2.symm
  · rintro s t _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hab
    change r (f (i, s)) (f (j, t)) at hab
    rcases trichotomous_of w (i, s) (j, t) with h | h | h
    · exact (hstep _ _ h).2.2 hab
    · rw [h] at hab
      exact hr.irrefl _ hab
    · exact (hstep _ _ h).2.1 hab

/-! ### Expansion -/

/-- The bound on the number of children. -/
noncomputable def expansionCost (η : Ordinal.{u}) : Cardinal.{u} := max ℵ₀ η.cof

/-- Ordinals of size at most a singular cardinal have a smaller expansion cost. -/
theorem expansionCost_lt {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    {η : Ordinal.{u}} (hη : η.card ≤ κ) : expansionCost η < κ := by
  refine max_lt hunc (lt_of_le_of_ne ((cof_le_card η).trans hη) fun he => ?_)
  exact hsing ⟨hunc.le, by rw [← he, cof_ord_cof]⟩

/-- Expansion. A set `R` of type at least `ω ^ η`, `η > κ`, has at most `max ℵ₀ (cof η)` subsets
of types at least `ω ^ ξ` with `κ ≤ ξ < η`, such that every set which is large in each of these
subsets is large in `R`. -/
theorem exists_expansion {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}
    (_hunc : ℵ₀ < κ) {η : Ordinal.{u}} (hη : κ.ord < η) {R : Set V} (hR : ω ^ η ≤ typeLT R) :
    ∃ (C : Type u) (ξ : C → Ordinal.{u}) (K : C → Set V), #C ≤ expansionCost η ∧
      (∀ c, K c ⊆ R ∧ κ.ord ≤ ξ c ∧ ξ c < η ∧ ω ^ ξ c ≤ typeLT (K c)) ∧
      ∀ W : Set V, (∀ c, ω ^ ξ c ≤ typeLT (W ∩ K c : Set V)) →
        ω ^ η ≤ typeLT (W ∩ R : Set V) := by
  rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨ξ, rfl⟩ | hlim
  · exact absurd hη not_lt_zero
  · rw [Order.succ_eq_add_one] at hη hR ⊢
    have hR' : ω ^ ξ * typeLT (ω : Ordinal.{u}).ToType ≤ typeLT R := by
      rwa [type_toType, ← opow_add_one]
    obtain ⟨B, hB, hBR, htB⟩ := Descent.exists_blocks hR'
    refine ⟨(ω : Ordinal.{u}).ToType, fun _ => ξ, B, ?_, fun c =>
      ⟨hBR c, Order.lt_add_one_iff.1 hη, Order.lt_add_one_iff.2 le_rfl, (htB c).ge⟩,
      fun W hW => ?_⟩
    · rw [mk_toType, card_omega0]
      exact le_max_left _ _
    · have h := Descent.mul_le_typeLT_of_blocks (B := fun c => W ∩ B c) (N := W ∩ R)
        (fun i j hij x hx y hy => hB hij x hx.2 y hy.2) hW
        (fun i => inter_subset_inter_right W (hBR i))
      rwa [type_toType, ← opow_add_one] at h
  · obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (α := η.ToType)
    refine ⟨S, fun c => max κ.ord c.1.toOrd.1, fun _ => R, ?_, fun c => ?_, fun W hW => ?_⟩
    · rw [hcard, cof_toType]
      exact le_max_right _ _
    · have hlt : max κ.ord c.1.toOrd.1 < η := max_lt hη c.1.toOrd.2
      exact ⟨subset_rfl, le_max_left _ _, hlt, (opow_le_opow_right omega0_pos hlt.le).trans hR⟩
    · refine (opow_le_of_isSuccLimit omega0_ne_zero hlim).2 fun b hb => ?_
      obtain ⟨c, hc, hbc⟩ := hS (ToType.mk ⟨b, hb⟩)
      refine (opow_le_opow_right omega0_pos ?_).trans (hW ⟨c, hc⟩)
      refine le_max_of_le_right ?_
      have h := ToType.mk.symm.monotone hbc
      rw [OrderIso.symm_apply_apply] at h
      exact Subtype.coe_le_coe.2 h

end RaylessOrdinals
