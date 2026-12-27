import RaylessOrdinals.Basic

/-!
# Order types of subsets of a well-ordered set

Elementary facts on the order types of subsets of a well-ordered set `V` which are used for the
generic antichains: additivity along a cut, additive indecomposability of the powers of `ω`
for (not necessarily consecutive) finite unions, and a criterion for a set to have type at
least `ω ^ γ`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.Cohen

universe u v

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- The order type of a union of two sets, one of which lies entirely before the other. -/
theorem type_union {S T : Set V} (sep : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    typeLT (S ∪ T : Set V) = typeLT S + typeLT T := by
  classical
  rw [← Ordinal.type_sum_lex]
  apply le_antisymm
  · let f : (S ∪ T : Set V) → S ⊕ T := fun v =>
      if h : v.1 ∈ S then .inl ⟨v, h⟩ else .inr ⟨v, v.2.resolve_left h⟩
    refine (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro a b lt
    by_cases ha : a.1 ∈ S <;> by_cases hb : b.1 ∈ S
    · simpa [f, ha, hb] using lt
    · simp [f, ha, hb]
    · exact (lt_asymm lt (sep b.1 hb a.1 (a.2.resolve_left ha))).elim
    · simpa [f, ha, hb] using lt
  · let f : S ⊕ T → (S ∪ T : Set V) :=
      Sum.elim (fun x => ⟨x, Or.inl x.2⟩) fun y => ⟨y, Or.inr y.2⟩
    refine (RelEmbedding.ofMonotone f ?_).ordinal_type_le
    intro a b h
    cases h with
    | inl h => exact h
    | inr h => exact h
    | sep x y => exact sep x x.2 y y.2

/-- The order type of a set is the sum of the types of its two parts at a cut. -/
theorem type_split (X : Set V) (x : V) :
    typeLT X = typeLT (X ∩ Iio x : Set V) + typeLT (X ∩ Ici x : Set V) := by
  have sep : ∀ a ∈ X ∩ Iio x, ∀ b ∈ X ∩ Ici x, a < b := fun a ha b hb => lt_of_lt_of_le ha.2 hb.2
  rw [← type_union sep, ← inter_union_distrib_left, Iio_union_Ici, inter_univ]

/-- Two sets, one before the other, inside a third one. -/
theorem type_add_le {S T U : Set V} (hs : S ⊆ U) (ht : T ⊆ U)
    (sep : ∀ x ∈ S, ∀ y ∈ T, x < y) : typeLT S + typeLT T ≤ typeLT U :=
  (type_union sep).symm.trans_le (Ordinal.type_mono (union_subset hs ht))

/-- The initial segment of `X` below one of its points, in two descriptions. -/
theorem type_inter_Iio {X : Set V} (x : X) :
    typeLT (X ∩ Iio x.1 : Set V) = Ordinal.typein (α := X) (· < ·) x :=
  OrderIso.ordinalType_congr (β := Iio x)
    { toFun := fun v => ⟨⟨v, v.2.1⟩, v.2.2⟩
      invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- Proper initial segments have smaller type. -/
theorem type_inter_Iio_lt {X : Set V} {x : V} (hx : x ∈ X) :
    typeLT (X ∩ Iio x : Set V) < typeLT X :=
  (type_inter_Iio ⟨x, hx⟩).trans_lt (Ordinal.typein_lt_type _ _)

/-- Every smaller ordinal is the type of the initial segment below some point. -/
theorem exists_point {X : Set V} {a : Ordinal.{u}} (h : a < typeLT X) :
    ∃ x ∈ X, typeLT (X ∩ Iio x : Set V) = a := by
  obtain ⟨x, hx⟩ := Ordinal.typein_surj (α := X) (· < ·) h
  exact ⟨x, x.2, (type_inter_Iio x).trans hx⟩

theorem type_empty : typeLT (∅ : Set V) = 0 :=
  Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance

theorem type_singleton (x : V) : typeLT ({x} : Set V) = 1 := by
  rw [Ordinal.type_eq_one_iff_unique]
  exact ⟨inferInstance⟩

/-- A set of positive type is nonempty. -/
theorem nonempty_of_type {γ : Ordinal.{u}} {J : Set V} (full : ω ^ γ ≤ typeLT J) :
    J.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h, type_empty] at full
  exact full.not_gt (Ordinal.opow_pos γ Ordinal.omega0_pos)

/-- Finite sets have type below every positive power of `ω`. -/
theorem type_finite_lt {γ : Ordinal.{u}} (pos : 0 < γ) {S : Set V} (fin : S.Finite) :
    typeLT S < ω ^ γ := by
  have lt : typeLT S < ω := by
    rw [← Ordinal.card_lt_aleph0, Ordinal.card_type]
    exact Cardinal.lt_aleph0_iff_set_finite.mpr fin
  refine lt.trans_le ?_
  have h := Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.one_le_iff_pos.mpr pos)
  rwa [Ordinal.opow_one] at h

/-- The multiples of an indecomposable power behave subadditively for unions. -/
theorem type_union_lt_mul {c : Ordinal.{u}}
    (base : ∀ A B : Set V, ω ^ c ≤ typeLT (A ∪ B : Set V) → ω ^ c ≤ typeLT A ∨ ω ^ c ≤ typeLT B)
    (N : ℕ) : ∀ (n m : ℕ), n + m = N → ∀ A B : Set V, typeLT A < ω ^ c * n →
      typeLT B < ω ^ c * m → typeLT (A ∪ B : Set V) < ω ^ c * N := by
  -- removing a last block of type `ω ^ c`
  have peel (k : ℕ) (A : Set V) (x : V) (big : ω ^ c ≤ typeLT (A ∩ Ici x : Set V))
      (lt : typeLT A < ω ^ c * ((k + 1 : ℕ) : Ordinal.{u})) :
      typeLT (A ∩ Iio x : Set V) < ω ^ c * k := by
    by_contra! h
    rw [Nat.cast_succ, mul_add, mul_one, type_split A x] at lt
    exact lt.not_ge (add_le_add h big)
  induction N with
  | zero =>
    intro n m eq A B hA
    have : n = 0 := by omega
    subst this
    simp at hA
  | succ N ih =>
    intro n m eq A B hA hB
    by_contra! h
    rw [Nat.cast_succ, mul_add, mul_one] at h
    have pos : 0 < ω ^ c := Ordinal.opow_pos c Ordinal.omega0_pos
    obtain ⟨x, -, hx⟩ :=
      exists_point ((lt_add_of_pos_right (ω ^ c * (N : Ordinal.{u})) pos).trans_le h)
    rw [type_split (A ∪ B) x, hx] at h
    have last := le_of_add_le_add_left h
    rw [union_inter_distrib_right] at last hx
    rcases base _ _ last with big | big
    · rcases n with _ | n
      · simp at hA
      have := ih n m (by omega) (A ∩ Iio x) (B ∩ Iio x) (peel n A x big hA)
        ((Ordinal.type_mono inter_subset_left).trans_lt hB)
      exact this.ne hx
    · rcases m with _ | m
      · simp at hB
      have := ih n m (by omega) (A ∩ Iio x) (B ∩ Iio x)
        ((Ordinal.type_mono inter_subset_left).trans_lt hA) (peel m B x big hB)
      exact this.ne hx

/-- If a union of two sets has type at least `ω ^ γ`, so has one of the two sets. -/
theorem full_or (γ : Ordinal.{u}) : ∀ A B : Set V, ω ^ γ ≤ typeLT (A ∪ B : Set V) →
    ω ^ γ ≤ typeLT A ∨ ω ^ γ ≤ typeLT B := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro A B h
    by_contra! small
    obtain ⟨hA, hB⟩ := small
    rcases eq_or_ne γ 0 with rfl | ne
    · rw [Ordinal.opow_zero, Order.lt_one_iff, Ordinal.type_eq_zero_iff_isEmpty,
        isEmpty_coe_sort] at hA hB
      rw [hA, hB, union_empty, type_empty, Ordinal.opow_zero] at h
      exact h.not_gt zero_lt_one
    obtain ⟨c, hc, n, hn⟩ := (Ordinal.lt_omega0_opow ne).mp hA
    obtain ⟨d, hd, m, hm⟩ := (Ordinal.lt_omega0_opow ne).mp hB
    have up {e : Ordinal.{u}} (k : ℕ) (he : e ≤ max c d) :
        ω ^ e * (k : Ordinal.{u}) ≤ ω ^ max c d * (k : Ordinal.{u}) :=
      mul_le_mul_left (Ordinal.opow_le_opow_right Ordinal.omega0_pos he) _
    have := type_union_lt_mul (ih (max c d) (max_lt hc hd)) (n + m) n m rfl A B
      (hn.trans_le (up n (le_max_left _ _))) (hm.trans_le (up m (le_max_right _ _)))
    exact h.not_gt
      (this.trans (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 _) (max_lt hc hd)))

/-- The same for finite unions. -/
theorem full_biUnion {ι : Type v} (γ : Ordinal.{u}) (F : Finset ι) (C : ι → Set V)
    (h : ω ^ γ ≤ typeLT (⋃ i ∈ F, C i : Set V)) : ∃ i ∈ F, ω ^ γ ≤ typeLT (C i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := nonempty_of_type h
    simp at hx
  | insert a F _ ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases full_or γ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self a F, h⟩
    obtain ⟨i, hi, k⟩ := ih h
    exact ⟨i, Finset.mem_insert_of_mem hi, k⟩

/-- A subset of full type of a set of type `ω ^ γ` is not bounded by an element of the set. -/
theorem exists_ge {γ : Ordinal.{u}} {J S : Set V} (full : typeLT J = ω ^ γ) (sub : S ⊆ J)
    (big : ω ^ γ ≤ typeLT S) {x : V} (hx : x ∈ J) : ∃ z ∈ S, x ≤ z := by
  by_contra! h
  have le : typeLT S ≤ typeLT (J ∩ Iio x : Set V) :=
    Ordinal.type_mono fun v hv => ⟨sub hv, h v hv⟩
  exact ((big.trans le).trans_lt (type_inter_Iio_lt hx)).ne full.symm

/-- Beyond every point of a set of type `ω ^ γ` there is a piece of type `ω ^ ζ`, bounded by a
further point, for every `ζ < γ`. -/
theorem exists_piece {γ ζ : Ordinal.{u}} (lt : ζ < γ) {J : Set V} (full : typeLT J = ω ^ γ)
    {x : V} (hx : x ∈ J) :
    ∃ (K : Set V) (y : V), K ⊆ J ∧ y ∈ J ∧ (∀ k ∈ K, x < k ∧ k < y) ∧ typeLT K = ω ^ ζ := by
  have cut : J ∩ Iic x = (J ∩ Iio x) ∪ {x} := by
    ext v
    simp only [mem_inter_iff, mem_Iic, mem_union, mem_Iio, mem_singleton_iff, le_iff_lt_or_eq]
    constructor
    · rintro ⟨h, k | k⟩
      exacts [Or.inl ⟨h, k⟩, Or.inr k]
    · rintro (h | rfl)
      exacts [⟨h.1, Or.inl h.2⟩, ⟨hx, Or.inr rfl⟩]
  have lim : Order.IsSuccLimit (ω ^ γ) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (pos_of_gt lt).ne'
  have small : typeLT (J ∩ Iic x : Set V) < ω ^ γ := by
    rw [cut, type_union, type_singleton]
    · exact lim.add_one_lt ((type_inter_Iio_lt hx).trans_eq full)
    · rintro a ha _ rfl
      exact ha.2
  have up : ω ^ ζ < ω ^ γ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr lt
  have sum := Ordinal.isPrincipal_add_omega0_opow γ small up
  obtain ⟨y, hy, ty⟩ := exists_point (sum.trans_eq full.symm)
  have xy : x < y := by
    by_contra! h
    have le : typeLT (J ∩ Iio y : Set V) ≤ typeLT (J ∩ Iic x : Set V) :=
      Ordinal.type_mono fun v hv => ⟨hv.1, hv.2.le.trans h⟩
    rw [ty] at le
    exact le.not_gt (lt_add_of_pos_right _ (Ordinal.opow_pos ζ Ordinal.omega0_pos))
  refine ⟨J ∩ Ioo x y, y, inter_subset_left, hy, fun k hk => hk.2, ?_⟩
  have eq : J ∩ Iio y = (J ∩ Iic x) ∪ (J ∩ Ioo x y) := by
    rw [← inter_union_distrib_left, Iic_union_Ioo_eq_Iio xy]
  have sep : ∀ a ∈ J ∩ Iic x, ∀ b ∈ J ∩ Ioo x y, a < b :=
    fun a ha b hb => lt_of_le_of_lt ha.2 hb.2.1
  rw [eq, type_union sep] at ty
  exact add_left_cancel ty

/-- A set `A` has type at least `ω ^ ζ` if, for some nonempty set `K` of marks, `A` has a trace of
type at least `ω ^ t` between every mark and some other mark, for all `t < ζ`. -/
theorem assemble {ζ : Ordinal.{u}} (pos : 0 < ζ) {A K : Set V} (ne : K.Nonempty)
    (h : ∀ t < ζ, ∀ x ∈ K, ∃ y ∈ K, ω ^ t ≤ typeLT (A ∩ Ioo x y : Set V)) :
    ω ^ ζ ≤ typeLT A := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl | ⟨t, rfl⟩ | lim
  · exact (lt_irrefl _ pos).elim
  · have step (n : ℕ) : ∃ y ∈ K, ω ^ t * (n : Ordinal.{u}) ≤ typeLT (A ∩ Iio y : Set V) := by
      induction n with
      | zero =>
        obtain ⟨y, hy⟩ := ne
        exact ⟨y, hy, by simp⟩
      | succ n ih =>
        obtain ⟨x, hx, le⟩ := ih
        obtain ⟨y, hy, big⟩ := h t (Order.lt_succ t) x hx
        obtain ⟨z, hz⟩ := nonempty_of_type big
        refine ⟨y, hy, ?_⟩
        rw [Nat.cast_succ, mul_add, mul_one]
        refine (add_le_add le big).trans (type_add_le ?_ ?_ ?_)
        · exact fun v hv => ⟨hv.1, lt_trans hv.2 (hz.2.1.trans hz.2.2)⟩
        · exact fun v hv => ⟨hv.1, hv.2.2⟩
        · exact fun a ha b hb => lt_trans ha.2 hb.2.1
    by_contra! bad
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0_opow_succ.mp bad
    obtain ⟨y, _, le⟩ := step n
    exact hn.not_ge (le.trans (Ordinal.type_mono inter_subset_left))
  · apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero lim).2
    intro t ht
    obtain ⟨x, hx⟩ := ne
    obtain ⟨y, _, le⟩ := h t ht x hx
    exact le.trans (Ordinal.type_mono inter_subset_left)

end RaylessOrdinals.Cohen
