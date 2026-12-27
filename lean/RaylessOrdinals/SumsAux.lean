import RaylessOrdinals.Forest

/-!
# Order types of subsets of a well-ordered set

Auxiliary facts on order types of subsets: characterisation by order embeddings, splitting and
joining along an ordinal sum, indecomposability of the powers of `ω`, and the splitting of a set
of type at least `ω ^ δ`, `δ > 0`, into two disjoint sets of the same kind.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.SetTypes

universe u

variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- A set has order type at least `a` if and only if `a` embeds into it. -/
theorem le_type_iff {a : Ordinal.{u}} {S : Set V} :
    a ≤ typeLT S ↔ ∃ f : a.ToType ↪o V, ∀ x, f x ∈ S := by
  constructor
  · intro h
    rw [← type_toType a, type_le_iff'] at h
    obtain ⟨f⟩ := h
    refine ⟨OrderEmbedding.ofStrictMono (fun x => (f x : V)) fun x y hxy => ?_, fun x => (f x).2⟩
    exact f.map_rel_iff.2 hxy
  · rintro ⟨f, hf⟩
    rw [← type_toType a, type_le_iff']
    refine ⟨⟨⟨fun x => ⟨f x, hf x⟩, fun x y h => ?_⟩, ?_⟩⟩
    · exact f.injective (congrArg Subtype.val h)
    · intro x y
      exact f.lt_iff_lt

/-- A strictly monotone map from a well-ordered set into `S` bounds the type of `S` below. -/
theorem type_le_of_strictMono {W : Type u} [LinearOrder W] [WellFoundedLT W] {S : Set V}
    (f : W → V) (hf : StrictMono f) (hS : ∀ x, f x ∈ S) : typeLT W ≤ typeLT S := by
  rw [type_le_iff']
  refine ⟨⟨⟨fun x => ⟨f x, hS x⟩, fun x y h => ?_⟩, ?_⟩⟩
  · exact hf.injective (congrArg Subtype.val h)
  · intro x y
    exact hf.lt_iff_lt

/-- The image of a set under a strictly monotone map has the same type. -/
theorem type_image {W : Type u} [LinearOrder W] [WellFoundedLT W] {f : W → V}
    (hf : StrictMono f) (S : Set W) : typeLT (f '' S) = typeLT S := by
  refine OrderIso.ordinalType_congr (OrderIso.symm ?_)
  exact StrictMono.orderIsoOfSurjective (fun x : S => (⟨f x, x, x.2, rfl⟩ : f '' S))
    (fun x y h => hf h) (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

/-- A set of type at least `a + b` contains consecutive sets of types at least `a` and `b`. -/
theorem exists_split_add {a b : Ordinal.{u}} {S : Set V} (h : a + b ≤ typeLT S) :
    ∃ X Y : Set V, X ⊆ S ∧ Y ⊆ S ∧ (∀ x ∈ X, ∀ y ∈ Y, x < y) ∧ a ≤ typeLT X ∧ b ≤ typeLT Y := by
  have h' : typeLT (a.ToType ⊕ₗ b.ToType) ≤ typeLT S := by
    rwa [type_lt_sum_lex, type_toType, type_toType]
  rw [type_le_iff'] at h'
  obtain ⟨f⟩ := h'
  refine ⟨range fun x => (f (toLex (.inl x)) : V), range fun y => (f (toLex (.inr y)) : V),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact (f _).2
  · rintro _ ⟨x, rfl⟩; exact (f _).2
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact f.map_rel_iff.2 (Sum.Lex.inl_lt_inr x y)
  · refine (type_toType a).ge.trans ?_
    refine type_le_of_strictMono (fun x => (f (toLex (.inl x)) : V)) (fun x y hxy => ?_)
      (fun x => mem_range_self x)
    exact f.map_rel_iff.2 (Sum.Lex.inl_lt_inl_iff.2 hxy)
  · refine (type_toType b).ge.trans ?_
    refine type_le_of_strictMono (fun x => (f (toLex (.inr x)) : V)) (fun x y hxy => ?_)
      (fun x => mem_range_self x)
    exact f.map_rel_iff.2 (Sum.Lex.inr_lt_inr_iff.2 hxy)

/-- The type of a union of two consecutive sets is at least the sum of the types. -/
theorem type_add_le_union {X Y : Set V} (h : ∀ x ∈ X, ∀ y ∈ Y, x < y) :
    typeLT X + typeLT Y ≤ typeLT (X ∪ Y : Set V) := by
  rw [← type_lt_sum_lex]
  refine type_le_of_strictMono (fun z : X ⊕ₗ Y => Sum.elim (fun x : X => (x : V))
    (fun y : Y => (y : V)) (ofLex z)) ?_ ?_
  · intro z w hzw
    induction z using Lex.rec with | _ z
    induction w using Lex.rec with | _ w
    rcases z with x | x <;> rcases w with y | y
    · exact Subtype.coe_lt_coe.2 (Sum.Lex.inl_lt_inl_iff.1 hzw)
    · exact h x x.2 y y.2
    · exact absurd hzw Sum.Lex.not_inr_lt_inl
    · exact Subtype.coe_lt_coe.2 (Sum.Lex.inr_lt_inr_iff.1 hzw)
  · intro z
    induction z using Lex.rec with | _ z
    rcases z with x | x
    exacts [.inl x.2, .inr x.2]

/-- If a union of two sets has type at least `ω ^ δ`, then so does one of the two sets. -/
theorem opow_le_type_union (δ : Ordinal.{u}) : ∀ {A B : Set V},
    ω ^ δ ≤ typeLT (A ∪ B : Set V) → ω ^ δ ≤ typeLT A ∨ ω ^ δ ≤ typeLT B := by
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro A B h
    rw [opow_zero] at h ⊢
    obtain ⟨f, hf⟩ := le_type_iff.1 h
    have x : (1 : Ordinal.{u}).ToType := Classical.choice (nonempty_toType_iff.2 one_ne_zero)
    simp only [Order.one_le_iff_ne_zero, ne_eq, type_ne_zero_iff_nonempty]
    rcases hf x with h | h
    exacts [.inl ⟨⟨_, h⟩⟩, .inr ⟨⟨_, h⟩⟩]
  | add_one ε ih =>
    have blocks : ∀ (n : ℕ) {A B : Set V}, ω ^ ε * n ≤ typeLT (A ∪ B : Set V) →
        ∃ i j : ℕ, i + j = n ∧ ω ^ ε * i ≤ typeLT A ∧ ω ^ ε * j ≤ typeLT B := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨0, 0, rfl, by simp, by simp⟩
      | succ n ihn =>
        intro A B h
        rw [Nat.cast_succ, mul_add_one] at h
        obtain ⟨X, Y, hX, hY, hXY, h₁, h₂⟩ := exists_split_add h
        have hX' : (A ∩ X) ∪ (B ∩ X) = X := by
          rw [← union_inter_distrib_right]; exact inter_eq_right.2 hX
        have hY' : (A ∩ Y) ∪ (B ∩ Y) = Y := by
          rw [← union_inter_distrib_right]; exact inter_eq_right.2 hY
        obtain ⟨i, j, hij, hi, hj⟩ := ihn (A := A ∩ X) (B := B ∩ X) (by rwa [hX'])
        have join : ∀ (C : Set V) (c d : Ordinal.{u}), c ≤ typeLT (C ∩ X : Set V) →
            d ≤ typeLT (C ∩ Y : Set V) → c + d ≤ typeLT C := by
          intro C c d hc hd
          have hlt : ∀ x ∈ C ∩ X, ∀ y ∈ C ∩ Y, x < y := fun x hx y hy => hXY x hx.2 y hy.2
          exact (add_le_add hc hd).trans <| (type_add_le_union hlt).trans <|
            type_mono <| union_subset inter_subset_left inter_subset_left
        have mono : ∀ C : Set V, typeLT (C ∩ X : Set V) ≤ typeLT C :=
          fun C => type_mono inter_subset_left
        rcases ih (A := A ∩ Y) (B := B ∩ Y) (by rwa [hY']) with h | h
        · refine ⟨i + 1, j, by omega, ?_, hj.trans (mono _)⟩
          rw [Nat.cast_succ, mul_add_one]
          exact join A _ _ hi h
        · refine ⟨i, j + 1, by omega, hi.trans (mono _), ?_⟩
          rw [Nat.cast_succ, mul_add_one]
          exact join B _ _ hj h
    intro A B h
    by_contra! hAB
    obtain ⟨m, hm⟩ := lt_omega0_opow_succ.1 hAB.1
    obtain ⟨n, hn⟩ := lt_omega0_opow_succ.1 hAB.2
    obtain ⟨i, j, hij, hi, hj⟩ := blocks (m + n) (A := A) (B := B)
      ((opow_mul_lt_opow (natCast_lt_omega0 _) (Order.lt_add_one_iff.2 le_rfl)).le.trans h)
    have hpos : (0 : Ordinal.{u}) < ω ^ ε := opow_pos ε omega0_pos
    have hi' : i < m := by exact_mod_cast (mul_lt_mul_iff_right₀ hpos).1 (hi.trans_lt hm)
    have hj' : j < n := by exact_mod_cast (mul_lt_mul_iff_right₀ hpos).1 (hj.trans_lt hn)
    omega
  | limit δ hδ ih =>
    intro A B h
    by_contra! hAB
    obtain ⟨c, hc, hAc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hδ).1 hAB.1
    obtain ⟨d, hd, hBd⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hδ).1 hAB.2
    have hm : max c d < δ := max_lt hc hd
    rcases ih _ hm ((opow_le_opow_right omega0_pos hm.le).trans h) with h' | h'
    · exact absurd (h'.trans_lt hAc) (not_lt.2 (opow_le_opow_right omega0_pos (le_max_left _ _)))
    · exact absurd (h'.trans_lt hBd) (not_lt.2 (opow_le_opow_right omega0_pos (le_max_right _ _)))

/-- A set of type at least `ω ^ δ` with `δ > 0` contains two disjoint sets of type at
least `ω ^ δ`. -/
theorem exists_disjoint_opow_le {δ : Ordinal.{u}} (hδ : 0 < δ) {A : Set V}
    (h : ω ^ δ ≤ typeLT A) :
    ∃ X Y : Set V, X ⊆ A ∧ Y ⊆ A ∧ Disjoint X Y ∧ ω ^ δ ≤ typeLT X ∧ ω ^ δ ≤ typeLT Y := by
  have h2 : (2 : Ordinal.{u}) * ω ^ δ = ω ^ δ := by
    refine mul_omega0_dvd two_pos (by exact_mod_cast natCast_lt_omega0 2) ?_
    simpa using opow_dvd_opow ω (Order.one_le_iff_pos.2 hδ)
  have h' : typeLT ((ω ^ δ).ToType ×ₗ (2 : Ordinal.{u}).ToType) ≤ typeLT A := by
    rwa [type_lt_prod_lex, type_toType, type_toType, h2]
  rw [type_le_iff'] at h'
  obtain ⟨f⟩ := h'
  have hlt : (0 : Ordinal.{u}) < 2 ∧ (1 : Ordinal.{u}) < 2 := ⟨two_pos, one_lt_two⟩
  let p : (2 : Ordinal.{u}).ToType := ToType.mk ⟨0, hlt.1⟩
  let q : (2 : Ordinal.{u}).ToType := ToType.mk ⟨1, hlt.2⟩
  have hpq : p ≠ q := by simp [p, q]
  have full : ∀ t : (2 : Ordinal.{u}).ToType,
      ω ^ δ ≤ typeLT (range fun x : (ω ^ δ).ToType => (f (toLex (x, t)) : V)) := by
    intro t
    refine (type_toType (ω ^ δ)).ge.trans ?_
    refine type_le_of_strictMono (fun x => (f (toLex (x, t)) : V)) (fun x y hxy => ?_)
      (fun x => mem_range_self x)
    exact f.map_rel_iff.2 (Prod.Lex.toLex_lt_toLex.2 (.inl hxy))
  refine ⟨_, _, ?_, ?_, ?_, full p, full q⟩
  · rintro _ ⟨x, rfl⟩; exact (f _).2
  · rintro _ ⟨x, rfl⟩; exact (f _).2
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have := f.injective (Subtype.ext hy)
    exact hpq (Prod.ext_iff.1 (toLex.injective this)).2.symm

end RaylessOrdinals.SetTypes
