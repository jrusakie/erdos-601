import RaylessOrdinals.Evasion
import RaylessOrdinals.SumsAux

/-!
# Pools

Let `X` be a set of type `ω ^ η`, `η > 0`, with at most `κ` points, and let `F x`, `x ∈ X`, be
subsets of `κ` such that for no small `C` almost all of them are contained in `C`. We find at most
`κ` pieces of `X` on which fullness can be tested, and pairwise disjoint pools, one for each piece,
such that the pool of a piece meets `F x` for many points `x` of this piece.

A property of subsets of `κ` is *forced* if it follows from at most `κ` requests, where a request
asks for one member of a family of sets which has small members disjoint from any given small set.
At most `κ` forced properties can be satisfied by pairwise disjoint sets (`Forced.exists_disjoint`).
A set `S` is *robust* at `ξ` if `{x ∈ S | ¬ F x ⊆ C}` has type at least `ω ^ ξ` for every small `C`.
By induction on `ξ`, robustness of `S` at `ξ` implies that it is forced that `F x` meets the pool
for a set of points `x ∈ S` of type at least `ω ^ ξ` (`Robust.forced`). At `ζ + 1` we may
assume that no proper initial segment of `S` is robust. Then for each `e ∈ S` either some interval
`[e, e')` of `S` is robust at `ζ`, or one request suffices for the points `x ≥ e`
(`Robust.forced_step`).
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

namespace Pools

open SetTypes

variable {κ : Cardinal.{u}}

/-! ### Requests -/

/-- `P` is forced if there are at most `κ` requests such that `P J` holds for every `J` which
includes a member of each of them. A request is a family of sets which for every small `C` has a
small member disjoint from `C`. -/
def Forced (P : Set (Ix κ) → Prop) : Prop :=
  ∃ R : Set (Set (Set (Ix κ))), #R ≤ κ ∧
    (∀ r ∈ R, ∀ C : Set (Ix κ), #C < κ → ∃ G ∈ r, #G < κ ∧ Disjoint G C) ∧
    ∀ J, (∀ r ∈ R, ∃ G ∈ r, G ⊆ J) → P J

/-- Consequences of forced properties are forced. -/
theorem Forced.mono {P P' : Set (Ix κ) → Prop} (h : Forced P) (hP : ∀ J, P J → P' J) :
    Forced P' := by
  obtain ⟨R, hR, hr, hJ⟩ := h
  exact ⟨R, hR, hr, fun J h => hP J (hJ J h)⟩

/-- A monotone property is forced if it holds for small sets disjoint from any small set. -/
theorem Forced.single (hκ : κ.IsRegular) {P : Set (Ix κ) → Prop}
    (mono : ∀ G J, G ⊆ J → P G → P J)
    (h : ∀ C : Set (Ix κ), #C < κ → ∃ G, P G ∧ #G < κ ∧ Disjoint G C) : Forced P := by
  refine ⟨{{G | P G}}, ?_, ?_, fun J hJ => ?_⟩
  · rw [mk_singleton]
    exact one_lt_aleph0.le.trans hκ.aleph0_le
  · rintro r rfl C hC
    exact h C hC
  · obtain ⟨G, hG, hGJ⟩ := hJ _ rfl
    exact mono G J hGJ hG

/-- The conjunction of at most `κ` forced properties is forced. -/
theorem Forced.all (hκ : κ.IsRegular) {ι : Type u} (hι : #ι ≤ κ) {P : ι → Set (Ix κ) → Prop}
    (h : ∀ i, Forced (P i)) : Forced fun J => ∀ i, P i J := by
  choose R hR hr hJ using h
  refine ⟨⋃ i, R i, ?_, ?_, fun J h i => hJ i J fun r hri => h r (mem_iUnion.2 ⟨i, hri⟩)⟩
  · refine mk_iUnion_le_sum_mk.trans ((sum_le_sum _ (fun _ => κ) hR).trans ?_)
    rw [sum_const']
    exact (mul_le_mul_left hι κ).trans (mul_eq_self hκ.aleph0_le).le
  · intro r hri
    obtain ⟨i, hi⟩ := mem_iUnion.1 hri
    exact hr i r hi

/-- At most `κ` forced properties hold for the members of a family of pairwise disjoint sets. -/
theorem Forced.exists_disjoint (hκ : κ.IsRegular) {ι : Type u} (hι : #ι ≤ κ)
    {P : ι → Set (Ix κ) → Prop} (h : ∀ i, Forced (P i)) :
    ∃ J : ι → Set (Ix κ), (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ i, P i (J i) := by
  choose R hR hr hJ using h
  let A : Type u := Σ i, R i
  have hA : #A ≤ κ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) hR).trans ?_
    rw [sum_const']
    exact (mul_le_mul_left hι κ).trans (mul_eq_self hκ.aleph0_le).le
  obtain ⟨w, wo, hw⟩ := Cardinal.exists_ord_eq A
  have hseg : ∀ p : A, #{q // w q p} < κ := fun p => by
    have := Cardinal.card_typein_lt (r := w) p hw
    exact (show #{q // w q p} < #A by simpa using this).trans_le hA
  have key : ∀ (p : A) (g : {q // w q p} → {G : Set (Ix κ) // #G < κ}),
      ∃ G : {G : Set (Ix κ) // #G < κ}, G.1 ∈ p.2.1 ∧ ∀ q, Disjoint G.1 (g q).1 := by
    intro p g
    obtain ⟨G, hG, hGκ, hd⟩ := hr p.1 p.2.1 p.2.2 (⋃ q, (g q).1)
      ((card_iUnion_lt_iff_forall_of_isRegular hκ (hseg p)).2 fun q => (g q).2)
    exact ⟨⟨G, hGκ⟩, hG, fun q => hd.mono_right (subset_iUnion (fun q => (g q).1) q)⟩
  choose c hc hcd using key
  let f : A → {G : Set (Ix κ) // #G < κ} := wo.wf.fix fun p g => c p fun q => g q.1 q.2
  have hf : ∀ p, f p = c p fun q => f q.1 := fun p => wo.wf.fix_eq _ p
  have hlt : ∀ q p, w q p → Disjoint (f p).1 (f q).1 := by
    intro q p hqp
    rw [hf p]
    exact hcd p (fun q => f q.1) ⟨q, hqp⟩
  have hdisj : ∀ p q, p ≠ q → Disjoint (f p).1 (f q).1 := by
    intro p q hpq
    rcases trichotomous_of w p q with h | h | h
    exacts [(hlt p q h).symm, absurd h hpq, hlt q p h]
  refine ⟨fun i => ⋃ r : R i, (f ⟨i, r⟩).1, fun i j hij => ?_, fun i => hJ i _ fun r hri => ?_⟩
  · simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun r s => hdisj _ _ fun he => hij (congrArg Sigma.fst he)
  · refine ⟨(f ⟨i, r, hri⟩).1, ?_, subset_iUnion (fun r : R i => (f ⟨i, r⟩).1) ⟨r, hri⟩⟩
    rw [hf ⟨i, r, hri⟩]
    exact hc ⟨i, r, hri⟩ _

/-! ### Order types -/

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

/-- If a set `T` has type at least `ω ^ ζ` in an interval `[e, e')`, `e' ∈ S`, for each `e ∈ S`,
then it has type at least `ω ^ (ζ + 1)`. -/
theorem opow_succ_le_of_step {ζ : Ordinal.{u}} {S T : Set X} (hS : S.Nonempty)
    (h : ∀ e ∈ S, ∃ e' ∈ S, ω ^ ζ ≤ typeLT (T ∩ Ico e e' : Set X)) :
    ω ^ (ζ + 1) ≤ typeLT T := by
  obtain ⟨e₀, he₀⟩ := hS
  choose! g hgS hg using h
  have hmem : ∀ n : ℕ, g^[n] e₀ ∈ S := by
    intro n
    induction n with
    | zero => exact he₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hgS _ ih
  have key : ∀ n : ℕ, ω ^ ζ * n ≤ typeLT (T ∩ Iio (g^[n] e₀) : Set X) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hg _ (hmem n)
      have hle : g^[n] e₀ ≤ g (g^[n] e₀) := by
        by_contra! hlt
        rw [Ico_eq_empty (not_lt.2 hlt.le), inter_empty] at hn
        simp at hn
      rw [Nat.cast_succ, mul_add_one, Function.iterate_succ_apply']
      refine (add_le_add ih hn).trans ((type_add_le_union
        fun x (hx : x ∈ T ∩ Iio _) y (hy : y ∈ T ∩ Ico _ _) =>
          lt_of_lt_of_le hx.2 hy.2.1).trans (type_mono ?_))
      rintro x (hx | hx)
      exacts [⟨hx.1, hx.2.trans_le hle⟩, ⟨hx.1, hx.2.2⟩]
  by_contra! hlt
  obtain ⟨n, hn⟩ := lt_omega0_opow_succ.1 hlt
  exact ((key n).trans (type_mono inter_subset_left)).not_gt hn

/-- A set of type at least `ω ^ (ζ + 1)` has a point with at least `ω ^ ζ` predecessors. -/
theorem exists_opow_le_Iio {ζ : Ordinal.{u}} {T : Set X} (h : ω ^ (ζ + 1) ≤ typeLT T) :
    ∃ y ∈ T, ω ^ ζ ≤ typeLT (T ∩ Iio y : Set X) := by
  have h1 : ω ^ ζ + 1 ≤ ω ^ (ζ + 1) := by
    have h2 : ω ^ ζ + 1 ≤ ω ^ ζ * ((1 + 1 : ℕ) : Ordinal.{u}) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add_one, mul_one]
      exact add_le_add le_rfl (Order.one_le_iff_pos.2 (opow_pos ζ omega0_pos))
    exact h2.trans (opow_mul_lt_opow (natCast_lt_omega0 _) (Order.lt_add_one_iff.2 le_rfl)).le
  obtain ⟨A, B, hA, hB, hAB, hA', hB'⟩ := exists_split_add (h1.trans h)
  obtain ⟨y, hy⟩ : Nonempty B := type_ne_zero_iff_nonempty.1 (Order.one_le_iff_ne_zero.1 hB')
  exact ⟨y, hB hy, hA'.trans (type_mono fun x hx => ⟨hA hx, hAB x hx y hy⟩)⟩

/-! ### Robust sets -/

/-- `S` is robust at `ξ` if for every small `C` the points `x ∈ S` such that `F x` is not contained
in `C` form a set of type at least `ω ^ ξ`. -/
def Robust (F : X → Set (Ix κ)) (S : Set X) (ξ : Ordinal.{u}) : Prop :=
  ∀ C : Set (Ix κ), #C < κ → ω ^ ξ ≤ typeLT ({x | ¬ F x ⊆ C} ∩ S : Set X)

/-- The points `x ∈ S` such that `F x` meets the pool `J` form a set of type at least `ω ^ ξ`. -/
def Hits (F : X → Set (Ix κ)) (S : Set X) (ξ : Ordinal.{u}) (J : Set (Ix κ)) : Prop :=
  ω ^ ξ ≤ typeLT ({x | (F x ∩ J).Nonempty} ∩ S : Set X)

variable {F : X → Set (Ix κ)} {S : Set X} {ξ ζ : Ordinal.{u}}

/-- Robustness passes to larger sets and smaller exponents. -/
theorem Robust.mono (h : Robust F S ξ) {S' : Set X} (hS : S ⊆ S') (hζ : ζ ≤ ξ) :
    Robust F S' ζ := fun C hC =>
  (opow_le_opow_right omega0_pos hζ).trans
    ((h C hC).trans (type_mono (inter_subset_inter_right _ hS)))

/-- `Hits` passes to larger pools. -/
theorem Hits.mono {G J : Set (Ix κ)} (h : Hits F S ξ G) (hG : G ⊆ J) : Hits F S ξ J :=
  h.trans (type_mono (inter_subset_inter_left _
    fun _ hx => hx.mono (inter_subset_inter_right _ hG)))

/-- If a union of two sets is robust, one of them is robust. -/
theorem Robust.of_union (hκ : κ.IsRegular) {A B : Set X} (h : Robust F (A ∪ B) ξ) :
    Robust F A ξ ∨ Robust F B ξ := by
  by_contra! hAB
  obtain ⟨hA, hB⟩ := hAB
  simp only [Robust, not_forall, not_le] at hA hB
  obtain ⟨C, hC, hCA⟩ := hA
  obtain ⟨D, hD, hDB⟩ := hB
  have hCD := h (C ∪ D) ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.aleph0_le hC hD))
  rcases opow_le_type_union ξ
    (hCD.trans (type_mono (inter_union_distrib_left _ A B).subset)) with h' | h'
  · refine hCA.not_ge (h'.trans (type_mono (inter_subset_inter_left _ fun x hx hxC => ?_)))
    exact hx (hxC.trans subset_union_left)
  · refine hDB.not_ge (h'.trans (type_mono (inter_subset_inter_left _ fun x hx hxC => ?_)))
    exact hx (hxC.trans subset_union_right)

/-- The successor step. Let `S` be robust at `ζ + 1`, but no proper initial segment of `S`. For
each `e ∈ S` it is forced that the pool is met often between `e` and some `e' ∈ S`. -/
theorem Robust.forced_step (hκ : κ.IsRegular) (hS : Robust F S (ζ + 1))
    (hmin : ∀ e ∈ S, ¬ Robust F (S ∩ Iio e) (ζ + 1))
    (ih : ∀ S', Robust F S' ζ → Forced (Hits F S' ζ)) {e : X} (he : e ∈ S) :
    Forced fun J => ∃ e' ∈ S, Hits F (S ∩ Ico e e') ζ J := by
  by_cases h : ∃ e' ∈ S, Robust F (S ∩ Ico e e') ζ
  · obtain ⟨e', he', h⟩ := h
    exact (ih _ h).mono fun J hJ => ⟨e', he', hJ⟩
  push Not at h
  have htail : Robust F (S ∩ Ici e) (ζ + 1) := by
    refine (Robust.of_union hκ (hS.mono (fun x hx => ?_) le_rfl)).resolve_left (hmin e he)
    exact (lt_or_ge x e).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  refine Forced.single hκ (fun G J hGJ ⟨e', he', hG⟩ => ⟨e', he', hG.mono hGJ⟩) fun C hC => ?_
  obtain ⟨e', ⟨-, he', -⟩, hlarge⟩ := exists_opow_le_Iio (htail C hC)
  have hnot := h e' he'
  simp only [Robust, not_forall, not_le] at hnot
  obtain ⟨D, hD, hsmall⟩ := hnot
  refine ⟨D \ C, ⟨e', he', ?_⟩, (mk_le_mk_of_subset sdiff_subset).trans_lt hD,
    disjoint_sdiff_left⟩
  refine (opow_le_type_union ζ (hlarge.trans (type_mono ?_))).resolve_right hsmall.not_ge
  rintro x ⟨⟨hxC, hxS, hex⟩, hxe'⟩
  by_cases hxD : F x ⊆ D
  · obtain ⟨k, hk, hkC⟩ := not_subset.1 hxC
    exact .inl ⟨⟨k, hk, hxD hk, hkC⟩, hxS, hex, hxe'⟩
  · exact .inr ⟨hxD, hxS, hex, hxe'⟩

/-- If `S` is robust at `ξ`, it is forced that the pool meets `F x` for a set of points `x ∈ S` of
type at least `ω ^ ξ`. -/
theorem Robust.forced (hκ : κ.IsRegular) (hX : #X ≤ κ) (hS : Robust F S ξ) :
    Forced (Hits F S ξ) := by
  induction ξ using Ordinal.limitRecOn generalizing S with
  | zero =>
    refine Forced.single hκ (fun G J hGJ hG => hG.mono hGJ) fun C hC => ?_
    have hne := hS C hC
    rw [opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty] at hne
    obtain ⟨x, hxC, hxS⟩ := hne
    obtain ⟨k, hk, hkC⟩ := not_subset.1 hxC
    refine ⟨{k}, ?_, ?_, disjoint_singleton_left.2 hkC⟩
    · rw [Hits, opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
      exact ⟨x, ⟨k, hk, rfl⟩, hxS⟩
    · rw [mk_singleton]
      exact one_lt_aleph0.trans_le hκ.aleph0_le
  | add_one ζ ih =>
    -- pass to the least robust initial segment
    obtain ⟨S', hS'S, hS', hmin⟩ : ∃ S' ⊆ S, Robust F S' (ζ + 1) ∧
        ∀ e ∈ S', ¬ Robust F (S' ∩ Iio e) (ζ + 1) := by
      by_cases h : ∃ e, Robust F (S ∩ Iio e) (ζ + 1)
      · obtain ⟨e₀, he₀, hmin⟩ :=
          (wellFounded_lt (α := X)).has_min {e | Robust F (S ∩ Iio e) (ζ + 1)} h
        refine ⟨S ∩ Iio e₀, inter_subset_left, he₀, fun e he hr => hmin e ?_ he.2⟩
        exact hr.mono (inter_subset_inter_left _ inter_subset_left) le_rfl
      · exact ⟨S, subset_rfl, hS, fun e _ hr => h ⟨e, hr⟩⟩
    have hne : S'.Nonempty := by
      obtain ⟨y, hy, -⟩ := exists_opow_le_Iio (hS' ∅ (by simpa using hκ.pos))
      exact ⟨y, hy.2⟩
    refine (Forced.all (ι := S') hκ ((mk_set_le S').trans hX) fun e : S' =>
      hS'.forced_step hκ hmin (fun _ h => ih h) e.2).mono fun J hJ => ?_
    refine opow_succ_le_of_step hne fun e he => ?_
    obtain ⟨e', he', h⟩ := hJ ⟨e, he⟩
    exact ⟨e', he', h.trans (type_mono fun x hx => ⟨⟨hx.1, hS'S hx.2.1⟩, hx.2.2⟩)⟩
  | limit ξ hξ ih =>
    have hcard : #ξ.ToType ≤ κ := by
      have h1 : ξ ≤ typeLT ({x | ¬ F x ⊆ ∅} ∩ S : Set X) :=
        (right_le_opow ξ one_lt_omega0).trans (hS ∅ (by simpa using hκ.pos))
      rw [mk_toType]
      exact (card_le_card h1).trans ((card_type _).le.trans ((mk_subtype_le _).trans hX))
    refine (Forced.all hκ hcard fun i : ξ.ToType =>
      ih i.toOrd.1 i.toOrd.2 (hS.mono subset_rfl (le_of_lt i.toOrd.2))).mono fun J hJ => ?_
    refine (opow_le_of_isSuccLimit omega0_ne_zero hξ).2 fun b hb => ?_
    have := hJ (ToType.mk ⟨b, hb⟩)
    simpa [Hits] using this

end Pools

open Pools

/-- Pools. Let `F x`, for `x` in a set of type `ω ^ η`, be sets which for no small `C` are almost
all contained in `C`. Then fullness can be tested on at most `κ` pieces, such that the sets `F x`
for the points `x` of a piece meet a pool of this piece, and the pools are pairwise disjoint. -/
theorem exists_pools {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {X : Type u} [LinearOrder X] [WellFoundedLT X] {η : Ordinal.{u}} (hη : 0 < η)
    (hX : typeLT X = ω ^ η) (hcard : #X ≤ κ) (F : X → Set (Ix κ))
    (hF : ∀ C : Set (Ix κ), #C < κ → ω ^ η ≤ typeLT {x | ¬ F x ⊆ C}) :
    ∃ (Q : Type u) (I : Q → Set X) (ξ : Q → Ordinal.{u}) (J : Q → Set (Ix κ)),
      #Q ≤ κ ∧ (∀ q, ξ q < η) ∧ (∀ p q, p ≠ q → Disjoint (J p) (J q)) ∧
      (∀ q, ω ^ ξ q ≤ typeLT {x | x ∈ I q ∧ (F x ∩ J q).Nonempty}) ∧
      ∀ G : Set X, (∀ q, ω ^ ξ q ≤ typeLT (G ∩ I q : Set X)) → ω ^ η ≤ typeLT G := by
  have hrob : Robust F univ η := fun C hC =>
    (hF C hC).trans (type_mono fun x hx => ⟨hx, mem_univ x⟩)
  rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨ζ, rfl⟩ | hlim
  · exact absurd hη (lt_irrefl _)
  · rw [Order.succ_eq_add_one] at hX hrob ⊢
    have hmin : ∀ e ∈ (univ : Set X), ¬ Robust F (univ ∩ Iio e) (ζ + 1) := by
      intro e _ hr
      have h1 := (hr ∅ (by simpa using hκ.pos)).trans
        (type_mono (inter_subset_right.trans inter_subset_right))
      exact (h1.trans_lt (typein_lt_type (· < ·) e)).ne hX.symm
    obtain ⟨J, hJ, hJF⟩ := Forced.exists_disjoint hκ hcard fun e : X =>
      hrob.forced_step hκ hmin (fun _ h => h.forced hκ hcard) (mem_univ e)
    choose e' _ he' using hJF
    refine ⟨X, fun e => Ico e (e' e), fun _ => ζ, J, hcard,
      fun _ => Order.lt_add_one_iff.2 le_rfl, hJ,
      fun e => (he' e).trans (type_mono fun x hx => ⟨hx.2.2, hx.1⟩), fun G hG => ?_⟩
    have hne : Nonempty X := by
      rw [← type_ne_zero_iff_nonempty (r := ((· < ·) : X → X → Prop)), hX]
      exact (opow_pos _ omega0_pos).ne'
    exact opow_succ_le_of_step (S := univ) univ_nonempty fun e _ => ⟨e' e, mem_univ _, hG e⟩
  · have hcη : #η.ToType ≤ κ := by
      rw [mk_toType]
      refine (card_le_card (right_le_opow η one_lt_omega0)).trans ?_
      rw [← hX, card_type]
      exact hcard
    obtain ⟨J, hJ, hJF⟩ := Forced.exists_disjoint hκ hcη fun i : η.ToType =>
      (hrob.mono subset_rfl (le_of_lt i.toOrd.2)).forced hκ hcard
    refine ⟨η.ToType, fun _ => univ, fun i => i.toOrd.1, J, hcη, fun i => i.toOrd.2, hJ,
      fun i => (hJF i).trans (type_mono fun x hx => ⟨hx.2, hx.1⟩), fun G hG => ?_⟩
    refine (opow_le_of_isSuccLimit omega0_ne_zero hlim).2 fun b hb => ?_
    refine le_trans ?_ ((hG (ToType.mk ⟨b, hb⟩)).trans (type_mono inter_subset_left))
    simp

end RaylessOrdinals
