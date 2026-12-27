import Interna.Escala
import Interna.ParaleloAux

/-!
# Parallel antichains

For a successor cardinal `K` there are `K` antichains such that each part of type at least `K` is met by almost all of them in a set of
type at least `K`.

A subset of `V` contains a copy of `K` if and only if it is not covered by an image of `T`. The labels are defined by recursion on
the depth of the elements, that is, on the number of predecessors in the normal order, and for elements of the same depth on the
order of `V`. The label of `x` differs from the labels of the predecessors of `x`, and in the set of the `x` of a fixed depth that
belong to one block of type `K` each possible label is used as often as possible.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Paralelo
section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- `K` is not covered by an image of `T`. -/
theorem not_cov_full (hK : Reg N T K) : ¬ Cov N T (fun _ : K => True) := by
  rintro ⟨e, he⟩
  obtain ⟨b, hb⟩ := hK.bdd e e.df
  obtain ⟨t, ht⟩ := he b trivial
  exact absurd (hb t) (by rw [ht]; exact lt_irrefl b)

/-- The sets that contain a copy of `K` are the sets that are not covered by an image of `T`. -/
theorem into_iff [Nonempty V] (hK : Reg N T K) (U : Fn N V Prop) : Into (full N K) U ↔ ¬ Cov N T U := by
  have hneK := hK.ne
  constructor
  · rintro ⟨f, hf, hf'⟩ hU
    have hi : ∀ a b : K, f a = f b → a = b := fun a b h => by
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact absurd (hf' a b trivial trivial h1) (by rw [h]; exact lt_irrefl _)
      · exact h1
      · exact absurd (hf' b a trivial trivial h1) (by rw [h]; exact lt_irrefl _)
    refine not_cov_full hK (Cov.of_inj (by fun_prop) f.df (fun a b _ _ => hi a b) (hU.mono ?_))
    rintro _ ⟨a, _, rfl⟩; exact hf a trivial
  · intro hU
    -- enumerate `U` in increasing order along `K`
    have hne : ∃ x, U x := by
      by_contra h
      exact hU (Cov.empty fun x hx => h ⟨x, hx⟩)
    have hUd : Fact (Df N U.toFun) := ⟨U.df⟩
    have hneU : Nonempty {x : V // U x} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    obtain ⟨f, hf⟩ := exists_least_labels (V := K) (K := {x : V // U x}) (IWO.wo (M := N) (α := K))
      (r := ⟨fun _ => False, by fun_prop⟩) (q := ⟨fun z => z.1 < z.2, by fun_prop⟩) (fun _ _ h => h.elim) (fun _ _ h => h)
      ⟨fun x => x, by fun_prop⟩ (by
        intro k G
        by_contra hn
        push Not at hn
        obtain ⟨e, he⟩ := hK.cov k
        have h1 : Cov N T (fun j : K => j < k) := ⟨e, fun j hj => he j (le_of_lt hj)⟩
        refine hU ((h1.image (f := fun j => (G j).1) (by fun_prop)).mono fun x hx => ?_)
        obtain ⟨j, hj, hj'⟩ := hn ⟨x, hx⟩ (fun _ h => h.elim)
        exact ⟨j, hj, congrArg Subtype.val hj'⟩)
    refine ⟨⟨fun k => (f k).1, by fun_prop⟩, fun k _ => (f k).2, fun j k _ _ hjk => ?_⟩
    have h1 : f j ≤ f k := (hf j).2 (f k) (fun _ h => h.elim) fun i hi => (hf k).1.2 i (lt_trans hi hjk)
    exact lt_of_le_of_ne h1 fun e => (hf k).1.2 j hjk (Subtype.ext e.symm)

/-- There is a map of `K` onto `K` whose fibres are not covered by images of `T`. -/
theorem exists_fibres (hK : Reg N T K) : ∃ h : Fn N K K, ∀ i, ¬ Cov N T (fun t => h t = i) := by
  have hneK := hK.ne
  have hneT := hK.sq.ne
  have h1 : Emb N T K := by
    rcases cmp (IWO.wo (M := N) (α := K)) hneT.some with h | ⟨_, g, hg, hg', _⟩
    · obtain ⟨g, hg, hg'⟩ := h.surj
      exact (not_cov_full hK ⟨⟨g, hg⟩, fun a _ => hg' a⟩).elim
    · exact ⟨g, hg, hg'⟩
  obtain ⟨g, hg, hg'⟩ := (hessenberg (hK.inf.trans h1)).surj
  refine ⟨⟨fun t => (g t).1, by fun_prop⟩, fun i hi => not_cov_full hK ?_⟩
  refine (hi.image (f := fun t => (g t).2) (by fun_prop)).mono fun j _ => ?_
  obtain ⟨t, ht⟩ := hg' (i, j)
  exact ⟨t, by change (g t).1 = i; rw [ht], by rw [ht]⟩

/-- The part of a block of `X` that begins at `a`: the elements `x ≥ a` of `X` such that the interval `[a, x)` of `X` is covered by an
image of `T`. -/
def Bl (T : Type) [Cod N T] [Small N T] (X : Fn N V Prop) (a x : V) : Prop :=
  X x ∧ a ≤ x ∧ Cov N T (fun z => X z ∧ a ≤ z ∧ z < x)

/-- A convex set that is not covered contains an uncovered end of a block. -/
theorem exists_block [Nonempty V] (X Z : Fn N V Prop) (hZ : Cvx X Z) (hZ' : ¬ Cov N T Z) :
    ∃ a, (∀ x, Bl T X a x → Z x) ∧ ¬ Cov N T (Bl T X a) := by
  have h1 : ∃ a, Z a := by
    by_contra h
    exact hZ' (Cov.empty fun a ha => h ⟨a, ha⟩)
  obtain ⟨a, ha, ha'⟩ := IWO.min (M := N) Z.df h1
  refine ⟨a, fun x hx => ?_, fun hc => ?_⟩
  · by_contra hn
    refine hZ' (hx.2.2.mono fun z hz => ⟨hZ.1 z hz, ha' z hz, ?_⟩)
    by_contra h
    exact hn (hZ.2 a x z ha hz hx.1 hx.2.1 (not_lt.1 h))
  · have h2 : ∃ x, X x ∧ a ≤ x ∧ ¬ Cov N T (fun z => X z ∧ a ≤ z ∧ z < x) := by
      by_contra h
      push Not at h
      exact hZ' (hc.mono fun z hz => ⟨hZ.1 z hz, ha' z hz, h z (hZ.1 z hz) (ha' z hz)⟩)
    obtain ⟨x, hx, hx'⟩ := IWO.min (M := N) (by fun_prop) h2
    refine hx.2.2 (hc.mono fun z hz => ⟨hz.1, hz.2.1, ?_⟩)
    by_contra h
    exact absurd (hx' z ⟨hz.1, hz.2.1, h⟩) (not_le.2 hz.2.2)

end
end Paralelo

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

open Paralelo in
theorem parallel (hK : Reg N T K) {r : Fn N (V × V) Prop} (hr : NO r) (X : Fn N V Prop) :
    ∃ A : Fn N (K × V) Prop, (∀ i, Anti r (sect A i)) ∧ (∀ i x, A (i, x) → X x) ∧
      ∀ Z, Cvx X Z → Into (full N K) Z → Fnt N (fun i => ¬ Into (full N K) (cap (sect A i) Z)) := by
  have hneK := hK.ne
  have hT := hK.sq
  have ho := hK.inf
  by_cases hV : Nonempty V
  swap
  · refine ⟨⟨fun _ => False, by fun_prop⟩, fun i a => (hV ⟨a⟩).elim, fun i x => (hV ⟨x⟩).elim, ?_⟩
    rintro Z _ ⟨f, _⟩
    exact (hV ⟨f hneK.some⟩).elim
  obtain ⟨d, hd, hd'⟩ := exists_depth hr
  obtain ⟨h, hh⟩ := exists_fibres hK
  -- the elements of the same depth and the same block that precede `x`
  let q : Fn N (V × V) Prop := ⟨fun z => X z.1 ∧ z.1 < z.2 ∧ d z.1 = d z.2 ∧ Cov N T (fun w => X w ∧ z.1 ≤ w ∧ w < z.2), by
    fun_prop⟩
  have hlt : WO N (fun y x : V => d y < d x ∨ d y = d x ∧ y < x) :=
    ((IWO.wo (M := N) (α := Om N)).lex (IWO.wo (M := N) (α := V))).pull (f := fun x : V => (d x, x)) (by fun_prop)
      fun _ _ h => congrArg Prod.snd h
  -- the elements of a block before `x` are covered
  have hcov : ∀ x, Cov N T (fun y => X y ∧ y < x ∧ Cov N T (fun w => X w ∧ y ≤ w ∧ w < x)) := fun x => by
    by_cases hx : ∃ y, X y ∧ y < x ∧ Cov N T (fun w => X w ∧ y ≤ w ∧ w < x)
    · obtain ⟨y, hy, hy'⟩ := IWO.min (M := N) (by fun_prop) hx
      exact hy.2.2.mono fun z hz => ⟨hz.1, hy' z hz, hz.2.1⟩
    · exact Cov.empty fun y hy => hx ⟨y, hy⟩
  obtain ⟨f, hf⟩ := exists_least_labels hlt (r := r) (q := q) (fun x y hxy => Or.inl (hd' x y hxy))
    (fun x y hxy => Or.inr ⟨hxy.2.2.1, hxy.2.1⟩) h (by
      intro x G
      have h1 : ∃ i, ∀ y, r (y, x) → i ≠ h (G y) := by
        by_contra hn
        push Not at hn
        refine not_cov_full hK ((Cov.of_ctb ho ((hr.fin x).ctb.image (f := fun y => h (G y)) (by fun_prop))).mono fun i _ => ?_)
        exact hn i
      obtain ⟨i, hi⟩ := h1
      have h2 : ∃ t, h t = i ∧ ∀ y, q (y, x) → t ≠ G y := by
        by_contra hn
        push Not at hn
        refine hh i (((hcov x).image (f := fun y => G y) (by fun_prop)).mono fun t ht => ?_)
        obtain ⟨y, hy, hy'⟩ := hn t ht
        exact ⟨y, ⟨hy.1, hy.2.1, hy.2.2.2⟩, hy'⟩
      obtain ⟨t, ht, ht'⟩ := h2
      exact ⟨t, fun y hy => by rw [ht]; exact hi y hy, ht'⟩)
  refine ⟨⟨fun z => X z.2 ∧ h (f z.2) = z.1 ∧ ∀ y, r (y, z.2) → ¬ h (f y) = z.1, by fun_prop⟩, ?_, fun i x hx => hx.1, ?_⟩
  · intro i a b ha hb hab
    exact hb.2.2 a hab ha.2.1
  intro Z hZ hZ'
  rw [into_iff hK] at hZ'
  obtain ⟨a, haZ, ha⟩ := exists_block X Z hZ hZ'
  have hBl : Df N (Bl T X a) := by unfold Bl; fun_prop
  -- one depth is sufficient
  have h1 : ∃ n, ¬ Cov N T (fun x => Bl T X a x ∧ d x = n) := by
    by_contra hn
    push Not at hn
    refine ha ((Cov.iUnion hT ho (s := fun n x => Bl T X a x ∧ d x = n) ?_ hn).mono fun x hx => ⟨d x, hx, rfl⟩)
    fun_prop
  obtain ⟨n, hn⟩ := h1
  let U : Fn N V Prop := ⟨fun x => Bl T X a x ∧ d x = n, by fun_prop⟩
  let F : Fn N (V × K) Prop := ⟨fun z => ∃ y, r (y, z.1) ∧ z.2 = h (f y), by fun_prop⟩
  have h2 := fin_labels hT ho n U F (fun x hx => by
    have h3 := (hd x).image (f := fun y => h (f y)) (by fun_prop)
    rw [hx.2] at h3; exact h3) hn
  refine h2.mono fun i hi => ?_
  rw [into_iff hK, not_not] at hi
  -- the values of `f` that are used before `a`, or in the block with the label `i`
  have h3 : Cov N T (fun x => U x ∧ h (f x) = i) := hi.mono fun x hx =>
    ⟨⟨hx.1.1.1, hx.2, fun y hy e => (hf x).1.1 y hy (hx.2.trans e.symm)⟩, haZ x hx.1.1⟩
  have h4 := (Cov.union hT ho (by fun_prop) (by fun_prop) h3 (hcov a)).image f.df
  have h5 : ∃ t, h t = i ∧ ¬ ∃ y, ((U y ∧ h (f y) = i) ∨ X y ∧ y < a ∧ Cov N T (fun w => X w ∧ y ≤ w ∧ w < a)) ∧
      t = f y := by
    by_contra hn
    push Not at hn
    exact hh i (h4.mono fun t ht => hn t ht)
  obtain ⟨t, ht, ht'⟩ := h5
  obtain ⟨e, he⟩ := hK.cov t
  refine Cov.of_inj (by fun_prop) f.df ?_ ⟨e, ?_⟩
  · -- different elements have different values
    have key : ∀ x y, U x → U y → f x = f y → ¬ y < x := fun x y hx hy hxy hlt =>
      (hf x).1.2 y ⟨hy.1.1, hlt, hy.2.trans hx.2.symm, hx.1.2.2.mono fun z hz => ⟨hz.1, hy.1.2.1.trans hz.2.1, hz.2.2⟩⟩ hxy
    intro x y hx hy hxy
    exact le_antisymm (not_lt.1 (key x y hx.1 hy.1 hxy)) (not_lt.1 (key y x hy.1 hx.1 hxy.symm))
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine he _ ((hf x).2 t (fun y hy e => hx' ⟨y, hy, ht.symm.trans e⟩) fun y hy e => ht' ⟨y, ?_, e⟩)
    by_cases hya : y < a
    · exact Or.inr ⟨hy.1, hya, hy.2.2.2.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le hx.1.2.1⟩⟩
    · refine Or.inl ⟨⟨⟨hy.1, not_lt.1 hya, hx.1.2.2.mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hy.2.1⟩⟩,
        hy.2.2.1.trans hx.2⟩, by rw [← e, ht]⟩

end

end Interna
