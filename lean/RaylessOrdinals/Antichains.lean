import RaylessOrdinals.Forest

/-!
# Parallel antichains

Given many disjoint sets of vertices of regular uncountable size `κ`, one normal order has `κ`
antichains almost all of which are large on each of the given sets. The proof labels the vertices by
recursion on their height. Instead of a `Δ`-system we use that a bounded family of finite sets has
only finitely many elements belonging to almost all of its members.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A subset cut out of `X` by a predicate has at most `#X` elements. -/
private theorem mk_sep_le {V : Type u} (X : Set V) (p : V → Prop) : #{v | v ∈ X ∧ p v} ≤ #X :=
  Cardinal.mk_le_mk_of_subset (Set.sep_subset X p)

/-- Injective choice: if every `A i` has at least as many elements as there are indices, then
distinct elements of the sets `A i` can be chosen. -/
theorem exists_injective_mem {ι V : Type u} (A : ι → Set V) (h : ∀ i, #ι ≤ #(A i)) :
    ∃ f : ι → V, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq ι
  have key : ∀ (i : ι) (g : {j // r j i} → V), ∃ x ∈ A i, x ∉ Set.range g := by
    intro i g
    by_contra! hc
    have h1 : #(A i) ≤ #{j // r j i} := (Cardinal.mk_le_mk_of_subset hc).trans mk_range_le
    have h2 : #{j // r j i} < #ι := by
      have := Cardinal.card_typein_lt (r := r) i hr
      simpa using this
    exact absurd ((h i).trans h1) (not_le.2 h2)
  choose c hcA hcr using key
  let f : ι → V := wo.wf.fix fun i g => c i fun j => g j.1 j.2
  have hf : ∀ i, f i = c i fun j => f j.1 := fun i => wo.wf.fix_eq _ i
  have hne : ∀ i j, r j i → f j ≠ f i := by
    intro i j hji he
    refine hcr i (fun j => f j.1) ?_
    rw [← hf i, ← he]
    exact ⟨⟨j, hji⟩, rfl⟩
  refine ⟨f, ?_, fun i => by rw [hf i]; exact hcA _ _⟩
  intro i j he
  rcases trichotomous_of r i j with hij | hij | hij
  · exact absurd he (hne j i hij)
  · exact hij
  · exact absurd he.symm (hne i j hij)

/-- If finite sets `F v`, `v ∈ X`, have at most `n` elements and `X` is infinite, then all but
finitely many labels are omitted by `#X` of these sets. -/
theorem finite_labels_of_bounded {V ι : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {X : Set V} (hX : #X = κ) (F : V → Finset ι) (n : ℕ) (hF : ∀ v ∈ X, (F v).card ≤ n) :
    {i | #{v | v ∈ X ∧ i ∉ F v} < κ}.Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hTE, hTn⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq (n + 1)
  have small : ∀ S : Finset ι, (S : Set ι) ⊆ {i | #{v | v ∈ X ∧ i ∉ F v} < κ} →
      #{v | v ∈ X ∧ ¬ S ⊆ F v} < κ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa using aleph0_pos.trans_le hκ
    | insert a S ha ih =>
      intro hS
      rw [Finset.coe_insert, Set.insert_subset_iff] at hS
      have hsub : {v | v ∈ X ∧ ¬ insert a S ⊆ F v} ⊆
          {v | v ∈ X ∧ a ∉ F v} ∪ {v | v ∈ X ∧ ¬ S ⊆ F v} := by
        rintro v ⟨hv, hn⟩
        rw [Finset.insert_subset_iff, not_and_or] at hn
        exact hn.imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ hS.1 (ih hS.2)))
  have hX' : X ⊆ {v | v ∈ X ∧ ¬ T ⊆ F v} := by
    intro v hv
    refine ⟨hv, fun hsub => ?_⟩
    have := Finset.card_le_card hsub
    have := hF v hv
    omega
  exact absurd ((Cardinal.mk_le_mk_of_subset hX').trans_lt (small T hTE)) (by rw [hX]; simp)

/-- One set of vertices: labels can be assigned to the points of `X` so that almost every label `i`
is given to `κ` points whose finite set omits `i`. -/
theorem exists_labels_one {V : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X : Set V}
    (hX : #X = κ) (F : V → Finset (Ix κ)) (n : ℕ) (hF : ∀ v ∈ X, (F v).card ≤ n) :
    ∃ φ : V → Ix κ, {i | #{v | v ∈ X ∧ φ v = i ∧ i ∉ F v} ≠ κ}.Finite := by
  classical
  have hfin := finite_labels_of_bounded hκ hX F n hF
  set E : Set (Ix κ) := {i | #{v | v ∈ X ∧ i ∉ F v} < κ} with hE
  have hIx : #(Ix κ) = κ := Cardinal.mk_ord_toType κ
  have : Nonempty (Ix κ) := Cardinal.mk_ne_zero_iff.1 (by
    rw [hIx]; exact (aleph0_pos.trans_le hκ).ne')
  obtain ⟨g, hg, hgA⟩ := exists_injective_mem
    (ι := {i // i ∉ E} × Ix κ) (fun p => {v | v ∈ X ∧ p.1.1 ∉ F v}) (by
      rintro ⟨⟨i, hi⟩, j⟩
      have h1 : #({i // i ∉ E} × Ix κ) ≤ κ := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hIx]
        exact (mul_le_mul_left ((Cardinal.mk_subtype_le _).trans hIx.le) κ).trans
          (Cardinal.mul_eq_self hκ).le
      exact h1.trans (not_lt.1 hi))
  let φ : V → Ix κ := fun v => if h : ∃ p, g p = v then h.choose.1.1 else Classical.arbitrary _
  have hφ : ∀ p, φ (g p) = p.1.1 := by
    intro p
    have h : ∃ q, g q = g p := ⟨p, rfl⟩
    have : h.choose = p := hg h.choose_spec
    simp only [φ, dite_eq_left h, this]
  refine ⟨φ, hfin.subset ?_⟩
  intro i hi
  by_contra hiE
  refine hi (le_antisymm ?_ ?_)
  · exact (mk_sep_le X _).trans hX.le
  · have hinj : Function.Injective
        (fun j : Ix κ => (⟨g (⟨i, hiE⟩, j), (hgA (⟨i, hiE⟩, j)).1, hφ _, (hgA (⟨i, hiE⟩, j)).2⟩ :
          {v | v ∈ X ∧ φ v = i ∧ i ∉ F v})) := by
      intro j k hjk
      have := hg (Subtype.ext_iff.1 hjk)
      exact (Prod.ext_iff.1 this).2
    exact hIx.symm.le.trans (Cardinal.mk_le_of_injective hinj)

/-- Many disjoint sets of vertices: one labelling works for all sets on which `F` is bounded. -/
theorem exists_labels {V Y : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {S : Y → Set V}
    (disj : Pairwise fun y z => Disjoint (S y) (S z)) (card : ∀ y, #(S y) = κ)
    (F : V → Finset (Ix κ)) :
    ∃ φ : V → Ix κ, ∀ y, (∃ n : ℕ, ∀ v ∈ S y, (F v).card ≤ n) →
      {i | #{v | v ∈ S y ∧ φ v = i ∧ i ∉ F v} ≠ κ}.Finite := by
  classical
  have : Nonempty (Ix κ) := Cardinal.mk_ne_zero_iff.1 (by
    rw [Cardinal.mk_ord_toType]; exact (aleph0_pos.trans_le hκ).ne')
  have key : ∀ y, ∃ φ : V → Ix κ, (∃ n : ℕ, ∀ v ∈ S y, (F v).card ≤ n) →
      {i | #{v | v ∈ S y ∧ φ v = i ∧ i ∉ F v} ≠ κ}.Finite := by
    intro y
    by_cases h : ∃ n : ℕ, ∀ v ∈ S y, (F v).card ≤ n
    · obtain ⟨n, hn⟩ := h
      obtain ⟨φ, hφ⟩ := exists_labels_one hκ (card y) F n hn
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun h' => absurd h' h⟩
  choose φ hφ using key
  let ψ : V → Ix κ := fun v => if h : ∃ y, v ∈ S y then φ h.choose v else Classical.arbitrary _
  have hψ : ∀ y, ∀ v ∈ S y, ψ v = φ y v := by
    intro y v hv
    have h : ∃ y, v ∈ S y := ⟨y, hv⟩
    have : h.choose = y := by
      by_contra hne
      exact Set.disjoint_left.1 (disj hne) h.choose_spec hv
    simp only [ψ, dite_eq_left h, this]
  refine ⟨ψ, fun y hy => (hφ y hy).subset fun i hi => ?_⟩
  have : {v | v ∈ S y ∧ ψ v = i ∧ i ∉ F v} = {v | v ∈ S y ∧ φ y v = i ∧ i ∉ F v} := by
    ext v
    refine and_congr_right fun hv => ?_
    rw [hψ y v hv]
  simpa only [Set.mem_ofPred_eq, this] using hi

/-- Recursion on the height: `below v` consists of points of smaller height, and the label of `v`
is computed by `C` from the sets of labels below the points of the same height. -/
noncomputable def labelByHeight {V ι : Type u} [DecidableEq ι] (d : V → ℕ) (below : V → Finset V)
    (hd : ∀ v, ∀ u ∈ below v, d u < d v) (C : (V → Finset ι) → V → ι) (v : V) : ι :=
  C (fun w => if _h : d w = d v then
    (below w).attach.image fun u => labelByHeight d below hd C u.1 else ∅) v
  termination_by d v
  decreasing_by exact (hd w u.1 u.2).trans_eq _h

/-- The recursion equation for `labelByHeight`. -/
theorem labelByHeight_eq {V ι : Type u} [DecidableEq ι] (d : V → ℕ) (below : V → Finset V)
    (hd : ∀ v, ∀ u ∈ below v, d u < d v) (C : (V → Finset ι) → V → ι) (v : V) :
    labelByHeight d below hd C v =
      C (fun w => if d w = d v then (below w).image (labelByHeight d below hd C) else ∅) v := by
  rw [labelByHeight]
  congr 1
  funext w
  split_ifs with h
  · ext i
    simp
  · rfl

/-- Parallel antichains. Given disjoint sets `R y` of regular uncountable size `κ` there are
antichains `N i`, `i < κ`, such that `N i` meets `R y` in `κ` points for all but finitely many `i`,
for each `y`. -/
theorem parallel_antichains {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {V Y : Type u} (R : Y → Set V) (disj : Pairwise fun y z => Disjoint (R y) (R z))
    (card : ∀ y, #(R y) = κ) {G : SimpleGraph V} {r : V → V → Prop} (h : NormalOrder G r) :
    ∃ N : Ix κ → Set V, (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, ¬ r a b) ∧
      ∀ y, {i | #(N i ∩ R y : Set V) ≠ κ}.Finite := by
  classical
  let below : V → Finset V := fun v => (h.finite_below v).toFinset
  have mem_below : ∀ {u v}, u ∈ below v ↔ r u v := by
    intro u v
    simp [below]
  let d : V → ℕ := fun v => (below v).card
  have hd : ∀ v, ∀ u ∈ below v, d u < d v := by
    intro v u hu
    have hu' := mem_below.1 hu
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro w hw
      exact mem_below.2 (h.trans (mem_below.1 hw) hu')
    · intro he
      exact h.irrefl u (mem_below.1 (he ▸ hu))
  -- the height is constant on a large part of each set
  have hn : ∀ y, ∃ n : ℕ, #{v | v ∈ R y ∧ d v = n} = κ := by
    intro y
    obtain ⟨n, T, hTR, hT, hTn⟩ := Cardinal.infinite_pigeonhole_set
      (f := fun v : R y => ULift.up.{u} (d v.1)) κ (card y).ge hκ.aleph0_le
      (by rw [hκ.cof_ord]; simpa using hunc)
    refine ⟨n.down, le_antisymm ?_ ?_⟩
    · exact (mk_sep_le (R y) _).trans (card y).le
    · refine hT.trans (Cardinal.mk_le_mk_of_subset fun v hv => ⟨hTR hv, ?_⟩)
      exact congrArg ULift.down (hTn hv)
  choose n hn using hn
  let S : Y → Set V := fun y => {v | v ∈ R y ∧ d v = n y}
  have disjS : Pairwise fun y z => Disjoint (S y) (S z) := fun y z hyz =>
    (disj hyz).mono (fun v hv => hv.1) (fun v hv => hv.1)
  choose C hC using exists_labels hκ.aleph0_le disjS hn
  let ψ : V → Ix κ := labelByHeight d below hd C
  have hψ : ∀ v, ψ v = C (fun w => if d w = d v then (below w).image ψ else ∅) v :=
    labelByHeight_eq d below hd C
  refine ⟨fun i => {v | ψ v = i ∧ i ∉ (below v).image ψ}, ?_, ?_⟩
  · rintro i a ⟨ha, -⟩ b ⟨-, hb⟩ hab
    exact hb (ha ▸ Finset.mem_image_of_mem ψ (mem_below.2 hab))
  · intro y
    refine (hC (fun w => if d w = n y then (below w).image ψ else ∅) y ⟨n y, ?_⟩).subset ?_
    · intro v hv
      rw [ite_eq_left hv.2]
      exact Finset.card_image_le.trans hv.2.le
    · intro i hi he
      refine hi (le_antisymm ?_ ?_)
      · exact (Cardinal.mk_le_mk_of_subset Set.inter_subset_right).trans (card y).le
      · refine he.ge.trans (Cardinal.mk_le_mk_of_subset ?_)
        rintro v ⟨hv, h1, h2⟩
        rw [ite_eq_left hv.2] at h2
        refine ⟨⟨?_, h2⟩, hv.1⟩
        rw [hψ v, hv.2]
        exact h1

end RaylessOrdinals
