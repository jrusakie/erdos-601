import RaylessOrdinals.Basic

/-!
# Normal orders of rayless graphs

Every rayless graph has a normal order, and the comparability graph of a normal order is rayless.

The existence proof is by well-founded induction on pairs `(D, v)`, where `D` is the set of
vertices that have not been removed and `v` is a vertex whose component in `D` has to be ordered.
The vertex `v` becomes the least element, and the components of `D \ {v}` that contain a
neighbour of `v` are ordered by the inductive hypothesis. An infinite descending sequence of such
pairs is a one-way infinite path, so the induction is legitimate exactly for rayless graphs.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

variable {V : Type v} {G : SimpleGraph V} {r : V → V → Prop}

namespace Forest

/-! ### Normal orders on a set of vertices -/

/-- `r` is a relation on `S` which is a normal order of the graph induced on `S`. -/
structure NormalOn (G : SimpleGraph V) (S : Set V) (r : V → V → Prop) : Prop where
  supp : ∀ {a b}, r a b → a ∈ S ∧ b ∈ S
  irrefl : ∀ a, ¬ r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  finite_below : ∀ a, {b | r b a}.Finite
  chain_below : ∀ {a b c}, r b a → r c a → b = c ∨ r b c ∨ r c b
  adj : ∀ {a b}, a ∈ S → b ∈ S → G.Adj a b → r a b ∨ r b a
  no_chain : ¬ ∃ f : ℕ → V, ∀ n, r (f n) (f (n + 1))

/-- Normal orders on pairwise disjoint sets without edges between them can be united. -/
theorem NormalOn.iUnion {ι : Type*} {S : ι → Set V} {r : ι → V → V → Prop}
    (hr : ∀ i, NormalOn G (S i) (r i)) (hd : ∀ i j a, a ∈ S i → a ∈ S j → i = j)
    (he : ∀ i j a b, a ∈ S i → b ∈ S j → G.Adj a b → i = j) :
    NormalOn G (⋃ i, S i) (fun a b => ∃ i, r i a b) where
  supp := by
    rintro a b ⟨i, h⟩
    exact ⟨mem_iUnion.2 ⟨i, ((hr i).supp h).1⟩, mem_iUnion.2 ⟨i, ((hr i).supp h).2⟩⟩
  irrefl := by
    rintro a ⟨i, h⟩
    exact (hr i).irrefl a h
  trans := by
    rintro a b c ⟨i, h⟩ ⟨j, h'⟩
    obtain rfl := hd i j b ((hr i).supp h).2 ((hr j).supp h').1
    exact ⟨i, (hr i).trans h h'⟩
  finite_below := by
    intro a
    by_cases h : ∃ i, a ∈ S i
    · obtain ⟨i, hi⟩ := h
      refine ((hr i).finite_below a).subset ?_
      rintro b ⟨j, hj⟩
      obtain rfl := hd i j a hi ((hr j).supp hj).2
      exact hj
    · refine finite_empty.subset ?_
      rintro b ⟨i, hi⟩
      exact h ⟨i, ((hr i).supp hi).2⟩
  chain_below := by
    rintro a b c ⟨i, h⟩ ⟨j, h'⟩
    obtain rfl := hd i j a ((hr i).supp h).2 ((hr j).supp h').2
    rcases (hr i).chain_below h h' with h | h | h
    exacts [.inl h, .inr (.inl ⟨i, h⟩), .inr (.inr ⟨i, h⟩)]
  adj := by
    intro a b ha hb hab
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := mem_iUnion.1 hb
    obtain rfl := he i j a b hi hj hab
    rcases (hr i).adj hi hj hab with h | h
    exacts [.inl ⟨i, h⟩, .inr ⟨i, h⟩]
  no_chain := by
    rintro ⟨f, hf⟩
    obtain ⟨i, hi⟩ := hf 0
    refine (hr i).no_chain ⟨f, fun n => ?_⟩
    induction n with
    | zero => exact hi
    | succ n ih =>
      obtain ⟨j, hj⟩ := hf (n + 1)
      obtain rfl := hd i j _ ((hr i).supp ih).2 ((hr j).supp hj).1
      exact hj

/-- A new least element can be added to a normal order. -/
theorem NormalOn.insert {S : Set V} {v : V} (h : NormalOn G S r) (hv : v ∉ S) :
    NormalOn G (insert v S) (fun a b => a = v ∧ b ∈ S ∨ r a b) where
  supp := by
    rintro a b (⟨rfl, h'⟩ | h')
    · exact ⟨mem_insert _ _, mem_insert_of_mem _ h'⟩
    · exact ⟨mem_insert_of_mem _ (h.supp h').1, mem_insert_of_mem _ (h.supp h').2⟩
  irrefl := by
    rintro a (⟨rfl, h'⟩ | h')
    exacts [hv h', h.irrefl a h']
  trans := by
    rintro a b c (⟨rfl, h₁⟩ | h₁) (⟨rfl, h₂⟩ | h₂)
    · exact .inl ⟨rfl, h₂⟩
    · exact .inl ⟨rfl, (h.supp h₂).2⟩
    · exact absurd (h.supp h₁).2 hv
    · exact .inr (h.trans h₁ h₂)
  finite_below := by
    intro a
    refine ((h.finite_below a).insert v).subset ?_
    rintro b (⟨rfl, -⟩ | h')
    exacts [mem_insert _ _, mem_insert_of_mem _ h']
  chain_below := by
    rintro a b c (⟨rfl, h₁⟩ | h₁) (⟨rfl, h₂⟩ | h₂)
    · exact .inl rfl
    · exact .inr (.inl (.inl ⟨rfl, (h.supp h₂).1⟩))
    · exact .inr (.inr (.inl ⟨rfl, (h.supp h₁).1⟩))
    · rcases h.chain_below h₁ h₂ with h | h | h
      exacts [.inl h, .inr (.inl (.inr h)), .inr (.inr (.inr h))]
  adj := by
    rintro a b (rfl | ha) (rfl | hb) hab
    · exact absurd hab (G.loopless.irrefl _)
    · exact .inl (.inl ⟨rfl, hb⟩)
    · exact .inr (.inl ⟨rfl, ha⟩)
    · rcases h.adj ha hb hab with h | h
      exacts [.inl (.inr h), .inr (.inr h)]
  no_chain := by
    rintro ⟨f, hf⟩
    have hS : ∀ n, f (n + 1) ∈ S := by
      intro n
      rcases hf n with ⟨-, h'⟩ | h'
      exacts [h', (h.supp h').2]
    refine h.no_chain ⟨fun n => f (n + 1), fun n => ?_⟩
    rcases hf (n + 1) with ⟨h', -⟩ | h'
    · exact absurd (h' ▸ hS n) hv
    · exact h'

/-! ### Components -/

/-- The set of vertices that can be reached from `v` by a walk inside `D`. It contains `v`, even
if `v` is not in `D`. -/
def comp (G : SimpleGraph V) (D : Set V) (v : V) : Set V :=
  {y | Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b) v y}

theorem mem_comp_self (D : Set V) (v : V) : v ∈ comp G D v := Relation.ReflTransGen.refl

theorem comp_symm {D : Set V} {v w : V} (h : w ∈ comp G D v) : v ∈ comp G D w :=
  haveI : Std.Symm (fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

theorem comp_eq {D : Set V} {v w : V} (h : w ∈ comp G D v) : comp G D w = comp G D v :=
  Set.ext fun _ => ⟨fun h' => Relation.ReflTransGen.trans h h',
    fun h' => Relation.ReflTransGen.trans (comp_symm h) h'⟩

theorem comp_mem {D : Set V} {v w : V} (hv : v ∈ D) (h : w ∈ comp G D v) : w ∈ D := by
  induction h with
  | refl => exact hv
  | tail _ h _ => exact h.2.1

theorem comp_mono {D D' : Set V} (h : D ⊆ D') (v : V) : comp G D v ⊆ comp G D' v :=
  fun _ hy => Relation.ReflTransGen.mono (fun _ _ h' => ⟨h h'.1, h h'.2.1, h'.2.2⟩) _ _ hy

/-- If the components in `D` of all vertices of `W ⊆ D` have normal orders, then so does the
union of these components. -/
theorem exists_normalOn_biUnion {D W : Set V} (hW : W ⊆ D)
    (h : ∀ w ∈ W, ∃ r, NormalOn G (comp G D w) r) :
    ∃ r, NormalOn G (⋃ w ∈ W, comp G D w) r := by
  let ι := {S : Set V // ∃ w ∈ W, S = comp G D w}
  have hι : ∀ i : ι, ∃ r, NormalOn G i.1 r := by
    rintro ⟨S, w, hw, rfl⟩
    exact h w hw
  choose r hr using hι
  have key : ∀ (i j : ι) a, a ∈ i.1 → a ∈ j.1 → i = j := by
    rintro ⟨S, w, hw, rfl⟩ ⟨T, w', hw', rfl⟩ a ha hb
    exact Subtype.ext ((comp_eq ha).symm.trans (comp_eq hb))
  have := NormalOn.iUnion hr key (by
    rintro ⟨S, w, hw, rfl⟩ ⟨T, w', hw', rfl⟩ a b ha hb hab
    refine key _ _ b ?_ hb
    exact Relation.ReflTransGen.tail ha ⟨comp_mem (hW hw) ha, comp_mem (hW hw') hb, hab⟩)
  have hU : (⋃ i : ι, i.1) = ⋃ w ∈ W, comp G D w := by
    ext a
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨S, w, hw, rfl⟩, ha⟩
      exact ⟨w, hw, ha⟩
    · rintro ⟨w, hw, ha⟩
      exact ⟨⟨_, w, hw, rfl⟩, ha⟩
  rw [hU] at this
  exact ⟨_, this⟩

/-- The component of `v` consists of `v` and of the components of its neighbours after the
removal of `v`. -/
theorem comp_eq_insert {D : Set V} {v : V} (hv : v ∈ D) :
    comp G D v = insert v (⋃ w ∈ {w | w ∈ D \ {v} ∧ G.Adj v w}, comp G (D \ {v}) w) := by
  ext y
  simp only [mem_insert_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail y z _ hyz ih =>
      by_cases hz : z = v
      · exact .inl hz
      · right
        by_cases hy : y = v
        · subst hy
          exact ⟨z, ⟨⟨hyz.2.1, hz⟩, hyz.2.2⟩, mem_comp_self _ _⟩
        · obtain ⟨w, hw, hwy⟩ := ih.resolve_left hy
          exact ⟨w, hw, Relation.ReflTransGen.tail hwy
            ⟨⟨hyz.1, hy⟩, ⟨hyz.2.1, hz⟩, hyz.2.2⟩⟩
  · rintro (rfl | ⟨w, hw, hwy⟩)
    · exact mem_comp_self _ _
    · exact Relation.ReflTransGen.head ⟨hv, hw.1.1, hw.2⟩ (comp_mono sdiff_subset w hwy)

/-! ### Existence of normal orders -/

/-- The relation used for the induction: remove `v` from `D` and pass to a neighbour of `v`. -/
def Step (G : SimpleGraph V) (p q : Set V × V) : Prop :=
  p.1 = q.1 \ {q.2} ∧ p.2 ∈ p.1 ∧ G.Adj q.2 p.2

/-- In a rayless graph the relation `Step` is well founded. -/
theorem wellFounded_step (h : Rayless G) : WellFounded (Step G) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => h ⟨fun n => (f n).2, ?_, fun n => (hf n).2.2⟩⟩
  have hsub : ∀ n k, (f (n + 1 + k)).2 ∈ (f (n + 1)).1 := by
    intro n k
    have hanti : Antitone fun n => (f n).1 :=
      antitone_nat_of_succ_le fun n => (hf n).1.le.trans sdiff_subset
    exact hanti (Nat.le_add_right _ k) (by
      have := (hf (n + k)).2.1
      rwa [Nat.add_right_comm] at this)
  have hne : ∀ m n, m < n → (f m).2 ≠ (f n).2 := by
    intro m n hmn heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
    have h' := hsub m k
    rw [(hf m).1] at h'
    exact h'.2 heq.symm
  intro m n hmn
  rcases lt_trichotomy m n with h' | h' | h'
  exacts [absurd hmn (hne _ _ h'), h', absurd hmn.symm (hne _ _ h')]

/-- Every component of an induced subgraph of a rayless graph has a normal order. -/
theorem exists_normalOn_comp (h : Rayless G) (p : Set V × V) (hp : p.2 ∈ p.1) :
    ∃ r, NormalOn G (comp G p.1 p.2) r := by
  induction p using (wellFounded_step h).induction with
  | _ p ih =>
    obtain ⟨D, v⟩ := p
    obtain ⟨r, hr⟩ := exists_normalOn_biUnion (G := G) (D := D \ {v})
      (W := {w | w ∈ D \ {v} ∧ G.Adj v w}) (fun w hw => hw.1)
      (fun w hw => ih (D \ {v}, w) ⟨rfl, hw.1, hw.2⟩ hw.1)
    have hv : v ∉ ⋃ w ∈ {w | w ∈ D \ {v} ∧ G.Adj v w}, comp G (D \ {v}) w := by
      simp only [mem_iUnion, not_exists]
      intro w hw hvw
      exact (comp_mem hw.1 hvw).2 rfl
    have := hr.insert hv
    rw [← comp_eq_insert hp] at this
    exact ⟨_, this⟩

end Forest

open Forest in
/-- Every rayless graph has a normal order. -/
theorem exists_normalOrder (G : SimpleGraph V) (h : Rayless G) :
    ∃ r : V → V → Prop, NormalOrder G r := by
  obtain ⟨r, hr⟩ := exists_normalOn_biUnion (G := G) (D := univ) (W := univ) subset_rfl
    (fun w _ => exists_normalOn_comp h (univ, w) (mem_univ w))
  have hU : ∀ a, a ∈ ⋃ w ∈ (univ : Set V), comp G univ w := fun a =>
    mem_biUnion (mem_univ a) (mem_comp_self _ _)
  exact ⟨r, hr.irrefl, hr.trans, hr.finite_below, hr.chain_below,
    fun hab => hr.adj (hU _) (hU _) hab, hr.no_chain⟩

/-! ### Properties of normal orders -/

/-- A normal order of a graph is a normal order of its own comparability graph. -/
theorem NormalOrder.comp (h : NormalOrder G r) : NormalOrder (compGraph r) r :=
  ⟨h.irrefl, h.trans, h.finite_below, h.chain_below, fun hab => hab.2, h.no_chain⟩

/-- The number of predecessors is strictly monotone along a normal order. -/
theorem NormalOrder.ncard_lt (h : NormalOrder G r) {a b : V} (hab : r a b) :
    {c | r c a}.ncard < {c | r c b}.ncard :=
  ncard_lt_ncard ⟨fun _ hc => h.trans hc hab, fun hs => h.irrefl a (hs hab)⟩ (h.finite_below b)

/-- The comparability graph of a normal order is rayless. -/
theorem NormalOrder.rayless (h : NormalOrder G r) : Rayless (compGraph r) := by
  rintro ⟨x, hx, hadj⟩
  let d : V → ℕ := fun a => {c | r c a}.ncard
  have key : ∀ N, ∃ k, N ≤ k ∧ ∀ n, k < n → r (x k) (x n) := by
    intro N
    obtain ⟨k, hk, hmin⟩ := WellFounded.has_min (measure fun k => d (x k)).wf (Ici N)
      ⟨N, le_refl N⟩
    have hmin' : ∀ n, N ≤ n → d (x k) ≤ d (x n) := fun n hn => not_lt.1 (hmin n hn)
    have low : ∀ n, k < n → ¬ r (x n) (x k) := fun n hn hr =>
      absurd (h.ncard_lt hr) (not_lt.2 (hmin' n (le_trans hk hn.le)))
    refine ⟨k, hk, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact (hadj k).2.resolve_right (low _ (Nat.lt_succ_self k))
    | succ n hn ih =>
      rcases (hadj n).2 with hr | hr
      · exact h.trans ih hr
      · rcases h.chain_below ih hr with he | hr' | hr'
        · exact absurd (hx he) (by omega)
        · exact hr'
        · exact absurd hr' (low _ (by omega))
  choose k hk hr using key
  let s : ℕ → ℕ := fun n => Nat.rec (k 0) (fun _ m => k (m + 1)) n
  refine h.no_chain ⟨fun n => x (s n), fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, s n = k m := by cases n <;> exact ⟨_, rfl⟩
  have hlt : s n < s (n + 1) := hk (s n + 1)
  rw [hm] at hlt
  have := hr m _ hlt
  rwa [← hm] at this

/-- Antichains of a normal order are independent sets. -/
theorem NormalOrder.isIndepSet (h : NormalOrder G r) {A : Set V}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ r a b) : G.IsIndepSet A := by
  intro a ha b hb _ hab
  rcases h.adj hab with h' | h'
  exacts [hA a ha b hb h', hA b hb a ha h']

end RaylessOrdinals
