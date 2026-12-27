import RaylessOrdinals.CohenAux

/-!
# Generic antichains in a normal order

A condition is a pair of disjoint finite sets of vertices, the vertices with value "no" and the
vertices with value "yes". The antichain read off a total function consists of the "yes" vertices
all of whose predecessors have value "no". No forcing language is used: the hereditary certificate
`Secure` replaces the forcing relation "`c` forces that the antichain has type at least `ω ^ γ`
on `J`".
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.Cohen

universe u

/-- Finite partial functions from `V` to two values, given by the two disjoint fibres. -/
structure Part (V : Type u) where
  /-- the vertices with value "no" -/
  no : Finset V
  /-- the vertices with value "yes" -/
  yes : Finset V
  disj : ∀ v, v ∈ no → v ∈ yes → False

variable {V : Type u}

/-- `Ext c d` says that `d` is a stronger condition than `c`. -/
def Ext (c d : Part V) : Prop := c.no ⊆ d.no ∧ c.yes ⊆ d.yes

theorem Ext.refl (c : Part V) : Ext c c := ⟨subset_rfl, subset_rfl⟩

theorem Ext.trans {c d e : Part V} (h : Ext c d) (k : Ext d e) : Ext c e :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

/-- Two conditions without conflicting values. -/
def Compatible (c d : Part V) : Prop :=
  (∀ v ∈ c.no, v ∉ d.yes) ∧ ∀ v ∈ c.yes, v ∉ d.no

/-- Compatible conditions have a common extension. -/
theorem Compatible.exists_ext {c d : Part V} (h : Compatible c d) :
    ∃ e : Part V, Ext c e ∧ Ext d e := by
  classical
  refine ⟨⟨c.no ∪ d.no, c.yes ∪ d.yes, ?_⟩, ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
  intro v hn hy
  rcases Finset.mem_union.mp hn with a | a <;> rcases Finset.mem_union.mp hy with b | b
  exacts [c.disj v a b, h.1 v a b, h.2 v b a, d.disj v a b]

/-- `v` is open for `c`: no predecessor of `v` has value "yes", and `v` has not the value "no". -/
def IsOpen (r : V → V → Prop) (c : Part V) (v : V) : Prop :=
  (∀ u ∈ c.yes, ¬ r u v) ∧ v ∉ c.no

/-- A condition can be extended by finitely many values "no". -/
theorem exists_addNo (c : Part V) (F : Finset V) (h : ∀ v ∈ F, v ∉ c.yes) :
    ∃ d : Part V, d.yes = c.yes ∧ ∀ v, v ∈ d.no ↔ v ∈ c.no ∨ v ∈ F := by
  classical
  exact ⟨⟨c.no ∪ F, c.yes, fun v hv hy =>
    (Finset.mem_union.mp hv).elim (fun k => c.disj v k hy) fun k => h v k hy⟩, rfl,
    fun v => Finset.mem_union⟩

variable [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Prop}

/-- Every extension of `c` leaves a full set of elements of `J` open. -/
def Good (r : V → V → Prop) (γ : Ordinal.{u}) (J : Set V) (c : Part V) : Prop :=
  ∀ d, Ext c d → ω ^ γ ≤ typeLT {v ∈ J | IsOpen r d v}

/-- One step toward a good pair: if `(J, c)` is not good, then a full subset of `J` lies above one
new element `w`, and `w` and its predecessors may be given the value "no". -/
theorem climb (hr : NormalOrder G r) {γ : Ordinal.{u}} (pos : 0 < γ) {J : Set V} {c : Part V}
    (full : ω ^ γ ≤ typeLT J) (op : ∀ v ∈ J, IsOpen r c v) (bad : ¬ Good r γ J c) :
    ∃ (w : V) (d : Part V) (K : Set V), Ext c d ∧ K ⊆ J ∧ ω ^ γ ≤ typeLT K ∧
      (∀ v ∈ K, IsOpen r d v) ∧ (∀ v ∈ K, r w v) ∧ w ∉ c.no ∧
      ∀ x, x = w ∨ r x w → x ∈ d.no := by
  classical
  unfold Good at bad
  push Not at bad
  obtain ⟨q, ext, small⟩ := bad
  have cover : J ⊆ ({v ∈ J | IsOpen r q v} ∪ (q.no : Set V)) ∪ ⋃ w ∈ q.yes, {v ∈ J | r w v} := by
    intro v hv
    by_cases hn : v ∈ q.no
    · exact Or.inl (Or.inr hn)
    by_cases hy : ∃ w ∈ q.yes, r w v
    · obtain ⟨w, hw, h⟩ := hy
      exact Or.inr (mem_iUnion₂.mpr ⟨w, hw, hv, h⟩)
    push Not at hy
    exact Or.inl (Or.inl ⟨hv, hy, hn⟩)
  obtain ⟨w, hw, big⟩ : ∃ w ∈ q.yes, ω ^ γ ≤ typeLT {v ∈ J | r w v} := by
    rcases full_or γ _ _ (full.trans (Ordinal.type_mono cover)) with h | h
    · rcases full_or γ _ _ h with h | h
      · exact (small.not_ge h).elim
      · exact ((type_finite_lt pos q.no.finite_toSet).not_ge h).elim
    · exact full_biUnion γ q.yes _ h
  obtain ⟨v₀, hv₀, up₀⟩ := nonempty_of_type big
  have avoid : ∀ x, x = w ∨ r x w → x ∉ c.yes := by
    rintro x (rfl | h) hy
    exacts [(op _ hv₀).1 _ hy up₀, (op _ hv₀).1 _ hy (hr.trans h up₀)]
  have memF (x) : x ∈ insert w (hr.finite_below w).toFinset ↔ x = w ∨ r x w := by simp
  obtain ⟨d, dy, dn⟩ := exists_addNo c (insert w (hr.finite_below w).toFinset)
    fun x hx => avoid x ((memF x).mp hx)
  refine ⟨w, d, {v ∈ J | r w v}, ⟨fun x h => (dn x).mpr (Or.inl h), dy.ge⟩, fun _ h => h.1, big,
    ?_, fun _ h => h.2, fun h => q.disj w (ext.1 h) hw,
    fun x hx => (dn x).mpr (Or.inr ((memF x).mpr hx))⟩
  intro v hv
  refine ⟨fun u hu => (op v hv.1).1 u (dy ▸ hu), fun h => ?_⟩
  rcases (dn v).mp h with h | h
  · exact (op v hv.1).2 h
  · rcases (memF v).mp h with rfl | h
    exacts [hr.irrefl _ hv.2, hr.irrefl _ (hr.trans h hv.2)]

omit [LinearOrder V] [WellFoundedLT V] in
/-- The reverse of a normal order is well founded. -/
theorem wellFounded_flip (hr : NormalOrder G r) : WellFounded fun a b : V => r b a := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun ⟨f, h⟩ => hr.no_chain ⟨f, h⟩⟩

/-- Every pair consisting of a full set `J` and a condition for which all elements of `J` are open
can be improved to a good pair. -/
theorem exists_good (hr : NormalOrder G r) {γ : Ordinal.{u}} (pos : 0 < γ) {J : Set V}
    {c : Part V} (full : ω ^ γ ≤ typeLT J) (op : ∀ v ∈ J, IsOpen r c v) :
    ∃ (d : Part V) (K : Set V), Ext c d ∧ K ⊆ J ∧ ω ^ γ ≤ typeLT K ∧ Good r γ K d := by
  have main (w : V) : ∀ (J : Set V) (c : Part V), ω ^ γ ≤ typeLT J → (∀ v ∈ J, IsOpen r c v) →
      (∀ v ∈ J, r w v) → (∀ x, x = w ∨ r x w → x ∈ c.no) →
      ∃ (d : Part V) (K : Set V), Ext c d ∧ K ⊆ J ∧ ω ^ γ ≤ typeLT K ∧ Good r γ K d := by
    induction w using (wellFounded_flip hr).induction with
    | h w ih =>
      intro J c full op above done
      by_cases good : Good r γ J c
      · exact ⟨c, J, Ext.refl c, subset_rfl, full, good⟩
      obtain ⟨z, d, K, ext, sub, big, fr, ab, fresh, dn⟩ := climb hr pos full op good
      obtain ⟨v, hv⟩ := nonempty_of_type big
      have up : r w z := by
        rcases hr.chain_below (above v (sub hv)) (ab v hv) with rfl | h | h
        · exact (fresh (done w (Or.inl rfl))).elim
        · exact h
        · exact (fresh (done z (Or.inr h))).elim
      obtain ⟨d', K', e, s, f, g⟩ := ih z up K d big fr ab dn
      exact ⟨d', K', ext.trans e, s.trans sub, f, g⟩
  by_cases good : Good r γ J c
  · exact ⟨c, J, Ext.refl c, subset_rfl, full, good⟩
  obtain ⟨z, d, K, ext, sub, big, fr, ab, _, dn⟩ := climb hr pos full op good
  obtain ⟨d', K', e, s, f, g⟩ := main z K d big fr ab dn
  exact ⟨d', K', ext.trans e, s.trans sub, f, g⟩

/-- `Secure r γ J c` is a hereditary certificate for "`c` forces that the generic antichain has
a trace of type at least `ω ^ γ` on `J`". -/
def Secure (r : V → V → Prop) (γ : Ordinal.{u}) (J : Set V) (c : Part V) : Prop :=
  (γ = 0 ∧ ∃ v ∈ J, v ∈ c.yes ∧ ∀ u, r u v → u ∈ c.no) ∨
  (0 < γ ∧ J.Nonempty ∧ ∀ ζ, ∀ _h : ζ < γ, ∀ x ∈ J, ∀ d, Ext c d →
    ∃ (K : Set V) (y : V) (e : Part V), K ⊆ J ∧ y ∈ J ∧ Ext d e ∧
      (∀ k ∈ K, x < k ∧ k < y) ∧ Secure r ζ K e)
termination_by γ
decreasing_by exact _h

/-- A good pair is secure, given the existence of secure pairs for smaller exponents. -/
theorem secure_of_good {γ : Ordinal.{u}} (pos : 0 < γ) {J : Set V} {c : Part V}
    (full : typeLT J = ω ^ γ) (good : Good r γ J c)
    (ih : ∀ ζ < γ, ∀ (K : Set V) (d : Part V), typeLT K = ω ^ ζ → (∀ v ∈ K, IsOpen r d v) →
      ∃ (e : Part V) (K' : Set V), Ext d e ∧ K' ⊆ K ∧ Secure r ζ K' e) :
    Secure r γ J c := by
  rw [Secure]
  refine Or.inr ⟨pos, nonempty_of_type full.ge, ?_⟩
  intro ζ lt x hx d ext
  have sub : {v ∈ J | IsOpen r d v} ⊆ J := fun v hv => hv.1
  have big := good d ext
  obtain ⟨z, hz, hxz⟩ := exists_ge full sub big hx
  obtain ⟨K, y, hK, hy, bd, tK⟩ :=
    exists_piece lt (((Ordinal.type_mono sub).trans_eq full).antisymm big) hz
  obtain ⟨e, K', de, sub', sec⟩ := ih ζ lt K d tK fun v hv => (hK hv).2
  exact ⟨K', y, e, fun v hv => (hK (sub' hv)).1, hy.1, de,
    fun k hk => ⟨hxz.trans_lt (bd k (sub' hk)).1, (bd k (sub' hk)).2⟩, sec⟩

/-- Every pair consisting of a set `J` of type `ω ^ γ` and a condition for which all elements of
`J` are open can be improved to a secure pair. -/
theorem exists_secure (hr : NormalOrder G r) (γ : Ordinal.{u}) :
    ∀ (J : Set V) (c : Part V), typeLT J = ω ^ γ → (∀ v ∈ J, IsOpen r c v) →
      ∃ (d : Part V) (K : Set V), Ext c d ∧ K ⊆ J ∧ Secure r γ K d := by
  classical
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro J c full op
    rcases eq_zero_or_pos γ with rfl | pos
    · obtain ⟨v, hv⟩ := nonempty_of_type full.ge
      obtain ⟨e, ey, en⟩ := exists_addNo c (hr.finite_below v).toFinset fun x hx hy =>
        (op v hv).1 x hy (by simpa using hx)
      have out : v ∉ e.no := by
        rw [en]
        rintro (k | k)
        exacts [(op v hv).2 k, hr.irrefl v (by simpa using k)]
      refine ⟨⟨e.no, insert v e.yes, ?_⟩, J, ⟨fun x k => (en x).mpr (Or.inl k),
        ey.ge.trans (Finset.subset_insert _ _)⟩, subset_rfl, ?_⟩
      · intro w hw hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        exacts [out hw, e.disj w hw hy]
      · rw [Secure]
        exact Or.inl ⟨rfl, v, hv, Finset.mem_insert_self _ _,
          fun u hu => (en u).mpr (Or.inr (by simpa using hu))⟩
    · obtain ⟨d, K, ext, sub, big, good⟩ := exists_good hr pos full.ge op
      exact ⟨d, K, ext, sub, secure_of_good pos
        (((Ordinal.type_mono sub).trans_eq full).antisymm big) good ih⟩

end RaylessOrdinals.Cohen
