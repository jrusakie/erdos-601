import Interna.Base

/-!
# Rayless graphs have normal orders, in a model of ZFC

For a vertex `v` there is a decreasing sequence of connected sets `C (v, n)` that contain `v`, with roots `x (v, n)`:
`C (v, 0)` is the component of `v`, and `C (v, n + 1)` is the component of `v` in `C (v, n)` without its root. The new root
is adjacent to the old one. If the graph has no infinite path, then `v` is the root of one of these sets. The predecessors
of `v` in the normal order are the previous roots.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V]

namespace Normal

/-- The component of `v` in the subgraph induced on `D`; it is empty if `v` is not in `D`. -/
def comp (g : Fn N (V × V) Prop) (D : Fn N V Prop) (v : V) : Fn N V Prop :=
  ⟨fun y => D y ∧ D v ∧ ∀ Z : Fn N V Prop, Z v → (∀ a b, D a → D b → g (a, b) → Z a → Z b) → Z y, by fun_prop⟩

/-- The set `D` without the point `x`. -/
def del (D : Fn N V Prop) (x : V) : Fn N V Prop := ⟨fun y => D y ∧ ¬ y = x, by fun_prop⟩

variable {g : Fn N (V × V) Prop} {D : Fn N V Prop} {u v w x : V}

theorem df_del : Df N (fun z : Fn N V Prop × V => del z.1 z.2) := by
  unfold del; exact Df.lam (by fun_prop) _

theorem df_comp : Df N (fun z : Fn N V Prop × V => comp g z.1 z.2) := by
  unfold comp; exact Df.lam (by fun_prop) _

theorem comp_self (h : D v) : comp g D v v := ⟨h, h, fun _ hZ _ => hZ⟩

theorem comp_tail (h : comp g D v u) (hw : D w) (e : g (u, w)) : comp g D v w :=
  ⟨hw, h.2.1, fun Z hZ hc => hc u w h.1 hw e (h.2.2 Z hZ hc)⟩

theorem comp_trans (h : comp g D v u) (h' : comp g D u w) : comp g D v w :=
  ⟨h'.1, h.2.1, fun Z hZ hc => h'.2.2 Z (h.2.2 Z hZ hc) hc⟩

theorem comp_symm (hs : ∀ a b, g (a, b) → g (b, a)) (h : comp g D v u) : comp g D u v := by
  refine h.2.2 ⟨fun y => comp g D y v, by
    have := df_comp (g := g) (N := N)
    fun_prop⟩ (comp_self h.2.1) fun a b ha hb e hav => ?_
  exact comp_trans (comp_tail (comp_self hb) ha (hs a b e)) hav

theorem comp_eq (hs : ∀ a b, g (a, b) → g (b, a)) (h : comp g D v u) : comp g D u = comp g D v :=
  Fn.ext' fun _ => propext ⟨comp_trans h, comp_trans (comp_symm hs h)⟩

/-- After the removal of a point `x` of the component of `v`, the new component of `v` contains a neighbour of `x`. -/
theorem exists_adj (hs : ∀ a b, g (a, b) → g (b, a)) (hx : comp g D v x) (hne : x ≠ v) :
    ∃ y, comp g (del (comp g D v) x) v y ∧ g (x, y) := by
  by_contra hn
  push Not at hn
  have hv : del (comp g D v) x v := ⟨comp_self hx.2.1, hne.symm⟩
  have key : comp g (del (comp g D v) x) v x := by
    refine hx.2.2 _ (comp_self hv) fun a b _ hb e hZ => ?_
    have h1 : comp g D v b := comp_tail hZ.1.1 hb e
    refine comp_tail hZ ⟨h1, ?_⟩ e
    rintro rfl
    exact hn a hZ (hs _ _ e)
  exact key.1.2 rfl

/-- The sets `C (v, n)` with the roots `x (v, n)`. -/
structure Seq (g : Fn N (V × V) Prop) (C : V × Om N → Fn N V Prop) (x : V × Om N → V) : Prop where
  dfC : Df N C
  dfx : Df N x
  zero : ∀ v, C (v, Om.zero) v
  zero_adj : ∀ a b, g (a, b) → C (a, Om.zero) b
  sub : ∀ {v n y}, C (v, Om.succ n) y → C (v, n) y ∧ y ≠ x (v, n)
  self : ∀ {v n y}, C (v, n) y → C (v, n) v
  agree : ∀ {n v w}, C (v, n) w → C (w, n) = C (v, n) ∧ x (w, n) = x (v, n)
  root : ∀ {v n}, C (v, n) v → C (v, n) (x (v, n))
  next : ∀ {v n}, C (v, n) v → x (v, n) ≠ v → C (v, Om.succ n) v ∧ g (x (v, n), x (v, Om.succ n))
  adj : ∀ {n a b}, C (a, n) b → x (a, n) ≠ a → x (a, n) ≠ b → g (a, b) → C (a, Om.succ n) b

/-- The sequences exist. -/
theorem exists_seq [hne : Nonempty V] (hs : ∀ a b, g (a, b) → g (b, a)) :
    ∃ (C : V × Om N → Fn N V Prop) (x : V × Om N → V), Seq g C x := by
  have dc := df_comp (g := g) (N := N)
  have dd := df_del (V := V) (N := N)
  -- the choice of the roots
  obtain ⟨c, hc, hc'⟩ := choice (M := N) (α := Fn N V Prop × V) (β := V)
    (R := fun z y => ((∃ y, z.1 y) → z.1 y) ∧ ((∃ y, z.1 y ∧ g (z.2, y)) → g (z.2, y))) (by fun_prop) (by
      rintro ⟨D, x⟩
      by_cases h : ∃ y, D y ∧ g (x, y)
      · obtain ⟨y, h1, h2⟩ := h
        exact ⟨y, fun _ => h1, fun _ => h2⟩
      · by_cases h' : ∃ y, D y
        · exact h'.imp fun y hy => ⟨fun _ => hy, fun h1 => (h h1).elim⟩
        · exact ⟨hne.some, fun h1 => (h' h1).elim, fun h1 => (h h1).elim⟩)
  obtain ⟨s, hsd, s0, ss⟩ := Om.rec_ex (M := N) (γ := V) (α := Fn N V Prop × V)
    (x₀ := fun v => (comp g (full N V) v, c (comp g (full N V) v, hne.some)))
    (F := fun v _ z => (comp g (del z.1 z.2) v, c (comp g (del z.1 z.2) v, z.2)))
    (by
      have h1 : Df N (fun v : V => comp g (full N V) v) := dc.comp (f := fun v : V => (full N V, v)) (by fun_prop)
      fun_prop)
    (by
      have h1 : Df N (fun z : V × Om N × Fn N V Prop × V => del z.2.2.1 z.2.2.2) :=
        dd.comp (f := fun z : V × Om N × Fn N V Prop × V => (z.2.2.1, z.2.2.2)) (by fun_prop)
      have h2 : Df N (fun z : V × Om N × Fn N V Prop × V => comp g (del z.2.2.1 z.2.2.2) z.1) :=
        dc.comp (f := fun z : V × Om N × Fn N V Prop × V => (del z.2.2.1 z.2.2.2, z.1)) (by fun_prop)
      fun_prop)
  -- each set is a component
  have form : ∀ v n, ∃ D x, (s v n).1 = comp g D v ∧ (s v n).2 = c (comp g D v, x) := fun v n => by
    rcases Om.cases n with rfl | ⟨k, rfl⟩
    · exact ⟨_, _, by rw [s0], by rw [s0]⟩
    · exact ⟨_, _, by rw [ss], by rw [ss]⟩
  have self : ∀ v n y, (s v n).1 y → (s v n).1 v := fun v n y h => by
    obtain ⟨D, x, e, _⟩ := form v n
    rw [e] at h ⊢
    exact comp_self h.2.1
  have root : ∀ v n, (s v n).1 v → (s v n).1 (s v n).2 := fun v n h => by
    obtain ⟨D, x, e, e'⟩ := form v n
    rw [e] at h ⊢
    rw [e']
    exact (hc' (comp g D v, x)).1 ⟨v, h⟩
  have agree : ∀ n v w, (s v n).1 w → s w n = s v n := by
    refine Om.ind (p := fun n => ∀ v w, (s v n).1 w → s w n = s v n) ?_ ?_ ?_
    · have h1 : Df N (fun z : (Om N × V) × V => s z.1.2 z.1.1) :=
        hsd.comp (f := fun z : (Om N × V) × V => (z.1.2, z.1.1)) (by fun_prop)
      have h2 : Df N (fun z : (Om N × V) × V => s z.2 z.1.1) :=
        hsd.comp (f := fun z : (Om N × V) × V => (z.2, z.1.1)) (by fun_prop)
      fun_prop
    · intro v w h
      rw [s0] at h
      rw [s0, s0, comp_eq hs h]
    · intro n ih v w h
      rw [ss] at h
      rw [ss, ss, ih v w h.1.1, comp_eq hs h]
  refine ⟨fun z => (s z.1 z.2).1, fun z => (s z.1 z.2).2, ?_⟩
  exact {
    dfC := by fun_prop
    dfx := by fun_prop
    zero := fun v => by
      change (s v Om.zero).1 v
      rw [s0]; exact comp_self trivial
    zero_adj := fun a b e => by
      change (s a Om.zero).1 b
      rw [s0]; exact comp_tail (comp_self trivial) trivial e
    sub := fun {v n y} h => by
      change (s v (Om.succ n)).1 y at h
      rw [ss] at h; exact h.1
    self := fun h => self _ _ _ h
    agree := fun h => by
      have := agree _ _ _ h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    root := fun h => root _ _ h
    next := fun {v n} h hne' => by
      change (s v (Om.succ n)).1 v ∧ g ((s v n).2, (s v (Om.succ n)).2)
      have h1 : ∃ y, comp g (del (s v n).1 (s v n).2) v y ∧ g ((s v n).2, y) := by
        have h0 := root v n h
        obtain ⟨D, x, e, _⟩ := form v n
        rw [e] at h0 ⊢
        exact exists_adj hs h0 hne'
      rw [ss]
      exact ⟨comp_self ⟨h, Ne.symm hne'⟩, (hc' (_, (s v n).2)).2 h1⟩
    adj := fun {n a b} h h1 h2 e => by
      change (s a (Om.succ n)).1 b
      rw [ss]
      exact comp_tail (comp_self ⟨self _ _ _ h, Ne.symm h1⟩) ⟨h, Ne.symm h2⟩ e }

namespace Seq
variable {C : V × Om N → Fn N V Prop} {x : V × Om N → V} (H : Seq g C x)
include H

/-- The sets decrease. -/
theorem mono {n m : Om N} (h : n ≤ m) {v y : V} (hy : C (v, m) y) : C (v, n) y := by
  have hC := H.dfC
  exact Om.mono_of_succ (M := N) (f := fun n => C (v, n)) (r := fun X Y : Fn N V Prop => ∀ y, Y y → X y) (by fun_prop)
    (by fun_prop) (fun _ _ h => h) (fun h1 h2 y hy => h1 y (h2 y hy)) (fun n y hy => (H.sub hy).1) h y hy

/-- A root does not belong to the later sets. -/
theorem ne {n m : Om N} (h : n < m) {v y : V} (hy : C (v, m) y) : y ≠ x (v, n) :=
  (H.sub (H.mono (Om.succ_le.2 h) hy)).2

/-- If the graph has no infinite path, then each vertex is a root. -/
theorem level (hg : RayFree g) (v : V) : ∃ n, C (v, n) v ∧ x (v, n) = v := by
  have hC := H.dfC; have hx := H.dfx
  by_contra hn
  push Not at hn
  have key : ∀ n, C (v, n) v :=
    Om.ind (p := fun n => C (v, n) v) (by fun_prop) (H.zero v) fun n ih => (H.next ih (hn n ih)).1
  have hlt : ∀ m n : Om N, m < n → x (v, m) ≠ x (v, n) := fun m n h e => H.ne h (H.root (key n)) e.symm
  refine hg ⟨⟨fun n => x (v, n), by fun_prop⟩, fun m n e => ?_, fun n => (H.next (key n) (hn n (key n))).2⟩
  rcases lt_trichotomy m n with h | h | h
  · exact (hlt m n h e).elim
  · exact h
  · exact (hlt n m h e.symm).elim

/-- The order: the predecessors of `b` are the previous roots. -/
def rel : Fn N (V × V) Prop :=
  ⟨fun z => ∃ n, z.1 = x (z.2, n) ∧ C (z.2, Om.succ n) z.2, by
    have hC := H.dfC; have hx := H.dfx
    fun_prop⟩

theorem rel_iff {a b : V} : H.rel (a, b) ↔ ∃ n, a = x (b, n) ∧ C (b, Om.succ n) b := Iff.rfl

/-- The sequences of `b` and of its predecessor `x (b, n)` agree up to `n`. -/
theorem agree_le {n m : Om N} {b : V} (hb : C (b, n) b) (h : m ≤ n) :
    C (x (b, n), m) = C (b, m) ∧ x (x (b, n), m) = x (b, m) := H.agree (H.mono h (H.root hb))

/-- Adjacent vertices are comparable. -/
theorem rel_of_adj {a b : V} (hab : a ≠ b) (e : g (a, b)) {n m : Om N} (ha : C (a, n) a) (ha' : x (a, n) = a)
    (hb : C (b, m) b) (hnm : n ≤ m) : H.rel (a, b) := by
  have hC := H.dfC
  have key : ∀ k, k ≤ n → C (a, k) b := by
    refine Om.ind (p := fun k => k ≤ n → C (a, k) b) (by fun_prop) (fun _ => H.zero_adj a b e) fun k ih hk => ?_
    have hk' : k < n := Om.succ_le.1 hk
    have h1 := ih hk'.le
    refine H.adj h1 (H.ne hk' ha).symm ?_ e
    rw [← (H.agree h1).2]
    exact (H.ne (hk'.trans_le hnm) hb).symm
  have h1 := H.agree (key n le_rfl)
  have h2 : x (b, n) = a := h1.2.trans ha'
  refine ⟨n, h2.symm, (H.next (H.mono hnm hb) ?_).1⟩
  rwa [h2]

/-- The order is normal. -/
theorem normal (hg : RayFree g) : NO H.rel where
  irrefl := by
    rintro a ⟨n, h1, h2⟩
    exact (H.sub h2).2 h1
  trans := by
    rintro a b c ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
    have hc := (H.sub h4).1
    have hb : x (b, m) = b := by
      have := (H.agree_le hc le_rfl).2
      change b = x (c, m) at h3
      rw [← h3] at this; exact this
    have hnm : n < m := by
      by_contra h
      exact H.ne (Om.lt_succ.2 (not_lt.1 h)) h2 hb.symm
    refine ⟨n, ?_, H.mono (Om.succ_le.2 (Om.lt_succ.2 hnm.le)) h4⟩
    have := (H.agree_le hc hnm.le).2
    change b = x (c, m) at h3
    rw [← h3] at this
    exact h1.trans this
  fin := by
    intro a
    have hx := H.dfx
    obtain ⟨n, h1, h2⟩ := H.level hg a
    refine ⟨n, ⟨fun k => x (a, k), by fun_prop⟩, ?_⟩
    rintro b ⟨k, h3, h4⟩
    refine ⟨k, ?_, h3.symm⟩
    by_contra h
    exact H.ne (Om.lt_succ.2 (not_lt.1 h)) h4 h2.symm
  chain := by
    have key : ∀ {a : V} {n m : Om N}, n < m → C (a, Om.succ m) a → H.rel (x (a, n), x (a, m)) := by
      intro a n m h h1
      have h2 := (H.sub h1).1
      refine ⟨n, (H.agree_le h2 h.le).2.symm, ?_⟩
      change C (x (a, m), Om.succ n) (x (a, m))
      rw [(H.agree_le h2 (Om.succ_le.2 h)).1]
      exact H.mono (Om.succ_le.2 h) (H.root h2)
    rintro a b c ⟨n, h1, h2⟩ ⟨m, h3, h4⟩
    change b = x (a, n) at h1
    change c = x (a, m) at h3
    subst h1 h3
    rcases lt_trichotomy n m with h | rfl | h
    · exact Or.inr (Or.inl (key h h4))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (key h h2))
  wf := by
    rintro ⟨f, hf⟩
    have hC := H.dfC; have hx := H.dfx
    -- the sequence of `f n` has at least `n` terms before `f n`, and it extends to the sequence of `f (n + 1)`
    have step : ∀ n, C (f n, n) (f n) → C (f (Om.succ n), n) (f n) ∧ C (f (Om.succ n), Om.succ n) (f (Om.succ n)) := by
      intro n h
      obtain ⟨k, h1, h2⟩ := hf n
      change f n = x (f (Om.succ n), k) at h1
      change C (f (Om.succ n), Om.succ k) (f (Om.succ n)) at h2
      have h3 := (H.sub h2).1
      have h4 := (H.agree_le h3 le_rfl).2
      rw [← h1] at h4
      have hnk : n ≤ k := by
        by_contra h'
        exact H.ne (not_le.1 h') h h4.symm
      refine ⟨?_, H.mono (Om.succ_le.2 (Om.lt_succ.2 hnk)) h2⟩
      have h5 := H.mono hnk (H.root h3)
      rwa [← h1] at h5
    have alive : ∀ n, C (f n, n) (f n) :=
      Om.ind (p := fun n => C (f n, n) (f n)) (by fun_prop) (H.zero _) fun n ih => (step n ih).2
    have same : ∀ m n, m ≤ n → x (f n, m) = x (f m, m) := fun m => by
      refine Om.ind (p := fun n => m ≤ n → x (f n, m) = x (f m, m)) (by fun_prop) (fun h => ?_) fun n ih h => ?_
      · rw [le_antisymm h (Om.zero_le m)]
      · rcases le_iff_lt_or_eq.1 h with h | rfl
        · have h1 := Om.lt_succ.1 h
          rw [← ih h1]
          exact (H.agree (H.mono h1 (step n (alive n)).1)).2.symm
        · rfl
    have hlt : ∀ m n : Om N, m < n → x (f m, m) ≠ x (f n, n) := fun m n h e => by
      rw [← same m n h.le] at e
      exact H.ne h (H.root (alive n)) e.symm
    refine hg ⟨⟨fun n => x (f n, n), by fun_prop⟩, fun m n e => ?_, fun n => ?_⟩
    · rcases lt_trichotomy m n with h | h | h
      · exact (hlt m n h e).elim
      · exact h
      · exact (hlt n m h e.symm).elim
    · change g (x (f n, n), x (f (Om.succ n), Om.succ n))
      rw [← same n (Om.succ n) (Om.lt_succ_self n).le]
      have h1 := alive (Om.succ n)
      exact (H.next (H.sub h1).1 (H.sub h1).2.symm).2

end Seq
end Normal

end

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]

/-- Every graph without an infinite path has a normal order in which adjacent vertices are comparable. -/
theorem exists_NO (g : Fn N (V × V) Prop) (hs : ∀ a b, g (a, b) → g (b, a)) (hg : RayFree g) :
    ∃ r : Fn N (V × V) Prop, NO r ∧ ∀ a b, a ≠ b → g (a, b) → r (a, b) ∨ r (b, a) := by
  rcases isEmpty_or_nonempty V with he | hne
  · exact ⟨g, ⟨fun a => he.elim a, fun {a} => he.elim a, fun a => he.elim a, fun {a} => he.elim a,
      fun ⟨f, _⟩ => he.elim (f Om.zero)⟩, fun a => he.elim a⟩
  · obtain ⟨C, x, H⟩ := Normal.exists_seq hs
    refine ⟨H.rel, H.normal hg, fun a b hab e => ?_⟩
    obtain ⟨n, h1, h2⟩ := H.level hg a
    obtain ⟨m, h3, h4⟩ := H.level hg b
    rcases le_total n m with h | h
    · exact Or.inl (H.rel_of_adj hab e h1 h2 h3 h)
    · exact Or.inr (H.rel_of_adj hab.symm (hs a b e) h3 h4 h1 h)

end

end Interna
