import Interna.Cobertura

/-!
# Finite partial functions in the ground model

Auxiliary facts for Martin's axiom: an infinite set `T` has at most `T` finite partial functions, a family of conditions that is indexed
by `T` is bounded in the successor cardinal `K` of `T`, `T` can be embedded above a given point of `K`, and finite partial functions on
`T` can be transported to `K` and back.
-/

namespace Interna.Martin
open Puente OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {α β : Type} [Cod M α] [Cod M β]

/-- One more element. -/
theorem fnt_insert {s : α → Prop} (h : Fnt M s) (a : α) : Fnt M (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, fun b hb => ?_⟩
  rcases hb with hb | rfl
  · obtain ⟨k, hk, hkb⟩ := he b hb
    refine ⟨k, Om.lt_succ.2 hk.le, ?_⟩
    change (if k = n then a else e k) = b
    rw [ite_eq_right hk.ne]; exact hkb
  · exact ⟨n, Om.lt_succ_self n, ite_eq_left rfl⟩

/-- An injective map has a left inverse in the model. -/
theorem left_inv [Small M β] [hne : Nonempty α] {j : α → β} (hj : Df M j) (hi : Function.Injective j) :
    ∃ g : β → α, Df M g ∧ ∀ a, g (j a) = a := by
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := β) (β := α) (R := fun b a => (∃ a', j a' = b) → j a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', j a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  exact ⟨g, hg, fun a => hi (hg' (j a) ⟨a, rfl⟩)⟩

/-- The preimage of a finite set under an injective map is finite. -/
theorem fnt_pre [Small M β] [Nonempty α] {s : β → Prop} (h : Fnt M s) {j : α → β} (hj : Df M j) (hi : Function.Injective j) :
    Fnt M (fun x => s (j x)) := by
  obtain ⟨g, hg, hg'⟩ := left_inv hj hi
  exact (h.image hg).mono fun x hx => ⟨j x, hx, (hg' x).symm⟩

end

section
variable {M : Type} [SetModel M] {K T : Type} [Cod M K] [Small M K] [LinearOrder K] [IWO M K] [Cod M T] [Small M T]

/-- The finite subsets of an infinite set `T` are the values of a map on `T`. -/
theorem fin_enum (hT : Sq M T) (hinf : Emb M (Om M) T) :
    ∃ h : T → Fn M T Prop, Df M h ∧ ∀ s : Fn M T Prop, Fnt M s → ∃ t, h t = s := by
  have hne := hT.ne
  let o : Fn M T Prop := ⟨fun _ => False, by fun_prop⟩
  let ins : Fn M T Prop → T → Fn M T Prop := fun F a => ⟨fun b => F b ∨ b = a, by fun_prop⟩
  have hins : Df M (fun z : Fn M T Prop × T => ins z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨z, hz, hz'⟩ := hT.emb.surj
  -- `g k` enumerates the sets obtained in `k` steps
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := M) (α := Fn M T (Fn M T Prop)) ⟨fun _ => o, by fun_prop⟩
    (F := fun _ f => ⟨fun n => ins (f (z n).1) (z n).2, by
      exact hins.comp (f := fun n => (f (z n).1, (z n).2)) (by fun_prop)⟩)
    (Df.lam (hins.comp (f := fun x : (Om M × Fn M T (Fn M T Prop)) × T => (x.1.2 (z x.2).1, (z x.2).2))
      (by fun_prop)) _)
  have : Nonempty (Om M × T) := ⟨(Om.zero, hne.some)⟩
  obtain ⟨w, hw, hw'⟩ := ((hinf.prod (Emb.refl T)).trans hT.emb).surj
  refine ⟨fun t => g (w t).1 (w t).2, by fun_prop, ?_⟩
  suffices H : ∀ s : Fn M T Prop, Fnt M s → ∃ k n, g k n = s by
    intro s hs
    obtain ⟨k, n, h⟩ := H s hs
    obtain ⟨t, ht⟩ := hw' (k, n)
    refine ⟨t, ?_⟩
    change g (w t).1 (w t).2 = s
    rw [ht]; exact h
  refine Fnt.ind (Q := fun F => ∃ k n, g k n = F) (by fun_prop) ?_ ?_
  · intro F h
    refine ⟨Om.zero, hne.some, ?_⟩
    rw [g0]; exact Fn.ext' fun a => propext ⟨fun h' => h'.elim, fun h' => (h a h').elim⟩
  · intro s t a ih ht
    obtain ⟨k, n, hk⟩ := ih
    obtain ⟨j, hj⟩ := hz' (n, a)
    refine ⟨Om.succ k, j, ?_⟩
    rw [gs]
    change ins (g k (z j).1) (z j).2 = t
    rw [hj, hk]
    exact Fn.ext' fun b => propext (ht b).symm

/-- There are at most `T` finite partial functions on `T`. -/
theorem coh_emb (hT : Sq M T) (hinf : Emb M (Om M) T) : Emb M (Coh M T) T := by
  obtain ⟨h, hh, hh'⟩ := fin_enum hT hinf
  obtain ⟨s, hs, hs'⟩ := choice (M := M) (α := Coh M T) (β := T × T) (R := fun p y => h y.1 = p.1.1 ∧ h y.2 = p.1.2)
    (by fun_prop) fun p => by
      obtain ⟨a, ha⟩ := hh' _ p.2.1.1
      obtain ⟨b, hb⟩ := hh' _ p.2.1.2
      exact ⟨(a, b), ha, hb⟩
  refine Emb.trans ⟨s, hs, fun p q e => ?_⟩ hT.emb
  have h1 := hs' p
  have h2 := hs' q
  rw [e] at h1
  exact Subtype.ext (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

/-- The domains of a family of conditions which is indexed by a set of size at most `T` are bounded in `K`. -/
theorem coh_bdd (h : Reg M T K) {A : Type} [Cod M A] [Small M A] [Nonempty A] (hA : Emb M A T) (e : Fn M (A × Om M) (Coh M K)) :
    ∃ b : K, ∀ a n x, (e (a, n)).1.1 x ∨ (e (a, n)).1.2 x → x < b := by
  obtain ⟨g, hg, hg'⟩ := choice (M := M) (α := A × Om M) (β := Fn M (Om M) K)
    (R := fun i f => ∀ x, (e i).1.1 x ∨ (e i).1.2 x → ∃ k, f k = x) (by fun_prop)
    fun i => (e i).2.1.1.ctb.union (e i).2.1.2.ctb
  have : Nonempty ((A × Om M) × Om M) := ⟨((Classical.arbitrary A, Om.zero), Om.zero)⟩
  obtain ⟨w, hw, hw'⟩ := (((hA.prod h.inf).trans h.sq.emb).prod h.inf |>.trans h.sq.emb).surj
  obtain ⟨b, hb⟩ := h.bdd (fun t => g (w t).1 (w t).2) (by fun_prop)
  refine ⟨b, fun a n x hx => ?_⟩
  obtain ⟨k, hk⟩ := hg' (a, n) x hx
  obtain ⟨t, ht⟩ := hw' ((a, n), k)
  have h1 := hb t
  rw [ht] at h1
  exact hk ▸ h1

instance upFact {b : K} : Fact (Df M (fun x : K => b ≤ x)) := ⟨by fun_prop⟩

/-- `T` can be embedded in `K` above a given point. -/
theorem shift (h : Reg M T K) (b : K) : ∃ j : T → K, Df M j ∧ Function.Injective j ∧ ∀ t, b ≤ j t := by
  have hne := h.sq.ne
  rcases cmp (M := M) (IWO.wo (M := M) (α := {x : K // b ≤ x})) hne.some with h1 | ⟨_, g, hg, hg', _⟩
  · exfalso
    have : Nonempty {x : K // b ≤ x} := ⟨⟨b, le_rfl⟩⟩
    obtain ⟨g, hg, hg'⟩ := h1.surj
    obtain ⟨c, hc⟩ := h.bdd (fun t => (g t).1) (by fun_prop)
    obtain ⟨t, ht⟩ := hg' ⟨b, le_rfl⟩
    have h2 := hc t
    rw [ht] at h2
    obtain ⟨t', ht'⟩ := hg' ⟨c, h2.le⟩
    have h3 := hc t'
    rw [ht'] at h3
    exact lt_irrefl _ h3
  · exact ⟨fun t => (g t).1, by fun_prop, fun x y e => hg' (Subtype.ext e), fun t => (g t).2⟩

/-- The condition `p` on `K` read on `T` along `j`. -/
def pull {j : T → K} (hj : Df M j) (hi : Function.Injective j) [Nonempty T] (p : Coh M K) : Coh M T :=
  ⟨(⟨fun x => p.1.1 (j x), by fun_prop⟩, ⟨fun x => p.1.2 (j x), by fun_prop⟩),
    ⟨fnt_pre p.2.1.1 hj hi, fnt_pre p.2.1.2 hj hi⟩, fun x => p.2.2 (j x)⟩

/-- The finite partial function `u` on `T` carried to `K` along `j`. -/
def push {j : T → K} (hj : Df M j) (hi : Function.Injective j) (u : Coh M T) : Coh M K :=
  ⟨(⟨fun y => ∃ x, u.1.1 x ∧ y = j x, by fun_prop⟩, ⟨fun y => ∃ x, u.1.2 x ∧ y = j x, by fun_prop⟩),
    ⟨u.2.1.1.image hj, u.2.1.2.image hj⟩, by
      rintro _ ⟨⟨x, hx, rfl⟩, x', hx', e⟩
      exact u.2.2 x ⟨hx, hi e ▸ hx'⟩⟩

omit [IWO M K] in
/-- Amalgamation: let `c` be a condition below `b` that is compatible with `p`, and let `u` extend the restriction of `p` to `T`,
where `T` is embedded in `K` above `b`. Then `c`, `p` and `u` have a common extension. -/
theorem glue {j : T → K} (hj : Df M j) (hi : Function.Injective j) [Nonempty T] {b : K} (hb : ∀ t, b ≤ j t)
    {c p r : Coh M K} (hc : ∀ x, c.1.1 x ∨ c.1.2 x → x < b) (hrc : r ≤ c) (hrp : r ≤ p) {u : Coh M T} (hu : u ≤ pull hj hi p) :
    ∃ q, q ≤ c ∧ q ≤ p ∧ (∀ x, u.1.1 x → q.1.1 (j x)) ∧ ∀ x, u.1.2 x → q.1.2 (j x) := by
  obtain ⟨s, hsc, hsp, h1, h2⟩ := coh_compat (p := c) (q := p) (fun x h => r.2.2 x ⟨hrc.1 x h.1, hrp.2 x h.2⟩)
    fun x h => r.2.2 x ⟨hrp.1 x h.1, hrc.2 x h.2⟩
  obtain ⟨q, hqs, hqu, _, _⟩ := coh_compat (p := s) (q := push hj hi u) (by
    rintro y ⟨hy, x, hx, rfl⟩
    rcases h1 _ hy with h | h
    · exact absurd (hc _ (Or.inl h)) (not_lt.2 (hb x))
    · exact u.2.2 x ⟨hu.1 x h, hx⟩) (by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    rcases h2 _ hy with h | h
    · exact absurd (hc _ (Or.inr h)) (not_lt.2 (hb x))
    · exact u.2.2 x ⟨hx, hu.2 x h⟩)
  exact ⟨q, hqs.trans hsc, hqs.trans hsp, fun x hx => hqu.1 _ ⟨x, hx, rfl⟩, fun x hx => hqu.2 _ ⟨x, hx, rfl⟩⟩

end

end Interna.Martin
