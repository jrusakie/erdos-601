import Interna.Base

/-!
# Cohen forcing: countable predense sets and covering

`Coh M K` is the set of the finite partial functions of the model `M` from `K` to two values. Every set of conditions has a countable
subset that is predense in it. Hence every map of the extension between sets of the model is covered by countably many values.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Cobertura
section
variable {M : Type} [SetModel M] {α : Type} [Cod M α]

/-- One more point can be added to a finite set. -/
theorem fnt_insert {s : α → Prop} (h : Fnt M s) (a : α) : Fnt M (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, fun b hb => ?_⟩
  rcases hb with hb | rfl
  · obtain ⟨k, hk, hkb⟩ := he b hb
    refine ⟨k, hk.trans (Om.lt_succ_self n), ?_⟩
    change (if k = n then a else e k) = b
    rw [ite_eq_right hk.ne]; exact hkb
  · refine ⟨n, Om.lt_succ_self n, ?_⟩
    change (if n = n then b else e n) = b
    rw [ite_eq_left rfl]

/-- The union of two finite sets is finite. -/
theorem fnt_union [Small M α] {s t : Fn M α Prop} (hs : Fnt M s) (ht : Fnt M t) : Fnt M (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun t : Fn M α Prop => Fnt M (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ t ht
  · intro t h; exact hs.mono fun a ha => ha.resolve_right (h a)
  · intro t t' a ih h
    exact (fnt_insert ih a).mono fun b hb => by
      rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact ((h b).1 hb).imp_left Or.inr

end

section
variable {M : Type} [SetModel M] {K : Type} [Cod M K] [Small M K]

/-- The union of the domains of the members of a sequence of conditions. -/
def Dm (e : Fn M (Om M) (Coh M K)) (x : K) : Prop := ∃ n, (e n).1.1 x ∨ (e n).1.2 x

@[fun_prop] theorem Dm.df {γ : Type} [Cod M γ] {f : γ → Fn M (Om M) (Coh M K)} {g : γ → K} (hf : Df M f) (hg : Df M g) :
    Df M (fun c => Dm (f c) (g c)) := by unfold Dm; fun_prop

/-- Two conditions agree on a set. -/
def Agr (E : K → Prop) (p q : Coh M K) : Prop := ∀ x, E x → (p.1.1 x ↔ q.1.1 x) ∧ (p.1.2 x ↔ q.1.2 x)

/-- One step of the closure: each member of `D` agrees on the domain of `e` with a member of a longer sequence. -/
theorem step (D : Fn M (Coh M K) Prop) {p₀ : Coh M K} (h₀ : D p₀) (e : Fn M (Om M) (Coh M K)) (he : ∀ n, D (e n)) :
    ∃ e' : Fn M (Om M) (Coh M K), (∀ n, D (e' n)) ∧ (∀ n, ∃ m, e' m = e n) ∧ ∀ p, D p → ∃ m, Agr (Dm e) p (e' m) := by
  classical
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  -- the union of the domains is countable
  have h1 : Ctb M (Dm e) := by
    refine Ctb.iUnion (s := fun n x => (e n).1.1 x ∨ (e n).1.2 x) (by fun_prop) fun n => ?_
    exact (e n).2.1.1.ctb.union (e n).2.1.2.ctb
  have h2 := Fnt.ctb_subsets (V := Dm e) (by fun_prop) h1
  obtain ⟨g, hg⟩ := h2.prod h2
  -- a member of `D` with a given restriction
  obtain ⟨q, hq, hq'⟩ := choice (M := M) (α := Om M) (β := Coh M K)
    (R := fun n q => D q ∧ ((∃ p : Coh M K, D p ∧ ∀ x, Dm e x → (p.1.1 x ↔ (g n).1 x) ∧ (p.1.2 x ↔ (g n).2 x)) →
      ∀ x, Dm e x → (q.1.1 x ↔ (g n).1 x) ∧ (q.1.2 x ↔ (g n).2 x))) (by fun_prop) fun n => by
        by_cases h : ∃ p : Coh M K, D p ∧ ∀ x, Dm e x → (p.1.1 x ↔ (g n).1 x) ∧ (p.1.2 x ↔ (g n).2 x)
        · obtain ⟨p, hp, h'⟩ := h
          exact ⟨p, hp, fun _ => h'⟩
        · exact ⟨p₀, h₀, fun h' => (h h').elim⟩
  refine ⟨⟨fun n => if (z n).1 = Om.zero then e (z n).2 else q (z n).2, by fun_prop⟩, fun n => ?_, fun n => ?_, fun p hp => ?_⟩
  · change D (if (z n).1 = Om.zero then e (z n).2 else q (z n).2)
    split_ifs
    · exact he _
    · exact (hq' _).1
  · obtain ⟨m, hm⟩ := hz' (Om.zero, n)
    refine ⟨m, ?_⟩
    change (if (z m).1 = Om.zero then e (z m).2 else q (z m).2) = e n
    rw [hm]; exact ite_eq_left rfl
  · let u : Fn M K Prop := ⟨fun x => p.1.1 x ∧ Dm e x, by fun_prop⟩
    let v : Fn M K Prop := ⟨fun x => p.1.2 x ∧ Dm e x, by fun_prop⟩
    obtain ⟨n, hn⟩ := hg (u, v) ⟨⟨p.2.1.1.mono fun a ha => ha.1, fun a ha => ha.2⟩, p.2.1.2.mono fun a ha => ha.1, fun a ha => ha.2⟩
    have h3 : ∀ x, Dm e x → (p.1.1 x ↔ (g n).1 x) ∧ (p.1.2 x ↔ (g n).2 x) := fun x hx => by
      rw [hn]; exact ⟨⟨fun h => ⟨h, hx⟩, fun h => h.1⟩, ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩⟩
    have h4 := (hq' n).2 ⟨p, hp, h3⟩
    obtain ⟨m, hm⟩ := hz' (Om.succ Om.zero, n)
    refine ⟨m, fun x hx => ?_⟩
    change (p.1.1 x ↔ (if (z m).1 = Om.zero then e (z m).2 else q (z m).2).1.1 x) ∧
      (p.1.2 x ↔ (if (z m).1 = Om.zero then e (z m).2 else q (z m).2).1.2 x)
    rw [hm, ite_eq_right (Om.succ_ne_zero _)]
    exact ⟨(h3 x hx).1.trans (h4 x hx).1.symm, (h3 x hx).2.trans (h4 x hx).2.symm⟩

end
end Cobertura

section
variable {M : Type} [SetModel M] {K : Type} [Cod M K] [Small M K]

/-- Two conditions have a common extension. -/
theorem coh_compat {p q : Coh M K} (h1 : ∀ x, ¬ (p.1.1 x ∧ q.1.2 x)) (h2 : ∀ x, ¬ (q.1.1 x ∧ p.1.2 x)) :
    ∃ r : Coh M K, r ≤ p ∧ r ≤ q ∧ (∀ x, r.1.1 x → p.1.1 x ∨ q.1.1 x) ∧ ∀ x, r.1.2 x → p.1.2 x ∨ q.1.2 x := by
  refine ⟨⟨(⟨fun x => p.1.1 x ∨ q.1.1 x, by fun_prop⟩, ⟨fun x => p.1.2 x ∨ q.1.2 x, by fun_prop⟩),
    ⟨Cobertura.fnt_union p.2.1.1 q.2.1.1, Cobertura.fnt_union p.2.1.2 q.2.1.2⟩, ?_⟩,
    ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩, ⟨fun _ h => Or.inr h, fun _ h => Or.inr h⟩, fun _ h => h, fun _ h => h⟩
  rintro x ⟨h | h, h' | h'⟩
  · exact p.2.2 x ⟨h, h'⟩
  · exact h1 x ⟨h, h'⟩
  · exact h2 x ⟨h, h'⟩
  · exact q.2.2 x ⟨h, h'⟩

/-- Every set `D` of conditions has a countable subset `e` such that every member of `D` is compatible with a member of `e`. -/
theorem predense (D : Fn M (Coh M K) Prop) (hD : ∃ p, D p) :
    ∃ e : Fn M (Om M) (Coh M K), (∀ n, D (e n)) ∧ ∀ p, D p → ∃ n r, r ≤ p ∧ r ≤ e n := by
  obtain ⟨p₀, h₀⟩ := hD
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := M)
  obtain ⟨s, hs, _, hs'⟩ := dc (M := M) (α := Fn M (Om M) (Coh M K)) (I := fun _ e => ∀ n, D (e n))
    (R := fun _ e e' => (∀ n, ∃ m, e' m = e n) ∧ ∀ p, D p → ∃ m, Cobertura.Agr (Cobertura.Dm e) p (e' m)) (by fun_prop)
    (by unfold Cobertura.Agr; fun_prop) (x₀ := ⟨fun _ => p₀, by fun_prop⟩) (fun _ => h₀) fun _ e he =>
      Cobertura.step D h₀ e he
  -- the domains increase
  have mono : ∀ {n m : Om M}, n ≤ m → ∀ x, Cobertura.Dm (s n) x → Cobertura.Dm (s m) x := fun {n m} hnm =>
    Om.mono_of_succ (r := fun a b : Fn M (Om M) (Coh M K) => ∀ x, Cobertura.Dm a x → Cobertura.Dm b x) hs (by fun_prop)
      (fun _ _ => id) (fun h1 h2 y hy => h2 y (h1 y hy)) (fun n x ⟨k, hk⟩ => by
        obtain ⟨m, hm⟩ := (hs' n).2.1 k
        exact ⟨m, by rw [hm]; exact hk⟩) hnm
  -- a finite part of the union of the domains is contained in one of them
  have fin : ∀ F : Fn M K Prop, Fnt M F → (∀ x, F x → ∃ n, Cobertura.Dm (s n) x) → ∃ n, ∀ x, F x → Cobertura.Dm (s n) x := by
    refine Fnt.ind (Q := fun F => (∀ x, F x → ∃ n, Cobertura.Dm (s n) x) → ∃ n, ∀ x, F x → Cobertura.Dm (s n) x) (by fun_prop) ?_ ?_
    · intro F h _; exact ⟨Om.zero, fun x hx => (h x hx).elim⟩
    · intro F F' a ih h h'
      obtain ⟨n, hn⟩ := ih fun x hx => h' x ((h x).2 (Or.inl hx))
      obtain ⟨m, hm⟩ := h' a ((h a).2 (Or.inr rfl))
      refine ⟨max n m, fun x hx => ?_⟩
      rcases (h x).1 hx with hx | rfl
      · exact mono (le_max_left _ _) x (hn x hx)
      · exact mono (le_max_right _ _) x hm
  refine ⟨⟨fun n => s (z n).1 (z n).2, by fun_prop⟩, fun n => (hs' _).1 _, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := fin ⟨fun x => (p.1.1 x ∨ p.1.2 x) ∧ ∃ n, Cobertura.Dm (s n) x, by fun_prop⟩
    ((Cobertura.fnt_union p.2.1.1 p.2.1.2).mono fun _ h => h.1) fun x hx => hx.2
  obtain ⟨k, hk⟩ := (hs' n).2.2 p hp
  have key : ∀ x, (p.1.1 x ∨ p.1.2 x) → ((s (Om.succ n) k).1.1 x ∨ (s (Om.succ n) k).1.2 x) →
      (p.1.1 x ↔ (s (Om.succ n) k).1.1 x) ∧ (p.1.2 x ↔ (s (Om.succ n) k).1.2 x) := fun x h1 h2 =>
    hk x (hn x ⟨h1, _, k, h2⟩)
  obtain ⟨r, h1, h2, _⟩ := coh_compat (p := p) (q := s (Om.succ n) k)
    (fun x h => (s (Om.succ n) k).2.2 x ⟨(key x (Or.inl h.1) (Or.inr h.2)).1.1 h.1, h.2⟩)
    (fun x h => p.2.2 x ⟨(key x (Or.inr h.2) (Or.inl h.1)).1.2 h.1, h.2⟩)
  obtain ⟨m, hm⟩ := hz' (Om.succ n, k)
  refine ⟨m, r, h1, ?_⟩
  change r ≤ s (z m).1 (z m).2
  rw [hm]; exact h2

/-- The same for a family of sets of conditions. -/
theorem predense_fam {A : Type} [Cod M A] [Small M A] (D : Fn M (A × Coh M K) Prop) (hD : ∀ a, ∃ p, D (a, p)) :
    ∃ e : Fn M (A × Om M) (Coh M K), (∀ a n, D (a, e (a, n))) ∧ ∀ a p, D (a, p) → ∃ n r, r ≤ p ∧ r ≤ e (a, n) := by
  obtain ⟨e, he, he'⟩ := choice (M := M) (α := A) (β := Fn M (Om M) (Coh M K))
    (R := fun a e => (∀ n, D (a, e n)) ∧ ∀ p, D (a, p) → ∃ n r, r ≤ p ∧ r ≤ e n) (by fun_prop) fun a =>
      predense ⟨fun p => D (a, p), by fun_prop⟩ (hD a)
  exact ⟨⟨fun z => e z.1 z.2, by fun_prop⟩, fun a n => (he' a).1 n, fun a p hp => (he' a).2 p hp⟩

variable {G : ForcingQuotient.GenericFilter (Coh M K)} [hG : Fact (Gen M G)]

/-- Covering: a map of the extension between sets of the model takes at each point one of countably many values which are given in
the model. -/
theorem cover {A Y : Type} [Cod M A] [Small M A] [Cod M Y] [Small M Y] [Nonempty Y] {f : Ck M G A → Ck M G Y} (hf : Df (Ext M G) f) :
    ∃ B : Fn M (A × Om M) Y, ∀ a, ∃ n, dn (f a) = B (dn a, n) := by
  have h1 : Df (Ext M G) (fun z : Ck M G (A × Y) => (up (dn z).1 : Ck M G A)) := Df.lift (f := fun z : A × Y => z.1) (by fun_prop)
  have h2 : Df (Ext M G) (fun z : Ck M G (A × Y) => (up (dn z).2 : Ck M G Y)) := Df.lift (f := fun z : A × Y => z.2) (by fun_prop)
  obtain ⟨S, hS, hX⟩ := exists_name (X := fun z : Ck M G (A × Y) => f (up (dn z).1) = up (dn z).2) (by fun_prop)
  have hX : ∀ a y, f (up a) = up y ↔ ∃ p, Gm G p ∧ S ((a, y), p) := fun a y => hX (a, y)
  -- a condition below which the name is single valued
  obtain ⟨p₀, hp₀, h3⟩ := hG.out.meet (fun p => (∃ a y y', y ≠ y' ∧ S ((a, y), p) ∧ S ((a, y'), p)) ∨
      ∀ q, q ≤ p → ¬ ∃ a y y', y ≠ y' ∧ S ((a, y), q) ∧ S ((a, y'), q)) (by simp only [ne_eq]; fun_prop) fun p => by
    by_cases h : ∃ q, q ≤ p ∧ ∃ a y y', y ≠ y' ∧ S ((a, y), q) ∧ S ((a, y'), q)
    · obtain ⟨q, hq, h⟩ := h; exact ⟨q, hq, Or.inl h⟩
    · exact ⟨p, le_rfl, Or.inr fun q hq h' => h ⟨q, hq, h'⟩⟩
  have h3 := h3.resolve_left (by
    rintro ⟨a, y, y', hne, h4, h5⟩
    exact hne (congrArg dn (((hX a y).2 ⟨p₀, hp₀, h4⟩).symm.trans ((hX a y').2 ⟨p₀, hp₀, h5⟩))))
  have val : ∀ a, ∃ p, Gm G p ∧ p ≤ p₀ ∧ S ((a, dn (f (up a))), p) := fun a => by
    obtain ⟨p, hp, h4⟩ := (hX a (dn (f (up a)))).1 rfl
    obtain ⟨r, hr, h5, h6⟩ := hp₀.dir hp
    exact ⟨r, hr, h5, hS h6 h4⟩
  obtain ⟨e, he, he'⟩ := predense_fam (A := A) ⟨fun z => z.2 ≤ p₀ ∧ ∃ y, S ((z.1, y), z.2), by fun_prop⟩ fun a => by
    obtain ⟨p, _, h4, h5⟩ := val a
    exact ⟨p, h4, _, h5⟩
  obtain ⟨B, hB, hB'⟩ := choice (M := M) (α := A × Om M) (β := Y) (R := fun z y => S ((z.1, y), e z)) (by fun_prop)
    fun z => (he z.1 z.2).2
  refine ⟨⟨B, hB⟩, fun a => ?_⟩
  obtain ⟨p, hp, h4, h5⟩ := val (dn a)
  obtain ⟨r, hr, h6, n, h7⟩ := hG.out.below hp (D := fun r => ∃ n, r ≤ e (dn a, n)) (by fun_prop) fun q hq => by
    obtain ⟨n, r, h8, h9⟩ := he' (dn a) q ⟨hq.trans h4, _, hS hq h5⟩
    exact ⟨r, h8, n, h9⟩
  exact ⟨n, by_contra fun hne => h3 r (h6.trans h4) ⟨dn a, _, _, hne, hS h6 h5, hS h7 (hB' (dn a, n))⟩⟩

end

end Interna
