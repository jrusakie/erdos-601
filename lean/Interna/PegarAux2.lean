import Interna.PegarAux

/-!
# Partition of a set of limit type into infinitely many sets of the same type
-/

namespace Interna.Pegar
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- A sequence that increases at each step is strictly increasing. -/
theorem lt_of_succ {α : Type} [Cod N α] [Small N α] [LinearOrder α] [IWO N α] {f : Om N → α} (hf : Df N f)
    (h : ∀ n, f n < f (Om.succ n)) {n m : Om N} (hnm : n < m) : f n < f m := by
  refine Om.ind (p := fun m => n < m → f n < f m) (by fun_prop) (fun h0 => (Om.not_lt_zero _ h0).elim) (fun m ih h0 => ?_) m hnm
  rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 h0) with h0 | rfl
  · exact (ih h0).trans (h m)
  · exact h n

/-- Infinitely many pairwise disjoint increasing sequences of natural numbers. -/
theorem exists_seqs : ∃ q : Om N → Om N → Om N, Df N (fun z : Om N × Om N => q z.1 z.2) ∧
    (∀ i n m, n < m → q i n < q i m) ∧ ∀ i j n m, q i n = q j m → i = j := by
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := N)
  obtain ⟨F, hF, hF'⟩ := choice (M := N) (α := Om N × Om N) (β := Om N) (R := fun x m => x.2 < m ∧ (z m).1 = x.1)
    (by fun_prop) (by
      rintro ⟨i, b⟩
      by_contra hn
      push Not at hn
      obtain ⟨n, hn'⟩ := Fnt.exists_not (M := N) (s := fun n => ∃ m, m ≤ b ∧ n = (z m).2) (by fun_prop)
        ((Fnt.lt_om b).image (f := fun m => (z m).2) (by fun_prop))
      obtain ⟨m, hm⟩ := hz' (i, n)
      refine hn' ⟨m, not_lt.1 fun h => hn m h ?_, ?_⟩ <;> rw [hm])
  obtain ⟨q, hq, h0, hs⟩ := Om.rec_ex (M := N) (γ := Om N) (α := Om N) (x₀ := fun i => F (i, Om.zero))
    (F := fun i _ y => F (i, y)) (by fun_prop) (by fun_prop)
  have hc : ∀ i n, (z (q i n)).1 = i := fun i n => by
    rcases Om.cases n with rfl | ⟨n, rfl⟩
    · rw [h0]; exact (hF' (i, Om.zero)).2
    · rw [hs]; exact (hF' (i, q i n)).2
  refine ⟨q, hq, fun i n m h => lt_of_succ (f := q i) (hq.sec i) (fun n => ?_) h, fun i j n m h => ?_⟩
  · rw [hs]; exact (hF' (i, q i n)).1
  · rw [← hc i n, h, hc]

variable {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]

/-- A set `X` of limit type contains infinitely many pairwise disjoint sets of the order type of `X`. -/
theorem pieces {X : Fn N V Prop} (hX : Lim X) : ∃ P : Fn N (Om N × V) Prop,
    (∀ i j x, P (i, x) → P (j, x) → i = j) ∧ (∀ i x, P (i, x) → X x) ∧ ∀ i, Into X (sect P i) := by
  -- the next element
  obtain ⟨S, hS, hS'⟩ := choice (M := N) (α := V) (β := V)
    (R := fun x y => X x → (X y ∧ x < y) ∧ ∀ y', X y' ∧ x < y' → y ≤ y') (by fun_prop) (fun x => by
      by_cases hx : X x
      · exact (IWO.min (M := N) (p := fun y => X y ∧ x < y) (by fun_prop) (hX.2 x hx)).imp fun b hb _ => hb
      · exact ⟨x, fun h => (hx h).elim⟩)
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex (M := N) (γ := V) (α := V) (x₀ := fun c => c) (F := fun _ _ y => S y)
    (by fun_prop) (by fun_prop)
  have hg1 : ∀ c, Df N (g c) := fun c => hg.sec c
  have gX : ∀ c, X c → ∀ n, X (g c n) := fun c hc => by
    have := hg1 c
    refine Om.ind (p := fun n => X (g c n)) (by fun_prop) (by rwa [g0]) fun n ih => ?_
    rw [gs]; exact (hS' _ ih).1.1
  have gmono : ∀ c, X c → ∀ n m, n < m → g c n < g c m := fun c hc n m h =>
    lt_of_succ (hg1 c) (fun n => by rw [gs]; exact (hS' _ (gX c hc n)).1.2) h
  -- the elements without an immediate predecessor
  let Rt : V → Prop := fun x => X x ∧ ∀ y, X y → ¬ S y = x
  have hRt : Df N Rt := by simp only [Rt]; fun_prop
  have gsep : ∀ c c', X c → Rt c' → c < c' → ∀ n, g c n < c' := fun c c' hc hc' h => by
    have := hg1 c
    refine Om.ind (p := fun n => g c n < c') (by fun_prop) (by rwa [g0]) fun n ih => ?_
    rw [gs]
    exact lt_of_le_of_ne ((hS' _ (gX c hc n)).2 c' ⟨hc'.1, ih⟩) (hc'.2 _ (gX c hc n))
  have glex : ∀ c c' n m, Rt c → Rt c' → c < c' → g c n < g c' m := fun c c' n m hc hc' h => by
    refine (gsep c c' hc.1 hc' h n).trans_le ?_
    rcases le_iff_lt_or_eq.1 (Om.zero_le m) with h | h
    · have := gmono c' hc'.1 _ _ h; rw [g0] at this; exact this.le
    · rw [← h, g0]
  have grep : ∀ x, X x → ∃ z : V × Om N, Rt z.1 ∧ g z.1 z.2 = x := by
    refine IWO.ind (M := N) (p := fun x => X x → ∃ z : V × Om N, Rt z.1 ∧ g z.1 z.2 = x) (by fun_prop) fun x ih hx => ?_
    by_cases hr : Rt x
    · exact ⟨(x, Om.zero), hr, g0 x⟩
    · have : ∃ y, X y ∧ S y = x := by
        by_contra hn
        push Not at hn
        exact hr ⟨hx, hn⟩
      obtain ⟨y, hy, rfl⟩ := this
      obtain ⟨z, hz, h⟩ := ih y (hS' y hy).1.2 hy
      exact ⟨(z.1, Om.succ z.2), hz, by rw [gs, h]⟩
  obtain ⟨k, hk, hk'⟩ := choice (M := N) (α := V) (β := V × Om N) (R := fun x z => X x → Rt z.1 ∧ g z.1 z.2 = x)
    (by fun_prop) (fun x => by
      by_cases hx : X x
      · exact (grep x hx).imp fun z hz _ => hz
      · exact ⟨(x, Om.zero), fun h => (hx h).elim⟩)
  obtain ⟨q, hq, q1, q2⟩ := exists_seqs (N := N)
  have hgq : Df N (fun z : V × Om N × Om N => g z.1 (q z.2.1 z.2.2)) :=
    hg.comp (f := fun z : V × Om N × Om N => (z.1, q z.2.1 z.2.2))
      (Df.pair (by fun_prop) (hq.comp (f := fun z : V × Om N × Om N => (z.2.1, z.2.2)) (by fun_prop)))
  have hPd : Df N (fun z : Om N × V => ∃ c n, Rt c ∧ z.2 = g c (q z.1 n)) := by
    have h1 : Df N (fun z : ((Om N × V) × V) × Om N => g z.1.2 (q z.1.1.1 z.2)) :=
      hgq.comp (f := fun z : ((Om N × V) × V) × Om N => (z.1.2, z.1.1.1, z.2)) (by fun_prop)
    fun_prop
  refine ⟨⟨_, hPd⟩, ?_, ?_, fun i => ⟨⟨fun x => g (k x).1 (q i (k x).2), ?_⟩, fun x hx => ?_, fun x y hx hy hxy => ?_⟩⟩
  · rintro i j x ⟨c, n, hc, h⟩ ⟨c', m, hc', h'⟩
    have h : g c (q i n) = g c' (q j m) := (show x = g c (q i n) from h).symm.trans h'
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · exact absurd h (glex _ _ _ _ hc hc' h1).ne
    · rcases lt_trichotomy (q i n) (q j m) with h2 | h2 | h2
      · exact absurd h (gmono c hc.1 _ _ h2).ne
      · exact q2 _ _ _ _ h2
      · exact absurd h (gmono c hc.1 _ _ h2).ne'
    · exact absurd h (glex _ _ _ _ hc' hc h1).ne'
  · rintro i x ⟨c, n, hc, h⟩
    rw [show x = g c (q i n) from h]
    exact gX c hc.1 _
  · exact hgq.comp (f := fun x => ((k x).1, i, (k x).2)) (by fun_prop)
  · exact ⟨_, _, (hk' x hx).1, rfl⟩
  · obtain ⟨h1, h2⟩ := hk' x hx
    obtain ⟨h3, h4⟩ := hk' y hy
    change g (k x).1 (q i (k x).2) < g (k y).1 (q i (k y).2)
    rcases lt_trichotomy (k x).1 (k y).1 with h | h | h
    · exact glex _ _ _ _ h1 h3 h
    · rw [h]
      refine gmono _ h3.1 _ _ (q1 _ _ _ ?_)
      rcases lt_trichotomy (k x).2 (k y).2 with h' | h' | h'
      · exact h'
      · exact absurd hxy (by rw [← h2, ← h4, h, h']; exact lt_irrefl _)
      · exact absurd hxy (not_lt.2 (by rw [← h2, ← h4, h]; exact (gmono _ h3.1 _ _ h').le))
    · exact absurd hxy (not_lt.2 (by rw [← h2, ← h4]; exact (glex _ _ _ _ h3 h1 h).le))

end
end Interna.Pegar
