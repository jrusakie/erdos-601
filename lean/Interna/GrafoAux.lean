import Interna.Base

/-!
# Normal orders have rayless comparability graphs; induction on finite sets along a map

`NO.rayFree`: if all edges of a graph connect comparable points of a normal order, then the graph has no infinite path.
`fnt_ind_max`: induction on the finite sets of the model, where in each step a point with a maximal value is added.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Grafo

section
variable {N : Type} [SetModel N] {α : Type} [Cod N α] [Small N α] {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]

/-- A nonempty finite set has a point where a given map is maximal. -/
theorem fnt_max {β : α → K} (hβ : Df N β) (s : Fn N α Prop) (hs : Fnt N s) (h : ∃ a, s a) :
    ∃ a, s a ∧ ∀ b, s b → β b ≤ β a := by
  refine Fnt.ind (Q := fun s => (∃ a, s a) → ∃ a, s a ∧ ∀ b, s b → β b ≤ β a) (by fun_prop) ?_ ?_ s hs h
  · rintro s h ⟨a, ha⟩; exact (h a ha).elim
  · rintro s t a ih ht -
    by_cases hs : ∃ b, s b
    · obtain ⟨b, hb, hb'⟩ := ih hs
      rcases le_total (β b) (β a) with h | h
      · refine ⟨a, (ht a).2 (Or.inr rfl), fun c hc => ?_⟩
        rcases (ht c).1 hc with hc | rfl
        · exact (hb' c hc).trans h
        · exact le_rfl
      · refine ⟨b, (ht b).2 (Or.inl hb), fun c hc => ?_⟩
        rcases (ht c).1 hc with hc | rfl
        · exact hb' c hc
        · exact h
    · refine ⟨a, (ht a).2 (Or.inr rfl), fun c hc => ?_⟩
      rcases (ht c).1 hc with hc | rfl
      · exact (hs ⟨c, hc⟩).elim
      · exact le_rfl

/-- Induction on finite sets: in each step a point with a maximal value of `β` is added. -/
theorem fnt_ind_max {β : α → K} (hβ : Df N β) {Q : Fn N α Prop → Prop} (hQ : Df N Q)
    (h0 : ∀ s : Fn N α Prop, (∀ a, ¬ s a) → Q s)
    (hs : ∀ (s t : Fn N α Prop) (a : α), s a → (∀ b, s b → β b ≤ β a) → (∀ b, t b ↔ s b ∧ ¬ b = a) → Q t → Q s)
    (s : Fn N α Prop) (h : Fnt N s) : Q s := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine Om.ind (p := fun n => ∀ (s : Fn N α Prop) (e : Fn N (Om N) α), (∀ a, s a → ∃ k, k < n ∧ e k = a) → Q s)
    (by fun_prop) ?_ ?_ n s e he
  · intro s e h
    refine h0 s fun a ha => ?_
    obtain ⟨k, hk, _⟩ := h a ha
    exact Om.not_lt_zero k hk
  · intro n ih s e h
    by_cases hne : ∃ a, s a
    · obtain ⟨a, ha, hmax⟩ := fnt_max hβ s ⟨Om.succ n, e, h⟩ hne
      refine hs s ⟨fun b => s b ∧ ¬ b = a, by fun_prop⟩ a ha hmax (fun b => Iff.rfl)
        (ih _ ⟨fun k => if e k = a then e n else e k, by fun_prop⟩ ?_)
      rintro b ⟨hb, hba⟩
      obtain ⟨k, hk, hkb⟩ := h b hb
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hk) with hk | rfl
      · exact ⟨k, hk, (ite_eq_right (by rw [hkb]; exact hba)).trans hkb⟩
      · obtain ⟨j, hj, hja⟩ := h a ha
        have hjk : j ≠ k := fun h => hba (by rw [← hkb, ← hja, h])
        exact ⟨j, lt_of_le_of_ne (Om.lt_succ.1 hj) hjk, (ite_eq_left hja).trans hkb⟩
    · exact h0 s fun a ha => hne ⟨a, ha⟩

end

end Grafo

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] {r : Fn N (V × V) Prop}

/-- A nonempty set of predecessors of a point has a least element. -/
theorem NO.least (h : NO r) (a : V) (s : Fn N V Prop) (hs : ∀ b, s b → r (b, a)) (hne : ∃ b, s b) :
    ∃ b, s b ∧ ∀ c, s c → c = b ∨ r (b, c) := by
  refine Fnt.ind (Q := fun s => (∀ b, s b → r (b, a)) → (∃ b, s b) → ∃ b, s b ∧ ∀ c, s c → c = b ∨ r (b, c)) (by fun_prop)
    ?_ ?_ s ((h.fin a).mono hs) hs hne
  · rintro s h _ ⟨b, hb⟩; exact (h b hb).elim
  · rintro s t x ih ht hr -
    have hx : r (x, a) := hr x ((ht x).2 (Or.inr rfl))
    by_cases hs : ∃ b, s b
    · obtain ⟨b, hb, hb'⟩ := ih (fun b hb => hr b ((ht b).2 (Or.inl hb))) hs
      have hb1 : t b := (ht b).2 (Or.inl hb)
      rcases h.chain (hr b hb1) hx with e | e | e
      · refine ⟨b, hb1, fun c hc => ?_⟩
        rcases (ht c).1 hc with hc | hc
        · exact hb' c hc
        · exact Or.inl (hc.trans e.symm)
      · refine ⟨b, hb1, fun c hc => ?_⟩
        rcases (ht c).1 hc with hc | rfl
        · exact hb' c hc
        · exact Or.inr e
      · refine ⟨x, (ht x).2 (Or.inr rfl), fun c hc => ?_⟩
        rcases (ht c).1 hc with hc | hc
        · rcases hb' c hc with rfl | h1
          · exact Or.inr e
          · exact Or.inr (h.trans e h1)
        · exact Or.inl hc
    · refine ⟨x, (ht x).2 (Or.inr rfl), fun c hc => ?_⟩
      rcases (ht c).1 hc with hc | hc
      · exact (hs ⟨c, hc⟩).elim
      · exact Or.inl hc

/-- If the ends of the edges of a graph are comparable in a normal order, then the graph has no infinite path. -/
theorem NO.rayFree (h : NO r) {g : Fn N (V × V) Prop} (hg : ∀ a b, g (a, b) → r (a, b) ∨ r (b, a)) : RayFree g := by
  rintro ⟨f, hinj, hadj⟩
  -- each tail of the path has a least element
  have tail : ∀ n, ∃ k, n ≤ k ∧ ∀ m, n ≤ m → f m = f k ∨ r (f k, f m) := by
    intro n
    have base : ∃ k, n ≤ k ∧ (f k = f n ∨ r (f k, f n)) ∧
        ∀ m, n ≤ m → r (f m, f n) → f m = f k ∨ r (f k, f m) := by
      by_cases hn : ∃ b, (∃ m, n ≤ m ∧ f m = b) ∧ r (b, f n)
      · obtain ⟨b, ⟨⟨k, hk, rfl⟩, hb⟩, hb'⟩ := h.least (f n) ⟨fun b => (∃ m, n ≤ m ∧ f m = b) ∧ r (b, f n), by fun_prop⟩
          (fun b hb => hb.2) hn
        exact ⟨k, hk, Or.inr hb, fun m hm hr => hb' (f m) ⟨⟨m, hm, rfl⟩, hr⟩⟩
      · exact ⟨n, le_rfl, Or.inl rfl, fun m hm hr => (hn ⟨f m, ⟨m, hm, rfl⟩, hr⟩).elim⟩
    obtain ⟨k, hk, h1, h2⟩ := base
    -- the predecessors of the least element
    have low : ∀ m, n ≤ m → r (f m, f k) → f m = f k ∨ r (f k, f m) := by
      intro m hm hr
      refine h2 m hm ?_
      rcases h1 with h1 | h1
      · rwa [h1] at hr
      · exact h.trans hr h1
    refine ⟨k, hk, Om.ind (p := fun m => n ≤ m → f m = f k ∨ r (f k, f m)) (by fun_prop) ?_ ?_⟩
    · intro h0
      rw [← le_antisymm h0 (Om.zero_le n)]
      exact h1.imp_left Eq.symm
    · intro m ih hm
      rcases le_iff_lt_or_eq.1 hm with hm' | rfl
      · have hm' := Om.lt_succ.1 hm'
        rcases hg _ _ (hadj m) with e | e
        · rcases ih hm' with h3 | h3
          · rw [h3] at e; exact Or.inr e
          · exact Or.inr (h.trans h3 e)
        · rcases ih hm' with h3 | h3
          · rw [h3] at e; exact low _ hm e
          · rcases h.chain e h3 with h4 | h4 | h4
            · exact Or.inl h4
            · exact low _ hm h4
            · exact Or.inr h4
      · exact h1.imp_left Eq.symm
  obtain ⟨k, hkd, hk⟩ := choice (M := N) (α := Om N) (β := Om N)
    (R := fun n k => n ≤ k ∧ ∀ m, n ≤ m → f m = f k ∨ r (f k, f m)) (by fun_prop) tail
  obtain ⟨s, hsd, -, hs⟩ := Om.rec_ex' (M := N) (α := Om N) Om.zero (F := fun _ x => Om.succ (k x)) (by fun_prop)
  refine h.wf ⟨⟨fun n => f (k (s n)), by fun_prop⟩, fun n => ?_⟩
  have h1 : k (s n) < k (s (Om.succ n)) := by
    have := (hk (s (Om.succ n))).1
    rw [hs] at this ⊢
    exact Om.succ_le.1 this
  rcases (hk (s n)).2 (k (s (Om.succ n))) ((hk (s n)).1.trans h1.le) with h2 | h2
  · exact (h1.ne' (hinj h2)).elim
  · exact h2

end

end Interna
