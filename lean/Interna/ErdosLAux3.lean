import Interna.ErdosLAux

/-!
# A combinatorial lemma on finite sets of natural numbers

Let `c` be a property of finite sets of natural numbers. Suppose that `c (J ∪ (b + I))` and `c (J ∪ (b + 1 + I))` are equivalent whenever all the
elements of `J` are less than `b`. Then `c s` depends only on the number of elements of `s`: the gaps in `s` can be closed one after the other,
from the left to the right, until an initial segment is reached.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T]

/-! ### Sets with the same number of elements -/

omit [Small N T] in
theorem eqn_refl (s : Fn N T Prop) : Eqn N s s := ⟨⟨fun x => x, by fun_prop⟩, fun _ h => h, fun _ _ _ _ h => h, fun y h => ⟨y, h, rfl⟩⟩

theorem eqn_symm {s t : Fn N T Prop} (h : Eqn N s t) : Eqn N t s := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := T) (β := T) (R := fun y x => t y → s x ∧ f x = y) (by fun_prop) fun y => by
    by_cases hy : t y
    · exact (h3 y hy).imp fun x hx _ => hx
    · exact ⟨y, fun h => (hy h).elim⟩
  refine ⟨⟨g, hg⟩, fun y hy => (hg' y hy).1, fun x y hx hy e => ?_, fun x hx => ⟨f x, h1 x hx, ?_⟩⟩
  · have e : g x = g y := e
    rw [← (hg' x hx).2, e, (hg' y hy).2]
  · have h4 := hg' (f x) (h1 x hx)
    exact h2 _ _ h4.1 hx h4.2

theorem eqn_trans {s t u : Fn N T Prop} (h : Eqn N s t) (h' : Eqn N t u) : Eqn N s u := by
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨g, k1, k2, k3⟩ := h'
  refine ⟨⟨fun x => g (f x), by fun_prop⟩, fun x hx => k1 _ (h1 x hx), fun x y hx hy e => h2 x y hx hy (k2 _ _ (h1 x hx) (h1 y hy) e),
    fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := k3 z hz
  obtain ⟨x, hx, rfl⟩ := h3 y hy
  exact ⟨x, hx, rfl⟩

/-- One more element on each side. -/
theorem eqn_add {s t s' t' : Fn N T Prop} (h : Eqn N s t) {a b : T} (ha : ¬ s a) (hb : ¬ t b) (hs : ∀ x, s' x ↔ s x ∨ x = a)
    (ht : ∀ x, t' x ↔ t x ∨ x = b) : Eqn N s' t' := by
  classical
  obtain ⟨f, h1, h2, h3⟩ := h
  have e1 : ∀ x, s x → (if x = a then b else f x) = f x := fun x hx => ite_eq_right fun h : x = a => ha (h ▸ hx)
  have e2 : (if a = a then b else f a) = b := ite_eq_left rfl
  refine ⟨⟨fun x => if x = a then b else f x, by fun_prop⟩, fun x hx => ?_, fun x y hx hy e => ?_, fun y hy => ?_⟩
  · change t' (if x = a then b else f x)
    rcases (hs x).1 hx with hx | rfl
    · rw [e1 x hx]; exact (ht _).2 (Or.inl (h1 x hx))
    · rw [e2]; exact (ht _).2 (Or.inr rfl)
  · have e : (if x = a then b else f x) = (if y = a then b else f y) := e
    rcases (hs x).1 hx with hx | rfl <;> rcases (hs y).1 hy with hy | rfl
    · rw [e1 x hx, e1 y hy] at e; exact h2 x y hx hy e
    · rw [e1 x hx, e2] at e; exact (hb (e ▸ h1 x hx)).elim
    · rw [e1 y hy, e2] at e; exact (hb (e ▸ h1 y hy)).elim
    · rfl
  · rcases (ht y).1 hy with hy | rfl
    · obtain ⟨x, hx, rfl⟩ := h3 y hy
      exact ⟨x, (hs x).2 (Or.inl hx), e1 x hx⟩
    · exact ⟨a, (hs a).2 (Or.inr rfl), e2⟩

/-- The numbers less than `n`. -/
def seg (n : Om N) : Fn N (Om N) Prop := ⟨fun k => k < n, by fun_prop⟩

/-- Two different initial segments do not have the same number of elements. -/
theorem seg_inj : ∀ n m : Om N, Eqn N (seg n) (seg m) → n = m := by
  classical
  refine Om.ind (p := fun n => ∀ m : Om N, Eqn N (seg n) (seg m) → n = m) (by
    have h1 : Df N (fun n : Om N => seg n) := Df.lam (by fun_prop) _
    unfold Eqn; fun_prop) ?_ ?_
  · rintro m ⟨f, h1, h2, h3⟩
    rcases Om.cases m with rfl | ⟨m, rfl⟩
    · rfl
    · obtain ⟨x, hx, _⟩ := h3 m (Om.lt_succ_self m)
      exact (Om.not_lt_zero x hx).elim
  · rintro n ih m ⟨f, h1, h2, h3⟩
    rcases Om.cases m with rfl | ⟨m, rfl⟩
    · exact (Om.not_lt_zero _ (h1 n (Om.lt_succ_self n))).elim
    have hn : f n ≤ m := Om.lt_succ.1 (h1 n (Om.lt_succ_self n))
    refine congrArg Om.succ (ih m ⟨⟨fun x => if f x = m then f n else f x, by fun_prop⟩, fun x hx => ?_, fun x y hx hy e => ?_,
      fun y hy => ?_⟩)
    · have hx : x < n := hx
      change (if f x = m then f n else f x) < m
      have h4 : f x ≤ m := Om.lt_succ.1 (h1 x (hx.trans (Om.lt_succ_self n)))
      split_ifs with h5
      · refine lt_of_le_of_ne hn fun h6 => ?_
        exact absurd (h2 x n (hx.trans (Om.lt_succ_self n)) (Om.lt_succ_self n) (h5.trans h6.symm)) hx.ne
      · exact lt_of_le_of_ne h4 h5
    · have hx : x < n := hx
      have hy : y < n := hy
      have hx' := hx.trans (Om.lt_succ_self n)
      have hy' := hy.trans (Om.lt_succ_self n)
      have e : (if f x = m then f n else f x) = (if f y = m then f n else f y) := e
      split_ifs at e with h4 h5 h5
      · exact h2 x y hx' hy' (h4.trans h5.symm)
      · exact absurd (h2 _ _ (Om.lt_succ_self n) hy' e) hy.ne'
      · exact absurd (h2 _ _ hx' (Om.lt_succ_self n) e) hx.ne
      · exact h2 x y hx' hy' e
    · have hy : y < m := hy
      obtain ⟨x, hx, rfl⟩ := h3 y (hy.trans (Om.lt_succ_self m))
      rcases lt_or_eq_of_le (Om.lt_succ.1 hx) with hx | rfl
      · exact ⟨x, hx, ite_eq_right hy.ne⟩
      · obtain ⟨x', hx', e⟩ := h3 m (Om.lt_succ_self m)
        rcases lt_or_eq_of_le (Om.lt_succ.1 hx') with hx' | rfl
        · exact ⟨x', hx', ite_eq_left e⟩
        · exact absurd e hy.ne

/-- A finite set of natural numbers is bounded. -/
theorem fnt_lt (s : Fn N (Om N) Prop) (h : Fnt N s) : ∃ b, ∀ k, s k → k < b := by
  refine Fnt.ind (Q := fun s : Fn N (Om N) Prop => ∃ b, ∀ k, s k → k < b) (by fun_prop) ?_ ?_ s h
  · intro s h; exact ⟨Om.zero, fun a ha => (h a ha).elim⟩
  · rintro s t c ⟨b, hb⟩ ht
    refine ⟨max b (Om.succ c), fun a ha => ?_⟩
    rcases (ht a).1 ha with ha | rfl
    · exact (hb a ha).trans_le (le_max_left _ _)
    · exact (Om.lt_succ_self a).trans_le (le_max_right _ _)

/-! ### Closing the gaps -/

/-- Addition of natural numbers. -/
theorem exists_add : ∃ ad : Om N → Om N → Om N, Df N (fun z : Om N × Om N => ad z.1 z.2) ∧ (∀ k, ad Om.zero k = k) ∧
    (∀ b k, ad (Om.succ b) k = Om.succ (ad b k)) ∧ (∀ b, ad b Om.zero = b) ∧ ∀ b k, ad b (Om.succ k) = Om.succ (ad b k) := by
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex (M := N) (γ := Om N) (α := Om N) (x₀ := fun k => k) (F := fun _ _ y => Om.succ y)
    (by fun_prop) (by fun_prop)
  have h1 : Df N (fun z : Om N × Om N => g z.2 z.1) := hg.comp (f := fun z : Om N × Om N => (z.2, z.1)) (by fun_prop)
  refine ⟨fun b k => g k b, h1, g0, fun b k => gs k b, ?_, ?_⟩
  · have h2 : Df N (fun b => g Om.zero b) := hg.sec _
    exact Om.ind (p := fun b => g Om.zero b = b) (by fun_prop) (g0 _) fun b ih => by rw [gs, ih]
  · intro b k
    have h2 : Df N (fun b => g (Om.succ k) b) := hg.sec _
    have h3 : Df N (fun b => g k b) := hg.sec _
    exact Om.ind (p := fun b => g (Om.succ k) b = Om.succ (g k b)) (by fun_prop) (by rw [g0, g0]) (fun b ih => by rw [gs, gs, ih]) b

/-- The union of `J` and `b + I`. -/
def uj (ad : Om N → Om N → Om N) (h : Df N (fun z : Om N × Om N => ad z.1 z.2)) (J I : Fn N (Om N) Prop) (b : Om N) : Fn N (Om N) Prop :=
  ⟨fun k => J k ∨ ∃ i, I i ∧ k = ad b i, by have := h.sec b; fun_prop⟩

section
variable {ad : Om N → Om N → Om N} (h : Df N (fun z : Om N × Om N => ad z.1 z.2))

theorem df_uj {γ : Type} [Cod N γ] {J I : γ → Fn N (Om N) Prop} {b : γ → Om N} (hJ : Df N J) (hI : Df N I) (hb : Df N b) :
    Df N (fun c => uj ad h (J c) (I c) (b c)) := by
  refine Df.lam (γ := γ) (h := fun c k => J c k ∨ ∃ i, I c i ∧ k = ad (b c) i) ?_ _
  have : Df N (fun z : (γ × Om N) × Om N => ad (b z.1.1) z.2) :=
    h.comp (f := fun z : (γ × Om N) × Om N => (b z.1.1, z.2)) (by fun_prop)
  fun_prop

/-- **The combinatorial lemma.** -/
theorem homog (h0 : ∀ b, ad b Om.zero = b) (hs : ∀ b k, ad (Om.succ b) k = Om.succ (ad b k))
    (hs' : ∀ b k, ad b (Om.succ k) = Om.succ (ad b k)) {c : Fn N (Om N) Prop → Prop} (hc : Df N c)
    (hsh : ∀ (b : Om N) (J I : Fn N (Om N) Prop), (∀ k, J k → k < b) → Fnt N I → (c (uj ad h J I b) ↔ c (uj ad h J I (Om.succ b))))
    (s t : Fn N (Om N) Prop) (hsf : Fnt N s) (htf : Fnt N t) (hst : Eqn N s t) : c s ↔ c t := by
  have hseg : Df N (fun n : Om N => seg n) := Df.lam (by fun_prop) _
  -- the set `{0} ∪ (1 + I)`
  let cons : Fn N (Om N) Prop → Fn N (Om N) Prop := fun I => ⟨fun k => k = Om.zero ∨ ∃ i, I i ∧ k = Om.succ i, by fun_prop⟩
  have consf : ∀ I : Fn N (Om N) Prop, Fnt N I → Fnt N (cons I) := fun I hI =>
    (fnt_ins (hI.image (f := fun i => Om.succ i) (by fun_prop)) Om.zero).mono fun k hk => hk.symm
  have ucons : ∀ (J J' I : Fn N (Om N) Prop) b, (∀ k, J k ↔ J' k ∨ k = b) → uj ad h J I (Om.succ b) = uj ad h J' (cons I) b := by
    intro J J' I b hJ
    refine Fn.ext' fun k => propext ⟨?_, ?_⟩
    · rintro (hk | ⟨i, hi, rfl⟩)
      · rcases (hJ k).1 hk with hk | rfl
        · exact Or.inl hk
        · exact Or.inr ⟨Om.zero, Or.inl rfl, (h0 k).symm⟩
      · exact Or.inr ⟨Om.succ i, Or.inr ⟨i, hi, rfl⟩, by rw [hs, hs']⟩
    · rintro (hk | ⟨_, rfl | ⟨i, hi, rfl⟩, rfl⟩)
      · exact Or.inl ((hJ k).2 (Or.inl hk))
      · exact Or.inl ((hJ _).2 (Or.inr (h0 b)))
      · exact Or.inr ⟨i, hi, by rw [hs, hs']⟩
  have key : ∀ (b : Om N) (J : Fn N (Om N) Prop), (∀ k, J k → k < b) → ∃ n, Eqn N J (seg n) ∧ ∀ I : Fn N (Om N) Prop, Fnt N I →
      (c (uj ad h J I b) ↔ c (uj ad h (seg n) I n)) := by
    refine Om.ind (p := fun b => ∀ J : Fn N (Om N) Prop, (∀ k, J k → k < b) → ∃ n, Eqn N J (seg n) ∧ ∀ I : Fn N (Om N) Prop, Fnt N I →
      (c (uj ad h J I b) ↔ c (uj ad h (seg n) I n))) (by
        have h1 : Df N (fun z : ((Om N × Fn N (Om N) Prop) × Om N) × Fn N (Om N) Prop => uj ad h z.1.1.2 z.2 z.1.1.1) :=
          df_uj h (by fun_prop) (by fun_prop) (by fun_prop)
        have h2 : Df N (fun z : ((Om N × Fn N (Om N) Prop) × Om N) × Fn N (Om N) Prop => uj ad h (seg z.1.2) z.2 z.1.2) :=
          df_uj h (by fun_prop) (by fun_prop) (by fun_prop)
        unfold Eqn; fun_prop) ?_ ?_
    · intro J hJ
      have e : J = seg Om.zero := Fn.ext' fun k => propext ⟨hJ k, fun hk => (Om.not_lt_zero k hk).elim⟩
      exact ⟨Om.zero, by rw [e]; exact eqn_refl _, fun I _ => by rw [e]⟩
    · intro b ih J hJ
      by_cases hb : J b
      · let J' : Fn N (Om N) Prop := ⟨fun k => J k ∧ k < b, by fun_prop⟩
        obtain ⟨n, h1, h2⟩ := ih J' fun k hk => hk.2
        have hJJ : ∀ k, J k ↔ J' k ∨ k = b := fun k => ⟨fun hk => (lt_or_eq_of_le (Om.lt_succ.1 (hJ k hk))).imp (fun h => ⟨hk, h⟩) id,
          fun hk => hk.elim And.left fun e => e ▸ hb⟩
        have hsg : ∀ k, seg (Om.succ n) k ↔ seg n k ∨ k = n := fun k => Om.lt_succ.trans le_iff_lt_or_eq
        refine ⟨Om.succ n, eqn_add h1 (fun h => lt_irrefl b h.2) (fun h => lt_irrefl n h) hJJ hsg, fun I hI => ?_⟩
        rw [ucons J J' I b hJJ, ucons (seg (Om.succ n)) (seg n) I n hsg]
        exact h2 _ (consf I hI)
      · have hJ' : ∀ k, J k → k < b := fun k hk => lt_of_le_of_ne (Om.lt_succ.1 (hJ k hk)) fun e => hb (e ▸ hk)
        obtain ⟨n, h1, h2⟩ := ih J hJ'
        exact ⟨n, h1, fun I hI => (hsh b J I hJ' hI).symm.trans (h2 I hI)⟩
  let o : Fn N (Om N) Prop := ⟨fun _ => False, by fun_prop⟩
  have uo : ∀ J b, uj ad h J o b = J := fun J b => Fn.ext' fun k => propext ⟨fun hk => hk.elim id fun ⟨_, hi, _⟩ => hi.elim, Or.inl⟩
  have fin : ∀ s : Fn N (Om N) Prop, Fnt N s → ∃ n, Eqn N s (seg n) ∧ (c s ↔ c (seg n)) := by
    intro s hsf
    obtain ⟨b, hb⟩ := fnt_lt s hsf
    obtain ⟨n, h1, h2⟩ := key b s hb
    have : Nonempty (Om N) := ⟨Om.zero⟩
    have h3 := h2 o Fnt.empty
    rw [uo, uo] at h3
    exact ⟨n, h1, h3⟩
  obtain ⟨n, h1, h2⟩ := fin s hsf
  obtain ⟨m, h3, h4⟩ := fin t htf
  have e := seg_inj n m (eqn_trans (eqn_symm h1) (eqn_trans hst h3))
  rw [h2, h4, e]

end
end
end Interna.ErdosL
