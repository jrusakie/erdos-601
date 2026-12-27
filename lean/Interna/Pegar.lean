import Interna.PegarAux2

/-!
# Finite sums: from indecomposable types to all limit types
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]

namespace Pegar

/-- For each sequence of pairwise disjoint sets, all but finitely many of them can be removed from `X`, one at a time, without
a change of the order type. -/
def Thin (X : Fn N V Prop) : Prop :=
  ∀ Y : Fn N (Om N × V) Prop, (∀ i j x, Y (i, x) → Y (j, x) → i = j) → ∃ n, ∀ j, n < j → Into X (sdif X (sect Y j))

theorem df_thin {γ : Type} [Cod N γ] {F : γ → Fn N V Prop} (hF : Df N F) : Df N (fun c => Thin (F c)) := by
  have h : Df N (fun z : ((γ × Fn N (Om N × V) Prop) × Om N) × Om N => sdif (F z.1.1.1) (sect z.1.1.2 z.2)) := by
    unfold sdif sect; exact Df.lam (by fun_prop) _
  unfold Thin; fun_prop

theorem df_good {γ : Type} [Cod N γ] {F : γ → Fn N V Prop} (r : Fn N (V × V) Prop) (hF : Df N F) :
    Df N (fun c => Good r (F c)) := by
  unfold Good Anti; fun_prop

omit [IWO N V] in
/-- At most one of the sets has the property that its removal changes an indecomposable type. -/
theorem thin_of_ind {X : Fn N V Prop} (hX : Ind X) : Thin X := by
  intro Y hY
  by_cases h : ∃ n, ¬ Into X (sdif X (sect Y n))
  · obtain ⟨n, hn⟩ := h
    refine ⟨n, fun j hj => trans ((hX.2 (sect Y n)).resolve_right hn) (of_sub fun x hx => ⟨hx.1, fun h => ?_⟩)⟩
    exact hj.ne (hY _ _ _ hx.2 h)
  · push Not at h
    exact ⟨Om.zero, fun j _ => h j⟩

/-- Two increasing maps on consecutive parts of `X` give an increasing map on `X`. -/
theorem glue {X Y Z T : Fn N V Prop} {a : V} (h1 : Into (lo X a) Y) (h2 : Into (hi X a) Z) (hY : ∀ y, Y y → T y ∧ y < a)
    (hZ : ∀ z, Z z → T z ∧ a ≤ z) : Into X T := by
  classical
  obtain ⟨f, hf, hf'⟩ := h1
  obtain ⟨g, hg, hg'⟩ := h2
  refine ⟨⟨fun x => if x < a then f x else g x, by fun_prop⟩, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · change T (if x < a then f x else g x)
    split_ifs with h
    · exact (hY _ (hf x ⟨hx, h⟩)).1
    · exact (hZ _ (hg x ⟨hx, not_lt.1 h⟩)).1
  · change (if x < a then f x else g x) < if y < a then f y else g y
    split_ifs with h h' h'
    · exact hf' x y ⟨hx, h⟩ ⟨hy, h'⟩ hxy
    · exact (hY _ (hf x ⟨hx, h⟩)).2.trans_le (hZ _ (hg y ⟨hy, not_lt.1 h'⟩)).2
    · exact (h (hxy.trans h')).elim
    · exact hg' x y ⟨hx, not_lt.1 h⟩ ⟨hy, not_lt.1 h'⟩ hxy

/-- Two antichains contain antichains of the same order types such that no element of the second is below an element of the
first: the predecessors of an element form a chain, so they meet at most one of the parts of the second antichain. -/
theorem separate {r : Fn N (V × V) Prop} (hr : NO r) {U T A B : Fn N V Prop} (hU : Thin U) (hT : Lim T) (hB : Anti r B)
    (hUA : Into U A) (hTB : Into T B) :
    ∃ A' B' : Fn N V Prop, (∀ x, A' x → A x) ∧ (∀ x, B' x → B x) ∧ Into U A' ∧ Into T B' ∧
      ∀ a b, A' a → B' b → ¬ r (b, a) := by
  obtain ⟨f, hf, hf'⟩ := hUA
  obtain ⟨g, hg, hg'⟩ := hTB
  obtain ⟨P, P1, P2, P3⟩ := pieces hT
  have ginj : ∀ x y, T x → T y → g x = g y → x = y := fun x y hx hy h => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (hg' x y hx hy h1).ne
    · exact h1
    · exact absurd h (hg' y x hy hx h1).ne'
  obtain ⟨n, hn⟩ := hU ⟨fun z => ∃ t, P (z.1, t) ∧ r (g t, f z.2), by fun_prop⟩ (by
    rintro i j x ⟨t, ht, h⟩ ⟨t', ht', h'⟩
    have h : r (g t, f x) := h
    have h' : r (g t', f x) := h'
    have e : g t = g t' := by
      rcases hr.chain h h' with h1 | h1 | h1
      · exact h1
      · exact (hB _ _ (hg t (P2 _ _ ht)) (hg t' (P2 _ _ ht')) h1).elim
      · exact (hB _ _ (hg t' (P2 _ _ ht')) (hg t (P2 _ _ ht)) h1).elim
    have ht' : P (j, t') := ht'
    rw [← ginj _ _ (P2 _ _ ht) (P2 _ _ ht') e] at ht'
    exact P1 _ _ _ ht ht')
  let j : Om N := Om.succ n
  refine ⟨⟨fun a => A a ∧ ¬ ∃ t, P (j, t) ∧ r (g t, a), by fun_prop⟩, ⟨fun b => ∃ t, P (j, t) ∧ g t = b, by fun_prop⟩,
    fun x hx => hx.1, ?_, trans (hn j (Om.lt_succ_self n)) ⟨f, fun x hx => ⟨hf x hx.1, hx.2⟩, fun x y hx hy => hf' x y hx.1 hy.1⟩,
    trans (P3 j) ⟨g, fun x hx => ⟨x, hx, rfl⟩, fun x y hx hy => hg' x y (P2 _ _ hx) (P2 _ _ hy)⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hg t (P2 _ _ ht)
  · rintro a _ ha ⟨t, ht, rfl⟩ h
    exact ha.2 ⟨t, ht, h⟩

/-- The induction step: the properties of `X` follow from the properties of its proper initial segments. -/
theorem step {r : Fn N (V × V) Prop} (hr : NO r) (h : ∀ X, Ind X → Good r X) {X : Fn N V Prop} (hX : Lim X)
    (ih : ∀ a, X a → Lim (lo X a) → Good r (lo X a) ∧ Thin (lo X a)) : Good r X ∧ Thin X := by
  obtain ⟨a, ha, hW, hV⟩ := exists_tail hX
  rcases hV with hV | hV
  · have e : hi X a = X := Fn.ext' fun x => propext ⟨fun h => h.1, fun h => ⟨h, hV x h⟩⟩
    rw [e] at hW
    exact ⟨h X hW, thin_of_ind hW⟩
  obtain ⟨⟨A, hA, hA', hVA⟩, hVt⟩ := ih a ha hV
  obtain ⟨B, hB, hB', hWB⟩ := h _ hW
  have hWt := thin_of_ind hW
  constructor
  · obtain ⟨A₁, B₁, a1, b1, hVA₁, hWB₁, h1⟩ := separate hr hVt hW.1 hB' hVA hWB
    obtain ⟨B₂, A₂, b2, a2, hWB₂, hVA₂, h2⟩ := separate hr hWt hV (fun x y hx hy => hA' x y (a1 x hx) (a1 y hy)) hWB₁ hVA₁
    refine ⟨⟨fun x => A₂ x ∨ B₂ x, by fun_prop⟩, ?_, ?_, glue hVA₂ hWB₂ (fun y hy => ⟨Or.inl hy, (hA y (a1 y (a2 y hy))).2⟩)
      fun y hy => ⟨Or.inr hy, (hB y (b1 y (b2 y hy))).2⟩⟩
    · rintro x (hx | hx)
      · exact (hA x (a1 x (a2 x hx))).1
      · exact (hB x (b1 x (b2 x hx))).1
    · rintro x y (hx | hx) (hy | hy)
      · exact hA' x y (a1 x (a2 x hx)) (a1 y (a2 y hy))
      · exact h2 y x hy hx
      · exact h1 y x (a2 y hy) (b2 x hx)
      · exact hB' x y (b1 x (b2 x hx)) (b1 y (b2 y hy))
  · intro Y hY
    obtain ⟨n, hn⟩ := hVt Y hY
    obtain ⟨m, hm⟩ := hWt Y hY
    refine ⟨max n m, fun j hj => glue (hn j ((le_max_left _ _).trans_lt hj)) (hm j ((le_max_right _ _).trans_lt hj))
      (fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩) fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

end Pegar

/-- If every subset of indecomposable type contains an antichain of the same type, then so does every subset of limit type. -/
theorem good_of_ind {r : Fn N (V × V) Prop} (hr : NO r) (h : ∀ X, Ind X → Good r X) {X : Fn N V Prop} (hX : Lim X) :
    Good r X := by
  refine (Pegar.step hr h hX fun a _ => ?_).1
  have h1 : Df N (fun a => Good r (Pegar.lo X a)) := Pegar.df_good r (by fun_prop)
  have h2 : Df N (fun a => Pegar.Thin (Pegar.lo X a)) := Pegar.df_thin (by fun_prop)
  refine IWO.ind (M := N) (p := fun a => Lim (Pegar.lo X a) → Good r (Pegar.lo X a) ∧ Pegar.Thin (Pegar.lo X a))
    (by fun_prop) (fun a ih ha => Pegar.step hr h ha fun b hb hl => ?_) a
  have e : Pegar.lo (Pegar.lo X a) b = Pegar.lo X b :=
    Fn.ext' fun x => propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hb.2⟩, h.2⟩⟩
  rw [e] at hl ⊢
  exact ih b hb.2 hl

end

end Interna
