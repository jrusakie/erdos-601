import Interna.Base

/-!
# Sets covered by a given infinite set, bounded finite sets, and labels

`Cov N T s` says that `s` is covered by a map of the model defined on `T`, and `Bd N n s` says that `s` is covered by the first
`n` terms of a sequence of the model. The lemmas of this file are the cardinal arithmetic of the construction of parallel
antichains.
-/

namespace Interna.Paralelo
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {α β γ T K V : Type} [Cod N α] [Cod N β] [Cod N γ] [Cod N T] [Small N T]
  [Cod N K] [Small N K] [Cod N V] [Small N V]

/-! ## Covers -/

variable (N T) in
/-- `s` is covered by a map of the model defined on `T`. -/
def Cov (s : α → Prop) : Prop := ∃ e : Fn N T α, ∀ a, s a → ∃ t, e t = a

@[fun_prop] theorem Df.cov {s : γ → α → Prop} (hs : Df N (fun z : γ × α => s z.1 z.2)) : Df N (fun c => Cov N T (s c)) := by
  unfold Cov
  have : Df N (fun z : (γ × Fn N T α) × α => s z.1.1 z.2) :=
    hs.comp (f := fun z : (γ × Fn N T α) × α => (z.1.1, z.2)) (by fun_prop)
  fun_prop

namespace Cov
variable {s t : α → Prop}

omit [Small N T] in
theorem mono (h : Cov N T s) (hts : ∀ a, t a → s a) : Cov N T t := h.imp fun _ he a ha => he a (hts a ha)

theorem image (h : Cov N T s) {f : α → β} (hf : Df N f) : Cov N T (fun b => ∃ a, s a ∧ b = f a) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun t => f (e t), by fun_prop⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (he a ha).imp fun t ht => congrArg f ht

omit [Small N T] in
theorem empty [hne : Nonempty α] (h : ∀ a, ¬ s a) : Cov N T s :=
  ⟨⟨fun _ => hne.some, by fun_prop⟩, fun a ha => (h a ha).elim⟩

/-- A set that is mapped injectively onto a covered set is covered. -/
theorem of_inj [hne : Nonempty α] (hs : Df N s) {f : α → β} (hf : Df N f)
    (hi : ∀ a b, s a → s b → f a = f b → a = b) (h : Cov N T (fun b => ∃ a, s a ∧ b = f a)) : Cov N T s := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := T) (β := α) (R := fun t a => (∃ a, s a ∧ e t = f a) → s a ∧ e t = f a)
    (by fun_prop) fun t => by
      by_cases h : ∃ a, s a ∧ e t = f a
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  refine ⟨⟨g, hg⟩, fun a ha => ?_⟩
  obtain ⟨t, ht⟩ := he (f a) ⟨a, ha, rfl⟩
  have h1 := hg' t ⟨a, ha, ht⟩
  exact ⟨t, hi _ _ h1.1 ha (h1.2.symm.trans ht)⟩

/-- Countable unions. -/
theorem iUnion (hT : Sq N T) (ho : Emb N (Om N) T) {s : Om N → α → Prop} (hs : Df N (fun z : Om N × α => s z.1 z.2))
    (h : ∀ n, Cov N T (s n)) : Cov N T (fun a => ∃ n, s n a) := by
  have hne : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨E, hE, hE'⟩ := choice (M := N) (α := Om N) (β := Fn N T α) (R := fun n e => ∀ a, s n a → ∃ t, e t = a) (by
      have : Df N (fun z : (Om N × Fn N T α) × α => s z.1.1 z.2) :=
        hs.comp (f := fun z : (Om N × Fn N T α) × α => (z.1.1, z.2)) (by fun_prop)
      fun_prop) h
  have hneT := hT.ne
  obtain ⟨z, hz, hz'⟩ := hT.emb.surj
  obtain ⟨o, hod, ho'⟩ := ho.surj
  refine ⟨⟨fun t => E (o (z t).1) (z t).2, by fun_prop⟩, ?_⟩
  rintro a ⟨n, ha⟩
  obtain ⟨t, ht⟩ := hE' n a ha
  obtain ⟨u, hu⟩ := ho' n
  obtain ⟨w, hw⟩ := hz' (u, t)
  refine ⟨w, ?_⟩
  change E (o (z w).1) (z w).2 = a
  rw [hw]; change E (o u) t = a
  rw [hu, ht]

theorem union (hT : Sq N T) (ho : Emb N (Om N) T) (hs : Df N s) (ht : Df N t) (h : Cov N T s) (h' : Cov N T t) :
    Cov N T (fun a => s a ∨ t a) := by
  refine (iUnion hT ho (s := fun n a => (n = Om.zero ∧ s a) ∨ (¬ n = Om.zero ∧ t a)) (by fun_prop) fun n => ?_).mono ?_
  · by_cases hn : n = Om.zero
    · exact h.mono fun a ha => ha.elim And.right fun h => (h.1 hn).elim
    · exact h'.mono fun a ha => ha.elim (fun h => (hn h.1).elim) And.right
  · rintro a (ha | ha)
    · exact ⟨Om.zero, Or.inl ⟨rfl, ha⟩⟩
    · exact ⟨Om.succ Om.zero, Or.inr ⟨Om.succ_ne_zero _, ha⟩⟩

theorem of_ctb (ho : Emb N (Om N) T) (h : Ctb N s) : Cov N T s := by
  have hne : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨o, hod, ho'⟩ := ho.surj
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun t => e (o t), by fun_prop⟩, fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := he a ha
  obtain ⟨t, ht⟩ := ho' n
  exact ⟨t, by change e (o t) = a; rw [ht, hn]⟩

end Cov

/-! ## Finite sets of bounded size -/

/-- `s` is covered by the first `n` terms of a sequence of the model. -/
def Bd (N : Type) [SetModel N] {α : Type} [Cod N α] (n : Om N) (s : α → Prop) : Prop :=
  ∃ e : Fn N (Om N) α, ∀ a, s a → ∃ k, k < n ∧ e k = a

@[fun_prop] theorem Df.bd {n : γ → Om N} {s : γ → α → Prop} (hn : Df N n) (hs : Df N (fun z : γ × α => s z.1 z.2)) :
    Df N (fun c => Bd N (n c) (s c)) := by
  unfold Bd
  have : Df N (fun z : (γ × Fn N (Om N) α) × α => s z.1.1 z.2) :=
    hs.comp (f := fun z : (γ × Fn N (Om N) α) × α => (z.1.1, z.2)) (by fun_prop)
  fun_prop

namespace Bd
variable {s t : α → Prop} {n : Om N}

theorem mono (h : Bd N n s) (hts : ∀ a, t a → s a) : Bd N n t := h.imp fun _ he a ha => he a (hts a ha)

theorem image (h : Bd N n s) {f : α → β} (hf : Df N f) : Bd N n (fun b => ∃ a, s a ∧ b = f a) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨fun k => f (e k), by fun_prop⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (he a ha).imp fun k hk => ⟨hk.1, congrArg f hk.2⟩

/-- Without one of its elements the set is covered by one term less. -/
theorem remove (h : Bd N (Om.succ n) s) {a : α} (ha : s a) : Bd N n (fun b => s b ∧ ¬ b = a) := by
  classical
  obtain ⟨e, he⟩ := h
  obtain ⟨k, hk, hka⟩ := he a ha
  refine ⟨⟨fun j => if j = k then e n else e j, by fun_prop⟩, fun b hb => ?_⟩
  obtain ⟨j, hj, hjb⟩ := he b hb.1
  have hjk : j ≠ k := fun h => hb.2 (by rw [← hjb, h, hka])
  rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hj) with hj | rfl
  · exact ⟨j, hj, by change (if j = k then e n else e j) = b; rw [ite_eq_right hjk, hjb]⟩
  · refine ⟨k, lt_of_le_of_ne (Om.lt_succ.1 hk) hjk.symm, ?_⟩
    change (if k = k then e j else e k) = b
    rw [ite_eq_left rfl, hjb]

end Bd

/-- One more element. -/
theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro b (hb | rfl)
  · obtain ⟨k, hk, hkb⟩ := he b hb
    exact ⟨k, hk.trans (Om.lt_succ_self n), by
      change (if k = n then a else e k) = b; rw [ite_eq_right (ne_of_lt hk), hkb]⟩
  · exact ⟨n, Om.lt_succ_self n, by change (if n = n then b else e n) = b; rw [ite_eq_left rfl]⟩

/-- If the sets `F (x, ·)`, for `x` in a set `U` that is not covered, have at most `m` elements, then almost every label is
omitted by many of them. -/
theorem fin_labels [Nonempty K] (hT : Sq N T) (ho : Emb N (Om N) T) (m : Om N) :
    ∀ (U : Fn N V Prop) (F : Fn N (V × K) Prop), (∀ x, U x → Bd N m (fun i => F (x, i))) → ¬ Cov N T U →
      Fnt N (fun i => Cov N T (fun x => U x ∧ ¬ F (x, i))) := by
  refine Om.ind (p := fun m => ∀ (U : Fn N V Prop) (F : Fn N (V × K) Prop), (∀ x, U x → Bd N m (fun i => F (x, i))) →
    ¬ Cov N T U → Fnt N (fun i => Cov N T (fun x => U x ∧ ¬ F (x, i)))) (by fun_prop) ?_ ?_ m
  · intro U F hF hU
    refine Fnt.empty.mono fun i hi => hU (hi.mono fun x hx => ⟨hx, fun h => ?_⟩)
    obtain ⟨e, he⟩ := hF x hx
    obtain ⟨k, hk, _⟩ := he i h
    exact Om.not_lt_zero k hk
  · intro m ih U F hF hU
    by_cases hE : ∃ i, Cov N T (fun x => U x ∧ ¬ F (x, i))
    · obtain ⟨i₀, hi₀⟩ := hE
      let U' : Fn N V Prop := ⟨fun x => U x ∧ F (x, i₀), by fun_prop⟩
      let F' : Fn N (V × K) Prop := ⟨fun z => F z ∧ ¬ z.2 = i₀, by fun_prop⟩
      have h1 : ¬ Cov N T U' := fun h => hU ((Cov.union hT ho (by fun_prop) (by fun_prop) h hi₀).mono fun x hx => by
        by_cases hx' : F (x, i₀)
        · exact Or.inl ⟨hx, hx'⟩
        · exact Or.inr ⟨hx, hx'⟩)
      have h2 := ih U' F' (fun x hx => (hF x hx.1).remove hx.2) h1
      refine (fnt_insert h2 i₀).mono fun i hi => ?_
      by_cases hii : i = i₀
      · exact Or.inr hii
      · exact Or.inl (hi.mono fun x hx => ⟨hx.1.1, fun h => hx.2 ⟨h, hii⟩⟩)
    · exact Fnt.empty.mono fun i hi => hE ⟨i, hi⟩

/-! ## The depth of an element of a normal order -/

/-- The number of predecessors. -/
theorem exists_depth {r : Fn N (V × V) Prop} [LinearOrder V] [IWO N V] (hr : NO r) :
    ∃ d : Fn N V (Om N), (∀ x, Bd N (d x) (fun y => r (y, x))) ∧ ∀ x y, r (y, x) → d y < d x := by
  obtain ⟨d, hd, hd'⟩ := choice (M := N) (α := V) (β := Om N)
    (R := fun x n => Bd N n (fun y => r (y, x)) ∧ ∀ m, Bd N m (fun y => r (y, x)) → n ≤ m) (by fun_prop) fun x => by
      obtain ⟨n, hn⟩ := hr.fin x
      exact IWO.min (M := N) (p := fun n => Bd N n (fun y => r (y, x))) (by fun_prop) ⟨n, hn⟩
  refine ⟨⟨d, hd⟩, fun x => (hd' x).1, fun x y hxy => ?_⟩
  change d y < d x
  have h1 := (hd' x).1
  rcases Om.cases (d x) with h | ⟨m, h⟩
  · rw [h] at h1
    obtain ⟨e, he⟩ := h1
    obtain ⟨k, hk, _⟩ := he y hxy
    exact (Om.not_lt_zero k hk).elim
  · rw [h] at h1 ⊢
    refine lt_of_le_of_lt ((hd' y).2 m ((h1.remove hxy).mono fun z hz => ⟨hr.trans hz hxy, ?_⟩)) (Om.lt_succ_self m)
    rintro rfl; exact hr.irrefl _ hz

/-! ## The recursion -/

/-- A choice of least labels along a well-order `lt`. The value `f x` is the least `t` such that `h t` is different from `h (f y)`
for `r (y, x)` and `t` is different from `f y` for `q (y, x)`. -/
theorem exists_least_labels {lt : V → V → Prop} (hlt : WO N lt) [Nonempty K] [LinearOrder K] [IWO N K] {r q : Fn N (V × V) Prop}
    (hr : ∀ x y, r (y, x) → lt y x) (hq : ∀ x y, q (y, x) → lt y x) (h : Fn N K K)
    (hex : ∀ x (G : Fn N V K), ∃ t, (∀ y, r (y, x) → h t ≠ h (G y)) ∧ ∀ y, q (y, x) → t ≠ G y) :
    ∃ f : Fn N V K, ∀ x, ((∀ y, r (y, x) → h (f x) ≠ h (f y)) ∧ ∀ y, q (y, x) → f x ≠ f y) ∧
      ∀ t, (∀ y, r (y, x) → h t ≠ h (f y)) → (∀ y, q (y, x) → t ≠ f y) → f x ≤ t := by
  classical
  obtain ⟨H, hH, hH'⟩ := choice (M := N) (α := V × Fn N V K) (β := K)
    (R := fun z t => ((∀ y, r (y, z.1) → ¬ h t = h (z.2 y)) ∧ ∀ y, q (y, z.1) → ¬ t = z.2 y) ∧
      ∀ t', ((∀ y, r (y, z.1) → ¬ h t' = h (z.2 y)) ∧ ∀ y, q (y, z.1) → ¬ t' = z.2 y) → t ≤ t') (by fun_prop) fun z =>
      IWO.min (M := N) (p := fun t => (∀ y, r (y, z.1) → ¬ h t = h (z.2 y)) ∧ ∀ y, q (y, z.1) → ¬ t = z.2 y) (by fun_prop)
        (hex z.1 z.2)
  obtain ⟨f, hf, h1⟩ := hlt.rec_ex (Classical.arbitrary K) (H := fun x G => H (x, G)) (by fun_prop)
  refine ⟨⟨f, hf⟩, fun x => ?_⟩
  obtain ⟨hc, e⟩ := h1 x
  have e2 : ∀ y, lt y x → cut lt (Classical.arbitrary K) x f y = f y := fun y hy => by unfold cut; simp [hy]
  have h2 := hH' (x, ⟨cut lt (Classical.arbitrary K) x f, hc⟩)
  have h3 : ∀ y, r (y, x) → cut lt (Classical.arbitrary K) x f y = f y := fun y hy => e2 y (hr x y hy)
  have h4 : ∀ y, q (y, x) → cut lt (Classical.arbitrary K) x f y = f y := fun y hy => e2 y (hq x y hy)
  change ((∀ y, r (y, x) → h (f x) ≠ h (f y)) ∧ ∀ y, q (y, x) → f x ≠ f y) ∧ ∀ t, _ → _ → f x ≤ t
  rw [e]
  refine ⟨⟨fun y hy => ?_, fun y hy => ?_⟩, fun t ht ht' => h2.2 t ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · rw [← h3 y hy]; exact h2.1.1 y hy
  · rw [← h4 y hy]; exact h2.1.2 y hy
  · change ¬ h t = h (cut lt (Classical.arbitrary K) x f y); rw [h3 y hy]; exact ht y hy
  · change ¬ t = cut lt (Classical.arbitrary K) x f y; rw [h4 y hy]; exact ht' y hy

end
end Interna.Paralelo
