import Interna.Base
import Puente.Envolvente

/-!
# Hulls in a well-ordered set with a relation

`D` is a small well-ordered set of the model with a relation `E`. For one formula, a countable set `P` and a relation `Q` with
countable sections there is a definable operator that assigns to each subset `S` of `D` a set `Hl S`. The set `Hl S` contains `S` and
`P`, it contains the least witnesses of the existential subformulas, and it is closed under `Q`. Every element of `Hl S` belongs to
`Hl s` for some finite subset `s` of `S`, and `Hl s` is countable for finite `s`.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-! ### Finite sets -/

section
variable {α : Type} [Cod N α]

/-- A finite set stays finite when a point is added. -/
theorem fnt_ins {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k < n then e k else a, by fun_prop⟩, fun b hb => ?_⟩
  rcases hb with hb | rfl
  · obtain ⟨k, hk, hkb⟩ := he b hb
    refine ⟨k, hk.trans (Om.lt_succ_self n), ?_⟩
    change (if k < n then e k else a) = b
    rw [ite_eq_left hk, hkb]
  · refine ⟨n, Om.lt_succ_self n, ?_⟩
    change (if n < n then e n else b) = b
    rw [ite_eq_right (lt_irrefl n)]

theorem fnt_single (a : α) : Fnt N (fun b : α => b = a) :=
  ⟨Om.succ Om.zero, ⟨fun _ => a, by fun_prop⟩, fun _ hb => ⟨Om.zero, Om.lt_succ_self _, hb.symm⟩⟩

/-- The union of two finite sets. -/
theorem fnt_union [Small N α] {s : α → Prop} (hsd : Df N s) (hs : Fnt N s) {t : α → Prop} (htd : Df N t) (ht : Fnt N t) :
    Fnt N (fun a => s a ∨ t a) := by
  refine Fnt.ind (M := N) (Q := fun t : Fn N α Prop => Fnt N (fun a => s a ∨ t a)) (by fun_prop) ?_ ?_ ⟨t, htd⟩ ht
  · intro t h0; exact hs.mono fun a ha => ha.resolve_right (h0 a)
  · intro t t' a ih h
    refine (fnt_ins ih a).mono fun b hb => ?_
    rcases hb with hb | hb
    · exact Or.inl (Or.inl hb)
    · exact ((h b).1 hb).imp Or.inr id

/-- A set that is mapped injectively into a finite set is finite. -/
theorem fnt_pre {β : Type} [Cod N β] [Small N β] [hne : Nonempty α] {f : α → β} (hf : Df N f)
    (hi : Function.Injective f) {s : α → Prop} {t : β → Prop} (ht : Fnt N t) (h : ∀ a, s a → t (f a)) : Fnt N s := by
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := β) (β := α) (R := fun b a => (∃ a', f a' = b) → f a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', f a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  exact (ht.image hg).mono fun a ha => ⟨f a, h a ha, (hi (hg' (f a) ⟨a, rfl⟩)).symm⟩

end

variable {D : Type} [Cod N D] [Small N D] [LinearOrder D] [IWO N D] {E : D → D → Prop}

/-! ### Monotonicity and finite character of the witnesses -/

omit [Cod N D] [Small N D] [IWO N D] in
theorem sk_mono {S S' : D → Prop} (h : ∀ x, S x → S' x) : ∀ {n : ℕ} (φ : Fml n) (x : D), Sk E φ S x → Sk E φ S' x := by
  intro n φ
  induction φ with
  | lt | mem | eq => exact fun _ h => h
  | neg φ ih => exact ih
  | and φ ψ h1 h2 => exact fun x hx => hx.imp (h1 x) (h2 x)
  | ex ψ ih => exact fun x hx => hx.imp (ih x) fun ⟨v, hv, hx⟩ => ⟨v, hv.mono h, hx⟩

omit [LinearOrder D] [IWO N D] in
theorem tin_fin [Nonempty D] {S : D → Prop} : ∀ {n : ℕ} {v : Tp D n}, v.In S →
    ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ v.In s
  | 0, _, _ => ⟨⟨fun _ => False, by fun_prop⟩, Fnt.empty, fun _ h => h.elim, trivial⟩
  | n + 1, v, hv => by
    obtain ⟨s, h1, h2, h3⟩ := tin_fin (n := n) hv.1
    refine ⟨⟨fun x => s x ∨ x = v.2, by fun_prop⟩, fnt_ins h1 _, ?_, h3.mono fun _ h => Or.inl h, Or.inr rfl⟩
    rintro x (hx | rfl)
    · exact h2 x hx
    · exact hv.2

omit [IWO N D] in
theorem sk_fin [Nonempty D] {S : D → Prop} : ∀ {n : ℕ} (φ : Fml n) (x : D), Sk E φ S x →
    ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ Sk E φ s x := by
  intro n φ
  induction φ with
  | lt | mem | eq => exact fun _ h => h.elim
  | neg φ ih => exact ih
  | and φ ψ h1 h2 =>
    rintro x (hx | hx)
    · obtain ⟨s, a, b, c⟩ := h1 x hx; exact ⟨s, a, b, Or.inl c⟩
    · obtain ⟨s, a, b, c⟩ := h2 x hx; exact ⟨s, a, b, Or.inr c⟩
  | ex ψ ih =>
    rintro x (hx | ⟨v, hv, hx⟩)
    · obtain ⟨s, a, b, c⟩ := ih x hx; exact ⟨s, a, b, Or.inl c⟩
    · obtain ⟨s, a, b, c⟩ := tin_fin (N := N) hv; exact ⟨s, a, b, Or.inr ⟨v, c, hx⟩⟩

/-! ### The operator -/

/-- **Hulls with finite character.** -/
theorem exists_hulls [Nonempty D] (hE : Df N (fun z : D × D => E z.1 z.2)) {n : ℕ} (φ : Fml n) {P : D → Prop} (hP : Df N P)
    (hPc : Ctb N P) {Q : D → D → Prop} (hQ : Df N (fun z : D × D => Q z.1 z.2)) (hQc : ∀ y, Ctb N (Q y)) :
    ∃ Hl : Fn N D Prop → Fn N D Prop, Df N Hl ∧ (∀ S x, S x → Hl S x) ∧ (∀ S x, P x → Hl S x) ∧
      (∀ S S' : Fn N D Prop, (∀ x, S x → S' x) → ∀ x, Hl S x → Hl S' x) ∧
      (∀ S x, Hl S x → ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ Hl s x) ∧
      (∀ S : Fn N D Prop, Fnt N S → Ctb N (Hl S)) ∧ (∀ S : Fn N D Prop, Rf (fun a b : D => a < b) E (Hl S) φ) ∧
      ∀ S y x, Hl S y → Q y x → Hl S x := by
  have hsk := df_sk hE φ
  -- one step
  let G : Fn N D Prop → Fn N D Prop := fun S => ⟨fun x => S x ∨ Sk E φ S x ∨ ∃ y, S y ∧ Q y x,
    Df.or (by fun_prop) (Df.or (hsk.comp (f := fun x : D => (S, x)) (by fun_prop)) (by fun_prop))⟩
  have hG' : Df N (fun z : Fn N D Prop × D => z.1 z.2 ∨ Sk E φ z.1 z.2 ∨ ∃ y, z.1 y ∧ Q y z.2) :=
    Df.or (by fun_prop) (Df.or hsk (by fun_prop))
  have hG : Df N G := Df.lam hG' _
  have Gmono : ∀ S S' : Fn N D Prop, (∀ x, S x → S' x) → ∀ x, G S x → G S' x := by
    rintro S S' h x (hx | hx | ⟨y, hy, hx⟩)
    · exact Or.inl (h x hx)
    · exact Or.inr (Or.inl (sk_mono h φ x hx))
    · exact Or.inr (Or.inr ⟨y, h y hy, hx⟩)
  have Gfin : ∀ S : Fn N D Prop, ∀ x, G S x → ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ G s x := by
    rintro S x (hx | hx | ⟨y, hy, hx⟩)
    · exact ⟨⟨fun b => b = x, by fun_prop⟩, fnt_single x, fun b hb => (show b = x from hb) ▸ hx, Or.inl rfl⟩
    · obtain ⟨s, a, b, c⟩ := sk_fin (N := N) φ x hx; exact ⟨s, a, b, Or.inr (Or.inl c)⟩
    · exact ⟨⟨fun b => b = y, by fun_prop⟩, fnt_single y, fun b hb => (show b = y from hb) ▸ hy, Or.inr (Or.inr ⟨y, rfl, hx⟩)⟩
  have Gctb : ∀ S : Fn N D Prop, Ctb N S → Ctb N (G S) := by
    intro S hS
    refine hS.union (Ctb.union ?_ (hS.biUnion hQ (fun y _ => hQc y) (by fun_prop) inferInstance))
    obtain ⟨e, he⟩ := hS
    obtain ⟨e', h1, h2⟩ := cv_sk hE (Sq.om (M := N)) (S := S) ⟨e, e.df, he⟩ φ
    exact ⟨⟨e', h1⟩, h2⟩
  -- the iteration
  let B : Fn N D Prop → Fn N D Prop := fun S => ⟨fun x => S x ∨ P x, by fun_prop⟩
  have hB : Df N B := Df.lam (by fun_prop) _
  obtain ⟨g, hg, h0, hs⟩ := Om.rec_ex (M := N) (γ := Fn N D Prop) (α := Fn N D Prop) (x₀ := B) (F := fun _ _ S => G S)
    hB (by fun_prop)
  have hga : ∀ k, Df N (fun S => g S k) := fun k => hg.comp (f := fun S : Fn N D Prop => (S, k)) (by fun_prop)
  have hgb : ∀ S, Df N (fun k => g S k) := fun S => hg.comp (f := fun k : Om N => (S, k)) (by fun_prop)
  have hg3 : Df N (fun z : (Fn N D Prop × Om N) × D => g z.1.1 z.1.2 z.2) := by fun_prop
  have up : ∀ S k x, g S k x → g S (Om.succ k) x := fun S k x hx => by rw [hs]; exact Or.inl hx
  have mono : ∀ S k l, k ≤ l → ∀ x, g S k x → g S l x := fun S k l hkl =>
    Om.mono_of_succ (M := N) (f := fun k => g S k) (r := fun X Y : Fn N D Prop => ∀ x, X x → Y x) (hgb S) (by fun_prop)
      (fun _ _ h => h) (fun h h' x hx => h' x (h x hx)) (up S) hkl
  have mono' : ∀ S S' : Fn N D Prop, (∀ x, S x → S' x) → ∀ k x, g S k x → g S' k x := by
    intro S S' h
    have a1 := hgb S; have a2 := hgb S'
    refine Om.ind (p := fun k => ∀ x, g S k x → g S' k x) (by fun_prop) ?_ fun k ih => ?_
    · rw [h0, h0]; exact fun x hx => hx.imp (h x) id
    · rw [hs, hs]; exact Gmono _ _ ih
  have fin : ∀ S k x, g S k x → ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ g s k x := by
    intro S
    have a1 := hgb S
    refine Om.ind (p := fun k => ∀ x, g S k x → ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ g s k x) (by
      have : Df N (fun z : (Om N × D) × Fn N D Prop => g z.2 z.1.1 z.1.2) :=
        hg3.comp (f := fun z : (Om N × D) × Fn N D Prop => ((z.2, z.1.1), z.1.2)) (by fun_prop)
      fun_prop) ?_ fun k ih => ?_
    · intro x hx
      rw [h0] at hx
      rcases hx with hx | hx
      · exact ⟨⟨fun b => b = x, by fun_prop⟩, fnt_single x, fun b hb => (show b = x from hb) ▸ hx, by rw [h0]; exact Or.inl rfl⟩
      · exact ⟨⟨fun _ => False, by fun_prop⟩, Fnt.empty, fun _ h => h.elim, by rw [h0]; exact Or.inr hx⟩
    · intro x hx
      rw [hs] at hx
      obtain ⟨t, h1, h2, h3⟩ := Gfin _ x hx
      have a3 : Df N (fun z : (Fn N D Prop × Fn N D Prop) × D => g z.1.2 k z.2) :=
        hg3.comp (f := fun z : (Fn N D Prop × Fn N D Prop) × D => ((z.1.2, k), z.2)) (by fun_prop)
      have key : ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ ∀ x, t x → g s k x := by
        refine Fnt.ind (Q := fun t : Fn N D Prop => (∀ x, t x → g S k x) →
          ∃ s : Fn N D Prop, Fnt N s ∧ (∀ x, s x → S x) ∧ ∀ x, t x → g s k x) (by fun_prop) ?_ ?_ t h1 h2
        · intro t h0 _
          exact ⟨⟨fun _ => False, by fun_prop⟩, Fnt.empty, fun _ h => h.elim, fun x hx => (h0 x hx).elim⟩
        · intro t t' a ih' ht hS
          obtain ⟨s, b1, b2, b3⟩ := ih' fun x hx => hS x ((ht x).2 (Or.inl hx))
          obtain ⟨s', c1, c2, c3⟩ := ih a (hS a ((ht a).2 (Or.inr rfl)))
          refine ⟨⟨fun x => s x ∨ s' x, by fun_prop⟩, fnt_union s.df b1 s'.df c1, fun x hx => hx.elim (b2 x) (c2 x), fun x hx => ?_⟩
          rcases (ht x).1 hx with hx | rfl
          · exact mono' s _ (fun _ h => Or.inl h) k x (b3 x hx)
          · exact mono' s' _ (fun _ h => Or.inr h) k x c3
      obtain ⟨s, b1, b2, b3⟩ := key
      exact ⟨s, b1, b2, by rw [hs]; exact Gmono _ _ b3 x h3⟩
  have ctb : ∀ S : Fn N D Prop, Fnt N S → ∀ k, Ctb N (g S k) := by
    intro S hS
    have a1 := hgb S
    refine Om.ind (p := fun k => Ctb N (g S k)) (by fun_prop) ?_ fun k ih => ?_
    · rw [h0]; exact hS.ctb.union hPc
    · rw [hs]; exact Gctb _ ih
  let Hl : Fn N D Prop → Fn N D Prop := fun S => ⟨fun x => ∃ k, g S k x, by have := hgb S; fun_prop⟩
  have hHl : Df N Hl := by
    refine Df.lam (γ := Fn N D Prop) (h := fun S x => ∃ k, g S k x) ?_ _
    have : Df N (fun z : (Fn N D Prop × D) × Om N => g z.1.1 z.2 z.1.2) :=
      hg3.comp (f := fun z : (Fn N D Prop × D) × Om N => ((z.1.1, z.2), z.1.2)) (by fun_prop)
    fun_prop
  refine ⟨Hl, hHl, fun S x hx => ⟨Om.zero, by rw [h0]; exact Or.inl hx⟩, fun S x hx => ⟨Om.zero, by rw [h0]; exact Or.inr hx⟩,
    fun S S' h x ⟨k, hx⟩ => ⟨k, mono' S S' h k x hx⟩, ?_, ?_, ?_, ?_⟩
  · rintro S x ⟨k, hx⟩
    obtain ⟨s, h1, h2, h3⟩ := fin S k x hx
    exact ⟨s, h1, h2, k, h3⟩
  · intro S hS
    have a1 := hgb S
    exact Ctb.iUnion (s := fun k x => g S k x) (by fun_prop) (ctb S hS)
  · intro S
    have tin : ∀ {n : ℕ} {v : Tp D n}, v.In (Hl S) → ∃ k, v.In (g S k) := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨Om.zero, trivial⟩
      | succ n ih =>
        intro v hv
        obtain ⟨k, hk⟩ := ih hv.1
        obtain ⟨l, hl⟩ := hv.2
        exact ⟨max k l, hk.mono (mono S k _ (le_max_left _ _)), mono S l _ (le_max_right _ _) _ hl⟩
    have key : ∀ {n : ℕ} (ψ : Fml n), (∀ k x, Sk E ψ (g S k) x → Hl S x) → Rf (fun a b : D => a < b) E (Hl S) ψ := by
      intro n ψ
      induction ψ with
      | lt | mem | eq => intro _; trivial
      | neg ψ ih => exact ih
      | and ψ χ h1 h2 => exact fun h => ⟨h1 fun k x hx => h k x (Or.inl hx), h2 fun k x hx => h k x (Or.inr hx)⟩
      | @ex n ψ ih =>
        intro h
        refine ⟨ih fun k x hx => h k x (Or.inl hx), fun v hv hx => ?_⟩
        obtain ⟨k, hk⟩ := tin hv
        have h1 : Df N (fun z : Tp D n × D => Sat (fun _ => True) (fun a b : D => a < b) E (n := n + 1) (z.1, z.2) ψ) :=
          df_sat hE ψ
        have h4 : Df N (fun x : D => Sat (fun _ => True) (fun a b : D => a < b) E (n := n + 1) (v, x) ψ) :=
          h1.comp (f := fun x : D => (v, x)) (by fun_prop)
        obtain ⟨x, hx, hx'⟩ := IWO.min (M := N) h4 hx
        exact ⟨x, h k x (Or.inr ⟨v, hk, hx, hx'⟩), hx⟩
    exact key φ fun k x hx => ⟨Om.succ k, by rw [hs]; exact Or.inr (Or.inl hx)⟩
  · rintro S y x ⟨k, hy⟩ hyx
    exact ⟨Om.succ k, by rw [hs]; exact Or.inr (Or.inr ⟨y, hy, hyx⟩)⟩

end
end Interna.ErdosL
