import Interna.Marco

/-!
# Ranks of weak orders

A definable weak order without infinite descending sequences, on a set with at most `B` elements, has a rank function into the successor cardinal `T` of `B`.
Its range is an initial segment of `T`.
-/

namespace Interna.Directo
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {α : Type} [Cod N α] [Small N α]

variable (N) in
/-- A strict weak order in which every nonempty definable class has a minimal member. -/
structure Weak (r : α → α → Prop) : Prop where
  df : Df N (fun z : α × α => r z.1 z.2)
  irrefl : ∀ a, ¬ r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  weak : ∀ {a c} b, r a c → r a b ∨ r b c
  min : ∀ {p : α → Prop}, Df N p → (∃ a, p a) → ∃ a, p a ∧ ∀ b, p b → ¬ r b a

/-- A weak order is refined by a well-order. -/
theorem Weak.exists_wo {r : α → α → Prop} (h : Weak N r) : ∃ q : α → α → Prop, WO N q ∧ ∀ a b, r a b → q a b := by
  obtain ⟨lt, hlt⟩ := exists_WO (M := N) (α := α)
  have h1 := h.df
  have h2 : Df N (fun z : α × α => r z.2 z.1) := h1.comp (f := fun z : α × α => (z.2, z.1)) (by fun_prop)
  have h3 := hlt.df
  refine ⟨fun a b => r a b ∨ (¬ r b a ∧ lt a b), ⟨by fun_prop, ?_, ?_, ?_, ?_⟩, fun a b hab => Or.inl hab⟩
  · rintro a (ha | ⟨_, ha⟩)
    · exact h.irrefl a ha
    · exact hlt.irrefl a ha
  · rintro a b c (h4 | ⟨h4, h5⟩) (h6 | ⟨h6, h7⟩)
    · exact Or.inl (h.trans h4 h6)
    · exact Or.inl ((h.weak c h4).resolve_right h6)
    · exact Or.inl ((h.weak a h6).resolve_left h4)
    · refine Or.inr ⟨fun h8 => ?_, hlt.trans h5 h7⟩
      exact (h.weak b h8).elim h6 h4
  · intro a b
    by_cases h4 : r a b
    · exact Or.inl (Or.inl h4)
    · by_cases h5 : r b a
      · exact Or.inr (Or.inr (Or.inl h5))
      · rcases hlt.tri a b with h6 | h6 | h6
        · exact Or.inl (Or.inr ⟨h5, h6⟩)
        · exact Or.inr (Or.inl h6)
        · exact Or.inr (Or.inr (Or.inr ⟨h4, h6⟩))
  · intro p hp hne
    obtain ⟨a, ha, ha'⟩ := h.min hp hne
    have h4 : Df N (fun b => r a b) := h1.comp (f := fun b => (a, b)) (by fun_prop)
    obtain ⟨c, ⟨hc, hac⟩, hc'⟩ := hlt.min (p := fun b => p b ∧ ¬ r a b) (by fun_prop) ⟨a, ha, h.irrefl a⟩
    refine ⟨c, hc, ?_⟩
    rintro b hb (h5 | ⟨h5, h6⟩)
    · exact (h.weak a h5).elim (ha' b hb) hac
    · refine hc' b ⟨hb, fun h7 => ?_⟩ h6
      exact (h.weak c h7).elim hac h5

variable {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {B : Type} [Cod N B] [Small N B]

/-- **The rank function.** -/
theorem Weak.exists_rank {r : α → α → Prop} (h : Weak N r) (hT : Reg N B T) (hα : Emb N α B) :
    ∃ (f : α → T) (ξ : T), Df N f ∧ (∀ a b, r a b ↔ f a < f b) ∧ (∀ a, f a < ξ) ∧ ∀ w, w < ξ → ∃ a, f a = w := by
  obtain ⟨b₀⟩ := hT.ne
  obtain ⟨q, hq, hrq⟩ := h.exists_wo
  have hrd := h.df
  obtain ⟨G, hG, hG'⟩ := exists_least_fun (M := N) (T := T) (γ := α × Fn N α T) b₀
    (p := fun c z => ∀ a', r a' c.1 → c.2 a' < z) (by
      have : Df N (fun x : ((α × Fn N α T) × T) × α => r x.2 x.1.1.1) :=
        hrd.comp (f := fun x : ((α × Fn N α T) × T) × α => (x.2, x.1.1.1)) (by fun_prop)
      fun_prop)
  obtain ⟨f, hf, h1⟩ := hq.rec_ex b₀ (H := fun x F => G (x, F)) (by fun_prop)
  -- all the values are bounded
  have hbd : ∃ z, ∀ a, f a < z := by
    by_cases hne : Nonempty α
    · obtain ⟨g, hg, hg'⟩ := hα.surj
      obtain ⟨z, hz⟩ := hT.bdd (fun x => f (g x)) (by fun_prop)
      exact ⟨z, fun a => by obtain ⟨x, rfl⟩ := hg' a; exact hz x⟩
    · exact ⟨b₀, fun a => (hne ⟨a⟩).elim⟩
  have key : ∀ a, (∀ a', r a' a → f a' < f a) ∧ ∀ z, (∀ a', r a' a → f a' < z) → f a ≤ z := by
    intro a
    obtain ⟨hc, e⟩ := h1 a
    have e2 : ∀ a', r a' a → cut q b₀ a f a' = f a' := fun a' ha' => by unfold cut; simp [hrq a' a ha']
    have e3 : ∀ z, (∀ a', r a' a → (⟨cut q b₀ a f, hc⟩ : Fn N α T) a' < z) ↔ ∀ a', r a' a → f a' < z :=
      fun z => forall₂_congr fun a' ha' => by
        change cut q b₀ a f a' < z ↔ _; rw [e2 a' ha']
    obtain ⟨h2, h3⟩ := hG' (a, ⟨cut q b₀ a f, hc⟩) (hbd.imp fun z hz => (e3 z).2 fun a' _ => hz a')
    rw [e]
    exact ⟨(e3 _).1 h2, fun z hz => h3 z ((e3 z).2 hz)⟩
  obtain ⟨ξ, hξ, hξ'⟩ := IWO.min (M := N) (p := fun z => ∀ a, f a < z) (by fun_prop) hbd
  refine ⟨f, ξ, hf, fun a b => ⟨fun hab => (key b).1 a hab, fun hab => ?_⟩, hξ, fun w hw => ?_⟩
  · by_contra hn
    refine absurd ((key b).2 (f a) fun a' ha' => (key a).1 a' ?_) (not_le.2 hab)
    exact (h.weak a ha').resolve_right hn
  · by_contra hn
    have h2 : ∃ a, w ≤ f a := by
      by_contra h3
      push Not at h3
      exact absurd (hξ' w h3) (not_le.2 hw)
    obtain ⟨a, ha⟩ := h2
    obtain ⟨_, ⟨c, hc, rfl⟩, hc'⟩ := IWO.min (M := N) (p := fun z => ∃ a, w ≤ f a ∧ f a = z) (by fun_prop) ⟨f a, a, ha, rfl⟩
    have h4 : w < f c := lt_of_le_of_ne hc fun e => hn ⟨c, e.symm⟩
    refine absurd ((key c).2 w fun a' ha' => ?_) (not_le.2 h4)
    by_contra h5
    exact absurd (hc' _ ⟨a', not_lt.1 h5, rfl⟩) (not_le.2 ((key c).1 a' ha'))

end

end Interna.Directo
