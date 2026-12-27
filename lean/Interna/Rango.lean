import Interna.Base

/-!
# Ranks of functions modulo finite sets, in a model of ZFC

`Rk R` is the recursive description of "the function `f` has rank at least `a`", where `g` is below `f` if `g i < f i` for all but
finitely many `i`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Finite sets -/

namespace Rango
section
variable {N : Type} [SetModel N] {α : Type} [Cod N α]

/-- One more point can be added to a finite set. -/
theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun b => s b ∨ b = a) := by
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
theorem fnt_union [Small N α] {s t : α → Prop} (hsd : Df N s) (htd : Df N t) (hs : Fnt N s) (ht : Fnt N t) :
    Fnt N (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun t : Fn N α Prop => Fnt N (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ ⟨t, htd⟩ ht
  · intro t h; exact hs.mono fun a ha => ha.resolve_right (h a)
  · intro t t' a ih h
    exact (fnt_insert ih a).mono fun b hb => by
      rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact ((h b).1 hb).imp_left Or.inr

/-- A set without members is finite. -/
theorem fnt_none [Nonempty α] {s : α → Prop} (h : ∀ a, ¬ s a) : Fnt N s := Fnt.empty.mono h

/-- An infinite set of the model is not finite. -/
theorem not_fnt_univ (h : Emb N (Om N) α) [Small N α] {s : α → Prop} (hs : ∀ a, s a) : ¬ Fnt N s := fun hf => by
  have : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨g, hg, hg'⟩ := h.surj
  obtain ⟨n, hn⟩ := (hf.image hg).exists_not (by
    have : Df N s := (Df.const (M := N) True).congrP fun a => by simp [hs a]
    fun_prop)
  obtain ⟨a, ha⟩ := hg' n
  exact hn ⟨a, hs a, ha.symm⟩

end
end Rango

/-! ## Ranks -/

section
variable {N : Type} [SetModel N]
variable {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {T : Type} [Cod N T] [Small N T]

/-- `R (a, f)` says that the rank of `f` modulo finite sets is at least `a`. -/
def Rk (R : Fn N (S × Fn N T S) Prop) : Prop :=
  ∀ a f, R (a, f) ↔ ∀ b, b < a → ∃ g : Fn N T S, Fnt N (fun i => ¬ g i < f i) ∧ R (b, g)

variable (N S T) in
theorem exists_rk : ∃ R : Fn N (S × Fn N T S) Prop, Rk R := by
  let H : S → Fn N S (Fn N (Fn N T S) Prop) → Fn N (Fn N T S) Prop := fun a F =>
    ⟨fun f => ∀ b, b < a → ∃ g : Fn N T S, Fnt N (fun i => ¬ g i < f i) ∧ F b g, by fun_prop⟩
  have hH : Df N (fun z : S × Fn N S (Fn N (Fn N T S) Prop) => H z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨R, hR, h⟩ := (IWO.wo (M := N) (α := S)).rec_ex (⟨fun _ => True, by fun_prop⟩ : Fn N (Fn N T S) Prop) hH
  refine ⟨⟨fun z => R z.1 z.2, by fun_prop⟩, fun a f => ?_⟩
  obtain ⟨hc, e⟩ := h a
  change R a f ↔ ∀ b, b < a → ∃ g : Fn N T S, Fnt N (fun i => ¬ g i < f i) ∧ R b g
  rw [e]
  refine forall₂_congr fun b hb => ?_
  have e2 : cut (fun a b : S => a < b) ⟨fun _ => True, by fun_prop⟩ a R b = R b := by unfold cut; simp [hb]
  change (∃ g : Fn N T S, Fnt N (fun i => ¬ g i < f i) ∧
    cut (fun a b : S => a < b) ⟨fun _ => True, by fun_prop⟩ a R b g) ↔ _
  rw [e2]

variable {R : Fn N (S × Fn N T S) Prop}

theorem Rk.mono (h : Rk R) {a b : S} {f g : Fn N T S} (hf : R (a, f)) (hb : b ≤ a) (hg : Fnt N (fun i => ¬ f i ≤ g i)) :
    R (b, g) := by
  refine (h b g).2 fun c hc => ?_
  obtain ⟨p, hp, hpc⟩ := (h a f).1 hf c (hc.trans_le hb)
  refine ⟨p, (Rango.fnt_union (by fun_prop) (by fun_prop) hp hg).mono fun i hi => ?_, hpc⟩
  by_contra hn
  push Not at hn
  exact hi (hn.1.trans_le hn.2)

/-- If the constant function `b` has rank greater than `b`, then for some limit element `δ` there is a function with values below
`δ` and of rank at least `δ`. -/
theorem Rk.gap (hT : Emb N (Om N) T) (h : Rk R) {b b' : S} (hb : b < b') (hr : R (b', ⟨fun _ => b, by fun_prop⟩)) :
    ∃ (δ : S) (g : Fn N T S), (∃ ζ, ζ < δ) ∧ (∀ ζ, ζ < δ → ∃ ζ', ζ < ζ' ∧ ζ' < δ) ∧ R (δ, g) ∧ ∀ i, g i < δ := by
  classical
  have hne : Nonempty T := hT.elim fun f _ => ⟨f Om.zero⟩
  -- the least element with a function of this kind, up to finitely many values
  obtain ⟨δ, ⟨g, hg, hgf⟩, hmin⟩ := IWO.min (M := N) (p := fun y : S => ∃ g : Fn N T S, R (y, g) ∧ Fnt N (fun i => ¬ g i < y))
    (by fun_prop) ⟨b', _, hr, Rango.fnt_none fun i hi => hi hb⟩
  have h0 : ∃ ζ, ζ < δ := by
    by_contra hn
    push Not at hn
    exact Rango.not_fnt_univ hT (fun i => not_lt.2 (hn (g i))) hgf
  obtain ⟨ζ₀, hζ₀⟩ := h0
  refine ⟨δ, ⟨fun i => if g i < δ then g i else ζ₀, by fun_prop⟩, ⟨ζ₀, hζ₀⟩, fun ζ hζ => ?_, ?_, fun i => ?_⟩
  · by_contra hn
    push Not at hn
    obtain ⟨p, hp, hpr⟩ := (h δ g).1 hg ζ hζ
    refine absurd (hmin ζ ⟨p, hpr, ?_⟩) (not_le.2 hζ)
    refine (Rango.fnt_union (by fun_prop) (by fun_prop) hp hgf).mono fun i hi => ?_
    by_contra hc
    push Not at hc
    exact hi (lt_of_not_ge fun h1 => absurd hc.2 (not_lt.2 (hn _ (h1.trans_lt hc.1))))
  · refine h.mono hg le_rfl (hgf.mono fun i hi hlt => hi ?_)
    change g i ≤ if g i < δ then g i else ζ₀
    rw [ite_eq_left hlt]
  · change (if g i < δ then g i else ζ₀) < δ
    split_ifs with hlt
    · exact hlt
    · exact hζ₀

end

end Interna
