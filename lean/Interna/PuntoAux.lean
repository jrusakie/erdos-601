import Interna.Enunciado

/-!
# Embeddings and algebras without free sequences: formulas and the main argument

The first part contains the formulas that an embedding must preserve. The second part is the argument at a level `y` which is fixed by the embedding `J`: let `κ` be the
least element moved by `J`. Then `κ` does not occur in the sequence of any `J c`, so from an extension `d` of `c` with the value `κ` at `J c` we obtain an extension of `d` with the
value `κ` at `J d`. The set of these elements `c` is not empty and has no least element.
-/

namespace Interna.Punto
open Puente OAI.PartitionConsistency

/-- Existence of an algebra without free sequences, in the bounded structures. -/
noncomputable def someU : Uni (n := 2) (fun _ U lt E v => ∃ y, U y ∧ (lt v.1.2 y ∧ lt v.2 y ∧ ∃ e, (U e ∧ lt e y) ∧ ∃ C, (U C ∧ lt C y) ∧
    ∃ H, (U H ∧ lt H y) ∧ ∃ Q, (U Q ∧ lt Q y) ∧ Th (fun z => U z ∧ lt z y) lt E v.1.2 v.2 e C H Q)) := by
  refine Uni.ex (Uni.and (Uni.lt (by isw) (by isw)) (Uni.and (Uni.lt (by isw) (by isw)) ?_))
  refine Uni.bd (n := 3) (f := fun A v => v.2) (by isw)
    (R := fun A U lt E v => ∃ e, U e ∧ ∃ C, U C ∧ ∃ H, U H ∧ ∃ Q, U Q ∧ Th U lt E v.1.1.2 v.1.2 e C H Q) ?_
  unfold Th Occ Tri Dos
  uniw

/-- The formula for the triples. -/
noncomputable def triU : Uni (n := 4) (fun _ U _ E v => Tri U E v.1.1.1.2 v.1.1.2 v.1.2 v.2) := by
  unfold Tri
  uniw

/-- The formula for the domain of a set of triples. -/
noncomputable def domU : Uni (n := 3) (fun _ U _ E v => ∃ x, U x ∧ Tri U E v.1.1.2 v.1.2 x v.2) := by
  unfold Tri
  uniw

/-- The formula for the pairs. -/
noncomputable def dosU : Uni (n := 3) (fun _ U _ E v => Dos U E v.1.1.2 v.1.2 v.2) := by
  unfold Dos
  uniw

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

/-- A strictly increasing map does not decrease any element. -/
theorem le_of_incr {ξ : T} {J : T → T} (hJ : Df N J) (hlt : ∀ x y, x < y → y < ξ → J x < J y) : ∀ x, x < ξ → x ≤ J x := by
  refine IWO.ind (M := N) (p := fun x => x < ξ → x ≤ J x) (by fun_prop) fun x ih hx => ?_
  by_contra h
  have h := not_le.1 h
  exact absurd (ih (J x) h (h.trans hx)) (not_le.2 (hlt _ _ h hx))

/-- The core of the argument, at a level `y` which is fixed by `J`. -/
theorem fix_of_alg {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) {y : T} {J : T → T} (hJ : Df N J)
    (hlt : ∀ x x', x < x' → x' < y → J x < J x') (hin : ∀ x, x < y → J x < y) {w ζ e C H Q : T} (he : e < y) (hζ : ζ < y)
    (hw : ∀ x, x ≤ w → J x = x) (hJe : J e = e)
    (hH : ∀ x c d, x < y → c < y → d < y → Tri (fun z => z < y) E x c d H → Tri (fun z => z < y) E (J x) (J c) (J d) H)
    (hH' : ∀ n c, n < y → c < y → (∃ x, x < y ∧ Tri (fun z => z < y) E (J n) (J c) x H) → ∃ x, x < y ∧ Tri (fun z => z < y) E n c x H)
    (hQ : ∀ d c, d < y → c < y → Dos (fun z => z < y) E d c Q → Dos (fun z => z < y) E (J d) (J c) Q)
    (hT : Th (fun z => z < y) (fun a b => a < b) E w ζ e C H Q) : ∀ x, x < ζ → J x = x := by
  by_contra hne
  push Not at hne
  obtain ⟨κ, ⟨hκζ, hκ⟩, hmin⟩ := IWO.min (M := N) (p := fun x => x < ζ ∧ J x ≠ x) (by simp only [ne_eq]; fun_prop) hne
  have hκy : κ < y := hκζ.trans hζ
  have hfix : ∀ x, x < κ → J x = x := fun x hx => by
    by_contra h
    exact absurd (hmin x ⟨hx.trans hκζ, h⟩) (not_le.2 hx)
  have hκJ : κ < J κ := lt_of_le_of_ne (le_of_incr hJ hlt κ hκy) (Ne.symm hκ)
  have hran : ∀ z, z < y → J z ≠ κ := fun z hz h => by
    rcases lt_trichotomy z κ with h1 | h1 | h1
    · rw [hfix z h1] at h; exact h1.ne h
    · subst h1; exact hκ h
    · exact absurd (hlt _ _ h1 hz) (not_lt.2 (h ▸ hκJ.le))
  have hwκ : w < κ := by
    by_contra h
    exact hκ (hw κ (not_lt.1 h))
  obtain ⟨t1, t2, t3, t4, t5⟩ := hT
  have hocc : ∀ c, c < y → ¬ Occ (fun z => z < y) (fun a b => a < b) E w H (J c) κ := by
    rintro c hc ⟨n, hn, hnw, h⟩
    have h1 : J n = n := hw n hnw.le
    obtain ⟨x, hx, h2⟩ := hH' n c hn hc ⟨κ, hκy, by rw [h1]; exact h⟩
    have h3 := hH n c x hn hc hx h2
    rw [h1] at h3
    exact hran x hx (t4 n hn (J c) (hin c hc) (J x) (hin x hx) κ hκy h3 h)
  have hd : Df N (fun c : T => c < y ∧ ∃ d, d < y ∧ (Dos (fun z => z < y) E d c Q ∧ Tri (fun z => z < y) E κ (J c) d C)) := by
    unfold Dos Tri PrU
    fun_prop
  obtain ⟨c, ⟨hc, d, hdy, h1, h2⟩, hcm⟩ := IWO.min (M := N) hd (by
    obtain ⟨d, hd, h1, h2⟩ := t1 κ hκy hκζ (by rw [← hJe]; exact hocc e he)
    exact ⟨e, he, d, hd, h2, by rw [hJe]; exact h1⟩)
  obtain ⟨c', hc', d', hd', h3, h4, h5⟩ := t2 κ hκy (J c) (hin c hc) (J d) (hin d hdy) hκζ (hQ d c hdy hc h1) (hocc d hdy) (hocc c hc)
  obtain rfl := t3 κ hκy (J c) (hin c hc) c' hc' d hdy h3 h2
  exact absurd (hcm c' ⟨hc', d', hd', h5, h4⟩) (not_le.2 (t5 c hc c' hc' h1))

end

end Interna.Punto
