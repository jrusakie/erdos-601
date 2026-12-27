import Interna.Escala

/-!
# The hierarchy of powers in the next cardinal
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Auxiliary facts -/

namespace Alto

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]

/-- Transfinite recursion of length `K`: a sequence in `V` from `y` on whose term `k` is greater than all values `G (f j)` with
`j < k`. -/
theorem exists_seq (hV : Reg N K V) {G : V → V} (hG : Df N G) (y : V) :
    ∃ f : Fn N K V, (∀ k, y ≤ f k) ∧ ∀ j k, j < k → G (f j) < f k := by
  obtain ⟨F, hF, hF'⟩ := Escala.exists_least (N := N) (W := V) (γ := K × Fn N K V) y
    (p := fun c z => y ≤ z ∧ ∀ j, j < c.1 → G (c.2 j) < z) (by fun_prop)
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := K)).rec_ex y (H := fun x f => F (x, f)) (by fun_prop)
  have key : ∀ k, y ≤ f k ∧ ∀ j, j < k → G (f j) < f k := fun k => by
    obtain ⟨hc, e⟩ := h k
    have e2 : ∀ j, j < k → cut (fun a b : K => a < b) y k f j = f j := fun j hj => by unfold cut; simp [hj]
    obtain ⟨z, hz⟩ := hV.bdd (fun j => G (f j)) (by fun_prop)
    have h1 := (hF' (k, ⟨cut (fun a b : K => a < b) y k f, hc⟩) ⟨max y z, le_max_left _ _, fun j hj => by
      change G (cut (fun a b : K => a < b) y k f j) < _
      rw [e2 j hj]
      exact (hz j).trans_le (le_max_right _ _)⟩).1
    rw [e]
    refine ⟨h1.1, fun j hj => ?_⟩
    have h2 := h1.2 j hj
    change G (cut (fun a b : K => a < b) y k f j) < _ at h2
    rwa [e2 j hj] at h2
  exact ⟨⟨f, hf⟩, fun k => (key k).1, fun j k hj => (key k).2 j hj⟩

end

end Alto

/-! ## The powers below the next cardinal -/

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- If `V` is the successor cardinal of `K` and `K` is the successor cardinal of `T`, then all powers of `K` with exponents in `K` are
at most `V`. -/
theorem tall (hK : Reg N T K) (hV : Reg N K V) {L : Fn N (K × Fn N V Prop) Prop} (hL : Esc K L) (σ : K) : L (σ, full N V) := by
  have hK' := hK.reix
  have hV' := hV.reix
  suffices H : ∀ σ : K, ∀ y : V, ∃ x, y < x ∧ L (σ, ico (full N V) y x) by
    obtain ⟨y⟩ := hV'.ne
    obtain ⟨x, -, hx⟩ := H σ y
    exact hL.mono hK' (Into.of_sub fun _ _ => trivial) hx
  refine IWO.ind (M := N) (by fun_prop) fun σ ih y => ?_
  -- for each `ζ < σ` there are cuts between `y` and some `z`
  have h1 : ∀ ζ, ζ < σ → ∃ z, ∃ c : Fn N K V, StrictMono c ∧ (∀ k, y ≤ c k ∧ c k < z) ∧
      ∀ k k', k < k' → L (ζ, ico (full N V) (c k) (c k')) := fun ζ hζ => by
    obtain ⟨G, hG, hG'⟩ := Escala.exists_least (N := N) (W := V) (γ := V) y
      (p := fun a x => a < x ∧ L (ζ, ico (full N V) a x)) (by fun_prop)
    obtain ⟨c, hc, hc'⟩ := Alto.exists_seq hV hG y
    obtain ⟨z, hz⟩ := hV.bdd c c.df
    refine ⟨z, c, fun j k hj => ((hG' (c j) (ih ζ hζ _)).1.1).trans (hc' j k hj), fun k => ⟨hc k, hz k⟩, fun j k hj => ?_⟩
    exact hL.mono hK' (Into.of_sub (X := ico (full N V) (c j) (G (c j))) fun x hx => ⟨trivial, hx.2.1, hx.2.2.trans (hc' j k hj)⟩) (hG' (c j) (ih ζ hζ _)).1.2
  obtain ⟨g, hg, hg'⟩ := Escala.exists_least (N := N) (W := V) (γ := K) y
    (p := fun ζ z => ∃ c : Fn N K V, StrictMono c ∧ (∀ k, y ≤ c k ∧ c k < z) ∧
      ∀ k k', k < k' → L (ζ, ico (full N V) (c k) (c k'))) (by fun_prop)
  obtain ⟨z₁, hz₁⟩ := hV.bdd g hg
  -- a copy of `K` after `y`
  obtain ⟨f, hf, hf'⟩ := Alto.exists_seq hV (G := fun x => x) (by fun_prop) y
  obtain ⟨z₂, hz₂⟩ := hV.bdd f f.df
  obtain ⟨k₀⟩ := hK'.ne
  refine ⟨max z₁ z₂, ((hf k₀).trans_lt (hz₂ k₀)).trans_le (le_max_right _ _), (hL σ _).2 ⟨?_, fun ζ hζ => ?_⟩⟩
  · exact Escala.into_full.2 ⟨f, fun k => ⟨trivial, hf k, (hz₂ k).trans_le (le_max_right _ _)⟩, fun j k hj => hf' j k hj⟩
  · obtain ⟨c, hc, hc1, hc2⟩ := (hg' ζ (h1 ζ hζ)).1
    refine ⟨c, hc, fun k k' hk => hL.mono hK' (Into.of_sub (X := ico (full N V) (c k) (c k')) fun x hx => ⟨⟨trivial, ?_, ?_⟩, hx.2⟩) (hc2 k k' hk)⟩
    · exact (hc1 k).1.trans hx.2.1
    · exact hx.2.2.trans (((hc1 k').2.trans (hz₁ ζ)).trans_le (le_max_left _ _))

end

end Interna
