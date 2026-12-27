import Interna.Salto
import Interna.Ascenso
import Interna.Alto

/-!
# A finite set mapping, if there are no free sequences
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

/-- The initial segment of `V` determined by `x`. -/
def init (x : V) : Fn N V Prop := ⟨fun v => v < x, by fun_prop⟩

namespace Aplicacion

@[fun_prop] theorem df_init {γ : Type} [Cod N γ] {x : γ → V} (hx : Df N x) : Df N (fun c => init (N := N) (x c)) :=
  Df.lam (h := fun c v => v < x c) (by fun_prop) _

/-- The immediate successors, as a map of the model. -/
theorem exists_next (hK : Reix N K) : ∃ s : K → K, Df N s ∧ ∀ k, k < s k ∧ ∀ σ, k < σ → s k ≤ σ := by
  obtain ⟨k₀⟩ := hK.ne
  obtain ⟨s, hs, hs'⟩ := Escala.exists_least (N := N) (W := K) (γ := K) k₀ (p := fun k σ => k < σ) (by fun_prop)
  exact ⟨s, hs, fun k => hs' k (hK.gt k)⟩

omit [LinearOrder T] [IWO N T] in
/-- The least `x` for which the initial segment of `x` has type at least `K ^ (1 + σ)`, where `σ` is the successor of `τ`. The cuts
that belong to `τ` are cofinal in this initial segment. -/
theorem exists_cut (hK : Reg N T K) (hV : Reg N K V) {L : Fn N (K × Fn N V Prop) Prop} (hL : Esc K L) {τ σ : K} (h1 : τ < σ)
    (h2 : ∀ ρ, ρ < σ → ρ ≤ τ) : ∃ (x : V) (c : Fn N K V), StrictMono c ∧ L (σ, init x) ∧ (∀ y, y < x → ¬ L (σ, init y)) ∧
      (∀ k, c k < x) ∧ ∀ y, y < x → ∃ k, y < c k := by
  have hR := hK.reix
  obtain ⟨k₀⟩ := hR.ne
  obtain ⟨k₁, hk⟩ := hR.gt k₀
  obtain ⟨σ', hσ⟩ := hR.gt σ
  obtain ⟨d, _, hd⟩ := ((hL σ' _).1 (tall hK hV hL σ')).2 σ hσ
  have h0 : Into (ico (full N V) (d k₀) (d k₁)) (init (N := N) (d k₁)) := Into.of_sub fun v hv => hv.2.2
  obtain ⟨x, hx, hmin⟩ := IWO.min (M := N) (p := fun x : V => L (σ, init x)) (by fun_prop) ⟨d k₁, hL.mono hR h0 (hd k₀ k₁ hk)⟩
  have hmin' : ∀ y, y < x → ¬ L (σ, init y) := fun y hy h => absurd (hmin y h) (not_le.2 hy)
  obtain ⟨c, hc, hc'⟩ := ((hL σ _).1 hx).2 τ h1
  have full_of : ∀ k k', k < k' → Into (full N K) (ico (init x) (c k) (c k')) := fun k k' h => ((hL τ _).1 (hc' k k' h)).1
  have hcx : ∀ k, c k < x := fun k => by
    obtain ⟨k', hk'⟩ := hR.gt k
    obtain ⟨f, hf, _⟩ := full_of k k' hk'
    have h3 := hf k₀ trivial
    exact lt_of_le_of_lt h3.2.1 h3.1
  refine ⟨x, c, hc, hx, hmin', hcx, fun y hy => ?_⟩
  by_contra hn
  push Not at hn
  have hsub : ∀ k k', ∀ v, ico (init (N := N) x) (c k) (c k') v → ico (init (N := N) y) (c k) (c k') v := fun k k' v hv =>
    ⟨lt_of_lt_of_le hv.2.2 (hn k'), hv.2⟩
  have h3 : Into (ico (init x) (c k₀) (c k₁)) (init (N := N) y) := Into.of_sub fun v hv => (hsub _ _ v hv).1
  refine hmin' y hy ((hL σ _).2 ⟨(full_of k₀ k₁ hk).trans h3, fun ζ hζ => ?_⟩)
  exact ⟨c, hc, fun k k' h => hL.mono hR (Into.of_sub (hsub k k')) (hL.anti (h2 ζ hζ) (hc' k k' h))⟩

/-- Injections of the initial segments of `K` into `T`, given at once for all segments, with inverse maps. -/
theorem exists_inj (hK : Reg N T K) : ∃ (e : K → Fn N T K) (j : K × K → T), Df N e ∧ Df N j ∧
    ∀ ξ k, k ≤ ξ → e ξ (j (ξ, k)) = k := by
  obtain ⟨e, he, he'⟩ := choice (M := N) (α := K) (β := Fn N T K) (R := fun ξ e => ∀ c, c ≤ ξ → ∃ t, e t = c) (by fun_prop) hK.cov
  obtain ⟨j, hj, hj'⟩ := Escala.exists_least (N := N) (W := T) (γ := K × K) hK.sq.ne.some
    (p := fun z t => e z.1 t = z.2) (by fun_prop)
  exact ⟨e, j, he, hj, fun ξ k hk => (hj' (ξ, k) (he' ξ k hk)).1⟩

end Aplicacion

open Aplicacion in
/-- If `T` has no free sequences, then for some initial segment `X` of the second successor cardinal of `T` there is an assignment of
finite subsets of the successor cardinal `K` to the elements of `X` such that for each `i ∈ K` the elements that omit `i` form a set of smaller
type. -/
theorem setMapping_of_not_free (hK : Reg N T K) (hV : Reg N K V) (h : ¬ Free N T) :
    ∃ (x : V) (F : Fn N (V × K) Prop), (∀ v, Fnt N (fun i => F (v, i))) ∧ Lim (init (N := N) x) ∧
      ∀ i, ¬ Into (init (N := N) x) ⟨fun v => v < x ∧ ¬ F (v, i), by fun_prop⟩ := by
  have hX := hK.reix
  obtain ⟨L, hL⟩ := exists_esc (N := N) V K K
  obtain ⟨R, hR⟩ := exists_rk (N := N) K T
  obtain ⟨b, b', hb, hr⟩ := jump_of_not_free hK hR h
  obtain ⟨δ, g, -, hδ, hg, hgδ⟩ := hR.gap hK.inf hb hr
  obtain ⟨s, hs, hs'⟩ := exists_next hX
  have hsδ : ∀ ζ, ζ < δ → s ζ < δ := fun ζ hζ => by
    obtain ⟨ζ', h1, h2⟩ := hδ ζ hζ
    exact lt_of_le_of_lt ((hs' ζ).2 ζ' h1) h2
  have le_of : ∀ {ρ ζ}, ρ < s ζ → ρ ≤ ζ := fun {ρ ζ} h1 => by
    by_contra h2
    exact absurd ((hs' ζ).2 ρ (not_le.1 h2)) (not_le.2 h1)
  -- the function `s ∘ g` has rank at least `s δ`
  let f : Fn N T K := ⟨fun i => s (g i), by fun_prop⟩
  have hf : R (s δ, f) := (hR _ _).2 fun ρ hρ => ⟨g, by
    have : Nonempty T := hK.sq.ne
    exact Fnt.empty.mono fun i hi => hi (hs' (g i)).1, hR.mono hg (le_of hρ) (by
      have : Nonempty T := hK.sq.ne
      exact Fnt.empty.mono fun i hi => hi le_rfl)⟩
  obtain ⟨x, c, hc, hx, hmin, hcx, hcof⟩ := exists_cut hK hV hL (hs' (s δ)).1 fun ρ => le_of
  obtain ⟨u, hu⟩ := hV.cov x
  -- the finite sets for the proper initial segments
  have hE : ∀ ξ : K, ∃ E : Fn N (V × T) Prop, (∀ v, Fnt N (fun i => E (v, i))) ∧
      ∀ i, ¬ L (δ, ⟨fun v => v < c ξ ∧ ¬ E (v, i), by fun_prop⟩) := fun ξ => by
    obtain ⟨u', hu', hu''⟩ := Escala.exists_least (N := N) (W := K) (γ := V) hX.ne.some (p := fun v k => u k = v) (by fun_prop)
    have huv : ∀ v, v < c ξ → u (u' v) = v := fun v hv => (hu'' v (hu v (hv.trans (hcx ξ)).le)).1
    obtain ⟨E, hE1, hE2⟩ := ascent hK hL hR (hs' (s δ)).1 (hs' (s δ)).2 (X := init (c ξ))
      ⟨⟨u', hu'⟩, fun v w hv hw h1 => by
        rw [← huv v hv, ← huv w hw]; exact congrArg u h1⟩ (hmin _ (hcx ξ)) hf
    exact ⟨E, hE1, fun i => hE2 i (s (s (g i))) δ (hs' _).1 (hsδ _ (hsδ _ (hgδ i)))⟩
  have hd1 : Df N (fun z : (K × Fn N (V × T) Prop) × T =>
      (⟨fun v => v < c z.1.1 ∧ ¬ z.1.2 (v, z.2), by fun_prop⟩ : Fn N V Prop)) := Df.lam (by fun_prop) _
  obtain ⟨E, hEd, hE⟩ := choice (M := N) (α := K) (β := Fn N (V × T) Prop) (R := fun ξ E => (∀ v, Fnt N (fun i => E (v, i))) ∧
      ∀ i, ¬ L (δ, ⟨fun v => v < c ξ ∧ ¬ E (v, i), by fun_prop⟩)) (by fun_prop) hE
  -- the least cut above an element
  obtain ⟨m, hm, hm'⟩ := Escala.exists_least (N := N) (W := K) (γ := V) hX.ne.some (p := fun v k => v < c k) (by fun_prop)
  obtain ⟨e, j, he, hj, hej⟩ := exists_inj hK
  let F : Fn N (V × K) Prop := ⟨fun z => z.2 < m z.1 ∧ E (m z.1) (z.1, j (m z.1, z.2)), by fun_prop⟩
  refine ⟨x, F, fun v => ?_, ⟨⟨c hX.ne.some, hcx _⟩, fun y hy => ?_⟩, fun i hi => ?_⟩
  · refine (((hE (m v)).1 v).image (f := fun t => e (m v) t) (by fun_prop)).mono fun k hk => ?_
    exact ⟨_, hk.2, (hej _ _ (le_of_lt hk.1)).symm⟩
  · obtain ⟨k, hk⟩ := hcof y hy
    exact ⟨c k, hcx k, hk⟩
  have hmc : ∀ v, v < x → v < c (m v) := fun v hv => (hm' v (hcof v hv)).1
  have h1 := hL.mono hX hi hx
  rcases hL.split hX h1 ⟨fun v => m v ≤ i, by fun_prop⟩ with h2 | h2
  · refine hmin (c i) (hcx i) (hL.mono hX (Into.of_sub fun v hv => ?_) h2)
    exact lt_of_lt_of_le (hmc v hv.1.1) (hc.monotone hv.2)
  · let P : Fn N (K × V) Prop := ⟨fun z => sdif (⟨fun v => v < x ∧ ¬ F (v, i), by fun_prop⟩ : Fn N V Prop)
      ⟨fun v => m v ≤ i, by fun_prop⟩ z.2 ∧ m z.2 = z.1, by fun_prop⟩
    refine Esc.pieces hK hL (hs' δ).1 (hs' δ).2 (hs' (s δ)).1 (P := P) ⟨fun v => ⟨fun hv => ⟨m v, hv, rfl⟩, fun ⟨_, hv⟩ => hv.1⟩,
      fun k k' v w hk hv hw => ?_⟩ (fun k hk => ?_) h2
    · obtain ⟨hv, h4⟩ := hv
      obtain ⟨hw, h5⟩ := hw
      have h4 : m v = k := h4
      have h5 : m w = k' := h5
      by_contra h3
      have h6 := (hm' w (hcof w hw.1.1)).2 _ (lt_of_le_of_lt (not_lt.1 h3) (hmc v hv.1.1))
      rw [h4, h5] at h6
      exact absurd h6 (not_le.2 hk)
    · refine (hE k).2 (j (k, i)) (hL.mono hX (Into.of_sub fun v hv => ?_) (hL.anti (hs' δ).1.le hk))
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hv
      have h6 : m v = k := h6
      subst h6
      exact ⟨hmc v h3, fun h7 => h4 ⟨not_le.1 h5, h7⟩⟩

end

end Interna
