import Interna.GrandeAux

/-!
# Large sets: the phases of the descent

A convex part `q` of exponent `σ` is replaced by a convex part `q'` of a given smaller exponent such that each of a small number of given
sets has a smaller exponent in `q'` than in `q`.
-/

namespace Interna.Grande
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {T : Type} [Cod N T] [Small N T]
  {L : Fn N (S × Fn N V Prop) Prop}

/-- Let `τ` be the exact exponent of `Y`, let `c` be an increasing sequence of cuts, and let `s k` be the successor of `k`. From some
point on, the part of `Y` between `c k` and `c (s k)` does not have the exponent `τ`. -/
theorem exists_bound (hK : Reix N K) (h : Esc K L) {Y : Fn N V Prop} {τ : S} (hY : Into (full N K) Y)
    (hτ : ∃ τ', τ < τ') (hmax : ∀ τ', τ < τ' → ¬ L (τ', Y)) {c : Fn N K V} (hc : StrictMono c) {s : K → K} (hs : Df N s)
    (hs' : ∀ k k', k < k' → s k ≤ k') : ∃ b, ∀ k, b ≤ k → ¬ L (τ, ico Y (c k) (c (s k))) := by
  by_contra hn
  push Not at hn
  have hd : Df N (fun k => ico Y (c k) (c (s k))) := df_ico (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨f, hf, hf'⟩ := hK.sub ⟨fun k => L (τ, ico Y (c k) (c (s k))), by fun_prop⟩ hn
  obtain ⟨τ', h1, h2⟩ := exists_next N hτ
  refine hmax τ' h1 ((h τ' Y).2 ⟨hY, fun ζ hζ => ⟨⟨fun k => c (f k), by fun_prop⟩, fun k k' hk => hc (hf' hk), ?_⟩⟩)
  intro k k' hk
  have hζ' : ζ ≤ τ := not_lt.1 fun h3 => absurd (h2 ζ h3) (not_le.2 hζ)
  refine h.anti hζ' (h.mono hK (Into.of_sub ?_) (hf k))
  rintro x ⟨hx, hx1, hx2⟩
  exact ⟨hx, hx1, hx2.trans_le (hc.monotone (hs' _ _ (hf' hk)))⟩

/-- One phase. `A i` for `i` in `K` are given subsets, and `l i` is the exact exponent of `A i ∩ q`, if this set contains a copy of
`K`. -/
theorem phase (hK : Reg N T K) (h : Esc K L) (hgt : ∀ σ : S, ∃ τ, σ < τ) {X q : Fn N V Prop} (hq : Cvx X q)
    {A : K → Fn N V Prop} (hA : Df N A) {l : K → S} (hl : Df N l)
    (hl' : ∀ i, Into (full N K) (cap (A i) q) → ∀ τ, l i < τ → ¬ L (τ, cap (A i) q))
    {σ ζ : S} (hσ : L (σ, q)) (hζ : ζ < σ) (a : K) :
    ∃ q', Cvx X q' ∧ L (ζ, q') ∧ ∀ i, i < a → Into (full N K) (cap (A i) q) → ¬ L (l i, cap (A i) q') := by
  have hR := hK.reix
  obtain ⟨c, hc, hc'⟩ := ((h σ q).1 hσ).2 ζ hζ
  obtain ⟨s, hs, hs'⟩ := choice (M := N) (α := K) (β := K) (R := fun k k' => k < k' ∧ ∀ j, k < j → k' ≤ j) (by fun_prop)
    fun k => exists_next N (hR.gt k)
  have hd : Df N (fun z : (K × K) × K => cap (A z.1.1) (ico q (c z.2) (c (s z.2)))) :=
    df_cap (by fun_prop) (df_ico (by fun_prop) (by fun_prop) (by fun_prop))
  have hd2 : Df N (fun z : K × K => cap (A z.1) q) := df_cap (by fun_prop) (by fun_prop)
  have hd3 : Df N (fun z : K × K => Into (full N K) (cap (A z.1) q)) := df_into (by fun_prop) hd2
  obtain ⟨b, hb, hb'⟩ := choice (M := N) (α := K) (β := K)
    (R := fun i b => Into (full N K) (cap (A i) q) → ∀ k, b ≤ k → ¬ L (l i, cap (A i) (ico q (c k) (c (s k))))) (by fun_prop)
    fun i => by
      by_cases hi : Into (full N K) (cap (A i) q)
      · obtain ⟨b, hb⟩ := exists_bound hR h hi (hgt (l i)) (hl' i hi) hc hs fun k => (hs' k).2
        refine ⟨b, fun _ k hk h1 => hb k hk (h.mono hR (Into.of_sub ?_) h1)⟩
        rintro x ⟨hx, hx1, hx2, hx3⟩
        exact ⟨⟨hx, hx1⟩, hx2, hx3⟩
      · exact ⟨a, fun h1 => (hi h1).elim⟩
  obtain ⟨k, hk⟩ := bdd_seg hK a hb
  refine ⟨ico q (c k) (c (s k)), ⟨fun x hx => hq.1 x hx.1, ?_⟩, hc' _ _ (hs' k).1, fun i hi hi' => hb' i hi' k (hk i hi).le⟩
  rintro x y z ⟨hx, hx1, hx2⟩ ⟨hz, hz1, hz2⟩ hy hxy hyz
  exact ⟨hq.2 x y z hx hz hy hxy hyz, hx1.trans hxy, hyz.trans_lt hz2⟩

/-- The descent. If almost all of the sets `A i` contain a copy of `K` in each convex part of `X` of type at least `K`, then they cannot
all have smaller exponents than a convex part `q₀`. -/
theorem descent (hK : Reg N T K) (hF : Free N K) (h : Esc K L) (hgt : ∀ σ : S, ∃ τ, σ < τ) (hS : ∃ σ, ¬ L (σ, full N V))
    {X : Fn N V Prop} {A : K → Fn N V Prop} (hA : Df N A)
    (hfin : ∀ Z, Cvx X Z → Into (full N K) Z → Fnt N (fun i => ¬ Into (full N K) (cap (A i) Z)))
    {q₀ : Fn N V Prop} {η : S} (h0 : Cvx X q₀) (h0' : L (η, q₀)) (hsm : ∀ i, ¬ L (η, cap (A i) q₀)) : False := by
  have hR := hK.reix
  have hc1 : Df N (fun z : K × Fn N V Prop => cap (A z.1) z.2) := df_cap (by fun_prop) (by fun_prop)
  have hc2 : Df N (fun z : (K × Fn N V Prop) × S => cap (A z.1.1) z.1.2) :=
    hc1.comp (f := fun z : (K × Fn N V Prop) × S => z.1) (by fun_prop)
  have hc3 : Df N (fun z : ((K × Fn N V Prop) × S) × S => cap (A z.1.1.1) z.1.1.2) :=
    hc1.comp (f := fun z : ((K × Fn N V Prop) × S) × S => z.1.1) (by fun_prop)
  have hi1 : Df N (fun z : K × Fn N V Prop => Into (full N K) (cap (A z.1) z.2)) := df_into (by fun_prop) hc1
  have hi2 : Df N (fun z : (K × Fn N V Prop) × S => Into (full N K) (cap (A z.1.1) z.1.2)) := df_into (by fun_prop) hc2
  -- the exact exponents
  obtain ⟨l, hl, hl'⟩ := choice (M := N) (α := K × Fn N V Prop) (β := S)
    (R := fun z σ => Into (full N K) (cap (A z.1) z.2) → L (σ, cap (A z.1) z.2) ∧ ∀ τ, σ < τ → ¬ L (τ, cap (A z.1) z.2))
    (by fun_prop) fun z => by
      by_cases hz : Into (full N K) (cap (A z.1) z.2)
      · exact (h.exact hR hS hz).imp fun σ hσ _ => hσ
      · exact ⟨η, fun h1 => (hz h1).elim⟩
  -- the phases
  have hv1 : ∀ {γ : Type} [Cod N γ] {Z : γ → Fn N V Prop}, Df N Z → Df N (fun c => Cvx X (Z c)) := fun hZ => df_cvx X hZ
  have hc4 : Df N (fun z : ((K × Fn N V Prop × S) × Fn N V Prop) × K => cap (A z.2) z.1.2) :=
    hc1.comp (f := fun z : ((K × Fn N V Prop × S) × Fn N V Prop) × K => (z.2, z.1.2)) (by fun_prop)
  have hi4 : Df N (fun z : ((K × Fn N V Prop × S) × Fn N V Prop) × K => Into (full N K) (cap (A z.2) z.1.1.2.1)) :=
    hi1.comp (f := fun z : ((K × Fn N V Prop × S) × Fn N V Prop) × K => (z.2, z.1.1.2.1)) (by fun_prop)
  obtain ⟨ph, hph, hph'⟩ := choice (M := N) (α := K × Fn N V Prop × S) (β := Fn N V Prop)
    (R := fun z q' => (Cvx X z.2.1 ∧ ∃ σ, z.2.2 < σ ∧ L (σ, z.2.1)) → Cvx X q' ∧ L (z.2.2, q') ∧
      ∀ i, i < z.1 → Into (full N K) (cap (A i) z.2.1) → ¬ L (l (i, z.2.1), cap (A i) q')) (by
        have e1 : Df N (fun z : (K × Fn N V Prop × S) × Fn N V Prop => Cvx X z.1.2.1) := hv1 (by fun_prop)
        have e2 : Df N (fun z : (K × Fn N V Prop × S) × Fn N V Prop => Cvx X z.2) := hv1 (by fun_prop)
        fun_prop) (by
      rintro ⟨a, q, ζ⟩
      by_cases hz : Cvx X q ∧ ∃ σ, ζ < σ ∧ L (σ, q)
      · obtain ⟨hq, σ, hζ, hσ⟩ := hz
        obtain ⟨q', hq'⟩ := phase hK h hgt hq hA (l := fun i => l (i, q)) (by fun_prop) (fun i hi => (hl' (i, q) hi).2) hσ hζ a
        exact ⟨q', fun _ => hq'⟩
      · exact ⟨q, fun h1 => (hz h1).elim⟩)
  refine no_descent hF hR.gt (Q := Fn N V Prop) (S := S) ⟨fun z => Cvx X z.1 ∧ L (z.2, z.1), ?_⟩
    ⟨fun z => ¬ Into (full N K) (cap (A z.1) z.2), hi1.not⟩ ⟨l, hl⟩ ⟨ph, hph⟩ ?_ ?_ ?_ q₀ η ⟨h0, h0'⟩ ?_
  · have e1 : Df N (fun z : Fn N V Prop × S => Cvx X z.1) := hv1 (by fun_prop)
    fun_prop
  · rintro q σ ⟨hq, hσ⟩
    exact hfin q hq ((h σ q).1 hσ).1
  · rintro a q σ ζ ⟨hq, hσ⟩ hζ
    have h1 := hph' (a, q, ζ) ⟨hq, σ, hζ, hσ⟩
    exact ⟨h1.1, h1.2.1⟩
  · rintro a q σ ζ i ⟨hq, hσ⟩ hζ hi hb hb'
    have hb : Into (full N K) (cap (A i) q) := not_not.1 hb
    have hb' : Into (full N K) (cap (A i) (ph (a, q, ζ))) := not_not.1 hb'
    refine not_le.1 fun h2 => (hph' (a, q, ζ) ⟨hq, σ, hζ, hσ⟩).2.2 i hi hb ?_
    exact h.anti h2 (hl' (i, ph (a, q, ζ)) hb').1
  · intro i hb
    have hb : Into (full N K) (cap (A i) q₀) := not_not.1 hb
    exact not_le.1 fun h2 => hsm i (h.anti h2 (hl' (i, q₀) hb).1)

end

end Interna.Grande
