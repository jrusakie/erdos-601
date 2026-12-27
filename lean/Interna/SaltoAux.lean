import Interna.Rango
import Interna.Escala

/-!
# Rank jumps from well-founded trees, in a model of ZFC

The index set is `T` and the values are elements of the successor cardinal `K` of `T`. A tree is given by one-step extensions
`E (s, j)`, `j ∈ T`, by a set `G` of nodes, and by operations `C (i, ·)` that commute with the extensions and are defined on `G`
outside the countable set `D (s, ·)`. If there is no infinite branch of nodes of `G`, then for some `b` the rank of the
constant function `b` is greater than `b`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Salto

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T] {α : Type} [Cod N α] [Small N α] [LinearOrder α] [IWO N α]

/-- A sequence that increases at each step is strictly increasing. -/
theorem mono_step {f : Fn N (Om N) α} (h : ∀ n, f n < f (Om.succ n)) : StrictMono f := fun n _ hnm =>
  (h n).trans_le (Om.mono_of_succ (r := fun a b : α => a ≤ b) f.df (by fun_prop) le_refl le_trans (fun n => (h n).le)
    (Om.succ_le.2 hnm))

variable (N) in
/-- The predecessor of a natural number. -/
theorem exists_pred : ∃ p : Fn N (Om N) (Om N), p Om.zero = Om.zero ∧ ∀ n, p (Om.succ n) = n := by
  obtain ⟨p, hp, h0, hs⟩ := Om.rec_ex' (M := N) (Om.zero (M := N)) (F := fun n _ => n) (by fun_prop)
  exact ⟨⟨p, hp⟩, h0, hs⟩

/-- There is a strictly increasing sequence in `K`. -/
theorem exists_om (hK : Reg N T K) : ∃ w : Fn N (Om N) K, StrictMono w := by
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := K) (β := K) (R := fun a b => a < b) (by fun_prop) hK.reix.gt
  obtain ⟨w, hw, -, hs⟩ := Om.rec_ex' (M := N) hK.ne.some (F := fun _ y => g y) (by fun_prop)
  exact ⟨⟨w, hw⟩, mono_step fun n => by change w n < w (Om.succ n); rw [hs]; exact hg' _⟩

/-- The map `σ ↦ ω + σ`: it is strictly increasing and continuous, with values above the given increasing sequence. -/
theorem exists_shift (hK : Reg N T K) (w : Fn N (Om N) K) : ∃ ι : Fn N K K, (∀ σ n, w n < ι σ) ∧ StrictMono ι ∧
    ∀ σ b, b < ι σ → (∃ n, b ≤ w n) ∨ ∃ τ, τ < σ ∧ b ≤ ι τ := by
  obtain ⟨ι, hι⟩ := Escala.exists_inc (N := N) hK.ne.some (full N K) (⟨fun z => ∀ n, w n < z, by fun_prop⟩ : Fn N K Prop)
  have : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨g, hg, hg'⟩ := hK.inf.surj
  have key : ∀ σ, ((∀ n, w n < ι σ) ∧ ∀ τ, τ < σ → ι τ < ι σ) ∧ ∀ z, (∀ n, w n < z) → (∀ τ, τ < σ → ι τ < z) → ι σ ≤ z :=
      fun σ => by
    obtain ⟨a, ha⟩ := hK.bdd (fun t => w (g t)) (by fun_prop)
    obtain ⟨e, he⟩ := hK.cov σ
    obtain ⟨b, hb⟩ := hK.bdd (fun t => ι (e t)) (by fun_prop)
    have hex : ∃ z, (⟨fun z => ∀ n, w n < z, by fun_prop⟩ : Fn N K Prop) z ∧ ∀ τ, τ < σ → full N K τ → ι τ < z := by
      refine ⟨max a b, fun n => ?_, fun τ hτ _ => ?_⟩
      · obtain ⟨t, rfl⟩ := hg' n
        exact (ha t).trans_le (le_max_left _ _)
      · obtain ⟨t, rfl⟩ := he τ hτ.le
        exact (hb t).trans_le (le_max_right _ _)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hι σ hex
    exact ⟨⟨h1, fun τ hτ => h2 τ hτ trivial⟩, fun z hz hz' => h3 z hz fun τ hτ _ => hz' τ hτ⟩
  refine ⟨ι, fun σ => (key σ).1.1, fun τ σ h => (key σ).1.2 τ h, fun σ b hb => ?_⟩
  by_contra hn
  push Not at hn
  exact absurd ((key σ).2 b hn.1 hn.2) (not_le.2 hb)

variable {R : Fn N (K × Fn N T K) Prop}

/-- Values on a set `E` may be replaced by a function that is finite-to-one into an increasing sequence, without decreasing
the rank. -/
theorem absorb (hR : Rk R) {w : Fn N (Om N) K} (hw : StrictMono w) (E : Fn N T Prop) (a : K) :
    ∀ (f q : Fn N T K) (t : Fn N T (Om N)), (∀ n, Fnt N (fun i => E i ∧ t i = n)) → (∀ i, ¬ E i → f i ≤ q i) →
      (∀ i, E i → w (t i) ≤ q i) → R (a, f) → R (a, q) := by
  classical
  obtain ⟨p, p0, ps⟩ := exists_pred N
  refine IWO.ind (M := N) (p := fun a : K => ∀ (f q : Fn N T K) (t : Fn N T (Om N)), (∀ n, Fnt N (fun i => E i ∧ t i = n)) →
    (∀ i, ¬ E i → f i ≤ q i) → (∀ i, E i → w (t i) ≤ q i) → R (a, f) → R (a, q)) (by fun_prop) (fun a ih f q t ht h1 h2 hf => ?_) a
  refine (hR a q).2 fun c hc => ?_
  obtain ⟨g, hg, hgc⟩ := (hR a f).1 hf c hc
  let g' : Fn N T K := ⟨fun i => if E i then w (p (t i)) else g i, by fun_prop⟩
  have e1 : ∀ i, E i → g' i = w (p (t i)) := fun i hi => ite_eq_left hi
  have e2 : ∀ i, ¬ E i → g' i = g i := fun i hi => ite_eq_right hi
  refine ⟨g', (Rango.fnt_union (by fun_prop) (by fun_prop) hg (ht Om.zero)).mono fun i hi => ?_,
    ih c hc g g' ⟨fun i => p (t i), by fun_prop⟩ (fun n => ?_) (fun i hi => (e2 i hi).ge) (fun i hi => (e1 i hi).ge) hgc⟩
  · by_cases hE : E i
    · refine Or.inr ⟨hE, ?_⟩
      by_contra h0
      obtain ⟨k, hk⟩ := (Om.cases (t i)).resolve_left h0
      refine hi ?_
      rw [e1 i hE, hk, ps]
      exact (hw (Om.lt_succ_self k)).trans_le (hk ▸ h2 i hE)
    · refine Or.inl fun hlt => hi ?_
      rw [e2 i hE]
      exact hlt.trans_le (h1 i hE)
  · refine (Rango.fnt_union (by fun_prop) (by fun_prop) (ht Om.zero) (ht (Om.succ n))).mono fun i hi => ?_
    obtain ⟨hE, hi⟩ := hi
    rcases Om.cases (t i) with h0 | ⟨k, hk⟩
    · exact Or.inl ⟨hE, h0⟩
    · refine Or.inr ⟨hE, ?_⟩
      have hi : p (t i) = n := hi
      rw [hk, ps] at hi
      rw [hk, hi]

/-- A countable set has a function into the natural numbers that is finite-to-one on it. -/
theorem exists_inj {D : Fn N T Prop} (h : Ctb N D) : ∃ t : Fn N T (Om N), ∀ n, Fnt N (fun i => D i ∧ t i = n) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨t, ht, ht'⟩ := choice (M := N) (α := T) (β := Om N) (R := fun i n => D i → e n = i) (by fun_prop) fun i => by
    by_cases hi : D i
    · exact (he i hi).imp fun n hn _ => hn
    · exact ⟨Om.zero, fun h => (hi h).elim⟩
  refine ⟨⟨t, ht⟩, fun n => ⟨Om.succ n, e, fun i hi => ⟨n, Om.lt_succ_self n, ?_⟩⟩⟩
  obtain ⟨hi, h⟩ := hi
  have h : t i = n := h
  rw [← h]; exact ht' i hi

/-- A constant function has at least the rank of its value. -/
theorem const_self (hR : Rk R) (hT : Nonempty T) (b : K) : ∀ f : Fn N T K, (∀ i, b ≤ f i) → R (b, f) := by
  refine IWO.ind (M := N) (p := fun b : K => ∀ f : Fn N T K, (∀ i, b ≤ f i) → R (b, f)) (by fun_prop) (fun b ih f hf => ?_) b
  refine (hR b f).2 fun c hc => ⟨⟨fun _ => c, by fun_prop⟩, Rango.fnt_none fun i hi => hi ?_, ih c hc _ fun i => le_rfl⟩
  exact hc.trans_le (hf i)

/-! ## The rank of a tree -/

variable {X : Type} [Cod N X] [Small N X]

/-- If the nodes in `G` have no infinite branch, there is a rank function on `G` with values in `K`. -/
theorem exists_rank (hK : Reg N T K) (E : Fn N (X × T) X) (G : Fn N X Prop)
    (hwf : ¬ ∃ x : Fn N (Om N) X, ∀ n, G (x n) ∧ ∃ j, x (Om.succ n) = E (x n, j)) :
    ∃ ρ : Fn N X K, ∀ s, G s → (∀ j, G (E (s, j)) → ρ (E (s, j)) < ρ s) ∧
      ∀ τ, τ < ρ s → ∃ j, G (E (s, j)) ∧ τ ≤ ρ (E (s, j)) := by
  -- `W σ` is the set of the nodes of rank at most `σ`
  let H : K → Fn N K (Fn N X Prop) → Fn N X Prop := fun σ F =>
    ⟨fun s => ∀ j, G (E (s, j)) → ∃ τ, τ < σ ∧ F τ (E (s, j)), by fun_prop⟩
  have hH : Df N (fun z : K × Fn N K (Fn N X Prop) => H z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨W, hWd, h⟩ := (IWO.wo (M := N) (α := K)).rec_ex (⟨fun _ => True, by fun_prop⟩ : Fn N X Prop) hH
  have hW : ∀ σ s, W σ s ↔ ∀ j, G (E (s, j)) → ∃ τ, τ < σ ∧ W τ (E (s, j)) := fun σ s => by
    obtain ⟨hc, e⟩ := h σ
    rw [e]
    refine forall₂_congr fun j _ => exists_congr fun τ => and_congr_right fun hτ => ?_
    have e2 : cut (fun a b : K => a < b) ⟨fun _ => True, by fun_prop⟩ σ W τ = W τ := by unfold cut; simp [hτ]
    change cut (fun a b : K => a < b) ⟨fun _ => True, by fun_prop⟩ σ W τ (E (s, j)) ↔ _
    rw [e2]
  -- each node has a rank
  have hex : ∀ s, G s → ∃ σ, W σ s := by
    by_contra hn
    push Not at hn
    obtain ⟨s₀, h0, h0'⟩ := hn
    obtain ⟨x, hx, -, hx'⟩ := dc (M := N) (α := X) (I := fun _ s => G s ∧ ∀ σ, ¬ W σ s) (R := fun _ s u => ∃ j, u = E (s, j))
      (by fun_prop) (by fun_prop) (x₀ := s₀) ⟨h0, h0'⟩ (by
        rintro - s ⟨-, hs⟩
        by_contra hn
        push Not at hn
        obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := T) (β := K) (R := fun j σ => G (E (s, j)) → W σ (E (s, j))) (by fun_prop)
          fun j => by
            by_cases hj : G (E (s, j))
            · by_contra hn'
              push Not at hn'
              exact hn (E (s, j)) ⟨hj, fun σ => (hn' σ).2⟩ j rfl
            · exact ⟨hK.ne.some, fun h => (hj h).elim⟩
        obtain ⟨b, hb⟩ := hK.bdd f hf
        exact hs b ((hW b s).2 fun j hj => ⟨f j, hb j, hf' j hj⟩))
    exact hwf ⟨⟨x, hx⟩, fun n => ⟨(hx' n).1.1, (hx' n).2⟩⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Escala.exists_least (N := N) (W := K) (γ := X) hK.ne.some (p := fun s σ => W σ s) (by fun_prop)
  refine ⟨⟨ρ, hρ⟩, fun s hs => ⟨fun j hj => ?_, fun τ hτ => ?_⟩⟩
  · obtain ⟨τ, hτ, hτ'⟩ := (hW _ s).1 (hρ' s (hex s hs)).1 j hj
    exact ((hρ' _ ⟨τ, hτ'⟩).2 τ hτ').trans_lt hτ
  · have hn : ¬ W τ s := fun h => absurd ((hρ' s (hex s hs)).2 τ h) (not_le.2 hτ)
    rw [hW] at hn
    push Not at hn
    obtain ⟨j, hj, hn⟩ := hn
    refine ⟨j, hj, ?_⟩
    by_contra hlt
    exact hn _ (not_le.1 hlt) (hρ' _ (hex _ hj)).1

/-- A tree without infinite branches gives a jump of the rank. -/
theorem jump_tree (hK : Reg N T K) (hR : Rk R) (E : Fn N (X × T) X) (C : Fn N (T × X) X) (D : Fn N (X × T) Prop) (G : Fn N X Prop)
    (r : X) (hCE : ∀ i s j, C (i, E (s, j)) = E (C (i, s), j)) (hD : ∀ s j i, D (s, i) → D (E (s, j), i))
    (hDc : ∀ s, Ctb N (fun i => D (s, i))) (hGC : ∀ s i, G s → ¬ D (s, i) → G (C (i, s))) (hr : G r)
    (hrC : ∀ i, C (i, r) = E (r, i)) (hwf : ¬ ∃ x : Fn N (Om N) X, ∀ n, G (x n) ∧ ∃ j, x (Om.succ n) = E (x n, j)) :
    ∃ b b' : K, b < b' ∧ R (b', ⟨fun _ => b, by fun_prop⟩) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rank hK E G hwf
  obtain ⟨w, hw⟩ := exists_om hK
  obtain ⟨ι, ι1, ι2, ι3⟩ := exists_shift hK w
  have hT : Nonempty T := hK.sq.ne
  -- a function that is small on `D` and has the rank of the node
  have key : ∀ σ, ∀ s, G s → ρ s = σ → ∀ f : Fn N T K, (∀ i, ¬ D (s, i) → ι (ρ (C (i, s))) ≤ f i) → (∀ i n, w n < f i) →
      ∃ q : Fn N T K, R (ι σ, f) ∧ R (ι σ, q) ∧ (∀ i, D (s, i) → ∃ n, q i = w n) ∧ ∀ i, ¬ D (s, i) → q i = ι (ρ (C (i, s))) := by
    refine IWO.ind (M := N) (by fun_prop) fun σ ih s hs hσ => ?_
    have main : ∀ f : Fn N T K, (∀ i, ¬ D (s, i) → ι (ρ (C (i, s))) ≤ f i) → (∀ i n, w n < f i) → R (ι σ, f) := fun f hf hf' => by
      refine (hR _ f).2 fun b hb => ?_
      rcases ι3 σ b hb with ⟨n, hn⟩ | ⟨τ, hτ, hb⟩
      · exact ⟨⟨fun _ => b, by fun_prop⟩, Rango.fnt_none fun i hi => hi (hn.trans_lt (hf' i n)),
          const_self hR hT b _ fun _ => le_rfl⟩
      · obtain ⟨j, hj, hjτ⟩ := (hρ s hs).2 τ (hσ ▸ hτ)
        obtain ⟨q, -, h1, h2, h3⟩ := ih (ρ (E (s, j))) (hσ ▸ (hρ s hs).1 j hj) (E (s, j)) hj rfl
          ⟨fun i => ι (ρ (C (i, E (s, j)))), by fun_prop⟩ (fun i _ => le_rfl) fun i n => ι1 _ n
        refine ⟨q, Rango.fnt_none fun i hi => hi ?_, hR.mono h1 (hb.trans (ι2.monotone hjτ)) (Rango.fnt_none fun i hi => hi le_rfl)⟩
        by_cases hi : D (E (s, j), i)
        · obtain ⟨n, hn⟩ := h2 i hi
          rw [hn]; exact hf' i n
        · have hi' : ¬ D (s, i) := fun h => hi (hD s j i h)
          rw [h3 i hi]
          refine (ι2 ?_).trans_le (hf i hi')
          have hg := hGC _ i hj hi
          rw [hCE] at hg ⊢
          exact (hρ _ (hGC s i hs hi')).1 j hg
    intro f hf hf'
    obtain ⟨t, ht⟩ := exists_inj (D := (⟨fun i => D (s, i), by fun_prop⟩ : Fn N T Prop)) (hDc s)
    let q : Fn N T K := ⟨fun i => if D (s, i) then w (t i) else ι (ρ (C (i, s))), by fun_prop⟩
    have q1 : ∀ i, D (s, i) → q i = w (t i) := fun i hi => ite_eq_left hi
    have q2 : ∀ i, ¬ D (s, i) → q i = ι (ρ (C (i, s))) := fun i hi => ite_eq_right hi
    refine ⟨q, main f hf hf', ?_, fun i hi => ⟨_, q1 i hi⟩, q2⟩
    exact absorb hR hw (⟨fun i => D (s, i), by fun_prop⟩ : Fn N T Prop) (ι σ) ⟨fun i => ι (ρ (C (i, s))), by fun_prop⟩ q t ht
      (fun i hi => (q2 i hi).ge) (fun i hi => (q1 i hi).ge) (main _ (fun i _ => le_rfl) fun i n => ι1 _ n)
  obtain ⟨q, -, h1, h2, h3⟩ := key (ρ r) r hr rfl ⟨fun i => ι (ρ (C (i, r))), by fun_prop⟩ (fun i _ => le_rfl) fun i n => ι1 _ n
  obtain ⟨b', hb, hmin⟩ := IWO.min (M := N) (p := fun b' => ι (ρ r) < b') (by fun_prop) (hK.reix.gt (ι (ρ r)))
  refine ⟨ι (ρ r), b', hb, (hR b' _).2 fun c hc => ⟨q, Rango.fnt_none fun i hi => hi ?_, hR.mono h1 ?_ (Rango.fnt_none fun i hi => hi le_rfl)⟩⟩
  · change q i < ι (ρ r)
    by_cases hi : D (r, i)
    · obtain ⟨n, hn⟩ := h2 i hi
      rw [hn]; exact ι1 _ n
    · rw [h3 i hi]
      refine ι2 ?_
      have hg := hGC r i hr hi
      rw [hrC] at hg ⊢
      exact (hρ r hr).1 i hg
  · by_contra hn
    exact absurd (hmin c (not_le.1 hn)) (not_le.2 hc)

end
end Salto
end Interna
