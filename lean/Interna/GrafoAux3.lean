import Interna.GrafoAux2

/-!
# Enumerations by a successor cardinal

Let `K` be the successor cardinal of `T` and `2 ^ T ≤ K`. The states with bounded words are enumerated by `K`
(`exists_states`), and there is a sequence of length `K` of pairs of a bound `β i` and a relation `R i` in which each map
`g : K × ω → K` is represented below a bound that is closed under `g` (`exists_rules`).
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Grafo

section
variable {N : Type} [SetModel N] {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- There is no last element. -/
theorem reg_gt (hK : Reg N T K) (b : K) : ∃ b', b < b' := by
  obtain ⟨b', hb'⟩ := hK.bdd (fun _ => b) (by fun_prop)
  exact ⟨b', hb' hK.sq.ne.some⟩

/-- A map from a type of size at most `T` is bounded. -/
theorem reg_bdd (hK : Reg N T K) {A : Type} [Cod N A] [hne : Nonempty A] (hA : Emb N A T) {f : A → K} (hf : Df N f) :
    ∃ b, ∀ a, f a < b := by
  obtain ⟨g, hg, hg'⟩ := hA.surj
  obtain ⟨b, hb⟩ := hK.bdd (fun t => f (g t)) (by fun_prop)
  refine ⟨b, fun a => ?_⟩
  obtain ⟨t, rfl⟩ := hg' a
  exact hb t

/-- Covers of the initial segments, as one map. -/
theorem reg_cov (hK : Reg N T K) : ∃ e : K → Fn N T K, Df N e ∧ ∀ b c, c ≤ b → ∃ t, e b t = c :=
  choice (M := N) (α := K) (β := Fn N T K) (R := fun b e => ∀ c, c ≤ b → ∃ t, e t = c) (by fun_prop) hK.cov

theorem reg_inf (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) : Emb N (Om N) K :=
  (hK.inf.trans Emb.sng).trans hpow

/-- `K` enumerates the pairs of an element of `K` and a subset of a set of size at most `T`. -/
theorem reg_code (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) {A : Type} [Cod N A] [Small N A] (hA : Emb N A T) :
    Emb N (K × Fn N A Prop) K :=
  (Sq.of_inf (reg_inf hK hpow)).le_prod (Emb.refl K) (hA.pow.trans hpow)

/-- The states with bounded words are enumerated by `K`. -/
theorem exists_states (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) :
    ∃ st : K → Wd N K × Om N, Df N st ∧ ∀ s : Wd N K × Om N, Nice s.1 → ∃ ξ, st ξ = s := by
  obtain ⟨e, he, he'⟩ := reg_cov hK
  have hne : Nonempty ((K × Fn N (Om N × T) Prop) × Om N) := ⟨((hK.ne.some, ⟨fun _ => True, by fun_prop⟩), Om.zero)⟩
  have h1 : Emb N ((K × Fn N (Om N × T) Prop) × Om N) K :=
    (Sq.of_inf (reg_inf hK hpow)).le_prod (reg_code hK hpow (hK.sq.le_prod hK.inf (Emb.refl T))) (reg_inf hK hpow)
  obtain ⟨g, hg, hg'⟩ := h1.surj
  refine ⟨fun ξ => (⟨fun z => ∃ t, (g ξ).1.2 (z.1, t) ∧ e (g ξ).1.1 t = z.2, by fun_prop⟩, (g ξ).2), ?_, ?_⟩
  · exact Df.pair (Df.lam (by fun_prop) _) (by fun_prop)
  · rintro ⟨w, l⟩ ⟨m, b, hb⟩
    obtain ⟨ξ, hξ⟩ := hg' ((b, ⟨fun z => w (z.1, e b z.2), by fun_prop⟩), l)
    refine ⟨ξ, ?_⟩
    simp only [hξ]
    refine Prod.ext (Fn.ext' ?_) rfl
    rintro ⟨d, c⟩
    refine propext ⟨?_, fun h => ?_⟩
    · rintro ⟨t, h1, rfl⟩; exact h1
    · obtain ⟨t, rfl⟩ := he' b c (hb d c h).2.le
      exact ⟨t, h, rfl⟩

/-- Above each element there is a bound that is closed under countably many maps. -/
theorem exists_closed (hK : Reg N T K) (g : Fn N (K × Om N) K) (b₀ : K) :
    ∃ b, b₀ < b ∧ ∀ ξ, ξ < b → ∀ r, g (ξ, r) < b := by
  obtain ⟨e, he, he'⟩ := reg_cov hK
  have hT := hK.sq.ne
  obtain ⟨F, hF, hF'⟩ := choice (M := N) (α := K) (β := K)
    (R := fun b b' => b < b' ∧ ∀ ξ, ξ ≤ b → ∀ r, g (ξ, r) < b') (by fun_prop) (by
      intro b
      obtain ⟨b₁, h₁⟩ := reg_gt hK b
      obtain ⟨b₂, h₂⟩ := reg_bdd hK (A := T × Om N) (hne := ⟨(hT.some, Om.zero)⟩) (hK.sq.le_prod (Emb.refl T) hK.inf)
        (f := fun z => g (e b z.1, z.2)) (by fun_prop)
      refine ⟨max b₁ b₂, h₁.trans_le (le_max_left _ _), fun ξ hξ r => ?_⟩
      obtain ⟨t, rfl⟩ := he' b ξ hξ
      exact (h₂ (t, r)).trans_le (le_max_right _ _))
  obtain ⟨s, hs, s0, ss⟩ := Om.rec_ex' (M := N) b₀ (F := fun _ b => F b) (by fun_prop)
  obtain ⟨b₁, h₁⟩ := reg_bdd hK (A := Om N) (hne := ⟨Om.zero⟩) hK.inf hs
  obtain ⟨b, hb, hb'⟩ := (inferInstance : IWO N K).min (p := fun b => ∀ n, s n < b) (by fun_prop) ⟨b₁, h₁⟩
  refine ⟨b, s0 ▸ hb Om.zero, fun ξ hξ r => ?_⟩
  have : ∃ n, ξ ≤ s n := by
    by_contra h
    push Not at h
    exact absurd (hb' ξ h) (not_le.2 hξ)
  obtain ⟨n, hn⟩ := this
  have := (hF' (s n)).2 ξ hn r
  rw [← ss] at this
  exact this.trans (hb _)

/-- All maps `K × ω → K` are represented on closed initial segments of `K` in one sequence of length `K`. -/
theorem exists_rules (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) (b₀ : K) :
    ∃ (β : K → K) (R : K × K × Om N × K → Prop), Df N β ∧ Df N R ∧
      ∀ g : Fn N (K × Om N) K, ∃ i, b₀ < β i ∧ ∀ ξ, ξ < β i → ∀ r, g (ξ, r) < β i ∧
        ∀ ξ', R (i, ξ, r, ξ') ↔ ξ' = g (ξ, r) := by
  obtain ⟨e, he, he'⟩ := reg_cov hK
  have hne : Nonempty (K × Fn N ((T × Om N) × T) Prop) := ⟨(b₀, ⟨fun _ => True, by fun_prop⟩)⟩
  have h1 : Emb N (K × Fn N ((T × Om N) × T) Prop) K :=
    reg_code hK hpow (hK.sq.le_prod (hK.sq.le_prod (Emb.refl T) hK.inf) (Emb.refl T))
  obtain ⟨q, hq, hq'⟩ := h1.surj
  refine ⟨fun i => (q i).1, fun z => ∃ t u, e (q z.1).1 t = z.2.1 ∧ e (q z.1).1 u = z.2.2.2 ∧ (q z.1).2 ((t, z.2.2.1), u),
    by fun_prop, by fun_prop, fun g => ?_⟩
  obtain ⟨b, hb, hb'⟩ := exists_closed hK g b₀
  obtain ⟨i, hi⟩ := hq' (b, ⟨fun z => g (e b z.1.1, z.1.2) = e b z.2, by fun_prop⟩)
  refine ⟨i, by simp only [hi]; exact hb, fun ξ hξ r => ?_⟩
  simp only [hi] at hξ ⊢
  refine ⟨hb' ξ hξ r, fun ξ' => ⟨?_, ?_⟩⟩
  · rintro ⟨t, u, rfl, rfl, h⟩
    exact h.symm
  · rintro rfl
    obtain ⟨t, rfl⟩ := he' b ξ hξ.le
    obtain ⟨u, hu⟩ := he' b _ (hb' _ hξ r).le
    exact ⟨t, u, rfl, hu, hu.symm⟩

end

end Grafo

end Interna
