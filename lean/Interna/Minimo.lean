import Interna.Colapso
import Interna.GrafoAux

/-!
# A least level with a large hull

If some hull at a level `ξ`, with finitely many generators beyond an initial segment shorter than `τ`, contains all the elements less than `τ`, we take the
least such level, and then the least step. A hull whose order type is at least `τ` gives, after the collapse, a large hull at the level of its order type
(`Minimo.cub_of_large`). At step zero a large hull is contained in a hull at the level of its greatest generator (`Minimo.cub_zero`).
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]
  {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {τ : T}

namespace Minimo

/-- A tuple in two sets is in the intersection. -/
theorem in_and {A : Type} {U U' : A → Prop} : ∀ {n : ℕ} {v : Tp A n}, v.In U → v.In U' → v.In (fun x => U x ∧ U' x)
  | 0, _, _, _ => trivial
  | _ + 1, _, h, h' => ⟨in_and h.1 h'.1, h.2, h'.2⟩

/-- The existence of a large hull at the level `ξ` is a definable property of `ξ`. -/
theorem df_cub (hE : Df N (fun z : T × T => E z.1 z.2)) (Λ : ℕ → Ws) (m k : ℕ) (τ : T) : Df N (fun ξ : T => Cub N E Λ m k τ ξ) := by
  have h : Df N (fun z : (T × (T × Fn N T Prop)) × T => Hl N E Λ m k z.1.1 z.1.2.1 z.1.2.2 z.2) :=
    (df_hl hE Λ m k).comp (f := fun z : (T × (T × Fn N T Prop)) × T => (((z.1.1, z.1.2.1), z.1.2.2), z.2)) (by fun_prop)
  have h' : Df N (fun ξ : T => τ ≤ ξ ∧ ∃ i : T × Fn N T Prop, (i.1 < τ ∧ Fnt N i.2 ∧ ∀ x, i.2 x → x < ξ) ∧
      ∀ x, x < τ → Hl N E Λ m k ξ i.1 i.2 x) := by fun_prop
  refine h'.congrP fun ξ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-- A hull whose order type `r` is at least `τ` is isomorphic to the level `r`, and this level is a large hull. -/
theorem cub_of_large {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {k : ℕ} {ξ : T} (i : Ix N τ ξ) (hi : τ ≤ co (h.hi k i) ξ) :
    Cub N E Λ m k τ (co (h.hi k i) ξ) := by
  obtain ⟨⟨δ, a⟩, hδ, ha, haξ⟩ := i
  have hrξ : co (h.hl k ξ δ a) ξ ≤ ξ := h.col.le _ _
  have hδξ : δ ≤ ξ := hδ.le.trans (hi.trans hrξ)
  have hcd : Df N (fun x => co (h.hl k ξ δ a) x) := h.col.df.comp (f := fun x : T => (h.hl k ξ δ a, x)) (by fun_prop)
  have haH : ∀ x, a x → h.hl k ξ δ a x := fun x hx => Hl.gen (haξ x hx) (Or.inr hx)
  let a' : Fn N T Prop := ⟨fun y => ∃ x, a x ∧ y = co (h.hl k ξ δ a) x, by fun_prop⟩
  refine ⟨hi, ⟨(δ, a'), hδ, ha.image hcd, ?_⟩, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h.col.lt _ _ _ (haH x hx) (haξ x hx)
  · exact collapse_full h (H := h.hl k ξ δ a) (fun x hx => Hl.lt hx) (Hl.cer h.jer.df) hδξ (fun x => Iff.rfl) haξ (fun y => Iff.rfl)
      (hx.trans_le hi)

/-- If the hulls at `ξ` for the step `k` are not all small, then there is a large hull at some level `r ≤ ξ` for the same step. -/
theorem exists_cub {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {k : ℕ} {ξ : T} (hC : ¬ Chi h k τ ξ) :
    ∃ r, r ≤ ξ ∧ Cub N E Λ m k τ r := by
  unfold Chi at hC
  push Not at hC
  obtain ⟨i, hi⟩ := hC
  exact ⟨_, h.col.le _ _, cub_of_large h i hi⟩

/-- At step zero a large hull at `ξ` gives a large hull at a smaller level, the greatest generator, for the last step. -/
theorem cub_zero (hE : Df N (fun z : T × T => E z.1 z.2)) (h0 : Λ 0 = []) (hτ : ∀ x, x < τ → ∃ y, x < y ∧ y < τ) {ξ : T}
    (hC : Cub N E Λ m 0 τ ξ) : ∃ ζ, ζ < ξ ∧ Cub N E Λ m m τ ζ := by
  obtain ⟨hτξ, ⟨⟨δ, a⟩, hδ, ha, haξ⟩, hH⟩ := hC
  simp only at hδ ha haξ hH
  by_cases hlow : ∀ x, a x → x < τ
  · -- all generators are less than some `c < τ`; the elements less than `c` are a closed set
    exfalso
    obtain ⟨b, hb, hδb, hab⟩ := Fnt.bdd a.df ha hδ hlow
    obtain ⟨c, hbc, hc⟩ := hτ b hb
    refine lt_irrefl c (Hl.min (H := fun z => z < c) (by fun_prop) ?_ ?_ (hH c hc))
    · rintro z - (hz | hz)
      · exact hz.trans (hδb.trans_lt hbc)
      · exact (hab z hz).trans_lt hbc
    · refine ⟨fun y hy _ ψ _ v _ _ x hx => hx.1.trans hy, fun ψ hψ => ?_⟩
      rw [h0] at hψ
      exact absurd hψ (by simp)
  · push Not at hlow
    obtain ⟨x₀, hx₀, hτx⟩ := hlow
    obtain ⟨ζ, hζ, hmax⟩ := Grafo.fnt_max (β := fun x : T => x) (by fun_prop) a ha ⟨x₀, hx₀⟩
    have hτζ : τ ≤ ζ := hτx.trans (hmax x₀ hx₀)
    let b : Fn N T Prop := ⟨fun x => a x ∧ ¬ x = ζ, by fun_prop⟩
    have hbζ : ∀ x, b x → x < ζ := fun x hx => lt_of_le_of_ne (hmax x hx.1) hx.2
    have hKd : Df N (fun x => Hl N E Λ m m ζ δ b x) := (df_hl hE Λ m m).comp (f := fun x : T => (((ζ, δ), b), x)) (by fun_prop)
    have hK : Cer E Λ m m ζ (Hl N E Λ m m ζ δ b) := Hl.cer hE
    refine ⟨ζ, haξ ζ hζ, hτζ, ⟨(δ, b), hδ, ha.mono fun x hx => hx.1, hbζ⟩, fun x hx => ?_⟩
    -- the hull at `ζ`, together with `ζ`, is closed
    have hcl : Cer E Λ m 0 ξ (fun x => x = ζ ∨ Hl N E Λ m m ζ δ b x) := by
      refine ⟨fun y hy _ ψ hψ v hv hvy x hx => Or.inr ?_, fun ψ hψ => ?_⟩
      · have hyζ : y ≤ ζ := hy.elim (fun e => e.le) fun h => h.1.le
        have hvK : v.In (Hl N E Λ m m ζ δ b) :=
          Tp.In.mono (U := fun z => (z = ζ ∨ Hl N E Λ m m ζ δ b z) ∧ z < y)
            (fun z hz => hz.1.resolve_left (hz.2.trans_le hyζ).ne) (in_and hv hvy)
        rcases hy with rfl | hy
        · exact hK.2 ψ hψ v hvK hvy x hx
        · exact hK.1 y hy hy.1 ψ hψ v hvK hvy x hx
      · rw [h0] at hψ
        exact absurd hψ (by simp)
    refine (Hl.min (H := fun x => x = ζ ∨ Hl N E Λ m m ζ δ b x) (by fun_prop) ?_ hcl (hH x hx)).resolve_left (hx.trans_le hτζ).ne
    rintro z - (hz | hz)
    · exact Or.inr (Hl.gen (hz.trans (hδ.trans_le hτζ)) (Or.inl hz))
    · by_cases e : z = ζ
      · exact Or.inl e
      · exact Or.inr (Hl.gen (hbζ z ⟨hz, e⟩) (Or.inr ⟨hz, e⟩))

end Minimo

/-- If some hull at some level contains all the elements less than `τ`, there is a least such level and, for this level, a least such step. The step is not
zero, and the hulls at this level for the previous step are small. -/
theorem exists_min [Nonempty T] {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (hτ : ∀ x, x < τ → ∃ y, x < y ∧ y < τ) (hne : ∃ x, x < τ)
    (hC : ∃ ξ k, k ≤ m ∧ Cub N E Λ m k τ ξ) :
    ∃ ξ k, k < m ∧ Cub N E Λ m (k + 1) τ ξ ∧ Chi h k τ ξ := by
  classical
  -- the least level
  have hd : Df N (fun ξ : T => ∃ k, k ≤ m ∧ Cub N E Λ m k τ ξ) := by
    refine (Df.allList (N := N) (List.range (m + 1)) (p := fun k ξ => ¬ Cub N E Λ m k τ ξ)
      fun k _ => (Minimo.df_cub h.jer.df Λ m k τ).not).not.congrP fun ξ => ?_
    simp only [List.mem_range, Nat.lt_succ_iff]
    push Not
    rfl
  obtain ⟨ξ, hξ, hmin⟩ := IWO.min (M := N) hd hC
  -- the least step
  obtain ⟨hk, hCk⟩ := Nat.find_spec hξ
  have hkmin := fun k => Nat.find_min (m := k) hξ
  generalize Nat.find hξ = k at hk hCk hkmin
  cases k with
  | zero =>
    obtain ⟨ζ, hζ, hζC⟩ := Minimo.cub_zero h.jer.df h.lad.zero hτ hCk
    exact absurd (hmin ζ ⟨m, le_rfl, hζC⟩) (not_le.2 hζ)
  | succ k =>
    refine ⟨ξ, k, hk, hCk, by_contra fun hchi => ?_⟩
    obtain ⟨r, hr, hrC⟩ := Minimo.exists_cub h hchi
    have hkm : k ≤ m := (Nat.le_succ k).trans hk
    obtain rfl : ξ = r := le_antisymm (hmin r ⟨k, hkm, hrC⟩) hr
    exact hkmin k (Nat.lt_succ_self k) ⟨hkm, hrC⟩

/-- If no hull contains all the elements less than `τ`, then all hulls are small. -/
theorem chi_of_not {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (hC : ¬ ∃ ξ k, k ≤ m ∧ Cub N E Λ m k τ ξ) {ξ : T}
    {k : ℕ} (hk : k ≤ m) : Chi h k τ ξ := by
  by_contra hchi
  obtain ⟨r, _, hr⟩ := Minimo.exists_cub h hchi
  exact hC ⟨r, k, hk, hr⟩

end

end Interna
