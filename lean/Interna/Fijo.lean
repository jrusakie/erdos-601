import Interna.Levanta

/-!
# Fixed points of the lifted embedding

Let `J` be the limit map of the captured hulls at `ξ`, and let `ζ < ξ` be the successor cardinal of `C`, where `C` has at most `C` maps from the elements less
than `θ`. An element `w < J z` is a value `u i t` for a hull that contains `z` and some `t < j (co z) < θ`, and it is determined by `t` and by the part of
the hull below `z`. This part has at most `θ` elements. So for `z < ζ` there are at most `C` elements less than `J z`, and `J z < ζ`. A hull has at most `θ` elements,
so its part below `ζ` is bounded below `ζ`, and `J` is continuous at `ζ`. Hence `J ζ = ζ`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Fijo

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

omit [Small N T] [LinearOrder T] [IWO N T] in
/-- One element can be added to a finite set. -/
theorem fnt_insert {s : Fn N T Prop} (hs : Fnt N s) (a : T) : Fnt N (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := hs
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro b (hb | rfl)
  · obtain ⟨k, hk, hkb⟩ := he b hb
    refine ⟨k, hk.trans (Om.lt_succ_self n), ?_⟩
    change (if k = n then a else e k) = b
    rw [ite_eq_right (ne_of_lt hk)]; exact hkb
  · refine ⟨n, Om.lt_succ_self n, ?_⟩
    change (if n = n then b else e n) = b
    rw [ite_eq_left rfl]

omit [IWO N T] in
/-- The index with one more generator. -/
theorem exists_insert {τ ξ z : T} (hz : z < ξ) (i : Ix N τ ξ) : ∃ i' : Ix N τ ξ, Ix.le i i' ∧ i'.1.2 z :=
  ⟨⟨(i.1.1, ⟨fun b => i.1.2 b ∨ b = z, by fun_prop⟩), i.2.1, fnt_insert i.2.2.1 z, fun x hx => hx.elim (i.2.2.2 x) fun e => e ▸ hz⟩,
    ⟨le_rfl, fun _ hx => Or.inl hx⟩, Or.inr rfl⟩

/-- A strictly increasing map does not decrease the elements. -/
theorem le_of_incr {J : T → T} (hJ : Df N J) {ξ : T} (h : ∀ x y, x < y → y < ξ → J x < J y) : ∀ z, z < ξ → z ≤ J z := by
  refine IWO.ind (M := N) (p := fun z => z < ξ → z ≤ J z) (by fun_prop) fun z ih hz => ?_
  by_contra hc
  have h1 : J z < z := not_le.1 hc
  exact absurd (h _ _ h1 hz) (not_lt.2 (ih _ h1 (h1.trans hz)))

/-- The successor cardinal of `C` does not embed in `C`. -/
theorem not_emb {C K : Type} [Cod N C] [Small N C] [Cod N K] [Small N K] [LinearOrder K] [IWO N K] (hR : Reg N C K) : ¬ Emb N K C := fun h => by
  have := hR.ne
  obtain ⟨g, hg, hg'⟩ := h.surj
  obtain ⟨b, hb⟩ := hR.bdd g hg
  obtain ⟨c, hc⟩ := hg' b
  exact absurd (hb c) (by rw [hc]; exact lt_irrefl _)

variable {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {τ ξ : T}

/-- The hulls are definable from their indices. -/
theorem df_hi : Df N (fun i : Ix N τ ξ => h.hi k i) := by
  unfold Mar.hi Mar.hl
  exact Df.lam ((df_hl h.jer.df Λ m k).comp (f := fun z : Ix N τ ξ × T => (((ξ, z.1.1.1), z.1.1.2), z.2)) (by fun_prop)) _

/-- The generators belong to the hull. -/
theorem hi_gen (i : Ix N τ ξ) {z : T} (hz : i.1.2 z) : h.hi k i z := Hl.gen (i.2.2.2 z hz) (Or.inr hz)

end

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
  {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {θ τ ξ ξ' : T} {j J : T → T} (hj : Cap h θ τ j)
  (hC : Chi h k τ ξ) {s : Ix N τ ξ × Ix N τ ξ → T → T} (hs : Sst h k τ ξ j s) {u : Ix N τ ξ → T → T}
  (hu : Lmt N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s ξ' u) (hJ : Lev h k τ ξ ξ' j J u)

include hC in
theorem co_lt (i : Ix N τ ξ) {z : T} (hz : z < ξ) : co (h.hi k i) z < τ :=
  lt_of_le_of_lt (h.col.mono _ (le_of_lt hz)) (hC i)

include hj hC in
theorem jco_lt (i : Ix N τ ξ) {z : T} (hz : h.hi k i z) : j (co (h.hi k i) z) < j (co (h.hi k i) ξ) :=
  hj.lt _ _ (h.col.lt _ _ _ hz hz.1) (hC i)

include hs hu hJ

/-- The elements less than `J z` are given by the hulls that contain `z`. -/
theorem below {z w : T} (hz : z < ξ) (hw : w < J z) : ∃ i t, h.hi k i z ∧ t < j (co (h.hi k i) z) ∧ u i t = w := by
  obtain ⟨i₀, t₀, ht₀, rfl⟩ := hu.sur w (hw.trans (hJ.into z hz))
  obtain ⟨i, hi, hiz⟩ := exists_insert hz i₀
  have hH := hi_gen (k := k) h i hiz
  have ht := hs.into i₀ i hi t₀ ht₀
  have e := hu.coh i₀ i hi t₀ ht₀
  refine ⟨i, s (i₀, i) t₀, hH, ?_, e⟩
  by_contra hc
  rw [← e, hJ.raw i z hH] at hw
  rcases le_iff_lt_or_eq.1 (not_lt.1 hc) with h1 | h1
  · exact absurd (hu.lt i _ _ h1 ht) (not_lt.2 (le_of_lt hw))
  · rw [h1] at hw; exact lt_irrefl _ hw

include hj hC

omit hJ in
/-- The value `u i t` for `t < j (co z)` depends only on the part of the hull below `z`. -/
theorem local_u {i₁ i₂ : Ix N τ ξ} {z t : T} (h1 : h.hi k i₁ z) (h2 : h.hi k i₂ z) (e : ∀ x, x < z → (h.hi k i₁ x ↔ h.hi k i₂ x))
    (ht : t < j (co (h.hi k i₁) z)) : u i₁ t = u i₂ t := by
  obtain ⟨i', hi1, hi2⟩ := hs.dir i₁ i₂
  have ht' : t < j (co (h.hi k i₂) z) := by rwa [← h.col.congr e]
  have e1 := hu.coh i₁ i' hi1 t (ht.trans (jco_lt h hj hC i₁ h1))
  have e2 := hu.coh i₂ i' hi2 t (ht'.trans (jco_lt h hj hC i₂ h2))
  rw [← e1, ← e2, hs.loc i₁ i₂ i' hi1 hi2 z h1 h2 e t ht]

/-- There are few elements less than `J z`, for `z < ζ`. -/
theorem few (hτθ : τ ≤ θ) {ζ : T} (hζ : ζ < ξ) {C : Type} [Cod N C] [Small N C] (hR : Reg N C {x : T // x < ζ}) (hθ : Emb N {x : T // x < θ} C)
    (hpow : Emb N (Fn N {x : T // x < θ} C) C) {z : T} (hz : z < ζ) : Emb N {w : T // w < J z} C := by
  have hzξ := hz.trans hζ
  obtain ⟨e, he⟩ := hR.cov ⟨z, hz⟩
  have hhi := df_hi (k := k) h (τ := τ) (ξ := ξ)
  have hcd := h.col.df
  have hud := hu.df
  have hjd := hj.df
  have hco : Df N (fun i : Ix N τ ξ => co (h.hi k i) z) := hcd.comp (f := fun i : Ix N τ ξ => (h.hi k i, z)) (by fun_prop)
  let P : {w : T // w < J z} → Fn N {x : T // x < θ} C × {x : T // x < θ} → Prop := fun w g =>
    ∃ i : Ix N τ ξ, h.hi k i z ∧ g.2.1 < j (co (h.hi k i) z) ∧ u i g.2.1 = w.1 ∧ ∀ y, y < z → (h.hi k i y ↔ ∃ x, (e (g.1 x)).1 = y)
  have hP : Df N (fun q : {w : T // w < J z} × Fn N {x : T // x < θ} C × {x : T // x < θ} => P q.1 q.2) := by
    simp only [P]
    have h1 : Df N (fun q : ({w : T // w < J z} × Fn N {x : T // x < θ} C × {x : T // x < θ}) × Ix N τ ξ => u q.2 q.1.2.2.1) :=
      hud.comp (f := fun q : ({w : T // w < J z} × Fn N {x : T // x < θ} C × {x : T // x < θ}) × Ix N τ ξ => (q.2, q.1.2.2.1)) (by fun_prop)
    fun_prop
  obtain ⟨F, hF, hF'⟩ := choice (M := N) hP fun w => by
    obtain ⟨i, t, h1, h2, h3⟩ := below h hs hu hJ hzξ w.2
    have ht : t < θ := h2.trans (hj.into _ (co_lt h hC i hzξ))
    -- an enumeration of the part of the hull below `z`
    have hci : Df N (co (h.hi k i)) := hcd.comp (f := fun x : T => (h.hi k i, x)) (by fun_prop)
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := {x : T // x < θ}) (β := C)
      (R := fun x c => (∀ y, h.hi k i y → y < z → co (h.hi k i) y = x.1 → (e c).1 = y) ∧
        ((e c).1 < z → h.hi k i (e c).1)) (by fun_prop) fun x => by
        by_cases hx : ∃ y, h.hi k i y ∧ y < z ∧ co (h.hi k i) y = x.1
        · obtain ⟨y, hy, hyz, hyx⟩ := hx
          obtain ⟨c, hc⟩ := he ⟨y, hyz.trans hz⟩ (le_of_lt hyz)
          have hc' : (e c).1 = y := congrArg Subtype.val hc
          refine ⟨c, fun y' hy' _ hyx' => ?_, fun _ => hc'.symm ▸ hy⟩
          rw [hc']
          rcases lt_trichotomy y y' with h4 | h4 | h4
          · exact absurd (h.col.lt _ _ _ hy h4) (by rw [hyx, hyx']; exact lt_irrefl _)
          · exact h4
          · exact absurd (h.col.lt _ _ _ hy' h4) (by rw [hyx, hyx']; exact lt_irrefl _)
        · obtain ⟨c, hc⟩ := he ⟨z, hz⟩ le_rfl
          have hc' : (e c).1 = z := congrArg Subtype.val hc
          exact ⟨c, fun y hy hyz hyx => (hx ⟨y, hy, hyz, hyx⟩).elim, fun h4 => (lt_irrefl _ (hc' ▸ h4)).elim⟩
    refine ⟨(⟨g, hg⟩, ⟨t, ht⟩), i, h1, h2, h3, fun y hy => ⟨fun hy' => ?_, ?_⟩⟩
    · exact ⟨⟨co (h.hi k i) y, (co_lt h hC i (hy.trans hzξ)).trans_le hτθ⟩, (hg' _).1 y hy' hy rfl⟩
    · rintro ⟨x, rfl⟩
      exact (hg' x).2 hy
  have hinj : Emb N {w : T // w < J z} (Fn N {x : T // x < θ} C × {x : T // x < θ}) := by
    refine ⟨F, hF, fun w w' hww => Subtype.ext ?_⟩
    obtain ⟨i, h1, h2, h3, h4⟩ := hF' w
    obtain ⟨i', h1', _, h3', h4'⟩ := hF' w'
    rw [← hww] at h3' h4'
    rw [← h3, ← h3']
    exact local_u h hj hC hs hu h1 h1' (fun x hx => (h4 x hx).trans (h4' x hx).symm) h2
  exact hinj.trans (hR.sq.le_prod hpow hθ)

end

end Fijo

open Fijo in
/-- If `ζ` is the successor cardinal of `C` and there are at most `C` functions from the elements less than `θ` to `C`, then `ζ` is fixed. -/
theorem lev_fix {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
    {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (hk : k ≤ m) {θ τ ξ ξ' : T} {j J : T → T} (hj : Cap h θ τ j) (hτ : τ ≤ ξ) (hτθ : τ ≤ θ)
    (hC : Chi h k τ ξ) {s : Ix N τ ξ × Ix N τ ξ → T → T} (hs : Sst h k τ ξ j s) {u : Ix N τ ξ → T → T}
    (hu : Lmt N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s ξ' u) (hJ : Lev h k τ ξ ξ' j J u)
    {ζ : T} (hζ : ζ < ξ) (hne : ∃ x, x < τ) {C : Type} [Cod N C] [Small N C] (hR : Reg N C {x : T // x < ζ}) (hθ : Emb N {x : T // x < θ} C)
    (hpow : Emb N (Fn N {x : T // x < θ} C) C) : J ζ = ζ := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (le_of_incr hJ.df hJ.lt ζ hζ)
  obtain ⟨i, t, h1, h2, h3⟩ := below h hs hu hJ hζ hlt
  -- the part of the hull below `ζ` is bounded
  have hb : ∃ z, z < ζ ∧ ∀ x, h.hi k i x → x < ζ → x < z := by
    obtain ⟨f, hf, hf'⟩ := hθ
    have hci : Df N (co (h.hi k i)) := h.col.df.comp (f := fun x : T => (h.hi k i, x)) (by fun_prop)
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := C) (β := {x : T // x < ζ})
      (R := fun c y => ∀ y' : {x : T // x < ζ}, h.hi k i y'.1 → (∃ x : {x : T // x < θ}, x.1 = co (h.hi k i) y'.1 ∧ f x = c) → y = y')
      (by fun_prop) fun c => by
        by_cases hx : ∃ y' : {x : T // x < ζ}, h.hi k i y'.1 ∧ ∃ x : {x : T // x < θ}, x.1 = co (h.hi k i) y'.1 ∧ f x = c
        · obtain ⟨y, hy, x, hxy, hxc⟩ := hx
          refine ⟨y, fun y' hy' => ?_⟩
          rintro ⟨x', hxy', hxc'⟩
          have e : co (h.hi k i) y.1 = co (h.hi k i) y'.1 := by rw [← hxy, ← hxy', hf' (hxc.trans hxc'.symm)]
          rcases lt_trichotomy y.1 y'.1 with h4 | h4 | h4
          · exact absurd (h.col.lt _ _ _ hy h4) (by rw [e]; exact lt_irrefl _)
          · exact Subtype.ext h4
          · exact absurd (h.col.lt _ _ _ hy' h4) (by rw [e]; exact lt_irrefl _)
        · exact ⟨hR.ne.some, fun y' hy' hx' => (hx ⟨y', hy', hx'⟩).elim⟩
    obtain ⟨b, hb⟩ := hR.bdd g hg
    refine ⟨b.1, b.2, fun x hx hxζ => ?_⟩
    have hxθ : co (h.hi k i) x < θ := (co_lt h hC i (hxζ.trans hζ)).trans_le hτθ
    have := hb (f ⟨_, hxθ⟩)
    rw [hg' (f ⟨_, hxθ⟩) ⟨x, hxζ⟩ hx ⟨⟨_, hxθ⟩, rfl, rfl⟩] at this
    exact this
  obtain ⟨z, hz, hzb⟩ := hb
  obtain ⟨i', hi, hiz⟩ := exists_insert (hz.trans hζ) i
  have hH := hi_gen (k := k) h i' hiz
  have h4 := hs.cof i i' hi z ζ h1 hH hzb t h2
  have h5 := hu.lt i' _ _ h4 (jco_lt h hj hC i' hH)
  rw [hu.coh i i' hi t (h2.trans (jco_lt h hj hC i h1)), h3, ← hJ.raw i' z hH] at h5
  -- so `ζ < J z`, but there are few elements less than `J z`
  have h6 := few h hj hC hs hu hJ hτθ hζ hR hθ hpow hz
  exact not_emb hR (Emb.trans ⟨fun x => ⟨x.1, x.2.trans h5⟩, by fun_prop, fun x y hxy => Subtype.ext (congrArg (fun w : {w : T // w < J z} => w.1) hxy)⟩ h6)

end Interna
