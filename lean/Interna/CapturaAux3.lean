import Interna.CapturaAux2

/-!
# The inverse of the collapse of the closed set
-/

namespace Interna.Captura
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}
    {co : Fn N T Prop → T → T}

/-- `j` is the inverse of the collapse of `A`, whose order type is `τ`. -/
structure Jv (h : Mar N E Λ m co) (θ o : T) (A : Fn N T Prop) (τ : T) (j : T → T) : Prop where
  zero : ∀ z, ¬ z < o
  clo : Clo h θ o A
  df : Df N j
  mem : ∀ z, z < τ → A (j z)
  co_j : ∀ z, z < τ → co A (j z) = z
  j_co : ∀ x, A x → j (co A x) = x
  co_lt : ∀ x, A x → co A x < τ
  top : co A θ = τ

/-- A closed set has an inverse of its collapse. -/
theorem Clo.exists_jv {h : Mar N E Λ m co} {θ o : T} {A : Fn N T Prop} (hA : Clo h θ o A) (ho : ∀ z, ¬ z < o) :
    ∃ (τ : T) (j : T → T), Jv h θ o A τ j := by
  have hc := h.col
  have hinj : ∀ x y, A x → A y → co A x = co A y → x = y := fun x y hx hy e => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd e (hc.lt A x y hx h1).ne
    · exact h1
    · exact absurd e (hc.lt A y x hy h1).ne'
  have h1 : Df N (fun x => co A x) := hc.df.comp (f := fun x : T => (A, x)) (by fun_prop)
  obtain ⟨j, hj, hj'⟩ := choice (M := N) (α := T) (β := T) (R := fun z x => z < co A θ → A x ∧ co A x = z) (by fun_prop) fun z => by
    by_cases hz : z < co A θ
    · obtain ⟨x, hx, _, e⟩ := hc.sur A θ z hz
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨z, fun h => (hz h).elim⟩
  have h2 : ∀ x, A x → co A x < co A θ := fun x hx => hc.lt A x θ hx (hA.lt x hx)
  exact ⟨co A θ, j, ho, hA, hj, fun z hz => (hj' z hz).1, fun z hz => (hj' z hz).2, fun x hx => hinj _ _ (hj' _ (h2 x hx)).1 hx (hj' _ (h2 x hx)).2,
    h2, rfl⟩

/-- The part of `A` below `b`. -/
def bel (A : Fn N T Prop) (b : T) : Fn N T Prop := ⟨fun x => A x ∧ x < b, by fun_prop⟩

theorem co_bel (hc : Col N co) {A : Fn N T Prop} {b x : T} (hx : x ≤ b) : co (bel A b) x = co A x :=
  hc.congr fun _ hz => ⟨fun h1 => h1.1, fun h1 => ⟨h1, hz.trans_le hx⟩⟩

omit [LinearOrder T] in
theorem map_in {j : T → T} {S S' : T → Prop} (hS : ∀ x, S x → S' (j x)) : ∀ {n : ℕ} {v : Tp T n}, v.In S → (v.map j).In S'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨map_in hS hv.1, hS _ hv.2⟩

namespace Jv
variable {h : Mar N E Λ m co} {θ o τ : T} {A : Fn N T Prop} {j : T → T} (J : Jv h θ o A τ j)
include J

theorem lt_iff {x y : T} (hx : x < τ) (hy : y < τ) : j x < j y ↔ x < y := by
  have key : ∀ x y, y < τ → x < y → j x < j y := fun x y hy hxy => by
    have hx := hxy.trans hy
    refine not_le.1 fun h1 => ?_
    have h2 := h.col.mono A h1
    rw [J.co_j x hx, J.co_j y hy] at h2
    exact absurd hxy (not_lt.2 h2)
  refine ⟨fun h1 => ?_, key x y hy⟩
  rcases lt_trichotomy x y with h2 | rfl | h2
  · exact h2
  · exact (lt_irrefl _ h1).elim
  · exact (lt_asymm h1 (key y x hx h2)).elim

theorem le_iff {x y : T} (hx : x < τ) (hy : y < τ) : j x ≤ j y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, J.lt_iff hy hx]

/-- The elements of `A` are the images. -/
theorem ex {x : T} (hx : A x) : ∃ z, z < τ ∧ j z = x := ⟨co A x, J.co_lt x hx, J.j_co x hx⟩

theorem map_map : ∀ {n : ℕ} {v : Tp T n}, v.In (fun z => z < τ) → (v.map j).map (co A) = v
  | 0, _, _ => rfl
  | _ + 1, _, hv => Prod.ext (map_map hv.1) (J.co_j _ hv.2)

/-- The set `A` is closed. -/
theorem cer : Cer E Λ m 0 θ A := by
  refine ⟨fun y hy _ ψ hψ v hv hvy x hx => J.clo.wit ψ hψ y hy v hv hvy x hx, fun ψ hψ => ?_⟩
  rw [h.lad.zero] at hψ
  simp at hψ

theorem sat {n : ℕ} (φ : Fml n) (hφ : Ok (Λ m) φ) {y : T} (hy : y < τ) (v : Tp T n) (hv : v.In (fun z => z < y)) :
    Sl E y v φ ↔ Sl E (j y) (v.map j) φ := by
  have h1 := collapse_sat h J.clo.lt J.cer φ hφ (J.mem y hy) (v.map j) (map_in (fun x hx => J.mem x (hx.trans hy)) hv)
    (map_in (S := fun z => z < y) (S' := fun z => z < j y) (fun x hx => (J.lt_iff (hx.trans hy) hy).2 hx) hv)
  rw [J.map_map (hv.mono fun x hx => hx.trans hy), J.co_j y hy] at h1
  exact h1.symm

theorem wit (ψ : Σ n : ℕ, Fml (n + 1)) (hψ : ψ ∈ Λ m) {y : T} (hy : y < τ) (v : Tp T ψ.1) (hv : v.In (fun z => z < y)) {x : T}
    (hx : Lw E y v ψ.2 x) : Lw E (j y) (v.map j) ψ.2 (j x) := by
  have h1 := collapse_lw h J.clo.lt J.cer ψ.2 (h.lad.ok_top ψ hψ) (J.mem y hy) (v.map j) (map_in (fun x hx => J.mem x (hx.trans hy)) hv)
    (map_in (S := fun z => z < y) (S' := fun z => z < j y) (fun x hx => (J.lt_iff (hx.trans hy) hy).2 hx) hv) (J.mem x (hx.1.trans hy))
  rw [J.map_map (hv.mono fun x hx => hx.trans hy), J.co_j y hy, J.co_j x (hx.1.trans hy)] at h1
  exact h1.2 hψ hx

/-! ## Hulls -/

theorem cer_bel {k : ℕ} {r : T} (hr : A r) : Cer E Λ m k r (bel A r) := by
  refine ⟨fun y hy hyr ψ hψ v hv hvy x hx => ⟨J.clo.wit ψ hψ y hy.1 v (hv.mono fun _ h => h.1) hvy x hx, hx.1.trans hyr⟩,
    fun ψ hψ v hv hvy x hx => ⟨J.clo.wit ψ (h.lad.le k hψ) r hr v (hv.mono fun _ h => h.1) hvy x hx, hx.1⟩⟩

/-- Hulls whose generators are images. -/
theorem hul0 (k : ℕ) {r : T} (hr : r < τ) (b b' : Fn N T Prop) (hb : ∀ x, b x → x < r) (hb' : IsIm j b b') {x : T} (hx : x < r) :
    Hl N E Λ m k r o b x ↔ Hl N E Λ m k (j r) o b' (j x) := by
  have e : ∀ z, z < r → co (bel A (j r)) (j z) = z := fun z hz => by
    rw [co_bel h.col ((J.lt_iff (hz.trans hr) hr).2 hz).le, J.co_j z (hz.trans hr)]
  have er : co (bel A (j r)) (j r) = r := by rw [co_bel h.col le_rfl, J.co_j r hr]
  have hm : ∀ z, z < r → bel A (j r) (j z) := fun z hz => ⟨J.mem z (hz.trans hr), (J.lt_iff (hz.trans hr) hr).2 hz⟩
  have h1 := collapse_hl (δ := o) (a := b') (a' := b) h (H := bel A (j r)) (ξ := j r) (fun _ hx => hx.2) (J.cer_bel (k := k) (J.mem r hr))
    (fun z hz => (J.zero z hz).elim) (not_lt.1 (J.zero _)) (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (hb' z).1 hz
      exact hm w (hb w hw)) (fun y => by
      constructor
      · exact fun hy => ⟨j y, (hb' _).2 ⟨y, hy, rfl⟩, (e y (hb y hy)).symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (hb' x).1 hx
        rwa [e w (hb w hw)]) (hm x hx)
  rw [er, e x hx] at h1
  exact h1.symm

/-- The images of data are data in `A`. -/
theorem ind {r δ : T} {a a' : Fn N T Prop} (hr : r < τ) (hδ : δ ≤ r) (ha : Fnt N a) (har : ∀ x, a x → x < r) (haa : IsIm j a a') :
    InD A (j r, j δ, a') := by
  refine ⟨J.mem r hr, J.mem δ (hδ.trans_lt hr), (ha.ctb.image J.df).mono fun y hy => (haa y).1 hy, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (haa y).1 hy
    exact J.mem x ((har x hx).trans hr)
  · obtain ⟨x, hx, rfl⟩ := (haa y).1 hy
    exact (J.lt_iff ((har x hx).trans hr) hr).2 (har x hx)

theorem hul {k : ℕ} (hk : k ≤ m) {r δ : T} {a a' : Fn N T Prop} (hr : r < τ) (hδ : δ ≤ r) (ha : Fnt N a) (har : ∀ x, a x → x < r) (haa : IsIm j a a')
    {x : T} (hx : x < r) : Hl N E Λ m k r δ a x ↔ Hl N E Λ m k (j r) (j δ) a' (j x) := by
  have hδτ := hδ.trans_lt hr
  have hj := J.df
  let b : Fn N T Prop := ⟨fun z => z < δ ∨ a z, by fun_prop⟩
  let b' : Fn N T Prop := ⟨fun z => (∃ x, x < δ ∧ z = j x) ∨ a' z, by fun_prop⟩
  have h1 := J.hul0 k hr b b' (fun z hz => hz.elim (fun h => h.trans_le hδ) (har z)) (fun y => by
    constructor
    · rintro (⟨z, hz, rfl⟩ | hy)
      · exact ⟨z, Or.inl hz, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := (haa y).1 hy
        exact ⟨z, Or.inr hz, rfl⟩
    · rintro ⟨z, hz | hz, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ((haa _).2 ⟨z, hz, rfl⟩)) hx
  have h2 : Hl N E Λ m k r δ a x ↔ Hl N E Λ m k r o b x := by
    refine ⟨fun h3 => ⟨h3.1, fun H hH hc => h3.2 H (fun z hz hz' => hH z hz (Or.inr hz')) hc⟩,
      fun h3 => ⟨h3.1, fun H hH hc => h3.2 H (fun z hz hz' => hH z hz ?_) hc⟩⟩
    exact hz'.elim (fun h => (J.zero z h).elim) id
  rw [h2, h1]
  constructor
  · refine fun h3 => ⟨h3.1, fun H hH hc => h3.2 H (fun z hz hz' => hH z hz ?_) hc⟩
    rcases hz' with h4 | ⟨w, hw, rfl⟩ | h4
    · exact (J.zero z h4).elim
    · exact Or.inl ((J.lt_iff (hw.trans hδτ) hδτ).2 hw)
    · exact Or.inr h4
  · intro h3
    obtain ⟨t, ht, h4⟩ := J.clo.fin k hk (j r, j δ, a') (J.ind hr hδ ha har haa) (j x) (J.mem x (hx.trans hr)) h3
    have h4 : Hl N E Λ m k (j r) o (sup t (j δ) a') (j x) := h4
    refine h4.mono h.jer.df le_rfl fun z hz => ?_
    rcases hz with ⟨h5, n, rfl⟩ | h5
    · obtain ⟨w, hw, e⟩ := J.ex (ht n)
      rw [← e] at h5 ⊢
      exact Or.inl ⟨w, (J.lt_iff hw hδτ).1 h5, rfl⟩
    · exact Or.inr h5

end Jv
end

end Interna.Captura
