import Interna.Captura
import Interna.Fijo
import Interna.Punto
import Interna.Codigo
import Interna.CubreL
import Interna.CubiertaAux

/-!
# Covering countable sets

If no nonempty well-ordered set of the constructible structure has free sequences there, then every countable set of ordinals less than `θ`, where `θ` is a limit
greater than the continuum, is covered by a constructible set of size less than `θ`.

Let `j` be a captured embedding whose range contains the given countable set, with domain `τ ≤ θ`. If some hull with few generators contains all the elements less
than `τ`, then `j` is lifted to the least level with such a hull, and the images of the generators generate a constructible set that contains the range of `j`
(`Cubierta.cover_large`). Otherwise `j` can be lifted to every level. If `j` is the identity, then the range of `j` is an ordinal (`Cubierta.cover_id`). If `j` moves an
element, then the lifted map fixes the successor cardinal `ζ` of the power set of `θ`, and moves an element less than `ζ`; this contradicts the existence of an
algebra on `ζ` without free sequences (`Cubierta.not_moved`).
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Cubierta

section
variable {N : Type} [SetModel N] {Ω : Od N} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N {x : Od N // x < Ω} Prop → {x : Od N // x < Ω} → {x : Od N // x < Ω}}
  (h : Mar N (EO Ω) Λ m co) {θ τ : {x : Od N // x < Ω}} {j : {x : Od N // x < Ω} → {x : Od N // x < Ω}} (hj : Cap h θ τ j)

include hj in
/-- **The first case**: some hull is large. -/
theorem cover_large {B : Type} [Cod N B] [Small N B] (hT : Reg N B {x : Od N // x < Ω}) {w : {x : Od N // x < Ω}} (hwτ : w < τ) (hwθ : w < θ)
    (hinf : Emb N (Om N) {z : Od N // z < w.1}) (hC : ∃ ξ k, k ≤ m ∧ Cub N (EO Ω) Λ m k τ ξ) :
    ∃ (y : Od N) (δ : {x : Od N // x < Ω}), δ < θ ∧ Emb N (Om N) {z : Od N // z < δ.1} ∧ (∀ x, x < τ → EE (j x).1 y) ∧
      Cv N {z : Od N // z < δ.1} (fun z : Od N => EE z y) := by
  have hne : ∃ x, x < τ := ⟨w, hwτ⟩
  have : Nonempty {x : Od N // x < Ω} := ⟨w⟩
  obtain ⟨ξ, k, hk, ⟨hτ, i, hi⟩, hchi⟩ := exists_min h hj.lim hne hC
  obtain ⟨s, ξ', u, J, hs, hu, hJ⟩ := exists_lev h hk.le hT hj hne hτ hchi
  have hJd := hJ.df
  let p : Fn N {x : Od N // x < Ω} Prop := ⟨fun y => ∃ x, i.1.2 x ∧ y = J x, by fun_prop⟩
  have hp : Fnt N p := i.2.2.1.image hJd
  have hδ : max (j i.1.1) w < θ := max_lt (hj.into _ i.2.1) hwθ
  have hinf' : Emb N (Om N) {z : Od N // z < (max (j i.1.1) w).1} := hinf.trans (emb_seg (show w ≤ max (j i.1.1) w from le_max_right _ _))
  obtain ⟨y, h1, h2, h3⟩ := exists_hullL Λ m ξ' (max (j i.1.1) w) p hp hinf'
  refine ⟨y, _, hδ, hinf', ?_, h3⟩
  refine cover_of_lev h hk hj hJ i hτ hi (H := fun z => EE z.1 y) (by fun_prop) (fun x hx => ?_) (fun x hx => ?_) h2
  · have h4 : j i.1.1 < ξ' := by
      rw [← hJ.ext _ i.2.1]; exact hJ.into _ (i.2.1.trans_le hτ)
    exact h1 x (hx.trans h4) (Or.inl (hx.trans_le (le_max_left _ _)))
  · exact h1 (J x) (hJ.into _ (i.2.2.2 x hx)) (Or.inr ⟨x, hx, rfl⟩)

/-- **The second case**: the embedding is the identity. -/
theorem cover_id (hτ : τ ≤ θ) (hbig : ¬ Emb N {z : Od N // z < θ.1} (Fn N (Om N) Prop))
    (he : Emb N {x : {x : Od N // x < Ω} // x < τ} (Fn N (Om N) Prop)) (hid : ∀ x, x < τ → j x = x) :
    ∃ y : Od N, τ < θ ∧ (∀ x, x < τ → EE (j x).1 y) ∧ Cv N {z : Od N // z < τ.1} (fun z : Od N => EE z y) := by
  obtain ⟨y, hy⟩ := cs_lt τ.1
  refine ⟨y, lt_of_le_of_ne hτ fun e => hbig ?_, fun x hx => (hy _).2 (by rw [hid x hx]; exact hx),
    ⟨fun z => z.1, by fun_prop, fun x hx => ⟨⟨x, (hy x).1 hx⟩, rfl⟩⟩⟩
  rw [← e]; exact (emb_out τ).trans he

end

/-- The formulas that are used for the hulls. -/
theorem exists_list : ∃ (Λ : ℕ → Ws) (m : ℕ), Lad Λ m ∧ (∃ φ : Fml 1, Rul φ ∧ Ok (Λ m) φ) ∧
    ∀ {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]
    {E : T → T → Prop}, Jer N E → ∀ {ξ : T} {J : T → T}, Df N J →
    (∀ x y, x < y → y < ξ → J x < J y) →
    (∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < ξ → ∀ v : Tp T n, v.In (fun z => z < y) → (Sl E y v φ ↔ Sl E (J y) (v.map J) φ)) →
    (∀ ψ ∈ Λ m, ∀ y, y < ξ → ∀ v : Tp T ψ.1, v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → Lw E (J y) (v.map J) ψ.2 (J x)) →
    ∀ {w ζ y : T}, y < ξ → w < y → ζ < y → J ζ = ζ → (∀ x, x ≤ w → J x = x) →
    (∃ e C H Q, (e < y ∧ C < y ∧ H < y ∧ Q < y) ∧ Th (fun z => z < y) (fun a b => a < b) E w ζ e C H Q) →
    ∀ x, x < ζ → J x = x := by
  obtain ⟨l, hl⟩ := exists_no_move
  obtain ⟨φ, hφ⟩ := exists_phi
  obtain ⟨Λ, m, hΛ, hok⟩ := exists_lad (⟨1, φ⟩ :: l)
  refine ⟨Λ, m, hΛ, ⟨φ, hφ, hok ⟨1, φ⟩ List.mem_cons_self⟩, ?_⟩
  intro N _ T _ _ _ _ E hE
  exact hl hE hΛ fun ψ hψ => hok ψ (List.mem_cons_of_mem _ hψ)

/-- **Covering**, for the set of the ordinals less than `Ω`, where `Ω` is the successor cardinal of `L`. -/
theorem cover_main {N : Type} [SetModel N] {Ω : Od N} {θ w ζ y L : {x : Od N // x < Ω}} (hwθ : w < θ) (hθζ : θ < ζ) (hwy : w < y) (hζy : ζ < y) (hyL : y < L)
    (hT : Reg N {z : Od N // z < L.1} {x : Od N // x < Ω}) (hζ : Reg N (Fn N {z : Od N // z < θ.1} Prop) {z : Od N // z < ζ.1})
    (hinf : Emb N (Om N) {z : Od N // z < w.1}) (hcc : Ctb N (fun z : Od N => z ≤ w.1))
    (halg : ∃ e C H Q : Od N, (e < y.1 ∧ C < y.1 ∧ H < y.1 ∧ Q < y.1) ∧ Th (fun z => z < y.1) (fun a b => a < b) EE w.1 ζ.1 e C H Q)
    (hθ : ∀ x, x < θ → ∃ y, x < y ∧ y < θ) (hbig : ¬ Emb N {z : Od N // z < θ.1} (Fn N (Om N) Prop))
    (x₀ : Fn N (Om N) {x : Od N // x < Ω}) (hx₀ : ∀ n, x₀ n < θ) :
    ∃ (y : Od N) (δ : {x : Od N // x < Ω}), δ < θ ∧ Emb N (Om N) {z : Od N // z < δ.1} ∧ (∀ n, EE (x₀ n).1 y) ∧
      Cv N {z : Od N // z < δ.1} (fun z : Od N => EE z y) := by
  obtain ⟨Λ, m, hΛ, hrul, hno⟩ := exists_list
  have : Nonempty {x : Od N // x < Ω} := ⟨w⟩
  obtain ⟨co, hco⟩ := exists_col N {x : Od N // x < Ω}
  have hM : Mar N (EO Ω) Λ m co := ⟨jer_od Ω, hΛ, hrul, hco⟩
  have hc : Ctb N (fun x : {x : Od N // x < Ω} => x ≤ w) := by
    obtain ⟨e, he⟩ := hcc
    obtain ⟨e', he', h1⟩ := cv_sub (S := fun x : Od N => x < Ω) (P := fun z => z ≤ w.1) w ⟨e, e.df, he⟩
    exact ⟨⟨e', he'⟩, fun x hx => h1 x hx⟩
  obtain ⟨τ, j, hj, hτθ, hran, hfix, hemb⟩ := exists_cap hM hθ x₀ hx₀ hwθ hc
  have hwτ : w < τ := (hfix w le_rfl).1
  by_cases hC : ∃ ξ k, k ≤ m ∧ Cub N (EO Ω) Λ m k τ ξ
  · obtain ⟨y', δ, h1, h2, h3, h4⟩ := cover_large hM hj hT hwτ hwθ hinf hC
    refine ⟨y', δ, h1, h2, fun n => ?_, h4⟩
    obtain ⟨x, hx, e⟩ := hran n
    rw [← e]; exact h3 x hx
  by_cases hid : ∀ x, x < τ → j x = x
  · obtain ⟨y', h1, h3, h4⟩ := cover_id hτθ hbig hemb hid
    refine ⟨y', τ, h1, hinf.trans (emb_seg (show w ≤ τ from hwτ.le)), fun n => ?_, h4⟩
    obtain ⟨x, hx, e⟩ := hran n
    rw [← e]; exact h3 x hx
  · exfalso
    push Not at hid
    obtain ⟨κ, hκ, hκ'⟩ := hid
    have hζL : ζ < L := hζy.trans hyL
    have hτL : τ ≤ L := hτθ.trans (hθζ.trans hζL).le
    have hchi : Chi hM m τ L := chi_of_not hM hC le_rfl
    obtain ⟨s, ξ', u, J, hs, hu, hJ⟩ := exists_lev hM le_rfl hT hj ⟨w, hwτ⟩ hτL hchi
    have hA : Sq N {z : Od N // z < θ.1} := Sq.of_inf (hinf.trans (emb_seg (show w ≤ θ from hwθ.le)))
    have hJζ : J ζ = ζ := lev_fix hM le_rfl hj hτL hτθ hchi hs hu hJ hζL ⟨w, hwτ⟩ (reg_seg hζ) ((emb_in θ).trans Emb.sng) (pow_pow hA (emb_in θ))
    have h5 : J κ = κ := hno hM.jer hJ.df hJ.lt hJ.sat hJ.wit hyL hwy hζy hJζ
      (fun x hx => (hJ.ext x (hfix x hx).1).trans (hfix x hx).2) (th_seg hwy hζy halg) κ (hκ.trans_le (hτθ.trans hθζ.le))
    exact hκ' ((hJ.ext κ hκ).symm.trans h5)

end Cubierta

section
variable {N : Type} [SetModel N]
attribute [local instance] modelL

open Cubierta in
/-- **Covering.** If no nonempty well-ordered set of the constructible structure has free sequences there, then every countable set of ordinals less than `θ` is contained
in a constructible set which has at most as many elements as some infinite `δ < θ`. -/
theorem exists_cover (h : ∀ (W : Type) [Cod (Od N) W] [Small (Od N) W] [LinearOrder W] [IWO (Od N) W], Nonempty W → ¬ Free (Od N) W)
    {θ : Od N} (hθ : ∀ x, x < θ → ∃ y, x < y ∧ y < θ) (hbig : ¬ Emb N {z : Od N // z < θ} (Fn N (Om N) Prop))
    (x₀ : Fn N (Om N) (Od N)) (hx₀ : ∀ n, x₀ n < θ) :
    ∃ y δ : Od N, δ < θ ∧ Emb N (Om N) {z : Od N // z < δ} ∧ (∀ n, EE (x₀ n) y) ∧ Cv N {z : Od N // z < δ} (fun z : Od N => EE z y) := by
  obtain ⟨w, hwc, hwi, hcode⟩ := exists_code h
  have hwθ : w < θ := by
    by_contra hc
    obtain ⟨e, he⟩ := hwc.mono (t := fun z : Od N => z < θ) fun z hz => hz.le.trans (not_lt.1 hc)
    obtain ⟨e', he', h1⟩ := cv_sub (S := fun z : Od N => z < θ) (P := fun z => z < θ) ⟨x₀ Om.zero, hx₀ _⟩ ⟨e, e.df, he⟩
    exact hbig ((Emb.of_surj he' fun x => h1 x x.2).trans Emb.sng)
  have hAi : Emb N (Om N) {z : Od N // z < θ} := hwi.trans (emb_seg hwθ.le)
  obtain ⟨ζ, hζ⟩ := exists_reg (C := Fn N {z : Od N // z < θ} Prop) (hAi.trans Emb.sng)
  have hθζ : θ < ζ := lt_reg hζ Emb.sng
  obtain ⟨y, hwy, hζy, halg⟩ := hcode ζ ⟨θ, hθζ⟩
  obtain ⟨L, hyL⟩ := Od.gt y
  obtain ⟨Ω, hΩ⟩ := exists_reg (C := {z : Od N // z < L}) (hwi.trans (emb_seg (hwy.trans hyL).le))
  have hLΩ : L < Ω := lt_reg hΩ (Emb.refl _)
  have hyΩ : y < Ω := hyL.trans hLΩ
  have hζΩ : ζ < Ω := hζy.trans hyΩ
  have hθΩ : θ < Ω := hθζ.trans hζΩ
  obtain ⟨y', δ, h1, h2, h3, h4⟩ := cover_main (Ω := Ω) (θ := ⟨θ, hθΩ⟩) (w := ⟨w, hwθ.trans hθΩ⟩) (ζ := ⟨ζ, hζΩ⟩) (y := ⟨y, hyΩ⟩) (L := ⟨L, hLΩ⟩)
    hwθ hθζ hwy hζy hyL hΩ hζ hwi hwc halg (fun x hx => by
      obtain ⟨z, h1, h2⟩ := hθ x.1 hx
      exact ⟨⟨z, h2.trans hθΩ⟩, h1, h2⟩) hbig ⟨fun n => ⟨x₀ n, (hx₀ n).trans hθΩ⟩, by fun_prop⟩ hx₀
  exact ⟨y', δ.1, h1, h2, h3, h4⟩

end

end Interna
