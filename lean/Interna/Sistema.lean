import Interna.SistemaAux2

/-!
# The directed system of the captured hulls
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-- If all the hulls at `ξ` for the step `k` are small, then the images under `j` of their order types form a directed system. -/
theorem exists_sst {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
    {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (hk : k ≤ m) {θ τ ξ : T} {j : T → T} (hj : Cap h θ τ j) (hτ : τ ≤ ξ) (hC : Chi h k τ ξ) :
    ∃ s : Ix N τ ξ × Ix N τ ξ → T → T, Sst h k τ ξ j s := by
  obtain ⟨s, ds, hs⟩ := Sistema.exists_inv h hk hj hτ hC
  refine ⟨s, ?_⟩
  exact
    { dle := Sistema.le_df
      de := hj.df.comp (Sistema.df_co h (Sistema.df_hi h k) (Df.const ξ))
      ds := ds
      refl := fun i => ⟨le_rfl, fun _ hx => hx⟩
      trans := fun i i' i'' h1 h2 => ⟨h1.1.trans h2.1, fun x hx => h2.2 x (h1.2 x hx)⟩
      dir := Sistema.le_dir
      into := fun i i' hi x hx => Sistema.s_into h hj hs hi hx
      lt := fun i i' hi x y hxy hy => Sistema.s_lt h hj hs hi hxy hy
      coh := fun i i' i'' hi hi' x hx => Sistema.s_coh h hk hj hτ hC hs hi hi' hx
      sat := fun i i' hi _ φ hφ y hy v hv => Sistema.s_sat h hj hs hi φ hφ hy v hv
      top := fun i i' hi _ φ hφ v hv => Sistema.s_top h hk hj hτ hC hs hi φ hφ v hv
      wf := Sistema.s_wf h hk hj hτ hC hs
      inc := fun i i' hi x hx => Sistema.s_inc h hk hj hτ hC hs hi hx
      ini := fun i i' hi x hx _ => Sistema.s_ini h hk hj hτ hC hs hi hx
      cof := fun i i' hi z y hy hz hyz t ht => Sistema.s_cof h hk hj hτ hC hs hi hy hz hyz ht
      loc := fun i₁ i₂ i' h1 h2 y hy _ e t ht => Sistema.s_loc h hk hj hτ hC hs h1 h2 hy e ht }

end Interna
