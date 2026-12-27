import Interna.GrandeAux2

/-!
# Large sets

If the successor cardinal `K` has free sequences, then every set of indecomposable type at least `K` contains an antichain of the same
type.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

theorem good_large (hK : Reg N T K) (hF : Free N K) {r : Fn N (V × V) Prop} (hr : NO r) {X : Fn N V Prop} (hX : Ind X)
    (hKX : Into (full N K) X) : Good r X := by
  by_contra hng
  obtain ⟨x₀, hx₀⟩ := hX.1.1
  obtain ⟨H, hH, hV⟩ := Grande.exists_reg (N := N) x₀
  let _ := H.cT; have _ := H.sT; let _ := H.lT; have _ := H.iT
  have hR := hK.reix
  have hgt := hH.reix.gt
  obtain ⟨L, hL⟩ := exists_esc V K H.T (N := N)
  have hS := hL.bound hR hH hV
  obtain ⟨η, D, B, -, hD, hB, hall⟩ := exists_blocks hR hL hgt hS hX hKX
  obtain ⟨A, hA1, hA2, hA3⟩ := parallel hK hr X
  -- each antichain is small in one of the blocks
  have h1 : ∀ i, ∃ d, D d ∧ ¬ L (η, cap (sect A i) (sect B d)) := fun i => by
    by_contra hn
    push Not at hn
    exact hng ⟨sect A i, hA2 i, hA1 i, hall _ hn⟩
  have hd1 : Df N (fun z : K × V => cap (sect A z.1) (sect B z.2)) :=
    Grande.df_cap (Grande.df_sect A (by fun_prop)) (Grande.df_sect B (by fun_prop))
  -- unboundedly many of them are small in the same block
  obtain ⟨d, hd, hU⟩ := Grande.exists_unbounded hK hD (R := fun i d => ¬ L (η, cap (sect A i) (sect B d))) (by fun_prop) h1
  have hd2 : Df N (fun i => cap (sect A i) (sect B d)) := hd1.comp (f := fun i => (i, d)) (by fun_prop)
  obtain ⟨f, hf, hf'⟩ := hR.sub ⟨fun i => ¬ L (η, cap (sect A i) (sect B d)), by fun_prop⟩ hU
  refine Grande.descent hK hF hL hgt hS (X := X) (A := fun i => sect A (f i)) (Grande.df_sect A (by fun_prop)) ?_
    (hB d hd).1 (hB d hd).2 hf
  intro Z hZ hKZ
  exact Grande.fnt_preimage (hA3 Z hZ hKZ) f hf'.injective

end

end Interna
