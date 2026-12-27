import Interna.Normal
import Interna.Pegar
import Interna.Grande
import Interna.Pequeno

/-!
# The universal statement in a model

`Uni N` is the positive answer to Problem 601 for the well-ordered sets of the model `N`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-- Every graph on a well-ordered set whose type is a nonzero limit ordinal has an infinite path, or an independent set of the same
order type. -/
def Uni (N : Type) [SetModel N] : Prop :=
  ∀ (V : Type) [Cod N V] [Small N V] [LinearOrder V] [IWO N V], Lim (full N V) → ∀ g : Fn N (V × V) Prop,
    (∀ a b, g (a, b) → g (b, a)) → RayFree g →
      ∃ Y : Fn N V Prop, (∀ a b, Y a → Y b → a ≠ b → ¬ g (a, b)) ∧ Into (full N V) Y

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- The combinatorial core: a successor cardinal with free sequences, and Martin's axiom for finite partial functions below it. -/
theorem uni_of (hK : Reg N T K) (hF : Free N K) (hMA : MAC N T) : Uni N := by
  intro V _ _ _ _ hV g hs hg
  obtain ⟨r, hr, hgr⟩ := exists_NO g hs hg
  obtain ⟨Y, -, hY, hVY⟩ := good_of_ind hr (fun X hX => by
    by_cases hKX : Into (full N K) X
    · exact good_large hK hF hr hX hKX
    · exact good_small hK.sq hK.inf hMA hr hX (Grande.inj_of_not_into hK hKX)) hV
  exact ⟨Y, fun a b ha hb hab h => (hgr a b hab h).elim (hY a b ha hb) (hY b a hb ha), hVY⟩

end

end Interna
