import Interna.Base

/-!
# Well-ordered sets of the ground model in an extension
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {G : ForcingQuotient.GenericFilter P}
  [hG : Fact (Gen M G)] {W : Type} [Cod M W] [Small M W] [LinearOrder W] [IWO M W]

noncomputable instance ckOrder : LinearOrder (Ck M G W) := LinearOrder.lift' (fun a => dn a) fun _ _ h => Ck.ext h

omit [DfOrder M P] hG [Cod M W] [Small M W] [IWO M W] in
theorem ck_lt {a b : Ck M G W} : a < b ↔ dn a < dn b := Iff.rfl
omit [DfOrder M P] hG [Cod M W] [Small M W] [IWO M W] in
theorem ck_le {a b : Ck M G W} : a ≤ b ↔ dn a ≤ dn b := Iff.rfl

/-- A well-ordered set of the model is well ordered in the extension. -/
instance ckIWO : IWO (Ext M G) (Ck M G W) where
  le' := Df.rel₂ (S := fun a b : W => a ≤ b) (by fun_prop)
  min hp hne := by
    obtain ⟨a, ha, h'⟩ := ((IWO.wo (M := M) (α := W)).lift (G := G)).min hp hne
    exact ⟨a, ha, fun b hb => not_lt.1 (h' b hb)⟩

end

end Interna
