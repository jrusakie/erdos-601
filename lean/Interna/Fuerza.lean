import Interna.Cubierta
import Interna.Cardinal
import Interna.Equiconsistencia

/-!
# The equiconsistency

If the universal statement holds in a model of ZFC, then an `ω`-Erdős cardinal exists in the constructible structure of the model.
-/

namespace Interna
open Puente OAI.PartitionConsistency
open OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

section
variable {N : Type} [SetModel N]
attribute [local instance] modelL

/-- The universal statement gives free sequences in the constructible structure. -/
theorem free_L_of_uni (hU : Uni N) : ∃ (W : Type) (_ : Cod (Od N) W) (_ : Small (Od N) W) (_ : LinearOrder W) (_ : IWO (Od N) W),
    Nonempty W ∧ Free (Od N) W := by
  by_contra hn
  have h : ∀ (W : Type) [Cod (Od N) W] [Small (Od N) W] [LinearOrder W] [IWO (Od N) W], Nonempty W → ¬ Free (Od N) W :=
    fun W _ _ _ _ hW hF => hn ⟨W, _, ‹_›, _, ‹_›, hW, hF⟩
  obtain ⟨θ, g, hg⟩ := exists_stl N
  have hinf : Emb N (Om N) {z : Od N // z < θ} := by
    obtain ⟨f, hf, hf'⟩ := hg.inf
    exact ⟨fun n => ⟨(f n).1, (f n).2.trans (hg.lt _)⟩, by fun_prop, fun a b hab => hf' (Subtype.ext (congrArg (fun z => z.1) hab))⟩
  obtain ⟨H⟩ := exists_hart (Sq.of_inf hinf)
  have hK : Reg N {z : Od N // z < θ} H.T := ⟨H.ne, Sq.of_inf hinf, hinf, H.cov, H.bdd⟩
  have hF : Free N {z : Od N // z < θ} := free_of_uni hU hK (pow_of_cover hg (fun x₀ hx₀ => exists_cover h hg.lim hg.big x₀ hx₀) hK)
  obtain ⟨W, h1, h2, h3, h4, hW, hF'⟩ := free_L ⟨hinf.choose Om.zero⟩ hF
  exact h W hW hF'

/-- The universal statement gives an `ω`-Erdős cardinal in the constructible structure. -/
theorem erd_L_of_uni (hU : Uni N) : Realize (EE (M := N)) Fin.elim0 ERD := by
  obtain ⟨W, _, _, _, _, hW, hF⟩ := free_L_of_uni hU
  exact Equiconsistencia.erd_of (N := Od N) hW (erd_of_free_cst cst_L hW hF)

end

/-- If `ZFC` and the universal statement are consistent, then so are `ZFC` and the existence of an `ω`-Erdős cardinal. -/
theorem consistent_ERD_of_UNI (h : Consistent (ZFC ∪ {UNI})) : Consistent (ZFC ∪ {ERD}) :=
  Equiconsistencia.consistent_of_L (fun _ _ hU => erd_L_of_uni (realize_UNI.1 hU)) h

/-- **Equiconsistency.** The positive answer for all nonzero limit ordinals is consistent with `ZFC` if and only if the existence of an `ω`-Erdős cardinal is. -/
theorem equiconsistency_UNI_ERD : Consistent (ZFC ∪ {ERD}) ↔ Consistent (ZFC ∪ {UNI}) :=
  ⟨relative_consistency, consistent_ERD_of_UNI⟩

end Interna
