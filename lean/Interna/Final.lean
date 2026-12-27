import Interna.Sentencias
import Interna.Martin
import Interna.FinalAux
import Puente.Godel

/-!
# The relative consistency of the universal statement

In a model of ZFC with an `ω`-Erdős cardinal let `T` be a set with the partition relation and let `K` be the successor cardinal of `T`. The
finite partial functions from `K` to two values force the universal statement: in the extension `K` is still the successor cardinal
of `T`, it has free sequences, and Martin's axiom holds for the finite partial functions on `T`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

open OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent
open OAI.PartitionConsistency.ForcingQuotient

namespace Final

/-- The successor cardinal of an infinite small type. -/
theorem exists_reg {M : Type} [SetModel M] {T : Type} [Cod M T] [Small M T] (h : Emb M (Om M) T) :
    ∃ (K : Type) (_ : Cod M K) (_ : Small M K) (_ : LinearOrder K) (_ : IWO M K), Reg M T K := by
  obtain ⟨H⟩ := exists_hart (Sq.of_inf h)
  exact ⟨H.T, H.cT, H.sT, H.lT, H.iT, ⟨H.ne, Sq.of_inf h, h, H.cov, H.bdd⟩⟩

/-- The empty condition. -/
theorem coh_ne (M K : Type) [SetModel M] [Cod M K] [Small M K] [hK : Nonempty K] : Nonempty (Coh M K) :=
  ⟨⟨(⟨fun _ => False, by fun_prop⟩, ⟨fun _ => False, by fun_prop⟩), ⟨Fnt.empty, Fnt.empty⟩, fun _ h => h.1⟩⟩

/-- The universal statement holds in the Cohen extension. -/
theorem uni_ext {M : Type} [SetModel M] {T K : Type} [Cod M T] [Small M T] [Cod M K] [Small M K] [LinearOrder K] [IWO M K]
    (hT : Erd M T) (hK : Reg M T K) {G : GenericFilter (Coh M K)} [Fact (Gen M G)] : Uni (Ext M G) :=
  uni_of (reg_ext hK) (free_ext (free_of_erd hT hK) hK) (mac_ext hK)

/-- A countable model of ZFC in which a nonempty set satisfies the partition relation has a preordered set that forces `UNI`. -/
theorem forced_uni {M : Type} [SetModel M] [Countable M] {T : Type} [Cod M T] [Small M T] (hne : Nonempty T) (hT : Erd M T) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h UNI := by
  obtain ⟨K, _, _, _, _, hK⟩ := exists_reg (hT.inf hne)
  have := hK.ne
  exact exists_forced (Coh M K) (coh_ne M K) fun G _ => (realize_UNI (N := Ext M G)).2 (uni_ext hT hK)

end Final

open Final

/-- ZFC and an `ω`-Erdős cardinal prove that some forcing notion forces the universal statement. -/
theorem erd_derives_forceable : Derives (ZFC ∪ {ERD}) (forceable UNI) := by
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  obtain ⟨x, hne, hx⟩ := (realize_ERD (N := M)).1 (hE ERD (Or.inr rfl))
  exact (rd_forceable (M := M) UNI).2 (forced_uni hne hx)

/-- **If ZFC with an `ω`-Erdős cardinal is consistent, then ZFC with the positive answer to Problem 601 for all nonzero limit
ordinals is consistent.** -/
theorem relative_consistency (h : Consistent (ZFC ∪ {ERD})) : Consistent (ZFC ∪ {UNI}) :=
  consistent_of_forceable_over erd_derives_forceable h

end Interna
