import Interna.Fuerza
import Interna.Fidelidad

/-!
# Independence

`ZFC` does not prove the positive answer for all nonzero limit ordinals. If the existence of an `ω`-Erdős cardinal is
consistent with `ZFC`, then `ZFC` does not refute it either. The first statement has no hypothesis, since Mathlib's universe of
sets is a model of `ZFC`.
-/

namespace Interna
open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

universe u

/-- There is a formal derivation of the sentence `φ` from `T`, possibly with additional free variables. -/
def Proves (T : Theory) (φ : Sentence) : Prop := ∃ n, Derives (T.at n) (φ.rename Fin.elim0)

/-- Provable sentences hold in all models. -/
theorem Proves.realize {T : Theory} {φ : Sentence} (h : Proves T φ) {M : Type*} [Nonempty M] {E : M → M → Prop}
    (hE : Models E T) : Formula.Realize E Fin.elim0 φ := by
  obtain ⟨n, d⟩ := h
  let v : Fin n → M := fun _ => Classical.choice ‹Nonempty M›
  have h0 : v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
  have h1 := d.sound E v (by
    rintro q ⟨r, hr, rfl⟩
    exact (Formula.realize_rename E r Fin.elim0 v).2 (h0 ▸ hE r hr))
  exact h0 ▸ (Formula.realize_rename E φ Fin.elim0 v).1 h1

theorem not_proves_of_consistent {φ : Sentence} (h : Consistent (ZFC ∪ {φ.neg})) : ¬ Proves ZFC φ := by
  intro hp
  obtain ⟨M, _, _, E, hE⟩ := (Completeness.consistent_iff_has_countable_model _).1 h
  exact hE _ (Or.inr rfl) (hp.realize fun p hp => hE p (Or.inl hp))

theorem not_refutes_of_consistent {φ : Sentence} (h : Consistent (ZFC ∪ {φ})) : ¬ Proves ZFC φ.neg := by
  intro hp
  obtain ⟨M, _, _, E, hE⟩ := (Completeness.consistent_iff_has_countable_model _).1 h
  exact (hp.realize fun p hp => hE p (Or.inl hp)) (hE _ (Or.inr rfl))

/-- `ZFC` does not prove the positive answer for all nonzero limit ordinals. -/
theorem not_proves_UNI : ¬ Proves ZFC UNI :=
  not_proves_of_consistent (consistent_not_UNI ZFUniverse.consistent_ZFC)

/-- If the existence of an `ω`-Erdős cardinal is consistent with `ZFC`, then `ZFC` does not refute the positive answer. -/
theorem not_refutes_UNI (h : Consistent (ZFC ∪ {ERD})) : ¬ Proves ZFC UNI.neg :=
  not_refutes_of_consistent (relative_consistency h)

/-- Conversely, if `ZFC` does not refute the positive answer, then the existence of an `ω`-Erdős cardinal is consistent. -/
theorem not_refutes_UNI_iff : ¬ Proves ZFC UNI.neg ↔ Consistent (ZFC ∪ {ERD}) := by
  refine ⟨fun h => consistent_ERD_of_UNI ?_, not_refutes_UNI⟩
  by_contra hc
  refine h ⟨0, ?_⟩
  have h0 : (Fin.elim0 : Fin 0 → Fin 0) = id := Subsingleton.elim _ _
  rw [Puente.at_zero, h0, Formula.rename_id]
  refine Puente.derives_of_models Puente.emptySet_mem fun M _ _ E hE hU => hc (consistent_of_model E ?_)
  rintro p (hp | rfl)
  exacts [hE p hp, hU]

/-- An `ω`-Erdős cardinal in Mathlib's universe of cardinals gives the consistency of the positive answer. -/
theorem consistent_UNI_of_erdosRelation {θ : Cardinal.{u}} (h : RaylessOrdinals.ErdosRelation θ) :
    Consistent (ZFC ∪ {UNI}) := by
  refine relative_consistency (consistent_of_model (fun x y : ZFSet.{u} => x ∈ y) ?_)
  rintro p (hp | hp)
  · exact ZFUniverse.models_ZFC p hp
  · obtain rfl : p = ERD := hp
    exact Fidelidad.realize_ERD_iff.2 ⟨θ, h⟩

end Interna
