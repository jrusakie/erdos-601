import Interna.Final
import Interna.Negativa
import Interna.BajaL
import Interna.ErdosL
import Interna.GchCohen

/-!
# Independence and equiconsistency

`PC` says that the generalized continuum hypothesis holds at some infinite cardinal.

The proofs are translations of derivations. A derivation from a theory that holds in the constructible structure of each model of a
second theory is translated by the relativization `itp`; a derivation from a sentence that is forced is translated by the forcing
relation.
-/

namespace Interna
open Puente OAI.PartitionConsistency

open OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

/-- There is an infinite set `x` such that every set `y` with `x ≲ y ≲ 𝒫(x)` satisfies `y ≲ x` or `𝒫(x) ≲ y`. Here `≲` is the
existence of an injection. Variables: `0 = ω`, `1 = x`, `2 = 𝒫(x)`, `3 = y`. -/
def PC : Sentence :=
  .all ((isOmega 0).imp (.ex ((injects 0 1).conj (.all ((isPow 2 1).imp (.all ((injects 1 3).imp ((injects 3 2).imp
    ((injects 3 1).disj (injects 2 3))))))))))

theorem realize_PC {N : Type} [SetModel N] : Realize (SetModel.E (M := N)) Fin.elim0 PC ↔
    ∃ x : N, Emb N (Om N) (El x) ∧ ∀ y : N, Emb N (El x) (El y) → Emb N (El y) (Fn N (El x) Prop) →
      Emb N (El y) (El x) ∨ Emb N (Fn N (El x) Prop) (El y) := by
  have h1 : Realize (SetModel.E (M := N)) Fin.elim0 PC ↔ ∃ x : N, Inj (omega N) x ∧ ∀ y, Inj x y → Inj y (pow x) →
      Inj y x ∨ Inj (pow x) y := by
    simp only [PC, Realize, rd_isOmega, rd_injects, rd_isPow]
    constructor
    · intro h
      obtain ⟨x, hx, h2⟩ := h _ rfl
      exact ⟨x, hx, h2 _ rfl⟩
    · rintro ⟨x, hx, h2⟩ _ rfl
      refine ⟨x, hx, fun p hp => ?_⟩
      have hp : p = pow x := hp
      subst hp
      exact h2
  rw [h1]
  refine exists_congr fun x => and_congr inj_iff (forall_congr' fun y => ?_)
  simp only [inj_iff]
  exact ⟨fun h h2 h3 => (h h2 (h3.trans (emb_pow x))).imp_right fun h4 => (emb_pow x).trans h4,
    fun h h2 h3 => (h h2 (h3.trans (pow_emb x))).imp_right fun h4 => (pow_emb x).trans h4⟩

namespace Equiconsistencia

/-! ## Facts about one model -/

section
variable {N : Type} [SetModel N]

/-- An infinite set has a successor cardinal, which is not greater than the power set. -/
theorem exists_succ {T : Type} [Cod N T] [Small N T] (hinf : Emb N (Om N) T) :
    ∃ (K : Type) (_ : Cod N K) (_ : Small N K) (_ : LinearOrder K) (_ : IWO N K),
      Reg N T K ∧ Emb N T K ∧ ¬ Emb N K T ∧ Emb N K (Fn N T Prop) := by
  have hsq := Sq.of_inf hinf
  obtain ⟨H⟩ := exists_hart hsq
  let _ := H.cT; have _ := H.sT; let _ := H.lT; have _ := H.iT
  exact ⟨H.T, H.cT, H.sT, H.lT, H.iT, ⟨H.ne, hsq, hinf, H.cov, H.bdd⟩, H.le (hinf.choose Om.zero), H.not_le, H.emb⟩

/-- `PC` can be verified for a small type. -/
theorem pc_of {α : Type} [Cod N α] [Small N α] (hinf : Emb N (Om N) α)
    (h : ∀ y : N, Emb N α (El y) → Emb N (El y) (Fn N α Prop) → Emb N (El y) α ∨ Emb N (Fn N α Prop) (El y)) :
    Realize (SetModel.E (M := N)) Fin.elim0 PC :=
  realize_PC.2 ⟨all N α, hinf.trans (emb_all α), fun y h1 h2 =>
    (h y ((emb_all α).trans h1) (h2.trans (all_emb α).pow)).imp (fun h3 => h3.trans (emb_all α)) fun h3 => (all_emb α).pow.trans h3⟩

/-- `ERD` can be verified for a small type. -/
theorem erd_of {α : Type} [Cod N α] [Small N α] (hne : Nonempty α) (h : Erd N α) :
    Realize (SetModel.E (M := N)) Fin.elim0 ERD := by
  obtain ⟨lt, hlt⟩ := exists_WO (M := N) (α := El (all N α))
  let _ : LinearOrder (El (all N α)) := hlt.lin
  have : IWO N (El (all N α)) := hlt.iwo
  obtain ⟨j, hj, hi⟩ := emb_all (N := N) α
  exact realize_ERD.2 ⟨all N α, hne.map j, ErdosLibre.erd_mono h hne hj hi⟩

/-- In a model of `UNI` and `PC` some nonempty well-ordered set has free sequences. -/
theorem exists_free (hU : Realize (SetModel.E (M := N)) Fin.elim0 UNI) (hP : Realize (SetModel.E (M := N)) Fin.elim0 PC) :
    ∃ (T : Type) (_ : Cod N T) (_ : Small N T) (_ : LinearOrder T) (_ : IWO N T), Nonempty T ∧ Free N T := by
  obtain ⟨x, hinf, hx⟩ := realize_PC.1 hP
  obtain ⟨lt, hlt⟩ := exists_WO (M := N) (α := El x)
  let _ : LinearOrder (El x) := hlt.lin
  have : IWO N (El x) := hlt.iwo
  obtain ⟨K, _, _, _, _, hK, h1, h2, h3⟩ := exists_succ hinf
  have h4 := (hx (all N K) (h1.trans (emb_all K)) ((all_emb K).trans h3)).resolve_left fun h => h2 ((emb_all K).trans h)
  exact ⟨El x, _, _, _, this, ⟨hinf.choose Om.zero⟩, free_of_uni (realize_UNI.1 hU) hK (h4.trans (all_emb K))⟩

/-- In a model of `ERD` some set `T` satisfies the partition relation, and its successor cardinal has free sequences. -/
theorem exists_free_reg (h : Realize (SetModel.E (M := N)) Fin.elim0 ERD) :
    ∃ (T : Type) (_ : Cod N T) (_ : Small N T) (K : Type) (_ : Cod N K) (_ : Small N K) (_ : LinearOrder K) (_ : IWO N K),
      Reg N T K ∧ Free N K := by
  obtain ⟨x, hne, hx⟩ := realize_ERD.1 h
  obtain ⟨K, _, _, _, _, hK, _⟩ := exists_succ (hx.inf hne)
  exact ⟨El x, _, _, K, _, _, _, _, hK, free_of_erd hx hK⟩

end

/-! ## The constructible structure -/

section
variable {M : Type} [SetModel M]

/-- If a nonempty well-ordered set of the model has free sequences, then `ERD` holds in the constructible structure. -/
theorem erd_L {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T] (hne : Nonempty T) (h : Free M T) :
    Realize (EE (M := M)) Fin.elim0 ERD := by
  let _ := modelL M
  obtain ⟨W, _, _, _, _, hW, hF⟩ := free_L hne h
  exact erd_of (N := Od M) hW (erd_of_free_cst cst_L hW hF)

/-- The generalized continuum hypothesis holds in the constructible structure. -/
theorem gch_L' : Realize (EE (M := M)) Fin.elim0 GCH := models_L_GCH GCH (Or.inr rfl)

/-- If `B` holds in the constructible structure of every model of `ZFC` and `A`, then the relativizations of the consequences of `ZFC`
and `B` are derived from `ZFC` and `A`. -/
theorem derives_itp_over {A B : Sentence} (h : ∀ (M : Type) [SetModel M], Realize (SetModel.E (M := M)) Fin.elim0 A →
    Realize (EE (M := M)) Fin.elim0 B) {φ : Sentence} (hd : Derives (ZFC ∪ {B}) φ) : Derives (ZFC ∪ {A}) (itp φ) := by
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  refine (rd_itp_sentence (M := M) φ).2 (hd.sound _ _ ?_)
  rintro ψ (hψ | rfl)
  · exact models_L ψ hψ
  · exact h M (hE A (Or.inr rfl))

/-- The relative consistency that follows from this translation. -/
theorem consistent_of_L {A B : Sentence} (h : ∀ (M : Type) [SetModel M], Realize (SetModel.E (M := M)) Fin.elim0 A →
    Realize (EE (M := M)) Fin.elim0 B) (hc : Consistent (ZFC ∪ {A})) : Consistent (ZFC ∪ {B}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {A}) (itp .bot) := derives_itp_over h (derives_bot_zero (Or.inl emptySet_mem) hd)
  exact hc 0 (by rw [at_zero]; exact h1)

end

/-! ## The extension -/

section
variable {M : Type} [SetModel M] {T K : Type} [Cod M T] [Small M T] [Cod M K] [Small M K] [LinearOrder K] [IWO M K]

/-- After adding `K` Cohen reals to a model of GCH in which the successor cardinal `K` has free sequences, `UNI` and `PC` hold. -/
theorem ext_models (hM : Gch M) (hK : Reg M T K) (hF : Free M K) (G : ForcingQuotient.GenericFilter (Coh M K)) [Fact (Gen M G)] :
    Realize (EN (M := M) G) Fin.elim0 (UNI.conj PC) := by
  have h1 : Realize (SetModel.E (M := Ext M G)) Fin.elim0 UNI :=
    realize_UNI.2 (uni_of (reg_ext hK) (free_ext hF hK) (mac_ext hK))
  have hinf : Emb (Ext M G) (Om (Ext M G)) (Ck M G K) := by
    have h2 : Emb M T K := by
      rcases cmp (IWO.wo (M := M) (α := K)) hK.sq.ne.some with h | ⟨_, g, hg, hg', _⟩
      · have := hK.ne
        obtain ⟨g, hg, hg'⟩ := h.surj
        obtain ⟨b, hb⟩ := hK.bdd g hg
        obtain ⟨x, rfl⟩ := hg' b
        exact (lt_irrefl _ (hb x)).elim
      · exact ⟨g, hg, hg'⟩
    exact (reg_ext hK).inf.trans h2.lift
  exact ⟨h1, pc_of hinf fun y h2 h3 => gch_at_K hM hK h2 h3⟩

end

/-- GCH and an `ω`-Erdős cardinal prove that some forcing notion forces `UNI` and `PC`. -/
theorem erd_derives_forceable_both : Derives (ZFC ∪ {GCH.conj ERD}) (forceable (UNI.conj PC)) := by
  refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
  let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
  have h : Realize E Fin.elim0 (GCH.conj ERD) := hE _ (Or.inr rfl)
  obtain ⟨T, _, _, K, _, _, _, _, hK, hF⟩ := exists_free_reg (N := M) h.2
  have := hK.ne
  exact (rd_forceable (M := M) _).2 (Final.exists_forced (Coh M K) (Final.coh_ne M K) fun G _ => ext_models (gch_iff.1 h.1) hK hF G)

end Equiconsistencia

open Equiconsistencia

/-- **The universal statement is not provable in ZFC**, if ZFC is consistent. -/
theorem consistent_not_UNI (h : Consistent ZFC) : Consistent (ZFC ∪ {UNI.neg}) := by
  intro n hd
  have h1 : Derives (ZFC ∪ {UNI.neg}) .bot := derives_bot_zero (Or.inl emptySet_mem) hd
  have h2 : Derives (ZFC ∪ {GCH}) .bot := by
    refine derives_of_models (Or.inl emptySet_mem) fun M _ _ E hE => ?_
    let _ : SetModel M := ⟨E, fun φ hφ => hE φ (Or.inl hφ)⟩
    refine h1.sound E _ ?_
    rintro φ (hφ | rfl)
    · exact hE φ (Or.inl hφ)
    · exact fun h3 => not_uni_of_gch (N := M) (gch_iff.1 (hE GCH (Or.inr rfl))) (realize_UNI.1 h3)
  exact consistent_GCH h 0 (by rw [at_zero]; exact h2)

/-- The upper bound, with the additional information on the continuum function. -/
theorem consistent_UNI_PC (h : Consistent (ZFC ∪ {ERD})) : Consistent (ZFC ∪ {UNI.conj PC}) := by
  refine consistent_of_forceable_over erd_derives_forceable_both (consistent_of_L (fun M _ hM => ?_) h)
  obtain ⟨_, _, _, K, _, _, _, _, hK, hF⟩ := exists_free_reg (N := M) hM
  exact ⟨gch_L', erd_L hK.ne hF⟩

/-- The lower bound. -/
theorem consistent_ERD (h : Consistent (ZFC ∪ {UNI.conj PC})) : Consistent (ZFC ∪ {ERD}) := by
  refine consistent_of_L (fun M _ hM => ?_) h
  obtain ⟨T, _, _, _, _, hne, hF⟩ := exists_free (N := M) hM.1 hM.2
  exact erd_L hne hF

/-- **Equiconsistency.** -/
theorem equiconsistency : Consistent (ZFC ∪ {ERD}) ↔ Consistent (ZFC ∪ {UNI.conj PC}) :=
  ⟨consistent_UNI_PC, consistent_ERD⟩

end Interna
