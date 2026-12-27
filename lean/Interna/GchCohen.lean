import Interna.Conserva
import Positiva.Conserva

/-!
# The continuum function above the number of Cohen reals

`K` is the successor cardinal of the infinite set `T`. The finite subsets of `K` are enumerated by `K`, hence there are at most `K`
conditions. Every subset of `K` in the extension is given by a subset of `K × Coh M K` in the model, so that by GCH in the model there
are at most `Θ` such subsets, where `Θ` is the successor cardinal of `K` in the model. A set of the extension that does not inject into
`K` is at least as large as `Θ`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace GchCohen
section
variable {M : Type} [SetModel M] {K T : Type} [Cod M K] [Small M K]

/-- The finite subsets of `K` are enumerated by `ω × K`: at step `n + 1` one point is added to the sets of step `n`. -/
theorem fnt_enum (hK : Sq M K) : ∃ g : Om M × K → Fn M K Prop, Df M g ∧ ∀ F : Fn M K Prop, Fnt M F → ∃ x, g x = F := by
  have hne := hK.ne
  obtain ⟨z, hz, hz'⟩ := hK.emb.surj
  let ins : Fn M K Prop × K → Fn M K Prop := fun y => ⟨fun b => y.1 b ∨ b = y.2, by fun_prop⟩
  have hins : Df M ins := Df.lam (by fun_prop) _
  obtain ⟨E, hE, E0, Es⟩ := Om.rec_ex' (M := M) (α := Fn M K (Fn M K Prop)) ⟨fun _ => ⟨fun _ => False, by fun_prop⟩, by fun_prop⟩
    (F := fun _ e => ⟨fun x => ins (e (z x).1, (z x).2), by fun_prop⟩) (Df.lam (by fun_prop) _)
  refine ⟨fun x => E x.1 x.2, by fun_prop, fun F hF => ?_⟩
  refine Fnt.ind (Q := fun F => ∃ x : Om M × K, E x.1 x.2 = F) (by fun_prop) ?_ ?_ F hF
  · intro F h
    refine ⟨(Om.zero, hne.some), ?_⟩
    rw [E0]; exact Fn.ext' fun a => propext ⟨fun h' => h'.elim, fun h' => (h a h').elim⟩
  · rintro F F' a ⟨⟨n, x⟩, hx⟩ h
    obtain ⟨y, hy⟩ := hz' (x, a)
    refine ⟨(Om.succ n, y), ?_⟩
    rw [Es]
    change ins (E n (z y).1, (z y).2) = F'
    rw [hy, hx]
    exact Fn.ext' fun b => propext (h b).symm

/-- There are at most `K` finite partial functions on an infinite set `K`. -/
theorem coh_emb (hK : Emb M (Om M) K) : Emb M (Coh M K) K := by
  have hS := Sq.of_inf hK
  have hne := hS.ne
  obtain ⟨g, hg, hg'⟩ := fnt_enum hS
  obtain ⟨h, hh, hh'⟩ := choice (M := M) (α := Fn M K Prop) (β := Om M × K) (R := fun F x => Fnt M F → g x = F) (by fun_prop)
    fun F => by
      by_cases hF : Fnt M F
      · exact (hg' F hF).imp fun x hx _ => hx
      · exact ⟨(Om.zero, hne.some), fun h => (hF h).elim⟩
  have h1 : Emb M (Om M × K) K := hS.le_prod hK (Emb.refl K)
  refine Emb.trans (β := (Om M × K) × (Om M × K)) ⟨fun p => (h p.1.1, h p.1.2), by fun_prop, fun p q e => ?_⟩ (hS.le_prod h1 h1)
  have e1 : h p.1.1 = h q.1.1 := congrArg Prod.fst e
  have e2 : h p.1.2 = h q.1.2 := congrArg Prod.snd e
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [← hh' _ p.2.1.1, e1, hh' _ q.2.1.1]
  · rw [← hh' _ p.2.1.2, e2, hh' _ q.2.1.2]

/-- The successor cardinal of an infinite set is infinite. -/
theorem reg_inf [LinearOrder K] [IWO M K] [Cod M T] [Small M T] (h : Reg M T K) : Emb M (Om M) K := by
  refine h.inf.trans ?_
  rcases cmp (IWO.wo (M := M) (α := K)) h.sq.ne.some with h1 | ⟨_, g, hg, hg', _⟩
  · -- `K` is not an image of `T`, since the maps from `T` to `K` are bounded
    have := h.ne
    obtain ⟨g, hg, hg'⟩ := h1.surj
    obtain ⟨b, hb⟩ := h.bdd g hg
    obtain ⟨x, rfl⟩ := hg' b
    exact (lt_irrefl _ (hb x)).elim
  · exact ⟨g, hg, hg'⟩

end
end GchCohen

section
variable {M : Type} [SetModel M] {K T : Type} [Cod M K] [Small M K] [LinearOrder K] [IWO M K] [Cod M T] [Small M T]
  {G : ForcingQuotient.GenericFilter (Coh M K)} [hG : Fact (Gen M G)]

/-- If the generalized continuum hypothesis holds in `M`, then after adding `K` Cohen reals there is no size strictly between `K` and its
power set. -/
theorem gch_at_K (hM : Gch M) (h : Reg M T K) {β : Type} [Cod (Ext M G) β] [Small (Ext M G) β] (h1 : Emb (Ext M G) (Ck M G K) β)
    (h2 : Emb (Ext M G) β (Fn (Ext M G) (Ck M G K) Prop)) :
    Emb (Ext M G) β (Ck M G K) ∨ Emb (Ext M G) (Fn (Ext M G) (Ck M G K) Prop) β := by
  have hK := GchCohen.reg_inf h
  have hS := Sq.of_inf hK
  obtain ⟨H⟩ := exists_hart hS
  refine (H.cmp_ck (G := G) (β := β)).imp_right fun h3 => ?_
  have h4 : Emb M (Fn M (K × Coh M K) Prop) H.T := (hS.le_prod (Emb.refl K) (GchCohen.coh_emb hK)).pow.trans (H.pow_le hM hK)
  exact (Positiva.pow_names.trans h4.lift).trans h3

end

end Interna
