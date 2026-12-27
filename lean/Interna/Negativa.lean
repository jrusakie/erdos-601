import Interna.Universal
import Interna.Aplicacion
import Interna.Grafo

/-!
# The universal statement gives free sequences below a successor cardinal of the right size
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

namespace Negativa

omit [LinearOrder T] [IWO N T] in
/-- A successor cardinal is infinite. -/
theorem inf_of_reg (hK : Reg N T K) : Emb N (Om N) K := by
  have hne := hK.ne
  rcases cmp (IWO.wo (M := N) (α := K)) hK.sq.ne.some with h | ⟨_, g, hg, hg', _⟩
  · obtain ⟨u, hu, hu'⟩ := h.surj
    obtain ⟨b, hb⟩ := hK.bdd u hu
    obtain ⟨t, rfl⟩ := hu' b
    exact (lt_irrefl _ (hb t)).elim
  · exact hK.inf.trans ⟨g, hg, hg'⟩

/-- An initial segment of `V` as a well-ordered set. -/
abbrev Seg {V : Type} [LinearOrder V] (x : V) : Type := {v : V // v < x}

omit [LinearOrder T] [IWO N T] in
/-- If the universal statement holds, then for each assignment of finite subsets of `K` to the elements of an initial segment of limit
type some `i ∈ K` is omitted on a subset of the same type. The proof applies the universal statement to the graph of `exists_graph`. -/
theorem no_mapping (hU : Uni N) (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) {V : Type} [Cod N V] [Small N V] [LinearOrder V]
    [IWO N V] (hV : Reg N K V) (x : V) (F : Fn N (V × K) Prop) (hF : ∀ v, Fnt N (fun i => F (v, i))) (hx : Lim (init (N := N) x)) :
    ∃ i, Into (init (N := N) x) ⟨fun v => v < x ∧ ¬ F (v, i), by fun_prop⟩ := by
  classical
  -- the segment has at most the size of `K`
  have hVK : Emb N (Seg x) K := by
    obtain ⟨u, hu⟩ := hV.cov x
    obtain ⟨j, hj, hj'⟩ := choice (M := N) (α := Seg x) (β := K) (R := fun v k => u k = v.1) (by fun_prop) fun v => hu v.1 v.2.le
    exact ⟨j, hj, fun v w h => Subtype.ext (by rw [← hj' v, h, hj' w])⟩
  obtain ⟨g, hg, hray, hind⟩ := exists_graph hK hpow hVK ⟨fun z => F (z.1.1, z.2), by fun_prop⟩ fun v => hF v.1
  have hlim : Lim (full N (Seg x)) := by
    obtain ⟨⟨v, hv⟩, h⟩ := hx
    refine ⟨⟨⟨v, hv⟩, trivial⟩, fun w _ => ?_⟩
    obtain ⟨z, hz, hwz⟩ := h w.1 w.2
    exact ⟨⟨z, hz⟩, trivial, hwz⟩
  obtain ⟨Y, hY, f, hf, hf'⟩ := hU (Seg x) hlim g hg hray
  obtain ⟨i, hi⟩ := hind Y hY
  obtain ⟨φ, hφ, hφ'⟩ := choice (M := N) (α := V) (β := V) (R := fun v w => v < x → ∃ u : Seg x, u.1 = v ∧ w = (f u).1) (by fun_prop)
    fun v => by
      by_cases hv : v < x
      · exact ⟨(f ⟨v, hv⟩).1, fun _ => ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      · exact ⟨v, fun h => (hv h).elim⟩
  have key : ∀ v (hv : v < x), φ v = (f ⟨v, hv⟩).1 := fun v hv => by
    obtain ⟨u, rfl, hu⟩ := hφ' v hv
    exact hu
  refine ⟨i, ⟨φ, hφ⟩, fun v hv => ?_, fun v w hv hw hvw => ?_⟩
  · change φ v < x ∧ ¬ F (φ v, i)
    rw [key v hv]
    exact ⟨(f ⟨v, hv⟩).2, hi _ (hf _ trivial)⟩
  · change φ v < φ w
    rw [key v hv, key w hw]
    exact hf' ⟨v, hv⟩ ⟨w, hw⟩ trivial trivial hvw

end Negativa

/-- If the universal statement holds, `K` is the successor cardinal of `T` and `2 ^ T` is at most `K`, then `T` has free sequences. -/
theorem free_of_uni (hU : Uni N) (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) : Free N T := by
  by_contra h
  have hinf := Negativa.inf_of_reg hK
  have hsq := Sq.of_inf hinf
  obtain ⟨H⟩ := exists_hart hsq
  have hV : Reg N K H.T := ⟨H.ne, hsq, hinf, H.cov, H.bdd⟩
  obtain ⟨x, F, hF, hx, hn⟩ := setMapping_of_not_free hK hV h
  obtain ⟨i, hi⟩ := Negativa.no_mapping hU hK hpow hV x F hF hx
  exact hn i hi

/-- The universal statement contradicts the generalized continuum hypothesis (the continuum hypothesis is sufficient). -/
theorem not_uni_of_gch (h : Gch N) : ¬ Uni N := by
  intro hU
  obtain ⟨H⟩ := exists_hart (Sq.om (M := N))
  have hK : Reg N (Om N) H.T := ⟨H.ne, Sq.om, Emb.refl _, H.cov, H.bdd⟩
  exact not_free_om (free_of_uni hU hK (Hart.pow_le h (Emb.refl _) H))

end

end Interna
