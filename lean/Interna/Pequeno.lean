import Interna.PequenoAux3

/-!
# Small sets

Martin's axiom for finite partial functions on `T` gives antichains of full type in all sets of limit type and of size at most
`T`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {T : Type} [Cod N T] [Small N T]

/-- The case in which the whole well-ordered set `V` has at most the size of `T`. -/
theorem Pequeno.good_emb (hT : Sq N T) (hinf : Emb N (Om N) T) (hMA : MAC N T) {r : Fn N (V × V) Prop} (hr : NO r) {X : Fn N V Prop}
    (hX : Ind X) (hVT : Emb N V T) : Good r X := by
  obtain ⟨j, hjd, hj⟩ := hVT
  -- the hierarchy with a length greater than the size of `V`
  obtain ⟨⟨S, ne, cov, bdd, -⟩⟩ := exists_hart hT
  have hS : Reg N T S := ⟨ne, hT, hinf, cov, bdd⟩
  have hgt : ∀ σ : S, ∃ τ, σ < τ := fun σ => by
    obtain ⟨b, hb⟩ := bdd (fun _ => σ) (by fun_prop)
    exact ⟨b, hb hT.ne.some⟩
  have hK := reix_om (N := N)
  obtain ⟨L, hL⟩ := exists_esc (N := N) V (Om N) S
  obtain ⟨η, D, B, hD, hD', hB, hY⟩ := exists_blocks hK hL hgt (hL.bound hK hS ⟨j, hjd, hj⟩) hX (Pequeno.lim_into hX.1)
  -- there is only one block
  obtain ⟨d, hd⟩ := hD.resolve_right fun h => hD' (Pequeno.lim_into h)
  obtain ⟨hBX, hBL⟩ := hB d ((hd d).2 rfl)
  obtain ⟨A, hA, hAL⟩ := Pequeno.exists_antichain (j := ⟨j, hjd⟩) hT hinf hMA hL hr hj (cov η) hBL
  refine ⟨cap A (sect B d), fun x hx => hBX.1 x hx.2, fun a b ha hb => hA a b ha.1 hb.1, hY _ fun d' hd' => ?_⟩
  cases (hd d').1 hd'
  exact Pequeno.L_sub hL hAL fun v hv => ⟨hv, hv.2⟩

omit [IWO N V] in
/-- Transfer along an increasing enumeration `i` of `X` by a well-ordered set `U`. -/
theorem Pequeno.good_transfer {U : Type} [Cod N U] [Small N U] [LinearOrder U] [IWO N U] {r : Fn N (V × V) Prop} (hr : NO r)
    {X : Fn N V Prop} (hX : Ind X) {i : U → V} (hi : Df N i) (hm : StrictMono i) (hiX : ∀ x, X x ↔ ∃ u, i u = x)
    (H : ∀ r' : Fn N (U × U) Prop, NO r' → Ind (full N U) → Good r' (full N U)) : Good r X := by
  obtain ⟨⟨⟨x₀, h0⟩, hlim⟩, hind⟩ := hX
  obtain ⟨u₀, -⟩ := (hiX x₀).1 h0
  -- the inverse of `i`
  obtain ⟨q, hq, hq'⟩ : ∃ q : V → U, Df N q ∧ ∀ u, q (i u) = u := by
    obtain ⟨q, hq, hq'⟩ := choice (M := N) (α := V) (β := U) (R := fun x u => X x → i u = x) (by fun_prop) fun x => by
      by_cases hx : X x
      · exact ((hiX x).1 hx).imp fun u hu _ => hu
      · exact ⟨u₀, fun h => (hx h).elim⟩
    exact ⟨q, hq, fun u => hm.injective (hq' _ ((hiX _).2 ⟨u, rfl⟩))⟩
  let up : Fn N U Prop → Fn N V Prop := fun Y => ⟨fun x => ∃ u, i u = x ∧ Y u, by fun_prop⟩
  let r' : Fn N (U × U) Prop := ⟨fun z => r (i z.1, i z.2), by fun_prop⟩
  have hr' : NO r' := by
    refine ⟨fun a => hr.irrefl (i a), fun h h' => hr.trans h h', fun a => ?_, fun h h' => ?_, ?_⟩
    · exact ((hr.fin (i a)).image hq).mono fun b hb => ⟨i b, hb, (hq' b).symm⟩
    · exact (hr.chain h h').imp (fun h => hm.injective h) id
    · rintro ⟨f, hf⟩
      exact hr.wf ⟨⟨fun n => i (f n), by fun_prop⟩, hf⟩
  -- a map of `X` into itself gives a map of `U` into itself
  have pull : ∀ Z : Fn N V Prop, ∀ Y : Fn N U Prop, (∀ x, Z x → ∃ u, i u = x ∧ Y u) → Into X Z → Into (full N U) Y := by
    rintro Z Y hZ ⟨f, hf, hf'⟩
    have hX' : ∀ u, X (i u) := fun u => (hiX _).2 ⟨u, rfl⟩
    refine ⟨⟨fun u => q (f (i u)), by fun_prop⟩, fun u _ => ?_, fun u v _ _ huv => ?_⟩
    · obtain ⟨w, hw, hwY⟩ := hZ _ (hf _ (hX' u))
      change Y (q (f (i u)))
      rw [← hw, hq']; exact hwY
    · obtain ⟨w, hw, -⟩ := hZ _ (hf _ (hX' u))
      obtain ⟨w', hw', -⟩ := hZ _ (hf _ (hX' v))
      have h1 := hf' _ _ (hX' u) (hX' v) (hm huv)
      change q (f (i u)) < q (f (i v))
      rw [← hw, ← hw'] at h1 ⊢
      rw [hq', hq']; exact hm.lt_iff_lt.1 h1
  have hU : Ind (full N U) := by
    refine ⟨⟨⟨u₀, trivial⟩, fun u _ => ?_⟩, fun Y => ?_⟩
    · obtain ⟨y, hy, hy'⟩ := hlim (i u) ((hiX _).2 ⟨u, rfl⟩)
      obtain ⟨v, rfl⟩ := (hiX y).1 hy
      exact ⟨v, trivial, hm.lt_iff_lt.1 hy'⟩
    · refine (hind (up Y)).imp (pull _ _ ?_) (pull _ _ ?_)
      · rintro x ⟨-, u, hu, huY⟩
        exact ⟨u, hu, trivial, huY⟩
      · rintro x ⟨hx, hn⟩
        obtain ⟨u, hu⟩ := (hiX x).1 hx
        exact ⟨u, hu, trivial, fun huY => hn ⟨u, hu, huY⟩⟩
  obtain ⟨Y, -, hY, f, hf, hf'⟩ := H r' hr' hU
  refine ⟨up Y, ?_, ?_, ⟨fun x => i (f (q x)), by fun_prop⟩, fun x _ => ⟨_, rfl, hf _ trivial⟩, fun x y hx hy hxy => ?_⟩
  · rintro x ⟨u, hu, -⟩; exact (hiX x).2 ⟨u, hu⟩
  · rintro _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩ h
    exact hY u v hu hv h
  · obtain ⟨u, rfl⟩ := (hiX x).1 hx
    obtain ⟨v, rfl⟩ := (hiX y).1 hy
    change i (f (q (i u))) < i (f (q (i v)))
    rw [hq', hq']
    exact hm (hf' _ _ trivial trivial (hm.lt_iff_lt.1 hxy))

theorem good_small (hT : Sq N T) (hinf : Emb N (Om N) T) (hMA : MAC N T) {r : Fn N (V × V) Prop} (hr : NO r) {X : Fn N V Prop}
    (hX : Ind X) (hXT : ∃ e : Fn N V T, ∀ x y, X x → X y → e x = e y → x = y) : Good r X := by
  obtain ⟨e, he⟩ := hXT
  have : Fact (Df N (fun x : V => X x)) := ⟨X.df⟩
  exact Pequeno.good_transfer (U := {x : V // X x}) hr hX (i := fun u => u.1) (by fun_prop) (fun u v h => h)
    (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩)
    fun r' hr' hU => Pequeno.good_emb hT hinf hMA hr' hU
      ⟨fun u => e u.1, by fun_prop, fun u v h => Subtype.ext (he _ _ u.2 v.2 h)⟩

end

end Interna
