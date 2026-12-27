import Interna.ErdosLAux
import Interna.BajaL

/-!
# The ordinals less than `Ω` as a set of the constructible structure

The set of the ordinals less than `Ω`, with its order, is a small well-ordered set of the constructible structure. An infinite initial segment
is infinite in the constructible structure too, and a set of ordinals that is finite in the model is covered by a map of the constructible structure.
-/

namespace Interna.CubreL
open Puente OAI.PartitionConsistency Interna.BajaL

section
variable {N : Type} [SetModel N]
attribute [local instance] modelL

/-! ## Initial segments of the ordinals -/

theorem exists_set (d : Od N) : ∃ D : Od N, ∀ x : Od N, x ε D ↔ x < d := cs_lt d

scoped instance factL (d : Od N) : Fact (Df (Od N) (fun x : Od N => x < d)) := by
  obtain ⟨D, hD⟩ := exists_set d
  exact ⟨(by fun_prop : Df (Od N) (fun x : Od N => x ε D)).congrP fun x => (hD x).symm⟩

scoped instance smallL (d : Od N) : Small (Od N) {x : Od N // x < d} := by
  obtain ⟨D, hD⟩ := exists_set d
  exact Small.of_mem D fun a => (hD _).2 a.2

/-- The order of the ordinals less than `d` is a set of the constructible structure. -/
theorem df_ltL (d : Od N) : Df (Od N) (fun z : {x : Od N // x < d} × {x : Od N // x < d} => z.1.1 < z.2.1) := by
  obtain ⟨r, hr⟩ := ((cs_lt d).prod (cs_lt d)).ord
  refine (by fun_prop : Df (Od N) (fun z : {x : Od N // x < d} × {x : Od N // x < d} => pr z.1.1 z.2.1 ε r)).congrP fun z => ?_
  rw [prL]
  refine Iff.trans ⟨fun h => ?_, ?_⟩ (hr _).symm
  · exact ⟨⟨_, _, z.1.2, z.2.2, rfl⟩, _, _, rfl, h⟩
  · rintro ⟨_, u, w, h, h1⟩
    obtain ⟨rfl, rfl⟩ := pA_inj.1 h
    exact h1

scoped instance iwoL (d : Od N) : IWO (Od N) {x : Od N // x < d} where
  le' := by
    have h := df_ltL d
    have h1 : Df (Od N) (fun z : {x : Od N // x < d} × {x : Od N // x < d} => z.2.1 < z.1.1) :=
      h.comp (f := fun z : {x : Od N // x < d} × {x : Od N // x < d} => (z.2, z.1)) (by fun_prop)
    exact h1.not.congrP fun z => not_lt.symm
  min := by
    intro p hp hne
    obtain ⟨x, hx⟩ := hne
    have hq : Df (Od N) (fun z : Od N => ∃ x : {x : Od N // x < d}, x.1 = z ∧ p x) := by fun_prop
    obtain ⟨_, ⟨z, rfl, hz⟩, h⟩ := Od.least (df_of_dfL hq) ⟨x.1, x, rfl, hx⟩
    exact ⟨z, hz, fun b hb => not_lt.1 fun h' => h b.1 h' ⟨b, rfl, hb⟩⟩

/-- The two codes of the ordinals less than `d` are related definably over the model. -/
scoped instance liftSeg (d : Od N) : Lift N {x : Od N // x < d} := ⟨Df.id (M := N) (α := {x : Od N // x < d})⟩

/-! ## Infinite segments -/

/-- The initial segments of the natural numbers of the constructible structure are finite in the model. -/
theorem fnt_seg [Cod N (Om (Od N))] [Lift N (Om (Od N))] (a : Om (Od N)) : Fnt N (fun k : Om (Od N) => k.1 ε a.1) := by
  have hw : IWO N (Om (Od N)) := iwo_lift
  have h1 : Df (Od N) (fun z : Om (Od N) × Om (Od N) => z.2.1 ε z.1.1) := by fun_prop
  have h2 : Df N (fun z : Om (Od N) × Om (Od N) => z.2.1 ε z.1.1) := lift_pred h1
  refine IWO.ind (M := N) (p := fun a : Om (Od N) => Fnt N (fun k : Om (Od N) => k.1 ε a.1)) (Df.fnt h2) (fun a ih => ?_) a
  rcases Om.cases a with rfl | ⟨b, rfl⟩
  · have : Nonempty (Om (Od N)) := ⟨Om.zero⟩
    exact Fnt.empty.mono fun k hk => (not_mem_emp _ hk).elim
  · exact (ErdosL.fnt_ins (ih b (Om.lt_succ_self b)) b).mono fun k hk => (mem_suc.1 hk).imp_right Subtype.ext

/-- An initial segment that is infinite in the model is infinite in the constructible structure. -/
theorem inf_L {d : Od N} (h : Emb N (Om N) {x : Od N // x < d}) : Emb (Od N) (Om (Od N)) {x : Od N // x < d} := by
  obtain ⟨f, hf, hf'⟩ := h
  rcases cmp (M := Od N) (Om.wo (M := Od N)) (f Om.zero) with h | ⟨a, g, hg, hg', h⟩
  · exact h
  · exfalso
    let _ : Cod N (Om (Od N)) := up (Om (Od N))
    have : Lift N (Om (Od N)) := up_lift _
    obtain ⟨e, he, hes⟩ := exists_om (M := N)
    have : Small N (Om (Od N)) := Small.of_surj he hes
    have hgN : Df N g := lift_fun hg
    have : Nonempty (Om N) := ⟨Om.zero⟩
    obtain ⟨n, hn⟩ := (ErdosL.fnt_pre (f := fun n => g (f n)) (by fun_prop) (hg'.comp hf') (s := fun _ => True) (fnt_seg a)
      fun n _ => h (f n)).exists_not (by fun_prop)
    exact hn trivial

/-! ## Finite sets -/

/-- A finite set of ordinals less than `Ω` is covered by a map of the constructible structure. -/
theorem cv_fin {Ω d : Od N} (hI : Sq (Od N) {x : Od N // x < d}) (o : {x : Od N // x < Ω}) (p : Fn N {x : Od N // x < Ω} Prop) (hp : Fnt N p) :
    Cv (Od N) {x : Od N // x < d} p := by
  let _ : Cod N (Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}) := up _
  have : Lift N (Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}) := up_lift _
  have h1 : Df N (fun z : Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω} × {x : Od N // x < d} => z.1 z.2) :=
    lift_fun (f := fun z : Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω} × {x : Od N // x < d} => z.1 z.2) (by fun_prop)
  obtain ⟨e, he⟩ : ∃ e : Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}, ∀ w, p w → ∃ i, e i = w := by
    refine Fnt.ind (M := N) (Q := fun p : Fn N {x : Od N // x < Ω} Prop =>
      ∃ e : Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}, ∀ w, p w → ∃ i, e i = w) ?_ ?_ ?_ p hp
    · have h2 : Df N (fun z : (((Fn N {x : Od N // x < Ω} Prop) × Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}) × {x : Od N // x < Ω}) ×
          {x : Od N // x < d} => z.1.1.2 z.2) := h1.comp (f := fun z : (((Fn N {x : Od N // x < Ω} Prop) ×
            Fn (Od N) {x : Od N // x < d} {x : Od N // x < Ω}) × {x : Od N // x < Ω}) × {x : Od N // x < d} => (z.1.1.2, z.2)) (by fun_prop)
      fun_prop
    · exact fun s hs => ⟨⟨fun _ => o, by fun_prop⟩, fun w hw => (hs w hw).elim⟩
    · rintro s t a ⟨e, he⟩ ht
      obtain ⟨i⟩ := hI.ne
      obtain ⟨e', he', h⟩ := Cv.or hI (S := fun w => s w) (S' := fun w => w = a) ⟨e, e.df, he⟩ ⟨fun _ => a, by fun_prop, fun x hx => ⟨i, hx.symm⟩⟩
      exact ⟨⟨e', he'⟩, fun w hw => h w ((ht w).1 hw)⟩
  exact ⟨e, e.df, he⟩

end

end Interna.CubreL
