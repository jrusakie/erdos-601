import Interna.Casco
import Interna.BajaL
import Interna.CubreLAux
import Interna.CubreLAux2

/-!
# Closed sets that are constructible

The ordinals less than `Ω` are a small well-ordered set of the constructible structure. A Skolem hull of the constructible structure, for one formula that
expresses the least witnesses for all the formulas of a finite list, is a constructible set which is closed at its levels.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- The relation of the constructible hierarchy, on the ordinals less than `Ω`. -/
def EO (Ω : Od N) (x y : {x : Od N // x < Ω}) : Prop := EE x.1 y.1

/-- The relation of the hierarchy satisfies its rule on the ordinals less than `Ω`. -/
theorem jer_od (Ω : Od N) : Jer N (EO Ω) := by
  refine ⟨by unfold EO; fun_prop, fun x y => (EE.spec x.1 y.1).trans (and_congr_right fun hxy => Iff.symm ?_)⟩
  exact Phi.map (U := fun z : {x : Od N // x < Ω} => z < y) (lt := fun a b => a < b) (E := EO Ω) (U' := fun z : Od N => z < y.1)
    (lt' := fun a b => a < b) (E' := EE) (fun z : {x : Od N // x < Ω} => z.1) (fun z hz => hz) (fun z hz => ⟨⟨z, hz.trans y.2⟩, hz, rfl⟩)
    (fun u w _ _ h => Subtype.ext h) (fun u w _ _ => Iff.rfl) (fun u w _ _ => Iff.rfl) hxy

section
attribute [local instance] modelL
open scoped Interna.CubreL

/-- The hull in the constructible structure. -/
theorem CubreL.exists_hull (Λ : ℕ → Ws) (m : ℕ) {Ω : Od N} (ξ' δ : {x : Od N // x < Ω}) (p : Fn N {x : Od N // x < Ω} Prop) (hp : Fnt N p)
    (hinf : Emb N (Om N) {z : Od N // z < δ.1}) :
    ∃ H : {x : Od N // x < Ω} → Prop, Df (Od N) H ∧ (∀ z, z < δ ∨ p z → H z) ∧ Cer (EO Ω) Λ m m ξ' H ∧ Cv (Od N) {z : Od N // z < δ.1} H := by
  have hI := CubreL.inf_L hinf
  have hS := Sq.of_inf hI
  obtain ⟨φ, hφ⟩ := CubreL.exists_cer Λ m
  obtain ⟨e, he, he'⟩ := CubreL.cv_fin hS δ p hp
  have hE : Df (Od N) (fun z : {x : Od N // x < Ω} × {x : Od N // x < Ω} => EO Ω z.1 z.2) :=
    (by fun_prop : Df (Od N) (fun z : {x : Od N // x < Ω} × {x : Od N // x < Ω} => z.1.1 ε z.2.1))
  obtain ⟨i₀⟩ := hS.ne
  have c1 : Cv (Od N) {z : Od N // z < δ.1} (fun z : {x : Od N // x < Ω} => z < δ) :=
    ⟨fun i => ⟨i.1, i.2.trans δ.2⟩, by fun_prop, fun z hz => ⟨⟨z.1, hz⟩, rfl⟩⟩
  have c2 : Cv (Od N) {z : Od N // z < δ.1} (fun z : {x : Od N // x < Ω} => ∃ i, e i = z) := ⟨e, he, fun _ h => h⟩
  have c3 : Cv (Od N) {z : Od N // z < δ.1} (fun z : {x : Od N // x < Ω} => z = ξ') := ⟨fun _ => ξ', by fun_prop, fun _ h => ⟨i₀, h.symm⟩⟩
  obtain ⟨H, hH, h1, h2, h3⟩ := exists_sk_hull hE hI hS (S := fun z => (z < δ ∨ ∃ i, e i = z) ∨ z = ξ') (by fun_prop)
    ((c1.or hS c2).or hS c3) φ
  exact ⟨H, hH, fun z hz => h1 z (Or.inl (hz.imp_right (he' z))), hφ h3 ξ' (h1 ξ' (Or.inr rfl)), h2⟩

/-- A subset of the constructible structure as a constructible set. -/
theorem CubreL.exists_code_hull {Ω d : Od N} {H : {x : Od N // x < Ω} → Prop} (hH : Df (Od N) H) (hc : Cv (Od N) {z : Od N // z < d} H) :
    ∃ y : Od N, (fun z : {x : Od N // x < Ω} => EE z.1 y) = H ∧ Cv N {z : Od N // z < d} (fun z : Od N => EE z y) := by
  obtain ⟨e, he, h3⟩ := hc
  have hy : ∀ x : Od N, EE x (compr (M := Od N) H) ↔ ∃ a : {x : Od N // x < Ω}, x = a.1 ∧ H a := fun x => mem_compr (M := Od N) hH
  refine ⟨compr (M := Od N) H, funext fun z => propext ((hy z.1).trans ⟨?_, fun h => ⟨z, rfl, h⟩⟩), fun i => (e i).1, ?_, fun x hx => ?_⟩
  · rintro ⟨a, h, ha⟩
    exact (Subtype.ext h : z = a) ▸ ha
  · have h4 : Df N e := BajaL.lift_fun he
    fun_prop
  · obtain ⟨a, rfl, ha⟩ := (hy x).1 hx
    obtain ⟨i, rfl⟩ := h3 a ha
    exact ⟨i, rfl⟩

end

/-- The ordinals less than `δ` and a finite set of ordinals are contained in a constructible set `y` which is closed at the level `ξ'`, and `y` has at most as many
elements as `δ`. -/
theorem exists_hullL (Λ : ℕ → Ws) (m : ℕ) {Ω : Od N} (ξ' δ : {x : Od N // x < Ω}) (p : Fn N {x : Od N // x < Ω} Prop) (hp : Fnt N p)
    (hinf : Emb N (Om N) {z : Od N // z < δ.1}) :
    ∃ y : Od N, (∀ z : {x : Od N // x < Ω}, z < ξ' → z < δ ∨ p z → EE z.1 y) ∧ Cer (EO Ω) Λ m m ξ' (fun z => EE z.1 y) ∧
      Cv N {z : Od N // z < δ.1} (fun z : Od N => EE z y) := by
  obtain ⟨H, hH, h1, h2, h3⟩ := CubreL.exists_hull Λ m ξ' δ p hp hinf
  obtain ⟨y, rfl, h4⟩ := CubreL.exists_code_hull hH h3
  exact ⟨y, fun z _ hz => h1 z hz, h2, h4⟩

end

end Interna
