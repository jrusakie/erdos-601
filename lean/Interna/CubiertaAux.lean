import Interna.BajaLAux
import Interna.Enunciado

/-!
# Successor cardinals as ordinals, and the transfer from the ordinals to an initial segment

Each infinite small type `C` has a successor cardinal, which is the set of the ordinals less than some ordinal `ζ`. The statement that some level contains
an algebra on `ζ` is the same for the class of the ordinals and for the set of the ordinals less than `Ω`.
-/

namespace Interna.Cubierta
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- A cover of a part of a subtype. -/
theorem cv_sub {C α : Type} [Cod N C] [Small N C] [Cod N α] {S : α → Prop} [Fact (Df N S)] {P : α → Prop} (x₀ : {a // S a}) (h : Cv N C P) :
    Cv N C (fun x : {a // S a} => P x.1) := by
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := C) (β := {a // S a}) (R := fun c t => (∃ t' : {a // S a}, t'.1 = e c) → t.1 = e c) (by fun_prop)
    fun c => by
      by_cases hc : ∃ t' : {a // S a}, t'.1 = e c
      · exact hc.imp fun t ht _ => ht
      · exact ⟨x₀, fun h' => (hc h').elim⟩
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := h1 x.1 hx
  exact ⟨c, Subtype.ext ((hg' c ⟨x, hc.symm⟩).trans hc)⟩

/-- The successor cardinal of an infinite small type, as an ordinal. -/
theorem exists_reg {C : Type} [Cod N C] [Small N C] (hC : Emb N (Om N) C) : ∃ ζ : Od N, Reg N C {z : Od N // z < ζ} := by
  have hS := Sq.of_inf hC
  obtain ⟨c₀⟩ := hS.ne
  let q : Od N → Prop := fun b => ∃ e : Fn N C (Od N), ∀ c, c < b → ∃ x, e x = c
  have hq : Df N q := by simp only [q]; fun_prop
  have h1 : ∃ b, ¬ q b := by
    obtain ⟨H⟩ := exists_hart hS
    obtain ⟨f, hf, hf'⟩ := BajaL.exists_od (N := N) (T := H.T)
    obtain ⟨b, hb⟩ := Od.bdd hf
    refine ⟨b, fun ⟨e, he⟩ => ?_⟩
    obtain ⟨t₀⟩ := H.ne
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := C) (β := H.T) (R := fun c t => (∃ t', f t' = e c) → f t = e c) (by fun_prop) fun c => by
      by_cases hc : ∃ t', f t' = e c
      · exact hc.imp fun t ht _ => ht
      · exact ⟨t₀, fun h' => (hc h').elim⟩
    obtain ⟨t, ht⟩ := H.bdd g hg
    obtain ⟨c, hc⟩ := he (f t) (hb t)
    have h2 : g c = t := hf'.injective ((hg' c ⟨t, hc.symm⟩).trans hc)
    exact lt_irrefl t (by have := ht c; rwa [h2] at this)
  obtain ⟨ζ, hζ, hmin⟩ := Od.least (p := fun b => ¬ q b) (by fun_prop) h1
  have h0 : ∃ z, z < ζ := by
    by_contra h
    push Not at h
    exact hζ ⟨⟨fun _ => ζ, by fun_prop⟩, fun c hc => absurd hc (not_lt.2 (h c))⟩
  obtain ⟨z₀, hz₀⟩ := h0
  have cov : ∀ b : {z : Od N // z < ζ}, ∃ e : Fn N C {z : Od N // z < ζ}, ∀ c, c ≤ b → ∃ x, e x = c := by
    intro b
    obtain ⟨e, he⟩ := not_not.1 (hmin b.1 b.2)
    have h2 : Cv N C (fun z : Od N => z < b.1 ∨ z = b.1) :=
      Cv.or hS ⟨e, e.df, he⟩ ⟨fun _ => b.1, by fun_prop, fun x hx => ⟨c₀, hx.symm⟩⟩
    obtain ⟨e', he', h3⟩ := cv_sub (S := fun z : Od N => z < ζ) ⟨z₀, hz₀⟩ h2
    exact ⟨⟨e', he'⟩, fun c hc => h3 c ((le_iff_lt_or_eq.1 hc).imp id fun h => congrArg Subtype.val h)⟩
  refine ⟨ζ, ⟨⟨z₀, hz₀⟩⟩, hS, hC, cov, fun f hf => ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨E, hE, hE'⟩ := choice (M := N) (α := C) (β := Fn N C {z : Od N // z < ζ}) (R := fun x e => ∀ c, c ≤ f x → ∃ y, e y = c)
    (by fun_prop) fun x => cov (f x)
  have : Nonempty (C × C) := ⟨(c₀, c₀)⟩
  obtain ⟨g, hg, hg'⟩ := hS.emb.surj
  refine hζ ⟨⟨fun c => (E (g c).1 (g c).2).1, by fun_prop⟩, fun c hc => ?_⟩
  obtain ⟨x, hx⟩ := hn ⟨c, hc⟩
  obtain ⟨y, hy⟩ := hE' x _ hx
  obtain ⟨u, hu⟩ := hg' (x, y)
  refine ⟨u, ?_⟩
  change (E (g u).1 (g u).2).1 = c
  rw [hu]; exact congrArg Subtype.val hy

/-- The successor cardinal of `C` does not embed in `C`. -/
theorem not_emb {C K : Type} [Cod N C] [Small N C] [Cod N K] [Small N K] [LinearOrder K] [IWO N K] (hR : Reg N C K) : ¬ Emb N K C := fun h => by
  have := hR.ne
  obtain ⟨g, hg, hg'⟩ := h.surj
  obtain ⟨b, hb⟩ := hR.bdd g hg
  obtain ⟨x, hx⟩ := hg' b
  exact lt_irrefl b (by have := hb x; rwa [hx] at this)

/-- The inclusion of initial segments. -/
theorem emb_seg {a b : Od N} (h : a ≤ b) : Emb N {z : Od N // z < a} {z : Od N // z < b} :=
  ⟨fun z => ⟨z.1, z.2.trans_le h⟩, by fun_prop, fun x y e => Subtype.ext (congrArg (fun z : {z : Od N // z < b} => z.1) e)⟩

/-- An infinite ordinal which embeds in `C` is less than the successor cardinal of `C`. -/
theorem lt_reg {C : Type} [Cod N C] [Small N C] {a ζ : Od N} (hR : Reg N C {z : Od N // z < ζ}) (h : Emb N {z : Od N // z < a} C) : a < ζ :=
  not_le.1 fun hc => not_emb hR ((emb_seg hc).trans h)

/-- The initial segments of the ordinals less than `Ω`. -/
theorem reg_seg {C : Type} [Cod N C] [Small N C] {Ω : Od N} {ζ : {x : Od N // x < Ω}} (hR : Reg N C {z : Od N // z < ζ.1}) :
    Reg N C {x : {x : Od N // x < Ω} // x < ζ} := by
  obtain ⟨z₀⟩ := hR.ne
  refine ⟨⟨⟨⟨z₀.1, z₀.2.trans ζ.2⟩, z₀.2⟩⟩, hR.sq, hR.inf, fun b => ?_, fun f hf => ?_⟩
  · obtain ⟨e, he⟩ := hR.cov ⟨b.1.1, b.2⟩
    refine ⟨⟨fun c => ⟨⟨(e c).1, (e c).2.trans ζ.2⟩, (e c).2⟩, by fun_prop⟩, fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := he ⟨c.1.1, c.2⟩ hc
    exact ⟨x, Subtype.ext (Subtype.ext (congrArg (fun z : {z : Od N // z < ζ.1} => z.1) hx))⟩
  · obtain ⟨b, hb⟩ := hR.bdd (fun c => ⟨(f c).1.1, (f c).2⟩) (by fun_prop)
    exact ⟨⟨⟨b.1, b.2.trans ζ.2⟩, b.2⟩, fun x => hb x⟩

/-- The elements less than `a` are the same. -/
theorem emb_in {Ω : Od N} (a : {x : Od N // x < Ω}) : Emb N {x : {x : Od N // x < Ω} // x < a} {z : Od N // z < a.1} :=
  ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop, fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : {z : Od N // z < a.1} => z.1) e))⟩

theorem emb_out {Ω : Od N} (a : {x : Od N // x < Ω}) : Emb N {z : Od N // z < a.1} {x : {x : Od N // x < Ω} // x < a} :=
  ⟨fun x => ⟨⟨x.1, x.2.trans a.2⟩, x.2⟩, by fun_prop, fun x y e =>
    Subtype.ext (congrArg (fun z : {x : {x : Od N // x < Ω} // x < a} => z.1.1) e)⟩

/-- Functions on `X` with values in the power set of `X`. -/
theorem pow_pow {X Y : Type} [Cod N X] [Small N X] [Cod N Y] [Small N Y] (hX : Sq N X) (h : Emb N Y X) :
    Emb N (Fn N Y (Fn N X Prop)) (Fn N X Prop) :=
  Emb.curry.trans (Emb.pow (hX.le_prod h (Emb.refl X)))

/-- The statement about the algebra is the same for the ordinals and for the ordinals less than `Ω`. -/
theorem th_seg {Ω : Od N} {y w ζ : {x : Od N // x < Ω}} (hw : w < y) (hζ : ζ < y)
    (h : ∃ e C H Q : Od N, (e < y.1 ∧ C < y.1 ∧ H < y.1 ∧ Q < y.1) ∧ Th (fun z => z < y.1) (fun a b => a < b) EE w.1 ζ.1 e C H Q) :
    ∃ e C H Q : {x : Od N // x < Ω}, (e < y ∧ C < y ∧ H < y ∧ Q < y) ∧ Th (fun z => z < y) (fun a b => a < b) (fun a b => EE a.1 b.1) w ζ e C H Q := by
  obtain ⟨e, C, H, Q, ⟨h1, h2, h3, h4⟩, h⟩ := h
  refine ⟨⟨e, h1.trans y.2⟩, ⟨C, h2.trans y.2⟩, ⟨H, h3.trans y.2⟩, ⟨Q, h4.trans y.2⟩, ⟨h1, h2, h3, h4⟩, ?_⟩
  let v : Tp {x : Od N // x < Ω} 6 := (((((((), w), ζ), ⟨e, h1.trans y.2⟩), ⟨C, h2.trans y.2⟩), ⟨H, h3.trans y.2⟩), ⟨Q, h4.trans y.2⟩)
  refine (thU.h _ (fun z => z < y) (fun a b => a < b) (fun a b => EE a.1 b.1) v).2 ?_
  refine (Sat.map (U' := fun z : Od N => z < y.1) (lt' := fun a b => a < b) (E' := EE) (fun x : {x : Od N // x < Ω} => x.1) (fun x hx => hx)
    (fun z hz => ⟨⟨z, hz.trans y.2⟩, hz, rfl⟩) (fun x x' _ _ e => Subtype.ext e) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) thU.φ v
    ⟨⟨⟨⟨⟨⟨trivial, hw⟩, hζ⟩, h1⟩, h2⟩, h3⟩, h4⟩).2 ?_
  exact (thU.h _ (fun z => z < y.1) (fun a b => a < b) EE (v.map fun x : {x : Od N // x < Ω} => x.1)).1 h

end

end Interna.Cubierta
