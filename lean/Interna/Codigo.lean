import Interna.Arbol
import Interna.Enunciado
import Interna.BajaL
import Interna.CodigoAux

/-!
# Codes in the constructible hierarchy
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
attribute [local instance] modelL

/-- If no nonempty well-ordered set of the constructible structure has free sequences there, then for every `ζ > 0` some level of the hierarchy contains
an algebra on `ζ` without free sequences. The ordinal `w` is infinite and countable. -/
theorem exists_code (h : ∀ (W : Type) [Cod (Od N) W] [Small (Od N) W] [LinearOrder W] [IWO (Od N) W], Nonempty W → ¬ Free (Od N) W) :
    ∃ w : Od N, Ctb N (fun z : Od N => z ≤ w) ∧ Emb N (Om N) {z : Od N // z < w} ∧ ∀ ζ : Od N, (∃ z, z < ζ) → ∃ y, w < y ∧ ζ < y ∧
      ∃ e C H Q, (e < y ∧ C < y ∧ H < y ∧ Q < y) ∧ Th (fun z => z < y) (fun a b => a < b) EE w ζ e C H Q := by
  obtain ⟨w, hw1, hw2, ⟨z₀, hz₀⟩, hw4⟩ := Codigo.exists_w N
  refine ⟨w, hw1, hw2, fun ζ hζ => ?_⟩
  -- the natural numbers of the constructible structure correspond to some ordinals less than `w`
  obtain ⟨A, hA⟩ : ∃ A : Od N, ∀ x : Od N, x ε A ↔ x < w := cs_lt w
  have hAw := Codigo.iwo_seg hA
  obtain ⟨i, hi, hi'⟩ := Codigo.emb_om (M := Od N) (W := El A) ⟨⟨z₀, (hA _).2 hz₀⟩⟩ fun x => by
    obtain ⟨y, h1, h2⟩ := hw4 x.1 ((hA _).1 x.2)
    exact ⟨⟨y, (hA _).2 h2⟩, h1⟩
  have hiw : ∀ n, (i n).1 < w := fun n => (hA _).1 (i n).2
  -- the algebra on the ordinals less than `ζ`
  obtain ⟨D, hD⟩ : ∃ D : Od N, ∀ x : Od N, x ε D ↔ x < ζ := cs_lt ζ
  have hDw := Codigo.iwo_seg hD
  have hne : Nonempty (El D) := by
    obtain ⟨z, hz⟩ := hζ
    exact ⟨⟨z, (hD _).2 hz⟩⟩
  obtain ⟨V, _, _, _, _, e, C, H, Q, hC, hH, hQ, h1, h2, h3⟩ := exists_alg (K := Od N) hne (h (El D) hne)
  obtain ⟨g, hg, hgm⟩ := Codigo.exists_map (N := N) (V := V)
  have hgi : ∀ {a b}, g a = g b → a = b := fun e => hgm.injective e
  -- the codes of its operations and of its relation
  have hc : Df (Od N) (fun z : El D × V => pr (pr z.1.1 (g z.2)) (g (C z))) := by fun_prop
  have hh : Df (Od N) (fun z : Om (Od N) × V => pr (pr (i z.1).1 (g z.2)) (H z).1) := by fun_prop
  have : Fact (Df (Od N) (fun z : V × V => Q z.1 z.2)) := ⟨hQ⟩
  have hq : Df (Od N) (fun z : {z : V × V // Q z.1 z.2} => pr (g z.1.1) (g z.1.2)) := by fun_prop
  obtain ⟨cC, hcC⟩ : ∃ c : Od N, ∀ x a b, EE (pA (pA x a) b) c ↔ ∃ (u : El D) (v : V), x = u.1 ∧ a = g v ∧ b = g (C (u, v)) := by
    refine ⟨img (fun z : El D × V => pr (pr z.1.1 (g z.2)) (g (C z))), fun x a b => ?_⟩
    rw [← prL, ← prL]
    refine (mem_img hc).trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, h4⟩
      obtain ⟨h4, h5⟩ := pr_inj.1 (show pr (pr x a) b = pr (pr u.1 (g v)) (g (C (u, v))) from h4)
      obtain ⟨h4, h6⟩ := pr_inj.1 h4
      exact ⟨u, v, h4, h6, h5⟩
    · rintro ⟨u, v, rfl, rfl, rfl⟩
      exact ⟨(u, v), rfl⟩
  obtain ⟨cH, hcH⟩ : ∃ c : Od N, ∀ x a b, EE (pA (pA x a) b) c ↔ ∃ (n : Om (Od N)) (v : V), x = (i n).1 ∧ a = g v ∧ b = (H (n, v)).1 := by
    refine ⟨img (fun z : Om (Od N) × V => pr (pr (i z.1).1 (g z.2)) (H z).1), fun x a b => ?_⟩
    rw [← prL, ← prL]
    refine (mem_img hh).trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, h4⟩
      obtain ⟨h4, h5⟩ := pr_inj.1 (show pr (pr x a) b = pr (pr (i u).1 (g v)) (H (u, v)).1 from h4)
      obtain ⟨h4, h6⟩ := pr_inj.1 h4
      exact ⟨u, v, h4, h6, h5⟩
    · rintro ⟨u, v, rfl, rfl, rfl⟩
      exact ⟨(u, v), rfl⟩
  obtain ⟨cQ, hcQ⟩ : ∃ c : Od N, ∀ a b, EE (pA a b) c ↔ ∃ u v : V, Q u v ∧ a = g u ∧ b = g v := by
    refine ⟨img (fun z : {z : V × V // Q z.1 z.2} => pr (g z.1.1) (g z.1.2)), fun a b => ?_⟩
    rw [← prL]
    refine (mem_img hq).trans ⟨?_, ?_⟩
    · rintro ⟨⟨⟨u, v⟩, h5⟩, h4⟩
      obtain ⟨h4, h6⟩ := pr_inj.1 (show pr a b = pr (g u) (g v) from h4)
      exact ⟨u, v, h5, h4, h6⟩
    · rintro ⟨u, v, h5, rfl, rfl⟩
      exact ⟨⟨(u, v), h5⟩, rfl⟩
  -- a level that contains the codes
  obtain ⟨m₁, a1, a2⟩ := Od.gt2 w ζ
  obtain ⟨m₂, a3, a4⟩ := Od.gt2 (g e) cC
  obtain ⟨m₃, a5, a6⟩ := Od.gt2 cH cQ
  obtain ⟨m₄, a7, a8⟩ := Od.gt2 m₁ m₂
  obtain ⟨y, a9, a10⟩ := Od.gt2 m₄ m₃
  have bw : w < y := a1.trans (a7.trans a9)
  have bζ : ζ < y := a2.trans (a7.trans a9)
  have be : g e < y := a3.trans (a8.trans a9)
  have bC : cC < y := a4.trans (a8.trans a9)
  have bH : cH < y := a5.trans a10
  have bQ : cQ < y := a6.trans a10
  have bD : ∀ u : El D, u.1 < y := fun u => ((hD _).1 u.2).trans bζ
  have bi : ∀ n, (i n).1 < y := fun n => (hiw n).trans bw
  have cC' : ∀ u v, EE (pA (pA u.1 (g v)) (g (C (u, v)))) cC := fun u v => (hcC _ _ _).2 ⟨u, v, rfl, rfl, rfl⟩
  have bV : ∀ u v, g (C (u, v)) < y := fun u v => ((lt_pA_right _ _).trans (cC' u v).lt).trans bC
  -- the elements that cannot be put in front of a sequence
  have occ : ∀ (v : V) (u : El D), g v < y → ¬ Occ (fun z => z < y) (fun a b => a < b) EE w cH (g v) u.1 → ∀ n, H (n, v) ≠ u := by
    rintro v u hv ho n rfl
    exact ho ⟨(i n).1, bi n, hiw n, (Codigo.tri_iff bH (bi n) hv (bD _)).2 ((hcH _ _ _).2 ⟨n, v, rfl, rfl, rfl⟩)⟩
  refine ⟨y, bw, bζ, g e, cC, cH, cQ, ⟨be, bC, bH, bQ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hxζ ho
    let u : El D := ⟨x, (hD x).2 hxζ⟩
    exact ⟨g (C (u, e)), bV _ _, (Codigo.tri_iff bC hx be (bV _ _)).2 (cC' u e),
      (Codigo.dos_iff bQ (bV _ _) be).2 ((hcQ _ _).2 ⟨_, _, h1 u (occ e u be ho), rfl, rfl⟩)⟩
  · intro x hx c hc d hd hxζ hdc ho1 ho2
    let u : El D := ⟨x, (hD x).2 hxζ⟩
    obtain ⟨d', c', h4, rfl, rfl⟩ := (hcQ _ _).1 ((Codigo.dos_iff bQ hd hc).1 hdc)
    exact ⟨g (C (u, c')), bV _ _, g (C (u, d')), bV _ _, (Codigo.tri_iff bC hx hc (bV _ _)).2 (cC' u c'),
      (Codigo.tri_iff bC hx hd (bV _ _)).2 (cC' u d'),
      (Codigo.dos_iff bQ (bV _ _) (bV _ _)).2 ((hcQ _ _).2 ⟨_, _, h2 u c' d' h4 (occ d' u hd ho1) (occ c' u hc ho2), rfl, rfl⟩)⟩
  · intro x hx c hc d hd d' hd' h4 h5
    obtain ⟨u, v, rfl, rfl, rfl⟩ := (hcC _ _ _).1 ((Codigo.tri_iff bC hx hc hd).1 h4)
    obtain ⟨u', v', h6, h7, rfl⟩ := (hcC _ _ _).1 ((Codigo.tri_iff bC hx hc hd').1 h5)
    obtain rfl := Subtype.ext h6
    obtain rfl := hgi h7
    rfl
  · intro n hn c hc x hx x' hx' h4 h5
    obtain ⟨k, v, rfl, rfl, rfl⟩ := (hcH _ _ _).1 ((Codigo.tri_iff bH hn hc hx).1 h4)
    obtain ⟨k', v', h6, h7, rfl⟩ := (hcH _ _ _).1 ((Codigo.tri_iff bH hn hc hx').1 h5)
    obtain rfl := hi' (Subtype.ext h6)
    obtain rfl := hgi h7
    rfl
  · intro c hc d hd h4
    obtain ⟨d', c', hdc, rfl, rfl⟩ := (hcQ _ _).1 ((Codigo.dos_iff bQ hd hc).1 h4)
    exact hgm (h3 _ _ hdc)

end

end Interna
