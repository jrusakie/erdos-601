import Interna.BajaL

/-!
# Power sets of ordinals, and codes of constructible sets

In a model `N` of ZFC there is a definable function on the ordinals which gives to each ordinal `b` an ordinal `c > b` with at least as many elements as there are
subsets of `b`. By condensation, a constructible subset of `θ` has a code with at most as many predecessors as `θ`. So there are at most as many constructible subsets of
`θ` as elements of the successor cardinal of `θ`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Cardinal
section
variable {N : Type} [SetModel N]

/-- `F` maps the subsets of `b` injectively into `c`, and `b < c`. -/
def Pw (b c : Od N) : Prop := b < c ∧ ∃ F : N, (∀ s : N, (∀ y, y ε s → y ε b.1) → ∃ z, z ε c.1 ∧ pr s z ε F) ∧
  ∀ s s' z : N, pr s z ε F → pr s' z ε F → s = s'

/-- The relation between an ordinal and the bounds of its power set is definable. -/
theorem df_pw : Df N (fun z : Od N × Od N => Pw z.1 z.2) := by unfold Pw; fun_prop

/-- The set of the elements of a subset of `{z < b}`. -/
theorem mem_co {b : Od N} (S : Fn N {z : Od N // z < b} Prop) (x : N) :
    x ε compr S ↔ ∃ z : {z : Od N // z < b}, x = z.1.1 ∧ S z := mem_compr S.df

theorem co_inj {b : Od N} {S S' : Fn N {z : Od N // z < b} Prop} (h : compr (M := N) S = compr S') : S = S' :=
  Fn.ext' fun i => propext (by rw [← cd_mem_compr (M := N) S.df, h, cd_mem_compr S'.df])

theorem df_co {b : Od N} : Df N (fun S : Fn N {z : Od N // z < b} Prop => (compr S : N)) :=
  Df.compr (p := fun (S : Fn N {z : Od N // z < b} Prop) i => S i) (by fun_prop)

/-- Every ordinal has a power. -/
theorem exists_pw (b : Od N) : ∃ c, Pw b c := by
  obtain ⟨lt, hlt⟩ := exists_WO (M := N) (α := Fn N {z : Od N // z < b} Prop)
  let _ : LinearOrder (Fn N {z : Od N // z < b} Prop) := hlt.lin
  have : IWO N (Fn N {z : Od N // z < b} Prop) := hlt.iwo
  obtain ⟨f, hf, hf'⟩ := BajaL.exists_od (N := N) (T := Fn N {z : Od N // z < b} Prop)
  obtain ⟨c, hc⟩ := Od.bdd hf
  obtain ⟨d, h1, h2⟩ := Od.gt2 b c
  have hd := df_co (N := N) (b := b)
  have hp : Df N (fun S : Fn N {z : Od N // z < b} Prop => pr (compr S : N) (f S).1) := by fun_prop
  refine ⟨d, h1, img (fun S : Fn N {z : Od N // z < b} Prop => pr (compr S : N) (f S).1), fun s hs => ?_, fun s s' z h h' => ?_⟩
  · let S : Fn N {z : Od N // z < b} Prop := ⟨fun z => z.1.1 ε s, by fun_prop⟩
    have hS : (compr S : N) = s := set_ext fun x => (mem_co S x).trans
      ⟨fun ⟨z, e, hz⟩ => e ▸ hz, fun hx => ⟨⟨⟨x, b.2.mem (hs x hx)⟩, hs x hx⟩, rfl, hx⟩⟩
    exact ⟨(f S).1, (hc S).trans h2, (mem_img hp).2 ⟨S, by rw [hS]; rfl⟩⟩
  · obtain ⟨S, e⟩ := (mem_img hp).1 h
    obtain ⟨S', e'⟩ := (mem_img hp).1 h'
    obtain ⟨e1, e2⟩ := pr_inj.1 e
    obtain ⟨e3, e4⟩ := pr_inj.1 e'
    have : S = S' := hf'.injective (Subtype.ext (e2.symm.trans e4))
    rw [e1, e3, this]

/-- There are at most `c` subsets of `b`. -/
theorem Pw.emb {b c : Od N} (h : Pw b c) : Emb N (Fn N {z : Od N // z < b} Prop) {z : Od N // z < c} := by
  obtain ⟨_, F, h1, h2⟩ := h
  have hd := df_co (N := N) (b := b)
  obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := Fn N {z : Od N // z < b} Prop) (β := {z : Od N // z < c})
    (R := fun S z => pr (compr S : N) z.1.1 ε F) (by
      have : Df N (fun z : Fn N {z : Od N // z < b} Prop × {z : Od N // z < c} => (compr z.1 : N)) := hd.comp Df.fst'
      fun_prop) fun S => by
      obtain ⟨z, hz, hz'⟩ := h1 (compr S) fun y hy => by
        obtain ⟨u, rfl, _⟩ := (mem_co S y).1 hy; exact u.2
      exact ⟨⟨⟨z, c.2.mem hz⟩, hz⟩, hz'⟩
  exact ⟨f, hf, fun S S' e => co_inj (h2 _ _ _ (hf' S) (e ▸ hf' S'))⟩

/-- A definable power function. -/
theorem exists_pwf (N : Type) [SetModel N] : ∃ p : Od N → Od N, Df N p ∧ ∀ b, Pw b (p b) := by
  have hP := df_pw (N := N)
  have h1 : ∀ b : Od N, ∃ c, Pw b c ∧ ∀ c', c' < c → ¬ Pw b c' := fun b =>
    Od.least (p := fun c => Pw b c) (hP.sec b) (exists_pw b)
  choose p hp1 hp2 using h1
  refine ⟨p, Df.of_unique (p := fun b c => Pw b c ∧ ∀ c', c' < c → ¬ Pw b c') ?_ fun b c =>
    ⟨fun hc => ?_, fun hc => hc ▸ ⟨hp1 b, hp2 b⟩⟩, hp1⟩
  · have : Df N (fun z : (Od N × Od N) × Od N => Pw z.1.1 z.2) :=
      hP.comp (f := fun z : (Od N × Od N) × Od N => (z.1.1, z.2)) (by fun_prop)
    fun_prop
  · rcases lt_trichotomy c (p b) with h | h | h
    · exact (hp2 b c h hc.1).elim
    · exact h
    · exact (hc.2 _ h (hp1 b)).elim

/-- Longer initial segments of the ordinals. -/
theorem emb_lt {a b : Od N} (h : a ≤ b) : Emb N {z : Od N // z < a} {z : Od N // z < b} :=
  ⟨fun z => ⟨z.1, z.2.trans_le h⟩, by fun_prop, fun _ _ e => Subtype.ext (congrArg (fun z : {z : Od N // z < b} => z.1) e)⟩

/-- A power set does not embed in the set. -/
theorem not_pow {α : Type} [Cod N α] [Small N α] : ¬ Emb N (Fn N α Prop) α := fun h => by
  have : Nonempty (Fn N α Prop) := ⟨⟨fun _ => True, by fun_prop⟩⟩
  obtain ⟨g, hg, hg'⟩ := h.surj
  exact cantor hg hg'

/-! ## Codes of constructible sets -/

/-- **Condensation for the ordinals.** If all the members of `w` are less than `θ`, then there are at most as many ordinals below `w` as below `θ`. -/
theorem condense {θ w : Od N} (hinf : Emb N (Om N) {z : Od N // z < θ}) (hw : ∀ z, EE z w → z < θ) :
    Emb N {z : Od N // z < w} {z : Od N // z < θ} := by
  obtain ⟨Ω, h1, h2⟩ := Od.gt2 θ w
  have hE : Df N (fun z : {x : Od N // x < Ω} × {x : Od N // x < Ω} => EE z.1.1 z.2.1) := by fun_prop
  have up : ∀ {a : Od N} (ha : a < Ω), Emb N {z : Od N // z < a} {x : {x : Od N // x < Ω} // x < ⟨a, ha⟩} := fun {a} ha =>
    ⟨fun z => ⟨⟨z.1, z.2.trans ha⟩, z.2⟩, by fun_prop, fun _ _ e =>
      Subtype.ext (congrArg (fun z : {x : {x : Od N // x < Ω} // x < ⟨a, ha⟩} => z.1.1) e)⟩
  have dn : ∀ {a : Od N} (ha : a < Ω), Emb N {x : {x : Od N // x < Ω} // x < ⟨a, ha⟩} {z : Od N // z < a} := fun {a} ha =>
    ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop, fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {z : Od N // z < a} => z.1) e))⟩
  refine ((up h2).trans (condensation (M := N) (T := {x : Od N // x < Ω}) (E := fun x y => EE x.1 y.1) hE (fun x y => ?_) (fun x y h => ?_)
    (m := ⟨θ, h1⟩) (σ := ⟨w, h2⟩) (hinf.trans (up h1)) fun x hx => hw x.1 hx)).trans (dn h1)
  · refine (EE.spec x.1 y.1).trans (and_congr_right fun hxy => Iff.symm ?_)
    exact Phi.map (U := fun z : {x : Od N // x < Ω} => z < y) (lt := fun u v => u < v) (E := fun u v => EE u.1 v.1)
      (U' := fun z => z < y.1) (lt' := fun u v => u < v) (E' := EE) (fun z : {x : Od N // x < Ω} => z.1) (fun z hz => hz)
      (fun z hz => ⟨⟨z, hz.trans y.2⟩, hz, rfl⟩) (fun _ _ _ _ e => Subtype.ext e) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) hxy
  · refine Subtype.ext (EE.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · exact (h ⟨z, hz.lt.trans x.2⟩).1 hz
    · exact (h ⟨z, hz.lt.trans y.2⟩).2 hz

section
variable {T K : Type} [Cod N T] [Small N T] [Cod N K] [Small N K] [LinearOrder K] [IWO N K]

/-- The successor cardinal of `T` has no injection into `T`. -/
theorem reg_not (h : Reg N T K) : ¬ Emb N K T := fun h1 => by
  have := h.ne
  obtain ⟨g, hg, hg'⟩ := h1.surj
  obtain ⟨b, hb⟩ := h.bdd g hg
  obtain ⟨x, rfl⟩ := hg' b
  exact lt_irrefl _ (hb x)

/-- `T` has an injection into its successor cardinal. -/
theorem reg_emb (h : Reg N T K) : Emb N T K := by
  rcases cmp (IWO.wo (M := N) (α := K)) h.sq.ne.some with h1 | ⟨_, g, hg, hg', _⟩
  · exact (reg_not h h1).elim
  · exact ⟨g, hg, hg'⟩

end

instance codFact {θ : Od N} : Fact (Df N (fun w : Od N => ∀ z, EE z w → z < θ)) := ⟨by fun_prop⟩

/-- The constructible subsets of `θ`, given by their codes. -/
abbrev Cods (θ : Od N) : Type := {w : Od N // ∀ z, EE z w → z < θ}

instance codSmall {θ : Od N} : Small N (Cods θ) := by
  obtain ⟨t, ht⟩ := cs_lt θ
  obtain ⟨c, hc⟩ := power_L t
  exact Small.of_mem c.1 fun w => ((hc w.1).2 fun y hy => (ht y).2 (w.2 y hy)).lt

/-- There are at most as many constructible subsets of `θ` as elements of the successor cardinal. -/
theorem cods_emb {θ : Od N} {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K] (hK : Reg N {z : Od N // z < θ} K) :
    Emb N (Cods θ) K := by
  rcases cmp (IWO.wo (M := N) (α := Cods θ)) hK.ne.some with h | ⟨w, g, hg, hg', hw⟩
  · exact h
  · refine (reg_not hK (Emb.trans ⟨fun k => ⟨(g k).1, hw k⟩, by fun_prop, fun k k' e => ?_⟩ (condense hK.inf w.2))).elim
    exact hg' (Subtype.ext (congrArg (fun z : {z : Od N // z < w.1} => z.1) e))

end
end Cardinal
end Interna
