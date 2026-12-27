import Interna.Conserva
import Interna.MartinAux

/-!
# Martin's axiom for finite partial functions after adding Cohen reals
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Martin
section
variable {M : Type} [SetModel M] {P T : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P]
  {G : ForcingQuotient.GenericFilter P} [hG : Fact (Gen M G)] [Cod M T] [Small M T]

/-- The initial segments of the natural numbers of the model are finite in the extension. -/
theorem fnt_seg (m : Ck M G (Om M)) : Fnt (Ext M G) (fun k : Ck M G (Om M) => dn k < dn m) := by
  have hw := (IWO.wo (M := M) (α := Om M)).lift (G := G)
  have h1 : Df (Ext M G) (fun z : Ck M G (Om M) × Ck M G (Om M) => dn z.2 < dn z.1) :=
    hw.df.comp (f := fun z : Ck M G (Om M) × Ck M G (Om M) => (z.2, z.1)) (by fun_prop)
  refine hw.ind (p := fun m => Fnt (Ext M G) (fun k : Ck M G (Om M) => dn k < dn m)) (by fun_prop) (fun m ih => ?_) m
  have : Nonempty (Ck M G (Om M)) := ⟨m⟩
  rcases Om.cases (dn m) with h | ⟨k, h⟩
  · refine Fnt.empty.mono fun a ha => ?_
    rw [h] at ha; exact Om.not_lt_zero _ ha
  · refine (fnt_insert (ih (up k) (by rw [h]; exact Om.lt_succ_self k)) (up k)).mono fun a ha => ?_
    rw [h] at ha
    exact (le_iff_lt_or_eq.1 (Om.lt_succ.1 ha)).imp_right fun h => Ck.ext h

/-- A finite set of the model is finite in the extension. -/
theorem fnt_lift {s : T → Prop} (h : Fnt M s) : Fnt (Ext M G) (fun a : Ck M G T => s (dn a)) := by
  obtain ⟨n, e, he⟩ := h
  refine ((fnt_seg (G := G) (up n)).image (Df.lift e.df)).mono fun a ha => ?_
  obtain ⟨k, hk, h⟩ := he _ ha
  exact ⟨up k, hk, Ck.ext h.symm⟩

/-- A finite partial function of the model, in the extension. -/
def cu (u : Coh M T) : Coh (Ext M G) (Ck M G T) :=
  ⟨(⟨fun x => u.1.1 (dn x), Df.pred u.1.1.df⟩, ⟨fun x => u.1.2 (dn x), Df.pred u.1.2.df⟩),
    ⟨fnt_lift u.2.1.1, fnt_lift u.2.1.2⟩, fun x => u.2.2 (dn x)⟩

end
end Martin

section
variable {M : Type} [SetModel M] {K T : Type} [Cod M K] [Small M K] [LinearOrder K] [IWO M K] [Cod M T] [Small M T]
  {G : ForcingQuotient.GenericFilter (Coh M K)} [hG : Fact (Gen M G)]

/-- Every finite partial function of the extension on a set of the model belongs to the model. -/
theorem Martin.cu_surj (q : Coh (Ext M G) (Ck M G T)) : ∃ u : Coh M T, Martin.cu u = q := by
  obtain ⟨a, ha, ha'⟩ := fin_ground q.2.1.1
  obtain ⟨b, hb, hb'⟩ := fin_ground q.2.1.2
  exact ⟨⟨(a, b), ⟨ha, hb⟩, fun x h => q.2.2 (up x) ⟨(ha' _).2 h.1, (hb' _).2 h.2⟩⟩,
    Subtype.ext (Prod.ext (Fn.ext' fun x => propext (ha' x).symm) (Fn.ext' fun x => propext (hb' x).symm))⟩

/-- After adding `K` Cohen reals, `K` the successor of `T`, every family of dense sets of finite partial functions on `T` that is indexed
by `T` is met by a total function. -/
theorem mac_ext (h : Reg M T K) : MAC (Ext M G) (Ck M G T) := by
  intro D hD
  have hne := h.sq.ne
  -- the dense sets as a relation on a set of the model, and its name
  let X : Ck M G (T × Coh M T) → Prop := fun z => ∃ q : Coh (Ext M G) (Ck M G T), D (up (dn z).1, q) ∧
    (∀ x, q.1.1 x ↔ (dn z).2.1.1 (dn x)) ∧ ∀ x, q.1.2 x ↔ (dn z).2.1.2 (dn x)
  have hX : Df (Ext M G) X := by
    have h1 : Df (Ext M G) (fun z : Ck M G (T × Coh M T) => (up (dn z).1 : Ck M G T)) :=
      Df.lift (f := fun z : T × Coh M T => z.1) (by fun_prop)
    have h2 : Df (Ext M G) (fun z : Ck M G (T × Coh M T) × Ck M G T => (dn z.1).2.1.1 (dn z.2)) :=
      Df.rel₂ (S := fun (z : T × Coh M T) x => z.2.1.1 x) (by fun_prop)
    have h3 : Df (Ext M G) (fun z : Ck M G (T × Coh M T) × Ck M G T => (dn z.1).2.1.2 (dn z.2)) :=
      Df.rel₂ (S := fun (z : T × Coh M T) x => z.2.1.2 x) (by fun_prop)
    have h2' : Df (Ext M G) (fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T =>
        (dn z.1.1).2.1.1 (dn z.2)) :=
      h2.comp (f := fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T => (z.1.1, z.2)) (by fun_prop)
    have h3' : Df (Ext M G) (fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T =>
        (dn z.1.1).2.1.2 (dn z.2)) :=
      h3.comp (f := fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T => (z.1.1, z.2)) (by fun_prop)
    have h1' : Df (Ext M G) (fun z : Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T) => (up (dn z.1).1 : Ck M G T)) :=
      h1.comp (f := fun z : Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T) => z.1) (by fun_prop)
    have h4 : Df (Ext M G) (fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T => z.1.2.1.1 z.2) := by fun_prop
    have h5 : Df (Ext M G) (fun z : (Ck M G (T × Coh M T) × Coh (Ext M G) (Ck M G T)) × Ck M G T => z.1.2.1.2 z.2) := by fun_prop
    exact Df.ex ((D.df.comp (h1'.pair (by fun_prop))).and ((Df.all (h4.iff h2')).and (Df.all (h5.iff h3'))))
  have hXu : ∀ t u, X (up (t, u)) ↔ D (up t, Martin.cu u) := fun t u => by
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      have : q = Martin.cu u := Subtype.ext (Prod.ext (Fn.ext' fun x => propext (h1 x)) (Fn.ext' fun x => propext (h2 x)))
      exact this ▸ hq
    · exact fun hq => ⟨_, hq, fun x => Iff.rfl, fun x => Iff.rfl⟩
  obtain ⟨S, hm, hS⟩ := exists_name hX
  -- a condition of the filter that forces density
  obtain ⟨p₀, hp₀, h0⟩ := hG.out.meet (fun p => (∃ t u, ∀ v, v ≤ u → ∀ r, r ≤ p → ¬ S ((t, v), r)) ∨
      ∀ q, q ≤ p → ∀ t u, ∃ v, v ≤ u ∧ ∃ r, r ≤ q ∧ S ((t, v), r)) (by fun_prop) fun p => by
    by_cases hc : ∀ q, q ≤ p → ∀ t u, ∃ v, v ≤ u ∧ ∃ r, r ≤ q ∧ S ((t, v), r)
    · exact ⟨p, le_rfl, Or.inr hc⟩
    · push Not at hc
      obtain ⟨q, hq, t, u, hc⟩ := hc
      exact ⟨q, hq, Or.inl ⟨t, u, hc⟩⟩
  have h0 := h0.resolve_left (by
    rintro ⟨t, u, h1⟩
    obtain ⟨q, hq, hq'⟩ := hD (up t) (Martin.cu u)
    obtain ⟨v, rfl⟩ := Martin.cu_surj q
    obtain ⟨p, hp, h2⟩ := (hS (t, v)).1 ((hXu t v).2 hq')
    obtain ⟨r, _, h3, h4⟩ := hp₀.dir hp
    exact h1 v ⟨fun x hx => hq.1 (up x) hx, fun x hx => hq.2 (up x) hx⟩ r h3 (hm h4 h2))
  -- countable predense families of conditions that decide membership, and a bound of their domains
  obtain ⟨e, he, he'⟩ := predense_fam (A := T × Coh M T) ⟨fun z => S z ∨ ∀ r, ¬ S (z.1, r), by fun_prop⟩ fun a => by
    by_cases hc : ∃ r, S (a, r)
    · exact hc.imp fun r hr => Or.inl hr
    · push Not at hc
      exact ⟨p₀, Or.inr hc⟩
  have : Nonempty (T × Coh M T) := by
    obtain ⟨j, hj, hi, _⟩ := Martin.shift h h.ne.some
    exact ⟨(hne.some, Martin.pull hj hi p₀)⟩
  obtain ⟨b, hb⟩ := Martin.coh_bdd h (h.sq.le_prod (Emb.refl T) (Martin.coh_emb h.sq h.inf)) e
  obtain ⟨j, hj, hi, hjb⟩ := Martin.shift h b
  -- the total function read off the filter on the image of `T`
  have hφ : Df (Ext M G) (fun x : Ck M G T => ∃ p, Gm G p ∧ p.1.1 (j (dn x))) :=
    Df.gen (S := fun (x : T) (p : Coh M K) => p.1.1 (j x)) (by fun_prop)
  refine ⟨⟨_, hφ⟩, fun t => ?_⟩
  obtain ⟨r, hr, _, u, h1, h2, h3⟩ := hG.out.below hp₀ (D := fun r => ∃ u, S ((dn t, u), r) ∧ (∀ x, u.1.1 x → r.1.1 (j x)) ∧
      ∀ x, u.1.2 x → r.1.2 (j x)) (by fun_prop) fun p hp => by
    obtain ⟨u, hu, p', hp', h1⟩ := h0 p hp (dn t) (Martin.pull hj hi p)
    obtain ⟨n, r, hrp, hre⟩ := he' (dn t, u) p' (Or.inl h1)
    have h2 : S ((dn t, u), e ((dn t, u), n)) := (he (dn t, u) n).resolve_right fun h => h _ h1
    obtain ⟨q, hqe, hqp, h3, h4⟩ := Martin.glue hj hi hjb (hb (dn t, u) n) hre (hrp.trans hp') hu
    exact ⟨q, hqp, u, hm hqe h2, h3, h4⟩
  refine ⟨Martin.cu u, (hXu (dn t) u).1 ((hS _).2 ⟨r, hr, h1⟩), fun x hx => ⟨r, hr, h2 _ hx⟩, ?_⟩
  rintro x hx ⟨p, hp, h4⟩
  obtain ⟨s, _, h5, h6⟩ := hr.dir hp
  exact s.2.2 _ ⟨h6.1 _ h4, h5.2 _ (h3 _ hx)⟩

end

end Interna
