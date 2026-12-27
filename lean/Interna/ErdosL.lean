import Interna.ErdosLAux6
import Puente.EtapaL

/-!
# Free sequences give the partition relation in constructible models

Let `C` be a set of finite subsets of the well-ordered set `T`. In a constructible model there is a transitive set `D` that contains `T`, the set of
the finite subsets of `T` and the set `C`, and that has a well-order from which the membership relation is recovered by the rule `Phi`.
Free sequences for the hulls of the finite subsets of `T` give two hulls `H ⊇ H'` in `D` with the same order types below `D`, `T` and `C`. The
order isomorphism of `H` onto `H'` preserves membership, fixes `T` and `C`, and moves an element of `T`. The images of the least element of `T`
that is moved, under the iterations of the isomorphism, form a homogeneous set.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

namespace ErdosL

/-- The sets `s` of elements of `T` with a definable property, as a set of the model. -/
theorem family_ex {T : Type} [Cod N T] [Small N T] {p : Fn N T Prop → Prop} (hp : Df N p) :
    ∃ F : N, ∀ x, x ε F ↔ ∃ s : Fn N T Prop, p s ∧ x = compr (M := N) s := by
  have h1 : Df N (fun s : Fn N T Prop => (compr (M := N) s : N)) := Df.compr (p := fun (s : Fn N T Prop) t => s t) (by fun_prop)
  obtain ⟨F, hF⟩ := sep' (M := N) (p := fun x => ∃ s : Fn N T Prop, p s ∧ x = compr (M := N) s) (by fun_prop) (pow (all N T))
  refine ⟨F, fun x => (hF x).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨s, _, rfl⟩ := h
  refine mem_pow.2 fun y hy => ?_
  obtain ⟨t, rfl, _⟩ := (mem_compr s.df).1 hy
  exact mem_all t

/-- Membership between elements of a part of a set is definable. -/
theorem df_mem_sub {A : N} {p : El A → Prop} [Fact (Df N p)] :
    Df N (fun z : {x // p x} × {x // p x} => z.1.1.1 ε z.2.1.1) := by fun_prop

/-- The part of a constructible stage up to `a`, as a system. -/
theorem exists_sys {T : Type} [Cod N T] [Small N T] [Nonempty T] (hN : Cst N) (C : Fn N (Fn N T Prop) Prop) :
    ∃ (D : Type) (_ : Cod N D) (_ : Small N D) (_ : LinearOrder D) (_ : IWO N D) (e : Fn N (D × D) Prop) (tp τ f c o : D) (θ : T → D),
      Sys e τ f o ∧ (∀ x, x ≤ tp) ∧ Df N θ ∧ Function.Injective θ ∧ (∀ x, rl e x τ ↔ ∃ t, θ t = x) ∧
      ∀ s : Fn N T Prop, Fnt N s → (C s ↔ ∃ w, rl e w c ∧ ∀ x, rl e x w ↔ ∃ t, s t ∧ x = θ t) := by
  obtain ⟨F, hF⟩ := family_ex (N := N) (T := T) (p := fun s => Fnt N s) (by fun_prop)
  obtain ⟨G, hG⟩ := family_ex (N := N) (T := T) (p := fun s => Fnt N s ∧ C s) (by fun_prop)
  obtain ⟨D₀, r, hS⟩ := hN (upair (all N T) (upair F G))
  let _ : LinearOrder (El D₀) := hS.wo.lin
  have : IWO N (El D₀) := hS.wo.iwo
  let a : El D₀ := ⟨_, hS.mem⟩
  have dn : ∀ {x y : N} (hy : y ε D₀) (_ : (⟨y, hy⟩ : El D₀) ≤ a) (hx : x ε y), ∃ h : x ε D₀, (⟨x, h⟩ : El D₀) ≤ a :=
    fun {x y} hy hya hx => ⟨hS.tr y hy x hx, (show (⟨x, hS.tr y hy x hx⟩ : El D₀) < ⟨y, hy⟩ from
      ((hS.spec ⟨x, hS.tr y hy x hx⟩ ⟨y, hy⟩).1 hx).1).le.trans hya⟩
  let D : Type := {x : El D₀ // x ≤ a}
  let e : Fn N (D × D) Prop := ⟨fun z => z.1.1.1 ε z.2.1.1, df_mem_sub⟩
  have mk : ∀ {x : N} (y : D), x ε y.1.1 → ∃ z : D, z.1.1 = x := fun {x} y hx => by
    obtain ⟨h1, h2⟩ := dn y.1.2 y.2 hx
    exact ⟨⟨⟨x, h1⟩, h2⟩, rfl⟩
  let tp : D := ⟨a, le_rfl⟩
  obtain ⟨τ, eτ⟩ := mk tp (mem_upair.2 (Or.inl rfl))
  obtain ⟨q, eq⟩ := mk (x := upair F G) tp (mem_upair.2 (Or.inr rfl))
  obtain ⟨f, ef⟩ := mk (x := F) q (by rw [eq]; exact mem_upair.2 (Or.inl rfl))
  obtain ⟨c, ec⟩ := mk (x := G) q (by rw [eq]; exact mem_upair.2 (Or.inr rfl))
  have hθ' : ∀ t : T, ∃ h : (cd t : N) ε D₀, (⟨cd t, h⟩ : El D₀) ≤ a := fun t => dn τ.1.2 τ.2 (by rw [eτ]; exact mem_all t)
  let θ : T → D := fun t => ⟨⟨cd t, (hθ' t).1⟩, (hθ' t).2⟩
  have hθ : Df N θ := by simp only [θ]; fun_prop
  have hi : Function.Injective θ := fun t t' h => cd_inj.1 (congrArg (fun x : D => x.1.1) h)
  have hτ : ∀ x, rl e x τ ↔ ∃ t, θ t = x := fun x => by
    change x.1.1 ε τ.1.1 ↔ _
    rw [eτ]
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := of_mem_all hx
      exact ⟨t, Subtype.ext (Subtype.ext ht.symm)⟩
    · rintro ⟨t, rfl⟩; exact mem_all t
  -- the codes of the subsets
  have hcs : ∀ (s : Fn N T Prop) (w : D), w.1.1 = compr (M := N) s ↔ ∀ x, rl e x w ↔ ∃ t, s t ∧ x = θ t := by
    intro s w
    constructor
    · intro h x
      change x.1.1 ε w.1.1 ↔ _
      rw [h, mem_compr s.df]
      exact exists_congr fun t => ⟨fun h => ⟨h.2, Subtype.ext (Subtype.ext h.1)⟩, fun h => ⟨by rw [h.2], h.1⟩⟩
    · intro h
      refine set_ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨z, rfl⟩ := mk w hx
        obtain ⟨t, ht, rfl⟩ := (h z).1 hx
        exact (cd_mem_compr s.df).2 ht
      · obtain ⟨t, rfl, ht⟩ := (mem_compr s.df).1 hx
        exact (h (θ t)).2 ⟨t, ht, rfl⟩
  have hf : ∀ s : Fn N T Prop, Fnt N s → ∃ u, rl e u f ∧ ∀ x, rl e x u ↔ ∃ t, s t ∧ x = θ t := fun s hs => by
    have h1 : compr (M := N) s ε f.1.1 := by rw [ef]; exact (hF _).2 ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := mk f h1
    exact ⟨u, by change u.1.1 ε f.1.1; rw [hu]; exact h1, (hcs s u).1 hu⟩
  obtain ⟨o, ho, ho'⟩ := hf ⟨fun _ => False, by fun_prop⟩ Fnt.empty
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, e, tp, τ, f, c, o, θ, ⟨?_, ?_, ?_, ?_, ho, ?_⟩, fun x => x.2, hθ, hi, hτ, ?_⟩
  · intro x y
    refine (hS.spec x.1 y.1).trans (and_congr_right fun hxy => Iff.symm ?_)
    refine Phi.map (U := fun z : D => z < y) (lt := fun a b => a < b) (E := rl e) (U' := fun z : El D₀ => pr z.1 y.1.1 ε r)
      (lt' := fun u w => pr u.1 w.1 ε r) (E' := fun u w => u.1 ε w.1) (fun z : D => z.1) (fun z hz => hz) (fun z hz => ?_)
      (fun u w _ _ h => Subtype.ext h) (fun u w _ _ => Iff.rfl) (fun u w _ _ => Iff.rfl) hxy
    have hz : z < y.1 := hz
    exact ⟨⟨z, hz.le.trans y.2⟩, hz, rfl⟩
  · intro x y h
    refine Subtype.ext (Subtype.ext (set_ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩))
    · obtain ⟨z, rfl⟩ := mk x hz; exact (h z).1 hz
    · obtain ⟨z, rfl⟩ := mk y hz; exact (h z).2 hz
  · intro s hs hsτ
    obtain ⟨u, h1, h2⟩ := hf ⟨fun t => s (θ t), by fun_prop⟩ (fnt_pre hθ hi hs fun _ h => h)
    refine ⟨u, h1, fun x => (h2 x).trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
    · obtain ⟨t, rfl⟩ := (hτ x).1 (hsτ x hx); exact ⟨t, hx, rfl⟩
  · intro u hu
    have hu : u.1.1 ε f.1.1 := hu
    rw [ef] at hu
    obtain ⟨s, hs, h1⟩ := (hF _).1 hu
    have h2 := (hcs s u).1 h1
    exact ⟨(hs.image hθ).mono fun x hx => (h2 x).1 hx, fun x hx => by
      obtain ⟨t, _, rfl⟩ := (h2 x).1 hx; exact (hτ _).2 ⟨t, rfl⟩⟩
  · intro x hx
    obtain ⟨_, h, _⟩ := (ho' x).1 hx
    exact h
  · intro s hs
    constructor
    · intro hC
      have h1 : compr (M := N) s ε c.1.1 := by rw [ec]; exact (hG _).2 ⟨s, ⟨hs, hC⟩, rfl⟩
      obtain ⟨u, hu⟩ := mk c h1
      exact ⟨u, by change u.1.1 ε c.1.1; rw [hu]; exact h1, (hcs s u).1 hu⟩
    · rintro ⟨w, hw, h⟩
      have hw : w.1.1 ε c.1.1 := hw
      rw [ec] at hw
      obtain ⟨s', ⟨_, hC⟩, h1⟩ := (hG _).1 hw
      have h2 : s = s' := Fn.ext' fun t => propext (by
        rw [← cd_mem_compr (M := N) s.df, ← cd_mem_compr (M := N) s'.df, ← (hcs s w).2 h, h1])
      rwa [h2]

end ErdosL

open ErdosL

/-- In a constructible model, a nonempty well-ordered set with free sequences satisfies the partition relation. -/
theorem erd_of_free_cst (hN : Cst N) {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] (hne : Nonempty T) (h : Free N T) :
    Erd N T := by
  intro C
  obtain ⟨D, _, _, _, _, e, tp, τ, f, c, o, θ, S, htp, hθ, hi, hτ, hC⟩ := exists_sys hN C
  obtain ⟨H, H', π, m⟩ := exists_mv S htp c h hne hθ hi hτ
  obtain ⟨a, ha, hai, haτ, hom⟩ := m.homog S
  obtain ⟨z, hz, hz'⟩ := choice (M := N) (α := Om N) (β := T) (R := fun k t => θ t = a k) (by fun_prop) fun k => (hτ _).1 (haτ k)
  have hzi : Function.Injective z := fun k l h => hai (by rw [← hz' k, ← hz' l, h])
  have hO : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := T) (β := Om N) (R := fun t k => (∃ k', z k' = t) → z k = t) (by fun_prop) fun t => by
    by_cases h : ∃ k', z k' = t
    · exact h.imp fun k hk _ => hk
    · exact ⟨Om.zero, fun h' => (h h').elim⟩
  have gz : ∀ k, g (z k) = k := fun k => hzi (hg' (z k) ⟨k, rfl⟩)
  -- the colour of a finite subset in terms of the numbers of its elements
  let I : Fn N T Prop → Fn N (Om N) Prop := fun s => ⟨fun k => s (z k), by fun_prop⟩
  have hI : ∀ s : Fn N T Prop, (∀ x, s x → ∃ k, z k = x) → Fnt N s → (C s ↔ InC e c a (I s)) := by
    intro s hs hsf
    refine (hC s hsf).trans (exists_congr fun w => and_congr_right fun _ => forall_congr' fun x => iff_congr Iff.rfl ?_)
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨k, rfl⟩ := hs t ht
      exact ⟨k, ht, hz' k⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨z k, hk, (hz' k).symm⟩
  have hIf : ∀ s : Fn N T Prop, Fnt N s → Fnt N (I s) := fun s hs => fnt_pre hz hzi hs fun _ h => h
  refine ⟨⟨fun t => ∃ k, z k = t, by fun_prop⟩, fun hf => ?_, fun s t hs ht hsf htf hst => ?_⟩
  · obtain ⟨n, hn⟩ := (fnt_pre hz hzi (s := fun _ => True) hf fun k _ => ⟨k, rfl⟩).exists_not (by fun_prop)
    exact hn trivial
  · rw [hI s hs hsf, hI t ht htf]
    refine hom _ _ (hIf s hsf) (hIf t htf) ?_
    obtain ⟨j, j1, j2, j3⟩ := hst
    refine ⟨⟨fun k => g (j (z k)), by fun_prop⟩, fun k hk => ?_, fun k l hk hl h => ?_, fun l hl => ?_⟩
    · change t (z (g (j (z k))))
      rw [hg' _ (ht _ (j1 _ hk))]; exact j1 _ hk
    · have h : g (j (z k)) = g (j (z l)) := h
      have h1 := hg' _ (ht _ (j1 _ hk))
      rw [h, hg' _ (ht _ (j1 _ hl))] at h1
      exact hzi (j2 _ _ hk hl h1.symm)
    · obtain ⟨x, hx, h⟩ := j3 _ hl
      obtain ⟨k, rfl⟩ := hs x hx
      exact ⟨k, hx, by change g (j (z k)) = l; rw [h, gz]⟩

/-- The same statement without the hypothesis on `T`: for the empty set both properties hold trivially. -/
theorem ErdosL.erd_of_free_cst' (hN : Cst N) {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] (h : Free N T) : Erd N T := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact fun _ => ⟨⟨fun _ => False, by fun_prop⟩, fun ⟨_, e, _⟩ => hT.elim (e Om.zero), fun _ _ _ _ ⟨_, e, _⟩ => hT.elim (e Om.zero)⟩
  · exact erd_of_free_cst hN hT h

end

end Interna
