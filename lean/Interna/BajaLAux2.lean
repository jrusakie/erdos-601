import Interna.BajaLAux

/-!
# From the constructible structure to the model

`Od M` with the relation `EE` is a model of ZFC. A type that is coded in this model is also coded in `M`, and what is
definable over the constructible structure is definable over `M`. A well-ordered set of the constructible structure is
well-ordered in `M`. As a consequence a relation of the constructible structure that has an infinite branch in `M` has
an infinite branch in the constructible structure.
-/

namespace Interna.BajaL
open Puente OAI.PartitionConsistency

section
variable {M : Type} [SetModel M]
attribute [local instance] modelL

/-- The codes of `α` in the constructible structure depend definably on the elements of `α`, over the model `M`. -/
class Lift (M : Type) [SetModel M] (α : Type) [Cod (Od M) α] [Cod M α] : Prop where
  df : Df M (fun a : α => (cd a : Od M))

/-- A type coded in the constructible structure is coded in the model. -/
@[reducible] noncomputable def up (α : Type) [Cod (Od M) α] : Cod M α where
  code a := (Cod.code (M := Od M) a).1
  inj _ _ h := Cod.inj (M := Od M) (Subtype.ext h)
  dom' := by
    have h : Df (Od M) (fun x : Od M => ∃ a : α, x = cd a) := by fun_prop
    refine (df_of_dfL h).tr.congr fun v => ⟨?_, ?_⟩
    · rintro ⟨a, h⟩; exact ⟨_, h, a, rfl⟩
    · rintro ⟨_, h, a, rfl⟩; exact ⟨a, h⟩

theorem up_lift (α : Type) [Cod (Od M) α] : @Lift M _ α _ (up α) :=
  letI : Cod M α := up α
  ⟨Df.id (M := M) (α := α)⟩

instance : Lift M (Od M) := ⟨Df.id (M := M) (α := Od M)⟩

section
variable {α β : Type} [Cod (Od M) α] [Cod M α] [hα : Lift M α] [Cod (Od M) β] [Cod M β] [hβ : Lift M β]

instance : Lift M (α × β) where
  df := by
    have h1 := hα.df
    have h2 := hβ.df
    have h : Df M (fun z : α × β => pA (cd z.1 : Od M) (cd z.2)) := by fun_prop
    exact h.congr fun z => prL

/-- Definable predicates. -/
theorem lift_pred {p : α → Prop} (hp : Df (Od M) p) : Df M p := by
  have h1 := hα.df
  have h : Df (Od M) (fun x : Od M => ∃ a : α, x = cd a ∧ p a) := by fun_prop
  refine ((df_of_dfL h).comp h1).congrP fun a => ⟨fun ha => ⟨a, rfl, ha⟩, ?_⟩
  rintro ⟨b, e, hb⟩
  rwa [cd_inj.1 e]

/-- Definable maps. -/
theorem lift_fun {f : α → β} (hf : Df (Od M) f) : Df M f :=
  Df.of_graph (lift_pred (p := fun z : α × β => z.2 = f z.1) (by fun_prop))

/-- A map into a type of the constructible structure is definable over `M` if the codes of its values are. -/
theorem df_to {γ : Type} [Cod M γ] {f : γ → β} (hf : Df M (fun c => (cd (f c) : Od M))) : Df M f := by
  have h2 := hβ.df
  obtain ⟨g, hg⟩ : ∃ g : γ → Od M, g = fun c => cd (f c) := ⟨_, rfl⟩
  rw [← hg] at hf
  exact Df.of_unique (p := fun c b => (cd b : Od M) = g c) (by fun_prop) fun c b => by rw [hg]; exact cd_inj

/-- **A well-ordered set of the constructible structure is well-ordered in the model.** -/
theorem iwo_lift [Small (Od M) α] [LinearOrder α] [hw : IWO (Od M) α] : IWO M α where
  le' := lift_pred hw.le'
  min := by
    intro p hp hne
    obtain ⟨f, hf, hf'⟩ := exists_od (N := Od M) (T := α)
    have hd : Df (Od M) (fun a => (f a).1) := by fun_prop
    obtain ⟨g, hg, hg'⟩ : ∃ g : α → Od M, Df M g ∧ ∀ a b, a < b → EE (g a) (g b) :=
      ⟨fun a => (f a).1, lift_fun hd, fun _ _ h => hf' h⟩
    obtain ⟨a, ha⟩ := hne
    obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := Od.least (M := M) (p := fun x => ∃ k, p k ∧ g k = x) (by fun_prop) ⟨_, a, ha, rfl⟩
    exact ⟨k, hk, fun b hb => not_lt.1 fun hbk => h _ (hg' _ _ hbk).lt ⟨b, hb, rfl⟩⟩

/-- **Infinite branches.** If a relation of the constructible structure has an infinite branch in the model, then it has an
infinite branch in the constructible structure, with the same first element. -/
theorem exists_branch [Small (Od M) α] {R : α → α → Prop} (hR : Df (Od M) (fun z : α × α => R z.1 z.2)) {S : Om M → α}
    (hS : Df M S) (h : ∀ n, R (S n) (S (Om.succ n))) :
    ∃ s : Om (Od M) → α, Df (Od M) s ∧ s Om.zero = S Om.zero ∧ ∀ n, R (s n) (s (Om.succ n)) := by
  have : Nonempty α := ⟨S Om.zero⟩
  obtain ⟨K, _, _, _, _, P, hP, hP', γ, hγ⟩ := exists_tower (N := Od M) hR
  let _ : Cod M K := up K
  have : Lift M K := up_lift K
  have hw : IWO M K := iwo_lift
  have hPM : Df M (fun z : K × α => P z.1 z.2) := lift_pred hP
  have key : ∀ k n, P k (S n) := by
    refine IWO.ind (M := M) (p := fun k => ∀ n, P k (S n)) ?_ fun k ih n => ?_
    · have : Df M (fun z : K × Om M => P z.1 (S z.2)) := hPM.comp (f := fun z : K × Om M => (z.1, S z.2)) (by fun_prop)
      fun_prop
    · exact (hP' k _).2 fun β hβ => ⟨S (Om.succ n), h n, ih β hβ _⟩
  obtain ⟨s, hs, h0, h1⟩ := dc (M := Od M) (I := fun _ x => P γ x) (R := fun _ x y => R x y) (x₀ := S Om.zero)
    (hP.comp (f := fun z : Om (Od M) × α => (γ, z.2)) (by fun_prop))
    (hR.comp (f := fun z : Om (Od M) × α × α => z.2) (by fun_prop)) (key γ _)
    fun n x hx => (hγ x hx).imp fun y hy => ⟨hy.2, hy.1⟩
  exact ⟨s, hs, h0, fun n => (h1 n).2⟩

end

/-- Every well-ordered set of the model has a strictly increasing map into some well-ordered set of the constructible
structure. -/
theorem exists_target {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T] :
    ∃ (W : Type) (_ : Cod (Od M) W) (_ : Small (Od M) W) (_ : LinearOrder W) (_ : IWO (Od M) W) (j : T → W),
      Df M (fun t => (cd (j t) : Od M)) ∧ StrictMono j := by
  obtain ⟨f, hf, hf'⟩ := exists_od (N := M) (T := T)
  obtain ⟨m, hm⟩ := Od.bdd hf
  obtain ⟨D, hD⟩ := cs_lt m
  obtain ⟨r, hr⟩ := ((cs_lt m).prod (cs_lt m)).ord
  have hD : ∀ x : Od M, x ε D ↔ x < m := hD
  have hr : ∀ x y : Od M, pr x y ε r ↔ x < m ∧ y < m ∧ x < y := fun x y => by
    rw [prL]
    refine (hr _).trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, w, hu, hw, h⟩, u', w', h', h1⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h; obtain ⟨rfl, rfl⟩ := pA_inj.1 h'
      exact ⟨hu, hw, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨x, y, h1, h2, rfl⟩, x, y, rfl, h3⟩
  have hr' : ∀ x y : El D, pr x.1 y.1 ε r ↔ x.1 < y.1 := fun x y =>
    (hr _ _).trans ⟨fun h => h.2.2, fun h => ⟨(hD _).1 x.2, (hD _).1 y.2, h⟩⟩
  have hwo : WO (Od M) (fun x y : El D => pr x.1 y.1 ε r) := by
    refine ⟨by fun_prop, fun x h => lt_irrefl _ ((hr' _ _).1 h), fun h h' => (hr' _ _).2 (((hr' _ _).1 h).trans ((hr' _ _).1 h')),
      fun x y => ?_, fun {p} hp hne => ?_⟩
    · rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact Or.inl ((hr' _ _).2 h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr ((hr' _ _).2 h))
    · obtain ⟨x, hx⟩ := hne
      have hq : Df (Od M) (fun z : Od M => ∃ x : El D, x.1 = z ∧ p x) := by fun_prop
      obtain ⟨_, ⟨z, rfl, hz⟩, h⟩ := Od.least (df_of_dfL hq) ⟨x.1, x, rfl, hx⟩
      exact ⟨z, hz, fun b hb h' => h b.1 ((hr' _ _).1 h') ⟨b, rfl, hb⟩⟩
  let _ : LinearOrder (El D) := hwo.lin
  have : IWO (Od M) (El D) := hwo.iwo
  exact ⟨El D, inferInstance, inferInstance, inferInstance, inferInstance, fun t => ⟨f t, (hD _).2 (hm t)⟩, hf,
    fun t t' h => (hr' _ _).2 (hf' h)⟩

end

end Interna.BajaL
