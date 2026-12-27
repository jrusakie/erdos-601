import Interna.Sistema
import Interna.Directo
import Interna.GchCohen

/-!
# Lifting a captured embedding: the indices and the hulls

The number of the indices of the hulls at a level, and elementary properties of the hulls and of their order types.
-/

namespace Interna.Levanta
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

/-- If `T` is the successor cardinal of `B`, then there are at most `B` indices: an index is an element less than `τ` and a finite set of elements
less than `ξ`, and `B` enumerates its own finite subsets. -/
theorem ix_emb {B : Type} [Cod N B] [Small N B] (hT : Reg N B T) (τ ξ : T) : Emb N (Ix N τ ξ) B := by
  obtain ⟨c, hc⟩ := hT.cov (max τ ξ)
  obtain ⟨g, hg, hg'⟩ := GchCohen.fnt_enum (M := N) hT.sq
  have hBne := hT.sq.ne
  obtain ⟨d, hd, hd'⟩ := choice (M := N) (α := T) (β := B) (R := fun x b => x ≤ max τ ξ → c b = x) (by fun_prop) fun x => by
    by_cases hx : x ≤ max τ ξ
    · exact (hc x hx).imp fun b hb _ => hb
    · exact ⟨hBne.some, fun h => (hx h).elim⟩
  let I : Fn N B Prop → Fn N T Prop := fun s => ⟨fun x => ∃ b, s b ∧ c b = x, by fun_prop⟩
  have hI : Df N I := Df.lam (by fun_prop) _
  obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := Ix N τ ξ) (β := B × (Om N × B)) (R := fun i z => c z.1 = i.1.1 ∧ I (g z.2) = i.1.2)
    (by fun_prop) fun i => by
      obtain ⟨b, hb⟩ := hc i.1.1 (i.2.1.le.trans (le_max_left _ _))
      obtain ⟨z, hz⟩ := hg' ⟨fun b => ∃ x, i.1.2 x ∧ b = d x, by fun_prop⟩ (i.2.2.1.image hd)
      refine ⟨(b, z), hb, ?_⟩
      have h1 : ∀ x, i.1.2 x → c (d x) = x := fun x hx => hd' x ((i.2.2.2 x hx).le.trans (le_max_right _ _))
      change I (g z) = i.1.2
      rw [hz]
      refine Fn.ext' fun x => propext ⟨?_, fun hx => ⟨d x, ⟨x, hx, rfl⟩, h1 x hx⟩⟩
      rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      rwa [h1 x' hx']
  refine Emb.trans ⟨f, hf, fun i i' e => ?_⟩ (hT.sq.le_prod (Emb.refl B) (hT.sq.le_prod hT.inf (Emb.refl B)))
  have h1 := hf' i
  have h2 := hf' i'
  rw [e] at h1
  exact Subtype.ext (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

variable {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {τ ξ : T}

/-- Tuples are mapped in the same way by maps that agree on their members. -/
theorem map_congr {A : Type} {U : A → Prop} {f g : A → A} (e : ∀ x, U x → f x = g x) : ∀ {n : ℕ} (v : Tp A n), v.In U → v.map f = v.map g
  | 0, _, _ => rfl
  | _ + 1, v, hv => Prod.ext (map_congr e v.1 hv.1) (e _ hv.2)

/-- Two successive maps of a tuple. -/
theorem map_map {A : Type} (f g : A → A) : ∀ {n : ℕ} (v : Tp A n), (v.map f).map g = v.map (fun x => g (f x))
  | 0, _ => rfl
  | _ + 1, v => Prod.ext (map_map f g v.1) rfl

/-- The members of the image of a tuple. -/
theorem map_in {A : Type} {U U' : A → Prop} {f : A → A} (e : ∀ x, U x → U' (f x)) : ∀ {n : ℕ} {v : Tp A n}, v.In U → (v.map f).In U'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨map_in e hv.1, e _ hv.2⟩

/-- The members of a tuple have two properties at the same time. -/
theorem in_and {A : Type} {U U' : A → Prop} : ∀ {n : ℕ} {v : Tp A n}, v.In U → v.In U' → v.In (fun x => U x ∧ U' x)
  | 0, _, _, _ => trivial
  | _ + 1, _, hv, hv' => ⟨in_and hv.1 hv'.1, hv.2, hv'.2⟩

/-- The hull is definable in the index. -/
theorem df_hi (k : ℕ) (τ ξ : T) : Df N (fun i : Ix N τ ξ => h.hi k i) := by
  refine Df.lam (h := fun (i : Ix N τ ξ) x => Hl N E Λ m k ξ i.1.1 i.1.2 x) ?_ _
  exact (df_hl h.jer.df Λ m k).comp (f := fun z : Ix N τ ξ × T => (((ξ, z.1.1.1), z.1.1.2), z.2)) (by fun_prop)

/-- The hulls at `ξ` consist of elements less than `ξ`. -/
theorem hi_lt (i : Ix N τ ξ) {x : T} (hx : h.hi k i x) : x < ξ := Hl.lt (k := k) hx

/-- The hulls are closed. -/
theorem hi_cer (i : Ix N τ ξ) : Cer E Λ m k ξ (h.hi k i) := Hl.cer h.jer.df

/-- The hulls are monotone in the index. -/
theorem hi_mono {i i' : Ix N τ ξ} (hi : Ix.le i i') {x : T} (hx : h.hi k i x) : h.hi k i' x := Hl.mono h.jer.df hi.1 hi.2 hx

/-- Every element less than `ξ` belongs to a hull. -/
theorem hi_ex (hne : ∃ x, x < τ) {x : T} (hx : x < ξ) : ∃ i : Ix N τ ξ, h.hi k i x := by
  obtain ⟨x₀, h0⟩ := hne
  refine ⟨⟨(x₀, ⟨fun z => z = x, by fun_prop⟩), h0, ?_, fun z hz => ?_⟩, Hl.gen hx (Or.inr rfl)⟩
  · exact ⟨Om.succ Om.zero, ⟨fun _ => x, by fun_prop⟩, fun a ha => ⟨Om.zero, Om.lt_succ_self _, ha.symm⟩⟩
  · exact (show z = x from hz) ▸ hx

/-- Finitely many elements less than `ξ` belong to a common hull. -/
theorem hi_tp (hne : ∃ x, x < τ) (hd : ∀ i i' : Ix N τ ξ, ∃ i'', Ix.le i i'' ∧ Ix.le i' i'') :
    ∀ {n : ℕ} {v : Tp T n}, v.In (fun z => z < ξ) → ∃ i : Ix N τ ξ, v.In (h.hi k i)
  | 0, _, _ => by
    obtain ⟨x₀, h0⟩ := hne
    have : Nonempty T := ⟨x₀⟩
    exact ⟨⟨(x₀, ⟨fun _ => False, by fun_prop⟩), h0, Fnt.empty, fun _ h => h.elim⟩, trivial⟩
  | n + 1, v, hv => by
    obtain ⟨i, hi⟩ := hi_tp hne hd hv.1
    obtain ⟨i', hi'⟩ := hi_ex h (k := k) hne hv.2
    obtain ⟨i'', h1, h2⟩ := hd i i'
    exact ⟨i'', hi.mono fun _ => hi_mono h h1, hi_mono h h2 hi'⟩

end

end Interna.Levanta
