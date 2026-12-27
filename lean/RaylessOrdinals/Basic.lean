import Mathlib

/-!
# Rayless graphs on ordinals: definitions

All definitions that occur in the main statements are collected here. Cardinals are identified
with their initial ordinals: `κ.ord.ToType` is the well-ordered set of ordinals below `κ`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- `P(α)`: every simple graph on `α` has an infinite path (injective, one-way) or an independent
set of order type `α`. This is, word for word, the predicate `Erdos601.HasPathOrIndepSetOfType` of
Google DeepMind's Formal Conjectures. -/
def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

/-- The universal statement `U`: `P(α)` holds for every nonzero limit ordinal. -/
def Universal : Prop :=
  ∀ α : Ordinal.{u}, Order.IsSuccLimit α → HasPathOrIndepSetOfType α

/-- A graph is rayless if it has no one-way infinite path. -/
def Rayless {V : Type v} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

/-- The points below the initial ordinal of `κ`. -/
abbrev Ix (κ : Cardinal.{u}) : Type u := κ.ord.ToType

/-- `Free(θ)`: for every assignment `T` of a countable subset of `θ` to each finite list from `θ`
there are `z₀ < z₁ < ⋯` in `θ` such that `z n ∉ T s` for every finite list `s` (possibly empty,
unordered, with repetitions) of terms with index greater than `n`. -/
def Free (θ : Cardinal.{u}) : Prop :=
  ∀ T : List (Ix θ) → Set (Ix θ), (∀ s, (T s).Countable) →
    ∃ z : ℕ → Ix θ, StrictMono z ∧
      ∀ (n : ℕ) (s : List (Ix θ)), (∀ x ∈ s, ∃ m, n < m ∧ x = z m) → z n ∉ T s

/-- The partition relation `θ → (ω)^{<ω}₂`. -/
def ErdosRelation (θ : Cardinal.{u}) : Prop :=
  ∀ c : Finset (Ix θ) → Bool, ∃ H : Set (Ix θ), H.Infinite ∧
    ∀ s t : Finset (Ix θ), (s : Set (Ix θ)) ⊆ H → (t : Set (Ix θ)) ⊆ H → s.card = t.card →
      c s = c t

/-- `RankGE f a` means that the rank of `f` under the relation "`g i < f i` for all but finitely
many `i`" is at least `a`. For uncountable index sets this relation is well founded and this is the
usual ordinal rank; for countable index sets the clause still makes sense. -/
inductive RankGE {A : Type v} : (A → Ordinal.{u}) → Ordinal.{u} → Prop
  | intro {f : A → Ordinal.{u}} {a : Ordinal.{u}}
      (g : ∀ b : Ordinal.{u}, b < a → A → Ordinal.{u})
      (less : ∀ b hb, {i | ¬ g b hb i < f i}.Finite)
      (rank : ∀ b hb, RankGE (g b hb) b) : RankGE f a

/-- A finite set mapping on `β` with labels below `κ` such that every label is omitted only on a
set of order type smaller than `β`. -/
def SetMapping (κ : Cardinal.{u}) (β : Ordinal.{u}) : Prop :=
  ∃ F : β.ToType → Finset (Ix κ), ∀ i : Ix κ, typeLT {x | i ∉ F x} < β

/-- A normal order of a graph: a strict partial order with finite linearly ordered sets of
predecessors and without infinite increasing sequences, such that adjacent vertices are
comparable. -/
structure NormalOrder {V : Type v} (G : SimpleGraph V) (r : V → V → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  finite_below : ∀ a, {b | r b a}.Finite
  chain_below : ∀ {a b c}, r b a → r c a → b = c ∨ r b c ∨ r c b
  adj : ∀ {a b}, G.Adj a b → r a b ∨ r b a
  no_chain : ¬ ∃ f : ℕ → V, ∀ n, r (f n) (f (n + 1))

/-- The comparability graph of a relation. -/
def compGraph {V : Type v} (r : V → V → Prop) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (r a b ∨ r b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A finite partial function from `X` to two values, given by its domain and its values. -/
abbrev Cond (X : Type v) : Type v := Σ s : Finset X, (s → Bool)

/-- `q` extends the finite partial function `p`. -/
def Cond.Extends {X : Type v} (q p : Cond X) : Prop :=
  ∃ h : p.1 ⊆ q.1, ∀ x : p.1, q.2 ⟨x.1, h x.2⟩ = p.2 x

/-- Martin's axiom for at most `l` dense sets and the forcing of finite partial functions from
`l` to two values: some total function `φ` extends a member of each of the dense sets. -/
def CohenMA (l : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), #I ≤ l → ∀ D : I → Set (Cond (Ix l)),
    (∀ i p, ∃ q ∈ D i, q.Extends p) →
    ∃ φ : Ix l → Bool, ∀ i, ∃ q ∈ D i, ∀ x : q.1, q.2 x = φ x.1

/-- The rank obstruction at exponent `e` over the regular base `κ`. In the first clause the
functions have values below the limit ordinal `δ`; in the second the function is constant. -/
def Obstruction (κ : Cardinal.{u}) (e : Ordinal.{u}) : Prop :=
  (∃ δ, Order.IsSuccLimit δ ∧ (e = δ ∨ e = δ + 1 ∧ δ.cof < κ) ∧
    ∃ w : Ix κ → Ordinal.{u}, (∀ i, w i < δ) ∧
      ∀ A : Set (Ix κ), #A < κ → RankGE (fun i : A => w i) δ) ∨
  (∃ b, e = b + 1 ∧ (Order.IsSuccLimit b → κ ≤ b.cof) ∧
      ∀ A : Set (Ix κ), #A < κ → RankGE (fun _ : A => b) (b + 1))

end RaylessOrdinals
