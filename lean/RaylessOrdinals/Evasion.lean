import RaylessOrdinals.Basic

/-!
# Predictors and evasion

The criterion for `P(α)` in `ZFC` is a statement about finite sequences of ordinals and guessing
functions. It does not mention graphs, paths or independent sets.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- The finite sequence `v` evades the predictor `g` if no term of `v` is the value which `g`
assigns to the sequence of the preceding terms. -/
def Evades {A : Type v} (g : List A → A) (v : List A) : Prop :=
  ∀ (u : List A) (a : A), u ++ [a] <+: v → g u ≠ a

/-- The ordinal `b` is predictable at `κ` if there are finite sequences `w y` of ordinals below `κ`,
for `y < b`, such that

* no infinite sequence has all its finite initial segments among the initial segments of the
  sequences `w y`, and
* for every predictor `g` the set of all `y` for which `w y` evades `g` has order type less than
  `b`. -/
def Predictable (κ : Cardinal.{u}) (b : Ordinal.{u}) : Prop :=
  ∃ w : b.ToType → List (Ix κ),
    (¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ y, List.ofFn (fun i : Fin n => f i) <+: w y) ∧
    ∀ g : List (Ix κ) → Ix κ, typeLT {y | Evades g (w y)} < b

end RaylessOrdinals
