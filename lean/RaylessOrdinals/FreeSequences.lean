import RaylessOrdinals.Erdos
import RaylessOrdinals.NoRank
import RaylessOrdinals.Jump

/-!
# Free sequences and the rank of constant functions

For uncountable `θ` the free sequence property is equivalent to the statement that every constant
function on `θ` has its value as its rank modulo finite sets.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- For uncountable `θ`, `Free θ` says that no constant function on `θ` has rank above its value. -/
theorem free_iff {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) :
    Free θ ↔ ∀ b : Ordinal.{u}, ¬ RankGE (fun _ : Ix θ => b) (b + 1) := by
  constructor
  · intro h b hb
    obtain ⟨a, ha⟩ := no_rank_of_free h (b + 1)
    exact ha (fun _ => b) (fun _ => Order.lt_add_one_iff.mpr le_rfl)
      (hb.comp (Subtype.val : Iio a → Ix θ) Subtype.val_injective)
  · intro h
    by_contra hfree
    obtain ⟨b, -, -, hb⟩ := jump_of_not_free hθ hfree
    exact h b hb

end RaylessOrdinals
