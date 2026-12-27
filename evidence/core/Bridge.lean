import Erdos601

open Cardinal Ordinal SimpleGraph
namespace Official

universe u

def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

example (α : Ordinal.{0}) : HasPathOrIndepSetOfType α ↔ RaylessOrdinals.HasPathOrIndepSetOfType α := Iff.rfl

example (α : Ordinal.{0}) : HasPathOrIndepSetOfType α ↔ RaylessOrdinals.Official.HasPathOrIndepSetOfType α := Iff.rfl

def erdos_601.answer : Ordinal.{0} → Prop := RaylessOrdinals.Official.erdos_601.answer

theorem at_omega :
    HasPathOrIndepSetOfType ω :=
  RaylessOrdinals.Official.at_omega

theorem erdos_601 :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α →
      (HasPathOrIndepSetOfType α ↔
        erdos_601.answer α) :=
  RaylessOrdinals.Official.erdos_601

theorem erdos_hajnal_milner_1970 :
    ∀ α : Ordinal.{0},
      Order.IsSuccLimit α →
      α < ω_ 1 ^ (ω + 2) →
      HasPathOrIndepSetOfType α :=
  RaylessOrdinals.Official.erdos_hajnal_milner_1970

theorem erdos_601.variants.universal.refuted_under_ch (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1) :
    ¬ (∀ α : Ordinal.{0}, Order.IsSuccLimit α → HasPathOrIndepSetOfType α) :=
  RaylessOrdinals.Official.not_universal_of_ch ch

theorem omega_1_omega_plus_2.refuted_under_ch (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1) :
    ¬ (HasPathOrIndepSetOfType.{0} (ω_ 1 ^ (ω + 2))) :=
  RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_ch ch

end Official

#print axioms Official.at_omega
#print axioms Official.erdos_601
#print axioms Official.erdos_hajnal_milner_1970
#print axioms Official.erdos_601.variants.universal.refuted_under_ch
#print axioms Official.omega_1_omega_plus_2.refuted_under_ch
