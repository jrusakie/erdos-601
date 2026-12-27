import Interna.Marco

/-!
# The formula for algebras without free sequences
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {A : Type} (U : A → Prop) (lt E : A → A → Prop)

/-- The triple `((x, c), d)` belongs to `R`. -/
def Tri (x c d R : A) : Prop := ∃ q, U q ∧ ∃ p, U p ∧ (PrU U E q x c ∧ PrU U E p q d ∧ E p R)

/-- The pair `(d, c)` belongs to `R`. -/
def Dos (d c R : A) : Prop := ∃ p, U p ∧ (PrU U E p d c ∧ E p R)

/-- `x` occurs in the sequence `H (·, c)` of length `w`. -/
def Occ (w H c x : A) : Prop := ∃ n, U n ∧ (lt n w ∧ Tri U E n c x H)

/-- The sets `C`, `H`, `Q` code an algebra on `ζ` as in `exists_alg`, with the empty sequence `e`. -/
def Th (w ζ e C H Q : A) : Prop :=
  (∀ x, U x → (lt x ζ → ¬ Occ U lt E w H e x → ∃ d, U d ∧ (Tri U E x e d C ∧ Dos U E d e Q))) ∧
  (∀ x, U x → ∀ c, U c → ∀ d, U d → (lt x ζ → Dos U E d c Q → ¬ Occ U lt E w H d x → ¬ Occ U lt E w H c x →
    ∃ c', U c' ∧ ∃ d', U d' ∧ (Tri U E x c c' C ∧ Tri U E x d d' C ∧ Dos U E d' c' Q))) ∧
  (∀ x, U x → ∀ c, U c → ∀ d, U d → ∀ d', U d' → (Tri U E x c d C → Tri U E x c d' C → d = d')) ∧
  (∀ n, U n → ∀ c, U c → ∀ x, U x → ∀ x', U x' → (Tri U E n c x H → Tri U E n c x' H → x = x')) ∧
  ∀ c, U c → ∀ d, U d → (Dos U E d c Q → lt d c)

end

/-- Recognizes variables, also with many quantifiers in between. -/
macro "isw" : tactic => `(tactic| first
  | exact ⟨.last, fun _ _ => rfl⟩
  | exact ⟨(.up .last), fun _ _ => rfl⟩
  | exact ⟨(.up (.up .last)), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up .last))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up .last)))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up .last))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up .last)))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up .last))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up .last)))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up .last))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last)))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last))))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last)))))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last))))))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last)))))))))))))), fun _ _ => rfl⟩
  | exact ⟨(.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up (.up .last))))))))))))))), fun _ _ => rfl⟩)

macro "uniw" : tactic => `(tactic| repeat' first
  | refine Uni.lt ?_ ?_ <;> isw
  | refine Uni.mem ?_ ?_ <;> isw
  | refine Uni.eq ?_ ?_ <;> isw
  | refine Uni.prU ?_ ?_ ?_ <;> isw
  | apply Uni.and | apply Uni.or | apply Uni.iff | apply Uni.not
  | refine Uni.ex ?_ | refine Uni.all ?_ | apply Uni.imp)

/-- `Th` is uniformly first-order, in the variables `w, ζ, e, C, H, Q`. -/
noncomputable def thU : Uni (n := 6) (fun A U lt E v => Th U lt E v.1.1.1.1.1.2 v.1.1.1.1.2 v.1.1.1.2 v.1.1.2 v.1.2 v.2) := by
  unfold Th Occ Tri Dos
  uniw

end Interna
