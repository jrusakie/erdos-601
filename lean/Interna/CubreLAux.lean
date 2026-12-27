import Interna.Marco

/-!
# Formulas for the least witnesses

The property "`x` is the least witness for `ψ` at `v` in the structure at level `y`" is expressed by a formula with the variables `v`, `y`, `x`. A set
that reflects these formulas is closed at its levels in the sense of `Cer`. A finite list of formulas is joined to one formula without free variables, whose
reflection implies the reflection of all the members of the list.
-/

namespace Interna.CubreL
open Puente OAI.PartitionConsistency

/-! ## Change of variables -/

/-- The change of variables under a quantifier. -/
def lift {m n : ℕ} (ρ : Vr m → Vr n) : Vr (m + 1) → Vr (n + 1)
  | .last => .last
  | .up i => .up (ρ i)

/-- Change of the free variables of a formula. -/
def ren : {m : ℕ} → Fml m → {n : ℕ} → (Vr m → Vr n) → Fml n
  | _, .lt i j, _, ρ => .lt (ρ i) (ρ j)
  | _, .mem i j, _, ρ => .mem (ρ i) (ρ j)
  | _, .eq i j, _, ρ => .eq (ρ i) (ρ j)
  | _, .neg φ, _, ρ => .neg (ren φ ρ)
  | _, .and φ ψ, _, ρ => .and (ren φ ρ) (ren ψ ρ)
  | _, .ex φ, _, ρ => .ex (ren φ (lift ρ))

theorem sat_ren {A : Type} {U : A → Prop} {lt E : A → A → Prop} : ∀ {m : ℕ} (φ : Fml m) {n : ℕ} (ρ : Vr m → Vr n) (v : Tp A n) (w : Tp A m),
    (∀ i, i.get w = (ρ i).get v) → (Sat U lt E v (ren φ ρ) ↔ Sat U lt E w φ) := by
  intro m φ
  induction φ with
  | lt i j => intro n ρ v w h; simp only [ren, Sat, h]
  | mem i j => intro n ρ v w h; simp only [ren, Sat, h]
  | eq i j => intro n ρ v w h; simp only [ren, Sat, h]
  | neg φ ih => intro n ρ v w h; exact not_congr (ih ρ v w h)
  | and φ ψ h1 h2 => intro n ρ v w h; exact and_congr (h1 ρ v w h) (h2 ρ v w h)
  | @ex m φ ih =>
    intro n ρ v w h
    refine exists_congr fun x => and_congr_right fun _ => ih (lift ρ) (v, x) (w, x) fun i => ?_
    cases i with
    | last => rfl
    | up i => exact h i

/-! ## The formula of the least witnesses -/

/-- The variables `v`, `x` among `v`, `y`, `x`. -/
def r2 {n : ℕ} : Vr (n + 1) → Vr (n + 2)
  | .last => .last
  | .up i => .up (.up i)

/-- The variables `v`, `x'` among `v`, `y`, `x`, `x'`. -/
def r3 {n : ℕ} : Vr (n + 1) → Vr (n + 3)
  | .last => .last
  | .up i => .up (.up (.up i))

/-- `x` is the least witness for `ψ` at `v` in the structure at level `y`; the variables are `v`, `y`, `x`. -/
def lwF {n : ℕ} (ψ : Fml (n + 1)) : Fml (n + 2) :=
  .and (.lt .last (.up .last)) (.and (bdF (.up .last) (ren ψ r2))
    (.neg (.ex (.and (.lt .last (.up .last)) (bdF (.up (.up .last)) (ren ψ r3))))))

section
variable {T : Type} [LinearOrder T] {E : T → T → Prop}

theorem sat_lwF {n : ℕ} (ψ : Fml (n + 1)) (v : Tp T n) (y x : T) :
    Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 2) ((v, y), x) (lwF ψ) ↔ Lw E y v ψ x := by
  have h1 : Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 2) ((v, y), x) (bdF (.up .last) (ren ψ r2)) ↔ Sl E y (n := n + 1) (v, x) ψ := by
    refine (sat_bdF _ _ _).trans ?_
    rw [show (fun z : T => True ∧ z < (Vr.up Vr.last : Vr (n + 2)).get (((v, y), x) : Tp T (n + 2))) = fun z => z < y from
      funext fun z => true_and _]
    refine sat_ren ψ r2 _ _ fun i => ?_
    cases i <;> rfl
  have h2 : ∀ x', Sat (fun _ => True) (fun a b : T => a < b) E (n := n + 3) (((v, y), x), x') (bdF (.up (.up .last)) (ren ψ r3)) ↔
      Sl E y (n := n + 1) (v, x') ψ := fun x' => by
    refine (sat_bdF _ _ _).trans ?_
    rw [show (fun z : T => True ∧ z < (Vr.up (Vr.up Vr.last) : Vr (n + 3)).get ((((v, y), x), x') : Tp T (n + 3))) = fun z => z < y from
      funext fun z => true_and _]
    refine sat_ren ψ r3 _ _ fun i => ?_
    cases i <;> rfl
  refine and_congr Iff.rfl (and_congr h1 ?_)
  constructor
  · exact fun h x' hx' h' => h ⟨x', trivial, hx', (h2 x').2 h'⟩
  · rintro h ⟨x', _, hx', h'⟩
    exact h x' hx' ((h2 x').1 h')

/-- A set that reflects the formula contains the least witnesses at its levels. -/
theorem lw_of_rf {H : T → Prop} {n : ℕ} {ψ : Fml (n + 1)} (h : Rf (fun a b : T => a < b) E H (.ex (lwF ψ))) {y : T} (hy : H y) {v : Tp T n}
    (hv : v.In H) {x : T} (hx : Lw E y v ψ x) : H x := by
  obtain ⟨x', h1, h2⟩ := h.2 (v, y) ⟨hv, hy⟩ ⟨x, (sat_lwF ψ v y x).2 hx⟩
  have h2 := (sat_lwF ψ v y x').1 h2
  rcases lt_trichotomy x x' with h3 | rfl | h3
  · exact (h2.2.2 x h3 hx.2.1).elim
  · exact h1
  · exact (hx.2.2 x' h3 h2.2.1).elim

end

/-! ## One formula for a list -/

/-- All the free variables are quantified. -/
def clo : {n : ℕ} → Fml n → Fml 0
  | 0, φ => φ
  | _ + 1, φ => clo (.ex φ)

theorem rf_clo {A : Type} {lt E : A → A → Prop} {H : A → Prop} : ∀ {n : ℕ} {φ : Fml n}, Rf lt E H (clo φ) → Rf lt E H φ
  | 0, _, h => h
  | n + 1, φ, h => (rf_clo (n := n) (φ := .ex φ) h).1

theorem exists_all (Ψ : Ws) : ∃ φ : Fml 0, ∀ {A : Type} {lt E : A → A → Prop} {H : A → Prop}, Rf lt E H φ → ∀ ψ ∈ Ψ, Rf lt E H (.ex (lwF ψ.2)) := by
  induction Ψ with
  | nil => exact ⟨.ex (.eq .last .last), fun _ _ h => by simp at h⟩
  | cons ψ Ψ ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨.and (clo (.ex (lwF ψ.2))) φ, fun h χ hχ => ?_⟩
    rcases List.mem_cons.1 hχ with rfl | hχ
    · exact rf_clo h.1
    · exact hφ h.2 χ hχ

/-- A set that reflects one suitable formula is closed at all its levels. -/
theorem exists_cer (Λ : ℕ → Ws) (m : ℕ) : ∃ φ : Fml 0, ∀ {T : Type} [LinearOrder T] {E : T → T → Prop} {H : T → Prop},
    Rf (fun a b : T => a < b) E H φ → ∀ ξ, H ξ → Cer E Λ m m ξ H := by
  obtain ⟨φ, hφ⟩ := exists_all (Λ m)
  exact ⟨φ, fun h ξ hξ => ⟨fun y hy _ ψ hψ v hv _ x hx => lw_of_rf (hφ h ψ hψ) hy hv hx,
    fun ψ hψ v hv _ x hx => lw_of_rf (hφ h ψ hψ) hξ hv hx⟩⟩

end Interna.CubreL
