import Interna.Base
import Puente.Condensacion

/-!
# Hulls in the constructible hierarchy, by levels: definitions

`T` is a small well-order of the model `N` and `E` is the relation of the constructible hierarchy on `T`. The structure at level `y` consists
of the elements less than `y`, with `<` and `E`. We fix a finite list of formulas, arranged in finitely many steps `Λ 0 ⊆ Λ 1 ⊆ … ⊆ Λ m`, so that the
existential subformulas of the formulas of step `k + 1` belong to step `k`.

A set `H` of elements less than `ξ` is closed at level `k` if it contains the least witnesses, in the structures at the levels `y ∈ H`, for all the
formulas of the list, and the least witnesses in the structure at level `ξ` for the formulas of step `k`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Lists of formulas -/

/-- Lists of formulas with a distinguished last variable. -/
abbrev Ws : Type := List (Σ n : ℕ, Fml (n + 1))

/-- For each subformula `∃ ψ` of the formula, `ψ` belongs to the list. -/
def Ok (Ψ : Ws) : {n : ℕ} → Fml n → Prop
  | _, .lt _ _ => True
  | _, .mem _ _ => True
  | _, .eq _ _ => True
  | _, .neg φ => Ok Ψ φ
  | _, .and φ ψ => Ok Ψ φ ∧ Ok Ψ ψ
  | n, .ex φ => Ok Ψ φ ∧ (⟨n, φ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Ψ

/-- The steps of the list `Λ m`. -/
structure Lad (Λ : ℕ → Ws) (m : ℕ) : Prop where
  zero : Λ 0 = []
  mono : ∀ k, Λ k ⊆ Λ (k + 1)
  le : ∀ k, Λ k ⊆ Λ m
  ok : ∀ k, ∀ ψ ∈ Λ (k + 1), Ok (Λ k) ψ.2

/-- The formula expresses the rule of the constructible hierarchy. -/
def Rul (φ : Fml 1) : Prop := ∀ (A : Type) (U : A → Prop) (lt E : A → A → Prop) (x : A),
  Phi U lt E x ↔ Sat U lt E (n := 1) ((), x) φ

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

/-! ## Levels and least witnesses -/

/-- Satisfaction in the structure at level `y`. -/
def Sl (E : T → T → Prop) (y : T) {n : ℕ} (v : Tp T n) (φ : Fml n) : Prop :=
  Sat (fun z => z < y) (fun a b : T => a < b) E v φ

/-- `x` is the least witness for `ψ` at `v` in the structure at level `y`. -/
def Lw (E : T → T → Prop) (y : T) {n : ℕ} (v : Tp T n) (ψ : Fml (n + 1)) (x : T) : Prop :=
  x < y ∧ Sl E y (n := n + 1) (v, x) ψ ∧ ∀ x', x' < x → ¬ Sl E y (n := n + 1) (v, x') ψ

variable (N) in
/-- `E` is the relation of the constructible hierarchy on `T`. -/
structure Jer (E : T → T → Prop) : Prop where
  df : Df N (fun z : T × T => E z.1 z.2)
  spec : ∀ x y : T, E x y ↔ x < y ∧ Phi (fun z => z < y) (fun a b => a < b) E x

/-- `H` is closed at the levels in `H` for the list `Λ m`, and at level `ξ` for the step `Λ k`. -/
def Cer (E : T → T → Prop) (Λ : ℕ → Ws) (m k : ℕ) (ξ : T) (H : T → Prop) : Prop :=
  (∀ y, H y → y < ξ → ∀ ψ ∈ Λ m, ∀ v : Tp T ψ.1, v.In H → v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → H x) ∧
  ∀ ψ ∈ Λ k, ∀ v : Tp T ψ.1, v.In H → v.In (fun z => z < ξ) → ∀ x, Lw E ξ v ψ.2 x → H x

variable (N) in
/-- The hull at `ξ`: the least closed set that contains the elements less than `δ` and the members of `a` (those that are less than `ξ`). -/
def Hl (E : T → T → Prop) (Λ : ℕ → Ws) (m k : ℕ) (ξ δ : T) (a : T → Prop) (x : T) : Prop :=
  x < ξ ∧ ∀ H : Fn N T Prop, (∀ z, z < ξ → z < δ ∨ a z → H z) → Cer E Λ m k ξ H → H x

theorem df_sl {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) {γ : Type} [Cod N γ] {n : ℕ} (φ : Fml n) {y : γ → T}
    {v : γ → Tp T n} (hy : Df N y) (hv : Df N v) : Df N (fun c => Sl E (y c) (v c) φ) := by
  unfold Sl
  refine Df.sat φ (γ := γ) (U := fun c z => z < y c) (lt := fun _ a b => a < b) (E := fun _ => E) (v := v) (by fun_prop) (by fun_prop) ?_
    fun i => (Df.get i).comp hv
  exact hE.comp (f := fun z : γ × T × T => (z.2.1, z.2.2)) (by fun_prop)

theorem df_lw {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) {γ : Type} [Cod N γ] {n : ℕ} (ψ : Fml (n + 1)) {y x : γ → T}
    {v : γ → Tp T n} (hy : Df N y) (hv : Df N v) (hx : Df N x) : Df N (fun c => Lw E (y c) (v c) ψ (x c)) := by
  unfold Lw
  refine Df.and (by fun_prop) (Df.and (df_sl hE ψ hy (Df.tpair hv hx)) ?_)
  refine Df.all (p := fun c x' => x' < x c → ¬ Sl E (y c) (n := n + 1) (v c, x') ψ) ?_
  have h : Df N (fun z : γ × T => Sl E (y z.1) (n := n + 1) (v z.1, z.2) ψ) :=
    df_sl hE ψ (hy.comp Df.fst') (Df.tpair (hv.comp Df.fst') Df.snd')
  fun_prop

theorem Df.allList {γ α : Type} [Cod N γ] : ∀ (l : List α) {p : α → γ → Prop}, (∀ a ∈ l, Df N (p a)) → Df N (fun c => ∀ a ∈ l, p a c)
  | [], _, _ => (Df.const True).congrP fun c => by simp
  | a :: l, p, h => ((h a (by simp)).and (Df.allList l fun b hb => h b (by simp [hb]))).congrP fun c => by simp

theorem df_cer {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) (Λ : ℕ → Ws) (m k : ℕ) :
    Df N (fun z : T × Fn N T Prop => Cer E Λ m k z.1 z.2) := by
  unfold Cer
  refine Df.and ?_ ?_
  · refine Df.all (p := fun (z : T × Fn N T Prop) y => z.2 y → y < z.1 → ∀ ψ ∈ Λ m, ∀ v : Tp T ψ.1, v.In z.2 → v.In (fun u => u < y) →
      ∀ x, Lw E y v ψ.2 x → z.2 x) ?_
    refine Df.imp (by fun_prop) (Df.imp (by fun_prop) ?_)
    refine Df.allList (Λ m) fun ψ _ => ?_
    refine Df.all (p := fun (z : (T × Fn N T Prop) × T) (v : Tp T ψ.1) => v.In z.1.2 → v.In (fun u => u < z.2) → ∀ x, Lw E z.2 v ψ.2 x → z.1.2 x) ?_
    refine Df.imp ?_ (Df.imp ?_ ?_)
    · exact Df.tin (γ := ((T × Fn N T Prop) × T) × Tp T ψ.1) (S := fun z x => z.1.1.2 x) (v := fun z => z.2) (by fun_prop) Df.snd'
    · exact Df.tin (γ := ((T × Fn N T Prop) × T) × Tp T ψ.1) (S := fun z x => x < z.1.2) (v := fun z => z.2) (by fun_prop) Df.snd'
    · refine Df.all (p := fun (z : ((T × Fn N T Prop) × T) × Tp T ψ.1) x => Lw E z.1.2 z.2 ψ.2 x → z.1.1.2 x) (Df.imp ?_ (by fun_prop))
      exact df_lw hE ψ.2 (γ := (((T × Fn N T Prop) × T) × Tp T ψ.1) × T) (y := fun z => z.1.1.2) (v := fun z => z.1.2) (x := fun z => z.2)
        (by fun_prop) (Df.snd'.comp Df.fst') Df.snd'
  · refine Df.allList (Λ k) fun ψ _ => ?_
    refine Df.all (p := fun (z : T × Fn N T Prop) (v : Tp T ψ.1) => v.In z.2 → v.In (fun u => u < z.1) → ∀ x, Lw E z.1 v ψ.2 x → z.2 x) ?_
    refine Df.imp ?_ (Df.imp ?_ ?_)
    · exact Df.tin (γ := (T × Fn N T Prop) × Tp T ψ.1) (S := fun z x => z.1.2 x) (v := fun z => z.2) (by fun_prop) Df.snd'
    · exact Df.tin (γ := (T × Fn N T Prop) × Tp T ψ.1) (S := fun z x => x < z.1.1) (v := fun z => z.2) (by fun_prop) Df.snd'
    · refine Df.all (p := fun (z : (T × Fn N T Prop) × Tp T ψ.1) x => Lw E z.1.1 z.2 ψ.2 x → z.1.2 x) (Df.imp ?_ (by fun_prop))
      exact df_lw hE ψ.2 (γ := ((T × Fn N T Prop) × Tp T ψ.1) × T) (y := fun z => z.1.1.1) (v := fun z => z.1.2) (x := fun z => z.2)
        (by fun_prop) (Df.snd'.comp Df.fst') Df.snd'

/-- The hull is definable, uniformly in `((ξ, δ), a)` and the element. -/
theorem df_hl {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) (Λ : ℕ → Ws) (m k : ℕ) :
    Df N (fun z : ((T × T) × Fn N T Prop) × T => Hl N E Λ m k z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  unfold Hl
  have h : Df N (fun z : (((T × T) × Fn N T Prop) × T) × Fn N T Prop => Cer E Λ m k z.1.1.1.1 z.2) :=
    (df_cer hE Λ m k).comp (f := fun z : (((T × T) × Fn N T Prop) × T) × Fn N T Prop => (z.1.1.1.1, z.2)) (by fun_prop)
  fun_prop

/-! ## The order type of a part of a set -/

variable (N) in
/-- `co H x` is the order type of the part of `H` below `x`. On `H` this is the collapse. -/
structure Col (co : Fn N T Prop → T → T) : Prop where
  df : Df N (fun z : Fn N T Prop × T => co z.1 z.2)
  le : ∀ H x, co H x ≤ x
  lt : ∀ (H : Fn N T Prop) x y, H x → x < y → co H x < co H y
  sur : ∀ (H : Fn N T Prop) x z, z < co H x → ∃ y, H y ∧ y < x ∧ co H y = z

variable (N) in
/-- The common hypotheses. -/
structure Mar (E : T → T → Prop) (Λ : ℕ → Ws) (m : ℕ) (co : Fn N T Prop → T → T) : Prop where
  jer : Jer N E
  lad : Lad Λ m
  rul : ∃ φ : Fml 1, Rul φ ∧ Ok (Λ m) φ
  col : Col N co

/-- The hull as a subset of the model. -/
def Mar.hl {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (k : ℕ) (ξ δ : T) (a : Fn N T Prop) :
    Fn N T Prop :=
  ⟨Hl N E Λ m k ξ δ a, (df_hl h.jer.df Λ m k).comp (f := fun x : T => (((ξ, δ), a), x)) (by fun_prop)⟩

/-- `a'` is the image of `a`. -/
def IsIm (j : T → T) (a a' : T → Prop) : Prop := ∀ y, a' y ↔ ∃ x, a x ∧ y = j x

/-! ## Captured embeddings -/

/-- `j` maps the elements less than `τ` into the elements less than `θ`. It preserves the truth of the formulas of the list and their least
witnesses at all levels less than `τ`, the hulls with finitely many generators beyond an initial segment, their collapses, and some facts
about them which are expressed by the existence of an element (`nxt`, `dif`) or of a sequence (`seq`). -/
structure Cap {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (θ τ : T) (j : T → T) : Prop where
  df : Df N j
  lt : ∀ x y, x < y → y < τ → j x < j y
  into : ∀ x, x < τ → j x < θ
  lim : ∀ x, x < τ → ∃ y, x < y ∧ y < τ
  sat : ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < τ → ∀ v : Tp T n, v.In (fun z => z < y) →
    (Sl E y v φ ↔ Sl E (j y) (v.map j) φ)
  wit : ∀ ψ ∈ Λ m, ∀ y, y < τ → ∀ v : Tp T ψ.1, v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → Lw E (j y) (v.map j) ψ.2 (j x)
  hul : ∀ k, k ≤ m → ∀ r δ : T, ∀ a a' : Fn N T Prop, r < τ → δ ≤ r → Fnt N a → (∀ x, a x → x < r) → IsIm j a a' →
    ∀ x, x < r → (Hl N E Λ m k r δ a x ↔ Hl N E Λ m k (j r) (j δ) a' (j x))
  col : ∀ k, k ≤ m → ∀ r δ : T, ∀ a a' : Fn N T Prop, r < τ → δ ≤ r → Fnt N a → (∀ x, a x → x < r) → IsIm j a a' →
    ∀ x, x ≤ r → co (h.hl k (j r) (j δ) a') (j x) = j (co (h.hl k r δ a) x)
  nxt : ∀ k, k ≤ m → ∀ r δ : T, ∀ a a' : Fn N T Prop, r < τ → δ ≤ r → Fnt N a → (∀ x, a x → x < r) → IsIm j a a' →
    ∀ z y, z ≤ r → y ≤ r → (∃ x', Hl N E Λ m k (j r) (j δ) a' x' ∧ j z ≤ x' ∧ x' < j y) → ∃ x, Hl N E Λ m k r δ a x ∧ z ≤ x ∧ x < y
  dif : ∀ k, k ≤ m → ∀ r δ₁ δ₂ : T, ∀ a₁ a₁' a₂ a₂' : Fn N T Prop, r < τ → δ₁ ≤ r → δ₂ ≤ r → Fnt N a₁ → Fnt N a₂ → (∀ x, a₁ x → x < r) →
    (∀ x, a₂ x → x < r) → IsIm j a₁ a₁' → IsIm j a₂ a₂' → ∀ y, y ≤ r →
    (∀ x, x < y → (Hl N E Λ m k r δ₁ a₁ x ↔ Hl N E Λ m k r δ₂ a₂ x)) →
    ∀ x', x' < j y → (Hl N E Λ m k (j r) (j δ₁) a₁' x' ↔ Hl N E Λ m k (j r) (j δ₂) a₂' x')
  seq : ∀ k, k ≤ m → ∀ (r δ : Fn N (Om N) T) (a a' : Fn N (Om N) (Fn N T Prop)),
    (∀ n, r n < τ ∧ δ n ≤ r (Om.succ n) ∧ Fnt N (a n) ∧ (∀ x, a n x → x < r (Om.succ n)) ∧ IsIm j (a n) (a' n)) →
    (∃ t : Fn N (Om N) T, ∀ n, t n < j (r n) ∧ ∃ x, Hl N E Λ m k (j (r (Om.succ n))) (j (δ n)) (a' n) x ∧
      co (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) x = t n ∧ t (Om.succ n) < x) →
    ∃ t : Fn N (Om N) T, ∀ n, t n < r n ∧ ∃ x, Hl N E Λ m k (r (Om.succ n)) (δ n) (a n) x ∧
      co (h.hl k (r (Om.succ n)) (δ n) (a n)) x = t n ∧ t (Om.succ n) < x

/-! ## Directed systems of levels -/

variable (N) in
/-- A directed system of levels `e i` with strictly increasing maps `s (i, i')`, which preserve the truth of the formulas of the list `Λ m` at the levels less than
`e i`, and the truth of the formulas of the step `Λ k` at the level `e i` itself. There is no infinite descending sequence in the limit. -/
structure Sis (E : T → T → Prop) (Λ : ℕ → Ws) (m k : ℕ) {I : Type} [Cod N I] [Small N I] (le : I → I → Prop) (e : I → T) (s : I × I → T → T) :
    Prop where
  dle : Df N (fun z : I × I => le z.1 z.2)
  de : Df N e
  ds : Df N (fun z : (I × I) × T => s z.1 z.2)
  refl : ∀ i, le i i
  trans : ∀ i i' i'', le i i' → le i' i'' → le i i''
  dir : ∀ i i', ∃ i'', le i i'' ∧ le i' i''
  into : ∀ i i', le i i' → ∀ x, x < e i → s (i, i') x < e i'
  lt : ∀ i i', le i i' → ∀ x y, x < y → y < e i → s (i, i') x < s (i, i') y
  coh : ∀ i i' i'', le i i' → le i' i'' → ∀ x, x < e i → s (i', i'') (s (i, i') x) = s (i, i'') x
  sat : ∀ i i', le i i' → ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < e i → ∀ v : Tp T n, v.In (fun z => z < y) →
    (Sl E y v φ ↔ Sl E (s (i, i') y) (v.map (s (i, i'))) φ)
  top : ∀ i i', le i i' → ∀ {n : ℕ} (φ : Fml n), Ok (Λ k) φ → ∀ v : Tp T n, v.In (fun z => z < e i) →
    (Sl E (e i) v φ ↔ Sl E (e i') (v.map (s (i, i'))) φ)
  wf : ¬ ∃ (i : Fn N (Om N) I) (t : Fn N (Om N) T), ∀ n, le (i n) (i (Om.succ n)) ∧ t n < e (i n) ∧
    t (Om.succ n) < s (i n, i (Om.succ n)) (t n)

variable (N) in
/-- The limit of a directed system is a level `ξ'`, with maps `u i` from the elements less than `e i` to the elements less than `ξ'`. -/
structure Lmt (E : T → T → Prop) (Λ : ℕ → Ws) (m k : ℕ) {I : Type} [Cod N I] [Small N I] (le : I → I → Prop) (e : I → T) (s : I × I → T → T)
    (ξ' : T) (u : I → T → T) : Prop where
  df : Df N (fun z : I × T => u z.1 z.2)
  into : ∀ i x, x < e i → u i x < ξ'
  lt : ∀ i x y, x < y → y < e i → u i x < u i y
  coh : ∀ i i', le i i' → ∀ x, x < e i → u i' (s (i, i') x) = u i x
  sur : ∀ w, w < ξ' → ∃ i x, x < e i ∧ u i x = w
  sat : ∀ i, ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < e i → ∀ v : Tp T n, v.In (fun z => z < y) →
    (Sl E y v φ ↔ Sl E (u i y) (v.map (u i)) φ)
  top : ∀ i, ∀ {n : ℕ} (φ : Fml n), Ok (Λ k) φ → ∀ v : Tp T n, v.In (fun z => z < e i) →
    (Sl E (e i) v φ ↔ Sl E ξ' (v.map (u i)) φ)

instance ixFact {τ ξ : T} : Fact (Df N (fun i : T × Fn N T Prop => i.1 < τ ∧ Fnt N i.2 ∧ ∀ x, i.2 x → x < ξ)) := ⟨by fun_prop⟩

variable (N) in
/-- The indices of the hulls at `ξ`: a bound `δ < τ` and a finite set of elements less than `ξ`. -/
abbrev Ix (τ ξ : T) : Type := {i : T × Fn N T Prop // i.1 < τ ∧ Fnt N i.2 ∧ ∀ x, i.2 x → x < ξ}

/-- The order of the indices. -/
def Ix.le {τ ξ : T} (i i' : Ix N τ ξ) : Prop := i.1.1 ≤ i'.1.1 ∧ ∀ x, i.1.2 x → i'.1.2 x

/-- The hull with index `i`. -/
def Mar.hi {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (k : ℕ) {τ ξ : T} (i : Ix N τ ξ) :
    Fn N T Prop := h.hl k ξ i.1.1 i.1.2

/-- The images under `j` of the order types of the hulls form a directed system. `s (i, i')` is the image of the inclusion of the hulls (`inc`). The other
facts are used for the fixed points of the limit map. -/
structure Sst {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (k : ℕ) (τ ξ : T) (j : T → T)
    (s : Ix N τ ξ × Ix N τ ξ → T → T) : Prop extends Sis N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s where
  inc : ∀ i i', Ix.le i i' → ∀ x, h.hi k i x → s (i, i') (j (co (h.hi k i) x)) = j (co (h.hi k i') x)
  ini : ∀ i i', Ix.le i i' → ∀ x, x < j i.1.1 → x < j (co (h.hi k i) ξ) → s (i, i') x = x
  cof : ∀ i i', Ix.le i i' → ∀ z y, h.hi k i y → h.hi k i' z → (∀ x, h.hi k i x → x < y → x < z) →
    ∀ t, t < j (co (h.hi k i) y) → s (i, i') t < j (co (h.hi k i') z)
  loc : ∀ i₁ i₂ i', Ix.le i₁ i' → Ix.le i₂ i' → ∀ y, h.hi k i₁ y → h.hi k i₂ y → (∀ x, x < y → (h.hi k i₁ x ↔ h.hi k i₂ x)) →
    ∀ t, t < j (co (h.hi k i₁) y) → s (i₁, i') t = s (i₂, i') t

/-- All the hulls with an index are small: their order types are less than `τ`. -/
def Chi {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (k : ℕ) (τ ξ : T) : Prop :=
  ∀ i : Ix N τ ξ, co (h.hi k i) ξ < τ

variable (N) in
/-- Some hull at `ξ` with finitely many generators beyond an initial segment shorter than `τ` contains all the elements less than `τ`. -/
def Cub (E : T → T → Prop) (Λ : ℕ → Ws) (m k : ℕ) (τ ξ : T) : Prop :=
  τ ≤ ξ ∧ ∃ i : Ix N τ ξ, ∀ x, x < τ → Hl N E Λ m k ξ i.1.1 i.1.2 x

/-! ## Lifted embeddings -/

/-- `J` extends `j` to an embedding of the level `ξ` into the level `ξ'`. It is the limit map for the hulls (`raw`). It preserves the truth of the formulas of the
list and their least witnesses at the levels less than `ξ`, and the least witnesses at `ξ` for the formulas of the next step. -/
structure Lev {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (k : ℕ) (τ ξ ξ' : T) (j J : T → T)
    (u : Ix N τ ξ → T → T) : Prop where
  df : Df N J
  raw : ∀ i x, h.hi k i x → J x = u i (j (co (h.hi k i) x))
  lt : ∀ x y, x < y → y < ξ → J x < J y
  into : ∀ x, x < ξ → J x < ξ'
  ext : ∀ x, x < τ → J x = j x
  sat : ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < ξ → ∀ v : Tp T n, v.In (fun z => z < y) →
    (Sl E y v φ ↔ Sl E (J y) (v.map J) φ)
  wit : ∀ ψ ∈ Λ m, ∀ y, y < ξ → ∀ v : Tp T ψ.1, v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → Lw E (J y) (v.map J) ψ.2 (J x)
  top : ∀ ψ ∈ Λ m, Ok (Λ k) ψ.2 → ∀ v : Tp T ψ.1, v.In (fun z => z < ξ) → ∀ x, Lw E ξ v ψ.2 x → Lw E ξ' (v.map J) ψ.2 (J x)

end

end Interna
