import Puente.Conservacion

/-!
# Rayless graphs on well-ordered sets inside a model of ZFC: definitions

`N` is a model of ZFC, possibly ill founded. `V`, `K`, `S`, `T` are small types of `N` in the sense of `Puente.Tipos`
(sets of the model), and `Fn N V Prop` is the type of the subsets of `V` that belong to the model. Order types are never
formed: two well-ordered sets are compared by strictly increasing maps of the model.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable (N : Type) [SetModel N] {V W K S T : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  [Cod N W] [Small N W] [LinearOrder W] [IWO N W]

/-- All of `V`. -/
def full (V : Type) [Cod N V] : Fn N V Prop := ⟨fun _ => True, by fun_prop⟩

variable {N}

/-- The intersection of two subsets. -/
def cap (X Y : Fn N V Prop) : Fn N V Prop := ⟨fun x => X x ∧ Y x, by fun_prop⟩
/-- The difference of two subsets. -/
def sdif (X Y : Fn N V Prop) : Fn N V Prop := ⟨fun x => X x ∧ ¬ Y x, by fun_prop⟩
/-- The part of `X` in the interval `[a, b)`. -/
def ico (X : Fn N V Prop) (a b : V) : Fn N V Prop := ⟨fun x => X x ∧ a ≤ x ∧ x < b, by fun_prop⟩
/-- The section of a subset of `K × V` at `i`. -/
def sect [Cod N K] [Small N K] (A : Fn N (K × V) Prop) (i : K) : Fn N V Prop := ⟨fun x => A (i, x), by fun_prop⟩

/-- `X` is mapped into `Y` by a map of the model that is strictly increasing on `X`: the order type of `X` is at most the
order type of `Y`. -/
def Into (X : Fn N V Prop) (Y : Fn N W Prop) : Prop :=
  ∃ f : Fn N V W, (∀ x, X x → Y (f x)) ∧ ∀ x y, X x → X y → x < y → f x < f y

/-- `X` is nonempty and has no last element: its order type is a nonzero limit ordinal. -/
def Lim (X : Fn N V Prop) : Prop := (∃ x, X x) ∧ ∀ x, X x → ∃ y, X y ∧ x < y

/-- The order type of `X` is a power of `ω` with a positive exponent: for each partition into two parts one of the parts
has the order type of `X`. -/
def Ind (X : Fn N V Prop) : Prop := Lim X ∧ ∀ Y : Fn N V Prop, Into X (cap X Y) ∨ Into X (sdif X Y)

/-- `Z` is a convex part of `X`. -/
def Cvx (X Z : Fn N V Prop) : Prop :=
  (∀ x, Z x → X x) ∧ ∀ x y z, Z x → Z z → X y → x ≤ y → y ≤ z → Z y

/-! ## Graphs and normal orders -/

/-- The graph `g` has no one-way infinite path in the model. -/
def RayFree (g : Fn N (V × V) Prop) : Prop :=
  ¬ ∃ f : Fn N (Om N) V, Function.Injective f ∧ ∀ n, g (f n, f (Om.succ n))

/-- A normal order: a strict partial order with finite linearly ordered sets of predecessors and without infinite
increasing sequences. -/
structure NO (r : Fn N (V × V) Prop) : Prop where
  irrefl : ∀ a, ¬ r (a, a)
  trans : ∀ {a b c}, r (a, b) → r (b, c) → r (a, c)
  fin : ∀ a, Fnt N (fun b => r (b, a))
  chain : ∀ {a b c}, r (b, a) → r (c, a) → b = c ∨ r (b, c) ∨ r (c, b)
  wf : ¬ ∃ f : Fn N (Om N) V, ∀ n, r (f n, f (Om.succ n))

/-- `Y` is an antichain of `r`. -/
def Anti (r : Fn N (V × V) Prop) (Y : Fn N V Prop) : Prop := ∀ a b, Y a → Y b → ¬ r (a, b)

/-- `X` contains an antichain of the order type of `X`. -/
def Good (r : Fn N (V × V) Prop) (X : Fn N V Prop) : Prop :=
  ∃ Y : Fn N V Prop, (∀ x, Y x → X x) ∧ Anti r Y ∧ Into X Y

end

/-! ## Regular successor cardinals -/

/-- `K` is the successor cardinal of the infinite set `T`, as a well-ordered set: every initial segment of `K` is an image
of `T`, and every map from `T` to `K` is bounded. -/
structure Reg (N : Type) [SetModel N] (T K : Type) [Cod N T] [Small N T] [Cod N K] [Small N K] [LinearOrder K] [IWO N K] :
    Prop where
  ne : Nonempty K
  sq : Sq N T
  inf : Emb N (Om N) T
  cov : ∀ b : K, ∃ e : Fn N T K, ∀ c, c ≤ b → ∃ x, e x = c
  bdd : ∀ f : T → K, Df N f → ∃ b, ∀ x, f x < b

/-- Every unbounded subset of `K` contains a copy of `K`, and `K` has no last element. This holds for `ω` and for the
successor cardinals. -/
structure Reix (N : Type) [SetModel N] (K : Type) [Cod N K] [Small N K] [LinearOrder K] [IWO N K] : Prop where
  ne : Nonempty K
  gt : ∀ k : K, ∃ k', k < k'
  sub : ∀ U : Fn N K Prop, (∀ k, ∃ k', k ≤ k' ∧ U k') → ∃ f : Fn N K K, (∀ k, U (f k)) ∧ StrictMono f

/-! ## The hierarchy of powers -/

/-- `L (σ, X)` says that the order type of `X` is at least `K ^ (1 + σ)`: `X` contains a copy of `K`, and for each `ζ < σ`
there is an increasing sequence of length `K` of cuts such that `L (ζ, ·)` holds between any two of the cuts. -/
def Esc {N : Type} [SetModel N] {V S : Type} (K : Type) [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
    [Cod N S] [Small N S] [LinearOrder S] [IWO N S] [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
    (L : Fn N (S × Fn N V Prop) Prop) : Prop :=
  ∀ σ X, L (σ, X) ↔ Into (full N K) X ∧ ∀ ζ, ζ < σ →
    ∃ c : Fn N K V, StrictMono c ∧ ∀ k k', k < k' → L (ζ, ico X (c k) (c k'))

/-! ## Partition relations, free sequences, finite partial functions -/

section
variable (N : Type) [SetModel N] (T K : Type) [Cod N T] [Small N T] [Cod N K] [Small N K] [LinearOrder K]

variable {T} in
/-- There is a bijection of the model between the subsets `s` and `t`. -/
def Eqn (s t : Fn N T Prop) : Prop :=
  ∃ f : Fn N T T, (∀ x, s x → t (f x)) ∧ (∀ x y, s x → s y → f x = f y → x = y) ∧ ∀ y, t y → ∃ x, s x ∧ f x = y

/-- The partition relation `T → (ω)^{<ω}₂` for a set `T` of the model: for each set `C` of finite subsets there is an
infinite `H` such that for finite subsets of `H` membership in `C` depends only on the size. -/
def Erd : Prop :=
  ∀ C : Fn N (Fn N T Prop) Prop, ∃ H : Fn N T Prop, ¬ Fnt N H ∧
    ∀ s t : Fn N T Prop, (∀ x, s x → H x) → (∀ x, t x → H x) → Fnt N s → Fnt N t → Eqn N s t → (C s ↔ C t)

/-- Free sequences: for every assignment of a sequence `F (s, ·)` of elements of `K` to the finite subsets `s` of `K` there is
an increasing sequence `z` such that `z n` does not occur in `F (s, ·)` for the finite sets `s` of later terms. -/
def Free : Prop :=
  ∀ F : Fn N (Fn N K Prop × Om N) K, ∃ z : Fn N (Om N) K, StrictMono z ∧
    ∀ (n : Om N) (s : Fn N K Prop), Fnt N s → (∀ x, s x → ∃ m, n < m ∧ x = z m) → ∀ k, F (s, k) ≠ z n

/-- The finite partial functions from `T` to two values, given by the set where the value is one and the set where the value is
zero. -/
abbrev Coh : Type :=
  {p : Fn N T Prop × Fn N T Prop // (Fnt N p.1 ∧ Fnt N p.2) ∧ ∀ x, ¬ (p.1 x ∧ p.2 x)}

instance : Fact (Df N (fun p : Fn N T Prop × Fn N T Prop => (Fnt N p.1 ∧ Fnt N p.2) ∧ ∀ x, ¬ (p.1 x ∧ p.2 x))) :=
  ⟨by fun_prop⟩

/-- Extension of finite partial functions: `q ≤ p` if `q` extends `p`. -/
instance : Preorder (Coh N T) where
  le q p := (∀ x, p.1.1 x → q.1.1 x) ∧ ∀ x, p.1.2 x → q.1.2 x
  le_refl _ := ⟨fun _ h => h, fun _ h => h⟩
  le_trans _ _ _ h1 h2 := ⟨fun x h => h1.1 x (h2.1 x h), fun x h => h1.2 x (h2.2 x h)⟩

instance : DfOrder N (Coh N T) where
  le' := by
    change Df N (fun z : Coh N T × Coh N T => (∀ x, z.2.1.1 x → z.1.1.1 x) ∧ ∀ x, z.2.1.2 x → z.1.1.2 x)
    fun_prop

variable {N T} in
theorem coh_le {p q : Coh N T} : q ≤ p ↔ (∀ x, p.1.1 x → q.1.1 x) ∧ ∀ x, p.1.2 x → q.1.2 x := Iff.rfl

/-- Martin's axiom for families of dense sets of finite partial functions on `T` that are indexed by `T`. -/
def MAC : Prop :=
  ∀ D : Fn N (T × Coh N T) Prop, (∀ t p, ∃ q, q ≤ p ∧ D (t, q)) →
    ∃ φ : Fn N T Prop, ∀ t, ∃ q : Coh N T, D (t, q) ∧ (∀ x, q.1.1 x → φ x) ∧ ∀ x, q.1.2 x → ¬ φ x

end
end Interna
