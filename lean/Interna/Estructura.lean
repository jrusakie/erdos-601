import Interna.Escala

/-!
# The structure of sets of indecomposable type

A set `X` of type `ω ^ δ` that contains a copy of `K` is divided into blocks of type exactly `K ^ (1 + η)`, and the number of blocks
is smaller than `K`.

Let `η` be the exact exponent of `X`. An element `d` of `X` begins a block if `L (η, X ∩ [a, d))` holds for all `a < d` in `X`, and
the block of `d` consists of the elements `x ≥ d` of `X` such that `L (η, X ∩ [d, x))` fails. Every `x` in `X` belongs to the block of
the least `a` in `X` for which `L (η, X ∩ [a, x))` fails.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Estructura

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]

@[fun_prop] theorem df_ico {γ : Type} [Cod N γ] {X : γ → Fn N V Prop} {a b : γ → V} (hX : Df N X) (ha : Df N a)
    (hb : Df N b) : Df N (fun c => ico (X c) (a c) (b c)) :=
  Df.lam (h := fun c x => X c x ∧ a c ≤ x ∧ x < b c) (by fun_prop) _

/-- The first elements of the blocks of exponent `η`. -/
def heads (L : Fn N (S × Fn N V Prop) Prop) (η : S) (X : Fn N V Prop) : Fn N V Prop :=
  ⟨fun d => X d ∧ ∀ a, X a → a < d → L (η, ico X a d), by fun_prop⟩

/-- The relation "`x` is in the block of `d`". -/
def block (L : Fn N (S × Fn N V Prop) Prop) (η : S) (X : Fn N V Prop) : Fn N (V × V) Prop :=
  ⟨fun z => X z.2 ∧ z.1 ≤ z.2 ∧ ¬ L (η, ico X z.1 z.2), by fun_prop⟩

variable {L : Fn N (S × Fn N V Prop) Prop} {η : S} {X : Fn N V Prop}

/-- The relation `L` is preserved by larger sets. -/
theorem up (hK : Reix N K) (h : Esc K L) {Y Z : Fn N V Prop} (hY : L (η, Y)) (hYZ : ∀ x, Y x → Z x) : L (η, Z) :=
  h.mono hK (Into.of_sub hYZ) hY

/-- An empty interval does not satisfy `L`. -/
theorem not_ico_self (hK : Reix N K) (h : Esc K L) (x : V) : ¬ L (η, ico X x x) := fun hx => by
  obtain ⟨⟨f, hf, _⟩, _⟩ := (h _ _).1 hx
  obtain ⟨k⟩ := hK.ne
  have := hf k trivial
  exact absurd this.2.2 (not_lt.2 this.2.1)

/-- Every element of `X` is in a block. -/
theorem exists_head (hK : Reix N K) (h : Esc K L) {x : V} (hx : X x) :
    ∃ d, heads L η X d ∧ block L η X (d, x) := by
  obtain ⟨e, ⟨he, hex, hn⟩, hmin⟩ := IWO.min (M := N) (p := fun a => X a ∧ a ≤ x ∧ ¬ L (η, ico X a x)) (by fun_prop)
    ⟨x, hx, le_rfl, not_ico_self hK h x⟩
  refine ⟨e, ⟨he, fun a ha hae => ?_⟩, hx, hex, hn⟩
  have h1 : L (η, ico X a x) := by
    by_contra h1
    exact absurd (hmin a ⟨ha, hae.le.trans hex, h1⟩) (not_le.2 hae)
  rcases h.split hK h1 ⟨fun y => y < e, by fun_prop⟩ with h2 | h2
  · exact up hK h h2 fun y hy => ⟨hy.1.1, hy.1.2.1, hy.2⟩
  · exact (hn (up hK h h2 fun y hy => ⟨hy.1.1, not_lt.1 hy.2, hy.1.2.2⟩)).elim

/-- The blocks of smaller elements are to the left. -/
theorem block_lt (hK : Reix N K) (h : Esc K L) {d d' x x' : V} (hd : X d) (hd' : heads L η X d') (hdd : d < d')
    (hx : block L η X (d, x)) (hx' : block L η X (d', x')) : x < x' := by
  by_contra hc
  have hle : d' ≤ x := hx'.2.1.trans (not_lt.1 hc)
  exact hx.2.2 (up hK h (hd'.2 d hd hdd) fun y hy => ⟨hy.1, hy.2.1, lt_of_lt_of_le hy.2.2 hle⟩)

/-- A proper initial segment of a block does not satisfy `L`. -/
theorem not_seg (hK : Reix N K) (h : Esc K L) {d x : V} (hx : block L η X (d, x)) :
    ¬ L (η, ⟨fun y => sect (block L η X) d y ∧ y < x, by fun_prop⟩) := fun hc =>
  hx.2.2 (up hK h hc fun _ hy => ⟨hy.1.1, hy.1.2.1, hy.2⟩)

/-- A set of indecomposable type is mapped into each of its tails. -/
theorem into_tail (hX : Ind X) {d : V} (hd : X d) : Into X ⟨fun x => X x ∧ d ≤ x, by fun_prop⟩ := by
  rcases hX.2 ⟨fun x => x < d, by fun_prop⟩ with h1 | h1
  · exact (Into.not_seg hd h1).elim
  · exact h1.trans (Into.of_sub fun x hx => ⟨hx.1, not_lt.1 hx.2⟩)

/-- The blocks satisfy `L`. -/
theorem block_big (hK : Reix N K) (h : Esc K L) (hX : Ind X) (hη : L (η, X)) {d : V} (hd : X d) :
    L (η, sect (block L η X) d) := by
  by_cases hc : ∃ x, X x ∧ d ≤ x ∧ L (η, ico X d x)
  · obtain ⟨x, ⟨_, _, hx⟩, hmin⟩ := IWO.min (M := N) (p := fun x => X x ∧ d ≤ x ∧ L (η, ico X d x)) (by fun_prop) hc
    refine up hK h hx fun y hy => ⟨hy.1, hy.2.1, fun h1 => ?_⟩
    exact absurd (hmin y ⟨hy.1, hy.2.1, h1⟩) (not_le.2 hy.2.2)
  · refine up hK h (h.mono hK (into_tail hX hd) hη) fun y hy => ⟨hy.1, hy.2, fun h1 => ?_⟩
    exact hc ⟨y, hy.1, hy.2, h1⟩

/-- There is only one block, or there is no last block. -/
theorem heads_type (hK : Reix N K) (h : Esc K L) (hX : Ind X) :
    (∃ d, ∀ x, heads L η X x ↔ x = d) ∨ Lim (heads L η X) := by
  by_cases hl : ∀ d, heads L η X d → ∃ d', heads L η X d' ∧ d < d'
  · obtain ⟨x, hx⟩ := hX.1.1
    obtain ⟨d, hd, _⟩ := exists_head (η := η) hK h hx
    exact Or.inr ⟨⟨d, hd⟩, hl⟩
  · push Not at hl
    obtain ⟨d, hd, hlast⟩ := hl
    refine Or.inl ⟨d, fun x => ⟨fun hx => ?_, fun e => e ▸ hd⟩⟩
    refine (hlast x hx).eq_or_lt.resolve_right fun hxd => ?_
    -- the tail that begins at `d` is one block
    have htail : ∀ y, X y → d ≤ y → block L η X (d, y) := fun y hy hdy => by
      obtain ⟨e, he, hey⟩ := exists_head (η := η) hK h hy
      rcases (hlast e he).eq_or_lt with rfl | hed
      · exact hey
      · exact (lt_irrefl _ ((block_lt hK h he.1 hd hed hey ⟨hd.1, le_rfl, not_ico_self hK h d⟩).trans_le hdy)).elim
    obtain ⟨f, hf, hf'⟩ := into_tail hX hd.1
    have h1 := htail (f d) (hf d hd.1).1 (hf d hd.1).2
    have h2 : Into (ico X x d) (ico X d (f d)) := ⟨f, fun y hy => ⟨(hf y hy.1).1, (hf y hy.1).2, hf' y d hy.1 hd.1 hy.2.2⟩,
      fun y z hy hz hyz => hf' y z hy.1 hz.1 hyz⟩
    exact h1.2.2 (h.mono hK h2 (hd.2 x hx.1 hxd))

/-- The set of blocks does not contain a copy of `K`. -/
theorem heads_small (h : Esc K L) (hgt : ∃ τ, η < τ) (hKX : Into (full N K) X)
    (hex : ∀ τ, η < τ → ¬ L (τ, X)) : ¬ Into (full N K) (heads L η X) := by
  rintro ⟨f, hf, hf'⟩
  obtain ⟨τ, hτ, hmin⟩ := IWO.min (M := N) (p := fun τ => η < τ) (by fun_prop) hgt
  refine hex τ hτ ((h τ X).2 ⟨hKX, fun ζ hζ => ⟨f, fun k k' hk => hf' k k' trivial trivial hk, fun k k' hk => ?_⟩⟩)
  have hle : ζ ≤ η := by
    by_contra hc
    exact absurd (hmin ζ (not_le.1 hc)) (not_le.2 hζ)
  exact h.anti hle ((hf k' trivial).2 (f k) (hf k trivial).1 (hf' k k' trivial trivial hk))

/-- A set that has a large intersection with every block has at least the type of `X`. -/
theorem glue (hK : Reix N K) (h : Esc K L) {Y : Fn N V Prop}
    (hY : ∀ d, heads L η X d → L (η, cap Y (sect (block L η X) d))) : Into X Y := by
  -- the maps on the blocks
  have hB : ∀ d, ∃ f : Fn N V V, heads L η X d → (∀ x, block L η X (d, x) → Y (f x) ∧ block L η X (d, f x)) ∧
      ∀ x y, block L η X (d, x) → block L η X (d, y) → x < y → f x < f y := fun d => by
    by_cases hd : heads L η X d
    · rcases Into.cmp (sect (block L η X) d) (cap Y (sect (block L η X) d)) with ⟨f, hf, hf'⟩ | ⟨a, ha, h1⟩
      · exact ⟨f, fun _ => ⟨hf, hf'⟩⟩
      · exact (not_seg hK h ha (h.mono hK h1 (hY d hd))).elim
    · exact ⟨⟨fun x => x, by fun_prop⟩, fun h' => (hd h').elim⟩
  obtain ⟨F, hF, hF'⟩ := choice (M := N) (by fun_prop) hB
  -- the head of the block of an element
  have hH : ∀ x, ∃ d, X x → heads L η X d ∧ block L η X (d, x) := fun x => by
    by_cases hx : X x
    · exact (exists_head (η := η) hK h hx).imp fun d hd _ => hd
    · exact ⟨x, fun h' => (hx h').elim⟩
  obtain ⟨r, hr, hr'⟩ := choice (M := N) (by fun_prop) hH
  refine ⟨⟨fun x => F (r x) x, by fun_prop⟩, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · exact (((hF' _ (hr' x hx).1).1 x (hr' x hx).2)).1
  · have hx1 := hr' x hx
    have hy1 := hr' y hy
    have hx2 := ((hF' _ hx1.1).1 x hx1.2).2
    have hy2 := ((hF' _ hy1.1).1 y hy1.2).2
    change F (r x) x < F (r y) y
    rcases lt_trichotomy (r x) (r y) with h1 | h1 | h1
    · exact block_lt hK h hx1.1.1 hy1.1 h1 hx2 hy2
    · rw [← h1] at hy1 ⊢
      exact (hF' _ hx1.1).2 x y hx1.2 hy1.2 hxy
    · exact (lt_asymm hxy (block_lt hK h hy1.1.1 hx1.1 h1 hy1.2 hx1.2)).elim

end

end Estructura

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {L : Fn N (S × Fn N V Prop) Prop}

/-- Division into blocks. `D` is the set of the first elements of the blocks and `B (d, x)` says that `x` is in the block of
`d`. -/
theorem exists_blocks (hK : Reix N K) (h : Esc K L) (hgt : ∀ σ : S, ∃ τ, σ < τ) (hS : ∃ σ, ¬ L (σ, full N V)) {X : Fn N V Prop}
    (hX : Ind X) (hKX : Into (full N K) X) :
    ∃ (η : S) (D : Fn N V Prop) (B : Fn N (V × V) Prop),
      ((∃ d, ∀ x, D x ↔ x = d) ∨ Lim D) ∧ ¬ Into (full N K) D ∧
      (∀ d, D d → Cvx X (sect B d) ∧ L (η, sect B d)) ∧
      ∀ Y : Fn N V Prop, (∀ d, D d → L (η, cap Y (sect B d))) → Into X Y := by
  obtain ⟨η, hη, hex⟩ := h.exact hK hS hKX
  refine ⟨η, Estructura.heads L η X, Estructura.block L η X, Estructura.heads_type hK h hX,
    Estructura.heads_small h (hgt η) hKX hex, fun d hd => ⟨⟨fun x hx => hx.1, fun x y z hx hz hy hxy hyz => ?_⟩,
      Estructura.block_big hK h hX hη hd.1⟩, fun Y hY => Estructura.glue hK h hY⟩
  refine ⟨hy, hx.2.1.trans hxy, fun h1 => hz.2.2 ?_⟩
  exact Estructura.up hK h h1 fun u hu => ⟨hu.1, hu.2.1, hu.2.2.trans_le hyz⟩

end

end Interna
