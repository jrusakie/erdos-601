import RaylessOrdinals.Forest
import RaylessOrdinals.Sums
import RaylessOrdinals.GraphAux

/-!
# From finite set mappings to rayless graphs

Let `κ` be regular and uncountable with `κ ^ x ≤ κ` for `x < κ`. The words of
`RaylessOrdinals.GraphAux` define a normal order on a set of size at most `κ`. Its comparability
graph is rayless, and the words of an independent set form a thin set. So every independent set
omits a label (`exists_graph`). For a finite set mapping on `β` this gives a graph that refutes the
positive relation for `β` (`SetMapping.negative`).
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace WordCode

variable {K : Type u} {V : Type v}

/-- The order given by words `w` and colours `c`: the point `x` is below `y` if the word of `y`
extends the word of `x` by a first new pair of colour `c x`. -/
def below (w : V → Word K) (c : V → K) (x y : V) : Prop :=
  ∃ (t : Word K) (d : ℕ), w y = t ++ (d, c x) :: w x

/-- The rank of the newest pair of a word, and infinity for the empty word. -/
def lastRank : Word K → ℕ∞
  | [] => ⊤
  | a :: _ => (a.1 : ℕ∞)

variable {w : V → Word K} {c : V → K}

theorem below.length_lt {x y : V} (h : below w c x y) : (w x).length < (w y).length := by
  obtain ⟨t, d, eq⟩ := h
  rw [eq, List.length_append, List.length_cons]
  omega

theorem below.lastRank_lt (hw : ∀ x, Desc (w x)) {x y : V} (h : below w c x y) :
    lastRank (w y) < lastRank (w x) := by
  obtain ⟨t, d, eq⟩ := h
  have dy := hw y
  rw [eq] at dy ⊢
  obtain ⟨-, d2, d3⟩ := List.pairwise_append.mp dy
  have low : lastRank ((d, c x) :: w x) < lastRank (w x) := by
    cases h : w x with
    | nil => exact ENat.natCast_lt_top d
    | cons a l =>
      rw [h] at d2
      exact ENat.natCast_lt_natCast.mpr ((List.pairwise_cons.mp d2).1 a List.mem_cons_self)
  cases t with
  | nil => exact low
  | cons a t =>
    refine lt_trans ?_ low
    exact ENat.natCast_lt_natCast.mpr (d3 a List.mem_cons_self (d, c x) List.mem_cons_self)

/-- Two points below a third one are equal or comparable, provided that the colours of distinct
points are distinct. -/
theorem below.trichotomy (hc : Function.Injective c) {x y z : V} (hx : below w c x z)
    (hy : below w c y z) : x = y ∨ below w c x y ∨ below w c y x := by
  obtain ⟨t, d, e⟩ := hx
  obtain ⟨u, d', e'⟩ := hy
  rcases List.append_eq_append_iff.mp (e.symm.trans e') with ⟨a, -, hb⟩ | ⟨a, -, hb⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hb
      exact Or.inl (hc hb.1.2)
    | cons b a =>
      rw [List.cons_append, List.cons.injEq] at hb
      exact Or.inr (Or.inr ⟨a, d', hb.2⟩)
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hb
      exact Or.inl (hc hb.1.2.symm)
    | cons b a =>
      rw [List.cons_append, List.cons.injEq] at hb
      exact Or.inr (Or.inl ⟨a, d, hb.2⟩)

/-- Decreasing words and distinct colours give a normal order of its comparability graph. -/
theorem normalOrder_below (hw : ∀ x, Desc (w x)) (hc : Function.Injective c) :
    NormalOrder (compGraph (below w c)) (below w c) where
  irrefl _ h := lt_irrefl _ h.length_lt
  trans := by
    rintro x y z ⟨t, d, e⟩ ⟨u, d', e'⟩
    exact ⟨u ++ (d', c y) :: t, d, by rw [e', e]; simp⟩
  finite_below a := by
    refine Set.Finite.of_finite_image (f := fun b => (w b).length)
      ((Set.finite_Iio (w a).length).subset ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact below.length_lt hb
    · intro x hx y hy eq
      rcases below.trichotomy hc hx hy with h | h | h
      · exact h
      · exact (h.length_lt.ne eq).elim
      · exact (h.length_lt.ne' eq).elim
  chain_below hx hy := below.trichotomy hc hx hy
  adj h := h.2
  no_chain := by
    rintro ⟨f, hf⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := ℕ∞))).false
      ⟨fun n => lastRank (w (f n)), fun n => (hf n).lastRank_lt hw⟩

/-- The words of an independent set of the comparability graph form a thin set. -/
theorem thin_image {A : Set V} (hA : (compGraph (below w c)).IsIndepSet A) : Thin (w '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c x, ?_⟩
  rintro t d ⟨y, hy, eq⟩
  have h : below w c x y := ⟨t, d, eq⟩
  have ne : x ≠ y := by
    rintro rfl
    exact lt_irrefl _ h.length_lt
  exact hA hx hy ne ⟨ne, Or.inl h⟩

end WordCode

/-- If `κ ^ x ≤ κ` for `x < κ`, every map from a set of size at most `κ` to the finite subsets of
`κ` has a rayless graph all of whose independent sets omit a label. -/
theorem exists_graph {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {V : Type u} (hV : #V ≤ κ)
    (F : V → Finset (Ix κ)) :
    ∃ G : SimpleGraph V, Rayless G ∧ ∀ A : Set V, G.IsIndepSet A → ∃ i, ∀ x ∈ A, i ∉ F x := by
  obtain ⟨w, desc, avoid⟩ := WordCode.exists_words hκ hunc hpow F
  obtain ⟨c⟩ := (Cardinal.le_def V (Ix κ)).mp (by rwa [Cardinal.mk_ord_toType])
  refine ⟨compGraph (WordCode.below w c),
    (WordCode.normalOrder_below desc c.injective).rayless, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := avoid _ (WordCode.thin_image hA)
  exact ⟨i, fun x hx mem => hi x mem (mem_image_of_mem w hx)⟩

/-- A finite set mapping gives a negative relation. -/
theorem SetMapping.negative {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {β : Ordinal.{u}} (hβ : β.card ≤ κ)
    (h : SetMapping κ β) : ¬ HasPathOrIndepSetOfType β := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, ray, ind⟩ := exists_graph hκ hunc hpow (V := β.ToType) (by simpa using hβ) F
  intro pos
  rcases pos G with path | ⟨s, hs, type_s⟩
  · exact ray path
  obtain ⟨i, hi⟩ := ind s hs
  have le : typeLT s ≤ typeLT {x | i ∉ F x} :=
    Ordinal.type_le_iff'.mpr ⟨⟨Set.embeddingOfSubset _ _ hi, Iff.rfl⟩⟩
  exact ((type_s.symm.le.trans le).trans_lt (hF i)).false

end RaylessOrdinals
