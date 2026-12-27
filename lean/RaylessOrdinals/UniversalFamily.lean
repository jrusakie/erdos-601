import RaylessOrdinals.EvasionSufficient
import RaylessOrdinals.Closure

/-!
# Universal families

A universal family at `κ` attaches finite sequences to the finite subsets of `κ`, with well-founded
initial segments, such that every predictor `g` has an index `i` for which no sequence attached to
a set containing `i` evades `g`. With such a family, finite set mappings give rayless graphs
(`UniversalFamily.exists_graph`) and predictable ordinals (`UniversalFamily.predictable`).

If `κ` is regular and uncountable and `κ ^ x ≤ κ` for `x < κ`, then there is a universal family at
`κ` (`universalFamily_of_power_le`): the points below `κ` enumerate all functions from the finite
sequences below some `β < κ` to `β`, and the sequence of a finite set consists of its size and of
the values of these functions, taken in the order of the bounds `β`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-- Finite sequences attached to the finite subsets of `κ`, with well-founded initial segments, such
that for every predictor `g` there is a point `i` for which no sequence attached to a set
containing `i` evades `g`. -/
def UniversalFamily (κ : Cardinal.{u}) : Prop :=
  ∃ W : Finset (Ix κ) → List (Ix κ),
    (¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ H, List.ofFn (fun i : Fin n => f i) <+: W H) ∧
    ∀ g : List (Ix κ) → Ix κ, ∃ i, ∀ H, i ∈ H → ¬ Evades g (W H)

variable {κ : Cardinal.{u}}

/-- Sequences attached to the points of a well-ordered set by a universal family and a map to the
finite subsets of `κ`. -/
theorem UniversalFamily.exists_sequences (h : UniversalFamily κ) {V : Type u}
    (F : V → Finset (Ix κ)) :
    ∃ w : V → List (Ix κ),
      (¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ y, List.ofFn (fun i : Fin n => f i) <+: w y) ∧
      ∀ g : List (Ix κ) → Ix κ, ∃ i, ∀ y, Evades g (w y) → i ∉ F y := by
  obtain ⟨W, branch, hW⟩ := h
  refine ⟨fun y => W (F y), fun ⟨f, hf⟩ => branch ⟨f, fun n => ?_⟩, fun g => ?_⟩
  · obtain ⟨y, hy⟩ := hf n
    exact ⟨F y, hy⟩
  · obtain ⟨i, hi⟩ := hW g
    exact ⟨i, fun y hy mem => hi _ mem hy⟩

/-- With a universal family, every map from a set of size at most `κ` to the finite subsets of `κ`
has a rayless graph all of whose independent sets omit a label. -/
theorem UniversalFamily.exists_graph (h : UniversalFamily κ) (hκ : ℵ₀ ≤ κ) {V : Type u}
    (hV : #V ≤ κ) (F : V → Finset (Ix κ)) :
    ∃ G : SimpleGraph V, Rayless G ∧ ∀ A : Set V, G.IsIndepSet A → ∃ i, ∀ x ∈ A, i ∉ F x := by
  obtain ⟨w, branch, hw⟩ := h.exists_sequences F
  obtain ⟨G, hG, hind⟩ := exists_graph_of_sequences hκ hV w branch
  refine ⟨G, hG, fun A hA => ?_⟩
  obtain ⟨g, hg⟩ := hind A hA
  obtain ⟨i, hi⟩ := hw g
  exact ⟨i, fun x hx => hi x (hg x hx)⟩

/-- With a universal family, every ordinal with a finite set mapping is predictable. -/
theorem UniversalFamily.predictable (h : UniversalFamily κ) {b : Ordinal.{u}}
    (hF : SetMapping κ b) : Predictable κ b := by
  obtain ⟨F, hF⟩ := hF
  obtain ⟨w, branch, hw⟩ := h.exists_sequences F
  refine ⟨w, branch, fun g => ?_⟩
  obtain ⟨i, hi⟩ := hw g
  exact (SetTypes.type_le_of_strictMono (fun y : {y | Evades g (w y)} => (y : b.ToType))
    (fun _ _ hxy => hxy) fun y => hi y y.2).trans_lt (hF i)

/-- The converse holds without a universal family: the sets of the terms of the sequences form a
finite set mapping. -/
theorem Predictable.setMapping {b : Ordinal.{u}} (h : Predictable κ b) : SetMapping κ b := by
  classical
  obtain ⟨w, -, small⟩ := h
  refine ⟨fun y => (w y).toFinset, fun i => lt_of_le_of_lt ?_ (small fun _ => i)⟩
  refine SetTypes.type_le_of_strictMono
    (fun y : {y | i ∉ (w y).toFinset} => (y : b.ToType)) (fun _ _ hxy => hxy) ?_
  rintro ⟨y, hy⟩ u a pre rfl
  exact hy (List.mem_toFinset.2 (pre.subset (by simp)))

namespace UniversalFamily

variable {K : Type u}

/-- The sequence that is obtained from `s` by adding the values of the functions `φ j` one after the
other, for the elements `j` of a list. -/
def extend (φ : K → List K → K) : List K → List K → List K
  | s, [] => s
  | s, j :: l => extend φ (s ++ [φ j s]) l

variable {φ : K → List K → K}

theorem prefix_extend (l s : List K) : s <+: extend φ s l := by
  induction l generalizing s with
  | nil => exact List.prefix_rfl
  | cons j l ih => exact (List.prefix_append _ _).trans (ih _)

theorem length_extend (l s : List K) : (extend φ s l).length = s.length + l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [extend, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

/-- Let `c j` be bounds for the values of the functions `φ j`, and let `l` be a list on which `c`
does not decrease. If `j` belongs to `l`, then a value of `φ j` at a sequence with entries less than
`c j` is added at some place. -/
theorem exists_step [LinearOrder K] {c : K → K} (hφ : ∀ j s, φ j s < c j) {j : K} (l s : List K)
    (hl : l.Pairwise fun a b => c a ≤ c b) (hs : ∀ a ∈ l, ∀ x ∈ s, x < c a) (hj : j ∈ l) :
    ∃ t, (∀ x ∈ t, x < c j) ∧ t ++ [φ j t] <+: extend φ s l := by
  induction l generalizing s with
  | nil => simp at hj
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨s, hs j List.mem_cons_self, prefix_extend _ _⟩
    · refine ih _ h2 (fun d hd x hx => ?_) hj
      rcases List.mem_append.1 hx with hx | hx
      · exact hs d (List.mem_cons_of_mem _ hd) x hx
      · rw [List.mem_singleton.1 hx]
        exact (hφ a s).trans_le (h1 d hd)

end UniversalFamily

open UniversalFamily in
/-- If `κ` is regular and uncountable and `κ ^ x ≤ κ` for `x < κ`, then there is a universal family
at `κ`. -/
theorem universalFamily_of_power_le (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) : UniversalFamily κ := by
  classical
  have : Infinite (Ix κ) := by rw [infinite_iff, mk_ord_toType]; exact hunc.le
  let num : ℕ ↪ Ix κ := Infinite.natEmbedding _
  obtain ⟨base, hbase⟩ := Closure.exists_strict_bound hκ (s := range num)
    ((countable_range num).le_aleph0.trans_lt hunc)
  have hnum : ∀ n, num n < base := fun n => hbase _ ⟨n, rfl⟩
  obtain ⟨dup⟩ : Nonempty (Ix κ ≃ Ix κ × Ix κ) := by
    rw [← Cardinal.eq, mk_prod, Cardinal.lift_id, mk_ord_toType, mul_eq_self hunc.le]
  -- the functions on the finite sequences of points below `β`
  have ex : ∀ β : Ix κ, ∃ table : Ix κ → List (Iio β) → Ix κ, Function.Surjective table := by
    intro β
    have le : #(List (Iio β) → Ix κ) ≤ #(Ix κ) := by
      rw [← Cardinal.power_def, mk_ord_toType]
      exact hpow _ (Closure.mk_list_Iio_lt hunc β)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
    have : Nonempty (List (Iio β) → Ix κ) := ⟨fun _ => β⟩
    exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
  choose table cover using ex
  let c : Ix κ → Ix κ := fun j => max base (dup j).1
  let val : Ix κ → List (Ix κ) → Ix κ := fun j s =>
    if h : ∀ x ∈ s, x < (dup j).1 then table (dup j).1 (dup j).2 (s.attachWith _ h) else base
  let φ : Ix κ → List (Ix κ) → Ix κ := fun j s => if val j s < c j then val j s else num 0
  have hφ : ∀ j s, φ j s < c j := by
    intro j s
    simp only [φ]
    split
    · assumption
    · exact (hnum 0).trans_le (le_max_left _ _)
  have hsort : ∀ H : Finset (Ix κ), ∃ l : List (Ix κ),
      (∀ j ∈ H, j ∈ l) ∧ l.Pairwise fun a b => c a ≤ c b := by
    intro H
    refine ⟨H.toList.mergeSort fun a b => decide (c a ≤ c b), by simp, ?_⟩
    simpa using List.pairwise_mergeSort (le := fun a b => decide (c a ≤ c b))
      (fun a b d => by simpa using le_trans) (fun a b => by simpa using le_total _ _) H.toList
  choose srt hmem hpw using hsort
  refine ⟨fun H => extend φ [num (srt H).length] (srt H), ?_, fun g => ?_⟩
  · -- the first term determines the length
    rintro ⟨f, hf⟩
    have first : ∀ n, ∃ H, f 0 = num (srt H).length ∧ n ≤ (srt H).length := by
      intro n
      obtain ⟨H, hH⟩ := hf (n + 1)
      refine ⟨H, ?_, ?_⟩
      · have h0 : [f 0] <+: extend φ [num (srt H).length] (srt H) := by
          refine List.IsPrefix.trans ?_ hH
          rw [List.ofFn_succ]
          exact ⟨_, rfl⟩
        have := (List.prefix_of_prefix_length_le h0 (prefix_extend (srt H) _)
          (by simp)).eq_of_length (by simp)
        exact List.singleton_inj.1 this
      · have := hH.length_le
        rw [List.length_ofFn, length_extend, List.length_singleton] at this
        omega
    obtain ⟨H, h1, -⟩ := first 0
    obtain ⟨H', h2, h3⟩ := first ((srt H).length + 1)
    have := num.injective (h1.symm.trans h2)
    omega
  · obtain ⟨β, hβ, closed⟩ := Closure.exists_closed_list hκ hunc g base
    obtain ⟨a, ha⟩ := cover β fun s => g (s.map Subtype.val)
    refine ⟨dup.symm (β, a), fun H hH hev => ?_⟩
    have hc : c (dup.symm (β, a)) = β := by simp [c, hβ.le]
    have value : ∀ s, (∀ x ∈ s, x < β) → φ (dup.symm (β, a)) s = g s := by
      intro s hs
      have lookup : ∀ q : Ix κ × Ix κ, q = (β, a) → ∀ h : ∀ x ∈ s, x < q.1,
          table q.1 q.2 (s.attachWith _ h) = g s := by
        rintro q rfl h
        rw [ha]
        exact congrArg g (List.attachWith_map_subtype_val h)
      have hval : val (dup.symm (β, a)) s = g s := by
        have h : ∀ x ∈ s, x < (dup (dup.symm (β, a))).1 := by simpa using hs
        simp only [val]
        rw [dite_eq_left h]
        exact lookup _ (by simp) h
      simp only [φ, hval, hc, closed s hs, ite_true]
    obtain ⟨t, ht, pre⟩ := exists_step hφ (srt H) [num (srt H).length] (hpw H)
      (fun j _ x hx => by
        rw [List.mem_singleton.1 hx]
        exact (hnum _).trans_le (le_max_left _ _)) (hmem H _ hH)
    rw [hc] at ht
    exact hev t _ pre (value t ht).symm

/-- If `κ ^ x ≤ κ` for `x < κ`, every map from a set of size at most `κ` to the finite subsets of
`κ` has a rayless graph all of whose independent sets omit a label. -/
theorem exists_graph (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {V : Type u} (hV : #V ≤ κ)
    (F : V → Finset (Ix κ)) :
    ∃ G : SimpleGraph V, Rayless G ∧ ∀ A : Set V, G.IsIndepSet A → ∃ i, ∀ x ∈ A, i ∉ F x :=
  (universalFamily_of_power_le hκ hunc hpow).exists_graph hunc.le hV F

/-- A finite set mapping gives a negative relation. -/
theorem SetMapping.negative (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) {β : Ordinal.{u}} (hβ : β.card ≤ κ)
    (h : SetMapping κ β) : ¬ HasPathOrIndepSetOfType β :=
  not_positive_of_predictable hunc.le hβ ((universalFamily_of_power_le hκ hunc hpow).predictable h)

end RaylessOrdinals
