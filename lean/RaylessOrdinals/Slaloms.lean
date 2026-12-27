import RaylessOrdinals.UniversalFamily

/-!
# A universal family from slaloms

If `ℵ₁` slaloms capture all functions from `ℕ` to `ℕ`, then there is a universal family at `ℵ₁`
(`universalFamily_of_slaloms`).

The finite part of the proof is `exists_greedy`. For finitely many candidates for the restriction
of a predictor to a finite set there is one word that no true candidate lets evade. Every candidate
comes with a bound for its values on the words of each length, and in each step we use the
remaining candidate with the least bound. Hence no dominating family is needed.

The sequence attached to a finite set `H` of labels consists of the size of `H` and of one block for
each label, in the order of the first coordinates `δ` of the labels. The first letter of a block is
a natural number, which codes the part before the block and determines the length of the block.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A sequence with an initial segment that does not evade `g` does not evade `g`. -/
theorem not_evades_of_prefix {A : Type v} {g : List A → A} {v w : List A} (h : ¬ Evades g v)
    (hvw : v <+: w) : ¬ Evades g w :=
  fun hw => h fun u a hu => hw u a (hu.trans hvw)

namespace Slalom

/-! ### Words of natural numbers -/

/-- The entry of `v` at the place `l` is at most `K l`. -/
def Below (K : ℕ → ℕ) (v : List ℕ) : Prop := ∀ l (h : l < v.length), v[l] ≤ K l

theorem below_concat {K : ℕ → ℕ} {v : List ℕ} {a : ℕ} :
    Below K (v ++ [a]) ↔ Below K v ∧ a ≤ K v.length := by
  constructor
  · intro h
    refine ⟨fun l hl => ?_, ?_⟩
    · have := h l (by simp; omega)
      rwa [List.getElem_append_left hl] at this
    · simpa using h v.length (by simp)
  · rintro ⟨h, ha⟩ l hl
    rcases (Nat.lt_succ_iff.1 (by simpa using hl)).lt_or_eq with h' | rfl
    · simpa [List.getElem_append, h'] using h l h'
    · simpa using ha

/-- The greedy word for a finite set `T` of candidates. The candidate `c` consists of the function
`p c` and the bounds `K c`. The word depends only on the candidates, and it does not evade `G` if
`G` agrees with some candidate on the short words below its bounds. -/
theorem exists_greedy {ι : Type v} (K : ι → ℕ → ℕ) (p : ι → List ℕ → ℕ) (m : ℕ) :
    ∀ (T : Finset ι) (v : List ℕ), T.card ≤ m → (∀ c ∈ T, Below (K c) v) →
      ∃ w : List ℕ, w.length = m ∧ ∀ c ∈ T, ∀ G : List ℕ → ℕ,
        (∀ u : List ℕ, u.length < v.length + m → Below (K c) u →
          G u = p c u ∧ G u ≤ K c u.length) → ¬ Evades G (v ++ w) := by
  classical
  induction m with
  | zero =>
    intro T v hT _
    refine ⟨[], rfl, fun c hc => ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)] at hc
    exact absurd hc (Finset.notMem_empty c)
  | succ m ih =>
    intro T v hT hv
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨List.replicate (m + 1) 0, by simp, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    obtain ⟨q, hq, hmin⟩ := T.exists_min_image (fun c => K c v.length) hne
    let a := min (p q v) (K q v.length)
    obtain ⟨w, hw, h⟩ := ih (T.erase q) (v ++ [a])
      (by rw [Finset.card_erase_of_mem hq]; omega) fun c hc =>
        below_concat.2 ⟨hv c (Finset.mem_of_mem_erase hc),
          (min_le_right _ _).trans (hmin c (Finset.mem_of_mem_erase hc))⟩
    refine ⟨a :: w, by simp [hw], fun c hc G hG => ?_⟩
    rcases eq_or_ne c q with rfl | hcq
    · obtain ⟨h1, h2⟩ := hG v (by omega) (hv c hc)
      refine fun hev => hev v a ⟨w, by simp⟩ ?_
      rw [h1] at h2 ⊢
      exact (min_eq_left h2).symm
    · have := h c (Finset.mem_erase.2 ⟨hcq, hc⟩) G fun u hu hb => hG u (by simp at hu; omega) hb
      simpa using this

/-- Bounds for the values of `G` on the words below these bounds. There are only finitely many such
words of each length. -/
theorem exists_bounds (G : List ℕ → ℕ) : ∃ (K : ℕ → ℕ) (D : ℕ → Finset (List ℕ)),
    ∀ v, Below K v → v ∈ D v.length ∧ G v ≤ K v.length := by
  classical
  let D : ℕ → Finset (List ℕ) := fun n => Nat.rec {[]}
    (fun _ s => (s ×ˢ Finset.range (s.sup G + 1)).image fun q => q.1 ++ [q.2]) n
  have hD : ∀ n, D (n + 1) =
      (D n ×ˢ Finset.range ((D n).sup G + 1)).image fun q => q.1 ++ [q.2] := fun _ => rfl
  refine ⟨fun n => (D n).sup G, D, fun v hv => ?_⟩
  suffices h : v ∈ D v.length from ⟨h, Finset.le_sup h⟩
  induction v using List.reverseRecOn with
  | nil => exact Finset.mem_singleton_self _
  | append_singleton v a ih =>
    obtain ⟨h1, h2⟩ := below_concat.1 hv
    rw [List.length_append, List.length_singleton, hD]
    exact Finset.mem_image.2 ⟨(v, a), Finset.mem_product.2
      ⟨ih h1, Finset.mem_range.2 (Nat.lt_succ_of_le h2)⟩, rfl⟩

/-- Slaloms that capture all functions give words such that every sequence of predictors for
natural numbers is evaded nowhere by the words of one of the slaloms. -/
theorem exists_words {J : Type v} (S : J → ℕ → Finset ℕ) (hS : ∀ i n, (S i n).card ≤ n + 1)
    (hcov : ∀ x : ℕ → ℕ, ∃ i, ∀ n, x n ∈ S i n) :
    ∃ V : J → ℕ → List ℕ, (∀ j n, (V j n).length = n + 1) ∧
      ∀ G : ℕ → List ℕ → ℕ, ∃ j, ∀ n, ¬ Evades (G n) (V j n) := by
  classical
  obtain ⟨d, hd⟩ := exists_surjective_nat ((ℕ →₀ ℕ) × (List ℕ →₀ ℕ))
  have key := fun j n => exists_greedy (fun c => (d c).1) (fun c => (d c).2) (n + 1) (S j n) []
    (hS j n) (fun c _ l hl => absurd hl (Nat.not_lt_zero l))
  choose V hlen hV using key
  refine ⟨V, hlen, fun G => ?_⟩
  have hc : ∀ n, ∃ c, ∀ u : List ℕ, u.length < n + 1 → Below (d c).1 u →
      G n u = (d c).2 u ∧ G n u ≤ (d c).1 u.length := by
    intro n
    obtain ⟨K, D, hK⟩ := exists_bounds (G n)
    obtain ⟨c, hc⟩ := hd (Finsupp.indicator (Finset.range (n + 1)) fun i _ => K i,
      Finsupp.indicator ((Finset.range (n + 1)).biUnion D) fun u _ => G n u)
    have h1 : ∀ i < n + 1, (d c).1 i = K i := fun i hi => by
      rw [hc]
      exact Finsupp.indicator_of_mem (Finset.mem_range.2 hi) _
    refine ⟨c, fun u hu hb => ?_⟩
    obtain ⟨h2, h3⟩ := hK u fun l hl => (hb l hl).trans_eq (h1 l (hl.trans hu))
    refine ⟨?_, h3.trans_eq (h1 _ hu).symm⟩
    have hu' : u ∈ (Finset.range (n + 1)).biUnion D :=
      Finset.mem_biUnion.2 ⟨u.length, Finset.mem_range.2 hu, h2⟩
    rw [hc]
    exact (Finsupp.indicator_of_mem hu' fun u _ => G n u).symm
  choose c hc using hc
  obtain ⟨j, hj⟩ := hcov c
  refine ⟨j, fun n => ?_⟩
  have := hV j n (c n) (hj n) (G n) fun u hu => hc n u (by simpa using hu)
  simpa using this

/-! ### Blocks -/

variable {A : Type v}

/-- A block begins with the letter for a natural number `n`, and `n + 1` letters follow. -/
def Block (ν : ℕ → A) (b : List A) : Prop := ∃ n c, b = ν n :: c ∧ c.length = n + 1

/-- An infinite sequence has an initial segment which is not an initial segment of any sequence
of `k` blocks. -/
theorem exists_not_prefix {ν : ℕ → A} (hν : Function.Injective ν) (k : ℕ) :
    ∀ f : ℕ → A, ∃ N : ℕ, ∀ L : List (List A), L.length = k → (∀ b ∈ L, Block ν b) →
      ¬ List.ofFn (fun i : Fin N => f i) <+: L.flatten := by
  induction k with
  | zero =>
    refine fun f => ⟨1, fun L hL _ h => ?_⟩
    rw [List.length_eq_zero_iff.1 hL] at h
    simp at h
  | succ k ih =>
    intro f
    by_cases h0 : ∃ n, f 0 = ν n
    · obtain ⟨n, hn⟩ := h0
      obtain ⟨N, hN⟩ := ih fun i => f (n + 2 + i)
      refine ⟨n + 2 + N, fun L hL hb h => ?_⟩
      obtain ⟨b, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
      obtain ⟨n', c, rfl, hc⟩ := hb b List.mem_cons_self
      have h1 : f 0 = ν n' := by
        have := h.getElem (i := 0) (by simp)
        simpa using this
      obtain rfl : n = n' := hν (hn.symm.trans h1)
      refine hN L (by simpa using hL) (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) ?_
      have h2 := h.drop (n + 2)
      have h3 : (ν n :: c).length = n + 2 := by simp [hc]
      rw [List.flatten_cons, ← h3, List.drop_left, h3] at h2
      have h4 : List.ofFn (fun i : Fin N => f (n + 2 + i)) =
          (List.ofFn fun i : Fin (n + 2 + N) => f i).drop (n + 2) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rwa [h4]
    · refine ⟨1, fun L hL hb h => h0 ?_⟩
      obtain ⟨b, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
      obtain ⟨n', c, rfl, hc⟩ := hb b List.mem_cons_self
      exact ⟨n', by simpa using h.getElem (i := 0) (by simp)⟩

/-- The predictor for natural numbers which `g` induces after the word with the code `n` and the
letter for `n`. The function `e` translates natural numbers into letters. -/
noncomputable def induced (ν : ℕ → A) (dec : ℕ → List ℕ) (e : ℕ → A) (g : List A → A) (n : ℕ)
    (v : List ℕ) : ℕ :=
  haveI : Nonempty A := ⟨ν 0⟩
  Function.invFun e (g ((dec n).map e ++ ν n :: v.map e))

/-- The blocks for a finite set `H` of labels. The label `z` has the coordinates `δ z` and `j z`,
its letters are the values of `e (δ z)`, and the words for its block are `V (j z)`. -/
theorem exists_blocks {Z J : Type v} [LinearOrder A] {ν : ℕ → A} {dec : ℕ → List ℕ}
    (hdec : Function.Surjective dec) {e : A → ℕ → A} (he : Monotone fun a => range (e a))
    (hνe : ∀ a n, ν n ∈ range (e a)) (δ : Z → A) (j : Z → J) {V : J → ℕ → List ℕ}
    (hV : ∀ j n, (V j n).length = n + 1) (m : ℕ) (H : Finset Z) :
    ∃ L : List (List A), L.length = H.card ∧ (∀ b ∈ L, Block ν b) ∧
      (∀ x ∈ L.flatten, ∃ z ∈ H, x ∈ range (e (δ z))) ∧
      ∀ z ∈ H, ∀ g : List A → A,
        (∀ s : List A, (∀ x ∈ s, x ∈ range (e (δ z))) → g s ∈ range (e (δ z))) →
        (∀ n, ¬ Evades (induced ν dec (e (δ z)) g n) (V (j z) n)) →
        ¬ Evades g (ν m :: L.flatten) := by
  classical
  induction H using Finset.induction_on_max_value δ with
  | empty => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | insert z H hz hmax ih =>
    obtain ⟨L, hL, hb, hx, hg⟩ := ih
    have hs : ∀ x ∈ ν m :: L.flatten, x ∈ range (e (δ z)) := by
      intro x hx'
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hνe _ m
      · obtain ⟨y, hy, hxy⟩ := hx x hx'
        exact he (hmax y hy) hxy
    obtain ⟨t, ht⟩ : ν m :: L.flatten ∈ range (List.map (e (δ z))) := by
      rw [range_list_map]
      exact hs
    obtain ⟨n, rfl⟩ := hdec t
    refine ⟨L ++ [ν n :: (V (j z) n).map (e (δ z))], ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, List.length_append, hL, List.length_singleton]
    · intro b hb'
      rcases List.mem_append.1 hb' with hb' | hb'
      · exact hb b hb'
      · rw [List.mem_singleton.1 hb']
        exact ⟨n, _, rfl, by rw [List.length_map, hV]⟩
    · intro x hx'
      rw [List.flatten_append, List.flatten_singleton] at hx'
      rcases List.mem_append.1 hx' with hx' | hx'
      · obtain ⟨y, hy, hxy⟩ := hx x hx'
        exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
      · refine ⟨z, Finset.mem_insert_self _ _, ?_⟩
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact hνe _ n
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx'
          exact mem_range_self i
    · intro y hy g hcl hev
      rw [List.flatten_append, List.flatten_singleton, ← List.cons_append]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have hev := hev n
        simp only [Evades, not_forall, not_not] at hev
        obtain ⟨u, a, hu, hua⟩ := hev
        refine fun h => h (ν m :: L.flatten ++ ν n :: u.map (e (δ y))) (e (δ y) a) ?_ ?_
        · obtain ⟨r, hr⟩ := hu
          exact ⟨r.map (e (δ y)), by rw [← hr]; simp⟩
        · rw [← hua, induced, ht]
          refine (Function.invFun_eq (hcl _ fun x hx' => ?_)).symm
          rcases List.mem_append.1 hx' with hx' | hx'
          · exact hs x hx'
          rcases List.mem_cons.1 hx' with rfl | hx'
          · exact hνe _ n
          · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx'
            exact mem_range_self i
      · exact not_evades_of_prefix (hg y hy g hcl hev) (List.prefix_append _ _)

end Slalom

open Slalom in
/-- There is a universal family at `ℵ₁` if there are `ℵ₁` slaloms such that every function from `ℕ`
to `ℕ` is captured by one of them. By a theorem of Bartoszyński this is the assumption that the
cofinality of the ideal of null sets is `ℵ₁`. It is weaker than the continuum hypothesis. -/
theorem universalFamily_of_slaloms (S : Ix (ℵ₁ : Cardinal.{u}) → ℕ → Finset ℕ)
    (hS : ∀ i n, (S i n).card ≤ n + 1) (hcov : ∀ x : ℕ → ℕ, ∃ i, ∀ n, x n ∈ S i n) :
    UniversalFamily (ℵ₁ : Cardinal.{u}) := by
  have hκ : (ℵ₁ : Cardinal.{u}).IsRegular := isRegular_aleph_one
  have hinf : Infinite (Ix (ℵ₁ : Cardinal.{u})) := by
    rw [infinite_iff, mk_ord_toType]
    exact hκ.aleph0_le
  obtain ⟨V, hlen, hV⟩ := exists_words S hS hcov
  let ν : ℕ ↪ Ix (ℵ₁ : Cardinal.{u}) := Infinite.natEmbedding _
  obtain ⟨b, hb⟩ := Closure.exists_strict_bound hκ (s := range ν)
    ((countable_range ν).le_aleph0.trans_lt aleph0_lt_aleph_one)
  have hrange : ∀ a, ∃ e : ℕ → Ix (ℵ₁ : Cardinal.{u}), Iio (max b a) = range e := by
    intro a
    refine Set.Countable.exists_eq_range ?_ ⟨ν 0, (hb _ ⟨0, rfl⟩).trans_le (le_max_left _ _)⟩
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    simpa using Cardinal.mk_Iio_lt (max b a) (by simp)
  choose e he using hrange
  obtain ⟨dec, hdec⟩ := exists_surjective_nat (List ℕ)
  obtain ⟨π⟩ : Nonempty (Ix (ℵ₁ : Cardinal.{u}) ≃ Ix (ℵ₁ : Cardinal.{u}) × Ix ℵ₁) := by
    rw [← Cardinal.eq, mk_prod, Cardinal.lift_id, mk_ord_toType, mul_eq_self hκ.aleph0_le]
  have hmono : Monotone fun a => range (e a) := fun a a' h => by
    simp only [← he]
    exact Iio_subset_Iio (max_le_max le_rfl h)
  have hνe : ∀ a n, ν n ∈ range (e a) := fun a n => by
    rw [← he]
    exact (hb _ ⟨n, rfl⟩).trans_le (le_max_left _ _)
  choose L hL hblock _ hg using fun H : Finset (Ix (ℵ₁ : Cardinal.{u})) =>
    exists_blocks hdec hmono hνe (fun z => (π z).1) (fun z => (π z).2) hlen H.card H
  refine ⟨fun H => ν H.card :: (L H).flatten, ?_, fun g => ?_⟩
  · rintro ⟨f, hf⟩
    obtain ⟨H₀, h₀⟩ := hf 1
    have h₀ : f 0 = ν H₀.card := by simpa using h₀
    obtain ⟨N, hN⟩ := exists_not_prefix ν.injective H₀.card fun i => f (i + 1)
    obtain ⟨H, h⟩ := hf (N + 1)
    rw [List.ofFn_succ, List.cons_prefix_cons] at h
    have hH : H.card = H₀.card := ν.injective (h.1.symm.trans h₀)
    exact hN (L H) ((hL H).trans hH) (hblock H) (by simpa using h.2)
  · obtain ⟨β, hβ, hcl⟩ := Closure.exists_closed_list hκ aleph0_lt_aleph_one g b
    obtain ⟨j, hj⟩ := hV (induced ν dec (e β) g)
    refine ⟨π.symm (β, j), fun H hz => hg H _ hz g ?_ ?_⟩
    · simpa only [Equiv.apply_symm_apply, ← he, max_eq_right hβ.le, mem_Iio] using hcl
    · simpa only [Equiv.apply_symm_apply] using hj

end RaylessOrdinals
