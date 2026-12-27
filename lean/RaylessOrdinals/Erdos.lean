import RaylessOrdinals.Rank

/-!
# From the partition relation to free sequences

The relation `θ → (ω)^{<ω}₂` implies `Free θ`. The arities `Nat.pair r k + 1` code the size `r` of
a finite set `u` and the index `k` in an enumeration of the points excluded by `u`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Erdos

/-- The set of all finite lists with entries in a countable set is countable. -/
theorem countable_lists {X : Type v} {S : Set X} (hS : S.Countable) :
    {l : List X | ∀ x ∈ l, x ∈ S}.Countable := by
  rw [← Set.range_list_map_coe]
  have := hS.to_subtype
  exact Set.countable_range _

/-- An infinite subset of a well-ordered set contains an infinite increasing sequence. -/
theorem exists_strictMono_mem {X : Type v} [LinearOrder X] [WellFoundedLT X] {H : Set X}
    (hH : H.Infinite) : ∃ z : ℕ → X, StrictMono z ∧ ∀ n, z n ∈ H := by
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·)
    (fun n => (hH.natEmbedding H n : X))
  rcases hg with hg | hg
  · exact ⟨_, fun m n h => hg m n h, fun n => (hH.natEmbedding H (g n)).2⟩
  · exfalso
    have hlt : ∀ m n, m < n → (hH.natEmbedding H (g n) : X) < hH.natEmbedding H (g m) := by
      intro m n hmn
      refine lt_of_le_of_ne (not_lt.1 (hg m n hmn)) fun h => ?_
      exact hmn.ne' (g.injective ((hH.natEmbedding H).injective (Subtype.ext h)))
    have e := RelEmbedding.natGT (r := (· < · : X → X → Prop))
      (fun n => (hH.natEmbedding H (g n) : X)) (fun n => hlt n (n + 1) n.lt_succ_self)
    exact e.not_wellFounded wellFounded_lt

/-- The colouring used for `free_of_erdos`. If `x` has `Nat.pair r k + 1` elements, `m` is the
least one and `u` consists of the next `r` elements, then `x` gets the colour `true` if and only
if `m = a u k`. -/
noncomputable def codeColouring {X : Type v} [LinearOrder X] (a : Finset X → ℕ → X)
    (x : Finset X) : Bool :=
  open Classical in
  decide (∃ m l, x.sort (· ≤ ·) = m :: l ∧
    m = a (l.take (x.card - 1).unpair.1).toFinset (x.card - 1).unpair.2)

/-- The value of `codeColouring` at the set of entries of a strictly increasing list. -/
theorem codeColouring_toFinset {X : Type v} [LinearOrder X] (a : Finset X → ℕ → X)
    {m : X} {l : List X} (h : (m :: l).Pairwise (· < ·)) {r k : ℕ} (hl : l.length = Nat.pair r k) :
    codeColouring a (m :: l).toFinset = true ↔ m = a (l.take r).toFinset k := by
  classical
  have hnd : (m :: l).Nodup := h.imp fun h => h.ne
  have hsort : (m :: l).toFinset.sort (· ≤ ·) = m :: l :=
    (List.toFinset_sort (· ≤ ·) hnd).2 (h.imp fun h => h.le)
  have hcard : (m :: l).toFinset.card = Nat.pair r k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_cons, hl]
  unfold codeColouring
  rw [decide_eq_true_iff, hsort, hcard]
  simp only [Nat.add_sub_cancel, Nat.unpair_pair]
  constructor
  · rintro ⟨m', l', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj h1
    exact h2
  · exact fun h => ⟨m, l, rfl, h⟩

end Erdos

open Erdos in
/-- A cardinal with `θ → (ω)^{<ω}₂` has free sequences. -/
theorem free_of_erdos {θ : Cardinal.{u}} (h : ErdosRelation θ) : Free θ := by
  classical
  intro T hT
  -- an enumeration `a u` of all points in the sets `T s` with entries in `u`
  obtain ⟨H₀, hH₀, -⟩ := h fun _ => true
  obtain ⟨x₀, -⟩ := hH₀.nonempty
  have hcount : ∀ u : Finset (Ix θ),
      (⋃ s ∈ {l : List (Ix θ) | ∀ x ∈ l, x ∈ (u : Set (Ix θ))}, T s).Countable := fun u =>
    (countable_lists u.countable_toSet).biUnion fun s _ => hT s
  have hex : ∀ u : Finset (Ix θ), ∃ f : ℕ → Ix θ,
      (⋃ s ∈ {l : List (Ix θ) | ∀ x ∈ l, x ∈ (u : Set (Ix θ))}, T s) ⊆ range f := fun u =>
    haveI : Nonempty (Ix θ) := ⟨x₀⟩
    Set.countable_iff_exists_subset_range.1 (hcount u)
  choose a ha using hex
  -- a homogeneous set and its increasing enumeration
  obtain ⟨H, hH, hom⟩ := h (codeColouring a)
  obtain ⟨z, hz, hzH⟩ := exists_strictMono_mem hH
  refine ⟨z, hz, fun n s hs hn => ?_⟩
  -- homogeneity for increasing lists of indices
  have key : ∀ {i j : ℕ} {l l' : List ℕ}, (i :: l).Pairwise (· < ·) → (j :: l').Pairwise (· < ·) →
      ∀ {r k : ℕ}, l.length = Nat.pair r k → l'.length = Nat.pair r k →
      z i = a ((l.map z).take r).toFinset k → z j = a ((l'.map z).take r).toFinset k := by
    intro i j l l' hl hl' r k hlen hlen' hi
    have hp : ∀ {i : ℕ} {l : List ℕ}, (i :: l).Pairwise (· < ·) →
        (z i :: l.map z).Pairwise (· < ·) := fun {i l} h => by
      rw [← List.map_cons, List.pairwise_map]
      exact h.imp fun h => hz h
    have hsub : ∀ (i : ℕ) (l : List ℕ),
        (((z i :: l.map z).toFinset : Finset (Ix θ)) : Set (Ix θ)) ⊆ H := by
      intro i l x hx
      rw [← List.map_cons, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨m, -, rfl⟩ := hx
      exact hzH m
    have hc : ∀ {i : ℕ} {l : List ℕ}, (i :: l).Pairwise (· < ·) →
        (z i :: l.map z).toFinset.card = l.length + 1 := fun {i l} h => by
      rw [List.toFinset_card_of_nodup ((hp h).imp fun h => h.ne)]
      simp
    have h1 := (codeColouring_toFinset a (hp hl) (r := r) (k := k) (by simpa using hlen)).2 hi
    rw [hom _ _ (hsub i l) (hsub j l') (by rw [hc hl, hc hl', hlen, hlen'])] at h1
    exact (codeColouring_toFinset a (hp hl') (by simpa using hlen')).1 h1
  -- the set of indices of the entries of `s`
  have hI : ∃ I : Finset ℕ, (∀ m ∈ I, n < m) ∧ I.image z = s.toFinset := by
    choose! g hg using hs
    refine ⟨s.toFinset.image g, ?_, ?_⟩
    · intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
      exact (hg x (List.mem_toFinset.1 hx)).1
    · rw [Finset.image_image]
      calc s.toFinset.image (z ∘ g) = s.toFinset.image id :=
            Finset.image_congr fun x hx => (hg x (List.mem_toFinset.1 hx)).2.symm
        _ = s.toFinset := Finset.image_id
  obtain ⟨I, hIn, hIs⟩ := hI
  obtain ⟨k, hk⟩ : z n ∈ range (a s.toFinset) :=
    ha _ (Set.mem_biUnion (x := s) (fun x hx => by simpa using hx) hn)
  -- extend the indices of `s` to a list of length `Nat.pair I.card k`
  have hr : I.card ≤ Nat.pair I.card k := Nat.left_le_pair _ _
  obtain ⟨M, hM⟩ : ∃ M, ∀ m ∈ I, m < M := ⟨I.sup id + 1, fun m hm =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
  set l : List ℕ := I.sort (· ≤ ·) ++
    (List.range (Nat.pair I.card k - I.card)).map (fun i => max M (n + 1) + i) with hl
  have hlen : l.length = Nat.pair I.card k := by
    rw [hl, List.length_append, Finset.length_sort, List.length_map, List.length_range]
    omega
  have hpw : (n :: l).Pairwise (· < ·) := by
    rw [List.pairwise_cons]
    constructor
    · intro m hm
      rw [hl, List.mem_append, Finset.mem_sort, List.mem_map] at hm
      rcases hm with hm | ⟨i, -, rfl⟩
      · exact hIn m hm
      · have := le_max_right M (n + 1); omega
    · rw [hl, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact I.sortedLT_sort.pairwise
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun h => by omega
      · intro m hm m' hm'
        rw [Finset.mem_sort] at hm
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm'
        have := hM m hm
        have := le_max_left M (n + 1)
        omega
  have hcol : z n = a ((l.map z).take I.card).toFinset k := by
    have : (l.map z).take I.card = (I.sort (· ≤ ·)).map z := by
      rw [← List.map_take, hl, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]
    rw [this, ← hk]
    congr 1
    rw [← hIs]
    ext x
    simp
  -- compare two homogeneous sets with different least elements and the same remaining elements
  set l' : List ℕ := (List.range (Nat.pair I.card k)).map (fun i => 2 + i) with hl'
  have hlen' : l'.length = Nat.pair I.card k := by simp [hl']
  have hpw' : ∀ i < 2, (i :: l').Pairwise (· < ·) := by
    intro i hi
    rw [List.pairwise_cons]
    constructor
    · intro m hm
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm
      omega
    · rw [hl', List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => by omega
  have h0 := key hpw (hpw' 0 (by norm_num)) hlen hlen' hcol
  have h1 := key hpw (hpw' 1 (by norm_num)) hlen hlen' hcol
  exact absurd (hz.injective (h0.trans h1.symm)) (by norm_num)

end RaylessOrdinals
