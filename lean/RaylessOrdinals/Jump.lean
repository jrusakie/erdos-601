import RaylessOrdinals.Rank

/-!
# A rank jump from the failure of free sequences

If `T` is a countable set mapping on finite lists without a free sequence, the finite lists that
are free for `T` form a well-founded tree under end extension. The rank function of this tree gives
functions on the index set whose rank modulo finite sets is large, and hence an ordinal `b` such
that the constant function `b` has rank at least `b + 1`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A constant function has at least the rank of its value. -/
theorem RankGE.const_self {A : Type v} (b : Ordinal.{u}) : RankGE (fun _ : A => b) b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    refine .intro (fun c _ _ => c) (fun c hc => ?_) ih
    simp [hc]

/-- Values on a set `E` may be replaced by a finite-to-one function into the natural numbers
without decreasing the rank. -/
theorem RankGE.absorb {A : Type v} {h : A → Ordinal.{u}} {a : Ordinal.{u}} (ha : RankGE h a)
    (E : Set A) (t : A → ℕ) (ht : ∀ n, {i | i ∈ E ∧ t i = n}.Finite) (q : A → Ordinal.{u})
    (hout : ∀ i ∉ E, h i ≤ q i) (hin : ∀ i ∈ E, (t i : Ordinal.{u}) ≤ q i) : RankGE q a := by
  classical
  induction ha generalizing t q with
  | @intro f a g less _ ih =>
    refine .intro (fun b hb i => if i ∈ E then ((t i - 1 : ℕ) : Ordinal.{u}) else g b hb i)
      (fun b hb => ?_) (fun b hb => ?_)
    · refine ((less b hb).union (ht 0)).subset fun i hi => ?_
      by_cases hE : i ∈ E
      · refine Or.inr ⟨hE, ?_⟩
        by_contra h0
        refine hi ?_
        rw [ite_eq_left hE]
        exact (Nat.cast_lt.mpr (Nat.sub_one_lt h0)).trans_le (hin i hE)
      · refine Or.inl fun hlt => hi ?_
        rw [ite_eq_right hE]
        exact hlt.trans_le (hout i hE)
    · refine ih b hb (fun i => t i - 1) (fun n => ?_) _ (fun i hE => ?_) (fun i hE => ?_)
      · refine ((ht 0).union (ht (n + 1))).subset ?_
        rintro i ⟨hE, hi⟩
        by_cases h0 : t i = 0
        · exact Or.inl ⟨hE, h0⟩
        · exact Or.inr ⟨hE, by omega⟩
      · rw [ite_eq_right hE]
      · rw [ite_eq_left hE]

/-- The rank of a point in a well-founded relation on an infinite type `X` has cardinality at most
that of `X`. -/
theorem card_rank_le {X : Type u} [Infinite X] (r : X → X → Prop) [WellFounded r] (x : X) :
    (WellFounded.rank r x).card ≤ #X := by
  have key : ∀ o : Iio (WellFounded.rank r x), ∃ y, WellFounded.rank r y = o.1 := fun o =>
    WellFounded.mem_range_rank_of_le o.2.le
  choose f hf using key
  have inj : Function.Injective f := fun o o' h => Subtype.ext (by rw [← hf o, ← hf o', h])
  have := Cardinal.lift_mk_le_lift_mk_of_injective inj
  rwa [Ordinal.cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_le] at this

section Tree

variable {I : Type u} (T : List I → Set I)

/-- The closure of a finite list `s` under `T`: the entries of `s` and all members of the sets
`T v`, where `v` is a list of entries of `s`. -/
def closureSet (s : List I) : Set I := {x | x ∈ s ∨ ∃ v : List I, (∀ y ∈ v, y ∈ s) ∧ x ∈ T v}

/-- A list is good if no entry lies in the closure of the list of the later entries. -/
def GoodList : List I → Prop
  | [] => True
  | i :: s => i ∉ closureSet T s ∧ GoodList s

/-- `u` is a good one-point end extension of `s`. -/
def GoodExt (u s : List I) : Prop := GoodList T u ∧ ∃ j, u = s ++ [j]

variable {T}

theorem closureSet_mono {s s' : List I} (h : ∀ x ∈ s, x ∈ s') :
    closureSet T s ⊆ closureSet T s' := by
  rintro x (hx | ⟨v, hv, hx⟩)
  · exact Or.inl (h x hx)
  · exact Or.inr ⟨v, fun y hy => h y (hv y hy), hx⟩

theorem countable_closureSet (hT : ∀ s, (T s).Countable) (s : List I) :
    (closureSet T s).Countable := by
  have hs : {x | x ∈ s}.Countable := s.finite_toSet.countable
  have : Countable {x | x ∈ s} := hs
  have hl : {v : List I | ∀ y ∈ v, y ∈ {x | x ∈ s}}.Countable := by
    rw [← Set.range_list_map_coe]
    exact Set.countable_range _
  refine (hs.union (hl.biUnion fun v _ => hT v)).mono ?_
  rintro x (hx | ⟨v, hv, hx⟩)
  · exact Or.inl hx
  · exact Or.inr (Set.mem_biUnion hv hx)

/-- Initial segments of good lists are good. -/
theorem GoodList.of_append {s u : List I} (h : GoodList T (s ++ u)) : GoodList T s := by
  induction s with
  | nil => trivial
  | cons i s ih =>
    exact ⟨fun hi => h.1 (closureSet_mono (fun x hx => List.mem_append_left u hx) hi), ih h.2⟩

/-- Final segments of good lists are good. -/
theorem GoodList.of_append_right {s u : List I} (h : GoodList T (s ++ u)) : GoodList T u := by
  induction s with
  | nil => exact h
  | cons i s ih => exact ih h.2

/-- If all finite initial segments of a sequence are good, then no term lies in the closure of a
list of later terms. -/
theorem notMem_closureSet_of_good {j : ℕ → I} (h : ∀ n, GoodList T ((List.range n).map j))
    (n : ℕ) (s : List I) (hs : ∀ x ∈ s, ∃ m, n < m ∧ x = j m) : j n ∉ closureSet T s := by
  have bound : ∃ N, ∀ x ∈ s, ∃ m, m < N ∧ x = j (n + 1 + m) := by
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons a s ih =>
      obtain ⟨N, hN⟩ := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
      obtain ⟨m, hm, ha⟩ := hs a List.mem_cons_self
      refine ⟨max N (m + 1), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨m - n - 1, by omega, by rw [ha]; congr 1; omega⟩
      · obtain ⟨m', hm', hx⟩ := hN x hx
        exact ⟨m', by omega, hx⟩
  obtain ⟨N, hN⟩ := bound
  have good := h (n + (N + 1))
  rw [List.range_add, List.map_append] at good
  have good := good.of_append_right
  rw [List.range_succ_eq_map, List.map_cons, List.map_cons] at good
  refine fun hmem => good.1 (closureSet_mono (fun x hx => ?_) hmem)
  obtain ⟨m, hm, rfl⟩ := hN x hx
  simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
  exact ⟨m, hm, by congr 1; omega⟩

/-- Without free sequences the good lists are well founded under end extension. -/
theorem wellFounded_goodExt [LinearOrder I] [WellFoundedLT I]
    (hT : ¬ ∃ z : ℕ → I, StrictMono z ∧
      ∀ (n : ℕ) (s : List I), (∀ x ∈ s, ∃ m, n < m ∧ x = z m) → z n ∉ T s) :
    WellFounded (GoodExt T) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => hT ?_⟩
  choose hgood j hj using hf
  have form : ∀ n, f n = f 0 ++ (List.range n).map j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hj n, ih, List.range_succ, List.map_append, List.append_assoc]; rfl
  have good : ∀ n, GoodList T ((List.range n).map j) := by
    intro n
    cases n with
    | zero => trivial
    | succ n =>
      have := hgood n
      rw [form (n + 1)] at this
      exact this.of_append_right
  have free := notMem_closureSet_of_good good
  have ne : ∀ m n, m < n → j m ≠ j n := fun m n hmn heq =>
    free m [j n] (by simpa using ⟨n, hmn, rfl⟩) (Or.inl (by simp [heq]))
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) j
  · refine ⟨fun n => j (g n), fun m n hmn => hg m n hmn, fun n s hs hmem => ?_⟩
    refine free (g n) s (fun x hx => ?_) (Or.inr ⟨s, fun _ => id, hmem⟩)
    obtain ⟨m, hm, rfl⟩ := hs x hx
    exact ⟨g m, g.strictMono hm, rfl⟩
  · have anti : StrictAnti fun n => j (g n) := fun m n hmn =>
      lt_of_le_of_ne (not_lt.mp (hg m n hmn)) (ne _ _ (g.strictMono hmn)).symm
    exact (not_strictAnti_of_wellFoundedLT _ anti).elim

open scoped Classical in
/-- The function attached to a list `s`: at an index `i` outside the closure of `s` it is the rank
of `i :: s` in the tree of good lists. -/
noncomputable def treeValue (T : List I → Set I) [WellFounded (GoodExt T)] (s : List I) (i : I) :
    Ordinal.{u} :=
  if i ∈ closureSet T s then 0 else WellFounded.rank (GoodExt T) (i :: s)

open scoped Classical in
/-- Changing the function attached to a list on the closure of the list to an injection into the
natural numbers does not decrease its rank. -/
theorem exists_absorb (hT : ∀ s, (T s).Countable) [WellFounded (GoodExt T)] {s : List I}
    {a : Ordinal.{u}} (h : RankGE (fun i => ω + treeValue T s i) a) :
    ∃ q : I → Ordinal.{u}, RankGE q a ∧ (∀ i ∈ closureSet T s, q i < ω) ∧
      ∀ i ∉ closureSet T s, q i = ω + WellFounded.rank (GoodExt T) (i :: s) := by
  obtain ⟨t, ht⟩ := Set.countable_iff_exists_injOn.mp (countable_closureSet hT s)
  refine ⟨fun i => if i ∈ closureSet T s then (t i : Ordinal.{u}) else
    ω + WellFounded.rank (GoodExt T) (i :: s), ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine h.absorb (closureSet T s) t (fun n => ?_) _ (fun i hi => ?_) (fun i hi => ?_)
    · refine Set.Subsingleton.finite ?_
      rintro i ⟨hi, hn⟩ i' ⟨hi', hn'⟩
      exact ht hi hi' (hn.trans hn'.symm)
    · simp [treeValue, hi]
    · simp [hi]
  · simp only [ite_eq_left hi]
    exact Ordinal.natCast_lt_omega0 _
  · simp only [ite_eq_right hi]

/-- The function attached to a good list has at least the rank of the list. -/
theorem rankGE_treeValue (hT : ∀ s, (T s).Countable) [wf : WellFounded (GoodExt T)] (s : List I)
    (hs : GoodList T s) :
    RankGE (fun i => ω + treeValue T s i) (ω + WellFounded.rank (GoodExt T) s) := by
  induction s using wf.induction with
  | _ s ih =>
  have step : ∀ b < ω + WellFounded.rank (GoodExt T) s, ∃ g : I → Ordinal.{u},
      {i | ¬ g i < ω + treeValue T s i}.Finite ∧ RankGE g b := by
    intro b hb
    rcases lt_or_ge b ω with hω | hω
    · refine ⟨fun _ => b, ?_, .const_self b⟩
      simp [hω.trans_le le_self_add]
    · obtain ⟨c, rfl⟩ := exists_add_of_le hω
      have hc := lt_of_add_lt_add_left hb
      rw [WellFounded.rank_eq, Ordinal.lt_iSup_iff] at hc
      obtain ⟨⟨u, hu⟩, hc⟩ := hc
      obtain ⟨q, hq, hin, hout⟩ := exists_absorb hT (ih u hu hu.1)
      refine ⟨q, ?_, hq.mono (by simp) (by gcongr; exact Order.lt_succ_iff.mp hc)⟩
      refine Set.finite_empty.subset fun i hi => hi ?_
      by_cases hD : i ∈ closureSet T u
      · exact (hin i hD).trans_le le_self_add
      · obtain ⟨hgood, j, hj⟩ := hu
        have hD' : i ∉ closureSet T s := fun h =>
          hD (closureSet_mono (fun x hx => by rw [hj]; exact List.mem_append_left _ hx) h)
        rw [hout i hD, treeValue, ite_eq_right hD']
        gcongr
        exact WellFounded.rank_lt_of_rel ⟨⟨hD, hgood⟩, j, by rw [hj]; rfl⟩
  choose g less rank using step
  exact .intro g less rank

end Tree

/-- If `Free θ` fails at an uncountable `θ`, some infinite constant `b < θ⁺` has rank above `b`. -/
theorem jump_of_not_free {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) (h : ¬ Free θ) :
    ∃ b : Ordinal.{u}, ω ≤ b ∧ b.card ≤ θ ∧ RankGE (fun _ : Ix θ => b) (b + 1) := by
  unfold Free at h
  push Not at h
  obtain ⟨T, hT, hfree⟩ := h
  have wf : WellFounded (GoodExt T) := wellFounded_goodExt (by push Not; exact hfree)
  have card : #(Ix θ) = θ := Cardinal.mk_ord_toType θ
  have : Infinite (Ix θ) := Cardinal.infinite_iff.mpr (by rw [card]; exact hθ.le)
  refine ⟨ω + WellFounded.rank (GoodExt T) [], le_self_add, ?_, ?_⟩
  · rw [Ordinal.card_add, Ordinal.card_omega0]
    refine Cardinal.add_le_of_le hθ.le hθ.le ((card_rank_le _ _).trans ?_)
    rw [Cardinal.mk_list_eq_mk, card]
  · obtain ⟨q, hq, hin, hout⟩ := exists_absorb hT (rankGE_treeValue hT [] trivial)
    refine .intro (fun _ _ => q) (fun b hb => ?_)
      (fun b hb => hq.mono (by simp) (Order.lt_add_one_iff.mp hb))
    refine Set.finite_empty.subset fun i hi => hi ?_
    by_cases hD : i ∈ closureSet T []
    · exact (hin i hD).trans_le le_self_add
    · rw [hout i hD]
      gcongr
      exact WellFounded.rank_lt_of_rel ⟨⟨hD, trivial⟩, i, rfl⟩

end RaylessOrdinals
