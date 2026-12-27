import RaylessOrdinals.Rank
import RaylessOrdinals.AscentAux

/-!
# From ranks to finite set mappings on powers

`exists_map_of_rank` turns a function of large rank into a finite map on a power of `κ`;
`exists_blockMap` is the version for constant functions, and `exists_diagonal` glues the maps on
the blocks of a power together.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.Ascent

universe u v

variable {κ : Cardinal.{u}}

/-- The converse of the descent along subsets: a function `f` on `A` of rank at least `a` gives a
map from `κ ^ a` to finite subsets of `A` such that the points omitting `i` form a set of type
less than `κ ^ (f i + 2)`. -/
theorem exists_map_of_rank (hκ : κ.IsRegular) {A : Type v} (a : Ordinal.{u}) :
    ∀ f : A → Ordinal.{u}, a.card ≤ κ → RankGE f a →
      ∃ E : Ordinal.{u} → Finset A,
        ∀ i, TypeBelow {x | x < κ.ord ^ a ∧ i ∉ E x} (κ.ord ^ (f i + 2)) := by
  classical
  have hω := hκ.aleph0_le
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro f ha hf
    rcases eq_or_ne a 0 with rfl | h0
    · refine ⟨fun _ => ∅, fun i => Fits.typeBelow (σ := 1) (fits_of_subset ?_) ?_⟩
      · rintro x ⟨hx, -⟩
        simpa using hx
      · exact (opow_zero κ.ord).symm.trans_lt ((opow_lt_opow_iff_right (one_lt_ord hω)).2
          (lt_of_lt_of_le two_pos le_add_self))
    · obtain ⟨s, p, q, hs, hpq, hp, hq⟩ := exists_pieces hω (pos_iff_ne_zero.2 h0) ha
      cases hf with
      | intro g less rank =>
        have hE := fun ν => ih (s ν) (hs ν) (g (s ν) (hs ν)) ((card_le_card (hs ν).le).trans ha)
          (rank _ _)
        choose E hE using hE
        refine ⟨fun x => E (p x) (q x) ∪ (less (s (p x)) (hs _)).toFinset, fun i => ?_⟩
        have h2 : f i + 2 = f i + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
        rw [h2]
        refine Fits.typeBelow (σ := κ.ord ^ (f i + 1)) ?_
          ((opow_lt_opow_iff_right (one_lt_ord hω)).2 (lt_add_one _))
        refine fits_of_pieces (p := p) (isPrincipal_ord_opow hω _)
          (le_cof_opow_succ hκ _) (hp.mono fun x hx => hx.1) (fun x hx => (hpq x hx.1).1)
          fun ν hν => ?_
        by_cases hi : g (s ν) (hs ν) i < f i
        · have hq' : StrictMonoOn q {x | x ∈ {x | x < κ.ord ^ a ∧
              i ∉ E (p x) (q x) ∪ (less (s (p x)) (hs _)).toFinset} ∧ p x = ν} :=
            (hq ν).mono fun x hx => ⟨hx.1.1, hx.2⟩
          refine ((hE ν i).comap hq' ?_).mono subset_rfl ?_
          · rintro x ⟨⟨hx, hix⟩, rfl⟩
            exact ⟨(hpq x hx).2, fun h => hix (Finset.mem_union_left _ h)⟩
          · refine opow_le_opow_right (zero_lt_one.trans (one_lt_ord hω)) ?_
            rw [← one_add_one_eq_two, ← add_assoc]
            exact add_le_add_left (Order.add_one_le_of_lt hi) 1
        · refine ((fits_empty 0).mono ?_ le_rfl).typeBelow (ord_opow_pos hω _)
          rintro x ⟨⟨hx, hix⟩, rfl⟩
          exact hix (Finset.mem_union_right _ (by simpa using hi))

/-- Descending `n` times in the definition of the rank. -/
theorem RankGE.descend {A : Type v} {a : Ordinal.{u}} (n : ℕ) :
    ∀ f : A → Ordinal.{u}, RankGE f (a + n) →
      ∃ g : A → Ordinal.{u}, RankGE g a ∧ {i | ¬ g i + n ≤ f i}.Finite := by
  induction n with
  | zero => exact fun f h => ⟨f, by simpa using h, by simp⟩
  | succ n ih =>
    intro f h
    cases h with
    | intro g less rank =>
      have hlt : a + n < a + (n + 1 : ℕ) := by
        rw [Nat.cast_add_one, ← add_assoc]
        exact lt_add_one _
      obtain ⟨g', hg', hfin⟩ := ih _ (rank _ hlt)
      refine ⟨g', hg', (hfin.union (less _ hlt)).subset fun i hi => ?_⟩
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
      refine hi ?_
      rw [Nat.cast_add_one, ← add_assoc]
      exact Order.add_one_le_of_lt (hcon.1.trans_lt hcon.2)

/-- An infinite ordinal is the sum of a limit ordinal and a natural number. -/
theorem exists_limit_add_nat {b : Ordinal.{u}} (hb : ω ≤ b) :
    ∃ (δ : Ordinal.{u}) (n : ℕ), Order.IsSuccLimit δ ∧ b = δ + n := by
  obtain ⟨n, hn⟩ := lt_omega0.1 (mod_lt b omega0_ne_zero)
  refine ⟨ω * (b / ω), n, isSuccLimit_mul_left isSuccLimit_omega0 ((div_pos omega0_ne_zero).2 hb),
    ?_⟩
  rw [← hn, div_add_mod]

/-- If the constant function `b` on `A` has rank above `b`, then there is a map from `κ ^ b` to
finite subsets of `A` such that every element of `A` is omitted only on a set of type less than
`κ ^ b`. -/
theorem exists_blockMap (hκ : κ.IsRegular) {A : Type v} {b : Ordinal.{u}} (hb : ω ≤ b)
    (hcard : b.card ≤ κ) (h : RankGE (fun _ : A => b) (b + 1)) :
    ∃ E : Ordinal.{u} → Finset A, ∀ i, TypeBelow {x | x < κ.ord ^ b ∧ i ∉ E x} (κ.ord ^ b) := by
  classical
  have hω := hκ.aleph0_le
  have h1 := one_lt_ord hω
  have h0 : 0 < κ.ord := zero_lt_one.trans h1
  obtain ⟨δ, n, hδ, rfl⟩ := exists_limit_add_nat hb
  obtain ⟨g, hg, hfin⟩ := RankGE.descend (a := δ) (n + 1) _
    (by simpa only [Nat.cast_add_one, ← add_assoc] using h)
  have hg' : RankGE (fun i => if g i < δ then g i else 0) δ := by
    refine hg.mono (hfin.subset fun i hi => ?_) le_rfl
    have hi' : ¬ g i < δ := fun h => hi (by simp [h])
    simp only [mem_ofPred_eq, not_le]
    refine lt_of_lt_of_le ?_ (add_le_add_left (not_lt.1 hi') _)
    rw [add_lt_add_iff_left, Nat.cast_lt]
    exact Nat.lt_succ_self n
  obtain ⟨E, hE⟩ := exists_map_of_rank hκ δ _ ((card_le_card le_self_add).trans hcard) hg'
  refine ⟨fun x => E (x % κ.ord ^ δ), fun i => ?_⟩
  obtain ⟨σ, hσ, hf⟩ := hE i
  set c : Ordinal.{u} := if g i < δ then g i else 0 with hc
  have hcδ : c < δ := by
    rw [hc]
    split_ifs with h
    · exact h
    · exact hδ.bot_lt
  have hδ0 : κ.ord ^ δ ≠ 0 := (ord_opow_pos hω δ).ne'
  have hfit : Fits {x | x < κ.ord ^ (δ + n) ∧ i ∉ E (x % κ.ord ^ δ)} (σ * κ.ord ^ (n : Ordinal)) :=
    hf.cylinder (γ := κ.ord ^ δ)
      (fun x hx => by rw [← lt_mul_iff_div_lt hδ0, ← opow_add]; exact hx.1)
      (fun x hx => ⟨mod_lt x hδ0, hx.2⟩)
  refine hfit.typeBelow ?_
  calc σ * κ.ord ^ (n : Ordinal) ≤ κ.ord ^ (c + 2) * κ.ord ^ (n : Ordinal) :=
        mul_le_mul_left hσ.le _
    _ = κ.ord ^ (c + (2 + n : ℕ)) := by rw [← opow_add, add_assoc]; norm_cast
    _ < κ.ord ^ δ := (opow_lt_opow_iff_right h1).2 (hδ.add_natCast_lt hcδ _)
    _ ≤ κ.ord ^ (δ + n) := opow_le_opow_right h0 le_self_add

/-- Gluing maps on the blocks of a power: in the block number `ν` the labels below `ν` are omitted
only on a set of type less than `σ i`, and all other labels only on a set of type less than `τ`.
-/
theorem exists_diagonal (hκ : κ.IsRegular) {a : Ordinal.{u}} (h0 : 0 < a) (ha : a.card ≤ κ)
    {σ : Ix κ → Ordinal.{u}} {τ : Ordinal.{u}} (hστ : ∀ i, σ i < τ)
    (hσ : ∀ i, IsPrincipal (· + ·) (σ i)) (hσc : ∀ i, κ ≤ (σ i).cof)
    (hτ : IsPrincipal (· + ·) τ) (hτc : κ ≤ τ.cof)
    (h : ∀ b < a, ∀ ν < κ.ord, ∃ G : Ordinal.{u} → Finset (Ix κ), ∀ i : Ix κ,
      (i.toOrd.1 < ν → TypeBelow {x | x < κ.ord ^ b ∧ i ∉ G x} (σ i)) ∧
      TypeBelow {x | x < κ.ord ^ b ∧ i ∉ G x} τ) :
    ∃ F : Ordinal.{u} → Finset (Ix κ),
      ∀ i, TypeBelow {x | x < κ.ord ^ a ∧ i ∉ F x} τ := by
  classical
  have hω := hκ.aleph0_le
  obtain ⟨s, p, q, hs, hpq, hp, hq⟩ := exists_pieces hω h0 ha
  have h' : ∀ ν, ∃ G : Ordinal.{u} → Finset (Ix κ), ν < κ.ord → ∀ i : Ix κ,
      (i.toOrd.1 < ν → TypeBelow {x | x < κ.ord ^ s ν ∧ i ∉ G x} (σ i)) ∧
      TypeBelow {x | x < κ.ord ^ s ν ∧ i ∉ G x} τ := by
    intro ν
    by_cases hν : ν < κ.ord
    · obtain ⟨G, hG⟩ := h (s ν) (hs ν) ν hν
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hν⟩
  choose G hG using h'
  refine ⟨fun x => G (p x) (q x), fun i => ?_⟩
  have key : ∀ ν ρ, TypeBelow {x | x < κ.ord ^ s ν ∧ i ∉ G ν x} ρ →
      TypeBelow {x | x ∈ {x | x < κ.ord ^ a ∧ i ∉ G (p x) (q x)} ∧ p x = ν} ρ := by
    intro ν ρ hρ
    refine hρ.comap (q := q) ((hq ν).mono fun x hx => ⟨hx.1.1, hx.2⟩) ?_
    rintro x ⟨⟨hx, hix⟩, rfl⟩
    exact ⟨(hpq x hx).2, hix⟩
  refine typeBelow_diagonal hω (hστ i) (hσ i) (hσc i) hτ hτc
    (hp.mono fun x hx => hx.1) (fun x hx => (hpq x hx.1).1) i.toOrd.2 (fun ν hν => ?_)
    fun ν hν hiν => ?_
  · exact key ν τ (hG ν (hν.trans_lt i.toOrd.2) i).2
  · exact key ν _ ((hG ν hν i).1 hiν)

/-- The set of the labels below `ν`. -/
def labelsBelow (κ : Cardinal.{u}) (ν : Ordinal.{u}) : Set (Ix κ) := {i | i.toOrd.1 < ν}

theorem mk_labelsBelow_lt {ν : Ordinal.{u}} (hν : ν < κ.ord) : #(labelsBelow κ ν) < κ := by
  have : labelsBelow κ ν = Iio (ToType.mk ⟨ν, hν⟩) := by
    ext i
    rw [mem_Iio, ← OrderIso.symm_apply_lt]
    exact Iff.rfl
  rw [this]
  exact (mk_Iio_lt _ (by simp)).trans_eq (by simp)

/-- A map with values in the finite subsets of a set of labels, as a map into finite sets of
labels. -/
theorem exists_extend {A : Set (Ix κ)} (E : Ordinal.{u} → Finset A) :
    ∃ G : Ordinal.{u} → Finset (Ix κ), ∀ x (i : A), i.1 ∉ G x → i ∉ E x := by
  classical
  exact ⟨fun x => (E x).image Subtype.val, fun x i hi h => hi (Finset.mem_image_of_mem _ h)⟩

end RaylessOrdinals.Ascent
