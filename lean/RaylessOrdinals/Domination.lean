import RaylessOrdinals.Clocks
import RaylessOrdinals.Pools
import RaylessOrdinals.Guessing

/-!
# Weak predictability gives a dominating family

If some list of `ω ^ η` finite sequences of ordinals below `κ` defeats every predictor up to a set
of type less than `ω ^ η`, then the functions from `ℕ` to `ℕ` have a dominating family of size `κ`.

Suppose that there is no such family. We show by induction on `η` that every list is evaded on a
set of full type (`Domination.exists_predictor`). Every letter codes a *tag* and a *table*. A
function `t` from words to tags *occurs* in a word at each letter whose tag is the value of `t` at
the preceding letters.

* Step A, `Domination.exists_selector`: there is `t` such that for no small set `C` the tags before
  the first occurrence of `t` are almost always in `C`. If the constant functions fail, then the
  runs of a word below the closure points `δ` give clocks, and the theorems on clocks give `t`.
* Step B, `Domination.exists_predictor`: the pool theorem for these sets of tags splits the problem
  into pieces of smaller exponent. The predictors for recoded lists on the pieces, given by the
  induction hypothesis, are written into the tables of one predictor.

The ideas of clocks, pools and the selector are due to Atharva.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Domination

section Words

variable {K : Type v} {tag : K → K} {t : List K → K} {v : List K}

/-- The tags that precede every occurrence of `t` in `v`: these are the tags before the first
occurrence, and all tags if `t` does not occur in `v`. -/
def before (tag : K → K) (t : List K → K) (v : List K) : Set K :=
  {σ | ∀ u a, u ++ [a] <+: v → tag a = t u → ∃ b ∈ u, tag b = σ}

/-- If the tags before the first occurrence are in a proper subset `C`, then there is an occurrence
which is preceded only by tags in `C`. -/
theorem exists_occurrence {C : Set K} (hC : C ≠ Set.univ) (h : before tag t v ⊆ C) :
    ∃ u a, u ++ [a] <+: v ∧ tag a = t u ∧ ∀ b ∈ u, tag b ∈ C := by
  by_cases hne : ∃ n u a, u ++ [a] <+: v ∧ tag a = t u ∧ u.length = n
  · classical
    obtain ⟨u, a, hu, ha, hn⟩ := Nat.find_spec hne
    refine ⟨u, a, hu, ha, fun b hb => h fun u' a' hu' ha' => ⟨b, ?_, rfl⟩⟩
    have hle := Nat.find_min' hne ⟨u', a', hu', ha', rfl⟩
    exact (List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans hu)
      ((List.prefix_append _ _).trans hu') (hn.trans_le hle)).subset hb
  · refine absurd (eq_univ_of_univ_subset fun σ _ => h fun u a hu ha => ?_) hC
    exact absurd ⟨_, u, a, hu, ha, rfl⟩ hne

/-- The word whose letters are the values of `f` at the initial segments and the letters of a given
word; `acc` is the initial segment that has been read. -/
def recode (f : List K → K → K) : List K → List K → List K
  | _, [] => []
  | acc, a :: s => f acc a :: recode f (acc ++ [a]) s

/-- Recoding respects concatenation. -/
theorem recode_append (f : List K → K → K) (s s' : List K) : ∀ acc,
    recode f acc (s ++ s') = recode f acc s ++ recode f (acc ++ s) s' := by
  induction s with
  | nil => simp [recode]
  | cons a s ih => simp [recode, ih]

/-- An initial segment of a word gives an initial segment of the recoded word. -/
theorem recode_prefix (f : List K → K → K) {u : List K} {a : K} (h : u ++ [a] <+: v) :
    recode f [] u ++ [f u a] <+: recode f [] v := by
  obtain ⟨s, rfl⟩ := h
  rw [recode_append, recode_append]
  exact List.prefix_append _ _

variable [LinearOrder K] {d : K → ℕ} {δ δ' : K}

/-- The maximum of `d` on the tags of the longest initial segment with all tags below `δ`. -/
def clock (tag : K → K) (d : K → ℕ) (δ : K) : List K → ℕ
  | [] => 0
  | a :: s => if tag a < δ then max (d (tag a)) (clock tag d δ s) else 0

/-- The clocks increase with `δ`. -/
theorem clock_mono (h : δ ≤ δ') (s : List K) : clock tag d δ s ≤ clock tag d δ' s := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    by_cases ha : tag a < δ
    · simp only [clock, ha, ha.trans_le h, ite_true]
      exact max_le_max le_rfl ih
    · simp [clock, ha]

/-- The clock bounds `d` on the tags of an initial segment with all tags below `δ`. -/
theorem le_clock {u : List K} {a : K} (hu : ∀ b ∈ u, tag b < δ) (ha : tag a < δ) :
    ∀ {v : List K}, u ++ [a] <+: v → d (tag a) ≤ clock tag d δ v := by
  induction u with
  | nil =>
    rintro _ ⟨s, rfl⟩
    simp [clock, ha]
  | cons b u ih =>
    rintro _ ⟨s, rfl⟩
    have := ih (fun c hc => hu c (List.mem_cons_of_mem _ hc)) (List.prefix_append (u ++ [a]) s)
    simp only [List.cons_append, clock, hu b List.mem_cons_self, ite_true]
    exact this.trans (le_max_right _ _)

/-- The clock is decided before the first tag which is not below `δ`. -/
theorem clock_eq {u : List K} {a : K} (ha : ¬ tag a < δ) :
    ∀ {v : List K}, u ++ [a] <+: v → clock tag d δ v = clock tag d δ u := by
  induction u with
  | nil =>
    rintro _ ⟨s, rfl⟩
    simp [clock, ha]
  | cons b u ih =>
    rintro _ ⟨s, rfl⟩
    have := ih (List.prefix_append (u ++ [a]) s)
    simp only [List.cons_append, clock, this]

end Words

/-- Letters code tags and tables: every tag, together with every prescription of values at finitely
many places, is given by a letter. -/
theorem exists_tables (K : Type v) [Infinite K] : ∃ (tag : K → K) (m : K → K → K),
    ∀ (σ : K) (l : List K) (f : K → K), ∃ a, tag a = σ ∧ ∀ x ∈ l, m a x = f x := by
  classical
  have hK : #(K × List (K × K)) = #K := by
    simp [mk_list_eq_mk, mul_eq_self (aleph0_le_mk K)]
  obtain ⟨e⟩ := Cardinal.eq.1 hK
  refine ⟨fun a => (e.symm a).1,
    fun a x => if h : ∃ y, (x, y) ∈ (e.symm a).2 then h.choose else x, fun σ l f => ?_⟩
  refine ⟨e (σ, l.map fun x => (x, f x)), by simp, fun x hx => ?_⟩
  have h : ∃ y, (x, y) ∈ (e.symm (e (σ, l.map fun x => (x, f x)))).2 := ⟨f x, by simpa using hx⟩
  have key : ∀ y, (x, y) ∈ (e.symm (e (σ, l.map fun x => (x, f x)))).2 → y = f x := by
    intro y hy
    simp only [Equiv.symm_apply_apply, List.mem_map, Prod.mk.injEq] at hy
    obtain ⟨_, -, rfl, hy⟩ := hy
    exact hy.symm
  exact (dite_eq_left h).trans (key _ h.choose_spec)

section Cardinals

variable {κ : Cardinal.{u}}

/-- There is a function from `κ` to `ℕ` which takes every value cofinally often. -/
theorem exists_colouring (hκ : ℵ₀ ≤ κ) : ∃ d : Ix κ → ℕ, ∀ n z, ∃ r, z ≤ r ∧ d r = n := by
  have hK : #(Ix κ × ULift.{u} ℕ) = #(Ix κ) := by
    simp [mul_aleph0_eq hκ]
  obtain ⟨e⟩ := Cardinal.eq.1 hK
  refine ⟨fun r => (e.symm r).2.down, fun n z => ?_⟩
  by_contra! h
  have hlt : ∀ k, e (k, ⟨n⟩) < z := fun k => not_le.1 fun hk => h _ hk (by simp)
  have hle : #(Ix κ) ≤ #(Iio z) := mk_le_of_injective (f := fun k => ⟨e (k, ⟨n⟩), hlt k⟩)
    fun k k' hk => by simpa using congrArg Subtype.val hk
  refine (hle.trans_lt ?_).ne (mk_ord_toType κ)
  simpa using mk_Iio_lt z (by simp)

/-- A set of fewer than `κ` points is not all of `κ`. -/
theorem ne_univ {C : Set (Ix κ)} (hC : #C < κ) : C ≠ Set.univ := by
  rintro rfl
  rw [mk_univ, mk_ord_toType] at hC
  exact hC.false

/-- Step A. There is a function `t` from words to tags such that for no small `C` almost all sets
of tags before the first occurrence of `t` are contained in `C`. -/
theorem exists_selector (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) (hnd : ¬ Dominated κ) {X : Type u}
    [LinearOrder X] [WellFoundedLT X] {η : Ordinal.{u}} (hX : typeLT X = ω ^ η) (hcard : #X ≤ κ)
    (w : X → List (Ix κ)) (tag : Ix κ → Ix κ) :
    ∃ t : List (Ix κ) → Ix κ, ∀ C : Set (Ix κ), #C < κ →
      ω ^ η ≤ typeLT {x | ¬ before tag t (w x) ⊆ C} := by
  by_contra! hno
  choose C hC hCn using fun a : Ix κ => hno fun _ => a
  obtain ⟨d, hd⟩ := exists_colouring hκ.aleph0_le
  choose B hB using fun a => Descent.exists_gt_of_card_lt hκ (hC a)
  let D : Set (Ix κ) := {δ | Guessing.Closed B δ ∧ ∀ n, ∃ a < δ, n < d a}
  -- the closure points are unbounded
  have hD : ∀ z, ∃ δ ∈ D, z < δ := by
    intro z
    choose r hr hdr using fun n => hd n z
    obtain ⟨b, hb⟩ := Descent.exists_gt_of_card_lt hκ
      ((countable_range r).le_aleph0.trans_lt hunc)
    obtain ⟨δ, hbδ, hδ⟩ := Guessing.exists_closed_gt hκ hunc (I := PUnit)
      (by simpa using one_lt_aleph0.trans hunc) (fun _ => B) b
    exact ⟨δ, ⟨hδ ⟨⟩, fun n => ⟨r (n + 1), (hb _ ⟨_, rfl⟩).trans hbδ, by rw [hdr]; omega⟩⟩,
      ((hr 0).trans_lt (hb _ ⟨0, rfl⟩)).trans hbδ⟩
  let c : Ix κ → X → ℕ := fun δ x => clock tag d δ (w x)
  -- the clocks of the closure points are unbounded
  have hc : ∀ δ ∈ D, ∀ n, typeLT {x | c δ x ≤ n} < ω ^ η := by
    intro δ hδ n
    obtain ⟨a, ha, hn⟩ := hδ.2 n
    refine (type_mono ?_).trans_lt (hCn a)
    intro x (hx : c δ x ≤ n) hsub
    obtain ⟨u, b, hu, hb, huC⟩ := exists_occurrence (ne_univ (hC a)) hsub
    have := le_clock (d := d) (fun b' hb' => (hB a _ (huC b' hb')).trans (hδ.1 a ha))
      (hb.trans_lt ha) hu
    rw [hb] at this
    exact (hn.trans_le (this.trans hx)).false
  -- some closure point is not separated from any later one
  obtain ⟨δ, hδ, hlast⟩ : ∃ δ ∈ D, ∀ δ' ∈ D, δ < δ' →
      ∃ h : ℕ → ℕ, ω ^ η ≤ typeLT {x | c δ' x ≤ h (c δ x)} := by
    by_contra! hsep
    obtain ⟨p, hp⟩ := exists_chain_bound hκ.aleph0_le hnd hX hcard
    have := Guessing.nonempty_ix hκ
    choose! next hnext hlt hnull using hsep
    obtain ⟨δ, hδ, -⟩ := hD (Classical.arbitrary _)
    let s : ℕ → Ix κ := fun n => next^[n] δ
    have hs : ∀ n, s (n + 1) = next (s n) := fun n => Function.iterate_succ_apply' next n δ
    have hsD : ∀ n, s n ∈ D := fun n => by
      induction n with
      | zero => exact hδ
      | succ n ih => rw [hs]; exact hnext _ ih
    obtain ⟨i, -, h, hi⟩ := hp (fun n => c (s n)) fun i x =>
      clock_mono ((hlt _ (hsD i)).trans_eq (hs i).symm).le _
    replace hi : ω ^ η ≤ typeLT {x | c (s (i + 1)) x ≤ h (c (s i) x)} := hi
    rw [hs i] at hi
    exact (hnull _ (hsD i) h).not_ge hi
  obtain ⟨h, -, hh⟩ := exists_common_witness hκ.aleph0_le hnd hX hcard
    (ι := {δ' // δ' ∈ D ∧ δ < δ'}) ((mk_subtype_le _).trans (mk_ord_toType κ).le)
    (fun _ => c δ) (fun δ' => c δ') (fun _ => hc δ hδ) fun δ' => hlast δ' δ'.2.1 δ'.2.2
  choose r hr hdr using fun n => hd (h n + 1) δ
  obtain ⟨E, hE, hnull⟩ := hno fun s => r (clock tag d δ s)
  obtain ⟨b, hb⟩ := Descent.exists_gt_of_card_lt hκ hE
  obtain ⟨b', hb'⟩ := Descent.exists_gt_of_card_lt hκ
    ((countable_range r).le_aleph0.trans_lt hunc)
  obtain ⟨δ', hδ', hlt⟩ := hD (max δ (max b b'))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hlt
  obtain ⟨h₂, h₃⟩ := max_lt_iff.1 h₂
  refine hnull.not_ge ((hh ⟨δ', hδ', h₁⟩).trans (type_mono fun x hx hsub => ?_))
  obtain ⟨u, a, hu, ha, huE⟩ := exists_occurrence (ne_univ hE) hsub
  have e₁ : c δ x = clock tag d δ u := clock_eq (by rw [ha]; exact (hr _).not_gt) hu
  have e₂ : d (tag a) ≤ c δ' x := le_clock (fun b'' hb'' => (hb _ (huE b'' hb'')).trans h₂)
    (by rw [ha]; exact (hb' _ ⟨_, rfl⟩).trans h₃) hu
  have e₃ : c δ' x ≤ h (c δ x) := hx
  rw [ha, hdr, ← e₁] at e₂
  omega

/-- If there is no dominating family of size `κ`, then every list of finite sequences is evaded, for
some predictor, on a set of full type. -/
theorem exists_predictor (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) (hnd : ¬ Dominated κ)
    (η : Ordinal.{u}) (hη : #(ω ^ η).ToType ≤ κ) (w : (ω ^ η).ToType → List (Ix κ)) :
    ∃ g : List (Ix κ) → Ix κ, ω ^ η ≤ typeLT {x | Evades g (w x)} := by
  classical
  have : Infinite (Ix κ) := infinite_iff.2 (by rw [mk_ord_toType]; exact hκ.aleph0_le)
  induction η using WellFoundedLT.induction with
  | ind η ih =>
  rcases eq_or_ne η 0 with rfl | h0
  · obtain ⟨x⟩ : Nonempty (ω ^ (0 : Ordinal.{u})).ToType := nonempty_toType_iff.2 (by simp)
    obtain ⟨a, ha⟩ := (w x).toFinset.exists_notMem
    refine ⟨fun _ => a, (opow_zero _).le.trans (Order.one_le_iff_ne_zero.2
      (type_ne_zero_iff_nonempty.2 ⟨⟨x, fun u b hb hab => ha ?_⟩⟩))⟩
    rw [List.mem_toFinset, show a = b from hab]
    exact hb.subset (by simp)
  obtain ⟨tag, m, hm⟩ := exists_tables (Ix κ)
  obtain ⟨t, ht⟩ := exists_selector hκ hunc hnd (type_toType _) hη w tag
  obtain ⟨Q, I, ξ, J, -, hξ, hJ, htr, hfull⟩ := exists_pools hκ hunc (pos_iff_ne_zero.2 h0)
    (type_toType _) hη (fun x => before tag t (w x)) ht
  -- a tag of the word in the pool, and the recoded words
  have hσ : ∀ q (u : List (Ix κ)), ∃ σ, (∃ b ∈ u, tag b ∈ J q) → (∃ b ∈ u, tag b = σ) ∧ σ ∈ J q :=
    fun q u => by
      by_cases h : ∃ b ∈ u, tag b ∈ J q
      · obtain ⟨b, hb, hbJ⟩ := h
        exact ⟨tag b, fun _ => ⟨⟨b, hb, rfl⟩, hbJ⟩⟩
      · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose σ hσ using hσ
  let R : Q → List (Ix κ) → List (Ix κ) := fun q => recode (fun u a => m a (σ q u)) []
  have hg : ∀ q, ∃ g : List (Ix κ) → Ix κ, ω ^ ξ q ≤ typeLT
      {x | (x ∈ I q ∧ (before tag t (w x) ∩ J q).Nonempty) ∧ Evades g (R q (w x))} := by
    intro q
    obtain ⟨f, hf⟩ := SetTypes.le_type_iff.1 (htr q)
    obtain ⟨g, hg⟩ := ih (ξ q) (hξ q) ((mk_le_of_injective f.injective).trans hη)
      fun z => R q (w (f z))
    refine ⟨g, hg.trans ?_⟩
    rw [← SetTypes.type_image f.strictMono]
    refine type_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hf z, hz⟩
  choose g hg using hg
  -- one predictor for all pieces
  have hval : ∀ s : List (Ix κ), ∃ f : Ix κ → Ix κ, ∀ q, ∀ x ∈ J q, f x = g q (R q s) := by
    intro s
    refine ⟨fun x => if h : ∃ q, x ∈ J q then g h.choose (R h.choose s) else x, fun q x hx => ?_⟩
    have h : ∃ q, x ∈ J q := ⟨q, hx⟩
    have hq : h.choose = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hJ _ _ hne) h.choose_spec hx
    exact (dite_eq_left h).trans (by rw [hq])
  choose f hf using hval
  choose φ hφt hφ using fun s : List (Ix κ) => hm (t s) (s.map tag) (f s)
  refine ⟨φ, hfull _ fun q => (hg q).trans (type_mono ?_)⟩
  rintro x ⟨⟨hxI, τ, hτ, hτJ⟩, hev⟩
  refine ⟨fun u a hu hua => ?_, hxI⟩
  obtain ⟨b, hb, rfl⟩ := hτ u a hu (by rw [← hua, hφt])
  obtain ⟨⟨b', hb', e⟩, hJ'⟩ := hσ q u ⟨b, hb, hτJ⟩
  refine hev _ _ (recode_prefix _ hu) ?_
  rw [← hua, hφ u _ (List.mem_map.2 ⟨b', hb', e⟩), hf u q _ hJ']

end Cardinals

end Domination

/-- If there are `ω ^ η` finite sequences such that every predictor is evaded only by a set of type
less than `ω ^ η`, then there is a dominating family of size `κ`. The sequences need not form a well
founded family. -/
theorem dominated_of_sequences {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η : Ordinal.{u}} (hη : η.card ≤ κ) (w : (ω ^ η).ToType → List (Ix κ))
    (hw : ∀ g : List (Ix κ) → Ix κ, typeLT {y | Evades g (w y)} < ω ^ η) : Dominated κ := by
  by_contra hnd
  have hcard : #(ω ^ η).ToType ≤ κ := by
    rw [mk_toType]
    exact (card_opow_le _ _).trans (max_le hunc.le (max_le (by simpa using hunc.le) hη))
  obtain ⟨g, hg⟩ := Domination.exists_predictor hκ hunc hnd η hcard w
  exact (hw g).not_ge hg

end RaylessOrdinals
