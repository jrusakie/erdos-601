import RaylessOrdinals.Evasion
import RaylessOrdinals.SumsAux
import RaylessOrdinals.DescentAux

/-!
# Clocks

A *clock* on a well-ordered set is a function to `ℕ`. A subset of a set of type `ω ^ η` is full if
its type is at least `ω ^ η`, and a clock is unbounded if none of the sets on which it is bounded is
full. Assume that there is no dominating family of size `κ`.

* `exists_common_witness`: if for each of at most `κ` pairs `a`, `b` of clocks, `a` unbounded, there
  is `h` such that `b ≤ h ∘ a` on a full set, then one `h` works for all pairs.
* `exists_chain_bound`: for each `η` there is `p` such that in every increasing sequence of clocks
  `a 0 ≤ a 1 ≤ ⋯` there is `i < p` such that `a (i + 1) ≤ h ∘ a i` on a full set for some `h`.

The first statement follows from `Clocks.exists_intervals`: for an unbounded clock `a` there are at
most `κ` functions `m` such that `{x | a x ∈ E}` is full whenever `E` contains, for each of these
functions, one of the intervals `(n, m n]`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-- The space of functions from `ℕ` to `ℕ` has a dominating family of size at most `κ`: every
function is bounded, at all places, by one of `κ` given functions. -/
def Dominated (κ : Cardinal.{u}) : Prop :=
  ∃ D : Ix κ → ℕ → ℕ, ∀ f : ℕ → ℕ, ∃ i, ∀ n, f n ≤ D i n

namespace Clocks

variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}

/-! ### Full sets -/

/-- A set is full for the exponent `η` if its order type is at least `ω ^ η`. -/
def Full (η : Ordinal.{u}) (S : Set V) : Prop := ω ^ η ≤ typeLT S

variable {η ζ ξ : Ordinal.{u}} {S T : Set V}

/-- A set which includes a full set is full. -/
theorem Full.mono (h : Full η S) (hST : S ⊆ T) : Full η T := le_trans h (type_mono hST)

/-- A full set is full for all smaller exponents. -/
theorem Full.anti (h : Full η S) (hζ : ζ ≤ η) : Full ζ S :=
  (opow_le_opow_right omega0_pos hζ).trans h

/-- The full sets for the exponent `0` are the nonempty sets. -/
theorem full_zero : Full 0 S ↔ S.Nonempty := by
  unfold Full
  rw [opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty, nonempty_coe_sort]

/-- Infinite sets are full for the exponent `1`. -/
theorem full_one (h : S.Infinite) : Full 1 S := by
  unfold Full
  rw [opow_one, ← aleph0_le_card, card_type]
  exact infinite_iff.1 h.to_subtype

/-- Full sets are nonempty. -/
theorem Full.nonempty (h : Full η S) : S.Nonempty := full_zero.1 (h.anti zero_le)

/-- A type of order type at least `ω ^ η` is full. -/
theorem full_univ (h : ω ^ η ≤ typeLT V) : Full η (univ : Set V) :=
  h.trans (SetTypes.type_le_of_strictMono id strictMono_id mem_univ)

/-- If there is a full set, then the exponent is not too large. -/
theorem Full.card_le (h : Full η S) : (ω ^ η).card ≤ #V := by
  simpa using card_le_card (h.trans (type_set_le S))

/-- If a full set is divided into two parts, one of them is full. -/
theorem Full.or (h : Full η S) (p : V → Prop) :
    Full η (S ∩ {x | p x}) ∨ Full η (S ∩ {x | ¬ p x}) :=
  SetTypes.opow_le_type_union η (h.mono fun x hx => by
    by_cases hp : p x
    exacts [.inl ⟨hx, hp⟩, .inr ⟨hx, hp⟩])

/-- If a full set is divided into finitely many parts, one of them is full. -/
theorem Full.exists_fiber {A : Type*} (f : V → A) (F : Finset A) :
    ∀ {S : Set V}, Full η S → (∀ x ∈ S, f x ∈ F) → ∃ t ∈ F, Full η (S ∩ {x | f x = t}) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro S hS hF
    obtain ⟨x, hx⟩ := hS.nonempty
    exact absurd (hF x hx) (Finset.notMem_empty _)
  | insert t F _ ih =>
    intro S hS hF
    rcases hS.or fun x => f x = t with h | h
    · exact ⟨t, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨s, hs, h'⟩ := ih h fun x hx => (Finset.mem_insert.1 (hF x hx.1)).resolve_left hx.2
      exact ⟨s, Finset.mem_insert_of_mem hs, h'.mono fun x hx => ⟨hx.1.1, hx.2⟩⟩

/-- A full set for `ζ + ξ` contains `ω ^ ξ` consecutive full sets for `ζ`. -/
theorem Full.exists_blocks (h : Full (ζ + ξ) S) : ∃ B : (ω ^ ξ).ToType → Set V,
    Descent.Consecutive B ∧ (∀ z, B z ⊆ S) ∧ ∀ z, Full ζ (B z) := by
  unfold Full at h
  rw [opow_add, ← type_toType (ω ^ ξ)] at h
  obtain ⟨B, hB, hBS, ht⟩ := Descent.exists_blocks h
  exact ⟨B, hB, hBS, fun z => (ht z).ge⟩

/-- A set is full for `ζ + ξ` if it is full for `ζ` in the consecutive sets with indices in a full
set for `ξ`. -/
theorem full_of_blocks {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] {B : ι → Set V}
    (hB : Descent.Consecutive B) {T : Set ι} (hT : Full ξ T) {W : Set V}
    (h : ∀ z ∈ T, Full ζ (B z ∩ W)) : Full (ζ + ξ) W := by
  have key := Descent.mul_le_typeLT_of_blocks (ι := T) (B := fun z => B z ∩ W) (γ := ω ^ ζ) (N := W)
    (fun i j hij x hx y hy => hB hij x hx.1 y hy.1) (fun z => h z z.2) fun z => inter_subset_right
  unfold Full
  rw [opow_add]
  exact (mul_le_mul_right hT _).trans key

/-- Children. A full set for `η > 0` has at most `κ` subsets `K c`, full for smaller exponents and
indexed by a linear order, such that every set which is full in cofinally many of them is full. -/
theorem exists_children (hκ : ℵ₀ ≤ κ) (hV : #V ≤ κ) (hη : η ≠ 0) (hS : Full η S) :
    ∃ (C : Type u) (_ : LinearOrder C) (ξ : C → Ordinal.{u}) (K : C → Set V), #C ≤ κ ∧
      (∀ c, ξ c < η ∧ Full (ξ c) (K c)) ∧
      ∀ W, (∀ c, ∃ c' ≥ c, Full (ξ c') (K c' ∩ W)) → Full η (S ∩ W) := by
  rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨ξ, rfl⟩ | hlim
  · exact absurd rfl hη
  · rw [Order.succ_eq_add_one] at hS ⊢
    obtain ⟨B, hB, hBS, hBf⟩ := hS.exists_blocks
    have : NoMaxOrder (ω ^ (1 : Ordinal.{u})).ToType := by
      rw [opow_one, ← ord_aleph0]
      exact Cardinal.noMaxOrder le_rfl
    have : Nonempty (ω ^ (1 : Ordinal.{u})).ToType :=
      nonempty_toType_iff.2 (opow_pos _ omega0_pos).ne'
    refine ⟨_, inferInstance, fun _ => ξ, B, ?_, fun c => ⟨Order.lt_add_one_iff.2 le_rfl, hBf c⟩,
      fun W hW => ?_⟩
    · rw [mk_toType, opow_one, card_omega0]
      exact hκ
    · refine full_of_blocks (T := {c | Full ξ (B c ∩ W)}) hB (full_one fun hfin => ?_)
        fun c hc => hc.mono fun x hx => ⟨hx.1, hBS c hx.1, hx.2⟩
      obtain ⟨M, hM⟩ := hfin.bddAbove
      obtain ⟨N, hN⟩ := exists_gt M
      obtain ⟨c, hc, hcW⟩ := hW N
      exact (hN.trans_le hc).not_ge (hM hcW)
  · refine ⟨η.ToType, inferInstance, fun c => c.toOrd.1, fun _ => S, ?_, fun c =>
      ⟨c.toOrd.2, hS.anti c.toOrd.2.le⟩, fun W hW => ?_⟩
    · rw [mk_toType]
      exact (card_le_card (right_le_opow η one_lt_omega0)).trans (hS.card_le.trans hV)
    · refine (opow_le_of_isSuccLimit omega0_ne_zero hlim).2 fun b hb => ?_
      obtain ⟨c, hbc, hc⟩ := hW (ToType.mk ⟨b, hb⟩)
      refine hc.anti ?_
      have h := ToType.mk.symm.monotone hbc
      rw [OrderIso.symm_apply_apply] at h
      exact Subtype.coe_le_coe.2 h

/-! ### Common witnesses -/

/-- If `a` is unbounded on a full set `S`, there are at most `κ` functions `m` such that
`{x ∈ S | a x ∈ E}` is full whenever `E` contains an interval `(n, m n]` for each `m`. -/
theorem exists_intervals (hκ : ℵ₀ ≤ κ) (hV : #V ≤ κ) (a : V → ℕ) (η : Ordinal.{u}) :
    ∀ {S : Set V}, Full η S → (∀ n, ¬ Full η (S ∩ {x | a x ≤ n})) →
      ∃ (I : Type u) (m : I → ℕ → ℕ), #I ≤ κ ∧
        ∀ E : Set ℕ, (∀ i, ∃ n, Ioc n (m i n) ⊆ E) → Full η (S ∩ {x | a x ∈ E}) := by
  induction η using WellFoundedLT.induction with | _ η ih
  intro S hS ha
  have hη : η ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hS.nonempty
    exact ha (a x) (full_zero.2 ⟨x, hx, le_refl (a x)⟩)
  obtain ⟨C, _, ξ, K, hC, hK, hW⟩ := exists_children hκ hV hη hS
  have key : ∀ c, ∃ (I : Type u) (m : I → ℕ → ℕ), #I ≤ κ ∧
      ∀ E : Set ℕ, (∀ i, ∃ n, Ioc n (m i n) ⊆ E) →
        ∃ c' ≥ c, Full (ξ c') (K c' ∩ {x | a x ∈ E}) := by
    intro c
    by_cases h : ∃ c' ≥ c, ∀ n, ¬ Full (ξ c') (K c' ∩ {x | a x ≤ n})
    · obtain ⟨c', hc', h⟩ := h
      obtain ⟨I, m, hI, hm⟩ := ih _ (hK c').1 (hK c').2 h
      exact ⟨I, m, hI, fun E hE => ⟨c', hc', hm E hE⟩⟩
    · push Not at h
      have step : ∀ n, ∃ m, ∃ c' ≥ c, Full (ξ c') (K c' ∩ {x | a x ∈ Ioc n m}) := by
        intro n
        obtain ⟨c₀, h₀⟩ : ∃ c₀, ∀ c' ≥ c₀, ¬ Full (ξ c') (K c' ∩ {x | a x ≤ n}) := by
          by_contra! hc
          exact ha n (hW _ hc)
        obtain ⟨m, hm⟩ := h (max c c₀) (le_max_left _ _)
        refine ⟨m, _, le_max_left c c₀, ?_⟩
        rcases hm.or fun x => a x ≤ n with h1 | h1
        · exact (h₀ _ (le_max_right _ _) (h1.mono fun x hx => ⟨hx.1.1, hx.2⟩)).elim
        · exact h1.mono fun x hx => ⟨hx.1.1, not_le.1 hx.2, hx.1.2⟩
      choose m hm using step
      refine ⟨PUnit, fun _ => m, ?_, fun E hE => ?_⟩
      · rw [mk_punit]
        exact one_le_aleph0.trans hκ
      · obtain ⟨n, hn⟩ := hE ⟨⟩
        obtain ⟨c', hc', h'⟩ := hm n
        exact ⟨c', hc', h'.mono fun x hx => ⟨hx.1, hn hx.2⟩⟩
  choose I m hI hm using key
  refine ⟨Σ c, I c, fun p => m p.1 p.2, ?_, fun E hE => hW _ fun c => hm c E fun i => hE ⟨c, i⟩⟩
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) hI).trans ?_
  rw [sum_const']
  exact (mul_le_mul' hC le_rfl).trans (mul_eq_self hκ).le

/-- If there is no dominating family of size `κ`, then for at most `κ` functions there is a
nondecreasing function which exceeds each of them at some place. -/
theorem exists_monotone (hnd : ¬ Dominated κ) {I : Type u} (hI : #I ≤ κ) (f : I → ℕ → ℕ) :
    ∃ h : ℕ → ℕ, Monotone h ∧ ∀ i, ∃ n, f i n < h n := by
  obtain ⟨e⟩ : Nonempty (I ↪ Ix κ) := by rwa [← Cardinal.le_def, mk_ord_toType]
  unfold Dominated at hnd
  push Not at hnd
  obtain ⟨g, hg⟩ := hnd (Function.extend e f 0)
  refine ⟨partialSups g, (partialSups g).monotone, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hg (e i)
  rw [e.injective.extend_apply] at hn
  exact ⟨n, hn.trans_le (le_partialSups g n)⟩

/-- Common witnesses for clocks on at most `κ` subsets of one well-ordered set. -/
theorem common_witness (hκ : ℵ₀ ≤ κ) (hnd : ¬ Dominated κ) (hV : #V ≤ κ) {ι : Type u}
    (hι : #ι ≤ κ) {η : ι → Ordinal.{u}} {S : ι → Set V} (a b : ι → V → ℕ)
    (ha : ∀ i n, ¬ Full (η i) (S i ∩ {x | a i x ≤ n}))
    (hab : ∀ i, ∃ h : ℕ → ℕ, Full (η i) (S i ∩ {x | b i x ≤ h (a i x)})) :
    ∃ h : ℕ → ℕ, Monotone h ∧ ∀ i, Full (η i) (S i ∩ {x | b i x ≤ h (a i x)}) := by
  choose H hH using hab
  choose I m hI hm using fun i => exists_intervals hκ hV (a i) (η i) (hH i) fun n h =>
    ha i n (h.mono fun x hx => ⟨hx.1.1, hx.2⟩)
  have hcard : #(Σ i, I i) ≤ κ := by
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) hI).trans ?_
    rw [sum_const']
    exact (mul_le_mul' hι le_rfl).trans (mul_eq_self hκ).le
  obtain ⟨h, hmon, hh⟩ :=
    exists_monotone hnd hcard fun p n => partialSups (H p.1) (m p.1 p.2 n)
  refine ⟨h, hmon, fun i => ?_⟩
  refine (hm i {k | partialSups (H i) k ≤ h k} fun j => ?_).mono fun x hx =>
    ⟨hx.1.1, hx.1.2.trans ((le_partialSups (H i) _).trans hx.2)⟩
  obtain ⟨n, hn⟩ := hh ⟨i, j⟩
  exact ⟨n, fun k hk => ((partialSups (H i)).monotone hk.2).trans (hn.le.trans (hmon hk.1.le))⟩

/-! ### Chains -/

/-- Chains of clocks on full sets for `η` have length at most `p`. -/
def ChainBound (κ : Cardinal.{u}) (η : Ordinal.{u}) (p : ℕ) : Prop :=
  ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V], #V ≤ κ → ∀ S : Set V, Full η S →
    ∀ a : ℕ → V → ℕ, (∀ i x, a i x ≤ a (i + 1) x) →
      ∃ i < p, ∃ h : ℕ → ℕ, Full η (S ∩ {x | a (i + 1) x ≤ h (a i x)})

/-- The bound for the exponent `0`. -/
theorem chainBound_zero : ChainBound κ 0 1 := by
  intro V _ _ _ S hS a _
  obtain ⟨x, hx⟩ := hS.nonempty
  exact ⟨0, one_pos, fun _ => a 1 x, full_zero.2 ⟨x, hx, le_refl (a 1 x)⟩⟩

/-- The bound for the exponent `1`: an unbounded clock is finite-to-one. -/
theorem chainBound_one : ChainBound κ 1 2 := by
  intro V _ _ _ S hS a _
  by_cases h : ∃ n, Full 1 (S ∩ {x | a 1 x ≤ n})
  · obtain ⟨n, hn⟩ := h
    exact ⟨0, two_pos, fun _ => n, hn⟩
  · push Not at h
    have hfin : ∀ n, (S ∩ {x | a 1 x ≤ n}).Finite := fun n => not_infinite.1 fun hi =>
      h n (full_one hi)
    refine ⟨1, one_lt_two, fun n => (hfin n).toFinset.sup (a 2), hS.mono fun x hx => ⟨hx, ?_⟩⟩
    exact Finset.le_sup (f := a 2) ((hfin _).mem_toFinset.2 ⟨hx, le_refl (a 1 x)⟩)

/-- The bound for additively principal limit exponents. -/
theorem chainBound_principal (hnd : ¬ Dominated κ) (hη : Order.IsSuccLimit η)
    (hadd : ∀ ζ < η, ζ + η = η) : ChainBound κ η 3 := by
  intro V _ _ hV S hS a ha
  by_contra! H
  by_cases h : ∃ ζ < η, ∀ n, ¬ Full ζ (S ∩ {x | a 2 x ≤ n})
  · obtain ⟨ζ, hζ, h⟩ := h
    have hS' : Full (ζ + η) S := by rwa [hadd ζ hζ]
    obtain ⟨B, hB, hBS, hBf⟩ := hS'.exists_blocks
    have hx : ∀ z k, ∃ x ∈ B z, k ≤ a 2 x := by
      by_contra! hc
      obtain ⟨z, k, hc⟩ := hc
      exact h k ((hBf z).mono fun x hx => ⟨hBS z hx, (hc x hx).le⟩)
    choose x hxB hxk using hx
    obtain ⟨g, hg, hgx⟩ := exists_monotone hnd (I := (ω ^ η).ToType)
      (by rw [mk_toType]; exact hS.card_le.trans hV) fun z k => a 3 (x z k)
    refine H 2 (by omega) g ?_
    rw [← zero_add η]
    refine full_of_blocks hB (full_univ (type_toType _).ge) fun z _ => full_zero.2 ?_
    obtain ⟨k, hk⟩ := hgx z
    exact ⟨x z k, hxB z k, hBS z (hxB z k), hk.le.trans (hg (hxk z k))⟩
  · push Not at h
    have lim : ∀ W : Set V, (∀ ζ < η, Full ζ W) → Full η W := fun W =>
      (opow_le_of_isSuccLimit omega0_ne_zero hη).2
    have h1 : ∀ i, ∃ ζ < η, ¬ Full ζ (S ∩ {x | a 1 x ≤ i}) := by
      intro i
      by_contra! hc
      exact H 0 (by omega) (fun _ => i) (lim _ hc)
    choose ζ hζ hζn using h1
    choose g hg using fun i => h (ζ i) (hζ i)
    refine H 1 (by omega) (fun t => (Finset.range t).sup g) (lim _ fun ξ hξ => ?_)
    obtain ⟨i, hi⟩ := h ξ hξ
    have hle : ξ ≤ ζ i := by
      by_contra! hlt
      exact hζn i ((hi.anti hlt.le).mono fun x hx => ⟨hx.1, (ha 1 x).trans hx.2⟩)
    refine Full.anti ?_ hle
    rcases (hg i).or fun x => a 1 x ≤ i with h2 | h2
    · exact (hζn i (h2.mono fun x hx => ⟨hx.1.1, hx.2⟩)).elim
    · exact h2.mono fun x hx => ⟨hx.1.1, le_trans hx.1.2
        (Finset.le_sup (f := g) (Finset.mem_range.2 (not_le.1 hx.2)))⟩

/-- The bounds for `ζ` and `ξ` add up to a bound for `ζ + ξ`. -/
theorem ChainBound.add (hκ : ℵ₀ ≤ κ) (hnd : ¬ Dominated κ) {P Q : ℕ} (hP : ChainBound κ ζ P)
    (hQ : ChainBound κ ξ Q) : ChainBound κ (ζ + ξ) (P + Q) := by
  intro V _ _ hV S hS a ha
  obtain ⟨B, hB, hBS, hBf⟩ := hS.exists_blocks
  have hZ : #(ω ^ ξ).ToType ≤ κ := by
    rw [mk_toType]
    exact (card_le_card (opow_le_opow_right omega0_pos le_add_self)).trans (hS.card_le.trans hV)
  have mono : ∀ x, Monotone fun i => a i x := fun x => monotone_nat_of_le_succ fun i => ha i x
  rcases (full_univ (type_toType _).ge : Full ξ (univ : Set (ω ^ ξ).ToType)).or
    fun z => ∀ n, ¬ Full ζ (B z ∩ {x | a Q x ≤ n}) with h | h
  · -- in many blocks the clock `a Q` is unbounded
    have h1 : ∀ z, ∃ j < P, ∃ g : ℕ → ℕ,
        Full ζ (B z ∩ {x | a (Q + j + 1) x ≤ g (a (Q + j) x)}) := fun z =>
      hP V hV (B z) (hBf z) (fun i => a (Q + i)) fun i => ha _
    choose j hj hjg using h1
    obtain ⟨t, ht, hT⟩ := h.exists_fiber j (Finset.range P) fun z _ => Finset.mem_range.2 (hj z)
    obtain ⟨g, -, hg⟩ := common_witness hκ hnd hV ((mk_set_le _).trans hZ) (η := fun _ => ζ)
      (S := fun z : ((univ ∩ {z | ∀ n, ¬ Full ζ (B z ∩ {x | a Q x ≤ n})}) ∩ {z | j z = t} :
        Set (ω ^ ξ).ToType) => B z) (fun _ => a (Q + t)) (fun _ => a (Q + t + 1))
      (fun z n hn => z.2.1.2 n (hn.mono fun x hx =>
        ⟨hx.1, (mono x (Nat.le_add_right Q t)).trans hx.2⟩))
      fun z => by
        have hz := hjg z
        rwa [show j z = t from z.2.2] at hz
    refine ⟨Q + t, by have := Finset.mem_range.1 ht; omega, g, full_of_blocks hB hT fun z hz => ?_⟩
    exact (hg ⟨z, hz⟩).mono fun x hx => ⟨hx.1, hBS z hx.1, hx.2⟩
  · -- in many blocks the clocks `a 0, …, a Q` are constant on a full set
    have h1 : ∀ z, ∃ x ∈ B z, (¬ ∀ n, ¬ Full ζ (B z ∩ {x | a Q x ≤ n})) →
        Full ζ (B z ∩ {y | ∀ j ≤ Q, a j y = a j x}) := by
      intro z
      by_cases hz : ∀ n, ¬ Full ζ (B z ∩ {x | a Q x ≤ n})
      · obtain ⟨x, hx⟩ := (hBf z).nonempty
        exact ⟨x, hx, fun h => absurd hz h⟩
      · push Not at hz
        obtain ⟨n, hn⟩ := hz
        obtain ⟨t, -, ht⟩ := hn.exists_fiber (fun x (j : Fin (Q + 1)) => a j x)
          (Fintype.piFinset fun _ => Finset.range (n + 1)) fun x hx => by
            refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
            exact (mono x (Nat.lt_succ_iff.1 j.2)).trans hx.2
        obtain ⟨x, hx⟩ := ht.nonempty
        refine ⟨x, hx.1.1, fun _ => ht.mono fun y hy => ⟨hy.1.1, fun j hj => ?_⟩⟩
        exact congrFun (hy.2.trans hx.2.symm) ⟨j, Nat.lt_succ_of_le hj⟩
    choose x _ hx using h1
    obtain ⟨i, hi, g, hg⟩ := hQ _ hZ _ h (fun j z => a j (x z)) fun j z => ha j (x z)
    refine ⟨i, by omega, g, full_of_blocks hB hg fun z hz => (hx z hz.1.2).mono fun y hy =>
      ⟨hy.1, hBS z hy.1, ?_⟩⟩
    change a (i + 1) y ≤ g (a i y)
    rw [hy.2 (i + 1) hi, hy.2 i hi.le]
    exact hz.2

/-- There is a bound for every exponent. -/
theorem exists_chainBound (hκ : ℵ₀ ≤ κ) (hnd : ¬ Dominated κ) (η : Ordinal.{u}) :
    ∃ p, ChainBound κ η p := by
  induction η using WellFoundedLT.induction with | _ η ih
  by_cases h : ∃ ζ < η, ∃ ξ < η, ζ + ξ = η
  · obtain ⟨ζ, hζ, ξ, hξ, rfl⟩ := h
    obtain ⟨P, hP⟩ := ih ζ hζ
    obtain ⟨Q, hQ⟩ := ih ξ hξ
    exact ⟨P + Q, hP.add hκ hnd hQ⟩
  push Not at h
  rcases zero_or_succ_or_isSuccLimit η with rfl | ⟨ζ, rfl⟩ | hlim
  · exact ⟨1, chainBound_zero⟩
  · rw [Order.succ_eq_add_one] at h ⊢
    rcases eq_or_ne ζ 0 with rfl | hζ
    · rw [zero_add]
      exact ⟨2, chainBound_one⟩
    · refine absurd rfl (h ζ (Order.lt_add_one_iff.2 le_rfl) 1 ?_)
      exact Order.lt_add_one_iff.2 (Order.one_le_iff_ne_zero.2 hζ)
  · refine ⟨3, chainBound_principal hnd hlim fun ζ hζ => ?_⟩
    have hsub := Ordinal.add_sub_cancel_of_le hζ.le
    rcases (Ordinal.sub_le_self η ζ).lt_or_eq with hlt | heq
    · exact absurd hsub (h ζ hζ _ hlt)
    · rwa [heq] at hsub

end Clocks

set_option linter.unusedVariables false in
/-- Common witnesses. If there is no dominating family of size `κ` then at most `κ` pairs of clocks
which are not separated have a common witness. -/
theorem exists_common_witness {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hnd : ¬ Dominated κ)
    {X : Type u} [LinearOrder X] [WellFoundedLT X] {η : Ordinal.{u}} (hX : typeLT X = ω ^ η)
    (hcard : #X ≤ κ) {ι : Type u} (hι : #ι ≤ κ) (a b : ι → X → ℕ)
    (ha : ∀ i n, typeLT {x | a i x ≤ n} < ω ^ η)
    (hab : ∀ i, ∃ h : ℕ → ℕ, ω ^ η ≤ typeLT {x | b i x ≤ h (a i x)}) :
    ∃ h : ℕ → ℕ, Monotone h ∧ ∀ i, ω ^ η ≤ typeLT {x | b i x ≤ h (a i x)} := by
  have := Clocks.common_witness hκ hnd hcard hι (η := fun _ => η) (S := fun _ => univ) a b
  simp only [univ_inter] at this
  exact this (fun i n => (ha i n).not_ge) hab

/-- Chains of clocks are short if there is no dominating family of size `κ`. -/
theorem exists_chain_bound {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hnd : ¬ Dominated κ)
    {X : Type u} [LinearOrder X] [WellFoundedLT X] {η : Ordinal.{u}} (hX : typeLT X = ω ^ η)
    (hcard : #X ≤ κ) :
    ∃ p : ℕ, ∀ a : ℕ → X → ℕ, (∀ i x, a i x ≤ a (i + 1) x) →
      ∃ i < p, ∃ h : ℕ → ℕ, ω ^ η ≤ typeLT {x | a (i + 1) x ≤ h (a i x)} := by
  obtain ⟨p, hp⟩ := Clocks.exists_chainBound hκ hnd η
  refine ⟨p, fun a ha => ?_⟩
  have := hp X hcard univ (Clocks.full_univ hX.ge) a ha
  simp only [univ_inter] at this
  exact this

end RaylessOrdinals
