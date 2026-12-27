import RaylessOrdinals.Schedule
import RaylessOrdinals.Thinning

/-!
# Exponents of singular cardinality

If `|δ|` is an uncountable singular cardinal `κ`, then `P(ω ^ δ)` holds. This is a theorem of ZFC;
nothing is assumed about cardinal powers. The theorem and the plan of its proof are due to Atharva:
the requests, their expansion, the thinning of a batch and the small sets of guesses which are fixed
in advance.

Let `τ = cf κ`. An antichain of type `ω ^ δ` is constructed in `τ` stages. A *request* is a set of
type `ω ^ η` with `κ ≤ η`; the antichain has to be full in every request. Every stage chooses fewer
than `κ` points, a large number from every request made before. At each later stage `j` every
earlier stage `i` receives an *answer*, an ordinal below a regular cardinal `l i < κ`. Each point of
stage `i` carries a guess of the whole sequence of these answers, and only the points with correct
guesses survive. The guesses are taken from a set `S i` of at most `l i` functions `τ → l i`, so the
stage remains smaller than `κ`.

The answers are not chosen by the construction. Stage `j` only prescribes lower bounds for them, and
all answers above the bounds leave in every request a full part whose points are apart from all
surviving points (`Singular.exists_bounds`); the new points and the new requests are taken from
these parts (`Singular.exists_stage`). The schedule lemma, in the form `exists_play`, provides sets
`S i` for which such a construction can be carried out so that the answers given to each stage `i`
form a member of `S i`. So there are points of stage `i` which survive for ever, and there are many
of them in every earlier request. The invariants of the construction are collected in the structure
`Singular.Good`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

namespace Singular

open SetTypes

/-! ### Large sets -/

section types

variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}

/-- The type of the whole set. -/
theorem type_univ_set : typeLT (univ : Set V) = typeLT V :=
  le_antisymm (type_set_le _) (type_le_of_strictMono id strictMono_id mem_univ)

/-- A set of type at least `a` contains a set of type `a`. -/
theorem exists_subset_type_eq {a : Ordinal.{u}} {S : Set V} (h : a ≤ typeLT S) :
    ∃ T ⊆ S, typeLT T = a := by
  obtain ⟨f, hf⟩ := le_type_iff.1 h
  refine ⟨f '' univ, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hf x
  · rw [type_image f.strictMono, type_univ_set, type_toType]

/-- Sets of type at least `ω ^ η` with `η ≥ κ` have at least `κ` elements. -/
theorem le_mk_of_opow_le (hunc : ℵ₀ < κ) {η : Ordinal.{u}} (hη : κ.ord ≤ η) {R : Set V}
    (h : ω ^ η ≤ typeLT R) : κ ≤ #R := by
  have h' : κ.ord ≤ typeLT R := by
    rw [← omega0_opow_ord hunc]
    exact (opow_le_opow_right omega0_pos hη).trans h
  simpa using ord_le.1 h'

/-- Sets of type at least `ω ^ η` with `η ≥ κ` remain so if fewer than `κ` points are removed. -/
theorem opow_le_type_diff (hunc : ℵ₀ < κ) {η : Ordinal.{u}} (hη : κ.ord ≤ η) {R P : Set V}
    (h : ω ^ η ≤ typeLT R) (hP : #P < κ) : ω ^ η ≤ typeLT (R \ P : Set V) := by
  have hR : R ⊆ P ∪ R \ P := by
    intro x hx
    by_cases hxP : x ∈ P
    exacts [.inl hxP, .inr ⟨hx, hxP⟩]
  rcases opow_le_type_union η (h.trans (type_mono hR)) with h' | h'
  · exact absurd hP (not_lt.2 (le_mk_of_opow_le hunc hη h'))
  · exact h'

end types

/-! ### Cardinal arithmetic -/

/-- A union of fewer than `cf κ` sets of size less than `κ` has size less than `κ`. -/
theorem mk_iUnion_lt_of_lt_cof {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) {ι V : Type u}
    (hι : #ι < κ.ord.cof) (A : ι → Set V) (h : ∀ i, #(A i) < κ) : #(⋃ i, A i) < κ :=
  (mk_iUnion_le A).trans_lt
    (mul_lt_of_lt hunc.le (hι.trans_le (cof_ord_le κ)) (iSup_lt_of_lt_cof_ord hι h))

/-- A union of at most `c` sets of size at most `c` has size at most `c`. -/
theorem mk_iUnion_le_of_le {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {ι V : Type u}
    (hι : #ι ≤ c) (A : ι → Set V) (h : ∀ i, #(A i) ≤ c) : #(⋃ i, A i) ≤ c :=
  (mk_iUnion_le A).trans ((mul_le_mul' hι (ciSup_le' h)).trans (mul_eq_self hc).le)

/-- A set of fewer than `l` elements of a regular cardinal `l` has a strict upper bound. -/
theorem exists_strict_bound {l : Cardinal.{u}} (hl : l.IsRegular) {T : Set (Ix l)} (hT : #T < l) :
    ∃ b, ∀ a ∈ T, a < b := by
  by_contra! hc
  refine absurd (Order.cof_le (s := T) fun b => ?_) (not_le.2 ?_)
  · obtain ⟨a, ha, hba⟩ := hc b
    exact ⟨a, ha, hba⟩
  · rwa [cof_toType, hl.cof_ord]

/-- A singular cardinal is the limit of a nondecreasing sequence of length `cf κ` of infinite
cardinals which are at least the second successor of `cf κ`. -/
theorem exists_cofinal_cardinals {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ∃ m : κ.ord.cof.ord.ToType → Cardinal.{u}, Monotone m ∧ (∀ j, m j < κ) ∧ (∀ j, ℵ₀ ≤ m j) ∧
      (∀ j, Order.succ (Order.succ κ.ord.cof) ≤ m j) ∧ ∀ c < κ, ∀ i, ∃ j, i < j ∧ c ≤ m j := by
  have hlim : Order.IsSuccLimit κ.ord := isSuccLimit_ord hκ.aleph0_le
  have hcof : ℵ₀ ≤ κ.ord.cof := (isRegular_cof hlim).aleph0_le
  have hmax : NoMaxOrder κ.ord.cof.ord.ToType := Cardinal.noMaxOrder hcof
  have hord : ord #κ.ord.ToType = typeLT κ.ord.ToType := by rw [mk_ord_toType, type_toType]
  have hordJ : ord #κ.ord.cof.ord.ToType = typeLT κ.ord.cof.ord.ToType := by
    rw [mk_ord_toType, type_toType]
  have hmaxκ : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨s, hs, hsc⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [cof_toType] at hsc
  obtain ⟨e⟩ : Nonempty (κ.ord.cof.ord.ToType ≃ s) := by
    rw [← Cardinal.eq, mk_ord_toType, hsc]
  have hIio : ∀ x : κ.ord.ToType, #(Iio x) < κ := fun x => by
    simpa using mk_Iio_lt x hord
  have hIic : ∀ j : κ.ord.cof.ord.ToType, #(Iic j) < κ.ord.cof := by
    intro j
    obtain ⟨k, hk⟩ := exists_gt j
    refine (mk_le_mk_of_subset (Iic_subset_Iio.2 hk)).trans_lt ?_
    simpa using mk_Iio_lt k hordJ
  let g : κ.ord.cof.ord.ToType → Cardinal.{u} := fun j => ⨆ i : Iic j, #(Iio (e i).1)
  have hg : ∀ i j, i ≤ j → #(Iio (e i).1) ≤ g j := fun i j hij =>
    le_ciSup (f := fun i : Iic j => #(Iio (e i).1)) bddAbove_of_small ⟨i, hij⟩
  have hsucc : Order.succ (Order.succ κ.ord.cof) < κ :=
    hκ.isSuccLimit.succ_lt (hκ.isSuccLimit.succ_lt hκ.cof_ord_lt)
  have hle : κ.ord.cof ≤ Order.succ (Order.succ κ.ord.cof) :=
    (Order.le_succ _).trans (Order.le_succ _)
  refine ⟨fun j => max (Order.succ (Order.succ κ.ord.cof)) (g j), ?_, fun j => max_lt hsucc ?_,
    fun j => (hcof.trans hle).trans (le_max_left _ _), fun j => le_max_left _ _, ?_⟩
  · intro i j hij
    exact max_le_max le_rfl (ciSup_le' fun k => hg _ _ (le_trans k.2 hij))
  · exact iSup_lt_of_lt_cof_ord (hIic j) fun i => hIio _
  · intro c hc i
    obtain ⟨x, hx'⟩ : ∃ x : κ.ord.ToType, typein (α := κ.ord.ToType) LT.lt x = c.ord :=
      typein_surj _ ((ord_lt_ord.2 hc).trans_eq (type_toType _).symm)
    have hx : c ≤ #(Iio x) := by
      have h : (typein (α := κ.ord.ToType) LT.lt x).card = #(Iio x) := rfl
      rw [← h, hx', card_ord]
    obtain ⟨y, hy, hxy⟩ := hs x
    obtain ⟨j, hj⟩ := exists_gt (max i (e.symm ⟨y, hy⟩))
    refine ⟨j, (le_max_left _ _).trans_lt hj, le_max_of_le_right ?_⟩
    refine (hx.trans ?_).trans (hg _ _ ((le_max_right _ _).trans hj.le))
    rw [Equiv.apply_symm_apply]
    exact mk_le_mk_of_subset (Iio_subset_Iio hxy)

/-! ### Stages -/

/-- The data of one stage of the construction: a set of points, the guesses attached to them, the
answers given to the earlier stages, and new requests. The set `A i` contains the possible answers
to stage `i`. In order that the type of the data is the same for all stages, `label x` is a family
of functions `J → A i`; for a point `x` of stage `j` only the member `label x j` is used, which is a
guess of the answers given to stage `j` at the later stages. Of `answer` only the values at the
earlier stages are used. -/
structure Stage (J : Type u) (A : J → Type u) (V : Type u) where
  /-- the points chosen at the stage -/
  batch : Set V
  /-- the guesses attached to the points -/
  label : V → ∀ i, J → A i
  /-- the answers given to the earlier stages -/
  answer : ∀ i, A i
  /-- the new requests -/
  new : Set (Set V)

/-- Two different and incomparable points. -/
def Apart {V : Type u} (r : V → V → Prop) (x y : V) : Prop := x ≠ y ∧ ¬ r x y ∧ ¬ r y x

/-- Being apart is a symmetric relation. -/
theorem Apart.symm {V : Type u} {r : V → V → Prop} {x y : V} (h : Apart r x y) : Apart r y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

section stages

variable {J : Type u} {A : J → Type u} {V : Type u} [LinearOrder J]

/-- The points of stage `i` whose guesses agree with the answers given before stage `j`. -/
def early (D : J → Stage J A V) (i j : J) : Set V :=
  {x | x ∈ (D i).batch ∧ ∀ k, i < k → k < j → (D i).label x i k = (D k).answer i}

/-- The points of the stages before `j` that survive if the vector `v` of answers is given at
stage `j`. -/
def chosen (D : J → Stage J A V) (j : J) (v : ∀ i, A i) : Set V :=
  {x | ∃ i < j, x ∈ early D i j ∧ (D i).label x i j = v i}

/-- The whole set and the requests of the stages in `I`. -/
def requests (D : J → Stage J A V) (I : Set J) : Set (Set V) :=
  {R | R = Set.univ ∨ ∃ i ∈ I, R ∈ (D i).new}

/-- The points of `R` which are apart from all points that survive the vector `v` of answers. -/
def rest (r : V → V → Prop) (D : J → Stage J A V) (j : J) (R : Set V) (v : ∀ i, A i) : Set V :=
  {x | x ∈ R ∧ ∀ u ∈ chosen D j v, Apart r u x}

/-- The invariant at stage `j`. Here `m j` is the bound on the number of requests, and `S j` is the
set of the guesses which are attached to the points of stage `j`. -/
structure Good [LinearOrder V] [WellFoundedLT V] (κ : Cardinal.{u}) (r : V → V → Prop)
    (m : J → Cardinal.{u}) (S : ∀ i, Set (J → A i)) (j : J) (D : J → Stage J A V)
    (d : Stage J A V) : Prop where
  /-- the new points form an antichain -/
  anti : ∀ x ∈ d.batch, ∀ y ∈ d.batch, ¬ r x y
  /-- there are fewer than `κ` new points -/
  small : #d.batch < κ
  /-- the new points are apart from the surviving points -/
  apart : ∀ x ∈ chosen D j d.answer, ∀ y ∈ d.batch, Apart r x y
  /-- every guess in `S j` is attached to many points of every earlier request -/
  large : ∀ s ∈ S j, ∀ R ∈ requests D (Iio j),
    m j ≤ #{x | x ∈ d.batch ∧ x ∈ R ∧ d.label x j = s}
  /-- there are few new requests -/
  new_card : #d.new ≤ m j
  /-- the new requests are requests -/
  new_type : ∀ R ∈ d.new, ∃ η, κ.ord ≤ η ∧ typeLT R = ω ^ η
  /-- the points of the new requests are apart from the surviving points -/
  new_apart : ∀ x ∈ chosen D j d.answer, ∀ R ∈ d.new, ∀ y ∈ R, Apart r x y
  /-- fullness in an earlier request reduces to fullness in new requests of smaller type -/
  expand : ∀ R ∈ requests D (Iio j), ∀ η, typeLT R = ω ^ η → κ.ord < η → expansionCost η ≤ m j →
    ∃ C ⊆ d.new, (∀ K ∈ C, ∃ ξ < η, κ.ord ≤ ξ ∧ typeLT K = ω ^ ξ) ∧
      ∀ W : Set V, (∀ K ∈ C, typeLT K ≤ typeLT (W ∩ K : Set V)) →
        ω ^ η ≤ typeLT (W ∩ R : Set V)

/-- `early D i j` depends only on the data at the stages before `j`. -/
theorem early_congr {D D' : J → Stage J A V} {j : J} (h : ∀ i < j, D i = D' i) {i : J}
    (hi : i < j) : early D i j = early D' i j := by
  ext x
  simp only [early, mem_ofPred_eq, h i hi]
  refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun _ =>
    forall_congr' fun hk => ?_
  rw [h k hk]

/-- `chosen D j v` depends only on the data at the stages before `j`. -/
theorem chosen_congr {D D' : J → Stage J A V} {j : J} (h : ∀ i < j, D i = D' i) (v : ∀ i, A i) :
    chosen D j v = chosen D' j v := by
  ext x
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [early_congr h hi, h i hi]

omit [LinearOrder J] in
/-- `requests D I` depends only on the data at the stages in `I`. -/
theorem requests_congr {D D' : J → Stage J A V} {I : Set J} (h : ∀ i ∈ I, D i = D' i) :
    requests D I = requests D' I := by
  ext R
  refine or_congr_right (exists_congr fun i => and_congr_right fun hi => ?_)
  rw [h i hi]

/-- The invariant at stage `j` depends only on the data at the stages up to `j`. -/
theorem Good.congr [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}} {r : V → V → Prop}
    {m : J → Cardinal.{u}} {S : ∀ i, Set (J → A i)} {j : J} {D D' : J → Stage J A V}
    {d : Stage J A V}
    (h : ∀ i < j, D i = D' i) (hd : Good κ r m S j D d) : Good κ r m S j D' d := by
  have h₁ := chosen_congr h d.answer
  have h₂ : requests D (Iio j) = requests D' (Iio j) := requests_congr h
  obtain ⟨a, b, c, e, f, g, i, k⟩ := hd
  rw [h₁] at c i
  rw [h₂] at e k
  exact ⟨a, b, c, e, f, g, i, k⟩

omit [LinearOrder J] in
/-- The number of requests. -/
theorem mk_requests_le {D : J → Stage J A V} {I : Set J} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hJ : #J ≤ c) (h : ∀ i ∈ I, #(D i).new ≤ c) : #(requests D I) ≤ c := by
  have hsub : requests D I ⊆ {Set.univ} ∪ ⋃ i : I, (D i).new := by
    rintro R (rfl | ⟨i, hi, hR⟩)
    · exact .inl rfl
    · exact .inr (mem_iUnion.2 ⟨⟨i, hi⟩, hR⟩)
  refine (mk_le_mk_of_subset hsub).trans ((mk_union_le _ _).trans (add_le_of_le hc ?_ ?_))
  · rw [mk_singleton]
    exact one_le_aleph0.trans hc
  · exact mk_iUnion_le_of_le hc ((mk_set_le I).trans hJ) _ fun i => h i i.2

/-! ### One stage -/

section step

variable [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}} {G : SimpleGraph V}
  {r : V → V → Prop} {m : J → Cardinal.{u}} {S : ∀ i, Set (J → A i)} {j : J}
  {D : J → Stage J A V}

omit [LinearOrder V] [WellFoundedLT V] in
/-- A point surviving up to stage `j` survives the answers of every earlier stage. -/
theorem mem_chosen_of_early {i k j : J} (hik : i < k) (hkj : k < j) {x : V}
    (hx : x ∈ early D i j) : x ∈ chosen D k (D k).answer :=
  ⟨i, hik, ⟨hx.1, fun l h₁ h₂ => hx.2 l h₁ (h₂.trans hkj)⟩, hx.2 k hik hkj⟩

/-- Points of different earlier stages which survive up to stage `j` are apart. -/
theorem apart_of_early (hD : ∀ i < j, Good κ r m S i D (D i)) {i k : J} (hi : i < j) (hk : k < j)
    (hik : i ≠ k) {x y : V} (hx : x ∈ early D i j) (hy : y ∈ early D k j) : Apart r x y := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact (hD k hk).apart x (mem_chosen_of_early h hk hx) y hy.1
  · exact ((hD i hi).apart y (mem_chosen_of_early h hi hy) x hx.1).symm

/-- The points surviving up to stage `j` are pairwise incomparable. -/
theorem not_rel_of_early (hD : ∀ i < j, Good κ r m S i D (D i)) {i k : J} (hi : i < j)
    (hk : k < j) {x y : V} (hx : x ∈ early D i j) (hy : y ∈ early D k j) : ¬ r x y := by
  by_cases hik : i = k
  · subst hik
    exact (hD i hi).anti x hx.1 y hy.1
  · exact (apart_of_early hD hi hk hik hx hy).2.1

/-- The points below or equal to a point surviving up to stage `j`. -/
def shadow (r : V → V → Prop) (D : J → Stage J A V) (j : J) : Set V :=
  ⋃ i : Iio j, ⋃ u : early D i j, insert u.1 {x | r x u}

/-- The shadow has size less than `κ`. -/
theorem mk_shadow_lt (hr : NormalOrder G r) (hunc : ℵ₀ < κ) (hj : #(Iio j) < κ.ord.cof)
    (hD : ∀ i < j, Good κ r m S i D (D i)) : #(shadow r D j) < κ := by
  refine mk_iUnion_lt_of_lt_cof hunc hj _ fun i => ?_
  have hi : #(early D i j) < κ :=
    (mk_le_mk_of_subset fun _ (hx : _ ∈ early D i j) => hx.1).trans_lt (hD i i.2).small
  refine (mk_iUnion_le_of_le (c := max ℵ₀ #(early D i j)) (le_max_left _ _) (le_max_right _ _) _
    fun u => ?_).trans_lt (max_lt hunc hi)
  exact (((hr.finite_below u).insert u.1).countable.le_aleph0).trans (le_max_left _ _)

/-- If two vectors of answers differ at all relevant stages, then every point of `R` outside the
shadow belongs to one of the two sets `rest`. -/
theorem mem_rest_or (hr : NormalOrder G r) (hD : ∀ i < j, Good κ r m S i D (D i)) {R : Set V}
    (hR : R ∈ requests D (Iio j)) {v w : ∀ i, A i}
    (hvw : ∀ i < j, R ∈ requests D (Iic i) → v i ≠ w i) {x : V} (hx : x ∈ R)
    (hxs : x ∉ shadow r D j) : x ∈ rest r D j R v ∨ x ∈ rest r D j R w := by
  have hsh : ∀ i < j, ∀ u ∈ early D i j, u ≠ x ∧ ¬ r x u := by
    intro i hi u hu
    have h : x ∉ insert u {x | r x u} := fun h =>
      hxs (mem_iUnion.2 ⟨⟨i, hi⟩, mem_iUnion.2 ⟨⟨u, hu⟩, h⟩⟩)
    exact ⟨fun he => h (.inl he.symm), fun hxu => h (.inr hxu)⟩
  have hbelow : ∀ z : ∀ i, A i, x ∉ rest r D j R z →
      ∃ i < j, ∃ u ∈ early D i j, (D i).label u i j = z i ∧ r u x := by
    intro z hz
    by_contra! hc
    refine hz ⟨hx, ?_⟩
    rintro u ⟨i, hi, hu, hl⟩
    exact ⟨(hsh i hi u hu).1, hc i hi u hu hl, (hsh i hi u hu).2⟩
  by_contra! hc
  obtain ⟨i, hi, u, hu, hlu, hux⟩ := hbelow v hc.1
  obtain ⟨k, hk, u', hu', hlu', hux'⟩ := hbelow w hc.2
  have huu : u = u' := by
    rcases hr.chain_below hux hux' with h | h | h
    · exact h
    · exact absurd h (not_rel_of_early hD hi hk hu hu')
    · exact absurd h (not_rel_of_early hD hk hi hu' hu)
  subst huu
  have hik : i = k := by
    by_contra hik
    exact (apart_of_early hD hi hk hik hu hu').1 rfl
  subst hik
  refine hvw i hi ?_ (hlu.symm.trans hlu')
  rcases hR with hR | ⟨h, hh, hR⟩
  · exact .inl hR
  · by_cases hhi : h ≤ i
    · exact .inr ⟨h, hhi, hR⟩
    · exact absurd hux ((hD h hh).new_apart u (mem_chosen_of_early (not_le.1 hhi) hh hu) R hR x
        hx).2.1

/-- There are bounds at stage `j` such that all answers above the bounds leave a full part of every
request. For every request for which some vector of answers is bad, one bad vector is chosen; the
bounds ensure that the answers differ from the chosen vectors at all relevant stages. -/
theorem exists_bounds [∀ i, LinearOrder (A i)] [∀ i, Nonempty (A i)] (hr : NormalOrder G r)
    (hunc : ℵ₀ < κ) (hj : #(Iio j) < κ.ord.cof) (hm : Monotone m) (hm₀ : ∀ i, ℵ₀ ≤ m i)
    (hmJ : ∀ i, #J ≤ m i) (hA : ∀ i, ∀ T : Set (A i), #T ≤ m i → ∃ b, ∀ a ∈ T, a < b)
    (hV : ∃ η, κ.ord ≤ η ∧ typeLT (univ : Set V) = ω ^ η)
    (hD : ∀ i < j, Good κ r m S i D (D i)) :
    ∃ β : ∀ i, A i, ∀ q : ∀ i, A i, (∀ i < j, β i < q i) →
      ∀ R ∈ requests D (Iio j), typeLT R ≤ typeLT (rest r D j R q) := by
  classical
  have hw : ∀ R : Set V, ∃ w : ∀ i, A i, (∃ v, ¬ typeLT R ≤ typeLT (rest r D j R v)) →
      ¬ typeLT R ≤ typeLT (rest r D j R w) := by
    intro R
    by_cases h : ∃ v, ¬ typeLT R ≤ typeLT (rest r D j R v)
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun h' => absurd h' h⟩
  choose w hw using hw
  have hβ : ∀ i, ∃ b, i < j → ∀ R ∈ requests D (Iic i), w R i < b := by
    intro i
    by_cases hi : i < j
    · obtain ⟨b, hb⟩ := hA i ((fun R => w R i) '' requests D (Iic i))
        (mk_image_le.trans (mk_requests_le (hm₀ i) (hmJ i) fun k hk =>
          (hD k (lt_of_le_of_lt hk hi)).new_card.trans (hm hk)))
      exact ⟨b, fun _ R hR => hb _ ⟨R, hR, rfl⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hi⟩
  choose β hβ using hβ
  refine ⟨β, fun q hq R hR => ?_⟩
  by_contra hbad
  have hwR := hw R ⟨q, hbad⟩
  obtain ⟨η, hη, hRη⟩ : ∃ η, κ.ord ≤ η ∧ typeLT R = ω ^ η := by
    rcases hR with rfl | ⟨i, hi, hR⟩
    · exact hV
    · exact (hD i hi).new_type R hR
  have hsub : R \ shadow r D j ⊆ rest r D j R (w R) ∪ rest r D j R q := fun x hx =>
    mem_rest_or hr hD hR (fun i hi hRi => ((hβ i hi R hRi).trans (hq i hi)).ne) hx.1 hx.2
  have h := opow_le_type_diff hunc hη hRη.ge (mk_shadow_lt hr hunc hj hD)
  rw [hRη] at hbad hwR
  rcases opow_le_type_union η (h.trans (type_mono hsub)) with h | h
  exacts [hwR h, hbad h]

end step

end stages

/-! ### New requests and new points -/

/-- New requests: for every set `R` of a family there are new sets inside `F R ⊆ R`, such that a
set which is full in the new sets is full in `R`. -/
theorem exists_children {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ c : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hc : ℵ₀ ≤ c) {Y : Set (Set V)} (hY : #Y ≤ c) (F : Set V → Set V)
    (hF : ∀ R, F R ⊆ R) (hfull : ∀ R ∈ Y, typeLT R ≤ typeLT (F R)) :
    ∃ N : Set (Set V), #N ≤ c ∧ (∀ K ∈ N, ∃ η, κ.ord ≤ η ∧ typeLT K = ω ^ η) ∧
      (∀ K ∈ N, ∃ R ∈ Y, K ⊆ F R) ∧
      ∀ R ∈ Y, ∀ η, typeLT R = ω ^ η → κ.ord < η → expansionCost η ≤ c →
        ∃ C ⊆ N, (∀ K ∈ C, ∃ ξ < η, κ.ord ≤ ξ ∧ typeLT K = ω ^ ξ) ∧
          ∀ W : Set V, (∀ K ∈ C, typeLT K ≤ typeLT (W ∩ K : Set V)) →
            ω ^ η ≤ typeLT (W ∩ R : Set V) := by
  have key : ∀ R : Y, ∃ C : Set (Set V), #C ≤ c ∧ (∀ K ∈ C, ∃ η, κ.ord ≤ η ∧ typeLT K = ω ^ η) ∧
      (∀ K ∈ C, K ⊆ F R) ∧ ∀ η, typeLT R.1 = ω ^ η → κ.ord < η → expansionCost η ≤ c →
        (∀ K ∈ C, ∃ ξ < η, κ.ord ≤ ξ ∧ typeLT K = ω ^ ξ) ∧
          ∀ W : Set V, (∀ K ∈ C, typeLT K ≤ typeLT (W ∩ K : Set V)) →
            ω ^ η ≤ typeLT (W ∩ R.1 : Set V) := by
    rintro ⟨R, hR⟩
    by_cases h : ∃ η, typeLT R = ω ^ η ∧ κ.ord < η ∧ expansionCost η ≤ c
    · obtain ⟨η, hRη, hη, hηc⟩ := h
      obtain ⟨I, ξ, K, hI, hK, hW⟩ := exists_expansion hunc hη (hRη.ge.trans (hfull R hR))
      choose K' hK' hKξ using fun i => exists_subset_type_eq (hK i).2.2.2
      refine ⟨range K', mk_range_le.trans (hI.trans hηc), ?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨ξ i, (hK i).2.1, hKξ i⟩
      · rintro _ ⟨i, rfl⟩
        exact (hK' i).trans (hK i).1
      · intro η' hRη' _ _
        obtain rfl : η' = η := (opow_right_inj one_lt_omega0).1 (hRη'.symm.trans hRη)
        refine ⟨?_, fun W h => ?_⟩
        · rintro _ ⟨i, rfl⟩
          exact ⟨ξ i, (hK i).2.2.1, (hK i).2.1, hKξ i⟩
        · refine (hW W fun i => ?_).trans (type_mono (inter_subset_inter_right W (hF R)))
          rw [← hKξ i]
          exact (h _ ⟨i, rfl⟩).trans (type_mono (inter_subset_inter_right W (hK' i)))
    · refine ⟨∅, by simp, by simp, by simp, fun η h₁ h₂ h₃ => absurd ⟨η, h₁, h₂, h₃⟩ h⟩
  choose C hC₁ hC₂ hC₃ hC₄ using key
  refine ⟨⋃ R, C R, mk_iUnion_le_of_le hc hY _ hC₁, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨R, hR⟩ := mem_iUnion.1 hK
    exact hC₂ R K hR
  · intro K hK
    obtain ⟨R, hR⟩ := mem_iUnion.1 hK
    exact ⟨R, R.2, hC₃ R K hR⟩
  · intro R hR η h₁ h₂ h₃
    exact ⟨C ⟨R, hR⟩, subset_iUnion _ _, hC₄ ⟨R, hR⟩ η h₁ h₂ h₃⟩

/-- New points: an antichain whose points carry guesses such that every guess in `S` is attached to
many points of every set `F R`. -/
theorem exists_batch {Q V : Type u} [Nonempty Q] {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {κ c e : Cardinal.{u}} (hκ : Order.IsSuccLimit κ) (hc : ℵ₀ ≤ c)
    (hce : c ≤ e) (heκ : e < κ) {S : Set Q} (hS : #S ≤ e) {Y : Set (Set V)} (hY : #Y ≤ c)
    (F : Set V → Set V) (hF : ∀ R, F R ⊆ R) (hcard : ∀ R ∈ Y, κ ≤ #(F R)) :
    ∃ (B : Set V) (l : V → Q), (∀ x ∈ B, ∀ y ∈ B, ¬ r x y) ∧ #B < κ ∧
      (∀ x ∈ B, ∃ R ∈ Y, x ∈ F R) ∧
      ∀ s ∈ S, ∀ R ∈ Y, c ≤ #{x | x ∈ B ∧ x ∈ R ∧ l x = s} := by
  classical
  have he : ℵ₀ ≤ e := hc.trans hce
  have hT : #(Y × S) ≤ e := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (hY.trans hce) hS).trans (mul_eq_self he).le
  obtain ⟨Z, hZ, hZc, hZd, hZa⟩ := hr.thin_family (isRegular_succ he)
    (Order.lt_succ_iff.2 he) (Order.lt_succ_iff.2 hT) (fun t : Y × S => F t.1)
    (fun t => (Order.succ_le_of_lt heκ).trans (hcard t.1 t.1.2))
  let l : V → Q := fun x => if h : ∃ t, x ∈ Z t then h.choose.2 else Classical.arbitrary Q
  have hl : ∀ t, ∀ x ∈ Z t, l x = t.2 := by
    intro t x hx
    have h : ∃ t, x ∈ Z t := ⟨t, hx⟩
    have ht : h.choose = t := by
      by_contra hne
      exact Set.disjoint_left.1 (hZd _ _ hne) h.choose_spec hx
    simp only [l, dite_eq_left h, ht]
  refine ⟨⋃ t, Z t, l, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨s, hs⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 hy
    exact hZa s t x hs y ht
  · refine (mk_iUnion_le_of_le (c := Order.succ e) (he.trans (Order.le_succ _))
      (hT.trans (Order.le_succ _)) Z fun t => (hZc t).le).trans_lt ?_
    exact hκ.succ_lt heκ
  · intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    exact ⟨t.1, t.1.2, hZ t ht⟩
  · intro s hs R hR
    exact (hce.trans (Order.le_succ _)).trans ((hZc (⟨R, hR⟩, ⟨s, hs⟩)).ge.trans
      (mk_le_mk_of_subset fun x hx => ⟨mem_iUnion.2 ⟨_, hx⟩, hF R (hZ _ hx), hl _ x hx⟩))

/-- The construction can be continued at every stage, whatever the answers above the bounds are. -/
theorem exists_stage {J : Type u} {A : J → Type u} {V : Type u} [LinearOrder J]
    [∀ i, LinearOrder (A i)] [∀ i, Nonempty (A i)] [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{u}} {G : SimpleGraph V} {r : V → V → Prop} {m : J → Cardinal.{u}}
    {S : ∀ i, Set (J → A i)} (hr : NormalOrder G r) (hunc : ℵ₀ < κ) (hκ : Order.IsSuccLimit κ)
    (hJ : ∀ j : J, #(Iio j) < κ.ord.cof) (hm : Monotone m) (hm₀ : ∀ i, ℵ₀ ≤ m i)
    (hmJ : ∀ i, #J ≤ m i) (hmκ : ∀ i, m i < κ)
    (hA : ∀ i, ∀ T : Set (A i), #T ≤ m i → ∃ b, ∀ a ∈ T, a < b)
    (hS : ∀ i, #(S i) ≤ Order.succ (m i)) (hV : ∃ η, κ.ord ≤ η ∧ typeLT (univ : Set V) = ω ^ η)
    (j : J) (D : J → Stage J A V) (hD : ∀ i < j, Good κ r m S i D (D i)) :
    ∃ β : ∀ i, A i, ∀ q : ∀ i, A i, (∀ i < j, β i < q i) →
      ∃ d, Good κ r m S j D d ∧ ∀ i < j, d.answer i = q i := by
  classical
  obtain ⟨β, hβ⟩ := exists_bounds hr hunc (hJ j) hm hm₀ hmJ hA hV hD
  refine ⟨β, fun q hq => ?_⟩
  have hfull := hβ q hq
  have hsub : ∀ R, rest r D j R q ⊆ R := fun R x hx => hx.1
  have hY : #(requests D (Iio j)) ≤ m j :=
    mk_requests_le (hm₀ j) (hmJ j) fun i hi => (hD i hi).new_card.trans (hm (le_of_lt hi))
  have hcard : ∀ R ∈ requests D (Iio j), κ ≤ #(rest r D j R q) := by
    intro R hR
    obtain ⟨η, hη, hRη⟩ : ∃ η, κ.ord ≤ η ∧ typeLT R = ω ^ η := by
      rcases hR with rfl | ⟨i, hi, hR⟩
      · exact hV
      · exact (hD i hi).new_type R hR
    exact le_mk_of_opow_le hunc hη (hRη.ge.trans (hfull R hR))
  obtain ⟨N, hN₁, hN₂, hN₃, hN₄⟩ :=
    exists_children hunc (hm₀ j) hY (fun R => rest r D j R q) hsub hfull
  obtain ⟨B, l, hB₁, hB₂, hB₃, hB₄⟩ :=
    exists_batch hr hκ (hm₀ j) (Order.le_succ _) (hκ.succ_lt (hmκ j)) (hS j) hY
      (fun R => rest r D j R q) hsub hcard
  let label : V → ∀ i, J → A i :=
    fun x => Function.update (fun _ _ => Classical.arbitrary _) j (l x)
  have hlabel : ∀ x, label x j = l x := fun x => Function.update_self _ _ _
  refine ⟨⟨B, label, q, N⟩, ⟨hB₁, hB₂, ?_, ?_, hN₁, hN₂, ?_, hN₄⟩, fun _ _ => rfl⟩
  · intro x hx y hy
    obtain ⟨R, -, hR⟩ := hB₃ y hy
    exact hR.2 x hx
  · simpa only [hlabel] using hB₄
  · intro x hx K hK y hy
    obtain ⟨R, -, hR⟩ := hN₃ K hK
    exact (hR hy).2 x hx

/-! ### The antichain -/

/-- If `V` has type `ω ^ δ`, where `|δ| = κ` is an uncountable singular cardinal, then every normal
order on `V` has an antichain of type `ω ^ δ`. It consists of the points `x` of all stages `i` whose
guess is correct at all later stages, that is, equal to the row `q i` of the answers. -/
theorem exists_antichain {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular) {δ : Ordinal.{u}} (hδ : δ.card = κ)
    (hV : typeLT V = ω ^ δ) {G : SimpleGraph V} {r : V → V → Prop} (hr : NormalOrder G r) :
    ∃ W : Set V, (∀ x ∈ W, ∀ y ∈ W, ¬ r x y) ∧ typeLT W = ω ^ δ := by
  have hκ : κ.IsSingular := .of_not_isRegular hunc.le hsing
  obtain ⟨m, hm, hmκ, hm₀, hmJ, hmc⟩ := exists_cofinal_cardinals hκ
  have hJ : #κ.ord.cof.ord.ToType = κ.ord.cof := mk_ord_toType _
  have hτ : κ.ord.cof.IsRegular := isRegular_cof (isSuccLimit_ord hunc.le)
  have hmτ : ∀ i, κ.ord.cof ≤ m i := fun i =>
    ((Order.le_succ _).trans (Order.le_succ _)).trans (hmJ i)
  have hreg : ∀ i, (Order.succ (m i)).IsRegular := fun i => isRegular_succ (hm₀ i)
  have hne : ∀ i, Nonempty (Ix (Order.succ (m i))) := fun i => mk_ne_zero_iff.1 (by
    rw [mk_ord_toType]
    exact (hreg i).pos.ne')
  have hV' : typeLT (univ : Set V) = ω ^ δ := type_univ_set.trans hV
  have hκδ : κ.ord ≤ δ := ord_le.2 hδ.ge
  obtain ⟨S, hS, hplay⟩ := exists_play hτ (fun i => Order.succ (m i)) hreg
    (fun i => Order.lt_succ_iff.2 (hmJ i))
  have hstage : Nonempty (Stage (Ix κ.ord.cof) (fun i => Ix (Order.succ (m i))) V) :=
    ⟨⟨∅, fun _ _ _ => Classical.arbitrary _, fun _ => Classical.arbitrary _, ∅⟩⟩
  obtain ⟨q, hqS, D, hDq⟩ := hplay (Stage (Ix κ.ord.cof) (fun i => Ix (Order.succ (m i))) V)
    (fun j f v d => Good κ r m S j f d ∧ ∀ i < j, d.answer i = v i)
    (fun j f g v w d hfg hvw hd => ⟨hd.1.congr hfg, fun i hi => (hd.2 i hi).trans (hvw i hi)⟩)
    (fun j f hf => exists_stage hr hunc hκ.isSuccLimit
      (fun j => by simpa using mk_Iio_lt j (by rw [mk_ord_toType, type_toType])) hm hm₀
      (fun i => hJ.le.trans (hmτ i)) hmκ
      (fun i T hT => exists_strict_bound (hreg i) (Order.lt_succ_iff.2 hT)) hS ⟨δ, hκδ, hV'⟩ j f
      fun i hi => (hf i hi).choose_spec.1)
  have hD : ∀ j, Good κ r m S j D (D j) := fun j => (hDq j).1
  have hans : ∀ k, ∀ i < k, (D k).answer i = q i k := fun k => (hDq k).2
  let W : Set V := {x | ∃ i, x ∈ (D i).batch ∧ ∀ k, i < k → (D i).label x i k = (D k).answer i}
  have hWa : ∀ i k x y, i < k → x ∈ (D i).batch →
      (∀ l, i < l → (D i).label x i l = (D l).answer i) → y ∈ (D k).batch → Apart r x y :=
    fun i k x y hik hx hl hy =>
      (hD k).apart x ⟨i, hik, ⟨hx, fun l h _ => hl l h⟩, hl k hik⟩ y hy
  have hWfull : ∀ η, κ.ord ≤ η → ∀ i, ∀ R ∈ requests D (Iio i), typeLT R = ω ^ η →
      ω ^ η ≤ typeLT (W ∩ R : Set V) := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
      intro hη i R hR hRη
      have hmono : ∀ {i j}, i < j → requests D (Iio i) ⊆ requests D (Iio j) := by
        rintro i j hij S (rfl | ⟨k, hk, hS⟩)
        exacts [.inl rfl, .inr ⟨k, lt_trans hk hij, hS⟩]
      rcases hη.eq_or_lt with rfl | hη'
      · rw [omega0_opow_ord hunc, ord_le]
        suffices h : κ ≤ #(W ∩ R : Set V) by simpa using h
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨j, hij, hcj⟩ := hmc _ (hκ.isSuccLimit.succ_lt hc) i
        refine (Order.lt_succ c).trans_le (hcj.trans (((hD j).large (q j) (hqS j) R
          (hmono hij hR)).trans (mk_le_mk_of_subset ?_)))
        rintro x ⟨hx, hxR, hl⟩
        exact ⟨⟨j, hx, fun k hk => by rw [hl, hans k j hk]⟩, hxR⟩
      · have hηδ : η ≤ δ := by
          rw [← opow_le_opow_iff_right one_lt_omega0, ← hRη, ← hV]
          exact type_set_le R
        obtain ⟨j, hij, hcj⟩ := hmc _
          (expansionCost_lt hunc hsing ((card_le_card hηδ).trans hδ.le)) i
        obtain ⟨C, hCN, hC, hCW⟩ := (hD j).expand R (hmono hij hR) η hRη hη' hcj
        refine hCW W fun K hK => ?_
        obtain ⟨ξ, hξη, hξ, hKξ⟩ := hC K hK
        obtain ⟨k, hjk, -⟩ := hmc 0 hκ.pos j
        rw [hKξ]
        exact ih ξ hξη hξ k K (.inr ⟨j, hjk, hCN hK⟩) hKξ
  have hJ₀ : Nonempty κ.ord.cof.ord.ToType := mk_ne_zero_iff.1 (by
    rw [mk_ord_toType]
    exact (cof_pos.2 (Cardinal.ord_pos.2 hκ.pos)).ne')
  obtain ⟨j⟩ := hJ₀
  refine ⟨W, ?_, le_antisymm ((type_set_le W).trans hV.le) ?_⟩
  · rintro x ⟨i, hx, hxl⟩ y ⟨k, hy, hyl⟩
    rcases lt_trichotomy i k with h | rfl | h
    · exact (hWa i k x y h hx hxl hy).2.1
    · exact (hD i).anti x hx y hy
    · exact (hWa k i y x h hy hyl hx).2.2
  · have h := hWfull δ hκδ j Set.univ (.inl rfl) hV'
    rwa [inter_univ] at h

end Singular

/-- `P(ω ^ δ)` holds for all ordinals `δ` whose cardinality is an uncountable singular cardinal. -/
theorem positive_of_singular {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    {δ : Ordinal.{u}} (hδ : δ.card = κ) : HasPathOrIndepSetOfType (ω ^ δ) := by
  refine (positive_iff_of_type (type_toType _)).2 fun G hG => ?_
  obtain ⟨r, hr⟩ := exists_normalOrder G hG
  obtain ⟨W, hW, hWδ⟩ := Singular.exists_antichain hunc hsing hδ (type_toType _) hr
  exact ⟨W, hr.isIndepSet hW, hWδ⟩

end RaylessOrdinals
