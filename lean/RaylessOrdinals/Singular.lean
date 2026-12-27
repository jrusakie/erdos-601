import RaylessOrdinals.Thinning

/-!
# Exponents of singular cardinality

If `κ` is singular, `μ ^ cf κ < κ` for all `μ < κ`, and `|δ| = κ`, then `P(ω ^ δ)` holds.

An antichain of type `ω ^ δ` is constructed in `cf κ` stages. A *request* is a set of type `ω ^ η`
with `κ ≤ η`; the antichain has to be full in every request. Every stage chooses fewer than `κ`
points, a large number from every request made before. Each point carries a guess of the answers
that the later stages will give to its stage, and only the points with correct guesses survive.
The answers are chosen in such a way that every request keeps a full part whose points are
incomparable with all surviving points; the new points and the new requests are taken from these
parts. The invariants (a)–(d) of the construction are collected in the structure `Singular.Good`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Singular

open SetTypes

/-! ### Recursion with invariants -/

/-- Recursion on a well-ordered set with an invariant. If data at the stages before `j` which
satisfy the invariant `P` can always be continued at `j`, then there are data satisfying `P` at all
stages. -/
theorem exists_recursion {J : Type u} [LinearOrder J] [WellFoundedLT J] {D : Type v} [Nonempty D]
    (P : J → (J → D) → D → Prop)
    (hcongr : ∀ j f g d, (∀ i < j, f i = g i) → P j f d → P j g d)
    (step : ∀ j f, (∀ i < j, P i f (f i)) → ∃ d, P j f d) : ∃ f : J → D, ∀ j, P j f (f j) := by
  classical
  let ext (j : J) (g : ∀ i, i < j → D) : J → D :=
    fun i => if h : i < j then g i h else Classical.arbitrary D
  let F (j : J) (g : ∀ i, i < j → D) : D :=
    if h : ∃ d, P j (ext j g) d then h.choose else Classical.arbitrary D
  let f : J → D := WellFounded.fix (wellFounded_lt (α := J)) F
  have hf : ∀ j, f j = F j fun i _ => f i := fun j => WellFounded.fix_eq _ F j
  refine ⟨f, fun j => ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he : ∀ i < j, f i = ext j (fun i _ => f i) i := fun i hi => by simp [ext, hi]
    obtain ⟨d, hd⟩ := step j f ih
    have h : ∃ d, P j (ext j fun i _ => f i) d := ⟨d, hcongr j _ _ d he hd⟩
    have hfj : f j = h.choose := by
      rw [hf j]
      exact dite_eq_left h
    rw [hfj]
    exact hcongr j _ _ _ (fun i hi => (he i hi).symm) h.choose_spec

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

/-- A singular cardinal is the limit of a nondecreasing sequence of length `cf κ` of infinite
cardinals which are at least `cf κ`. -/
theorem exists_cofinal_cardinals {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ∃ m : κ.ord.cof.ord.ToType → Cardinal.{u}, Monotone m ∧ (∀ j, m j < κ) ∧ (∀ j, ℵ₀ ≤ m j) ∧
      (∀ j, κ.ord.cof ≤ m j) ∧ ∀ c < κ, ∀ i, ∃ j, i < j ∧ c ≤ m j := by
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
  refine ⟨fun j => max κ.ord.cof (g j), ?_, fun j => max_lt hκ.cof_ord_lt ?_,
    fun j => hcof.trans (le_max_left _ _), fun j => le_max_left _ _, ?_⟩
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

/-- The data chosen at one stage of the construction: a set of points, a function which assigns to
every point a guess of the later answers, answers to the earlier stages, and new requests. -/
structure Stage (J A V : Type u) where
  /-- the points chosen at the stage -/
  batch : Set V
  /-- the guesses attached to the points -/
  label : V → J → A
  /-- the answers given to the earlier stages -/
  answer : J → A
  /-- the new requests -/
  new : Set (Set V)

/-- Two different and incomparable points. -/
def Apart {V : Type u} (r : V → V → Prop) (x y : V) : Prop := x ≠ y ∧ ¬ r x y ∧ ¬ r y x

/-- Being apart is a symmetric relation. -/
theorem Apart.symm {V : Type u} {r : V → V → Prop} {x y : V} (h : Apart r x y) : Apart r y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

section stages

variable {J A V : Type u} [LinearOrder J]

/-- The points of stage `i` whose guesses agree with the answers given before stage `j`. -/
def early (D : J → Stage J A V) (i j : J) : Set V :=
  {x | x ∈ (D i).batch ∧ ∀ k, i < k → k < j → (D i).label x k = (D k).answer i}

/-- The points of the stages before `j` that survive if the vector `v` of answers is given at
stage `j`. -/
def chosen (D : J → Stage J A V) (j : J) (v : J → A) : Set V :=
  {x | ∃ i < j, x ∈ early D i j ∧ (D i).label x j = v i}

/-- The whole set and the requests of the stages in `I`. -/
def requests (D : J → Stage J A V) (I : Set J) : Set (Set V) :=
  {R | R = Set.univ ∨ ∃ i ∈ I, R ∈ (D i).new}

/-- The points of `R` which are apart from all points that survive the vector `v` of answers. -/
def rest (r : V → V → Prop) (D : J → Stage J A V) (j : J) (R : Set V) (v : J → A) : Set V :=
  {x | x ∈ R ∧ ∀ u ∈ chosen D j v, Apart r u x}

/-- The invariant at stage `j`. Here `m j` is the bound on the number of requests, and `L j` is the
set of the answers which are allowed for stage `j`. -/
structure Good [LinearOrder V] [WellFoundedLT V] (κ : Cardinal.{u}) (r : V → V → Prop)
    (m : J → Cardinal.{u}) (L : J → Set A) (j : J) (D : J → Stage J A V) (d : Stage J A V) :
    Prop where
  /-- the new points form an antichain -/
  anti : ∀ x ∈ d.batch, ∀ y ∈ d.batch, ¬ r x y
  /-- there are fewer than `κ` new points -/
  small : #d.batch < κ
  /-- the new points are apart from the surviving points -/
  apart : ∀ x ∈ chosen D j d.answer, ∀ y ∈ d.batch, Apart r x y
  /-- every guess is attached to many points of every earlier request -/
  large : ∀ s : J → A, (∀ k, j < k → s k ∈ L j) → ∀ R ∈ requests D (Iio j),
    m j ≤ #{x | x ∈ d.batch ∧ x ∈ R ∧ ∀ k, j < k → d.label x k = s k}
  /-- the answers are allowed -/
  answer_mem : ∀ i < j, d.answer i ∈ L i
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
theorem chosen_congr {D D' : J → Stage J A V} {j : J} (h : ∀ i < j, D i = D' i) (v : J → A) :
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
    {m : J → Cardinal.{u}} {L : J → Set A} {j : J} {D D' : J → Stage J A V} {d : Stage J A V}
    (h : ∀ i < j, D i = D' i) (hd : Good κ r m L j D d) : Good κ r m L j D' d := by
  have h₁ := chosen_congr h d.answer
  have h₂ : requests D (Iio j) = requests D' (Iio j) := requests_congr h
  obtain ⟨a, b, c, e, f, g, h, i, k⟩ := hd
  rw [h₁] at c i
  rw [h₂] at e k
  exact ⟨a, b, c, e, f, g, h, i, k⟩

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
  {r : V → V → Prop} {m : J → Cardinal.{u}} {L : J → Set A} {j : J} {D : J → Stage J A V}

omit [LinearOrder V] [WellFoundedLT V] in
/-- A point surviving up to stage `j` survives the answers of every earlier stage. -/
theorem mem_chosen_of_early {i k j : J} (hik : i < k) (hkj : k < j) {x : V}
    (hx : x ∈ early D i j) : x ∈ chosen D k (D k).answer :=
  ⟨i, hik, ⟨hx.1, fun l h₁ h₂ => hx.2 l h₁ (h₂.trans hkj)⟩, hx.2 k hik hkj⟩

/-- Points of different earlier stages which survive up to stage `j` are apart. -/
theorem apart_of_early (hD : ∀ i < j, Good κ r m L i D (D i)) {i k : J} (hi : i < j) (hk : k < j)
    (hik : i ≠ k) {x y : V} (hx : x ∈ early D i j) (hy : y ∈ early D k j) : Apart r x y := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact (hD k hk).apart x (mem_chosen_of_early h hk hx) y hy.1
  · exact ((hD i hi).apart y (mem_chosen_of_early h hi hy) x hx.1).symm

/-- The points surviving up to stage `j` are pairwise incomparable. -/
theorem not_rel_of_early (hD : ∀ i < j, Good κ r m L i D (D i)) {i k : J} (hi : i < j)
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
    (hD : ∀ i < j, Good κ r m L i D (D i)) : #(shadow r D j) < κ := by
  refine mk_iUnion_lt_of_lt_cof hunc hj _ fun i => ?_
  have hi : #(early D i j) < κ :=
    (mk_le_mk_of_subset fun _ (hx : _ ∈ early D i j) => hx.1).trans_lt (hD i i.2).small
  refine (mk_iUnion_le_of_le (c := max ℵ₀ #(early D i j)) (le_max_left _ _) (le_max_right _ _) _
    fun u => ?_).trans_lt (max_lt hunc hi)
  exact (((hr.finite_below u).insert u.1).countable.le_aleph0).trans (le_max_left _ _)

/-- If two vectors of answers differ at all relevant stages, then every point of `R` outside the
shadow belongs to one of the two sets `rest`. -/
theorem mem_rest_or (hr : NormalOrder G r) (hD : ∀ i < j, Good κ r m L i D (D i)) {R : Set V}
    (hR : R ∈ requests D (Iio j)) {v w : J → A}
    (hvw : ∀ i < j, R ∈ requests D (Iic i) → v i ≠ w i) {x : V} (hx : x ∈ R)
    (hxs : x ∉ shadow r D j) : x ∈ rest r D j R v ∨ x ∈ rest r D j R w := by
  have hsh : ∀ i < j, ∀ u ∈ early D i j, u ≠ x ∧ ¬ r x u := by
    intro i hi u hu
    have h : x ∉ insert u {x | r x u} := fun h =>
      hxs (mem_iUnion.2 ⟨⟨i, hi⟩, mem_iUnion.2 ⟨⟨u, hu⟩, h⟩⟩)
    exact ⟨fun he => h (.inl he.symm), fun hxu => h (.inr hxu)⟩
  have hbelow : ∀ z : J → A, x ∉ rest r D j R z →
      ∃ i < j, ∃ u ∈ early D i j, (D i).label u j = z i ∧ r u x := by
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

/-- There are answers at stage `j` which leave a full part of every request. -/
theorem exists_answer [Nonempty A] (hr : NormalOrder G r) (hunc : ℵ₀ < κ)
    (hj : #(Iio j) < κ.ord.cof) (hm : Monotone m) (hm₀ : ∀ i, ℵ₀ ≤ m i) (hmJ : ∀ i, #J ≤ m i)
    (hL : ∀ i, m i < #(L i)) (hV : ∃ η, κ.ord ≤ η ∧ typeLT (univ : Set V) = ω ^ η)
    (hD : ∀ i < j, Good κ r m L i D (D i)) :
    ∃ q : J → A, (∀ i < j, q i ∈ L i) ∧
      ∀ R ∈ requests D (Iio j), typeLT R ≤ typeLT (rest r D j R q) := by
  classical
  have hw : ∀ R : Set V, ∃ w : J → A, (∃ v, ¬ typeLT R ≤ typeLT (rest r D j R v)) →
      ¬ typeLT R ≤ typeLT (rest r D j R w) := by
    intro R
    by_cases h : ∃ v, ¬ typeLT R ≤ typeLT (rest r D j R v)
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => Classical.arbitrary A, fun h' => absurd h' h⟩
  choose w hw using hw
  have hq : ∀ i, ∃ a, i < j → a ∈ L i ∧ ∀ R ∈ requests D (Iic i), w R i ≠ a := by
    intro i
    by_cases hi : i < j
    · have hcard : #((fun R => w R i) '' requests D (Iic i)) < #(L i) := by
        refine (mk_image_le.trans (mk_requests_le (hm₀ i) (hmJ i) fun k hk => ?_)).trans_lt (hL i)
        exact (hD k (lt_of_le_of_lt hk hi)).new_card.trans (hm hk)
      obtain ⟨a, ha, ha'⟩ : ∃ a ∈ L i, a ∉ (fun R => w R i) '' requests D (Iic i) := by
        by_contra! hc
        exact absurd (mk_le_mk_of_subset hc) (not_le.2 hcard)
      exact ⟨a, fun _ => ⟨ha, fun R hR he => ha' ⟨R, hR, he⟩⟩⟩
    · exact ⟨Classical.arbitrary A, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨q, fun i hi => (hq i hi).1, fun R hR => ?_⟩
  by_contra hbad
  have hwR := hw R ⟨q, hbad⟩
  obtain ⟨η, hη, hRη⟩ : ∃ η, κ.ord ≤ η ∧ typeLT R = ω ^ η := by
    rcases hR with rfl | ⟨i, hi, hR⟩
    · exact hV
    · exact (hD i hi).new_type R hR
  have hsub : R \ shadow r D j ⊆ rest r D j R (w R) ∪ rest r D j R q := fun x hx =>
    mem_rest_or hr hD hR (fun i hi hRi => (hq i hi).2 R hRi) hx.1 hx.2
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

/-- New points: an antichain with guesses such that every guess is attached to many points of every
set `F R`. -/
theorem exists_batch {J A V : Type u} [LinearOrder J] {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {κ c : Cardinal.{u}} (hκ : Order.IsSuccLimit κ) (hc : ℵ₀ ≤ c)
    {L : Set A} (hcL : c ≤ #L) (hL : #L ^ #J < κ) (j : J) {Y : Set (Set V)} (hY : #Y ≤ c)
    (F : Set V → Set V) (hF : ∀ R, F R ⊆ R) (hcard : ∀ R ∈ Y, κ ≤ #(F R)) :
    ∃ (B : Set V) (l : V → J → A), (∀ x ∈ B, ∀ y ∈ B, ¬ r x y) ∧ #B < κ ∧
      (∀ x ∈ B, ∃ R ∈ Y, x ∈ F R) ∧
      ∀ s : J → A, (∀ k, j < k → s k ∈ L) → ∀ R ∈ Y,
        c ≤ #{x | x ∈ B ∧ x ∈ R ∧ ∀ k, j < k → l x k = s k} := by
  classical
  have hJ : 1 ≤ #J := Cardinal.one_le_iff_ne_zero.2 (mk_ne_zero_iff.2 ⟨j⟩)
  have hcS : c ≤ #L ^ #J := hcL.trans (self_le_power _ hJ)
  have hS : ℵ₀ ≤ #L ^ #J := hc.trans hcS
  have hL₀ : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans_le (hc.trans hcL)).ne'
  have hT : #(Y × (J → L)) ≤ #L ^ #J := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, ← power_def]
    exact (mul_le_mul' (hY.trans hcS) le_rfl).trans (mul_eq_self hS).le
  obtain ⟨Z, hZ, hZc, hZd, hZa⟩ := hr.thin_family (isRegular_succ hS)
    (Order.lt_succ_iff.2 hS) (Order.lt_succ_iff.2 hT) (fun t : Y × (J → L) => F t.1)
    (fun t => (Order.succ_le_of_lt hL).trans (hcard t.1 t.1.2))
  let l : V → J → A := fun x k =>
    if h : ∃ t, x ∈ Z t then (h.choose.2 k : A) else (Classical.arbitrary L : L)
  have hl : ∀ t, ∀ x ∈ Z t, ∀ k, l x k = t.2 k := by
    intro t x hx k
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
  · refine (mk_iUnion_le_of_le (c := Order.succ (#L ^ #J)) (hS.trans (Order.le_succ _))
      (hT.trans (Order.le_succ _)) Z fun t => (hZc t).le).trans_lt ?_
    exact hκ.succ_lt hL
  · intro x hx
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    exact ⟨t.1, t.1.2, hZ t ht⟩
  · intro s hs R hR
    let s' : J → L := fun k => if h : j < k then ⟨s k, hs k h⟩ else Classical.arbitrary L
    refine (hcS.trans (Order.le_succ _)).trans ((hZc (⟨R, hR⟩, s')).ge.trans
      (mk_le_mk_of_subset fun x hx => ⟨mem_iUnion.2 ⟨_, hx⟩, hF R (hZ _ hx), fun k hk => ?_⟩))
    rw [hl _ x hx k]
    simp only [s', dite_eq_left hk]

/-- The construction can be continued at every stage. -/
theorem exists_stage {J A V : Type u} [LinearOrder J] [Nonempty A] [LinearOrder V]
    [WellFoundedLT V] {κ : Cardinal.{u}} {G : SimpleGraph V} {r : V → V → Prop}
    {m : J → Cardinal.{u}} {L : J → Set A} (hr : NormalOrder G r) (hunc : ℵ₀ < κ)
    (hκ : Order.IsSuccLimit κ) (hJ : ∀ j : J, #(Iio j) < κ.ord.cof) (hm : Monotone m)
    (hm₀ : ∀ i, ℵ₀ ≤ m i) (hmJ : ∀ i, #J ≤ m i) (hL : ∀ i, m i < #(L i))
    (hLκ : ∀ i, #(L i) ^ #J < κ) (hV : ∃ η, κ.ord ≤ η ∧ typeLT (univ : Set V) = ω ^ η)
    (j : J) (D : J → Stage J A V) (hD : ∀ i < j, Good κ r m L i D (D i)) :
    ∃ d, Good κ r m L j D d := by
  obtain ⟨q, hq, hfull⟩ := exists_answer hr hunc (hJ j) hm hm₀ hmJ hL hV hD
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
    exists_batch hr hκ (hm₀ j) (hL j).le (hLκ j) j hY (fun R => rest r D j R q) hsub hcard
  refine ⟨⟨B, l, q, N⟩, hB₁, hB₂, ?_, hB₄, hq, hN₁, hN₂, ?_, hN₄⟩
  · intro x hx y hy
    obtain ⟨R, -, hR⟩ := hB₃ y hy
    exact hR.2 x hx
  · intro x hx K hK y hy
    obtain ⟨R, -, hR⟩ := hN₃ K hK
    exact (hR hy).2 x hx

/-! ### The antichain -/

/-- If `V` has type `ω ^ δ` with `|δ| = κ` singular and `μ ^ cf κ < κ` for `μ < κ`, then every
normal order on `V` has an antichain of type `ω ^ δ`. -/
theorem exists_antichain {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}
    (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    (hpow : ∀ m : Cardinal.{u}, m < κ → m ^ κ.ord.cof < κ) {δ : Ordinal.{u}} (hδ : δ.card = κ)
    (hV : typeLT V = ω ^ δ) {G : SimpleGraph V} {r : V → V → Prop} (hr : NormalOrder G r) :
    ∃ W : Set V, (∀ x ∈ W, ∀ y ∈ W, ¬ r x y) ∧ typeLT W = ω ^ δ := by
  have hκ : κ.IsSingular := .of_not_isRegular hunc.le hsing
  obtain ⟨m, hm, hmκ, hm₀, hmJ, hmc⟩ := exists_cofinal_cardinals hκ
  have hJ : #κ.ord.cof.ord.ToType = κ.ord.cof := mk_ord_toType _
  have hsucc : ∀ i, Order.succ (m i) < κ := fun i => hκ.isSuccLimit.succ_lt (hmκ i)
  have hne : Nonempty (Ix κ) := mk_ne_zero_iff.1 (by
    rw [mk_ord_toType]
    exact hκ.pos.ne')
  choose L hL using fun i => le_mk_iff_exists_set.1
    ((hsucc i).le.trans (mk_ord_toType κ).ge : Order.succ (m i) ≤ #(Ix κ))
  have hV' : typeLT (univ : Set V) = ω ^ δ := type_univ_set.trans hV
  have hκδ : κ.ord ≤ δ := ord_le.2 hδ.ge
  have hstage : Nonempty (Stage κ.ord.cof.ord.ToType (Ix κ) V) :=
    ⟨⟨∅, fun _ _ => Classical.arbitrary _, fun _ => Classical.arbitrary _, ∅⟩⟩
  obtain ⟨D, hD⟩ := exists_recursion (Good κ r m L) (fun j f g d h hd => hd.congr h)
    (exists_stage hr hunc hκ.isSuccLimit
      (fun j => by simpa using mk_Iio_lt j (by rw [mk_ord_toType, type_toType])) hm hm₀
      (fun i => hJ.le.trans (hmJ i)) (fun i => (Order.lt_succ (m i)).trans_eq (hL i).symm)
      (fun i => by rw [hJ, hL i]; exact hpow _ (hsucc i)) ⟨δ, hκδ, hV'⟩)
  let W : Set V := {x | ∃ i, x ∈ (D i).batch ∧ ∀ k, i < k → (D i).label x k = (D k).answer i}
  have hWa : ∀ i k x y, i < k → x ∈ (D i).batch →
      (∀ l, i < l → (D i).label x l = (D l).answer i) → y ∈ (D k).batch → Apart r x y :=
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
        refine (Order.lt_succ c).trans_le (hcj.trans (((hD j).large (fun k => (D k).answer j)
          (fun k hk => (hD k).answer_mem j hk) R (hmono hij hR)).trans (mk_le_mk_of_subset ?_)))
        rintro x ⟨hx, hxR, hl⟩
        exact ⟨⟨j, hx, hl⟩, hxR⟩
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

/-- Let `κ` be a singular cardinal with `μ ^ cf κ < κ` for all `μ < κ`. Then `P(ω ^ δ)` holds for
all ordinals `δ` of cardinality `κ`. -/
theorem positive_of_singular {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (hsing : ¬ κ.IsRegular)
    (hpow : ∀ m : Cardinal.{u}, m < κ → m ^ κ.ord.cof < κ) {δ : Ordinal.{u}} (hδ : δ.card = κ) :
    HasPathOrIndepSetOfType (ω ^ δ) := by
  refine (positive_iff_of_type (type_toType _)).2 fun G hG => ?_
  obtain ⟨r, hr⟩ := exists_normalOrder G hG
  obtain ⟨W, hW, hWδ⟩ := Singular.exists_antichain hunc hsing hpow hδ (type_toType _) hr
  exact ⟨W, hr.isIndepSet hW, hWδ⟩

end RaylessOrdinals
