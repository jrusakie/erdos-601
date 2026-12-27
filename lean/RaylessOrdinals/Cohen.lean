import RaylessOrdinals.CohenAux2
import RaylessOrdinals.Sums

/-!
# Martin's axiom for finite partial functions and small ordinals

Martin's axiom for `l` dense sets of finite partial functions from `l` to two values implies
`P(α)` for all limit ordinals `α` of cardinality at most `l`. For `l = ℵ₀` the hypothesis is a
theorem, so `P(α)` holds for all countable limit ordinals.

Instead of a generic function over an elementary submodel, we take a total function which meets
at most `l` explicitly given dense sets. They are indexed by the finite sequences of requirements,
along which secure pairs are chosen once and for all.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Cohen

/-! ### Extensions of finite partial functions -/

theorem extends_refl {X : Type v} (p : Cond X) : p.Extends p :=
  ⟨subset_rfl, fun _ => rfl⟩

theorem extends_trans {X : Type v} {p q s : Cond X} (h : s.Extends q) (k : q.Extends p) :
    s.Extends p := by
  obtain ⟨h, h'⟩ := h
  obtain ⟨k, k'⟩ := k
  exact ⟨k.trans h, fun x => (h' ⟨x.1, k x.2⟩).trans (k' x)⟩

/-- Countably many dense sets of finite partial functions are met by a total function. -/
theorem exists_meeting_sequence {X : Type v} (D : ℕ → Set (Cond X))
    (dense : ∀ i p, ∃ q ∈ D i, q.Extends p) :
    ∃ φ : X → Bool, ∀ i, ∃ q ∈ D i, ∀ x : q.1, q.2 x = φ x.1 := by
  classical
  choose next mem ext using dense
  let q : ℕ → Cond X := fun n => Nat.rec ⟨∅, fun _ => false⟩ (fun n p => next n p) n
  have mono {m n : ℕ} (le : m ≤ n) : (q n).Extends (q m) := by
    induction n, le using Nat.le_induction with
    | base => exact extends_refl _
    | succ n _ ih => exact extends_trans (ext n (q n)) ih
  let φ : X → Bool := fun x =>
    if h : ∃ n, x ∈ (q n).1 then (q h.choose).2 ⟨x, h.choose_spec⟩ else false
  refine ⟨φ, fun i => ⟨q (i + 1), mem i (q i), fun x => ?_⟩⟩
  have h : ∃ n, x.1 ∈ (q n).1 := ⟨i + 1, x.2⟩
  have eq : φ x.1 = (q h.choose).2 ⟨x, h.choose_spec⟩ := dite_eq_left h
  rw [eq]
  rcases le_total h.choose (i + 1) with le | le
  · exact (mono le).2 ⟨x, h.choose_spec⟩
  · exact ((mono le).2 x).symm

/-! ### Transport of Martin's axiom -/

variable {V : Type u}

/-- The total function `φ` extends the condition `c`. -/
def Agrees (φ : V → Prop) (c : Part V) : Prop := (∀ v ∈ c.no, ¬ φ v) ∧ ∀ v ∈ c.yes, φ v

theorem Agrees.weaken {φ : V → Prop} {c d : Part V} (h : Agrees φ d) (k : Ext c d) :
    Agrees φ c := ⟨fun v hv => h.1 v (k.1 hv), fun v hv => h.2 v (k.2 hv)⟩

theorem Agrees.compatible {φ : V → Prop} {c d : Part V} (h : Agrees φ c) (k : Agrees φ d) :
    Compatible c d := ⟨fun v hv hy => h.1 v hv (k.2 v hy), fun v hv hn => k.1 v hn (h.2 v hv)⟩

/-- Martin's axiom for `l` dense sets, for a set `V` with an injection into `l` and for families
which are dense below a given condition `c`. -/
theorem exists_meeting {l : Cardinal.{u}} (ma : CohenMA l) {j : V → Ix l}
    (inj : Function.Injective j) (c : Part V) (I : Type u) (small : #I ≤ l)
    (D : I → Set (Part V)) (dense : ∀ i d, Ext c d → ∃ e ∈ D i, Ext d e) :
    ∃ φ : V → Prop, Agrees φ c ∧ ∀ i, ∃ d ∈ D i, Agrees φ d := by
  classical
  -- the finite modification of `φ` that extends `c`
  let glue (φ : Ix l → Bool) (v : V) : Prop := v ∈ c.yes ∨ (φ (j v) = true ∧ v ∉ c.no)
  obtain ⟨φ, hφ⟩ := ma I small
    (fun i => {q | ∃ e ∈ D i, ∀ φ : Ix l → Bool, (∀ x : q.1, q.2 x = φ x.1) →
      Agrees (glue φ) e}) (by
    intro i p
    -- the pull back of `p`, corrected by `c`
    let d : Part V :=
      ⟨c.no ∪ (p.1.preimage j inj.injOn).filter
          fun v => (∃ h, p.2 ⟨j v, h⟩ = false) ∧ v ∉ c.yes,
        c.yes ∪ (p.1.preimage j inj.injOn).filter
          fun v => (∃ h, p.2 ⟨j v, h⟩ = true) ∧ v ∉ c.no, by
        intro v hn hy
        rcases Finset.mem_union.mp hn with a | a <;> rcases Finset.mem_union.mp hy with b | b
        · exact c.disj v a b
        · exact (Finset.mem_filter.mp b).2.2 a
        · exact (Finset.mem_filter.mp a).2.2 b
        · obtain ⟨_, ⟨h, k⟩, _⟩ := Finset.mem_filter.mp a
          obtain ⟨_, ⟨h', k'⟩, _⟩ := Finset.mem_filter.mp b
          exact Bool.false_ne_true (k.symm.trans k')⟩
    obtain ⟨e, he, ext⟩ := dense i d ⟨Finset.subset_union_left, Finset.subset_union_left⟩
    have cn : ∀ v ∈ c.no, v ∈ e.no := fun v h => ext.1 (Finset.mem_union_left _ h)
    have cy : ∀ v ∈ c.yes, v ∈ e.yes := fun v h => ext.2 (Finset.mem_union_left _ h)
    have pn (v) (h : j v ∈ p.1) (k : p.2 ⟨j v, h⟩ = false) (hv : v ∉ c.yes) : v ∈ e.no :=
      ext.1 (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr h, ⟨h, k⟩, hv⟩))
    have py (v) (h : j v ∈ p.1) (k : p.2 ⟨j v, h⟩ = true) (hv : v ∉ c.no) : v ∈ e.yes :=
      ext.2 (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr h, ⟨h, k⟩, hv⟩))
    let q : Cond (Ix l) := ⟨p.1 ∪ (e.no ∪ e.yes).image j, fun x =>
      if h : x.1 ∈ p.1 then p.2 ⟨x, h⟩ else decide (∃ v ∈ e.yes, j v = x.1)⟩
    refine ⟨q, ⟨e, he, ?_⟩, Finset.subset_union_left, fun x => dite_eq_left x.2⟩
    intro φ hφ
    have old (v) (h : j v ∈ p.1) : φ (j v) = p.2 ⟨j v, h⟩ :=
      (hφ ⟨j v, Finset.mem_union_left _ h⟩).symm.trans (dite_eq_left h)
    have new (v) (hv : v ∈ e.no ∪ e.yes) (h : j v ∉ p.1) : φ (j v) = true ↔ v ∈ e.yes := by
      have k : q.2 ⟨j v, Finset.mem_union_right _ (Finset.mem_image_of_mem j hv)⟩ =
        decide (∃ w ∈ e.yes, j w = j v) := dite_eq_right h
      rw [← hφ ⟨j v, Finset.mem_union_right _ (Finset.mem_image_of_mem j hv)⟩, k,
        decide_eq_true_iff]
      exact ⟨fun ⟨w, hw, eq⟩ => inj eq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
    constructor
    · rintro v hv (h | ⟨h, k⟩)
      · exact e.disj v hv (cy v h)
      by_cases m : j v ∈ p.1
      · exact e.disj v hv (py v m ((old v m).symm.trans h) k)
      · exact e.disj v hv ((new v (Finset.mem_union_left _ hv) m).mp h)
    · intro v hv
      by_cases y : v ∈ c.yes
      · exact Or.inl y
      refine Or.inr ⟨?_, fun h => e.disj v (cn v h) hv⟩
      by_cases m : j v ∈ p.1
      · rw [old v m]
        by_contra k
        exact e.disj v (pn v m (Bool.eq_false_of_not_eq_true k) y) hv
      · exact (new v (Finset.mem_union_right _ hv) m).mpr hv)
  refine ⟨glue φ, ⟨fun v hv h => h.elim (c.disj v hv) fun k => k.2 hv, fun v hv => Or.inl hv⟩, ?_⟩
  intro i
  obtain ⟨q, ⟨e, he, ok⟩, ag⟩ := hφ i
  exact ⟨e, he, ok φ ag⟩

/-- There are at most `l` conditions on a set of size at most `l`. -/
theorem mk_part_le {l : Cardinal.{u}} (inf : ℵ₀ ≤ l) (sm : #V ≤ l) : #(Part V) ≤ l := by
  classical
  have fin : #(Finset V) ≤ l := by
    refine (Cardinal.mk_le_of_surjective (f := fun s : List V => s.toFinset) ?_).trans
      ((Cardinal.mk_list_le_max V).trans (max_le inf sm))
    exact fun s => ⟨s.toList, Finset.toList_toFinset s⟩
  have inj : Function.Injective fun c : Part V => (c.no, c.yes) := by
    rintro ⟨a, b, _⟩ ⟨a', b', _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_le_of_le inf fin fin

/-! ### The generic antichain -/

/-- The antichain `N_φ` read off a total function. -/
def Chosen (r : V → V → Prop) (φ : V → Prop) : Set V :=
  {v | φ v ∧ ∀ u, r u v → ¬ φ u}

theorem chosen_antichain (r : V → V → Prop) (φ : V → Prop) :
    ∀ a ∈ Chosen r φ, ∀ b ∈ Chosen r φ, ¬ r a b :=
  fun a ha _ hb h => hb.2 a h ha.1

variable [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Prop}

/-- A secure pair together with its exponent. -/
structure Node (r : V → V → Prop) where
  /-- the exponent -/
  exp : Ordinal.{u}
  /-- the set on which the antichain is large -/
  set : Set V
  /-- the condition -/
  cond : Part V
  ok : Secure r exp set cond

/-- A requirement `(t, x, d)` is valid at a node if the type of `t` is below the exponent and
`x` belongs to the set of the node. -/
def Valid (n : Node r) (t x : V) : Prop :=
  Ordinal.typein (α := V) (· < ·) t < n.exp ∧ x ∈ n.set

/-- For every node and requirement there is a node which fulfils the requirement if it is valid. -/
theorem child_exists (n : Node r) (q : V × V × Part V) : ∃ m : Node r, m.exp ≤ n.exp ∧
    (Valid n q.1 q.2.1 → Ext n.cond q.2.2 → m.exp = Ordinal.typein (α := V) (· < ·) q.1 ∧
      m.set ⊆ n.set ∧ Ext q.2.2 m.cond ∧ ∃ y ∈ n.set, ∀ k ∈ m.set, q.2.1 < k ∧ k < y) := by
  obtain ⟨t, x, d⟩ := q
  by_cases good : Valid n t x ∧ Ext n.cond d
  · obtain ⟨⟨lt, hx⟩, ext⟩ := good
    have ok := n.ok
    rw [Secure] at ok
    rcases ok with ⟨z, _⟩ | ⟨_, _, ok⟩
    · exact (not_lt_zero (lt.trans_eq z)).elim
    obtain ⟨K, y, e, sub, hy, de, bd, sec⟩ := ok _ lt x hx d ext
    exact ⟨⟨_, K, e, sec⟩, lt.le, fun _ _ => ⟨rfl, sub, de, y, hy, bd⟩⟩
  · exact ⟨n, le_rfl, fun a b => (good ⟨a, b⟩).elim⟩

/-- Under Martin's axiom for `l` dense sets, a normal order on a well-ordered set of type `ω ^ γ`
and size at most `l` has an antichain of type `ω ^ γ`. -/
theorem exists_antichain_power {l : Cardinal.{u}} (inf : ℵ₀ ≤ l) (ma : CohenMA l)
    {j : V → Ix l} (inj : Function.Injective j) (hr : NormalOrder G r)
    (γ : Ordinal.{u}) (full : typeLT V = ω ^ γ) :
    ∃ A : Set V, (∀ a ∈ A, ∀ b ∈ A, ¬ r a b) ∧ ω ^ γ ≤ typeLT A := by
  classical
  have sm : #V ≤ l := (Cardinal.mk_le_of_injective inj).trans_eq (Cardinal.mk_ord_toType l)
  obtain ⟨c₀, J, _, _, sec⟩ := exists_secure hr γ (univ : Set V) ⟨∅, ∅, by simp⟩
    ((OrderIso.Set.univ.ordinalType_congr).trans full) fun v _ => ⟨by simp, by simp⟩
  let root : Node r := ⟨γ, J, c₀, sec⟩
  choose child down spec using child_exists (r := r)
  -- the node reached after a finite sequence of requirements, the last one first
  let node (s : List (V × V × Part V)) : Node r := s.foldr (fun q n => child n q) root
  have cap (s) : (node s).exp ≤ γ := by
    induction s with
    | nil => exact le_rfl
    | cons q s ih => exact (down (node s) q).trans ih
  let I := List (V × V × Part V) × V × V
  have size : #I ≤ l := by
    have a : #(V × V × Part V) ≤ l := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_le_of_le inf sm (Cardinal.mul_le_of_le inf sm (mk_part_le inf sm))
    simp only [I, Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le inf ((Cardinal.mk_list_le_max _).trans (max_le inf a))
      (Cardinal.mul_le_of_le inf sm sm)
  let D (i : I) : Set (Part V) := {e | ¬ Compatible (node i.1).cond e ∨
    ¬ Valid (node i.1) i.2.1 i.2.2 ∨
    ∃ d, Ext (node i.1).cond d ∧ Ext (child (node i.1) (i.2.1, i.2.2, d)).cond e}
  obtain ⟨φ, start, hit⟩ := exists_meeting ma inj c₀ I size D (by
    rintro ⟨s, t, x⟩ c _
    by_cases conf : Compatible (node s).cond c
    · by_cases val : Valid (node s) t x
      · obtain ⟨d, e₁, e₂⟩ := conf.exists_ext
        have k := (spec (node s) (t, x, d) val e₁).2.2.1
        exact ⟨_, Or.inr (Or.inr ⟨d, e₁, Ext.refl _⟩), e₂.trans k⟩
      · exact ⟨c, Or.inr (Or.inl val), Ext.refl c⟩
    · exact ⟨c, Or.inl conf, Ext.refl c⟩)
  refine ⟨Chosen r φ, chosen_antichain r φ, ?_⟩
  have main (z : Ordinal.{u}) : ∀ s, (node s).exp = z → Agrees φ (node s).cond →
      ω ^ z ≤ typeLT (Chosen r φ ∩ (node s).set : Set V) := by
    induction z using WellFoundedLT.induction with
    | ind z ih =>
      rintro s rfl ag
      have ok := (node s).ok
      rw [Secure] at ok
      rcases ok with ⟨zero, v, hv, yes, anc⟩ | ⟨pos, ne, _⟩
      · rw [zero, Ordinal.opow_zero, Order.one_le_iff_ne_zero]
        apply Ordinal.type_ne_zero_iff_nonempty.mpr
        exact ⟨⟨v, ⟨ag.2 v yes, fun u hu => ag.1 u (anc u hu)⟩, hv⟩⟩
      apply assemble pos ne
      intro t ht x hx
      have inside : t < typeLT V := by
        rw [full]
        exact (ht.trans_le (cap s)).trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
      obtain ⟨i, hi⟩ := Ordinal.typein_surj (α := V) (· < ·) inside
      have val : Valid (node s) i x := ⟨hi.trans_lt ht, hx⟩
      obtain ⟨e, he, age⟩ := hit (s, i, x)
      rcases he with bad | bad | ⟨d, ext, ce⟩
      · exact (bad (ag.compatible age)).elim
      · exact (bad val).elim
      obtain ⟨eq, sub, _, y, hy, bd⟩ := spec (node s) (i, x, d) val ext
      have big := ih t ht ((i, x, d) :: s) (eq.trans hi) (age.weaken ce)
      exact ⟨y, hy, big.trans (Ordinal.type_mono fun k hk =>
        ⟨⟨hk.1, sub hk.2⟩, bd k hk.2⟩)⟩
  exact (main γ [] rfl start).trans (Ordinal.type_mono inter_subset_left)

/-- Martin's axiom for `l` dense sets implies `P(ω ^ γ)` if `ω ^ γ` has size at most `l`. -/
theorem positive_power {l : Cardinal.{u}} (inf : ℵ₀ ≤ l) (ma : CohenMA l) (γ : Ordinal.{u})
    (sm : (ω ^ γ).card ≤ l) : HasPathOrIndepSetOfType (ω ^ γ) := by
  intro G
  by_cases ray : Rayless G
  · obtain ⟨r, hr⟩ := exists_normalOrder G ray
    have size : #(ω ^ γ).ToType ≤ #(Ix l) := by
      rwa [Cardinal.mk_toType, Cardinal.mk_ord_toType]
    obtain ⟨j⟩ := Cardinal.le_def _ _ |>.mp size
    obtain ⟨A, anti, big⟩ := exists_antichain_power inf ma j.injective hr γ (Ordinal.type_toType _)
    exact Or.inr ⟨A, hr.isIndepSet anti,
      le_antisymm ((Ordinal.type_set_le A).trans_eq (Ordinal.type_toType _)) big⟩
  · exact Or.inl (not_not.mp ray)

end Cohen

/-- Martin's axiom for `l` dense sets of finite partial functions gives `P(α)` for all limit
ordinals of size at most `l`. -/
theorem positive_of_cohenMA {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (h : CohenMA l) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hcard : α.card ≤ l) : HasPathOrIndepSetOfType α :=
  positive_of_powers hα fun δ _ le =>
    Cohen.positive_power hl h δ ((Ordinal.card_le_card le).trans hcard)

/-- The countable case of the hypothesis is a theorem. -/
theorem cohenMA_aleph0 : CohenMA (ℵ₀ : Cardinal.{u}) := by
  intro I small D dense
  rcases isEmpty_or_nonempty I with _ | _
  · exact ⟨fun _ => false, fun i => isEmptyElim i⟩
  have : Countable I := Cardinal.mk_le_aleph0_iff.mp small
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  obtain ⟨φ, hφ⟩ := Cohen.exists_meeting_sequence (fun n => D (f n)) fun n => dense (f n)
  refine ⟨φ, fun i => ?_⟩
  obtain ⟨n, rfl⟩ := hf i
  exact hφ n

/-- `P(α)` holds for all countable limit ordinals. -/
theorem positive_of_countable {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) (hcard : α.card ≤ ℵ₀) :
    HasPathOrIndepSetOfType α :=
  positive_of_cohenMA le_rfl cohenMA_aleph0 hα hcard

end RaylessOrdinals
