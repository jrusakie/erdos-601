import RaylessOrdinals.Evasion
import RaylessOrdinals.Antichains
import RaylessOrdinals.Sums
import RaylessOrdinals.DescentAux

/-!
# From graphs without large independent sets to predictable ordinals

Let `κ` be regular and uncountable. A normal order without antichains of type `κ * b` gives finite
sequences of ordinals below `κ` which show that `b` is predictable at `κ`
(`predictable_of_not_positive`). First every row of `κ * b` is thinned to `κ` points which have the
same predecessors among all remaining points (`NormalOrder.exists_transversal`). The sequence of a
row lists the colours and the names of these predecessors (`NormalOrder.exists_code`).
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A set `X` of size at least `κ` has a subset `X'` of size at least `κ` and a stem `D` such that
all points of `D` precede all points of `X'`, and all other points precede fewer than `κ` points of
`X'`. -/
theorem NormalOrder.exists_stem {V : Type u} {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {X : Set V} (hX : κ ≤ #X) :
    ∃ X' ⊆ X, κ ≤ #X' ∧ ∃ D : Set V, (∀ d ∈ D, ∀ x ∈ X', r d x) ∧
      ∀ v ∉ D, #{y | y ∈ X' ∧ r v y} < κ := by
  by_cases h : ∃ x, κ ≤ #{y | y ∈ X ∧ r x y}
  · have wf : WellFounded fun a b : V => r b a :=
      wellFounded_iff_isEmpty_descending_chain.2 ⟨fun f => hr.no_chain ⟨f.1, f.2⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := wf.has_min {x | κ ≤ #{y | y ∈ X ∧ r x y}} h
    refine ⟨{y | y ∈ X ∧ r x₀ y}, fun y hy => hy.1, hx₀, insert x₀ {b | r b x₀}, ?_, ?_⟩
    · rintro d (rfl | hd) x hx
      exacts [hx.2, hr.trans hd hx.2]
    · intro v hv
      by_contra! hle
      obtain ⟨y, hy, hvy⟩ : Nonempty {y | y ∈ {y | y ∈ X ∧ r x₀ y} ∧ r v y} :=
        mk_ne_zero_iff.1 (aleph0_pos.trans_le (hκ.trans hle)).ne'
      rcases hr.chain_below hvy hy.2 with rfl | h1 | h1
      · exact hv (mem_insert _ _)
      · exact hv (mem_insert_of_mem _ h1)
      · exact hmin v (hle.trans (mk_le_mk_of_subset fun y hy => ⟨hy.1.1, hy.2⟩)) h1
  · push Not at h
    exact ⟨X, subset_rfl, hX, ∅, fun d hd => hd.elim, fun v _ => h v⟩

/-- From at most `κ` sets of size at least `κ`, where `κ` is regular and uncountable, one can choose
`κ` points each, all distinct, such that the points chosen from one set have the same predecessors
among all chosen points. -/
theorem NormalOrder.exists_transversal {V Y : Type u} {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hY : #Y ≤ κ) (X : Y → Set V) (hX : ∀ y, κ ≤ #(X y)) :
    ∃ f : Y × Ix κ → V, Function.Injective f ∧ (∀ p, f p ∈ X p.1) ∧
      ∀ q y i j, r (f q) (f (y, i)) → r (f q) (f (y, j)) := by
  choose X' hX' hcard D hD hsmall using fun y => hr.exists_stem hunc.le (hX y)
  obtain ⟨w, wo, hw⟩ := Cardinal.exists_ord_eq (Y × Ix κ)
  have hle : #(Y × Ix κ) ≤ κ := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact (mul_le_mul' hY le_rfl).trans (mul_eq_self hunc.le).le
  have hseg : ∀ p : Y × Ix κ, #{q // w q p} < κ := fun p => by
    have := Cardinal.card_typein_lt (r := w) p hw
    exact (show #{q // w q p} < #(Y × Ix κ) by simpa using this).trans_le hle
  -- one step of the recursion
  have key : ∀ (p : Y × Ix κ) (g : {q // w q p} → V), ∃ x ∈ X' p.1,
      ∀ q, x ≠ g q ∧ ¬ r x (g q) ∧ (r (g q) x → g q ∈ D p.1) := by
    intro p g
    let B : {q // w q p} → Set V := fun q =>
      insert (g q) {b | r b (g q)} ∪ {x | x ∈ X' p.1 ∧ g q ∉ D p.1 ∧ r (g q) x}
    have hB : ∀ q, #(B q) < κ := by
      intro q
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hunc.le
        (((hr.finite_below (g q)).insert (g q)).lt_aleph0.trans hunc) ?_)
      by_cases hq : g q ∈ D p.1
      · have : IsEmpty {x | x ∈ X' p.1 ∧ g q ∉ D p.1 ∧ r (g q) x} := ⟨fun x => x.2.2.1 hq⟩
        rw [mk_eq_zero]
        exact aleph0_pos.trans hunc
      · have hsub : {x | x ∈ X' p.1 ∧ g q ∉ D p.1 ∧ r (g q) x} ⊆ {x | x ∈ X' p.1 ∧ r (g q) x} :=
          fun x hx => ⟨hx.1, hx.2.2⟩
        exact (mk_le_mk_of_subset hsub).trans_lt (hsmall p.1 _ hq)
    obtain ⟨x, hx, hxB⟩ : ∃ x ∈ X' p.1, x ∉ ⋃ q, B q := by
      by_contra! hc
      exact ((hcard p.1).trans (mk_le_mk_of_subset hc)).not_gt
        ((card_iUnion_lt_iff_forall_of_isRegular hκ (hseg p)).2 hB)
    refine ⟨x, hx, fun q => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · exact hxB (mem_iUnion.2 ⟨q, .inl (.inl h)⟩)
    · exact hxB (mem_iUnion.2 ⟨q, .inl (.inr h)⟩)
    · by_contra hq
      exact hxB (mem_iUnion.2 ⟨q, .inr ⟨hx, hq, h⟩⟩)
  choose c hcX hc using key
  let f : Y × Ix κ → V := wo.wf.fix fun p g => c p fun q => g q.1 q.2
  have hf : ∀ p, f p = c p fun q => f q.1 := fun p => wo.wf.fix_eq _ p
  have hfX : ∀ p, f p ∈ X' p.1 := fun p => by rw [hf p]; exact hcX _ _
  have hstep : ∀ q p, w q p →
      f p ≠ f q ∧ ¬ r (f p) (f q) ∧ (r (f q) (f p) → f q ∈ D p.1) := by
    intro q p hqp
    have := hc p (fun q => f q.1) ⟨q, hqp⟩
    rwa [← hf p] at this
  refine ⟨f, fun p q he => ?_, fun p => hX' _ (hfX p), fun q y i j hq => ?_⟩
  · rcases trichotomous_of w p q with h | h | h
    · exact absurd he.symm (hstep p q h).1
    · exact h
    · exact absurd he (hstep q p h).1
  · refine hD y _ ?_ _ (hfX (y, j))
    rcases trichotomous_of w q (y, i) with h | h | h
    · exact (hstep _ _ h).2.2 hq
    · rw [h] at hq
      exact absurd hq (hr.irrefl _)
    · exact absurd hq (hstep _ _ h).2.1

/-- The predecessors of a point form an increasing list. -/
theorem NormalOrder.exists_list {V : Type v} {G : SimpleGraph V} {r : V → V → Prop}
    (hr : NormalOrder G r) (a : V) : ∃ l : List V, l.Pairwise r ∧ ∀ x, x ∈ l ↔ r x a := by
  induction a using (measure fun a : V => {c | r c a}.ncard).wf.induction with
  | _ a ih =>
    by_cases h : ∃ x, r x a
    · obtain ⟨m, hm, hmax⟩ :=
        Set.exists_max_image {b | r b a} (fun a => {c | r c a}.ncard) (hr.finite_below a) h
      obtain ⟨l, hl, hmem⟩ := ih m (hr.ncard_lt hm)
      refine ⟨l ++ [m], ?_, fun x => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hl, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.1 hy]
        exact (hmem x).1 hx
      · rw [List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (hx | rfl)
          exacts [hr.trans hx hm, hm]
        · intro hx
          rcases hr.chain_below hx hm with h1 | h1 | h1
          · exact .inr h1
          · exact .inl h1
          · exact absurd (hmax x hx) (not_le.2 (hr.ncard_lt h1))
    · push Not at h
      exact ⟨[], List.Pairwise.nil, fun x => by simp [h x]⟩

/-- The odd terms of a list of pairs written one after the other. -/
private theorem getElem?_flatMap_pair {P : Type u} {A : Type v} (c e : P → A) (l : List P)
    (n : ℕ) : (l.flatMap fun q => [c q, e q])[2 * n + 1]? = l[n]?.map e := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => simpa [Nat.mul_succ] using ih n

/-- Points of a normal order can be coded by finite sequences. The code of `p` lists the colours
`c q` and the names `e q` of the predecessors `q` of `p`. -/
theorem NormalOrder.exists_code {P : Type u} {A : Type v} {G : SimpleGraph P} {r : P → P → Prop}
    (hr : NormalOrder G r) (c e : P → A) (he : Function.Injective e) :
    ∃ W : P → List A,
      (¬ ∃ f : ℕ → A, ∀ n : ℕ, ∃ p, List.ofFn (fun i : Fin n => f i) <+: W p) ∧
      (∀ q p, r q p → W q ++ [c q] <+: W p) ∧
      ∀ p q, (∀ x, r x p ↔ r x q) → W p = W q := by
  choose L hL hmem using hr.exists_list
  have irr : Std.Irrefl r := ⟨hr.irrefl⟩
  have anti : Std.Antisymm r := ⟨fun a b h1 h2 => absurd (hr.trans h1 h2) (hr.irrefl a)⟩
  refine ⟨fun p => (L p).flatMap fun q => [c q, e q], ?_, fun q p hqp => ?_, fun p q h => ?_⟩
  · rintro ⟨f, hf⟩
    have key : ∀ n, ∃ q q', r q q' ∧ e q = f (2 * n + 1) ∧ e q' = f (2 * (n + 1) + 1) := by
      intro n
      obtain ⟨p, t, ht⟩ := hf (2 * n + 4)
      beta_reduce at ht
      have get : ∀ k, 2 * k + 1 < 2 * n + 4 → ∃ q, (L p)[k]? = some q ∧ e q = f (2 * k + 1) := by
        intro k hk
        rw [← Option.map_eq_some_iff, ← getElem?_flatMap_pair c e, ← ht,
          List.getElem?_append_left (by rwa [List.length_ofFn]), List.getElem?_ofFn,
          dite_eq_left hk]
      obtain ⟨q, hq, hqf⟩ := get n (by omega)
      obtain ⟨q', hq', hqf'⟩ := get (n + 1) (by omega)
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hq'
      exact ⟨_, _, List.pairwise_iff_getElem.1 (hL p) n (n + 1) h1 h2 (Nat.lt_succ_self n),
        hqf, hqf'⟩
    choose q q' hqq hq hq' using key
    refine hr.no_chain ⟨q, fun n => ?_⟩
    rw [he ((hq (n + 1)).trans (hq' n).symm)]
    exact hqq n
  · obtain ⟨s, t, hst⟩ := List.append_of_mem ((hmem p q).2 hqp)
    have hp := hL p
    rw [hst, List.pairwise_append, List.pairwise_cons] at hp
    obtain ⟨hs, ⟨hqt, -⟩, hsq⟩ := hp
    have hLq : L q = s := by
      refine (hL q).eq_of_mem_iff hs fun x => ?_
      rw [hmem q x]
      refine ⟨fun hx => ?_, fun hx => hsq x hx q (List.mem_cons_self ..)⟩
      have hx' := (hmem p x).2 (hr.trans hx hqp)
      rw [hst, List.mem_append, List.mem_cons] at hx'
      rcases hx' with h | rfl | h
      · exact h
      · exact absurd hx (hr.irrefl _)
      · exact absurd (hr.trans hx (hqt x h)) (hr.irrefl _)
    refine ⟨e q :: t.flatMap fun q => [c q, e q], ?_⟩
    simp only [hLq, hst]
    simp
  · have : L p = L q := (hL p).eq_of_mem_iff (hL q) fun x => by rw [hmem, hmem, h]
    simp only [this]

set_option linter.unusedVariables false in
/-- If `P(κ * b)` fails then `b` is predictable at `κ`. -/
theorem predictable_of_not_positive {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {b : Ordinal.{u}} (hb : 0 < b) (hbκ : b.card ≤ κ)
    (h : ¬ HasPathOrIndepSetOfType (κ.ord * b)) : Predictable κ b := by
  have hV : typeLT (b.ToType ×ₗ Ix κ) = κ.ord * b := by
    rw [Ordinal.type_lt_prod_lex, type_toType, type_toType]
  rw [positive_iff_of_type hV] at h
  push Not at h
  obtain ⟨G, hG, hind⟩ := h
  obtain ⟨r, hr⟩ := exists_normalOrder G hG
  have hIx : #(Ix κ) = κ := Cardinal.mk_ord_toType κ
  have hY : #b.ToType ≤ κ := by rwa [mk_toType]
  -- thin the rows
  obtain ⟨f, hinj, hfR, hrow⟩ := hr.exists_transversal hκ hunc hY
    (fun y => range fun t : Ix κ => (toLex (y, t) : b.ToType ×ₗ Ix κ)) fun y => by
      rw [mk_range_eq _ fun s t hst => (Prod.ext_iff.1 (toLex.injective hst)).2, hIx]
  have hf1 : ∀ p, (ofLex (f p)).1 = p.1 := fun p => by
    obtain ⟨t, ht⟩ := hfR p
    rw [← ht]
    rfl
  -- the normal order on the chosen points, their colours and names
  let r' : b.ToType × Ix κ → b.ToType × Ix κ → Prop := fun q p => r (f q) (f p)
  have hr' : NormalOrder (compGraph r') r' :=
    ⟨fun a => hr.irrefl _, fun h1 h2 => hr.trans h1 h2,
      fun a => (hr.finite_below (f a)).preimage hinj.injOn,
      fun h1 h2 => (hr.chain_below h1 h2).imp_left fun h => hinj h,
      fun h => h.2, fun ⟨x, hx⟩ => hr.no_chain ⟨fun n => f (x n), hx⟩⟩
  obtain ⟨φ⟩ : Nonempty (Ix κ ≃ Ix κ × Ix κ) := by
    rw [← Cardinal.eq, ← mul_def, hIx, mul_eq_self hunc.le]
  obtain ⟨e⟩ : Nonempty (b.ToType × Ix κ ↪ Ix κ) := by
    rw [← Cardinal.le_def, mk_prod, Cardinal.lift_id, Cardinal.lift_id, hIx]
    exact (mul_le_mul' hY le_rfl).trans (mul_eq_self hunc.le).le
  let c : b.ToType × Ix κ → Ix κ := fun p => (φ p.2).1
  obtain ⟨W, hW, hpre, hcongr⟩ := hr'.exists_code c e e.injective
  obtain ⟨i₀⟩ : Nonempty (Ix κ) :=
    Cardinal.mk_ne_zero_iff.1 (by rw [hIx]; exact (aleph0_pos.trans hunc).ne')
  have hWrow : ∀ p, W p = W (p.1, i₀) := fun p =>
    hcongr _ _ fun x => ⟨hrow x p.1 p.2 i₀, hrow x p.1 i₀ p.2⟩
  refine ⟨fun y => W (y, i₀), fun ⟨x, hx⟩ => hW ⟨x, fun n => ?_⟩, fun g => ?_⟩
  · obtain ⟨y, hy⟩ := hx n
    exact ⟨_, hy⟩
  -- a predictor determines an antichain
  let N : Set (b.ToType ×ₗ Ix κ) := f '' {p | c p = g (W p) ∧ Evades g (W p)}
  have hN : ∀ v ∈ N, ∀ v' ∈ N, ¬ r v v' := by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩ _ ⟨p, ⟨-, hp⟩, rfl⟩ hqp
    exact hp (W q) (c q) (hpre q p hqp) hq.symm
  have hNV : typeLT N ≤ typeLT (b.ToType ×ₗ Ix κ) :=
    Ordinal.type_le_iff'.2 ⟨⟨⟨fun v => v.1, Subtype.val_injective⟩, Iff.rfl⟩⟩
  have hlt : typeLT N < κ.ord * b :=
    lt_of_le_of_ne (hNV.trans hV.le) (hind N (hr.isIndepSet hN))
  have hle : κ.ord * typeLT {y | Evades g (W (y, i₀))} ≤ typeLT N := by
    refine Descent.mul_le_typeLT_of_blocks
      (B := fun y : {y | Evades g (W (y, i₀))} => f '' {p | p.1 = y.1 ∧ c p = g (W p)}) ?_ ?_ ?_
    · rintro y z hyz _ ⟨p, ⟨hp, -⟩, rfl⟩ _ ⟨q, ⟨hq, -⟩, rfl⟩
      refine Prod.Lex.lt_iff.2 (.inl ?_)
      rw [hf1, hf1, hp, hq]
      exact hyz
    · intro y
      refine le_trans (ord_le_ord.2 ?_) (ord_le_type (· < ·))
      rw [mk_image_eq hinj]
      refine hIx.symm.le.trans (Cardinal.mk_le_of_injective
        (f := fun t => ⟨(y.1, φ.symm (g (W (y.1, i₀)), t)), rfl, ?_⟩) fun s t hst => ?_)
      · simpa [c] using congrArg g (hWrow (y.1, φ.symm (g (W (y.1, i₀)), t))).symm
      · have := φ.symm.injective (Prod.ext_iff.1 (Subtype.ext_iff.1 hst)).2
        exact (Prod.ext_iff.1 this).2
    · rintro y _ ⟨p, ⟨hp, hc⟩, rfl⟩
      refine ⟨p, ⟨hc, ?_⟩, rfl⟩
      rw [hWrow, hp]
      exact y.2
  by_contra! hge
  exact ((mul_le_mul' le_rfl hge).trans hle).not_gt hlt

end RaylessOrdinals
