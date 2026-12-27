import RaylessOrdinals.SumsAux

/-!
# Finite sums of principal ordinals

The statement `P(α)` for a nonzero limit ordinal `α` is equivalent to the conjunction of the
statements `P(ω ^ δ)` for the terms `ω ^ δ` of the Cantor normal form of `α`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

open SetTypes

universe u

/-! ### Transfer -/

/-- Graphs induced along injective maps from rayless graphs are rayless. -/
theorem Rayless.comap {V W : Type*} {G : SimpleGraph V} (h : Rayless G) {f : W → V}
    (hf : Function.Injective f) : Rayless (G.comap f) := fun ⟨p, hp, hadj⟩ =>
  h ⟨fun n => f (p n), hf.comp hp, hadj⟩

/-- A copy of a rayless graph on a subset of a larger vertex set is rayless. -/
theorem Rayless.map {V W : Type*} {G : SimpleGraph W} (h : Rayless G) (f : W ↪ V) :
    Rayless (G.map f) := by
  rintro ⟨p, hp, hadj⟩
  have hq : ∀ n, ∃ x, f x = p n := fun n => by
    obtain ⟨-, x, y, -, hx, -⟩ := hadj n
    exact ⟨x, hx⟩
  choose q hq using hq
  refine h ⟨q, fun m n hmn => hp (by rw [← hq, ← hq, hmn]), fun n => ?_⟩
  have := hadj n
  rwa [← hq, ← hq, SimpleGraph.map_adj_apply] at this

/-- `P(α)` can be tested on any well-ordered set of type `α`. -/
theorem positive_iff_of_type {V : Type u} [LinearOrder V] [WellFoundedLT V] {α : Ordinal.{u}}
    (h : typeLT V = α) :
    HasPathOrIndepSetOfType α ↔
      ∀ G : SimpleGraph V, Rayless G → ∃ s : Set V, G.IsIndepSet s ∧ typeLT s = α := by
  obtain ⟨e'⟩ := type_eq.1 (h.trans (type_toType α).symm)
  let e : V ≃o α.ToType := OrderIso.ofRelIsoLT e'
  constructor
  · intro hP G hG
    obtain hp | ⟨s, hs, hsα⟩ := hP (G.comap e.symm)
    · exact absurd hp (hG.comap e.symm.injective)
    · refine ⟨e.symm '' s, ?_, (type_image e.symm.strictMono s).trans hsα⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hs ha hb fun h => hab (congrArg _ h)
  · intro hP G
    refine or_iff_not_imp_left.2 fun hG => ?_
    obtain ⟨s, hs, hsα⟩ := hP (G.comap e) (Rayless.comap hG e.injective)
    refine ⟨e '' s, ?_, (type_image e.strictMono s).trans hsα⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hs ha hb fun h => hab (congrArg _ h)

/-! ### Antichains of type a finite sum of powers of `ω` -/

section antichains

variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Prop}

/-- If `P(ω ^ δ)` holds, then every set of type at least `ω ^ δ` contains, for every normal order,
an antichain of type at least `ω ^ δ`. -/
theorem NormalOrder.exists_antichain (hr : NormalOrder G r) {δ : Ordinal.{u}}
    (hP : HasPathOrIndepSetOfType (ω ^ δ)) {S : Set V} (hS : ω ^ δ ≤ typeLT S) :
    ∃ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, ¬ r a b) ∧ ω ^ δ ≤ typeLT A := by
  obtain ⟨f, hf⟩ := le_type_iff.1 hS
  obtain hp | ⟨s, hs, hsδ⟩ := hP ((compGraph r).comap f)
  · exact absurd hp (hr.rayless.comap f.injective)
  · refine ⟨f '' s, ?_, ?_, ((type_image f.strictMono s).trans hsδ).ge⟩
    · rintro _ ⟨a, -, rfl⟩
      exact hf a
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have hne : f a ≠ f b := fun h => hr.irrefl (f b) (h ▸ hab)
      exact hs ha hb (fun h => hne (congrArg f h)) ⟨hne, .inl hab⟩

/-- One half of `NormalOrder.exists_pair`: the case in which many elements of `B` have an element
of `A` below them. -/
theorem NormalOrder.exists_pair_of_below (hr : NormalOrder G r) {δ ε : Ordinal.{u}} (hδ : 0 < δ)
    {A B : Set V} (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ r a b) (tA : ω ^ δ ≤ typeLT A)
    (tB : ω ^ ε ≤ typeLT ({b ∈ B | ∃ a ∈ A, r a b} : Set V)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ω ^ δ ≤ typeLT A' ∧ ω ^ ε ≤ typeLT B' ∧
      ∀ a ∈ A', ∀ b ∈ B', ¬ r a b ∧ ¬ r b a := by
  obtain ⟨X, Y, hX, hY, hXY, tX, tY⟩ := exists_disjoint_opow_le hδ tA
  have fin : ∀ Z ⊆ A, ω ^ δ ≤ typeLT Z →
      ω ^ ε ≤ typeLT ({b ∈ B | (∃ a ∈ A, r a b) ∧ ∀ a ∈ Z, ¬ r a b} : Set V) →
      ∃ A' ⊆ A, ∃ B' ⊆ B, ω ^ δ ≤ typeLT A' ∧ ω ^ ε ≤ typeLT B' ∧
        ∀ a ∈ A', ∀ b ∈ B', ¬ r a b ∧ ¬ r b a := by
    intro Z hZ tZ t
    refine ⟨Z, hZ, _, sep_subset _ _, tZ, t, fun a ha b hb => ⟨hb.2.2 a ha, fun hba => ?_⟩⟩
    obtain ⟨c, hc, hcb⟩ := hb.2.1
    exact hA c hc a (hZ ha) (hr.trans hcb hba)
  have cover : ({b ∈ B | ∃ a ∈ A, r a b} : Set V) ⊆
      {b ∈ B | (∃ a ∈ A, r a b) ∧ ∀ a ∈ X, ¬ r a b} ∪
        {b ∈ B | (∃ a ∈ A, r a b) ∧ ∀ a ∈ Y, ¬ r a b} := by
    rintro b ⟨hb, hab⟩
    by_cases h : ∀ a ∈ X, ¬ r a b
    · exact .inl ⟨hb, hab, h⟩
    · push Not at h
      obtain ⟨x, hx, hxb⟩ := h
      refine .inr ⟨hb, hab, fun y hy hyb => ?_⟩
      rcases hr.chain_below hxb hyb with h | h | h
      · exact Set.disjoint_left.1 hXY hx (h ▸ hy)
      · exact hA x (hX hx) y (hY hy) h
      · exact hA y (hY hy) x (hX hx) h
  rcases opow_le_type_union ε (tB.trans (type_mono cover)) with t | t
  exacts [fin X hX tX t, fin Y hY tY t]

/-- Two antichains of types at least `ω ^ δ` and `ω ^ ε` can be shrunk to sets of the same kind
such that no element of one of them is comparable with an element of the other. -/
theorem NormalOrder.exists_pair (hr : NormalOrder G r) {δ ε : Ordinal.{u}} (hδ : 0 < δ)
    (hε : 0 < ε) {A B : Set V} (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ r a b) (hB : ∀ a ∈ B, ∀ b ∈ B, ¬ r a b)
    (tA : ω ^ δ ≤ typeLT A) (tB : ω ^ ε ≤ typeLT B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ω ^ δ ≤ typeLT A' ∧ ω ^ ε ≤ typeLT B' ∧
      ∀ a ∈ A', ∀ b ∈ B', ¬ r a b ∧ ¬ r b a := by
  have split : ∀ C D : Set V, C ⊆ {c ∈ C | ∃ d ∈ D, r d c} ∪ {c ∈ C | ∀ d ∈ D, ¬ r d c} := by
    intro C D c hc
    by_cases h : ∃ d ∈ D, r d c
    · exact .inl ⟨hc, h⟩
    · exact .inr ⟨hc, by push Not at h; exact h⟩
  rcases opow_le_type_union ε (tB.trans (type_mono (split B A))) with t | tB'
  · exact hr.exists_pair_of_below hδ hA tA t
  rcases opow_le_type_union δ (tA.trans (type_mono (split A B))) with t | tA'
  · obtain ⟨B', hB', A', hA', h₁, h₂, h₃⟩ := hr.exists_pair_of_below hε hB tB t
    exact ⟨A', hA', B', hB', h₂, h₁, fun a ha b hb => (h₃ b hb a ha).symm⟩
  · exact ⟨_, sep_subset _ _, _, sep_subset _ _, tA', tB',
      fun a ha b hb => ⟨hb.2 a ha.1, ha.2 b hb.1⟩⟩

/-- The version of `NormalOrder.exists_pair` in which the second antichain has type at least a
finite sum of powers of `ω`. -/
theorem NormalOrder.exists_pair_sum (hr : NormalOrder G r) {δ : Ordinal.{u}} (hδ : 0 < δ)
    (l : List Ordinal.{u}) (hl : ∀ ε ∈ l, 0 < ε) : ∀ {A B : Set V},
    (∀ a ∈ A, ∀ b ∈ A, ¬ r a b) → (∀ a ∈ B, ∀ b ∈ B, ¬ r a b) → ω ^ δ ≤ typeLT A →
    (l.map (ω ^ ·)).sum ≤ typeLT B →
    ∃ A' ⊆ A, ∃ B' ⊆ B, ω ^ δ ≤ typeLT A' ∧ (l.map (ω ^ ·)).sum ≤ typeLT B' ∧
      ∀ a ∈ A', ∀ b ∈ B', ¬ r a b ∧ ¬ r b a := by
  induction l with
  | nil =>
    intro A B _ _ tA _
    exact ⟨A, subset_rfl, ∅, empty_subset _, tA, by simp, by simp⟩
  | cons ε l ih =>
    intro A B hA hB tA tB
    rw [List.map_cons, List.sum_cons] at tB
    obtain ⟨X, Y, hX, hY, hXY, tX, tY⟩ := exists_split_add tB
    obtain ⟨A₁, hA₁, X₁, hX₁, tA₁, tX₁, h₁⟩ := hr.exists_pair hδ (hl ε List.mem_cons_self) hA
      (fun a ha b hb => hB a (hX ha) b (hX hb)) tA tX
    obtain ⟨A₂, hA₂, Y₂, hY₂, tA₂, tY₂, h₂⟩ := ih (fun ε hε => hl ε (List.mem_cons_of_mem _ hε))
      (fun a ha b hb => hA a (hA₁ ha) b (hA₁ hb)) (fun a ha b hb => hB a (hY ha) b (hY hb)) tA₁ tY
    refine ⟨A₂, hA₂.trans hA₁, X₁ ∪ Y₂, union_subset (hX₁.trans hX) (hY₂.trans hY), tA₂, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact (add_le_add tX₁ tY₂).trans
        (type_add_le_union fun x hx y hy => hXY x (hX₁ hx) y (hY₂ hy))
    · rintro a ha b (hb | hb)
      exacts [h₁ a (hA₂ ha) b hb, h₂ a ha b hb]

/-- If `P(ω ^ δ)` holds for all `δ` in a list of positive ordinals, then every set whose type is
at least the sum of these powers contains an antichain of the same kind. -/
theorem NormalOrder.exists_antichain_sum (hr : NormalOrder G r) (l : List Ordinal.{u})
    (hl : ∀ δ ∈ l, 0 < δ) (hP : ∀ δ ∈ l, HasPathOrIndepSetOfType (ω ^ δ)) : ∀ {S : Set V},
    (l.map (ω ^ ·)).sum ≤ typeLT S →
    ∃ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, ¬ r a b) ∧ (l.map (ω ^ ·)).sum ≤ typeLT A := by
  induction l with
  | nil => exact fun _ => ⟨∅, empty_subset _, by simp, by simp⟩
  | cons δ l ih =>
    intro S hS
    rw [List.map_cons, List.sum_cons] at hS
    obtain ⟨X, Y, hX, hY, hXY, tX, tY⟩ := exists_split_add hS
    obtain ⟨A, hA, aA, tA⟩ := hr.exists_antichain (hP δ List.mem_cons_self) tX
    obtain ⟨B, hB, aB, tB⟩ := ih (fun ε hε => hl ε (List.mem_cons_of_mem _ hε))
      (fun ε hε => hP ε (List.mem_cons_of_mem _ hε)) tY
    obtain ⟨A₁, hA₁, B₁, hB₁, tA₁, tB₁, h⟩ := hr.exists_pair_sum (hl δ List.mem_cons_self) l
      (fun ε hε => hl ε (List.mem_cons_of_mem _ hε)) aA aB tA tB
    refine ⟨A₁ ∪ B₁, union_subset ((hA₁.trans hA).trans hX) ((hB₁.trans hB).trans hY), ?_, ?_⟩
    · rintro a (ha | ha) b (hb | hb)
      exacts [aA a (hA₁ ha) b (hA₁ hb), (h a ha b hb).1, (h b hb a ha).2,
        aB a (hB₁ ha) b (hB₁ hb)]
    · rw [List.map_cons, List.sum_cons]
      exact (add_le_add tA₁ tB₁).trans
        (type_add_le_union fun x hx y hy => hXY x (hA (hA₁ hx)) y (hB (hB₁ hy)))

end antichains

/-- `P(α)` holds if `α` is a finite sum of powers `ω ^ δ` with `δ > 0` for which `P(ω ^ δ)`
holds. -/
theorem positive_sum (l : List Ordinal.{u}) (hl : ∀ δ ∈ l, 0 < δ)
    (hP : ∀ δ ∈ l, HasPathOrIndepSetOfType (ω ^ δ)) :
    HasPathOrIndepSetOfType (l.map (ω ^ ·)).sum := by
  refine (positive_iff_of_type (type_toType _)).2 fun G hG => ?_
  obtain ⟨r, hr⟩ := exists_normalOrder G hG
  obtain ⟨A, -, aA, tA⟩ := hr.exists_antichain_sum l hl hP (S := univ)
    (le_type_iff.2 ⟨RelEmbedding.refl _, fun _ => mem_univ _⟩)
  exact ⟨A, hr.isIndepSet aA, le_antisymm ((type_set_le A).trans (type_toType _).le) tA⟩

/-! ### Passing to a single term -/

/-- The type of a sum decreases if a term `ω ^ δ` followed by less than `ω ^ (δ + 1)` is replaced
by something smaller. -/
theorem add_opow_add_lt {σ δ τ μ : Ordinal.{u}} (hτ : τ < ω ^ (δ + 1)) (hμ : μ < ω ^ δ) :
    σ + μ + τ < σ + ω ^ δ + τ := by
  rw [add_assoc, add_assoc]
  refine add_lt_add_right ?_ σ
  rcases lt_or_ge τ (ω ^ δ) with h | h
  · exact (isPrincipal_add_omega0_opow δ hμ h).trans_le (le_self_add)
  · rw [add_of_omega0_opow_le hμ h]
    refine lt_of_le_of_ne le_add_self fun he => absurd hτ (not_lt.2 ?_)
    rw [opow_add_one]
    exact add_eq_right_iff_mul_omega0_le.1 he.symm

/-- `P(σ + ω ^ δ + τ)` implies `P(ω ^ δ)` if `τ < ω ^ (δ + 1)`. -/
theorem positive_term {σ δ τ : Ordinal.{u}} (hτ : τ < ω ^ (δ + 1))
    (h : HasPathOrIndepSetOfType (σ + ω ^ δ + τ)) : HasPathOrIndepSetOfType (ω ^ δ) := by
  refine (positive_iff_of_type (type_toType _)).2 fun G hG => ?_
  have hV : typeLT ((σ.ToType ⊕ₗ (ω ^ δ).ToType) ⊕ₗ τ.ToType) = σ + ω ^ δ + τ := by
    simp only [type_lt_sum_lex, type_toType]
  let f : (ω ^ δ).ToType ↪ (σ.ToType ⊕ₗ (ω ^ δ).ToType) ⊕ₗ τ.ToType :=
    ⟨fun x => toLex (.inl (toLex (.inr x))), fun x y hxy => by simpa using hxy⟩
  obtain ⟨s, hs, hsα⟩ := (positive_iff_of_type hV).1 h (G.map f) (hG.map f)
  have hM : G.IsIndepSet (f ⁻¹' s) := by
    intro a ha b hb hab hadj
    exact hs ha hb (fun h => hab (f.injective h)) (SimpleGraph.map_adj_apply.2 hadj)
  refine ⟨f ⁻¹' s, hM, le_antisymm ((type_set_le _).trans (type_toType _).le) ?_⟩
  by_contra! hlt
  let g : (σ.ToType ⊕ₗ (f ⁻¹' s)) ⊕ₗ τ.ToType → (σ.ToType ⊕ₗ (ω ^ δ).ToType) ⊕ₗ τ.ToType :=
    fun z => toLex (Sum.map (fun y => toLex (Sum.map id Subtype.val (ofLex y))) id (ofLex z))
  have hg : StrictMono g := by
    intro z w hzw
    induction z using Lex.rec with | _ z
    induction w using Lex.rec with | _ w
    rcases z with z | z <;> rcases w with w | w
    · have hzw := Sum.Lex.inl_lt_inl_iff.1 hzw
      refine Sum.Lex.inl_lt_inl_iff.2 ?_
      induction z using Lex.rec with | _ z
      induction w using Lex.rec with | _ w
      rcases z with z | z <;> rcases w with w | w
      · exact Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inl_iff.1 hzw)
      · exact Sum.Lex.inl_lt_inr _ _
      · exact absurd hzw Sum.Lex.not_inr_lt_inl
      · exact Sum.Lex.inr_lt_inr_iff.2 (Subtype.coe_lt_coe.2 (Sum.Lex.inr_lt_inr_iff.1 hzw))
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd hzw Sum.Lex.not_inr_lt_inl
    · exact Sum.Lex.inr_lt_inr_iff.2 (Sum.Lex.inr_lt_inr_iff.1 hzw)
  have hsub : s ⊆ g '' univ := by
    intro x hx
    rcases x with (x | x) | x
    · exact ⟨toLex (.inl (toLex (.inl x))), mem_univ _, rfl⟩
    · exact ⟨toLex (.inl (toLex (.inr ⟨x, hx⟩))), mem_univ _, rfl⟩
    · exact ⟨toLex (.inr x), mem_univ _, rfl⟩
  have hle : σ + ω ^ δ + τ ≤ σ + typeLT (f ⁻¹' s) + τ := by
    rw [← hsα]
    refine (type_mono hsub).trans ((type_image hg univ).le.trans ((type_set_le _).trans ?_))
    simp only [type_lt_sum_lex, type_toType, le_refl]
  exact absurd (add_opow_add_lt (σ := σ) hτ hlt) (not_lt.2 hle)

/-! ### Cantor normal forms -/

/-- The position of a term of the Cantor normal form. -/
theorem exists_eq_add_of_mem_CNF (α : Ordinal.{u}) : ∀ p ∈ CNF ω α,
    ∃ σ τ, α = σ + ω ^ p.1 + τ ∧ τ < ω ^ (p.1 + 1) := by
  refine CNF.rec ω ?_ (fun α hα ih => ?_) α
  · simp
  · rw [CNF.ne_zero hα]
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨0, α - ω ^ log ω α, ?_, ?_⟩
      · rw [zero_add, Ordinal.add_sub_cancel_of_le (opow_log_le_self ω hα)]
      · exact (Ordinal.sub_le_self _ _).trans_lt (lt_opow_succ_log_self one_lt_omega0 α)
    · obtain ⟨σ, τ, h, hτ⟩ := ih p hp
      refine ⟨ω ^ log ω α * (α / ω ^ log ω α) + σ, τ, ?_, hτ⟩
      conv_lhs => rw [← div_add_mod α (ω ^ log ω α), h]
      simp only [add_assoc]

/-- Every ordinal is the sum of a list of powers `ω ^ δ` with exponents from its Cantor normal
form. -/
theorem exists_sum_eq (α : Ordinal.{u}) : ∃ l : List Ordinal.{u},
    (∀ δ ∈ l, ∃ p ∈ CNF ω α, p.1 = δ) ∧ (l.map (ω ^ ·)).sum = α := by
  have rep : ∀ (x : Ordinal.{u}) (n : ℕ), (List.replicate n x).sum = x * n := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.sum_cons, ih, Nat.add_comm, Nat.cast_add, mul_add,
        Nat.cast_one, mul_one]
  refine CNF.rec ω ⟨[], by simp, by simp⟩ (fun α hα ih => ?_) α
  obtain ⟨l, hl, hs⟩ := ih
  obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt α one_lt_omega0)
  refine ⟨List.replicate n (log ω α) ++ l, fun δ hδ => ?_, ?_⟩
  · rw [CNF.ne_zero hα]
    rcases List.mem_append.1 hδ with h | h
    · exact ⟨_, List.mem_cons_self, (List.eq_of_mem_replicate h).symm⟩
    · obtain ⟨p, hp, rfl⟩ := hl δ h
      exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
  · rw [List.map_append, List.sum_append, hs, List.map_replicate, rep, ← hn, div_add_mod]

/-- The exponents in the Cantor normal form of a limit ordinal are positive. -/
theorem pos_of_mem_CNF {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    ∀ p ∈ CNF ω α, 0 < p.1 := by
  intro p hp
  by_contra! hp0
  obtain ⟨σ, τ, hα, hτ⟩ := exists_eq_add_of_mem_CNF α p hp
  rw [nonpos_iff_eq_zero.1 hp0, zero_add, opow_one] at hτ
  rw [nonpos_iff_eq_zero.1 hp0, opow_zero] at hα
  obtain ⟨n, rfl⟩ := lt_omega0.1 hτ
  have : α = Order.succ (σ + n) := by
    rw [hα, Order.succ_eq_add_one, add_assoc, add_assoc]
    congr 1
    exact_mod_cast Nat.add_comm 1 n
  exact Order.not_isSuccLimit_succ _ (this ▸ h)

/-- A nonzero limit ordinal is positive if and only if every principal term of its Cantor normal
form is positive. -/
theorem positive_iff_terms {α : Ordinal.{u}} (h : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔
      ∀ p ∈ CNF ω α, HasPathOrIndepSetOfType (ω ^ p.1) := by
  constructor
  · intro hP p hp
    obtain ⟨σ, τ, hα, hτ⟩ := exists_eq_add_of_mem_CNF α p hp
    exact positive_term hτ (hα ▸ hP)
  · intro hP
    obtain ⟨l, hl, hs⟩ := exists_sum_eq α
    rw [← hs]
    refine positive_sum l (fun δ hδ => ?_) (fun δ hδ => ?_)
    · obtain ⟨p, hp, rfl⟩ := hl δ hδ
      exact pos_of_mem_CNF h p hp
    · obtain ⟨p, hp, rfl⟩ := hl δ hδ
      exact hP p hp

/-- Finite sums of positive principal ordinals are positive. -/
theorem positive_of_powers {α : Ordinal.{u}} (h : Order.IsSuccLimit α)
    (hp : ∀ δ : Ordinal.{u}, 0 < δ → ω ^ δ ≤ α → HasPathOrIndepSetOfType (ω ^ δ)) :
    HasPathOrIndepSetOfType α := by
  refine (positive_iff_terms h).2 fun p hp' => hp _ (pos_of_mem_CNF h p hp') ?_
  obtain ⟨σ, τ, hα, -⟩ := exists_eq_add_of_mem_CNF α p hp'
  calc ω ^ p.1 ≤ σ + ω ^ p.1 := le_add_self
    _ ≤ σ + ω ^ p.1 + τ := le_self_add
    _ = α := hα.symm

end RaylessOrdinals
