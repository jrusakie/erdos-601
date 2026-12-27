import RaylessOrdinals.Answer

/-!
# Lower bounds for the first predictable ordinal

Let `κ` be a regular uncountable cardinal. If `κ = λ⁺`, no exponent below `λ + 2` is obstructed at
`κ`; if `κ` is a limit cardinal, no exponent below `κ` is. In `ZFC` this gives `P(ω ^ δ)` for
`κ ≤ δ < κ * (λ + 2)` or `κ ≤ δ < κ * κ`, and no ordinal below `κ ^ (λ + 2)` or `κ ^ κ` is
predictable at `κ`. For `κ = ℵ₁` this is the theorem of Erdős, Hajnal and Milner.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

/-! ### Ranks of bounded functions -/

/-- A function with values at most `c` on an infinite set of size greater than `|c|` does not have
rank `c + 1`. -/
theorem not_rankGE_of_le (c : Ordinal.{u}) : ∀ {A : Type u} (f : A → Ordinal.{u}), ℵ₀ ≤ #A →
    c.card < #A → (∀ i, f i ≤ c) → ¬ RankGE f (c + 1) := by
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro A f hinf hc hf h
    have hA : Infinite A := infinite_iff.2 hinf
    obtain ⟨g, less, rank⟩ := h
    have hcc : c < c + 1 := Order.lt_add_one_iff.2 le_rfl
    let I : Set A := {i | ¬ g c hcc i < f i}ᶜ
    have hI : #I = #A := by
      refine mk_compl_of_infinite _ (LT.lt.trans_le ?_ hinf)
      exact (less c hcc).lt_aleph0
    have hg : ∀ i : I, g c hcc i < c := fun i => (not_not.1 i.2).trans_le (hf i)
    have hr : RankGE (fun i : I => g c hcc i) c :=
      (rank c hcc).comp Subtype.val Subtype.val_injective
    rcases zero_or_succ_or_isSuccLimit c with rfl | ⟨d, rfl⟩ | hlim
    · have : Nonempty I := mk_ne_zero_iff.1 (hI ▸ (aleph0_pos.trans_le hinf).ne')
      exact not_lt_zero (hg this.some)
    · refine ih d (Order.lt_succ d) (fun i : I => g _ hcc i) (hI ▸ hinf) ?_
        (fun i => Order.lt_succ_iff.1 (hg i)) hr
      exact (card_le_card (Order.le_succ d)).trans_lt (hI ▸ hc)
    · obtain ⟨a, ha⟩ := infinite_pigeonhole_card_lt
        (fun i : I => ToType.mk ⟨g c hcc i, hg i⟩) (by rwa [mk_toType, hI]) (hI ▸ hinf)
      rw [mk_toType] at ha
      have hcω : ℵ₀ ≤ c.card := by
        rw [← ord_le, ord_aleph0]
        exact omega0_le_of_isSuccLimit hlim
      set d : Ordinal.{u} := (ToType.mk.symm a : Ordinal.{u}) with hd
      have hdc : d < c := (ToType.mk.symm a).2
      refine ih d hdc (fun i : (fun i : I => ToType.mk ⟨g c hcc i, hg i⟩) ⁻¹' {a} =>
        g c hcc i.1) (hcω.trans ha.le) ((card_le_card hdc.le).trans_lt ha) (fun i => ?_)
        ((hr.comp Subtype.val Subtype.val_injective).mono (by simp) ?_)
      · have hi := congrArg (fun x => (ToType.mk.symm x : Ordinal.{u})) i.2
        simp only [OrderIso.symm_apply_apply] at hi
        exact hi.le
      · exact Order.add_one_le_iff.2 hdc

/-! ### Exponents which are not obstructed -/

/-- Let `|e| < κ`, and suppose that every `c < e`, except possibly the predecessor of `e` if this is
a limit of cofinality less than `κ`, has size less than some infinite cardinal `m < κ`. Then `e` is
not obstructed at `κ`. -/
theorem not_obstruction_of_small {κ : Cardinal.{u}} (hκ : κ.IsRegular) {e : Ordinal.{u}}
    (he : e.card < κ)
    (h : ∀ c < e, ¬ (e = c + 1 ∧ Order.IsSuccLimit c) → ∃ m < κ, ℵ₀ ≤ m ∧ c.card < m) :
    ¬ Obstruction κ e := by
  rintro (⟨δ, hδ, hδe, w, hw, hr⟩ | ⟨b, rfl, hb, hr⟩)
  · have hle : δ ≤ e := by
      rcases hδe with rfl | ⟨rfl, -⟩
      · exact le_rfl
      · exact le_self_add
    obtain ⟨a, ha⟩ := infinite_pigeonhole_card (fun i => ToType.mk ⟨w i, hw i⟩) κ
      (mk_ord_toType κ).ge hκ.aleph0_le (by
        rw [mk_toType, hκ.cof_ord]
        exact (card_le_card hle).trans_lt he)
    set c : Ordinal.{u} := (ToType.mk.symm a : Ordinal.{u}) with hc
    have hcδ : c < δ := (ToType.mk.symm a).2
    have hc1 : c + 1 < δ := by
      rw [← Order.succ_eq_add_one]
      exact hδ.succ_lt hcδ
    obtain ⟨m, hm, hm0, hcm⟩ := h c (hcδ.trans_le hle) fun h' => (hc1.trans_le hle).ne' h'.1
    obtain ⟨A, hA, rfl⟩ := le_mk_iff_exists_subset.1 (hm.le.trans ha)
    refine not_rankGE_of_le c (fun i : A => w i) hm0 hcm (fun i => ?_)
      ((hr A hm).mono (by simp) hc1.le)
    have hi : ToType.mk ⟨w i, hw i⟩ = a := hA i.2
    rw [hc, ← hi, OrderIso.symm_apply_apply]
  · have hbc : b.card < κ := (card_le_card le_self_add).trans_lt he
    obtain ⟨m, hm, hm0, hcm⟩ := h b (Order.lt_add_one_iff.2 le_rfl) fun h' =>
      ((hb h'.2).trans (cof_le_card b)).not_gt hbc
    obtain ⟨A, -, rfl⟩ := le_mk_iff_exists_subset.1
      (show m ≤ #(univ : Set (Ix κ)) by rw [mk_univ, mk_ord_toType]; exact hm.le)
    exact not_rankGE_of_le b (fun _ : A => b) hm0 hcm (fun _ => le_rfl) (hr A hm)

/-- No exponent below `λ + 2` is obstructed at `κ = λ⁺`. -/
theorem not_obstruction_of_lt_succ {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) {e : Ordinal.{u}}
    (he : e < l.ord + 2) : ¬ Obstruction (Order.succ l) e := by
  have he1 : e ≤ l.ord + 1 := by
    rwa [← one_add_one_eq_two, ← add_assoc, Order.lt_add_one_iff] at he
  have hc : e.card ≤ l := by
    refine (card_le_card he1).trans ?_
    rw [card_add, card_ord, card_one]
    exact (add_one_eq hl).le
  refine not_obstruction_of_small (isRegular_succ hl) (Order.lt_succ_iff.2 hc) fun c hce hn =>
    ⟨l, Order.lt_succ l, hl, lt_ord.1 (lt_of_le_of_ne ?_ ?_)⟩
  · exact Order.lt_add_one_iff.1 (hce.trans_le he1)
  · rintro rfl
    exact hn ⟨le_antisymm he1 (Order.add_one_le_iff.2 hce), isSuccLimit_ord hl⟩

/-- No exponent below `κ` is obstructed at a regular uncountable limit cardinal `κ`. -/
theorem not_obstruction_of_lt_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hlim : Order.IsSuccLimit κ) {e : Ordinal.{u}} (he : e < κ.ord) : ¬ Obstruction κ e :=
  not_obstruction_of_small hκ (lt_ord.1 he) fun c hce _ =>
    ⟨max ℵ₀ (Order.succ c.card), max_lt hunc (hlim.succ_lt (lt_ord.1 (hce.trans he))),
      le_max_left _ _, (Order.lt_succ _).trans_le (le_max_right _ _)⟩

/-! ### Positive theorems -/

/-- If no infinite exponent below `E` is obstructed at the regular uncountable cardinal `κ`, then
`P(ω ^ δ)` holds for `κ ≤ δ < κ * E`. -/
theorem positive_of_lt_ord_mul {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {E : Ordinal.{u}} (h : ∀ e < E, ¬ Obstruction κ e) {δ : Ordinal.{u}} (hδ : κ.ord ≤ δ)
    (hlt : δ < κ.ord * E) : HasPathOrIndepSetOfType (ω ^ δ) := by
  have hκ0 : κ.ord ≠ 0 := hκ.ord_pos.ne'
  have hr : ω ^ (δ % κ.ord) < κ.ord := omega0_opow_lt_ord hunc (mod_lt _ hκ0)
  have he : 0 < δ / κ.ord := (Ordinal.div_pos hκ0).2 hδ
  have key : ω ^ δ = κ.ord ^ (δ / κ.ord) * ω ^ (δ % κ.ord) := by
    rw [ord_opow hunc, ← opow_add, div_add_mod]
  rw [key]
  rcases lt_or_ge (δ / κ.ord) ω with hω | hω
  · obtain ⟨n, hn⟩ := lt_omega0.1 hω
    rw [hn] at he ⊢
    exact positive_of_finite_exponent hκ hunc (by exact_mod_cast he) (opow_pos _ omega0_pos) hr
  · exact positive_of_not_obstruction hκ hunc hω (opow_pos _ omega0_pos) hr
      (h _ ((lt_mul_iff_div_lt hκ0).1 hlt))

/-- `P(ω ^ δ)` holds in `ZFC` for `κ ≤ δ < κ * (λ + 2)`, where `κ = λ⁺`. For `λ = ℵ₀` this is the
theorem of Erdős, Hajnal and Milner. -/
theorem positive_of_lt_succ {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) {δ : Ordinal.{u}}
    (hδ : (Order.succ l).ord ≤ δ) (hlt : δ < (Order.succ l).ord * (l.ord + 2)) :
    HasPathOrIndepSetOfType (ω ^ δ) :=
  positive_of_lt_ord_mul (isRegular_succ hl) (Order.lt_succ_iff.2 hl)
    (fun _ => not_obstruction_of_lt_succ hl) hδ hlt

/-- `P(ω ^ δ)` holds in `ZFC` for `κ ≤ δ < κ * κ`, where `κ` is a regular uncountable limit
cardinal. -/
theorem positive_of_lt_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hlim : Order.IsSuccLimit κ) {δ : Ordinal.{u}} (hδ : κ.ord ≤ δ)
    (hlt : δ < κ.ord * κ.ord) : HasPathOrIndepSetOfType (ω ^ δ) :=
  positive_of_lt_ord_mul hκ hunc (fun _ => not_obstruction_of_lt_limit hκ hunc hlim) hδ hlt

/-! ### Ordinals which are not predictable -/

/-- Multiplication from the left distributes over finite sums of powers of `ω`. -/
theorem ord_mul_sum_opow {κ : Cardinal.{u}} (hunc : ℵ₀ < κ) (l : List Ordinal.{u}) :
    κ.ord * (l.map (ω ^ ·)).sum = ((l.map (κ.ord + ·)).map (ω ^ ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih, omega0_opow_ord_add hunc]

/-- If no exponent below the infinite ordinal `E` is obstructed at the regular uncountable cardinal
`κ`, and `|E| ≤ κ`, then no ordinal below `κ ^ E` is predictable at `κ`. -/
theorem not_predictable_of_lt_opow {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {E : Ordinal.{u}} (hE : ω ≤ E) (hcard : E.card ≤ κ) (h : ∀ e < E, ¬ Obstruction κ e)
    {b : Ordinal.{u}} (hb : b < κ.ord ^ E) : ¬ Predictable κ b := by
  intro hp
  refine not_positive_ord_mul_of_predictable hunc.le
    ((card_le_card hb.le).trans (card_ord_opow_le hunc.le hcard)) hp ?_
  obtain ⟨l, hl, rfl⟩ := exists_sum_eq b
  rw [ord_mul_sum_opow hunc]
  have hκ0 : 0 < κ.ord := hκ.ord_pos
  refine positive_sum _ (fun δ hδ => ?_) fun δ hδ => ?_ <;>
    obtain ⟨η, hη, rfl⟩ := List.mem_map.1 hδ
  · exact hκ0.trans_le le_self_add
  · refine positive_of_lt_ord_mul hκ hunc h le_self_add ?_
    obtain ⟨p, hp, rfl⟩ := hl η hη
    obtain ⟨σ, τ, hα, -⟩ := exists_eq_add_of_mem_CNF _ p hp
    have hle : ω ^ p.1 ≤ (l.map (ω ^ ·)).sum := by
      rw [hα]
      exact le_add_self.trans le_self_add
    have habs := ord_mul_opow_mul (κ := κ) hE 1
    rw [mul_one] at habs
    rw [← opow_lt_opow_iff_right one_lt_omega0, ← ord_opow hunc, omega0_opow_ord_add hunc, ← habs]
    exact mul_lt_mul_of_pos_left (hle.trans_lt hb) hκ0

/-- In `ZFC` no ordinal below `κ ^ (λ + 2)` is predictable at `κ = λ⁺`. -/
theorem not_predictable_of_lt_succ {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) {b : Ordinal.{u}}
    (hb : b < (Order.succ l).ord ^ (l.ord + 2)) : ¬ Predictable (Order.succ l) b := by
  refine not_predictable_of_lt_opow (isRegular_succ hl) (Order.lt_succ_iff.2 hl)
    ((omega0_le_ord.2 hl).trans le_self_add) ?_ (fun _ => not_obstruction_of_lt_succ hl) hb
  rw [card_add, card_ord, card_ofNat]
  exact (add_le_of_le hl le_rfl ((natCast_lt_aleph0 (n := 2)).le.trans hl)).trans (Order.le_succ l)

/-- In `ZFC` no ordinal below `κ ^ κ` is predictable at a regular uncountable limit cardinal
`κ`. -/
theorem not_predictable_of_lt_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hlim : Order.IsSuccLimit κ) {b : Ordinal.{u}} (hb : b < κ.ord ^ κ.ord) :
    ¬ Predictable κ b :=
  not_predictable_of_lt_opow hκ hunc (omega0_le_ord.2 hunc.le) (card_ord κ).le
    (fun _ => not_obstruction_of_lt_limit hκ hunc hlim) hb

end RaylessOrdinals
