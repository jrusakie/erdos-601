import RaylessOrdinals.Antichains
import RaylessOrdinals.Sums

/-!
# Finite set mappings from graphs without large independent sets

A rayless graph on `κ * κ ^ η * q` without independent sets of full type gives a finite set mapping
on `κ ^ η`. Finite set mappings can be copied along short multiples of a power of `κ`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

/-- A strictly monotone map does not decrease order types. -/
private theorem typeLT_le_of_strictMono {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] (f : V → W) (hf : StrictMono f) : typeLT V ≤ typeLT W :=
  Ordinal.type_le_iff'.2 ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

/-- If `a ≤ typeLT W`, there is a strictly monotone map from `a.ToType` to `W`. -/
private theorem exists_strictMono_of_le_type {W : Type u} [LinearOrder W] [WellFoundedLT W]
    {a : Ordinal.{u}} (h : a ≤ typeLT W) : ∃ f : a.ToType → W, StrictMono f := by
  rw [← type_toType a] at h
  obtain ⟨f⟩ := Ordinal.type_le_iff'.1 h
  exact ⟨f, fun _ _ hxy => f.map_rel_iff.2 hxy⟩

/-- A finite set mapping can be given on any well-ordered set of the right type. -/
theorem SetMapping.of_type {κ : Cardinal.{u}} {β : Ordinal.{u}} {V : Type u} [LinearOrder V]
    [WellFoundedLT V] (hV : typeLT V = β) (F : V → Finset (Ix κ))
    (hF : ∀ i, typeLT {x | i ∉ F x} < β) : SetMapping κ β := by
  obtain ⟨e⟩ : Nonempty (β.ToType ≃o V) := by
    have h : typeLT β.ToType = typeLT V := by rw [type_toType, hV]
    exact ⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.1 h).some⟩
  refine ⟨fun x => F (e x), fun i => lt_of_le_of_lt ?_ (hF i)⟩
  exact typeLT_le_of_strictMono (fun x : {x | i ∉ F (e x)} => (⟨e x.1, x.2⟩ : {x | i ∉ F x}))
    fun x y hxy => e.strictMono hxy

/-- An ordinal below a power of `κ` stays below it after multiplication by an ordinal below `κ`. -/
theorem mul_lt_opow_ord {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {t e q : Ordinal.{u}} (he : 0 < e)
    (hq : q < κ.ord) (ht : t < κ.ord ^ e) : t * q < κ.ord ^ e := by
  have hκ1 : 1 < κ.ord := by
    rw [← Cardinal.ord_one, Cardinal.ord_lt_ord]
    exact Cardinal.one_lt_aleph0.trans_le hκ
  have hκ0 : 0 < κ.ord := zero_lt_one.trans hκ1
  rcases Ordinal.zero_or_succ_or_isSuccLimit e with rfl | ⟨c, rfl⟩ | hlim
  · exact absurd he (lt_irrefl _)
  · have hpow : κ.ord ^ (c + 1) = κ.ord ^ c * κ.ord := Ordinal.opow_add_one _ _
    rw [Order.succ_eq_add_one, hpow] at ht ⊢
    obtain ⟨g, hg, htg⟩ :=
      (Ordinal.lt_mul_iff_of_isSuccLimit (Cardinal.isSuccLimit_ord hκ)).1 ht
    calc t * q ≤ κ.ord ^ c * g * q := mul_le_mul_left htg.le q
      _ = κ.ord ^ c * (g * q) := mul_assoc _ _ _
      _ < κ.ord ^ c * κ.ord :=
        (mul_lt_mul_iff_right₀ (Ordinal.opow_pos c hκ0)).2 (Ordinal.isPrincipal_mul_ord hκ hg hq)
  · obtain ⟨c, hc, htc⟩ := (Ordinal.lt_opow_of_isSuccLimit hκ0.ne' hlim).1 ht
    calc t * q ≤ κ.ord ^ c * q := mul_le_mul_left htc.le q
      _ < κ.ord ^ c * κ.ord := (mul_lt_mul_iff_right₀ (Ordinal.opow_pos c hκ0)).2 hq
      _ = κ.ord ^ (c + 1) := (Ordinal.opow_add_one _ _).symm
      _ ≤ κ.ord ^ e := Ordinal.opow_le_opow_right hκ0 (Order.succ_le_of_lt hc)

set_option linter.unusedVariables false in
/-- A graph without the required independent set yields a finite set mapping (in `ZFC`). -/
theorem setMapping_of_negative {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {η q : Ordinal.{u}} (hq0 : 0 < q) (hq : q < κ.ord)
    (h : ¬ HasPathOrIndepSetOfType (κ.ord * (κ.ord ^ η * q))) :
    SetMapping κ (κ.ord ^ η) := by
  classical
  let B : Type u := (κ.ord ^ η).ToType
  have hV : typeLT (q.ToType ×ₗ (B ×ₗ Ix κ)) = κ.ord * (κ.ord ^ η * q) := by
    rw [Ordinal.type_lt_prod_lex, Ordinal.type_lt_prod_lex, type_toType, type_toType, type_toType,
      mul_assoc]
  rw [positive_iff_of_type hV] at h
  push Not at h
  obtain ⟨G, hG, hind⟩ := h
  obtain ⟨r, hr⟩ := exists_normalOrder G hG
  have hIx : #(Ix κ) = κ := Cardinal.mk_ord_toType κ
  -- the blocks of type `κ`
  let pt : q.ToType → B → Ix κ → q.ToType ×ₗ (B ×ₗ Ix κ) := fun a x t => toLex (a, toLex (x, t))
  have pt_inj : ∀ {a a' x x' t t'}, pt a x t = pt a' x' t' → a = a' ∧ x = x' ∧ t = t' := by
    intro a a' x x' t t' he
    have h1 := Prod.ext_iff.1 (toLex.injective he)
    have h2 := Prod.ext_iff.1 (toLex.injective h1.2)
    exact ⟨h1.1, h2.1, h2.2⟩
  have pt_lt : ∀ {a a' x x' t t'}, pt a x t < pt a' x' t' ↔
      a < a' ∨ a = a' ∧ (x < x' ∨ x = x' ∧ t < t') := by
    intro a a' x x' t t'
    simp only [pt, Prod.Lex.toLex_lt_toLex]
  let R : q.ToType × B → Set (q.ToType ×ₗ (B ×ₗ Ix κ)) := fun y => Set.range (pt y.1 y.2)
  have disj : Pairwise fun y z => Disjoint (R y) (R z) := by
    rintro ⟨a, x⟩ ⟨a', x'⟩ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have := pt_inj ht'
    exact hne (Prod.ext this.1.symm this.2.1.symm)
  have card : ∀ y, #(R y) = κ := fun y =>
    (Cardinal.mk_range_eq _ fun t t' he => (pt_inj he).2.2).trans hIx
  obtain ⟨N, hN, hNR⟩ := parallel_antichains hκ hunc R disj card hr
  let M : Ix κ → Set (q.ToType × B) := fun i => {y | #(N i ∩ R y : Set _) = κ}
  -- for every label one of the `q` blocks is small
  have hsmall : ∀ i, ∃ a : q.ToType, typeLT {x : B | (a, x) ∈ M i} < κ.ord ^ η := by
    intro i
    by_contra! hc
    choose e he using fun a => exists_strictMono_of_le_type (hc a)
    have hT : ∀ y : q.ToType × B, y ∈ M i →
        ∃ f : Ix κ → Ix κ, StrictMono f ∧ ∀ t, pt y.1 y.2 (f t) ∈ N i := by
      intro y hy
      have hcard : κ ≤ #{t : Ix κ | pt y.1 y.2 t ∈ N i} := by
        have hy' : #(N i ∩ R y : Set _) = κ := hy
        have hsub : (N i ∩ R y : Set _) ⊆ pt y.1 y.2 '' {t : Ix κ | pt y.1 y.2 t ∈ N i} := by
          rintro _ ⟨hn, t, rfl⟩
          exact ⟨t, hn, rfl⟩
        exact hy'.ge.trans ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le)
      obtain ⟨f, hf⟩ := exists_strictMono_of_le_type (W := {t : Ix κ | pt y.1 y.2 t ∈ N i})
        ((Cardinal.ord_le_ord.2 hcard).trans (Cardinal.ord_le_type (· < ·)))
      exact ⟨fun t => (f t).1, fun _ _ hst => hf hst, fun t => (f t).2⟩
    choose f hf hfN using fun (a : q.ToType) (x : B) => hT (a, (e a x).1) (e a x).2
    refine hind (N i) (hr.isIndepSet (hN i)) (le_antisymm ?_ ?_)
    · exact (typeLT_le_of_strictMono (fun v : N i => v.1) fun _ _ hvw => hvw).trans hV.le
    · refine hV.ge.trans (typeLT_le_of_strictMono (fun v =>
        ⟨pt (ofLex v).1 (e (ofLex v).1 (ofLex (ofLex v).2).1).1
          (f (ofLex v).1 (ofLex (ofLex v).2).1 (ofLex (ofLex v).2).2), hfN _ _ _⟩) ?_)
      intro v w hvw
      obtain ⟨a, x, t, rfl⟩ : ∃ a x t, v = pt a x t := ⟨_, _, _, rfl⟩
      obtain ⟨a', x', t', rfl⟩ : ∃ a x t, w = pt a x t := ⟨_, _, _, rfl⟩
      refine Subtype.mk_lt_mk.2 (pt_lt.2 ?_)
      rcases pt_lt.1 hvw with h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, Or.inl (he a h1)⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hf a x h1⟩⟩
  choose b hb using hsmall
  -- one block is small for `κ` labels
  obtain ⟨a, ha⟩ := Cardinal.infinite_pigeonhole b (by rw [hIx]; exact hunc.le) (by
    rw [hIx, hκ.cof_ord, Cardinal.mk_toType]
    exact Cardinal.lt_ord.1 hq)
  obtain ⟨g⟩ : Nonempty (Ix κ ≃ b ⁻¹' {a}) := Cardinal.eq.1 ha.symm
  have hfin : ∀ x : B, {i : Ix κ | (a, x) ∉ M (g i).1}.Finite := fun x =>
    (hNR (a, x)).preimage (f := fun i => (g i).1) (fun i _ j _ hij => g.injective (Subtype.ext hij))
  refine ⟨fun x => (hfin x).toFinset, fun i => ?_⟩
  have hset : {x : B | i ∉ (hfin x).toFinset} = {x : B | (a, x) ∈ M (g i).1} := by
    ext x
    simp
  have hbi : b (g i).1 = a := (g i).2
  have := hb (g i).1
  rw [hbi] at this
  exact (typeLT_le_of_strictMono (Set.inclusion hset.subset) fun _ _ hxy => hxy).trans_lt this

set_option linter.unusedVariables false in
/-- A finite set mapping on a power extends to all short multiples of that power. -/
theorem SetMapping.mul {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {e q : Ordinal.{u}} (he : 0 < e) (hq0 : 0 < q) (hq : q < κ.ord)
    (h : SetMapping κ (κ.ord ^ e)) : SetMapping κ (κ.ord ^ e * q) := by
  obtain ⟨F, hF⟩ := h
  have hV : typeLT (q.ToType ×ₗ (κ.ord ^ e).ToType) = κ.ord ^ e * q := by
    rw [Ordinal.type_lt_prod_lex, type_toType, type_toType]
  refine SetMapping.of_type hV (fun v => F (ofLex v).2) fun i => ?_
  have hle : typeLT {v : q.ToType ×ₗ (κ.ord ^ e).ToType | i ∉ F (ofLex v).2} ≤
      typeLT (q.ToType ×ₗ {x | i ∉ F x}) := by
    refine typeLT_le_of_strictMono (fun v => toLex ((ofLex v.1).1, ⟨(ofLex v.1).2, v.2⟩)) ?_
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    have hvw' : v < w := hvw
    rw [Prod.Lex.lt_iff] at hvw' ⊢
    exact hvw'
  refine hle.trans_lt ?_
  rw [Ordinal.type_lt_prod_lex, type_toType]
  exact (mul_lt_opow_ord hκ.aleph0_le he hq (hF i)).trans_le
    (Ordinal.le_mul_left _ hq0)

end RaylessOrdinals
