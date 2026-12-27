import RaylessOrdinals.Basic

/-!
# Sets of ordinals of small order type

Instead of order types of sets of ordinals (which live in a larger universe) we use embeddings
into ordinals: `Fits X τ` says that the order type of `X` is at most `τ`, and `TypeBelow X τ` says
that it is smaller than `τ`. The main results are bounds for unions of consecutive pieces.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals.Ascent

universe u v

/-- The set `X` of ordinals has order type at most `τ`. -/
def Fits (X : Set Ordinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMonoOn f X ∧ ∀ x ∈ X, f x < τ

/-- The set `X` of ordinals has order type smaller than `τ`. -/
def TypeBelow (X : Set Ordinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ σ < τ, Fits X σ

theorem Fits.mono {X Y : Set Ordinal.{u}} {σ τ : Ordinal.{u}} (h : Fits X σ) (hY : Y ⊆ X)
    (hτ : σ ≤ τ) : Fits Y τ := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hf.mono hY, fun x hx => (hb x (hY hx)).trans_le hτ⟩

theorem TypeBelow.mono {X Y : Set Ordinal.{u}} {σ τ : Ordinal.{u}} (h : TypeBelow X σ)
    (hY : Y ⊆ X) (hτ : σ ≤ τ) : TypeBelow Y τ := by
  obtain ⟨ρ, hρ, hf⟩ := h
  exact ⟨ρ, hρ.trans_le hτ, hf.mono hY le_rfl⟩

theorem Fits.typeBelow {X : Set Ordinal.{u}} {σ τ : Ordinal.{u}} (h : Fits X σ) (hτ : σ < τ) :
    TypeBelow X τ :=
  ⟨σ, hτ, h⟩

theorem fits_empty (τ : Ordinal.{u}) : Fits ∅ τ :=
  ⟨id, strictMonoOn_id, fun x hx => absurd hx (notMem_empty x)⟩

/-- A set of ordinals below `τ` has type at most `τ`. -/
theorem fits_of_subset {X : Set Ordinal.{u}} {τ : Ordinal.{u}} (h : ∀ x ∈ X, x < τ) :
    Fits X τ :=
  ⟨id, strictMonoOn_id, h⟩

/-- Order types are not increased by strictly monotone maps into a set. -/
theorem Fits.comap {X Y : Set Ordinal.{u}} {τ : Ordinal.{u}} (h : Fits Y τ)
    {q : Ordinal.{u} → Ordinal.{u}} (hq : StrictMonoOn q X) (hXY : ∀ x ∈ X, q x ∈ Y) :
    Fits X τ := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨fun x => f (q x), fun x hx y hy hxy => hf (hXY x hx) (hXY y hy) (hq hx hy hxy),
    fun x hx => hb _ (hXY x hx)⟩

theorem TypeBelow.comap {X Y : Set Ordinal.{u}} {τ : Ordinal.{u}} (h : TypeBelow Y τ)
    {q : Ordinal.{u} → Ordinal.{u}} (hq : StrictMonoOn q X) (hXY : ∀ x ∈ X, q x ∈ Y) :
    TypeBelow X τ := by
  obtain ⟨σ, hσ, hf⟩ := h
  exact ⟨σ, hσ, hf.comap hq hXY⟩

/-- A union of two consecutive pieces. -/
theorem Fits.append {X Y : Set Ordinal.{u}} {σ τ : Ordinal.{u}} (hX : Fits X σ) (hY : Fits Y τ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) : Fits (X ∪ Y) (σ + τ) := by
  classical
  obtain ⟨f, hf, hfb⟩ := hX
  obtain ⟨g, hg, hgb⟩ := hY
  have hdisj : ∀ y ∈ Y, y ∉ X := fun y hy hx => (hXY y hx y hy).false
  refine ⟨fun x => if x ∈ X then f x else σ + g x, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · simpa [hxX, hyX] using hf hxX hyX hxy
    · simpa [hxX, hyX] using (hfb x hxX).trans_le le_self_add
    · exact absurd (hXY y hyX x (hx.resolve_left hxX)) hxy.not_gt
    · simpa [hxX, hyX] using hg (hx.resolve_left hxX) (hy.resolve_left hyX) hxy
  · intro x hx
    by_cases hxX : x ∈ X
    · simpa [hxX] using (hfb x hxX).trans_le le_self_add
    · simpa [hxX] using hgb x (hx.resolve_left hxX)

/-- A union of two consecutive pieces of type below an additively indecomposable ordinal. -/
theorem TypeBelow.append {X Y : Set Ordinal.{u}} {τ : Ordinal.{u}}
    (hτ : IsPrincipal (· + ·) τ) (hX : TypeBelow X τ) (hY : TypeBelow Y τ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) : TypeBelow (X ∪ Y) τ := by
  obtain ⟨σ, hσ, hf⟩ := hX
  obtain ⟨ρ, hρ, hg⟩ := hY
  exact ⟨σ + ρ, hτ hσ hρ, hf.append hg hXY⟩

/-- The sum of the ordinals `t μ`, `μ < ν`: the place where the piece number `ν` begins. -/
noncomputable def offset (t : Ordinal.{u} → Ordinal.{u}) (ν : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ μ : Iio ν, offset t μ.1 + t μ.1
termination_by ν
decreasing_by exact μ.2

theorem offset_add_le (t : Ordinal.{u} → Ordinal.{u}) {μ ν : Ordinal.{u}} (h : μ < ν) :
    offset t μ + t μ ≤ offset t ν := by
  rw [offset.eq_def t ν]
  exact Ordinal.le_iSup (fun μ : Iio ν => offset t μ.1 + t μ.1) ⟨μ, h⟩

/-- Short sums of small ordinals are small. -/
theorem offset_lt {κ : Cardinal.{u}} {σ : Ordinal.{u}}
    (hσ : IsPrincipal (· + ·) σ) (hcof : κ ≤ σ.cof) {t : Ordinal.{u} → Ordinal.{u}}
    (ν : Ordinal.{u}) (hν : ν < κ.ord) (ht : ∀ μ < ν, t μ < σ) : offset t ν < σ := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    rw [offset.eq_def]
    apply lift_iSup_lt_of_lt_cof
    · rw [← lift_cof, Ordinal.cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_lt]
      exact (lt_ord.1 hν).trans_le hcof
    · intro μ
      exact hσ (ih μ.1 μ.2 (lt_trans μ.2 hν) fun ρ hρ => ht ρ (hρ.trans μ.2)) (ht μ.1 μ.2)

/-- The common form of the two bounds for unions of consecutive pieces. -/
theorem fits_offset {X : Set Ordinal.{u}} {p t : Ordinal.{u} → Ordinal.{u}}
    (hp : MonotoneOn p X) {f : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hf : ∀ ν, StrictMonoOn (f ν) {x | x ∈ X ∧ p x = ν})
    (hb : ∀ ν, ∀ x ∈ X, p x = ν → f ν x < t ν) :
    StrictMonoOn (fun x => offset t (p x) + f (p x) x) X := by
  intro x hx y hy hxy
  rcases (hp hx hy hxy.le).lt_or_eq with h | h
  · calc offset t (p x) + f (p x) x < offset t (p x) + t (p x) := by
          simpa using hb _ x hx rfl
      _ ≤ offset t (p y) := offset_add_le t h
      _ ≤ _ := le_self_add
  · simpa [h] using hf (p y) ⟨hx, h⟩ ⟨hy, rfl⟩ hxy

/-- A union of fewer than `κ` consecutive pieces of type less than `σ` has type less than `σ`,
if `σ` is additively indecomposable of cofinality at least `κ`. -/
theorem typeBelow_of_pieces {κ : Cardinal.{u}} {σ : Ordinal.{u}}
    (hσ : IsPrincipal (· + ·) σ) (hcof : κ ≤ σ.cof) {X : Set Ordinal.{u}}
    {p : Ordinal.{u} → Ordinal.{u}} (hp : MonotoneOn p X) {β : Ordinal.{u}} (hβ : β < κ.ord)
    (hpβ : ∀ x ∈ X, p x < β) (h : ∀ ν < β, TypeBelow {x | x ∈ X ∧ p x = ν} σ) :
    TypeBelow X σ := by
  have h' : ∀ ν, ∃ t, (ν < β → t < σ) ∧ Fits {x | x ∈ X ∧ p x = ν} t := by
    intro ν
    by_cases hν : ν < β
    · obtain ⟨t, ht, hf⟩ := h ν hν
      exact ⟨t, fun _ => ht, hf⟩
    · refine ⟨0, fun h => absurd h hν, (fits_empty 0).mono ?_ le_rfl⟩
      rintro x ⟨hx, rfl⟩
      exact hν (hpβ x hx)
  choose t ht f hf hb using h'
  refine ⟨offset t β, offset_lt hσ hcof β hβ ht, _,
    fits_offset hp hf (fun ν x hx hν => hb ν x ⟨hx, hν⟩), fun x hx => ?_⟩
  refine lt_of_lt_of_le ?_ (offset_add_le t (hpβ x hx))
  simpa using hb _ x ⟨hx, rfl⟩

/-- A union of consecutive pieces of type less than `σ`, in order type at most `κ`, has type at
most `σ`, if `σ` is additively indecomposable of cofinality at least `κ`. -/
theorem fits_of_pieces {κ : Cardinal.{u}} {σ : Ordinal.{u}}
    (hσ : IsPrincipal (· + ·) σ) (hcof : κ ≤ σ.cof) {X : Set Ordinal.{u}}
    {p : Ordinal.{u} → Ordinal.{u}} (hp : MonotoneOn p X) (hpκ : ∀ x ∈ X, p x < κ.ord)
    (h : ∀ ν < κ.ord, TypeBelow {x | x ∈ X ∧ p x = ν} σ) : Fits X σ := by
  have h' : ∀ ν, ∃ t, (ν < κ.ord → t < σ) ∧ Fits {x | x ∈ X ∧ p x = ν} t := by
    intro ν
    by_cases hν : ν < κ.ord
    · obtain ⟨t, ht, hf⟩ := h ν hν
      exact ⟨t, fun _ => ht, hf⟩
    · refine ⟨0, fun h => absurd h hν, (fits_empty 0).mono ?_ le_rfl⟩
      rintro x ⟨hx, rfl⟩
      exact hν (hpκ x hx)
  choose t ht f hf hb using h'
  refine ⟨_, fits_offset hp hf (fun ν x hx hν => hb ν x ⟨hx, hν⟩), fun x hx => ?_⟩
  have hx' := hpκ x hx
  exact hσ (offset_lt hσ hcof (p x) hx' fun μ hμ => ht μ (hμ.trans hx'))
    ((hb _ x ⟨hx, rfl⟩).trans (ht _ hx'))

/-- The diagonal bound: the pieces up to the number `i` have type less than `τ`, and all later
pieces have type less than some fixed `σ < τ`. -/
theorem typeBelow_diagonal {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {σ τ : Ordinal.{u}}
    (hστ : σ < τ) (hσ : IsPrincipal (· + ·) σ) (hσc : κ ≤ σ.cof)
    (hτ : IsPrincipal (· + ·) τ) (hτc : κ ≤ τ.cof) {X : Set Ordinal.{u}}
    {p : Ordinal.{u} → Ordinal.{u}} (hp : MonotoneOn p X) (hpκ : ∀ x ∈ X, p x < κ.ord)
    {i : Ordinal.{u}} (hi : i < κ.ord)
    (h₁ : ∀ ν ≤ i, TypeBelow {x | x ∈ X ∧ p x = ν} τ)
    (h₂ : ∀ ν < κ.ord, i < ν → TypeBelow {x | x ∈ X ∧ p x = ν} σ) : TypeBelow X τ := by
  have h0 : 0 < σ := cof_pos.1 ((aleph0_pos.trans_le hκ).trans_le hσc)
  have hX : X = {x | x ∈ X ∧ p x ≤ i} ∪ {x | x ∈ X ∧ i < p x} := by
    ext x
    by_cases h : p x ≤ i
    · simp [h, h.not_gt]
    · simp [h, not_le.1 h]
  rw [hX]
  refine TypeBelow.append hτ ?_ ?_ ?_
  · refine typeBelow_of_pieces hτ hτc (hp.mono fun x hx => hx.1)
      ((isSuccLimit_ord hκ).succ_lt hi) (fun x hx => Order.lt_succ_iff.2 hx.2) fun ν hν => ?_
    exact (h₁ ν (Order.lt_succ_iff.1 hν)).mono (fun x hx => ⟨hx.1.1, hx.2⟩) le_rfl
  · refine Fits.typeBelow ?_ hστ
    refine fits_of_pieces hσ hσc (hp.mono fun x hx => hx.1) (fun x hx => hpκ x hx.1)
      fun ν hν => ?_
    by_cases hiν : i < ν
    · exact (h₂ ν hν hiν).mono (fun x hx => ⟨hx.1.1, hx.2⟩) le_rfl
    · refine ((fits_empty 0).mono ?_ le_rfl).typeBelow h0
      rintro x ⟨⟨-, h⟩, rfl⟩
      exact hiν h
  · rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩
    by_contra! h
    exact (hyi.trans_le ((hp hy hx h).trans hxi)).false

/-- A cylinder: the coordinates below `γ` range over a set of type at most `τ`, and the
quotients are smaller than `β`. -/
theorem Fits.cylinder {X Y : Set Ordinal.{u}} {γ τ β : Ordinal.{u}} (hY : Fits Y τ)
    (hq : ∀ x ∈ X, x / γ < β) (hm : ∀ x ∈ X, x % γ ∈ Y) : Fits X (τ * β) := by
  obtain ⟨f, hf, hb⟩ := hY
  have key : ∀ x ∈ X, ∀ b, x / γ < b → τ * (x / γ) + f (x % γ) < τ * b := by
    intro x hx b hxb
    calc τ * (x / γ) + f (x % γ) < τ * (x / γ) + τ := by simpa using hb _ (hm x hx)
      _ = τ * Order.succ (x / γ) := (mul_succ _ _).symm
      _ ≤ τ * b := mul_le_mul_right (Order.succ_le_of_lt hxb) τ
  refine ⟨fun x => τ * (x / γ) + f (x % γ), fun x hx y hy hxy => ?_, fun x hx =>
    key x hx β (hq x hx)⟩
  rcases (div_le_left hxy.le γ).lt_or_eq with h | h
  · exact (key x hx _ h).trans_le le_self_add
  · have h' : x % γ < y % γ := by
      by_contra! h'
      refine hxy.not_ge ?_
      rw [← div_add_mod x γ, ← div_add_mod y γ, h]
      gcongr
    simpa [h] using hf (hm x hx) (hm y hy) h'

section powers

variable {κ : Cardinal.{u}}

theorem one_lt_ord (hκ : ℵ₀ ≤ κ) : 1 < κ.ord :=
  one_lt_omega0.trans_le (omega0_le_ord.2 hκ)

/-- Powers of an infinite initial ordinal are additively indecomposable. -/
theorem isPrincipal_ord_opow (hκ : ℵ₀ ≤ κ) (c : Ordinal.{u}) :
    IsPrincipal (· + ·) (κ.ord ^ c) :=
  isPrincipal_add_opow_of_isPrincipal_add (isPrincipal_add_ord hκ) c

theorem ord_opow_pos (hκ : ℵ₀ ≤ κ) (c : Ordinal.{u}) : 0 < κ.ord ^ c :=
  opow_pos c (zero_lt_one.trans (one_lt_ord hκ))

/-- The cofinality of a power with a successor exponent. -/
theorem le_cof_opow_succ (hκ : κ.IsRegular) (c : Ordinal.{u}) : κ ≤ (κ.ord ^ (c + 1)).cof := by
  rw [opow_add, opow_one, cof_mul (ord_opow_pos hκ.aleph0_le c).ne'
    (isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit, hκ.cof_ord]

/-- The cofinality of a power with a limit exponent. -/
theorem le_cof_opow_limit (hκ : κ.IsRegular) {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    (hc : κ ≤ δ.cof) : κ ≤ (κ.ord ^ δ).cof := by
  have := cof_map_of_isNormal (isNormal_opow (one_lt_ord hκ.aleph0_le)) hδ
  rwa [this]

/-- A power of `κ` is divided into at most `κ` consecutive pieces of the types of smaller powers.
Here `p x` is the number of the piece of `x`, and `q x` is the place of `x` in it. -/
theorem exists_pieces (hκ : ℵ₀ ≤ κ) {a : Ordinal.{u}} (h0 : 0 < a) (ha : a.card ≤ κ) :
    ∃ s p q : Ordinal.{u} → Ordinal.{u}, (∀ ν, s ν < a) ∧
      (∀ x < κ.ord ^ a, p x < κ.ord ∧ q x < κ.ord ^ s (p x)) ∧
      MonotoneOn p (Iio (κ.ord ^ a)) ∧
      ∀ ν, StrictMonoOn q {x | x < κ.ord ^ a ∧ p x = ν} := by
  have hκ0 : 0 < κ.ord := zero_lt_one.trans (one_lt_ord hκ)
  rcases zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hl
  · exact absurd h0 (lt_irrefl 0)
  · rw [Order.succ_eq_add_one]
    have hb : κ.ord ^ b ≠ 0 := (opow_pos b hκ0).ne'
    refine ⟨fun _ => b, fun x => x / κ.ord ^ b, fun x => x % κ.ord ^ b,
      fun _ => lt_add_one b, fun x hx => ⟨?_, mod_lt x hb⟩, ?_, ?_⟩
    · rwa [← lt_mul_iff_div_lt hb, ← opow_add_one]
    · exact fun x _ y _ hxy => div_le_left hxy _
    · rintro ν x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
      by_contra! h
      refine hxy.not_ge ?_
      dsimp only at hx hy h
      rw [← div_add_mod x (κ.ord ^ b), ← div_add_mod y (κ.ord ^ b), hx, hy]
      gcongr
  · have hne : Nonempty (Iio a) := ⟨⟨0, h0⟩⟩
    obtain ⟨g, hg⟩ : ∃ g : Iio κ.ord → Iio a, Function.Surjective g := by
      have : #(Iio a) ≤ #(Iio κ.ord) := by
        rwa [Ordinal.cardinalMk_Iio, Ordinal.cardinalMk_Iio, Cardinal.lift_le, card_ord]
      exact Function.exists_surjective_iff.2 ⟨inferInstance, this⟩
    classical
    let s : Ordinal.{u} → Ordinal.{u} := fun ν => if h : ν < κ.ord then g ⟨ν, h⟩ else 0
    have hs : ∀ ν, s ν < a := by
      intro ν
      by_cases h : ν < κ.ord
      · simpa only [s, h, dite_true] using mem_Iio.1 (g ⟨ν, h⟩).2
      · simpa [s, h] using h0
    have hex : ∀ x < κ.ord ^ a, ∃ ν < κ.ord, x < κ.ord ^ s ν := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := (lt_opow_of_isSuccLimit hκ0.ne' hl).1 hx
      obtain ⟨⟨ν, hν⟩, h⟩ := hg ⟨c, hc⟩
      exact ⟨ν, hν, by simpa [s, show ν < κ.ord from hν, h] using hxc⟩
    let p : Ordinal.{u} → Ordinal.{u} := fun x => sInf {ν | x < κ.ord ^ s ν}
    have hp : ∀ x < κ.ord ^ a, x < κ.ord ^ s (p x) := by
      intro x hx
      obtain ⟨ν, -, h⟩ := hex x hx
      exact csInf_mem (s := {ν | x < κ.ord ^ s ν}) ⟨ν, h⟩
    have hple : ∀ x ν, x < κ.ord ^ s ν → p x ≤ ν := fun x ν h => csInf_le' h
    refine ⟨s, p, id, hs, fun x hx => ⟨?_, hp x hx⟩, ?_, fun _ => strictMonoOn_id⟩
    · obtain ⟨ν, hν, h⟩ := hex x hx
      exact (hple x ν h).trans_lt hν
    · exact fun x _ y hy hxy => hple x _ (hxy.trans_lt (hp y hy))

end powers

/-- Passage to the order types used in the definition of a finite set mapping. -/
theorem setMapping_of_typeBelow {κ : Cardinal.{u}} {β : Ordinal.{u}}
    (F : Ordinal.{u} → Finset (Ix κ)) (h : ∀ i, TypeBelow {x | x < β ∧ i ∉ F x} β) :
    SetMapping κ β := by
  refine ⟨fun x => F x.toOrd.1, fun i => ?_⟩
  obtain ⟨σ, hσ, f, hf, hb⟩ := h i
  refine lt_of_le_of_lt ?_ hσ
  rw [← type_toType σ, type_le_iff']
  have hmem : ∀ x : {x : β.ToType | i ∉ F x.toOrd.1},
      x.1.toOrd.1 ∈ {x | x < β ∧ i ∉ F x} := fun x => ⟨x.1.toOrd.2, x.2⟩
  refine ⟨RelEmbedding.ofMonotone (fun x => ToType.mk ⟨f x.1.toOrd.1, hb _ (hmem x)⟩) ?_⟩
  intro x y hxy
  rw [OrderIso.lt_iff_lt]
  exact hf (hmem x) (hmem y) (ToType.mk.symm.lt_iff_lt.2 hxy)

end RaylessOrdinals.Ascent
