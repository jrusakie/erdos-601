import Interna.Sentencias

/-!
# Reading the formulas of `Interna/Sentencias.lean` in `ZFSet`

In the structure `(ZFSet, ∈)` the formulas `equinumerous`, `finite`, `limitOrdinal`, `isomorphism`, `path`, `independent` say what
they should say, in terms of genuine functions between the types of members. Used in `Interna/Fidelidad.lean`.
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage OAI.PartitionConsistency.Formula ZFUniverse Cardinal
open Erdos1176.Sent Interna.Sentencias

namespace Interna.Fidelidad

universe u w

noncomputable section

/-! ## The set `ω`, ordinals and set functions

The declarations of this section, from `om` to `exists_fun`, are copied from `Erdos1176/Proof/Reading.lean` of the project on
Problem 1176 (same author). -/

/-- `ω` as a set. -/
def om : ZFSet.{u} := Ordinal.omega0.toZFSet

theorem om_inductive : ∅ ∈ om.{u} ∧ ∀ y ∈ om.{u}, insert y y ∈ om.{u} := by
  refine ⟨Ordinal.mem_toZFSet_iff.mpr ⟨0, Ordinal.omega0_pos, Ordinal.toZFSet_zero⟩, fun y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  rw [← Ordinal.toZFSet_add_one]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.isSuccLimit_omega0.succ_lt ha)

theorem om_subset {z : ZFSet.{u}} (h0 : ∅ ∈ z) (hs : ∀ y ∈ z, insert y y ∈ z) : om ⊆ z := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
  clear ha hy
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]
    exact hs _ ih

section
variable {n : ℕ} (v : Fin n → ZFSet.{u})

theorem realize_inductive' (z : Fin n) :
    Realize E.{u} v (inductive' z) ↔ ∅ ∈ v z ∧ ∀ y ∈ v z, insert y y ∈ v z := by
  simp [inductive', Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_isOmega (w : Fin n) : Realize E.{u} v (isOmega w) ↔ v w = om := by
  have : Realize E.{u} v (isOmega w) ↔ (∅ ∈ v w ∧ ∀ y ∈ v w, insert y y ∈ v w) ∧
      ∀ z : ZFSet.{u}, (∅ ∈ z ∧ ∀ y ∈ z, insert y y ∈ z) → v w ⊆ z := by
    simp [isOmega, realize_inductive', Realize, Fin.snoc, Fin.castLT]
  rw [this]
  constructor
  · rintro ⟨h, hmin⟩
    exact ZFSet.ext fun x => ⟨fun hx => hmin om om_inductive hx, fun hx => om_subset h.1 h.2 hx⟩
  · intro h
    rw [h]
    exact ⟨om_inductive, fun z hz => om_subset hz.1 hz.2⟩

theorem realize_ordinal (a : Fin n) : Realize E.{u} v (SetLanguage.ordinal a) ↔ (v a).IsOrdinal := by
  have h1 : Realize E.{u} v (SetLanguage.ordinal a) ↔ (∀ x y : ZFSet.{u}, x ∈ v a → y ∈ x → y ∈ v a) ∧
      ((∀ x ∈ v a, x ∉ x) ∧ (∀ x y z : ZFSet.{u}, x ∈ v a → y ∈ v a → z ∈ v a → x ∈ y → y ∈ z → x ∈ z) ∧
        ∀ x y : ZFSet.{u}, x ∈ v a → y ∈ v a → x = y ∨ x ∈ y ∨ y ∈ x) ∧
      ∀ x ⊆ v a, ∀ x₁ ∈ x, ∃ y ∈ x, ∀ z ∈ x, z ∉ y := by
    simp [SetLanguage.ordinal, SetLanguage.transitiveSet, SetLanguage.membershipLinear, SetLanguage.membershipWellFounded,
      Realize, Fin.snoc, Fin.castPred, Fin.castLT, E]
  rw [h1]
  constructor
  · rintro ⟨ht, ⟨-, h2, -⟩, -⟩
    refine ⟨fun x hx y hy => ht x y hx hy, fun {y z w} hyz hzw hw => ?_⟩
    have hz := ht w z hw hzw
    exact h2 y z w (ht z y hz hyz) hz hw hyz hzw
  · intro h
    refine ⟨fun x y hx hy => h.mem_trans hy hx, ⟨fun x _ => ZFSet.mem_irrefl x, fun x y z _ _ hz hxy hyz => (h.mem hz).mem_trans hxy hyz,
      fun x y hx hy => ?_⟩, fun x _ x₁ hx₁ => ?_⟩
    · rcases (h.mem hx).mem_trichotomous (h.mem hy) with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
    · obtain ⟨y, hy, he⟩ := ZFSet.regularity x (fun h0 => ZFSet.notMem_empty x₁ (h0 ▸ hx₁))
      exact ⟨y, hy, fun z hz hzy => ZFSet.notMem_empty z (he ▸ ZFSet.mem_inter.mpr ⟨hz, hzy⟩)⟩

end

/-- The graph of a function between the types of members. -/
def gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.{u} := ZFSet.range (fun x : X => ZFSet.pair x.1 (g x).1)

theorem pair_mem_gr {X Y : ZFSet.{u}} (g : X → Y) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ gr g ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  rw [gr, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x', hx'⟩, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem isFunc_gr {X Y : ZFSet.{u}} (g : X → Y) : ZFSet.IsFunc X Y (gr g) := by
  constructor
  · intro p hp
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, (pair_mem_gr g _ _).mpr ⟨hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, rfl⟩ := (pair_mem_gr g _ _).mp hy
    rfl

theorem exists_fun {X Y f : ZFSet.{u}} (h : ZFSet.IsFunc X Y f) :
    ∃ g : X → Y, ∀ x y, ZFSet.pair x y ∈ f ↔ ∃ hx : x ∈ X, (g ⟨x, hx⟩).1 = y := by
  choose g hg using fun x : X => (h.2 x.1 x.2).exists
  refine ⟨fun x => ⟨g x, (ZFSet.pair_mem_prod.mp (h.1 (hg x))).2⟩, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · have hx := (ZFSet.pair_mem_prod.mp (h.1 hp)).1
    exact ⟨hx, (h.2 x hx).unique (hg ⟨x, hx⟩) hp⟩
  · rintro ⟨hx, rfl⟩
    exact hg ⟨x, hx⟩

/-! ## Reading the formulas -/

/-- `f` is a set of pairs that is an injective map from `a` to `b`. -/
def InjZ (f a b : ZFSet.{u}) : Prop := ZFSet.IsFunc a b f ∧
  ∀ x y z, x ∈ a → y ∈ a → ZFSet.pair x z ∈ f → ZFSet.pair y z ∈ f → x = y

/-- `f` is a set of pairs that is a bijection from `a` onto `b`. -/
def BijZ (f a b : ZFSet.{u}) : Prop := InjZ f a b ∧ ∀ y ∈ b, ∃ x ∈ a, ZFSet.pair x y ∈ f

theorem injZ_iff {f a b : ZFSet.{u}} {g : a → b} (hf : ZFSet.IsFunc a b f)
    (hg : ∀ x y, ZFSet.pair x y ∈ f ↔ ∃ hx : x ∈ a, (g ⟨x, hx⟩).1 = y) : InjZ f a b ↔ Function.Injective g := by
  constructor
  · intro h x y e
    exact Subtype.ext (h.2 x.1 y.1 (g x).1 x.2 y.2 ((hg _ _).2 ⟨x.2, rfl⟩) ((hg _ _).2 ⟨y.2, by rw [e]⟩))
  · refine fun h => ⟨hf, fun x y z hx hy h1 h2 => ?_⟩
    obtain ⟨_, h1⟩ := (hg _ _).1 h1
    obtain ⟨_, h2⟩ := (hg _ _).1 h2
    exact congrArg Subtype.val (h (Subtype.ext (h1.trans h2.symm)))

theorem bijZ_iff {f a b : ZFSet.{u}} {g : a → b} (hf : ZFSet.IsFunc a b f)
    (hg : ∀ x y, ZFSet.pair x y ∈ f ↔ ∃ hx : x ∈ a, (g ⟨x, hx⟩).1 = y) : BijZ f a b ↔ Function.Bijective g := by
  refine and_congr (injZ_iff hf hg) ⟨fun h y => ?_, fun h y hy => ?_⟩
  · obtain ⟨x, hx, h1⟩ := h y.1 y.2
    obtain ⟨_, h1⟩ := (hg _ _).1 h1
    exact ⟨⟨x, hx⟩, Subtype.ext h1⟩
  · obtain ⟨x, hx⟩ := h ⟨y, hy⟩
    exact ⟨x.1, x.2, (hg _ _).2 ⟨x.2, by rw [hx]⟩⟩

theorem exists_bijZ {a b : ZFSet.{u}} : (∃ f, BijZ f a b) ↔ Nonempty (a ≃ b) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_fun hf.1.1
    exact ⟨Equiv.ofBijective g ((bijZ_iff hf.1.1 hg).1 hf)⟩
  · rintro ⟨g⟩
    exact ⟨gr g, (bijZ_iff (isFunc_gr g) (pair_mem_gr g)).2 g.bijective⟩

section
variable {n : ℕ} (v : Fin n → ZFSet.{u})

theorem realize_injection (f d r : Fin n) : Realize E.{u} v (injection f d r) ↔ InjZ (v f) (v d) (v r) := by
  simp only [injection, realize_rename, Realize, realize_mapsTo, realize_edge, InjZ]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]

theorem realize_surjection (f d r : Fin n) : Realize E.{u} v (surjection f d r) ↔ ZFSet.IsFunc (v d) (v r) (v f) ∧
    ∀ y ∈ v r, ∃ x ∈ v d, ZFSet.pair x y ∈ v f := by
  simp only [surjection, realize_rename, Realize, realize_mapsTo, realize_edge]
  simp [Fin.snoc, Fin.castPred, Fin.castLT, E]

theorem realize_bijection (f a b : Fin n) : Realize E.{u} v (bijection f a b) ↔ BijZ (v f) (v a) (v b) := by
  simp only [bijection, Realize, realize_injection, realize_surjection]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩

theorem realize_equinumerous (a b : Fin n) : Realize E.{u} v (equinumerous a b) ↔ Nonempty (v a ≃ v b) := by
  rw [← exists_bijZ]
  simp only [equinumerous, realize_rename, Realize, realize_bijection]
  rfl

theorem mk_toZFSet (o : Ordinal.{u}) : #o.toZFSet = lift.{u + 1} o.card := by
  rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet]

theorem finite_iff (s : ZFSet.{u}) : (∃ m ∈ om.{u}, Nonempty (s ≃ m)) ↔ Finite s := by
  constructor
  · rintro ⟨m, hm, ⟨g⟩⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
    rw [← Cardinal.lt_aleph0_iff_finite, Cardinal.mk_congr g, mk_toZFSet, Ordinal.card_nat, lift_natCast]
    exact natCast_lt_aleph0
  · intro h
    refine ⟨(Nat.card s : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _), ?_⟩
    rw [← Cardinal.eq, mk_toZFSet, Ordinal.card_nat, lift_natCast, Nat.cast_card]

theorem realize_finite (s w : Fin n) (hw : v w = om) : Realize E.{u} v (finite s w) ↔ Finite (v s) := by
  rw [← finite_iff, ← hw]
  simp only [finite, realize_rename, realize_bEx, realize_equinumerous]
  rfl

theorem realize_limitOrdinal (a : Fin n) : Realize E.{u} v (limitOrdinal a) ↔
    ∃ α : Ordinal.{u}, Order.IsSuccLimit α ∧ v a = α.toZFSet := by
  have h1 : Realize E.{u} v (limitOrdinal a) ↔ (v a).IsOrdinal ∧ (∃ x, x ∈ v a) ∧ ∀ x ∈ v a, ∃ y ∈ v a, x ∈ y := by
    simp only [limitOrdinal, realize_rename, Realize, realize_ordinal, realize_bAll, realize_bEx]
    simp only [realize_nonempty]
    rfl
  rw [h1]
  constructor
  · rintro ⟨ho, ⟨x₀, hx₀⟩, hl⟩
    obtain ⟨α, hα⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp ho
    rw [← hα] at hx₀ hl
    refine ⟨α, Ordinal.isSuccLimit_iff.2 ⟨?_, ?_⟩, hα.symm⟩
    · rintro rfl
      simp at hx₀
    · refine Order.isSuccPrelimit_of_succ_lt fun b hb => ?_
      obtain ⟨y, hy, hby⟩ := hl b.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.2 hb)
      obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      exact (Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.1 hby)).trans_lt hc
  · rintro ⟨α, hα, h⟩
    rw [h]
    refine ⟨ZFSet.isOrdinal_toZFSet _, ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 hα.bot_lt⟩, fun x hx => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 (hα.succ_lt hb), Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ b)⟩

theorem realize_isomorphism (f a b : Fin n) : Realize E.{u} v (isomorphism f a b) ↔ BijZ (v f) (v a) (v b) ∧
    ∀ x ∈ v a, ∀ y ∈ v a, ∀ z w, ZFSet.pair x z ∈ v f → ZFSet.pair y w ∈ v f → (x ∈ y ↔ z ∈ w) := by
  simp only [isomorphism, realize_rename, Realize, realize_bijection, realize_bAll, realize_edge, ← iff_def]
  rfl

theorem realize_path (f w a e : Fin n) : Realize E.{u} v (path f w a e) ↔ InjZ (v f) (v w) (v a) ∧
    ∀ m ∈ v w, ∀ m' x y, m' = insert m m → ZFSet.pair m x ∈ v f → ZFSet.pair m' y ∈ v f → ({x, y} : ZFSet) ∈ v e := by
  simp only [path, realize_rename, Realize, realize_injection, realize_bAll, realize_edge, realize_successor, realize_adj]
  rfl

theorem realize_independent (Y e : Fin n) : Realize E.{u} v (independent Y e) ↔
    ∀ x ∈ v Y, ∀ y ∈ v Y, x ≠ y → ({x, y} : ZFSet) ∉ v e := by
  simp only [independent, realize_rename, Realize, realize_bAll, realize_adj]
  rfl

end
end

end Interna.Fidelidad
