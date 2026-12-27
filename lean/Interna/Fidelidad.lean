import Interna.FidelidadAux
import RaylessOrdinals.Basic

/-!
# The sentences `UNI` and `ERD` say what they should

The sentences of `Interna/Sentencias.lean` are read in Mathlib's universe of sets `(ZFSet, ∈)`. There `UNI` is the statement
`∀ α, Order.IsSuccLimit α → HasPathOrIndepSetOfType α` about graphs on ordinals (`erdos_601.variants.universal` of Formal
Conjectures), and `ERD` is the existence of a cardinal `θ` with `θ → (ω)^{<ω}₂`.

The lemmas `zpair_cases` and `zpair_comm` are taken from the formalization for Problem 1176 (`Proof/Bridge.lean`).
-/

open OAI.PartitionConsistency OAI.PartitionConsistency.SetLanguage OAI.PartitionConsistency.Formula ZFUniverse Cardinal
open Erdos1176.Sent Interna.Sentencias RaylessOrdinals
open scoped Ordinal

namespace Interna.Fidelidad

universe u w

noncomputable section

/-! ## Members of `ω` and of an ordinal -/

/-- The members of the set `α` are the points of the type `α.ToType`. -/
def ix (α : Ordinal.{u}) : α.ToType ≃ α.toZFSet :=
  Equiv.ofBijective
    (fun t => ⟨(Ordinal.ToType.mk.symm t).1.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.ToType.mk.symm t).2⟩)
    ⟨fun s t h => Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective (congrArg Subtype.val h))),
      fun ⟨x, hx⟩ => by
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact ⟨Ordinal.ToType.mk ⟨b, hb⟩, by simp⟩⟩

theorem ix_mem {α : Ordinal.{u}} (s t : α.ToType) : (ix α s).1 ∈ (ix α t).1 ↔ s < t := by
  change (Ordinal.ToType.mk.symm s).1.toZFSet ∈ (Ordinal.ToType.mk.symm t).1.toZFSet ↔ _
  rw [Ordinal.toZFSet_mem_toZFSet_iff, Subtype.coe_lt_coe, OrderIso.lt_iff_lt]

/-- The members of the set `ω` are the natural numbers. -/
def nu : ℕ ≃ om.{u} :=
  Equiv.ofBijective (fun k => ⟨(k : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 k)⟩)
    ⟨fun s t h => Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb
      exact ⟨k, rfl⟩⟩

theorem nu_succ (k : ℕ) : (nu.{u} (k + 1)).1 = insert (nu k).1 (nu k).1 := by
  change ((k + 1 : ℕ) : Ordinal.{u}).toZFSet = insert (k : Ordinal.{u}).toZFSet (k : Ordinal.{u}).toZFSet
  rw [Nat.cast_add_one, Ordinal.toZFSet_add_one]

/-! ## The universal statement -/

/-- The paths of the formula `path` are the injective sequences in which consecutive terms form a pair in `e`. -/
theorem exists_path {a e : ZFSet.{u}} : (∃ f, InjZ f om a ∧ ∀ m ∈ om.{u}, ∀ m' x y, m' = insert m m →
      ZFSet.pair m x ∈ f → ZFSet.pair m' y ∈ f → ({x, y} : ZFSet) ∈ e) ↔
    ∃ g : ℕ → a, Function.Injective g ∧ ∀ k, ({(g k).1, (g (k + 1)).1} : ZFSet) ∈ e := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg⟩ := exists_fun hf.1
    exact ⟨fun k => g (nu k), ((injZ_iff hf.1 hg).1 hf).comp nu.injective, fun k => h _ (nu k).2 _ _ _ (nu_succ k)
      ((hg _ _).2 ⟨(nu k).2, rfl⟩) ((hg _ _).2 ⟨(nu (k + 1)).2, rfl⟩)⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨gr fun m => g (nu.symm m), (injZ_iff (isFunc_gr _) (pair_mem_gr _)).2 (hg.comp nu.symm.injective),
      fun m hm m' x y hm' h1 h2 => ?_⟩
    obtain ⟨_, rfl⟩ := (pair_mem_gr _ _ _).1 h1
    obtain ⟨h3, rfl⟩ := (pair_mem_gr _ _ _).1 h2
    obtain ⟨k, hk⟩ := nu.surjective ⟨m, hm⟩
    have e2 : (⟨m', h3⟩ : om) = nu (k + 1) := Subtype.ext (by rw [nu_succ, hk]; exact hm')
    rw [e2, ← hk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h k

theorem exists_isomorphism {a b : ZFSet.{u}} : (∃ f, BijZ f a b ∧
      ∀ x ∈ a, ∀ y ∈ a, ∀ z w, ZFSet.pair x z ∈ f → ZFSet.pair y w ∈ f → (x ∈ y ↔ z ∈ w)) ↔
    ∃ g : a ≃ b, ∀ x y : a, x.1 ∈ y.1 ↔ (g x).1 ∈ (g y).1 := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg⟩ := exists_fun hf.1.1
    exact ⟨Equiv.ofBijective g ((bijZ_iff hf.1.1 hg).1 hf),
      fun x y => h _ x.2 _ y.2 _ _ ((hg _ _).2 ⟨x.2, rfl⟩) ((hg _ _).2 ⟨y.2, rfl⟩)⟩
  · rintro ⟨g, h⟩
    refine ⟨gr g, (bijZ_iff (isFunc_gr g) (pair_mem_gr g)).2 g.bijective, fun x hx y hy z w h1 h2 => ?_⟩
    obtain ⟨_, rfl⟩ := (pair_mem_gr _ _ _).1 h1
    obtain ⟨_, rfl⟩ := (pair_mem_gr _ _ _).1 h2
    exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- The reading of `UNI`. -/
theorem read_UNI : Realize E.{u} Fin.elim0 UNI ↔ ∀ α : Ordinal.{u}, Order.IsSuccLimit α → ∀ e : ZFSet.{u},
    (∃ g : ℕ → α.toZFSet, Function.Injective g ∧ ∀ k, ({(g k).1, (g (k + 1)).1} : ZFSet) ∈ e) ∨
    ∃ Y, Y ⊆ α.toZFSet ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ({x, y} : ZFSet) ∉ e) ∧
      ∃ g : α.toZFSet ≃ Y, ∀ x y : α.toZFSet, x.1 ∈ y.1 ↔ (g x).1 ∈ (g y).1 := by
  have h : Realize E.{u} Fin.elim0 UNI ↔ ∀ o : ZFSet.{u}, o = om → ∀ a : ZFSet.{u},
      (∃ α : Ordinal.{u}, Order.IsSuccLimit α ∧ a = α.toZFSet) → ∀ e : ZFSet.{u},
      (∃ f, InjZ f o a ∧ ∀ m ∈ o, ∀ m' x y, m' = insert m m →
        ZFSet.pair m x ∈ f → ZFSet.pair m' y ∈ f → ({x, y} : ZFSet) ∈ e) ∨
      ∃ Y, Y ⊆ a ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ({x, y} : ZFSet) ∉ e) ∧ ∃ f, BijZ f a Y ∧
        ∀ x ∈ a, ∀ y ∈ a, ∀ z w, ZFSet.pair x z ∈ f → ZFSet.pair y w ∈ f → (x ∈ y ↔ z ∈ w) := by
    simp only [UNI, Realize, realize_isOmega, realize_limitOrdinal, realize_subset, realize_path, realize_independent,
      realize_isomorphism]
    rfl
  rw [h]
  constructor
  · intro h α hα e
    have := h om rfl _ ⟨α, hα, rfl⟩ e
    rwa [exists_path, exists_congr fun Y => and_congr_right fun _ => and_congr_right fun _ => exists_isomorphism] at this
  · rintro h o rfl a ⟨α, hα, rfl⟩ e
    rw [exists_path, exists_congr fun Y => and_congr_right fun _ => and_congr_right fun _ => exists_isomorphism]
    exact h α hα e

/-- Two unordered pairs are equal only if they have the same members. -/
theorem zpair_cases {a b c d : ZFSet.{u}} (h : ({a, b} : ZFSet) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : a = c ∨ a = d := by rw [← ZFSet.mem_pair, ← h]; simp
  have h2 : b = c ∨ b = d := by rw [← ZFSet.mem_pair, ← h]; simp
  have h3 : c = a ∨ c = b := by rw [← ZFSet.mem_pair, h]; simp
  have h4 : d = a ∨ d = b := by rw [← ZFSet.mem_pair, h]; simp
  grind

theorem zpair_comm (a b : ZFSet.{u}) : ({a, b} : ZFSet) = {b, a} := by
  ext x; simp [or_comm]

section
variable {α : Ordinal.{u}}

/-- A subset of the set `α` is order isomorphic to `α` if and only if the corresponding set of points has order type `α`. -/
theorem type_iff {Y : ZFSet.{u}} {s : Set α.ToType} (hY : Y ⊆ α.toZFSet) (hs : ∀ t, t ∈ s ↔ (ix α t).1 ∈ Y) :
    (∃ g : α.toZFSet ≃ Y, ∀ x y : α.toZFSet, x.1 ∈ y.1 ↔ (g x).1 ∈ (g y).1) ↔ typeLT s = α := by
  -- the points of `s` are the members of `Y`
  let k : s ≃ Y := Equiv.ofBijective (fun t => ⟨(ix α t.1).1, (hs _).1 t.2⟩)
    ⟨fun a b h => Subtype.ext ((ix α).injective (Subtype.ext (congrArg (fun z : Y => z.1) h))), fun ⟨y, hy⟩ => by
      obtain ⟨t, ht⟩ := (ix α).surjective ⟨y, hY hy⟩
      have e : (ix α t).1 = y := congrArg Subtype.val ht
      exact ⟨⟨t, (hs t).2 (e ▸ hy)⟩, Subtype.ext e⟩⟩
  have hk : ∀ a b : s, (k a).1 ∈ (k b).1 ↔ a < b := fun a b => ix_mem a.1 b.1
  conv_rhs => rw [eq_comm]
  conv_rhs => lhs; rw [← Ordinal.type_toType α]
  rw [Ordinal.type_eq]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨⟨(ix α).trans (g.trans k.symm), fun {a b} => ?_⟩⟩
    rw [← ix_mem a b, h, ← hk]
    simp
  · rintro ⟨φ⟩
    refine ⟨(ix α).symm.trans (φ.toEquiv.trans k), fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := (ix α).surjective x
    obtain ⟨b, rfl⟩ := (ix α).surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hk, ix_mem]
    exact φ.map_rel_iff.symm

/-- The set `e` of unordered pairs and the graph `G` on `α` have the same edges. -/
def Same (G : SimpleGraph α.ToType) (e : ZFSet.{u}) : Prop :=
  ∀ s t, G.Adj s t ↔ s ≠ t ∧ ({(ix α s).1, (ix α t).1} : ZFSet) ∈ e

theorem same_iff {G : SimpleGraph α.ToType} {e : ZFSet.{u}} (hG : Same G e) :
    ((∃ g : ℕ → α.toZFSet, Function.Injective g ∧ ∀ k, ({(g k).1, (g (k + 1)).1} : ZFSet) ∈ e) ∨
      ∃ Y, Y ⊆ α.toZFSet ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ({x, y} : ZFSet) ∉ e) ∧
        ∃ g : α.toZFSet ≃ Y, ∀ x y : α.toZFSet, x.1 ∈ y.1 ↔ (g x).1 ∈ (g y).1) ↔
    ((∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
      ∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α) := by
  have ind : ∀ {Y : ZFSet.{u}} {s : Set α.ToType}, Y ⊆ α.toZFSet → (∀ t, t ∈ s ↔ (ix α t).1 ∈ Y) →
      ((∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ({x, y} : ZFSet) ∉ e) ↔ G.IsIndepSet s) := by
    intro Y s hY hs
    constructor
    · intro h a ha b hb hab hadj
      exact h _ ((hs a).1 ha) _ ((hs b).1 hb) (fun he => hab ((ix α).injective (Subtype.ext he))) ((hG a b).1 hadj).2
    · intro h x hx y hy hxy he
      obtain ⟨a, ha⟩ := (ix α).surjective ⟨x, hY hx⟩
      obtain ⟨b, hb⟩ := (ix α).surjective ⟨y, hY hy⟩
      obtain rfl : (ix α a).1 = x := congrArg Subtype.val ha
      obtain rfl : (ix α b).1 = y := congrArg Subtype.val hb
      have hab : a ≠ b := fun h => hxy (by rw [h])
      exact h ((hs a).2 hx) ((hs b).2 hy) hab ((hG a b).2 ⟨hab, he⟩)
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨fun k => (ix α).symm (g k), (ix α).symm.injective.comp hg, fun k => (hG _ _).2 ⟨fun he => ?_, ?_⟩⟩
    · exact absurd (hg ((ix α).symm.injective he)) (by simp)
    · simpa using h k
  · rintro ⟨f, hf, h⟩
    exact ⟨fun k => ix α (f k), (ix α).injective.comp hf, fun k => ((hG _ _).1 (h k)).2⟩
  · rintro ⟨Y, hY, h1, h2⟩
    exact ⟨{t | (ix α t).1 ∈ Y}, (ind hY fun _ => Iff.rfl).1 h1, (type_iff hY fun _ => Iff.rfl).1 h2⟩
  · rintro ⟨s, h1, h2⟩
    have hY : ZFSet.range (fun t : s => (ix α t.1).1) ⊆ α.toZFSet := fun x hx => by
      obtain ⟨t, rfl⟩ := ZFSet.mem_range.1 hx
      exact (ix α t.1).2
    have hs : ∀ t, t ∈ s ↔ (ix α t).1 ∈ ZFSet.range (fun t : s => (ix α t.1).1) := fun t => by
      rw [ZFSet.mem_range]
      constructor
      · exact fun h => ⟨⟨t, h⟩, rfl⟩
      · rintro ⟨t', h⟩
        obtain rfl := (ix α).injective (Subtype.ext h)
        exact t'.2
    exact ⟨_, hY, (ind hY hs).2 h1, (type_iff hY hs).2 h2⟩

theorem exists_same_set (G : SimpleGraph α.ToType) : ∃ e, Same G e := by
  refine ⟨ZFSet.range fun q : {q : α.ToType × α.ToType // G.Adj q.1 q.2} => ({(ix α q.1.1).1, (ix α q.1.2).1} : ZFSet),
    fun s t => ⟨fun h => ⟨h.ne, ZFSet.mem_range.2 ⟨⟨(s, t), h⟩, rfl⟩⟩, ?_⟩⟩
  rintro ⟨-, h⟩
  obtain ⟨⟨⟨a, b⟩, hab⟩, he⟩ := ZFSet.mem_range.1 h
  have hi : ∀ {a b : α.ToType}, (ix α a).1 = (ix α b).1 → a = b := fun h => (ix α).injective (Subtype.ext h)
  rcases zpair_cases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl := hi h1
    obtain rfl := hi h2
    exact hab
  · obtain rfl := hi h1
    obtain rfl := hi h2
    exact hab.symm

theorem exists_same_graph (e : ZFSet.{u}) : ∃ G : SimpleGraph α.ToType, Same G e :=
  ⟨⟨fun s t => s ≠ t ∧ ({(ix α s).1, (ix α t).1} : ZFSet) ∈ e, ⟨fun s t h => ⟨h.1.symm, by rw [zpair_comm]; exact h.2⟩⟩,
    ⟨fun _ h => h.1 rfl⟩⟩, fun _ _ => Iff.rfl⟩

end

/-- **Faithfulness of `UNI`.** The sentence `UNI`, read in the universe of sets, is the statement
`∀ α, Order.IsSuccLimit α → HasPathOrIndepSetOfType α`. -/
theorem realize_UNI_iff : Realize (fun x y : ZFSet.{u} => x ∈ y) Fin.elim0 UNI ↔ RaylessOrdinals.Universal.{u} := by
  refine read_UNI.trans (forall_congr' fun α => imp_congr_right fun _ => ⟨fun h G => ?_, fun h e => ?_⟩)
  · obtain ⟨e, he⟩ := exists_same_set G
    exact (same_iff he).1 (h e)
  · obtain ⟨G, hG⟩ := exists_same_graph (α := α) e
    exact (same_iff hG).2 (h G)

/-! ## The partition relation -/

/-- The relation `V → (ω)^{<ω}₂` for a type `V`. -/
def ErdosOn (V : Type w) : Prop := ∀ c : Finset V → Bool, ∃ H : Set V, H.Infinite ∧
  ∀ s t : Finset V, (s : Set V) ⊆ H → (t : Set V) ⊆ H → s.card = t.card → c s = c t

theorem erdosOn_of_equiv {V : Type w} {W : Type u} (e : V ≃ W) (h : ErdosOn V) : ErdosOn W := by
  intro c
  obtain ⟨H, hH, h1⟩ := h fun s => c (s.map e.toEmbedding)
  refine ⟨e '' H, hH.image e.injective.injOn, fun s t hs ht hst => ?_⟩
  have sub : ∀ s : Finset W, (s : Set W) ⊆ e '' H → ((s.map e.symm.toEmbedding : Finset V) : Set V) ⊆ H := by
    intro s hs x hx
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hs hy
    simpa using hz
  have := h1 _ _ (sub s hs) (sub t ht) (by simpa using hst)
  simpa [Finset.map_map] using this

/-- The set of the members of a finite set of members of `X`. -/
def fs {X : ZFSet.{u}} (s : Finset X) : ZFSet.{u} := ZFSet.range fun x : s => x.1.1

section
variable {X : ZFSet.{u}}

theorem mem_fs {s : Finset X} {z : ZFSet.{u}} : z ∈ fs s ↔ ∃ x ∈ s, x.1 = z := by
  rw [fs, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem coe_mem_fs {s : Finset X} {x : X} : x.1 ∈ fs s ↔ x ∈ s := by
  rw [mem_fs]
  exact ⟨fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem fs_injective : Function.Injective (fs (X := X)) := fun s t h => Finset.ext fun x => by
  rw [← coe_mem_fs, h, coe_mem_fs]

theorem fs_equiv (s : Finset X) : Nonempty (s ≃ fs s) :=
  ⟨Equiv.ofBijective (fun x => ⟨x.1.1, coe_mem_fs.2 x.2⟩)
    ⟨fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : fs s => z.1) h)), fun ⟨z, hz⟩ => by
      obtain ⟨x, hx, rfl⟩ := mem_fs.1 hz
      exact ⟨⟨x, hx⟩, rfl⟩⟩⟩

theorem fs_equiv_iff (s t : Finset X) : Nonempty (fs s ≃ fs t) ↔ s.card = t.card := by
  obtain ⟨a⟩ := fs_equiv s
  obtain ⟨b⟩ := fs_equiv t
  constructor
  · rintro ⟨g⟩
    exact Finset.card_eq_of_equiv (a.trans (g.trans b.symm))
  · exact fun h => ⟨a.symm.trans ((Finset.equivOfCardEq h).trans b)⟩

theorem finite_fs (s : Finset X) : Finite (fs s) := by
  obtain ⟨a⟩ := fs_equiv s
  exact Finite.of_equiv _ a

theorem exists_fs {a : ZFSet.{u}} (ha : a ⊆ X) (hf : Finite a) : ∃ s : Finset X, fs s = a := by
  have h : {x : X | x.1 ∈ a}.Finite :=
    Set.Finite.of_injOn (f := Subtype.val) (t := (a : Set ZFSet.{u})) (fun _ h => h) Subtype.val_injective.injOn
      (Set.toFinite _)
  refine ⟨h.toFinset, ZFSet.ext fun z => mem_fs.trans ⟨?_, fun hz => ⟨⟨z, ha hz⟩, by simpa using hz, rfl⟩⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

end

/-- The reading of `ERD`. -/
theorem read_ERD : Realize E.{u} Fin.elim0 ERD ↔ ∃ X : ZFSet.{u}, ∀ C : ZFSet.{u}, ∃ H, H ⊆ X ∧ ¬ Finite H ∧
    ∀ s t : ZFSet.{u}, s ⊆ H → t ⊆ H → Finite s → Finite t → Nonempty (s ≃ t) → (s ∈ C ↔ t ∈ C) := by
  constructor
  · intro h
    simp only [ERD, Realize, realize_isOmega] at h
    obtain ⟨X, hX⟩ := h om rfl
    refine ⟨X, fun C => ?_⟩
    obtain ⟨H, h1, h2, h3⟩ := hX C
    refine ⟨H, (realize_subset _ _ _).1 h1, fun h => h2 ((realize_finite _ _ _ rfl).2 h), fun s t hs ht hfs hft hst => ?_⟩
    exact iff_def.2 (h3 s t ((realize_subset _ _ _).2 hs) ((realize_subset _ _ _).2 ht) ((realize_finite _ _ _ rfl).2 hfs)
      ((realize_finite _ _ _ rfl).2 hft) ((realize_equinumerous _ _ _).2 hst))
  · rintro ⟨X, hX⟩
    simp only [ERD, Realize, realize_isOmega]
    rintro o rfl
    refine ⟨X, fun C => ?_⟩
    obtain ⟨H, h1, h2, h3⟩ := hX C
    refine ⟨H, (realize_subset _ _ _).2 h1, fun h => h2 ((realize_finite _ _ _ rfl).1 h), fun s t hs ht hfs hft hst => ?_⟩
    exact iff_def.1 (h3 s t ((realize_subset _ _ _).1 hs) ((realize_subset _ _ _).1 ht) ((realize_finite _ _ _ rfl).1 hfs)
      ((realize_finite _ _ _ rfl).1 hft) ((realize_equinumerous _ _ _).1 hst))

theorem erdosOn_iff (X : ZFSet.{u}) : (∀ C : ZFSet.{u}, ∃ H, H ⊆ X ∧ ¬ Finite H ∧
    ∀ s t : ZFSet.{u}, s ⊆ H → t ⊆ H → Finite s → Finite t → Nonempty (s ≃ t) → (s ∈ C ↔ t ∈ C)) ↔ ErdosOn X := by
  constructor
  · intro h c
    have : Small.{u} (Finset X) := small_of_injective (β := Set X) Finset.coe_injective
    obtain ⟨H, h1, h2, h3⟩ := h (ZFSet.range fun s : {s : Finset X // c s = true} => fs s.1)
    have hC : ∀ s : Finset X, fs s ∈ ZFSet.range (fun s : {s : Finset X // c s = true} => fs s.1) ↔ c s = true := fun s => by
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨t, ht⟩ => fs_injective ht ▸ t.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩
    have sub : ∀ s : Finset X, (s : Set X) ⊆ {x : X | x.1 ∈ H} → fs s ⊆ H := fun s hs z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_fs.1 hz
      exact hs hx
    refine ⟨{x : X | x.1 ∈ H}, fun hf => h2 ?_, fun s t hs ht hst => ?_⟩
    · have := hf.to_subtype
      exact Finite.of_injective (fun x : H => (⟨⟨x.1, h1 x.2⟩, x.2⟩ : {x : X | x.1 ∈ H}))
        fun a b h => Subtype.ext (congrArg (fun z : {x : X | x.1 ∈ H} => z.1.1) h)
    · rw [Bool.eq_iff_iff, ← hC, ← hC]
      exact h3 _ _ (sub s hs) (sub t ht) (finite_fs s) (finite_fs t) ((fs_equiv_iff s t).2 hst)
  · intro h C
    classical
    obtain ⟨H, h1, h2⟩ := h fun s => decide (fs s ∈ C)
    have hH : ∀ x : X, x.1 ∈ ZFSet.range (fun x : H => x.1.1) ↔ x ∈ H := fun x => by
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨y, hy⟩ => Subtype.ext hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    have hX : ZFSet.range (fun x : H => x.1.1) ⊆ X := fun z hz => by
      obtain ⟨x, rfl⟩ := ZFSet.mem_range.1 hz
      exact x.1.2
    refine ⟨ZFSet.range (fun x : H => x.1.1), hX, fun hf => h1 ?_, fun s t hs ht hfs hft hst => ?_⟩
    · exact Set.Finite.of_injOn (f := Subtype.val) (t := (ZFSet.range (fun x : H => x.1.1) : Set ZFSet.{u}))
        (fun x hx => (hH x).2 hx) Subtype.val_injective.injOn (Set.toFinite _)
    · obtain ⟨s, rfl⟩ := exists_fs (hs.trans hX) hfs
      obtain ⟨t, rfl⟩ := exists_fs (ht.trans hX) hft
      have := h2 s t (fun x hx => (hH x).1 (hs (coe_mem_fs.2 hx))) (fun x hx => (hH x).1 (ht (coe_mem_fs.2 hx)))
        ((fs_equiv_iff s t).1 hst)
      simpa using this

/-- **Faithfulness of `ERD`.** The sentence `ERD`, read in the universe of sets, says that some cardinal `θ` satisfies
`θ → (ω)^{<ω}₂`. -/
theorem realize_ERD_iff : Realize (fun x y : ZFSet.{u} => x ∈ y) Fin.elim0 ERD ↔
    ∃ θ : Cardinal.{u}, RaylessOrdinals.ErdosRelation θ := by
  refine (read_ERD.trans (exists_congr erdosOn_iff)).trans ⟨?_, ?_⟩
  · rintro ⟨X, hX⟩
    obtain ⟨e⟩ : Nonempty (Shrink.{u} X ≃ Ix #(Shrink.{u} X)) := Cardinal.eq.1 (mk_ord_toType _).symm
    exact ⟨#(Shrink.{u} X), erdosOn_of_equiv ((equivShrink X).trans e) hX⟩
  · rintro ⟨θ, h⟩
    exact ⟨θ.ord.toZFSet, erdosOn_of_equiv (ix θ.ord) h⟩

end

end Interna.Fidelidad
