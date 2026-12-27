import RaylessOrdinals.Clocks
import RaylessOrdinals.Guessing
import RaylessOrdinals.UniversalFamily

/-!
# A universal family from one predictable ordinal

If some `ω ^ η` of size at most `ℵ₁` is predictable at `ℵ₁` and there is a dominating family of
size `ℵ₁`, then there is a universal family at `ℵ₁` (`universalFamily_of_predictable`).

A set of type `ω ^ η` is searched by a descent through a well-founded tree. A node has children
with addresses in `ω₁` and ordinal keys, and a null set is null in all children with sufficiently
large key. A label consists of a closed point `δ` of `ω₁` and a function from a dominating family.
It selects a point of `ω ^ η` for every word `s` below `δ`, and given one null set for each `s` some
label avoids all of them. The word of a finite set of labels is made of one block for each label, in
the order of the points `δ`; the block is the coded sequence at the point selected for the word
constructed so far. The search tree and the order of the blocks are ideas of Atharva.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

namespace Search

/-! ### Words made of blocks -/

section Words

variable {A : Type u}

/-- The letters of a word, each preceded by the mark `o`. -/
def marked (o : A) : List A → List A
  | [] => []
  | a :: v => o :: a :: marked o v

/-- A block: the letters of a word, each preceded by the mark `o`, and the final mark `e`. -/
def block (o e : A) (v : List A) : List A := marked o v ++ [e]

/-- No infinite sequence has all its finite initial segments among those of members of `S`. -/
def NoBranch (S : Set (List A)) : Prop :=
  ¬ ∃ f : ℕ → A, ∀ n : ℕ, ∃ v ∈ S, List.ofFn (fun i : Fin n => f i) <+: v

/-- An initial segment of `f` is an initial segment of `v` if the letters agree. -/
theorem ofFn_prefix_iff (f : ℕ → A) {n : ℕ} {v : List A} :
    List.ofFn (fun i : Fin n => f i) <+: v ↔ ∀ i < n, v[i]? = some (f i) := by
  simp [List.prefix_iff_getElem?]

/-- Marking respects concatenation. -/
theorem marked_append (o : A) (u v : List A) : marked o (u ++ v) = marked o u ++ marked o v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [marked, ih]

/-- The letters of a block. -/
theorem block_apply (o e : A) (r : List A) : ∀ (v : List A) (i : ℕ), i < v.length →
    (block o e v ++ r)[2 * i]? = some o ∧ (block o e v ++ r)[2 * i + 1]? = v[i]?
  | [], i, h => by simp at h
  | a :: v, 0, _ => by simp [block, marked]
  | a :: v, i + 1, h => by
    simpa [block, marked, Nat.mul_add] using block_apply o e r v i (by simpa using h)

/-- The end of a block and the letters after it. -/
theorem block_end (o e : A) (r : List A) (v : List A) :
    (block o e v ++ r)[2 * v.length]? = some e ∧
      ∀ i, (block o e v ++ r)[2 * v.length + 1 + i]? = r[i]? := by
  induction v with
  | nil => exact ⟨by simp [block, marked], fun i => by simp [block, marked, Nat.add_comm 1]⟩
  | cons a v ih =>
    refine ⟨by simpa [block, marked, Nat.mul_add] using ih.1, fun i => ?_⟩
    have h : 2 * (a :: v).length + 1 + i = 2 * v.length + 1 + i + 1 + 1 := by
      simp only [List.length_cons]; omega
    rw [h, ← ih.2 i]
    simp [block, marked]

/-- Blocks may be put in front of a set of words without infinite branches. -/
theorem NoBranch.block {o e : A} (hoe : o ≠ e) {S R : Set (List A)} (hS : NoBranch S)
    (hR : NoBranch R) : NoBranch {s | ∃ v ∈ S, ∃ r ∈ R, s = block o e v ++ r} := by
  classical
  rintro ⟨f, hf⟩
  simp only [ofFn_prefix_iff] at hf
  by_cases h : ∃ i, f (2 * i) ≠ o
  · have hmin := fun j => Nat.find_min h (m := j)
    have hspec := Nat.find_spec h
    set i := Nat.find h
    refine hR ⟨fun k => f (2 * i + 1 + k), fun n => ?_⟩
    obtain ⟨_, ⟨v, hv, r, hr, rfl⟩, hp⟩ := hf (2 * i + 1 + n)
    have hi : v.length = i := by
      rcases lt_trichotomy v.length i with hl | hl | hl
      · have h1 := hp (2 * v.length) (by omega)
        rw [(block_end o e r v).1, not_not.1 (hmin _ hl)] at h1
        exact absurd (Option.some.inj h1).symm hoe
      · exact hl
      · have h1 := hp (2 * i) (by omega)
        rw [(block_apply o e r v i hl).1] at h1
        exact absurd (Option.some.inj h1).symm hspec
    refine ⟨r, hr, (ofFn_prefix_iff fun k => f (2 * i + 1 + k)).2 fun k hk => ?_⟩
    rw [← (block_end o e r v).2 k, hi]
    exact hp _ (by omega)
  · push Not at h
    refine hS ⟨fun k => f (2 * k + 1), fun n => ?_⟩
    obtain ⟨_, ⟨v, hv, r, hr, rfl⟩, hp⟩ := hf (2 * n)
    have hl : n ≤ v.length := by
      by_contra! hl
      have h1 := hp (2 * v.length) (by omega)
      rw [(block_end o e r v).1, h] at h1
      exact hoe (Option.some.inj h1).symm
    refine ⟨v, hv, (ofFn_prefix_iff fun k => f (2 * k + 1)).2 fun k hk => ?_⟩
    rw [← (block_apply o e r v k (by omega)).2]
    exact hp _ (by omega)

/-- If a word with a block evades `g`, then the content of the block evades a predictor
which depends only on `g` and on the part before the block. -/
theorem Evades.of_block {g : List A → A} {o e : A} {s v r : List A}
    (h : Evades g (s ++ (block o e v ++ r))) :
    Evades (fun u => g (s ++ marked o u ++ [o])) v := by
  rintro u a ⟨t, rfl⟩
  exact h (s ++ marked o u ++ [o]) a ⟨marked o t ++ [e] ++ r, by
    simp [block, marked_append, marked]⟩

/-- The blocks of a list of labels `l` after the word `s`. The label `z` contributes the
sequence `p z s'`, where `s'` is the word constructed so far. -/
def blocks (o e : A) (p : A → List A → List A) : List A → List A → List A
  | [], _ => []
  | z :: l, s => block o e (p z s) ++ blocks o e p l (s ++ block o e (p z s))

/-- Words with a fixed number of blocks from `S` have no infinite branches. -/
theorem noBranch_blocks {o e : A} (hoe : o ≠ e) {S : Set (List A)} (hS : NoBranch S)
    {p : A → List A → List A} (hp : ∀ z s, p z s ∈ S) (m : ℕ) :
    NoBranch {r | ∃ l s, l.length = m ∧ r = blocks o e p l s} := by
  induction m with
  | zero =>
    rintro ⟨f, hf⟩
    obtain ⟨_, ⟨l, s, hl, rfl⟩, h⟩ := hf 1
    rw [List.length_eq_zero_iff.1 hl] at h
    simp [blocks] at h
  | succ m ih =>
    rintro ⟨f, hf⟩
    refine hS.block hoe ih ⟨f, fun n => ?_⟩
    obtain ⟨_, ⟨l, s, hl, rfl⟩, h⟩ := hf n
    obtain ⟨z, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    exact ⟨_, ⟨_, hp z s, _, ⟨l, _, by simpa using hl, rfl⟩, rfl⟩, h⟩

/-- The letters of a marked word. -/
theorem mem_marked {o a : A} {v : List A} (h : a ∈ marked o v) : a = o ∨ a ∈ v := by
  induction v with
  | nil => simp [marked] at h
  | cons b v ih =>
    simp only [marked, List.mem_cons] at h ⊢
    tauto

/-- If the label `z` occurs in the ordered list `l`, and the sequences contributed by `z` do not
evade the predictors derived from `g`, then the whole word does not evade `g`. -/
theorem not_evades_blocks [Preorder A] {o e : A} {p : A → List A → List A} {c : A → A}
    (ho : ∀ z, o < c z) (he : ∀ z, e < c z) (hp : ∀ z s, ∀ a ∈ p z s, a < c z)
    {g : List A → A} {z : A} (hz : ∀ s, (∀ a ∈ s, a < c z) →
      ¬ Evades (fun u => g (s ++ marked o u ++ [o])) (p z s)) :
    ∀ (l s : List A), z ∈ l → l.Pairwise (fun a b => c a ≤ c b) → (∀ y ∈ l, ∀ a ∈ s, a < c y) →
      ¬ Evades g (s ++ blocks o e p l s)
  | [], _, h, _, _ => by simp at h
  | y :: l, s, h, hl, hs => fun hg => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hz s (hs z (by simp)) (Evades.of_block hg)
    · rw [List.pairwise_cons] at hl
      refine not_evades_blocks ho he hp hz l (s ++ block o e (p y s)) h hl.2 ?_ ?_
      · intro x hx a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact hs x (List.mem_cons_of_mem _ hx) a ha
        · rcases List.mem_append.1 ha with ha | ha
          · rcases mem_marked ha with rfl | ha
            exacts [ho x, (hp y s a ha).trans_le (hl.1 x hx)]
          · rw [List.mem_singleton.1 ha]
            exact he x
      · simpa [blocks] using hg

end Words

/-! ### Search trees -/

/-- A search tree for points of `X`. A node has children with addresses in `A`; every address has
an ordinal as its key. -/
inductive Tree (A X : Type u) : Type (u + 1)
  | leaf (x : X) : Tree A X
  | node (key : A → Ordinal.{u}) (child : A → Tree A X) : Tree A X

section Trees

variable {A X : Type u}

/-- The set `N` is null in the tree, as far as addresses in `C` are concerned: a leaf is not
in `N`, and `N` is null in all children of a node whose key is large. -/
def Null (C : Set A) (N : Set X) : Tree A X → Prop
  | .leaf x => x ∉ N
  | .node key child => ∃ a ∈ C, ∀ b ∈ C, key a ≤ key b → Null C N (child b)

/-- One of the addresses `e 0, …, e m` with the largest key. -/
theorem exists_pick (key : A → Ordinal.{u}) (e : ℕ → A) (m : ℕ) :
    ∃ j, ∀ i ≤ m, key (e i) ≤ key (e j) := by
  obtain ⟨j, -, hj⟩ := (Finset.range (m + 1)).exists_max_image (fun i => key (e i)) ⟨0, by simp⟩
  exact ⟨j, fun i hi => hj i (by simpa [Nat.lt_succ_iff] using hi)⟩

/-- The descent through the tree. The number `h l`, where `l` is the list of the numbers used
before, bounds the candidates; the candidate with the largest key is chosen. -/
noncomputable def descend (e : ℕ → A) : Tree A X → (List ℕ → ℕ) → X
  | .leaf x, _ => x
  | .node key child, h =>
    descend e (child (e (exists_pick key e (h [])).choose)) fun l => h (h [] :: l)

/-- If the numbers used in the descent are large enough, then the descent avoids a null set. -/
theorem exists_bound {C : Set A} {e : ℕ → A} (he : ∀ n, e n ∈ C) (hC : ∀ a ∈ C, ∃ n, e n = a)
    {N : Set X} : ∀ t : Tree A X, Null C N t →
      ∃ f : List ℕ → ℕ, ∀ h : List ℕ → ℕ, (∀ l, f l ≤ h l) → descend e t h ∉ N
  | .leaf x, ht => ⟨fun _ => 0, fun _ _ => ht⟩
  | .node key child, ⟨a, ha, hb⟩ => by
    obtain ⟨m, rfl⟩ := hC a ha
    have step : ∀ v, ∃ f : List ℕ → ℕ, m ≤ v → ∀ h : List ℕ → ℕ, (∀ l, f l ≤ h l) →
        descend e (child (e (exists_pick key e v).choose)) h ∉ N := by
      intro v
      by_cases hv : m ≤ v
      · exact (exists_bound he hC _ (hb _ (he _) ((exists_pick key e v).choose_spec m hv))).imp
          fun f hf _ => hf
      · exact ⟨fun _ => 0, fun h => absurd h hv⟩
    choose f hf using step
    refine ⟨fun l => match l with | [] => m | v :: l => f v l, fun h hh => ?_⟩
    exact hf (h []) (hh []) _ fun l => hh (h [] :: l)

/-- The set `C` is closed under `T` if it contains `T l` for every list `l` in `C`. -/
def Closed (T : List A → Set A) (C : Set A) : Prop := ∀ l, (∀ a ∈ l, a ∈ C) → T l ⊆ C

/-- A closed set is closed under the sections of the function at its members. -/
theorem Closed.cons {T : List A → Set A} {C : Set A} (h : Closed T C) {b : A} (hb : b ∈ C) :
    Closed (fun l => T (b :: l)) C := fun l hl => h (b :: l) (by simpa using ⟨hb, hl⟩)

/-- A null set is null relative to all sufficiently closed sets of addresses. -/
theorem exists_closed_null {N : Set X} : ∀ t : Tree A X, Null univ N t →
    ∃ T : List A → Set A, (∀ l, (T l).Countable) ∧ ∀ C, Closed T C → Null C N t
  | .leaf x, ht => ⟨fun _ => ∅, fun _ => countable_empty, fun _ _ => ht⟩
  | .node key child, ⟨a, _, hb⟩ => by
    have step : ∀ b, ∃ T : List A → Set A, (∀ l, (T l).Countable) ∧
        (key a ≤ key b → ∀ C, Closed T C → Null C N (child b)) := by
      intro b
      by_cases h : key a ≤ key b
      · obtain ⟨T, hT, hN⟩ := exists_closed_null (child b) (hb b trivial h)
        exact ⟨T, hT, fun _ => hN⟩
      · exact ⟨fun _ => ∅, fun _ => countable_empty, fun h' => absurd h' h⟩
    choose T hT hN using step
    refine ⟨fun l => match l with | [] => {a} | b :: l => T b l, ?_, fun C hC => ?_⟩
    · rintro (_ | ⟨b, l⟩)
      exacts [countable_singleton a, hT b l]
    · exact ⟨a, hC [] (by simp) rfl, fun b hb h => hN b h C (hC.cons hb)⟩

/-- For all sufficiently closed sets `C` of addresses, the sequences attached to the points that are
found with addresses in `C` are sequences in `C`. -/
theorem exists_closed_descend (w : X → List A) : ∀ t : Tree A X,
    ∃ T : List A → Set A, (∀ l, (T l).Countable) ∧ ∀ C, Closed T C → ∀ e : ℕ → A,
      (∀ n, e n ∈ C) → ∀ h, ∀ a ∈ w (descend e t h), a ∈ C
  | .leaf x => ⟨fun _ => {a | a ∈ w x}, fun _ => (w x).finite_toSet.countable,
      fun _ hC _ _ _ _ ha => hC [] (by simp) ha⟩
  | .node key child => by
    choose T hT hC using fun b => exists_closed_descend w (child b)
    refine ⟨fun l => match l with | [] => ∅ | b :: l => T b l, ?_, fun C h e he k => ?_⟩
    · rintro (_ | ⟨b, l⟩)
      exacts [countable_empty, hT b l]
    · exact hC _ C (h.cons (he _)) e he _

end Trees

/-! ### Search trees for the powers of `ω` -/

/-- A nonempty set of size at most `ℵ₁` is an image of `ω₁`. -/
theorem exists_surjective {L : Type u} [Nonempty L] (h : #L ≤ ℵ₁) :
    ∃ c : Ix (ℵ₁ : Cardinal.{u}) → L, Function.Surjective c := by
  rw [← mk_ord_toType (ℵ₁ : Cardinal.{u})] at h
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 h
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- Every set of type at least `ω ^ ξ`, where `ξ` has size at most `ℵ₁`, has a search tree in which
the sets of type less than `ω ^ ξ` are null. -/
theorem exists_tree {X : Type u} [LinearOrder X] [WellFoundedLT X] (ξ : Ordinal.{u}) :
    ξ.card ≤ ℵ₁ → ∀ S : Set X, ω ^ ξ ≤ typeLT S → ∃ t : Tree (Ix (ℵ₁ : Cardinal.{u})) X,
      ∀ N : Set X, typeLT (N ∩ S : Set X) < ω ^ ξ → Null univ N t := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    intro _ S hS
    rw [opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty] at hS
    obtain ⟨x, hx⟩ := hS
    refine ⟨.leaf x, fun N hN hxN => ?_⟩
    rw [opow_zero] at hN
    exact hN.not_ge (Order.one_le_iff_ne_zero.2 (type_ne_zero_iff_nonempty.2 ⟨⟨x, hxN, hx⟩⟩))
  | add_one ε ih =>
    intro hc S hS
    have hS' : ω ^ ε * typeLT (Ix (ℵ₀ : Cardinal.{u})) ≤ typeLT S := by
      rwa [type_toType, ord_aleph0, ← opow_add_one]
    obtain ⟨B, hB, hBS, hBt⟩ := Descent.exists_blocks hS'
    choose t ht using fun i => ih ((card_le_card (le_self_add)).trans hc) (B i) (hBt i).ge
    have : Nonempty (Ix (ℵ₀ : Cardinal.{u})) := Guessing.nonempty_ix isRegular_aleph0
    obtain ⟨c, hcs⟩ := exists_surjective (L := Ix (ℵ₀ : Cardinal.{u}))
      (by rw [mk_ord_toType]; exact aleph0_lt_aleph_one.le)
    refine ⟨.node (fun a => (ToType.mk.symm (c a) : Ordinal)) fun a => t (c a), fun N hN => ?_⟩
    have hN' : typeLT (N ∩ S : Set X) < ω ^ ε * (ℵ₀ : Cardinal.{u}).ord := by
      rwa [ord_aleph0, ← opow_add_one]
    obtain ⟨z, hz⟩ := Descent.exists_gt_of_card_lt isRegular_aleph0
      (Descent.card_large_blocks_lt hB hN')
    obtain ⟨a, rfl⟩ := hcs z
    refine ⟨a, trivial, fun b _ hab => ht _ N (lt_of_not_ge fun hb => ?_)⟩
    refine (hz (c b) (hb.trans (type_mono fun x hx => ⟨⟨hx.1, hBS _ hx.2⟩, hx.2⟩))).not_ge ?_
    exact ToType.mk.symm.le_iff_le.1 hab
  | limit ξ hξ ih =>
    intro hc S hS
    choose t ht using fun ζ : ξ.ToType => ih _ (ToType.mk.symm ζ).2
      ((card_le_card (ToType.mk.symm ζ).2.le).trans hc) S
      ((opow_le_opow_right omega0_pos (ToType.mk.symm ζ).2.le).trans hS)
    have : Nonempty ξ.ToType := nonempty_toType_iff.2 hξ.ne_bot
    obtain ⟨c, hcs⟩ := exists_surjective (L := ξ.ToType) (by simpa using hc)
    refine ⟨.node (fun a => (ToType.mk.symm (c a) : Ordinal)) fun a => t (c a), fun N hN => ?_⟩
    obtain ⟨ζ, hζ, hN⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hξ).1 hN
    obtain ⟨a, ha⟩ := hcs (ToType.mk ⟨ζ, hζ⟩)
    refine ⟨a, trivial, fun b _ hab => ht _ N (hN.trans_le (opow_le_opow_right omega0_pos ?_))⟩
    simpa [ha] using hab

/-! ### Labels -/

/-- There are arbitrarily closed proper initial segments of `ω₁`. -/
theorem exists_closed_Iio {T : List (Ix (ℵ₁ : Cardinal.{u})) → Set (Ix (ℵ₁ : Cardinal.{u}))}
    (hT : ∀ l, (T l).Countable) : ∃ d, Closed T (Iio d) := by
  have hreg := isRegular_aleph_one.{u}
  have step : ∀ y : Ix (ℵ₁ : Cardinal.{u}), ∃ z, ∀ l, (∀ a ∈ l, a ≤ y) → ∀ a ∈ T l, a < z := by
    intro y
    have hy : (Iic y).Countable := by
      obtain ⟨y', hy'⟩ := Guessing.exists_gt hreg y
      refine Set.Countable.mono (Iic_subset_Iio.2 hy') ?_
      rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
      simpa using mk_Iio_lt y' (by simp)
    have hl : {l : List (Ix (ℵ₁ : Cardinal.{u})) | ∀ a ∈ l, a ≤ y}.Countable := by
      have := hy.to_subtype
      exact range_list_map_coe (Iic y) ▸ countable_range (List.map (Subtype.val : Iic y → _))
    obtain ⟨z, hz⟩ := Descent.exists_gt_of_card_lt hreg
      (lt_aleph_one_iff.2 (hl.biUnion fun l _ => hT l).le_aleph0)
    exact ⟨z, fun l hl a ha => hz a (mem_biUnion hl ha)⟩
  choose F hF using step
  have := Guessing.nonempty_ix hreg
  let x : Ix (ℵ₁ : Cardinal.{u}) := Classical.arbitrary _
  obtain ⟨d, hxd, hd⟩ := Guessing.exists_closed_gt hreg aleph0_lt_aleph_one (I := PUnit.{u + 1})
    (by simp) (fun _ => F) x
  refine ⟨d, fun l hl a ha => ?_⟩
  obtain ⟨y, hy, hly⟩ : ∃ y < d, ∀ a ∈ l, a ≤ y := by
    clear ha
    induction l with
    | nil => exact ⟨x, hxd, by simp⟩
    | cons b l ih =>
      obtain ⟨y, hy, h⟩ := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
      refine ⟨max b y, max_lt (hl b (by simp)) hy, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      exacts [le_max_left _ _, (h a ha).trans (le_max_right _ _)]
  exact (hF y l hly a ha).trans (hd ⟨⟩ y hy)

/-- A nonempty initial segment of `ω₁` has an enumeration `e` with a right inverse. -/
theorem exists_enum {d : Ix (ℵ₁ : Cardinal.{u})} (hd : (Iio d).Nonempty) :
    ∃ (e : ℕ → Ix (ℵ₁ : Cardinal.{u})) (i : Ix (ℵ₁ : Cardinal.{u}) → ℕ),
      (∀ n, e n < d) ∧ ∀ a < d, e (i a) = a := by
  have hc : (Iio d).Countable := by
    rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
    simpa using mk_Iio_lt d (by simp)
  obtain ⟨e, he⟩ := hc.exists_eq_range hd
  have h : ∀ a, ∃ n, a < d → e n = a := by
    intro a
    by_cases ha : a < d
    · obtain ⟨n, hn⟩ := he.subset ha
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose i hi using h
  exact ⟨e, i, fun n => he.superset (mem_range_self n), hi⟩

/-- The selector. The label `z` has a height `c z` and selects a point `sel z s` for every word `s`.
Given one null set for every word, some label avoids the null sets of all words below its height. -/
theorem exists_selector (hD : Dominated (ℵ₁ : Cardinal.{u})) {X : Type u}
    (t : Tree (Ix (ℵ₁ : Cardinal.{u})) X) (w : X → List (Ix (ℵ₁ : Cardinal.{u})))
    (num : ℕ → Ix (ℵ₁ : Cardinal.{u})) :
    ∃ (c : Ix (ℵ₁ : Cardinal.{u}) → Ix (ℵ₁ : Cardinal.{u}))
      (sel : Ix (ℵ₁ : Cardinal.{u}) → List (Ix (ℵ₁ : Cardinal.{u})) → X),
      (∀ z n, num n < c z) ∧ (∀ z s, ∀ a ∈ w (sel z s), a < c z) ∧
      ∀ N : List (Ix (ℵ₁ : Cardinal.{u})) → Set X, (∀ s, Null univ (N s) t) →
        ∃ z, ∀ s, (∀ a ∈ s, a < c z) → sel z s ∉ N s := by
  obtain ⟨D, hD⟩ := hD
  obtain ⟨T, hT, hTw⟩ := exists_closed_descend w t
  let T₀ : List (Ix (ℵ₁ : Cardinal.{u})) → Set (Ix (ℵ₁ : Cardinal.{u})) :=
    fun l => T l ∪ range num
  have hT₀ : ∀ l, (T₀ l).Countable := fun l => (hT l).union (countable_range num)
  let L := {d // Closed T₀ (Iio d)} × Ix (ℵ₁ : Cardinal.{u})
  have hnum : ∀ d, Closed T₀ (Iio d) → ∀ n, num n < d :=
    fun d hd n => hd [] (by simp) (.inr ⟨n, rfl⟩)
  have : Nonempty L := by
    obtain ⟨d, hd⟩ := exists_closed_Iio hT₀
    exact ⟨⟨d, hd⟩, d⟩
  obtain ⟨lab, hlab⟩ := exists_surjective (L := L) (by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    refine mul_le_of_le aleph0_lt_aleph_one.le ?_ le_rfl
    exact (mk_subtype_le _).trans (mk_ord_toType _).le)
  choose e i he hi using fun d : {d // Closed T₀ (Iio d)} =>
    exists_enum ⟨num 0, hnum d.1 d.2 0⟩
  let sel : L → List (Ix (ℵ₁ : Cardinal.{u})) → X := fun y s =>
    descend (e y.1) t fun k => D y.2 (Encodable.encode (s.map (i y.1), k))
  refine ⟨fun z => (lab z).1, fun z => sel (lab z), fun z => hnum _ (lab z).1.2,
    fun z s => ?_, fun N hN => ?_⟩
  · exact hTw _ (fun l hl => subset_union_left.trans ((lab z).1.2 l hl)) _ (he _) _
  · choose U hU hUN using fun s => exists_closed_null t (hN s)
    obtain ⟨d, hd⟩ := exists_closed_Iio
      (T := fun l => T₀ l ∪ ⋃ n : ℕ, U (l.take n) (l.drop n))
      fun l => (hT₀ l).union (countable_iUnion fun n => hU _ _)
    have hd₀ : Closed T₀ (Iio d) := fun l hl => subset_union_left.trans (hd l hl)
    have hs : ∀ s, (∀ a ∈ s, a < d) → Closed (U s) (Iio d) := by
      intro s hs l hl a ha
      refine hd (s ++ l) (fun b hb => (List.mem_append.1 hb).elim (hs b) (hl b))
        (.inr (mem_iUnion.2 ⟨s.length, ?_⟩))
      simpa using ha
    have hb : ∀ s, ∃ f : List ℕ → ℕ, (∀ a ∈ s, a < d) → ∀ h : List ℕ → ℕ, (∀ l, f l ≤ h l) →
        descend (e ⟨d, hd₀⟩) t h ∉ N s := by
      intro s
      by_cases h : ∀ a ∈ s, a < d
      · exact (exists_bound (C := Iio d) (he ⟨d, hd₀⟩) (fun a ha => ⟨_, hi ⟨d, hd₀⟩ a ha⟩) t
          (hUN s _ (hs s h))).imp fun f hf _ => hf
      · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
    choose f hf using hb
    obtain ⟨j, hj⟩ := hD fun n => ((Encodable.decode (α := List ℕ × List ℕ) n).map
      fun q => f (q.1.map (e ⟨d, hd₀⟩)) q.2).getD 0
    obtain ⟨z, hz⟩ := hlab (⟨d, hd₀⟩, j)
    refine ⟨z, fun s hs' => ?_⟩
    simp only [hz] at hs' ⊢
    refine hf s hs' _ fun k => ?_
    have h := hj (Encodable.encode (s.map (i ⟨d, hd₀⟩), k))
    have hmap : (s.map (i ⟨d, hd₀⟩)).map (e ⟨d, hd₀⟩) = s := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun a ha => hi ⟨d, hd₀⟩ a (hs' a ha)).trans
        (List.map_id s)
    simpa [Encodable.encodek, hmap] using h

end Search

open Search in
/-- If some `ω ^ η` of size at most `ℵ₁` is predictable at `ℵ₁` and there is a dominating family of
size `ℵ₁`, then there is a universal family at `ℵ₁`. -/
theorem universalFamily_of_predictable {η : Ordinal.{u}} (hη : η.card ≤ ℵ₁)
    (h : Predictable ℵ₁ (ω ^ η)) (hD : Dominated (ℵ₁ : Cardinal.{u})) :
    UniversalFamily (ℵ₁ : Cardinal.{u}) := by
  classical
  obtain ⟨w, hw, hg⟩ := h
  obtain ⟨t, ht⟩ := exists_tree η hη (univ : Set (ω ^ η).ToType)
    (by rw [show typeLT (univ : Set (ω ^ η).ToType) = typeLT (ω ^ η).ToType from
      OrderIso.ordinalType_congr OrderIso.Set.univ, type_toType])
  obtain ⟨num, hnum⟩ : ∃ num : ℕ → Ix (ℵ₁ : Cardinal.{u}), Function.Injective num := by
    have : Infinite (Ix (ℵ₁ : Cardinal.{u})) := by
      rw [infinite_iff, mk_ord_toType]
      exact aleph0_lt_aleph_one.le
    exact ⟨_, Infinite.natEmbedding _ |>.injective⟩
  have h01 : num 1 ≠ num 0 := hnum.ne one_ne_zero
  obtain ⟨c, sel, hc, hsel, hN⟩ := exists_selector hD t w num
  have hsort : ∀ H : Finset (Ix (ℵ₁ : Cardinal.{u})), ∃ l : List (Ix (ℵ₁ : Cardinal.{u})),
      (∀ z ∈ H, z ∈ l) ∧ l.Pairwise fun a b => c a ≤ c b := by
    intro H
    refine ⟨H.toList.mergeSort fun a b => decide (c a ≤ c b), by simp, ?_⟩
    simpa using List.pairwise_mergeSort (le := fun a b => decide (c a ≤ c b))
      (fun a b d => by simpa using le_trans) (fun a b => by simpa using le_total _ _) H.toList
  choose srt hmem hpw using hsort
  let p : Ix (ℵ₁ : Cardinal.{u}) → List (Ix (ℵ₁ : Cardinal.{u})) → List (Ix (ℵ₁ : Cardinal.{u})) :=
    fun z s => w (sel z s)
  refine ⟨fun H => [num (srt H).length] ++
    blocks (num 1) (num 0) p (srt H) [num (srt H).length], ?_, fun g => ?_⟩
  · rintro ⟨f, hf⟩
    simp only [ofFn_prefix_iff] at hf
    obtain ⟨H₀, hH₀⟩ := hf 1
    refine noBranch_blocks h01 (S := range w) (p := p) (by simpa [NoBranch] using hw)
      (fun z s => ⟨_, rfl⟩) (srt H₀).length ⟨fun n => f (n + 1), fun n => ?_⟩
    obtain ⟨H, hH⟩ := hf (n + 1)
    have h0 : num (srt H).length = num (srt H₀).length := by
      have h1 := hH 0 (by omega)
      have h2 := hH₀ 0 (by omega)
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      rw [h1, h2]
    refine ⟨_, ⟨srt H, [num (srt H).length], hnum h0, rfl⟩,
      (ofFn_prefix_iff fun n => f (n + 1)).2 fun i hi => ?_⟩
    simpa using hH (i + 1) (by omega)
  · obtain ⟨z, hz⟩ := hN
      (fun s => {y | Evades (fun u => g (s ++ marked (num 1) u ++ [num 1])) (w y)})
      fun s => ht _ (by rw [inter_univ]; exact hg _)
    exact ⟨z, fun H hH => not_evades_blocks (fun y => hc y 1) (fun y => hc y 0) hsel hz _ _
      (hmem H z hH) (hpw H) fun y _ a ha => by rw [List.mem_singleton.1 ha]; exact hc y _⟩

end RaylessOrdinals
