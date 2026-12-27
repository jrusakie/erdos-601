import RaylessOrdinals.Evasion
import RaylessOrdinals.Sums

/-!
# From predictable sequences to rayless graphs

Let `w y`, `y < b`, be finite sequences as in the definition of `Predictable κ b`, and let `S` be
the set of their initial segments. A machine reads the letters of a sequence `s` as instructions and
produces a finite word `run s` of pairs (tag, colour). The tag of a pair is the sequence that had
been read when the pair was written. The words which the machine can still produce after `s` are
described by the relation `Tree S s`. There is no infinite word all of whose initial segments are
in `Tree S s`, because `S` has no infinite branch.

The words `run (w y)` and distinct colours for the points of `b × κ` define a normal order. An
independent set `A` of its comparability graph defines a predictor which is evaded by `w y` for
every `y` such that `A` meets the row of `y` (`exists_predictor`). The construction is a version of
the replay construction of Atharva. Tags take the place of the ranks used there.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Machine

variable {K : Type u}

/-- A word is a finite list of pairs (tag, colour), with the oldest pair first. -/
abbrev Word (K : Type u) : Type u := List (List K × K)

/-- The words which can be appended after the sequence `s` has been read. The set `S` consists of
the sequences that are admitted. -/
inductive Tree (S : Set (List K)) : List K → Word K → Prop
  | nil (s) : Tree S s []
  | up {s a z} : s ++ [a] ∈ S → Tree S (s ++ [a]) z → Tree S s z
  | jump {s a a' z v} (c : K) : s ++ [a] ∈ S → Tree S (s ++ [a]) z → s ++ [a'] ∈ S →
      Tree S (s ++ [a']) v → Tree S s (z ++ (s, c) :: v)

/-- The words which can be appended after a proper extension of `s` has been read. -/
def Low (S : Set (List K)) (s : List K) (z : Word K) : Prop :=
  ∃ a, s ++ [a] ∈ S ∧ Tree S (s ++ [a]) z

/-- A sequence of words such that each one properly extends the preceding one. -/
def Chain (f : ℕ → Word K) : Prop := ∀ n, ∃ p, f n ++ [p] <+: f (n + 1)

variable {S : Set (List K)} {s : List K} {z v : Word K}

/-- All tags of a word in the tree of `s` extend `s`. -/
theorem Tree.prefix_tag (h : Tree S s z) : ∀ p ∈ z, s <+: p.1 := by
  induction h with
  | nil => simp
  | up _ _ ih => exact fun p hp => (List.prefix_append _ _).trans (ih p hp)
  | jump c _ _ _ _ ih ih' =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (List.prefix_append _ _).trans (ih p hp)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.prefix_rfl
    · exact (List.prefix_append _ _).trans (ih' p hp)

/-- The tag `s` does not occur in the words of `Low S s`. -/
theorem Low.tag_ne (h : Low S s z) : ∀ p ∈ z, p.1 ≠ s := by
  obtain ⟨a, -, h⟩ := h
  intro p hp eq
  have := (h.prefix_tag p hp).length_le
  rw [eq, List.length_append, List.length_singleton] at this
  omega

/-- A word in the tree of `s` is empty, or in `Low S s`, or it consists of two words of
`Low S s` and a pair with tag `s` between them. -/
theorem Tree.eq_nil_or (h : Tree S s z) :
    z = [] ∨ Low S s z ∨ ∃ z' c v, z = z' ++ (s, c) :: v ∧ Low S s z' ∧ Low S s v := by
  cases h with
  | nil => exact .inl rfl
  | up h h' => exact .inr (.inl ⟨_, h, h'⟩)
  | jump c h1 h2 h3 h4 => exact .inr (.inr ⟨_, c, _, rfl, ⟨_, h1, h2⟩, ⟨_, h3, h4⟩⟩)

/-- The part of a word after the first pair with tag `s`. -/
theorem Tree.low_of_append {c : K} (h : Tree S s (z ++ (s, c) :: v)) (hz : ∀ p ∈ z, p.1 ≠ s) :
    Low S s v := by
  rcases h.eq_nil_or with h | h | ⟨z', c', v', eq, h1, h2⟩
  · simp at h
  · exact (h.tag_ne (s, c) (by simp) rfl).elim
  · rcases List.append_eq_append_iff.mp eq with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩ <;> cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hb
      exact hb.2 ▸ h2
    | cons p a =>
      simp only [List.cons_append, List.cons.injEq] at hb
      first
      | exact (h1.tag_ne p (by simp [ha]) (by rw [← hb.1])).elim
      | exact (hz p (by simp [ha]) (by rw [← hb.1])).elim

/-- In a chain every word is an initial segment of all later ones. -/
theorem Chain.prefix {f : ℕ → Word K} (hf : Chain f) (n m : ℕ) : f n <+: f (n + m) := by
  induction m with
  | zero => exact List.prefix_rfl
  | succ m ih =>
    obtain ⟨p, hp⟩ := hf (n + m)
    exact ih.trans ((List.prefix_append _ _).trans hp)

/-- A final segment of a chain is a chain. -/
theorem Chain.shift {f : ℕ → Word K} (hf : Chain f) (n : ℕ) : Chain fun m => f (n + m) :=
  fun m => hf (n + m)

/-- Only the first word of a chain can be empty. -/
theorem Chain.succ_ne_nil {f : ℕ → Word K} (hf : Chain f) (n : ℕ) : f (n + 1) ≠ [] := by
  obtain ⟨p, hp⟩ := hf n
  intro h
  simp [h] at hp

/-- An infinite chain of words from `Low S s` lies in the tree of one successor of `s`. -/
theorem not_chain_low (ih : ∀ a, s ++ [a] ∈ S → ¬ ∃ f, Chain f ∧ ∀ n, Tree S (s ++ [a]) (f n)) :
    ¬ ∃ f, Chain f ∧ ∀ n, Low S s (f n) := by
  rintro ⟨f, hf, low⟩
  choose a ha tree using low
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (hf.succ_ne_nil 0)
  have tag : ∀ n, s ++ [a (1 + n)] <+: p.1 := fun n =>
    (tree (1 + n)).prefix_tag p ((hf.prefix 1 n).subset hp)
  refine ih (a 1) (ha 1) ⟨fun n => f (1 + n), hf.shift 1, fun n => ?_⟩
  have eq : s ++ [a (1 + n)] = s ++ [a 1] :=
    (List.prefix_of_prefix_length_le (tag n) (tag 0) (by simp)).eq_of_length (by simp)
  exact eq ▸ tree (1 + n)

/-- If `S` has no infinite branch, then no tree contains an infinite chain of words. -/
theorem not_chain_tree (wf : WellFounded fun t s : List K => ∃ a, t = s ++ [a] ∧ t ∈ S)
    (s : List K) : ¬ ∃ f, Chain f ∧ ∀ n, Tree S s (f n) := by
  induction s using wf.induction with
  | _ s ih =>
    have low := not_chain_low (S := S) fun a ha => ih _ ⟨a, rfl, ha⟩
    rintro ⟨f, hf, tree⟩
    by_cases h : ∀ n, Low S s (f (1 + n))
    · exact low ⟨_, hf.shift 1, h⟩
    obtain ⟨n, hn⟩ := not_forall.mp h
    obtain h | h | ⟨z, c, v, eq, hz, -⟩ := (tree (1 + n)).eq_nil_or
    · exact hf.succ_ne_nil n (Nat.add_comm 1 n ▸ h)
    · exact hn h
    have ext : ∀ m, ∃ v', f (1 + n + m) = z ++ (s, c) :: v' := fun m => by
      obtain ⟨t, ht⟩ := hf.prefix (1 + n) m
      exact ⟨v ++ t, by rw [← ht, eq]; simp⟩
    choose g hg using ext
    refine low ⟨g, fun m => ?_, fun m => (hg m ▸ tree (1 + n + m)).low_of_append hz.tag_ne⟩
    obtain ⟨p, hp⟩ := hf.shift (1 + n) m
    simp only [hg] at hp
    refine ⟨p, (List.prefix_append_right_inj (z ++ [(s, c)])).mp ?_⟩
    simpa using hp

/-- If the initial segments of the sequences `w y` have no infinite branch, then the relation of
immediate extension is well founded. -/
theorem wellFounded_extension {I : Type v} {w : I → List K}
    (h : ¬ ∃ f : ℕ → K, ∀ n : ℕ, ∃ y, List.ofFn (fun i : Fin n => f i) <+: w y) :
    WellFounded fun t s : List K => ∃ a, t = s ++ [a] ∧ t ∈ {s | ∃ y, s <+: w y} := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => h ?_⟩
  choose a eq mem using hf
  have pre : ∀ n m, f n <+: f (n + m) := by
    intro n m
    induction m with
    | zero => exact List.prefix_rfl
    | succ m ih => exact ih.trans ⟨[a (n + m)], (eq (n + m)).symm⟩
  have len : ∀ n, (f n).length = (f 0).length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [eq, List.length_append, ih, List.length_singleton]; rfl
  have lt : ∀ i, i < (f (i + 1)).length := fun i => by rw [len]; omega
  refine ⟨fun i => (f (i + 1))[i]'(lt i), fun n => ?_⟩
  obtain ⟨y, hy⟩ := mem n
  refine ⟨y, List.IsPrefix.trans ?_ hy⟩
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, len]; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [List.getElem_ofFn, List.getElem_take]
  have := pre (i + 1) (k + 1)
  rw [show i + 1 + (k + 1) = i + k + 1 + 1 by omega] at this
  exact this.getElem (lt i)

section Run

variable (S) (code : K → Option (Word K × K))

open Classical in
/-- One step of the machine. The letter `a` is read after the sequence `s`, and `x` is the word that
has been produced so far. If `a` is the instruction `(z, c)` and `z` is available, then `z` and the
pair `(s, c)` are appended. -/
noncomputable def step (s : List K) (x : Word K) (a : K) : Word K :=
  match code a with
  | none => x
  | some (z, c) => if Low S s z then x ++ z ++ [(s, c)] else x

/-- The word produced from a sequence which is given with its last letter first. -/
noncomputable def runRev : List K → Word K
  | [] => []
  | a :: l => step S code l.reverse (runRev l) a

/-- The word produced from the sequence `s`. -/
noncomputable def run (s : List K) : Word K := runRev S code s.reverse

/-- The word after one more letter is given by one step of the machine. -/
theorem run_concat (s : List K) (a : K) :
    run S code (s ++ [a]) = step S code s (run S code s) a := by
  simp [run, runRev]

variable {S}

/-- After a further letter the machine can only produce words that it could produce before. -/
theorem exists_tree_step {a : K} (ha : s ++ [a] ∈ S) (hv : Tree S (s ++ [a]) v) :
    ∃ v', Tree S s v' ∧ run S code (s ++ [a]) ++ v = run S code s ++ v' := by
  rw [run_concat, step]
  split
  · exact ⟨v, .up ha hv, rfl⟩
  · next z c _ =>
    split
    · next low =>
      obtain ⟨a', ha', hz⟩ := low
      exact ⟨z ++ (s, c) :: v, .jump c ha' hz ha hv, by simp⟩
    · exact ⟨v, .up ha hv, rfl⟩

/-- The words that can be produced after `s ++ t` could be produced after `s`. -/
theorem exists_tree_append (hS : ∀ s t, s <+: t → t ∈ S → s ∈ S) (s t : List K) :
    ∀ v, s ++ t ∈ S → Tree S (s ++ t) v →
      ∃ v', Tree S s v' ∧ run S code (s ++ t) ++ v = run S code s ++ v' := by
  induction t using List.reverseRecOn with
  | nil => exact fun v _ hv => ⟨v, by simpa using hv, by simp⟩
  | append_singleton t a ih =>
    intro v mem hv
    rw [← List.append_assoc] at mem hv ⊢
    obtain ⟨v', hv', eq⟩ := exists_tree_step code mem hv
    rw [eq]
    exact ih v' (hS _ _ (List.prefix_append _ _) mem) hv'

/-- The word of an extension of `s` extends the word of `s` by a member of the tree of `s`. -/
theorem exists_tree_of_prefix (hS : ∀ s t, s <+: t → t ∈ S → s ∈ S) {t : List K} (h : s <+: t)
    (ht : t ∈ S) : ∃ v, Tree S s v ∧ run S code t = run S code s ++ v := by
  obtain ⟨t, rfl⟩ := h
  simpa using exists_tree_append code hS s t [] ht (.nil _)

end Run

section Order

variable {V : Type v}

/-- The order given by words `w` and colours `c`: the point `x` is below `y` if the word of `y`
extends the word of `x` by a first new pair of colour `c x`. -/
def below (w : V → Word K) (c : V → K) (x y : V) : Prop :=
  ∃ d, w x ++ [(d, c x)] <+: w y

variable {w : V → Word K} {c : V → K}

/-- Lower points have shorter words. -/
theorem below.length_lt {x y : V} (h : below w c x y) : (w x).length < (w y).length := by
  obtain ⟨d, h⟩ := h
  have := h.length_le
  rw [List.length_append, List.length_singleton] at this
  omega

/-- Of two points below a third one, the point with the shorter word is below the other one. -/
theorem below.of_length_lt {x y z : V} (hx : below w c x z) (hy : below w c y z)
    (h : (w x).length < (w y).length) : below w c x y := by
  obtain ⟨d, hx⟩ := hx
  obtain ⟨d', hy⟩ := hy
  exact ⟨d, List.prefix_of_prefix_length_le hx ((List.prefix_append _ _).trans hy) (by simpa)⟩

/-- Two points below a third one are equal if their words have the same length. -/
theorem below.eq_of_length_eq (hc : Function.Injective c) {x y z : V} (hx : below w c x z)
    (hy : below w c y z) (h : (w x).length = (w y).length) : x = y := by
  obtain ⟨d, hx⟩ := hx
  obtain ⟨d', hy⟩ := hy
  have eq := (List.prefix_of_prefix_length_le hx hy (by simp [h])).eq_of_length (by simp [h])
  have := (List.append_inj eq h).2
  simp only [List.cons.injEq, Prod.mk.injEq] at this
  exact hc this.1.2

/-- Words without infinite chains and distinct colours give a normal order of its comparability
graph. -/
theorem normalOrder_below (hw : ¬ ∃ f : ℕ → V, Chain fun n => w (f n))
    (hc : Function.Injective c) : NormalOrder (compGraph (below w c)) (below w c) where
  irrefl _ h := lt_irrefl _ h.length_lt
  trans := by
    rintro x y z ⟨d, h⟩ ⟨d', h'⟩
    exact ⟨d, h.trans ((List.prefix_append _ _).trans h')⟩
  finite_below a := by
    refine Set.Finite.of_finite_image (f := fun b => (w b).length)
      ((Set.finite_Iio (w a).length).subset ?_) fun x hx y hy => below.eq_of_length_eq hc hx hy
    rintro _ ⟨b, hb, rfl⟩
    exact below.length_lt hb
  chain_below {a b c'} hb hc' := by
    rcases lt_trichotomy (w b).length (w c').length with h | h | h
    · exact .inr (.inl (hb.of_length_lt hc' h))
    · exact .inl (hb.eq_of_length_eq hc hc' h)
    · exact .inr (.inr (hc'.of_length_lt hb h))
  adj h := h.2
  no_chain := fun ⟨f, hf⟩ => hw ⟨f, fun n => let ⟨_, h⟩ := hf n; ⟨_, h⟩⟩

end Order

/-- The points `x` of `V` carry admitted sequences `q x`, and their words are `run (q x)`. For every
independent set there is a predictor which is evaded by the sequences of all its points. -/
theorem exists_predictor {V : Type v} {code : K → Option (Word K × K)}
    (hcode : Function.Surjective code) (hS : ∀ s t, s <+: t → t ∈ S → s ∈ S) {q : V → List K}
    (hq : ∀ x, q x ∈ S) {c : V → K} {A : Set V}
    (hA : (compGraph (below (fun x => run S code (q x)) c)).IsIndepSet A) :
    ∃ g : List K → K, ∀ x ∈ A, Evades g (q x) := by
  have ex : ∀ s, ∃ a, ∀ x ∈ A, ¬ s ++ [a] <+: q x := by
    intro s
    by_cases h : ∃ z, Low S s z ∧ ∃ p ∈ A, run S code (q p) = run S code s ++ z
    · obtain ⟨z, low, p, hp, eq⟩ := h
      obtain ⟨a, ha⟩ := hcode (some (z, c p))
      refine ⟨a, fun x hx pre => ?_⟩
      obtain ⟨v, -, hv⟩ := exists_tree_of_prefix code hS pre (hq x)
      have lt : below (fun x => run S code (q x)) c p x := by
        refine ⟨s, v, ?_⟩
        simp only [hv, eq, run_concat, step, ha, low, ite_true]
      have ne : p ≠ x := by
        rintro rfl
        exact lt_irrefl _ lt.length_lt
      exact hA hp hx ne ⟨ne, .inl lt⟩
    · obtain ⟨a, ha⟩ := hcode none
      refine ⟨a, fun x hx pre => h ?_⟩
      obtain ⟨v, tree, hv⟩ := exists_tree_of_prefix code hS pre (hq x)
      refine ⟨v, ⟨a, hS _ _ pre (hq x), tree⟩, x, hx, ?_⟩
      simp only [hv, run_concat, step, ha]
  choose g hg using ex
  exact ⟨g, fun x hx s a pre eq => hg s x hx (eq ▸ pre)⟩

/-- There are at most `κ` instructions. -/
theorem exists_code {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ code : Ix κ → Option (Word (Ix κ) × Ix κ), Function.Surjective code := by
  have : Infinite (Ix κ) := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_ord_toType])
  have h : #(Option (Word (Ix κ) × Ix κ)) = #(Ix κ) := by
    have inf : ℵ₀ ≤ #(Ix κ) := Cardinal.infinite_iff.mp this
    rw [Cardinal.mk_option]
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_list_eq_mk,
      Cardinal.mul_eq_self inf]
    exact Cardinal.add_one_eq inf
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact ⟨e.symm, e.symm.surjective⟩

end Machine

/-- From sequences to graphs. Let `V` have size at most the infinite cardinal `κ`, and let `q x`,
for `x` in `V`, be finite sequences from `κ` such that no infinite sequence has all its finite
initial segments among the initial segments of the `q x`. There is a rayless graph on `V` such that
for every independent set `A` there is a predictor which is evaded by `q x` for all `x` in `A`. -/
theorem exists_graph_of_sequences {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {V : Type u} (hV : #V ≤ κ)
    (q : V → List (Ix κ))
    (branch : ¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ x, List.ofFn (fun i : Fin n => f i) <+: q x) :
    ∃ G : SimpleGraph V, Rayless G ∧
      ∀ A : Set V, G.IsIndepSet A → ∃ g : List (Ix κ) → Ix κ, ∀ x ∈ A, Evades g (q x) := by
  obtain ⟨code, hcode⟩ := Machine.exists_code hκ
  let S : Set (List (Ix κ)) := {s | ∃ x, s <+: q x}
  have hS : ∀ s t, s <+: t → t ∈ S → s ∈ S := fun s t h ⟨y, hy⟩ => ⟨y, h.trans hy⟩
  have hq : ∀ x, q x ∈ S := fun x => ⟨_, List.prefix_rfl⟩
  obtain ⟨c⟩ := (Cardinal.le_def _ _).mp (hV.trans_eq (Cardinal.mk_ord_toType κ).symm)
  have normal := Machine.normalOrder_below (w := fun x => Machine.run S code (q x)) (c := c) (by
    rintro ⟨f, hf⟩
    refine Machine.not_chain_tree (Machine.wellFounded_extension branch) [] ⟨_, hf, fun n => ?_⟩
    obtain ⟨v, tree, eq⟩ :=
      Machine.exists_tree_of_prefix code hS (List.nil_prefix (l := q (f n))) (hq (f n))
    have eq' : Machine.run S code (q (f n)) = v := eq
    exact eq' ▸ tree) c.injective
  exact ⟨_, normal.rayless, fun A hA => Machine.exists_predictor hcode hS hq hA⟩

/-- Let `|b| ≤ κ` and let `w y`, `y < b`, be sequences as in `Predictable`, except that the types of
the sets `{y | Evades g (w y)}` are less than an ordinal `τ`. Then there is a rayless graph on `b`
in which all independent sets have types less than `τ`. -/
theorem exists_rayless_of_evasion {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {b τ : Ordinal.{u}}
    (hbκ : b.card ≤ κ) (w : b.ToType → List (Ix κ))
    (branch : ¬ ∃ f : ℕ → Ix κ, ∀ n : ℕ, ∃ y, List.ofFn (fun i : Fin n => f i) <+: w y)
    (small : ∀ g : List (Ix κ) → Ix κ, typeLT {y | Evades g (w y)} < τ) :
    ∃ G : SimpleGraph b.ToType, Rayless G ∧
      ∀ s : Set b.ToType, G.IsIndepSet s → typeLT s < τ := by
  obtain ⟨G, hG, hind⟩ := exists_graph_of_sequences hκ ((mk_toType b).trans_le hbκ) w branch
  refine ⟨G, hG, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := hind s hs
  exact (SetTypes.type_le_of_strictMono (fun y : s => (y : b.ToType)) (fun _ _ hxy => hxy)
    fun y => hg y y.2).trans_lt (small g)

/-- If `b` is predictable at the infinite cardinal `κ` and `|b| ≤ κ`, then `P(b)` fails. -/
theorem not_positive_of_predictable {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {b : Ordinal.{u}}
    (hbκ : b.card ≤ κ) (h : Predictable κ b) : ¬ HasPathOrIndepSetOfType b := by
  obtain ⟨w, branch, small⟩ := h
  obtain ⟨G, hG, hs⟩ := exists_rayless_of_evasion hκ hbκ w branch small
  intro hP
  obtain hp | ⟨s, hsi, hst⟩ := hP G
  · exact hG hp
  · exact (hs s hsi).ne hst

/-- If `b` is predictable at `κ`, then so is `κ * b`: every sequence is repeated `κ` times. -/
theorem Predictable.ord_mul {κ : Cardinal.{u}} (hκ : 0 < κ) {b : Ordinal.{u}}
    (h : Predictable κ b) : Predictable κ (κ.ord * b) := by
  obtain ⟨w, branch, small⟩ := h
  have type_V : typeLT (b.ToType ×ₗ Ix κ) = κ.ord * b := by
    rw [type_lt_prod_lex, type_toType, type_toType]
  obtain ⟨e'⟩ := type_eq.1 (type_V.trans (type_toType _).symm)
  let e : b.ToType ×ₗ Ix κ ≃o (κ.ord * b).ToType := OrderIso.ofRelIsoLT e'
  refine ⟨fun x => w (ofLex (e.symm x)).1, fun ⟨f, hf⟩ => branch ⟨f, fun n => ?_⟩, fun g => ?_⟩
  · obtain ⟨x, hx⟩ := hf n
    exact ⟨_, hx⟩
  let E : Set b.ToType := {y | Evades g (w y)}
  have le : typeLT {x | Evades g (w (ofLex (e.symm x)).1)} ≤ typeLT (E ×ₗ Ix κ) := by
    refine type_le_iff'.mpr ⟨RelEmbedding.ofMonotone
      (fun x => toLex (⟨(ofLex (e.symm x.1)).1, x.2⟩, (ofLex (e.symm x.1)).2)) fun x y hxy => ?_⟩
    rcases Prod.Lex.lt_iff.mp (show e.symm x.1 < e.symm y.1 from e.symm.lt_iff_lt.2 hxy) with
      h | ⟨h, h'⟩
    · exact Prod.Lex.lt_iff.mpr (.inl h)
    · exact Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext h, h'⟩)
  rw [type_lt_prod_lex, type_toType] at le
  exact le.trans_lt (mul_lt_mul_of_pos_left (small g) (Cardinal.ord_pos.mpr hκ))

/-- If `b` is predictable at the infinite cardinal `κ` and `|b| ≤ κ`, then `P(κ * b)` fails. -/
theorem not_positive_ord_mul_of_predictable {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {b : Ordinal.{u}}
    (hbκ : b.card ≤ κ) (h : Predictable κ b) : ¬ HasPathOrIndepSetOfType (κ.ord * b) := by
  refine not_positive_of_predictable hκ ?_ (h.ord_mul (aleph0_pos.trans_le hκ))
  rw [card_mul, card_ord]
  exact (mul_le_mul' le_rfl hbκ).trans (mul_eq_self hκ).le

end RaylessOrdinals
