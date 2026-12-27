import RaylessOrdinals.DescentAux

/-!
# Club guessing

Shelah's club guessing at a regular cofinality `τ` on `τ⁺⁺`, in the form of a small family of
increasing functions from `τ` to `τ⁺⁺`. A point `x` is closed under `F` if `F y < x` for all
`y < x`. The proof works for all regular `τ < μ < Λ`: a family that fails to guess is corrected
`μ` times, and the corrections of `τ` many points stabilize before `μ`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v

namespace Guessing

/-- Recursion on a well-ordered set with an invariant: data at the stages before `j` that satisfy
`P` can always be continued at `j`. -/
theorem exists_recursion {J : Type u} [LinearOrder J] [WellFoundedLT J] {D : Type v} [Nonempty D]
    (P : J → (J → D) → D → Prop)
    (hcongr : ∀ j f g d, (∀ i < j, f i = g i) → P j f d → P j g d)
    (step : ∀ j f, (∀ i < j, P i f (f i)) → ∃ d, P j f d) : ∃ f : J → D, ∀ j, P j f (f j) := by
  classical
  let ext (j : J) (g : ∀ i, i < j → D) : J → D :=
    fun i => if h : i < j then g i h else Classical.arbitrary D
  let F (j : J) (g : ∀ i, i < j → D) : D :=
    if h : ∃ d, P j (ext j g) d then h.choose else Classical.arbitrary D
  let f : J → D := WellFounded.fix (wellFounded_lt (α := J)) F
  have hf : ∀ j, f j = F j fun i _ => f i := fun j => WellFounded.fix_eq _ F j
  refine ⟨f, fun j => ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he : ∀ i < j, f i = ext j (fun i _ => f i) i := fun i hi => by simp [ext, hi]
    obtain ⟨d, hd⟩ := step j f ih
    have h : ∃ d, P j (ext j fun i _ => f i) d := ⟨d, hcongr j _ _ d he hd⟩
    have hfj : f j = h.choose := by
      rw [hf j]
      exact dite_eq_left h
    rw [hfj]
    exact hcongr j _ _ _ (fun i hi => (he i hi).symm) h.choose_spec

/-- The set of points below an infinite cardinal is nonempty. -/
theorem nonempty_ix {κ : Cardinal.{u}} (hκ : κ.IsRegular) : Nonempty (Ix κ) :=
  mk_ne_zero_iff.1 (by rw [mk_ord_toType]; exact hκ.pos.ne')

/-- Families of fewer than `κ` points of a regular cardinal `κ` have a strict upper bound. -/
theorem exists_ub {κ : Cardinal.{u}} (hκ : κ.IsRegular) {X : Type u} (hX : #X < κ)
    (f : X → Ix κ) : ∃ z, ∀ x, f x < z :=
  (Descent.exists_gt_of_card_lt hκ (mk_range_le.trans_lt hX : #(range f) < κ)).imp
    fun _ h x => h _ ⟨x, rfl⟩

/-- A regular cardinal has no largest point. -/
theorem exists_gt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : Ix κ) : ∃ z, x < z :=
  (exists_ub hκ (X := PUnit) (by simpa using one_lt_aleph0.trans_le hκ.aleph0_le)
    fun _ => x).imp fun _ h => h ⟨⟩

/-- Bounded sets in a well-ordered set have a least upper bound. -/
theorem exists_isLUB {α : Type u} [LinearOrder α] [WellFoundedLT α] {S : Set α}
    (h : BddAbove S) : ∃ z, IsLUB S z :=
  let ⟨z, hz, hm⟩ := (wellFounded_lt (α := α)).has_min _ h
  ⟨z, hz, fun x hx => not_lt.1 (hm x hx)⟩

/-- `x` is closed under `F` if `F` maps the points below `x` below `x`. -/
def Closed {α : Type u} [LT α] (F : α → α) (x : α) : Prop := ∀ y < x, F y < x

/-- `t` is increasing, and every value lies above a strict upper bound of the earlier values. -/
def Gaps {τ Λ : Cardinal.{u}} (t : Ix τ → Ix Λ) : Prop := ∀ j, ∃ a < t j, ∀ k < j, t k ≤ a

/-- The points that are closed under fewer than `Λ` functions are unbounded in `Λ`. -/
theorem exists_closed_gt {Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hunc : ℵ₀ < Λ) {I : Type u}
    (hI : #I < Λ) (F : I → Ix Λ → Ix Λ) (x : Ix Λ) : ∃ z, x < z ∧ ∀ i, Closed (F i) z := by
  have step : ∀ x : Ix Λ, ∃ z, x < z ∧ ∀ i, ∀ y < x, F i y < z := by
    intro x
    have hx : #(Iio x) < Λ := by simpa using mk_Iio_lt x (by simp)
    obtain ⟨z, hz⟩ := exists_ub hΛ (X := I × Iio x)
      (by simpa [mk_prod] using mul_lt_of_lt hΛ.aleph0_le hI hx)
      fun p => F p.1 p.2
    obtain ⟨z', hz'⟩ := exists_gt hΛ (max x z)
    exact ⟨z', (le_max_left _ _).trans_lt hz',
      fun i y hy => (hz (i, ⟨y, hy⟩)).trans ((le_max_right _ _).trans_lt hz')⟩
  choose g hg hgF using step
  let s : ℕ → Ix Λ := fun n => g^[n] x
  have hs : ∀ n, s (n + 1) = g (s n) := fun n => Function.iterate_succ_apply' g n x
  obtain ⟨b, hb⟩ := Descent.exists_gt_of_card_lt hΛ
    ((countable_range s).le_aleph0.trans_lt hunc)
  obtain ⟨z, hz⟩ := exists_isLUB (S := range s) ⟨b, fun y hy => (hb y hy).le⟩
  refine ⟨z, (hg x).trans_le (hz.1 ⟨1, rfl⟩), fun i y hy => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff hz).1 hy
  exact (hgF (s n) i y hn).trans_le (hz.1 ⟨n + 1, hs n⟩)

/-- The floor of `x` in the set of points closed under all functions in `𝓕`. -/
theorem exists_floor {α : Type u} [LinearOrder α] [WellFoundedLT α] (𝓕 : Set (α → α)) (x : α) :
    ∃ z ≤ x, (∀ F ∈ 𝓕, Closed F z) ∧ ∀ c ≤ x, (∀ F ∈ 𝓕, Closed F c) → c ≤ z := by
  obtain ⟨z, hz⟩ := exists_isLUB (S := {c | c ≤ x ∧ ∀ F ∈ 𝓕, Closed F c}) ⟨x, fun _ h => h.1⟩
  refine ⟨z, hz.2 fun _ h => h.1, fun F hF y hy => ?_, fun c hc h => hz.1 ⟨hc, h⟩⟩
  obtain ⟨c, hc, hyc⟩ := (lt_isLUB_iff hz).1 hy
  exact (hc.2 F hF y hyc).trans_le (hz.1 hc)

/-- `d` is the supremum of the strictly increasing sequence `c`. -/
def Ladder {τ Λ : Cardinal.{u}} (c : Ix τ → Ix Λ) (d : Ix Λ) : Prop :=
  StrictMono c ∧ ∀ e, e < d ↔ ∃ j, e < c j

/-- A cofinal sequence of length `τ` in a point of cofinality `τ` can be thinned out to a function
with gaps. -/
theorem exists_gaps {τ Λ : Cardinal.{u}} (hτ : τ.IsRegular) {c b : Ix τ → Ix Λ} {d : Ix Λ}
    (hc : Ladder c d) (hb : ∀ j, b j < d) (hcof : ∀ e < d, ∃ j, e ≤ b j) :
    ∃ m : Ix τ → Ix τ, Gaps fun j => b (m j) := by
  have := nonempty_ix hτ
  refine exists_recursion (fun j m i => ∃ a < b i, ∀ k < j, b (m k) ≤ a) ?_ fun j m _ => ?_
  · rintro j f g i h ⟨a, ha, hk⟩
    exact ⟨a, ha, fun k hkj => h k hkj ▸ hk k hkj⟩
  · choose n hn using fun k => (hc.2 _).1 (hb k)
    obtain ⟨z, hz⟩ := exists_ub hτ (X := Iio j) (by simpa using mk_Iio_lt j (by simp))
      fun k => n (m k)
    obtain ⟨z', hz'⟩ := exists_gt hτ z
    obtain ⟨z'', hz''⟩ := exists_gt hτ z'
    obtain ⟨i, hi⟩ := hcof (c z') ((hc.2 _).2 ⟨z'', hc.1 hz''⟩)
    exact ⟨i, c z, (hc.1 hz').trans_le hi,
      fun k hk => ((hn (m k)).trans (hc.1 (hz ⟨k, hk⟩))).le⟩

/-- Fewer than `Λ` functions have a common ladder of closed points. -/
theorem exists_ladder {τ Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hunc : ℵ₀ < Λ) (hτΛ : τ < Λ)
    {I : Type u} (hI : #I < Λ) (F : I → Ix Λ → Ix Λ) :
    ∃ c : Ix τ → Ix Λ, ∃ d, Ladder c d ∧ ∀ j i, Closed (F i) (c j) := by
  have := nonempty_ix hΛ
  have hT : #(Ix τ) < Λ := by rwa [mk_ord_toType]
  obtain ⟨c, hc⟩ := exists_recursion (J := Ix τ)
    (fun j c z => (∀ k < j, c k < z) ∧ ∀ i, Closed (F i) z)
    (fun j f g z h hz => ⟨fun k hk => h k hk ▸ hz.1 k hk, hz.2⟩) fun j c _ => by
      obtain ⟨x, hx⟩ := exists_ub hΛ hT c
      obtain ⟨z, hz, hzF⟩ := exists_closed_gt hΛ hunc hI F x
      exact ⟨z, fun k _ => (hx k).trans hz, hzF⟩
  obtain ⟨b, hb⟩ := exists_ub hΛ hT c
  obtain ⟨d, hd⟩ := exists_isLUB (S := range c) ⟨b, by rintro _ ⟨j, rfl⟩; exact (hb j).le⟩
  refine ⟨c, d, ⟨fun i j hij => (hc j).1 i hij, fun e => ?_⟩, fun j => (hc j).2⟩
  rw [lt_isLUB_iff hd, exists_range_iff]

/-- There are a choice `a` of ladders and a function `p` such that for every `F` the function `p`
maps some ladder to a cofinal sequence of closed points. -/
theorem exists_correction {τ μ Λ : Cardinal.{u}} (hτ : τ.IsRegular) (hμ : μ.IsRegular)
    (hΛ : Λ.IsRegular) (hτμ : τ < μ) (hμΛ : μ < Λ) (a : Ix Λ → Ix τ → Ix Λ)
    (ha : ∀ d, (∃ c, Ladder (τ := τ) c d) → Ladder (a d) d) :
    ∃ p : Ix Λ → Ix Λ, ∀ F : Ix Λ → Ix Λ, ∃ d, Ladder (a d) d ∧ (∀ j, p (a d j) < d) ∧
      (∀ e < d, ∃ j, e ≤ p (a d j)) ∧ ∀ j, Closed F (p (a d j)) := by
  have hunc : ℵ₀ < Λ := hτ.aleph0_le.trans_lt (hτμ.trans hμΛ)
  have := nonempty_ix hΛ
  by_contra! hno
  choose F hF using hno
  choose fl hle hcl hmax using exists_floor (α := Ix Λ)
  obtain ⟨p, hp⟩ := exists_recursion (J := Ix μ) (D := Ix Λ → Ix Λ)
    (fun i p q => q = fl ((fun j => F (p j)) '' Iio i)) (fun i f g q h hq => by
      rw [hq]
      exact congrArg fl (image_congr fun j hj => by rw [h j hj])) fun i p _ => ⟨_, rfl⟩
  have hclosed : ∀ i j, j < i → ∀ x, Closed (F (p j)) (p i x) := fun i j hj x => by
    rw [hp i]
    exact hcl _ x _ ⟨j, hj, rfl⟩
  have hpx : ∀ i x, p i x ≤ x := fun i x => by rw [hp i]; exact hle _ x
  have hge : ∀ i x c, c ≤ x → (∀ j, Closed (F (p j)) c) → c ≤ p i x := fun i x c hc h => by
    rw [hp i]
    exact hmax _ x c hc (by rintro _ ⟨j, -, rfl⟩; exact h j)
  have hanti : ∀ i j x, i ≤ j → p j x ≤ p i x := fun i j x hij => by
    rw [hp i]
    refine hmax _ x _ (hpx j x) ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hclosed j k (lt_of_lt_of_le hk hij) x
  obtain ⟨c, d, hcd, hc⟩ := exists_ladder hΛ hunc (hτμ.trans hμΛ)
    (by rwa [mk_ord_toType] : #(Ix μ) < Λ) fun i => F (p i)
  have had := ha d ⟨c, hcd⟩
  have hM := nonempty_ix hμ
  have hstab : ∀ x, ∃ i, ∀ j, p i x ≤ p j x := fun x => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (wellFounded_lt (α := Ix Λ)).has_min (range fun i => p i x)
      (range_nonempty _)
    exact ⟨i, fun j => not_lt.1 (hi _ ⟨j, rfl⟩)⟩
  choose s hs using hstab
  obtain ⟨i, hi⟩ := exists_ub hμ (by rwa [mk_ord_toType] : #(Ix τ) < μ) fun j => s (a d j)
  obtain ⟨i', hi'⟩ := exists_gt hμ i
  have hlt : ∀ j, p i (a d j) < d := fun j => by
    obtain ⟨j', hj'⟩ := exists_gt hτ j
    exact (hpx i _).trans_lt ((had.2 _).2 ⟨j', had.1 hj'⟩)
  have hcof : ∀ e < d, ∃ j, e ≤ p i (a d j) := fun e he => by
    obtain ⟨j, hj⟩ := (hcd.2 e).1 he
    obtain ⟨j', hj'⟩ := exists_gt hτ j
    obtain ⟨k, hk⟩ := (had.2 (c j)).1 ((hcd.2 _).2 ⟨j', hcd.1 hj'⟩)
    exact ⟨k, hj.le.trans (hge i _ _ hk.le fun l => hc j l)⟩
  obtain ⟨j, hj⟩ := hF (p i) d had hlt hcof
  refine hj ?_
  rw [((hanti _ _ _ (hi j).le).trans (hs _ i')).antisymm (hanti i i' _ hi'.le)]
  exact hclosed i' i hi' _

/-- Club guessing for regular cardinals `τ < μ < Λ`. -/
theorem exists_family {τ μ Λ : Cardinal.{u}} (hτ : τ.IsRegular) (hμ : μ.IsRegular)
    (hΛ : Λ.IsRegular) (hτμ : τ < μ) (hμΛ : μ < Λ) :
    ∃ D : Set (Ix τ → Ix Λ), #D ≤ Λ ∧ (∀ t ∈ D, Gaps t) ∧
      ∀ F : Ix Λ → Ix Λ, ∃ t ∈ D, ∀ j, Closed F (t j) := by
  have := nonempty_ix hΛ
  have h₁ : ∀ d, ∃ a : Ix τ → Ix Λ, (∃ c, Ladder (τ := τ) c d) → Ladder a d := fun d => by
    by_cases h : ∃ c, Ladder (τ := τ) c d
    · exact h.imp fun _ hc _ => hc
    · exact ⟨fun _ => d, fun h' => absurd h' h⟩
  choose a ha using h₁
  obtain ⟨p, hp⟩ := exists_correction hτ hμ hΛ hτμ hμΛ a ha
  have h₂ : ∀ d, ∃ m : Ix τ → Ix τ, (∃ m' : Ix τ → Ix τ, Gaps fun j => p (a d (m' j))) →
      Gaps fun j => p (a d (m j)) := fun d => by
    by_cases h : ∃ m' : Ix τ → Ix τ, Gaps fun j => p (a d (m' j))
    · exact h.imp fun _ hc _ => hc
    · exact ⟨id, fun h' => absurd h' h⟩
  choose m hm using h₂
  refine ⟨range (fun d j => p (a d (m d j))) ∩ {t | Gaps t}, ?_, fun t ht => ht.2, fun F => ?_⟩
  · exact (mk_le_mk_of_subset inter_subset_left).trans (mk_range_le.trans (mk_ord_toType Λ).le)
  · obtain ⟨d, hd, hlt, hcof, hF⟩ := hp F
    exact ⟨_, ⟨⟨d, rfl⟩, hm d (exists_gaps hτ hd hlt hcof)⟩, fun j => hF _⟩

end Guessing

/-- Club guessing (Shelah). For regular infinite `τ` there is a family of at most `τ⁺⁺` functions
`t : τ → τ⁺⁺`, increasing with gaps, such that for every `F : τ⁺⁺ → τ⁺⁺` some member of the family
takes only values which are closed under `F`. -/
theorem exists_guessing {τ : Cardinal.{u}} (hτ : τ.IsRegular) :
    ∃ D : Set (Ix τ → Ix (Order.succ (Order.succ τ))), #D ≤ Order.succ (Order.succ τ) ∧
      (∀ t ∈ D, ∀ j, ∃ a < t j, ∀ k < j, t k ≤ a) ∧
      ∀ F : Ix (Order.succ (Order.succ τ)) → Ix (Order.succ (Order.succ τ)),
        ∃ t ∈ D, ∀ j, ∀ y < t j, F y < t j :=
  Guessing.exists_family hτ (isRegular_succ hτ.aleph0_le)
    (isRegular_succ (hτ.aleph0_le.trans (Order.le_succ τ))) (Order.lt_succ _) (Order.lt_succ _)

end RaylessOrdinals
