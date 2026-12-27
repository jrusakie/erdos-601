import RaylessOrdinals.Guessing

/-!
# Schedules

Let `τ` be regular and let `l i`, `i < τ`, be regular cardinals above `τ⁺⁺`. By club guessing there
are sets `S i` of at most `l i` functions from `τ` to `l i`, fixed in advance, whose members can
exceed any bounds that are computed along a construction of length `τ`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u

namespace Schedule

open Guessing

/-- Two interleaved functions have the same least upper bounds below a point which is closed under
the interleaving function. -/
theorem isLUB_congr {L K : Type u} [LT L] [LinearOrder K] {v w : L → K} {F : L → L}
    (hvw : ∀ y, w y < v (F y)) (hwv : ∀ y, v y < w (F y)) {b : L} (hb : Closed F b) {z : K}
    (h : IsLUB (w '' {ξ | ξ < b}) z) : IsLUB (v '' {ξ | ξ < b}) z := by
  refine ⟨?_, fun x hx => h.2 ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hwv y).le.trans (h.1 ⟨_, hb y hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact (hvw y).le.trans (hx ⟨_, hb y hy, rfl⟩)

/-- For a bounded curve `w` in every coordinate, the least upper bounds of the chosen curves `v`
agree with those of `w` along some member of a guessing family. -/
theorem exists_interleaved {I : Type u} {Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hI : #I < Λ)
    {l : I → Cardinal.{u}} {v w : ∀ i, Ix Λ → Ix (l i)} (hv : ∀ i, StrictMono (v i))
    (hw : ∀ i, StrictMono (w i)) {σ : ∀ i, Ix (l i)} (hvσ : ∀ i, IsLUB (range (v i)) (σ i))
    (hwσ : ∀ i, IsLUB (range (w i)) (σ i)) :
    ∃ F : Ix Λ → Ix Λ, ∀ i y, w i y < v i (F y) ∧ v i y < w i (F y) := by
  have key : ∀ i (f g : Ix Λ → Ix (l i)), StrictMono f → IsLUB (range f) (σ i) →
      IsLUB (range g) (σ i) → ∀ y, ∃ z, f y < g z := fun i f g hf hfσ hgσ y => by
    obtain ⟨y', hy'⟩ := exists_gt hΛ y
    simpa using (lt_isLUB_iff hgσ).1 ((hf hy').trans_le (hfσ.1 ⟨y', rfl⟩))
  choose a ha using fun i => key i _ _ (hw i) (hwσ i) (hvσ i)
  choose b hb using fun i => key i _ _ (hv i) (hvσ i) (hwσ i)
  choose F hF using fun y => exists_ub hΛ hI fun i => max (a i y) (b i y)
  exact ⟨F, fun i y => ⟨(ha i y).trans (hv i ((le_max_left _ _).trans_lt (hF y i))),
    (hb i y).trans (hw i ((le_max_right _ _).trans_lt (hF y i)))⟩⟩

/-- The schedule lemma for a given guessing family on a regular cardinal `Λ`. -/
theorem exists_schedule_of_family {τ Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hτΛ : τ < Λ)
    {D : Set (Ix τ → Ix Λ)} (hD : #D ≤ Λ) (hgap : ∀ t ∈ D, Gaps t)
    (hguess : ∀ F : Ix Λ → Ix Λ, ∃ t ∈ D, ∀ j, Closed F (t j)) (l : Ix τ → Cardinal.{u})
    (hl : ∀ i, (l i).IsRegular) (hlt : ∀ i, Λ < l i) :
    ∃ S : ∀ i, Set (Ix τ → Ix (l i)), (∀ i, #(S i) ≤ l i) ∧
      ∀ B : Ix τ → (∀ i, Ix τ → Ix (l i)) → ∀ i, Ix (l i),
        (∀ j q q', (∀ h k, h < k → k < j → q h k = q' h k) → B j q = B j q') →
        ∃ q : ∀ i, Ix τ → Ix (l i), (∀ i, q i ∈ S i) ∧ ∀ i j, i < j → B j q i < q i j := by
  have hne : ∀ i, Nonempty (Ix (l i)) := fun i => nonempty_ix (hl i)
  have hU : ∀ i (s : Set (Ix (l i))), ∃ z, BddAbove s → IsLUB s z := fun i s => by
    by_cases h : BddAbove s
    · exact (exists_isLUB h).imp fun _ hz _ => hz
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose U hU using hU
  have hv : ∀ i (σ : Ix (l i)), ∃ v : Ix Λ → Ix (l i),
      (∃ w : Ix Λ → Ix (l i), StrictMono w ∧ IsLUB (range w) σ) →
        StrictMono v ∧ IsLUB (range v) σ := fun i σ => by
    by_cases h : ∃ w : Ix Λ → Ix (l i), StrictMono w ∧ IsLUB (range w) σ
    · exact h.imp fun _ hz _ => hz
    · exact ⟨fun _ => σ, fun h' => absurd h' h⟩
  choose v hv using hv
  refine ⟨fun i => range fun p : D × Ix (l i) => fun j => U i (v i p.2 '' {ξ | ξ < p.1.1 j}),
    fun i => ?_, fun B hB => ?_⟩
  · refine mk_range_le.trans ?_
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact (mul_le_mul_left (hD.trans (hlt i).le) _).trans (mul_eq_self (hl i).aleph0_le).le
  -- the matrix computed from the curves below `a` along `t`
  let Q (a : Ix Λ) (t : Ix τ → Ix Λ) (w : Ix Λ → ∀ i, Ix (l i)) (h : Ix τ) (k : Ix τ) : Ix (l h) :=
    U h ((fun ξ => w ξ h) '' {ξ | ξ < a ∧ ξ < t k})
  obtain ⟨w, hw⟩ := exists_recursion (J := Ix Λ) (D := ∀ i, Ix (l i))
    (fun a w d => ∀ i, (∀ ξ < a, w ξ i < d i) ∧ ∀ t ∈ D, ∀ j, B j (Q a t w) i < d i)
    (fun a f g d h hd i => ⟨fun ξ hξ => h ξ hξ ▸ (hd i).1 ξ hξ, fun t ht j => by
      have : Q a t g = Q a t f := by
        funext i k
        exact congrArg (U i) (image_congr fun ξ hξ => by rw [h ξ hξ.1])
      rw [this]
      exact (hd i).2 t ht j⟩)
    fun a w _ => by
      have : ∀ i, ∃ z, (∀ ξ < a, w ξ i < z) ∧ ∀ t ∈ D, ∀ j, B j (Q a t w) i < z := fun i => by
        obtain ⟨x, hx⟩ := exists_ub (hl i) (by rw [mk_ord_toType]; exact hlt i) fun ξ => w ξ i
        obtain ⟨y, hy⟩ := exists_ub (hl i) (X := D × Ix τ) (by
          rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
          exact mul_lt_of_lt (hl i).aleph0_le (hD.trans_lt (hlt i)) (hτΛ.trans (hlt i)))
          fun p => B p.2 (Q a p.1 w) i
        exact ⟨max x y, fun ξ _ => (hx ξ).trans_le (le_max_left _ _),
          fun t ht j => (hy (⟨t, ht⟩, j)).trans_le (le_max_right _ _)⟩
      choose d hd using this
      exact ⟨d, hd⟩
  have hmono : ∀ i, StrictMono fun ξ => w ξ i := fun i ξ ζ h => (hw ζ i).1 ξ h
  have hbdd : ∀ i, BddAbove (range fun ξ => w ξ i) := fun i => by
    obtain ⟨x, hx⟩ := exists_ub (hl i) (by rw [mk_ord_toType]; exact hlt i) fun ξ => w ξ i
    exact ⟨x, by rintro _ ⟨ξ, rfl⟩; exact (hx ξ).le⟩
  choose σ hσ using fun i => exists_isLUB (hbdd i)
  have hvσ := fun i => hv i (σ i) ⟨_, hmono i, hσ i⟩
  obtain ⟨F, hF⟩ := exists_interleaved hΛ (by rwa [mk_ord_toType] : #(Ix τ) < Λ)
    (fun i => (hvσ i).1) hmono (fun i => (hvσ i).2) hσ
  obtain ⟨t, ht, htF⟩ := hguess F
  have hlub : ∀ i j, IsLUB ((fun ξ => w ξ i) '' {ξ | ξ < t j})
      (U i ((fun ξ => w ξ i) '' {ξ | ξ < t j})) := fun i j =>
    hU i _ ((hbdd i).mono (image_subset_range _ _))
  refine ⟨fun i j => U i ((fun ξ => w ξ i) '' {ξ | ξ < t j}), fun i => ⟨(⟨t, ht⟩, σ i), ?_⟩,
    fun i j _ => ?_⟩
  · funext j
    have h := isLUB_congr (fun y => (hF i y).1) (fun y => (hF i y).2) (htF j) (hlub i j)
    exact (hU i _ ⟨_, h.1⟩).unique h
  · obtain ⟨a, haj, ha⟩ := hgap t ht j
    rw [hB j _ (Q a t w) fun h k _ hk => congrArg (U h) (congrArg _ (Set.ext fun ξ =>
      ⟨fun hξ => ⟨lt_of_lt_of_le hξ (ha k hk), hξ⟩, fun hξ => hξ.2⟩))]
    exact ((hw a i).2 t ht j).trans_le ((hlub i j).1 ⟨a, haj, rfl⟩)

/-- Constructions that can always be continued above suitable bounds can be carried out along every
family of sets for which the schedule lemma holds. -/
theorem play_of_schedule {J : Type u} [LinearOrder J] [WellFoundedLT J] {K : J → Type u}
    [∀ i, LT (K i)] [∀ i, Nonempty (K i)] {S : ∀ i, Set (J → K i)}
    (hS : ∀ B : J → (∀ i, J → K i) → ∀ i, K i,
      (∀ j q q', (∀ h k, h < k → k < j → q h k = q' h k) → B j q = B j q') →
      ∃ q : ∀ i, J → K i, (∀ i, q i ∈ S i) ∧ ∀ i j, i < j → B j q i < q i j)
    {D : Type u} [Nonempty D] (P : J → (J → D) → (∀ i, K i) → D → Prop)
    (hcongr : ∀ j f g v w d, (∀ i < j, f i = g i) → (∀ i < j, v i = w i) → P j f v d → P j g w d)
    (step : ∀ j f, (∀ i < j, ∃ v, P i f v (f i)) → ∃ β : ∀ i, K i,
      ∀ v : ∀ i, K i, (∀ i < j, β i < v i) → ∃ d, P j f v d) :
    ∃ q : ∀ i, J → K i, (∀ i, q i ∈ S i) ∧ ∃ f : J → D, ∀ j, P j f (fun i => q i j) (f j) := by
  classical
  -- restrictions to the stages before `j`
  let R (j : J) (f : J → D) : J → D := fun i => if i < j then f i else Classical.arbitrary D
  let R' (j : J) (v : ∀ i, K i) : ∀ i, K i := fun i => if i < j then v i else Classical.arbitrary _
  have hR : ∀ j f, ∀ i < j, R j f i = f i := fun j f i hi => by simp [R, hi]
  have hR' : ∀ j v, ∀ i < j, R' j v i = v i := fun j v i hi => by simp [R', hi]
  have hRc : ∀ j f g, (∀ i < j, f i = g i) → R j f = R j g := fun j f g h => by
    funext i
    by_cases hi : i < j
    · simp [R, hi, h i hi]
    · simp [R, hi]
  have hRc' : ∀ j v w, (∀ i < j, v i = w i) → R' j v = R' j w := fun j v w h => by
    funext i
    by_cases hi : i < j
    · simp [R', hi, h i hi]
    · simp [R', hi]
  have hN : ∀ j f v, ∃ d, (∃ d', P j f v d') → P j f v d := fun j f v => by
    by_cases h : ∃ d', P j f v d'
    · exact h.imp fun _ hd _ => hd
    · exact ⟨Classical.arbitrary D, fun h' => absurd h' h⟩
  choose N hN using hN
  have hβ : ∀ j f, ∃ β : ∀ i, K i, (∀ i < j, ∃ v, P i f v (f i)) →
      ∀ v : ∀ i, K i, (∀ i < j, β i < v i) → ∃ d, P j f v d := fun j f => by
    by_cases h : ∀ i < j, ∃ v, P i f v (f i)
    · exact (step j f h).imp fun _ hd _ => hd
    · exact ⟨fun _ => Classical.arbitrary _, fun h' => absurd h' h⟩
  choose β hβ using hβ
  -- the construction defined by a matrix of answers
  have hg : ∀ q : ∀ i, J → K i, ∃ f : J → D, ∀ j, f j = N j (R j f) (R' j fun i => q i j) :=
    fun q => exists_recursion (fun j f d => d = N j (R j f) (R' j fun i => q i j))
      (fun j f g d h hd => by rw [hd, hRc j f g h]) fun j f _ => ⟨_, rfl⟩
  choose g hg using hg
  have hdep : ∀ j q q', (∀ h k, h < k → k < j → q h k = q' h k) → ∀ i < j, g q i = g q' i := by
    intro j q q' h i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      rw [hg q i, hg q' i, hRc i _ _ fun k hk => ih k hk (hk.trans hi),
        hRc' i _ _ fun k hk => h k i hk hi]
  obtain ⟨q, hqS, hq⟩ := hS (fun j q => β j (R j (g q))) fun j q q' h => by
    rw [hRc j _ _ (hdep j q q' h)]
  refine ⟨q, hqS, g q, fun j => ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    obtain ⟨d, hd⟩ := hβ j (R j (g q)) (fun i hi => ⟨fun h => q h i, by
      rw [hR j _ i hi]
      exact hcongr i _ _ _ _ _ (fun k hk => (hR j _ k (hk.trans hi)).symm) (fun _ _ => rfl)
        (ih i hi)⟩) (fun i => q i j) fun i hi => hq i j hi
    have := hN j (R j (g q)) (R' j fun i => q i j)
      ⟨d, hcongr j _ _ _ _ _ (fun _ _ => rfl) (fun i hi => (hR' j _ i hi).symm) hd⟩
    rw [← hg q j] at this
    exact hcongr j _ _ _ _ _ (hR j _) (hR' j _) this

end Schedule

/-- The schedule lemma (Atharva). There are small sets `S i` of functions from `τ` to `l i`, fixed
in advance, such that for every rule `B` which computes bounds at stage `j` from the entries
`q h k`, `h < k < j`, of a matrix `q` there is a matrix with rows in the sets `S i` which exceeds
all the bounds. -/
theorem exists_schedule {τ : Cardinal.{u}} (hτ : τ.IsRegular) (l : Ix τ → Cardinal.{u})
    (hl : ∀ i, (l i).IsRegular) (hlt : ∀ i, Order.succ (Order.succ τ) < l i) :
    ∃ S : ∀ i, Set (Ix τ → Ix (l i)), (∀ i, #(S i) ≤ l i) ∧
      ∀ B : Ix τ → (∀ i, Ix τ → Ix (l i)) → ∀ i, Ix (l i),
        (∀ j q q', (∀ h k, h < k → k < j → q h k = q' h k) → B j q = B j q') →
        ∃ q : ∀ i, Ix τ → Ix (l i), (∀ i, q i ∈ S i) ∧ ∀ i j, i < j → B j q i < q i j := by
  obtain ⟨D, hD, hgap, hguess⟩ := exists_guessing hτ
  exact Schedule.exists_schedule_of_family
    (isRegular_succ (hτ.aleph0_le.trans (Order.le_succ τ)))
    ((Order.lt_succ τ).trans (Order.lt_succ _)) hD hgap hguess l hl hlt

/-- Transfinite constructions against a schedule. A construction in `τ` stages receives at stage
`j` a vector of answers for the earlier stages, and it is only allowed to prescribe lower bounds for
these answers. If it can always be continued, then it can be carried out in such a way that the
answers given to each stage `i` form a member of `S i`. -/
theorem exists_play {τ : Cardinal.{u}} (hτ : τ.IsRegular) (l : Ix τ → Cardinal.{u})
    (hl : ∀ i, (l i).IsRegular) (hlt : ∀ i, Order.succ (Order.succ τ) < l i) :
    ∃ S : ∀ i, Set (Ix τ → Ix (l i)), (∀ i, #(S i) ≤ l i) ∧
      ∀ (D : Type u) [Nonempty D] (P : Ix τ → (Ix τ → D) → (∀ i, Ix (l i)) → D → Prop),
        (∀ j f g v w d, (∀ i < j, f i = g i) → (∀ i < j, v i = w i) → P j f v d → P j g w d) →
        (∀ j f, (∀ i < j, ∃ v, P i f v (f i)) → ∃ β : ∀ i, Ix (l i),
          ∀ v : ∀ i, Ix (l i), (∀ i < j, β i < v i) → ∃ d, P j f v d) →
        ∃ q : ∀ i, Ix τ → Ix (l i), (∀ i, q i ∈ S i) ∧
          ∃ f : Ix τ → D, ∀ j, P j f (fun i => q i j) (f j) := by
  obtain ⟨S, hS, h⟩ := exists_schedule hτ l hl hlt
  have hne : ∀ i, Nonempty (Ix (l i)) := fun i => Guessing.nonempty_ix (hl i)
  exact ⟨S, hS, fun D _ P hcongr step => Schedule.play_of_schedule h P hcongr step⟩

end RaylessOrdinals
