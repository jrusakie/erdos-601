import RaylessOrdinals.Basic

/-!
# Words, states and thin sets

The combinatorial core of the passage from finite set mappings to rayless graphs. Every point of
a set `V` carries a finite set of labels below `κ`. We assign to each point a finite word of pairs
(rank, colour) with strictly decreasing ranks, in such a way that every thin set of words is
avoided by all points that carry a suitable label (`exists_words`).

Words are stored with the newest pair first, so `w` is an initial segment of `v` in the sense of
the paper if and only if `v = t ++ w` for some `t`.
-/

open Set Ordinal Cardinal
open scoped Ordinal Cardinal

namespace RaylessOrdinals

universe u v w

namespace WordCode

/-- A set of fewer than `κ` points below a regular cardinal `κ` has a strict upper bound. -/
theorem exists_strict_bound {κ : Cardinal.{u}} (hκ : κ.IsRegular) {s : Set (Ix κ)} (hs : #s < κ) :
    ∃ c, ∀ x ∈ s, x < c := by
  refine not_isCofinal_iff.mp fun h => ?_
  have := Order.cof_le h
  rw [Ordinal.cof_toType, hκ.cof_ord] at this
  exact this.not_gt hs

/-- Closure points: if `κ` is regular and uncountable, then above every `b` there is a point `β`
such that the points below `β` are closed under countably many given functions. -/
theorem exists_closure_point {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (h : Ix κ → ℕ → Ix κ) (b : Ix κ) :
    ∃ β, b < β ∧ ∀ a < β, ∀ r, h a r < β := by
  have step : ∀ c : Ix κ, ∃ c', c < c' ∧ ∀ a < c, ∀ r, h a r < c' := by
    intro c
    have small : #(Iio c × ℕ) < κ := by
      have hc := Cardinal.mk_Iio_lt c (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rw [Cardinal.mk_ord_toType] at hc
      simpa using Cardinal.mul_lt_of_lt hunc.le hc hunc
    obtain ⟨d, hd⟩ := exists_strict_bound hκ
      (Cardinal.mk_range_le (f := fun p : Iio c × ℕ => h p.1 p.2) |>.trans_lt small)
    have : NoMaxOrder (Ix κ) := Cardinal.noMaxOrder hunc.le
    obtain ⟨c', hc'⟩ := exists_gt (max c d)
    exact ⟨c', (le_max_left _ _).trans_lt hc', fun a ha r =>
      (hd _ ⟨(⟨a, ha⟩, r), rfl⟩).trans ((le_max_right _ _).trans_lt hc')⟩
  choose next lt_next bound using step
  let s : ℕ → Ix κ := fun n => next^[n] b
  have hs : ∀ n, s (n + 1) = next (s n) := fun n => Function.iterate_succ_apply' next n b
  obtain ⟨c, hc⟩ := exists_strict_bound hκ (s := range s)
    ((Cardinal.mk_le_aleph0_iff.mpr (countable_range s).to_subtype).trans_lt hunc)
  obtain ⟨β, hβ, least⟩ := (wellFounded_lt (α := Ix κ)).has_min {c | ∀ n, s n < c}
    ⟨c, fun n => hc _ ⟨n, rfl⟩⟩
  refine ⟨β, hβ 0, fun a ha r => ?_⟩
  have : ¬ ∀ n, s n < a := fun h => least a h ha
  obtain ⟨n, hn⟩ := not_forall.mp this
  have h1 : a < s (n + 1) := by rw [hs]; exact (not_lt.mp hn).trans_lt (lt_next _)
  have h2 : h a r < s (n + 2) := by rw [hs]; exact bound _ _ h1 r
  exact h2.trans (hβ _)

/-- A word is a finite list of pairs (rank, colour), with the newest pair first. -/
abbrev Word (K : Type u) : Type u := List (ℕ × K)

/-- The ranks of a word decrease strictly, from the oldest pair to the newest one. -/
def Desc {K : Type u} (w : Word K) : Prop := w.Pairwise fun a b => a.1 < b.1

/-- The room `2 ^ r - 1` that has to be reserved for `r` further steps. -/
def room (r : ℕ) : ℕ := 2 ^ r - 1

theorem room_succ (r : ℕ) : room (r + 1) = room r + 1 + room r := by
  unfold room
  have := Nat.one_le_two_pow (n := r)
  rw [pow_succ]
  omega

/-- A state consists of a word and a lower bound for the ranks of the later pairs. -/
abbrev State (K : Type u) : Type u := Word K × ℕ

/-- A state is `r`-ready if its word is decreasing and all ranks of its word exceed the lower
bound at least by `room r`. -/
def Ready {K : Type u} (s : State K) (r : ℕ) : Prop :=
  Desc s.1 ∧ ∀ a ∈ s.1, s.2 + room r ≤ a.1

/-- The cone of a state: all decreasing extensions of its word such that the new ranks respect
the lower bound. -/
def cone {K : Type u} (s : State K) : Set (Word K) :=
  {v | Desc v ∧ ∃ t : Word K, v = t ++ s.1 ∧ ∀ a ∈ t, s.2 ≤ a.1}

/-- A set of words is thin if each of its members `v` has a colour `c` such that no member of the
set extends `v` by a first new pair of colour `c`. -/
def Thin {K : Type u} (B : Set (Word K)) : Prop :=
  ∀ v ∈ B, ∃ c : K, ∀ (t : Word K) (d : ℕ), t ++ (d, c) :: v ∉ B

section

variable {K : Type u}

theorem Ready.down {s : State K} {r : ℕ} (h : Ready s (r + 1)) : Ready s r :=
  ⟨h.1, fun a ha => by have := h.2 a ha; rw [room_succ] at this; omega⟩

theorem ready_nil (r : ℕ) : Ready (([], 0) : State K) r :=
  ⟨List.Pairwise.nil, by simp⟩

theorem Ready.mem_cone {s : State K} {r : ℕ} (h : Ready s r) : s.1 ∈ cone s :=
  ⟨h.1, [], rfl, by simp⟩

/-- Thin sets can be avoided: an `(r + 1)`-ready state can be refined to an `r`-ready state whose
cone is disjoint from a given thin set. -/
theorem Thin.exists_refinement {B : Set (Word K)} (thin : Thin B) {s : State K} {r : ℕ}
    (h : Ready s (r + 1)) :
    ∃ s' : State K, Ready s' r ∧ cone s' ⊆ cone s ∧ Disjoint (cone s') B := by
  obtain ⟨w, l⟩ := s
  obtain ⟨dw, far⟩ := h
  simp only at dw far
  rw [room_succ] at far
  by_cases clear : Disjoint (cone (w, l + room r + 1)) B
  · refine ⟨(w, l + room r + 1), ⟨dw, fun a ha => ?_⟩, ?_, clear⟩
    · have := far a ha
      simp only
      omega
    · rintro v ⟨dv, t, eq, ht⟩
      refine ⟨dv, t, eq, fun a ha => ?_⟩
      have := ht a ha
      simp only at this ⊢
      omega
  obtain ⟨y, ⟨dy, t, eq, ht⟩, hy⟩ := Set.not_disjoint_iff.mp clear
  obtain ⟨c, hc⟩ := thin y hy
  simp only at eq ht
  have big : ∀ a ∈ y, l + room r < a.1 := by
    intro a ha
    rw [eq] at ha
    rcases List.mem_append.mp ha with h | h
    · have := ht a h; omega
    · have := far a h; omega
  refine ⟨((l + room r, c) :: y, l), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_cons.mpr ⟨fun a ha => big a ha, dy⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_rfl
    · exact (big a h).le
  · rintro v ⟨dv, u, ev, hu⟩
    refine ⟨dv, u ++ (l + room r, c) :: t, ?_, ?_⟩
    · simp only at ev
      rw [ev, eq]
      simp
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hu a h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · have := ht a h
      simp only
      omega
  · rw [Set.disjoint_left]
    rintro v ⟨_, u, ev, _⟩ hv
    simp only at ev
    exact hc u (l + room r) (ev ▸ hv)

/-- Processing a finite set `F` of rules in the order of their cuts. The states are stratified by
an increasing family `inside`. Rule `j` turns every `(r + 1)`-ready state inside its cut into an
`r`-ready state inside the same cut with a smaller cone, which is disjoint from every set killed
by `j`. After all rules of `F` we have a state whose cone is disjoint from every set killed by some
member of `F`. -/
theorem exists_state_of_rules {J : Type v} {C : Type w} [LinearOrder C]
    (inside : C → Set (State K)) (mono : Monotone inside)
    (init : State K) (start : ∀ r, Ready init r) (cut : J → C)
    (hinit : ∀ j, init ∈ inside (cut j)) (kills : J → Set (Word K) → Prop)
    (rule : ∀ j, ∀ s ∈ inside (cut j), ∀ r, Ready s (r + 1) →
      ∃ s' ∈ inside (cut j), Ready s' r ∧ cone s' ⊆ cone s ∧
        ∀ B, kills j B → Disjoint (cone s') B)
    (F : Finset J) : ∀ r, ∃ s : State K, Ready s r ∧
      (∀ j ∈ F, ∀ B, kills j B → Disjoint (cone s) B) ∧
      (∀ c, (∀ j ∈ F, cut j ≤ c) → init ∈ inside c → s ∈ inside c) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro r
    rcases F.eq_empty_or_nonempty with rfl | hn
    · exact ⟨init, start r, by simp, fun _ _ h => h⟩
    obtain ⟨i, hi, top⟩ := F.exists_max_image cut hn
    obtain ⟨s, rd, avoid, ins⟩ := ih _ (Finset.erase_ssubset hi) (r + 1)
    have hs := ins (cut i) (fun j hj => top j (Finset.mem_erase.mp hj).2) (hinit i)
    obtain ⟨s', hs', rd', sub, kill⟩ := rule i s hs r rd
    refine ⟨s', rd', ?_, fun c hc _ => mono (hc i hi) hs'⟩
    intro j hj B hB
    by_cases h : j = i
    · subst j
      exact kill B hB
    · exact (avoid j (Finset.mem_erase.mpr ⟨h, hj⟩) B hB).mono_left sub

end

variable {κ : Cardinal.{u}}

/-- There are exactly `κ` states with colours below an uncountable cardinal `κ`. -/
theorem mk_state (hunc : ℵ₀ < κ) : #(State (Ix κ)) = κ := by
  have hne : Nonempty (Ix κ) := Cardinal.mk_ne_zero_iff.mp
    (by rw [Cardinal.mk_ord_toType]; exact (aleph0_pos.trans hunc).ne')
  have hinf : Infinite (Ix κ) := Cardinal.infinite_iff.mpr
    (by rw [Cardinal.mk_ord_toType]; exact hunc.le)
  have pairs : #(ℕ × Ix κ) = κ := by
    simpa using Cardinal.aleph0_mul_eq hunc.le
  have words : #(Word (Ix κ)) = κ := (Cardinal.mk_list_eq_mk _).trans pairs
  rw [Cardinal.mk_prod, words]
  simpa using Cardinal.mul_aleph0_eq hunc.le

/-- If `κ ^ x ≤ κ` for `x < κ`, then for each `β` below `κ` all functions from `Iio β × ℕ` to `κ`
can be listed by indices below `κ`. -/
theorem exists_table (hunc : ℵ₀ < κ) (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) (β : Ix κ) :
    ∃ table : Ix κ → (Iio β × ℕ → Ix κ), Function.Surjective table := by
  have small : #(Iio β × ℕ) < κ := by
    have h := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at h
    simpa using Cardinal.mul_lt_of_lt hunc.le h hunc
  have le : #(Iio β × ℕ → Ix κ) ≤ #(Ix κ) := by
    rw [← Cardinal.power_def, Cardinal.mk_ord_toType]
    exact hpow _ small
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
  have : Nonempty (Iio β × ℕ → Ix κ) := ⟨fun _ => β⟩
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

/-- The words of the vertices. Let `κ` be regular and uncountable with `κ ^ x ≤ κ` for `x < κ`, and
let `F` assign a finite set of labels below `κ` to every point of `V`. There are decreasing words
`w x` such that for every thin set `B` there is a label `i` with `w x ∉ B` whenever `i ∈ F x`. -/
theorem exists_words {V : Type v} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    (hpow : ∀ x : Cardinal.{u}, x < κ → κ ^ x ≤ κ) (F : V → Finset (Ix κ)) :
    ∃ w : V → Word (Ix κ), (∀ x, Desc (w x)) ∧
      ∀ B, Thin B → ∃ i : Ix κ, ∀ x, i ∈ F x → w x ∉ B := by
  classical
  have : NoMaxOrder (Ix κ) := Cardinal.noMaxOrder hunc.le
  -- an enumeration of all states and an enumeration of all pairs of indices
  obtain ⟨num⟩ := Cardinal.eq.mp ((mk_state hunc).trans (Cardinal.mk_ord_toType κ).symm)
  obtain ⟨dup⟩ : Nonempty (Ix κ ≃ Ix κ × Ix κ) := Cardinal.eq.mp (by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.mul_eq_self hunc.le])
  let init : State (Ix κ) := ([], 0)
  obtain ⟨base, hbase⟩ := exists_gt (num init)
  choose table cover using exists_table hunc hpow
  let inside (c : Ix κ) : Set (State (Ix κ)) := {s | num s < c}
  let cut (j : Ix κ) : Ix κ := max base (dup j).1
  -- the state proposed by rule `j` at the state `s` if `r` steps are left afterwards
  let ans (j : Ix κ) (s : State (Ix κ)) (r : ℕ) : State (Ix κ) :=
    if h : num s < (dup j).1 then num.symm (table (dup j).1 (dup j).2 (⟨num s, h⟩, r)) else s
  let legal (j : Ix κ) (s : State (Ix κ)) (r : ℕ) : Prop :=
    num (ans j s r) < cut j ∧ Ready (ans j s r) r ∧ cone (ans j s r) ⊆ cone s
  let kills (j : Ix κ) (B : Set (Word (Ix κ))) : Prop :=
    ∀ s, num s < cut j → ∀ r, Ready s (r + 1) → legal j s r ∧ Disjoint (cone (ans j s r)) B
  have run := exists_state_of_rules inside (fun a b le s hs => lt_of_lt_of_le hs le) init
    ready_nil cut (fun j => hbase.trans_le (le_max_left _ _)) kills (by
      intro j s hs r rd
      by_cases l : legal j s r
      · exact ⟨ans j s r, l.1, l.2.1, l.2.2, fun B hB => (hB s hs r rd).2⟩
      · exact ⟨s, hs, rd.down, subset_rfl, fun B hB => (l (hB s hs r rd).1).elim⟩)
  choose st rd avoid _ using fun x => run (F x) 0
  refine ⟨fun x => (st x).1, fun x => (rd x).1, fun B thin => ?_⟩
  -- a refinement function for `B`
  have ex : ∀ (s : State (Ix κ)) (r : ℕ), ∃ s' : State (Ix κ), Ready s (r + 1) →
      Ready s' r ∧ cone s' ⊆ cone s ∧ Disjoint (cone s') B := by
    intro s r
    by_cases h : Ready s (r + 1)
    · obtain ⟨s', h'⟩ := thin.exists_refinement h
      exact ⟨s', fun _ => h'⟩
    · exact ⟨s, fun k => (h k).elim⟩
  choose rho hrho using ex
  -- a cut closed under this function, and the rule which consists of its restriction
  obtain ⟨β, hβ, closed⟩ :=
    exists_closure_point hκ hunc (fun a r => num (rho (num.symm a) r)) base
  obtain ⟨a, ha⟩ := cover β (fun p => num (rho (num.symm p.1) p.2))
  let i := dup.symm (β, a)
  have cut_i : cut i = β := by simp [cut, i, hβ.le]
  have value : ∀ s, num s < β → ∀ r, ans i s r = rho s r := by
    intro s hs r
    have h : num s < (dup i).1 := by simpa [i] using hs
    have lookup : ∀ q : Ix κ × Ix κ, q = (β, a) → ∀ h : num s < q.1,
        table q.1 q.2 (⟨num s, h⟩, r) = num (rho s r) := by
      rintro q rfl h
      simpa using congrFun ha (⟨num s, h⟩, r)
    have eq : ans i s r = num.symm (table (dup i).1 (dup i).2 (⟨num s, h⟩, r)) :=
      dite_eq_left h
    rw [eq, lookup (dup i) (by simp [i]) h, Equiv.symm_apply_apply]
  have kill : kills i B := by
    intro s hs r rdy
    rw [cut_i] at hs
    obtain ⟨p, q, d⟩ := hrho s r rdy
    have small : num (rho s r) < β := by simpa using closed (num s) hs r
    simp only [legal, value s hs r, cut_i]
    exact ⟨⟨small, p, q⟩, d⟩
  exact ⟨i, fun x hx mem => Set.disjoint_left.mp (avoid x i hx B kill) (rd x).mem_cone mem⟩

end WordCode

end RaylessOrdinals
