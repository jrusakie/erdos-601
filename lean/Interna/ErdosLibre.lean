import Interna.Base

/-!
# The partition relation gives free sequences

The relation `T → (ω)^{<ω}₂` passes to every well-ordered set `K` of the model that contains a copy of `T`. For an assignment `F` of
sequences to the finite subsets of `K`, a finite set `u` with `n` elements is coloured by the statement `F ({x₁, …, x_p}, k) = x₀`, where
`x₀ < x₁ < …` are the elements of `u`, and `(p, k)` is read off from `n`. Every pair `(p, k)` occurs for some `n > p`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

namespace ErdosLibre

/-! ### Finite sets -/

/-- A set that is mapped injectively into a finite set is finite. -/
theorem fnt_of_inj {α β : Type} [Cod N α] [Cod N β] [Small N β] [hne : Nonempty α] {f : α → β} (hf : Df N f)
    (hi : Function.Injective f) {s : α → Prop} {t : β → Prop} (ht : Fnt N t) (h : ∀ a, s a → t (f a)) : Fnt N s := by
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := β) (β := α) (R := fun b a => (∃ a', f a' = b) → f a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', f a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  exact (ht.image hg).mono fun a ha => ⟨f a, h a ha, (hi (hg' (f a) ⟨a, rfl⟩)).symm⟩

/-- A finite set stays finite when a point is added. -/
theorem fnt_insert {α : Type} [Cod N α] {s t : α → Prop} (h : Fnt N s) (a : α) (ht : ∀ b, t b → s b ∨ b = a) : Fnt N t := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k < n then e k else a, by fun_prop⟩, fun b hb => ?_⟩
  rcases ht b hb with hb | rfl
  · obtain ⟨k, hk, hkb⟩ := he b hb
    refine ⟨k, hk.trans (Om.lt_succ_self n), ?_⟩
    change (if k < n then e k else a) = b
    rw [ite_eq_left hk, hkb]
  · refine ⟨n, Om.lt_succ_self n, ?_⟩
    change (if n < n then e n else b) = b
    rw [ite_eq_right (lt_irrefl n)]

/-- For an empty set `T` the relation holds, because `Fnt` fails for the subsets of the empty type. -/
theorem erd_empty (hT : IsEmpty T) : Erd N T := fun _ =>
  ⟨⟨fun _ => False, by fun_prop⟩, fun ⟨_, e, _⟩ => hT.elim (e Om.zero), fun _ _ _ _ ⟨_, e, _⟩ => hT.elim (e Om.zero)⟩

omit [LinearOrder K] [IWO N K] in
/-- The partition relation passes to larger sets. -/
theorem erd_mono (h : Erd N T) (hne : Nonempty T) {j : T → K} (hj : Df N j) (hi : Function.Injective j) : Erd N K := by
  intro C
  let push : Fn N T Prop → Fn N K Prop := fun X => ⟨fun y => ∃ x, X x ∧ j x = y, by fun_prop⟩
  let pull : Fn N K Prop → Fn N T Prop := fun X => ⟨fun x => X (j x), by fun_prop⟩
  have hpush : Df N push := Df.lam (by fun_prop) _
  obtain ⟨H, hH, hom⟩ := h ⟨fun X => C (push X), by fun_prop⟩
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := K) (β := T) (R := fun b a => (∃ a', j a' = b) → j a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', j a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  have gj : ∀ x, g (j x) = x := fun x => hi (hg' (j x) ⟨x, rfl⟩)
  have pp : ∀ s : Fn N K Prop, (∀ y, s y → push H y) → push (pull s) = s := fun s hs => Fn.ext' fun y => propext
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => by
      obtain ⟨x, _, e⟩ := hs y hy
      exact ⟨x, by change s (j x); rw [e]; exact hy, e⟩⟩
  have sub : ∀ s : Fn N K Prop, (∀ y, s y → push H y) → ∀ x, pull s x → H x := fun s hs x hx => by
    obtain ⟨x', hx', e⟩ := hs (j x) hx
    exact hi e ▸ hx'
  refine ⟨push H, fun hf => hH (fnt_of_inj hj hi hf fun x hx => ⟨x, hx, rfl⟩), fun s t hs ht hsf htf ⟨f, f1, f2, f3⟩ => ?_⟩
  have key : C (push (pull s)) ↔ C (push (pull t)) := by
    refine hom (pull s) (pull t) (sub s hs) (sub t ht) (fnt_of_inj hj hi hsf fun _ h => h) (fnt_of_inj hj hi htf fun _ h => h)
      ⟨⟨fun x => g (f (j x)), by fun_prop⟩, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨x', _, e⟩ := ht _ (f1 (j x) hx)
      change t (j (g (f (j x))))
      rw [← e, gj, e]; exact f1 (j x) hx
    · intro x y hx hy e
      obtain ⟨x', _, ex⟩ := ht _ (f1 (j x) hx)
      obtain ⟨y', _, ey⟩ := ht _ (f1 (j y) hy)
      have e : g (f (j x)) = g (f (j y)) := e
      rw [← ex, ← ey, gj, gj] at e
      exact hi (f2 _ _ hx hy (by rw [← ex, ← ey, e]))
    · intro y hy
      obtain ⟨b, hb, e⟩ := f3 (j y) hy
      obtain ⟨x, _, rfl⟩ := hs b hb
      exact ⟨x, hb, by change g (f (j x)) = y; rw [e, gj]⟩
  rwa [pp s hs, pp t ht] at key

/-! ### Increasing sequences -/

/-- An infinite subset of a well-ordered set contains an increasing sequence. -/
theorem exists_seq (hne : Nonempty K) {H : Fn N K Prop} (hH : ¬ Fnt N H) :
    ∃ z : Fn N (Om N) K, StrictMono z ∧ ∀ n, H (z n) := by
  have h0 : ∃ x, H x := by
    by_contra h
    exact hH ((Fnt.empty (M := N) (α := K)).mono fun x hx => h ⟨x, hx⟩)
  obtain ⟨x₀, hx₀, hm⟩ := (inferInstance : IWO N K).min H.df h0
  obtain ⟨z, hz, -, hz'⟩ := dc (M := N) (α := K) (I := fun _ x => H x ∧ Fnt N (fun y => H y ∧ y ≤ x)) (R := fun _ x y => x < y)
    (by fun_prop) (by fun_prop) (x₀ := x₀)
    ⟨hx₀, fnt_insert (s := fun _ => False) Fnt.empty x₀ fun y hy => Or.inr (le_antisymm hy.2 (hm y hy.1))⟩ (by
      rintro - x ⟨hx, hxf⟩
      have h1 : ∃ y, H y ∧ x < y := by
        by_contra h
        push Not at h
        exact hH (hxf.mono fun y hy => ⟨hy, h y hy⟩)
      obtain ⟨y, ⟨hy, hxy⟩, hm⟩ := (inferInstance : IWO N K).min (p := fun y => H y ∧ x < y) (by fun_prop) h1
      refine ⟨y, ⟨hy, fnt_insert hxf y fun w hw => ?_⟩, hxy⟩
      by_cases h : w ≤ x
      · exact Or.inl ⟨hw.1, h⟩
      · exact Or.inr (le_antisymm hw.2 (hm w ⟨hw.1, not_le.1 h⟩)))
  refine ⟨⟨z, hz⟩, fun n m hnm => ?_, fun n => (hz' n).1.1⟩
  exact (hz' n).2.trans_le (Om.mono_of_succ (r := fun a b : K => a ≤ b) hz (by fun_prop) le_refl le_trans (fun n => (hz' n).2.le)
    (Om.succ_le.2 hnm))

/-- `e` is strictly increasing on the numbers less than `n`. -/
def Inc (n : Om N) (e : Fn N (Om N) K) : Prop := ∀ i j, i < j → j < n → e i < e j

/-- The set of the first `n` terms of `e`. -/
def Ran (n : Om N) (e : Fn N (Om N) K) : Fn N K Prop := ⟨fun x => ∃ i, i < n ∧ e i = x, by fun_prop⟩

omit [Small N K] [LinearOrder K] [IWO N K] in
theorem ran_fnt (n : Om N) (e : Fn N (Om N) K) : Fnt N (Ran n e) := ⟨n, e, fun _ h => h⟩

omit [Small N K] [IWO N K] in
theorem Inc.lt_iff {n : Om N} {e : Fn N (Om N) K} (h : Inc n e) {i j : Om N} (hi : i < n) (hj : j < n) : e i < e j ↔ i < j := by
  refine ⟨fun h1 => ?_, fun h1 => h i j h1 hj⟩
  by_contra h2
  rcases lt_or_eq_of_le (not_lt.1 h2) with h2 | rfl
  · exact lt_asymm h1 (h j i h2 hi)
  · exact lt_irrefl _ h1

omit [Small N K] [IWO N K] in
theorem Inc.inj {n : Om N} {e : Fn N (Om N) K} (h : Inc n e) {i j : Om N} (hi : i < n) (hj : j < n) (he : e i = e j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (h i j h1 hj).ne
  · exact h1
  · exact absurd he (h j i h1 hi).ne'

omit [Small N K] [IWO N K] in
/-- The increasing enumeration of a finite set is unique. -/
theorem Inc.unique {n n' : Om N} {e e' : Fn N (Om N) K} (h : Inc n e) (h' : Inc n' e') (hr : ∀ x, Ran n e x ↔ Ran n' e' x) (i : Om N) :
    (i < n ∨ i < n') → i < n ∧ i < n' ∧ e i = e' i := by
  -- one half of the step
  have half : ∀ {n n' : Om N} {e e' : Fn N (Om N) K}, Inc n e → Inc n' e' → (∀ x, Ran n e x → Ran n' e' x) → ∀ i,
      (∀ j, j < i → j < n' ∧ e j = e' j) → i < n → i < n' ∧ e' i ≤ e i := by
    intro n n' e e' h h' hr i ih hi
    obtain ⟨k, hk, hke⟩ := hr (e i) ⟨i, hi, rfl⟩
    have hik : i ≤ k := by
      by_contra hki
      have hki := not_le.1 hki
      have := (ih k hki).2.trans hke
      exact absurd (h.inj (hki.trans hi) hi this) hki.ne
    refine ⟨hik.trans_lt hk, ?_⟩
    rw [← hke]
    rcases lt_or_eq_of_le hik with h1 | rfl
    · exact (h' i k h1 hk).le
    · exact le_rfl
  refine IWO.ind (M := N) (p := fun i => (i < n ∨ i < n') → i < n ∧ i < n' ∧ e i = e' i) (by fun_prop) (fun i ih hi => ?_) i
  have a1 := half h h' (fun x => (hr x).1) i fun j hj =>
    (ih j hj (hi.imp hj.trans hj.trans)).2
  have a2 := half h' h (fun x => (hr x).2) i fun j hj => by
    have := ih j hj (hi.imp hj.trans hj.trans)
    exact ⟨this.1, this.2.2.symm⟩
  have hn : i < n := hi.elim id fun h => (a2 h).1
  have hn' : i < n' := (a1 hn).1
  exact ⟨hn, hn', le_antisymm (a2 hn').2 (a1 hn).2⟩

omit [IWO N K] in
/-- Two increasing sequences of the same length have ranges of the same size. -/
theorem eqn_ran {n : Om N} {e e' : Fn N (Om N) K} (h : Inc n e) (h' : Inc n e') : Eqn N (Ran n e) (Ran n e') := by
  obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := K) (β := K) (R := fun x y => ∀ i, i < n → e i = x → e' i = y) (by fun_prop)
    fun x => by
      by_cases hx : ∃ i, i < n ∧ e i = x
      · obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨e' i, fun k hk hki => by rw [h.inj hk hi hki]⟩
      · exact ⟨x, fun i hi hix => (hx ⟨i, hi, hix⟩).elim⟩
  refine ⟨⟨f, hf⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi, hf' _ i hi rfl⟩
  · rintro _ _ ⟨i, hi, rfl⟩ ⟨k, hk, rfl⟩ he
    have he : f (e i) = f (e k) := he
    rw [← hf' _ i hi rfl, ← hf' _ k hk rfl] at he
    rw [h'.inj hi hk he]
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨e i, ⟨i, hi, rfl⟩, (hf' _ i hi rfl).symm⟩

omit [Small N K] [IWO N K] in
/-- One more term. -/
theorem extend_one {n : Om N} {e : Fn N (Om N) K} (h : Inc n e) (y : K) (hy : ∀ i, i < n → e i < y) :
    ∃ e' : Fn N (Om N) K, Inc (Om.succ n) e' ∧ (∀ i, i < n → e' i = e i) ∧ e' n = y := by
  classical
  have h1 : ∀ i, i < n → (if i < n then e i else y) = e i := fun i hi => ite_eq_left hi
  have h2 : (if n < n then e n else y) = y := ite_eq_right (lt_irrefl n)
  refine ⟨⟨fun i => if i < n then e i else y, by fun_prop⟩, fun i j hij hj => ?_, h1, h2⟩
  change (if i < n then e i else y) < (if j < n then e j else y)
  rcases lt_or_eq_of_le (Om.lt_succ.1 hj) with hj | rfl
  · rw [h1 i (hij.trans hj), h1 j hj]; exact h i j hij hj
  · rw [h1 i hij, h2]; exact hy i hij

omit [LinearOrder K] [IWO N K] in
/-- A finite set of terms of `z` is contained in a proper initial part of `z`. -/
theorem fnt_bdd {z : Fn N (Om N) K} (s : Fn N K Prop) (hs : Fnt N s) (hsz : ∀ x, s x → ∃ m, x = z m) : ∃ b, ∀ x, s x → ∃ m, m < b ∧ x = z m := by
  refine Fnt.ind (M := N) (Q := fun s : Fn N K Prop => (∀ x, s x → ∃ m, x = z m) → ∃ b, ∀ x, s x → ∃ m, m < b ∧ x = z m) (by fun_prop)
    ?_ ?_ s hs hsz
  · intro s h _; exact ⟨Om.zero, fun x hx => (h x hx).elim⟩
  · intro s t a ih ht hsz
    obtain ⟨b, hb⟩ := ih fun x hx => hsz x ((ht x).2 (Or.inl hx))
    obtain ⟨m, hm⟩ := hsz a ((ht a).2 (Or.inr rfl))
    refine ⟨max b (Om.succ m), fun x hx => ?_⟩
    rcases (ht x).1 hx with hx | rfl
    · obtain ⟨k, hk, hkx⟩ := hb x hx
      exact ⟨k, hk.trans_le (le_max_left _ _), hkx⟩
    · exact ⟨m, (Om.lt_succ_self m).trans_le (le_max_right _ _), hm⟩

section seq
variable {z : Fn N (Om N) K} (hz : StrictMono z)
include hz

/-- A finite set of terms of `z` has an increasing enumeration. -/
theorem exists_enum (s : Fn N K Prop) (hs : Fnt N s) (hsz : ∀ x, s x → ∃ m, x = z m) :
    ∃ (p : Om N) (e : Fn N (Om N) K), Inc p e ∧ ∀ x, s x ↔ ∃ i, i < p ∧ e i = x := by
  obtain ⟨b, hb⟩ := fnt_bdd s hs hsz
  refine Om.ind (M := N) (p := fun b => ∀ s : Fn N K Prop, (∀ x, s x → ∃ m, m < b ∧ x = z m) →
    ∃ (p : Om N) (e : Fn N (Om N) K), Inc p e ∧ ∀ x, s x ↔ ∃ i, i < p ∧ e i = x) (by unfold Inc; fun_prop) ?_ ?_ b s hb
  · intro s hs
    refine ⟨Om.zero, z, fun i j _ hj => (Om.not_lt_zero j hj).elim, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨m, hm, _⟩ := hs x hx
      exact (Om.not_lt_zero m hm).elim
    · rintro ⟨i, hi, _⟩; exact (Om.not_lt_zero i hi).elim
  · intro b ih s hs
    let s' : Fn N K Prop := ⟨fun x => s x ∧ ¬ x = z b, by fun_prop⟩
    have hs' : ∀ x, s' x → ∃ m, m < b ∧ x = z m := fun x hx => by
      obtain ⟨m, hm, rfl⟩ := hs x hx.1
      exact ⟨m, lt_of_le_of_ne (Om.lt_succ.1 hm) fun h => hx.2 (by rw [h]), rfl⟩
    obtain ⟨p, e, he, hr⟩ := ih s' hs'
    by_cases hsb : s (z b)
    · obtain ⟨e', h1, h2, h3⟩ := extend_one he (z b) fun i hi => by
        obtain ⟨m, hm, h⟩ := hs' (e i) ((hr _).2 ⟨i, hi, rfl⟩)
        rw [h]; exact hz hm
      refine ⟨Om.succ p, e', h1, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · by_cases hxb : x = z b
        · exact ⟨p, Om.lt_succ_self p, h3.trans hxb.symm⟩
        · obtain ⟨i, hi, rfl⟩ := (hr x).1 ⟨hx, hxb⟩
          exact ⟨i, hi.trans (Om.lt_succ_self p), h2 i hi⟩
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Om.lt_succ.1 hi) with hi | rfl
        · rw [h2 i hi]; exact ((hr _).2 ⟨i, hi, rfl⟩).1
        · rw [h3]; exact hsb
    · refine ⟨p, e, he, fun x => ⟨fun hx => (hr x).1 ⟨hx, fun h => hsb (h ▸ hx)⟩, fun hx => ((hr x).2 hx).1⟩⟩

/-- An increasing sequence of terms of `z` of length `n` can be prolonged to every greater length. -/
theorem exists_prolong {n : Om N} {e : Fn N (Om N) K} (h : Inc n e) (hez : ∀ i, i < n → ∃ m, e i = z m) {m : Om N} (hnm : n ≤ m) :
    ∃ e' : Fn N (Om N) K, Inc m e' ∧ (∀ i, i < m → ∃ k, e' i = z k) ∧ ∀ i, i < n → e' i = e i := by
  refine Om.ind (M := N) (p := fun m => n ≤ m → ∃ e' : Fn N (Om N) K, Inc m e' ∧ (∀ i, i < m → ∃ k, e' i = z k) ∧ ∀ i, i < n → e' i = e i)
    (by unfold Inc; fun_prop) ?_ ?_ m hnm
  · intro h0
    have h0 := le_antisymm h0 (Om.zero_le n)
    exact ⟨e, h0 ▸ h, h0 ▸ hez, fun _ _ => rfl⟩
  · intro m ih hnm
    rcases lt_or_eq_of_le hnm with hnm | rfl
    · obtain ⟨e', h1, h2, h3⟩ := ih (Om.lt_succ.1 hnm)
      obtain ⟨b, hb⟩ := fnt_bdd (Ran m e') (ran_fnt m e') (by
        rintro _ ⟨i, hi, rfl⟩; exact h2 i hi)
      obtain ⟨e'', k1, k2, k3⟩ := extend_one h1 (z b) fun i hi => by
        obtain ⟨k, hk, h⟩ := hb (e' i) ⟨i, hi, rfl⟩
        rw [h]; exact hz hk
      refine ⟨e'', k1, fun i hi => ?_, fun i hi => ?_⟩
      · rcases lt_or_eq_of_le (Om.lt_succ.1 hi) with hi | rfl
        · rw [k2 i hi]; exact h2 i hi
        · exact ⟨b, k3⟩
      · rw [k2 i (hi.trans_le (Om.lt_succ.1 hnm)), h3 i hi]
    · exact ⟨e, h, hez, fun _ _ => rfl⟩

end seq

omit [Small N K] [LinearOrder K] [IWO N K] in
/-- A sequence with a new first term. -/
theorem exists_cons (x : K) (e : Fn N (Om N) K) : ∃ e' : Fn N (Om N) K, e' Om.zero = x ∧ ∀ i, e' (Om.succ i) = e i := by
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := N) x (F := fun i _ => e i) (by fun_prop)
  exact ⟨⟨g, hg⟩, g0, gs⟩

omit [Small N K] [IWO N K] in
theorem inc_cons {n : Om N} {e e' : Fn N (Om N) K} (h : Inc n e) (hs : ∀ i, e' (Om.succ i) = e i) (h0 : ∀ i, i < n → e' Om.zero < e i) :
    Inc (Om.succ n) e' := by
  intro i j hij hj
  rcases Om.cases j with rfl | ⟨j, rfl⟩
  · exact (Om.not_lt_zero i hij).elim
  have hj : j < n := Om.succ_le.1 (Om.lt_succ.1 hj)
  rw [hs]
  rcases Om.cases i with rfl | ⟨i, rfl⟩
  · exact h0 j hj
  · rw [hs]; exact h i j (Om.succ_le.1 (Om.lt_succ.1 hij)) hj

/-- Each pair of natural numbers is coded by a number that is greater than its first component. -/
theorem exists_code : ∃ v : Om N → Om N × Om N, Df N v ∧ ∀ p k, ∃ n, p < n ∧ v n = (p, k) := by
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := N)
  refine ⟨fun n => z (z n).2, by fun_prop, fun p k => ?_⟩
  obtain ⟨b, hb⟩ := hz' (p, k)
  obtain ⟨a, ha⟩ := ((Fnt.lt_om p).image (f := fun n => (z n).1) (by fun_prop)).exists_not (by fun_prop)
  obtain ⟨n, hn⟩ := hz' (a, b)
  refine ⟨n, ?_, by change z (z n).2 = _; rw [hn]; exact hb⟩
  by_contra h
  exact ha ⟨n, not_lt.1 h, by rw [hn]⟩

theorem succ_lt_succ {i j : Om N} (h : i < j) : Om.succ i < Om.succ j := Om.lt_succ.2 (Om.succ_le.2 h)

/-- Free sequences in a well-ordered set that satisfies the partition relation. -/
theorem free_of_self (h : Erd N K) (hne : Nonempty K) : Free N K := by
  intro F
  obtain ⟨v, hv, hv'⟩ := exists_code (N := N)
  let D : Fn N (Fn N K Prop) Prop := ⟨fun u => ∃ (n : Om N) (e : Fn N (Om N) K) (q : Fn N K Prop), Inc n e ∧ (∀ x, u x ↔ Ran n e x) ∧
    (∀ x, q x ↔ ∃ i, ¬ i = Om.zero ∧ i ≤ (v n).1 ∧ e i = x) ∧ F (q, (v n).2) = e Om.zero, by
      simp only [Inc, Ran]; fun_prop⟩
  -- the colour of a set in terms of its increasing enumeration
  have hD : ∀ {n p k : Om N} {e : Fn N (Om N) K} {q : Fn N K Prop}, Inc n e → p < n → v n = (p, k) →
      (∀ x, q x ↔ ∃ i, ¬ i = Om.zero ∧ i ≤ p ∧ e i = x) → (D (Ran n e) ↔ F (q, k) = e Om.zero) := by
    intro n p k e q he hpn hvn hq
    constructor
    · rintro ⟨n', e', q', he', hr, hq', hF⟩
      have hu := he.unique he' hr
      have hn : n = n' := by
        rcases lt_trichotomy n n' with h | h | h
        · exact absurd (hu n (Or.inr h)).1 (lt_irrefl _)
        · exact h
        · exact absurd (hu n' (Or.inl h)).2.1 (lt_irrefl _)
      subst hn
      rw [hvn] at hq' hF
      have hqq : q = q' := Fn.ext' fun x => propext <| (hq x).trans <| Iff.trans (by
        constructor
        · rintro ⟨i, h0, hi, hx⟩
          exact ⟨i, h0, hi, by rw [← (hu i (Or.inl (hi.trans_lt hpn))).2.2]; exact hx⟩
        · rintro ⟨i, h0, hi, hx⟩
          exact ⟨i, h0, hi, by rw [(hu i (Or.inl (hi.trans_lt hpn))).2.2]; exact hx⟩) (hq' x).symm
      rw [hqq, (hu Om.zero (Or.inl ((Om.zero_le p).trans_lt hpn))).2.2]
      exact hF
    · intro hF
      exact ⟨n, e, q, he, fun _ => Iff.rfl, by rw [hvn]; exact hq, by rw [hvn]; exact hF⟩
  obtain ⟨H, hH, hom⟩ := h D
  obtain ⟨z, hz, hzH⟩ := exists_seq hne hH
  refine ⟨z, hz, fun n s hs hsn k hF => ?_⟩
  -- a set of the colour one
  obtain ⟨p, e, he, hes⟩ := exists_enum hz s hs fun x hx => (hsn x hx).imp fun _ => And.right
  obtain ⟨e₁, e₁0, e₁s⟩ := exists_cons (z n) e
  have he₁ : Inc (Om.succ p) e₁ := inc_cons he e₁s fun i hi => by
    obtain ⟨m, hm, h⟩ := hsn (e i) ((hes _).2 ⟨i, hi, rfl⟩)
    rw [e₁0, h]; exact hz hm
  obtain ⟨m, hpm, hvm⟩ := hv' p k
  obtain ⟨e₂, he₂, he₂z, he₂e⟩ := exists_prolong hz he₁ (fun i hi => by
    rcases Om.cases i with rfl | ⟨i, rfl⟩
    · exact ⟨n, e₁0⟩
    · obtain ⟨m, _, h⟩ := hsn (e i) ((hes _).2 ⟨i, Om.succ_le.1 (Om.lt_succ.1 hi), rfl⟩)
      exact ⟨m, by rw [e₁s, h]⟩) (Om.succ_le.2 hpm)
  have hc : D (Ran m e₂) := by
    refine (hD (q := s) he₂ hpm hvm fun x => ⟨fun hx => ?_, ?_⟩).2 ?_
    · obtain ⟨i, hi, rfl⟩ := (hes x).1 hx
      refine ⟨Om.succ i, Om.succ_ne_zero i, Om.succ_le.2 hi, ?_⟩
      rw [he₂e _ (Om.lt_succ.2 (Om.succ_le.2 hi)), e₁s]
    · rintro ⟨i, h0, hi, rfl⟩
      rcases Om.cases i with rfl | ⟨i, rfl⟩
      · exact (h0 rfl).elim
      · rw [he₂e _ (Om.lt_succ.2 hi), e₁s]
        exact (hes _).2 ⟨i, Om.succ_le.1 hi, rfl⟩
    · rw [he₂e _ (Om.lt_succ.2 (Om.zero_le p)), e₁0]; exact hF
  -- two sets with the same later elements and different first elements
  let y : Fn N (Om N) K := ⟨fun i => z (Om.succ (Om.succ i)), by fun_prop⟩
  let q : Fn N K Prop := ⟨fun x => ∃ i, Om.succ i ≤ p ∧ y i = x, by fun_prop⟩
  have hval : ∀ l : Om N, l < Om.succ (Om.succ Om.zero) → F (q, k) = z l := by
    intro l hl
    obtain ⟨w, w0, ws⟩ := exists_cons (z l) y
    have hw : ∀ n, Inc n w := by
      intro n
      have h1 : Inc (Om.succ n) w := inc_cons (n := n) (e := y)
        (fun i j hij _ => hz (succ_lt_succ (succ_lt_succ hij))) ws fun i _ => by
          rw [w0]
          exact hz (hl.trans_le (Om.succ_le.2 (Om.lt_succ.2 (Om.succ_le.2 (Om.lt_succ.2 (Om.zero_le i))))))
      exact fun i j hij hj => h1 i j hij (hj.trans (Om.lt_succ_self n))
    have hwH : ∀ x, Ran m w x → H x := by
      rintro _ ⟨i, _, rfl⟩
      rcases Om.cases i with rfl | ⟨i, rfl⟩
      · rw [w0]; exact hzH _
      · rw [ws]; exact hzH _
    have h2 : D (Ran m w) := (hom (Ran m e₂) (Ran m w) (by
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨k, hk⟩ := he₂z i hi
      rw [hk]; exact hzH k) hwH (ran_fnt _ _) (ran_fnt _ _) (eqn_ran he₂ (hw m))).1 hc
    refine ((hD (q := q) (hw m) hpm hvm fun x => ⟨?_, ?_⟩).1 h2).trans w0
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Om.succ i, Om.succ_ne_zero i, hi, ws i⟩
    · rintro ⟨i, h0, hi, rfl⟩
      rcases Om.cases i with rfl | ⟨i, rfl⟩
      · exact (h0 rfl).elim
      · exact ⟨i, hi, (ws i).symm⟩
  have h0 := hval Om.zero (Om.lt_succ.2 (Om.zero_le _))
  have h1 := hval (Om.succ Om.zero) (Om.lt_succ_self _)
  exact Om.succ_ne_zero _ (hz.injective (h1.symm.trans h0))

end ErdosLibre

open ErdosLibre

/-- A nonempty set with the partition relation is infinite. The empty set has to be excluded, see `ErdosLibre.erd_empty`. -/
theorem Erd.inf (h : Erd N T) (hT : Nonempty T) : Emb N (Om N) T := by
  obtain ⟨H, hH, -⟩ := h ⟨fun _ => True, by fun_prop⟩
  rcases cmp (Om.wo (M := N)) hT.some with h | ⟨a, g, hg, hg', ha⟩
  · exact h
  · exact (hH (fnt_of_inj hg hg' (Fnt.lt_om a) fun x _ => le_of_lt (Om.lt_def.2 (ha x)))).elim

/-- The partition relation for `T` gives free sequences in the successor cardinal `K` of `T`. -/
theorem free_of_erd (h : Erd N T) (hK : Reg N T K) : Free N K := by
  have hT : Nonempty T := hK.sq.ne
  have hne := hK.ne
  rcases cmp (IWO.wo (M := N) (α := K)) hT.some with h1 | ⟨_, j, hj, hj', _⟩
  · obtain ⟨g, hg, hg'⟩ := h1.surj
    obtain ⟨b, hb⟩ := hK.bdd g hg
    obtain ⟨x, hx⟩ := hg' b
    exact absurd (hb x) (hx ▸ lt_irrefl _)
  · exact free_of_self (erd_mono h hT hj hj') hne

end

end Interna
