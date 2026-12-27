import Interna.ErdosLAux

/-!
# Isomorphisms between decreasing hulls

For a decreasing sequence `H 0 ⊇ H 1 ⊇ …` of subsets of a small well-ordered set `D`, and finitely many elements that belong to all the
sets, there are a number `i` and an order isomorphism of `H i` onto `H (i + 1)` that fixes these elements. If the relation `E` on `D` is given by
the rule `Phi`, and the two sets reflect the rule, then the isomorphism preserves `E`, and it preserves the formulas that the two sets
reflect.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
variable {D : Type} [Cod N D] [Small N D] [LinearOrder D] [IWO N D] {E : D → D → Prop}

/-- `j` maps `H` onto an initial segment, and `j x` is the order type of the part of `H` below `x`. -/
def Col (H : Fn N D Prop) (j : Fn N D D) : Prop :=
  (∀ x y, H x → x < y → j x < j y) ∧ ∀ x z, z < j x → ∃ y, H y ∧ y < x ∧ j y = z

theorem col_ex (b₀ : D) (H : Fn N D Prop) : ∃ j : Fn N D D, Col H j := by
  obtain ⟨j, hj, _, h1, h2⟩ := exists_collapse H.df b₀
  exact ⟨⟨j, hj⟩, h1, h2⟩

/-- Smaller sets have smaller order types. -/
theorem col_le {H H' : Fn N D Prop} {j j' : Fn N D D} (h : Col H j) (h' : Col H' j') (hs : ∀ x, H' x → H x) : ∀ x, j' x ≤ j x := by
  refine IWO.ind (M := N) (p := fun x => j' x ≤ j x) (by fun_prop) fun x ih => ?_
  by_contra hx
  obtain ⟨y, hy, hyx, e⟩ := h'.2 x _ (not_le.1 hx)
  have h1 := (ih y hyx).trans_lt (h.1 y x (hs y hy) hyx)
  rw [e] at h1
  exact lt_irrefl _ h1

/-- A sequence that does not increase is constant from some point on. -/
theorem stab {ρ : Om N → D} (hρ : Df N ρ) (h : ∀ n, ρ (Om.succ n) ≤ ρ n) : ∃ i₀, ∀ i, i₀ ≤ i → ρ i = ρ i₀ := by
  obtain ⟨_, ⟨i₀, rfl⟩, hm⟩ := IWO.min (M := N) (p := fun x => ∃ i, ρ i = x) (by fun_prop) ⟨_, Om.zero, rfl⟩
  exact ⟨i₀, fun i hi => le_antisymm (Om.mono_of_succ (r := fun a b : D => b ≤ a) hρ (by fun_prop) le_refl
    (fun h1 h2 => h2.trans h1) h hi) (hm _ ⟨i, rfl⟩)⟩

theorem stab_list (J : Fn N (Om N) (Fn N D D)) (h : ∀ n x, J (Om.succ n) x ≤ J n x) (l : List D) :
    ∃ i₀, ∀ p ∈ l, ∀ i, i₀ ≤ i → J i p = J i₀ p := by
  induction l with
  | nil => exact ⟨Om.zero, fun p hp => by simp at hp⟩
  | cons q l ih =>
    obtain ⟨i₀, h1⟩ := ih
    obtain ⟨i₁, h2⟩ := stab (ρ := fun n => J n q) (by fun_prop) fun n => h n q
    refine ⟨max i₀ i₁, fun p hp i hi => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (h2 i ((le_max_right _ _).trans hi)).trans (h2 _ (le_max_right _ _)).symm
    · exact (h1 p hp i ((le_max_left _ _).trans hi)).trans (h1 p hp _ (le_max_left _ _)).symm

/-- `π` is an order isomorphism of `H` onto `H'`. -/
structure Shift (H H' : Fn N D Prop) (π : D → D) : Prop where
  df : Df N π
  mem : ∀ x, H x → H' (π x)
  onto : ∀ y, H' y → ∃ x, H x ∧ π x = y
  lt : ∀ x y, H x → H y → (x < y ↔ π x < π y)

theorem exists_shift {H : Om N → Fn N D Prop} (hH : Df N H) (hdec : ∀ n x, H (Om.succ n) x → H n x) {tp : D} (htp : ∀ x, x ≤ tp)
    {l : List D} (hl : ∀ p ∈ l, ∀ n, H n p) (hlt : tp ∈ l) :
    ∃ i, ∃ π : D → D, Shift (H i) (H (Om.succ i)) π ∧ ∀ p ∈ l, π p = p := by
  obtain ⟨J, hJ, hJ'⟩ := choice (M := N) (α := Om N) (β := Fn N D D) (R := fun n j => Col (H n) j) (by unfold Col; fun_prop)
    fun n => col_ex tp (H n)
  obtain ⟨i, hi⟩ := stab_list ⟨J, hJ⟩ (fun n x => col_le (hJ' n) (hJ' (Om.succ n)) (hdec n) x) l
  have hi' : ∀ p ∈ l, J (Om.succ i) p = J i p := fun p hp => hi p hp _ (Om.lt_succ_self i).le
  have h1 := hJ' i
  have h2 := hJ' (Om.succ i)
  have inj : ∀ {n : Om N} {x y : D}, H n x → H n y → J n x = J n y → x = y := fun {n x y} hx hy h => by
    rcases lt_trichotomy x y with h3 | h3 | h3
    · exact absurd h ((hJ' n).1 x y hx h3).ne
    · exact h3
    · exact absurd h ((hJ' n).1 y x hy h3).ne'
  have ltj : ∀ {n : Om N} {x y : D}, H n x → H n y → (x < y ↔ J n x < J n y) := fun {n x y} hx hy =>
    ⟨(hJ' n).1 x y hx, fun h => by
      rcases lt_trichotomy x y with h3 | rfl | h3
      · exact h3
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h ((hJ' n).1 y x hy h3)).elim⟩
  have hle : ∀ {n : Om N} (x : D), H n x → J n x ≤ J n tp := fun {n} x hx => by
    rcases lt_or_eq_of_le (htp x) with h | rfl
    · exact ((hJ' n).1 x tp hx h).le
    · exact le_rfl
  have ht := hi' tp hlt
  obtain ⟨π, hπ, hπ'⟩ := choice (M := N) (α := D) (β := D) (R := fun x y => H i x → H (Om.succ i) y ∧ J (Om.succ i) y = J i x)
    (by fun_prop) fun x => by
      by_cases hx : H i x
      · rcases lt_or_eq_of_le (hle x hx) with h | h
        · rw [← ht] at h
          obtain ⟨y, hy, _, e⟩ := h2.2 tp _ h
          exact ⟨y, fun _ => ⟨hy, e⟩⟩
        · exact ⟨tp, fun _ => ⟨hl tp hlt _, ht.trans h.symm⟩⟩
      · exact ⟨x, fun h => (hx h).elim⟩
  refine ⟨i, π, ⟨hπ, fun x hx => (hπ' x hx).1, fun y hy => ?_, fun x y hx hy => ?_⟩, fun p hp => ?_⟩
  · have h3 : ∃ x, H i x ∧ J i x = J (Om.succ i) y := by
      rcases lt_or_eq_of_le (hle y hy) with h | h
      · rw [ht] at h
        obtain ⟨x, hx, _, e⟩ := h1.2 tp _ h
        exact ⟨x, hx, e⟩
      · exact ⟨tp, hl tp hlt _, ht.symm.trans h.symm⟩
    obtain ⟨x, hx, e⟩ := h3
    exact ⟨x, hx, inj (hπ' x hx).1 hy ((hπ' x hx).2.trans e)⟩
  · rw [ltj hx hy, ltj (hπ' x hx).1 (hπ' y hy).1, (hπ' x hx).2, (hπ' y hy).2]
  · have h3 := hπ' p (hl p hp i)
    exact inj h3.1 (hl p hp _) (h3.2.trans (hi' p hp).symm)

/-! ### What an isomorphism preserves -/

/-- The set `H` reflects the rule. -/
def Reb (E : D → D → Prop) (H : D → Prop) : Prop :=
  ∀ x y, H x → H y → (E x y ↔ x < y ∧ Phi (fun z => H z ∧ z < y) (fun a b => a < b) E x)

theorem tin_map {A B : Type} {U : A → Prop} {U' : B → Prop} {j : A → B} (h : ∀ x, U x → U' (j x)) :
    ∀ {n : ℕ} {v : Tp A n}, v.In U → (v.map j).In U'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨tin_map h hv.1, h _ hv.2⟩

namespace Shift
variable {H H' : Fn N D Prop} {π : D → D} (h : Shift H H' π)
include h

omit [Small N D] [IWO N D] in
theorem inj : ∀ x y, H x → H y → π x = π y → x = y := fun x y hx hy e => by
  rcases lt_trichotomy x y with h3 | h3 | h3
  · exact absurd e ((h.lt x y hx hy).1 h3).ne
  · exact h3
  · exact absurd e ((h.lt y x hy hx).1 h3).ne'

/-- The isomorphism does not decrease. -/
theorem le (hs : ∀ x, H' x → H x) (x : D) (hx : H x) : x ≤ π x := by
  have hπ := h.df
  by_contra hn
  obtain ⟨y, ⟨hy, hy'⟩, hm⟩ := IWO.min (M := N) (p := fun x => H x ∧ π x < x) (by fun_prop) ⟨x, hx, not_le.1 hn⟩
  have h1 := hs _ (h.mem y hy)
  exact absurd (hm (π y) ⟨h1, (h.lt _ _ h1 hy).1 hy'⟩) (not_le.2 hy')

/-- **The isomorphism preserves the relation.** -/
theorem rel (hE : Df N (fun z : D × D => E z.1 z.2)) (r : Reb E H) (r' : Reb E H') : ∀ y, H y → ∀ x, H x → (E x y ↔ E (π x) (π y)) := by
  have hπ := h.df
  refine IWO.ind (M := N) (p := fun y => H y → ∀ x, H x → (E x y ↔ E (π x) (π y))) (by
    have h4 : Df N (fun z : D × D => E z.2 z.1) := hE.comp (f := fun z : D × D => (z.2, z.1)) (by fun_prop)
    have h5 : Df N (fun z : D × D => E (π z.2) (π z.1)) := hE.comp (f := fun z : D × D => (π z.2, π z.1)) (by fun_prop)
    fun_prop) fun y ih hy x hx => ?_
  rw [r x y hx hy, r' _ _ (h.mem x hx) (h.mem y hy), ← h.lt x y hx hy]
  refine and_congr_right fun hxy => ?_
  refine Phi.map (U := fun z => H z ∧ z < y) (U' := fun z => H' z ∧ z < π y) (lt := fun a b => a < b) (lt' := fun a b => a < b)
    (E := E) (E' := E) π (fun z hz => ⟨h.mem z hz.1, (h.lt z y hz.1 hy).1 hz.2⟩) (fun z hz => ?_)
    (fun u w hu hw => h.inj u w hu.1 hw.1) (fun u w hu hw => h.lt u w hu.1 hw.1) (fun u w hu hw => ih w hw.2 hw.1 u hu.1) ⟨hx, hxy⟩
  obtain ⟨w, hw, rfl⟩ := h.onto z hz.1
  exact ⟨w, ⟨hw, (h.lt w y hw hy).2 hz.2⟩, rfl⟩

omit [Small N D] [IWO N D] in
theorem sat_map (he : ∀ y, H y → ∀ x, H x → (E x y ↔ E (π x) (π y))) {n : ℕ} (φ : Fml n) {v : Tp D n} (hv : v.In H) :
    Sat H (fun a b : D => a < b) E v φ ↔ Sat H' (fun a b : D => a < b) E (v.map π) φ :=
  Sat.map π h.mem h.onto h.inj h.lt (fun x y hx hy => he y hy x hx) φ v hv

omit [Small N D] [IWO N D] in
/-- **The isomorphism is elementary for the formulas that the two sets reflect.** -/
theorem el (he : ∀ y, H y → ∀ x, H x → (E x y ↔ E (π x) (π y))) {n : ℕ} {φ : Fml n} (a : Rf (fun a b : D => a < b) E H φ)
    (a' : Rf (fun a b : D => a < b) E H' φ) {v : Tp D n} (hv : v.In H) :
    Sat (fun _ => True) (fun a b : D => a < b) E v φ ↔ Sat (fun _ => True) (fun a b : D => a < b) E (v.map π) φ :=
  (Sat.hull a v hv).symm.trans ((h.sat_map he φ hv).trans (Sat.hull a' _ (tin_map h.mem hv)))

end Shift

/-! ### Formulas without parameters -/

/-- Existential closure. -/
def cl : {n : ℕ} → Fml n → Fml 0
  | 0, φ => φ
  | _ + 1, φ => cl (.ex φ)

omit [Cod N D] [Small N D] [IWO N D] in
theorem rf_cl {H : D → Prop} : ∀ {n : ℕ} (φ : Fml n), Rf (fun a b : D => a < b) E H (cl φ) → Rf (fun a b : D => a < b) E H φ
  | 0, _, h => h
  | _ + 1, φ, h => (rf_cl (.ex φ) h).1

end
end Interna.ErdosL
