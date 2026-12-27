import Interna.Base

/-!
# Comparison of subsets of a well-ordered set, and indecomposable tails

All sets are subsets, in the model, of one well-ordered set `V`. The order type of `X` is at most that of `Y` if `Into X Y`.
We prove that order types are comparable and well founded, that a limit type has a nonempty final segment of indecomposable
type, and that each set of limit type contains infinitely many pairwise disjoint sets of the same type.
-/

namespace Interna.Pegar
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {γ : Type} [Cod N γ]

@[fun_prop] theorem Df.into {F G : γ → Fn N V Prop} (hF : Df N F) (hG : Df N G) : Df N (fun c => Into (F c) (G c)) := by
  unfold Into; fun_prop

/-- The elements of `X` below `a`. -/
def lo (X : Fn N V Prop) (a : V) : Fn N V Prop := ⟨fun x => X x ∧ x < a, by fun_prop⟩
/-- The elements of `X` that are not below `a`. -/
def hi (X : Fn N V Prop) (a : V) : Fn N V Prop := ⟨fun x => X x ∧ a ≤ x, by fun_prop⟩

@[fun_prop] theorem Df.lo {F : γ → Fn N V Prop} {f : γ → V} (hF : Df N F) (hf : Df N f) :
    Df N (fun c => lo (F c) (f c)) := by
  unfold Pegar.lo; exact Df.lam (by fun_prop) _
@[fun_prop] theorem Df.hi {F : γ → Fn N V Prop} {f : γ → V} (hF : Df N F) (hf : Df N f) :
    Df N (fun c => hi (F c) (f c)) := by
  unfold Pegar.hi; exact Df.lam (by fun_prop) _
@[fun_prop] theorem Df.lim {F : γ → Fn N V Prop} (hF : Df N F) : Df N (fun c => Lim (F c)) := by
  unfold Lim; fun_prop

omit [Small N V] [IWO N V] in
theorem of_sub {X Y : Fn N V Prop} (h : ∀ x, X x → Y x) : Into X Y := ⟨⟨fun x => x, by fun_prop⟩, h, fun _ _ _ _ h => h⟩

omit [Small N V] [IWO N V] in
theorem refl (X : Fn N V Prop) : Into X X := of_sub fun _ h => h

omit [IWO N V] in
theorem trans {X Y Z : Fn N V Prop} (h : Into X Y) (h' : Into Y Z) : Into X Z := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := h'
  exact ⟨⟨fun x => g (f x), by fun_prop⟩, fun x hx => hg _ (hf x hx),
    fun x y hx hy h => hg' _ _ (hf x hx) (hf y hy) (hf' x y hx hy h)⟩

/-- A set is not mapped into a proper initial segment of itself. -/
theorem not_seg {X : Fn N V Prop} {a : V} (ha : X a) : ¬ Into X (lo X a) := by
  rintro ⟨f, hf, hf'⟩
  have h : ∀ x, X x → x ≤ f x := by
    refine IWO.ind (M := N) (p := fun x => X x → x ≤ f x) (by fun_prop) fun x ih hx => ?_
    by_contra h
    have h := not_le.1 h
    exact absurd (ih (f x) h (hf x hx).1) (not_le.2 (hf' _ _ (hf x hx).1 hx h))
  exact absurd (h a ha) (not_le.2 (hf a ha).2)

/-- Comparability of order types. -/
theorem cmp (X Y : Fn N V Prop) : Into X Y ∨ ∃ a, X a ∧ Into Y (lo X a) := by
  by_cases hne : ∃ x, X x
  swap
  · exact Or.inl (of_sub fun x hx => (hne ⟨x, hx⟩).elim)
  obtain ⟨b₀, -⟩ := hne
  obtain ⟨H, hH, hH'⟩ := choice (M := N) (α := V × Fn N V V) (β := V)
    (R := fun z b => (∃ c, Y c ∧ ∀ x, X x → x < z.1 → z.2 x < c) →
      (Y b ∧ ∀ x, X x → x < z.1 → z.2 x < b) ∧ ∀ c, Y c ∧ (∀ x, X x → x < z.1 → z.2 x < c) → b ≤ c)
    (by fun_prop) (fun z => by
      by_cases h : ∃ c, Y c ∧ ∀ x, X x → x < z.1 → z.2 x < c
      · exact (IWO.min (M := N) (p := fun c => Y c ∧ ∀ x, X x → x < z.1 → z.2 x < c) (by fun_prop) h).imp fun b hb _ => hb
      · exact ⟨b₀, fun h' => (h h').elim⟩)
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := V)).rec_ex b₀ (H := fun a F => H (a, F)) (by fun_prop)
  -- the value at `a` is the least element of `Y` above the previous values, if there is one
  have key : ∀ a, (∃ c, Y c ∧ ∀ x, X x → x < a → f x < c) →
      (Y (f a) ∧ ∀ x, X x → x < a → f x < f a) ∧ ∀ c, Y c ∧ (∀ x, X x → x < a → f x < c) → f a ≤ c := by
    intro a hc
    obtain ⟨hd, e⟩ := h a
    have e2 : ∀ x, x < a → cut (fun a b : V => a < b) b₀ a f x = f x := fun x hx => by unfold cut; simp [hx]
    have e3 : ∀ c, (∀ x, X x → x < a → cut (fun a b : V => a < b) b₀ a f x < c) ↔ ∀ x, X x → x < a → f x < c := fun c =>
      forall_congr' fun x => forall_congr' fun _ => forall_congr' fun hx => by rw [e2 x hx]
    have h1 := hH' (a, ⟨cut (fun a b : V => a < b) b₀ a f, hd⟩)
    have h1 : (∃ c, Y c ∧ ∀ x, X x → x < a → cut (fun a b : V => a < b) b₀ a f x < c) → _ := h1
    simp only [e3, ← e] at h1
    exact h1 hc
  by_cases hall : ∀ a, X a → ∃ c, Y c ∧ ∀ x, X x → x < a → f x < c
  · exact Or.inl ⟨⟨f, hf⟩, fun x hx => (key x (hall x hx)).1.1, fun x y hx hy hxy => (key y (hall y hy)).1.2 x hx hxy⟩
  · push Not at hall
    obtain ⟨a, ⟨ha, ha'⟩, hm⟩ := IWO.min (M := N) (p := fun a => X a ∧ ∀ c, Y c → ∃ x, X x ∧ x < a ∧ c ≤ f x)
      (by fun_prop) hall
    have hlt : ∀ x, X x → x < a → ∃ c, Y c ∧ ∀ x', X x' → x' < x → f x' < c := fun x hx hxa => by
      by_contra hc
      push Not at hc
      exact absurd (hm x ⟨hx, hc⟩) (not_le.2 hxa)
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := V) (β := V)
      (R := fun y x => Y y → (X x ∧ x < a ∧ y ≤ f x) ∧ ∀ x', X x' ∧ x' < a ∧ y ≤ f x' → x ≤ x') (by fun_prop) (fun y => by
        by_cases hy : Y y
        · exact (IWO.min (M := N) (p := fun x => X x ∧ x < a ∧ y ≤ f x) (by fun_prop) (ha' y hy)).imp fun b hb _ => hb
        · exact ⟨b₀, fun h => (hy h).elim⟩)
    refine Or.inr ⟨a, ha, ⟨g, hg⟩, fun y hy => ⟨(hg' y hy).1.1, (hg' y hy).1.2.1⟩, fun y y' hy hy' hyy => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg' y hy
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hg' y' hy'
    have h5 : g y ≤ g y' := h4 _ ⟨k1, k2, hyy.le.trans k3⟩
    refine lt_of_le_of_ne h5 fun e => ?_
    have h6 := (key (g y) (hlt _ h1 h2)).2 y
    have h7 : ¬ f (g y) ≤ y := not_le.2 (hyy.trans_le (by rw [show g y = g y' from e]; exact k3))
    have h8 : ¬ ∀ x, X x → x < g y → f x < y := fun h => h7 (h6 ⟨hy, h⟩)
    push Not at h8
    obtain ⟨x, hx, hxg, hyx⟩ := h8
    exact absurd (h4 x ⟨hx, hxg.trans h2, hyx⟩) (not_le.2 hxg)

/-- The order types are well founded: a nonempty definable class of sets has a member of least order type. -/
theorem exists_min {P : Fn N V Prop → Prop} (hP : Df N P) (h : ∃ X, P X) : ∃ X, P X ∧ ∀ Y, P Y → Into X Y := by
  obtain ⟨X, hX⟩ := h
  by_cases hm : ∀ Y, P Y → Into X Y
  · exact ⟨X, hX, hm⟩
  push Not at hm
  obtain ⟨Y, hY, hY'⟩ := hm
  obtain ⟨a, _, ha⟩ := (cmp X Y).resolve_left hY'
  obtain ⟨b, ⟨Z, hZ, hZb⟩, hb⟩ := IWO.min (M := N) (p := fun a => ∃ Y, P Y ∧ Into Y (lo X a)) (by fun_prop) ⟨a, Y, hY, ha⟩
  refine ⟨Z, hZ, fun T hT => ?_⟩
  by_contra hn
  obtain ⟨c, hc, h1⟩ := (cmp Z T).resolve_left hn
  obtain ⟨f, hf, hf'⟩ := hZb
  refine absurd (hb (f c) ⟨T, hT, trans h1 ⟨f, fun x hx => ⟨(hf x hx.1).1, hf' _ _ hx.1 hc hx.2⟩,
    fun x y hx hy => hf' x y hx.1 hy.1⟩⟩) (not_le.2 (hf c hc).2)

/-! ## Indecomposable final segments -/

/-- `X` is nonempty without last element, and each nonempty final segment of `X` has the order type of `X`. -/
def Tl (X : Fn N V Prop) : Prop := Lim X ∧ ∀ a, X a → Into X (hi X a)

@[fun_prop] theorem Df.tl {F : γ → Fn N V Prop} (hF : Df N F) : Df N (fun c => Tl (F c)) := by
  unfold Tl; fun_prop

/-- The main step of the following theorem. Here `X` is the union of `Y` and `Z`, and the order type of `Y` is at most the
order type of `Z`. -/
theorem tl_step {X Y Z : Fn N V Prop} (hXY : ∀ x, X x → Y x ∨ Z x) (hY : ∀ b, X b → ∃ y, Y y ∧ b ≤ y)
    (hZ : ∀ b, X b → ∃ y, Z y ∧ b ≤ y) (hZi : Ind Z) (hYZ : Into Y Z) : Into X Z := by
  by_contra hn
  obtain ⟨b, hb, f, hf, hf'⟩ := (cmp X Z).resolve_left hn
  rcases hZi.2 ⟨fun z => Y (f z), by fun_prop⟩ with h | h
  · obtain ⟨y, hy, hby⟩ := hY b hb
    refine not_seg hy (trans hYZ (trans h ⟨f, fun x hx => ⟨hx.2, (hf x hx.1).2.trans_le hby⟩, fun x y hx hy => hf' x y hx.1 hy.1⟩))
  · obtain ⟨y, hy, hby⟩ := hZ b hb
    refine not_seg hy (trans h ⟨f, fun x hx => ⟨?_, (hf x hx.1).2.trans_le hby⟩, fun x y hx hy => hf' x y hx.1 hy.1⟩)
    exact (hXY _ (hf x hx.1).1).resolve_left hx.2

/-- If the final segments of `X` have the order type of `X`, then the order type of `X` is indecomposable. -/
theorem ind_of_tl {X : Fn N V Prop} (hX : Tl X) : Ind X := by
  by_contra hn
  obtain ⟨X, ⟨hX, hn⟩, hm⟩ := exists_min (N := N) (P := fun X => Tl X ∧ ¬ Ind X) (by unfold Ind cap sdif; fun_prop) ⟨X, hX, hn⟩
  unfold Ind at hn
  push Not at hn
  obtain ⟨Y, h1, h2⟩ := hn hX.1
  -- final segments of least order type
  have stab : ∀ Y : Fn N V Prop, ∃ a, X a ∧ ∀ b, X b → Into (hi Y a) (hi Y b) := fun Y => by
    obtain ⟨a, ha⟩ := hX.1.1
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := exists_min (N := N) (P := fun Z => ∃ a, X a ∧ Z = hi Y a) (by fun_prop) ⟨_, a, ha, rfl⟩
    exact ⟨a, ha, fun b hb => h _ ⟨b, hb, rfl⟩⟩
  obtain ⟨a, ha, ha'⟩ := stab (cap X Y)
  obtain ⟨b, hb, hb'⟩ := stab (sdif X Y)
  obtain ⟨m, hmX, ham, hbm⟩ : ∃ m, X m ∧ a ≤ m ∧ b ≤ m := by
    rcases le_total a b with h | h
    · exact ⟨b, hb, h, le_rfl⟩
    · exact ⟨a, ha, le_rfl, h⟩
  have hi_mono : ∀ (Y : Fn N V Prop) {a b : V}, a ≤ b → Into (hi Y b) (hi Y a) := fun Y a b h =>
    of_sub fun x hx => ⟨hx.1, h.trans hx.2⟩
  have hsub : ∀ Y : Fn N V Prop, (∀ x, Y x → X x) → ¬ Into X Y → ∀ Z : Fn N V Prop, (∀ x, X x → Y x ∨ Z x) →
      ∀ b, X b → ∃ y, Z y ∧ b ≤ y := fun Y hY hn Z hYZ b hb => by
    by_contra hc
    push Not at hc
    exact hn (trans (hX.2 b hb) (of_sub fun x hx => (hYZ x hx.1).resolve_right fun hz => absurd hx.2 (not_le.2 (hc x hz))))
  -- one of the two parts, above `m`
  have part : ∀ Y Z : Fn N V Prop, (∀ x, Y x → X x) → (∀ x, Z x → X x) → (∀ x, X x → Y x ∨ Z x) →
      ¬ Into X Y → ¬ Into X Z → (∀ b, X b → Into (hi Z m) (hi Z b)) → Into (hi Y m) (hi Z m) → False := by
    intro Y Z hYX hZX hYZ hnY hnZ hZm hle
    have uY : ∀ b, X b → ∃ y, Y y ∧ b ≤ y := hsub Z hZX hnZ Y fun x hx => (hYZ x hx).symm
    have uZ : ∀ b, X b → ∃ y, Z y ∧ b ≤ y := hsub Y hYX hnY Z hYZ
    have up : ∀ T : Fn N V Prop, (∀ b, X b → ∃ y, T y ∧ b ≤ y) → ∀ b, X b → ∃ y, hi T m y ∧ b ≤ y := by
      intro T hT b hb
      rcases le_total b m with h | h
      · obtain ⟨y, hy, hy'⟩ := hT m hmX; exact ⟨y, ⟨hy, hy'⟩, h.trans hy'⟩
      · obtain ⟨y, hy, hy'⟩ := hT b hb; exact ⟨y, ⟨hy, h.trans hy'⟩, hy'⟩
    have hZt : Tl (hi Z m) := by
      refine ⟨⟨(up Z uZ m hmX).imp fun _ h => h.1, fun x hx => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := hX.1.2 x (hZX x hx.1)
        obtain ⟨z, hz, hz'⟩ := up Z uZ y hy
        exact ⟨z, hz, hxy.trans_le hz'⟩
      · exact trans (hZm x (hZX x hx.1)) (of_sub fun y hy => ⟨⟨hy.1, hx.2.trans hy.2⟩, hy.2⟩)
    have hnZ' : ¬ Into X (hi Z m) := fun h => hnZ (trans h (of_sub fun x hx => hx.1))
    have hZi : Ind (hi Z m) := by
      by_contra hc
      exact hnZ' (hm _ ⟨hZt, hc⟩)
    refine hnZ' (trans (hX.2 m hmX) (tl_step (X := hi X m) (Y := hi Y m) (fun x hx => ?_) (fun b hb => up Y uY b hb.1)
      (fun b hb => up Z uZ b hb.1) hZi hle))
    exact (hYZ x hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  have c1 : ∀ x, X x → cap X Y x ∨ sdif X Y x := fun x hx => by
    by_cases h : Y x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hY : ∀ b, X b → Into (hi (cap X Y) m) (hi (cap X Y) b) := fun b hb => trans (hi_mono _ ham) (ha' b hb)
  have hZ : ∀ b, X b → Into (hi (sdif X Y) m) (hi (sdif X Y) b) := fun x hx => trans (hi_mono _ hbm) (hb' x hx)
  rcases cmp (hi (cap X Y) m) (hi (sdif X Y) m) with h | ⟨c, _, h⟩
  · exact part (cap X Y) (sdif X Y) (fun x h => h.1) (fun x h => h.1) c1 h1 h2 hZ h
  · exact part (sdif X Y) (cap X Y) (fun x h => h.1) (fun x h => h.1) (fun x hx => (c1 x hx).symm) h2 h1 hY
      (trans h (of_sub fun x hx => hx.1))

/-- A set of limit type is the sum of an empty or limit part and of an indecomposable part. -/
theorem exists_tail {X : Fn N V Prop} (hX : Lim X) :
    ∃ a, X a ∧ Ind (hi X a) ∧ ((∀ x, X x → a ≤ x) ∨ Lim (lo X a)) := by
  obtain ⟨a₀, ha₀⟩ := hX.1
  obtain ⟨_, ⟨a₁, ha₁, rfl⟩, h⟩ := exists_min (N := N) (P := fun Z => ∃ a, X a ∧ Z = hi X a) (by fun_prop) ⟨_, a₀, ha₀, rfl⟩
  obtain ⟨a, ⟨ha, ha'⟩, hm⟩ := IWO.min (M := N) (p := fun a => X a ∧ ∀ b, X b → Into (hi X a) (hi X b)) (by fun_prop)
    ⟨a₁, ha₁, fun b hb => h _ ⟨b, hb, rfl⟩⟩
  refine ⟨a, ha, ind_of_tl ⟨⟨⟨a, ha, le_rfl⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hX.2 x hx.1
    exact ⟨y, ⟨hy, hx.2.trans hxy.le⟩, hxy⟩
  · exact trans (ha' x hx.1) (of_sub fun y hy => ⟨⟨hy.1, hx.2.trans hy.2⟩, hy.2⟩)
  · by_contra hn
    push Not at hn
    obtain ⟨⟨x, hx, hxa⟩, hl⟩ := hn
    unfold Lim at hl
    push Not at hl
    obtain ⟨c, hc, hc'⟩ := hl ⟨x, hx, hxa⟩
    -- one more element at the beginning does not change the type
    obtain ⟨d, hd, had⟩ := hX.2 a ha
    obtain ⟨g, hg, hg'⟩ := ha' d hd
    refine absurd (hm c ⟨hc.1, fun b hb => trans ?_ (ha' b hb)⟩) (not_le.2 hc.2)
    classical
    refine ⟨⟨fun x => if x < a then a else g x, by fun_prop⟩, fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · change hi X a (if x < a then a else g x)
      split_ifs with h
      · exact ⟨ha, le_rfl⟩
      · have := hg x ⟨hx.1, not_lt.1 h⟩
        exact ⟨this.1, had.le.trans this.2⟩
    · change (if x < a then a else g x) < if y < a then a else g y
      by_cases h : y < a
      · exact absurd (hc' y ⟨hy.1, h⟩) (not_le.2 (hx.2.trans_lt hxy))
      · rw [ite_eq_right h]
        have h1 := hg y ⟨hy.1, not_lt.1 h⟩
        split_ifs with h'
        · exact had.trans_le h1.2
        · exact hg' x y ⟨hx.1, not_lt.1 h'⟩ ⟨hy.1, not_lt.1 h⟩ hxy

end
end Interna.Pegar
