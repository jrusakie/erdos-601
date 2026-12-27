import Interna.Minimo

/-!
# The hull of a pair of indices

Let `i ≤ i'` be two indices of hulls at `ξ`. The collapse of the larger hull maps the smaller hull onto the hull `K0 i i'` of the level `co (hi i') ξ`.
The set `K1 i i'` is the corresponding hull at the captured level `j (co (hi i') ξ)`. This file contains the elementary facts about these sets, their
collapses, and a map `s (i, i')` of the model which is the inverse of the collapse of `K1 i i'`, for all pairs of indices.
-/

namespace Interna.Sistema
open Puente OAI.PartitionConsistency Interna

/-! ## Finite sets -/

section
variable {N : Type} [SetModel N] {α : Type} [Cod N α]

theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun x => s x ∨ x = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro x (hx | rfl)
  · obtain ⟨k, hk, hkx⟩ := he x hx
    exact ⟨k, hk.trans (Om.lt_succ_self n), (ite_eq_right hk.ne).trans hkx⟩
  · exact ⟨n, Om.lt_succ_self n, ite_eq_left rfl⟩

/-- The union of two finite sets is finite. -/
theorem fnt_union [Small N α] {s t : Fn N α Prop} (hs : Fnt N s) (ht : Fnt N t) : Fnt N (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun t => Fnt N (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ t ht
  · intro t h; exact hs.mono fun x hx => hx.resolve_right (h x)
  · intro t t' a ih h
    refine (fnt_insert ih a).mono fun x hx => ?_
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · rcases (h x).1 hx with hx | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx

end

theorem Tp.map_map {A B C : Type} (f : A → B) (g : B → C) : ∀ {n : ℕ} (v : Tp A n), (v.map f).map g = v.map (fun x => g (f x))
  | 0, _ => rfl
  | _ + 1, v => Prod.ext (Tp.map_map f g v.1) rfl

theorem Tp.map_id_of {A : Type} {U : A → Prop} {f : A → A} (hf : ∀ x, U x → f x = x) : ∀ {n : ℕ} {v : Tp A n}, v.In U → v.map f = v
  | 0, _, _ => rfl
  | _ + 1, _, hv => Prod.ext (Tp.map_id_of hf hv.1) (hf _ hv.2)

theorem Tp.In.map {A B : Type} {U : A → Prop} {V : B → Prop} {f : A → B} (hf : ∀ x, U x → V (f x)) :
    ∀ {n : ℕ} {v : Tp A n}, v.In U → (v.map f).In V
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨Tp.In.map hf hv.1, hf _ hv.2⟩

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}
  {co : Fn N T Prop → T → T}

/-! ## Collapses -/

omit [IWO N T] in
theorem Col.inj (h : Col N co) {H : Fn N T Prop} {x y : T} (hx : H x) (hy : H y) (e : co H x = co H y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd e (h.lt H x y hx h1).ne
  · exact h1
  · exact absurd e (h.lt H y x hy h1).ne'

theorem Col.lt_of (h : Col N co) {H : Fn N T Prop} {x y : T} (e : co H x < co H y) : x < y :=
  not_le.1 fun h1 => absurd (h.mono H h1) (not_le.2 e)

/-! ## The hulls with an index -/

theorem df_hlF (h : Mar N E Λ m co) (k : ℕ) : Df N (fun z : (T × T) × Fn N T Prop => h.hl k z.1.1 z.1.2 z.2) :=
  Df.lam (h := fun (z : (T × T) × Fn N T Prop) x => Hl N E Λ m k z.1.1 z.1.2 z.2 x) (df_hl h.jer.df Λ m k) _

variable (h : Mar N E Λ m co) (k : ℕ) {τ ξ : T}

theorem df_hi : Df N (fun i : Ix N τ ξ => h.hi k i) :=
  (df_hlF h k).comp (f := fun i : Ix N τ ξ => ((ξ, i.1.1), i.1.2)) (by fun_prop)

omit [IWO N T] in
include h in
theorem df_co {γ : Type} [Cod N γ] {H : γ → Fn N T Prop} {x : γ → T} (hH : Df N H) (hx : Df N x) : Df N (fun c => co (H c) (x c)) :=
  h.col.df.comp (f := fun c => (H c, x c)) (hH.pair hx)

variable {k}

theorem hi_lt {i : Ix N τ ξ} {x : T} (hx : h.hi k i x) : x < ξ := Hl.lt hx

theorem hi_cer (i : Ix N τ ξ) : Cer E Λ m k ξ (h.hi k i) := Hl.cer h.jer.df

theorem hi_sub {i i' : Ix N τ ξ} (hi : Ix.le i i') {x : T} (hx : h.hi k i x) : h.hi k i' x := Hl.mono h.jer.df hi.1 hi.2 hx

theorem hi_ini (hτ : τ ≤ ξ) {i : Ix N τ ξ} {x : T} (hx : x < i.1.1) : h.hi k i x := Hl.gen (hx.trans (i.2.1.trans_le hτ)) (Or.inl hx)

theorem hi_gen {i : Ix N τ ξ} {x : T} (hx : i.1.2 x) : h.hi k i x := Hl.gen (i.2.2.2 x hx) (Or.inr hx)

theorem dl_le (hτ : τ ≤ ξ) {i i' : Ix N τ ξ} (hi : Ix.le i i') : i.1.1 ≤ co (h.hi k i') ξ := by
  have h1 : co (h.hi k i') i.1.1 = i.1.1 := h.col.ini _ (δ := i.1.1) (fun z hz => hi_sub h hi (hi_ini h hτ hz)) le_rfl
  rw [← h1]
  exact h.col.mono _ (i.2.1.le.trans hτ)

/-! ## The image of the smaller hull -/

variable (k)

/-- The images of the generators of the hull with the index `i` under the collapse of the hull with the index `i'`. -/
def g0 (i i' : Ix N τ ξ) : Fn N T Prop :=
  ⟨fun y => ∃ x, i.1.2 x ∧ y = co (h.hi k i') x, Df.ex (p := fun y x => i.1.2 x ∧ y = co (h.hi k i') x)
    (Df.and (by fun_prop) (Df.eq (by fun_prop) (df_co h (by fun_prop) (by fun_prop))))⟩

theorem df_g0 : Df N (fun p : Ix N τ ξ × Ix N τ ξ => g0 h k p.1 p.2) := by
  refine Df.lam (h := fun (p : Ix N τ ξ × Ix N τ ξ) y => ∃ x, p.1.1.2 x ∧ y = co (h.hi k p.2) x) ?_ _
  refine Df.ex (p := fun (z : (Ix N τ ξ × Ix N τ ξ) × T) x => z.1.1.1.2 x ∧ z.2 = co (h.hi k z.1.2) x) (Df.and (by fun_prop) (Df.eq (by fun_prop) ?_))
  exact df_co h ((df_hi h k).comp (f := fun z : ((Ix N τ ξ × Ix N τ ξ) × T) × T => z.1.1.2) (by fun_prop)) (by fun_prop)

/-- The image of the smaller hull under the collapse of the larger one, as a hull. -/
def K0 (i i' : Ix N τ ξ) : Fn N T Prop := h.hl k (co (h.hi k i') ξ) i.1.1 (g0 h k i i')

variable {k}

section
variable (hτ : τ ≤ ξ) {i i' : Ix N τ ξ} (hi : Ix.le i i')
include hi

omit hi in
theorem g0_fnt : Fnt N (g0 h k i i') :=
  i.2.2.1.image (f := co (h.hi k i')) (df_co h (by fun_prop) (by fun_prop))

theorem g0_lt {x : T} (hx : g0 h k i i' x) : x < co (h.hi k i') ξ := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact h.col.lt _ _ _ (hi_sub h hi (hi_gen h hu)) (i.2.2.2 u hu)

include hτ

theorem K0_iff {x : T} (hx : h.hi k i' x) : h.hi k i x ↔ K0 h k i i' (co (h.hi k i') x) :=
  collapse_hl h (H := h.hi k i') (fun _ hx => hi_lt h hx) (hi_cer h i') (δ := i.1.1) (a := i.1.2) (a' := g0 h k i i')
    (fun _ hz => hi_sub h hi (hi_ini h hτ hz)) (i.2.1.le.trans hτ) (fun _ hz => hi_sub h hi (hi_gen h hz)) (fun _ => Iff.rfl) hx

theorem K0_im : IsIm (co (h.hi k i')) (h.hi k i) (K0 h k i i') := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, _, rfl⟩ := h.col.sur _ _ _ (Hl.lt hy)
    exact ⟨x, (K0_iff h hτ hi hx).2 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (K0_iff h hτ hi (hi_sub h hi hx)).1 hx

theorem co_K0 {x : T} (hx : h.hi k i' x) : co (K0 h k i i') (co (h.hi k i') x) = co (h.hi k i) x :=
  h.col.comp (fun _ hx => hi_sub h hi hx) (K0_im h hτ hi) (Or.inl hx)

theorem co_K0_top : co (K0 h k i i') (co (h.hi k i') ξ) = co (h.hi k i) ξ :=
  h.col.comp (fun _ hx => hi_sub h hi hx) (K0_im h hτ hi) (Or.inr fun _ hz => hi_lt h hz)

end

/-! ## The captured hull -/

section
variable (k) {j : T → T} (hd : Df N j)

/-- The images of the generators under `j`. -/
def g1 (i i' : Ix N τ ξ) : Fn N T Prop := ⟨fun y => ∃ x, g0 h k i i' x ∧ y = j x, by fun_prop⟩

/-- The captured hull. -/
def K1 (i i' : Ix N τ ξ) : Fn N T Prop := h.hl k (j (co (h.hi k i') ξ)) (j i.1.1) (g1 h k hd i i')

theorem df_g1 : Df N (fun p : Ix N τ ξ × Ix N τ ξ => g1 h k hd p.1 p.2) := by
  have h0 := df_g0 h k (τ := τ) (ξ := ξ)
  exact Df.lam (h := fun (p : Ix N τ ξ × Ix N τ ξ) y => ∃ x, g0 h k p.1 p.2 x ∧ y = j x) (by fun_prop) _

theorem df_K1 : Df N (fun p : Ix N τ ξ × Ix N τ ξ => K1 h k hd p.1 p.2) := by
  have h2 : Df N (fun p : Ix N τ ξ × Ix N τ ξ => co (h.hi k p.2) ξ) :=
    df_co h ((df_hi h k).comp (f := fun p : Ix N τ ξ × Ix N τ ξ => p.2) (by fun_prop)) (by fun_prop)
  exact (df_hlF h k).comp (f := fun p : Ix N τ ξ × Ix N τ ξ => ((j (co (h.hi k p.2) ξ), j p.1.1.1), g1 h k hd p.1 p.2))
    (((hd.comp h2).pair (by fun_prop)).pair (df_g1 h k hd))

variable {k}

theorem K1_lt {i i' : Ix N τ ξ} {x : T} (hx : K1 h k hd i i' x) : x < j (co (h.hi k i') ξ) := Hl.lt hx

theorem K1_cer (i i' : Ix N τ ξ) : Cer E Λ m k (j (co (h.hi k i') ξ)) (K1 h k hd i i') := Hl.cer h.jer.df

end

section
variable (hk : k ≤ m) {θ : T} {j : T → T} (hj : Cap h θ τ j) (hτ : τ ≤ ξ) (hC : Chi h k τ ξ) {i i' : Ix N τ ξ} (hi : Ix.le i i')
include hj

theorem j_le {x y : T} (hxy : x ≤ y) (hy : y < τ) : j x ≤ j y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (hj.lt x y hxy hy).le

include hC hτ hi

theorem jdl_le : j i.1.1 ≤ j (co (h.hi k i') ξ) := j_le h hj (dl_le h hτ hi) (hC i')

include hk

theorem K1_iff {x : T} (hx : x < co (h.hi k i') ξ) : K0 h k i i' x ↔ K1 h k hj.df i i' (j x) :=
  hj.hul k hk (co (h.hi k i') ξ) i.1.1 (g0 h k i i') (g1 h k hj.df i i') (hC i') (dl_le h hτ hi) (g0_fnt h) (fun _ hx => g0_lt h hi hx)
    (fun _ => Iff.rfl) x hx

theorem co_K1 {x : T} (hx : x ≤ co (h.hi k i') ξ) : co (K1 h k hj.df i i') (j x) = j (co (K0 h k i i') x) :=
  hj.col k hk (co (h.hi k i') ξ) i.1.1 (g0 h k i i') (g1 h k hj.df i i') (hC i') (dl_le h hτ hi) (g0_fnt h) (fun _ hx => g0_lt h hi hx)
    (fun _ => Iff.rfl) x hx

/-- The order type of the captured hull is the image of the order type of the smaller hull. -/
theorem K1_top : co (K1 h k hj.df i i') (j (co (h.hi k i') ξ)) = j (co (h.hi k i) ξ) := by
  rw [co_K1 h hk hj hτ hC hi le_rfl, co_K0_top h hτ hi]

/-- The collapse of the captured hull on the images of the elements of the larger hull. -/
theorem K1_co {x : T} (hx : h.hi k i' x) : co (K1 h k hj.df i i') (j (co (h.hi k i') x)) = j (co (h.hi k i) x) := by
  rw [co_K1 h hk hj hτ hC hi (h.col.mono _ (hi_lt h hx).le), co_K0 h hτ hi hx]

/-- The captured hull contains the images of the elements of the smaller hull. -/
theorem K1_mem {x : T} (hx : h.hi k i' x) : h.hi k i x ↔ K1 h k hj.df i i' (j (co (h.hi k i') x)) :=
  (K0_iff h hτ hi hx).trans (K1_iff h hk hj hτ hC hi (h.col.lt _ _ _ hx (hi_lt h hx)))

end

/-! ## The inverse of the collapse -/

/-- For all pairs of indices, `s (i, i')` is the inverse of the collapse of the captured hull. -/
def Inv {j : T → T} (hd : Df N j) (k : ℕ) (s : Ix N τ ξ × Ix N τ ξ → T → T) : Prop :=
  ∀ i i', Ix.le i i' → ∀ t, t < j (co (h.hi k i) ξ) → K1 h k hd i i' (s (i, i') t) ∧ co (K1 h k hd i i') (s (i, i') t) = t

theorem exists_inv (hk : k ≤ m) {θ : T} {j : T → T} (hj : Cap h θ τ j) (hτ : τ ≤ ξ) (hC : Chi h k τ ξ) :
    ∃ s : Ix N τ ξ × Ix N τ ξ → T → T, Df N (fun z : (Ix N τ ξ × Ix N τ ξ) × T => s z.1 z.2) ∧ Inv h hj.df k s := by
  have h1 := df_K1 h k hj.df (τ := τ) (ξ := ξ)
  have h2 : Df N (fun z : ((Ix N τ ξ × Ix N τ ξ) × T) × T => K1 h k hj.df z.1.1.1 z.1.1.2) :=
    h1.comp (f := fun z : ((Ix N τ ξ × Ix N τ ξ) × T) × T => z.1.1) (by fun_prop)
  have h3 : Df N (fun z : ((Ix N τ ξ × Ix N τ ξ) × T) × T => co (K1 h k hj.df z.1.1.1 z.1.1.2) z.2) := df_co h h2 (by fun_prop)
  obtain ⟨f, hf, hf'⟩ := exists_least_fun (M := N) (T := T) (γ := (Ix N τ ξ × Ix N τ ξ) × T) τ
    (p := fun c x => K1 h k hj.df c.1.1 c.1.2 x ∧ co (K1 h k hj.df c.1.1 c.1.2) x = c.2)
    ((Df.app h2 (by fun_prop)).and (h3.eq (by fun_prop)))
  refine ⟨fun p t => f (p, t), hf.comp (f := fun z : (Ix N τ ξ × Ix N τ ξ) × T => (z.1, z.2)) (by fun_prop), fun i i' hi t ht => ?_⟩
  refine (hf' ((i, i'), t) ?_).1
  rw [← K1_top h hk hj hτ hC hi] at ht
  obtain ⟨x, hx, _, e⟩ := h.col.sur _ _ _ ht
  exact ⟨x, hx, e⟩

end

end Interna.Sistema
