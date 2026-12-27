import Interna.DirectoAux

/-!
# The preorder of a directed system, and truth in a limit
-/

namespace Interna.Directo
open Puente OAI.PartitionConsistency

theorem Tp.map_map {A B C : Type} {U : A → Prop} {f : A → B} {g : B → C} {g' : A → C} (h : ∀ x, U x → g (f x) = g' x) :
    ∀ {n : ℕ} (v : Tp A n), v.In U → (v.map f).map g = v.map g'
  | 0, _, _ => rfl
  | _ + 1, v, hv => Prod.ext (Tp.map_map h v.1 hv.1) (h _ hv.2)

theorem Tp.In.map {A B : Type} {U : A → Prop} {U' : B → Prop} {f : A → B} (h : ∀ x, U x → U' (f x)) :
    ∀ {n : ℕ} {v : Tp A n}, v.In U → (v.map f).In U'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨Tp.In.map h hv.1, h _ hv.2⟩

/-- **The criterion of Tarski and Vaught for a limit.** The levels `ℓ i`, for the indices `i` with `P i`, have the limit `L` with the maps `u i`. If the maps
`s (i, j)` preserve the truth of the formulas and the maps `u i` preserve the relation, then the maps `u i` preserve the truth of the formulas. -/
theorem tarski {T I : Type} [LinearOrder T] {E : T → T → Prop} {Ψ : Ws} {le : I → I → Prop} {s : I × I → T → T} {P : I → Prop} {ℓ : I → T} {L : T}
    {u : I → T → T} (h1 : ∀ i, P i → ∀ x, x < ℓ i → u i x < L)
    (h2 : ∀ i, P i → ∀ w, w < L → ∃ j, P j ∧ le i j ∧ ∃ x, x < ℓ j ∧ u j x = w)
    (h3 : ∀ i j, P i → P j → le i j → ∀ x, x < ℓ i → s (i, j) x < ℓ j ∧ u j (s (i, j) x) = u i x)
    (h4 : ∀ i j, P i → P j → le i j → ∀ {n : ℕ} (φ : Fml n), Ok Ψ φ → ∀ v : Tp T n, v.In (fun z => z < ℓ i) →
      (Sl E (ℓ i) v φ ↔ Sl E (ℓ j) (v.map (s (i, j))) φ))
    (h5 : ∀ i, P i → ∀ x y, x < y → y < ℓ i → u i x < u i y)
    (h6 : ∀ i, P i → ∀ x y, x < ℓ i → y < ℓ i → (E x y ↔ E (u i x) (u i y))) {n : ℕ} (φ : Fml n) :
    Ok Ψ φ → ∀ i, P i → ∀ v : Tp T n, v.In (fun z => z < ℓ i) → (Sl E (ℓ i) v φ ↔ Sl E L (v.map (u i)) φ) := by
  have h7 : ∀ i, P i → ∀ x y, x < ℓ i → y < ℓ i → (x < y ↔ u i x < u i y) := fun i hi x y hx hy => by
    refine ⟨fun h => h5 i hi x y h hy, fun h => ?_⟩
    rcases lt_trichotomy x y with h8 | rfl | h8
    · exact h8
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (h5 i hi y x h8 hx)).elim
  induction φ with
  | lt a b => intro _ i hi v hv; simp only [Sl, Sat, Tp.get_map]; exact h7 i hi _ _ (hv.get a) (hv.get b)
  | mem a b => intro _ i hi v hv; simp only [Sl, Sat, Tp.get_map]; exact h6 i hi _ _ (hv.get a) (hv.get b)
  | eq a b =>
    intro _ i hi v hv; simp only [Sl, Sat, Tp.get_map]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rcases lt_trichotomy (a.get v) (b.get v) with h8 | h8 | h8
    · exact absurd h (h5 i hi _ _ h8 (hv.get b)).ne
    · exact h8
    · exact absurd h (h5 i hi _ _ h8 (hv.get a)).ne'
  | neg φ ih => intro hφ i hi v hv; exact not_congr (ih hφ i hi v hv)
  | and φ ψ ih1 ih2 => intro hφ i hi v hv; exact and_congr (ih1 hφ.1 i hi v hv) (ih2 hφ.2 i hi v hv)
  | @ex n ψ ih =>
    intro hφ i hi v hv
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨u i x, h1 i hi x hx, (ih hφ.1 i hi (v, x) ⟨hv, hx⟩).1 h⟩
    · rintro ⟨w, hw, h⟩
      obtain ⟨j, hj, hij, x, hx, rfl⟩ := h2 i hi w hw
      refine (h4 i j hi hj hij (.ex ψ) hφ v hv).2 ⟨x, hx, ?_⟩
      refine (ih hφ.1 j hj (v.map (s (i, j)), x) ⟨Tp.In.map (fun z hz => (h3 i j hi hj hij z hz).1) hv, hx⟩).2 ?_
      have e : (v.map (s (i, j))).map (u j) = v.map (u i) := Tp.map_map (fun z hz => (h3 i j hi hj hij z hz).2) v hv
      change Sl E L (n := n + 1) ((v.map (s (i, j))).map (u j), u j x) ψ
      rw [e]; exact h

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
  {I : Type} [Cod N I] [Small N I] {le : I → I → Prop} {e : I → T} {s : I × I → T → T}

/-- The order of the pairs `(i, t)`, `t < e i`. -/
def Br (le : I → I → Prop) (s : I × I → T → T) (d d' : I × T) : Prop := ∃ j, le d.1 j ∧ le d'.1 j ∧ s (d.1, j) d.2 < s (d'.1, j) d'.2

variable (hS : Sis N E Λ m k le e s)
include hS

omit [Small N T] [IWO N T] in
theorem mono_iff {i j : I} (hij : le i j) {x y : T} (hx : x < e i) (hy : y < e i) : x < y ↔ s (i, j) x < s (i, j) y := by
  refine ⟨fun h => hS.lt i j hij x y h hy, fun h => ?_⟩
  rcases lt_trichotomy x y with h8 | rfl | h8
  · exact h8
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (hS.lt i j hij y x h8 hx)).elim

omit [Small N T] [IWO N T] in
theorem s_self {i : I} {x : T} (hx : x < e i) : s (i, i) x = x := by
  have h1 := hS.coh i i i (hS.refl i) (hS.refl i) x hx
  have h2 := hS.into i i (hS.refl i) x hx
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact absurd h1 ((mono_iff hS (hS.refl i) hx h2).1 h).ne'
  · exact absurd h1 ((mono_iff hS (hS.refl i) h2 hx).1 h).ne

omit [Small N T] [IWO N T] in
theorem br_iff {d d' : I × T} (hd : d.2 < e d.1) (hd' : d'.2 < e d'.1) {j : I} (hj : le d.1 j) (hj' : le d'.1 j) :
    Br le s d d' ↔ s (d.1, j) d.2 < s (d'.1, j) d'.2 := by
  refine ⟨?_, fun h => ⟨j, hj, hj', h⟩⟩
  rintro ⟨l, hl, hl', h⟩
  obtain ⟨p, hlp, hjp⟩ := hS.dir l j
  have h1 := (mono_iff hS hlp (hS.into _ _ hl _ hd) (hS.into _ _ hl' _ hd')).1 h
  rw [hS.coh _ _ _ hl hlp _ hd, hS.coh _ _ _ hl' hlp _ hd', ← hS.coh _ _ _ hj hjp _ hd, ← hS.coh _ _ _ hj' hjp _ hd'] at h1
  exact (mono_iff hS hjp (hS.into _ _ hj _ hd) (hS.into _ _ hj' _ hd')).2 h1

theorem df_br {γ : Type} [Cod N γ] {f g : γ → I × T} (hf : Df N f) (hg : Df N g) : Df N (fun c => Br le s (f c) (g c)) := by
  unfold Br
  have h1 : Df N (fun z : γ × I => le (f z.1).1 z.2) := hS.dle.comp (f := fun z : γ × I => ((f z.1).1, z.2)) (by fun_prop)
  have h2 : Df N (fun z : γ × I => le (g z.1).1 z.2) := hS.dle.comp (f := fun z : γ × I => ((g z.1).1, z.2)) (by fun_prop)
  have h3 : Df N (fun z : γ × I => s ((f z.1).1, z.2) (f z.1).2) :=
    hS.ds.comp (f := fun z : γ × I => (((f z.1).1, z.2), (f z.1).2)) (by fun_prop)
  have h4 : Df N (fun z : γ × I => s ((g z.1).1, z.2) (g z.1).2) :=
    hS.ds.comp (f := fun z : γ × I => (((g z.1).1, z.2), (g z.1).2)) (by fun_prop)
  exact Df.ex (p := fun c j => le (f c).1 j ∧ le (g c).1 j ∧ s ((f c).1, j) (f c).2 < s ((g c).1, j) (g c).2) (h1.and (h2.and (Df.plt h3 h4)))

/-- A nonempty definable class of pairs has a minimal member. -/
theorem br_min {p : I × T → Prop} (hp : Df N p) (hpe : ∀ d, p d → d.2 < e d.1) (hne : ∃ d, p d) : ∃ d, p d ∧ ∀ d', p d' → ¬ Br le s d' d := by
  by_contra hn
  push Not at hn
  obtain ⟨d₀, hd₀⟩ := hne
  have hle := hS.dle
  have hds := hS.ds
  -- the pairs that are equivalent to a member of the class
  obtain ⟨q, hq, _, hq'⟩ := dc (M := N) (α := I × T) (I := fun _ d => ∃ d', p d' ∧ le d'.1 d.1 ∧ d.2 = s (d'.1, d.1) d'.2)
    (R := fun _ d d' => le d.1 d'.1 ∧ d'.2 < s (d.1, d'.1) d.2) (by
      have h1 : Df N (fun z : (Om N × I × T) × I × T => le z.2.1 z.1.2.1) :=
        hle.comp (f := fun z : (Om N × I × T) × I × T => (z.2.1, z.1.2.1)) (by fun_prop)
      have h2 : Df N (fun z : (Om N × I × T) × I × T => s (z.2.1, z.1.2.1) z.2.2) :=
        hds.comp (f := fun z : (Om N × I × T) × I × T => ((z.2.1, z.1.2.1), z.2.2)) (by fun_prop)
      fun_prop) (by
      have h1 : Df N (fun z : Om N × (I × T) × I × T => le z.2.1.1 z.2.2.1) :=
        hle.comp (f := fun z : Om N × (I × T) × I × T => (z.2.1.1, z.2.2.1)) (by fun_prop)
      have h2 : Df N (fun z : Om N × (I × T) × I × T => s (z.2.1.1, z.2.2.1) z.2.1.2) :=
        hds.comp (f := fun z : Om N × (I × T) × I × T => ((z.2.1.1, z.2.2.1), z.2.1.2)) (by fun_prop)
      fun_prop) (x₀ := d₀) ⟨d₀, hd₀, hS.refl _, (s_self hS (hpe _ hd₀)).symm⟩ (by
      rintro n ⟨j, t⟩ ⟨d, hd, hdj, ht⟩
      have hdj : le d.1 j := hdj
      have ht : t = s (d.1, j) d.2 := ht
      obtain ⟨d', hd', hlt⟩ := hn d hd
      obtain ⟨l, hjl, hl'⟩ := hS.dir j d'.1
      refine ⟨(l, s (d'.1, l) d'.2), ⟨d', hd', hl', rfl⟩, hjl, ?_⟩
      have h1 := (br_iff hS (hpe _ hd') (hpe _ hd) hl' (hS.trans _ _ _ hdj hjl)).1 hlt
      change s (d'.1, l) d'.2 < s (j, l) t
      rw [ht, hS.coh _ _ _ hdj hjl _ (hpe _ hd)]
      exact h1)
  refine hS.wf ⟨⟨fun n => (q n).1, by fun_prop⟩, ⟨fun n => (q n).2, by fun_prop⟩, fun n => ⟨(hq' n).2.1, ?_, (hq' n).2.2⟩⟩
  obtain ⟨⟨d, hd, h1, h2⟩, _⟩ := hq' n
  change (q n).2 < e (q n).1
  rw [h2]
  exact hS.into _ _ h1 _ (hpe _ hd)

/-- The order of the pairs is a weak order. -/
theorem weak_br [hF : Fact (Df N (fun z : I × T => z.2 < e z.1))] :
    Weak N (fun d d' : {z : I × T // z.2 < e z.1} => Br le s d.1 d'.1) where
  df := df_br hS (f := fun z : {z : I × T // z.2 < e z.1} × {z : I × T // z.2 < e z.1} => z.1.1) (g := fun z => z.2.1) (by fun_prop) (by fun_prop)
  irrefl d hd := lt_irrefl _ ((br_iff hS d.2 d.2 (hS.refl _) (hS.refl _)).1 hd)
  trans := by
    intro a b c hab hbc
    obtain ⟨j, h1, h2⟩ := hS.dir a.1.1 b.1.1
    obtain ⟨l, h3, h4⟩ := hS.dir j c.1.1
    have h1 := hS.trans _ _ _ h1 h3
    have h2 := hS.trans _ _ _ h2 h3
    exact (br_iff hS a.2 c.2 h1 h4).2 (((br_iff hS a.2 b.2 h1 h2).1 hab).trans ((br_iff hS b.2 c.2 h2 h4).1 hbc))
  weak := by
    intro a c b hac
    obtain ⟨j, h1, h2⟩ := hS.dir a.1.1 b.1.1
    obtain ⟨l, h3, h4⟩ := hS.dir j c.1.1
    have h1 := hS.trans _ _ _ h1 h3
    have h2 := hS.trans _ _ _ h2 h3
    rw [br_iff hS a.2 c.2 h1 h4] at hac
    rw [br_iff hS a.2 b.2 h1 h2, br_iff hS b.2 c.2 h2 h4]
    rcases lt_or_ge (s (a.1.1, l) a.1.2) (s (b.1.1, l) b.1.2) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans_lt hac)
  min := by
    rintro p hp ⟨d, hd⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := br_min hS (p := fun z => ∃ d : {z : I × T // z.2 < e z.1}, p d ∧ d.1 = z) (by fun_prop)
      (by rintro _ ⟨d, _, rfl⟩; exact d.2) ⟨d.1, d, hd, rfl⟩
    exact ⟨a, ha, fun b hb => h b.1 ⟨b, hb, rfl⟩⟩

omit hS in
/-- There are at most `B` pairs. -/
theorem emb_pairs [hF : Fact (Df N (fun z : I × T => z.2 < e z.1))] {B : Type} [Cod N B] [Small N B] (hT : Reg N B T) (hI : Emb N I B) {b : T}
    (hb : ∀ i, e i ≤ b) : Emb N {z : I × T // z.2 < e z.1} B := by
  obtain ⟨c, hc⟩ := hT.cov b
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := {z : I × T // z.2 < e z.1}) (β := B) (R := fun d x => c x = d.1.2) (by fun_prop)
    fun d => hc d.1.2 (d.2.le.trans (hb _))
  obtain ⟨f, hf, hf'⟩ := hI
  refine Emb.trans (β := B × B) ⟨fun d => (f d.1.1, g d), by fun_prop, fun d d' h => ?_⟩ hT.sq.emb
  have h1 : d.1.1 = d'.1.1 := hf' (congrArg Prod.fst h)
  have h2 : g d = g d' := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext h1 (by rw [← hg' d, h2, hg' d']))

end

end Interna.Directo
