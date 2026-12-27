import Interna.Rango
import Interna.Union

/-!
# From ranks to finite set mappings

`Asc L R a X` says that for every `f` of rank at least `a` there is a finite set mapping on `X` such that the elements that omit `i`
form a set of type less than `K ^ (1 + f i + 2)`. The class of these `X` is closed under subsets, under unions of a bounded number
of consecutive pieces, and it contains the unions of `K` consecutive pieces that belong to the classes of smaller elements.
Induction on `a` shows that it contains all `X` of type less than `K ^ (1 + a + 1)`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Ascenso

/-! ## Finite sets -/

section
variable {N : Type} [SetModel N] {α : Type} [Cod N α]

/-- One more element. -/
theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro b (hb | rfl)
  · obtain ⟨k, hk, hkb⟩ := he b hb
    exact ⟨k, hk.trans (Om.lt_succ_self n), by
      change (if k = n then a else e k) = b; rw [ite_eq_right (ne_of_lt hk), hkb]⟩
  · exact ⟨n, Om.lt_succ_self n, by change (if n = n then b else e n) = b; rw [ite_eq_left rfl]⟩

/-- The union of two finite sets. -/
theorem fnt_or [Small N α] {s t : α → Prop} (hsd : Df N s) (htd : Df N t) (hs : Fnt N s) (ht : Fnt N t) :
    Fnt N (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun t : Fn N α Prop => Fnt N (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ ⟨t, htd⟩ ht
  · exact fun t h0 => hs.mono fun x hx => hx.resolve_right (h0 x)
  · refine fun t u a h1 h2 => (fnt_insert h1 a).mono fun x hx => ?_
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact ((h2 x).1 hx).elim (fun h => Or.inl (Or.inr h)) Or.inr

end

/-! ## The classes -/

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T] {γ : Type} [Cod N γ]

omit [LinearOrder V] [IWO N V] in
/-- The elements of `X` that omit `i`. -/
def omt (X : Fn N V Prop) (E : Fn N (V × T) Prop) (i : T) : Fn N V Prop := ⟨fun x => X x ∧ ¬ E (x, i), by fun_prop⟩

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem df_omt {X : γ → Fn N V Prop} {E : γ → Fn N (V × T) Prop} {i : γ → T} (hX : Df N X) (hE : Df N E) (hi : Df N i) :
    Df N (fun c => omt (X c) (E c) (i c)) :=
  Df.lam (h := fun c x => X c x ∧ ¬ E c (x, i c)) (by fun_prop) _

/-- The mapping `E` is as required for `X` and `f`. -/
def Fits (L : Fn N (K × Fn N V Prop) Prop) (X : Fn N V Prop) (f : Fn N T K) (E : Fn N (V × T) Prop) : Prop :=
  (∀ x, Fnt N (fun i => E (x, i))) ∧ ∀ i τ σ, f i < τ → τ < σ → ¬ L (σ, omt X E i)

/-- For each `f` of rank at least `a` there is a mapping as required for `X`. -/
def Asc (L : Fn N (K × Fn N V Prop) Prop) (R : Fn N (K × Fn N T K) Prop) (a : K) (X : Fn N V Prop) : Prop :=
  ∀ f : Fn N T K, R (a, f) → ∃ E : Fn N (V × T) Prop, Fits L X f E

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem df_fits {L : Fn N (K × Fn N V Prop) Prop} {X : γ → Fn N V Prop} {f : γ → Fn N T K}
    {E : γ → Fn N (V × T) Prop} (hX : Df N X) (hf : Df N f) (hE : Df N E) : Df N (fun c => Fits L (X c) (f c) (E c)) := by
  unfold Fits; fun_prop

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem df_asc {L : Fn N (K × Fn N V Prop) Prop} {R : Fn N (K × Fn N T K) Prop} {a : γ → K} {X : γ → Fn N V Prop}
    (ha : Df N a) (hX : Df N X) : Df N (fun c => Asc L R (a c) (X c)) := by
  unfold Asc; fun_prop

/-- Every element of `K` has a successor. -/
theorem exists_succ (hK : Reg N T K) (a : K) : ∃ a', a < a' ∧ ∀ σ, a < σ → a' ≤ σ :=
  IWO.min (M := N) (p := fun σ => a < σ) (by fun_prop) (hK.reix.gt a)

variable {L : Fn N (K × Fn N V Prop) Prop} {R : Fn N (K × Fn N T K) Prop}

omit [Small N V] [IWO N V] in
/-- A set with at most one element does not contain a copy of `K`. -/
theorem not_into_sub (hK : Reg N T K) {Z : Fn N V Prop} (h : ∀ x y, Z x → Z y → x = y) : ¬ Into (full N K) Z := by
  intro h1
  obtain ⟨g, hg, hg'⟩ := Escala.into_full.1 h1
  obtain ⟨k⟩ := hK.ne
  obtain ⟨k', hk⟩ := hK.reix.gt k
  exact absurd (hg' hk) (h _ _ (hg k) (hg k') ▸ lt_irrefl _)

theorem not_L_sub (hK : Reg N T K) (hL : Esc K L) {σ : K} {Z : Fn N V Prop} (h : ∀ x y, Z x → Z y → x = y) : ¬ L (σ, Z) :=
  fun h1 => not_into_sub hK h ((hL σ Z).1 h1).1

/-- The class is closed under subsets. -/
theorem Asc.sub (hK : Reg N T K) (hL : Esc K L) {a : K} {X Y : Fn N V Prop} (h : Asc L R a X) (hY : ∀ x, Y x → X x) : Asc L R a Y := by
  intro f hf
  obtain ⟨E, h1, h2⟩ := h f hf
  refine ⟨E, h1, fun i τ σ hτ hσ h3 => h2 i τ σ hτ hσ (hL.mono hK.reix ?_ h3)⟩
  exact Into.of_sub (X := omt Y E i) fun x hx => ⟨hY x hx.1, hx.2⟩

omit [LinearOrder V] [IWO N V] in
/-- The empty mapping. -/
theorem asc_of_empty (hK : Reg N T K) {a : K} {X : Fn N V Prop}
    (h : ∀ f : Fn N T K, R (a, f) → ∀ i τ σ, f i < τ → τ < σ → ∀ Y : Fn N V Prop, (∀ x, Y x → X x) → ¬ L (σ, Y)) : Asc L R a X := by
  intro f hf
  have hT := hK.sq.ne
  exact ⟨⟨fun _ => False, by fun_prop⟩, fun x => Fnt.empty, fun i τ σ hτ hσ => h f hf i τ σ hτ hσ _ fun x hx => hx.1⟩

/-- Sets with at most one element belong to the class. -/
theorem asc_single (hK : Reg N T K) (hL : Esc K L) {a : K} {Z : Fn N V Prop} (h : ∀ x y, Z x → Z y → x = y) : Asc L R a Z :=
  asc_of_empty hK fun _ _ _ _ _ _ _ _ hY => not_L_sub hK hL fun x y hx hy => h x y (hY x hx) (hY y hy)

omit [Small N V] [IWO N V] [Small N K] [IWO N K] in
/-- The piece of an element is unique. -/
theorem piece_unique {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P) {k k' : K} {x : V} (h : P (k, x)) (h' : P (k', x)) :
    k = k' := by
  rcases lt_trichotomy k k' with h1 | h1 | h1
  · exact absurd (hP.2 k k' x x h1 h h') (lt_irrefl _)
  · exact h1
  · exact absurd (hP.2 k' k x x h1 h' h) (lt_irrefl _)

omit [Small N V] [IWO N V] in
/-- Mappings on the pieces are combined to a mapping on the union. -/
theorem fnt_glue (hK : Reg N T K) {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P) {F : Fn N (K × V × T) Prop}
    (hF : ∀ k x, Fnt N (fun i => F (k, x, i))) (x : V) : Fnt N (fun i => ∃ k, P (k, x) ∧ F (k, x, i)) := by
  have hT := hK.sq.ne
  by_cases h : ∃ k, P (k, x)
  · obtain ⟨k, hk⟩ := h
    refine (hF k x).mono ?_
    rintro i ⟨k', hk', h1⟩
    rwa [piece_unique hP hk hk']
  · exact Fnt.empty.mono fun i ⟨k, hk, _⟩ => h ⟨k, hk⟩

omit [IWO N V] [IWO N K] in
theorem pieces_omt {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P) (E : Fn N (V × T) Prop) (i : T) :
    Pieces (omt X E i) (⟨fun z => P z ∧ ¬ E (z.2, i), by fun_prop⟩ : Fn N (K × V) Prop) := by
  refine ⟨fun x => ⟨fun hx => ?_, fun ⟨k, hk⟩ => ⟨(hP.1 x).2 ⟨k, hk.1⟩, hk.2⟩⟩, fun k k' x y hk hx hy => hP.2 k k' x y hk hx.1 hy.1⟩
  obtain ⟨k, hk⟩ := (hP.1 x).1 hx.1
  exact ⟨k, hk, hx.2⟩

/-- The class is closed under unions of a bounded number of consecutive pieces. -/
theorem Asc.pieces_bdd (hK : Reg N T K) (hL : Esc K L) {a : K} {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P) {b : K}
    (hb : ∀ k x, P (k, x) → k < b) (hs : ∀ k, Asc L R a (sect P k)) : Asc L R a X := by
  intro f hf
  obtain ⟨E, hE, hE'⟩ := choice (M := N) (α := K) (β := Fn N (V × T) Prop) (R := fun k E => Fits L (sect P k) f E)
    (by
      have : Df N (fun k => sect P k) := Df.lam (h := fun k x => P (k, x)) (by fun_prop) _
      fun_prop) fun k => hs k f hf
  let F : Fn N (K × V × T) Prop := ⟨fun z => E z.1 z.2, by fun_prop⟩
  let E' : Fn N (V × T) Prop := ⟨fun z => ∃ k, P (k, z.1) ∧ F (k, z.1, z.2), by fun_prop⟩
  refine ⟨E', fun x => fnt_glue hK hP (F := F) (fun k x => (hE' k).1 x) x, fun i τ σ hτ hσ h1 => ?_⟩
  obtain ⟨τ₀, h2, h3⟩ := exists_succ hK (f i)
  obtain ⟨σ₀, h4, h5⟩ := exists_succ hK τ₀
  refine hL.pieces_bdd hK h4 h5 (pieces_omt hP E' i) (b := b) (fun k x hx => hb k x hx.1) (fun k h6 => ?_)
    (hL.anti (h5 σ ((h3 τ hτ).trans_lt hσ)) h1)
  refine (hE' k).2 i τ₀ σ₀ h2 h4 (hL.mono hK.reix (Into.of_sub fun x hx => ?_) h6)
  exact ⟨hx.1, fun h7 => hx.2 ⟨k, hx.1, h7⟩⟩

/-- The class contains the unions of `K` consecutive pieces that belong to classes of smaller elements. -/
theorem Asc.pieces (hK : Reg N T K) (hL : Esc K L) (hR : Rk R) {a : K} {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P)
    (hs : ∀ k, ∃ b, b < a ∧ Asc L R b (sect P k)) : Asc L R a X := by
  intro f hf
  obtain ⟨Q, hQ, hQ'⟩ := choice (M := N) (α := K) (β := Fn N T K × Fn N (V × T) Prop)
    (R := fun k q => Fnt N (fun i => ¬ q.1 i < f i) ∧ Fits L (sect P k) q.1 q.2)
    (by
      have : Df N (fun k => sect P k) := Df.lam (h := fun k x => P (k, x)) (by fun_prop) _
      fun_prop) fun k => by
      obtain ⟨b, hb, h1⟩ := hs k
      obtain ⟨g, hg, hg'⟩ := (hR a f).1 hf b hb
      obtain ⟨E, hE⟩ := h1 g hg'
      exact ⟨(g, E), hg, hE⟩
  let F : Fn N (K × V × T) Prop := ⟨fun z => (Q z.1).2 z.2 ∨ ¬ (Q z.1).1 z.2.2 < f z.2.2, by fun_prop⟩
  let E' : Fn N (V × T) Prop := ⟨fun z => ∃ k, P (k, z.1) ∧ F (k, z.1, z.2), by fun_prop⟩
  refine ⟨E', fun x => fnt_glue hK hP (F := F) (fun k x => fnt_or (by fun_prop) (by fun_prop) ((hQ' k).2.1 x) (hQ' k).1) x, fun i τ σ hτ hσ h1 => ?_⟩
  obtain ⟨τ₀, h2, h3⟩ := exists_succ hK (f i)
  refine hL.pieces hK h2 h3 ((h3 τ hτ).trans_lt hσ) (pieces_omt hP E' i) (fun k h6 => ?_) h1
  by_cases h7 : (Q k).1 i < f i
  · refine (hQ' k).2.2 i (f i) τ₀ h7 h2 (hL.mono hK.reix (Into.of_sub fun x hx => ?_) h6)
    exact ⟨hx.1, fun h8 => hx.2 ⟨k, hx.1, Or.inl h8⟩⟩
  · exact not_L_sub hK hL (fun x _ hx _ => (hx.2 ⟨k, hx.1, Or.inr h7⟩).elim) h6

/-! ## Cuts -/

/-- The pieces of `X` that are determined by the points `d k`: an element `x` belongs to the piece of the first `k` with
`x < d k`. -/
def cutp (X : Fn N V Prop) (d : Fn N K V) : Fn N (K × V) Prop := ⟨fun z => X z.2 ∧ z.2 < d z.1 ∧ ∀ j, j < z.1 → d j ≤ z.2, by fun_prop⟩

theorem cutp_pieces {X : Fn N V Prop} {d : Fn N K V} (h : ∀ x, X x → ∃ k, x < d k) : Pieces X (cutp X d) := by
  refine ⟨fun x => ⟨fun hx => ?_, fun ⟨k, hk⟩ => hk.1⟩, fun k k' x y hk hx hy => hx.2.1.trans_le (hy.2.2 k hk)⟩
  obtain ⟨k, hk, hk'⟩ := IWO.min (M := N) (p := fun k => x < d k) (by fun_prop) (h x hx)
  exact ⟨k, hx, hk, fun j hj => not_lt.1 fun h1 => absurd (hk' j h1) (not_le.2 hj)⟩

/-- Two consecutive parts. -/
theorem Asc.two (hK : Reg N T K) (hL : Esc K L) {a : K} {X : Fn N V Prop} {y : V}
    (h1 : Asc L R a ⟨fun x => X x ∧ x < y, by fun_prop⟩) (h2 : Asc L R a ⟨fun x => X x ∧ y ≤ x, by fun_prop⟩) : Asc L R a X := by
  obtain ⟨k₀⟩ := hK.ne
  obtain ⟨k₁, hk⟩ := hK.reix.gt k₀
  obtain ⟨k₂, hk'⟩ := hK.reix.gt k₁
  let P : Fn N (K × V) Prop := ⟨fun z => X z.2 ∧ ((z.1 = k₀ ∧ z.2 < y) ∨ (z.1 = k₁ ∧ y ≤ z.2)), by fun_prop⟩
  have hP : Pieces X P := by
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨k, hk⟩ => hk.1⟩, fun k k' x z hkk hx hz => ?_⟩
    · rcases lt_or_ge x y with h | h
      · exact ⟨k₀, hx, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨k₁, hx, Or.inr ⟨rfl, h⟩⟩
    · rcases hx.2 with ⟨e, hx⟩ | ⟨e, hx⟩ <;> rcases hz.2 with ⟨e', hz⟩ | ⟨e', hz⟩ <;>
        replace hkk := lt_of_eq_of_lt (Eq.symm e) (lt_of_lt_of_eq hkk e')
      · exact absurd hkk (lt_irrefl _)
      · exact lt_of_lt_of_le hx hz
      · exact absurd hkk hk.asymm
      · exact absurd hkk (lt_irrefl _)
  refine Asc.pieces_bdd hK hL hP (b := k₂) (fun k x hx => ?_) fun k => ?_
  · rcases hx.2 with ⟨e, -⟩ | ⟨e, -⟩
    · exact lt_of_eq_of_lt e (hk.trans hk')
    · exact lt_of_eq_of_lt e hk'
  · by_cases hkk : k = k₀
    · refine h1.sub hK hL fun x hx => ⟨hx.1, ?_⟩
      rcases hx.2 with h | h
      · exact h.2
      · exact absurd (hkk.symm.trans h.1) (ne_of_lt hk)
    · exact h2.sub hK hL fun x hx => ⟨hx.1, (hx.2.resolve_left fun h => hkk h.1).2⟩

/-- Recursion along `K`: `c k` is an element of `X` that is related by `r` to all earlier `c j`, if there is one. -/
theorem exists_chain (v₀ : V) (X : Fn N V Prop) (r : Fn N (V × V) Prop) : ∃ c : Fn N K V, ∀ k,
    (∃ z, X z ∧ ∀ j, j < k → r (c j, z)) → X (c k) ∧ ∀ j, j < k → r (c j, c k) := by
  obtain ⟨G, hG, hG'⟩ := Escala.exists_least (N := N) (W := V) (γ := K × Fn N K V) v₀
    (p := fun c z => X z ∧ ∀ j, j < c.1 → r (c.2 j, z)) (by fun_prop)
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := K)).rec_ex v₀ (H := fun x F => G (x, F)) (by fun_prop)
  refine ⟨⟨f, hf⟩, fun k hk => ?_⟩
  obtain ⟨hc, e⟩ := h k
  have e2 : ∀ j, j < k → cut (fun a b : K => a < b) v₀ k f j = f j := fun j hj => by unfold cut; simp [hj]
  have e3 : ∀ z, (∀ j, j < k → r ((⟨cut (fun a b : K => a < b) v₀ k f, hc⟩ : Fn N K V) j, z)) ↔ ∀ j, j < k → r (f j, z) :=
    fun z => forall₂_congr fun j hj => by
      change r (cut (fun a b : K => a < b) v₀ k f j, z) ↔ _; rw [e2 j hj]
  obtain ⟨z, hz, hz'⟩ := hk
  obtain ⟨⟨h0, h1⟩, -⟩ := hG' (k, ⟨cut (fun a b : K => a < b) v₀ k f, hc⟩) ⟨z, hz, (e3 z).2 hz'⟩
  change X (f k) ∧ ∀ j, j < k → r (f j, f k)
  rw [e]
  exact ⟨h0, (e3 _).1 h1⟩

/-- If the proper initial segments of `X` belong to the class and `X` does not, then a bounded number of elements of `X` has a bound
in `X`. -/
theorem exists_bound (hK : Reg N T K) (hL : Esc K L) {a : K} {X : Fn N V Prop} (hX : ¬ Asc L R a X)
    (hs : ∀ x, X x → Asc L R a ⟨fun y => X y ∧ y < x, by fun_prop⟩) (d : Fn N K V) (b : K) (hd : ∀ j, j < b → X (d j)) :
    ∃ z, X z ∧ ∀ j, j < b → d j ≤ z := by
  by_contra hn
  push Not at hn
  refine hX ?_
  let P : Fn N (K × V) Prop := ⟨fun z => z.1 < b ∧ cutp X d z, by fun_prop⟩
  have hP : Pieces X P := by
    refine ⟨fun x => ⟨fun hx => ?_, fun ⟨k, hk⟩ => hk.2.1⟩, fun k k' x y hk hx hy => hx.2.2.1.trans_le (hy.2.2.2 k hk)⟩
    obtain ⟨k, ⟨hkb, hk⟩, hk'⟩ := IWO.min (M := N) (p := fun k => k < b ∧ x < d k) (by fun_prop) (hn x hx)
    exact ⟨k, hkb, hx, hk, fun j hj => not_lt.1 fun h1 => absurd (hk' j ⟨hj.trans hkb, h1⟩) (not_le.2 hj)⟩
  refine Asc.pieces_bdd hK hL hP (b := b) (fun k x hx => hx.1) fun k => ?_
  by_cases hk : k < b
  · exact (hs _ (hd k hk)).sub hK hL fun x hx => ⟨hx.2.1, hx.2.2.1⟩
  · exact asc_single hK hL fun x _ hx _ => (hk hx.1).elim

/-- If the proper initial segments of `X` belong to the class and `X` does not, then `X` has no last element. -/
theorem no_last (hK : Reg N T K) (hL : Esc K L) {a : K} {X : Fn N V Prop} (hX : ¬ Asc L R a X)
    (hs : ∀ x, X x → Asc L R a ⟨fun y => X y ∧ y < x, by fun_prop⟩) (x : V) (hx : X x) : ∃ y, X y ∧ x < y := by
  by_contra hn
  push Not at hn
  refine hX (Asc.two hK hL (hs x hx) (asc_single hK hL fun y z hy hz => ?_))
  exact (le_antisymm (hn y hy.1) hy.2).trans (le_antisymm (hn z hz.1) hz.2).symm

/-- The main step. The proper initial segments of `X` belong to the class of `a`, and the class of some smaller element contains
each `Y ⊆ X` with `¬ L (a, Y)`. If `X` does not belong to the class of `a`, then `L (a', X)` holds. -/
theorem step (hK : Reg N T K) (hL : Esc K L) (hR : Rk R) {a a' : K} (ha' : ∀ σ, a < σ → a' ≤ σ) {X : Fn N V Prop}
    (hXK : ∃ e : Fn N V K, ∀ x y, X x → X y → e x = e y → x = y) (hX : ¬ Asc L R a X)
    (hs : ∀ x, X x → Asc L R a ⟨fun y => X y ∧ y < x, by fun_prop⟩)
    (ih : ∀ Y : Fn N V Prop, (∀ x, Y x → X x) → ¬ L (a, Y) → ∃ b, b < a ∧ Asc L R b Y) : L (a', X) := by
  have hne : ∃ x, X x := by
    by_contra hn
    exact hX (asc_single hK hL fun x _ hx _ => (hn ⟨x, hx⟩).elim)
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hA : ∀ y, X y → ∃ x, X x ∧ y < x ∧ L (a, ico X y x)
  · -- a sequence of cuts for `a`
    obtain ⟨c, hc⟩ := exists_chain (K := K) x₀ X ⟨fun z => z.1 < z.2 ∧ L (a, ico X z.1 z.2), by fun_prop⟩
    have key : ∀ k, X (c k) ∧ ∀ j, j < k → c j < c k ∧ L (a, ico X (c j) (c k)) := by
      refine IWO.ind (M := N) (by fun_prop) fun k ihk => hc k ?_
      obtain ⟨z, hz, hz'⟩ := exists_bound hK hL hX hs c k fun j hj => (ihk j hj).1
      obtain ⟨x, hx, hzx, h1⟩ := hA z hz
      exact ⟨x, hx, fun j hj => ⟨(hz' j hj).trans_lt hzx,
        hL.mono hK.reix (Into.of_sub (X := ico X z x) fun w hw => ⟨hw.1, (hz' j hj).trans hw.2.1, hw.2.2⟩) h1⟩⟩
    refine (hL a' X).2 ⟨Escala.into_full.2 ⟨c, fun k => (key k).1, fun j k hjk => ((key k).2 j hjk).1⟩, fun ζ hζ => ?_⟩
    exact ⟨c, fun j k hjk => ((key k).2 j hjk).1, fun j k hjk =>
      hL.anti (not_lt.1 fun h => absurd (ha' ζ h) (not_le.2 hζ)) ((key k).2 j hjk).2⟩
  · -- a tail of `X` is divided into `K` small pieces
    push Not at hA
    obtain ⟨y, hy, hA⟩ := hA
    exfalso
    obtain ⟨e, he⟩ := hXK
    obtain ⟨d, hd, hd'⟩ := choice (M := N) (α := K) (β := V) (R := fun k v => X v ∧ ∀ x, X x → e x = k → v = x)
      (by fun_prop) fun k => by
        by_cases h : ∃ x, X x ∧ e x = k
        · obtain ⟨x, hx, hxk⟩ := h
          exact ⟨x, hx, fun z hz hzk => he x z hx hz (hxk.trans hzk.symm)⟩
        · exact ⟨x₀, hx₀, fun z hz hzk => (h ⟨z, hz, hzk⟩).elim⟩
    let Z : Fn N V Prop := ⟨fun x => X x ∧ y ≤ x, by fun_prop⟩
    have hZ : ∀ x, Z x → ∃ k, x < (⟨d, hd⟩ : Fn N K V) k := fun x hx => by
      obtain ⟨z, hz, hxz⟩ := no_last hK hL hX hs x hx.1
      exact ⟨e z, by change x < d (e z); rwa [(hd' (e z)).2 z hz rfl]⟩
    refine hX (Asc.two hK hL (hs y hy) (Asc.pieces hK hL hR (cutp_pieces hZ) fun k => ih _ (fun x hx => hx.1.1) fun h1 => ?_))
    by_cases hyd : y < d k
    · exact hA (d k) (hd' k).1 hyd (hL.mono hK.reix (Into.of_sub (X := sect (cutp Z ⟨d, hd⟩) k) fun x hx => ⟨hx.1.1, hx.1.2, hx.2.1⟩) h1)
    · exact not_L_sub hK hL (Z := sect (cutp Z ⟨d, hd⟩) k) (fun x _ hx _ => (hyd (hx.1.2.trans_lt hx.2.1)).elim) h1

/-- A set that fails `L (a, ·)`, where `a` is not the least element, fails `L (b', ·)` for the successor `b'` of some `b < a`. -/
theorem fail (hL : Esc K L) {a b₀ : K} (hb₀ : b₀ < a) {Y : Fn N V Prop} (hY : ¬ L (a, Y)) :
    ∃ b, b < a ∧ ∀ b', b < b' → ¬ L (b', Y) := by
  by_cases h : Into (full N K) Y
  · by_contra hn
    push Not at hn
    refine hY ((hL a Y).2 ⟨h, fun ζ hζ => ?_⟩)
    obtain ⟨b', hb', h1⟩ := hn ζ hζ
    exact ((hL b' Y).1 h1).2 ζ hb'
  · exact ⟨b₀, hb₀, fun b' _ h1 => h ((hL b' Y).1 h1).1⟩

theorem asc_all (hK : Reg N T K) (hL : Esc K L) (hR : Rk R) : ∀ a a' : K, a < a' → (∀ σ, a < σ → a' ≤ σ) → ∀ X : Fn N V Prop,
    (∃ e : Fn N V K, ∀ x y, X x → X y → e x = e y → x = y) → ¬ L (a', X) → Asc L R a X := by
  refine IWO.ind (M := N) (by fun_prop) fun a ih a' ha ha' X hXK hX => ?_
  by_cases h0 : ∃ b₀, b₀ < a
  · obtain ⟨b₀, hb₀⟩ := h0
    -- the induction hypothesis for subsets of `X`
    have ih' : ∀ Y : Fn N V Prop, (∀ x, Y x → X x) → ¬ L (a, Y) → ∃ b, b < a ∧ Asc L R b Y := fun Y hY h1 => by
      obtain ⟨b, hb, h2⟩ := fail hL hb₀ h1
      obtain ⟨b', hb1, hb2⟩ := exists_succ hK b
      exact ⟨b, hb, ih b hb b' hb1 hb2 Y (hXK.imp fun e he x y hx hy => he x y (hY x hx) (hY y hy)) (h2 b' hb1)⟩
    have main : ∀ X' : Fn N V Prop, (∀ x, X' x → X x) → (∀ x, X' x → Asc L R a ⟨fun y => X' y ∧ y < x, by fun_prop⟩) → Asc L R a X' :=
      fun X' hX' h1 => by
        by_contra hn
        refine hX (hL.mono hK.reix (Into.of_sub hX') (step hK hL hR ha' ?_ hn h1 fun Y hY => ih' Y fun x hx => hX' x (hY x hx)))
        exact hXK.imp fun e he x y hx hy => he x y (hX' x hx) (hX' y hy)
    -- induction on the initial segments
    have seg : ∀ x : V, Asc L R a ⟨fun y => X y ∧ y < x, by fun_prop⟩ := by
      refine IWO.ind (M := N) ?_ fun x ihx => main _ (fun y hy => hy.1) fun y hy =>
        (ihx y hy.2).sub hK hL fun z hz => ⟨hz.1.1, hz.2⟩
      have : Df N (fun x : V => (⟨fun y => X y ∧ y < x, by fun_prop⟩ : Fn N V Prop)) := Df.lam (by fun_prop) _
      fun_prop
    exact main X (fun _ h => h) fun x _ => seg x
  · -- the least element: the empty mapping
    refine asc_of_empty hK fun f _ i τ σ hτ hσ Y hY h1 => hX ?_
    refine hL.anti ?_ (hL.mono hK.reix (Into.of_sub hY) h1)
    exact ha' σ ((not_lt.1 fun h => h0 ⟨_, h⟩).trans_lt (hτ.trans hσ))

end

end Ascenso

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- If `f` has rank at least `a` and the type of `X` is less than `K ^ (1 + a + 1)`, then finite subsets `E (x, ·)` of `T` can be
assigned to the elements of `X` in such a way that for each `i` the elements that omit `i` form a set of type less than
`K ^ (1 + f i + 2)`. -/
theorem ascent (hK : Reg N T K) {L : Fn N (K × Fn N V Prop) Prop} (hL : Esc K L) {R : Fn N (K × Fn N T K) Prop} (hR : Rk R)
    {a a' : K} (ha : a < a') (ha' : ∀ σ, a < σ → a' ≤ σ) {X : Fn N V Prop} (hXK : ∃ e : Fn N V K, ∀ x y, X x → X y → e x = e y → x = y)
    (hX : ¬ L (a', X)) {f : Fn N T K} (hf : R (a, f)) :
    ∃ E : Fn N (V × T) Prop, (∀ x, Fnt N (fun i => E (x, i))) ∧
      ∀ i τ σ, f i < τ → τ < σ → ¬ L (σ, ⟨fun x => X x ∧ ¬ E (x, i), by fun_prop⟩) :=
  Ascenso.asc_all hK hL hR a a' ha ha' X hXK hX f hf

end

end Interna
