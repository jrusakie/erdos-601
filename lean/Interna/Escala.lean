import Interna.Base

/-!
# The hierarchy of powers

`Esc K L` is the recursive description of "the order type of `X` is at least `K ^ (1 + σ)`".
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Auxiliary facts -/

namespace Escala

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {W : Type} [Cod N W] [Small N W] [LinearOrder W] [IWO N W]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K] {γ : Type} [Cod N γ]

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem df_cap {X Y : γ → Fn N V Prop} (hX : Df N X) (hY : Df N Y) : Df N (fun c => cap (X c) (Y c)) :=
  Df.lam (h := fun c x => X c x ∧ Y c x) (by fun_prop) _

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem df_sdif {X Y : γ → Fn N V Prop} (hX : Df N X) (hY : Df N Y) : Df N (fun c => sdif (X c) (Y c)) :=
  Df.lam (h := fun c x => X c x ∧ ¬ Y c x) (by fun_prop) _

@[fun_prop] theorem df_ico {X : γ → Fn N V Prop} {a b : γ → V} (hX : Df N X) (ha : Df N a) (hb : Df N b) :
    Df N (fun c => ico (X c) (a c) (b c)) :=
  Df.lam (h := fun c x => X c x ∧ a c ≤ x ∧ x < b c) (by fun_prop) _

@[fun_prop] theorem df_into {X : γ → Fn N V Prop} {Y : γ → Fn N W Prop} (hX : Df N X) (hY : Df N Y) :
    Df N (fun c => Into (X c) (Y c)) := by unfold Into; fun_prop

@[fun_prop] theorem df_mono {f : γ → Fn N K V} (hf : Df N f) : Df N (fun c => StrictMono (f c)) := by
  have : Df N (fun c => ∀ a b : K, a < b → f c a < f c b) := by fun_prop
  exact this.congrP fun c => Iff.rfl

/-- A definable map that chooses the least witnesses. -/
theorem exists_least (b₀ : W) {p : γ → W → Prop} (hp : Df N (fun z : γ × W => p z.1 z.2)) :
    ∃ f : γ → W, Df N f ∧ ∀ c, (∃ z, p c z) → p c (f c) ∧ ∀ z, p c z → f c ≤ z := by
  have hp' : Df N (fun z : (γ × W) × W => p z.1.1 z.2) := hp.comp (f := fun z : (γ × W) × W => (z.1.1, z.2)) (by fun_prop)
  have key : ∀ c, ∃ z, ∀ z', ((p c z' ∧ ∀ w, p c w → z' ≤ w) ∨ (¬ ∃ z, p c z) ∧ z' = b₀) ↔ z' = z := fun c => by
    by_cases h : ∃ z, p c z
    · obtain ⟨z, hz, hz'⟩ := IWO.min (M := N) (hp.sec c) h
      refine ⟨z, fun z' => ⟨?_, fun e => Or.inl (e ▸ ⟨hz, hz'⟩)⟩⟩
      rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact le_antisymm (h2 z hz) (hz' z' h1)
      · exact (h1 h).elim
    · exact ⟨b₀, fun z' => ⟨fun h' => h'.elim (fun h1 => (h ⟨_, h1.1⟩).elim) And.right, fun e => Or.inr ⟨h, e⟩⟩⟩
  choose f hf using key
  refine ⟨f, Df.of_unique (p := fun c z' => (p c z' ∧ ∀ w, p c w → z' ≤ w) ∨ (¬ ∃ z, p c z) ∧ z' = b₀)
    (by fun_prop) hf, fun c hc => ?_⟩
  exact ((hf c _).2 rfl).resolve_right fun h => h.1 hc

/-- Transfinite recursion: `f x` is the least element of `Y` above all `f y` with `y < x` and `y ∈ X`, if there is one. -/
theorem exists_inc (b₀ : W) (X : Fn N V Prop) (Y : Fn N W Prop) : ∃ f : Fn N V W, ∀ x,
    (∃ z, Y z ∧ ∀ y, y < x → X y → f y < z) →
      (Y (f x) ∧ ∀ y, y < x → X y → f y < f x) ∧ ∀ z, Y z → (∀ y, y < x → X y → f y < z) → f x ≤ z := by
  obtain ⟨G, hG, hG'⟩ := exists_least (N := N) (W := W) (γ := V × Fn N V W) b₀
    (p := fun c z => Y z ∧ ∀ y, y < c.1 → X y → c.2 y < z) (by fun_prop)
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := V)).rec_ex b₀ (H := fun x F => G (x, F)) (by fun_prop)
  refine ⟨⟨f, hf⟩, fun x hx => ?_⟩
  obtain ⟨hc, e⟩ := h x
  have e2 : ∀ y, y < x → cut (fun a b : V => a < b) b₀ x f y = f y := fun y hy => by unfold cut; simp [hy]
  have e3 : ∀ z, (∀ y, y < x → X y → (⟨cut (fun a b : V => a < b) b₀ x f, hc⟩ : Fn N V W) y < z) ↔
      ∀ y, y < x → X y → f y < z := fun z => forall₃_congr fun y hy _ => by
    change cut (fun a b : V => a < b) b₀ x f y < z ↔ _; rw [e2 y hy]
  obtain ⟨z, hz, hz'⟩ := hx
  obtain ⟨⟨h0, h1⟩, h2⟩ := hG' (x, ⟨cut (fun a b : V => a < b) b₀ x f, hc⟩) ⟨z, hz, (e3 z).2 hz'⟩
  change (Y (f x) ∧ ∀ y, y < x → X y → f y < f x) ∧ ∀ z, Y z → (∀ y, y < x → X y → f y < z) → f x ≤ z
  rw [e]
  exact ⟨⟨h0, (e3 _).1 h1⟩, fun z hz hz' => h2 z ⟨hz, (e3 z).2 hz'⟩⟩

omit [Small N V] [IWO N V] [Small N K] [IWO N K] in
/-- A copy of `K` in `X`. -/
theorem into_full {X : Fn N V Prop} : Into (full N K) X ↔ ∃ f : Fn N K V, (∀ k, X (f k)) ∧ StrictMono f :=
  ⟨fun ⟨f, h, h'⟩ => ⟨f, fun k => h k trivial, fun a b hab => h' a b trivial trivial hab⟩,
    fun ⟨f, h, h'⟩ => ⟨f, fun k _ => h k, fun _ _ _ _ hab => h' hab⟩⟩

/-- If the values of the maps of the model on proper initial segments are bounded, then every unbounded subset of `K` contains a
copy of `K`. -/
theorem reix_of (ne : Nonempty K) (gt : ∀ k : K, ∃ k', k < k')
    (hb : ∀ (f : Fn N K K) (x : K), ∃ b, ∀ y, y < x → f y < b) : Reix N K := by
  refine ⟨ne, gt, fun U hU => ?_⟩
  obtain ⟨f, hf⟩ := exists_inc ne.some (full N K) U
  have key : ∀ x, U (f x) ∧ ∀ y, y < x → f y < f x := fun x => by
    obtain ⟨b, hb⟩ := hb f x
    obtain ⟨z, hz, hz'⟩ := hU b
    have h1 := (hf x ⟨z, hz', fun y hy _ => (hb y hy).trans_le hz⟩).1
    exact ⟨h1.1, fun y hy => h1.2 y hy trivial⟩
  exact ⟨f, fun k => (key k).1, fun a b hab => (key b).2 a hab⟩

omit [Small N K] [LinearOrder K] [IWO N K] in
theorem ex_full [h : Nonempty K] : ∃ x, full N K x := h.elim fun x => ⟨x, trivial⟩

theorem ex_full_reix (h : Reix N K) : ∃ x, full N K x := h.ne.elim fun x => ⟨x, trivial⟩

theorem ex_full_reg {T : Type} [Cod N T] [Small N T] (h : Reg N T K) : ∃ x, full N K x := h.ne.elim fun x => ⟨x, trivial⟩

end

end Escala

/-! ## Regular index sets -/

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

theorem Reg.reix (h : Reg N T K) : Reix N K := by
  refine Escala.reix_of h.ne (fun k => ?_) fun f x => ?_
  · obtain ⟨b, hb⟩ := h.bdd (fun _ => k) (by fun_prop)
    exact ⟨b, hb h.sq.ne.some⟩
  · obtain ⟨e, he⟩ := h.cov x
    obtain ⟨b, hb⟩ := h.bdd (fun t => f (e t)) (by fun_prop)
    refine ⟨b, fun y hy => ?_⟩
    obtain ⟨t, rfl⟩ := he y hy.le
    exact hb t

theorem reix_om : Reix N (Om N) := by
  refine Escala.reix_of ⟨Om.zero⟩ (fun k => ⟨_, Om.lt_succ_self k⟩) fun f x => ?_
  refine Om.ind (p := fun x => ∃ b, ∀ y, y < x → f y < b) (by fun_prop) ?_ ?_ x
  · exact ⟨Om.zero, fun y hy => (Om.not_lt_zero y hy).elim⟩
  · rintro n ⟨b, hb⟩
    refine ⟨Om.succ (max b (f n)), fun y hy => Om.lt_succ.2 ?_⟩
    rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hy) with h | rfl
    · exact (hb y h).le.trans (le_max_left _ _)
    · exact le_max_right _ _

end

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {L : Fn N (S × Fn N V Prop) Prop}

/-! ## Comparison of well-ordered sets -/

theorem Into.refl (X : Fn N V Prop) : Into X X :=
  ⟨⟨fun x => x, by fun_prop⟩, fun _ h => h, fun _ _ _ _ h => h⟩

theorem Into.trans {V' V'' : Type} [Cod N V'] [Small N V'] [LinearOrder V'] [IWO N V'] [Cod N V''] [Small N V'']
    [LinearOrder V''] [IWO N V''] {X : Fn N V Prop} {Y : Fn N V' Prop} {Z : Fn N V'' Prop} (h : Into X Y) (h' : Into Y Z) :
    Into X Z := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := h'
  exact ⟨⟨fun x => g (f x), by fun_prop⟩, fun x hx => hg _ (hf x hx),
    fun x y hx hy hxy => hg' _ _ (hf x hx) (hf y hy) (hf' x y hx hy hxy)⟩

theorem Into.of_sub {X Y : Fn N V Prop} (h : ∀ x, X x → Y x) : Into X Y :=
  ⟨⟨fun x => x, by fun_prop⟩, h, fun _ _ _ _ h => h⟩

/-- Comparability: `X` is mapped into `Y`, or `Y` is mapped into a proper initial segment of `X`. The hypothesis `hne` excludes the
case that `X` and `V'` are empty and `V` is not, where there are no maps from `V` to `V'`. It has a default proof for `V' = V`, for
nonempty `V'`, and for `X = K` with a regular `K`. -/
theorem Into.cmp {V' : Type} [Cod N V'] [Small N V'] [LinearOrder V'] [IWO N V'] (X : Fn N V Prop) (Y : Fn N V' Prop)
    (hne : (∃ x, X x) ∨ (Nonempty V → Nonempty V') := by
      first
        | exact Or.inr id
        | exact Or.inr fun _ => inferInstance
        | exact Or.inl Escala.ex_full
        | exact Or.inl (Escala.ex_full_reix (by assumption))
        | exact Or.inl (Escala.ex_full_reg (by assumption))) :
    Into X Y ∨ ∃ a, X a ∧ Into Y ⟨fun x => X x ∧ x < a, by fun_prop⟩ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : Df N (fun x : V => (isEmptyElim x : V')) :=
      Df.of_unique (p := fun _ b => b = b) (by fun_prop) fun x => (hV.false x).elim
    exact Or.inl ⟨⟨_, h0⟩, fun x => (hV.false x).elim, fun x => (hV.false x).elim⟩
  rcases isEmpty_or_nonempty V' with hV' | ⟨⟨b₀⟩⟩
  · have h0 : Df N (fun x : V' => (isEmptyElim x : V)) :=
      Df.of_unique (p := fun _ b => b = b) (by fun_prop) fun x => (hV'.false x).elim
    obtain ⟨a, ha⟩ := hne.resolve_right fun h => (h hV).elim hV'.false
    exact Or.inr ⟨a, ha, ⟨_, h0⟩, fun x => (hV'.false x).elim, fun x => (hV'.false x).elim⟩
  obtain ⟨f, hf⟩ := Escala.exists_inc b₀ X Y
  by_cases hall : ∀ x, X x → ∃ z, Y z ∧ ∀ y, y < x → X y → f y < z
  · exact Or.inl ⟨f, fun x hx => (hf x (hall x hx)).1.1, fun x y hx hy hxy => (hf y (hall y hy)).1.2 x hxy hx⟩
  · push Not at hall
    obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := IWO.min (M := N) (p := fun a => X a ∧ ∀ z, Y z → ∃ y, y < a ∧ X y ∧ z ≤ f y)
      (by fun_prop) hall
    have hlow : ∀ x, x < a → X x → ∃ z, Y z ∧ ∀ y, y < x → X y → f y < z := fun x hxa hx => by
      by_contra hn
      push Not at hn
      exact absurd (hmin x ⟨hx, hn⟩) (not_le.2 hxa)
    obtain ⟨g, hg, hg'⟩ := Escala.exists_least (N := N) (W := V) (γ := V') hV.some
      (p := fun z y => y < a ∧ X y ∧ z ≤ f y) (by fun_prop)
    -- `g z` is the point with value `z`
    have key : ∀ z, Y z → (g z < a ∧ X (g z)) ∧ f (g z) = z := fun z hz => by
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hg' z (ha' z hz)
      refine ⟨⟨h1, h2⟩, le_antisymm ((hf _ (hlow _ h1 h2)).2 z hz fun y hy hXy => ?_) h3⟩
      by_contra hn
      exact absurd (h4 y ⟨hy.trans h1, hXy, not_lt.1 hn⟩) (not_le.2 hy)
    refine Or.inr ⟨a, ha, ⟨g, hg⟩, fun z hz => ⟨(key z hz).1.2, (key z hz).1.1⟩, fun z z' hz hz' hzz => ?_⟩
    change g z < g z'
    by_contra hn
    rcases le_iff_lt_or_eq.1 (not_lt.1 hn) with h | h
    · have h1 := (hf _ (hlow _ (key z hz).1.1 (key z hz).1.2)).1.2 _ h (key z' hz').1.2
      rw [(key z hz).2, (key z' hz').2] at h1
      exact absurd h1 (not_lt.2 hzz.le)
    · have h1 := (key z' hz').2
      rw [h, (key z hz).2] at h1
      exact absurd hzz (h1 ▸ lt_irrefl _)

/-- A strictly increasing map of `X` into itself does not decrease any element. In particular `X` is not mapped into a proper
initial segment. -/
theorem Into.not_seg {X : Fn N V Prop} {a : V} (ha : X a) : ¬ Into X ⟨fun x => X x ∧ x < a, by fun_prop⟩ := by
  rintro ⟨f, hf, hf'⟩
  obtain ⟨m, ⟨hm, hm'⟩, hmin⟩ := IWO.min (M := N) (p := fun x => X x ∧ f x < x) (by fun_prop) ⟨a, ha, (hf a ha).2⟩
  exact absurd (hmin (f m) ⟨(hf m hm).1, hf' _ _ (hf m hm).1 hm hm'⟩) (not_le.2 hm')

/-- If the copy of `K` is divided into two parts, one of them contains a copy of `K`. -/
theorem Into.split (hK : Reix N K) {X : Fn N V Prop} (h : Into (Interna.full N K) X) (Y : Fn N V Prop) :
    Into (Interna.full N K) (cap X Y) ∨ Into (Interna.full N K) (sdif X Y) := by
  obtain ⟨f, hf, hf'⟩ := Escala.into_full.1 h
  by_cases hU : ∀ k, ∃ k', k ≤ k' ∧ Y (f k')
  · obtain ⟨g, hg, hg'⟩ := hK.sub ⟨fun k => Y (f k), by fun_prop⟩ hU
    exact Or.inl (Escala.into_full.2 ⟨⟨fun k => f (g k), by fun_prop⟩, fun k => ⟨hf _, hg k⟩, fun a b hab => hf' (hg' hab)⟩)
  · push Not at hU
    obtain ⟨k₀, h0⟩ := hU
    obtain ⟨g, hg, hg'⟩ := hK.sub ⟨fun k => ¬ Y (f k), by fun_prop⟩ fun k =>
      ⟨max k k₀, le_max_left _ _, h0 _ (le_max_right _ _)⟩
    exact Or.inr (Escala.into_full.2 ⟨⟨fun k => f (g k), by fun_prop⟩, fun k => ⟨hf _, hg k⟩, fun a b hab => hf' (hg' hab)⟩)

/-! ## The hierarchy -/

variable (V K S) in
theorem exists_esc : ∃ L : Fn N (S × Fn N V Prop) Prop, Esc K L := by
  let H : S → Fn N S (Fn N (Fn N V Prop) Prop) → Fn N (Fn N V Prop) Prop := fun σ F =>
    ⟨fun X => Into (Interna.full N K) X ∧ ∀ ζ, ζ < σ →
      ∃ c : Fn N K V, StrictMono c ∧ ∀ k k', k < k' → F ζ (ico X (c k) (c k')), by fun_prop⟩
  have hH : Df N (fun z : S × Fn N S (Fn N (Fn N V Prop) Prop) => H z.1 z.2) := Df.lam (by fun_prop) _
  obtain ⟨L, hL, h⟩ := (IWO.wo (M := N) (α := S)).rec_ex (⟨fun _ => True, by fun_prop⟩ : Fn N (Fn N V Prop) Prop) hH
  refine ⟨⟨fun z => L z.1 z.2, by fun_prop⟩, fun σ X => ?_⟩
  obtain ⟨hc, e⟩ := h σ
  change L σ X ↔ Into (Interna.full N K) X ∧ ∀ ζ, ζ < σ →
    ∃ c : Fn N K V, StrictMono c ∧ ∀ k k', k < k' → L ζ (ico X (c k) (c k'))
  rw [e]
  refine and_congr_right fun _ => forall₂_congr fun ζ hζ => ?_
  have e2 : cut (fun a b : S => a < b) ⟨fun _ => True, by fun_prop⟩ σ L ζ = L ζ := by unfold cut; simp [hζ]
  change (∃ c : Fn N K V, StrictMono c ∧ ∀ k k', k < k' →
    cut (fun a b : S => a < b) ⟨fun _ => True, by fun_prop⟩ σ L ζ (ico X (c k) (c k'))) ↔ _
  rw [e2]

theorem Esc.anti (h : Esc K L) {σ τ : S} {X : Fn N V Prop} (hs : τ ≤ σ) (hX : L (σ, X)) : L (τ, X) :=
  (h τ X).2 ⟨((h σ X).1 hX).1, fun ζ hζ => ((h σ X).1 hX).2 ζ (hζ.trans_le hs)⟩

theorem Esc.mono (hK : Reix N K) (h : Esc K L) {σ : S} {X Y : Fn N V Prop} (hXY : Into X Y) (hX : L (σ, X)) : L (σ, Y) := by
  revert X Y
  suffices ∀ σ, ∀ X Y : Fn N V Prop, Into X Y → L (σ, X) → L (σ, Y) from fun {X Y} => this σ X Y
  refine IWO.ind (M := N) (by fun_prop) fun σ ih X Y hXY hX => ?_
  obtain ⟨h1, h2⟩ := (h σ X).1 hX
  refine (h σ Y).2 ⟨h1.trans hXY, fun ζ hζ => ?_⟩
  obtain ⟨c, hc, hc'⟩ := h2 ζ hζ
  obtain ⟨f, hf, hf'⟩ := hXY
  obtain ⟨k₀⟩ := hK.ne
  -- `m k` is the least element of `X` that is not less than `c k`
  obtain ⟨m, hm, hm'⟩ := Escala.exists_least (N := N) (W := V) (γ := K) (c k₀) (p := fun k x => X x ∧ c k ≤ x) (by fun_prop)
  have key : ∀ k k', k < k' → ((X (m k) ∧ c k ≤ m k) ∧ ∀ z, X z ∧ c k ≤ z → m k ≤ z) ∧ m k < c k' := fun k k' hk => by
    obtain ⟨g, hg, -⟩ := Escala.into_full.1 ((h ζ _).1 (hc' k k' hk)).1
    have h3 := hm' k ⟨g k₀, (hg k₀).1, (hg k₀).2.1⟩
    exact ⟨h3, (h3.2 _ ⟨(hg k₀).1, (hg k₀).2.1⟩).trans_lt (hg k₀).2.2⟩
  have key' : ∀ k, (X (m k) ∧ c k ≤ m k) ∧ ∀ z, X z ∧ c k ≤ z → m k ≤ z := fun k =>
    (hK.gt k).elim fun k' hk => (key k k' hk).1
  refine ⟨⟨fun k => f (m k), by fun_prop⟩, fun k k' hk => ?_, fun k k' hk => ?_⟩
  · exact hf' _ _ (key' k).1.1 (key' k').1.1 ((key k k' hk).2.trans_le (key' k').1.2)
  · refine ih ζ hζ (ico X (c k) (c k')) (ico Y (f (m k)) (f (m k'))) ⟨f, fun x hx => ?_, fun x y hx hy hxy => hf' x y hx.1 hy.1 hxy⟩ (hc' k k' hk)
    obtain ⟨hx1, hx2, hx3⟩ := hx
    refine ⟨hf x hx1, ?_, hf' _ _ hx1 (key' k').1.1 (hx3.trans_le (key' k').1.2)⟩
    rcases le_iff_lt_or_eq.1 ((key' k).2 x ⟨hx1, hx2⟩) with h3 | h3
    · exact (hf' _ _ (key' k).1.1 hx1 h3).le
    · rw [h3]

/-- The sequence of cuts for `ζ` in the definition of the hierarchy. -/
def Escala.Cuts (L : Fn N (S × Fn N V Prop) Prop) (K : Type) [Cod N K] [Small N K] [LinearOrder K] (ζ : S) (X : Fn N V Prop) :
    Prop := ∃ c : Fn N K V, StrictMono c ∧ ∀ k k', k < k' → L (ζ, ico X (c k) (c k'))

/-- Cuts that work for unboundedly many of the blocks can be thinned out so that they work for all of them. -/
theorem Escala.cuts_of (hK : Reix N K) {ζ : S} {X : Fn N V Prop} {c : Fn N K V} (hc : StrictMono c)
    {U : Fn N K Prop} (hU : ∀ k, ∃ k', k ≤ k' ∧ U k') (hL : ∀ k, U k → ∀ k', k < k' → L (ζ, ico X (c k) (c k'))) :
    Escala.Cuts L K ζ X := by
  obtain ⟨g, hg, hg'⟩ := hK.sub U hU
  exact ⟨⟨fun k => c (g k), by fun_prop⟩, fun a b hab => hc (hg' hab), fun k k' hk => hL _ (hg k) _ (hg' hk)⟩

theorem Escala.Cuts.anti (h : Esc K L) {ζ ζ' : S} {X : Fn N V Prop} (hs : ζ' ≤ ζ) (hX : Escala.Cuts L K ζ X) :
    Escala.Cuts L K ζ' X :=
  hX.imp fun _ hc => ⟨hc.1, fun k k' hk => h.anti hs (hc.2 k k' hk)⟩

theorem Escala.Cuts.into (hK : Reix N K) (h : Esc K L) {ζ : S} {X : Fn N V Prop} (hX : Escala.Cuts L K ζ X) :
    Into (Interna.full N K) X := by
  obtain ⟨c, _, hc⟩ := hX
  obtain ⟨k⟩ := hK.ne
  obtain ⟨k', hk⟩ := hK.gt k
  exact ((h ζ _).1 (hc k k' hk)).1.trans (Into.of_sub fun x hx => hx.1)

/-- The powers are indecomposable. -/
theorem Esc.split (hK : Reix N K) (h : Esc K L) {σ : S} {X : Fn N V Prop} (hX : L (σ, X)) (Y : Fn N V Prop) :
    L (σ, cap X Y) ∨ L (σ, sdif X Y) := by
  revert X
  suffices ∀ σ, ∀ X : Fn N V Prop, L (σ, X) → L (σ, cap X Y) ∨ L (σ, sdif X Y) from fun {X} => this σ X
  refine IWO.ind (M := N) (by fun_prop) fun σ ih X hX => ?_
  obtain ⟨h1, h2⟩ := (h σ X).1 hX
  -- each `ζ` has cuts in one of the two parts
  have key : ∀ ζ, ζ < σ → Escala.Cuts L K ζ (cap X Y) ∨ Escala.Cuts L K ζ (sdif X Y) := fun ζ hζ => by
    obtain ⟨c, hc, hc'⟩ := h2 ζ hζ
    let U : Fn N K Prop := ⟨fun k => ∀ k', k < k' → L (ζ, ico (cap X Y) (c k) (c k')), by fun_prop⟩
    by_cases hU : ∀ k, ∃ k', k ≤ k' ∧ U k'
    · exact Or.inl (Escala.cuts_of hK hc hU fun k hk => hk)
    · push Not at hU
      obtain ⟨k₀, h0⟩ := hU
      refine Or.inr (Escala.cuts_of hK hc (U := ⟨fun k => k₀ ≤ k, by fun_prop⟩)
        (fun k => ⟨max k k₀, le_max_left _ _, le_max_right _ _⟩) fun k hk k' hkk => ?_)
      have h3 : ¬ ∀ k', k < k' → L (ζ, ico (cap X Y) (c k) (c k')) := h0 k hk
      push Not at h3
      obtain ⟨k₁, hk1, h3⟩ := h3
      -- in the interval up to `min k' k₁` the first part is small
      have hlt : k < min k' k₁ := lt_min hkk hk1
      have hcm : Monotone c := hc.monotone
      rcases ih ζ hζ _ (hc' k _ hlt) with h4 | h4
      · refine (h3 (h.mono hK (Into.of_sub fun x hx => ?_) h4)).elim
        exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2.1, hx.1.2.2.trans_le (hcm (min_le_right _ _))⟩
      · refine h.mono hK (Into.of_sub fun x hx => ?_) h4
        exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2.1, hx.1.2.2.trans_le (hcm (min_le_left _ _))⟩
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  -- a part for which the statement fails contains no copy of `K` or has no cuts for some `ζ`
  have fail : ∀ Z : Fn N V Prop, ¬ L (σ, Z) → ¬ Into (Interna.full N K) Z ∨ ∃ ζ, ζ < σ ∧ ¬ Escala.Cuts L K ζ Z := fun Z hZ => by
    by_contra hn
    push Not at hn
    exact hZ ((h σ Z).2 hn)
  rcases fail _ n1 with f1 | ⟨ζ, hζ, f1⟩ <;> rcases fail _ n2 with f2 | ⟨ζ', hζ', f2⟩
  · exact (h1.split hK Y).elim f1 f2
  · exact (key ζ' hζ').elim (fun h3 => f1 (h3.into hK h)) f2
  · exact (key ζ hζ).elim f1 fun h3 => f2 (h3.into hK h)
  · exact (key (max ζ ζ') (max_lt hζ hζ')).elim (fun h3 => f1 (h3.anti h (le_max_left _ _)))
      fun h3 => f2 (h3.anti h (le_max_right _ _))

/-- Every set that contains a copy of `K` has an exact exponent, if `S` is long enough. -/
theorem Esc.exact (hK : Reix N K) (h : Esc K L) (hS : ∃ σ, ¬ L (σ, Interna.full N V)) {X : Fn N V Prop} (hX : Into (Interna.full N K) X) :
    ∃ σ, L (σ, X) ∧ ∀ τ, σ < τ → ¬ L (τ, X) := by
  obtain ⟨σ, hσ⟩ := hS
  obtain ⟨τ, hτ, hmin⟩ := IWO.min (M := N) (p := fun τ => ¬ L (τ, X)) (by fun_prop)
    ⟨σ, fun h1 => hσ (h.mono hK (Into.of_sub fun _ _ => trivial) h1)⟩
  have h1 : ∃ ζ, ζ < τ ∧ ¬ Escala.Cuts L K ζ X := by
    by_contra hn
    push Not at hn
    exact hτ ((h τ X).2 ⟨hX, hn⟩)
  obtain ⟨ζ, hζ, h2⟩ := h1
  exact ⟨ζ, by_contra fun h3 => absurd (hmin ζ h3) (not_le.2 hζ), fun τ' hτ' h3 => h2 (((h τ' X).1 h3).2 ζ hτ')⟩

end

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- If `L (σ, X)` holds, then the type of `X` is at least the type of the set of the predecessors of `σ`. -/
theorem Escala.seg_into {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S] {L : Fn N (S × Fn N V Prop) Prop}
    (hK : Reix N K) (h : Esc K L) (σ : S) : ∀ X : Fn N V Prop, L (σ, X) →
      Into (⟨fun τ => Interna.full N S τ ∧ τ < σ, by fun_prop⟩ : Fn N S Prop) X := by
  refine IWO.ind (M := N) (p := fun σ => ∀ X : Fn N V Prop, L (σ, X) →
      Into (⟨fun τ => Interna.full N S τ ∧ τ < σ, by fun_prop⟩ : Fn N S Prop) X) ?_ (fun σ ih X hX => ?_) σ
  · have : Df N (fun σ : S => (⟨fun τ => Interna.full N S τ ∧ τ < σ, by fun_prop⟩ : Fn N S Prop)) := Df.lam (by fun_prop) _
    fun_prop
  obtain ⟨h1, h2⟩ := (h σ X).1 hX
  obtain ⟨k⟩ := hK.ne
  obtain ⟨x₀, -, -⟩ := Escala.into_full.1 h1
  rcases Into.cmp (⟨fun τ => Interna.full N S τ ∧ τ < σ, by fun_prop⟩ : Fn N S Prop) X (Or.inr fun _ => ⟨x₀ k⟩) with h3 | ⟨ζ, hζ, h3⟩
  · exact h3
  -- otherwise `X` would be mapped into a proper initial segment of itself
  obtain ⟨c, hc, hc'⟩ := h2 ζ hζ.2
  obtain ⟨k', hk⟩ := hK.gt k
  obtain ⟨k'', hk'⟩ := hK.gt k'
  obtain ⟨g, hg, -⟩ := Escala.into_full.1 ((h ζ _).1 (hc' k' k'' hk')).1
  have h3' : Into X (⟨fun τ => Interna.full N S τ ∧ τ < ζ, by fun_prop⟩ : Fn N S Prop) :=
    h3.trans (Into.of_sub fun x hx => ⟨trivial, hx.2⟩)
  have h4 := h3'.trans (ih ζ hζ.2 _ (hc' k k' hk))
  exact (Into.not_seg (hg k).1 (h4.trans (Into.of_sub fun x hx => ⟨hx.1, hx.2.2.trans_le (hg k).2.1⟩))).elim

/-- If `S` is a regular successor cardinal greater than the size of `V`, then the hierarchy of length `S` does not reach the
end on `V`. -/
theorem Esc.bound {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S] {L : Fn N (S × Fn N V Prop) Prop}
    (hK : Reix N K) (h : Esc K L) (hS : Reg N T S) (hV : Emb N V T) : ∃ σ, ¬ L (σ, Interna.full N V) := by
  by_contra hn
  push Not at hn
  obtain ⟨k⟩ := hK.ne
  have hne := hS.ne
  obtain ⟨x₀, -, -⟩ := Escala.into_full.1 ((h hne.some _).1 (hn hne.some)).1
  rcases Into.cmp (Interna.full N S) (Interna.full N V) (Or.inr fun _ => ⟨x₀ k⟩) with ⟨f, -, hf⟩ | ⟨a, -, h1⟩
  · -- `S` would be an image of `T`
    have h2 : Emb N S V := ⟨f, f.df, StrictMono.injective fun a b hab => hf a b trivial trivial hab⟩
    obtain ⟨g, hg, hg'⟩ := (h2.trans hV).surj
    obtain ⟨b, hb⟩ := hS.bdd g hg
    obtain ⟨t, ht⟩ := hg' b
    exact lt_irrefl _ (ht ▸ hb t)
  · obtain ⟨b, hb⟩ := (hS.reix).gt a
    have h2 := (Escala.seg_into hK h b _ (hn b)).trans h1
    refine Into.not_seg (X := ⟨fun τ => Interna.full N S τ ∧ τ < b, by fun_prop⟩) (a := a) ⟨trivial, hb⟩ (h2.trans ?_)
    exact Into.of_sub fun x hx => ⟨⟨trivial, hx.2.trans hb⟩, hx.2⟩

end

end Interna
