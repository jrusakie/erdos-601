import Interna.Base

/-!
# Maps between sets of a model, finite sets, and the collapse of a well-order

Auxiliary facts for the reading of the sentences of `Interna/Sentencias.lean`. A bijection of the model between two sets is a set of
Kuratowski pairs; here it is compared with the definable bijections of the types of their members. A small well-order of the
model is isomorphic to an ordinal of the model.
-/

namespace Interna.Sentencias
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- The order of the two members does not matter. -/
theorem upair_symm (x y : N) : upair x y = upair y x := set_ext fun z => by rw [mem_upair, mem_upair, or_comm]

/-! ## Maps as sets -/

/-- A set of pairs that is a map from `D` to `R` gives a definable map between the types of the members. -/
theorem map_fn {f D R : N} (h : IsMap f D R) :
    ∃ g : El D → El R, Df N g ∧ ∀ (x : El D) y, pr x.1 y ε f ↔ y = (g x).1 := by
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := El D) (β := El R) (R := fun x y => pr x.1 y.1 ε f) (by fun_prop) fun x => by
    obtain ⟨y, hy, _⟩ := h.tot x.1 x.2
    exact ⟨⟨y, h.ran _ _ x.2 hy⟩, hy⟩
  exact ⟨g, hg, fun x y => ⟨fun h' => h.uniq x.2 h' (hg' x), fun e => e ▸ hg' x⟩⟩

/-- A definable map between the types of the members of `D` and `R` is given by a set of pairs. -/
theorem fn_map {D R : N} {g : El D → El R} (hg : Df N g) :
    ∃ f, IsMap f D R ∧ ∀ (x : El D) y, pr x.1 y ε f ↔ y = (g x).1 := by
  have hd : Df N (fun x : El D => pr x.1 (g x).1) := by fun_prop
  have hm : ∀ {x y : N}, pr x y ε img (fun x : El D => pr x.1 (g x).1) ↔ ∃ h : x ε D, y = (g ⟨x, h⟩).1 := fun {x y} => by
    rw [mem_img hd]
    constructor
    · rintro ⟨x', h⟩
      obtain ⟨rfl, rfl⟩ := pr_inj.1 h
      exact ⟨x'.2, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨⟨x, h⟩, rfl⟩
  refine ⟨img (fun x : El D => pr x.1 (g x).1), ⟨fun p hp => ?_, fun x hx => ⟨_, hm.2 ⟨hx, rfl⟩, fun z hz => ?_⟩,
    fun x y hx h => ?_⟩, fun x y => hm.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩⟩
  · obtain ⟨x, h⟩ := (mem_img hd).1 hp
    exact ⟨_, _, x.2, h⟩
  · obtain ⟨_, h⟩ := hm.1 hz; exact h
  · obtain ⟨_, rfl⟩ := hm.1 h; exact (g _).2

/-- The set `f` is a bijection from `a` onto `b`. -/
structure Bij (f a b : N) : Prop where
  map : IsMap f a b
  inj : ∀ x y z, x ε a → y ε a → pr x z ε f → pr y z ε f → x = y
  sur : ∀ y, y ε b → ∃ x, x ε a ∧ pr x y ε f

/-- The graph `f` of the map `g` is a bijection if and only if `g` is one. -/
theorem bij_iff {f a b : N} {g : El a → El b} (hf : IsMap f a b) (h : ∀ (x : El a) y, pr x.1 y ε f ↔ y = (g x).1) :
    Bij f a b ↔ Function.Bijective g := by
  constructor
  · intro hb
    refine ⟨fun x y e => Subtype.ext (hb.inj _ _ (g x).1 x.2 y.2 ((h x _).2 rfl) ((h y _).2 (congrArg Subtype.val e))),
      fun y => ?_⟩
    obtain ⟨x, hx, h1⟩ := hb.sur y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext ((h ⟨x, hx⟩ _).1 h1).symm⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hf, fun x y z hx hy h1 h2 => ?_, fun y hy => ?_⟩
    · exact congrArg Subtype.val (hi (Subtype.ext (((h ⟨x, hx⟩ z).1 h1).symm.trans ((h ⟨y, hy⟩ z).1 h2))))
    · obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
      exact ⟨x.1, x.2, (h x y).2 (congrArg Subtype.val hx).symm⟩

/-- The model has a bijection from the set `a` onto the set `b`. -/
def EqN (a b : N) : Prop := ∃ g : El a → El b, Df N g ∧ Function.Bijective g

theorem exists_bij_iff {a b : N} : (∃ f, Bij f a b) ↔ EqN a b := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, h⟩ := map_fn hf.map
    exact ⟨g, hg, (bij_iff hf.map h).1 hf⟩
  · rintro ⟨g, hg, hb⟩
    obtain ⟨f, hf, h⟩ := fn_map hg
    exact ⟨f, (bij_iff hf h).2 hb⟩

/-- The inverse of a definable bijection is definable. -/
theorem exists_inv {α β : Type} [Cod N α] [Cod N β] {f : α → β} (hf : Df N f) (hb : Function.Bijective f) :
    ∃ g : β → α, Df N g ∧ (∀ a, g (f a) = a) ∧ ∀ b, f (g b) = b := by
  choose g hg using hb.2
  refine ⟨g, Df.of_unique (p := fun b a => f a = b) (by fun_prop) fun b a => ?_, fun a => hb.1 (hg _), hg⟩
  exact ⟨fun h => hb.1 (h.trans (hg b).symm), fun h => h ▸ hg b⟩

/-! ## Bijections between subsets -/

section
variable {α β : Type} [Cod N α] [Small N α] [Cod N β] [Small N β]

/-- A bijection of the model between two subsets of small types is the restriction of a map between the types. -/
theorem eqN_compr [Nonempty β] {s : α → Prop} {t : β → Prop} (hs : Df N s) (ht : Df N t) :
    EqN (N := N) (compr s) (compr t) ↔ ∃ F : Fn N α β, (∀ a, s a → t (F a)) ∧ (∀ a b, s a → s b → F a = F b → a = b) ∧
      ∀ b, t b → ∃ a, s a ∧ F a = b := by
  have hs' : ∀ a, (cd a : N) ε compr s ↔ s a := fun a => cd_mem_compr hs
  have ht' : ∀ b, (cd b : N) ε compr t ↔ t b := fun b => cd_mem_compr ht
  constructor
  · rintro ⟨g, hg, hi, hj⟩
    obtain ⟨F, hF, hF'⟩ := choice (M := N) (α := α) (β := β)
      (R := fun a b => ∀ u : El (compr s : N), u.1 = cd a → (g u).1 = cd b) (by fun_prop) fun a => by
        by_cases h : s a
        · obtain ⟨b, hb, _⟩ := (mem_compr ht).1 (g ⟨cd a, (hs' a).2 h⟩).2
          exact ⟨b, fun u hu => by rw [← hb]; exact congrArg (fun u => (g u).1) (Subtype.ext hu)⟩
        · exact ⟨Classical.arbitrary β, fun u hu => (h ((hs' a).1 (hu ▸ u.2))).elim⟩
    have hF1 : ∀ a (h : s a), (g ⟨cd a, (hs' a).2 h⟩).1 = cd (F a) := fun a h => hF' a _ rfl
    refine ⟨⟨F, hF⟩, fun a ha => ?_, fun a b ha hb e => ?_, fun b hb => ?_⟩
    · exact (ht' _).1 (hF1 a ha ▸ (g _).2)
    · have e : F a = F b := e
      have h1 := hi (Subtype.ext ((hF1 a ha).trans ((congrArg cd e).trans (hF1 b hb).symm)))
      exact cd_inj.1 (congrArg Subtype.val h1)
    · obtain ⟨u, hu⟩ := hj ⟨cd b, (ht' b).2 hb⟩
      obtain ⟨a, ha, h⟩ := (mem_compr hs).1 u.2
      refine ⟨a, h, cd_inj.1 ((hF' a u ha).symm.trans ?_)⟩
      rw [hu]
  · rintro ⟨F, h1, h2, h3⟩
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := El (compr s : N)) (β := El (compr t : N))
      (R := fun u v => ∀ a, u.1 = cd a → v.1 = cd (F a)) (by fun_prop) fun u => by
        obtain ⟨a, ha, h⟩ := (mem_compr hs).1 u.2
        exact ⟨⟨cd (F a), (ht' _).2 (h1 a h)⟩, fun b hb => congrArg (fun c => cd (F c)) (cd_inj.1 (ha.symm.trans hb))⟩
    refine ⟨g, hg, fun u v e => ?_, fun v => ?_⟩
    · obtain ⟨a, ha, h⟩ := (mem_compr hs).1 u.2
      obtain ⟨b, hb, h'⟩ := (mem_compr hs).1 v.2
      have h4 : (cd (F a) : N) = cd (F b) := by rw [← hg' u a ha, ← hg' v b hb, e]
      exact Subtype.ext (by rw [ha, hb, h2 a b h h' (cd_inj.1 h4)])
    · obtain ⟨b, hb, h⟩ := (mem_compr ht).1 v.2
      obtain ⟨a, ha, rfl⟩ := h3 b h
      exact ⟨⟨cd a, (hs' a).2 ha⟩, Subtype.ext ((hg' _ a rfl).trans hb.symm)⟩

/-- `Eqn` in terms of the sets of the members. -/
theorem eqn_iff [Nonempty α] {s t : Fn N α Prop} : Eqn N s t ↔ EqN (N := N) (compr s) (compr t) :=
  (eqN_compr s.df t.df).symm

end

/-! ## Finite sets -/

/-- The members of a natural number are natural numbers. -/
theorem om_trans (n : Om N) : ∀ x : N, x ε n.1 → x ε omega N := by
  refine Om.ind (p := fun n => ∀ x : N, x ε n.1 → x ε omega N) (by fun_prop) (fun x h => (not_mem_emp x h).elim) ?_ n
  intro n ih x hx
  rcases mem_suc.1 hx with hx | rfl
  · exact ih x hx
  · exact n.2

/-- A natural number is the set of the smaller natural numbers. -/
theorem om_compr (n : Om N) : (compr (fun k : Om N => k < n) : N) = n.1 := by
  refine set_ext fun x => ?_
  rw [mem_compr (by fun_prop)]
  exact ⟨fun ⟨k, hk, h⟩ => (show x = k.1 from hk) ▸ h, fun h => ⟨⟨x, om_trans n x h⟩, rfl, h⟩⟩

/-- **Finite sets.** A subset of a nonempty small type is covered by finitely many terms of a sequence of the model if and only if
there is a bijection of the model between it and a natural number. -/
theorem fnt_iff {α : Type} [Cod N α] [Small N α] [Nonempty α] {s : α → Prop} (hs : Df N s) :
    Fnt N s ↔ ∃ n : Om N, EqN (N := N) (compr s) n.1 := by
  classical
  have : Nonempty (Om N) := ⟨Om.zero⟩
  have key : ∀ (s : α → Prop) (_ : Df N s) (n : Om N), EqN (N := N) (compr s) n.1 ↔ ∃ F : Fn N α (Om N), (∀ a, s a → F a < n) ∧
      (∀ a b, s a → s b → F a = F b → a = b) ∧ ∀ k, k < n → ∃ a, s a ∧ F a = k := fun s hs n => by
    rw [← om_compr n]; exact eqN_compr hs (by fun_prop)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Fnt.ind (M := N) (α := α) (Q := fun s => ∃ n : Om N, ∃ F : Fn N α (Om N), (∀ a, s a → F a < n) ∧
      (∀ a b, s a → s b → F a = F b → a = b) ∧ ∀ k, k < n → ∃ a, s a ∧ F a = k) (by fun_prop) (by
        intro s h0
        exact ⟨Om.zero, ⟨fun _ => Om.zero, by fun_prop⟩, fun a ha => (h0 a ha).elim, fun a _ ha => (h0 a ha).elim,
          fun k hk => (Om.not_lt_zero k hk).elim⟩) (by
        rintro s t a ⟨n, F, h1, h2, h3⟩ ht
        by_cases ha : s a
        · have e : ∀ b, t b ↔ s b := fun b => (ht b).trans ⟨fun h => h.elim id fun e => by rw [e]; exact ha, Or.inl⟩
          exact ⟨n, F, fun b hb => h1 b ((e b).1 hb), fun b c hb hc => h2 b c ((e b).1 hb) ((e c).1 hc),
            fun k hk => (h3 k hk).imp fun b hb => ⟨(e b).2 hb.1, hb.2⟩⟩
        · have G1 : ∀ b, s b → (if b = a then n else F b) = F b := fun b hb => ite_eq_right fun e : b = a => ha (e ▸ hb)
          have G2 : (if a = a then n else F a) = n := ite_eq_left rfl
          refine ⟨Om.succ n, ⟨fun b => if b = a then n else F b, by fun_prop⟩, fun b hb => ?_, fun b c hb hc e => ?_,
            fun k hk => ?_⟩
          · change (if b = a then n else F b) < _
            rcases (ht b).1 hb with hb | rfl
            · rw [G1 b hb]; exact (h1 b hb).trans (Om.lt_succ_self n)
            · rw [G2]; exact Om.lt_succ_self n
          · change (if b = a then n else F b) = if c = a then n else F c at e
            rcases (ht b).1 hb with hb | rfl <;> rcases (ht c).1 hc with hc | rfl
            · rw [G1 b hb, G1 c hc] at e; exact h2 b c hb hc e
            · rw [G1 b hb, G2] at e; exact ((h1 b hb).ne e).elim
            · rw [G1 c hc, G2] at e; exact ((h1 c hc).ne e.symm).elim
            · rfl
          · rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hk) with hk | rfl
            · obtain ⟨b, hb, e⟩ := h3 k hk
              exact ⟨b, (ht b).2 (Or.inl hb), (G1 b hb).trans e⟩
            · exact ⟨a, (ht a).2 (Or.inr rfl), G2⟩) ⟨s, hs⟩ h
    exact ⟨n, (key s hs n).2 hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨F, h1, h2, h3⟩ := (key s hs n).1 hn
    obtain ⟨e, he, he'⟩ := choice (M := N) (α := Om N) (β := α) (R := fun k a => ∀ b, s b → F b = k → a = b) (by fun_prop)
      fun k => by
        by_cases h : ∃ a, s a ∧ F a = k
        · obtain ⟨a, ha, e⟩ := h
          exact ⟨a, fun b hb e' => h2 a b ha hb (e.trans e'.symm)⟩
        · exact ⟨Classical.arbitrary α, fun b hb e => (h ⟨b, hb, e⟩).elim⟩
    exact ⟨n, ⟨e, he⟩, fun a ha => ⟨F a, h1 a ha, he' _ a ha rfl⟩⟩

/-! ## Ordinals -/

/-- `a` is an ordinal of the model: a transitive set that is well ordered by membership. -/
structure Ordl (a : N) : Prop where
  tr : ∀ x y, x ε a → y ε x → y ε a
  wo : WO N (fun x y : El a => x.1 ε y.1)

/-- **The collapse.** A small well-order of the model is isomorphic to an ordinal of the model. -/
theorem exists_ordl (V : Type) [Cod N V] [Small N V] [LinearOrder V] [IWO N V] :
    ∃ a : N, Ordl a ∧ ∃ π : V → El a, Df N π ∧ Function.Bijective π ∧ ∀ x y, x < y ↔ (π x).1 ε (π y).1 := by
  have hw := IWO.wo (M := N) (α := V)
  have hs : ∀ z : V × Fn N V N, ∃ A : N, ∀ x, x ε A ↔ ∃ y : N, x = cd y ∧ ∃ b, b < z.1 ∧ y = z.2 b := fun z => by
    obtain ⟨B, hB⟩ := image_ex (M := N) (f := fun b => z.2 b) (by fun_prop)
    exact compr_ex (p := fun y : N => ∃ b, b < z.1 ∧ y = z.2 b) (by fun_prop) B fun y ⟨b, _, e⟩ => (hB _).2 ⟨y, rfl, b, e⟩
  obtain ⟨p, hp, hp'⟩ := hw.rec_ex (emp : N) (H := fun a F => compr (fun y : N => ∃ b, b < a ∧ y = F b))
    (Df.compr' (p := fun (z : V × Fn N V N) (y : N) => ∃ b, b < z.1 ∧ y = z.2 b) (by fun_prop) hs)
  have hm : ∀ a x, x ε p a ↔ ∃ b, b < a ∧ x = p b := fun a x => by
    obtain ⟨hc, e⟩ := hp' a
    rw [e, mem_compr' (hs (a, ⟨_, hc⟩))]
    have e1 : ∀ b, b < a → cut (fun x y : V => x < y) (emp : N) a p b = p b := fun b hb => by
      unfold cut; exact ite_eq_left hb
    constructor
    · rintro ⟨y, h, b, hb, h1⟩
      exact ⟨b, hb, (show x = y from h).trans (h1.trans (e1 b hb))⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨x, rfl, b, hb, h.trans (e1 b hb).symm⟩
  have lt : ∀ a b, a < b → p a ε p b := fun a b h => (hm b _).2 ⟨a, h, rfl⟩
  have inj : Function.Injective p := fun a b e => by
    rcases lt_trichotomy a b with h | h | h
    · exact (mem_irrefl (p b) (by have := lt a b h; rwa [e] at this)).elim
    · exact h
    · exact (mem_irrefl (p b) (by have := lt b a h; rwa [e] at this)).elim
  have lt' : ∀ a b, a < b ↔ p a ε p b := fun a b => ⟨lt a b, fun h => by
    obtain ⟨c, hc, e⟩ := (hm b _).1 h
    rwa [inj e]⟩
  have hi : ∀ x, x ε img p ↔ ∃ a, x = p a := fun x => mem_img hp
  let π : V → El (img p) := fun a => ⟨p a, (hi _).2 ⟨a, rfl⟩⟩
  have hπ : Df N π := Df.subMk hp _
  have hb : Function.Bijective π := ⟨fun a b e => inj (congrArg Subtype.val e), fun x => by
    obtain ⟨a, ha⟩ := (hi x.1).1 x.2
    exact ⟨a, Subtype.ext ha.symm⟩⟩
  refine ⟨img p, ⟨fun x y hx hy => ?_, ?_⟩, π, hπ, hb, lt'⟩
  · obtain ⟨a, rfl⟩ := (hi x).1 hx
    obtain ⟨b, _, rfl⟩ := (hm a y).1 hy
    exact (hi _).2 ⟨b, rfl⟩
  · obtain ⟨ρ, hρ, _, h2⟩ := exists_inv hπ hb
    have h3 : ∀ x y : El (img p), x.1 ε y.1 ↔ ρ x < ρ y := fun x y => by
      rw [lt', show p (ρ x) = x.1 from congrArg Subtype.val (h2 x), show p (ρ y) = y.1 from congrArg Subtype.val (h2 y)]
    have h4 : (fun x y : El (img p) => x.1 ε y.1) = fun x y => ρ x < ρ y := by
      funext x y; exact propext (h3 x y)
    rw [h4]
    exact hw.pull hρ fun x y e => by rw [← h2 x, e, h2]

end
end Interna.Sentencias
