import Interna.Universal
import Interna.ErdosLibre
import Interna.SentenciasAux

/-!
# The sentences

`ERD` says that some set `X` satisfies `X → (ω)^{<ω}₂`, that is, that an `ω`-Erdős cardinal exists. `UNI` is Problem 601 for
all nonzero limit ordinals. Both are sentences of the language of membership.

The formulas are built from those of `SetLanguage` and `Erdos1176.Sent`: `isOmega w` (`w` is the least inductive set), `ordinal a`
(`a` is transitive and well ordered by membership), `edge f x y` (the Kuratowski pair of `x` and `y` belongs to `f`), `mapsTo f a b`,
`injection f a b`, `surjection f a b` (`f` is a set of Kuratowski pairs that is a map, an injection, a surjection from `a` to `b`),
`adj E x y` (`{x, y} ∈ E`), `bAll a`, `bEx a` (quantifiers over the members of `a`). A formula of arity `n` has the variables
`0, …, n - 1`, and a quantifier binds the last variable of its body, which has one variable more.
-/

namespace Interna
open Puente OAI.PartitionConsistency

open OAI.PartitionConsistency.Formula OAI.PartitionConsistency.SetLanguage Erdos1176.Sent

namespace Sentencias

/-- `a` is a nonzero limit ordinal: `a` is an ordinal, it has a member, and each member of `a` belongs to a member of `a`. -/
def limitOrdinal {n} (a : Fin n) : Formula n :=
  rename ![a] ((ordinal 0).conj ((SetLanguage.nonempty 0).conj (bAll 0 (bEx 0 (.mem 1 2)))) : Formula 1)

/-- `f` is a bijection from `a` onto `b`. -/
def bijection {n} (f a b : Fin n) : Formula n := (injection f a b).conj (surjection f a b)

/-- There is a bijection from `a` onto `b`: the two sets have the same number of elements. -/
def equinumerous {n} (a b : Fin n) : Formula n := rename ![a, b] (.ex (bijection 2 0 1) : Formula 2)

/-- `s` is finite: there is a bijection from `s` onto a member of `w`. Here `w` is `ω`. -/
def finite {n} (s w : Fin n) : Formula n := rename ![s, w] (bEx 1 (equinumerous 0 2) : Formula 2)

/-- `f` is an isomorphism from `a` onto `b` for the orders given by membership: a bijection such that `x ∈ y ↔ f(x) ∈ f(y)` for
`x, y ∈ a`. Variables: `0 = f`, `1 = a`, `2 = b`, `3 = x`, `4 = y`, `5 = f(x)`, `6 = f(y)`. -/
def isomorphism {n} (f a b : Fin n) : Formula n :=
  rename ![f, a, b] ((bijection 0 1 2).conj
    (bAll 1 (bAll 1 (.all (.all ((edge 0 3 5).imp ((edge 0 4 6).imp ((Formula.mem 3 4).iff (.mem 5 6)))))))) : Formula 3)

/-- `f` is an injective function from `w` to `a` with `{f(n), f(n + 1)} ∈ E` for all `n ∈ w`. Here `w` is `ω`.
Variables: `0 = f`, `1 = w`, `2 = a`, `3 = E`, `4 = n`, `5 = n + 1`, `6 = f(n)`, `7 = f(n + 1)`. -/
def path {n} (f w a E : Fin n) : Formula n :=
  rename ![f, w, a, E] ((injection 0 1 2).conj
    (bAll 1 (.all (.all (.all ((successor 5 4).imp ((edge 0 4 6).imp ((edge 0 5 7).imp (adj 3 6 7)))))))) : Formula 4)

/-- `Y` contains no two different elements `x`, `y` with `{x, y} ∈ E`. Variables: `0 = Y`, `1 = E`, `2 = x`, `3 = y`. -/
def independent {n} (Y E : Fin n) : Formula n :=
  rename ![Y, E] (bAll 0 (bAll 0 ((Formula.equal 2 3).neg.imp (adj 1 2 3).neg)) : Formula 2)

end Sentencias

open Sentencias

/-- There is a set `X` such that for each set `C` there is an infinite subset `H` of `X` with the property that membership of finite
subsets of `H` in `C` depends only on the number of elements. Variables: `0 = ω`, `1 = X`, `2 = C`, `3 = H`, `4 = s`, `5 = t`. -/
def ERD : Sentence :=
  .all ((isOmega 0).imp (.ex (.all (.ex ((subset 3 1).conj ((finite 3 0).neg.conj
    (.all (.all ((subset 4 3).imp ((subset 5 3).imp ((finite 4 0).imp ((finite 5 0).imp ((equinumerous 4 5).imp
      ((Formula.mem 4 2).iff (.mem 5 2)))))))))))))))

/-- For every nonzero limit ordinal `α` and every set `E` of unordered pairs there is an injective sequence of elements of `α` in which
consecutive terms form a pair in `E`, or a subset of `α` that contains no two different elements that form a pair in `E` and is
order isomorphic to `α`. Variables: `0 = ω`, `1 = α`, `2 = E`; then `3` is the sequence, or `3 = Y` is the subset and `4` is an
isomorphism from `α` onto `Y`. (The set `E` is arbitrary; only its members `{a, b}` with `a, b ∈ α` and `a ≠ b` matter.) -/
def UNI : Sentence :=
  .all ((isOmega 0).imp (.all ((limitOrdinal 1).imp (.all
    ((Formula.ex (path 3 0 1 2)).disj (.ex ((subset 3 1).conj ((independent 3 2).conj (.ex (isomorphism 4 1 3))))))))))

/-! ## Reading the formulas in a model -/

namespace Sentencias

section
variable {N : Type} [SetModel N] {n : ℕ} (v : Fin n → N)

theorem rd_injection' (f d r : Fin n) : Realize SetModel.E v (injection f d r) ↔ IsMap (v f) (v d) (v r) ∧
    ∀ x y z, x ε v d → y ε v d → pr x z ε v f → pr y z ε v f → x = y := by
  simp only [rd_injection, rd_mapsTo', isPr_iff, exists_eq_right]

theorem rd_surjection' (f d r : Fin n) : Realize SetModel.E v (surjection f d r) ↔ IsMap (v f) (v d) (v r) ∧
    ∀ y, y ε v r → ∃ x, x ε v d ∧ pr x y ε v f := by
  simp only [surjection, realize_rename, Realize, rd_mapsTo', rd_edge']
  rfl

theorem rd_bijection (f a b : Fin n) : Realize SetModel.E v (bijection f a b) ↔ Bij (v f) (v a) (v b) := by
  simp only [bijection, Realize, rd_injection', rd_surjection']
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.map, h.inj⟩, h.map, h.sur⟩⟩

theorem rd_equinumerous (a b : Fin n) : Realize SetModel.E v (equinumerous a b) ↔ EqN (v a) (v b) := by
  simp only [equinumerous, realize_rename, Realize, rd_bijection]
  exact exists_bij_iff

theorem rd_finite (s w : Fin n) : Realize SetModel.E v (finite s w) ↔ ∃ m, m ε v w ∧ EqN (v s) m := by
  simp only [finite, realize_rename, rd_bEx, rd_equinumerous]
  rfl

theorem rd_subset' (a b : Fin n) : Realize SetModel.E v (subset a b) ↔ ∀ x, x ε v a → x ε v b := rd_subset v a b

theorem rd_ordinal (a : Fin n) : Realize SetModel.E v (ordinal a) ↔ Ordl (v a) := by
  simp only [ordinal, Realize, rd_transitiveSet, rd_membershipLinear, rd_membershipWellFounded]
  constructor
  · rintro ⟨h1, ⟨_, h3, h4⟩, _⟩
    refine ⟨h1, ?_⟩
    exact {
      df := by fun_prop
      irrefl := fun x => mem_irrefl _
      trans := fun {x y z} h h' => h3 _ _ _ x.2 y.2 z.2 h h'
      tri := fun x y => by
        rcases h4 _ _ x.2 y.2 with h | h | h
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      min := fun {p} hp hne => by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨_, hy, h'⟩ := foundation' (x := compr (M := N) p) ⟨_, (cd_mem_compr hp).2 hx⟩
        obtain ⟨b, rfl, hb⟩ := (mem_compr hp).1 hy
        exact ⟨b, hb, fun d hd h => h' _ h ((cd_mem_compr hp).2 hd)⟩ }
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨fun x _ => mem_irrefl x, fun x y z hx hy hz h h' => h2.trans (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (c := ⟨z, hz⟩) h h',
      fun x y hx hy => ?_⟩, fun s _ hs => (foundation' hs).imp fun x hx => ⟨hx.1, fun y hy h => hx.2 y h hy⟩⟩
    rcases h2.tri ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inr h)

theorem rd_limitOrdinal (a : Fin n) : Realize SetModel.E v (limitOrdinal a) ↔
    Ordl (v a) ∧ (∃ x, x ε v a) ∧ ∀ x, x ε v a → ∃ y, y ε v a ∧ x ε y := by
  simp only [limitOrdinal, realize_rename, Realize, rd_ordinal, rd_nonempty, rd_bAll, rd_bEx]
  rfl

theorem rd_independent (Y e : Fin n) : Realize SetModel.E v (independent Y e) ↔
    ∀ x, x ε v Y → ∀ y, y ε v Y → x ≠ y → ¬ upair x y ε v e := by
  simp only [independent, realize_rename, Realize, rd_bAll, rd_adj]
  rfl

theorem rd_isomorphism (f a b : Fin n) : Realize SetModel.E v (isomorphism f a b) ↔ Bij (v f) (v a) (v b) ∧
    ∀ x, x ε v a → ∀ y, y ε v a → ∀ z w, pr x z ε v f → pr y w ε v f → (x ε y ↔ z ε w) := by
  simp only [isomorphism, realize_rename, Realize, rd_bijection, rd_bAll, rd_edge', ← iff_def]
  rfl

theorem rd_path (f w a e : Fin n) : Realize SetModel.E v (path f w a e) ↔ (IsMap (v f) (v w) (v a) ∧
    ∀ x y z, x ε v w → y ε v w → pr x z ε v f → pr y z ε v f → x = y) ∧
    ∀ m, m ε v w → ∀ m' x y, m' = suc m → pr m x ε v f → pr m' y ε v f → upair x y ε v e := by
  simp only [path, realize_rename, Realize, rd_injection', rd_bAll, rd_edge', rd_successor', rd_adj]
  rfl

end

section
variable {N : Type} [SetModel N]

/-- There is an isomorphism between two sets ordered by membership if and only if the types of their members are isomorphic. -/
theorem iso_iff {a b : N} : (∃ f, Bij f a b ∧ ∀ x, x ε a → ∀ y, y ε a → ∀ z w, pr x z ε f → pr y w ε f → (x ε y ↔ z ε w)) ↔
    ∃ g : El a → El b, Df N g ∧ Function.Bijective g ∧ ∀ x y : El a, x.1 ε y.1 ↔ (g x).1 ε (g y).1 := by
  constructor
  · rintro ⟨f, hf, hi⟩
    obtain ⟨g, hg, h⟩ := map_fn hf.map
    exact ⟨g, hg, (bij_iff hf.map h).1 hf, fun x y => hi _ x.2 _ y.2 _ _ ((h x _).2 rfl) ((h y _).2 rfl)⟩
  · rintro ⟨g, hg, hb, hi⟩
    obtain ⟨f, hf, h⟩ := fn_map hg
    refine ⟨f, (bij_iff hf h).2 hb, fun x hx y hy z w h1 h2 => ?_⟩
    rw [(h ⟨x, hx⟩ z).1 h1, (h ⟨y, hy⟩ w).1 h2]
    exact hi ⟨x, hx⟩ ⟨y, hy⟩

/-- The paths in terms of the maps of the model. -/
theorem path_iff {a e : N} : (∃ f, (IsMap f (omega N) a ∧
    ∀ x y z, x ε omega N → y ε omega N → pr x z ε f → pr y z ε f → x = y) ∧
    ∀ m, m ε omega N → ∀ m' x y, m' = suc m → pr m x ε f → pr m' y ε f → upair x y ε e) ↔
    ∃ g : Om N → El a, Df N g ∧ Function.Injective g ∧ ∀ m, upair (g m).1 (g (Om.succ m)).1 ε e := by
  constructor
  · rintro ⟨f, ⟨hf, hi⟩, h1⟩
    obtain ⟨g, hg, h⟩ := map_fn hf
    refine ⟨g, hg, fun x y e => Subtype.ext (hi _ _ (g x).1 x.2 y.2 ((h x _).2 rfl) ((h y _).2 (congrArg Subtype.val e))),
      fun m => h1 m.1 m.2 _ _ _ rfl ((h m _).2 rfl) ((h (Om.succ m) _).2 rfl)⟩
  · rintro ⟨g, hg, hi, h1⟩
    obtain ⟨f, hf, h⟩ := fn_map hg
    refine ⟨f, ⟨hf, fun x y z hx hy h2 h3 => ?_⟩, fun m hm m' x y hm' h2 h3 => ?_⟩
    · exact congrArg Subtype.val (hi (Subtype.ext (((h ⟨x, hx⟩ z).1 h2).symm.trans ((h ⟨y, hy⟩ z).1 h3))))
    · subst hm'
      rw [(h ⟨m, hm⟩ x).1 h2, (h (Om.succ ⟨m, hm⟩) y).1 h3]
      exact h1 ⟨m, hm⟩

theorem rd_ERD : Realize (SetModel.E (M := N)) Fin.elim0 ERD ↔ ∃ X : N, ∀ C : N, ∃ H, (∀ x, x ε H → x ε X) ∧
    (¬ ∃ m, m ε omega N ∧ EqN H m) ∧ ∀ s t, (∀ x, x ε s → x ε H) → (∀ x, x ε t → x ε H) →
      (∃ m, m ε omega N ∧ EqN s m) → (∃ m, m ε omega N ∧ EqN t m) → EqN s t → (s ε C ↔ t ε C) := by
  simp only [ERD, Realize, rd_isOmega, rd_subset', rd_finite, rd_equinumerous, ← iff_def]
  constructor
  · intro h; exact h _ rfl
  · rintro h _ rfl; exact h

theorem rd_UNI : Realize (SetModel.E (M := N)) Fin.elim0 UNI ↔ ∀ a : N,
    (Ordl a ∧ (∃ x, x ε a) ∧ ∀ x, x ε a → ∃ y, y ε a ∧ x ε y) → ∀ e : N,
      (∃ g : Om N → El a, Df N g ∧ Function.Injective g ∧ ∀ m, upair (g m).1 (g (Om.succ m)).1 ε e) ∨
      ∃ Y, (∀ x, x ε Y → x ε a) ∧ (∀ x, x ε Y → ∀ y, y ε Y → x ≠ y → ¬ upair x y ε e) ∧
        ∃ g : El a → El Y, Df N g ∧ Function.Bijective g ∧ ∀ x y : El a, x.1 ε y.1 ↔ (g x).1 ε (g y).1 := by
  simp only [← path_iff, ← iso_iff]
  simp only [UNI, Realize, rd_isOmega, rd_limitOrdinal, rd_subset', rd_path, rd_independent, rd_isomorphism]
  constructor
  · intro h; exact h _ rfl
  · rintro h _ rfl; exact h

end

end Sentencias

section
variable {N : Type} [SetModel N]

/-- `ERD` holds in a model if and only if some nonempty set `x` of the model satisfies `x → (ω)^{<ω}₂`. (For the empty set the relation
`Erd` holds trivially, since there are no maps from the natural numbers to it.) -/
theorem realize_ERD : Realize (SetModel.E (M := N)) Fin.elim0 ERD ↔ ∃ x : N, Nonempty (El x) ∧ Erd N (El x) := by
  rw [rd_ERD]
  refine exists_congr fun X => ⟨fun h => ?_, ?_⟩
  · have hne : Nonempty (El X) := by
      by_contra h0
      obtain ⟨H, h1, h2, _⟩ := h emp
      have h3 : ∀ x, ¬ x ε H := fun x hx => h0 ⟨⟨x, h1 x hx⟩⟩
      have h4 : H = emp := set_ext fun x => ⟨fun hx => (h3 x hx).elim, fun hx => (not_mem_emp x hx).elim⟩
      exact h2 ⟨emp, Om.zero.2, by rw [h4]; exact ⟨fun x => x, by fun_prop, Function.bijective_id⟩⟩
    refine ⟨hne, fun C => ?_⟩
    obtain ⟨C', hC⟩ := sep' (M := N) (p := fun S => C ⟨fun a : El X => a.1 ε S, by fun_prop⟩)
      (C.df.comp (Df.lam (h := fun (S : N) (a : El X) => a.1 ε S) (by fun_prop) fun S => by fun_prop)) (pow X)
    obtain ⟨H, h1, h2, h3⟩ := h C'
    let H' : Fn N (El X) Prop := ⟨fun a => a.1 ε H, by fun_prop⟩
    have hH : (compr H' : N) = H := set_ext fun x => (mem_compr H'.df).trans
      ⟨fun ⟨a, e, ha⟩ => (show x = a.1 from e) ▸ ha, fun hx => ⟨⟨x, h1 x hx⟩, rfl, hx⟩⟩
    have key : ∀ s : Fn N (El X) Prop, (compr s ε C' ↔ C s) := fun s => by
      have e : (⟨fun a : El X => a.1 ε (compr s : N), by fun_prop⟩ : Fn N (El X) Prop) = s :=
        Fn.ext' fun a => propext (cd_mem_compr s.df)
      rw [hC, e]
      refine and_iff_right (mem_pow.2 fun x hx => ?_)
      obtain ⟨a, rfl, _⟩ := (mem_compr s.df).1 hx
      exact a.2
    have sub : ∀ s : Fn N (El X) Prop, (∀ x, s x → H' x) → ∀ x, x ε (compr s : N) → x ε H := fun s hs x hx => by
      obtain ⟨a, rfl, ha⟩ := (mem_compr s.df).1 hx
      exact hs a ha
    have fin : ∀ s : Fn N (El X) Prop, Fnt N s → ∃ m, m ε omega N ∧ EqN (compr s) m := fun s hs => by
      obtain ⟨n, hn⟩ := (fnt_iff s.df).1 hs
      exact ⟨n.1, n.2, hn⟩
    refine ⟨H', fun hf => h2 ?_, fun s t hs ht hfs hft he => ?_⟩
    · have := fin H' hf
      rwa [hH] at this
    · rw [← key s, ← key t]
      exact h3 _ _ (sub s hs) (sub t ht) (fin s hfs) (fin t hft) (eqn_iff.1 he)
  · rintro ⟨hne, h⟩ C
    obtain ⟨H, h1, h2⟩ := h ⟨fun s => compr s ε C, by fun_prop⟩
    refine ⟨compr H, fun x hx => ?_, ?_, fun s t hs ht => ?_⟩
    · obtain ⟨a, rfl, _⟩ := (mem_compr H.df).1 hx
      exact a.2
    · rintro ⟨m, hm, he⟩
      exact h1 ((fnt_iff H.df).2 ⟨⟨m, hm⟩, he⟩)
    · have sub : ∀ s : N, (∀ x, x ε s → x ε (compr H : N)) → ∃ s' : Fn N (El X) Prop, s = compr s' ∧ ∀ a, s' a → H a :=
        fun s hs => by
          refine ⟨⟨fun a => a.1 ε s, by fun_prop⟩, set_ext fun x => ?_, fun a ha => (cd_mem_compr H.df).1 (hs a.1 ha)⟩
          rw [mem_compr (by fun_prop)]
          constructor
          · intro hx
            obtain ⟨a, rfl, _⟩ := (mem_compr H.df).1 (hs x hx)
            exact ⟨a, rfl, hx⟩
          · rintro ⟨a, rfl, ha⟩; exact ha
      obtain ⟨s', rfl, hs'⟩ := sub s hs
      obtain ⟨t', rfl, ht'⟩ := sub t ht
      rintro ⟨m, hm, h3⟩ ⟨m', hm', h4⟩ h5
      exact h2 s' t' hs' ht' ((fnt_iff s'.df).2 ⟨⟨m, hm⟩, h3⟩) ((fnt_iff t'.df).2 ⟨⟨m', hm'⟩, h4⟩) (eqn_iff.2 h5)

theorem realize_UNI : Realize (SetModel.E (M := N)) Fin.elim0 UNI ↔ Uni N := by
  rw [rd_UNI]
  constructor
  · intro h V _ _ _ _ hL g hs hr
    obtain ⟨a, ha, π, hπ, hb, hlt⟩ := exists_ordl (N := N) V
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_inv hπ hb
    -- the edges, as unordered pairs of members of the ordinal
    have : Fact (Df N (fun z : V × V => g z)) := ⟨g.df⟩
    have hd : Df N (fun z : {z : V × V // g z} => upair (π z.1.1).1 (π z.1.2).1) := by fun_prop
    have he : ∀ x y, upair (π x).1 (π y).1 ε img (fun z : {z : V × V // g z} => upair (π z.1.1).1 (π z.1.2).1) ↔ g (x, y) := by
      intro x y
      rw [mem_img hd]
      constructor
      · rintro ⟨⟨⟨u, w⟩, huw⟩, e⟩
        have J : ∀ {x y : V}, (π x).1 = (π y).1 → x = y := fun h => hb.1 (Subtype.ext h)
        rcases upair_eq e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [J e1, J e2]; exact huw
        · rw [J e1, J e2]; exact hs _ _ huw
      · exact fun h => ⟨⟨(x, y), h⟩, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hL.1
    have hl : ∀ x, x ε a → ∃ y, y ε a ∧ x ε y := fun x hx => by
      obtain ⟨y, _, hy⟩ := hL.2 (ρ ⟨x, hx⟩) trivial
      rw [hlt, h2] at hy
      exact ⟨_, (π y).2, hy⟩
    rcases h a ⟨ha, ⟨_, (π x₀).2⟩, hl⟩ (img (fun z : {z : V × V // g z} => upair (π z.1.1).1 (π z.1.2).1)) with
      ⟨k, hk, hi, h3⟩ | ⟨Y, h3, h4, k, hk, hkb, hk'⟩
    · refine (hr ⟨⟨fun n => ρ (k n), by fun_prop⟩, fun m n e => hi ?_, fun n => ?_⟩).elim
      · have e : ρ (k m) = ρ (k n) := e
        rw [← h2 (k m), e, h2]
      · have := h3 n
        rw [← h2 (k n), ← h2 (k (Om.succ n))] at this
        exact (he _ _).1 this
    · refine ⟨⟨fun x => (π x).1 ε Y, by fun_prop⟩, fun x y hx hy hxy hg => ?_, ⟨fun x => ρ ⟨(k (π x)).1, h3 _ (k (π x)).2⟩,
        by fun_prop⟩, fun x _ => ?_, fun x y _ _ hxy => ?_⟩
      · exact h4 _ hx _ hy (fun e => hxy (hb.1 (Subtype.ext e))) ((he x y).2 hg)
      · change (π (ρ ⟨(k (π x)).1, h3 _ (k (π x)).2⟩)).1 ε Y
        rw [h2]; exact (k (π x)).2
      · change ρ ⟨(k (π x)).1, h3 _ (k (π x)).2⟩ < ρ ⟨(k (π y)).1, h3 _ (k (π y)).2⟩
        rw [hlt, h2, h2]
        exact (hk' _ _).1 ((hlt x y).1 hxy)
  · rintro h a ⟨ha, ⟨x₀, hx₀⟩, hl⟩ e
    let _ : LinearOrder (El a) := ha.wo.lin
    have : IWO N (El a) := ha.wo.iwo
    have hlt : ∀ x y : El a, x < y ↔ x.1 ε y.1 := fun _ _ => Iff.rfl
    refine or_iff_not_imp_left.2 fun hr => ?_
    obtain ⟨Y, h1, f, h2, h3⟩ := h (El a) ⟨⟨⟨x₀, hx₀⟩, trivial⟩, fun x _ => by
        obtain ⟨y, hy, hxy⟩ := hl x.1 x.2
        exact ⟨⟨y, hy⟩, trivial, hxy⟩⟩ ⟨fun z => z.1 ≠ z.2 ∧ upair z.1.1 z.2.1 ε e, by simp only [ne_eq]; fun_prop⟩
      (fun x y hxy => ⟨hxy.1.symm, by rw [upair_symm]; exact hxy.2⟩) (by
        rintro ⟨f, hf, h1⟩
        exact hr ⟨f, f.df, hf, fun n => (h1 n).2⟩)
    have hd : Df N (fun x : El a => (f x).1) := by fun_prop
    have hY : ∀ x, x ε img (fun x : El a => (f x).1) → ∃ y, x = (f y).1 := fun x hx => (mem_img hd).1 hx
    have hm : ∀ x y : El a, x < y ↔ f x < f y := fun x y => ⟨h3 x y trivial trivial, fun hxy => by
      rcases lt_trichotomy x y with h | h | h
      · exact h
      · exact (lt_irrefl _ (h ▸ hxy)).elim
      · exact (lt_asymm hxy (h3 y x trivial trivial h)).elim⟩
    refine ⟨img (fun x : El a => (f x).1), fun x hx => ?_, fun x hx y hy hxy h4 => ?_,
      fun x => ⟨(f x).1, (mem_img hd).2 ⟨x, rfl⟩⟩, Df.subMk hd _, ⟨fun x y e1 => ?_, fun y => ?_⟩, hm⟩
    · obtain ⟨y, rfl⟩ := hY x hx; exact (f y).2
    · obtain ⟨u, rfl⟩ := hY x hx
      obtain ⟨w, rfl⟩ := hY y hy
      have h5 : f u ≠ f w := fun e1 => hxy (congrArg Subtype.val e1)
      exact h1 _ _ (h2 u trivial) (h2 w trivial) h5 ⟨h5, h4⟩
    · have e1 : f x = f y := Subtype.ext (congrArg (fun z : El (img (fun x : El a => (f x).1)) => z.1) e1)
      rcases lt_trichotomy x y with h | h | h
      · exact ((h3 x y trivial trivial h).ne e1).elim
      · exact h
      · exact ((h3 y x trivial trivial h).ne e1.symm).elim
    · obtain ⟨x, hx⟩ := hY y.1 y.2
      exact ⟨x, Subtype.ext hx.symm⟩

end

end Interna
