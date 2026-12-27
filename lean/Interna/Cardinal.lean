import Interna.CardinalAux

/-!
# A strong limit of countable cofinality

`θ` is the limit of a sequence of ordinals `g 0 < g 1 < …` such that `g (n + 1)` has at least as many elements as there are subsets of `g n`. If the countable subsets
of `θ` have small constructible covers, then `2 ^ θ` is the successor cardinal of `θ`: a subset of `θ` is determined by the sequence of codes of its parts below `g n`;
such a sequence `x₀` is determined by a constructible subset of `θ`, by the size `δ` of a cover, and by a sequence of elements less than `δ`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- `g` is a strictly increasing sequence with limit `θ`, and there are at most `g (n + 1)` subsets of `g n`. -/
structure Stl (N : Type) [SetModel N] (θ : Od N) (g : Om N → Od N) : Prop where
  df : Df N g
  inf : Emb N (Om N) {z : Od N // z < g Om.zero}
  lt : ∀ n, g n < θ
  mono : ∀ n, g n < g (Om.succ n)
  cof : ∀ x, x < θ → ∃ n, x < g n
  pow : ∀ n, Emb N (Fn N {z : Od N // z < g n} Prop) {z : Od N // z < g (Om.succ n)}

theorem exists_stl (N : Type) [SetModel N] : ∃ (θ : Od N) (g : Om N → Od N), Stl N θ g := by
  obtain ⟨f, hf, hf'⟩ := BajaL.exists_od (N := N) (T := Om N)
  obtain ⟨w, hw⟩ := Od.bdd hf
  obtain ⟨p, hp, hp'⟩ := Cardinal.exists_pwf N
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := N) w (F := fun _ y => p y) (by fun_prop)
  obtain ⟨b, hb⟩ := Od.bdd hg
  obtain ⟨θ, h1, h2⟩ := Od.least (p := fun b => ∀ n, g n < b) (by fun_prop) ⟨b, hb⟩
  have mono : ∀ n, g n < g (Om.succ n) := fun n => by rw [gs]; exact (hp' _).1
  refine ⟨θ, g, hg, ?_, h1, mono, fun x hx => ?_, fun n => ?_⟩
  · rw [g0]
    exact ⟨fun n => ⟨f n, hw n⟩, by fun_prop, fun a b e =>
      hf'.injective (congrArg (fun z : {z : Od N // z < w} => z.1) e)⟩
  · have := h2 x hx
    push Not at this
    obtain ⟨n, hn⟩ := this
    exact ⟨_, hn.trans_lt (mono n)⟩
  · rw [gs]; exact (hp' _).emb

theorem Stl.lim {θ : Od N} {g : Om N → Od N} (h : Stl N θ g) : ∀ x, x < θ → ∃ y, x < y ∧ y < θ := fun x hx => by
  obtain ⟨n, hn⟩ := h.cof x hx
  exact ⟨g n, hn, h.lt n⟩

theorem Stl.big {θ : Od N} {g : Om N → Od N} (h : Stl N θ g) : ¬ Emb N {z : Od N // z < θ} (Fn N (Om N) Prop) := fun he =>
  Cardinal.not_pow ((h.pow (Om.succ Om.zero)).trans ((Cardinal.emb_lt (h.lt _).le).trans
    (he.trans (h.inf.pow.trans (h.pow Om.zero)))))

namespace Cardinal
variable {θ : Od N} {g : Om N → Od N}

/-- For each `n` the part below `g n` of a subset of `θ` has a code less than `θ`. -/
theorem exists_part (h : Stl N θ g) (n : Om N) : ∃ e : Fn N (Fn N {z : Od N // z < θ} Prop) {z : Od N // z < θ},
    ∀ A A', e A = e A' → ∀ z : {z : Od N // z < θ}, z.1 < g n → (A z ↔ A' z) := by
  let r : Fn N {z : Od N // z < θ} Prop → Fn N {z : Od N // z < g n} Prop := fun A =>
    ⟨fun z => A ⟨z.1, z.2.trans (h.lt n)⟩, by fun_prop⟩
  have hr : Df N r := Df.lam (by fun_prop) _
  obtain ⟨f, hf, hf'⟩ := (h.pow n).trans (emb_lt (h.lt (Om.succ n)).le)
  refine ⟨⟨fun A => f (r A), by fun_prop⟩, fun A A' e z hz => ?_⟩
  exact iff_of_eq (congrFun (congrArg Fn.toFun (hf' e : r A = r A')) ⟨z.1, hz⟩)

/-- A subset of `θ` is determined by a sequence of elements of `θ`. -/
theorem pow_seq (h : Stl N θ g) : Emb N (Fn N {z : Od N // z < θ} Prop) (Fn N (Om N) {z : Od N // z < θ}) := by
  have hg := h.df
  obtain ⟨e, he, he'⟩ := choice (M := N) (α := Om N) (β := Fn N (Fn N {z : Od N // z < θ} Prop) {z : Od N // z < θ})
    (R := fun n e => ∀ A A', e A = e A' → ∀ z : {z : Od N // z < θ}, z.1 < g n → (A z ↔ A' z)) (by fun_prop) (exists_part h)
  have hd : ∀ A : Fn N {z : Od N // z < θ} Prop, Df N (fun n => e n A) := fun A => by fun_prop
  refine ⟨fun A => ⟨fun n => e n A, hd A⟩, Df.lam (by fun_prop) hd, fun A A' e' => Fn.ext' fun z => propext ?_⟩
  obtain ⟨n, hn⟩ := h.cof z.1 z.2
  exact he' n A A' (congrFun (congrArg Fn.toFun e') n) z hn

/-- For each `δ < θ` the sequences of elements less than `δ` have codes less than `θ`. -/
theorem exists_seq (h : Stl N θ g) (δ : {z : Od N // z < θ}) : ∃ c : Fn N (Fn N (Om N) {z : Od N // z < θ}) {z : Od N // z < θ},
    ∀ t t', (∀ n, t n < δ) → (∀ n, t' n < δ) → c t = c t' → t = t' := by
  obtain ⟨n, hn⟩ := h.cof δ.1 δ.2
  have hle : g Om.zero ≤ g n := Om.mono_of_succ (r := fun a b : Od N => a ≤ b) h.df (by fun_prop) le_refl le_trans
    (fun n => (h.mono n).le) (Om.zero_le n)
  have hinf : Emb N (Om N) {z : Od N // z < g n} := h.inf.trans (emb_lt hle)
  let r : Fn N (Om N) {z : Od N // z < θ} → Fn N (Om N × {z : Od N // z < g n}) Prop := fun t =>
    ⟨fun z => (t z.1).1 = z.2.1, by fun_prop⟩
  have hr : Df N r := Df.lam (by fun_prop) _
  obtain ⟨f, hf, hf'⟩ := (((Sq.of_inf hinf).le_prod hinf (Emb.refl _)).pow.trans (h.pow n)).trans (emb_lt (h.lt (Om.succ n)).le)
  refine ⟨⟨fun t => f (r t), by fun_prop⟩, fun t t' ht _ e => Fn.ext' fun k => Subtype.ext ?_⟩
  have h0 : (t k).1 < g n := lt_trans (show (t k).1 < δ.1 from ht k) hn
  have h1 : ((t k).1 = (t k).1) ↔ ((t' k).1 = (t k).1) := iff_of_eq (congrFun (congrArg Fn.toFun (hf' e : r t = r t')) (k, ⟨(t k).1, h0⟩))
  exact (h1.1 rfl).symm

/-- An enumeration of the constructible set with code `w` by the elements less than `δ`, if there is one. -/
theorem exists_enum (z₀ : {z : Od N // z < θ}) (x : Cods θ × {z : Od N // z < θ}) : ∃ e : Fn N {z : Od N // z < θ} {z : Od N // z < θ},
    Cv N {z : Od N // z < x.2.1} (fun z : Od N => EE z x.1.1) → ∀ z : {z : Od N // z < θ}, EE z.1 x.1.1 → ∃ i, i < x.2 ∧ e i = z := by
  by_cases hc : Cv N {z : Od N // z < x.2.1} (fun z : Od N => EE z x.1.1)
  · obtain ⟨e, he, he'⟩ := hc
    obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := {z : Od N // z < θ}) (β := {z : Od N // z < θ})
      (R := fun i y => ∀ j : {z : Od N // z < x.2.1}, j.1 = i.1 → e j < θ → y.1 = e j) (by fun_prop) fun i => by
        by_cases hi : ∃ j : {z : Od N // z < x.2.1}, j.1 = i.1 ∧ e j < θ
        · obtain ⟨j, h1, h2⟩ := hi
          exact ⟨⟨e j, h2⟩, fun j' h3 _ => by rw [show j' = j from Subtype.ext (h3.trans h1.symm)]⟩
        · exact ⟨z₀, fun j h1 h2 => (hi ⟨j, h1, h2⟩).elim⟩
    refine ⟨⟨f, hf⟩, fun _ z hz => ?_⟩
    obtain ⟨i, hi⟩ := he' z.1 hz
    exact ⟨⟨i.1, i.2.trans x.2.2⟩, i.2, Subtype.ext ((hf' ⟨i.1, i.2.trans x.2.2⟩ i rfl (hi ▸ z.2)).trans hi)⟩
  · exact ⟨⟨fun _ => z₀, by fun_prop⟩, fun h => (hc h).elim⟩

/-- If the countable subsets of `θ` have small constructible covers, then a sequence is determined by a constructible subset of `θ` and two elements of `θ`. -/
theorem seq_emb (h : Stl N θ g)
    (hc : ∀ x₀ : Fn N (Om N) (Od N), (∀ n, x₀ n < θ) → ∃ y δ : Od N, δ < θ ∧ Emb N (Om N) {z : Od N // z < δ} ∧ (∀ n, EE (x₀ n) y) ∧
      Cv N {z : Od N // z < δ} (fun z : Od N => EE z y)) :
    Emb N (Fn N (Om N) {z : Od N // z < θ}) ((Cods θ × {z : Od N // z < θ}) × {z : Od N // z < θ}) := by
  let z₀ : {z : Od N // z < θ} := ⟨g Om.zero, h.lt _⟩
  obtain ⟨c, hcd, hc'⟩ := choice (M := N) (α := {z : Od N // z < θ}) (β := Fn N (Fn N (Om N) {z : Od N // z < θ}) {z : Od N // z < θ})
    (R := fun δ c => ∀ t t' : Fn N (Om N) {z : Od N // z < θ}, (∀ n, t n < δ) → (∀ n, t' n < δ) → c t = c t' → t = t') (by fun_prop) (exists_seq h)
  obtain ⟨e, he, he'⟩ := choice (M := N) (α := Cods θ × {z : Od N // z < θ}) (β := Fn N {z : Od N // z < θ} {z : Od N // z < θ})
    (R := fun x e => (∃ f : Fn N {z : Od N // z < θ} (Od N), ∀ z : Od N, EE z x.1.1 → ∃ i, i < x.2 ∧ f i = z) →
      ∀ z : {z : Od N // z < θ}, EE z.1 x.1.1 → ∃ i, i < x.2 ∧ e i = z) (by fun_prop) fun x => by
      obtain ⟨e, he⟩ := exists_enum z₀ x
      refine ⟨e, fun ⟨f, hf⟩ => he ⟨fun i => f ⟨i.1, i.2.trans x.2.2⟩, by fun_prop, fun z hz => ?_⟩⟩
      obtain ⟨i, hi, hi'⟩ := hf z hz
      exact ⟨⟨i.1, hi⟩, hi'⟩
  obtain ⟨F, hF, hF'⟩ := choice (M := N) (α := Fn N (Om N) {z : Od N // z < θ}) (β := (Cods θ × {z : Od N // z < θ}) × {z : Od N // z < θ})
    (R := fun x p => ∃ t : Fn N (Om N) {z : Od N // z < θ}, (∀ n, t n < p.1.2) ∧ c p.1.2 t = p.2 ∧ ∀ n, e p.1 (t n) = x n) (by fun_prop) fun x => by
      obtain ⟨y, δ, hδ, _, h1, q, hq, h2⟩ := hc ⟨fun n => (x n).1, by fun_prop⟩ fun n => (x n).2
      obtain ⟨w, hw⟩ := (Cs.self y).inter (cs_lt θ)
      let w' : Cods θ := ⟨w, fun z hz => ((hw z).1 hz).2⟩
      let δ' : {z : Od N // z < θ} := ⟨δ, hδ⟩
      obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := {z : Od N // z < θ}) (β := Od N)
        (R := fun i y => ∀ j : {z : Od N // z < δ}, j.1 = i.1 → y = q j) (by fun_prop) fun i => by
          by_cases hi : i.1 < δ
          · exact ⟨q ⟨i.1, hi⟩, fun j hj => by rw [show j = ⟨i.1, hi⟩ from Subtype.ext hj]⟩
          · exact ⟨θ, fun j hj => (hi (hj ▸ j.2)).elim⟩
      have h3 := he' (w', δ') ⟨⟨f, hf⟩, fun z hz => by
        obtain ⟨i, hi⟩ := h2 z ((hw z).1 hz).1
        exact ⟨⟨i.1, i.2.trans hδ⟩, i.2, (hf' ⟨i.1, i.2.trans hδ⟩ i rfl).trans hi⟩⟩
      obtain ⟨t, ht, ht'⟩ := choice (M := N) (α := Om N) (β := {z : Od N // z < θ}) (R := fun n i => i < δ' ∧ e (w', δ') i = x n) (by fun_prop)
        fun n => h3 (x n) ((hw _).2 ⟨h1 n, (x n).2⟩)
      exact ⟨((w', δ'), c δ' ⟨t, ht⟩), ⟨t, ht⟩, fun n => (ht' n).1, rfl, fun n => (ht' n).2⟩
  refine ⟨F, hF, fun x x' ex => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := hF' x
  obtain ⟨t', h1', h2', h3'⟩ := hF' x'
  rw [← ex] at h1' h2' h3'
  obtain rfl := hc' _ t t' h1 h1' (h2.trans h2'.symm)
  exact Fn.ext' fun n => (h3 n).symm.trans (h3' n)

end Cardinal

/-- If every countable set of ordinals less than `θ` is covered by a constructible set of size less than `θ`, then `2 ^ θ` is the successor cardinal of `θ`. -/
theorem pow_of_cover {θ : Od N} {g : Om N → Od N} (h : Stl N θ g)
    (hc : ∀ x₀ : Fn N (Om N) (Od N), (∀ n, x₀ n < θ) → ∃ y δ : Od N, δ < θ ∧ Emb N (Om N) {z : Od N // z < δ} ∧ (∀ n, EE (x₀ n) y) ∧
      Cv N {z : Od N // z < δ} (fun z : Od N => EE z y))
    {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K] (hK : Reg N {z : Od N // z < θ} K) :
    Emb N (Fn N {z : Od N // z < θ} Prop) K := by
  have h1 := Cardinal.reg_emb hK
  have h2 : Sq N K := Sq.of_inf (hK.inf.trans h1)
  exact ((Cardinal.pow_seq h).trans (Cardinal.seq_emb h hc)).trans (h2.le_prod (h2.le_prod (Cardinal.cods_emb hK) h1) h1)

end

end Interna
