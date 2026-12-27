import Interna.Escala

/-!
# Unions of consecutive pieces and the hierarchy of powers

The pieces are the parts of `X` between consecutive cuts. Fewer than `K` pieces of type less than `K ^ (1 + τ + 1)` have a union of
type less than `K ^ (1 + τ + 1)`, and `K` such pieces have a union of type at most `K ^ (1 + τ + 1)`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Auxiliary facts -/

namespace Union

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {L : Fn N (S × Fn N V Prop) Prop}

/-- A nondecreasing map from `K` to a proper initial segment of `K` is eventually constant. -/
theorem const_of (hK : Reg N T K) {f : K → K} (hf : Df N f) (hm : Monotone f) {b : K} (hb : ∀ k, f k < b) :
    ∃ m k₀, ∀ k, k₀ ≤ k → f k = m := by
  obtain ⟨e, he⟩ := hK.cov b
  obtain ⟨k₁⟩ := hK.ne
  -- some value is taken unboundedly often
  have key : ∃ m, ∀ k, ∃ k', k ≤ k' ∧ f k' = m := by
    by_contra hn
    push Not at hn
    obtain ⟨g, hg, hg'⟩ := Escala.exists_least (N := N) (W := K) (γ := T) k₁
      (p := fun t k => ∀ k', k ≤ k' → f k' ≠ e t) (by unfold Ne; fun_prop)
    obtain ⟨B, hB⟩ := hK.bdd g hg
    obtain ⟨t, ht⟩ := he (f B) (hb B).le
    exact (hg' t (hn (e t))).1 B (hB t).le ht.symm
  obtain ⟨m, hm'⟩ := key
  obtain ⟨k₀, -, h0⟩ := hm' k₁
  refine ⟨m, k₀, fun k hk => le_antisymm ?_ (h0 ▸ hm hk)⟩
  obtain ⟨k', hk', h1⟩ := hm' k
  exact h1 ▸ hm hk'

/-- The least element of `X` that is not less than a given cut. -/
theorem exists_first (hK : Reix N K) (h : Esc K L) {τ : S} {X : Fn N V Prop} {c : Fn N K V}
    (hc : ∀ k k', k < k' → L (τ, ico X (c k) (c k'))) : ∃ x : K → V, Df N x ∧
      (∀ k, X (x k) ∧ c k ≤ x k ∧ ∀ z, X z → c k ≤ z → x k ≤ z) := by
  obtain ⟨k₀⟩ := hK.ne
  obtain ⟨m, hm, hm'⟩ := Escala.exists_least (N := N) (W := V) (γ := K) (c k₀) (p := fun k x => X x ∧ c k ≤ x) (by fun_prop)
  refine ⟨m, hm, fun k => ?_⟩
  obtain ⟨k', hk⟩ := hK.gt k
  obtain ⟨g, hg, -⟩ := Escala.into_full.1 ((h τ _).1 (hc k k' hk)).1
  have h3 := hm' k ⟨g k₀, (hg k₀).1, (hg k₀).2.1⟩
  exact ⟨h3.1.1, h3.1.2, fun z hz hz' => h3.2 z ⟨hz, hz'⟩⟩

end

end Union

/-! ## Unions of pieces -/

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {L : Fn N (S × Fn N V Prop) Prop}

/-- `P (k, ·)`, `k ∈ K`, are pieces of `X`, and for `k < k'` each element of the piece `k` is smaller than each element of the piece
`k'`. -/
def Pieces (X : Fn N V Prop) (P : Fn N (K × V) Prop) : Prop :=
  (∀ x, X x ↔ ∃ k, P (k, x)) ∧ ∀ k k' x y, k < k' → P (k, x) → P (k', y) → x < y

/-- A bounded number of pieces. The exponent `τ'` is the successor of `τ`. -/
theorem Esc.pieces_bdd (hK : Reg N T K) (h : Esc K L) {τ τ' : S} (h1 : τ < τ') (h2 : ∀ σ, τ < σ → τ' ≤ σ) {X : Fn N V Prop}
    {P : Fn N (K × V) Prop} (hP : Pieces X P) {b : K} (hb : ∀ k x, P (k, x) → k < b) (hs : ∀ k, ¬ L (τ', sect P k)) : ¬ L (τ', X) := by
  intro hX
  have hK' := hK.reix
  obtain ⟨c, hc, hc'⟩ := ((h τ' X).1 hX).2 τ h1
  obtain ⟨x, hx, hx'⟩ := Union.exists_first hK' h hc'
  have hcm : Monotone c := hc.monotone
  have hxm : Monotone x := fun k k' hk => (hx' k).2.2 _ (hx' k').1 ((hcm hk).trans (hx' k').2.1)
  -- `q k` is the index of the piece that contains the first element after the cut `c k`
  obtain ⟨q, hq, hq'⟩ := Escala.exists_least (N := N) (W := K) (γ := K) b (p := fun k j => P (j, x k)) (by fun_prop)
  have hq1 : ∀ k, P (q k, x k) := fun k => (hq' k ((hP.1 _).1 (hx' k).1)).1
  have hqm : Monotone q := fun k k' hk => by
    by_contra hn
    exact absurd (hP.2 _ _ _ _ (not_le.1 hn) (hq1 k') (hq1 k)) (not_lt.2 (hxm hk))
  obtain ⟨m, k₀, hk₀⟩ := Union.const_of hK hq hqm fun k => hb _ _ (hq1 k)
  have h3 : Escala.Cuts L K τ (sect P m) := by
    refine Escala.cuts_of hK' hc (U := ⟨fun k => k₀ ≤ k, by fun_prop⟩)
      (fun k => ⟨max k k₀, le_max_left _ _, le_max_right _ _⟩) fun k hk k' hkk => ?_
    have hk : k₀ ≤ k := hk
    refine h.mono hK' (Into.of_sub (X := ico X (c k) (c k')) fun y hy => ⟨?_, hy.2⟩) (hc' k k' hkk)
    obtain ⟨hy1, hy2, hy3⟩ := hy
    obtain ⟨j, hj⟩ := (hP.1 y).1 hy1
    have e1 : P (m, x k) := hk₀ k hk ▸ hq1 k
    have e2 : P (m, x k') := hk₀ k' (hk.trans hkk.le) ▸ hq1 k'
    rcases lt_trichotomy j m with hjm | rfl | hjm
    · exact absurd (hP.2 _ _ _ _ hjm hj e1) (not_lt.2 ((hx' k).2.2 y hy1 hy2))
    · exact hj
    · exact absurd (hP.2 _ _ _ _ hjm e2 hj) (not_lt.2 (hy3.le.trans (hx' k').2.1))
  refine hs m ((h τ' _).2 ⟨h3.into hK' h, fun ζ hζ => h3.anti h ?_⟩)
  by_contra hn
  exact absurd (h2 ζ (not_le.1 hn)) (not_le.2 hζ)

/-- `K` pieces. -/
theorem Esc.pieces (hK : Reg N T K) (h : Esc K L) {τ τ' σ : S} (h1 : τ < τ') (h2 : ∀ ρ, τ < ρ → τ' ≤ ρ) (h3 : τ' < σ)
    {X : Fn N V Prop} {P : Fn N (K × V) Prop} (hP : Pieces X P) (hs : ∀ k, ¬ L (τ', sect P k)) : ¬ L (σ, X) := by
  intro hX
  have hK' := hK.reix
  obtain ⟨c, hc, hc'⟩ := ((h σ X).1 hX).2 τ' h3
  obtain ⟨x, -, hx'⟩ := Union.exists_first hK' h hc'
  obtain ⟨k⟩ := hK'.ne
  obtain ⟨k', hk⟩ := hK'.gt k
  -- the part between two cuts meets only the pieces up to the piece of the first element after the second cut
  obtain ⟨j, hj⟩ := (hP.1 _).1 (hx' k').1
  obtain ⟨b, hb⟩ := hK'.gt j
  let P' : Fn N (K × V) Prop := ⟨fun z => P z ∧ c k ≤ z.2 ∧ z.2 < c k', by fun_prop⟩
  refine Esc.pieces_bdd (P := P') (b := b) hK h h1 h2 ⟨fun y => ⟨fun hy => ?_, fun ⟨i, hi⟩ => ?_⟩, fun i i' y y' hi hy hy' => ?_⟩
    (fun i y hy => ?_) (fun i hi => hs i (h.mono hK' (Into.of_sub fun y hy => ?_) hi)) (hc' k k' hk)
  · obtain ⟨i, hi⟩ := (hP.1 y).1 hy.1
    exact ⟨i, hi, hy.2⟩
  · exact ⟨(hP.1 y).2 ⟨i, hi.1⟩, hi.2⟩
  · exact hP.2 _ _ _ _ hi hy.1 hy'.1
  · by_contra hn
    exact absurd (hP.2 _ _ _ _ (hb.trans_le (not_lt.1 hn)) hj hy.1) (not_lt.2 (hy.2.2.le.trans (hx' k').2.1))
  · exact hy.1

end

end Interna
