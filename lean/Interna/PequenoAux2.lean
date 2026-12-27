import Interna.PequenoAux

/-!
# Small sets, secure pairs

`j` is an injection of `V` into `T` and `p` is a finite partial function on `T`. An element `v` of `V` is open for `p` if `p` does not take
the value zero at `j v` and does not take the value one at `j u` for the predecessors `u` of `v`. A pair consisting of a set `J` and a
condition `p` is secure for `σ` if for all extensions `q` of `p` the set of the elements of `J` that are open for `q` satisfies `L (σ, ·)`,
and no proper initial segment of `J` satisfies `L (σ, ·)`.
-/

namespace Interna.Pequeno
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S] {T : Type} [Cod N T] [Small N T]
  {L : Fn N (S × Fn N V Prop) Prop} {r : Fn N (V × V) Prop} {j : Fn N V T}

/-! ## Finite unions -/

theorem L_nonempty (h : Esc (Om N) L) {σ : S} {X : Fn N V Prop} (hX : L (σ, X)) : ∃ x, X x := by
  obtain ⟨⟨f, hf, -⟩, -⟩ := (h σ X).1 hX
  exact ⟨f Om.zero, hf _ trivial⟩

theorem L_sub (h : Esc (Om N) L) {σ : S} {X Y : Fn N V Prop} (hX : L (σ, X)) (hs : ∀ v, X v → Y v) : L (σ, Y) :=
  h.mono reix_om (Into.of_sub hs) hX

/-- If `J` is covered by finitely many sets, then one of them satisfies `L (σ, ·)`. -/
theorem fnt_split (h : Esc (Om N) L) {σ : S} (R : Fn N (T × V) Prop) (F : Fn N T Prop) (hF : Fnt N F) : ∀ J : Fn N V Prop, L (σ, J) →
    (∀ v, J v → ∃ t, F t ∧ R (t, v)) → ∃ t, F t ∧ L (σ, ⟨fun v => J v ∧ R (t, v), by fun_prop⟩) := by
  have hK := reix_om (N := N)
  have hL : Df N (fun z : T × Fn N V Prop => L (σ, (⟨fun v => z.2 v ∧ R (z.1, v), by fun_prop⟩ : Fn N V Prop))) := by
    have h1 : Df N (fun z : T × Fn N V Prop => (⟨fun v => z.2 v ∧ R (z.1, v), by fun_prop⟩ : Fn N V Prop)) := Df.lam (by fun_prop) _
    fun_prop
  refine Fnt.ind (Q := fun F => ∀ J : Fn N V Prop, L (σ, J) → (∀ v, J v → ∃ t, F t ∧ R (t, v)) →
    ∃ t, F t ∧ L (σ, ⟨fun v => J v ∧ R (t, v), by fun_prop⟩)) ?_ ?_ ?_ F hF
  · have h2 : Df N (fun z : (Fn N T Prop × Fn N V Prop) × T =>
        L (σ, (⟨fun v => z.1.2 v ∧ R (z.2, v), by fun_prop⟩ : Fn N V Prop))) :=
      hL.comp (f := fun z : (Fn N T Prop × Fn N V Prop) × T => (z.2, z.1.2)) (by fun_prop)
    fun_prop
  · intro F hF J hJ hc
    obtain ⟨v, hv⟩ := L_nonempty h hJ
    obtain ⟨t, ht, -⟩ := hc v hv
    exact (hF t ht).elim
  · intro F F' a ih hF' J hJ hc
    let Y : Fn N V Prop := ⟨fun v => R (a, v), by fun_prop⟩
    rcases h.split hK hJ Y with h1 | h1
    · exact ⟨a, (hF' a).2 (Or.inr rfl), h1⟩
    · obtain ⟨t, ht, ht'⟩ := ih _ h1 fun v hv => by
        obtain ⟨t, ht, htv⟩ := hc v hv.1
        rcases (hF' t).1 ht with ht | rfl
        · exact ⟨t, ht, htv⟩
        · exact (hv.2 htv).elim
      exact ⟨t, (hF' t).2 (Or.inl ht), L_sub h ht' fun v hv => ⟨hv.1.1, hv.2⟩⟩

/-- A set with at most one element does not satisfy `L (σ, ·)`. -/
theorem L_not_single (h : Esc (Om N) L) {σ : S} {X : Fn N V Prop} (hs : ∀ x y, X x → X y → x = y) : ¬ L (σ, X) := fun hX => by
  obtain ⟨⟨f, hf, hf'⟩, -⟩ := (h σ X).1 hX
  exact (hf' Om.zero (Om.succ Om.zero) trivial trivial (Om.lt_succ_self _)).ne (hs _ _ (hf _ trivial) (hf _ trivial))

/-! ## Open elements -/

/-- The set of the elements of `J` that are open for `p`. -/
def opn (r : Fn N (V × V) Prop) (j : Fn N V T) (J : Fn N V Prop) (p : Coh N T) : Fn N V Prop :=
  ⟨fun v => J v ∧ ¬ p.1.2 (j v) ∧ ∀ u, r (u, v) → ¬ p.1.1 (j u), by fun_prop⟩

omit [LinearOrder V] [IWO N V] in
@[fun_prop] theorem opn_df {γ : Type} [Cod N γ] {f : γ → Fn N V Prop} {g : γ → Coh N T} (hf : Df N f) (hg : Df N g) :
    Df N (fun c => opn r j (f c) (g c)) := Df.lam (by fun_prop) _

/-- One step towards a good pair. If some extension of `p` leaves only a small part of `J` open, then a large part of `J` lies above a new
element `w`, and `w` and its predecessors may be given the value zero. -/
theorem climb (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) {σ : S} {J : Fn N V Prop} {p : Coh N T} (hJ : L (σ, J))
    (ho : ∀ v, J v → opn r j J p v) (hb : ¬ ∀ q, q ≤ p → L (σ, opn r j J q)) :
    ∃ (w : V) (q : Coh N T) (K : Fn N V Prop), q ≤ p ∧ (∀ v, K v → J v) ∧ L (σ, K) ∧ (∀ v, K v → opn r j K q v) ∧
      (∀ v, K v → r (w, v)) ∧ ¬ p.1.2 (j w) ∧ ∀ x, x = w ∨ r (x, w) → q.1.2 (j x) := by
  have hK := reix_om (N := N)
  push Not at hb
  obtain ⟨q, hq, hs⟩ := hb
  have h1 := (h.split hK hJ (opn r j J q)).resolve_left fun h1 => hs (L_sub h h1 fun v hv => hv.2)
  have h2 := (h.split hK h1 ⟨fun v => q.1.2 (j v), by fun_prop⟩).resolve_left fun h2 => by
    obtain ⟨t, -, ht⟩ := fnt_split h ⟨fun z => j z.2 = z.1, by fun_prop⟩ q.1.2 q.2.1.2 _ h2 fun v hv => ⟨j v, hv.2, rfl⟩
    exact L_not_single h (fun x y (hx : _ ∧ j x = t) (hy : _ ∧ j y = t) => hj (hx.2.trans hy.2.symm)) ht
  obtain ⟨t, ht, h3⟩ := fnt_split h ⟨fun z => ∃ w, j w = z.1 ∧ r (w, z.2), by fun_prop⟩ q.1.1 q.2.1.1 _ h2 fun v hv => by
    by_contra hn
    refine hv.1.2 ⟨hv.1.1, hv.2, fun u hu hq' => hn ⟨j u, hq', u, rfl, hu⟩⟩
  obtain ⟨v₀, hv₀, w, rfl, hw⟩ := L_nonempty h h3
  let K : Fn N V Prop := ⟨fun v => J v ∧ r (w, v), by fun_prop⟩
  have hKL : L (σ, K) := L_sub h h3 fun v hv => by
    obtain ⟨hv, w', hw', hv'⟩ := hv
    exact ⟨hv.1.1, hj hw' ▸ hv'⟩
  let F : Fn N T Prop := ⟨fun t => ∃ x, (r (x, w) ∨ x = w) ∧ t = j x, by fun_prop⟩
  have hF : Fnt N F := (fnt_insert (hr.fin w) w).image (f := j) j.df
  have hFp : ∀ x, x = w ∨ r (x, w) → ¬ p.1.1 (j x) := by
    rintro x (rfl | hx) hp
    · exact (ho v₀ hv₀.1.1).2.2 _ hw hp
    · exact (ho v₀ hv₀.1.1).2.2 _ (hr.trans hx hw) hp
  obtain ⟨q', hq', hq1, hq2⟩ := exists_addNo p F hF (by
    rintro _ ⟨x, hx, rfl⟩; exact hFp x hx.symm)
  refine ⟨w, q', K, hq', fun v hv => hv.1, hKL, fun v hv => ⟨hv, fun hn => ?_, fun u hu hu' => ?_⟩, fun v hv => hv.2, fun hn => ?_,
    fun x hx => (hq2 _).2 (Or.inr ⟨x, hx.symm, rfl⟩)⟩
  · rcases (hq2 _).1 hn with hn | ⟨x, hx, hx'⟩
    · exact (ho v hv.1).2.1 hn
    · cases hj hx'
      rcases hx with hx | rfl
      · exact hr.irrefl _ (hr.trans hx hv.2)
      · exact hr.irrefl _ hv.2
  · exact (ho v hv.1).2.2 u hu (hq1 _ hu')
  · exact q.2.2 _ ⟨ht, hq.2 _ hn⟩

/-- Every pair consisting of a large set and a condition for which all elements are open can be improved to a good pair. -/
theorem exists_good (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) {σ : S} {J : Fn N V Prop} {p : Coh N T} (hJ : L (σ, J))
    (ho : ∀ v, J v → opn r j J p v) :
    ∃ (q : Coh N T) (K : Fn N V Prop), q ≤ p ∧ (∀ v, K v → J v) ∧ ∀ q', q' ≤ q → L (σ, opn r j K q') := by
  by_contra hn
  have hbad : ∀ (q : Coh N T) (K : Fn N V Prop), q ≤ p → (∀ v, K v → J v) → ¬ ∀ q', q' ≤ q → L (σ, opn r j K q') :=
    fun q K h1 h2 h3 => hn ⟨q, K, h1, h2, h3⟩
  let W : V → Prop := fun w => ∃ (q : Coh N T) (K : Fn N V Prop), q ≤ p ∧ (∀ v, K v → J v) ∧ L (σ, K) ∧ (∀ v, K v → opn r j K q v) ∧
      (∀ v, K v → r (w, v)) ∧ ∀ x, x = w ∨ r (x, w) → q.1.2 (j x)
  obtain ⟨w₀, q, K, h1, h2, h3, h4, h5, -, h6⟩ := climb h hr hj hJ ho (hbad p J le_rfl fun _ hv => hv)
  obtain ⟨f, hf, -, hf'⟩ := dc (M := N) (I := fun _ w => W w) (R := fun _ w z => r (w, z)) (by fun_prop) (by fun_prop)
    (x₀ := w₀) ⟨q, K, h1, h2, h3, h4, h5, h6⟩ (by
      rintro - w ⟨q, K, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨z, q', K', k1, k2, k3, k4, k5, k6, k7⟩ := climb h hr hj h3 h4 (hbad q K h1 h2)
      refine ⟨z, ⟨q', K', k1.trans h1, fun v hv => h2 v (k2 v hv), k3, k4, k5, k7⟩, ?_⟩
      obtain ⟨v, hv⟩ := L_nonempty h k3
      rcases hr.chain (h5 v (k2 v hv)) (k5 v hv) with rfl | hwz | hzw
      · exact (k6 (h6 _ (Or.inl rfl))).elim
      · exact hwz
      · exact (k6 (h6 _ (Or.inr hzw))).elim)
  exact hr.wf ⟨⟨f, hf⟩, fun n => (hf' n).2⟩

/-! ## Secure pairs -/

/-- Exponents, sets and conditions. -/
abbrev Nd (N : Type) [SetModel N] (S V T : Type) [Cod N S] [Cod N V] [Small N V] [Cod N T] [Small N T] : Type :=
  S × Fn N V Prop × Coh N T

/-- The elements of `J` below `x`. -/
def bel (J : Fn N V Prop) (x : V) : Fn N V Prop := ⟨fun v => J v ∧ v < x, by fun_prop⟩

@[fun_prop] theorem bel_df {γ : Type} [Cod N γ] {f : γ → Fn N V Prop} {g : γ → V} (hf : Df N f) (hg : Df N g) :
    Df N (fun c => bel (f c) (g c)) := Df.lam (by fun_prop) _

/-- Secure pairs. -/
def Sec (L : Fn N (S × Fn N V Prop) Prop) (r : Fn N (V × V) Prop) (j : Fn N V T) (n : Nd N S V T) : Prop :=
  (∀ q, q ≤ n.2.2 → L (n.1, opn r j n.2.1 q)) ∧ ∀ x a, n.2.1 a → x ≤ a → ¬ L (n.1, bel n.2.1 x)

omit [LinearOrder S] [IWO N S] in
theorem sec_df : Df N (Sec L r j) := by unfold Sec; fun_prop

/-- Every pair consisting of a large set and a condition for which all elements are open can be improved to a secure pair. -/
theorem exists_sec (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) {σ : S} {J : Fn N V Prop} {p : Coh N T} (hJ : L (σ, J))
    (ho : ∀ v, J v → opn r j J p v) :
    ∃ (q : Coh N T) (K : Fn N V Prop), q ≤ p ∧ (∀ v, K v → J v) ∧ Sec L r j (σ, K, q) := by
  -- a subset without proper initial segments that satisfy `L (σ, ·)`
  obtain ⟨J', h1, h2, h3⟩ : ∃ J' : Fn N V Prop, (∀ v, J' v → J v) ∧ L (σ, J') ∧ ∀ x a, J' a → x ≤ a → ¬ L (σ, bel J' x) := by
    by_cases hx : ∃ x, L (σ, bel J x)
    · obtain ⟨x, hx, hm⟩ := (inferInstance : IWO N V).min (p := fun x => L (σ, bel J x)) (by fun_prop) hx
      refine ⟨bel J x, fun v hv => hv.1, hx, fun y a ha hya hy => ?_⟩
      exact absurd (hm y (L_sub h hy fun v hv => ⟨hv.1.1, hv.2⟩)) (not_le.2 (hya.trans_lt ha.2))
    · exact ⟨J, fun v hv => hv, hJ, fun x a _ _ hL => hx ⟨x, hL⟩⟩
  obtain ⟨q, K, k1, k2, k3⟩ := exists_good h hr hj h2 fun v hv => ⟨hv, (ho v (h1 v hv)).2⟩
  exact ⟨q, K, k1, fun v hv => h1 v (k2 v hv), k3, fun x a ha hx hL =>
    h3 x a (k2 a ha) hx (L_sub h hL fun v hv => ⟨k2 v hv.1, hv.2⟩)⟩

/-- In a secure pair the open elements from `x` on form a large set. -/
theorem Sec.tail (h : Esc (Om N) L) {σ : S} {J : Fn N V Prop} {p q : Coh N T} (hs : Sec L r j (σ, J, p)) (hq : q ≤ p) {x : V}
    (hx : J x) : L (σ, ⟨fun v => opn r j J q v ∧ x ≤ v, by fun_prop⟩) := by
  have hK := reix_om (N := N)
  rcases h.split hK (hs.1 q hq) ⟨fun v => v < x, by fun_prop⟩ with h1 | h1
  · exact (hs.2 x x hx le_rfl (L_sub h h1 fun v hv => ⟨hv.1.1, hv.2⟩)).elim
  · exact L_sub h h1 fun v hv => ⟨hv.1, not_lt.1 hv.2⟩

/-- Descent to a smaller exponent. -/
theorem Sec.step (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) {σ ζ : S} {J : Fn N V Prop} {p q : Coh N T}
    (hs : Sec L r j (σ, J, p)) (hq : q ≤ p) {x : V} (hx : J x) (hζ : ζ < σ) :
    ∃ m : Nd N S V T, Sec L r j m ∧ m.1 = ζ ∧ (∀ v, m.2.1 v → J v) ∧ m.2.2 ≤ q ∧ ∃ y, J y ∧ x < y ∧ ∀ v, m.2.1 v → x ≤ v ∧ v < y := by
  obtain ⟨-, hc⟩ := (h _ _).1 (hs.tail h hq hx)
  obtain ⟨c, hc, hcL⟩ := hc ζ hζ
  have h1 := hcL Om.zero (Om.succ Om.zero) (Om.lt_succ_self _)
  obtain ⟨y, hy⟩ := L_nonempty h (hcL (Om.succ Om.zero) (Om.succ (Om.succ Om.zero)) (Om.lt_succ_self _))
  obtain ⟨z, hz⟩ := L_nonempty h h1
  obtain ⟨q', K, k1, k2, k3⟩ := exists_sec h hr hj (p := q) h1 fun v hv => ⟨hv, hv.1.1.2⟩
  exact ⟨(ζ, K, q'), k3, rfl, fun v hv => (k2 v hv).1.1.1, k1, y, hy.1.1.1, (hz.1.2.trans_lt hz.2.2).trans_le hy.2.1,
    fun v hv => ⟨(k2 v hv).1.2, (k2 v hv).2.2.trans_le hy.2.1⟩⟩

/-- An element of the generic antichain. -/
theorem Sec.base (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) {σ : S} {J : Fn N V Prop} {p q : Coh N T}
    (hs : Sec L r j (σ, J, p)) (hq : q ≤ p) {x : V} (hx : J x) :
    ∃ (q' : Coh N T) (v y : V), q' ≤ q ∧ J v ∧ J y ∧ x ≤ v ∧ v < y ∧ q'.1.1 (j v) ∧ ∀ u, r (u, v) → q'.1.2 (j u) := by
  obtain ⟨⟨f, hf, hf'⟩, -⟩ := (h _ _).1 (hs.tail h hq hx)
  have hv := hf Om.zero trivial
  have hy := hf (Om.succ Om.zero) trivial
  have hvy := hf' Om.zero (Om.succ Om.zero) trivial trivial (Om.lt_succ_self _)
  generalize f Om.zero = v at hv hvy
  generalize f (Om.succ Om.zero) = y at hy hvy
  obtain ⟨q1, h1, h2, h3⟩ := exists_addNo q ⟨fun t => ∃ u, r (u, v) ∧ t = j u, by fun_prop⟩ ((hr.fin v).image (f := j) j.df) (by
    rintro _ ⟨u, hu, rfl⟩; exact hv.1.2.2 u hu)
  obtain ⟨q2, k1, k2, k3⟩ := exists_addYes q1 (j v) (by
    intro hn
    rcases (h3 _).1 hn with hn | ⟨u, hu, hu'⟩
    · exact hv.1.2.1 hn
    · exact hr.irrefl _ (hj hu' ▸ hu))
  exact ⟨q2, v, y, k1.trans h1, hv.1.1, hy.1.1, hv.2, hvy, k2, fun u hu => (k3 _).2 ((h3 _).2 (Or.inr ⟨u, hu, rfl⟩))⟩

end

end Interna.Pequeno
