import Interna.PequenoAux2

/-!
# Small sets, the generic antichain

Martin's axiom is applied to a family of dense sets that is indexed by `T`. The secure pairs are chosen in advance along the
requirements `(ζ, x, q)`; the requirements and the secure pairs that are reached in finitely many steps are enumerated by `T`.
-/

namespace Interna.Pequeno
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S] {T : Type} [Cod N T] [Small N T]
  {L : Fn N (S × Fn N V Prop) Prop} {r : Fn N (V × V) Prop} {j : Fn N V T}

/-- A requirement: an exponent, an element and a condition. -/
abbrev Rq (N : Type) [SetModel N] (S V T : Type) [Cod N S] [Cod N V] [Small N V] [Cod N T] [Small N T] : Type := S × V × Coh N T

/-- The requirement `q` can be fulfilled at the pair `n`. -/
def Val (n : Nd N S V T) (q : Rq N S V T) : Prop := q.1 < n.1 ∧ n.2.1 q.2.1 ∧ q.2.2 ≤ n.2.2

/-- The pair `m` fulfils the requirement `q` at the pair `n`. -/
def Ful (n : Nd N S V T) (q : Rq N S V T) (m : Nd N S V T) : Prop :=
  m.1 = q.1 ∧ (∀ v, m.2.1 v → n.2.1 v) ∧ m.2.2 ≤ q.2.2 ∧ ∃ y, n.2.1 y ∧ q.2.1 < y ∧ ∀ v, m.2.1 v → q.2.1 ≤ v ∧ v < y

/-- Secure pairs are chosen along the requirements. -/
theorem exists_child (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) : ∃ f : Nd N S V T × Rq N S V T → Nd N S V T, Df N f ∧
    ∀ n q, Sec L r j n → Sec L r j (f (n, q)) ∧ (f (n, q)).1 ≤ n.1 ∧ (Val n q → Ful n q (f (n, q))) := by
  have h1 : Df N (Sec L r j) := sec_df
  obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := Nd N S V T × Rq N S V T) (β := Nd N S V T)
    (R := fun z m => Sec L r j z.1 → Sec L r j m ∧ m.1 ≤ z.1.1 ∧ (Val z.1 z.2 → Ful z.1 z.2 m)) (by unfold Val Ful; fun_prop) (by
      rintro ⟨⟨σ, J, p⟩, ζ, x, q⟩
      by_cases hv : Sec L r j (σ, J, p) ∧ Val (σ, J, p) (ζ, x, q)
      · obtain ⟨hs, hζ, hx, hq⟩ := hv
        obtain ⟨m, k1, k2, k3, k4, k5⟩ := hs.step h hr hj hq hx hζ
        exact ⟨m, fun _ => ⟨k1, k2.le.trans hζ.le, fun _ => ⟨k2, k3, k4, k5⟩⟩⟩
      · exact ⟨(σ, J, p), fun hs => ⟨hs, le_rfl, fun hv' => (hv ⟨hs, hv'⟩).elim⟩⟩)
  exact ⟨f, hf, fun n q hs => hf' (n, q) hs⟩

/-- An enumeration by `T` of the secure pairs that are reached from `n₀`, closed under the choice of secure pairs. -/
theorem exists_nodes (hT : Sq N T) (hinf : Emb N (Om N) T) (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j)
    {n₀ : Nd N S V T} (h0 : Sec L r j n₀) (hV : Nonempty V) {e : T → S} (he : Df N e) (he' : ∀ ζ, ζ ≤ n₀.1 → ∃ t, e t = ζ) :
    ∃ g : T → Nd N S V T, Df N g ∧ (∃ t, g t = n₀) ∧ (∀ t, Sec L r j (g t)) ∧
      (∀ t q, Val (g t) q → ∃ t', Ful (g t) q (g t')) ∧ ∀ t, (g t).1 ≤ n₀.1 := by
  have hjE : Emb N V T := ⟨j, j.df, hj⟩
  obtain ⟨eV, heV, heV'⟩ := hjE.surj
  have : Nonempty (Coh N T) := ⟨n₀.2.2⟩
  obtain ⟨eC, heC, heC'⟩ := (coh_emb hT hinf).surj
  have := hT.ne
  obtain ⟨z, hz, hz'⟩ := hT.emb.surj
  obtain ⟨f, hf, hf'⟩ := exists_child h hr hj
  let q : T → Rq N S V T := fun t => (e (z t).1, eV (z (z t).2).1, eC (z (z t).2).2)
  have hq : Df N q := by simp only [q]; fun_prop
  obtain ⟨g, hg, g0, gs, gi⟩ := exists_closure hT hinf n₀ hf hq
  have h1 : Df N (Sec L r j) := sec_df
  have inv := gi (fun n => Sec L r j n ∧ n.1 ≤ n₀.1) (by fun_prop) ⟨h0, le_rfl⟩ fun n s hn =>
    ⟨(hf' n (q s) hn.1).1, (hf' n (q s) hn.1).2.1.trans hn.2⟩
  refine ⟨g, hg, g0, fun t => (inv t).1, ?_, fun t => (inv t).2⟩
  rintro t ⟨ζ, x, p⟩ hv
  obtain ⟨a, ha⟩ := he' ζ (hv.1.le.trans (inv t).2)
  obtain ⟨b, hb⟩ := heV' x
  obtain ⟨c, hc⟩ := heC' p
  obtain ⟨w, hw⟩ := hz' (b, c)
  obtain ⟨s, hs⟩ := hz' (a, w)
  have hqs : q s = (ζ, x, p) := by simp only [q, hs, hw, ha, hb, hc]
  obtain ⟨t', ht'⟩ := gs t s
  refine ⟨t', ?_⟩
  rw [ht', hqs]
  exact (hf' (g t) _ (inv t).1).2.2 hv

/-- The antichain of the elements at which `φ` takes the value one and which have only predecessors with the value zero. -/
def gen (r : Fn N (V × V) Prop) (j : Fn N V T) (φ : Fn N T Prop) : Fn N V Prop :=
  ⟨fun v => φ (j v) ∧ ∀ u, r (u, v) → ¬ φ (j u), by fun_prop⟩

/-- The total function given by Martin's axiom. Let `φ` extend the condition of a secure pair of the enumeration, and let `x` be an element
of the set of this pair. Then the generic antichain has an element of this set from `x` on, and for each smaller exponent `ζ` a further
secure pair of the enumeration fulfils a requirement `(ζ, x, q)`, and `φ` extends its condition. -/
theorem exists_generic (hT : Sq N T) (hMA : MAC N T) (h : Esc (Om N) L) (hr : NO r) (hj : Function.Injective j) (hV : Nonempty V)
    {g : T → Nd N S V T} (hg : Df N g) (hs : ∀ t, Sec L r j (g t)) (hc : ∀ t q, Val (g t) q → ∃ t', Ful (g t) q (g t'))
    {η : S} {e : T → S} (he : Df N e) (he' : ∀ ζ, ζ ≤ η → ∃ t, e t = ζ) (hη : ∀ t, (g t).1 ≤ η) (c : Coh N T) :
    ∃ φ : Fn N T Prop, Agr φ c ∧ ∀ t x, Agr φ (g t).2.2 → (g t).2.1 x →
      (∃ v y, gen r j φ v ∧ (g t).2.1 v ∧ (g t).2.1 y ∧ x ≤ v ∧ v < y) ∧
      ∀ ζ, ζ < (g t).1 → ∃ t' q, Ful (g t) (ζ, x, q) (g t') ∧ Agr φ (g t').2.2 := by
  have hjE : Emb N V T := ⟨j, j.df, hj⟩
  obtain ⟨eV, heV, heV'⟩ := hjE.surj
  have := hT.ne
  obtain ⟨z, hz, hz'⟩ := hT.emb.surj
  let D1 : T → V → Coh N T → Prop := fun t x p => (∃ u, u ≤ (g t).2.2 ∧ u ≤ p) → (g t).2.1 x →
    ∃ v y, (g t).2.1 v ∧ (g t).2.1 y ∧ x ≤ v ∧ v < y ∧ p.1.1 (j v) ∧ ∀ u, r (u, v) → p.1.2 (j u)
  let D2 : T → V → S → Coh N T → Prop := fun t x ζ p => (∃ u, u ≤ (g t).2.2 ∧ u ≤ p) → (g t).2.1 x → ζ < (g t).1 →
    ∃ t' q, Ful (g t) (ζ, x, q) (g t') ∧ p ≤ (g t').2.2
  have hD1 : Df N (fun w : T × V × Coh N T => D1 w.1 w.2.1 w.2.2) := by simp only [D1]; fun_prop
  have hD2 : Df N (fun w : T × V × S × Coh N T => D2 w.1 w.2.1 w.2.2.1 w.2.2.2) := by simp only [D2]; unfold Ful; fun_prop
  have dense1 : ∀ t x p, ∃ p', p' ≤ p ∧ D1 t x p' := by
    intro t x p
    by_cases hv : (∃ u, u ≤ (g t).2.2 ∧ u ≤ p) ∧ (g t).2.1 x
    · obtain ⟨⟨u, hu, hu'⟩, hx⟩ := hv
      obtain ⟨p', v, y, k1, k2, k3, k4, k5, k6, k7⟩ := (hs t).base h hr hj hu hx
      exact ⟨p', k1.trans hu', fun _ _ => ⟨v, y, k2, k3, k4, k5, k6, k7⟩⟩
    · exact ⟨p, le_rfl, fun h1 h2 => (hv ⟨h1, h2⟩).elim⟩
  have dense2 : ∀ t x ζ p, ∃ p', p' ≤ p ∧ D2 t x ζ p' := by
    intro t x ζ p
    by_cases hv : (∃ u, u ≤ (g t).2.2 ∧ u ≤ p) ∧ (g t).2.1 x ∧ ζ < (g t).1
    · obtain ⟨⟨u, hu, hu'⟩, hx, hζ⟩ := hv
      obtain ⟨t', ht'⟩ := hc t (ζ, x, u) ⟨hζ, hx, hu⟩
      exact ⟨(g t').2.2, ht'.2.2.1.trans hu', fun _ _ _ => ⟨t', u, ht', le_rfl⟩⟩
    · exact ⟨p, le_rfl, fun h1 h2 h3 => (hv ⟨h1, h2, h3⟩).elim⟩
  have mono1 : ∀ {t x p p'}, p' ≤ p → D1 t x p → D1 t x p' := by
    rintro t x p p' hp hd ⟨u, hu, hu'⟩ hx
    obtain ⟨v, y, k1, k2, k3, k4, k5, k6⟩ := hd ⟨u, hu, hu'.trans hp⟩ hx
    exact ⟨v, y, k1, k2, k3, k4, hp.1 _ k5, fun u hu => hp.2 _ (k6 u hu)⟩
  obtain ⟨φ, hφc, hφ⟩ := mac_below hMA c ⟨fun w => D1 (z w.1).1 (eV (z (z w.1).2).1) w.2 ∧
      D2 (z w.1).1 (eV (z (z w.1).2).1) (e (z (z w.1).2).2) w.2, by
        have k1 := hD1.comp (f := fun w : T × Coh N T => ((z w.1).1, eV (z (z w.1).2).1, w.2)) (by fun_prop)
        have k2 := hD2.comp (f := fun w : T × Coh N T => ((z w.1).1, eV (z (z w.1).2).1, e (z (z w.1).2).2, w.2)) (by fun_prop)
        exact k1.and k2⟩ (by
    intro t p _
    obtain ⟨p1, h1, h1'⟩ := dense1 (z t).1 (eV (z (z t).2).1) p
    obtain ⟨p2, h2, h2'⟩ := dense2 (z t).1 (eV (z (z t).2).1) (e (z (z t).2).2) p1
    exact ⟨p2, h2.trans h1, mono1 h2 h1', h2'⟩)
  have key : ∀ t x ζ, ζ ≤ η → ∃ p, D1 t x p ∧ D2 t x ζ p ∧ Agr φ p := by
    intro t x ζ hζ
    obtain ⟨a, ha⟩ := heV' x
    obtain ⟨b, hb⟩ := he' ζ hζ
    obtain ⟨w, hw⟩ := hz' (a, b)
    obtain ⟨s, hs⟩ := hz' (t, w)
    obtain ⟨p, ⟨h1, h2⟩, h3⟩ := hφ s
    simp only [hs, hw, ha, hb] at h1 h2
    exact ⟨p, h1, h2, h3⟩
  refine ⟨φ, hφc, fun t x ht hx => ⟨?_, fun ζ hζ => ?_⟩⟩
  · obtain ⟨p, h1, -, h3⟩ := key t x η le_rfl
    obtain ⟨v, y, k1, k2, k3, k4, k5, k6⟩ := h1 (ht.join h3) hx
    exact ⟨v, y, ⟨h3.1 _ k5, fun u hu => h3.2 _ (k6 u hu)⟩, k1, k2, k3, k4⟩
  · obtain ⟨p, -, h2, h3⟩ := key t x ζ (hζ.le.trans (hη t))
    obtain ⟨t', q, k1, k2⟩ := h2 (ht.join h3) hx hζ
    exact ⟨t', q, k1, h3.weaken k2⟩

/-- The trace of the generic antichain on the set of a secure pair is large. By induction on the exponent. -/
theorem gen_large (h : Esc (Om N) L) {g : T → Nd N S V T} (hg : Df N g) {φ : Fn N T Prop} (hne : ∀ t, ∃ x, (g t).2.1 x)
    (hφ : ∀ t x, Agr φ (g t).2.2 → (g t).2.1 x →
      (∃ v y, gen r j φ v ∧ (g t).2.1 v ∧ (g t).2.1 y ∧ x ≤ v ∧ v < y) ∧
      ∀ ζ, ζ < (g t).1 → ∃ t' q, Ful (g t) (ζ, x, q) (g t') ∧ Agr φ (g t').2.2) :
    ∀ σ t, (g t).1 = σ → Agr φ (g t).2.2 → L (σ, cap (gen r j φ) (g t).2.1) := by
  have hA : Df N (fun p : Coh N T => Agr φ p) := by unfold Agr; fun_prop
  have hcap : Df N (fun t => cap (gen r j φ) (g t).2.1) := Df.lam (by fun_prop) _
  refine IWO.ind (M := N) (p := fun σ => ∀ t, (g t).1 = σ → Agr φ (g t).2.2 → L (σ, cap (gen r j φ) (g t).2.1)) ?_ ?_
  · have h1 : Df N (fun z : S × T => Agr φ (g z.2).2.2) := hA.comp (f := fun z : S × T => (g z.2).2.2) (by fun_prop)
    have h2 : Df N (fun z : S × T => cap (gen r j φ) (g z.2).2.1) := hcap.comp (f := fun z : S × T => z.2) (by fun_prop)
    fun_prop
  rintro _ ih t rfl ht
  obtain ⟨x₀, hx₀⟩ := hne t
  refine (h _ _).2 ⟨lim_into ⟨?_, ?_⟩, fun ζ hζ => ?_⟩
  · obtain ⟨v, y, k1, k2, -⟩ := (hφ t x₀ ht hx₀).1
    exact ⟨v, k1, k2⟩
  · rintro x ⟨-, hx⟩
    obtain ⟨w, y, -, -, k3, k4, k5⟩ := (hφ t x ht hx).1
    obtain ⟨v, -, k1, k2, -, k6, -⟩ := (hφ t y ht k3).1
    exact ⟨v, ⟨k1, k2⟩, (k4.trans_lt k5).trans_le k6⟩
  · obtain ⟨c, hc, -, hc'⟩ := dc (M := N) (I := fun _ x => (g t).2.1 x)
      (R := fun _ x y => x < y ∧ L (ζ, ico (cap (gen r j φ) (g t).2.1) x y)) (by fun_prop) (by
        have : Df N (fun z : Om N × V × V => ico (cap (gen r j φ) (g t).2.1) z.2.1 z.2.2) := Df.lam (by fun_prop) _
        fun_prop) hx₀ (by
        intro _ x hx
        obtain ⟨t', q, ⟨k1, k2, -, y, k4, k5, k6⟩, k7⟩ := (hφ t x ht hx).2 ζ hζ
        have k1 : (g t').1 = ζ := k1
        refine ⟨y, k4, k5, L_sub h (ih ζ hζ t' k1 k7) fun v hv => ⟨⟨hv.1, k2 v hv.2⟩, k6 v hv.2⟩⟩)
    have hm := strictMono_of_succ hc fun n => (hc' n).2.1
    exact ⟨⟨c, hc⟩, hm, fun k k' hk => L_sub h (hc' k).2.2 fun v hv =>
      ⟨hv.1, hv.2.1, hv.2.2.trans_le (hm.monotone (Om.succ_le.2 hk))⟩⟩

/-- A large set `X` contains an antichain whose trace on `X` is large. -/
theorem exists_antichain (hT : Sq N T) (hinf : Emb N (Om N) T) (hMA : MAC N T) (h : Esc (Om N) L) (hr : NO r)
    (hj : Function.Injective j) {η : S} (hcov : ∃ e : Fn N T S, ∀ ζ, ζ ≤ η → ∃ t, e t = ζ) {X : Fn N V Prop} (hX : L (η, X)) :
    ∃ A : Fn N V Prop, Anti r A ∧ L (η, cap A X) := by
  obtain ⟨e, he⟩ := hcov
  have hV : Nonempty V := ⟨(L_nonempty h hX).choose⟩
  let o : Fn N T Prop := ⟨fun _ => False, by fun_prop⟩
  have := hT.ne
  have ho : Fnt N o := Fnt.empty
  obtain ⟨c, K, -, h1, h2⟩ := exists_sec h hr hj (p := ⟨(o, o), ⟨ho, ho⟩, fun _ hx => hx.1⟩) hX fun v hv =>
    ⟨hv, fun h => h, fun _ _ h => h⟩
  obtain ⟨g, hg, ⟨t₀, h3⟩, h4, h5, h6⟩ := exists_nodes hT hinf h hr hj (n₀ := (η, K, c)) h2 hV e.df he
  obtain ⟨φ, k1, k2⟩ := exists_generic hT hMA h hr hj hV hg h4 h5 e.df he h6 c
  refine ⟨gen r j φ, fun a b ha hb hab => hb.2 a hab ha.1, ?_⟩
  have := gen_large (r := r) (j := j) h hg (fun t => (L_nonempty h ((h4 t).1 _ le_rfl)).imp fun v hv => hv.1) k2 η t₀ (by rw [h3])
    (by rw [h3]; exact k1)
  rw [h3] at this
  exact L_sub h this fun v hv => ⟨hv.1, h1 v hv.2⟩

end

end Interna.Pequeno
