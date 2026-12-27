import Interna.Base

/-!
# Descent along a free sequence

An abstract form of the argument which shows that free sequences bound the ranks of functions.

For a set `B` of indices, `Rch B` is the set of the triples `(a, q, σ)` such that `a` belongs to `B` and the state `q` is reached
from the initial state `q₀` by finitely many steps `q ↦ ph (a, q, ζ)`, with decreasing sizes `ζ` that are themselves values of `l`
at indices from `B` and at states reached before; `σ` is the size used in the last step. It is defined as a least closed set. It is
countable for countable `B`, and it has finite character in `B`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Libre

/-! ## Finite sets -/

section
variable {N : Type} [SetModel N] {α : Type} [Cod N α]

theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun b => s b ∨ b = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro b (hb | rfl)
  · obtain ⟨k, hk, rfl⟩ := he b hb
    exact ⟨k, Om.lt_succ.2 hk.le, ite_eq_right hk.ne⟩
  · exact ⟨n, Om.lt_succ_self n, ite_eq_left rfl⟩

theorem fnt_union [Small N α] {s : α → Prop} (hs : Df N s) (h : Fnt N s) (t : Fn N α Prop) (h' : Fnt N t) :
    Fnt N (fun a => s a ∨ t a) := by
  refine Fnt.ind (Q := fun t => Fnt N (fun a => s a ∨ t a)) (by fun_prop) ?_ ?_ t h'
  · exact fun t ht => h.mono fun a ha => ha.resolve_right (ht a)
  · exact fun t t' a ih ht' => (fnt_insert ih a).mono fun b hb => hb.elim (fun h => Or.inl (Or.inl h))
      fun h => ((ht' b).1 h).elim (fun h => Or.inl (Or.inr h)) Or.inr

theorem fnt_single (a : α) : Fnt N (fun b => b = a) :=
  haveI : Nonempty α := ⟨a⟩
  (fnt_insert Fnt.empty a).mono fun _ hb => Or.inr hb

end

/-! ## Comparison of sets of a well-ordered type -/

section
variable {N : Type} [SetModel N] {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]

/-- `X` is mapped increasingly into `Y`, or `Y` is mapped increasingly into a proper initial segment of `X`. -/
theorem compare (X Y : Fn N S Prop) :
    Into X Y ∨ ∃ (a : S) (g : Fn N S S), X a ∧ (∀ y, Y y → X (g y) ∧ g y < a) ∧ ∀ y y', Y y → Y y' → y < y' → g y < g y' := by
  classical
  rcases isEmpty_or_nonempty S with he | ⟨⟨b₀⟩⟩
  · exact Or.inl ⟨⟨fun x => x, by fun_prop⟩, fun x => he.elim x, fun x => he.elim x⟩
  -- the least element of `Y` above the earlier values
  let G : S → Fn N S S → S → Prop := fun x F y => Y y ∧ ∀ x', x' < x → X x' → F x' < y
  have hG : Df N (fun z : (S × Fn N S S) × S => G z.1.1 z.1.2 z.2) := by fun_prop
  have hG' : Df N (fun z : ((S × Fn N S S) × S) × S => G z.1.1.1 z.1.1.2 z.2) := by fun_prop
  obtain ⟨H, hH, hH'⟩ := choice (M := N) (α := S × Fn N S S) (β := S)
    (R := fun z y => (∃ y', G z.1 z.2 y') → G z.1 z.2 y ∧ ∀ y', G z.1 z.2 y' → y ≤ y') (by fun_prop) (fun z => by
      by_cases h : ∃ y', G z.1 z.2 y'
      · obtain ⟨y, hy, hy'⟩ := IWO.min (M := N) (p := fun y => G z.1 z.2 y) (hG.comp (f := fun y => (z, y)) (by fun_prop)) h
        exact ⟨y, fun _ => ⟨hy, hy'⟩⟩
      · exact ⟨b₀, fun h' => (h h').elim⟩)
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := S)).rec_ex b₀ (H := fun a F => H (a, F)) (by fun_prop)
  let f' : Fn N S S := ⟨f, hf⟩
  have key : ∀ x, (∃ y, G x f' y) → G x f' (f x) ∧ ∀ y, G x f' y → f x ≤ y := by
    intro x hx
    obtain ⟨hc, e⟩ := h x
    have e2 : ∀ y, G x ⟨cut (fun a b : S => a < b) b₀ x f, hc⟩ y ↔ G x f' y := fun y => by
      refine and_congr_right fun _ => forall_congr' fun x' => forall_congr' fun hx' => ?_
      change (_ → cut (fun a b : S => a < b) b₀ x f x' < y) ↔ _
      unfold cut; rw [ite_eq_left hx']
    have h1 := hH' (x, ⟨cut (fun a b : S => a < b) b₀ x f, hc⟩) (hx.imp fun y hy => (e2 y).2 hy)
    rw [← e] at h1
    exact ⟨(e2 _).1 h1.1, fun y hy => h1.2 y ((e2 y).2 hy)⟩
  by_cases hall : ∀ x, X x → ∃ y, G x f' y
  · exact Or.inl ⟨f', fun x hx => (key x (hall x hx)).1.1, fun x y hx hy hxy => (key y (hall y hy)).1.2 x hxy hx⟩
  · right
    push Not at hall
    obtain ⟨a, ⟨ha, ha'⟩, hmin⟩ := IWO.min (M := N) (p := fun x => X x ∧ ∀ y, ¬ G x f' y) (by fun_prop) hall
    have hlt : ∀ x, X x → x < a → ∃ y, G x f' y := fun x hx hxa => by
      by_contra hn
      push Not at hn
      exact absurd (hmin x ⟨hx, hn⟩) (not_le.2 hxa)
    -- every element of `Y` is a value
    have hval : ∀ y, ∃ x, Y y → X x ∧ x < a ∧ f x = y := fun y => by
      by_cases hy : Y y
      · have h1 : ∃ x, X x ∧ x < a ∧ y ≤ f x := by
          by_contra hn
          push Not at hn
          exact ha' y ⟨hy, fun x hxa hx => hn x hx hxa⟩
        obtain ⟨x, ⟨hx, hxa, hyx⟩, hx'⟩ := IWO.min (M := N) (p := fun x => X x ∧ x < a ∧ y ≤ f x) (by fun_prop) h1
        refine ⟨x, fun _ => ⟨hx, hxa, le_antisymm ((key x (hlt x hx hxa)).2 y ⟨hy, fun x' h1 h2 => ?_⟩) hyx⟩⟩
        by_contra hn
        exact absurd (hx' x' ⟨h2, h1.trans hxa, not_lt.1 hn⟩) (not_le.2 h1)
      · exact ⟨b₀, fun h => (hy h).elim⟩
    obtain ⟨g, hg, hg'⟩ := choice (M := N) (R := fun y x => Y y → X x ∧ x < a ∧ f x = y) (by fun_prop) hval
    refine ⟨a, ⟨g, hg⟩, ha, fun y hy => ⟨(hg' y hy).1, (hg' y hy).2.1⟩, fun y y' hy hy' hyy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hg' y hy
    obtain ⟨h4, h5, h6⟩ := hg' y' hy'
    change g y < g y'
    by_contra hn
    rcases le_iff_lt_or_eq.1 (not_lt.1 hn) with h7 | h7
    · have h8 : f (g y') < f (g y) := (key _ (hlt _ h1 h2)).1.2 _ h7 h4
      rw [h3, h6] at h8
      exact lt_asymm hyy h8
    · rw [← h3, ← h6, h7] at hyy
      exact lt_irrefl _ hyy

/-- The order types of the members of a sequence of sets do not decrease in every step. -/
theorem stable (W : Fn N (Om N) (Fn N S Prop)) : ∃ n, Into (W n) (W (Om.succ n)) := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc, hc'⟩ := choice (M := N) (α := Om N) (β := S × Fn N S S)
    (R := fun n z => W n z.1 ∧ (∀ y, W (Om.succ n) y → W n (z.2 y) ∧ z.2 y < z.1) ∧
      ∀ y y', W (Om.succ n) y → W (Om.succ n) y' → y < y' → z.2 y < z.2 y') (by fun_prop) (fun n => by
      obtain ⟨a, g, h1, h2, h3⟩ := (compare (W n) (W (Om.succ n))).resolve_left (hn n)
      exact ⟨(a, g), h1, h2, h3⟩)
  -- the composite maps
  obtain ⟨G, hG, _, Gs⟩ := Om.rec_ex' (M := N) (⟨fun x => x, by fun_prop⟩ : Fn N S S)
    (F := fun n F => ⟨fun x => F ((c n).2 x), by fun_prop⟩) (Df.lam (by fun_prop) _)
  have mono : ∀ n, ∀ x y, W n x → W n y → x < y → G n x < G n y := by
    refine Om.ind (p := fun n => ∀ x y, W n x → W n y → x < y → G n x < G n y) (by fun_prop) ?_ fun n ih x y hx hy hxy => ?_
    · intro x y _ _ hxy
      simp only [*]
    · rw [Gs]
      exact ih _ _ ((hc' n).2.1 x hx).1 ((hc' n).2.1 y hy).1 ((hc' n).2.2 x y hx hy hxy)
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := IWO.min (M := N) (p := fun v => ∃ n, v = G n (c n).1) (by fun_prop) ⟨_, Om.zero, rfl⟩
  refine absurd (hmin _ ⟨Om.succ n, rfl⟩) (not_le.2 ?_)
  rw [Gs]
  have h1 := (hc' n).2.1 _ (hc' (Om.succ n)).1
  exact mono n _ _ h1.1 (hc' n).1 h1.2

end

/-! ## The states that are reached -/

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {Q : Type} [Cod N Q] [Small N Q]

/-- One step from the state in `t`; the new size is the value of `l` at `i` and the state in `t'`. -/
def nx (l : Fn N (K × Q) S) (ph : Fn N (K × Q × S) Q) (t t' : K × Q × S) (i : K) : K × Q × S :=
  (t.1, ph (t.1, t.2.1, l (i, t'.2.1)), l (i, t'.2.1))

/-- `X` contains the initial states for the indices in `B`, and is closed under the steps given by `B`. -/
def Cl (l : Fn N (K × Q) S) (ph : Fn N (K × Q × S) Q) (q₀ : Q) (η : S) (B : Fn N K Prop) (X : Fn N (K × Q × S) Prop) : Prop :=
  (∀ a, B a → X (a, q₀, η)) ∧ ∀ t t' i, X t → X t' → B i → l (i, t'.2.1) < t.2.2 → X (nx l ph t t' i)

/-- The least set that is closed in the sense of `Cl`. -/
def Rch (l : Fn N (K × Q) S) (ph : Fn N (K × Q × S) Q) (q₀ : Q) (η : S) (B : Fn N K Prop) (t : K × Q × S) : Prop :=
  ∀ X, Cl l ph q₀ η B X → X t

variable {l : Fn N (K × Q) S} {ph : Fn N (K × Q × S) Q} {q₀ : Q} {η : S}

omit [LinearOrder S] [IWO N S] in
@[fun_prop] theorem nx_df {γ : Type} [Cod N γ] {f g : γ → K × Q × S} {i : γ → K} (hf : Df N f) (hg : Df N g) (hi : Df N i) :
    Df N (fun c => nx l ph (f c) (g c) (i c)) := by
  unfold nx; fun_prop

theorem rch_df : Df N (fun z : Fn N K Prop × (K × Q × S) => Rch l ph q₀ η z.1 z.2) := by
  unfold Rch Cl; fun_prop

theorem rch_df' (B : Fn N K Prop) : Df N (Rch l ph q₀ η B) := rch_df.sec B

theorem rch_cl (B : Fn N K Prop) : Cl l ph q₀ η B ⟨Rch l ph q₀ η B, rch_df' B⟩ :=
  ⟨fun a ha _ hX => hX.1 a ha, fun t t' i ht ht' hi h X hX => hX.2 t t' i (ht X hX) (ht' X hX) hi h⟩

omit [Small N K] [Small N S] [IWO N S] [Small N Q] in
theorem rch_mono {B B' : Fn N K Prop} (h : ∀ a, B a → B' a) {t : K × Q × S} (ht : Rch l ph q₀ η B t) :
    Rch l ph q₀ η B' t := fun X hX => ht X ⟨fun a ha => hX.1 a (h a ha), fun t t' i h1 h2 hi => hX.2 t t' i h1 h2 (h i hi)⟩

/-- Every triple that is reached is reached from finitely many indices. -/
theorem rch_fin {B : Fn N K Prop} {t : K × Q × S} (ht : Rch l ph q₀ η B t) :
    ∃ u : Fn N K Prop, Fnt N u ∧ (∀ a, u a → B a) ∧ Rch l ph q₀ η u t := by
  have h0 := rch_df (l := l) (ph := ph) (q₀ := q₀) (η := η)
  have h1 : Df N (fun z : (K × Q × S) × Fn N K Prop => Rch l ph q₀ η z.2 z.1) :=
    h0.comp (f := fun z : (K × Q × S) × Fn N K Prop => (z.2, z.1)) (by fun_prop)
  refine ht ⟨fun t => ∃ u : Fn N K Prop, Fnt N u ∧ (∀ a, u a → B a) ∧ Rch l ph q₀ η u t, by fun_prop⟩ ⟨fun a ha => ?_, ?_⟩
  · refine ⟨⟨fun b => b = a, by fun_prop⟩, fnt_single a, fun b hb => ?_, (rch_cl _).1 a rfl⟩
    rw [show b = a from hb]; exact ha
  · rintro t t' i ⟨u, hu, huB, ht⟩ ⟨u', hu', huB', ht'⟩ hi h
    let v : Fn N K Prop := ⟨fun b => (u b ∨ u' b) ∨ b = i, by fun_prop⟩
    refine ⟨v, fnt_insert (fnt_union u.df hu u' hu') i, ?_, (rch_cl v).2 t t' i ?_ ?_ (Or.inr rfl) h⟩
    · rintro b ((hb | hb) | hb)
      · exact huB b hb
      · exact huB' b hb
      · rw [hb]; exact hi
    · exact rch_mono (fun b hb => Or.inl (Or.inl hb)) ht
    · exact rch_mono (fun b hb => Or.inl (Or.inr hb)) ht'

/-- Countably many indices give countably many triples. -/
theorem rch_ctb {B : Fn N K Prop} (hB : Ctb N B) : Ctb N (Rch l ph q₀ η B) := by
  let step : Fn N (K × Q × S) Prop → Fn N (K × Q × S) Prop := fun X => ⟨fun t => X t ∨
    ∃ z : ((K × Q × S) × (K × Q × S)) × K, ((X z.1.1 ∧ X z.1.2) ∧ B z.2) ∧ l (z.2, z.1.2.2.1) < z.1.1.2.2 ∧
      t = nx l ph z.1.1 z.1.2 z.2, by fun_prop⟩
  have hstep : Df N step := Df.lam (by fun_prop) _
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := N) (⟨fun t => ∃ a, B a ∧ t = (a, q₀, η), by fun_prop⟩ : Fn N (K × Q × S) Prop)
    (F := fun _ X => step X) (by fun_prop)
  have mono : ∀ {n m : Om N}, n ≤ m → ∀ t, g n t → g m t := fun {n m} hnm =>
    Om.mono_of_succ (r := fun X Y : Fn N (K × Q × S) Prop => ∀ t, X t → Y t) hg (by fun_prop) (fun _ _ => id)
      (fun h1 h2 t ht => h2 t (h1 t ht)) (fun n t ht => by rw [gs]; exact Or.inl ht) hnm
  have hc : ∀ n, Ctb N (g n) := by
    refine Om.ind (p := fun n => Ctb N (g n)) (by fun_prop) ?_ fun n ih => ?_
    · rw [g0]; exact hB.image (f := fun a => (a, q₀, η)) (by fun_prop)
    · rw [gs]
      refine (ih.union (((ih.prod ih).prod hB).image
        (f := fun z : ((K × Q × S) × (K × Q × S)) × K => nx l ph z.1.1 z.1.2 z.2) (by fun_prop))).mono ?_
      rintro t (ht | ⟨z, hz, _, h⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨z, hz, h⟩
  refine (Ctb.iUnion (s := fun n t => g n t) (by fun_prop) hc).mono fun t ht =>
    ht ⟨fun t => ∃ n, g n t, by fun_prop⟩ ⟨fun a ha => ⟨Om.zero, ?_⟩, ?_⟩
  · rw [g0]; exact ⟨a, ha, rfl⟩
  · rintro t t' i ⟨n, hn⟩ ⟨m, hm⟩ hi h
    refine ⟨Om.succ (max n m), ?_⟩
    rw [gs]
    exact Or.inr ⟨((t, t'), i), ⟨⟨mono (le_max_left _ _) _ hn, mono (le_max_right _ _) _ hm⟩, hi⟩, h, rfl⟩

end

end Libre

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S]
  {Q : Type} [Cod N Q] [Small N Q]

open Libre in
/-- `q` runs through a set of states, `Λ (q, σ)` says that the state `q` has size at least `σ`, `l (i, q)` is the size of the
`i`-th set in the state `q`, and `ph (a, q, ζ)` is a smaller state of size `ζ` that is good for all `i < a`. If `K` has free
sequences, then the initial state cannot be larger than all the sets. -/
theorem no_descent (hF : Free N K) (hgt : ∀ k : K, ∃ k', k < k') (Λ : Fn N (Q × S) Prop) (bad : Fn N (K × Q) Prop) (l : Fn N (K × Q) S)
    (ph : Fn N (K × Q × S) Q) (hbad : ∀ q σ, Λ (q, σ) → Fnt N (fun i => bad (i, q)))
    (h1 : ∀ a q σ ζ, Λ (q, σ) → ζ < σ → Λ (ph (a, q, ζ), ζ))
    (h2 : ∀ a q σ ζ i, Λ (q, σ) → ζ < σ → i < a → ¬ bad (i, q) → ¬ bad (i, ph (a, q, ζ)) → l (i, ph (a, q, ζ)) < l (i, q))
    (q₀ : Q) (η : S) (hq : Λ (q₀, η)) (hl : ∀ i, ¬ bad (i, q₀) → l (i, q₀) < η) : False := by
  let R : Fn N K Prop → K × Q × S → Prop := Rch l ph q₀ η
  have hR : Df N (fun z : Fn N K Prop × (K × Q × S) => R z.1 z.2) := rch_df
  have hRB : ∀ B, Df N (R B) := fun B => hR.sec B
  -- the sizes of the states that are reached
  have hΛ : ∀ B t, R B t → Λ (t.2.1, t.2.2) := fun B t ht =>
    ht ⟨fun t => Λ (t.2.1, t.2.2), by fun_prop⟩ ⟨fun _ _ => hq, fun t _ _ h _ _ h' => h1 _ _ _ _ h h'⟩
  have hK : Nonempty K := by
    obtain ⟨_, e, _⟩ := hbad _ _ hq
    exact ⟨e Om.zero⟩
  -- the exceptional sets of the finite sets of indices are countable
  obtain ⟨F, hFd, hF'⟩ := choice (M := N) (α := Fn N K Prop) (β := Fn N (Om N) K)
    (R := fun u e => Fnt N u → ∀ i, (∃ t, R u t ∧ bad (i, t.2.1)) → ∃ k, e k = i) (by
      have : Df N (fun z : ((Fn N K Prop × Fn N (Om N) K) × K) × (K × Q × S) => R z.1.1.1 z.2) :=
        hR.comp (f := fun z : ((Fn N K Prop × Fn N (Om N) K) × K) × (K × Q × S) => (z.1.1.1, z.2)) (by fun_prop)
      fun_prop) (fun u => by
      by_cases hu : Fnt N u
      · obtain ⟨e, he⟩ := Ctb.biUnion (rch_ctb (l := l) (ph := ph) (q₀ := q₀) (η := η) hu.ctb)
          (s := fun t i => bad (i, t.2.1)) (by fun_prop) (fun t ht => (hbad _ _ (hΛ u t ht)).ctb) (hRB u) hK
        exact ⟨e, fun _ => he⟩
      · exact ⟨⟨fun _ => hK.some, by fun_prop⟩, fun h => (hu h).elim⟩)
  obtain ⟨z, hz, hz'⟩ := hF ⟨fun x => F x.1 x.2, by fun_prop⟩
  -- the tails of the free sequence
  let B : Om N → Fn N K Prop := fun n => ⟨fun x => ∃ m, n ≤ m ∧ x = z m, by fun_prop⟩
  have hB : Df N B := Df.lam (by fun_prop) _
  have hBs : ∀ n a, B (Om.succ n) a → B n a := fun n a ⟨m, hm, e⟩ => ⟨m, (Om.succ_le.1 hm).le, e⟩
  have hRn : Df N (fun x : Om N × (K × Q × S) => R (B x.1) x.2) :=
    hR.comp (f := fun x : Om N × (K × Q × S) => (B x.1, x.2)) (by fun_prop)
  have hnot : ∀ n t, R (B (Om.succ n)) t → ¬ bad (z n, t.2.1) := by
    intro n t ht hb
    obtain ⟨u, hu, huB, ht⟩ := rch_fin ht
    obtain ⟨k, hk⟩ := hF' u hu (z n) ⟨t, ht, hb⟩
    exact hz' n u hu (fun x hx => (huB x hx).imp fun m hm => ⟨Om.succ_le.1 hm.1, hm.2⟩) k hk
  -- the values of `l` for the indices in the tails
  have hWd : Df N (fun x : Om N × S => x.2 < η ∧ ∃ i t, B x.1 i ∧ R (B x.1) t ∧ x.2 = l (i, t.2.1)) := by
    have : Df N (fun x : ((Om N × S) × K) × (K × Q × S) => R (B x.1.1.1) x.2) :=
      hRn.comp (f := fun x : ((Om N × S) × K) × (K × Q × S) => (x.1.1.1, x.2)) (by fun_prop)
    fun_prop
  obtain ⟨n, h, hW, hmono⟩ := stable (N := N) ⟨fun n => ⟨fun ζ => ζ < η ∧ ∃ i t, B n i ∧ R (B n) t ∧ ζ = l (i, t.2.1),
    hWd.comp (f := fun ζ => (n, ζ)) (by fun_prop)⟩, Df.lam hWd _⟩
  -- an infinite descent at the index `z n` along the states of the index `z (n + 1)`
  have hin : B n (z n) := ⟨n, le_rfl, rfl⟩
  have ha : B (Om.succ n) (z (Om.succ n)) := ⟨_, le_rfl, rfl⟩
  have hia : z n < z (Om.succ n) := hz (Om.lt_succ_self n)
  have hWn : ∀ t, R (B (Om.succ n)) t → l (z n, t.2.1) < η →
      l (z n, t.2.1) < η ∧ ∃ i t', B n i ∧ R (B n) t' ∧ l (z n, t.2.1) = l (i, t'.2.1) := fun t ht h =>
    ⟨h, z n, t, hin, rch_mono (hBs n) ht, rfl⟩
  have ha0 : R (B (Om.succ n)) (z (Om.succ n), q₀, η) := (rch_cl _).1 _ ha
  have hv0 := hl (z n) (hnot n _ ha0)
  obtain ⟨v, ⟨t, ht, hta, rfl, htη, hvt⟩, hmin⟩ := IWO.min (M := N) (p := fun v : S => ∃ t : K × Q × S, R (B (Om.succ n)) t ∧
    t.1 = z (Om.succ n) ∧ l (z n, t.2.1) = v ∧ v < η ∧ h v < t.2.2) (by
      have := hRB (B (Om.succ n))
      fun_prop) ⟨_, _, ha0, rfl, rfl, hv0, (hW _ (hWn _ ha0 hv0)).1⟩
  obtain ⟨hη', i', t', hi', ht', he⟩ := hW _ (hWn t ht htη)
  have h3 := (rch_cl (B (Om.succ n))).2 t t' i' ht ht' hi' (he ▸ hvt)
  have h4 : R (B (Om.succ n)) (t.1, ph (t.1, t.2.1, h (l (z n, t.2.1))), h (l (z n, t.2.1))) := by
    rw [he]; exact h3
  have h5 : l (z n, ph (t.1, t.2.1, h (l (z n, t.2.1)))) < l (z n, t.2.1) :=
    h2 t.1 t.2.1 t.2.2 _ (z n) (hΛ _ t ht) hvt (hta ▸ hia) (hnot n t ht) (hnot n _ h4)
  exact absurd (hmin _ ⟨_, h4, hta, rfl, h5.trans htη, hmono _ _ (hWn _ h4 (h5.trans htη)) (hWn t ht htη) h5⟩) (not_le.2 h5)

end

end Interna
