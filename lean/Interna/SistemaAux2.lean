import Interna.SistemaAux

/-!
# The maps of the directed system

`s (i, i')` is the inverse of the collapse of the captured hull `K1 i i'`. The properties of a directed system are proved one by one.
-/

namespace Interna.Sistema
open Puente OAI.PartitionConsistency Interna

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

omit [Small N T] in
/-- There is no infinite descending sequence. -/
theorem no_desc {y : Om N → T} (hy : Df N y) : ¬ ∀ n, y (Om.succ n) < y n := by
  intro h
  obtain ⟨_, ⟨n, rfl⟩, h1⟩ := IWO.min (M := N) (p := fun x => ∃ n, y n = x) (by fun_prop) ⟨_, Om.zero, rfl⟩
  exact absurd (h1 _ ⟨Om.succ n, rfl⟩) (not_le.2 (h n))

/-! ## The order of the indices -/

theorem le_df {τ ξ : T} : Df N (fun z : Ix N τ ξ × Ix N τ ξ => Ix.le z.1 z.2) := by
  unfold Ix.le; fun_prop

omit [IWO N T] in
theorem le_dir {τ ξ : T} (i i' : Ix N τ ξ) : ∃ i'' : Ix N τ ξ, Ix.le i i'' ∧ Ix.le i' i'' := by
  refine ⟨⟨(max i.1.1 i'.1.1, ⟨fun x => i.1.2 x ∨ i'.1.2 x, by fun_prop⟩), max_lt i.2.1 i'.2.1, fnt_union i.2.2.1 i'.2.2.1, ?_⟩,
    ⟨le_max_left _ _, fun x hx => Or.inl hx⟩, ⟨le_max_right _ _, fun x hx => Or.inr hx⟩⟩
  rintro x (hx | hx)
  · exact i.2.2.2 x hx
  · exact i'.2.2.2 x hx

/-! ## The maps -/

variable {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {k : ℕ} {τ ξ : T}
  (hk : k ≤ m) {θ : T} {j : T → T} (hj : Cap h θ τ j) (hτ : τ ≤ ξ) (hC : Chi h k τ ξ)
  {s : Ix N τ ξ × Ix N τ ξ → T → T} (hs : Inv h hj.df k s) {i i' : Ix N τ ξ} (hi : Ix.le i i')
include hk hτ hC hs hi

/-- The map is the inverse of the collapse. -/
theorem s_co {x : T} (hx : K1 h k hj.df i i' x) : s (i, i') (co (K1 h k hj.df i i') x) = x := by
  have h1 := h.col.lt _ _ _ hx (K1_lt h hj.df hx)
  rw [K1_top h hk hj hτ hC hi] at h1
  obtain ⟨h2, h3⟩ := hs i i' hi _ h1
  exact Col.inj h.col h2 hx h3

omit hk hτ hC in
theorem s_into {x : T} (hx : x < j (co (h.hi k i) ξ)) : s (i, i') x < j (co (h.hi k i') ξ) := K1_lt h hj.df (hs i i' hi x hx).1

omit hk hτ hC in
theorem s_lt {x y : T} (hxy : x < y) (hy : y < j (co (h.hi k i) ξ)) : s (i, i') x < s (i, i') y := by
  refine Col.lt_of h.col (H := K1 h k hj.df i i') ?_
  rw [(hs i i' hi x (hxy.trans hy)).2, (hs i i' hi y hy).2]
  exact hxy

theorem s_inc {x : T} (hx : h.hi k i x) : s (i, i') (j (co (h.hi k i) x)) = j (co (h.hi k i') x) := by
  have hx' := hi_sub h hi hx
  rw [← K1_co h hk hj hτ hC hi hx']
  exact s_co h hk hj hτ hC hs hi ((K1_mem h hk hj hτ hC hi hx').1 hx)

omit hk hs in
theorem K1_ini {x : T} (hx : x < j i.1.1) : K1 h k hj.df i i' x := Hl.gen (hx.trans_le (jdl_le h hj hτ hC hi)) (Or.inl hx)

theorem s_ini {x : T} (hx : x < j i.1.1) : s (i, i') x = x := by
  have h1 : co (K1 h k hj.df i i') x = x :=
    h.col.ini _ (δ := j i.1.1) (fun z hz => K1_ini h hj hτ hC hi hz) hx.le
  have h2 := s_co h hk hj hτ hC hs hi (K1_ini h hj hτ hC hi hx)
  rwa [h1] at h2

/-- Composition of the maps. -/
theorem s_coh {i'' : Ix N τ ξ} (hi' : Ix.le i' i'') {x : T} (hx : x < j (co (h.hi k i) ξ)) :
    s (i', i'') (s (i, i') x) = s (i, i'') x := by
  have hi2 : Ix.le i i'' := ⟨hi.1.trans hi'.1, fun x hx => hi'.2 x (hi.2 x hx)⟩
  have hsub : ∀ z, K1 h k hj.df i i'' z → K1 h k hj.df i' i'' z := fun z hz => by
    refine Hl.mono h.jer.df (j_le h hj hi.1 i'.2.1) ?_ hz
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hi.2 u hu, rfl⟩, rfl⟩
  have key : ∀ z, K1 h k hj.df i' i'' z → (K1 h k hj.df i i'' z ↔ K1 h k hj.df i i' (co (K1 h k hj.df i' i'') z)) := fun z hz => by
    have h1 := collapse_hl h (H := K1 h k hj.df i' i'') (fun _ hx => K1_lt h hj.df hx) (K1_cer h hj.df i' i'') (δ := j i.1.1)
      (a := g1 h k hj.df i i'') (a' := g1 h k hj.df i i')
      (fun z hz => K1_ini h hj hτ hC hi' (hz.trans_le (j_le h hj hi.1 i'.2.1))) (jdl_le h hj hτ hC hi2) ?_ ?_ hz
    · rw [K1_top h hk hj hτ hC hi'] at h1
      exact h1
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact (K1_mem h hk hj hτ hC hi' (hi_gen h (hi2.2 u hu))).1 (hi_gen h (hi.2 u hu))
    · intro y
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, (K1_co h hk hj hτ hC hi' (hi_gen h (hi2.2 u hu))).symm⟩
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨u, hu, rfl⟩, K1_co h hk hj hτ hC hi' (hi_gen h (hi2.2 u hu))⟩
  have him : IsIm (co (K1 h k hj.df i' i'')) (K1 h k hj.df i i'') (K1 h k hj.df i i') := by
    intro y
    constructor
    · intro hy
      have h1 : y < co (K1 h k hj.df i' i'') (j (co (h.hi k i'') ξ)) := by
        rw [K1_top h hk hj hτ hC hi']; exact K1_lt h hj.df hy
      obtain ⟨z, hz, _, rfl⟩ := h.col.sur _ _ _ h1
      exact ⟨z, (key z hz).2 hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (key z (hsub z hz)).1 hz
  obtain ⟨h1, h2⟩ := hs i i' hi x hx
  obtain ⟨h3, h4⟩ := hs i' i'' hi' _ (K1_lt h hj.df h1)
  have h5 : K1 h k hj.df i i'' (s (i', i'') (s (i, i') x)) := (key _ h3).2 (by rw [h4]; exact h1)
  have h6 := h.col.comp hsub him (Or.inl h3)
  rw [h4, h2] at h6
  have h7 := s_co h hk hj hτ hC hs hi2 h5
  rw [← h6] at h7
  exact h7.symm

/-! ## Truth of formulas -/

omit hk hτ hC in
theorem s_sat {n : ℕ} (φ : Fml n) (hφ : Ok (Λ m) φ) {y : T} (hy : y < j (co (h.hi k i) ξ)) (v : Tp T n) (hv : v.In (fun z => z < y)) :
    Sl E y v φ ↔ Sl E (s (i, i') y) (v.map (s (i, i'))) φ := by
  obtain ⟨h1, h2⟩ := hs i i' hi y hy
  have h3 := collapse_sat h (H := K1 h k hj.df i i') (fun _ hx => K1_lt h hj.df hx) (K1_cer h hj.df i i') φ hφ h1 (v.map (s (i, i')))
    (Tp.In.map (fun z hz => (hs i i' hi z (hz.trans hy)).1) hv) 
    (Tp.In.map (U := fun z => z < y) (V := fun z => z < s (i, i') y) (f := s (i, i')) (fun z hz => s_lt h hj hs hi hz hy) hv)
  rw [h2, Tp.map_map, Tp.map_id_of (fun z hz => (hs i i' hi z (hz.trans hy)).2) hv] at h3
  exact h3.symm

theorem s_top {n : ℕ} (φ : Fml n) (hφ : Ok (Λ k) φ) (v : Tp T n) (hv : v.In (fun z => z < j (co (h.hi k i) ξ))) :
    Sl E (j (co (h.hi k i) ξ)) v φ ↔ Sl E (j (co (h.hi k i') ξ)) (v.map (s (i, i'))) φ := by
  have h3 := collapse_top h (H := K1 h k hj.df i i') (fun _ hx => K1_lt h hj.df hx) (K1_cer h hj.df i i') φ hφ (v.map (s (i, i')))
    (Tp.In.map (fun z hz => (hs i i' hi z hz).1) hv)
  rw [K1_top h hk hj hτ hC hi, Tp.map_map, Tp.map_id_of (fun z hz => (hs i i' hi z hz).2) hv] at h3
  exact h3.symm

/-! ## Cuts -/

omit hk hτ hs hi in
include hj in
theorem lt_of_co {y : T} (hy : h.hi k i y) {t : T} (ht : t < j (co (h.hi k i) y)) : t < j (co (h.hi k i) ξ) :=
  ht.trans (hj.lt _ _ (h.col.lt _ _ _ hy (hi_lt h hy)) (hC i))

theorem s_cut {y : T} (hy : h.hi k i y) {t : T} (ht : t < j (co (h.hi k i) y)) : s (i, i') t < j (co (h.hi k i') y) := by
  refine Col.lt_of h.col (H := K1 h k hj.df i i') ?_
  rw [(hs i i' hi t (lt_of_co h hj hC hy ht)).2, K1_co h hk hj hτ hC hi (hi_sub h hi hy)]
  exact ht

theorem s_cof {z y : T} (hy : h.hi k i y) (hz : h.hi k i' z) (hyz : ∀ x, h.hi k i x → x < y → x < z) {t : T}
    (ht : t < j (co (h.hi k i) y)) : s (i, i') t < j (co (h.hi k i') z) := by
  by_contra hn
  obtain ⟨w, hw, h1, h2⟩ := hj.nxt k hk (co (h.hi k i') ξ) i.1.1 (g0 h k i i') (g1 h k hj.df i i') (hC i') (dl_le h hτ hi) (g0_fnt h)
    (fun _ hx => g0_lt h hi hx) (fun _ => Iff.rfl) (co (h.hi k i') z) (co (h.hi k i') y) (h.col.mono _ (hi_lt h hz).le)
    (h.col.mono _ (hi_lt h hy).le)
    ⟨s (i, i') t, (hs i i' hi t (lt_of_co h hj hC hy ht)).1, not_lt.1 hn, s_cut h hk hj hτ hC hs hi hy ht⟩
  obtain ⟨u, hu, rfl⟩ := (K0_im h hτ hi w).1 hw
  exact absurd (h.col.lt _ _ _ (hi_sub h hi hu) (hyz u hu (Col.lt_of h.col h2))) (not_lt.2 h1)

theorem s_loc {i₂ : Ix N τ ξ} (hi₂ : Ix.le i₂ i') {y : T} (hy : h.hi k i y)
    (e : ∀ x, x < y → (h.hi k i x ↔ h.hi k i₂ x)) {t : T} (ht : t < j (co (h.hi k i) y)) : s (i, i') t = s (i₂, i') t := by
  have h0 : ∀ x, x < co (h.hi k i') y → (K0 h k i i' x ↔ K0 h k i₂ i' x) := fun x hx => by
    obtain ⟨u, hu, huy, rfl⟩ := h.col.sur _ _ _ hx
    rw [← K0_iff h hτ hi hu, ← K0_iff h hτ hi₂ hu]
    exact e u huy
  have h1 : ∀ x, x < j (co (h.hi k i') y) → (K1 h k hj.df i i' x ↔ K1 h k hj.df i₂ i' x) :=
    hj.dif k hk (co (h.hi k i') ξ) i.1.1 i₂.1.1 (g0 h k i i') (g1 h k hj.df i i') (g0 h k i₂ i') (g1 h k hj.df i₂ i') (hC i')
      (dl_le h hτ hi) (dl_le h hτ hi₂) (g0_fnt h) (g0_fnt h) (fun _ hx => g0_lt h hi hx) (fun _ hx => g0_lt h hi₂ hx) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) (co (h.hi k i') y) (h.col.mono _ (hi_lt h hy).le) h0
  obtain ⟨h2, h3⟩ := hs i i' hi t (lt_of_co h hj hC hy ht)
  have h4 := s_cut h hk hj hτ hC hs hi hy ht
  have h5 := s_co h hk hj hτ hC hs hi₂ ((h1 _ h4).1 h2)
  rw [← h.col.congr (fun z hz => h1 z (hz.trans h4)), h3] at h5
  exact h5.symm

omit hi in
/-- There is no infinite descending sequence in the limit. -/
theorem s_wf : ¬ ∃ (i : Fn N (Om N) (Ix N τ ξ)) (t : Fn N (Om N) T), ∀ n, Ix.le (i n) (i (Om.succ n)) ∧ t n < j (co (h.hi k (i n)) ξ) ∧
    t (Om.succ n) < s (i n, i (Om.succ n)) (t n) := by
  rintro ⟨i, t, ht⟩
  have d1 : Df N (fun n => h.hi k (i n)) := (df_hi h k).comp (f := fun n => i n) (by fun_prop)
  have d2 : Df N (fun n => g0 h k (i n) (i (Om.succ n))) := (df_g0 h k).comp (f := fun n => (i n, i (Om.succ n))) (by fun_prop)
  have d3 : Df N (fun n => g1 h k hj.df (i n) (i (Om.succ n))) :=
    (df_g1 h k hj.df).comp (f := fun n => (i n, i (Om.succ n))) (by fun_prop)
  obtain ⟨t', ht'⟩ := hj.seq k hk ⟨fun n => co (h.hi k (i n)) ξ, df_co h d1 (by fun_prop)⟩ ⟨fun n => (i n).1.1, by fun_prop⟩
    ⟨fun n => g0 h k (i n) (i (Om.succ n)), d2⟩ ⟨fun n => g1 h k hj.df (i n) (i (Om.succ n)), d3⟩
    (fun n => ⟨hC (i n), dl_le h hτ (ht n).1, g0_fnt h, fun _ hx => g0_lt h (ht n).1 hx, fun _ => Iff.rfl⟩)
    ⟨t, fun n => ⟨(ht n).2.1, s (i n, i (Om.succ n)) (t n), (hs _ _ (ht n).1 _ (ht n).2.1).1, (hs _ _ (ht n).1 _ (ht n).2.1).2, (ht n).2.2⟩⟩
  have h1 : ∀ n, ∃ y, h.hi k (i n) y ∧ co (h.hi k (i n)) y = t' n ∧ t' (Om.succ n) < co (h.hi k (i (Om.succ n))) y := fun n => by
    obtain ⟨_, x, hx, h2, h3⟩ := ht' n
    obtain ⟨y, hy, rfl⟩ := (K0_im h hτ (ht n).1 x).1 hx
    exact ⟨y, hy, (co_K0 h hτ (ht n).1 (hi_sub h (ht n).1 hy)).symm.trans h2, h3⟩
  have d4 : Df N (fun z : Om N × T => co (h.hi k (i z.1)) z.2) := df_co h (d1.comp (f := fun z : Om N × T => z.1) (by fun_prop)) (by fun_prop)
  have d5 : Df N (fun z : Om N × T => co (h.hi k (i (Om.succ z.1))) z.2) :=
    df_co h (d1.comp (f := fun z : Om N × T => Om.succ z.1) (by fun_prop)) (by fun_prop)
  have d6 : Df N (fun z : Om N × T => h.hi k (i z.1) z.2) :=
    Df.app (F := fun z : Om N × T => h.hi k (i z.1)) (d1.comp (f := fun z : Om N × T => z.1) (by fun_prop)) (by fun_prop)
  obtain ⟨y, hy, hy'⟩ := choice (M := N) (α := Om N) (β := T)
    (R := fun n y => h.hi k (i n) y ∧ co (h.hi k (i n)) y = t' n ∧ t' (Om.succ n) < co (h.hi k (i (Om.succ n))) y)
    (d6.and ((d4.eq (by fun_prop)).and (Df.plt (by fun_prop) d5))) h1
  refine no_desc hy fun n => Col.lt_of h.col (H := h.hi k (i (Om.succ n))) ?_
  rw [(hy' (Om.succ n)).2.1]
  exact (hy' n).2.2

end

end Interna.Sistema
