import Interna.Casco

/-!
# The collapse of a closed set

A closed set `H` at the level `ξ` is isomorphic to the level `co H ξ`, its order type.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Colapso

/-- The image of a tuple of members of `S` is a tuple of members of `S'`. -/
theorem in_map {A B : Type} {S : A → Prop} {S' : B → Prop} {e : A → B} (h : ∀ x, S x → S' (e x)) :
    ∀ {n : ℕ} {v : Tp A n}, v.In S → (v.map e).In S'
  | 0, _, _ => trivial
  | _ + 1, _, hv => ⟨in_map h hv.1, h _ hv.2⟩

/-- A tuple of images of members of `S` is the image of a tuple of members of `S`. -/
theorem in_lift {A B : Type} {S : A → Prop} {S' : B → Prop} {e : A → B} (h : ∀ y, S' y → ∃ x, S x ∧ e x = y) :
    ∀ {n : ℕ} {v : Tp B n}, v.In S' → ∃ u : Tp A n, u.In S ∧ u.map e = v
  | 0, _, _ => ⟨(), trivial, rfl⟩
  | _ + 1, _, hv => by
    obtain ⟨u, hu, hu'⟩ := in_lift h hv.1
    obtain ⟨x, hx, hx'⟩ := h _ hv.2
    exact ⟨(u, x), ⟨hu, hx⟩, Prod.ext hu' hx'⟩

theorem in_and {A : Type} {S S' : A → Prop} : ∀ {n : ℕ} {v : Tp A n}, v.In S → v.In S' → v.In (fun x => S x ∧ S' x)
  | 0, _, _, _ => trivial
  | _ + 1, _, h, h' => ⟨in_and h.1 h'.1, h.2, h'.2⟩

end Colapso
open Colapso

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

variable (N T) in
theorem exists_col [Nonempty T] : ∃ co : Fn N T Prop → T → T, Col N co := by
  obtain ⟨b₀⟩ := ‹Nonempty T›
  obtain ⟨F, hF, h⟩ := choice (M := N) (α := Fn N T Prop) (β := Fn N T T) (R := fun H c => (∀ x, c x ≤ x) ∧
    (∀ x y, H x → x < y → c x < c y) ∧ ∀ x z, z < c x → ∃ y, H y ∧ y < x ∧ c y = z) (by fun_prop) fun H => by
      obtain ⟨j, hj, h1, h2, h3⟩ := exists_collapse H.df b₀
      exact ⟨⟨j, hj⟩, h1, h2, h3⟩
  exact ⟨fun H => F H, by fun_prop, fun H => (h H).1, fun H => (h H).2.1, fun H => (h H).2.2⟩

variable {co : Fn N T Prop → T → T}

omit [IWO N T] in
theorem Colapso.df_co (h : Col N co) (H : Fn N T Prop) : Df N (co H) := h.df.sec H

/-- The collapse is determined by its values: a strictly increasing map of the part of `H` below `y` onto the elements less than `r` is the collapse. -/
theorem Col.uniq (h : Col N co) (H : Fn N T Prop) {f : T → T} (hf : Df N f) {y r : T} (h1 : ∀ x, H x → x < y → f x < r)
    (h2 : ∀ x x', H x → H x' → x < x' → x' < y → f x < f x') (h3 : ∀ z, z < r → ∃ x, H x ∧ x < y ∧ f x = z) :
    co H y = r ∧ ∀ x, H x → x < y → co H x = f x := by
  have hd := df_co h H
  have key : ∀ x, H x → x < y → co H x = f x := by
    refine IWO.ind (M := N) (p := fun x => H x → x < y → co H x = f x) (by fun_prop) fun x ih hx hxy => ?_
    rcases lt_trichotomy (co H x) (f x) with h4 | h4 | h4
    · obtain ⟨x', h5, h6, h7⟩ := h3 _ (h4.trans (h1 x hx hxy))
      have h8 : x' < x := by
        rcases lt_trichotomy x' x with h8 | rfl | h8
        · exact h8
        · exact absurd h7 h4.ne'
        · exact absurd (h7 ▸ h2 x x' hx h5 h8 h6) h4.asymm
      have h9 := h.lt H x' x h5 h8
      rw [ih x' h8 h5 h6, h7] at h9
      exact (lt_irrefl _ h9).elim
    · exact h4
    · obtain ⟨x', h5, h6, h7⟩ := h.sur H x _ h4
      have h8 := h2 x' x h5 hx h6 hxy
      rw [← ih x' h6 h5 (h6.trans hxy), h7] at h8
      exact (lt_irrefl _ h8).elim
  refine ⟨?_, key⟩
  rcases lt_trichotomy (co H y) r with h4 | h4 | h4
  · obtain ⟨x, h5, h6, h7⟩ := h3 _ h4
    have h8 := h.lt H x y h5 h6
    rw [key x h5 h6, h7] at h8
    exact (lt_irrefl _ h8).elim
  · exact h4
  · obtain ⟨x, h5, h6, h7⟩ := h.sur H y _ h4
    have h8 := h1 x h5 h6
    rw [← key x h5 h6, h7] at h8
    exact (lt_irrefl _ h8).elim

/-- The order type of the part below `x` depends only on this part. -/
theorem Col.congr (h : Col N co) {H H' : Fn N T Prop} {x : T} (e : ∀ z, z < x → (H z ↔ H' z)) : co H x = co H' x := by
  refine (h.uniq H (f := co H') (df_co h H') (fun z hz hzx => h.lt H' z x ((e z hzx).1 hz) hzx)
    (fun z z' hz hz' hzz hzx => h.lt H' z z' ((e z (hzz.trans hzx)).1 hz) hzz) fun z hz => ?_).1
  obtain ⟨y, h1, h2, h3⟩ := h.sur H' x z hz
  exact ⟨y, (e y h2).2 h1, h2, h3⟩

theorem Col.mono (h : Col N co) (H : Fn N T Prop) {x y : T} (hxy : x ≤ y) : co H x ≤ co H y := by
  refine not_lt.1 fun h1 => ?_
  obtain ⟨z, hz, hzx, e⟩ := h.sur H x _ h1
  exact absurd e (h.lt H z y hz (hzx.trans_le hxy)).ne

theorem Colapso.lt_iff (h : Col N co) (H : Fn N T Prop) {x y : T} (hx : H x) : co H x < co H y ↔ x < y :=
  ⟨fun h1 => not_le.1 fun h2 => absurd h1 (not_lt.2 (h.mono H h2)), h.lt H x y hx⟩

omit [IWO N T] in
theorem Colapso.inj (h : Col N co) (H : Fn N T Prop) {x y : T} (hx : H x) (hy : H y) (e : co H x = co H y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd e (h.lt H x y hx h1).ne
  · exact h1
  · exact absurd e (h.lt H y x hy h1).ne'

/-- The collapse is the identity on an initial segment. -/
theorem Col.ini (h : Col N co) (H : Fn N T Prop) {δ : T} (hδ : ∀ z, z < δ → H z) {x : T} (hx : x ≤ δ) : co H x = x :=
  (h.uniq H (f := fun z => z) (by fun_prop) (fun _ _ hz => hz) (fun _ _ _ _ hz _ => hz)
    fun z hz => ⟨z, hδ z (hz.trans_le hx), hz, rfl⟩).1

/-- The collapse of a subset `K` of `H` is the collapse of the image of `K`, composed with the collapse of `H`. -/
theorem Col.comp (h : Col N co) {H K K' : Fn N T Prop} (hK : ∀ x, K x → H x) (hK' : IsIm (co H) K K') {x : T} (hx : H x ∨ ∀ z, K z → z < x) :
    co K' (co H x) = co K x := by
  have h1 := df_co h H
  have h2 := df_co h K'
  have h3 : ∀ z, K z → K' (co H z) := fun z hz => (hK' _).2 ⟨z, hz, rfl⟩
  refine ((h.uniq K (f := fun z => co K' (co H z)) (h2.comp h1) (fun z hz hzx => h.lt K' _ _ (h3 z hz) (h.lt H z x (hK z hz) hzx))
    (fun z z' hz _ hzz _ => h.lt K' _ _ (h3 z hz) (h.lt H z z' (hK z hz) hzz)) fun w hw => ?_).1).symm
  obtain ⟨w', h4, h5, h6⟩ := h.sur K' _ _ hw
  obtain ⟨z, hz, rfl⟩ := (hK' _).1 h4
  exact ⟨z, hz, (lt_iff h H (hK z hz)).1 h5, h6⟩

variable {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ} (h : Mar N E Λ m co) {ξ : T} {H : Fn N T Prop} (hH : ∀ x, H x → x < ξ) (hc : Cer E Λ m k ξ H)
include h hH hc

/-- The collapse of a closed set preserves the relation. -/
theorem collapse_rel {x y : T} (hx : H x) (hy : H y) : E x y ↔ E (co H x) (co H y) := by
  obtain ⟨φ, hφ, hφ'⟩ := h.rul
  have hd := df_co h.col H
  have hE := h.jer.df
  -- the rule reflects
  have refl : ∀ x y, H x → H y → (E x y ↔ x < y ∧ Phi (fun z => H z ∧ z < y) (fun a b => a < b) E x) := fun x y hx hy => by
    rw [h.jer.spec]
    refine and_congr_right fun hxy => ?_
    rw [hφ, hφ]
    exact (hc.sat_bdd hE hy (hH y hy) φ hφ' ((), x) ⟨trivial, hx⟩ ⟨trivial, hxy⟩).symm
  suffices hs : ∀ y, H y → ∀ x, H x → (E x y ↔ E (co H x) (co H y)) from hs y hy x hx
  refine IWO.ind (M := N) (p := fun y => H y → ∀ x, H x → (E x y ↔ E (co H x) (co H y))) (by
    have h4 : Df N (fun z : T × T => E z.2 z.1) := hE.comp (f := fun z : T × T => (z.2, z.1)) (by fun_prop)
    have h5 : Df N (fun z : T × T => E (co H z.2) (co H z.1)) := hE.comp (f := fun z : T × T => (co H z.2, co H z.1)) (by fun_prop)
    fun_prop) fun y ih hy x hx => ?_
  rw [refl x y hx hy, h.jer.spec (co H x) (co H y), lt_iff h.col H hx]
  refine and_congr_right fun hxy => ?_
  refine Phi.map (U := fun z => H z ∧ z < y) (U' := fun z => z < co H y) (lt := fun a b => a < b) (lt' := fun a b => a < b)
    (E := E) (E' := E) (co H) (fun z hz => h.col.lt H z y hz.1 hz.2) (fun z hz => ?_) (fun u w hu hw => inj h.col H hu.1 hw.1)
    (fun u w hu _ => (lt_iff h.col H hu.1).symm) (fun u w hu hw => ih w hw.2 hw.1 u hu.1) ⟨hx, hxy⟩
  obtain ⟨w, h4, h5, h6⟩ := h.col.sur H y z hz
  exact ⟨w, ⟨h4, h5⟩, h6⟩

/-- It preserves the truth of the formulas of the list at the levels in the closed set. -/
theorem collapse_sat {n : ℕ} (φ : Fml n) (hφ : Ok (Λ m) φ) {y : T} (hy : H y) (v : Tp T n) (hv : v.In H) (hvy : v.In (fun z => z < y)) :
    Sl E y v φ ↔ Sl E (co H y) (v.map (co H)) φ := by
  rw [← hc.sat_bdd h.jer.df hy (hH y hy) φ hφ v hv hvy]
  refine Sat.map (U := fun z => H z ∧ z < y) (U' := fun z => z < co H y) (co H) (fun z hz => h.col.lt H z y hz.1 hz.2) (fun z hz => ?_)
    (fun u w hu hw => inj h.col H hu.1 hw.1) (fun u w hu _ => (lt_iff h.col H hu.1).symm)
    (fun u w hu hw => collapse_rel h hH hc hu.1 hw.1) φ v (in_and hv hvy)
  obtain ⟨w, h4, h5, h6⟩ := h.col.sur H y z hz
  exact ⟨w, ⟨h4, h5⟩, h6⟩

/-- It preserves the truth of the formulas of the step at the top. -/
theorem collapse_top {n : ℕ} (φ : Fml n) (hφ : Ok (Λ k) φ) (v : Tp T n) (hv : v.In H) :
    Sl E ξ v φ ↔ Sl E (co H ξ) (v.map (co H)) φ := by
  rw [← hc.sat_top h.jer.df hH φ hφ v hv]
  refine Sat.map (U := H) (U' := fun z => z < co H ξ) (co H) (fun z hz => h.col.lt H z ξ hz (hH z hz)) (fun z hz => ?_)
    (fun u w hu hw => inj h.col H hu hw) (fun u w hu _ => (lt_iff h.col H hu).symm)
    (fun u w hu hw => collapse_rel h hH hc hu hw) φ v hv
  obtain ⟨w, h4, _, h6⟩ := h.col.sur H ξ z hz
  exact ⟨w, h4, h6⟩

/-- It preserves least witnesses at the levels in the closed set. A least witness for the collapse comes from a least witness if the formula belongs to
the list. -/
theorem collapse_lw {n : ℕ} (ψ : Fml (n + 1)) (hψ : Ok (Λ m) ψ) {y : T} (hy : H y) (v : Tp T n) (hv : v.In H) (hvy : v.In (fun z => z < y)) {x : T}
    (hx : H x) : (Lw E y v ψ x → Lw E (co H y) (v.map (co H)) ψ (co H x)) ∧
      ((⟨n, ψ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m → Lw E (co H y) (v.map (co H)) ψ (co H x) → Lw E y v ψ x) := by
  have key : ∀ x, H x → x < y → (Sl E y (n := n + 1) (v, x) ψ ↔ Sl E (co H y) (n := n + 1) (v.map (co H), co H x) ψ) := fun x hx hxy =>
    collapse_sat h hH hc ψ hψ hy (n := n + 1) (v, x) ⟨hv, hx⟩ ⟨hvy, hxy⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h.col.lt H x y hx h1, (key x hx h1).1 h2, fun z hz h4 => ?_⟩
    obtain ⟨x', h5, h6, rfl⟩ := h.col.sur H x z hz
    exact h3 x' h6 ((key x' h5 (h6.trans h1)).2 h4)
  · rintro hm ⟨h1, h2, h3⟩
    have h1 := (lt_iff h.col H hx).1 h1
    obtain ⟨x', h4⟩ := exists_lw h.jer.df v ψ ⟨x, h1, (key x hx h1).2 h2⟩
    have h5 : H x' := hc.1 y hy (hH y hy) ⟨n, ψ⟩ hm v hv hvy x' h4
    rcases lt_trichotomy x x' with h6 | rfl | h6
    · exact (h4.2.2 x h6 ((key x hx h1).2 h2)).elim
    · exact h4
    · exact (h3 _ (h.col.lt H x' x h5 h6) ((key x' h5 h4.1).1 h4.2.1)).elim

/-- It preserves least witnesses at the top. A least witness for the collapse comes from a least witness if the formula belongs to the step. -/
theorem collapse_lw_top {n : ℕ} (ψ : Fml (n + 1)) (hψ : Ok (Λ k) ψ) (v : Tp T n) (hv : v.In H) {x : T} (hx : H x) :
    (Lw E ξ v ψ x → Lw E (co H ξ) (v.map (co H)) ψ (co H x)) ∧
      ((⟨n, ψ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ k → Lw E (co H ξ) (v.map (co H)) ψ (co H x) → Lw E ξ v ψ x) := by
  have key : ∀ x, H x → (Sl E ξ (n := n + 1) (v, x) ψ ↔ Sl E (co H ξ) (n := n + 1) (v.map (co H), co H x) ψ) := fun x hx =>
    collapse_top h hH hc ψ hψ (n := n + 1) (v, x) ⟨hv, hx⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h.col.lt H x ξ hx h1, (key x hx).1 h2, fun z hz h4 => ?_⟩
    obtain ⟨x', h5, h6, rfl⟩ := h.col.sur H x z hz
    exact h3 x' h6 ((key x' h5).2 h4)
  · rintro hm ⟨_, h2, h3⟩
    obtain ⟨x', h4⟩ := exists_lw h.jer.df v ψ ⟨x, hH x hx, (key x hx).2 h2⟩
    have h5 : H x' := hc.2 ⟨n, ψ⟩ hm v hv (hv.mono hH) x' h4
    rcases lt_trichotomy x x' with h6 | rfl | h6
    · exact (h4.2.2 x h6 ((key x hx).2 h2)).elim
    · exact h4
    · exact (h3 _ (h.col.lt H x' x h5 h6) ((key x' h5).1 h4.2.1)).elim

omit [IWO N T] hH hc in
/-- A formula of a step has its existential subformulas in the step. -/
theorem Colapso.ok_step : ∀ k, ∀ ψ ∈ Λ k, Ok (Λ k) ψ.2
  | 0, ψ, hψ => by rw [h.lad.zero] at hψ; simp at hψ
  | k + 1, ψ, hψ => (h.lad.ok k ψ hψ).mono (h.lad.mono k)

/-- The preimage of a closed set is closed. -/
theorem Colapso.cer_pre {K : T → Prop} (hK : Cer E Λ m k (co H ξ) K) : Cer E Λ m k ξ (fun z => H z ∧ K (co H z)) := by
  refine ⟨fun y hy hyξ ψ hψ v hv hvy x hx => ?_, fun ψ hψ v hv hvξ x hx => ?_⟩
  · have h1 : v.In H := hv.mono fun _ hz => hz.1
    have h2 : H x := hc.1 y hy.1 hyξ ψ hψ v h1 hvy x hx
    exact ⟨h2, hK.1 _ hy.2 (h.col.lt H y ξ hy.1 hyξ) ψ hψ _ (in_map (fun _ hz => hz.2) hv)
      (in_map (S := fun z => H z ∧ z < y) (fun z hz => h.col.lt H z y hz.1 hz.2) (in_and h1 hvy)) _
      ((collapse_lw h hH hc ψ.2 (ok_step h m ψ hψ) hy.1 v h1 hvy h2).1 hx)⟩
  · have h1 : v.In H := hv.mono fun _ hz => hz.1
    have h2 : H x := hc.2 ψ hψ v h1 hvξ x hx
    exact ⟨h2, hK.2 ψ hψ _ (in_map (fun _ hz => hz.2) hv) (in_map (fun z hz => h.col.lt H z ξ hz (hH z hz)) h1) _
      ((collapse_lw_top h hH hc ψ.2 (ok_step h k ψ hψ) v h1 h2).1 hx)⟩

/-- The image of a closed set is closed. -/
theorem Colapso.cer_im {K : T → Prop} (hK : Cer E Λ m k ξ K) : Cer E Λ m k (co H ξ) (fun w => ∃ z, (H z ∧ K z) ∧ co H z = w) := by
  refine ⟨?_, fun ψ hψ v hv hvξ x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ψ hψ v hv hvy x hx
    obtain ⟨u, hu, rfl⟩ := in_lift (S := fun z => (H z ∧ K z) ∧ z < y) (e := co H) (by
      rintro _ ⟨⟨z, hz, rfl⟩, h1⟩
      exact ⟨z, ⟨hz, (lt_iff h.col H hz.1).1 h1⟩, rfl⟩) (in_and hv hvy)
    obtain ⟨x, h1, h2, rfl⟩ := h.col.sur H y x hx.1
    have h3 : u.In H := hu.mono fun _ hz => hz.1.1
    have h4 : u.In (fun z => z < y) := hu.mono fun _ hz => hz.2
    exact ⟨x, ⟨h1, hK.1 y hy.2 (hH y hy.1) ψ hψ u (hu.mono fun _ hz => hz.1.2) h4 x
      ((collapse_lw h hH hc ψ.2 (ok_step h m ψ hψ) hy.1 u h3 h4 h1).2 hψ hx)⟩, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := in_lift (S := fun z => H z ∧ K z) (e := co H) (fun _ hz => hz) hv
    obtain ⟨x, h1, _, rfl⟩ := h.col.sur H ξ x hx.1
    have h3 : u.In H := hu.mono fun _ hz => hz.1
    exact ⟨x, ⟨h1, hK.2 ψ hψ u (hu.mono fun _ hz => hz.2) (h3.mono hH) x
      ((collapse_lw_top h hH hc ψ.2 (ok_step h k ψ hψ) u h3 h1).2 hψ hx)⟩, rfl⟩

/-- **The image of a hull** that is generated by elements of the closed set. -/
theorem collapse_hl {δ : T} {a a' : Fn N T Prop} (hδ : ∀ z, z < δ → H z) (hδξ : δ ≤ ξ) (ha : ∀ z, a z → H z) (ha' : IsIm (co H) a a') {x : T} (hx : H x) :
    Hl N E Λ m k ξ δ a x ↔ Hl N E Λ m k (co H ξ) δ a' (co H x) := by
  have hd := df_co h.col H
  constructor
  · intro h1
    refine ⟨h.col.lt H x ξ hx h1.1, fun K hK hKc => ?_⟩
    refine (h1.2 ⟨fun z => H z ∧ K (co H z), by fun_prop⟩ (fun z hz hz' => ?_) (cer_pre h hH hc hKc)).2
    rcases hz' with h2 | h2
    · refine ⟨hδ z h2, hK _ (h.col.lt H z ξ (hδ z h2) hz) (Or.inl ?_)⟩
      rw [h.col.ini H hδ h2.le]
      exact h2
    · exact ⟨ha z h2, hK _ (h.col.lt H z ξ (ha z h2) hz) (Or.inr ((ha' _).2 ⟨z, h2, rfl⟩))⟩
  · intro h1
    refine ⟨hH x hx, fun K hK hKc => ?_⟩
    have h3 : ∀ z, z < co H ξ → z < δ ∨ a' z → ∃ w, (H w ∧ K w) ∧ co H w = z := by
      rintro z _ (h2 | h2)
      · exact ⟨z, ⟨hδ z h2, hK z (h2.trans_le hδξ) (Or.inl h2)⟩, h.col.ini H hδ h2.le⟩
      · obtain ⟨w, hw, rfl⟩ := (ha' _).1 h2
        exact ⟨w, ⟨ha w hw, hK w (hH w (ha w hw)) (Or.inr hw)⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := h1.2 ⟨fun w => ∃ z, (H z ∧ K z) ∧ co H z = w, by fun_prop⟩ h3 (cer_im h hH hc hKc)
    exact inj h.col H hz.1 hx e ▸ hz.2

/-- A hull whose generators beyond the initial segment `δ` have the images `a'` is isomorphic to the level `co H ξ`, and this level is the hull of `a'`. -/
theorem collapse_full {δ : T} {a a' : Fn N T Prop} (hδξ : δ ≤ ξ) (hHe : ∀ x, H x ↔ Hl N E Λ m k ξ δ a x) (haξ : ∀ z, a z → z < ξ) (ha' : IsIm (co H) a a')
    {x : T} (hx : x < co H ξ) : Hl N E Λ m k (co H ξ) δ a' x := by
  obtain ⟨z, hz, _, rfl⟩ := h.col.sur H ξ x hx
  exact (collapse_hl h hH hc (fun w hw => (hHe w).2 (Hl.gen (hw.trans_le hδξ) (Or.inl hw))) hδξ
    (fun w hw => (hHe w).2 (Hl.gen (haξ w hw) (Or.inr hw))) ha' hz).1 ((hHe z).1 hz)

end

end Interna
