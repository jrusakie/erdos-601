import Interna.Marco

/-!
# Hulls: closure, generation, finite support, reflection
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-! ## Lists of formulas in steps -/

namespace Casco

/-- The list of all `ψ` such that `∃ ψ` is a subformula. -/
def sub : {n : ℕ} → Fml n → Ws
  | _, .lt _ _ => []
  | _, .mem _ _ => []
  | _, .eq _ _ => []
  | _, .neg φ => sub φ
  | _, .and φ ψ => sub φ ++ sub ψ
  | n, .ex φ => ⟨n, φ⟩ :: sub φ

/-- The quantifier depth. -/
def dp : {n : ℕ} → Fml n → ℕ
  | _, .lt _ _ => 0
  | _, .mem _ _ => 0
  | _, .eq _ _ => 0
  | _, .neg φ => dp φ
  | _, .and φ ψ => max (dp φ) (dp ψ)
  | _, .ex φ => dp φ + 1

theorem ok_of_sub {Ψ : Ws} : ∀ {n : ℕ} (φ : Fml n), sub φ ⊆ Ψ → Ok Ψ φ := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro _; trivial
  | neg φ ih => exact ih
  | and φ ψ h1 h2 =>
    intro h
    exact ⟨h1 fun χ hχ => h (List.mem_append_left _ hχ), h2 fun χ hχ => h (List.mem_append_right _ hχ)⟩
  | ex φ ih => intro h; exact ⟨ih fun χ hχ => h (List.mem_cons_of_mem _ hχ), h List.mem_cons_self⟩

theorem dp_sub : ∀ {n : ℕ} (φ : Fml n), ∀ χ ∈ sub φ, dp χ.2 < dp φ := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro χ hχ; exact absurd hχ List.not_mem_nil
  | neg φ ih => exact ih
  | and φ ψ h1 h2 =>
    intro χ hχ
    rcases List.mem_append.1 hχ with h | h
    · exact lt_of_lt_of_le (h1 χ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (h2 χ h) (le_max_right _ _)
  | ex φ ih =>
    intro χ hχ
    rcases List.mem_cons.1 hχ with rfl | h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih χ h)

theorem sub_sub : ∀ {n : ℕ} (φ : Fml n), ∀ χ ∈ sub φ, sub χ.2 ⊆ sub φ := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro χ hχ; exact absurd hχ List.not_mem_nil
  | neg φ ih => exact ih
  | and φ ψ h1 h2 =>
    intro χ hχ ρ hρ
    rcases List.mem_append.1 hχ with h | h
    · exact List.mem_append_left _ (h1 χ h hρ)
    · exact List.mem_append_right _ (h2 χ h hρ)
  | ex φ ih =>
    intro χ hχ ρ hρ
    rcases List.mem_cons.1 hχ with rfl | h
    · exact List.mem_cons_of_mem _ hρ
    · exact List.mem_cons_of_mem _ (ih χ h hρ)

/-- The quantifier depths of the formulas of a list are bounded. -/
theorem exists_dp_lt : ∀ S : Ws, ∃ m : ℕ, ∀ χ ∈ S, dp χ.2 < m
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | ρ :: S => by
    obtain ⟨m, hm⟩ := exists_dp_lt S
    refine ⟨max m (dp ρ.2 + 1), fun χ hχ => ?_⟩
    rcases List.mem_cons.1 hχ with rfl | h
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hm χ h) (le_max_left _ _)

end Casco

theorem Ok.mono {Ψ Ψ' : Ws} (h : Ψ ⊆ Ψ') : ∀ {n : ℕ} (φ : Fml n), Ok Ψ φ → Ok Ψ' φ := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro _; trivial
  | neg φ ih => exact ih
  | and φ ψ h1 h2 => exact fun h' => ⟨h1 h'.1, h2 h'.2⟩
  | ex φ ih => exact fun h' => ⟨ih h'.1, h h'.2⟩

theorem Casco.lad_mono {Λ : ℕ → Ws} {m : ℕ} (h : Lad Λ m) {k k' : ℕ} (hk : k ≤ k') : Λ k ⊆ Λ k' := by
  induction hk with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => h.mono _ (ih hx)

/-- A formula of the list `Λ m` has its existential subformulas in `Λ m`. -/
theorem Lad.ok_top {Λ : ℕ → Ws} {m : ℕ} (h : Lad Λ m) : ∀ ψ ∈ Λ m, Ok (Λ m) ψ.2 :=
  fun ψ hψ => h.ok m ψ (h.mono m hψ)

/-- Every finite list of formulas can be arranged in steps. -/
theorem exists_lad (l : List (Σ n : ℕ, Fml n)) : ∃ (Λ : ℕ → Ws) (m : ℕ), Lad Λ m ∧ ∀ φ ∈ l, Ok (Λ m) φ.2 := by
  let S : Ws := l.flatMap fun φ => Casco.sub φ.2
  have hS : ∀ χ ∈ S, Casco.sub χ.2 ⊆ S := by
    intro χ hχ ρ hρ
    obtain ⟨φ, hφ, h⟩ := List.mem_flatMap.1 hχ
    exact List.mem_flatMap.2 ⟨φ, hφ, Casco.sub_sub φ.2 χ h hρ⟩
  obtain ⟨m, hm⟩ := Casco.exists_dp_lt S
  let Λ : ℕ → Ws := fun k => S.filter fun χ => decide (Casco.dp χ.2 < k)
  have hΛ : ∀ k χ, χ ∈ Λ k ↔ χ ∈ S ∧ Casco.dp χ.2 < k := fun k χ => by
    simp only [Λ, List.mem_filter, decide_eq_true_eq]
  refine ⟨Λ, m, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact List.eq_nil_iff_forall_not_mem.2 fun χ hχ => Nat.not_lt_zero _ ((hΛ 0 χ).1 hχ).2
  · intro k χ hχ
    exact (hΛ _ χ).2 ⟨((hΛ _ χ).1 hχ).1, Nat.lt_succ_of_lt ((hΛ _ χ).1 hχ).2⟩
  · intro k χ hχ
    exact (hΛ _ χ).2 ⟨((hΛ _ χ).1 hχ).1, hm χ ((hΛ _ χ).1 hχ).1⟩
  · intro k ψ hψ
    obtain ⟨h1, h2⟩ := (hΛ _ ψ).1 hψ
    exact Casco.ok_of_sub ψ.2 fun χ hχ => (hΛ _ χ).2 ⟨hS ψ h1 hχ, lt_of_lt_of_le (Casco.dp_sub ψ.2 χ hχ) (Nat.lt_succ_iff.1 h2)⟩
  · intro φ hφ
    refine Casco.ok_of_sub φ.2 fun χ hχ => ?_
    have h1 : χ ∈ S := List.mem_flatMap.2 ⟨φ, hφ, hχ⟩
    exact (hΛ _ χ).2 ⟨h1, hm χ h1⟩

/-! ## Hulls -/

namespace Casco
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T]

/-- The union of two finite sets is finite. -/
theorem fnt_union {s t : Fn N T Prop} (hs : Fnt N s) (ht : Fnt N t) : Fnt N (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun s : Fn N T Prop => Fnt N (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ s hs
  · intro s h
    exact ht.mono fun x hx => hx.resolve_left (h x)
  · intro s s' a ih hs'
    obtain ⟨n, e, he⟩ := ih
    classical
    refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, fun x hx => ?_⟩
    have h1 : (s x ∨ t x) ∨ x = a := by
      rcases hx with hx | hx
      · exact ((hs' x).1 hx).imp_left Or.inl
      · exact Or.inl (Or.inr hx)
    rcases h1 with h1 | rfl
    · obtain ⟨k, hk, hk'⟩ := he x h1
      refine ⟨k, Om.lt_succ.2 hk.le, ?_⟩
      change (if k = n then a else e k) = x
      rw [ite_eq_right hk.ne]; exact hk'
    · refine ⟨n, Om.lt_succ_self n, ?_⟩
      change (if n = n then x else e n) = x
      rw [ite_eq_left rfl]

end Casco

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]
  {E : T → T → Prop} (hE : Df N (fun z : T × T => E z.1 z.2)) {Λ : ℕ → Ws} {m k : ℕ} {ξ δ : T} {a : T → Prop}

theorem Lw.uniq {y : T} {n : ℕ} {v : Tp T n} {ψ : Fml (n + 1)} {x x' : T} (h : Lw E y v ψ x) (h' : Lw E y v ψ x') : x = x' :=
  le_antisymm (not_lt.1 fun h1 => h.2.2 x' h1 h'.2.1) (not_lt.1 fun h1 => h'.2.2 x h1 h.2.1)

include hE

/-- If there is a witness, there is a least one. -/
theorem exists_lw {y : T} {n : ℕ} (v : Tp T n) (ψ : Fml (n + 1)) (h : ∃ x, x < y ∧ Sl E y (n := n + 1) (v, x) ψ) : ∃ x, Lw E y v ψ x := by
  have h1 : Df N (fun x : T => Sl E y (n := n + 1) (v, x) ψ) := df_sl hE ψ (Df.const y) (Df.tpair (Df.const v) Df.id)
  obtain ⟨x, hx, hx'⟩ := IWO.min (M := N) (p := fun x => x < y ∧ Sl E y (n := n + 1) (v, x) ψ) (by fun_prop) h
  exact ⟨x, hx.1, hx.2, fun x' h2 h3 => absurd (hx' x' ⟨h2.trans hx.1, h3⟩) (not_le.2 h2)⟩

omit hE in
theorem Hl.lt {x : T} (h : Hl N E Λ m k ξ δ a x) : x < ξ := h.1

omit hE in
theorem Hl.gen {x : T} (hx : x < ξ) (h : x < δ ∨ a x) : Hl N E Λ m k ξ δ a x :=
  ⟨hx, fun _ hH _ => hH x hx h⟩

/-- The hull is closed. -/
theorem Hl.cer : Cer E Λ m k ξ (Hl N E Λ m k ξ δ a) := by
  refine ⟨fun y hy hyξ ψ hψ v hv hvy x hx => ⟨hx.1.trans hyξ, fun H hH hc => ?_⟩, fun ψ hψ v hv hvξ x hx => ⟨hx.1, fun H hH hc => ?_⟩⟩
  · exact hc.1 y (hy.2 H hH hc) hyξ ψ hψ v (hv.mono fun z hz => hz.2 H hH hc) hvy x hx
  · exact hc.2 ψ hψ v (hv.mono fun z hz => hz.2 H hH hc) hvξ x hx

omit hE in
/-- The hull is contained in every closed set that contains the generators. -/
theorem Hl.min {H : T → Prop} (hH : Df N H) (h : ∀ z, z < ξ → z < δ ∨ a z → H z) (hc : Cer E Λ m k ξ H) {x : T} (hx : Hl N E Λ m k ξ δ a x) : H x :=
  hx.2 ⟨H, hH⟩ h hc

theorem Hl.mono {δ' : T} {a' : T → Prop} (hδ : δ ≤ δ') (ha : ∀ x, a x → a' x) {x : T} (hx : Hl N E Λ m k ξ δ a x) : Hl N E Λ m k ξ δ' a' x :=
  ⟨hx.1, fun H hH hc => hx.2 H (fun z hz h => hH z hz (h.imp (fun h1 => h1.trans_le hδ) (ha z))) hc⟩

/-- Hulls for a larger step are larger. -/
theorem Hl.mono_step (hL : Lad Λ m) {k' : ℕ} (hk : k ≤ k') {x : T} (hx : Hl N E Λ m k ξ δ a x) : Hl N E Λ m k' ξ δ a x :=
  ⟨hx.1, fun H hH hc => hx.2 H hH ⟨hc.1, fun ψ hψ => hc.2 ψ (Casco.lad_mono hL hk hψ)⟩⟩

/-- **Finite support.** An element of a hull belongs to the hull that is generated by `a` and a finite set of elements less than `δ`. -/
theorem Hl.fin (ha : Df N a) {x : T} (hx : Hl N E Λ m k ξ δ a x) :
    ∃ s : Fn N T Prop, Fnt N s ∧ (∀ z, s z → z < δ) ∧ ∀ δ', Hl N E Λ m k ξ δ' (fun z => s z ∨ a z) x := by
  have : Nonempty T := ⟨x⟩
  let e : Fn N T Prop → Fn N T Prop := fun s => ⟨fun z => s z ∨ a z, by fun_prop⟩
  have he : Df N e := Df.lam (by fun_prop) _
  -- the elements with finite support
  let P : T → Prop := fun x => ∃ s : Fn N T Prop, Fnt N s ∧ (∀ z, s z → z < δ) ∧ ∀ δ', Hl N E Λ m k ξ δ' (e s) x
  have hP : Df N P := by
    have h1 : Df N (fun z : (T × Fn N T Prop) × T => Hl N E Λ m k ξ z.2 (e z.1.2) z.1.1) :=
      (df_hl hE Λ m k).comp (f := fun z : (T × Fn N T Prop) × T => (((ξ, z.2), e z.1.2), z.1.1)) (by fun_prop)
    fun_prop
  -- two finite sets are contained in one
  have sup : ∀ s t : Fn N T Prop, Fnt N s → Fnt N t → (∀ z, s z → z < δ) → (∀ z, t z → z < δ) →
      ∃ r : Fn N T Prop, Fnt N r ∧ (∀ z, r z → z < δ) ∧ (∀ z, s z → r z) ∧ ∀ z, t z → r z := fun s t hs ht h1 h2 =>
    ⟨⟨fun z => s z ∨ t z, by fun_prop⟩, Casco.fnt_union hs ht, fun z hz => hz.elim (h1 z) (h2 z), fun _ => Or.inl, fun _ => Or.inr⟩
  have up : ∀ (s r : Fn N T Prop), (∀ z, s z → r z) → ∀ {x δ'}, Hl N E Λ m k ξ δ' (e s) x → Hl N E Λ m k ξ δ' (e r) x :=
    fun s r h _ _ hx => Hl.mono hE le_rfl (fun z hz => Or.imp_left (h z) hz) hx
  -- a tuple has a finite support
  have tin : ∀ {n : ℕ} {v : Tp T n}, v.In P →
      ∃ s : Fn N T Prop, Fnt N s ∧ (∀ z, s z → z < δ) ∧ ∀ δ', v.In (Hl N E Λ m k ξ δ' (e s)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨⟨fun _ => False, by fun_prop⟩, Fnt.empty, fun _ h => h.elim, fun _ => trivial⟩
    | succ n ih =>
      intro v hv
      obtain ⟨s, h1, h2, h3⟩ := ih hv.1
      obtain ⟨t, h4, h5, h6⟩ := hv.2
      obtain ⟨r, h7, h8, h9, h10⟩ := sup s t h1 h4 h2 h5
      exact ⟨r, h7, h8, fun δ' => ⟨(h3 δ').mono fun z hz => up s r h9 hz, up t r h10 (h6 δ')⟩⟩
  refine Hl.min (H := P) hP ?_ ⟨?_, ?_⟩ hx
  · rintro z hz (h | h)
    · exact ⟨⟨fun w => w = z, by fun_prop⟩, ⟨Om.succ Om.zero, ⟨fun _ => z, by fun_prop⟩, fun w hw => ⟨Om.zero, Om.lt_succ_self _, hw.symm⟩⟩,
        fun w hw => by have : w = z := hw; exact this ▸ h, fun δ' => Hl.gen hz (Or.inr (Or.inl rfl))⟩
    · exact ⟨⟨fun _ => False, by fun_prop⟩, Fnt.empty, fun _ h => h.elim, fun δ' => Hl.gen hz (Or.inr (Or.inr h))⟩
  · intro y hy hyξ ψ hψ v hv hvy x hx
    obtain ⟨s, h1, h2, h3⟩ := tin hv
    obtain ⟨t, h4, h5, h6⟩ := hy
    obtain ⟨r, h7, h8, h9, h10⟩ := sup s t h1 h4 h2 h5
    exact ⟨r, h7, h8, fun δ' => (Hl.cer hE).1 y (up t r h10 (h6 δ')) hyξ ψ hψ v ((h3 δ').mono fun z hz => up s r h9 hz) hvy x hx⟩
  · intro ψ hψ v hv hvξ x hx
    obtain ⟨s, h1, h2, h3⟩ := tin hv
    exact ⟨s, h1, h2, fun δ' => (Hl.cer hE).2 ψ hψ v (h3 δ') hvξ x hx⟩

/-- Tarski's criterion for a part `H` of the structure at level `y`: it is enough that `H` contains the least witnesses for a list `Ψ`. -/
theorem Casco.reflect {H : T → Prop} {y : T} {Ψ : Ws} (hH : ∀ x, H x → x < y)
    (hw : ∀ ψ ∈ Ψ, ∀ v : Tp T ψ.1, v.In H → ∀ x, Lw E y v ψ.2 x → H x) : ∀ {n : ℕ} (φ : Fml n), Ok Ψ φ → ∀ v : Tp T n, v.In H →
    (Sat H (fun a b : T => a < b) E v φ ↔ Sl E y v φ) := by
  intro n φ
  induction φ with
  | lt | mem | eq => intro _ v _; exact Iff.rfl
  | neg φ ih => intro h v hv; exact not_congr (ih h v hv)
  | and φ ψ h1 h2 => intro h v hv; exact and_congr (h1 h.1 v hv) (h2 h.2 v hv)
  | @ex n φ ih =>
    intro h v hv
    constructor
    · rintro ⟨x, hx, h3⟩
      exact ⟨x, hH x hx, (ih h.1 (v, x) ⟨hv, hx⟩).1 h3⟩
    · intro h3
      obtain ⟨x, hx⟩ := exists_lw hE v φ h3
      have h4 : H x := hw ⟨n, φ⟩ h.2 v hv x hx
      exact ⟨x, h4, (ih h.1 (v, x) ⟨hv, h4⟩).2 hx.2.1⟩

/-- **Reflection at the top.** -/
theorem Cer.sat_top {H : T → Prop} (h : Cer E Λ m k ξ H) (hH : ∀ x, H x → x < ξ) {n : ℕ} (φ : Fml n) (hφ : Ok (Λ k) φ) (v : Tp T n) (hv : v.In H) :
    Sat H (fun a b : T => a < b) E v φ ↔ Sl E ξ v φ :=
  Casco.reflect hE hH (fun ψ hψ v hv x hx => h.2 ψ hψ v hv (hv.mono hH) x hx) φ hφ v hv

/-- **Reflection at the levels in the closed set.** -/
theorem Cer.sat_bdd {H : T → Prop} (h : Cer E Λ m k ξ H) {y : T} (hy : H y) (hyξ : y < ξ) {n : ℕ} (φ : Fml n) (hφ : Ok (Λ m) φ) (v : Tp T n)
    (hv : v.In H) (hvy : v.In (fun z => z < y)) :
    Sat (fun z => H z ∧ z < y) (fun a b : T => a < b) E v φ ↔ Sl E y v φ := by
  have tin : ∀ {n : ℕ} {v : Tp T n}, v.In H → v.In (fun z => z < y) → v.In (fun z => H z ∧ z < y) := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih => exact fun h1 h2 => ⟨ih h1.1 h2.1, h1.2, h2.2⟩
  exact Casco.reflect hE (fun x hx => hx.2)
    (fun ψ hψ v hv x hx => ⟨h.1 y hy hyξ ψ hψ v (hv.mono fun _ => And.left) (hv.mono fun _ => And.right) x hx, hx.1⟩) φ hφ v (tin hv hvy)

end

end Interna
