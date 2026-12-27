import Interna.CapturaAux

/-!
# The closed set

There is a set `A` of elements less than `θ` which contains the least witnesses for the formulas of the list, and the elements that describe the hulls
with data in `A`.
-/

namespace Interna.Captura
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}
    {co : Fn N T Prop → T → T}

variable (N T) in
/-- The data `(r, δ, a)` of a hull. -/
abbrev Dt3 : Type := T × T × Fn N T Prop

/-- The hull with the data `d`. -/
def hh (h : Mar N E Λ m co) (k : ℕ) (d : Dt3 N T) : Fn N T Prop := h.hl k d.1 d.2.1 d.2.2

theorem df_hh (h : Mar N E Λ m co) (k : ℕ) : Df N (hh h k) :=
  Df.lam (h := fun (d : Dt3 N T) x => Hl N E Λ m k d.1 d.2.1 d.2.2 x)
    ((df_hl h.jer.df Λ m k).comp (f := fun z : Dt3 N T × T => (((z.1.1, z.1.2.1), z.1.2.2), z.2)) (by fun_prop)) _

/-- The union of `a` and the terms of `t` that are less than `δ`. -/
def sup (t : Fn N (Om N) T) (δ : T) (a : Fn N T Prop) : Fn N T Prop := ⟨fun z => (z < δ ∧ ∃ n, t n = z) ∨ a z, by fun_prop⟩

theorem df_sup : Df N (fun z : Fn N (Om N) T × T × Fn N T Prop => sup z.1 z.2.1 z.2.2) :=
  Df.lam (h := fun (z : Fn N (Om N) T × T × Fn N T Prop) x => (x < z.2.1 ∧ ∃ n, z.1 n = x) ∨ z.2.2 x) (by fun_prop) _

/-- The data belong to `A`. -/
def InD (A : Fn N T Prop) (d : Dt3 N T) : Prop := A d.1 ∧ A d.2.1 ∧ Ctb N d.2.2 ∧ (∀ x, d.2.2 x → A x) ∧ ∀ x, d.2.2 x → x < d.1

/-- The closure properties of the set `A`. -/
structure Clo (h : Mar N E Λ m co) (θ o : T) (A : Fn N T Prop) : Prop where
  lt : ∀ x, A x → x < θ
  lim : ∀ x, A x → ∃ y, A y ∧ x < y
  wit : ∀ ψ ∈ Λ m, ∀ y, A y → ∀ v : Tp T ψ.1, v.In A → v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → A x
  fin : ∀ k, k ≤ m → ∀ d, InD A d → ∀ x, A x → hh h k d x → ∃ t : Fn N (Om N) T, (∀ n, A (t n)) ∧ hh h k (d.1, o, sup t d.2.1 d.2.2) x
  val : ∀ k, k ≤ m → ∀ d, InD A d → ∀ x, A x → A (co (hh h k d) x)
  inv : ∀ k, k ≤ m → ∀ d, InD A d → ∀ y z, A y → A z → z < co (hh h k d) y → ∃ x, A x ∧ hh h k d x ∧ x < y ∧ co (hh h k d) x = z
  nxt : ∀ k, k ≤ m → ∀ d, InD A d → ∀ y z, A y → A z → (∃ x, hh h k d x ∧ z ≤ x ∧ x < y) → ∃ x, A x ∧ hh h k d x ∧ z ≤ x ∧ x < y
  dif : ∀ k, k ≤ m → ∀ d d', InD A d → InD A d' → ∀ y, A y → (∃ x, x < y ∧ ¬ (hh h k d x ↔ hh h k d' x)) →
    ∃ x, A x ∧ x < y ∧ ¬ (hh h k d x ↔ hh h k d' x)
  seq : ∀ k, k ≤ m → ∀ (r : Fn N (Om N) T) (d : Fn N (Om N) (Dt3 N T)), (∀ n, A (r n)) → (∀ n, InD A (d n)) →
    (∃ t : Fn N (Om N) T, ∀ n, t n < r n ∧ ∃ x, hh h k (d n) x ∧ co (hh h k (d n)) x = t n ∧ t (Om.succ n) < x) →
    ∃ t : Fn N (Om N) T, (∀ n, A (t n)) ∧ ∀ n, t n < r n ∧ ∃ x, hh h k (d n) x ∧ co (hh h k (d n)) x = t n ∧ t (Om.succ n) < x

variable (N T) in
/-- The description of the data. -/
noncomputable def dd : Dec N T (Dt3 N T) := pair el (pair el cset)

omit [IWO N T] in
theorem InD.dd {A : Fn N T Prop} {d : Dt3 N T} (h : InD A d) : (dd N T).In A d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, d.1, h.1, fun h' => lt_irrefl _ (h.2.2.2.2 _ h')⟩

/-! ## The relations -/

/-- A greater element. -/
noncomputable def rLim : Rq N T := rq el (fun x t => x < t Om.zero) (by fun_prop)

theorem df_wit (hE : Df N (fun z : T × T => E z.1 z.2)) (ψ : Σ n : ℕ, Fml (n + 1)) :
    Df N (fun z : (T × Tp T ψ.1) × Fn N (Om N) T => Lw E z.1.1 z.1.2 ψ.2 (z.2 Om.zero)) :=
  df_lw hE ψ.2 (γ := (T × Tp T ψ.1) × Fn N (Om N) T) (y := fun z => z.1.1) (v := fun z => z.1.2) (x := fun z => z.2 Om.zero)
    (by fun_prop) (Df.snd'.comp Df.fst') (by fun_prop)

/-- The least witness. -/
noncomputable def rWit (h : Mar N E Λ m co) (ψ : Σ n : ℕ, Fml (n + 1)) : Rq N T :=
  rq (pair el (tp N T ψ.1).1) (fun d t => Lw E d.1 d.2 ψ.2 (t Om.zero)) (df_wit h.jer.df ψ)

variable (h : Mar N E Λ m co) (o : T) (k : ℕ)

/-- A countable support. -/
def pFin (d : Dt3 N T × T) (t : Fn N (Om N) T) : Prop := hh h k (d.1.1, o, sup t d.1.2.1 d.1.2.2) d.2
theorem df_pFin : Df N (fun z : (Dt3 N T × T) × Fn N (Om N) T => pFin h o k z.1 z.2) := by
  have h1 := df_hh h k
  have h2 : Df N (fun z : (Dt3 N T × T) × Fn N (Om N) T => sup z.2 z.1.1.2.1 z.1.1.2.2) :=
    df_sup.comp (f := fun z : (Dt3 N T × T) × Fn N (Om N) T => (z.2, z.1.1.2.1, z.1.1.2.2)) (by fun_prop)
  unfold pFin
  fun_prop

/-- The value of the collapse. -/
def pVal (d : Dt3 N T × T) (t : Fn N (Om N) T) : Prop := t Om.zero = co (hh h k d.1) d.2
theorem df_co {γ : Type} [Cod N γ] {d : γ → Dt3 N T} {x : γ → T} (hd : Df N d) (hx : Df N x) : Df N (fun c => co (hh h k (d c)) (x c)) := by
  have h1 := df_hh h k
  exact h.col.df.comp (f := fun c => (hh h k (d c), x c)) (by fun_prop)
theorem df_pVal : Df N (fun z : (Dt3 N T × T) × Fn N (Om N) T => pVal h k z.1 z.2) := by
  have h1 := df_co h k (γ := (Dt3 N T × T) × Fn N (Om N) T) (d := fun z => z.1.1) (x := fun z => z.1.2) (by fun_prop) (by fun_prop)
  unfold pVal
  exact Df.eq (by fun_prop) h1

/-- The element with a given value of the collapse. -/
def pInv (d : Dt3 N T × T × T) (t : Fn N (Om N) T) : Prop := hh h k d.1 (t Om.zero) ∧ t Om.zero < d.2.1 ∧ co (hh h k d.1) (t Om.zero) = d.2.2
theorem df_pInv : Df N (fun z : (Dt3 N T × T × T) × Fn N (Om N) T => pInv h k z.1 z.2) := by
  have h1 := df_co h k (γ := (Dt3 N T × T × T) × Fn N (Om N) T) (d := fun z => z.1.1) (x := fun z => z.2 Om.zero) (by fun_prop) (by fun_prop)
  have h2 := df_hh h k
  unfold pInv
  exact Df.and (by fun_prop) (Df.and (by fun_prop) (Df.eq h1 (by fun_prop)))

/-- An element in an interval. -/
def pNxt (d : Dt3 N T × T × T) (t : Fn N (Om N) T) : Prop := hh h k d.1 (t Om.zero) ∧ d.2.2 ≤ t Om.zero ∧ t Om.zero < d.2.1
theorem df_pNxt : Df N (fun z : (Dt3 N T × T × T) × Fn N (Om N) T => pNxt h k z.1 z.2) := by
  have h2 := df_hh h k
  unfold pNxt
  fun_prop

/-- An element of the difference. -/
def pDif (d : (Dt3 N T × Dt3 N T) × T) (t : Fn N (Om N) T) : Prop :=
  t Om.zero < d.2 ∧ ¬ (hh h k d.1.1 (t Om.zero) ↔ hh h k d.1.2 (t Om.zero))
theorem df_pDif : Df N (fun z : ((Dt3 N T × Dt3 N T) × T) × Fn N (Om N) T => pDif h k z.1 z.2) := by
  have h2 := df_hh h k
  unfold pDif
  fun_prop

/-- A sequence. -/
def pSeq (d : Fn N (Om N) T × Fn N (Om N) (Dt3 N T)) (t : Fn N (Om N) T) : Prop :=
  ∀ n, t n < d.1 n ∧ ∃ x, hh h k (d.2 n) x ∧ co (hh h k (d.2 n)) x = t n ∧ t (Om.succ n) < x
theorem df_pSeq : Df N (fun z : (Fn N (Om N) T × Fn N (Om N) (Dt3 N T)) × Fn N (Om N) T => pSeq h k z.1 z.2) := by
  have h1 := df_co h k (γ := (((Fn N (Om N) T × Fn N (Om N) (Dt3 N T)) × Fn N (Om N) T) × Om N) × T) (d := fun z => z.1.1.1.2 z.1.2)
    (x := fun z => z.2) (by fun_prop) (by fun_prop)
  have h2 := df_hh h k
  unfold pSeq
  refine Df.all (p := fun (z : (Fn N (Om N) T × Fn N (Om N) (Dt3 N T)) × Fn N (Om N) T) n => z.2 n < z.1.1 n ∧ ∃ x, hh h k (z.1.2 n) x ∧
    co (hh h k (z.1.2 n)) x = z.2 n ∧ z.2 (Om.succ n) < x) (Df.and (by fun_prop) ?_)
  refine Df.ex (p := fun (z : ((Fn N (Om N) T × Fn N (Om N) (Dt3 N T)) × Fn N (Om N) T) × Om N) x => hh h k (z.1.1.2 z.2) x ∧
    co (hh h k (z.1.1.2 z.2)) x = z.1.2 z.2 ∧ z.1.2 (Om.succ z.2) < x) ?_
  exact Df.and (by fun_prop) (Df.and (Df.eq h1 (by fun_prop)) (by fun_prop))

/-- The relations for the step `k`. -/
noncomputable def rAll : List (Rq N T) :=
  [rq (pair (dd N T) el) _ (df_pFin h o k), rq (pair (dd N T) el) _ (df_pVal h k), rq (pair (dd N T) (pair el el)) _ (df_pInv h k),
    rq (pair (dd N T) (pair el el)) _ (df_pNxt h k), rq (pair (pair (dd N T) (dd N T)) el) _ (df_pDif h k),
    rq (pair (fam el) (fam (dd N T))) _ (df_pSeq h k)]

/-- The constant sequence. -/
def cst (x : T) : Fn N (Om N) T := ⟨fun _ => x, by fun_prop⟩

theorem exists_clo {θ : T} (hθ : ∀ x, x < θ → ∃ y, x < y ∧ y < θ) (e : Fn N (Om N) T) :
    ∃ A : Fn N T Prop, Clo h θ o A ∧ (∀ n, e n < θ → A (e n)) ∧ Cv N (Fn N (Om N) Prop) A := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_sol θ e (rLim :: ((Λ m).map (rWit h) ++ (List.range (m + 1)).flatMap (rAll h o)))
  have hk : ∀ {k}, k ≤ m → ∀ q ∈ rAll h o k, q ∈ rLim :: ((Λ m).map (rWit h) ++ (List.range (m + 1)).flatMap (rAll h o)) := fun {k} hk q hq =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), hq⟩))
  refine ⟨A, ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2, h3⟩
  · intro x hx
    obtain ⟨y, hxy, hy⟩ := hθ x (h1 x hx)
    obtain ⟨t, ht, h5⟩ := h4 el _ _ List.mem_cons_self x hx (cst y) (fun _ => hy) hxy
    exact ⟨_, ht _, h5⟩
  · intro ψ hψ y hy v hv _ x hx
    have h5 := h4 (pair el (tp N T ψ.1).1) (fun d t => Lw E d.1 d.2 ψ.2 (t Om.zero)) (df_wit h.jer.df ψ)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨ψ, hψ, rfl⟩)))
    obtain ⟨t, ht, h6⟩ := h5 (y, v) ⟨hy, (tp N T ψ.1).2 A v hv ⟨y, hy⟩⟩ (cst x) (fun _ => hx.1.trans (h1 y hy)) hx
    exact hx.uniq h6 ▸ ht _
  · intro k hkm d hd x hx hxd
    classical
    obtain ⟨s, hs, hs1, hs'⟩ := Hl.fin h.jer.df d.2.2.df hxd
    obtain ⟨g, hg⟩ := hs.ctb
    have h5 := h4 _ _ _ (hk hkm (rq (pair (dd N T) el) _ (df_pFin h o k)) (by simp [rAll])) (d, x) ⟨hd.dd, hx⟩
      ⟨fun n => if s (g n) then g n else d.2.1, by fun_prop⟩ (fun n => by
        change (if s (g n) then g n else d.2.1) < θ
        split_ifs with h6
        · exact (hs1 _ h6).trans (h1 _ hd.2.1)
        · exact h1 _ hd.2.1)
    refine h5 (Hl.mono h.jer.df le_rfl (fun z hz => ?_) (hs' o))
    rcases hz with hz | hz
    · obtain ⟨n, rfl⟩ := hg z hz
      exact Or.inl ⟨hs1 _ hz, n, ite_eq_left hz⟩
    · exact Or.inr hz
  · intro k hkm d hd x hx
    obtain ⟨t, ht, h6⟩ := h4 _ _ _ (hk hkm (rq (pair (dd N T) el) _ (df_pVal h k)) (by simp [rAll])) (d, x) ⟨hd.dd, hx⟩ (cst (co (hh h k d) x))
      (fun _ => (h.col.le _ _).trans_lt (h1 x hx)) rfl
    have h6 : t Om.zero = co (hh h k d) x := h6
    exact h6 ▸ ht _
  · intro k hkm d hd y z hy hz hzy
    obtain ⟨x, hx, hxy, e⟩ := h.col.sur _ _ _ hzy
    obtain ⟨t, ht, h6⟩ := h4 _ _ _ (hk hkm (rq (pair (dd N T) (pair el el)) _ (df_pInv h k)) (by simp [rAll])) (d, y, z) ⟨hd.dd, hy, hz⟩ (cst x)
      (fun _ => hxy.trans (h1 y hy)) ⟨hx, hxy, e⟩
    exact ⟨_, ht _, h6⟩
  · rintro k hkm d hd y z hy hz ⟨x, hx, hzx, hxy⟩
    obtain ⟨t, ht, h6⟩ := h4 _ _ _ (hk hkm (rq (pair (dd N T) (pair el el)) _ (df_pNxt h k)) (by simp [rAll])) (d, y, z) ⟨hd.dd, hy, hz⟩ (cst x)
      (fun _ => hxy.trans (h1 y hy)) ⟨hx, hzx, hxy⟩
    exact ⟨_, ht _, h6⟩
  · rintro k hkm d d' hd hd' y hy ⟨x, hxy, hx⟩
    obtain ⟨t, ht, h6⟩ := h4 _ _ _ (hk hkm (rq (pair (pair (dd N T) (dd N T)) el) _ (df_pDif h k)) (by simp [rAll])) ((d, d'), y) ⟨⟨hd.dd, hd'.dd⟩, hy⟩
      (cst x) (fun _ => hxy.trans (h1 y hy)) ⟨hxy, hx⟩
    exact ⟨_, ht _, h6⟩
  · rintro k hkm r d hr hd ⟨t, ht⟩
    exact h4 _ _ _ (hk hkm (rq (pair (fam el) (fam (dd N T))) _ (df_pSeq h k)) (by simp [rAll])) (r, d) ⟨hr, fun n => (hd n).dd⟩ t
      (fun n => (ht n).1.trans (h1 _ (hr n))) ht

end

end Interna.Captura
