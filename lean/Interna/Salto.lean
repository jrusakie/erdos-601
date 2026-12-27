import Interna.SaltoAux

/-!
# Without free sequences the rank of a constant function jumps

For `F` without a free sequence let `Cl F S` be the union of `S` and of the sequences `F (u, ·)` for finite `u ⊆ S`. A finite
sequence is good if no term lies in the closure of the set of the later terms. There is no infinite sequence with good finite
initial segments. So the good sequences form a well-founded tree under end extension, and `Salto.jump_tree` applies.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Salto

/-! ## Closures -/

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] {γ : Type} [Cod N γ]

/-- The set `S` together with all terms of the sequences that `F` assigns to finite subsets of `S`. -/
def Cl (F : Fn N (Fn N T Prop × Om N) T) (S : T → Prop) (x : T) : Prop :=
  S x ∨ ∃ u : Fn N T Prop, Fnt N u ∧ (∀ y, u y → S y) ∧ ∃ k, F (u, k) = x

@[fun_prop] theorem Cl.df {F : Fn N (Fn N T Prop × Om N) T} {S : γ → T → Prop} {g : γ → T}
    (hS : Df N (fun z : γ × T => S z.1 z.2)) (hg : Df N g) : Df N (fun c => Cl F (S c) (g c)) := by
  unfold Cl
  have h1 : Df N (fun c => S c (g c)) := hS.comp (f := fun c => (c, g c)) (by fun_prop)
  have h2 : Df N (fun z : (γ × Fn N T Prop) × T => S z.1.1 z.2) :=
    hS.comp (f := fun z : (γ × Fn N T Prop) × T => (z.1.1, z.2)) (by fun_prop)
  fun_prop

theorem Cl.mono {F : Fn N (Fn N T Prop × Om N) T} {S S' : T → Prop} (h : ∀ x, S x → S' x) {x : T} (hx : Cl F S x) :
    Cl F S' x := by
  rcases hx with hx | ⟨u, hu, hS, k, hk⟩
  · exact Or.inl (h x hx)
  · exact Or.inr ⟨u, hu, fun y hy => h y (hS y hy), k, hk⟩

/-- The closure of a countable set is countable. -/
theorem Cl.ctb (F : Fn N (Fn N T Prop × Om N) T) {S : T → Prop} (hSd : Df N S) (hS : Ctb N S) (hT : Nonempty T) :
    Ctb N (Cl F S) := by
  refine hS.union ?_
  refine ((Fnt.ctb_subsets hSd hS).biUnion (s := fun u x => ∃ k, F (u, k) = x) (by fun_prop) (fun u _ => ?_) (by fun_prop) hT).mono ?_
  · exact ⟨⟨fun k => F (u, k), by fun_prop⟩, fun x hx => hx⟩
  · rintro x ⟨u, hu, hS, k, hk⟩
    exact ⟨u, ⟨hu, hS⟩, k, hk⟩

end

/-! ## Infinite sequences without repetitions -/

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

/-- A sequence without repetitions in a well-ordered set has a strictly increasing subsequence. -/
theorem exists_sub (z : Fn N (Om N) T) (hz : ∀ m l, m < l → z m ≠ z l) :
    ∃ y : Fn N (Om N) (Om N), StrictMono y ∧ StrictMono fun n => z (y n) := by
  have ex : ∀ p : Om N → Prop, Df N p → (∃ m, p m) → ∃ m, p m ∧ ∀ l, p l → z m ≤ z l := fun p hp h => by
    obtain ⟨v, ⟨m, hm, rfl⟩, hmin⟩ := IWO.min (M := N) (p := fun v => ∃ m, p m ∧ z m = v) (by fun_prop)
      (h.elim fun m hm => ⟨z m, m, hm, rfl⟩)
    exact ⟨m, hm, fun l hl => hmin _ ⟨l, hl, rfl⟩⟩
  obtain ⟨m₀, -, h0⟩ := ex (fun _ => True) (by fun_prop) ⟨Om.zero, trivial⟩
  obtain ⟨y, hy, -, hy'⟩ := dc (M := N) (α := Om N) (I := fun _ m => ∀ l, m ≤ l → z m ≤ z l) (R := fun _ m l => m < l ∧ z m < z l)
    (by fun_prop) (by fun_prop) (x₀ := m₀) (fun l _ => h0 l trivial) (by
      intro _ m hm
      obtain ⟨l, hl, hmin⟩ := ex (fun l => m < l) (by fun_prop) ⟨_, Om.lt_succ_self m⟩
      exact ⟨l, fun k hk => hmin k (hl.trans_le hk), hl, lt_of_le_of_ne (hm l hl.le) (hz m l hl)⟩)
  refine ⟨⟨y, hy⟩, mono_step fun n => (hy' n).2.1, ?_⟩
  exact mono_step (f := (⟨fun n => z (y n), by fun_prop⟩ : Fn N (Om N) T)) fun n => (hy' n).2.2

omit [LinearOrder T] [IWO N T] in
/-- A finite set of terms of `z` with indices greater than `m` is contained in a finite part of `z`. -/
theorem fnt_bdd (z : Fn N (Om N) T) (m : Om N) (s : Fn N T Prop) (hs : Fnt N s) (h : ∀ x, s x → ∃ l, m < l ∧ x = z l) :
    ∃ b, ∀ x, s x → ∃ l, m < l ∧ l < b ∧ x = z l := by
  refine Fnt.ind (M := N) (Q := fun s : Fn N T Prop => (∀ x, s x → ∃ l, m < l ∧ x = z l) →
    ∃ b, ∀ x, s x → ∃ l, m < l ∧ l < b ∧ x = z l) (by fun_prop) ?_ ?_ s hs h
  · intro s h _; exact ⟨Om.zero, fun x hx => (h x hx).elim⟩
  · intro s t a ih ht hsz
    obtain ⟨b, hb⟩ := ih fun x hx => hsz x ((ht x).2 (Or.inl hx))
    obtain ⟨l, hl, hal⟩ := hsz a ((ht a).2 (Or.inr rfl))
    refine ⟨max b (Om.succ l), fun x hx => ?_⟩
    rcases (ht x).1 hx with hx | rfl
    · obtain ⟨k, hk, hkb, hkx⟩ := hb x hx
      exact ⟨k, hk, hkb.trans_le (le_max_left _ _), hkx⟩
    · exact ⟨l, hl, (Om.lt_succ_self l).trans_le (le_max_right _ _), hal⟩

/-- If no term of a sequence lies in the closure of a finite set of later terms, then a subsequence is free. -/
theorem free_of_seq (F : Fn N (Fn N T Prop × Om N) T) (z : Fn N (Om N) T)
    (hz : ∀ (m : Om N) (s : Fn N T Prop), Fnt N s → (∀ x, s x → ∃ l, m < l ∧ x = z l) → ¬ Cl F s (z m)) :
    ∃ z : Fn N (Om N) T, StrictMono z ∧
      ∀ (n : Om N) (s : Fn N T Prop), Fnt N s → (∀ x, s x → ∃ m, n < m ∧ x = z m) → ∀ k, F (s, k) ≠ z n := by
  obtain ⟨y, hy, hzy⟩ := exists_sub z fun m l hml h => by
    have : Nonempty T := ⟨z m⟩
    exact hz m ⟨fun x => x = z l, by fun_prop⟩ ((Rango.fnt_insert Fnt.empty (z l)).mono fun x hx => Or.inr hx)
      (fun x hx => ⟨l, hml, hx⟩) (Or.inl h)
  refine ⟨⟨fun n => z (y n), by fun_prop⟩, hzy, fun n s hs hsz k hk => ?_⟩
  refine hz (y n) s hs (fun x hx => ?_) (Or.inr ⟨s, hs, fun _ h => h, k, hk⟩)
  obtain ⟨m, hm, rfl⟩ := hsz x hx
  exact ⟨y m, hy hm, rfl⟩

end

/-! ## Good finite sequences -/

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T]

/-- A finite sequence `s = (n, e)` with the terms `e k`, `k < n`, is good if no term lies in the closure of the set of the
later terms. -/
def GoodSeq (F : Fn N (Fn N T Prop × Om N) T) (s : Om N × Fn N (Om N) T) : Prop :=
  ∀ m, m < s.1 → ¬ Cl F (fun x => ∃ l, m < l ∧ l < s.1 ∧ s.2 l = x) (s.2 m)

/-- The closure of the set of the terms of a finite sequence. -/
def Hull (F : Fn N (Fn N T Prop × Om N) T) (s : Om N × Fn N (Om N) T) (i : T) : Prop :=
  Cl F (fun x => ∃ l, l < s.1 ∧ s.2 l = x) i

/-- The terms of a branch of the tree of good sequences form a sequence in which no term lies in the closure of a finite set of
later terms. -/
theorem seq_of_branch {F : Fn N (Fn N T Prop × Om N) T} (x : Fn N (Om N) (Om N × Fn N (Om N) T)) (hg : ∀ n, GoodSeq F (x n))
    (hs : ∀ n, (x (Om.succ n)).1 = Om.succ (x n).1 ∧ ∀ k, k < (x n).1 → (x (Om.succ n)).2 k = (x n).2 k) :
    ∃ z : Fn N (Om N) T, ∀ (m : Om N) (s : Fn N T Prop), Fnt N s → (∀ x, s x → ∃ l, m < l ∧ x = z l) → ¬ Cl F s (z m) := by
  have len : ∀ n, n ≤ (x n).1 := by
    refine Om.ind (by fun_prop) (Om.zero_le _) fun n ih => ?_
    rw [(hs n).1]
    exact Om.succ_le.2 (Om.lt_succ.2 ih)
  have stab : ∀ {a b : Om N}, a ≤ b → (x a).1 ≤ (x b).1 ∧ ∀ k, k < (x a).1 → (x b).2 k = (x a).2 k := fun {a b} hab =>
    Om.mono_of_succ (r := fun u v : Om N × Fn N (Om N) T => u.1 ≤ v.1 ∧ ∀ k, k < u.1 → v.2 k = u.2 k) x.df (by fun_prop)
      (fun u => ⟨le_rfl, fun _ _ => rfl⟩)
      (fun h1 h2 => ⟨h1.1.trans h2.1, fun k hk => (h2.2 k (hk.trans_le h1.1)).trans (h1.2 k hk)⟩)
      (fun n => ⟨by rw [(hs n).1]; exact (Om.lt_succ_self _).le, (hs n).2⟩) hab
  let z : Fn N (Om N) T := ⟨fun m => (x (Om.succ m)).2 m, by fun_prop⟩
  have hz : ∀ m b, m < b → (x b).2 m = z m := fun m b hb =>
    (stab (Om.succ_le.2 hb)).2 m ((Om.lt_succ_self m).trans_le (len _))
  refine ⟨z, fun m s hs' hsz hcl => ?_⟩
  obtain ⟨b, hb⟩ := fnt_bdd z m s hs' hsz
  let c := max (Om.succ m) b
  have hmc : m < c := (Om.lt_succ_self m).trans_le (le_max_left _ _)
  refine hg c m (hmc.trans_le (len c)) ?_
  rw [hz m c hmc]
  refine hcl.mono fun y hy => ?_
  obtain ⟨l, hl, hlb, rfl⟩ := hb y hy
  have hlc : l < c := hlb.trans_le (le_max_right _ _)
  exact ⟨l, hl, hlc.trans_le (len c), hz l c hlc⟩

end
end Salto

/-! ## The results -/

section
variable {N : Type} [SetModel N]
variable {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]

theorem jump_of_not_free (hK : Reg N T K) {R : Fn N (K × Fn N T K) Prop} (hR : Rk R) (h : ¬ Free N T) :
    ∃ b b' : K, b < b' ∧ R (b', ⟨fun _ => b, by fun_prop⟩) := by
  classical
  obtain ⟨F, hF⟩ := not_forall.1 h
  obtain ⟨p, p0, ps⟩ := Salto.exists_pred N
  obtain ⟨a⟩ := hK.sq.ne
  -- the extension by `j` at the end, and the extension by `i` at the beginning
  have hE : Df N (fun z : (Om N × Fn N (Om N) T) × T =>
      (⟨fun k => if k = z.1.1 then z.2 else z.1.2 k, by fun_prop⟩ : Fn N (Om N) T)) := Df.lam (by fun_prop) _
  have hC : Df N (fun z : T × Om N × Fn N (Om N) T =>
      (⟨fun k => if k = Om.zero then z.1 else z.2.2 (p k), by fun_prop⟩ : Fn N (Om N) T)) := Df.lam (by fun_prop) _
  let E : Fn N ((Om N × Fn N (Om N) T) × T) (Om N × Fn N (Om N) T) :=
    ⟨fun z => (Om.succ z.1.1, ⟨fun k => if k = z.1.1 then z.2 else z.1.2 k, by fun_prop⟩), Df.pair (by fun_prop) hE⟩
  let C : Fn N (T × Om N × Fn N (Om N) T) (Om N × Fn N (Om N) T) :=
    ⟨fun z => (Om.succ z.2.1, ⟨fun k => if k = Om.zero then z.1 else z.2.2 (p k), by fun_prop⟩), Df.pair (by fun_prop) hC⟩
  let D : Fn N ((Om N × Fn N (Om N) T) × T) Prop := ⟨fun z => Salto.Hull F z.1 z.2, by unfold Salto.Hull; fun_prop⟩
  let G : Fn N (Om N × Fn N (Om N) T) Prop := ⟨fun s => Salto.GoodSeq F s, by unfold Salto.GoodSeq; fun_prop⟩
  have E1 : ∀ s j, (E (s, j)).1 = Om.succ s.1 := fun _ _ => rfl
  have E2 : ∀ s j k, (E (s, j)).2 k = if k = s.1 then j else s.2 k := fun _ _ _ => rfl
  have E3 : ∀ s j k, k < s.1 → (E (s, j)).2 k = s.2 k := fun s j k hk => by rw [E2, ite_eq_right hk.ne]
  have C1 : ∀ i s, (C (i, s)).1 = Om.succ s.1 := fun _ _ => rfl
  have C2 : ∀ i s, (C (i, s)).2 Om.zero = i := fun i s => by
    change (if Om.zero = Om.zero then i else s.2 (p Om.zero)) = i
    rw [ite_eq_left rfl]
  have C3 : ∀ i s k, (C (i, s)).2 (Om.succ k) = s.2 k := fun i s k => by
    change (if Om.succ k = Om.zero then i else s.2 (p (Om.succ k))) = s.2 k
    rw [ite_eq_right (Om.succ_ne_zero k), ps]
  have ext : ∀ s u : Om N × Fn N (Om N) T, s.1 = u.1 → s.2 Om.zero = u.2 Om.zero → (∀ k, s.2 (Om.succ k) = u.2 (Om.succ k)) → s = u :=
    fun s u h0 h1 h2 => Prod.ext h0 (Fn.ext' fun k => by
      rcases Om.cases k with rfl | ⟨k, rfl⟩
      · exact h1
      · exact h2 k)
  refine Salto.jump_tree hK hR E C D G (Om.zero, ⟨fun _ => a, by fun_prop⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i s j
    refine ext _ _ rfl ?_ fun k => ?_
    · rw [C2, E2, C2, ite_eq_right]
      exact fun h => Om.succ_ne_zero _ (by rw [← C1 i s]; exact h.symm)
    · rw [C3, E2, E2, C3]
      by_cases hk : k = s.1
      · rw [ite_eq_left hk, ite_eq_left (by rw [C1, hk])]
      · rw [ite_eq_right hk, ite_eq_right fun h => hk (Om.succ_inj (by rw [← C1 i s]; exact h))]
  · intro s j i hi
    change Salto.Cl F (fun x => ∃ l, l < Om.succ s.1 ∧ (E (s, j)).2 l = x) i
    refine Salto.Cl.mono (S := fun x => ∃ l, l < s.1 ∧ s.2 l = x) (fun x hx => ?_) hi
    obtain ⟨l, hl, hx⟩ := hx
    exact ⟨l, hl.trans (Om.lt_succ_self _), (E3 s j l hl).trans hx⟩
  · intro s
    refine Salto.Cl.ctb F (S := fun x => ∃ l, l < s.1 ∧ s.2 l = x) (by fun_prop) ⟨s.2, fun x hx => ?_⟩ ⟨a⟩
    exact hx.imp fun l hl => hl.2
  · intro s i hs hi m hm hcl
    rcases Om.cases m with rfl | ⟨m, rfl⟩
    · rw [C2] at hcl
      refine hi (Salto.Cl.mono (S' := fun x => ∃ l, l < s.1 ∧ s.2 l = x) (fun x hx => ?_) hcl)
      obtain ⟨l, hl, hls, hx⟩ := hx
      rcases Om.cases l with rfl | ⟨l, rfl⟩
      · exact (lt_irrefl _ hl).elim
      · rw [C3] at hx
        exact ⟨l, Om.succ_le.1 (Om.lt_succ.1 hls), hx⟩
    · rw [C3] at hcl
      refine hs m (Om.succ_le.1 (Om.lt_succ.1 hm)) (Salto.Cl.mono (fun x hx => ?_) hcl)
      obtain ⟨l, hl, hls, hx⟩ := hx
      rcases Om.cases l with rfl | ⟨l, rfl⟩
      · exact (Om.not_lt_zero _ hl).elim
      · rw [C3] at hx
        exact ⟨l, Om.succ_le.1 (Om.lt_succ.1 hl), Om.succ_le.1 (Om.lt_succ.1 hls), hx⟩
  · exact fun m hm => (Om.not_lt_zero m hm).elim
  · intro i
    refine ext _ _ rfl ?_ fun k => ?_
    · exact (C2 i _).trans ((E2 _ i Om.zero).trans (ite_eq_left rfl)).symm
    · exact (C3 i _ k).trans ((E2 _ i (Om.succ k)).trans (ite_eq_right (Om.succ_ne_zero k))).symm
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := Salto.seq_of_branch (F := F) x (fun n => (hx n).1) fun n => by
      obtain ⟨j, hj⟩ := (hx n).2
      rw [hj]
      exact ⟨rfl, fun k hk => E3 _ _ k hk⟩
    exact hF (Salto.free_of_seq F z hz)

/-- There are no free sequences on the natural numbers. -/
theorem not_free_om : ¬ Free N (Om N) := by
  intro h
  obtain ⟨z, -, hz⟩ := h ⟨fun y => y.2, by fun_prop⟩
  have : Nonempty (Om N) := ⟨Om.zero⟩
  exact hz Om.zero ⟨fun _ => False, by fun_prop⟩ Fnt.empty (fun _ h => h.elim) (z Om.zero) rfl

end

end Interna
