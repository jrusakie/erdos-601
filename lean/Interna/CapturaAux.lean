import Interna.Cierre
import Interna.Colapso

/-!
# Coding of data by sequences

`Dec N T D` says that the members of the coded type `D` are described by sequences of elements of `T`. For a finite list of relations between data and
sequences there is a set of elements less than `θ` which contains solutions for all the data that are described by sequences in the set.
-/

namespace Interna.Captura
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

theorem exists_pi : ∃ (z : Om N → Om N × Om N) (g : Om N × Om N → Om N), Df N z ∧ Df N g ∧ ∀ p, z (g p) = p := by
  obtain ⟨z, hz, hz'⟩ := Om.exists_unpair (M := N)
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := Om N × Om N) (β := Om N) (R := fun x n => z n = x) (by fun_prop) hz'
  exact ⟨z, g, hz, hg, hg'⟩

variable (N) in
/-- The number of a pair. -/
noncomputable def pi : Om N × Om N → Om N := (exists_pi (N := N)).choose_spec.choose
variable (N) in
/-- The pair with a given number. -/
noncomputable def un2 : Om N → Om N × Om N := (exists_pi (N := N)).choose
theorem df_pi : Df N (pi N) := (exists_pi (N := N)).choose_spec.choose_spec.2.1
theorem df_un2 : Df N (un2 N) := (exists_pi (N := N)).choose_spec.choose_spec.1
theorem un2_pi (p : Om N × Om N) : un2 N (pi N p) = p := (exists_pi (N := N)).choose_spec.choose_spec.2.2 p

variable {T : Type} [Cod N T] [Small N T]

/-- The row number `i` of a sequence. -/
noncomputable def row (s : Fn N (Om N) T) (i : Om N) : Fn N (Om N) T := ⟨fun n => s (pi N (i, n)), by have := df_pi (N := N); fun_prop⟩

omit [Small N T] in
theorem df_row : Df N (fun z : Fn N (Om N) T × Om N => row z.1 z.2) := by
  have := df_pi (N := N)
  exact Df.lam (h := fun (z : Fn N (Om N) T × Om N) n => z.1 (pi N (z.2, n))) (by fun_prop) _

omit [Small N T] in
/-- A sequence with given rows. -/
theorem exists_rows {A : T → Prop} {S : Om N → Fn N (Om N) T} (hS : Df N S) (h : ∀ i n, A (S i n)) :
    ∃ s : Fn N (Om N) T, (∀ n, A (s n)) ∧ ∀ i, row s i = S i := by
  have h2 := df_un2 (N := N)
  refine ⟨⟨fun k => S (un2 N k).1 (un2 N k).2, by fun_prop⟩, fun n => h _ _, fun i => Fn.ext' fun n => ?_⟩
  change S (un2 N (pi N (i, n))).1 (un2 N (pi N (i, n))).2 = S i n
  rw [un2_pi]

variable (N T) in
/-- A description of the members of `D` by sequences. `In A d` says that the data in `d` belong to `A`. -/
structure Dec (D : Type) [Cod N D] where
  /-- the member described by a sequence -/
  dc : Fn N (Om N) T → D
  df : Df N dc
  /-- the data belong to a set -/
  In : Fn N T Prop → D → Prop
  dIn : ∀ A, Df N (In A)
  sur : ∀ A d, In A d → ∃ s : Fn N (Om N) T, (∀ n, A (s n)) ∧ dc s = d

/-- Elements. -/
noncomputable def el : Dec N T T where
  dc s := s Om.zero
  df := by fun_prop
  In A x := A x
  dIn A := by fun_prop
  sur A x hx := ⟨⟨fun _ => x, by fun_prop⟩, fun _ => hx, rfl⟩

variable {D D' : Type} [Cod N D] [Cod N D']

/-- Pairs. -/
noncomputable def pair (d : Dec N T D) (d' : Dec N T D') : Dec N T (D × D') where
  dc s := (d.dc (row s Om.zero), d'.dc (row s (Om.succ Om.zero)))
  df := by
    have h1 := d.df
    have h2 := d'.df
    have h3 := df_row (N := N) (T := T)
    have h4 : Df N (fun s : Fn N (Om N) T => row s Om.zero) := h3.comp (f := fun s => (s, Om.zero)) (by fun_prop)
    have h5 : Df N (fun s : Fn N (Om N) T => row s (Om.succ Om.zero)) := h3.comp (f := fun s => (s, Om.succ Om.zero)) (by fun_prop)
    fun_prop
  In A x := d.In A x.1 ∧ d'.In A x.2
  dIn A := by
    have h1 := d.dIn A
    have h2 := d'.dIn A
    fun_prop
  sur A x hx := by
    classical
    obtain ⟨s, hs, e⟩ := d.sur A x.1 hx.1
    obtain ⟨s', hs', e'⟩ := d'.sur A x.2 hx.2
    obtain ⟨u, hu, h⟩ := exists_rows (A := A) (S := fun i => if i = Om.zero then s else s') (by fun_prop) (fun i n => by
      split_ifs
      · exact hs n
      · exact hs' n)
    refine ⟨u, hu, Prod.ext ?_ ?_⟩
    · change d.dc (row u Om.zero) = _
      rw [h, ite_eq_left rfl, e]
    · change d'.dc (row u (Om.succ Om.zero)) = _
      rw [h, ite_eq_right (Om.succ_ne_zero _), e']

variable (N T) in
/-- Tuples. -/
noncomputable def tp : (n : ℕ) → {d : Dec N T (Tp T n) // ∀ (A : Fn N T Prop) v, v.In A → (∃ x, A x) → d.In A v}
  | 0 => ⟨{ dc := fun _ => ()
            df := Df.const (β := Unit) ()
            In := fun A _ => ∃ x, A x
            dIn := fun A => by fun_prop
            sur := fun A _ ⟨x, hx⟩ => ⟨⟨fun _ => x, by fun_prop⟩, fun _ => hx, rfl⟩ }, fun _ _ _ h => h⟩
  | n + 1 => ⟨pair (tp n).1 el, fun A v hv h => ⟨(tp n).2 A v.1 hv.1 h, hv.2⟩⟩

omit [Small N T] in
theorem cset_sur (A : T → Prop) (a : T → Prop) (had : Df N a) (h : Ctb N a ∧ (∀ x, a x → A x) ∧ ∃ r, A r ∧ ¬ a r) :
    ∃ s : Fn N (Om N) T, (∀ n, A (s n)) ∧ ∀ x, ((∃ n, s (Om.succ n) = x) ∧ ¬ x = s Om.zero) ↔ a x := by
  classical
  obtain ⟨⟨e, he⟩, ha, r, hr, har⟩ := h
  obtain ⟨p, hp, hp'⟩ := choice (M := N) (α := Om N) (β := Om N) (R := fun n k => n = Om.succ k ∨ n = Om.zero) (by fun_prop) fun n => by
    rcases Om.cases n with h | ⟨k, h⟩
    · exact ⟨Om.zero, Or.inr h⟩
    · exact ⟨k, Or.inl h⟩
  have ps : ∀ n, p (Om.succ n) = n := fun n => by
    rcases hp' (Om.succ n) with h | h
    · exact (Om.succ_inj h).symm
    · exact (Om.succ_ne_zero _ h).elim
  let s : Fn N (Om N) T := ⟨fun n => if n = Om.zero then r else if a (e (p n)) then e (p n) else r, by fun_prop⟩
  have s0 : s Om.zero = r := ite_eq_left rfl
  have ss : ∀ n, s (Om.succ n) = if a (e n) then e n else r := fun n => by
    change (if Om.succ n = Om.zero then r else _) = _
    rw [ite_eq_right (Om.succ_ne_zero n), ps]
  refine ⟨s, fun n => ?_, fun x => ?_⟩
  · rcases Om.cases n with rfl | ⟨k, rfl⟩
    · rw [s0]; exact hr
    · rw [ss]
      split_ifs with h
      · exact ha _ h
      · exact hr
  · rw [s0]
    constructor
    · rintro ⟨⟨n, rfl⟩, h⟩
      rw [ss] at h ⊢
      by_cases h1 : a (e n)
      · rwa [ite_eq_left h1]
      · exact (h (ite_eq_right h1)).elim
    · intro hx
      obtain ⟨n, rfl⟩ := he x hx
      exact ⟨⟨n, by rw [ss, ite_eq_left hx]⟩, fun h => har (h ▸ hx)⟩

/-- The set of the terms after the first one that are different from the first one. -/
noncomputable def cs (s : Fn N (Om N) T) : Fn N T Prop := ⟨fun x => (∃ n, s (Om.succ n) = x) ∧ ¬ x = s Om.zero, by fun_prop⟩

theorem df_cs : Df N (cs (N := N) (T := T)) :=
  Df.lam (h := fun (s : Fn N (Om N) T) x => (∃ n, s (Om.succ n) = x) ∧ ¬ x = s Om.zero) (by fun_prop) _

omit [Small N T] in
theorem cs_sur (A a : Fn N T Prop) (h : Ctb N a ∧ (∀ x, a x → A x) ∧ ∃ r, A r ∧ ¬ a r) :
    ∃ s : Fn N (Om N) T, (∀ n, A (s n)) ∧ cs s = a := by
  obtain ⟨s, hs, h'⟩ := cset_sur A a a.df h
  exact ⟨s, hs, Fn.ext' fun x => propext (h' x)⟩

/-- Countable sets, with an element that does not belong to the set. -/
noncomputable def cset : Dec N T (Fn N T Prop) where
  dc := cs
  df := df_cs
  In A a := Ctb N a ∧ (∀ x, a x → A x) ∧ ∃ r, A r ∧ ¬ a r
  dIn A := by fun_prop
  sur := cs_sur

/-- The sequence of the data described by the rows. -/
noncomputable def fm (d : Dec N T D) (s : Fn N (Om N) T) : Fn N (Om N) D := ⟨fun i => d.dc (row s i), by
  have h1 := d.df
  have h4 : Df N (fun i : Om N => row s i) := (df_row (N := N) (T := T)).comp (f := fun i => (s, i)) (by fun_prop)
  fun_prop⟩

omit [Small N T] in
theorem df_fm (d : Dec N T D) : Df N (fm d) :=
  Df.lam (h := fun (s : Fn N (Om N) T) i => d.dc (row s i)) (d.df.comp df_row) _

theorem fm_sur (d : Dec N T D) (A : Fn N T Prop) (f : Fn N (Om N) D) (hf : ∀ n, d.In A (f n)) :
    ∃ s : Fn N (Om N) T, (∀ n, A (s n)) ∧ fm d s = f := by
  have h1 := d.df
  obtain ⟨S, hS, hS'⟩ := choice (M := N) (α := Om N) (β := Fn N (Om N) T) (R := fun n s => (∀ k, A (s k)) ∧ d.dc s = f n) (by fun_prop)
    fun n => d.sur A (f n) (hf n)
  obtain ⟨u, hu, h⟩ := exists_rows (A := A) hS fun i n => (hS' i).1 n
  refine ⟨u, hu, Fn.ext' fun n => ?_⟩
  change d.dc (row u n) = f n
  rw [h]; exact (hS' n).2

/-- Sequences of data. -/
noncomputable def fam (d : Dec N T D) : Dec N T (Fn N (Om N) D) where
  dc := fm d
  df := df_fm d
  In A f := ∀ n, d.In A (f n)
  dIn A := by
    have h1 := d.dIn A
    fun_prop
  sur := fm_sur d

/-! ## Sets with solutions -/

variable (N T) in
/-- A definable relation between sequences. -/
abbrev Rq : Type := {p : Fn N (Om N) T → Fn N (Om N) T → Prop // Df N (fun z : Fn N (Om N) T × Fn N (Om N) T => p z.1 z.2)}

/-- A relation between data and sequences, as a relation between sequences. -/
def rq (d : Dec N T D) (R : D → Fn N (Om N) T → Prop) (hR : Df N (fun z : D × Fn N (Om N) T => R z.1 z.2)) : Rq N T :=
  ⟨fun s t => R (d.dc s) t, hR.comp (f := fun z : Fn N (Om N) T × Fn N (Om N) T => (d.dc z.1, z.2)) (by have := d.df; fun_prop)⟩

variable [LinearOrder T] [IWO N T]

/-- If there is a solution less than `θ` for data in `A`, there is one in `A`. -/
def Sol (θ : T) (A : Fn N T Prop) (d : Dec N T D) (R : D → Fn N (Om N) T → Prop) : Prop :=
  ∀ x, d.In A x → ∀ t : Fn N (Om N) T, (∀ n, t n < θ) → R x t → ∃ t : Fn N (Om N) T, (∀ n, A (t n)) ∧ R x t

theorem exists_sol (θ : T) (e : Fn N (Om N) T) (L : List (Rq N T)) :
    ∃ A : Fn N T Prop, (∀ x, A x → x < θ) ∧ (∀ n, e n < θ → A (e n)) ∧ Cv N (Fn N (Om N) Prop) A ∧
      ∀ {D : Type} [Cod N D] (d : Dec N T D) (R : D → Fn N (Om N) T → Prop) (hR : Df N (fun z : D × Fn N (Om N) T => R z.1 z.2)),
        rq d R hR ∈ L → Sol θ A d R := by
  obtain ⟨A, h1, ⟨g, hg, hg'⟩, h3⟩ := exists_reflecting L.length (fun i s t => (∀ n, t n < θ) ∧ (L.get i).1 s t) (fun i => by
    have := (L.get i).2
    fun_prop) e
  refine ⟨⟨fun x => A x ∧ x < θ, by fun_prop⟩, fun x hx => hx.2, fun n hn => ⟨h1 n, hn⟩, ⟨g, hg, fun x hx => hg' x hx.1⟩, ?_⟩
  intro D _ d R hR hL x hx t ht hxt
  obtain ⟨s, hs, rfl⟩ := d.sur _ _ hx
  obtain ⟨i, hi⟩ := List.get_of_mem hL
  obtain ⟨t', h4, h5, h6⟩ := h3 i s (fun n => (hs n).1) ⟨t, ht, by rw [hi]; exact hxt⟩
  rw [hi] at h6
  exact ⟨t', fun n => ⟨h4 n, h5 n⟩, h6⟩

end

end Interna.Captura
