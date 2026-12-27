import Interna.Marco

/-!
# Sets that reflect the existence of sequences

For each of the relations we choose a function that gives a sequence `t` for `s`. We define by recursion of length `ω₁` enumerations of stages by the continuum:
the stage `α` contains the given sequence and the values of the chosen functions at all the sequences of elements of the earlier stages. A sequence of
elements of the union is contained in the union of the stages before some `α < ω₁`, so its images belong to the stage `α`.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Cierre
variable {N : Type} [SetModel N]

/-- The standard natural numbers in the model. -/
noncomputable def num : ℕ → Om N
  | 0 => Om.zero
  | n + 1 => Om.succ (num n)

theorem num_inj : ∀ {m n : ℕ}, (num m : Om N) = num n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (Om.succ_ne_zero _ h.symm).elim
  | _ + 1, 0, h => (Om.succ_ne_zero _ h).elim
  | _ + 1, _ + 1, h => congrArg Nat.succ (num_inj (Om.succ_inj h))

/-- One definable function gives witnesses for all the relations, and it has the value `x₀` for some index. -/
theorem exists_choice {S : Type} [Cod N S] [Small N S] (r : ℕ) (p : Fin r → S → S → Prop) (hp : ∀ i, Df N (fun z : S × S => p i z.1 z.2)) (x₀ : S) :
    ∃ W : Om N × S → S, Df N W ∧ (∃ j, ∀ s, W (j, s) = x₀) ∧ ∀ i, ∃ j, ∀ s, (∃ t, p i s t) → p i s (W (j, s)) := by
  classical
  obtain ⟨W, hW, hW'⟩ := choice (M := N) (α := Om N × S) (β := S)
    (R := fun z t => (z.1 = num 0 → t = x₀) ∧ ∀ i ∈ List.finRange r, z.1 = num (i.1 + 1) → (∃ t', p i z.2 t') → p i z.2 t) (by
      refine Df.and (by fun_prop) (Df.allList _ fun i _ => ?_)
      have h1 : Df N (fun z : (Om N × S) × S => p i z.1.2 z.2) :=
        (hp i).comp (f := fun z : (Om N × S) × S => (z.1.2, z.2)) (by fun_prop)
      have h2 : Df N (fun z : ((Om N × S) × S) × S => p i z.1.1.2 z.2) :=
        (hp i).comp (f := fun z : ((Om N × S) × S) × S => (z.1.1.2, z.2)) (by fun_prop)
      fun_prop) (by
      rintro ⟨j, s⟩
      by_cases h : ∃ i : Fin r, j = num (i.1 + 1) ∧ ∃ t, p i s t
      · obtain ⟨i, rfl, t, ht⟩ := h
        refine ⟨t, fun h => (Nat.succ_ne_zero _ (num_inj h)).elim, fun i' _ h _ => ?_⟩
        have : i = i' := Fin.ext (Nat.succ_injective (num_inj h))
        exact this ▸ ht
      · exact ⟨x₀, fun _ => rfl, fun i _ hi ht => (h ⟨i, hi, ht⟩).elim⟩)
  exact ⟨W, hW, ⟨num 0, fun s => (hW' (num 0, s)).1 rfl⟩, fun i => ⟨num (i.1 + 1), fun s hs =>
    (hW' (num (i.1 + 1), s)).2 i (List.mem_finRange i) rfl hs⟩⟩

end Cierre

/-- For finitely many relations between sequences of elements of `T` there is a set `A` which contains a given sequence, has at most the size of the continuum,
and has the following property: if `s` is a sequence of elements of `A` and `p i s t` holds for some sequence `t`, then it holds for some sequence
`t` of elements of `A`. -/
theorem exists_reflecting {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] (r : ℕ) (p : Fin r → Fn N (Om N) T → Fn N (Om N) T → Prop)
    (hp : ∀ i, Df N (fun z : Fn N (Om N) T × Fn N (Om N) T => p i z.1 z.2)) (x₀ : Fn N (Om N) T) :
    ∃ A : Fn N T Prop, (∀ n, A (x₀ n)) ∧ Cv N (Fn N (Om N) Prop) A ∧
      ∀ i s, (∀ n, A (s n)) → (∃ t, p i s t) → ∃ t : Fn N (Om N) T, (∀ n, A (t n)) ∧ p i s t := by
  obtain ⟨W, hW, ⟨j₀, hj₀⟩, hWp⟩ := Cierre.exists_choice r p hp x₀
  have hO := Sq.om (M := N)
  have hI := hO.pow
  have hOI : Emb N (Om N) (Fn N (Om N) Prop) := Emb.sng
  obtain ⟨⟨S, ⟨σ₀⟩, -, bdd, emb⟩⟩ := exists_hart hO
  let I := Fn N (Om N) Prop
  -- the continuum enumerates the indices, the places and the sequences of codes
  have hSI : Emb N (S × I) I := hI.le_prod emb (Emb.refl I)
  let i₀ : I := ⟨fun _ => True, by fun_prop⟩
  have : Nonempty ((Om N × Om N) × Fn N (Om N) (S × I)) := ⟨((j₀, j₀), ⟨fun _ => (σ₀, i₀), by fun_prop⟩)⟩
  have hcode : Emb N ((Om N × Om N) × Fn N (Om N) (S × I)) I :=
    hI.le_prod (hI.le_prod hOI hOI) (Emb.fn hO (Emb.refl (Om N)) hSI)
  obtain ⟨d, hd, hd'⟩ := hcode.surj
  -- the sequence of elements with the given codes, and its images
  let sq : Fn N S (Fn N I T) × Fn N (Om N) (S × I) → Fn N (Om N) T := fun z => ⟨fun n => z.1 (z.2 n).1 (z.2 n).2, by fun_prop⟩
  have hsq : Df N sq := Df.lam (by fun_prop) _
  let G : Fn N S (Fn N I T) → Fn N I T := fun F => ⟨fun c => W ((d c).1.1, sq (F, (d c).2)) (d c).1.2, by fun_prop⟩
  have hG : Df N G := Df.lam (by fun_prop) _
  have hw := IWO.wo (M := N) (α := S)
  obtain ⟨E, hE, hE'⟩ := hw.rec_ex (⟨fun _ => x₀ j₀, by fun_prop⟩ : Fn N I T) (H := fun _ F => G F) (by fun_prop)
  let A : Fn N T Prop := ⟨fun x => ∃ a c, E a c = x, by fun_prop⟩
  -- the values of the chosen functions
  have key : ∀ (j n : Om N) (a : S) (s : Fn N (Om N) T) (u : Fn N (Om N) (S × I)), (∀ n, (u n).1 < a ∧ E (u n).1 (u n).2 = s n) →
      A (W (j, s) n) := by
    intro j n a s u hu
    obtain ⟨hc, e⟩ := hE' a
    obtain ⟨c, hc'⟩ := hd' ((j, n), u)
    refine ⟨a, c, ?_⟩
    rw [e]
    change W ((d c).1.1, sq (_, (d c).2)) (d c).1.2 = _
    rw [hc']
    refine congrArg (fun s => W (j, s) n) (Fn.ext' fun m => ?_)
    change cut _ _ a E (u m).1 (u m).2 = s m
    rw [← (hu m).2]
    unfold cut
    rw [ite_eq_left (hu m).1]
  have cod : ∀ s : Fn N (Om N) T, (∀ n, A (s n)) → ∃ (a : S) (u : Fn N (Om N) (S × I)), ∀ n, (u n).1 < a ∧ E (u n).1 (u n).2 = s n := by
    intro s hs
    obtain ⟨u, hu, hu'⟩ := choice (M := N) (α := Om N) (β := S × I) (R := fun n z => E z.1 z.2 = s n) (by fun_prop) fun n => by
      obtain ⟨a, c, h⟩ := hs n
      exact ⟨(a, c), h⟩
    obtain ⟨a, ha⟩ := bdd (fun n => (u n).1) (by fun_prop)
    exact ⟨a, ⟨u, hu⟩, fun n => ⟨ha n, hu' n⟩⟩
  have closed : ∀ s : Fn N (Om N) T, (∀ n, A (s n)) → ∀ j n, A (W (j, s) n) := fun s hs j n => by
    obtain ⟨a, u, hu⟩ := cod s hs
    exact key j n a s u hu
  refine ⟨A, fun n => ?_, ?_, fun i s hs ht => ?_⟩
  · have h : A (E σ₀ i₀) := ⟨σ₀, i₀, rfl⟩
    have h1 := closed ⟨fun _ => E σ₀ i₀, by fun_prop⟩ (fun _ => h) j₀ n
    rwa [hj₀] at h1
  · have : Nonempty (S × I) := ⟨(σ₀, i₀)⟩
    refine Cv.of hSI (g := fun z : S × I => E z.1 z.2) (by fun_prop) fun x hx => ?_
    obtain ⟨a, c, h⟩ := hx
    exact ⟨(a, c), h⟩
  · obtain ⟨j, hj⟩ := hWp i
    exact ⟨W (j, s), closed s hs j, hj s ht⟩

end Interna
