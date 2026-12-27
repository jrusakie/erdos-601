import Interna.Base
import Interna.Salto
import Interna.BajaLAux

/-!
# An algebra without free sequences

If a well-ordered set `W` has no free sequences, then the finite sequences without obstructions form a well-founded tree. The tree is given here by the operation
that puts an element in front of a sequence, by an enumeration `H (·, c)` of the elements that cannot be put in front of `c`, and by the relation `Q d c`
which says that `d` extends `c` by one element at the end. The nodes are well-ordered so that extensions are smaller.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Arbol

/-- A relation without infinite descending sequences on a small set of the model is contained in a well-order of the set. -/
theorem exists_wo {K : Type} [SetModel K] {A : Type} [Cod K A] [Small K A] [Nonempty A] {Q : A → A → Prop}
    (hQ : Df K (fun z : A × A => Q z.1 z.2)) (hwf : ¬ ∃ x : Fn K (Om K) A, ∀ n, Q (x (Om.succ n)) (x n)) :
    ∃ lt : A → A → Prop, WO K lt ∧ ∀ c d, Q d c → lt d c := by
  obtain ⟨R, _, _, _, _, P, hP, hP1, α, hα⟩ := BajaL.exists_tower (N := K) (A := A) (R := fun c d => Q d c)
    (hQ.comp (f := fun z : A × A => (z.2, z.1)) (by fun_prop))
  -- the analysis ends with the empty set
  have hex : ∀ s, ∃ β, ¬ P β s := by
    by_contra hn
    push Not at hn
    obtain ⟨s₀, h0⟩ := hn
    obtain ⟨x, hx, -, hx'⟩ := dc (M := K) (α := A) (I := fun _ s => P α s) (R := fun _ c d => Q d c)
      (hP.comp (f := fun z : Om K × A => (α, z.2)) (by fun_prop))
      (hQ.comp (f := fun z : Om K × A × A => (z.2.2, z.2.1)) (by fun_prop)) (x₀ := s₀) (h0 α)
      fun _ s hs => (hα s hs).imp fun d hd => ⟨hd.2, hd.1⟩
    exact hwf ⟨⟨x, hx⟩, fun n => (hx' n).2⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Escala.exists_least (N := K) (W := R) (γ := A) α (p := fun s β => ¬ P β s)
    (hP.comp (f := fun z : A × R => (z.2, z.1)) (by fun_prop)).not
  have hρQ : ∀ c d, Q d c → ρ d < ρ c := fun c d h => by
    have h1 := (hρ' c (hex c)).1
    rw [hP1] at h1
    push Not at h1
    obtain ⟨β, hβ, h2⟩ := h1
    exact ((hρ' d (hex d)).2 β (h2 d h)).trans_lt hβ
  obtain ⟨r, hr⟩ := exists_WO (M := K) (α := A)
  have h1 := (IWO.wo (M := K) (α := R)).lex hr
  refine ⟨fun a b => ρ a < ρ b ∨ ρ a = ρ b ∧ r a b, h1.pull (f := fun a => (ρ a, a)) (by fun_prop) fun a b h => congrArg Prod.snd h, ?_⟩
  exact fun c d h => Or.inl (hρQ c d h)

end Arbol

theorem exists_alg {K : Type} [SetModel K] {W : Type} [Cod K W] [Small K W] [LinearOrder W] [IWO K W] (hne : Nonempty W) (h : ¬ Free K W) :
    ∃ (V : Type) (_ : Cod K V) (_ : Small K V) (_ : LinearOrder V) (_ : IWO K V) (e : V) (C : W × V → V) (H : Om K × V → W) (Q : V → V → Prop),
      Df K C ∧ Df K H ∧ Df K (fun z : V × V => Q z.1 z.2) ∧
      (∀ x, (∀ n, H (n, e) ≠ x) → Q (C (x, e)) e) ∧
      (∀ x c d, Q d c → (∀ n, H (n, d) ≠ x) → (∀ n, H (n, c) ≠ x) → Q (C (x, d)) (C (x, c))) ∧
      ∀ c d, Q d c → d < c := by
  classical
  obtain ⟨F, hF⟩ := not_forall.1 h
  obtain ⟨p, p0, ps⟩ := Salto.exists_pred K
  obtain ⟨a⟩ := hne
  -- the extension by `x` at the beginning
  have hC : Df K (fun z : W × Om K × Fn K (Om K) W =>
      (⟨fun k => if k = Om.zero then z.1 else z.2.2 (p k), by fun_prop⟩ : Fn K (Om K) W)) := Df.lam (by fun_prop) _
  let C : W × Om K × Fn K (Om K) W → Om K × Fn K (Om K) W :=
    fun z => (Om.succ z.2.1, ⟨fun k => if k = Om.zero then z.1 else z.2.2 (p k), by fun_prop⟩)
  have hCd : Df K C := Df.pair (by fun_prop) hC
  have C1 : ∀ i s, (C (i, s)).1 = Om.succ s.1 := fun _ _ => rfl
  have C2 : ∀ i s, (C (i, s)).2 Om.zero = i := fun i s => by
    change (if Om.zero = Om.zero then i else s.2 (p Om.zero)) = i
    rw [ite_eq_left rfl]
  have C3 : ∀ i s k, (C (i, s)).2 (Om.succ k) = s.2 k := fun i s k => by
    change (if Om.succ k = Om.zero then i else s.2 (p (Om.succ k))) = s.2 k
    rw [ite_eq_right (Om.succ_ne_zero k), ps]
  -- an element outside the closure can be put in front of a good sequence
  have hgood : ∀ s i, Salto.GoodSeq F s → ¬ Salto.Hull F s i → Salto.GoodSeq F (C (i, s)) := by
    intro s i hs hi m hm hcl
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
  -- the enumeration of the closures
  obtain ⟨E, hE, hE'⟩ := choice (M := K) (α := Om K × Fn K (Om K) W) (β := Fn K (Om K) W)
    (R := fun s e => ∀ x, Salto.Hull F s x → ∃ n, e n = x) (by unfold Salto.Hull; fun_prop) fun s =>
      Salto.Cl.ctb F (S := fun x => ∃ l, l < s.1 ∧ s.2 l = x) (by fun_prop) ⟨s.2, fun x hx => hx.imp fun l hl => hl.2⟩ ⟨a⟩
  have hEn : ∀ s x, (∀ n, E s n ≠ x) → ¬ Salto.Hull F s x := fun s x hx hs => (hE' s x hs).elim fun n hn => hx n hn
  -- extension by one element at the end
  let Q : Om K × Fn K (Om K) W → Om K × Fn K (Om K) W → Prop := fun d c =>
    Salto.GoodSeq F d ∧ d.1 = Om.succ c.1 ∧ ∀ k, k < c.1 → d.2 k = c.2 k
  have hQ : Df K (fun z : (Om K × Fn K (Om K) W) × (Om K × Fn K (Om K) W) => Q z.1 z.2) := by
    simp only [Q]; unfold Salto.GoodSeq; fun_prop
  have : Nonempty (Om K × Fn K (Om K) W) := ⟨(Om.zero, ⟨fun _ => a, by fun_prop⟩)⟩
  obtain ⟨lt, hlt, hlt'⟩ := Arbol.exists_wo hQ (by
    rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := Salto.seq_of_branch (F := F) ⟨fun n => x (Om.succ n), by fun_prop⟩ (fun n => (hx n).1)
      fun n => (hx (Om.succ n)).2
    exact hF (Salto.free_of_seq F z hz))
  refine ⟨Om K × Fn K (Om K) W, inferInstance, inferInstance, hlt.lin, hlt.iwo, (Om.zero, ⟨fun _ => a, by fun_prop⟩), C,
    fun z => E z.2 z.1, Q, hCd, by fun_prop, hQ, fun x hx => ?_, fun x c d hdc hx _ => ?_, hlt'⟩
  · exact ⟨hgood _ x (fun m hm => (Om.not_lt_zero m hm).elim) (hEn _ x hx), C1 _ _, fun k hk => (Om.not_lt_zero k hk).elim⟩
  · refine ⟨hgood d x hdc.1 (hEn d x hx), ?_, fun k hk => ?_⟩
    · rw [C1, C1, hdc.2.1]
    · rcases Om.cases k with rfl | ⟨k, rfl⟩
      · rw [C2, C2]
      · rw [C3, C3]
        exact hdc.2.2 k (Om.succ_le.1 (Om.lt_succ.1 hk))

end Interna
