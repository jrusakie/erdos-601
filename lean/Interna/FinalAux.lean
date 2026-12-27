import Interna.Base
import Puente.GCH

/-!
# Forcing with a small type and forcing with the set of its codes

A sentence is forced by a preordered set of the model if it holds in all the generic extensions by a small preorder of the model:
the small preorder is isomorphic to the set of the codes of its members, and the forcing relation depends only on the codes.
-/

namespace Interna.Final
open Puente OAI.PartitionConsistency OAI.PartitionConsistency.Formula OAI.PartitionConsistency.ForcingQuotient

section
variable {M : Type} [SetModel M] {P P' : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P] [Cod M P'] [Small M P']
  [Preorder P'] [DfOrder M P']

/-- An isomorphism of the model between two small preorders that keeps the codes. -/
structure Same (i : P → P') (j : P' → P) : Prop where
  di : Df M i
  dj : Df M j
  ij : ∀ x, i (j x) = x
  ji : ∀ p, j (i p) = p
  le : ∀ p q, i p ≤ i q ↔ p ≤ q
  code : ∀ p, (cd (i p) : M) = cd p

namespace Same
variable {i : P → P'} {j : P' → P}

omit [Small M P] [DfOrder M P] [Small M P'] [DfOrder M P'] in
theorem symm (h : Same (M := M) i j) : Same (M := M) j i :=
  ⟨h.dj, h.di, h.ji, h.ij, fun p q => by rw [← h.le, h.ij, h.ij], fun p => by rw [← h.code, h.ij]⟩

omit [Small M P] [DfOrder M P] [Small M P'] [DfOrder M P'] in
theorem ch (h : Same (M := M) i j) {σ π : M} {r : P} : Ch σ π (i r) ↔ Ch σ π r := by
  unfold Ch; rw [cd_pair, cd_pair, h.code]

omit [Small M P] [DfOrder M P] [Small M P'] [DfOrder M P'] in
theorem ch' (h : Same (M := M) i j) {σ π : M} {r : P'} : Ch σ π r ↔ Ch σ π (j r) := h.symm.ch.symm

omit [Small M P] [DfOrder M P] [Small M P'] [DfOrder M P'] in
theorem half (h : Same (M := M) i j) {X : P → M → M → Prop} {X' : P' → M → M → Prop} (hX : ∀ q a b, X q a b → X' (i q) a b)
    {q : P} {π ρ : M} (h1 : Half X q π ρ) : Half X' (i q) π ρ := by
  intro π' r hr q' h2 h3
  obtain ⟨q'', h4, ρ', s, h5, h6, h7⟩ := h1 π' (j r) (h.ch'.1 hr) (j q') (by rwa [← h.le, h.ij]) (by rwa [← h.le, h.ij, h.ij])
  exact ⟨i q'', by rwa [← h.ij q', h.le], ρ', i s, h.ch.2 h5, (h.le _ _).2 h6, hX _ _ _ h7⟩

theorem eqF (h : Same (M := M) i j) {p : P} {σ τ : M} (h1 : EqF p σ τ) : EqF (i p) σ τ := by
  have hj := h.dj
  refine eqF_coind (Z := fun (q : P') a b => EqF (j q) a b) (by fun_prop) (fun q a b h2 => ?_) (by rwa [h.ji])
  have h3 := h2.unfold
  refine ⟨?_, ?_⟩
  · have := h.half (X' := fun (q : P') a b => EqF (j q) a b) (fun q a b h4 => by rwa [h.ji]) h3.1
    rwa [h.ij] at this
  · have := h.half (X' := fun (q : P') a b => EqF (j q) b a) (fun q a b h4 => by rwa [h.ji]) h3.2
    rwa [h.ij] at this

theorem eqF_iff (h : Same (M := M) i j) {p : P} {σ τ : M} : EqF (i p) σ τ ↔ EqF p σ τ :=
  ⟨fun h1 => by have := h.symm.eqF h1; rwa [h.ji] at this, h.eqF⟩

theorem memF (h : Same (M := M) i j) {p : P} {σ τ : M} (h1 : MemF p σ τ) : MemF (i p) σ τ := by
  intro q hq
  obtain ⟨q', h2, ρ, s, h3, h4, h5⟩ := h1 (j q) (by rwa [← h.le, h.ij])
  exact ⟨i q', by rwa [← h.ij q, h.le], ρ, i s, h.ch.2 h3, (h.le _ _).2 h4, h.eqF h5⟩

theorem memF_iff (h : Same (M := M) i j) {p : P} {σ τ : M} : MemF (i p) σ τ ↔ MemF p σ τ :=
  ⟨fun h1 => by have := h.symm.memF h1; rwa [h.ji] at this, h.memF⟩

/-- The two forcing relations agree. -/
theorem force (h : Same (M := M) i j) {n : ℕ} (φ : BasicFormula n) : ∀ (v : Fin n → M) (p : P),
    (atom M P').Force v (i p) φ ↔ (atom M P).Force v p φ := by
  induction φ with
  | bot => intro v p; exact Iff.rfl
  | mem x y => intro v p; exact h.memF_iff
  | equal x y => intro v p; exact h.eqF_iff
  | conj φ ψ h1 h2 => intro v p; exact and_congr (h1 v p) (h2 v p)
  | neg φ ih =>
    intro v p
    constructor
    · intro h1 q hq h2
      exact h1 (i q) ((h.le _ _).2 hq) ((ih v q).2 h2)
    · intro h1 q hq h2
      refine h1 (j q) (by rwa [← h.le, h.ij]) ((ih v (j q)).1 (by rwa [h.ij]))
  | ex φ ih =>
    intro v p
    constructor
    · intro h1 q hq
      obtain ⟨r, hr, x, h2⟩ := h1 (i q) ((h.le _ _).2 hq)
      exact ⟨j r, by rwa [← h.le, h.ij], x, (ih _ (j r)).1 (by rwa [h.ij])⟩
    · intro h1 q hq
      obtain ⟨r, hr, x, h2⟩ := h1 (j q) (by rwa [← h.le, h.ij])
      exact ⟨i r, by rwa [← h.ij q, h.le], x, (ih _ r).2 h2⟩

end Same

/-- A small preorder of the model is isomorphic to the preordered set of the codes of its members. -/
theorem exists_same (P : Type) [Cod M P] [Small M P] [Preorder P] [DfOrder M P] (hne : Nonempty P) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R) (i : P → El P₀) (j : El P₀ → P), @Same M _ P (El P₀) _ _ _ (ordOf h) i j := by
  have h1 : Df M (fun z : P × P => z.1 ≤ z.2) := DfOrder.le'
  have hR : ∀ p q : P, pr (cd p : M) (cd q) ε compr (fun z : P × P => z.1 ≤ z.2) ↔ p ≤ q := fun p q =>
    cd_mem_compr h1 (a := (p, q))
  have ho : IsOrd (all M P) (compr (fun z : P × P => z.1 ≤ z.2)) := by
    refine ⟨hne.elim fun p => ⟨cd p, mem_all p⟩, fun x hx => ?_, fun x hx y hy z hz h2 h3 => ?_⟩
    · obtain ⟨p, rfl⟩ := of_mem_all hx
      exact (hR p p).2 le_rfl
    · obtain ⟨p, rfl⟩ := of_mem_all hx
      obtain ⟨q, rfl⟩ := of_mem_all hy
      obtain ⟨r, rfl⟩ := of_mem_all hz
      exact (hR p r).2 (((hR p q).1 h2).trans ((hR q r).1 h3))
  let i : P → El (all M P) := fun p => ⟨cd p, mem_all p⟩
  have hi : Df M i := by simp only [i]; fun_prop
  choose j hj using fun x : El (all M P) => of_mem_all x.2
  have hij : ∀ x, i (j x) = x := fun x => Subtype.ext (hj x).symm
  have hii : Function.Injective i := fun p q e => cd_inj.1 (congrArg Subtype.val e)
  have hjd : Df M j := Df.of_unique (p := fun x p => x = i p) (by fun_prop) fun x p =>
    ⟨fun e => hii (by rw [hij, ← e]), fun e => by rw [e, hij]⟩
  let _ := ordOf ho
  exact ⟨_, _, ho, i, j, ⟨hi, hjd, hij, fun p => hii (hij _), fun p q => hR p q, fun _ => rfl⟩⟩

/-- **What holds in all the generic extensions by a small preorder of the model is forced by a preordered set.** -/
theorem exists_forced [Countable M] (P : Type) [Cod M P] [Small M P] [Preorder P] [DfOrder M P] (hne : Nonempty P) {φ : Sentence}
    (h : ∀ (G : GenericFilter P) [Fact (Gen M G)], Realize (EN (M := M) G) Fin.elim0 φ) :
    ∃ (P₀ R : M) (h : IsOrd P₀ R), Forced h φ := by
  obtain ⟨P₀, R, ho, i, j, hs⟩ := exists_same (M := M) P hne
  let _ := ordOf ho
  have := dfOrder_ordOf ho
  refine ⟨P₀, R, ho, fun x => ?_⟩
  have h1 := (hs.force φ.toBasic Fin.elim0 (j x)).2 (forces_of_ext h (j x))
  rw [hs.ij] at h1
  exact h1

end
end Interna.Final
