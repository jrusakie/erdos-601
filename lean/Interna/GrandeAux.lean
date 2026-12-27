import Interna.Estructura
import Interna.Paralelo
import Interna.Libre

/-!
# Large sets: auxiliary statements

Definability of the operations on subsets, a well-ordered index set for the hierarchy of powers, and the choice of one block of `D`
on which unboundedly many of the parallel antichains are small.
-/

namespace Interna.Grande
open Puente OAI.PartitionConsistency

/-! ## Definability -/

section
variable {N : Type} [SetModel N] {γ V W K : Type} [Cod N γ] [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  [Cod N W] [Small N W] [LinearOrder W] [IWO N W] [Cod N K] [Small N K]

omit [LinearOrder V] [IWO N V] in
theorem df_cap {X Y : γ → Fn N V Prop} (hX : Df N X) (hY : Df N Y) : Df N (fun c => cap (X c) (Y c)) :=
  Df.lam (by fun_prop) _

theorem df_ico {X : γ → Fn N V Prop} {a b : γ → V} (hX : Df N X) (ha : Df N a) (hb : Df N b) :
    Df N (fun c => ico (X c) (a c) (b c)) :=
  Df.lam (by fun_prop) _

omit [LinearOrder V] [IWO N V] in
theorem df_sect (A : Fn N (K × V) Prop) {i : γ → K} (hi : Df N i) : Df N (fun c => sect A (i c)) :=
  Df.lam (by fun_prop) _

theorem df_into {X : γ → Fn N V Prop} {Y : γ → Fn N W Prop} (hX : Df N X) (hY : Df N Y) :
    Df N (fun c => Into (X c) (Y c)) := by
  unfold Into; fun_prop

theorem df_cvx (X : Fn N V Prop) {Z : γ → Fn N V Prop} (hZ : Df N Z) : Df N (fun c => Cvx X (Z c)) := by
  unfold Cvx; fun_prop

end

/-! ## Well-orders -/

/-- The immediate successor of an element that is not the last one. -/
theorem exists_next (N : Type) [SetModel N] {S : Type} [Cod N S] [Small N S] [LinearOrder S] [IWO N S] {a : S}
    (h : ∃ b, a < b) : ∃ b, a < b ∧ ∀ c, a < c → b ≤ c :=
  (inferInstance : IWO N S).min (p := fun b => a < b) (by fun_prop) h

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V]

/-- There is a regular successor cardinal greater than the size of `V`. -/
theorem exists_reg (x₀ : V) : ∃ (H : Hart N (Om N × V)),
    @Reg N _ (Om N × V) H.T _ _ H.cT H.sT H.lT H.iT ∧ Emb N V (Om N × V) := by
  have hinf : Emb N (Om N) (Om N × V) := ⟨fun n => (n, x₀), by fun_prop, fun _ _ h => congrArg Prod.fst h⟩
  have hsq := Sq.of_inf hinf
  obtain ⟨H⟩ := exists_hart hsq
  let _ := H.cT; have _ := H.sT; let _ := H.lT; have _ := H.iT
  exact ⟨H, ⟨H.ne, hsq, hinf, H.cov, H.bdd⟩, fun x => (Om.zero, x), by fun_prop, fun _ _ h => congrArg Prod.snd h⟩

end

/-- The inverse image of a finite set under an injective map is finite. -/
theorem fnt_preimage {N : Type} [SetModel N] {K : Type} [Cod N K] [Small N K] {s : K → Prop} (hs : Fnt N s) (f : Fn N K K)
    (hf : Function.Injective f) : Fnt N (fun i => s (f i)) := by
  rcases isEmpty_or_nonempty K with he | hne
  · exact hs.mono fun i => he.elim i
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := K) (β := K) (R := fun b a => (∃ a', f a' = b) → f a = b) (by fun_prop)
    fun b => by
      by_cases h : ∃ a', f a' = b
      · exact h.imp fun a ha _ => ha
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  exact (hs.image hg).mono fun i hi => ⟨f i, hi, (hf (hg' (f i) ⟨i, rfl⟩)).symm⟩

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- A set `D` that does not contain a copy of `K` injects into `T`. -/
theorem inj_of_not_into (hK : Reg N T K) {D : Fn N V Prop} (hD : ¬ Into (full N K) D) :
    ∃ e : Fn N V T, ∀ x y, D x → D y → e x = e y → x = y := by
  obtain ⟨a, -, f, hf, hf'⟩ := (Into.cmp (full N K) D).resolve_left hD
  obtain ⟨u, hu⟩ := hK.cov a
  have hne := hK.sq.ne
  obtain ⟨s, hs, hs'⟩ := choice (M := N) (α := K) (β := T) (R := fun c x => c ≤ a → u x = c) (by fun_prop) fun c => by
    by_cases h : c ≤ a
    · exact (hu c h).imp fun x hx _ => hx
    · exact ⟨hne.some, fun h' => (h h').elim⟩
  refine ⟨⟨fun x => s (f x), by fun_prop⟩, fun x y hx hy h => ?_⟩
  have h : s (f x) = s (f y) := h
  have h1 : f x = f y := by
    rw [← hs' (f x) (hf x hx).2.le, ← hs' (f y) (hf y hy).2.le, h]
  rcases lt_trichotomy x y with h2 | h2 | h2
  · exact absurd h1 (hf' x y hx hy h2).ne
  · exact h2
  · exact absurd h1.symm (hf' y x hy hx h2).ne

/-- If `D` does not contain a copy of `K` and for each `i` in `K` there is `d` in `D` with `R i d`, then for one `d` in `D` the relation
`R i d` holds for unboundedly many `i`. -/
theorem exists_unbounded (hK : Reg N T K) {D : Fn N V Prop} (hD : ¬ Into (full N K) D) {R : K → V → Prop}
    (hR : Df N (fun z : K × V => R z.1 z.2)) (h : ∀ i, ∃ d, D d ∧ R i d) :
    ∃ d, D d ∧ ∀ k, ∃ k', k ≤ k' ∧ R k' d := by
  by_contra hn
  push Not at hn
  have hR1 : Df N (fun z : (V × K) × K => R z.2 z.1.1) := hR.comp (f := fun z : (V × K) × K => (z.2, z.1.1)) (by fun_prop)
  have hneK := hK.ne
  obtain ⟨b, hb, hb'⟩ := choice (M := N) (α := V) (β := K) (R := fun d k => D d → ∀ k', k ≤ k' → ¬ R k' d) (by fun_prop)
    fun d => by
      by_cases hd : D d
      · exact (hn d hd).imp fun k hk _ => hk
      · exact ⟨hneK.some, fun h => (hd h).elim⟩
  obtain ⟨e, he⟩ := inj_of_not_into hK hD
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := T) (β := K) (R := fun t k => ∀ d, D d → e d = t → b d ≤ k) (by fun_prop)
    fun t => by
      by_cases ht : ∃ d, D d ∧ e d = t
      · obtain ⟨d, hd, rfl⟩ := ht
        exact ⟨b d, fun d' hd' h' => by rw [he d' d hd' hd h']⟩
      · exact ⟨hneK.some, fun d hd h' => (ht ⟨d, hd, h'⟩).elim⟩
  obtain ⟨k, hk⟩ := hK.bdd g hg
  obtain ⟨d, hd, hd'⟩ := h k
  exact hb' d hd k ((hg' (e d) d hd rfl).trans (hk (e d)).le) hd'

/-- A family of elements of `K` that is indexed by an initial segment is bounded. -/
theorem bdd_seg (hK : Reg N T K) (a : K) {b : K → K} (hb : Df N b) : ∃ k, ∀ i, i < a → b i < k := by
  obtain ⟨e, he⟩ := hK.cov a
  obtain ⟨k, hk⟩ := hK.bdd (fun t => b (e t)) (by fun_prop)
  refine ⟨k, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ := he i hi.le
  exact hk t

end

end Interna.Grande
