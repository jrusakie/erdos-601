import Interna.Estructura

/-!
# Small sets, auxiliary facts

Finite sets of the model, enumerations by a type `T` with `T × T ≲ T`, common extensions of finite partial functions, and Martin's
axiom below a given condition.
-/

namespace Interna.Pequeno
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {α β : Type} [Cod N α] [Cod N β]

/-! ## Finite sets -/

/-- One more element. -/
theorem fnt_insert {s : α → Prop} (h : Fnt N s) (a : α) : Fnt N (fun x => s x ∨ x = a) := by
  classical
  obtain ⟨n, e, he⟩ := h
  refine ⟨Om.succ n, ⟨fun k => if k = n then a else e k, by fun_prop⟩, ?_⟩
  rintro x (hx | rfl)
  · obtain ⟨k, hk, hkx⟩ := he x hx
    exact ⟨k, hk.trans (Om.lt_succ_self n), (ite_eq_right hk.ne).trans hkx⟩
  · exact ⟨n, Om.lt_succ_self n, ite_eq_left rfl⟩

/-- The union of two finite sets. -/
theorem fnt_union [Small N α] {s t : Fn N α Prop} (hs : Fnt N s) (ht : Fnt N t) : Fnt N (fun x => s x ∨ t x) := by
  refine Fnt.ind (Q := fun t => Fnt N (fun x => s x ∨ t x)) (by fun_prop) ?_ ?_ t ht
  · intro t h; exact hs.mono fun x hx => hx.resolve_right (h x)
  · intro t t' a ih h
    refine (fnt_insert ih a).mono fun x hx => ?_
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · rcases (h x).1 hx with hx | hx
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx

/-- A strictly increasing sequence. -/
theorem strictMono_of_succ {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V] {f : Om N → V} (hf : Df N f)
    (h : ∀ n, f n < f (Om.succ n)) : StrictMono f := by
  intro n m hnm
  exact (h n).trans_le (Om.mono_of_succ (r := fun a b : V => a ≤ b) hf (by fun_prop) le_refl le_trans (fun n => (h n).le)
    (Om.succ_le.2 hnm))

/-- A set without last element contains an infinite increasing sequence. -/
theorem lim_into {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V] {X : Fn N V Prop} (hX : Lim X) :
    Into (full N (Om N)) X := by
  obtain ⟨⟨x₀, h0⟩, h⟩ := hX
  obtain ⟨s, hs, -, h'⟩ := dc (M := N) (I := fun _ x => X x) (R := fun _ x y => x < y) (by fun_prop) (by fun_prop) h0
    fun _ x hx => h x hx
  exact ⟨⟨s, hs⟩, fun n _ => (h' n).1, fun n m _ _ hnm => strictMono_of_succ hs (fun n => (h' n).2) hnm⟩

end

/-! ## Enumerations by `T` -/

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T]

/-- The closure of `{a₀}` under the operations `f (·, q s)`, `s ∈ T`, is an image of `T`. -/
theorem exists_closure {A Q : Type} [Cod N A] [Small N A] [Cod N Q] (hT : Sq N T) (hinf : Emb N (Om N) T) (a₀ : A) {f : A × Q → A}
    (hf : Df N f) {q : T → Q} (hq : Df N q) :
    ∃ g : T → A, Df N g ∧ (∃ t, g t = a₀) ∧ (∀ t s, ∃ t', g t' = f (g t, q s)) ∧
      ∀ p : A → Prop, Df N p → p a₀ → (∀ a s, p a → p (f (a, q s))) → ∀ t, p (g t) := by
  have hne := hT.ne
  obtain ⟨z, hz, hz'⟩ := hT.emb.surj
  obtain ⟨E, hE, E0, Es⟩ := Om.rec_ex' (M := N) (α := Fn N T A) ⟨fun _ => a₀, by fun_prop⟩
    (F := fun _ e => ⟨fun t => f (e (z t).1, q (z t).2), by fun_prop⟩) (Df.lam (by fun_prop) _)
  have : Nonempty (Om N) := ⟨Om.zero⟩
  obtain ⟨w, hw, hw'⟩ := (hT.le_prod hinf (Emb.refl T)).surj
  refine ⟨fun t => E (w t).1 (w t).2, by fun_prop, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hw' (Om.zero, hne.some)
    exact ⟨t, by simp only [ht, E0]⟩
  · intro t s
    obtain ⟨u, hu⟩ := hz' ((w t).2, s)
    obtain ⟨t', ht'⟩ := hw' (Om.succ (w t).1, u)
    refine ⟨t', ?_⟩
    simp only [ht', Es]
    rw [hu]
  · intro p hp h0 hs t
    have key : ∀ n, ∀ t, p (E n t) := by
      refine Om.ind (p := fun n => ∀ t, p (E n t)) (by fun_prop) ?_ ?_
      · intro t; rw [E0]; exact h0
      · intro n ih t; rw [Es]; exact hs _ _ (ih _)
    exact key _ _

/-- The finite subsets of `T` are enumerated by `T`. -/
theorem exists_fnt_enum (hT : Sq N T) (hinf : Emb N (Om N) T) :
    ∃ g : T → Fn N T Prop, Df N g ∧ ∀ F : Fn N T Prop, Fnt N F → ∃ t, g t = F := by
  let ins : Fn N T Prop × T → Fn N T Prop := fun z => ⟨fun b => z.1 b ∨ b = z.2, by fun_prop⟩
  have hins : Df N ins := Df.lam (by fun_prop) _
  obtain ⟨g, hg, ⟨t0, g0⟩, gs, -⟩ := exists_closure (A := Fn N T Prop) hT hinf ⟨fun _ => False, by fun_prop⟩ hins
    (q := fun t => t) (by fun_prop)
  refine ⟨g, hg, fun F hF => ?_⟩
  refine Fnt.ind (Q := fun F => ∃ t, g t = F) (by fun_prop) ?_ ?_ F hF
  · intro F h
    exact ⟨t0, by rw [g0]; exact Fn.ext' fun a => propext ⟨fun h' => h'.elim, fun h' => (h a h').elim⟩⟩
  · rintro F F' a ⟨t, ht⟩ h
    obtain ⟨t', ht'⟩ := gs t a
    refine ⟨t', ?_⟩
    rw [ht', ht]
    exact Fn.ext' fun b => propext (h b).symm

/-- There are at most `T` finite partial functions on `T`. -/
theorem coh_emb (hT : Sq N T) (hinf : Emb N (Om N) T) : Emb N (Coh N T) T := by
  have hne := hT.ne
  obtain ⟨g, hg, hg'⟩ := exists_fnt_enum hT hinf
  obtain ⟨h, hh, hh'⟩ := choice (M := N) (α := Fn N T Prop) (β := T) (R := fun F t => Fnt N F → g t = F) (by fun_prop) fun F => by
    by_cases hF : Fnt N F
    · exact (hg' F hF).imp fun t ht _ => ht
    · exact ⟨hne.some, fun h => (hF h).elim⟩
  refine Emb.trans (β := T × T) ⟨fun p => (h p.1.1, h p.1.2), by fun_prop, fun p q e => ?_⟩ hT.emb
  have e1 : h p.1.1 = h q.1.1 := congrArg Prod.fst e
  have e2 : h p.1.2 = h q.1.2 := congrArg Prod.snd e
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [← hh' _ p.2.1.1, e1, hh' _ q.2.1.1]
  · rw [← hh' _ p.2.1.2, e2, hh' _ q.2.1.2]

/-! ## Finite partial functions -/

/-- The total function `φ` extends `p`. -/
def Agr (φ : Fn N T Prop) (p : Coh N T) : Prop := (∀ x, p.1.1 x → φ x) ∧ ∀ x, p.1.2 x → ¬ φ x

omit [Small N T] in
theorem Agr.weaken {φ : Fn N T Prop} {p q : Coh N T} (h : Agr φ q) (hq : q ≤ p) : Agr φ p :=
  ⟨fun x hx => h.1 x (hq.1 x hx), fun x hx => h.2 x (hq.2 x hx)⟩

/-- Two finite partial functions with a common total extension have a common finite extension. -/
theorem Agr.join {φ : Fn N T Prop} {p q : Coh N T} (h : Agr φ p) (h' : Agr φ q) : ∃ u : Coh N T, u ≤ p ∧ u ≤ q := by
  refine ⟨⟨(⟨fun x => p.1.1 x ∨ q.1.1 x, by fun_prop⟩, ⟨fun x => p.1.2 x ∨ q.1.2 x, by fun_prop⟩),
    ⟨fnt_union p.2.1.1 q.2.1.1, fnt_union p.2.1.2 q.2.1.2⟩, ?_⟩, ⟨fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩,
    ⟨fun x hx => Or.inr hx, fun x hx => Or.inr hx⟩⟩
  rintro x ⟨hx, hx'⟩
  exact hx'.elim (fun k => h.2 x k (hx.elim (h.1 x) (h'.1 x))) fun k => h'.2 x k (hx.elim (h.1 x) (h'.1 x))

/-- Finitely many values zero. -/
theorem exists_addNo (p : Coh N T) (F : Fn N T Prop) (hF : Fnt N F) (h : ∀ x, F x → ¬ p.1.1 x) :
    ∃ q : Coh N T, q ≤ p ∧ (∀ x, q.1.1 x → p.1.1 x) ∧ ∀ x, q.1.2 x ↔ p.1.2 x ∨ F x := by
  refine ⟨⟨(p.1.1, ⟨fun x => p.1.2 x ∨ F x, by fun_prop⟩), ⟨p.2.1.1, fnt_union p.2.1.2 hF⟩, ?_⟩,
    ⟨fun _ hx => hx, fun _ hx => Or.inl hx⟩, fun _ hx => hx, fun _ => Iff.rfl⟩
  rintro x ⟨hx, hx' | hx'⟩
  · exact p.2.2 x ⟨hx, hx'⟩
  · exact h x hx' hx

/-- One value one. -/
theorem exists_addYes (p : Coh N T) (a : T) (h : ¬ p.1.2 a) :
    ∃ q : Coh N T, q ≤ p ∧ q.1.1 a ∧ ∀ x, q.1.2 x ↔ p.1.2 x := by
  refine ⟨⟨(⟨fun x => p.1.1 x ∨ x = a, by fun_prop⟩, p.1.2), ⟨fnt_insert p.2.1.1 a, p.2.1.2⟩, ?_⟩,
    ⟨fun _ hx => Or.inl hx, fun _ hx => hx⟩, Or.inr rfl, fun _ => Iff.rfl⟩
  rintro x ⟨hx | rfl, hx'⟩
  · exact p.2.2 x ⟨hx, hx'⟩
  · exact h hx'

/-- Martin's axiom for a family of sets which are dense below `c`. The total function also extends `c`. -/
theorem mac_below (hMA : MAC N T) (c : Coh N T) (D : Fn N (T × Coh N T) Prop) (hD : ∀ t p, p ≤ c → ∃ q, q ≤ p ∧ D (t, q)) :
    ∃ φ : Fn N T Prop, Agr φ c ∧ ∀ t, ∃ q, D (t, q) ∧ Agr φ q := by
  obtain ⟨φ, hφ⟩ := hMA ⟨fun z => ∃ e : Coh N T, D (z.1, e) ∧ (∀ x, e.1.1 x → c.1.1 x ∨ (z.2.1.1 x ∧ ¬ c.1.2 x)) ∧
      ∀ x, e.1.2 x → c.1.2 x ∨ (z.2.1.2 x ∧ ¬ c.1.1 x), by fun_prop⟩ (by
    intro t p
    -- the values of `p`, corrected by those of `c`
    let p' : Coh N T := ⟨(⟨fun x => c.1.1 x ∨ (p.1.1 x ∧ ¬ c.1.2 x), by fun_prop⟩, ⟨fun x => c.1.2 x ∨ (p.1.2 x ∧ ¬ c.1.1 x), by fun_prop⟩),
      ⟨(fnt_union c.2.1.1 p.2.1.1).mono fun x hx => hx.imp_right And.left,
        (fnt_union c.2.1.2 p.2.1.2).mono fun x hx => hx.imp_right And.left⟩, by
        rintro x ⟨hx | hx, hx' | hx'⟩
        · exact c.2.2 x ⟨hx, hx'⟩
        · exact hx'.2 hx
        · exact hx.2 hx'
        · exact p.2.2 x ⟨hx.1, hx'.1⟩⟩
    obtain ⟨e, he, heD⟩ := hD t p' ⟨fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩
    refine ⟨⟨(⟨fun x => p.1.1 x ∨ (e.1.1 x ∧ ¬ p.1.2 x), by fun_prop⟩, ⟨fun x => p.1.2 x ∨ (e.1.2 x ∧ ¬ p.1.1 x), by fun_prop⟩),
      ⟨(fnt_union p.2.1.1 e.2.1.1).mono fun x hx => hx.imp_right And.left,
        (fnt_union p.2.1.2 e.2.1.2).mono fun x hx => hx.imp_right And.left⟩, ?_⟩,
      ⟨fun x hx => Or.inl hx, fun x hx => Or.inl hx⟩, e, heD, ?_, ?_⟩
    · rintro x ⟨hx | hx, hx' | hx'⟩
      · exact p.2.2 x ⟨hx, hx'⟩
      · exact hx'.2 hx
      · exact hx.2 hx'
      · exact e.2.2 x ⟨hx.1, hx'.1⟩
    · intro x hx
      by_cases h1 : c.1.1 x
      · exact Or.inl h1
      have h2 : ¬ c.1.2 x := fun h => e.2.2 x ⟨hx, he.2 x (Or.inl h)⟩
      refine Or.inr ⟨Or.inr ⟨hx, fun h => e.2.2 x ⟨hx, he.2 x (Or.inr ⟨h, h1⟩)⟩⟩, h2⟩
    · intro x hx
      by_cases h1 : c.1.2 x
      · exact Or.inl h1
      have h2 : ¬ c.1.1 x := fun h => e.2.2 x ⟨he.1 x (Or.inl h), hx⟩
      refine Or.inr ⟨Or.inr ⟨hx, fun h => e.2.2 x ⟨he.1 x (Or.inr ⟨h, h1⟩), hx⟩⟩, h2⟩)
  refine ⟨⟨fun x => c.1.1 x ∨ (φ x ∧ ¬ c.1.2 x), by fun_prop⟩, ⟨fun x hx => Or.inl hx, ?_⟩, fun t => ?_⟩
  · rintro x hx (h | h)
    · exact c.2.2 x ⟨h, hx⟩
    · exact h.2 hx
  · obtain ⟨q, ⟨e, he, h1, h2⟩, h3, h4⟩ := hφ t
    refine ⟨e, he, fun x hx => (h1 x hx).imp_right fun h => ⟨h3 x h.1, h.2⟩, ?_⟩
    rintro x hx h
    rcases h2 x hx with k | k
    · rcases h with h | h
      · exact c.2.2 x ⟨h, k⟩
      · exact h.2 k
    · rcases h with h | h
      · exact k.2 h
      · exact h4 x k.1 h.1

end

end Interna.Pequeno
