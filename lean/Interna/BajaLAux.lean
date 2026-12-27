import Interna.Base
import Puente.EtapaL

/-!
# Towers, branches and free sequences in one model

All the statements of this file concern one model `N` of ZFC. `exists_tower` is the internal rank analysis of a relation
`R` on a set `A`: along a well-ordered set `K` of the model, `P α s` says that the rank of `s` for the extension by `R` is at
least `α`, and at some stage the analysis is stationary.
-/

namespace Interna.BajaL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]

/-- Every well-ordered set of the model has a strictly increasing map into the ordinals of the model. -/
theorem exists_od {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] :
    ∃ f : T → Od N, Df N f ∧ StrictMono f := by
  classical
  have h1 : ∀ F : Fn N T (Od N), ∃ b : Od N, (∀ c, F c < b) ∧ ∀ b', b' < b → ¬ ∀ c, F c < b' := fun F =>
    Od.least (p := fun b => ∀ c, F c < b) (by fun_prop) (Od.bdd F.df)
  choose H hH1 hH2 using h1
  have hH : Df N H := by
    refine Df.of_unique (p := fun F b => (∀ c, F c < b) ∧ ∀ b', b' < b → ¬ ∀ c, F c < b') (by fun_prop) fun F b =>
      ⟨fun hb => ?_, fun hb => hb ▸ ⟨hH1 F, hH2 F⟩⟩
    rcases lt_trichotomy b (H F) with h | h | h
    · exact (hH2 F b h hb.1).elim
    · exact h
    · exact (hb.2 _ h (hH1 F)).elim
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := T)).rec_ex (Classical.arbitrary (Od N)) (H := fun _ F => H F) (by fun_prop)
  refine ⟨f, hf, fun a a' ha => ?_⟩
  obtain ⟨hc, e⟩ := h a'
  have h2 : cut (fun a b : T => a < b) (Classical.arbitrary (Od N)) a' f a < H ⟨_, hc⟩ := hH1 ⟨_, hc⟩ a
  rw [e]
  unfold cut at h2
  rwa [ite_eq_left ha] at h2

/-- For each nonempty set `A` of the model there is a well-ordered set of the model without injections into `A`. -/
theorem exists_hartogs {A : Type} [Cod N A] [Small N A] [hne : Nonempty A] :
    ∃ (K : Type) (_ : Cod N K) (_ : Small N K) (_ : LinearOrder K) (_ : IWO N K), Nonempty K ∧ ¬ Emb N K A := by
  obtain ⟨a⟩ := hne
  have h1 : Emb N (Om N) (Om N × A) := ⟨fun n => (n, a), by fun_prop, fun m n h => congrArg Prod.fst h⟩
  obtain ⟨T, ne, _, bdd, _⟩ := exists_hart (Sq.of_inf h1)
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, ne, fun h => ?_⟩
  have h2 : Emb N T (Om N × A) := h.trans ⟨fun a => (Om.zero, a), by fun_prop, fun m n h => congrArg Prod.snd h⟩
  obtain ⟨g, hg, hg'⟩ := h2.surj
  obtain ⟨b, hb⟩ := bdd g hg
  obtain ⟨x, hx⟩ := hg' b
  exact lt_irrefl _ (hx ▸ hb x)

/-- **The rank analysis of a relation.** -/
theorem exists_tower {A : Type} [Cod N A] [Small N A] [Nonempty A] {R : A → A → Prop}
    (hR : Df N (fun z : A × A => R z.1 z.2)) :
    ∃ (K : Type) (_ : Cod N K) (_ : Small N K) (_ : LinearOrder K) (_ : IWO N K) (P : K → A → Prop),
      Df N (fun z : K × A => P z.1 z.2) ∧ (∀ α s, P α s ↔ ∀ β, β < α → ∃ s', R s s' ∧ P β s') ∧
        ∃ α, ∀ s, P α s → ∃ s', R s s' ∧ P α s' := by
  classical
  obtain ⟨K, _, _, _, _, _, hK⟩ := exists_hartogs (N := N) (A := A)
  have key : Df N (fun z : (K × Fn N K (Fn N A Prop)) × A => ∀ β, β < z.1.1 → ∃ s', R z.2 s' ∧ z.1.2 β s') := by
    have : Df N (fun z : (((K × Fn N K (Fn N A Prop)) × A) × K) × A => R z.1.1.2 z.2) :=
      hR.comp (f := fun z : (((K × Fn N K (Fn N A Prop)) × A) × K) × A => (z.1.1.2, z.2)) (by fun_prop)
    fun_prop
  let H : K → Fn N K (Fn N A Prop) → Fn N A Prop := fun α F =>
    ⟨fun s => ∀ β, β < α → ∃ s', R s s' ∧ F β s', key.comp (f := fun s : A => ((α, F), s)) (by fun_prop)⟩
  obtain ⟨f, hf, h⟩ := (IWO.wo (M := N) (α := K)).rec_ex (β := Fn N A Prop) ⟨fun _ => False, by fun_prop⟩ (H := H)
    (Df.lam key _)
  have hP : ∀ α s, f α s ↔ ∀ β, β < α → ∃ s', R s s' ∧ f β s' := fun α s => by
    obtain ⟨hc, e⟩ := h α
    rw [e]
    change (∀ β, β < α → ∃ s', R s s' ∧ (cut _ _ α f β) s') ↔ _
    refine forall_congr' fun β => forall_congr' fun hβ => ?_
    unfold cut; rw [ite_eq_left hβ]
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, fun α s => f α s, by fun_prop, hP, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := K) (β := A) (R := fun α s => f α s ∧ ∀ s', R s s' → ¬ f α s') (by
    have : Df N (fun z : (K × A) × A => R z.1.2 z.2) := hR.comp (f := fun z : (K × A) × A => (z.1.2, z.2)) (by fun_prop)
    fun_prop) hn
  have key2 : ∀ {α β}, α < β → g α ≠ g β := fun {α β} hab e => by
    obtain ⟨s', h1, h2⟩ := (hP β _).1 (hg' β).1 α hab
    exact (hg' α).2 s' (e ▸ h1) h2
  refine hK ⟨g, hg, fun α β e => ?_⟩
  rcases lt_trichotomy α β with h1 | h1 | h1
  · exact (key2 h1 e).elim
  · exact h1
  · exact (key2 h1 e.symm).elim

/-! ## Extension of finite sets, and free sequences -/

variable {W : Type} [Cod N W] [Small N W] [LinearOrder W]

/-- `s'` is obtained from `s` by adding one last element, and no element `x` of `s'` is a value of `F` at a finite set of
elements of `s'` greater than `x`. -/
def Nx (F : Fn N (Fn N W Prop × Om N) W) (s s' : Fn N W Prop) : Prop :=
  ∃ y, (∀ x, s x → x < y) ∧ (∀ x, s' x ↔ s x ∨ x = y) ∧
    ∀ (x : W) (t : Fn N W Prop) (k : Om N), s' x → Fnt N t → (∀ u, t u → s' u ∧ x < u) → F (t, k) ≠ x

theorem df_nx [IWO N W] (F : Fn N (Fn N W Prop × Om N) W) :
    Df N (fun z : Fn N W Prop × Fn N W Prop => Nx F z.1 z.2) := by
  unfold Nx; simp only [ne_eq]; fun_prop

/-- An infinite sequence of extensions gives a free sequence. -/
theorem free_of_branch [IWO N W] (F : Fn N (Fn N W Prop × Om N) W) {S : Om N → Fn N W Prop} (hS : Df N S)
    (h : ∀ n, Nx F (S n) (S (Om.succ n))) : ∃ z : Fn N (Om N) W, StrictMono z ∧
      ∀ (n : Om N) (s : Fn N W Prop), Fnt N s → (∀ x, s x → ∃ m, n < m ∧ x = z m) → ∀ k, F (s, k) ≠ z n := by
  obtain ⟨z, hz, hz'⟩ := choice (M := N) (α := Om N) (β := W)
    (R := fun n y => (∀ x, S n x → x < y) ∧ ∀ x, S (Om.succ n) x ↔ S n x ∨ x = y) (by fun_prop)
    fun n => (h n).imp fun y hy => ⟨hy.1, hy.2.1⟩
  have mono : ∀ {n m}, n ≤ m → ∀ x, S n x → S m x := fun {n m} hnm =>
    Om.mono_of_succ (r := fun s t : Fn N W Prop => ∀ x, s x → t x) hS (by fun_prop) (fun _ _ => id)
      (fun h1 h2 y hy => h2 y (h1 y hy)) (fun n y hy => ((hz' n).2 y).2 (Or.inl hy)) hnm
  have mem : ∀ {n m}, n < m → S m (z n) := fun {n m} hnm =>
    mono (Om.succ_le.2 hnm) _ (((hz' n).2 _).2 (Or.inr rfl))
  have hzm : StrictMono z := fun n m hnm => (hz' m).1 _ (mem hnm)
  refine ⟨⟨z, hz⟩, hzm, fun n s hs hsn k => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, s x → S m x := by
    refine Fnt.ind (Q := fun s => (∀ x, s x → ∃ m, x = z m) → ∃ m, ∀ x, s x → S m x) (by fun_prop) ?_ ?_ s hs
      fun x hx => (hsn x hx).imp fun _ => And.right
    · exact fun s hs _ => ⟨Om.zero, fun x hx => (hs x hx).elim⟩
    · intro s t a ih ht hz2
      obtain ⟨m, hm⟩ := ih fun x hx => hz2 x ((ht x).2 (Or.inl hx))
      obtain ⟨m', rfl⟩ := hz2 a ((ht a).2 (Or.inr rfl))
      refine ⟨max m (Om.succ m'), fun x hx => ?_⟩
      rcases (ht x).1 hx with hx | rfl
      · exact mono (le_max_left _ _) _ (hm x hx)
      · exact mem ((Om.lt_succ_self _).trans_le (le_max_right _ _))
  let p := max m n
  have h1 : ∀ x, S p x → S (Om.succ p) x := mono (Om.lt_succ_self p).le
  obtain ⟨_, _, _, h2⟩ := h p
  refine h2 (z n) s k (mem (Om.lt_succ.2 (le_max_right _ _))) hs fun u hu => ⟨h1 _ (mono (le_max_left _ _) _ (hm u hu)), ?_⟩
  obtain ⟨m', h3, rfl⟩ := hsn u hu
  exact hzm h3

/-- **Free sequences and finite sets.** Let `T` have free sequences, let `j` be a strictly increasing map from `T` to `W`, let
`A` be a family of subsets of `W` (with membership `ap`) that contains the empty set and is closed under adding one element, and
let `F` be a map from `A × O` to `W`, where `O` is an image of `ω`. Then there is a sequence `S` in `A`, starting with the empty
set, in which each set is obtained by adding one last element, and such that no `x` in `S n` is a value of `F` at a part of `S n`
above `x`. -/
theorem branch_of_free {T W A O : Type} [Cod N T] [Small N T] [LinearOrder T] [hT : Nonempty T] [Cod N W] [LinearOrder W]
    [Cod N A] [Cod N O] (h : Free N T) {j : T → W} (hj : Df N j) (hjs : StrictMono j) {ap : A → W → Prop}
    (hap : Df N (fun z : A × W => ap z.1 z.2)) (hext : ∀ s t, (∀ x, ap s x ↔ ap t x) → s = t)
    (hemp : ∃ s, ∀ x, ¬ ap s x) (hins : ∀ s x, ∃ t, ∀ y, ap t y ↔ ap s y ∨ y = x) {e : Om N → O} (he : Df N e)
    (hes : Function.Surjective e) {F : A → O → W} (hF : Df N (fun z : A × O => F z.1 z.2)) :
    ∃ (w : Om N → W) (S : Om N → A), Df N S ∧ (∀ n x, ap (S n) x → x < w n) ∧
      (∀ n x, ap (S (Om.succ n)) x ↔ ap (S n) x ∨ x = w n) ∧
        ∀ n x t k, ap (S n) x → (∀ u, ap t u → ap (S n) u ∧ x < u) → F t k ≠ x := by
  let P : Fn N T Prop → Om N → T → Prop := fun t' k' u =>
    ∃ t : A, (∀ x, ap t x ↔ ∃ u', t' u' ∧ j u' = x) ∧ j u = F t (e k')
  have hP : Df N (fun z : (Fn N T Prop × Om N) × T => P z.1.1 z.1.2 z.2) := by
    have h1 : Df N (fun z : (((Fn N T Prop × Om N) × T) × A) × W => ap z.1.2 z.2) :=
      hap.comp (f := fun z : (((Fn N T Prop × Om N) × T) × A) × W => (z.1.2, z.2)) (by fun_prop)
    have h2 : Df N (fun z : ((Fn N T Prop × Om N) × T) × A => F z.2 (e z.1.1.2)) :=
      hF.comp (f := fun z : ((Fn N T Prop × Om N) × T) × A => (z.2, e z.1.1.2)) (by fun_prop)
    fun_prop
  obtain ⟨G, hG, hG'⟩ := choice (M := N) (α := Fn N T Prop × Om N) (β := T)
    (R := fun z u => (∃ u, P z.1 z.2 u) → P z.1 z.2 u) (by
      have h1 : Df N (fun z : ((Fn N T Prop × Om N) × T) × T => P z.1.1.1 z.1.1.2 z.2) :=
        hP.comp (f := fun z : ((Fn N T Prop × Om N) × T) × T => (z.1.1, z.2)) (by fun_prop)
      fun_prop) fun z => by
      by_cases hz : ∃ u, P z.1 z.2 u
      · exact hz.imp fun u hu _ => hu
      · exact ⟨hT.some, fun h' => (hz h').elim⟩
  obtain ⟨z, hz, hz'⟩ := h ⟨G, hG⟩
  have hzd := z.df
  have hS : ∀ n, ∃ s : A, ∀ x, ap s x ↔ ∃ m, m < n ∧ j (z m) = x := by
    refine Om.ind (p := fun n => ∃ s : A, ∀ x, ap s x ↔ ∃ m, m < n ∧ j (z m) = x) ?_ ?_ fun n ih => ?_
    · have h1 : Df N (fun z : (Om N × A) × W => ap z.1.2 z.2) :=
        hap.comp (f := fun z : (Om N × A) × W => (z.1.2, z.2)) (by fun_prop)
      fun_prop
    · obtain ⟨s, hs⟩ := hemp
      exact ⟨s, fun x => ⟨fun h => (hs x h).elim, fun ⟨m, hm, _⟩ => (Om.not_lt_zero m hm).elim⟩⟩
    · obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := hins s (j (z n))
      refine ⟨t, fun x => (ht x).trans ⟨?_, ?_⟩⟩
      · rintro (h | rfl)
        · obtain ⟨m, hm, e⟩ := (hs x).1 h
          exact ⟨m, hm.trans (Om.lt_succ_self n), e⟩
        · exact ⟨n, Om.lt_succ_self n, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hm) with hm | rfl
        · exact Or.inl ((hs _).2 ⟨m, hm, rfl⟩)
        · exact Or.inr rfl
  choose S hS using hS
  have hSd : Df N S := by
    have h1 : Df N (fun z : (Om N × A) × W => ap z.1.2 z.2) :=
      hap.comp (f := fun z : (Om N × A) × W => (z.1.2, z.2)) (by fun_prop)
    exact Df.of_unique (p := fun n s => ∀ x, ap s x ↔ ∃ m, m < n ∧ j (z m) = x) (by fun_prop) fun n s =>
      ⟨fun hs => hext _ _ fun x => (hs x).trans (hS n x).symm, fun hs => hs ▸ hS n⟩
  refine ⟨fun n => j (z n), S, hSd, fun n x hx => ?_, fun n x => ?_, fun n x t k hx ht hk => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (hS n x).1 hx
    exact hjs (hz hm)
  · rw [hS, hS]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hm) with hm | rfl
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, hm.trans (Om.lt_succ_self n), rfl⟩
      · exact ⟨n, Om.lt_succ_self n, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := (hS n x).1 hx
    obtain ⟨k, rfl⟩ := hes k
    have h3 : Df N (fun u => ap t (j u)) := hap.comp (f := fun u => (t, j u)) (by fun_prop)
    let t' : Fn N T Prop := ⟨fun u => ap t (j u), h3⟩
    have ht' : ∀ x, ap t x ↔ ∃ u', t' u' ∧ j u' = x := fun x => by
      constructor
      · intro hx
        obtain ⟨m', _, rfl⟩ := (hS n x).1 (ht x hx).1
        exact ⟨_, hx, rfl⟩
      · rintro ⟨u', h1, rfl⟩; exact h1
    obtain ⟨t₂, h4, h5⟩ := hG' (t', k) ⟨z m, t, ht', hk.symm⟩
    obtain rfl : t₂ = t := hext _ _ fun x => (h4 x).trans (ht' x).symm
    refine hz' m t' ⟨n, z, fun u hu => ?_⟩ (fun u hu => ?_) k (hjs.injective (h5.trans hk))
    · obtain ⟨m', hm', h6⟩ := (hS n _).1 (ht _ hu).1
      exact ⟨m', hm', hjs.injective h6⟩
    · obtain ⟨h6, h7⟩ := ht _ hu
      obtain ⟨m', _, h8⟩ := (hS n _).1 h6
      rw [← h8] at h7
      exact ⟨m', hz.lt_iff_lt.1 (hjs.lt_iff_lt.1 h7), (hjs.injective h8).symm⟩

end

end Interna.BajaL
