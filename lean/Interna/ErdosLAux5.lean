import Interna.ErdosLAux4

/-!
# The homogeneous sequence

`a 0` is the least element of `τ` in the hull that is moved by the isomorphism `π`, and `a (k + 1) = π (a k)`. For finite sets `I` of
natural numbers, membership in `c` of `{a k | k ∈ I}` depends only on the number of elements of `I`.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
variable {D : Type} [Cod N D] [Small N D] [LinearOrder D] [IWO N D]
variable {e : Fn N (D × D) Prop} {τ f c o : D} {H H' : Fn N D Prop} {π : D → D}

/-- The set of the `a k` with `k ∈ I` belongs to `c`. -/
def InC (e : Fn N (D × D) Prop) (c : D) (a : Om N → D) (I : Fn N (Om N) Prop) : Prop :=
  ∃ w, rl e w c ∧ ∀ x, rl e x w ↔ ∃ k, I k ∧ x = a k

/-- The sequence of the images of the least element of `τ` that is moved. -/
theorem Mv.seq (S : Sys e τ f o) (m : Mv e τ f c o H H' π) : ∃ a : Om N → D, Df N a ∧ (∀ k, a (Om.succ k) = π (a k)) ∧
    (∀ k, H (a k) ∧ rl e (a k) τ) ∧ (∀ k l, k < l → a k < a l) ∧ ∀ x, H x → rl e x τ → x < a Om.zero → π x = x := by
  have hπ := m.sh.df
  obtain ⟨a₀, ⟨h1, h2, h3⟩, hm⟩ := IWO.min (M := N) (p := fun x => H x ∧ rl e x τ ∧ ¬ π x = x) (by fun_prop) m.mv
  obtain ⟨a, ha, a0, as⟩ := Om.rec_ex' (M := N) a₀ (F := fun _ x => π x) (by fun_prop)
  have hH : ∀ k, H (a k) ∧ rl e (a k) τ := by
    refine Om.ind (p := fun k => H (a k) ∧ rl e (a k) τ) (by fun_prop) (by rw [a0]; exact ⟨h1, h2⟩) fun k ih => ?_
    rw [as]
    refine ⟨m.sub _ (m.sh.mem _ ih.1), ?_⟩
    have h4 := (m.rel S τ m.hτ.1 _ ih.1).1 ih.2
    rwa [m.hτ.2] at h4
  have hlt : ∀ k, a k < a (Om.succ k) := by
    refine Om.ind (p := fun k => a k < a (Om.succ k)) (by fun_prop) ?_ fun k ih => ?_
    · rw [as, a0]; exact lt_of_le_of_ne (m.sh.le m.sub _ h1) fun h => h3 h.symm
    · rw [as, as (Om.succ k)]; exact (m.sh.lt _ _ (hH _).1 (hH _).1).1 ih
  refine ⟨a, ha, as, hH, fun k l hkl => ?_, fun x hx hxτ hxa => ?_⟩
  · exact (hlt k).trans_le (Om.mono_of_succ (r := fun a b : D => a ≤ b) ha (by fun_prop) le_refl le_trans (fun n => (hlt n).le)
      (Om.succ_le.2 hkl))
  · by_contra h
    rw [a0] at hxa
    exact absurd (hm x ⟨hx, hxτ, h⟩) (not_le.2 hxa)

/-- The basic equivalence for the sequence, by induction on the point where the shift begins. -/
theorem Mv.shift (S : Sys e τ f o) (m : Mv e τ f c o H H' π) {a : Om N → D} (ha : Df N a) (as : ∀ k, a (Om.succ k) = π (a k))
    (hH : ∀ k, H (a k) ∧ rl e (a k) τ) (hfix : ∀ x, H x → rl e x τ → x < a Om.zero → π x = x)
    (A : Fn N (Om N × Om N) (Om N)) (hAs : ∀ b k, A (Om.succ b, k) = Om.succ (A (b, k))) :
    ∀ (b : Om N) (I : Fn N (Om N) Prop) (u : D), Fnt N I → H u → rl e u f → (∀ x, rl e x u ↔ ∃ i, I i ∧ x = a (A (b, i))) →
      Psi e f c (a b) u (π u) := by
  have hπ := m.sh.df
  refine Om.ind (p := fun b => ∀ (I : Fn N (Om N) Prop) (u : D), Fnt N I → H u → rl e u f →
    (∀ x, rl e x u ↔ ∃ i, I i ∧ x = a (A (b, i))) → Psi e f c (a b) u (π u)) (by unfold Psi Chi; fun_prop) ?_ ?_
  · intro I u _ hu _ _
    refine m.psi_of (hH _).1 hu (m.sub _ (m.sh.mem u hu)) fun y hy hyf hya => ?_
    -- `y` is fixed, because its elements are fixed
    obtain ⟨h1, h2⟩ := S.fin y hyf
    have h3 : ∀ x, rl e x y → H x := fun x hx => m.el y x hy hyf hx
    obtain ⟨y', _, _, h6, h7⟩ := m.code S ⟨fun x => rl e x y, by fun_prop⟩ h1 fun x hx => ⟨h3 x hx, h2 x hx⟩
    have e1 : y' = y := S.ext _ _ h6
    rw [e1] at h7
    have e2 : π y = y := S.ext _ _ fun x => (h7 x).trans ⟨by
      rintro ⟨x', hx', rfl⟩
      rw [hfix x' (h3 x' hx') (h2 x' hx') (hya x' (h3 x' hx') hx')]; exact hx',
      fun hx => ⟨x, hx, (hfix x (h3 x hx) (h2 x hx) (hya x (h3 x hx) hx)).symm⟩⟩
    have h8 := m.chi_el S hy hu
    rwa [e2] at h8
  · intro b ih I u hI hu huf hIu
    obtain ⟨v, h1, h2, h3, h4⟩ := m.code S ⟨fun x => ∃ i, I i ∧ x = a (A (b, i)), by fun_prop⟩
      (hI.image (f := fun i => a (A (b, i))) (by fun_prop)) (by rintro x ⟨i, _, rfl⟩; exact hH _)
    have e1 : π v = u := S.ext _ _ fun x => by
      rw [h4, hIu]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by rw [hAs, as]⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, by rw [hAs, as]⟩
    have h5 := m.psi_el S (hH b).1 h1 (m.sub _ (m.sh.mem v h1)) (ih I v hI h1 h2 h3)
    rwa [e1, ← as] at h5

/-- **The homogeneous sequence.** -/
theorem Mv.homog (S : Sys e τ f o) (m : Mv e τ f c o H H' π) : ∃ a : Om N → D, Df N a ∧ Function.Injective a ∧ (∀ k, rl e (a k) τ) ∧
    ∀ I I' : Fn N (Om N) Prop, Fnt N I → Fnt N I' → Eqn N I I' → (InC e c a I ↔ InC e c a I') := by
  obtain ⟨a, ha, as, hH, hlt, hfix⟩ := m.seq S
  obtain ⟨ad, had, -, ads, ad0', ads'⟩ := exists_add (N := N)
  have key := m.shift S ha as hH hfix ⟨fun z => ad z.1 z.2, had⟩ ads
  have hinj : Function.Injective a := fun k l h => by
    rcases lt_trichotomy k l with h1 | h1 | h1
    · exact absurd h (hlt k l h1).ne
    · exact h1
    · exact absurd h (hlt l k h1).ne'
  refine ⟨a, ha, hinj, fun k => (hH k).2, ErdosL.homog had ad0' ads ads' (c := InC e c a) (by unfold InC; fun_prop) ?_⟩
  intro b J I hJ hI
  have hJf : Fnt N J := ⟨b, ⟨fun k => k, by fun_prop⟩, fun k hk => ⟨k, hJ k hk, rfl⟩⟩
  have had' : Df N (fun i => ad b i) := had.sec b
  obtain ⟨y, hy, hy'⟩ := S.cod ⟨fun x => ∃ k, J k ∧ x = a k, by fun_prop⟩ (hJf.image ha) (by rintro x ⟨k, _, rfl⟩; exact (hH k).2)
  obtain ⟨u, h1, h2, h3, h4⟩ := m.code S ⟨fun x => ∃ i, I i ∧ x = a (ad b i), by fun_prop⟩
    (hI.image (f := fun i => a (ad b i)) (by fun_prop)) (by rintro x ⟨i, _, rfl⟩; exact hH _)
  have h5 := key b I u hI h1 h2 h3 y hy fun x hx => by
    obtain ⟨k, hk, rfl⟩ := (hy' x).1 hx
    exact hlt k b (hJ k hk)
  have h6 : ∀ x, (rl e x y ∨ rl e x u) ↔ ∃ k, uj ad had J I b k ∧ x = a k := fun x => by
    rw [hy', h3]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨k, Or.inl hk, rfl⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨k, hk | ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
  have h7 : ∀ x, (rl e x y ∨ rl e x (π u)) ↔ ∃ k, uj ad had J I (Om.succ b) k ∧ x = a k := fun x => by
    rw [hy', h4]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨k, Or.inl hk, rfl⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, by rw [ads, as]⟩
    · rintro ⟨k, hk | ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨_, ⟨i, hi, rfl⟩, by rw [ads, as]⟩
  unfold Chi at h5
  simp only [h6, h7] at h5
  exact h5

end
end Interna.ErdosL
