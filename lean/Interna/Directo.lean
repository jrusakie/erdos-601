import Interna.Casco
import Interna.DirectoAux2

/-!
# The limit of a directed system of levels

The pairs `(i, t)` with `t < e i` form a weak order without infinite descending sequences. Its rank function gives the maps `u i`. The relation of the
constructible hierarchy is preserved by the maps `u i`: this follows by induction on the larger argument, because the truth of the formula of the rule is
preserved in the limit by the criterion of Tarski and Vaught.
-/

namespace Interna
open Puente OAI.PartitionConsistency

/-- **Direct limits.** Let `T` be the successor cardinal of `B`. A directed system of levels, with bounded levels and at most `B` indices, has a limit
in `T`. -/
theorem exists_lmt {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
    {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) (hk : k ≤ m) {B : Type} [Cod N B] [Small N B] (hT : Reg N B T)
    {I : Type} [Cod N I] [Small N I] {le : I → I → Prop} {e : I → T} {s : I × I → T → T} (hS : Sis N E Λ m k le e s) (hI : Emb N I B)
    {b : T} (hb : ∀ i, e i ≤ b) : ∃ (ξ' : T) (u : I → T → T), Lmt N E Λ m k le e s ξ' u := by
  classical
  have hed := hS.de
  have hE := h.jer.df
  have hF : Fact (Df N (fun z : I × T => z.2 < e z.1)) := ⟨by fun_prop⟩
  obtain ⟨f, ξ, hf, hr, hξ, hsur⟩ := (Directo.weak_br hS).exists_rank hT (Directo.emb_pairs hT hI hb)
  let u : I → T → T := fun i x => if hx : x < e i then f ⟨(i, x), hx⟩ else b
  have uf : ∀ i x (hx : x < e i), u i x = f ⟨(i, x), hx⟩ := fun i x hx => by simp only [u]; rw [dite_eq_left hx]
  have hu : Df N (fun z : I × T => u z.1 z.2) := by
    refine Df.of_unique (p := fun z y => (∃ d : {z : I × T // z.2 < e z.1}, d.1 = z ∧ y = f d) ∨ (¬ z.2 < e z.1 ∧ y = b)) (by fun_prop) ?_
    rintro ⟨i, x⟩ y
    by_cases hx : x < e i
    · rw [uf i x hx]
      constructor
      · rintro (⟨d, h1, rfl⟩ | ⟨h1, _⟩)
        · rw [show d = ⟨(i, x), hx⟩ from Subtype.ext h1]
        · exact (h1 hx).elim
      · rintro rfl; exact Or.inl ⟨⟨(i, x), hx⟩, rfl, rfl⟩
    · have : u i x = b := by simp only [u]; rw [dite_eq_right hx]
      rw [this]
      constructor
      · rintro (⟨d, h1, _⟩ | ⟨_, h1⟩)
        · refine (hx ?_).elim
          have h2 := d.2
          rw [h1] at h2; exact h2
        · exact h1
      · exact fun h1 => Or.inr ⟨hx, h1⟩
  -- comparison of values at a common index
  have ulr : ∀ {i i' j x x'}, le i j → le i' j → x < e i → x' < e i' → (u i x < u i' x' ↔ s (i, j) x < s (i', j) x') := by
    intro i i' j x x' h1 h2 hx hx'
    rw [uf i x hx, uf i' x' hx', ← hr]
    exact Directo.br_iff hS (d := (i, x)) (d' := (i', x')) hx hx' h1 h2
  have uinto : ∀ i x, x < e i → u i x < ξ := fun i x hx => by rw [uf i x hx]; exact hξ _
  have ulti : ∀ i x y, x < e i → y < e i → (x < y ↔ u i x < u i y) := fun i x y hx hy =>
    (Directo.mono_iff hS (hS.refl i) hx hy).trans (ulr (hS.refl i) (hS.refl i) hx hy).symm
  have ucoh : ∀ i i', le i i' → ∀ x, x < e i → u i' (s (i, i') x) = u i x := by
    intro i i' hii x hx
    have h1 := hS.into _ _ hii _ hx
    have h2 : s (i', i') (s (i, i') x) = s (i, i') x := hS.coh _ _ _ hii (hS.refl i') x hx
    refine le_antisymm (not_lt.1 fun h3 => ?_) (not_lt.1 fun h3 => ?_)
    · have := (ulr hii (hS.refl i') hx h1).1 h3
      rw [h2] at this; exact lt_irrefl _ this
    · have := (ulr (hS.refl i') hii h1 hx).1 h3
      rw [h2] at this; exact lt_irrefl _ this
  have usur : ∀ w, w < ξ → ∃ i x, x < e i ∧ u i x = w := fun w hw => by
    obtain ⟨⟨⟨i, x⟩, hx⟩, rfl⟩ := hsur w hw
    exact ⟨i, x, hx, uf i x hx⟩
  -- truth at a level less than the limit, if the relation is preserved below this level
  have A : ∀ i y, y < e i → (∀ j x x', x < e j → x' < e j → u j x' < u i y → (E x x' ↔ E (u j x) (u j x'))) →
      ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ v : Tp T n, v.In (fun z => z < y) → (Sl E y v φ ↔ Sl E (u i y) (v.map (u i)) φ) := by
    intro i y hy hrel n φ hφ v hv
    have hyj : ∀ j, le i j → s (i, j) y < e j := fun j hj => hS.into _ _ hj _ hy
    have e0 : s (i, i) y = y := Directo.s_self hS hy
    have key := Directo.tarski (E := E) (Ψ := Λ m) (le := le) (s := s) (P := fun j => le i j) (ℓ := fun j => s (i, j) y) (L := u i y) (u := u)
      (fun j hj x hx => by
        rw [← ucoh i j hj y hy]
        exact (ulti j _ _ (hx.trans (hyj j hj)) (hyj j hj)).1 hx)
      (fun j hj w hw => by
        obtain ⟨l, x, hx, rfl⟩ := usur w (hw.trans (uinto i y hy))
        obtain ⟨p, hjp, hlp⟩ := hS.dir j l
        have hip := hS.trans _ _ _ hj hjp
        exact ⟨p, hip, hjp, s (l, p) x, (ulr hlp hip hx hy).1 hw, ucoh l p hlp x hx⟩)
      (fun j l hj hl hjl x hx => by
        have hxe := hx.trans (hyj j hj)
        refine ⟨?_, ucoh j l hjl x hxe⟩
        have h1 := hS.lt _ _ hjl _ _ hx (hyj j hj)
        rwa [hS.coh _ _ _ hj hjl y hy] at h1)
      (fun j l hj hl hjl n φ hφ v hv => by
        have h1 := hS.sat _ _ hjl φ hφ _ (hyj j hj) v hv
        rwa [hS.coh _ _ _ hj hjl y hy] at h1)
      (fun j hj x x' h1 h2 => (ulti j _ _ (h1.trans (h2.trans (hyj j hj))) (h2.trans (hyj j hj))).1 h1)
      (fun j hj x x' h1 h2 => by
        refine hrel j x x' (h1.trans (hyj j hj)) (h2.trans (hyj j hj)) ?_
        rw [← ucoh i j hj y hy]
        exact (ulti j _ _ (h2.trans (hyj j hj)) (hyj j hj)).1 h2)
      φ hφ i (hS.refl i) v
    simp only [e0] at key
    exact key hv
  -- the maps preserve the relation
  obtain ⟨φ, hφ, hφ'⟩ := h.rul
  have rel : ∀ x y, E x y ↔ x < y ∧ Sl E y (n := 1) ((), x) φ := fun x y =>
    (h.jer.spec x y).trans (and_congr_right fun _ => hφ T _ _ _ x)
  have R : ∀ w, ∀ i x y, x < e i → y < e i → u i y = w → (E x y ↔ E (u i x) (u i y)) := by
    refine IWO.ind (M := N) (p := fun w => ∀ i x y, x < e i → y < e i → u i y = w → (E x y ↔ E (u i x) (u i y))) ?_ ?_
    · have h1 : Df N (fun z : ((T × I) × T) × T => u z.1.1.2 z.1.2) :=
        hu.comp (f := fun z : ((T × I) × T) × T => (z.1.1.2, z.1.2)) (by fun_prop)
      have h2 : Df N (fun z : ((T × I) × T) × T => u z.1.1.2 z.2) :=
        hu.comp (f := fun z : ((T × I) × T) × T => (z.1.1.2, z.2)) (by fun_prop)
      have h3 : Df N (fun z : ((T × I) × T) × T => E z.1.2 z.2) :=
        hE.comp (f := fun z : ((T × I) × T) × T => (z.1.2, z.2)) (by fun_prop)
      have h4 : Df N (fun z : ((T × I) × T) × T => E (u z.1.1.2 z.1.2) (u z.1.1.2 z.2)) :=
        hE.comp (f := fun z : ((T × I) × T) × T => (u z.1.1.2 z.1.2, u z.1.1.2 z.2)) (by fun_prop)
      fun_prop
    · rintro w ih i x y hx hy rfl
      rw [rel x y, rel (u i x) (u i y), ← ulti i x y hx hy]
      refine and_congr_right fun hxy => ?_
      exact A i y hy (fun j x₁ x₂ h1 h2 h3 => ih _ h3 j x₁ x₂ h1 h2 rfl) φ hφ' ((), x) ⟨trivial, hxy⟩
  refine ⟨ξ, u, hu, uinto, fun i x y hxy hy => (ulti i x y (hxy.trans hy) hy).1 hxy, ucoh, usur, fun i n φ hφ y hy v hv => ?_, fun i n φ hφ v hv => ?_⟩
  · exact A i y hy (fun j x₁ x₂ h1 h2 _ => R _ j x₁ x₂ h1 h2 rfl) φ hφ v hv
  · exact Directo.tarski (E := E) (Ψ := Λ k) (le := le) (s := s) (P := fun _ => True) (ℓ := e) (L := ξ) (u := u)
      (fun j _ x hx => uinto j x hx)
      (fun j _ w hw => by
        obtain ⟨l, x, hx, rfl⟩ := usur w hw
        obtain ⟨p, hjp, hlp⟩ := hS.dir j l
        exact ⟨p, trivial, hjp, s (l, p) x, hS.into _ _ hlp _ hx, ucoh l p hlp x hx⟩)
      (fun j l _ _ hjl x hx => ⟨hS.into _ _ hjl _ hx, ucoh j l hjl x hx⟩)
      (fun j l _ _ hjl n φ hφ v hv => hS.top _ _ hjl φ hφ v hv)
      (fun j _ x y h1 h2 => (ulti j x y (h1.trans h2) h2).1 h1)
      (fun j _ x y h1 h2 => R _ j x y h1 h2 rfl) φ hφ i trivial v hv

end Interna
