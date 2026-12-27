import Interna.Arbol
import Interna.Enunciado
import Interna.BajaL

/-!
# Initial segments of the ordinals and sets of pairs in the constructible structure
-/

namespace Interna.Codigo
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
attribute [local instance] modelL

/-- The ordinals less than `m` form a well-ordered set of the constructible structure. -/
theorem iwo_seg {m D : Od N} (hD : ∀ x : Od N, x ε D ↔ x < m) : IWO (Od N) (El D) := by
  obtain ⟨r, hr⟩ := ((cs_lt m).prod (cs_lt m)).ord
  have hr : ∀ x y : Od N, pr x y ε r ↔ x < m ∧ y < m ∧ x < y := fun x y => by
    rw [prL]
    refine (hr _).trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, w, hu, hw, h⟩, u', w', h', h1⟩
      obtain ⟨rfl, rfl⟩ := pA_inj.1 h; obtain ⟨rfl, rfl⟩ := pA_inj.1 h'
      exact ⟨hu, hw, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨x, y, h1, h2, rfl⟩, x, y, rfl, h3⟩
  have hr' : ∀ x y : El D, pr x.1 y.1 ε r ↔ x < y := fun x y =>
    (hr _ _).trans ⟨fun h => h.2.2, fun h => ⟨(hD _).1 x.2, (hD _).1 y.2, h⟩⟩
  refine { le' := ?_, min := fun {p} hp hne => ?_ }
  · have h : Df (Od N) (fun z : El D × El D => ¬ pr z.2.1 z.1.1 ε r) := by fun_prop
    exact h.congrP fun z => by rw [hr', not_lt]
  · obtain ⟨x, hx⟩ := hne
    have hq : Df (Od N) (fun z : Od N => ∃ x : El D, x.1 = z ∧ p x) := by fun_prop
    obtain ⟨_, ⟨z, rfl, hz⟩, h⟩ := Od.least (df_of_dfL hq) ⟨x.1, x, rfl, hx⟩
    exact ⟨z, hz, fun b hb => not_lt.1 fun h' => h b.1 h' ⟨b, rfl, hb⟩⟩

/-- A small well-ordered set of the constructible structure has a strictly increasing map into the ordinals which is definable over that structure. -/
theorem exists_map {V : Type} [Cod (Od N) V] [Small (Od N) V] [LinearOrder V] [IWO (Od N) V] :
    ∃ g : V → Od N, Df (Od N) g ∧ StrictMono g := by
  obtain ⟨f, hf, hf'⟩ := BajaL.exists_od (N := Od N) (T := V)
  exact ⟨fun a => (f a).1, by fun_prop, fun _ _ h => (show EE _ _ from hf' h).lt⟩

/-- In a nonempty well-ordered set without last element there is a sequence without repetitions. -/
theorem emb_om {M W : Type} [SetModel M] [Cod M W] [Small M W] [LinearOrder W] [IWO M W] (hne : Nonempty W) (h : ∀ x : W, ∃ y, x < y) :
    ∃ i : Om M → W, Df M i ∧ Function.Injective i := by
  obtain ⟨x₀⟩ := hne
  obtain ⟨s, hs, _, h1⟩ := dc (M := M) (I := fun _ (_ : W) => True) (R := fun _ (x y : W) => x < y) (x₀ := x₀) (by fun_prop) (by fun_prop) trivial
    fun n x _ => (h x).imp fun y hy => ⟨trivial, hy⟩
  have h2 : ∀ n m, n < m → s n < s m := fun n m hnm => (h1 n).2.trans_le
    (Om.mono_of_succ (r := fun x y : W => x ≤ y) hs (by fun_prop) le_refl le_trans (fun n => (h1 n).2.le) (Om.succ_le.2 hnm))
  refine ⟨s, hs, fun n m e => ?_⟩
  rcases lt_trichotomy n m with h3 | h3 | h3
  · exact ((h2 _ _ h3).ne e).elim
  · exact h3
  · exact ((h2 _ _ h3).ne e.symm).elim

variable (N) in
/-- The least infinite ordinal. The ordinals less than it are the natural numbers of the model. -/
theorem exists_w : ∃ w : Od N, Ctb N (fun z : Od N => z ≤ w) ∧ Emb N (Om N) {z : Od N // z < w} ∧ (∃ z, z < w) ∧ ∀ x, x < w → ∃ y, x < y ∧ y < w := by
  have h1 : ∀ n : Om N, ∀ z, z ε n.1 → z ε omega N := by
    refine Om.ind (p := fun n => ∀ z, z ε n.1 → z ε omega N) (by fun_prop) (fun z hz => (not_mem_emp z hz).elim) fun n ih z hz => ?_
    rcases mem_suc.1 hz with hz | rfl
    · exact ih z hz
    · exact n.2
  have h2 : ∀ n : Om N, ∀ z, z ε n.1 → ∀ u, u ε z → u ε n.1 := fun n z hz u hu =>
    Om.lt_trans' (k := ⟨u, h1 ⟨z, h1 n z hz⟩ u hu⟩) (m := ⟨z, h1 n z hz⟩) (n := n) hu hz
  let w : Od N := ⟨omega N, fun y hy => h1 ⟨y, hy⟩, fun y hy => h2 ⟨y, hy⟩⟩
  let o : Om N → Od N := fun n => ⟨n.1, w.2.mem n.2⟩
  have ho : Df N o := by fun_prop
  have hw : ∀ n, o n < w := fun n => n.2
  refine ⟨w, ?_, ⟨fun n => ⟨o n, hw n⟩, by fun_prop, fun a b h => ?_⟩, ⟨o Om.zero, hw _⟩, fun x hx => ?_⟩
  · refine (((Ctb.om fun _ => True).image ho).union (Ctb.single w)).mono fun z hz => ?_
    rcases le_iff_lt_or_eq.1 hz with hz | hz
    · exact Or.inl ⟨⟨z.1, hz⟩, trivial, rfl⟩
    · exact Or.inr hz
  · exact Subtype.ext (congrArg (fun z : {z : Od N // z < w} => z.1.1) h)
  · exact ⟨o (Om.succ ⟨x.1, hx⟩), Om.lt_succ_self (⟨x.1, hx⟩ : Om N), hw _⟩

/-! ## Pairs and triples below a level -/

theorem dos_iff {y d c R : Od N} (hR : R < y) (hd : d < y) (hc : c < y) : Dos (fun z => z < y) EE d c R ↔ EE (pA d c) R := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact (prU_iff hp hd hc).1 h1 ▸ h2
  · intro h
    exact ⟨_, h.lt.trans hR, (prU_iff (h.lt.trans hR) hd hc).2 rfl, h⟩

theorem tri_iff {y x c d R : Od N} (hR : R < y) (hx : x < y) (hc : c < y) (hd : d < y) :
    Tri (fun z => z < y) EE x c d R ↔ EE (pA (pA x c) d) R := by
  constructor
  · rintro ⟨q, hq, p, hp, h1, h2, h3⟩
    obtain rfl := (prU_iff hq hx hc).1 h1
    exact (prU_iff hp hq hd).1 h2 ▸ h3
  · intro h
    have hp := h.lt.trans hR
    have hq := (lt_pA_left (pA x c) d).trans hp
    exact ⟨_, hq, _, hp, (prU_iff hq hx hc).2 rfl, (prU_iff hp hq hd).2 rfl, h⟩

end

end Interna.Codigo
