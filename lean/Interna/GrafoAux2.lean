import Interna.Base

/-!
# Words, states and thin sets

A word is a set `w` of pairs (rank, colour) with ranks in `ω` and colours in `K`. The words that occur are finite partial
functions, read from the largest rank to the smallest one; here only the bounds in `Nice` are needed. `Seg w v` says that `w` is
an initial segment of `v`, that is, the part of `v` above some rank. `Ext v d c u` says that the pair `(d, c)` follows after
the initial segment `v` of `u`.

A state is a pair of a word and a natural number `ℓ`; its cone consists of the extensions of the word without ranks below `ℓ`.
Instead of an arithmetical function we use maps `h (r, ·)` with `h (r + 1, ℓ) = h (r, h (r, ℓ) + 1)` in order to express that
there is enough room for `r` further steps.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Grafo

section
variable {N : Type} [SetModel N] {K : Type} [Cod N K]

variable (N K) in
/-- Sets of pairs (rank, colour). -/
abbrev Wd : Type := Fn N (Om N × K) Prop

/-- `w` is an initial segment of `v`. -/
def Seg (w v : Wd N K) : Prop := ∃ m, ∀ d c, w (d, c) ↔ m ≤ d ∧ v (d, c)

/-- The word `u` has the initial segment `v`, followed by the pair `(d, c)`. -/
def Ext (v : Wd N K) (d : Om N) (c : K) (u : Wd N K) : Prop :=
  (∀ e a, v (e, a) ↔ d < e ∧ u (e, a)) ∧ ∀ a, u (d, a) ↔ a = c

/-- The extensions of the word of `s` without ranks below the number of `s`. -/
def Cone (s : Wd N K × Om N) (v : Wd N K) : Prop := Seg s.1 v ∧ ∀ d c, v (d, c) → s.2 ≤ d

/-- The maps that measure the room for the remaining steps. -/
structure Room (h : Om N × Om N → Om N) : Prop where
  df : Df N h
  zero : ∀ l, h (Om.zero, l) = l
  succ : ∀ r l, h (Om.succ r, l) = h (r, Om.succ (h (r, l)))

theorem Seg.refl (w : Wd N K) : Seg w w := ⟨Om.zero, fun _ _ => ⟨fun h => ⟨Om.zero_le _, h⟩, And.right⟩⟩

theorem Seg.trans {u v w : Wd N K} (h : Seg u v) (h' : Seg v w) : Seg u w := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max m k, fun d c => ?_⟩
  rw [hm, hk, max_le_iff, and_assoc]

variable (N) in
/-- The maps `h (r, ·)` exist. -/
theorem exists_room : ∃ h : Om N × Om N → Om N, Room h := by
  obtain ⟨g, hg, g0, gs⟩ := Om.rec_ex' (M := N) (α := Fn N (Om N) (Om N)) ⟨fun l => l, by fun_prop⟩
    (F := fun _ f => ⟨fun l => f (Om.succ (f l)), by fun_prop⟩) (Df.lam (by fun_prop) _)
  exact ⟨fun z => g z.1 z.2, by fun_prop, fun l => by simp only [g0], fun r l => by simp only [gs]⟩

/-! ## Bounded words -/

variable [Small N K]

/-- Each member `v` of `B` has a colour `c` such that no member of `B` continues `v` with colour `c`. -/
def Thin (B : Fn N (Wd N K) Prop) : Prop := ∀ v, B v → ∃ c, ∀ d u, B u → ¬ Ext v d c u

variable [LinearOrder K]

/-- Ranks and colours are bounded. -/
def Nice (w : Wd N K) : Prop := ∃ (m : Om N) (b : K), ∀ d c, w (d, c) → d < m ∧ c < b

/-- The state `s` has room for `r` further steps. -/
def Ready (h : Om N × Om N → Om N) (s : Wd N K × Om N) (r : Om N) : Prop :=
  Nice s.1 ∧ ∀ d c, s.1 (d, c) → h (r, s.2) ≤ d

section
variable {γ : Type} [Cod N γ]

omit [LinearOrder K] in
@[fun_prop] theorem df_seg {f g : γ → Wd N K} (hf : Df N f) (hg : Df N g) : Df N (fun c => Seg (f c) (g c)) := by
  unfold Seg; fun_prop

omit [LinearOrder K] in
@[fun_prop] theorem df_ext {f g : γ → Wd N K} {d : γ → Om N} {k : γ → K} (hf : Df N f) (hd : Df N d) (hk : Df N k)
    (hg : Df N g) : Df N (fun c => Ext (f c) (d c) (k c) (g c)) := by
  unfold Ext; fun_prop

omit [LinearOrder K] in
@[fun_prop] theorem df_cone {f : γ → Wd N K × Om N} {g : γ → Wd N K} (hf : Df N f) (hg : Df N g) :
    Df N (fun c => Cone (f c) (g c)) := by
  unfold Cone; fun_prop

variable [IWO N K]

@[fun_prop] theorem df_nice {f : γ → Wd N K} (hf : Df N f) : Df N (fun c => Nice (f c)) := by
  unfold Nice; fun_prop

@[fun_prop] theorem df_ready {h : Om N × Om N → Om N} (hh : Df N h) {f : γ → Wd N K × Om N} {g : γ → Om N} (hf : Df N f) (hg : Df N g) :
    Df N (fun c => Ready h (f c) (g c)) := by
  unfold Ready; fun_prop

end

namespace Room
variable {h : Om N × Om N → Om N} (H : Room h)
include H

theorem le (r l : Om N) : l ≤ h (r, l) := by
  have := H.df
  refine Om.ind (p := fun r => ∀ l, l ≤ h (r, l)) (by fun_prop) (fun l => (H.zero l).ge) (fun r ih l => ?_) r l
  rw [H.succ]
  exact ((ih l).trans (Om.lt_succ_self _).le).trans (ih _)

omit [Small N K] in
/-- Less room is sufficient for fewer steps. -/
theorem down {s : Wd N K × Om N} {r : Om N} (hs : Ready h s (Om.succ r)) : Ready h s r := by
  refine ⟨hs.1, fun d c hd => ?_⟩
  have h1 := hs.2 d c hd
  rw [H.succ] at h1
  exact ((Om.lt_succ_self _).le.trans (H.le _ _)).trans h1

omit [Small N K] in
theorem mem_cone {s : Wd N K × Om N} {r : Om N} (hs : Ready h s r) : Cone s s.1 :=
  ⟨Seg.refl _, fun d c hd => (H.le _ _).trans (hs.2 d c hd)⟩

/-- Thin sets can be avoided: a state with room for `r + 1` steps has a refinement with room for `r` steps whose cone is
disjoint from a given thin set. -/
theorem avoid {B : Fn N (Wd N K) Prop} (hB : Thin B) (hN : ∀ v, B v → Nice v) (hK : ∀ b : K, ∃ b', b < b') {s : Wd N K × Om N} {r : Om N}
    (hs : Ready h s (Om.succ r)) :
    ∃ s' : Wd N K × Om N, Ready h s' r ∧ (∀ v, Cone s' v → Cone s v) ∧ ∀ v, Cone s' v → ¬ B v := by
  obtain ⟨w, l⟩ := s
  obtain ⟨hw, hr⟩ := hs
  simp only [H.succ] at hr hw
  have hl : l ≤ h (r, l) := H.le _ _
  by_cases hc : ∀ v, Cone (w, Om.succ (h (r, l))) v → ¬ B v
  · exact ⟨(w, Om.succ (h (r, l))), ⟨hw, hr⟩, fun v hv =>
      ⟨hv.1, fun d c hd => (hl.trans (Om.lt_succ_self _).le).trans (hv.2 d c hd)⟩, hc⟩
  push Not at hc
  obtain ⟨y, ⟨hwy, hy⟩, hyB⟩ := hc
  have hwy : Seg w y := hwy
  have hy : ∀ d c, y (d, c) → h (r, l) < d := fun d c hd => Om.succ_le.1 (hy d c hd)
  obtain ⟨c, hc⟩ := hB y hyB
  let y' : Wd N K := ⟨fun z => y z ∨ z = (h (r, l), c), by fun_prop⟩
  have hy' : ∀ d a, y' (d, a) ↔ y (d, a) ∨ d = h (r, l) ∧ a = c := fun d a => by
    change (y (d, a) ∨ (d, a) = (h (r, l), c)) ↔ _
    rw [Prod.mk.injEq]
  have hseg : Seg y y' := by
    refine ⟨Om.succ (h (r, l)), fun d a => ?_⟩
    rw [hy', Om.succ_le]
    constructor
    · exact fun h1 => ⟨hy d a h1, Or.inl h1⟩
    · rintro ⟨h1, h2 | ⟨h2, _⟩⟩
      · exact h2
      · exact (h1.ne' h2).elim
  refine ⟨(y', l), ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨m, b, hb⟩ := hN y hyB
    obtain ⟨b', hb'⟩ := hK (max b c)
    refine ⟨max m (Om.succ (h (r, l))), b', fun d a hd => ?_⟩
    rcases (hy' d a).1 hd with h1 | ⟨rfl, rfl⟩
    · exact ⟨(hb d a h1).1.trans_le (le_max_left _ _), ((hb d a h1).2.trans_le (le_max_left _ _)).trans hb'⟩
    · exact ⟨(Om.lt_succ_self _).trans_le (le_max_right _ _), (le_max_right _ _).trans_lt hb'⟩
  · intro d a hd
    rcases (hy' d a).1 hd with h1 | ⟨h1, _⟩
    · exact (hy d a h1).le
    · exact h1.ge
  · rintro v ⟨h1, h2⟩
    exact ⟨hwy.trans (hseg.trans h1), h2⟩
  · rintro v ⟨⟨m, hm⟩, -⟩ hv
    have hm0 : m ≤ h (r, l) := ((hm _ c).1 ((hy' _ _).2 (Or.inr ⟨rfl, rfl⟩))).1
    refine hc (h (r, l)) v hv ⟨fun e a => ?_, fun a => ?_⟩
    · constructor
      · exact fun h1 => ⟨hy e a h1, ((hm e a).1 ((hy' e a).2 (Or.inl h1))).2⟩
      · rintro ⟨h1, h2⟩
        rcases (hy' e a).1 ((hm e a).2 ⟨hm0.trans h1.le, h2⟩) with h3 | ⟨h3, _⟩
        · exact h3
        · exact (h1.ne' h3).elim
    · constructor
      · intro h1
        rcases (hy' _ a).1 ((hm _ a).2 ⟨hm0, h1⟩) with h2 | ⟨_, h2⟩
        · exact (lt_irrefl _ (hy _ _ h2)).elim
        · exact h2
      · rintro rfl
        exact ((hm _ a).1 ((hy' _ _).2 (Or.inr ⟨rfl, rfl⟩))).2

end Room

end

end Grafo

end Interna
