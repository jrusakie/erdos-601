import Interna.GrafoAux
import Interna.GrafoAux3

/-!
# From finite set mappings to rayless graphs

Each vertex `x` receives a word `w x`. The elements of `F x` are read as rules, which transform states. They are applied in the
order of their bounds `β i`, and each application consumes one unit of the room of the state. Each thin set `B` of words is
avoided by the words of all `x` with `i ∈ F x`, for some `i` that depends on `B` only (`exists_words`). The vertex `x` is below `y`
if `w x`, followed by a pair whose colour is the colour of `x`, is an initial segment of `w y`. This is a normal order, and
the words of an independent set of its comparability graph form a thin set.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Grafo

section
variable {N : Type} [SetModel N] {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  (h : Om N × Om N → Om N) (st : K → Wd N K × Om N) (β : K → K) (R : K × K × Om N × K → Prop) (ξ₀ : K)

/-- The rule `i` proposes the state `ξ'` at the state `ξ` if `r` steps are left afterwards, and this state is admissible. -/
def Legal (i ξ : K) (r : Om N) (ξ' : K) : Prop :=
  R (i, ξ, r, ξ') ∧ ξ' < β i ∧ Ready h (st ξ') r ∧ ∀ v, Cone (st ξ') v → Cone (st ξ) v

/-- The rule `i` can always be applied below its bound, and it leads to states whose cones are disjoint from `B`. -/
def Kills (i : K) (B : Fn N (Wd N K) Prop) : Prop :=
  ξ₀ < β i ∧ ∀ ξ, ξ < β i → ∀ r, Ready h (st ξ) (Om.succ r) → (∃ ξ', Legal h st β R i ξ r ξ') ∧
    ∀ ξ', Legal h st β R i ξ r ξ' → ∀ v, Cone (st ξ') v → ¬ B v

variable {h st β R ξ₀}

section
variable {γ : Type} [Cod N γ]

@[fun_prop] theorem df_legal (hh : Df N h) (hst : Df N st) (hβ : Df N β) (hR : Df N R) {i ξ ξ' : γ → K} {r : γ → Om N}
    (hi : Df N i) (hξ : Df N ξ) (hr : Df N r) (hξ' : Df N ξ') : Df N (fun c => Legal h st β R (i c) (ξ c) (r c) (ξ' c)) := by
  unfold Legal; fun_prop

@[fun_prop] theorem df_kills (hh : Df N h) (hst : Df N st) (hβ : Df N β) (hR : Df N R) {i : γ → K}
    {B : γ → Fn N (Wd N K) Prop} (hi : Df N i) (hB : Df N B) : Df N (fun c => Kills h st β R ξ₀ (i c) (B c)) := by
  unfold Kills; fun_prop

end

/-- After all rules of a finite set `F` we have a state whose cone is disjoint from the sets that are killed by the
members of `F`. -/
theorem run (hh : Room h) (hst : Df N st) (hβ : Df N β) (hR : Df N R) (h0 : ∀ r, Ready h (st ξ₀) r)
    (F : Fn N K Prop) (hF : Fnt N F) : ∀ r, ∃ ξ, Ready h (st ξ) r ∧
      (∀ i, F i → ∀ B, Kills h st β R ξ₀ i B → ∀ v, Cone (st ξ) v → ¬ B v) ∧
      ∀ c, ξ₀ < c → (∀ i, F i → β i ≤ c) → ξ < c := by
  have hhd := hh.df
  refine fnt_ind_max hβ (Q := fun F => ∀ r, ∃ ξ, Ready h (st ξ) r ∧
      (∀ i, F i → ∀ B, Kills h st β R ξ₀ i B → ∀ v, Cone (st ξ) v → ¬ B v) ∧
      ∀ c, ξ₀ < c → (∀ i, F i → β i ≤ c) → ξ < c) (by fun_prop) ?_ ?_ F hF
  · exact fun s hs r => ⟨ξ₀, h0 r, fun i hi => (hs i hi).elim, fun c hc _ => hc⟩
  · intro s t i hi hmax ht ih r
    obtain ⟨ξ, h1, h2, h3⟩ := ih (Om.succ r)
    have h3' : ∀ c, ξ₀ < c → (∀ i, s i → β i ≤ c) → ξ < c := fun c hc hsc => h3 c hc fun j hj => hsc j ((ht j).1 hj).1
    by_cases hl : ξ < β i ∧ ∃ ξ', Legal h st β R i ξ r ξ'
    · obtain ⟨hξ, ξ', hl⟩ := hl
      refine ⟨ξ', hl.2.2.1, fun j hj B hB v hv => ?_, fun c _ hsc => hl.2.1.trans_le (hsc i hi)⟩
      by_cases e : j = i
      · subst e
        exact (hB.2 ξ hξ r h1).2 ξ' hl v hv
      · exact h2 j ((ht j).2 ⟨hj, e⟩) B hB v (hl.2.2.2 v hv)
    · refine ⟨ξ, hh.down h1, fun j hj B hB v hv => ?_, h3'⟩
      by_cases e : j = i
      · subst e
        have hξ := h3 (β j) hB.1 fun k hk => hmax k ((ht k).1 hk).1
        exact (hl ⟨hξ, (hB.2 ξ hξ r h1).1⟩).elim
      · exact h2 j ((ht j).2 ⟨hj, e⟩) B hB v hv

variable {V : Type} [Cod N V] [Small N V] {T : Type} [Cod N T] [Small N T]

/-- The words of the vertices: for each thin set `B` of bounded words there is `i` such that the words of the points `x` with
`i ∈ F x` do not belong to `B`. -/
theorem exists_words (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) (F : Fn N (V × K) Prop)
    (hF : ∀ v, Fnt N (fun i => F (v, i))) :
    ∃ w : V → Wd N K, Df N w ∧ (∀ v, Nice (w v)) ∧
      ∀ B : Fn N (Wd N K) Prop, Thin B → (∀ v, B v → Nice v) → ∃ i, ∀ x, F (x, i) → ¬ B (w x) := by
  obtain ⟨h, hh⟩ := exists_room N
  obtain ⟨st, hst, hst'⟩ := exists_states hK hpow
  have hn0 : Nice (⟨fun _ => False, by fun_prop⟩ : Wd N K) := ⟨Om.zero, hK.ne.some, fun _ _ h => h.elim⟩
  obtain ⟨ξ₀, hξ₀⟩ := hst' (⟨fun _ => False, by fun_prop⟩, Om.zero) hn0
  have h0 : ∀ r, Ready h (st ξ₀) r := fun r => by
    rw [hξ₀]; exact ⟨hn0, fun _ _ h => h.elim⟩
  obtain ⟨β, R, hβ, hR, hrules⟩ := exists_rules hK hpow ξ₀
  have hhd := hh.df
  obtain ⟨x, hx, hx'⟩ := choice (M := N) (α := V) (β := K)
    (R := fun v ξ => Ready h (st ξ) Om.zero ∧ ∀ i, F (v, i) → ∀ B, Kills h st β R ξ₀ i B → ∀ u, Cone (st ξ) u → ¬ B u)
    (by fun_prop) fun v => by
      obtain ⟨ξ, h1, h2, _⟩ := run hh hst hβ hR h0 ⟨fun i => F (v, i), by fun_prop⟩ (hF v) Om.zero
      exact ⟨ξ, h1, h2⟩
  refine ⟨fun v => (st (x v)).1, by fun_prop, fun v => (hx' v).1.1, fun B hB hBn => ?_⟩
  -- the refinement map for `B`
  obtain ⟨g, hg, hg'⟩ := choice (M := N) (α := K × Om N) (β := K)
    (R := fun z ξ' => Ready h (st z.1) (Om.succ z.2) → Ready h (st ξ') z.2 ∧ (∀ v, Cone (st ξ') v → Cone (st z.1) v) ∧
      ∀ v, Cone (st ξ') v → ¬ B v) (by fun_prop) (by
      rintro ⟨ξ, r⟩
      by_cases hr : Ready h (st ξ) (Om.succ r)
      · obtain ⟨s', h1, h2, h3⟩ := hh.avoid hB hBn (reg_gt hK) hr
        obtain ⟨ξ', rfl⟩ := hst' s' h1.1
        exact ⟨ξ', fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨ξ₀, fun h => (hr h).elim⟩)
  obtain ⟨i, hi, hi'⟩ := hrules ⟨g, hg⟩
  have hk : Kills h st β R ξ₀ i B := by
    refine ⟨hi, fun ξ hξ r hr => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hg' (ξ, r) hr
    obtain ⟨h4, h5⟩ := hi' ξ hξ r
    exact ⟨⟨_, (h5 _).2 rfl, h4, h1, h2⟩, fun ξ' hl => by rw [(h5 ξ').1 hl.1]; exact h3⟩
  exact ⟨i, fun v hv => (hx' v).2 i hv B hk _ (hh.mem_cone (hx' v).1)⟩

/-- The order: `x` is below `y` if the word of `x`, followed by a pair with the colour of `x`, is an initial segment of the word
of `y`. -/
def below (w : V → Wd N K) (c : V → K) (hw : Df N w) (hc : Df N c) : Fn N (V × V) Prop :=
  ⟨fun z => ∃ d, Ext (w z.1) d (c z.1) (w z.2), by fun_prop⟩

omit [IWO N K] [Small N V] in
/-- If the words are bounded and different points have different colours, then this is a normal order. -/
theorem no_below {w : V → Wd N K} {c : V → K} (hw : Df N w) (hc : Df N c) (hwn : ∀ v, Nice (w v))
    (hci : Function.Injective c) : NO (below w c hw hc) := by
  -- two points below a third one
  have key : ∀ {a b z d d'}, Ext (w a) d (c a) (w z) → Ext (w b) d' (c b) (w z) → d' < d → Ext (w a) d (c a) (w b) := by
    intro a b z d d' h1 h2 hd
    refine ⟨fun e x => ?_, fun x => ?_⟩
    · rw [h1.1, h2.1]
      exact ⟨fun h => ⟨h.1, hd.trans h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    · rw [h2.1, h1.2]
      exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  have same : ∀ {a b z d}, Ext (w a) d (c a) (w z) → Ext (w b) d (c b) (w z) → a = b := fun {a b z d} h1 h2 =>
    hci ((h2.2 _).1 ((h1.2 _).2 rfl))
  -- the ranks decrease
  have last : ∀ {a b z d d'}, Ext (w a) d (c a) (w b) → Ext (w b) d' (c b) (w z) → d' < d := fun h1 h2 =>
    ((h2.1 _ _).1 ((h1.2 _).2 rfl)).1
  exact {
    irrefl := by
      rintro a ⟨d, h1, h2⟩
      exact lt_irrefl d ((h1 d (c a)).1 ((h2 _).2 rfl)).1
    trans := by
      rintro a b z ⟨d, h1⟩ ⟨d', h2⟩
      have hd := last h1 h2
      refine ⟨d, fun e x => ?_, fun x => ?_⟩
      · rw [h1.1, h2.1]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd.trans h.1, h.2⟩⟩
      · rw [← h1.2 x, h2.1]
        exact ⟨fun h => ⟨hd, h⟩, fun h => h.2⟩
    fin := by
      intro a
      obtain ⟨m, b, hb⟩ := hwn a
      obtain ⟨f, hf, hf'⟩ := choice (M := N) (α := Om N) (β := V)
        (R := fun d x => (∃ y, Ext (w y) d (c y) (w a)) → Ext (w x) d (c x) (w a)) (by fun_prop) (by
          intro d
          by_cases h : ∃ y, Ext (w y) d (c y) (w a)
          · exact h.imp fun y hy _ => hy
          · exact ⟨a, fun h' => (h h').elim⟩)
      refine ⟨m, ⟨f, hf⟩, ?_⟩
      rintro x ⟨d, hd⟩
      exact ⟨d, (hb d (c x) ((hd.2 _).2 rfl)).1, same (hf' d ⟨x, hd⟩) hd⟩
    chain := by
      rintro z a b ⟨d, h1⟩ ⟨d', h2⟩
      rcases lt_trichotomy d d' with hd | rfl | hd
      · exact Or.inr (Or.inr ⟨d', key h2 h1 hd⟩)
      · exact Or.inl (same h1 h2)
      · exact Or.inr (Or.inl ⟨d, key h1 h2 hd⟩)
    wf := by
      rintro ⟨f, hf⟩
      obtain ⟨d, ⟨n, hd⟩, hd'⟩ := (inferInstance : IWO N (Om N)).min
        (p := fun d => ∃ n, Ext (w (f n)) d (c (f n)) (w (f (Om.succ n)))) (by fun_prop)
        ((hf Om.zero).imp fun d hd => ⟨Om.zero, hd⟩)
      obtain ⟨d', h'⟩ := hf (Om.succ n)
      exact absurd (hd' d' ⟨_, h'⟩) (not_le.2 (last hd h')) }

end

end Grafo

section
variable {N : Type} [SetModel N] {V : Type} [Cod N V] [Small N V] [LinearOrder V] [IWO N V]
  {K : Type} [Cod N K] [Small N K] [LinearOrder K] [IWO N K]
  {T : Type} [Cod N T] [Small N T]

/-- If `K` is the successor cardinal of `T` and `2 ^ T` is at most `K`, then for each assignment of finite subsets `F (x, ·)` of `K` to the
elements of a set `V` of size at most `K` there is a graph without infinite paths on `V` such that for each independent set `A`
some `i ∈ K` is omitted by all `F (x, ·)`, `x ∈ A`. -/
theorem exists_graph (hK : Reg N T K) (hpow : Emb N (Fn N T Prop) K) (hV : Emb N V K) (F : Fn N (V × K) Prop)
    (hF : ∀ v, Fnt N (fun i => F (v, i))) :
    ∃ g : Fn N (V × V) Prop, (∀ a b, g (a, b) → g (b, a)) ∧ RayFree g ∧
      ∀ A : Fn N V Prop, (∀ a b, A a → A b → a ≠ b → ¬ g (a, b)) → ∃ i, ∀ a, A a → ¬ F (a, i) := by
  obtain ⟨c, hc, hci⟩ := hV
  obtain ⟨w, hw, hwn, hav⟩ := Grafo.exists_words hK hpow F hF
  have hr := Grafo.no_below hw hc hwn hci
  refine ⟨⟨fun z => Grafo.below w c hw hc z ∨ Grafo.below w c hw hc (z.2, z.1), by fun_prop⟩, fun a b h => Or.symm h,
    hr.rayFree fun a b h => h, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := hav ⟨fun v => ∃ x, A x ∧ v = w x, by fun_prop⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨c x, ?_⟩
    rintro d _ ⟨y, hy, rfl⟩ hd
    have h1 : Grafo.below w c hw hc (x, y) := ⟨d, hd⟩
    exact hA x y hx hy (fun e => hr.irrefl y (by rwa [e] at h1)) (Or.inl h1)) (by
    rintro _ ⟨x, _, rfl⟩
    exact hwn x)
  exact ⟨i, fun a ha hFa => hi a hFa ⟨a, ha, rfl⟩⟩

end

end Interna
