import Interna.Sistema
import Interna.Directo
import Interna.LevantaAux

/-!
# Lifting a captured embedding
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m k : ℕ}
  {co : Fn N T Prop → T → T} (h : Mar N E Λ m co)

/-- The limit map of the hull with index `i` is the identity on the elements less than `j δ`, where `δ` is the bound of the index. -/
theorem Levanta.u_id {τ ξ ξ' : T} {j : T → T} {s : Ix N τ ξ × Ix N τ ξ → T → T} (hs : Sst h k τ ξ j s) {u : Ix N τ ξ → T → T}
    (hu : Lmt N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s ξ' u) (i : Ix N τ ξ) (t : T) :
    t < j i.1.1 → t < j (co (h.hi k i) ξ) → u i t = t := by
  have hud : Df N (u i) := hu.df.sec i
  refine IWO.ind (M := N) (p := fun t => t < j i.1.1 → t < j (co (h.hi k i) ξ) → u i t = t) (by fun_prop) (fun t ih h1 h2 => ?_) t
  refine le_antisymm (not_lt.1 fun hw => ?_) (not_lt.1 fun hw => ?_)
  · -- `t` would be a value of the limit map at an element less than `t`
    obtain ⟨i', t', ht', e⟩ := hu.sur t (hw.trans (hu.into i t h2))
    obtain ⟨i'', hi, hi'⟩ := hs.dir i i'
    have a1 : s (i, i'') t = t := hs.ini i i'' hi t h1 h2
    have a2 : u i'' (s (i', i'') t') = t := (hu.coh i' i'' hi' t' ht').trans e
    have a3 : s (i', i'') t' < j (co (h.hi k i'') ξ) := hs.into i' i'' hi' t' ht'
    have a4 : u i'' (s (i, i'') t) = u i t := hu.coh i i'' hi t h2
    rw [a1] at a4
    generalize s (i', i'') t' = w at a2 a3
    have a5 : w < t := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e1 | e1
      · rw [← e1, a4] at a2; exact hw.ne a2.symm
      · have := hu.lt i'' _ _ e1 a3
        rw [a2, a4] at this
        exact lt_asymm this hw
    have a6 : u i'' (s (i, i'') w) = u i w := hu.coh i i'' hi w (a5.trans h2)
    rw [hs.ini i i'' hi w (a5.trans h1) (a5.trans h2), a2, ih w a5 (a5.trans h1) (a5.trans h2)] at a6
    exact a5.ne a6.symm
  · have := hu.lt i _ _ hw h2
    rw [ih _ hw (hw.trans h1) (hw.trans h2)] at this
    exact lt_irrefl _ this

/-- The map of the level `ξ` that is given by the limit of the captured hulls. -/
theorem lev_of_lmt (hk : k ≤ m) {θ τ ξ ξ' : T} {j : T → T} (hj : Cap h θ τ j) (hne : ∃ x, x < τ) (hτ : τ ≤ ξ) (hC : Chi h k τ ξ)
    {s : Ix N τ ξ × Ix N τ ξ → T → T} (hs : Sst h k τ ξ j s) {u : Ix N τ ξ → T → T}
    (hu : Lmt N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s ξ' u) :
    ∃ J : T → T, Lev h k τ ξ ξ' j J u := by
  -- the elements of a hull, its order type and the captured order type
  have cl : ∀ (i : Ix N τ ξ) x, h.hi k i x → co (h.hi k i) x < co (h.hi k i) ξ := fun i x hx => h.col.lt _ _ _ hx (Levanta.hi_lt h i hx)
  have el : ∀ (i : Ix N τ ξ) x, h.hi k i x → j (co (h.hi k i) x) < j (co (h.hi k i) ξ) := fun i x hx => hj.lt _ _ (cl i x hx) (hC i)
  have dir : ∀ i i' : Ix N τ ξ, ∃ i'', Ix.le i i'' ∧ Ix.le i' i'' := hs.dir
  have up : ∀ (i i' : Ix N τ ξ) x, Ix.le i i' → h.hi k i x → u i (j (co (h.hi k i) x)) = u i' (j (co (h.hi k i') x)) := fun i i' x hi hx => by
    have h1 : u i' (s (i, i') (j (co (h.hi k i) x))) = u i (j (co (h.hi k i) x)) := hu.coh i i' hi _ (el i x hx)
    rw [← h1, hs.inc i i' hi x hx]
  -- an index for each element
  obtain ⟨x₀, h0⟩ := id hne
  obtain ⟨i₀, _⟩ := Levanta.hi_ex h (k := k) hne (h0.trans_le hτ)
  obtain ⟨G, hG, hG'⟩ : ∃ G : Ix N τ ξ → Fn N T Prop, Df N G ∧ ∀ i, G i = h.hi k i := ⟨_, Levanta.df_hi h k τ ξ, fun _ => rfl⟩
  obtain ⟨σ, hσ, hσ'⟩ := choice (M := N) (α := T) (β := Ix N τ ξ) (R := fun x i => x < ξ → G i x) (by fun_prop) fun x => by
    by_cases hx : x < ξ
    · obtain ⟨i, hi⟩ := Levanta.hi_ex h (k := k) hne hx
      exact ⟨i, fun _ => by rw [hG']; exact hi⟩
    · exact ⟨i₀, fun h => (hx h).elim⟩
  have hjd := hj.df
  have hcd : Df N (fun x => co (G (σ x)) x) := h.col.df.comp (f := fun x => (G (σ x), x)) (by fun_prop)
  obtain ⟨J, hJd, hJ⟩ : ∃ J : T → T, Df N J ∧ ∀ x, J x = u (σ x) (j (co (h.hi k (σ x)) x)) :=
    ⟨fun x => u (σ x) (j (co (G (σ x)) x)), hu.df.comp (f := fun x => (σ x, j (co (G (σ x)) x))) (hσ.pair (hjd.comp hcd)),
      fun x => by beta_reduce; rw [hG']⟩
  have raw : ∀ (i : Ix N τ ξ) x, h.hi k i x → J x = u i (j (co (h.hi k i) x)) := fun i x hx => by
    have h1 : h.hi k (σ x) x := by rw [← hG']; exact hσ' x (Levanta.hi_lt h i hx)
    obtain ⟨i', h2, h3⟩ := dir (σ x) i
    rw [hJ, up _ _ x h2 h1, up _ _ x h3 hx]
  have rawt : ∀ {n : ℕ} (i : Ix N τ ξ) (v : Tp T n), v.In (h.hi k i) → v.map J = ((v.map (co (h.hi k i))).map j).map (u i) := fun i v hv => by
    rw [Levanta.map_map, Levanta.map_map]
    exact Levanta.map_congr (fun x hx => raw i x hx) v hv
  have lt : ∀ x y, x < y → y < ξ → J x < J y := fun x y hxy hy => by
    obtain ⟨i, hi⟩ := Levanta.hi_tp h (k := k) hne dir (n := 2) (v := (((), x), y)) ⟨⟨trivial, hxy.trans hy⟩, hy⟩
    have hx : h.hi k i x := hi.1.2
    have hy' : h.hi k i y := hi.2
    rw [raw i x hx, raw i y hy']
    exact hu.lt i _ _ (hj.lt _ _ (h.col.lt _ _ _ hx hxy) ((cl i y hy').trans (hC i))) (el i y hy')
  have into : ∀ x, x < ξ → J x < ξ' := fun x hx => by
    obtain ⟨i, hi⟩ := Levanta.hi_ex h (k := k) hne hx
    rw [raw i x hi]
    exact hu.into i _ (el i x hi)
  -- the images of a tuple below `y`
  have b1 : ∀ {n : ℕ} (i : Ix N τ ξ) (v : Tp T n) (y : T), v.In (h.hi k i) → v.In (fun z => z < y) →
      (v.map (co (h.hi k i))).In (fun z => z < co (h.hi k i) y) := fun i v y hv hvy =>
    Levanta.map_in (f := co (h.hi k i)) (U := fun x => h.hi k i x ∧ x < y) (U' := fun z => z < co (h.hi k i) y)
      (fun x hx => h.col.lt _ x y hx.1 hx.2) (Levanta.in_and hv hvy)
  have b2 : ∀ {n : ℕ} (v : Tp T n) (y : T), y < τ → v.In (fun z => z < y) → (v.map j).In (fun z => z < j y) := fun v y hy hv =>
    Levanta.map_in (f := j) (U' := fun z => z < j y) (fun x hx => hj.lt x y hx hy) hv
  have sat : ∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < ξ → ∀ v : Tp T n, v.In (fun z => z < y) → (Sl E y v φ ↔ Sl E (J y) (v.map J) φ) := by
    intro n φ hφ y hy v hv
    obtain ⟨i, hi⟩ := Levanta.hi_tp h (k := k) hne dir (n := n + 1) (v := (v, y)) ⟨hv.mono fun z hz => hz.trans hy, hy⟩
    have hvi : v.In (h.hi k i) := hi.1
    have hyi : h.hi k i y := hi.2
    have hyτ := (cl i y hyi).trans (hC i)
    have a1 := collapse_sat h (fun x => Levanta.hi_lt h i) (Levanta.hi_cer h i) φ hφ hyi v hvi hv
    have a2 := hj.sat φ hφ _ hyτ _ (b1 i v y hvi hv)
    have a3 := hu.sat i φ hφ _ (el i y hyi) _ (b2 _ _ hyτ (b1 i v y hvi hv))
    rw [rawt i v hvi, raw i y hyi]
    exact a1.trans (a2.trans a3)
  -- an element less than `J x` is a value of the limit map for an index whose hull contains a given tuple
  have low : ∀ {n : ℕ} (w : Tp T n) x x', w.In (fun z => z < ξ) → x < ξ → x' < J x →
      ∃ (i : Ix N τ ξ) (t : T), w.In (h.hi k i) ∧ h.hi k i x ∧ t < j (co (h.hi k i) x) ∧ u i t = x' := by
    intro n w x x' hw hx hx'
    obtain ⟨i₀, hi₀⟩ := Levanta.hi_tp h (k := k) hne dir (n := n + 1) (v := (w, x)) ⟨hw, hx⟩
    obtain ⟨i₁, t, ht, e⟩ := hu.sur x' (hx'.trans (into x hx))
    obtain ⟨i, h0, h1⟩ := dir i₀ i₁
    have hxi : h.hi k i x := Levanta.hi_mono h h0 hi₀.2
    have ht' : s (i₁, i) t < j (co (h.hi k i) ξ) := hs.into i₁ i h1 t ht
    have e' : u i (s (i₁, i) t) = x' := (hu.coh i₁ i h1 t ht).trans e
    refine ⟨i, s (i₁, i) t, hi₀.1.mono fun _ => Levanta.hi_mono h h0, hxi, ?_, e'⟩
    by_contra hn
    rw [raw i x hxi] at hx'
    rcases (not_lt.1 hn).eq_or_lt with e1 | e1
    · rw [e1, e'] at hx'; exact lt_irrefl _ hx'
    · have := hu.lt i _ _ e1 ht'
      rw [e'] at this
      exact lt_asymm this hx'
  refine ⟨J, hJd, raw, lt, into, ?_, sat, ?_, ?_⟩
  · -- the elements less than `τ`
    intro x hx
    obtain ⟨δ, h1, h2⟩ := hj.lim x hx
    have hTne : Nonempty T := ⟨x⟩
    let i : Ix N τ ξ := ⟨(δ, ⟨fun _ => False, by fun_prop⟩), h2, Fnt.empty, fun _ h => h.elim⟩
    have h3 : ∀ z, z < δ → h.hi k i z := fun z hz => Hl.gen ((hz.trans h2).trans_le hτ) (Or.inl hz)
    have h4 : co (h.hi k i) x = x := h.col.ini _ h3 h1.le
    have h5 := el i x (h3 x h1)
    rw [raw i x (h3 x h1), h4]
    rw [h4] at h5
    exact Levanta.u_id h hs hu i _ (hj.lt _ _ h1 h2) h5
  · -- least witnesses at the levels less than `ξ`
    intro ψ hψ y hy v hv x hx
    have ok := h.lad.ok_top ψ hψ
    have hxy : x < y := hx.1
    refine ⟨lt x y hxy hy, (sat ψ.2 ok y hy (v, x) ⟨hv, hxy⟩).1 hx.2.1, fun x' hx' hS => ?_⟩
    obtain ⟨i, t, hw, hxi, ht, e⟩ := low (n := ψ.1 + 1) (v, y) x x' ⟨hv.mono fun z hz => hz.trans hy, hy⟩ (hxy.trans hy) hx'
    have hvi : v.In (h.hi k i) := hw.1
    have hyi : h.hi k i y := hw.2
    have hyτ := (cl i y hyi).trans (hC i)
    have a1 := (collapse_lw h (fun x => Levanta.hi_lt h i) (Levanta.hi_cer h i) ψ.2 ok hyi v hvi hv hxi).1 hx
    have a2 := hj.wit ψ hψ _ hyτ _ (b1 i v y hvi hv) _ a1
    refine a2.2.2 t ht ((hu.sat i ψ.2 ok _ (el i y hyi) (((v.map (co (h.hi k i))).map j, t) : Tp T (ψ.1 + 1))
      ⟨b2 _ _ hyτ (b1 i v y hvi hv), ht.trans a2.1⟩).2 ?_)
    change Sl E (u i (j (co (h.hi k i) y))) (n := ψ.1 + 1) (((v.map (co (h.hi k i))).map j).map (u i), u i t) ψ.2
    rw [← rawt i v hvi, ← raw i y hyi, e]
    exact hS
  · -- least witnesses at the top
    intro ψ hψ ok v hv x hx
    have hxξ : x < ξ := hx.1
    have key : ∀ (i : Ix N τ ξ), v.In (h.hi k i) → h.hi k i x →
        Lw E (j (co (h.hi k i) ξ)) ((v.map (co (h.hi k i))).map j) ψ.2 (j (co (h.hi k i) x)) := fun i hvi hxi =>
      hj.wit ψ hψ _ (hC i) _ (b1 i v ξ hvi hv) _ ((collapse_lw_top h (fun x => Levanta.hi_lt h i) (Levanta.hi_cer h i) ψ.2 ok v hvi hxi).1 hx)
    refine ⟨into x hxξ, ?_, fun x' hx' hS => ?_⟩
    · obtain ⟨i, hi⟩ := Levanta.hi_tp h (k := k) hne dir (n := ψ.1 + 1) (v := (v, x)) ⟨hv, hxξ⟩
      have hvi : v.In (h.hi k i) := hi.1
      have hxi : h.hi k i x := hi.2
      have a2 := key i hvi hxi
      have a3 := (hu.top i ψ.2 ok (((v.map (co (h.hi k i))).map j, j (co (h.hi k i) x)) : Tp T (ψ.1 + 1))
        ⟨b2 _ _ (hC i) (b1 i v ξ hvi hv), a2.1⟩).1 a2.2.1
      rw [rawt i v hvi, raw i x hxi]
      exact a3
    · obtain ⟨i, t, hvi, hxi, ht, e⟩ := low v x x' hv hxξ hx'
      have a2 := key i hvi hxi
      refine a2.2.2 t ht ((hu.top i ψ.2 ok (((v.map (co (h.hi k i))).map j, t) : Tp T (ψ.1 + 1))
        ⟨b2 _ _ (hC i) (b1 i v ξ hvi hv), ht.trans a2.1⟩).2 ?_)
      change Sl E ξ' (n := ψ.1 + 1) (((v.map (co (h.hi k i))).map j).map (u i), u i t) ψ.2
      rw [← rawt i v hvi, e]
      exact hS

/-- **Lifting.** Let `T` be the successor cardinal of `B`. If all the hulls at `ξ` for the step `k` are small, then the captured embedding extends to the level `ξ`. -/
theorem exists_lev (hk : k ≤ m) {B : Type} [Cod N B] [Small N B] (hT : Reg N B T) {θ τ ξ : T} {j : T → T} (hj : Cap h θ τ j) (hne : ∃ x, x < τ)
    (hτ : τ ≤ ξ) (hC : Chi h k τ ξ) :
    ∃ (s : Ix N τ ξ × Ix N τ ξ → T → T) (ξ' : T) (u : Ix N τ ξ → T → T) (J : T → T), Sst h k τ ξ j s ∧
      Lmt N E Λ m k (Ix.le (N := N) (τ := τ) (ξ := ξ)) (fun i => j (co (h.hi k i) ξ)) s ξ' u ∧ Lev h k τ ξ ξ' j J u := by
  obtain ⟨s, hs⟩ := exists_sst h hk hj hτ hC
  obtain ⟨ξ', u, hu⟩ := exists_lmt h hk hT hs.toSis (Levanta.ix_emb hT τ ξ) (b := θ) fun i => (hj.into _ (hC i)).le
  obtain ⟨J, hJ⟩ := lev_of_lmt h hk hj hne hτ hC hs hu
  exact ⟨s, ξ', u, J, hs, hu, hJ⟩

/-- If a set `H` contains the elements less than `j δ` and the images of the generators, and is closed at `ξ'` for the whole list, then it contains the images of
the elements of the hull for the next step. -/
theorem cover_of_lev (hk : k < m) {θ τ ξ ξ' : T} {j J : T → T} {u : Ix N τ ξ → T → T} (hj : Cap h θ τ j) (hJ : Lev h k τ ξ ξ' j J u) (i : Ix N τ ξ)
    (hτ : τ ≤ ξ) (hi : ∀ x, x < τ → Hl N E Λ m (k + 1) ξ i.1.1 i.1.2 x) {H : T → Prop} (hH : Df N H) (h1 : ∀ x, x < j i.1.1 → H x) (h2 : ∀ x, i.1.2 x → H (J x))
    (hc : Cer E Λ m m ξ' H) : ∀ x, x < τ → H (j x) := by
  intro x hx
  rw [← hJ.ext x hx]
  have hJd := hJ.df
  -- the elements whose images belong to `H` form a closed set
  refine Hl.min (N := N) (H := fun x => H (J x)) (by fun_prop) ?_ ⟨?_, ?_⟩ (hi x hx)
  · rintro z _ (hz | hz)
    · have hz' := hz.trans i.2.1
      change H (J z)
      rw [hJ.ext z hz']
      exact h1 _ (hj.lt _ _ hz i.2.1)
    · exact h2 z hz
  · intro y hy hyξ ψ hψ v hv hvy x hx
    exact hc.1 _ hy (hJ.into y hyξ) ψ hψ _ (Levanta.map_in (f := J) (fun _ h => h) hv) (Levanta.map_in (f := J) (fun z hz => hJ.lt z y hz hyξ) hvy) _
      (hJ.wit ψ hψ y hyξ v hvy x hx)
  · intro ψ hψ v hv hvξ x hx
    have hψ' := h.lad.le _ hψ
    exact hc.2 ψ hψ' _ (Levanta.map_in (f := J) (fun _ h => h) hv) (Levanta.map_in (f := J) (fun z hz => hJ.into z hz) hvξ) _
      (hJ.top ψ hψ' (h.lad.ok k ψ hψ) v hvξ x hx)

end

end Interna
