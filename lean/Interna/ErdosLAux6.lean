import Interna.ErdosLAux5

/-!
# Free sequences give two isomorphic hulls

The set `T` is identified with the set of the elements of `τ`. Free sequences for the hulls of the finite subsets of `T` give a sequence `z` such that
`z n` does not belong to the hull of `{z m | m > n}`. Two consecutive hulls of the final segments of `z` are isomorphic, and the isomorphism moves an
element of `τ`.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N]
variable {D : Type} [Cod N D] [Small N D] [LinearOrder D] [IWO N D]
variable {e : Fn N (D × D) Prop} {τ f o : D}

theorem exists_mv (S : Sys e τ f o) {tp : D} (htp : ∀ x, x ≤ tp) (c : D) {T : Type} [Cod N T] [Small N T] [LinearOrder T]
    (hT : Free N T) (hne : Nonempty T) {θ : T → D} (hθ : Df N θ) (hi : Function.Injective θ) (hτ : ∀ x, rl e x τ ↔ ∃ t, θ t = x) :
    ∃ (H H' : Fn N D Prop) (π : D → D), Mv e τ f c o H H' π := by
  have : Nonempty D := ⟨tp⟩
  let P : D → Prop := fun x => x = tp ∨ x = τ ∨ x = f ∨ x = c ∨ x = o
  obtain ⟨Hl, hHl, h1, h2, h3, h4, h5, h6, h7⟩ := exists_hulls (E := rl e) (by fun_prop) fml (P := P) (by fun_prop)
    ((Ctb.single tp).union ((Ctb.single τ).union ((Ctb.single f).union ((Ctb.single c).union (Ctb.single o)))))
    (Q := fun y x => rl e y f ∧ rl e x y) (by fun_prop) fun y => by
      by_cases hy : rl e y f
      · exact (S.fin y hy).1.ctb.mono fun x hx => hx.2
      · exact (Fnt.empty (M := N) (α := D)).ctb.mono fun x hx => hy hx.1
  -- the assignment
  let im : Fn N T Prop → Fn N D Prop := fun s => ⟨fun x => ∃ t, s t ∧ x = θ t, by fun_prop⟩
  have him : Df N im := Df.lam (by fun_prop) _
  obtain ⟨en, hen, hen'⟩ := choice (M := N) (α := Fn N T Prop) (β := Fn N (Om N) D)
    (R := fun s g => Fnt N s → ∀ x, Hl (im s) x → ∃ k, g k = x) (by fun_prop) fun s => by
      by_cases hs : Fnt N s
      · obtain ⟨g, hg⟩ := h5 (im s) (hs.image hθ)
        exact ⟨g, fun _ => hg⟩
      · exact ⟨⟨fun _ => tp, by fun_prop⟩, fun h => (hs h).elim⟩
  obtain ⟨F, hF, hF'⟩ := choice (M := N) (α := Fn N T Prop × Om N) (β := T)
    (R := fun z t => (∃ t', θ t' = en z.1 z.2) → θ t = en z.1 z.2) (by fun_prop) fun z => by
      by_cases h : ∃ t', θ t' = en z.1 z.2
      · exact h.imp fun t ht _ => ht
      · exact ⟨hne.some, fun h' => (h h').elim⟩
  obtain ⟨z, hz, hz'⟩ := hT ⟨F, hF⟩
  let B : Om N → Fn N D Prop := fun n => ⟨fun x => ∃ m, n ≤ m ∧ x = θ (z m), by fun_prop⟩
  have hB : Df N B := Df.lam (by fun_prop) _
  have hdec : ∀ n x, Hl (B (Om.succ n)) x → Hl (B n) x := fun n =>
    h3 _ _ fun x ⟨m, hm, e⟩ => ⟨m, (Om.lt_succ_self n).le.trans hm, e⟩
  have hin : ∀ n, Hl (B n) (θ (z n)) := fun n => h1 _ _ ⟨n, le_rfl, rfl⟩
  have hout : ∀ n, ¬ Hl (B (Om.succ n)) (θ (z n)) := by
    intro n hn
    obtain ⟨s', k1, k2, k3⟩ := h4 _ _ hn
    let s : Fn N T Prop := ⟨fun t => s' (θ t), by fun_prop⟩
    have hs : Fnt N s := fnt_pre hθ hi k1 fun _ h => h
    have e1 : im s = s' := Fn.ext' fun x => propext ⟨fun ⟨t, ht, e⟩ => by rw [e]; exact ht, fun hx => by
      obtain ⟨m, _, rfl⟩ := k2 x hx
      exact ⟨z m, hx, rfl⟩⟩
    rw [← e1] at k3
    obtain ⟨k, hk⟩ := hen' s hs _ k3
    refine hz' n s hs (fun t ht => ?_) k (hi ((hF' (s, k) ⟨z n, hk.symm⟩).trans hk))
    obtain ⟨m, hm, h⟩ := k2 _ ht
    exact ⟨m, Om.succ_le.1 hm, hi h⟩
  -- the isomorphism
  have hP : ∀ p ∈ [tp, τ, f, c, o], ∀ n, Hl (B n) p := fun p hp n => h2 _ _ (by simpa [P] using hp)
  obtain ⟨i, π, sh, fix⟩ := exists_shift (H := fun n => Hl (B n)) (by fun_prop) hdec htp hP (by simp)
  refine ⟨Hl (B i), Hl (B (Om.succ i)), π, ⟨sh, hdec i, h6 _, h6 _, fun y x hy hyf hx => h7 _ y x hy ⟨hyf, hx⟩,
    ⟨hP _ (by simp) i, fix _ (by simp)⟩, ⟨hP _ (by simp) i, fix _ (by simp)⟩, ⟨hP _ (by simp) i, fix _ (by simp)⟩,
    ⟨hP _ (by simp) i, fix _ (by simp)⟩, θ (z i), hin i, (hτ _).2 ⟨_, rfl⟩, fun h => ?_⟩⟩
  have h8 := sh.mem _ (hin i)
  rw [h] at h8
  exact hout i h8

end
end Interna.ErdosL
