import Interna.CapturaAux3

/-!
# Capturing a sequence

A countable sequence of elements less than `θ` is contained in the range of an embedding `j` of an initial segment, as in `Cap`.
-/

namespace Interna.Captura
open Puente OAI.PartitionConsistency

section
variable {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}
    {co : Fn N T Prop → T → T}

namespace Jv
variable {h : Mar N E Λ m co} {θ o τ : T} {A : Fn N T Prop} {j : T → T} (J : Jv h θ o A τ j)
include J

theorem col {k : ℕ} (hk : k ≤ m) {r δ : T} {a a' : Fn N T Prop} (hr : r < τ) (hδ : δ ≤ r) (ha : Fnt N a) (har : ∀ x, a x → x < r) (haa : IsIm j a a')
    {x : T} (hx : x ≤ r) : co (h.hl k (j r) (j δ) a') (j x) = j (co (h.hl k r δ a) x) := by
  have hd := J.ind hr hδ ha har haa
  have hj := J.df
  have hA : ∀ y, y ≤ r → A (co (h.hl k (j r) (j δ) a') (j y)) := fun y hy => J.clo.val k hk _ hd _ (J.mem y (hy.trans_lt hr))
  have h1 : Df N (fun y => co A (co (h.hl k (j r) (j δ) a') (j y))) :=
    h.col.df.comp (f := fun y : T => (A, co (h.hl k (j r) (j δ) a') (j y)))
      (Df.pair (by fun_prop) (h.col.df.comp (f := fun y : T => (h.hl k (j r) (j δ) a', j y)) (by fun_prop)))
  have key : ∀ y y', Hl N E Λ m k r δ a y → y < y' → y' ≤ r →
      co A (co (h.hl k (j r) (j δ) a') (j y)) < co A (co (h.hl k (j r) (j δ) a') (j y')) := fun y y' hy hyy hy' => by
    have h2 := hyy.trans_le hy'
    refine h.col.lt A _ _ (hA y h2.le) (h.col.lt _ _ _ ?_ ((J.lt_iff (h2.trans hr) (hy'.trans_lt hr)).2 hyy))
    exact (J.hul hk hr hδ ha har haa h2).1 hy
  obtain ⟨h2, _⟩ := h.col.uniq (h.hl k r δ a) h1 (y := x) (r := co A (co (h.hl k (j r) (j δ) a') (j x))) (fun y hy hyx => key y x hy hyx hx)
    (fun y y' hy _ hyy hy' => key y y' hy hyy (hy'.le.trans hx)) (fun z hz => by
      have hzτ := hz.trans (J.co_lt _ (hA x hx))
      have hxτ := hx.trans_lt hr
      have h3 : j z < co (h.hl k (j r) (j δ) a') (j x) := by
        have h4 := (J.lt_iff hzτ (J.co_lt _ (hA x hx))).2 hz
        rwa [J.j_co _ (hA x hx)] at h4
      obtain ⟨y, hyA, hy, hyx, e⟩ := J.clo.inv k hk _ hd _ _ (J.mem x hxτ) (J.mem z hzτ) h3
      obtain ⟨w, hw, rfl⟩ := J.ex hyA
      have hwx := (J.lt_iff hw hxτ).1 hyx
      refine ⟨w, (J.hul hk hr hδ ha har haa (hwx.trans_le hx)).2 hy, hwx, ?_⟩
      have e : co (h.hl k (j r) (j δ) a') (j w) = j z := e
      rw [e, J.co_j z hzτ])
  rw [h2, J.j_co _ (hA x hx)]

theorem nxt {k : ℕ} (hk : k ≤ m) {r δ : T} {a a' : Fn N T Prop} (hr : r < τ) (hδ : δ ≤ r) (ha : Fnt N a) (har : ∀ x, a x → x < r) (haa : IsIm j a a')
    {z y : T} (hz : z ≤ r) (hy : y ≤ r) (hx : ∃ x', Hl N E Λ m k (j r) (j δ) a' x' ∧ j z ≤ x' ∧ x' < j y) :
    ∃ x, Hl N E Λ m k r δ a x ∧ z ≤ x ∧ x < y := by
  have hyτ := hy.trans_lt hr
  have hzτ := hz.trans_lt hr
  obtain ⟨x, hxA, h1, h2, h3⟩ := J.clo.nxt k hk _ (J.ind hr hδ ha har haa) _ _ (J.mem y hyτ) (J.mem z hzτ) hx
  obtain ⟨w, hw, rfl⟩ := J.ex hxA
  have hwy := (J.lt_iff hw hyτ).1 h3
  exact ⟨w, (J.hul hk hr hδ ha har haa (hwy.trans_le hy)).2 h1, (J.le_iff hzτ hw).1 h2, hwy⟩

theorem dif {k : ℕ} (hk : k ≤ m) {r δ₁ δ₂ : T} {a₁ a₁' a₂ a₂' : Fn N T Prop} (hr : r < τ) (hδ₁ : δ₁ ≤ r) (hδ₂ : δ₂ ≤ r) (ha₁ : Fnt N a₁)
    (ha₂ : Fnt N a₂) (har₁ : ∀ x, a₁ x → x < r) (har₂ : ∀ x, a₂ x → x < r) (h1 : IsIm j a₁ a₁') (h2 : IsIm j a₂ a₂') {y : T} (hy : y ≤ r)
    (hx : ∀ x, x < y → (Hl N E Λ m k r δ₁ a₁ x ↔ Hl N E Λ m k r δ₂ a₂ x)) {x' : T} (hx' : x' < j y) :
    Hl N E Λ m k (j r) (j δ₁) a₁' x' ↔ Hl N E Λ m k (j r) (j δ₂) a₂' x' := by
  by_contra hn
  have hyτ := hy.trans_lt hr
  obtain ⟨x, hxA, h3, h4⟩ := J.clo.dif k hk _ _ (J.ind hr hδ₁ ha₁ har₁ h1) (J.ind hr hδ₂ ha₂ har₂ h2) _ (J.mem y hyτ) ⟨x', hx', hn⟩
  obtain ⟨w, hw, rfl⟩ := J.ex hxA
  have hwy := (J.lt_iff hw hyτ).1 h3
  have hwr := hwy.trans_le hy
  exact h4 (((J.hul hk hr hδ₁ ha₁ har₁ h1 hwr).symm.trans (hx w hwy)).trans (J.hul hk hr hδ₂ ha₂ har₂ h2 hwr))

theorem seq {k : ℕ} (hk : k ≤ m) (r δ : Fn N (Om N) T) (a a' : Fn N (Om N) (Fn N T Prop))
    (hd : ∀ n, r n < τ ∧ δ n ≤ r (Om.succ n) ∧ Fnt N (a n) ∧ (∀ x, a n x → x < r (Om.succ n)) ∧ IsIm j (a n) (a' n))
    (ht : ∃ t : Fn N (Om N) T, ∀ n, t n < j (r n) ∧ ∃ x, Hl N E Λ m k (j (r (Om.succ n))) (j (δ n)) (a' n) x ∧
      co (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) x = t n ∧ t (Om.succ n) < x) :
    ∃ t : Fn N (Om N) T, ∀ n, t n < r n ∧ ∃ x, Hl N E Λ m k (r (Om.succ n)) (δ n) (a n) x ∧
      co (h.hl k (r (Om.succ n)) (δ n) (a n)) x = t n ∧ t (Om.succ n) < x := by
  have hj := J.df
  have hi : ∀ n, InD A (j (r (Om.succ n)), j (δ n), a' n) := fun n =>
    J.ind (hd (Om.succ n)).1 (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1 (hd n).2.2.2.2
  obtain ⟨t, htA, ht⟩ := J.clo.seq k hk ⟨fun n => j (r n), by fun_prop⟩ ⟨fun n => (j (r (Om.succ n)), j (δ n), a' n), by fun_prop⟩
    (fun n => J.mem _ (hd n).1) hi ht
  have ht : ∀ n, t n < j (r n) ∧ ∃ x, Hl N E Λ m k (j (r (Om.succ n))) (j (δ n)) (a' n) x ∧
      co (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) x = t n ∧ t (Om.succ n) < x := ht
  have h1 : Df N (fun n => co A (t n)) := h.col.df.comp (f := fun n => (A, t n)) (by fun_prop)
  refine ⟨⟨fun n => co A (t n), h1⟩, fun n => ?_⟩
  change co A (t n) < r n ∧ ∃ x, Hl N E Λ m k (r (Om.succ n)) (δ n) (a n) x ∧
      co (h.hl k (r (Om.succ n)) (δ n) (a n)) x = co A (t n) ∧ co A (t (Om.succ n)) < x
  have lt : ∀ {x y}, A x → y < τ → x < j y → co A x < y := fun {x y} hx hy hxy => by
    obtain ⟨w, hw, rfl⟩ := J.ex hx
    rw [J.co_j w hw]
    exact (J.lt_iff hw hy).1 hxy
  obtain ⟨h2, x, hx, e, h3⟩ := ht n
  refine ⟨lt (htA n) (hd n).1 h2, ?_⟩
  have hr := (hd (Om.succ n)).1
  -- the element belongs to `A`
  have hxA : A x := by
    have h4 : t n < co (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) (j (r (Om.succ n))) := by
      rw [← e]; exact h.col.lt _ _ _ hx hx.1
    obtain ⟨y, hyA, hy, _, e'⟩ := J.clo.inv k hk _ (hi n) _ _ (J.mem _ hr) (htA n) h4
    have e' : co (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) y = t n := e'
    rcases lt_trichotomy x y with h5 | h5 | h5
    · have h6 := h.col.lt (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) x y hx h5
      rw [e, e'] at h6
      exact (lt_irrefl _ h6).elim
    · exact h5 ▸ hyA
    · have h6 := h.col.lt (h.hl k (j (r (Om.succ n))) (j (δ n)) (a' n)) y x hy h5
      rw [e, e'] at h6
      exact (lt_irrefl _ h6).elim
  obtain ⟨w, hw, rfl⟩ := J.ex hxA
  have hwr := (J.lt_iff hw hr).1 hx.1
  refine ⟨w, (J.hul hk hr (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1 (hd n).2.2.2.2 hwr).2 hx, ?_, lt (htA _) hw h3⟩
  rw [← e, J.col hk hr (hd n).2.1 (hd n).2.2.1 (hd n).2.2.2.1 (hd n).2.2.2.2 hwr.le, J.co_j]
  exact ((h.col.le _ _).trans_lt hw)

/-- The inverse of the collapse is a captured embedding. -/
theorem cap : Cap h θ τ j where
  df := J.df
  lt x y hxy hy := (J.lt_iff (hxy.trans hy) hy).2 hxy
  into x hx := J.clo.lt _ (J.mem x hx)
  lim x hx := by
    obtain ⟨y, hy, hxy⟩ := J.clo.lim _ (J.mem x hx)
    obtain ⟨w, hw, rfl⟩ := J.ex hy
    exact ⟨w, (J.lt_iff hx hw).1 hxy, hw⟩
  sat φ hφ y hy v hv := J.sat φ hφ hy v hv
  wit ψ hψ y hy v hv x hx := J.wit ψ hψ hy v hv hx
  hul k hk r δ a a' hr hδ ha har haa x hx := J.hul hk hr hδ ha har haa hx
  col k hk r δ a a' hr hδ ha har haa x hx := J.col hk hr hδ ha har haa hx
  nxt k hk r δ a a' hr hδ ha har haa z y hz hy hx := J.nxt hk hr hδ ha har haa hz hy hx
  dif k hk r δ₁ δ₂ a₁ a₁' a₂ a₂' hr hδ₁ hδ₂ ha₁ ha₂ har₁ har₂ h1 h2 y hy hx x' hx' := J.dif hk hr hδ₁ hδ₂ ha₁ ha₂ har₁ har₂ h1 h2 hy hx hx'
  seq k hk r δ a a' hd ht := J.seq hk r δ a a' hd ht

end Jv
end

end Interna.Captura

namespace Interna
open Puente OAI.PartitionConsistency

/-- Let `θ` be a limit, let `x₀` be a sequence of elements less than `θ` and let the elements up to `c₀ < θ` be countable in number. There is a captured embedding whose
range contains the terms of `x₀`, which is the identity up to `c₀`, and whose domain has at most the size of the continuum. -/
theorem exists_cap {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}
    {co : Fn N T Prop → T → T} (h : Mar N E Λ m co) {θ : T} (hθ : ∀ x, x < θ → ∃ y, x < y ∧ y < θ) (x₀ : Fn N (Om N) T) (hx₀ : ∀ n, x₀ n < θ)
    {c₀ : T} (hc₀ : c₀ < θ) (hcc : Ctb N (fun x => x ≤ c₀)) :
    ∃ (τ : T) (j : T → T), Cap h θ τ j ∧ τ ≤ θ ∧ (∀ n, ∃ x, x < τ ∧ j x = x₀ n) ∧ (∀ x, x ≤ c₀ → x < τ ∧ j x = x) ∧
      Emb N {x : T // x < τ} (Fn N (Om N) Prop) := by
  obtain ⟨o, _, ho⟩ := IWO.min (M := N) (p := fun _ : T => True) (by fun_prop) ⟨θ, trivial⟩
  obtain ⟨e, he⟩ := hcc.union (t := fun x => ∃ n, x₀ n = x) ⟨x₀, fun _ hx => hx⟩
  obtain ⟨A, hA, h1, h2⟩ := Captura.exists_clo h o hθ e
  obtain ⟨τ, j, J⟩ := hA.exists_jv fun z hz => absurd (ho z trivial) (not_le.2 hz)
  have hj := J.df
  have h3 : ∀ n, A (x₀ n) := fun n => by
    obtain ⟨k, hk⟩ := he (x₀ n) (Or.inr ⟨n, rfl⟩)
    exact hk ▸ h1 k (hk ▸ hx₀ n)
  have h4 : ∀ x, x ≤ c₀ → A x := fun x hx => by
    obtain ⟨k, hk⟩ := he x (Or.inl hx)
    exact hk ▸ h1 k (hk ▸ hx.trans_lt hc₀)
  refine ⟨τ, j, J.cap, J.top ▸ h.col.le _ _, fun n => J.ex (h3 n), fun x hx => ?_, ?_⟩
  · have h5 : co A x = x := h.col.ini A (δ := c₀) (fun z hz => h4 z hz.le) hx
    have h6 := J.co_lt x (h4 x hx)
    have h7 := J.j_co x (h4 x hx)
    rw [h5] at h6 h7
    exact ⟨h6, h7⟩
  · have : Fact (Df N (fun x => A x)) := ⟨A.df⟩
    refine Emb.trans ⟨fun x => (⟨j x.1, J.mem x.1 x.2⟩ : {x : T // A x}), by fun_prop, fun x y hxy => Subtype.ext ?_⟩ h2.emb
    have h5 : j x.1 = j y.1 := congrArg Subtype.val hxy
    rw [← J.co_j x.1 x.2, h5, J.co_j y.1 y.2]

end Interna
