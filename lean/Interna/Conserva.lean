import Interna.Cobertura
import Interna.OrdenCk

/-!
# What Cohen forcing preserves

A successor cardinal remains regular, and free sequences are preserved.
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Conserva
section
variable {M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P] {G : ForcingQuotient.GenericFilter P}
  [hG : Fact (Gen M G)]

/-- The natural numbers of the extension are mapped to those of the model by an increasing surjection. -/
theorem om_iso : ∃ h : Om (Ext M G) → Ck M G (Om M), Df (Ext M G) h ∧ StrictMono h ∧ Function.Surjective h := by
  have h1 : Df (Ext M G) (fun a : Ck M G (Om M) => (up (Om.succ (dn a)) : Ck M G (Om M))) :=
    Df.lift (f := fun n : Om M => Om.succ n) (by fun_prop)
  obtain ⟨h, hh, h0, hs⟩ := Om.rec_ex' (M := Ext M G) (up (Om.zero (M := M)) : Ck M G (Om M))
    (F := fun _ a => up (Om.succ (dn a))) (h1.comp (f := fun z : Om (Ext M G) × Ck M G (Om M) => z.2) (by fun_prop))
  refine ⟨h, hh, ?_, ?_⟩
  · have key : ∀ m n, n < m → h n < h m := by
      refine Om.ind (p := fun m => ∀ n, n < m → h n < h m) (by fun_prop) ?_ ?_
      · intro n hn; exact (Om.not_lt_zero n hn).elim
      · intro m ih n hn
        have h2 : h m < h (Om.succ m) := by rw [hs]; exact ck_lt.2 (Om.lt_succ_self _)
        rcases le_iff_lt_or_eq.1 (Om.lt_succ.1 hn) with hn | rfl
        · exact (ih n hn).trans h2
        · exact h2
    exact fun n m hnm => key m n hnm
  · -- the range is closed under successor
    by_contra hn
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨a, ha, h'⟩ := IWO.min (M := Ext M G) (p := fun a => ∀ n, h n ≠ a) (by simp only [ne_eq]; fun_prop) hn
    rcases Om.cases (dn a) with h2 | ⟨k, h2⟩
    · exact ha Om.zero (h0.trans (Ck.ext h2.symm))
    · refine absurd (h' (up k) fun n hn' => ha (Om.succ n) ?_) (not_le.2 (ck_lt.2 ?_))
      · rw [hs, hn']; exact Ck.ext h2.symm
      · rw [h2]; exact Om.lt_succ_self k

variable {A : Type} [Cod M A] [Small M A]

/-- A subset of the model, as a subset in the extension. -/
def lift (t : Ck M G (Fn M A Prop)) : Fn (Ext M G) (Ck M G A) Prop :=
  ⟨fun a => dn t (dn a), Df.sec (f := fun (t : Ck M G (Fn M A Prop)) (a : Ck M G A) => dn t (dn a))
    (Df.rel₂ (S := fun (t : Fn M A Prop) a => t a) (by fun_prop)) t⟩

theorem lift_df : Df (Ext M G) (lift : Ck M G (Fn M A Prop) → Fn (Ext M G) (Ck M G A) Prop) :=
  Df.lam (Df.rel₂ (S := fun (t : Fn M A Prop) a => t a) (by fun_prop)) _

@[fun_prop] theorem lift_comp {γ : Type} [Cod (Ext M G) γ] {f : γ → Ck M G (Fn M A Prop)} (hf : Df (Ext M G) f) :
    Df (Ext M G) (fun c => lift (f c)) := lift_df.comp hf

end
end Conserva

section
variable {M : Type} [SetModel M] {K T : Type} [Cod M K] [Small M K] [LinearOrder K] [IWO M K] [Cod M T] [Small M T]
  {G : ForcingQuotient.GenericFilter (Coh M K)} [hG : Fact (Gen M G)]

/-- The finite subsets, in the extension, of a set of the model belong to the model. -/
theorem fin_ground {A : Type} [Cod M A] [Small M A] {s : Fn (Ext M G) (Ck M G A) Prop} (hs : Fnt (Ext M G) s) :
    ∃ t : Fn M A Prop, Fnt M t ∧ ∀ a, s a ↔ t (dn a) := by
  have hne : Nonempty A := by
    obtain ⟨_, e, _⟩ := hs
    exact ⟨dn (e Om.zero)⟩
  obtain ⟨p, hp, hp'⟩ : ∃ p : Ck M G (Fn M A Prop) → Prop, Df (Ext M G) p ∧ ∀ t, p t ↔ Fnt M (dn t).toFun :=
    ⟨_, Df.pred (S := fun t : Fn M A Prop => Fnt M t) (by fun_prop), fun _ => Iff.rfl⟩
  have key : ∃ t : Ck M G (Fn M A Prop), p t ∧ ∀ a, s a ↔ Conserva.lift t a := by
    refine Fnt.ind (Q := fun s => ∃ t : Ck M G (Fn M A Prop), p t ∧ ∀ a, s a ↔ Conserva.lift t a) (by fun_prop) ?_ ?_ s hs
    · intro s h
      exact ⟨up ⟨fun _ => False, by fun_prop⟩, (hp' _).2 Fnt.empty, fun a => ⟨fun ha => (h a ha).elim, fun ha => False.elim ha⟩⟩
    · rintro s s' a ⟨t, ht, hst⟩ h
      refine ⟨up ⟨fun b => dn t b ∨ b = dn a, by fun_prop⟩, (hp' _).2 (Cobertura.fnt_insert ((hp' t).1 ht) (dn a)), fun b => (h b).trans ?_⟩
      change _ ↔ dn t (dn b) ∨ dn b = dn a
      exact or_congr (hst b) ⟨fun e => congrArg dn e, fun e => Ck.ext e⟩
  obtain ⟨t, ht, h⟩ := key
  exact ⟨dn t, (hp' t).1 ht, h⟩

theorem reg_ext (h : Reg M T K) : Reg (Ext M G) (Ck M G T) (Ck M G K) where
  ne := h.ne.map up
  sq := by
    refine ⟨Emb.trans ⟨_, Df.pr₂, fun x y e => ?_⟩ h.sq.emb.lift, ?_⟩
    · have e := congrArg dn e
      exact Prod.ext (Ck.ext (congrArg Prod.fst e)) (Ck.ext (congrArg Prod.snd e))
    · obtain ⟨a, b, hab⟩ := h.sq.two
      exact ⟨up a, up b, fun e => hab (congrArg dn e)⟩
  inf := by
    obtain ⟨φ, hφ, hφm, _⟩ := Conserva.om_iso (M := M) (G := G)
    exact Emb.trans ⟨φ, hφ, hφm.injective⟩ h.inf.lift
  cov b := by
    obtain ⟨e, he⟩ := h.cov (dn b)
    refine ⟨⟨_, Df.lift e.df⟩, fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := he (dn c) hc
    exact ⟨up x, Ck.ext hx⟩
  bdd f hf := by
    have := h.ne
    have : Nonempty (T × Om M) := h.sq.ne.map fun t => (t, Om.zero)
    obtain ⟨B, hB⟩ := cover hf
    obtain ⟨g, hg, hg'⟩ := (h.sq.le_prod (Emb.refl T) h.inf).surj
    obtain ⟨b, hb⟩ := h.bdd (fun x => B (g x)) (by fun_prop)
    refine ⟨up b, fun x => ck_lt.2 ?_⟩
    obtain ⟨n, hn⟩ := hB x
    obtain ⟨y, hy⟩ := hg' (dn x, n)
    rw [hn, ← hy]; exact hb y

theorem free_ext (h : Free M K) (hK : Reg M T K) : Free (Ext M G) (Ck M G K) := by
  intro F
  have hne := hK.ne
  obtain ⟨φ, hφ, hφm, hφs⟩ := Conserva.om_iso (M := M) (G := G)
  obtain ⟨ψ, hψ, hψ'⟩ := choice (M := Ext M G) (α := Ck M G (Om M)) (β := Om (Ext M G)) (R := fun a n => φ n = a) (by fun_prop) hφs
  obtain ⟨w, hw, hw'⟩ := Om.exists_unpair (M := M)
  -- the values at the finite sets of the model
  have h1 : Df (Ext M G) (fun z : Ck M G (Fn M K Prop × Om M) => (up (dn z).1 : Ck M G (Fn M K Prop))) :=
    Df.lift (f := fun z : Fn M K Prop × Om M => z.1) (by fun_prop)
  have h2 : Df (Ext M G) (fun z : Ck M G (Fn M K Prop × Om M) => (up (dn z).2 : Ck M G (Om M))) :=
    Df.lift (f := fun z : Fn M K Prop × Om M => z.2) (by fun_prop)
  obtain ⟨B, hB⟩ := cover (f := fun z : Ck M G (Fn M K Prop × Om M) => F (Conserva.lift (up (dn z).1), ψ (up (dn z).2)))
    (by fun_prop)
  obtain ⟨z, hz, hz'⟩ := h ⟨fun x => B ((x.1, (w x.2).1), (w x.2).2), by fun_prop⟩
  refine ⟨⟨fun n => up (z (dn (φ n))), (Df.lift z.df).comp hφ⟩, fun n m hnm => ck_lt.2 (hz (hφm hnm)), fun n s hs hsz k e => ?_⟩
  obtain ⟨t, ht, hst⟩ := fin_ground hs
  have hs' : s = Conserva.lift (up t) := Fn.ext' fun a => propext (hst a)
  obtain ⟨j, hj⟩ := hB (up (t, dn (φ k)))
  obtain ⟨i, hi⟩ := hw' (dn (φ k), j)
  have hk : ψ (up (dn (φ k))) = k := hφm.injective (hψ' _)
  refine hz' (dn (φ n)) t ht (fun x hx => ?_) i ?_
  · obtain ⟨m, hm, e'⟩ := hsz (up x) ((hst (up x)).2 hx)
    exact ⟨dn (φ m), hφm hm, congrArg dn e'⟩
  · change B ((t, (w i).1), (w i).2) = z (dn (φ n))
    rw [hi]
    refine hj.symm.trans ?_
    change dn (F (Conserva.lift (up t), ψ (up (dn (φ k))))) = z (dn (φ n))
    rw [hk, ← hs', e]

end

end Interna
