import Interna.ErdosLAux2
import Interna.ErdosLAux3

/-!
# The shift argument

`D` is a small well-ordered set with a relation `E` that is given by the rule `Phi`. The elements `τ`, `f`, `c` of `D` code a set, the set of its
finite subsets and a set of some of these finite subsets. Let `π` be an isomorphism between two hulls `H ⊇ H'` that fixes `τ`, `f`, `c` and moves
some element of `τ`. If `a 0` is the least element of `τ` that is moved, and `a (k + 1) = π (a k)`, then membership in `c` of a finite subset of
`{a 0, a 1, …}` depends only on the number of its elements.
-/

namespace Interna.ErdosL
open Puente OAI.PartitionConsistency

/-! ### The formulas -/

/-- The rule, below the variable number one. -/
def uPhi : Uni (n := 2) (fun _ U lt E v => Phi (fun z => U z ∧ lt z v.1.2) lt E v.2) :=
  Uni.bd (n := 2) (f := fun A v => v.1.2) (by isv) (Uni.phi (n := 2) (f := fun A v => v.2) (by isv))

/-- `w = u ∪ {x}`. -/
def uIns : Uni (n := 3) (fun _ U _ E v => ∀ z, U z → (E z v.2 ↔ (E z v.1.1.2 ∨ z = v.1.2))) := by uni'

/-- `y ∪ u ∈ c`. -/
def uChi : Uni (n := 3) (fun _ U _ E v => ∃ w, U w ∧ (E w v.2 ∧ ∀ x, U x → (E x w ↔ (E x v.1.1.2 ∨ E x v.1.2)))) := by uni'

/-- For all `y ∈ f` with elements less than `a`, `y ∪ u ∈ c` if and only if `y ∪ u' ∈ c`. -/
def uPsi : Uni (n := 5) (fun _ U lt E v => ∀ y, U y → (E y v.2 → ((∀ x, U x → (E x y → lt x v.1.1.1.1.2)) →
    ((∃ w, U w ∧ (E w v.1.2 ∧ ∀ x, U x → (E x w ↔ (E x y ∨ E x v.1.1.1.2)))) ↔
      ∃ w, U w ∧ (E w v.1.2 ∧ ∀ x, U x → (E x w ↔ (E x y ∨ E x v.1.1.2))))))) := by
  uni'
  · exact Uni.lt ⟨.last, fun _ _ => rfl⟩ ⟨.up (.up (.up (.up (.up (.up .last))))), fun _ _ => rfl⟩
  · exact Uni.mem ⟨.last, fun _ _ => rfl⟩ ⟨.up (.up (.up (.up (.up (.up .last))))), fun _ _ => rfl⟩

/-- All the formulas together. -/
def fml : Fml 0 := .and (cl uPhi.φ) (.and (cl (.ex uIns.φ)) (.and (cl uChi.φ) (cl uPsi.φ)))

section
variable {N : Type} [SetModel N]
variable {D : Type} [Cod N D] [Small N D] [LinearOrder D] [IWO N D]

/-- The relation given by a set of pairs. -/
def rl (e : Fn N (D × D) Prop) (x y : D) : Prop := e (x, y)

omit [LinearOrder D] [IWO N D] in
@[fun_prop] theorem df_rl {γ : Type} [Cod N γ] (e : Fn N (D × D) Prop) {f g : γ → D} (hf : Df N f) (hg : Df N g) :
    Df N (fun c => rl e (f c) (g c)) := by unfold rl; fun_prop

variable (e : Fn N (D × D) Prop)

/-- The rule for the relation, extensionality, and the meaning of `τ`, `f`, `o`. -/
structure Sys (τ f o : D) : Prop where
  spec : ∀ x y : D, rl e x y ↔ x < y ∧ Phi (fun z => z < y) (fun a b => a < b) (rl e) x
  ext : ∀ x y : D, (∀ z, rl e z x ↔ rl e z y) → x = y
  cod : ∀ s : Fn N D Prop, Fnt N s → (∀ x, s x → rl e x τ) → ∃ u, rl e u f ∧ ∀ x, rl e x u ↔ s x
  fin : ∀ u, rl e u f → Fnt N (fun x => rl e x u) ∧ ∀ x, rl e x u → rl e x τ
  emp : rl e o f ∧ ∀ x, ¬ rl e x o

/-- The isomorphism between the two hulls. -/
structure Mv (τ f c o : D) (H H' : Fn N D Prop) (π : D → D) : Prop where
  sh : Shift H H' π
  sub : ∀ x, H' x → H x
  rf : Rf (fun a b : D => a < b) (rl e) H fml
  rf' : Rf (fun a b : D => a < b) (rl e) H' fml
  el : ∀ y x, H y → rl e y f → rl e x y → H x
  hτ : H τ ∧ π τ = τ
  hf : H f ∧ π f = f
  hc : H c ∧ π c = c
  ho : H o ∧ π o = o
  mv : ∃ x, H x ∧ rl e x τ ∧ ¬ π x = x

variable {e} {τ f c o : D} {H H' : Fn N D Prop} {π : D → D}

omit [Small N D] [IWO N D] in
/-- A set that reflects the formula of the rule reflects the rule. -/
theorem reb_of_rf (spec : ∀ x y : D, rl e x y ↔ x < y ∧ Phi (fun z => z < y) (fun a b => a < b) (rl e) x) {H : D → Prop}
    (h : Rf (fun a b : D => a < b) (rl e) H uPhi.φ) : Reb (rl e) H := fun x y hx hy => by
  rw [spec]
  refine and_congr_right fun _ => ?_
  have a1 := uPhi.h D (fun _ => True) (fun a b => a < b) (rl e) (((), y), x)
  have a2 := uPhi.h D H (fun a b => a < b) (rl e) (((), y), x)
  have a3 := Sat.hull h (((), y), x) ⟨⟨trivial, hy⟩, hx⟩
  simp only [true_and] at a1
  exact a1.trans (a3.symm.trans a2.symm)

variable (e c f) in
/-- `y ∪ u ∈ c`. -/
def Chi (y u : D) : Prop := ∃ w, rl e w c ∧ ∀ x, rl e x w ↔ (rl e x y ∨ rl e x u)

variable (e c f) in
/-- For all `y ∈ f` with elements less than `a`, `y ∪ u ∈ c` if and only if `y ∪ u' ∈ c`. -/
def Psi (a u u' : D) : Prop := ∀ y, rl e y f → (∀ x, rl e x y → x < a) → (Chi e c y u ↔ Chi e c y u')

namespace Mv
variable (S : Sys e τ f o) (m : Mv e τ f c o H H' π)
include S m

theorem rel : ∀ y, H y → ∀ x, H x → (rl e x y ↔ rl e (π x) (π y)) :=
  m.sh.rel (by fun_prop) (reb_of_rf S.spec (rf_cl _ m.rf.1)) (reb_of_rf S.spec (rf_cl _ m.rf'.1))

theorem ins_el {u x w : D} (hu : H u) (hx : H x) (hw : H w) (h : ∀ z, rl e z w ↔ (rl e z u ∨ z = x)) (z : D) :
    rl e z (π w) ↔ (rl e z (π u) ∨ z = π x) := by
  have a := m.sh.el (m.rel S) (rf_cl _ m.rf.2.1).1 (rf_cl _ m.rf'.2.1).1 (v := ((((), u), x), w)) ⟨⟨⟨trivial, hu⟩, hx⟩, hw⟩
  have a1 := uIns.h D (fun _ => True) (fun a b => a < b) (rl e) ((((), u), x), w)
  have a2 := uIns.h D (fun _ => True) (fun a b => a < b) (rl e) ((((), π u), π x), π w)
  exact (a2.2 (a.1 (a1.1 fun z _ => h z))) z trivial

omit [Small N D] [IWO N D] m in
theorem ins_mem {G : D → Prop} (hG : Rf (fun a b : D => a < b) (rl e) G fml) {u x w : D} (hu : G u) (hx : G x)
    (h : ∀ z, rl e z w ↔ (rl e z u ∨ z = x)) : G w := by
  have a1 := uIns.h D (fun _ => True) (fun a b => a < b) (rl e)
  obtain ⟨w', hw', h'⟩ := (rf_cl _ hG.2.1).2 (((), u), x) ⟨⟨trivial, hu⟩, hx⟩ ⟨w, (a1 ((((), u), x), w)).1 fun z _ => h z⟩
  have h2 := (a1 ((((), u), x), w')).2 h'
  rw [S.ext w w' fun z => (h z).trans (h2 z trivial).symm]
  exact hw'

/-- A finite subset of `H` is coded in `H`, and `π` maps the code of `s` to the code of the image of `s`. -/
theorem code (s : Fn N D Prop) (hs : Fnt N s) (hsH : ∀ x, s x → H x ∧ rl e x τ) :
    ∃ u, H u ∧ rl e u f ∧ (∀ x, rl e x u ↔ s x) ∧ ∀ x, rl e x (π u) ↔ ∃ y, s y ∧ x = π y := by
  have hπ := m.sh.df
  refine Fnt.ind (Q := fun s : Fn N D Prop => (∀ x, s x → H x ∧ rl e x τ) →
    ∃ u, H u ∧ rl e u f ∧ (∀ x, rl e x u ↔ s x) ∧ ∀ x, rl e x (π u) ↔ ∃ y, s y ∧ x = π y) (by fun_prop) ?_ ?_ s hs hsH
  · intro s h0 _
    refine ⟨o, m.ho.1, S.emp.1, fun x => ⟨fun h => (S.emp.2 x h).elim, fun h => (h0 x h).elim⟩, fun x => ?_⟩
    rw [m.ho.2]
    exact ⟨fun h => (S.emp.2 x h).elim, fun ⟨y, h, _⟩ => (h0 y h).elim⟩
  · intro s t a ih ht hsH
    obtain ⟨u, h1, h2, h3, h4⟩ := ih fun x hx => hsH x ((ht x).2 (Or.inl hx))
    have ha := hsH a ((ht a).2 (Or.inr rfl))
    obtain ⟨w, h5, h6⟩ := S.cod t ((fnt_ins ((S.fin u h2).1.mono fun x hx => (h3 x).2 hx) a).mono fun x hx => (ht x).1 hx)
      fun x hx => (hsH x hx).2
    have h7 : ∀ z, rl e z w ↔ (rl e z u ∨ z = a) := fun z => by rw [h6, ht, h3]
    have h8 : H w := ins_mem S m.rf h1 ha.1 h7
    refine ⟨w, h8, h5, h6, fun x => (m.ins_el S h1 ha.1 h8 h7 x).trans ?_⟩
    rw [h4]
    constructor
    · rintro (⟨y, hy, rfl⟩ | rfl)
      · exact ⟨y, (ht y).2 (Or.inl hy), rfl⟩
      · exact ⟨a, (ht a).2 (Or.inr rfl), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases (ht y).1 hy with hy | rfl
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr rfl

omit [Small N D] [IWO N D] S m in
theorem chi_sat (y u : D) : Chi e c y u ↔ Sat (fun _ => True) (fun a b : D => a < b) (rl e) (n := 3) ((((), y), u), c) uChi.φ :=
  Iff.trans (by simp only [Chi, true_and, true_implies]) (uChi.h D (fun _ => True) (fun a b => a < b) (rl e) ((((), y), u), c))

omit [Small N D] [IWO N D] S m in
theorem psi_sat (a u u' : D) : Psi e f c a u u' ↔
    Sat (fun _ => True) (fun a b : D => a < b) (rl e) (n := 5) ((((((), a), u), u'), c), f) uPsi.φ :=
  Iff.trans (by simp only [Psi, Chi, true_and, true_implies])
    (uPsi.h D (fun _ => True) (fun a b => a < b) (rl e) ((((((), a), u), u'), c), f))

theorem chi_el {y u : D} (hy : H y) (hu : H u) : Chi e c y u ↔ Chi e c (π y) (π u) := by
  have a := m.sh.el (m.rel S) (rf_cl _ m.rf.2.2.1) (rf_cl _ m.rf'.2.2.1) (v := ((((), y), u), c)) ⟨⟨⟨trivial, hy⟩, hu⟩, m.hc.1⟩
  have b := chi_sat (e := e) (c := π c) (π y) (π u)
  rw [m.hc.2] at b
  refine (chi_sat y u).trans (a.trans ?_)
  have e1 : Tp.map (n := 3) π ((((), y), u), c) = ((((), π y), π u), c) := by
    change ((((), π y), π u), π c) = _; rw [m.hc.2]
  rw [e1]; exact b.symm

theorem psi_el {a u u' : D} (ha : H a) (hu : H u) (hu' : H u') (h : Psi e f c a u u') : Psi e f c (π a) (π u) (π u') := by
  have a1 := m.sh.el (m.rel S) (rf_cl _ m.rf.2.2.2) (rf_cl _ m.rf'.2.2.2) (v := ((((((), a), u), u'), c), f))
    ⟨⟨⟨⟨⟨trivial, ha⟩, hu⟩, hu'⟩, m.hc.1⟩, m.hf.1⟩
  have e1 : Tp.map (n := 5) π ((((((), a), u), u'), c), f) = ((((((), π a), π u), π u'), c), f) := by
    change ((((((), π a), π u), π u'), π c), π f) = _; rw [m.hc.2, m.hf.2]
  rw [e1] at a1
  exact (psi_sat _ _ _).2 (a1.1 ((psi_sat _ _ _).1 h))

omit [Small N D] [IWO N D] S in
/-- It is enough to consider the elements of `H`. -/
theorem psi_of {a u u' : D} (ha : H a) (hu : H u) (hu' : H u')
    (h : ∀ y, H y → rl e y f → (∀ x, H x → rl e x y → x < a) → (Chi e c y u ↔ Chi e c y u')) : Psi e f c a u u' := by
  have key : ∀ y v, H y → H v → ((∃ w, H w ∧ (rl e w c ∧ ∀ x, H x → (rl e x w ↔ (rl e x y ∨ rl e x v)))) ↔ Chi e c y v) := by
    intro y v hy hv
    refine (uChi.h D H (fun a b => a < b) (rl e) ((((), y), v), c)).trans ((Sat.hull (rf_cl _ m.rf.2.2.1) _ ?_).trans (chi_sat y v).symm)
    exact ⟨⟨⟨trivial, hy⟩, hv⟩, m.hc.1⟩
  refine (psi_sat _ _ _).2 ((Sat.hull (rf_cl _ m.rf.2.2.2) _ ⟨⟨⟨⟨⟨trivial, ha⟩, hu⟩, hu'⟩, m.hc.1⟩, m.hf.1⟩).1
    ((uPsi.h D H (fun a b => a < b) (rl e) _).1 fun y hy hyf hya => ?_))
  exact (key y u hy hu).trans ((h y hy hyf hya).trans (key y u' hy hu').symm)

end Mv

end
end Interna.ErdosL
