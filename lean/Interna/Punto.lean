import Interna.Casco
import Interna.PuntoAux

/-!
# An embedding that fixes the domain of an algebra without free sequences is the identity
-/

namespace Interna
open Puente OAI.PartitionConsistency

namespace Punto

/-- The tuple `v` with one more value. -/
def sn {T : Type} {n : ℕ} (v : Tp T n) (x : T) : Tp T (n + 1) := (v, x)

/-- The empty tuple. -/
def nl (T : Type) : Tp T 0 := ()

theorem map_sn {T : Type} {J : T → T} {n : ℕ} {v : Tp T n} (h : v.map J = v) {x : T} (hx : J x = x) : (sn v x).map J = sn v x := by
  change sn (v.map J) (J x) = sn v x
  rw [h, hx]

/-- If the embedding fixes the level and the parameters, then it fixes the least witness. -/
theorem fix_lw {T : Type} [LinearOrder T] {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ} {ξ : T}
    {J : T → T} (hwit : ∀ ψ ∈ Λ m, ∀ y, y < ξ → ∀ v : Tp T ψ.1, v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → Lw E (J y) (v.map J) ψ.2 (J x))
    {y : T} (hy : y < ξ) (hJy : J y = y) {n : ℕ} {ψ : Fml (n + 1)} (hψ : (⟨n, ψ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m) {v : Tp T n}
    (hv : v.In (fun z => z < y)) (hJv : v.map J = v) {x : T} (hx : Lw E y v ψ x) : J x = x := by
  have h := hwit ⟨n, ψ⟩ hψ y hy v hv x hx
  rw [hJy, hJv] at h
  exact h.uniq hx

end Punto

open Punto in
/-- There is a finite list of formulas with the following property. Let `J` be a map which is strictly increasing on the elements less than `ξ` and preserves the truth and the least witnesses, for a list
`Λ m` that contains the given formulas, at all levels less than `ξ`. If `J` fixes `ζ` and the elements up to `w`, and some level less than `ξ` contains an algebra on `ζ` without free sequences, then
`J` fixes all the elements less than `ζ`. -/
theorem exists_no_move : ∃ l : List (Σ n : ℕ, Fml n), ∀ {N : Type} [SetModel N] {T : Type} [Cod N T] [Small N T] [LinearOrder T] [IWO N T]
    {E : T → T → Prop} {Λ : ℕ → Ws} {m : ℕ}, Jer N E → Lad Λ m → (∀ φ ∈ l, Ok (Λ m) φ.2) → ∀ {ξ : T} {J : T → T}, Df N J →
    (∀ x y, x < y → y < ξ → J x < J y) →
    (∀ {n : ℕ} (φ : Fml n), Ok (Λ m) φ → ∀ y, y < ξ → ∀ v : Tp T n, v.In (fun z => z < y) → (Sl E y v φ ↔ Sl E (J y) (v.map J) φ)) →
    (∀ ψ ∈ Λ m, ∀ y, y < ξ → ∀ v : Tp T ψ.1, v.In (fun z => z < y) → ∀ x, Lw E y v ψ.2 x → Lw E (J y) (v.map J) ψ.2 (J x)) →
    ∀ {w ζ y : T}, y < ξ → w < y → ζ < y → J ζ = ζ → (∀ x, x ≤ w → J x = x) →
    (∃ e C H Q, (e < y ∧ C < y ∧ H < y ∧ Q < y) ∧ Th (fun z => z < y) (fun a b => a < b) E w ζ e C H Q) →
    ∀ x, x < ζ → J x = x := by
  obtain ⟨θ, hθ⟩ := thU
  obtain ⟨β, hβ⟩ := Punto.someU
  obtain ⟨tri, htri⟩ := Punto.triU
  obtain ⟨dom, hdom⟩ := Punto.domU
  obtain ⟨dos, hdos⟩ := Punto.dosU
  refine ⟨[⟨2, .ex (.ex (.ex (.ex θ)))⟩, ⟨2, β⟩, ⟨4, tri⟩, ⟨3, dom⟩, ⟨3, dos⟩], ?_⟩
  intro N _ T _ _ _ _ E Λ m hE _ hl ξ J hJ hlt hsat hwit w ζ y₁ hy₁ hwy₁ hζy₁ hJζ hw hT₁
  have oθ := hl ⟨2, .ex (.ex (.ex (.ex θ)))⟩ (by simp)
  have oβ := hl ⟨2, β⟩ (by simp)
  have otri := hl ⟨4, tri⟩ (by simp)
  have odom := hl ⟨3, dom⟩ (by simp)
  have odos := hl ⟨3, dos⟩ (by simp)
  have hEd := hE.df
  have hJw : J w = w := hw w le_rfl
  -- The statement that some level contains an algebra, as a statement about the formula.
  have hχ : ∀ y : T, Sl E y (sn (sn (nl T) w) ζ) (.ex (.ex (.ex (.ex θ)))) ↔
      ∃ e C H Q, (e < y ∧ C < y ∧ H < y ∧ Q < y) ∧ Th (fun z => z < y) (fun a b => a < b) E w ζ e C H Q := fun y => by
    constructor
    · rintro ⟨e, he, C, hC, H, hH, Q, hQ, h⟩
      exact ⟨e, C, H, Q, ⟨he, hC, hH, hQ⟩, (hθ _ _ _ _ _).2 h⟩
    · rintro ⟨e, C, H, Q, ⟨he, hC, hH, hQ⟩, h⟩
      exact ⟨e, he, C, hC, H, hH, Q, hQ, (hθ T (fun z => z < y) (fun a b => a < b) E (sn (sn (sn (sn (sn (sn (nl T) w) ζ) e) C) H) Q)).1 h⟩
  -- The least level with an algebra.
  obtain ⟨y, ⟨hwy, hζy, hχy⟩, hmin⟩ := IWO.min (M := N) (p := fun y => w < y ∧ ζ < y ∧ Sl E y (sn (sn (nl T) w) ζ) (.ex (.ex (.ex (.ex θ)))))
    (Df.and (by fun_prop) (Df.and (by fun_prop) (df_sl hEd _ Df.id (Df.const _)))) ⟨y₁, hwy₁, hζy₁, (hχ y₁).2 hT₁⟩
  have hy : y < ξ := (hmin y₁ ⟨hwy₁, hζy₁, (hχ y₁).2 hT₁⟩).trans_lt hy₁
  have hbd : ∀ a b : T, a < b → (fun z => z < b ∧ z < a) = fun z => z < a := fun a b hab =>
    funext fun z => propext ⟨And.right, fun h => ⟨h.trans hab, h⟩⟩
  have hβ' : ∀ b : T, Sl E b (sn (sn (nl T) w) ζ) β ↔ ∃ y, y < b ∧ w < y ∧ ζ < y ∧ Sl E y (sn (sn (nl T) w) ζ) (.ex (.ex (.ex (.ex θ)))) := fun b => by
    refine (hβ T (fun z => z < b) (fun a b => a < b) E (sn (sn (nl T) w) ζ)).symm.trans (exists_congr fun y => and_congr_right fun hyb => and_congr_right fun _ =>
      and_congr_right fun _ => ?_)
    rw [hχ, hbd y b hyb]
    constructor
    · rintro ⟨e, he, C, hC, H, hH, Q, hQ, h⟩
      exact ⟨e, C, H, Q, ⟨he.2, hC.2, hH.2, hQ.2⟩, h⟩
    · rintro ⟨e, C, H, Q, ⟨he, hC, hH, hQ⟩, h⟩
      exact ⟨e, ⟨he.trans hyb, he⟩, C, ⟨hC.trans hyb, hC⟩, H, ⟨hH.trans hyb, hH⟩, Q, ⟨hQ.trans hyb, hQ⟩, h⟩
  have hv₂ : Tp.In (fun z : T => z < y) (sn (sn (nl T) w) ζ) := ⟨⟨trivial, hwy⟩, hζy⟩
  have hm₂ : Tp.map J (sn (sn (nl T) w) ζ) = sn (sn (nl T) w) ζ := map_sn (map_sn rfl hJw) hJζ
  have hJy : J y = y := by
    have hle := le_of_incr hJ hlt y hy
    rcases hle.lt_or_eq with h | h
    · exfalso
      have h1 : Sl E (J y) (sn (sn (nl T) w) ζ) β := (hβ' _).2 ⟨y, h, hwy, hζy, hχy⟩
      obtain ⟨y', hy', h2, h3, h4⟩ := (hβ' y).1 ((hsat β oβ y hy _ hv₂).2 (by rw [hm₂]; exact h1))
      exact absurd (hmin y' ⟨h2, h3, h4⟩) (not_le.2 hy')
    · exact h.symm
  have hlt' : ∀ x x', x < x' → x' < y → J x < J x' := fun x x' h h' => hlt x x' h (h'.trans hy)
  have hin : ∀ x, x < y → J x < y := fun x hx => (hlt x y hx hy).trans_eq hJy
  -- The least witnesses are fixed.
  have m1 : (⟨2, .ex (.ex (.ex θ))⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m := oθ.2
  have m2 : (⟨3, .ex (.ex θ)⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m := oθ.1.2
  have m3 : (⟨4, .ex θ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m := oθ.1.1.2
  have m4 : (⟨5, θ⟩ : Σ n : ℕ, Fml (n + 1)) ∈ Λ m := oθ.1.1.1.2
  obtain ⟨e, he⟩ := exists_lw hEd (sn (sn (nl T) w) ζ) (.ex (.ex (.ex θ))) hχy
  have hJe : J e = e := fix_lw hwit hy hJy m1 hv₂ hm₂ he
  have hv₃ : Tp.In (fun z : T => z < y) (sn (sn (sn (nl T) w) ζ) e) := ⟨hv₂, he.1⟩
  have hm₃ := map_sn hm₂ hJe
  obtain ⟨C, hC⟩ := exists_lw hEd (sn (sn (sn (nl T) w) ζ) e) (.ex (.ex θ)) he.2.1
  have hJC : J C = C := fix_lw hwit hy hJy m2 hv₃ hm₃ hC
  have hv₄ : Tp.In (fun z : T => z < y) (sn (sn (sn (sn (nl T) w) ζ) e) C) := ⟨hv₃, hC.1⟩
  have hm₄ := map_sn hm₃ hJC
  obtain ⟨H, hH⟩ := exists_lw hEd (sn (sn (sn (sn (nl T) w) ζ) e) C) (.ex θ) hC.2.1
  have hJH : J H = H := fix_lw hwit hy hJy m3 hv₄ hm₄ hH
  have hv₅ : Tp.In (fun z : T => z < y) (sn (sn (sn (sn (sn (nl T) w) ζ) e) C) H) := ⟨hv₄, hH.1⟩
  have hm₅ := map_sn hm₄ hJH
  obtain ⟨Q, hQ⟩ := exists_lw hEd (sn (sn (sn (sn (sn (nl T) w) ζ) e) C) H) θ hH.2.1
  have hJQ : J Q = Q := fix_lw hwit hy hJy m4 hv₅ hm₅ hQ
  have hTh : Th (fun z => z < y) (fun a b => a < b) E w ζ e C H Q :=
    (hθ T (fun z => z < y) (fun a b => a < b) E (sn (sn (sn (sn (sn (sn (nl T) w) ζ) e) C) H) Q)).2 hQ.2.1
  -- The formulas for triples and pairs are preserved.
  refine fix_of_alg hEd hJ hlt' hin he.1 hζy hw hJe ?_ ?_ ?_ hTh
  · intro x c d hx hc hd h
    have h1 := (hsat tri otri y hy (sn (sn (sn (sn (nl T) x) c) d) H) ⟨⟨⟨⟨trivial, hx⟩, hc⟩, hd⟩, hH.1⟩).1
      ((htri T (fun z => z < y) (fun a b => a < b) E (sn (sn (sn (sn (nl T) x) c) d) H)).1 h)
    rw [hJy] at h1
    have h2 : Tri (fun z => z < y) E (J x) (J c) (J d) (J H) := (htri T (fun z => z < y) (fun a b => a < b) E _).2 h1
    rwa [hJH] at h2
  · intro n c hn hc h
    refine (hdom T (fun z => z < y) (fun a b => a < b) E (sn (sn (sn (nl T) n) c) H)).2
      ((hsat dom odom y hy (sn (sn (sn (nl T) n) c) H) ⟨⟨⟨trivial, hn⟩, hc⟩, hH.1⟩).2 ?_)
    rw [hJy]
    refine (hdom T (fun z => z < y) (fun a b => a < b) E _).1 ?_
    change ∃ x, x < y ∧ Tri (fun z => z < y) E (J n) (J c) x (J H)
    rwa [hJH]
  · intro d c hd hc h
    have h1 := (hsat dos odos y hy (sn (sn (sn (nl T) d) c) Q) ⟨⟨⟨trivial, hd⟩, hc⟩, hQ.1⟩).1
      ((hdos T (fun z => z < y) (fun a b => a < b) E (sn (sn (sn (nl T) d) c) Q)).1 h)
    rw [hJy] at h1
    have h2 : Dos (fun z => z < y) E (J d) (J c) (J Q) := (hdos T (fun z => z < y) (fun a b => a < b) E _).2 h1
    rwa [hJQ] at h2

end Interna
