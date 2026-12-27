import Interna.Base
import Puente.EtapaL
import Interna.BajaLAux2

/-!
# Free sequences in the constructible structure of a model
-/

namespace Interna
open Puente OAI.PartitionConsistency

section
variable {M : Type} [SetModel M]
attribute [local instance] modelL

namespace BajaL

/-- The natural numbers of the constructible structure are an image, over the model, of the natural numbers of the model. -/
theorem exists_om [Cod M (Om (Od M))] [Lift M (Om (Od M))] :
    ∃ e : Om M → Om (Od M), Df M e ∧ Function.Surjective e := by
  have hs : Df M (fun n : Om (Od M) => Om.succ n) := lift_fun (by fun_prop)
  obtain ⟨e, he, h0, h1⟩ := Om.rec_ex' (M := M) (Om.zero (M := Od M)) (F := fun _ y => Om.succ y)
    (hs.comp (f := fun z : Om M × Om (Od M) => z.2) (by fun_prop))
  have hw : IWO M (Om (Od M)) := iwo_lift
  refine ⟨e, he, IWO.ind (M := M) (p := fun k => ∃ n, e n = k) (by fun_prop) fun k ih => ?_⟩
  rcases Om.cases k with rfl | ⟨k, rfl⟩
  · exact ⟨_, h0⟩
  · obtain ⟨n, rfl⟩ := ih k (Om.lt_succ_self k)
    exact ⟨_, h1 n⟩

/-- A nonempty well-ordered set `T` of the model with free sequences: a well-ordered set of the constructible structure that
receives a strictly increasing map from `T` has free sequences in the constructible structure. -/
theorem free_of_map {T W : Type} [Cod M T] [Small M T] [LinearOrder T] [Nonempty T] (h : Free M T)
    [Cod (Od M) W] [Small (Od M) W] [LinearOrder W] [IWO (Od M) W] {j : T → W} (hj : Df M (fun t => (cd (j t) : Od M)))
    (hjs : StrictMono j) : Free (Od M) W := by
  intro F
  let _ : Cod M W := up W
  let _ : Cod M (Om (Od M)) := up (Om (Od M))
  let _ : Cod M (Fn (Od M) W Prop) := up (Fn (Od M) W Prop)
  have : Lift M W := up_lift W
  have : Lift M (Om (Od M)) := up_lift _
  have : Lift M (Fn (Od M) W Prop) := up_lift _
  obtain ⟨e, he, hes⟩ := exists_om (M := M)
  obtain ⟨w, S, hS, h1, h2, h3⟩ := branch_of_free (N := M) h (df_to hj) hjs (A := Fn (Od M) W Prop)
    (ap := fun s x => s x) (lift_pred (by fun_prop)) (fun s t hst => Fn.ext' fun x => propext (hst x))
    ⟨⟨fun _ => False, by fun_prop⟩, fun _ => id⟩ (fun s x => ⟨⟨fun y => s y ∨ y = x, by fun_prop⟩, fun _ => Iff.rfl⟩)
    he hes (F := fun s k => F (s, k)) (lift_fun (f := fun z : Fn (Od M) W Prop × Om (Od M) => F (z.1, z.2)) (by fun_prop))
  obtain ⟨s, hs, _, hs'⟩ := exists_branch (df_nx F) hS fun n =>
    ⟨w n, h1 n, h2 n, fun x t k hx _ ht => h3 _ x t k hx ht⟩
  exact free_of_branch F hs hs'

end BajaL

/-- If a nonempty well-ordered set of the model `M` has free sequences, then so has some nonempty well-ordered set of the constructible structure
of `M`. -/
theorem free_L {T : Type} [Cod M T] [Small M T] [LinearOrder T] [IWO M T] (hne : Nonempty T) (h : Free M T) :
    ∃ (W : Type) (_ : Cod (Od M) W) (_ : Small (Od M) W) (_ : LinearOrder W) (_ : IWO (Od M) W), Nonempty W ∧ Free (Od M) W := by
  obtain ⟨W, _, _, _, _, j, hj, hjs⟩ := BajaL.exists_target (M := M) (T := T)
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, hne.map j, BajaL.free_of_map h hj hjs⟩

end

end Interna
