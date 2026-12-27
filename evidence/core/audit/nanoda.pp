theorem Interna.Equiconsistencia.consistent_of_L :
  forall {A B : OAI.PartitionConsistency.Sentence},
  (forall (M : Type 0) [inst._@.Interna.Equiconsistencia.2962704770._hygCtx._hyg.11 : Puente.SetModel M],
    OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 A → OAI.PartitionConsistency.Formula.Realize Puente.EE Fin.elim0 B) →
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton A)) → OAI.PartitionConsistency.Consistent
    (Max.max Erdos1176.Sent.ZFC (Singleton.singleton B)) :=
  _

theorem Interna.Equiconsistencia.derives_itp_over :
  forall {A B : OAI.PartitionConsistency.Sentence},
  (forall (M : Type 0) [inst._@.Interna.Equiconsistencia.2962704770._hygCtx._hyg.11 : Puente.SetModel M],
    OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 A → OAI.PartitionConsistency.Formula.Realize Puente.EE Fin.elim0 B) →
  (forall {φ : OAI.PartitionConsistency.Sentence},
  OAI.PartitionConsistency.Derives (Max.max Erdos1176.Sent.ZFC (Singleton.singleton B)) φ → OAI.PartitionConsistency.Derives
    (Max.max Erdos1176.Sent.ZFC (Singleton.singleton A)) (Puente.itp φ)) :=
  _

theorem Interna.Equiconsistencia.erd_L :
  forall {M inst._@.Interna.Equiconsistencia.209598188._hygCtx._hyg.3 T : Type 0}
    [inst._@.Interna.Equiconsistencia.209598188._hygCtx._hyg.7 : Puente.Cod M T]
    [inst._@.Interna.Equiconsistencia.209598188._hygCtx._hyg.11 : Puente.Small M T]
    [inst._@.Interna.Equiconsistencia.209598188._hygCtx._hyg.17 : LinearOrder T]
    [inst._@.Interna.Equiconsistencia.209598188._hygCtx._hyg.20 : Puente.IWO M T],
  Nonempty T → Interna.Free M T → OAI.PartitionConsistency.Formula.Realize Puente.EE Fin.elim0 Interna.ERD :=
  _

theorem Interna.Equiconsistencia.erd_derives_forceable_both :
  OAI.PartitionConsistency.Derives (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.conj Puente.GCH Interna.ERD)))
    (Puente.forceable (OAI.PartitionConsistency.Formula.conj Interna.UNI Interna.PC)) :=
  _

theorem Interna.Equiconsistencia.erd_of :
  forall {N inst._@.Interna.Equiconsistencia.796315506._hygCtx._hyg.3 α : Type 0}
    [inst._@.Interna.Equiconsistencia.796315506._hygCtx._hyg.7 : Puente.Cod N α]
    [inst._@.Interna.Equiconsistencia.796315506._hygCtx._hyg.11 : Puente.Small N α],
  Nonempty α → Interna.Erd N α → OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.ERD :=
  _

theorem Interna.Equiconsistencia.exists_free :
  forall {N : Type 0} [inst._@.Interna.Equiconsistencia.2656679969._hygCtx._hyg.3 : Puente.SetModel N],
  OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.UNI → OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0
      Interna.PC →
  Exists
    (fun (T : Type 0) =>
    Exists
      (fun (x._@.Interna.Equiconsistencia.2656679969._hygCtx._hyg.33 : Puente.Cod N T) =>
      Exists
        (fun (x._@.Interna.Equiconsistencia.2656679969._hygCtx._hyg.42 : Puente.Small N T) =>
        Exists
          (fun (x._@.Interna.Equiconsistencia.2656679969._hygCtx._hyg.53 : LinearOrder T) =>
          Exists (fun (x._@.Interna.Equiconsistencia.2656679969._hygCtx._hyg.61 : Puente.IWO N T) => And (Nonempty T) (Interna.Free N T)))))) :=
  _

theorem Interna.Equiconsistencia.exists_free_reg :
  forall {N : Type 0} [inst._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.3 : Puente.SetModel N],
  OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.ERD → Exists
    (fun (T : Type 0) =>
    Exists
      (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.26 : Puente.Cod N T) =>
      Exists
        (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.35 : Puente.Small N T) =>
        Exists
          (fun (K : Type 0) =>
          Exists
            (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.52 : Puente.Cod N K) =>
            Exists
              (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.61 : Puente.Small N K) =>
              Exists
                (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.72 : LinearOrder K) =>
                Exists
                  (fun (x._@.Interna.Equiconsistencia.3680722900._hygCtx._hyg.80 : Puente.IWO N K) => And (Interna.Reg N T K) (Interna.Free N K))))))))) :=
  _

theorem Interna.Equiconsistencia.exists_succ :
  forall {N inst._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.3 T : Type 0}
    [inst._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.7 : Puente.Cod N T]
    [inst._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.11 : Puente.Small N T],
  Puente.Emb N (Puente.Om N) T → Exists
    (fun (K : Type 0) =>
    Exists
      (fun (x._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.37 : Puente.Cod N K) =>
      Exists
        (fun (x._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.46 : Puente.Small N K) =>
        Exists
          (fun (x._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.57 : LinearOrder K) =>
          Exists
            (fun (x._@.Interna.Equiconsistencia.3954506665._hygCtx._hyg.65 : Puente.IWO N K) =>
            And (Interna.Reg N T K) (And (Puente.Emb N T K) (And (Not (Puente.Emb N K T)) (Puente.Emb N K (Puente.Fn N T Sort 0))))))))) :=
  _

theorem Interna.Equiconsistencia.ext_models :
  forall {M inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.3 T K : Type 0}
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.8 : Puente.Cod M T]
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.12 : Puente.Small M T]
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.18 : Puente.Cod M K]
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.22 : Puente.Small M K]
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.28 : LinearOrder K]
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.31 : Puente.IWO M K],
  Puente.Gch M → Interna.Reg M T K → Interna.Free M K → (forall (G : OAI.PartitionConsistency.ForcingQuotient.GenericFilter (Interna.Coh M K))
    [inst._@.Interna.Equiconsistencia.794313910._hygCtx._hyg.50 : Fact (Puente.Gen M G)],
  OAI.PartitionConsistency.Formula.Realize (Puente.EN G) Fin.elim0 (OAI.PartitionConsistency.Formula.conj Interna.UNI Interna.PC)) :=
  _

theorem Interna.Equiconsistencia.gch_L' :
  forall {M : Type 0} [inst._@.Interna.Equiconsistencia.3809706275._hygCtx._hyg.3 : Puente.SetModel M],
  OAI.PartitionConsistency.Formula.Realize Puente.EE Fin.elim0 Puente.GCH :=
  _

theorem Interna.Equiconsistencia.pc_of :
  forall {N inst._@.Interna.Equiconsistencia.2091483798._hygCtx._hyg.3 α : Type 0}
    [inst._@.Interna.Equiconsistencia.2091483798._hygCtx._hyg.7 : Puente.Cod N α]
    [inst._@.Interna.Equiconsistencia.2091483798._hygCtx._hyg.11 : Puente.Small N α],
  Puente.Emb N (Puente.Om N) α → (forall (y : N),
    Puente.Emb N α (Puente.El y) → Puente.Emb N (Puente.El y) (Puente.Fn N α Sort 0) → Or (Puente.Emb N (Puente.El y) α)
      (Puente.Emb N (Puente.Fn N α Sort 0) (Puente.El y))) →
  OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.PC :=
  _

theorem Interna.Fidelidad.coe_mem_fs.{u} :
  forall {X : ZFSet} {s : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))} {x : Subtype (fun (x : ZFSet) => Membership.mem X x)},
  Iff (Membership.mem (Interna.Fidelidad.fs s) (Subtype.val x)) (Membership.mem s x) :=
  _

theorem Interna.Fidelidad.erdosOn_iff.{u} (X : ZFSet) :
  Iff
    (forall (C : ZFSet),
    Exists
      (fun (H : ZFSet) =>
      And (LE.le H X)
        (And (Not (Finite (Subtype (fun (x : ZFSet) => Membership.mem H x))))
          (forall (s t : ZFSet),
          LE.le s H → LE.le t H → Finite (Subtype (fun (x : ZFSet) => Membership.mem s x)) → Finite
              (Subtype (fun (x : ZFSet) => Membership.mem t x)) →
          Nonempty (Equiv (Subtype (fun (x : ZFSet) => Membership.mem s x)) (Subtype (fun (x : ZFSet) => Membership.mem t x))) → Iff (Membership.mem C s)
            (Membership.mem C t))))) (Interna.Fidelidad.ErdosOn (Subtype (fun (x : ZFSet) => Membership.mem X x))) :=
  _

theorem Interna.Fidelidad.erdosOn_of_equiv.{u w} :
  forall {V : Type w} {W : Type u}, Equiv V W → Interna.Fidelidad.ErdosOn V → Interna.Fidelidad.ErdosOn W :=
  _

theorem Interna.Fidelidad.exists_fs.{u} :
  forall {X a : ZFSet},
  LE.le a X → Finite (Subtype (fun (x : ZFSet) => Membership.mem a x)) → Exists
    (fun (s : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))) => Eq (Interna.Fidelidad.fs s) a) :=
  _

theorem Interna.Fidelidad.exists_isomorphism.{u} :
  forall {a b : ZFSet},
  Iff
    (Exists
      (fun (f : ZFSet) =>
      And (Interna.Fidelidad.BijZ f a b)
        (forall (x : ZFSet) (a._@._internal._hyg.0 : Membership.mem a x) (y a._@._internal._hyg.0 z w : ZFSet),
        Membership.mem f (ZFSet.pair x z) → Membership.mem f (ZFSet.pair y w) → Iff (Membership.mem y x) (Membership.mem w z))))
    (Exists
      (fun (g : Equiv (Subtype (fun (x : ZFSet) => Membership.mem a x)) (Subtype (fun (x : ZFSet) => Membership.mem b x))) =>
      forall (x y : Subtype (fun (x : ZFSet) => Membership.mem a x)),
      Iff (Membership.mem (Subtype.val y) (Subtype.val x)) (Membership.mem (Subtype.val (DFunLike.coe g y)) (Subtype.val (DFunLike.coe g x))))) :=
  _

theorem Interna.Fidelidad.exists_path.{u} :
  forall {a e : ZFSet},
  Iff
    (Exists
      (fun (f : ZFSet) =>
      And (Interna.Fidelidad.InjZ f Interna.Fidelidad.om a)
        (forall (m a._@._internal._hyg.0 m' x y : ZFSet),
        Eq m' (Insert.insert m m) → Membership.mem f (ZFSet.pair m x) → Membership.mem f (ZFSet.pair m' y) → Membership.mem e
          (Insert.insert x (Singleton.singleton y)))))
    (Exists
      (fun (g : Nat → Subtype (fun (x : ZFSet) => Membership.mem a x)) =>
      And (Function.Injective g)
        (forall (k : Nat), Membership.mem e (Insert.insert (Subtype.val (g k)) (Singleton.singleton (Subtype.val (g (HAdd.hAdd k (OfNat.ofNat 1))))))))) :=
  _

theorem Interna.Fidelidad.exists_same_graph.{u} :
  forall {α : Ordinal} (e : ZFSet), Exists (fun (G : SimpleGraph (Ordinal.ToType α)) => Interna.Fidelidad.Same G e) :=
  _

theorem Interna.Fidelidad.exists_same_set.{u} :
  forall {α : Ordinal} (G : SimpleGraph (Ordinal.ToType α)), Exists (fun (e : ZFSet) => Interna.Fidelidad.Same G e) :=
  _

theorem Interna.Fidelidad.finite_fs.{u} :
  forall {X : ZFSet} (s : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))),
  Finite (Subtype (fun (x : ZFSet) => Membership.mem (Interna.Fidelidad.fs s) x)) :=
  _

theorem Interna.Fidelidad.fs_equiv.{u} :
  forall {X : ZFSet} (s : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))),
  Nonempty
    (Equiv (Subtype (fun (x : Subtype (fun (x : ZFSet) => Membership.mem X x)) => Membership.mem s x))
      (Subtype (fun (x : ZFSet) => Membership.mem (Interna.Fidelidad.fs s) x))) :=
  _

theorem Interna.Fidelidad.fs_equiv_iff.{u} :
  forall {X : ZFSet} (s t : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))),
  Iff
    (Nonempty
      (Equiv (Subtype (fun (x : ZFSet) => Membership.mem (Interna.Fidelidad.fs s) x))
        (Subtype (fun (x : ZFSet) => Membership.mem (Interna.Fidelidad.fs t) x)))) (Eq (Finset.card s) (Finset.card t)) :=
  _

theorem Interna.Fidelidad.fs_injective.{u} : forall {X : ZFSet}, Function.Injective Interna.Fidelidad.fs := _

theorem Interna.Fidelidad.ix_mem.{u} :
  forall {α : Ordinal} (s t : Ordinal.ToType α),
  Iff (Membership.mem (Subtype.val (DFunLike.coe (Interna.Fidelidad.ix α) t)) (Subtype.val (DFunLike.coe (Interna.Fidelidad.ix α) s))) (LT.lt s t) :=
  _

theorem Interna.Fidelidad.mem_fs.{u} :
  forall {X : ZFSet} {s : Finset (Subtype (fun (x : ZFSet) => Membership.mem X x))} {z : ZFSet},
  Iff (Membership.mem (Interna.Fidelidad.fs s) z)
    (Exists (fun (x : Subtype (fun (x : ZFSet) => Membership.mem X x)) => And (Membership.mem s x) (Eq (Subtype.val x) z))) :=
  _

theorem Interna.Fidelidad.nu_succ.{u} (k : Nat) :
  Eq (Subtype.val (DFunLike.coe Interna.Fidelidad.nu (HAdd.hAdd k (OfNat.ofNat 1))))
    (Insert.insert (Subtype.val (DFunLike.coe Interna.Fidelidad.nu k)) (Subtype.val (DFunLike.coe Interna.Fidelidad.nu k))) :=
  _

theorem Interna.Fidelidad.read_ERD.{u} :
  Iff (OAI.PartitionConsistency.Formula.Realize OAI.PartitionConsistency.ZFUniverse.E Fin.elim0 Interna.ERD)
    (Exists
      (fun (X : ZFSet) =>
      forall (C : ZFSet),
      Exists
        (fun (H : ZFSet) =>
        And (LE.le H X)
          (And (Not (Finite (Subtype (fun (x : ZFSet) => Membership.mem H x))))
            (forall (s t : ZFSet),
            LE.le s H → LE.le t H → Finite (Subtype (fun (x : ZFSet) => Membership.mem s x)) → Finite
                (Subtype (fun (x : ZFSet) => Membership.mem t x)) →
            Nonempty (Equiv (Subtype (fun (x : ZFSet) => Membership.mem s x)) (Subtype (fun (x : ZFSet) => Membership.mem t x))) → Iff
              (Membership.mem C s) (Membership.mem C t)))))) :=
  _

theorem Interna.Fidelidad.read_UNI.{u} :
  Iff (OAI.PartitionConsistency.Formula.Realize OAI.PartitionConsistency.ZFUniverse.E Fin.elim0 Interna.UNI)
    (forall (α : Ordinal),
    Order.IsSuccLimit α → (forall (e : ZFSet),
    Or
      (Exists
        (fun (g : Nat → Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)) =>
        And (Function.Injective g)
          (forall (k : Nat), Membership.mem e (Insert.insert (Subtype.val (g k)) (Singleton.singleton (Subtype.val (g (HAdd.hAdd k (OfNat.ofNat 1)))))))))
      (Exists
        (fun (Y : ZFSet) =>
        And (LE.le Y (Ordinal.toZFSet α))
          (And
            (forall (x : ZFSet) (a._@._internal._hyg.0 : Membership.mem Y x) (y : ZFSet),
            Membership.mem Y y → Ne x y → Not (Membership.mem e (Insert.insert x (Singleton.singleton y))))
            (Exists
              (fun (g : Equiv (Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)) (Subtype (fun (x : ZFSet) => Membership.mem Y x))) =>
              forall (x y : Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)),
              Iff (Membership.mem (Subtype.val y) (Subtype.val x))
                (Membership.mem (Subtype.val (DFunLike.coe g y)) (Subtype.val (DFunLike.coe g x)))))))))) :=
  _

theorem Interna.Fidelidad.realize_ERD_iff.{u} :
  Iff
    (OAI.PartitionConsistency.Formula.Realize
      (fun (x1._@.OAI.SetTheory.PartitionConsistency.Logic.GroundModels.3643295666._hygCtx._hyg.9 a : ZFSet) =>
      Membership.mem a x1._@.OAI.SetTheory.PartitionConsistency.Logic.GroundModels.3643295666._hygCtx._hyg.9) Fin.elim0 Interna.ERD)
    (Exists (fun (θ : Cardinal) => RaylessOrdinals.ErdosRelation θ)) :=
  _

theorem Interna.Fidelidad.realize_UNI_iff.{u} :
  Iff
    (OAI.PartitionConsistency.Formula.Realize
      (fun (x1._@.OAI.SetTheory.PartitionConsistency.Logic.GroundModels.3643295666._hygCtx._hyg.9 a : ZFSet) =>
      Membership.mem a x1._@.OAI.SetTheory.PartitionConsistency.Logic.GroundModels.3643295666._hygCtx._hyg.9) Fin.elim0 Interna.UNI)
    RaylessOrdinals.Universal :=
  _

theorem Interna.Fidelidad.same_iff.{u} :
  forall {α : Ordinal} {G : SimpleGraph (Ordinal.ToType α)} {e : ZFSet},
  Interna.Fidelidad.Same G e → Iff
    (Or
      (Exists
        (fun (g : Nat → Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)) =>
        And (Function.Injective g)
          (forall (k : Nat), Membership.mem e (Insert.insert (Subtype.val (g k)) (Singleton.singleton (Subtype.val (g (HAdd.hAdd k (OfNat.ofNat 1)))))))))
      (Exists
        (fun (a : ZFSet) =>
        And (LE.le a (Ordinal.toZFSet α))
          (And
            (forall (x : ZFSet) (a._@._internal._hyg.0 : Membership.mem a x) (y : ZFSet),
            Membership.mem a y → Ne x y → Not (Membership.mem e (Insert.insert x (Singleton.singleton y))))
            (Exists
              (fun (g : Equiv (Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)) (Subtype (fun (x : ZFSet) => Membership.mem a x))) =>
              forall (x y : Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)),
              Iff (Membership.mem (Subtype.val y) (Subtype.val x)) (Membership.mem (Subtype.val (DFunLike.coe g y)) (Subtype.val (DFunLike.coe g x)))))))))
    (Or
      (Exists
        (fun (f : Nat → Ordinal.ToType α) => And (Function.Injective f) (forall (n : Nat), SimpleGraph.Adj G (f n) (f (HAdd.hAdd n (OfNat.ofNat 1))))))
      (Exists
        (fun (s : Set (Ordinal.ToType α)) =>
        And (SimpleGraph.IsIndepSet G s)
          (Eq
            (Ordinal.type
              (fun (x1._@.Interna.Fidelidad.1551793197._hygCtx._hyg.270 x2._@.Interna.Fidelidad.1551793197._hygCtx._hyg.270 : Set.Elem s) =>
              LT.lt x1._@.Interna.Fidelidad.1551793197._hygCtx._hyg.270 x2._@.Interna.Fidelidad.1551793197._hygCtx._hyg.270)) α)))) :=
  _

theorem Interna.Fidelidad.type_iff.{u} :
  forall {α : Ordinal} {Y : ZFSet} {s : Set (Ordinal.ToType α)},
  LE.le Y (Ordinal.toZFSet α) → (forall (t : Ordinal.ToType α),
    Iff (Membership.mem s t) (Membership.mem Y (Subtype.val (DFunLike.coe (Interna.Fidelidad.ix α) t)))) →
  Iff
    (Exists
      (fun (g : Equiv (Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)) (Subtype (fun (x : ZFSet) => Membership.mem Y x))) =>
      forall (x y : Subtype (fun (x : ZFSet) => Membership.mem (Ordinal.toZFSet α) x)),
      Iff (Membership.mem (Subtype.val y) (Subtype.val x)) (Membership.mem (Subtype.val (DFunLike.coe g y)) (Subtype.val (DFunLike.coe g x)))))
    (Eq
      (Ordinal.type
        (fun (x1._@.Interna.Fidelidad.2600516377._hygCtx._hyg.85 x2._@.Interna.Fidelidad.2600516377._hygCtx._hyg.85 : Set.Elem s) =>
        LT.lt x1._@.Interna.Fidelidad.2600516377._hygCtx._hyg.85 x2._@.Interna.Fidelidad.2600516377._hygCtx._hyg.85)) α) :=
  _

theorem Interna.Fidelidad.zpair_cases.{u} :
  forall {a b c d : ZFSet},
  Eq (Insert.insert a (Singleton.singleton b)) (Insert.insert c (Singleton.singleton d)) → Or (And (Eq a c) (Eq b d)) (And (Eq a d) (Eq b c)) :=
  _

theorem Interna.Fidelidad.zpair_comm.{u} (a b : ZFSet) : Eq (Insert.insert a (Singleton.singleton b)) (Insert.insert b (Singleton.singleton a)) := _

theorem Interna.Final.coh_ne (M K : Type 0) :
  forall [inst._@.Interna.Final.999698212._hygCtx._hyg.4 : Puente.SetModel M] [inst._@.Interna.Final.999698212._hygCtx._hyg.7 : Puente.Cod M K]
    [inst._@.Interna.Final.999698212._hygCtx._hyg.11 : Puente.Small M K] [hK : Nonempty K],
  Nonempty (Interna.Coh M K) :=
  _

theorem Interna.Final.exists_reg :
  forall {M inst._@.Interna.Final.814230128._hygCtx._hyg.3 T : Type 0} [inst._@.Interna.Final.814230128._hygCtx._hyg.7 : Puente.Cod M T]
    [inst._@.Interna.Final.814230128._hygCtx._hyg.11 : Puente.Small M T],
  Puente.Emb M (Puente.Om M) T → Exists
    (fun (K : Type 0) =>
    Exists
      (fun (x._@.Interna.Final.814230128._hygCtx._hyg.37 : Puente.Cod M K) =>
      Exists
        (fun (x._@.Interna.Final.814230128._hygCtx._hyg.46 : Puente.Small M K) =>
        Exists
          (fun (x._@.Interna.Final.814230128._hygCtx._hyg.57 : LinearOrder K) =>
          Exists (fun (x._@.Interna.Final.814230128._hygCtx._hyg.65 : Puente.IWO M K) => Interna.Reg M T K))))) :=
  _

theorem Interna.Final.forced_uni :
  forall {M inst._@.Interna.Final.1415287023._hygCtx._hyg.3 inst._@.Interna.Final.1415287023._hygCtx._hyg.6 T : Type 0}
    [inst._@.Interna.Final.1415287023._hygCtx._hyg.10 : Puente.Cod M T] [inst._@.Interna.Final.1415287023._hygCtx._hyg.14 : Puente.Small M T],
  Nonempty T → Interna.Erd M T → Exists
    (fun (P₀ : M) => Exists (fun (R : M) => Exists (fun (h : Puente.IsOrd P₀ R) => Puente.Forced _ Interna.UNI))) :=
  _

theorem Interna.Final.uni_ext :
  forall {M inst._@.Interna.Final.945445425._hygCtx._hyg.3 T K : Type 0} [inst._@.Interna.Final.945445425._hygCtx._hyg.8 : Puente.Cod M T]
    [inst._@.Interna.Final.945445425._hygCtx._hyg.12 : Puente.Small M T] [inst._@.Interna.Final.945445425._hygCtx._hyg.18 : Puente.Cod M K]
    [inst._@.Interna.Final.945445425._hygCtx._hyg.22 : Puente.Small M K] [inst._@.Interna.Final.945445425._hygCtx._hyg.28 : LinearOrder K]
    [inst._@.Interna.Final.945445425._hygCtx._hyg.31 : Puente.IWO M K],
  Interna.Erd M T → Interna.Reg M T K → (forall {G : OAI.PartitionConsistency.ForcingQuotient.GenericFilter (Interna.Coh M K)}
    [inst._@.Interna.Final.945445425._hygCtx._hyg.48 : Fact (Puente.Gen M G)],
  Interna.Uni (Puente.Ext M G)) :=
  _

theorem Interna.Proves.realize.{u_1} :
  forall {T : OAI.PartitionConsistency.Theory} {φ : OAI.PartitionConsistency.Sentence} (h : Interna.Proves T φ) {M : Type u_1}
    [inst._@.Interna.Independencia.2474384835._hygCtx._hyg.8 : Nonempty M] {E : M → M → Sort 0},
  OAI.PartitionConsistency.Models E T → OAI.PartitionConsistency.Formula.Realize E Fin.elim0 φ :=
  _

theorem Interna.consistent_ERD (h :
    OAI.PartitionConsistency.Consistent
      (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.conj Interna.UNI Interna.PC)))) :
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD)) :=
  _

theorem Interna.consistent_ERD_of_UNI (h : OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.UNI))) :
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD)) :=
  _

theorem Interna.consistent_UNI_PC (h : OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD))) :
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.conj Interna.UNI Interna.PC))) :=
  _

theorem Interna.consistent_UNI_of_erdosRelation.{u} :
  forall {θ : Cardinal},
  RaylessOrdinals.ErdosRelation θ → OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.UNI)) :=
  _

theorem Interna.consistent_not_UNI (h : OAI.PartitionConsistency.Consistent Erdos1176.Sent.ZFC) :
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.neg Interna.UNI))) :=
  _

theorem Interna.equiconsistency :
  Iff (OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD)))
    (OAI.PartitionConsistency.Consistent
      (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.conj Interna.UNI Interna.PC)))) :=
  _

theorem Interna.equiconsistency_UNI_ERD :
  Iff (OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD)))
    (OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.UNI))) :=
  _

theorem Interna.erd_L_of_uni :
  forall {N : Type 0} [inst._@.Interna.Fuerza.2965746552._hygCtx._hyg.3 : Puente.SetModel N],
  Interna.Uni N → OAI.PartitionConsistency.Formula.Realize Puente.EE Fin.elim0 Interna.ERD :=
  _

theorem Interna.erd_derives_forceable :
  OAI.PartitionConsistency.Derives (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD)) (Puente.forceable Interna.UNI) :=
  _

theorem Interna.free_L_of_uni :
  forall {N : Type 0} [inst._@.Interna.Fuerza.399450835._hygCtx._hyg.3 : Puente.SetModel N],
  Interna.Uni N → Exists
    (fun (W : Type 0) =>
    Exists
      (fun (x._@.Interna.Fuerza.399450835._hygCtx._hyg.21 : Puente.Cod (Puente.Od N) W) =>
      Exists
        (fun (x._@.Interna.Fuerza.399450835._hygCtx._hyg.33 : Puente.Small (Puente.Od N) W) =>
        Exists
          (fun (x._@.Interna.Fuerza.399450835._hygCtx._hyg.50 : LinearOrder W) =>
          Exists
            (fun (x._@.Interna.Fuerza.399450835._hygCtx._hyg.58 : Puente.IWO (Puente.Od N) W) => And (Nonempty W) (Interna.Free (Puente.Od N) W)))))) :=
  _

theorem Interna.not_proves_UNI : Not (Interna.Proves Erdos1176.Sent.ZFC Interna.UNI) := _

theorem Interna.not_proves_of_consistent :
  forall {φ : OAI.PartitionConsistency.Sentence},
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton (OAI.PartitionConsistency.Formula.neg φ))) → Not
    (Interna.Proves Erdos1176.Sent.ZFC φ) :=
  _

theorem Interna.not_refutes_UNI (h : OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD))) :
  Not (Interna.Proves Erdos1176.Sent.ZFC (OAI.PartitionConsistency.Formula.neg Interna.UNI)) :=
  _

theorem Interna.not_refutes_UNI_iff :
  Iff (Not (Interna.Proves Erdos1176.Sent.ZFC (OAI.PartitionConsistency.Formula.neg Interna.UNI)))
    (OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD))) :=
  _

theorem Interna.not_refutes_of_consistent :
  forall {φ : OAI.PartitionConsistency.Sentence},
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton φ)) → Not
    (Interna.Proves Erdos1176.Sent.ZFC (OAI.PartitionConsistency.Formula.neg φ)) :=
  _

theorem Interna.realize_ERD :
  forall {N : Type 0} [inst._@.Interna.Sentencias.2490225002._hygCtx._hyg.3 : Puente.SetModel N],
  Iff (OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.ERD)
    (Exists (fun (x : N) => And (Nonempty (Puente.El x)) (Interna.Erd N (Puente.El x)))) :=
  _

theorem Interna.realize_PC :
  forall {N : Type 0} [inst._@.Interna.Equiconsistencia.3990021182._hygCtx._hyg.3 : Puente.SetModel N],
  Iff (OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.PC)
    (Exists
      (fun (x : N) =>
      And (Puente.Emb N (Puente.Om N) (Puente.El x))
        (forall (y : N),
        Puente.Emb N (Puente.El x) (Puente.El y) → Puente.Emb N (Puente.El y) (Puente.Fn N (Puente.El x) Sort 0) → Or
          (Puente.Emb N (Puente.El y) (Puente.El x)) (Puente.Emb N (Puente.Fn N (Puente.El x) Sort 0) (Puente.El y))))) :=
  _

theorem Interna.realize_UNI :
  forall {N : Type 0} [inst._@.Interna.Sentencias.1711356616._hygCtx._hyg.3 : Puente.SetModel N],
  Iff (OAI.PartitionConsistency.Formula.Realize Puente.SetModel.E Fin.elim0 Interna.UNI) (Interna.Uni N) :=
  _

theorem Interna.relative_consistency (h : OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.ERD))) :
  OAI.PartitionConsistency.Consistent (Max.max Erdos1176.Sent.ZFC (Singleton.singleton Interna.UNI)) :=
  _

theorem RaylessOrdinals.Ascent.exists_large_bounded.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → (forall {δ : Ordinal} (hcof : LT.lt (Ordinal.cof δ) κ) (w : RaylessOrdinals.Ix κ → Ordinal),
  (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) δ) → Exists
    (fun (c : Ordinal) => And (LT.lt c δ) (LE.le κ (Cardinal.mk (Set.Elem (Set.ofPred (fun (i : RaylessOrdinals.Ix κ) => LE.le (w i) c))))))) :=
  _

theorem RaylessOrdinals.Ascent.exists_map_of_const.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {δ c : Ordinal},
  (forall (A : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Ascent.1481565998._hygCtx._hyg.30 : Set.Elem A) => c) δ) →
  (forall (a : Ordinal),
  LE.le a (HAdd.hAdd δ (OfNat.ofNat 1)) → LE.le (Ordinal.card a) κ → Exists
    (fun (F : Ordinal → Finset (RaylessOrdinals.Ix κ)) =>
    forall (i : RaylessOrdinals.Ix κ),
    RaylessOrdinals.Ascent.TypeBelow (Set.ofPred (fun (x : Ordinal) => And (LT.lt x (HPow.hPow (Cardinal.ord κ) a)) (Not (Membership.mem (F x) i))))
      (HPow.hPow (Cardinal.ord κ) (HAdd.hAdd c (OfNat.ofNat 3))))) :=
  _

theorem RaylessOrdinals.Ascent.rank_const_of_large_bounded.{u} :
  forall {κ : Cardinal} {δ c : Ordinal} (w : RaylessOrdinals.Ix κ → Ordinal),
  (forall (A : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) δ) →
  LE.le κ (Cardinal.mk (Set.Elem (Set.ofPred (fun (i : RaylessOrdinals.Ix κ) => LE.le (w i) c)))) → (forall (A : Set (RaylessOrdinals.Ix κ)),
  LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Ascent.466053422._hygCtx._hyg.73 : Set.Elem A) => c) δ) :=
  _

theorem RaylessOrdinals.Ascent.setMapping_limit.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {δ : Ordinal},
  Order.IsSuccLimit δ → LE.le (Ordinal.card δ) κ → LE.le κ (Ordinal.cof δ) → (forall (w : RaylessOrdinals.Ix κ → Ordinal),
  (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) δ) → (forall (A : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) δ) →
  RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) δ)) :=
  _

theorem RaylessOrdinals.Ascent.setMapping_smallCof.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {δ e : Ordinal},
  Order.IsSuccLimit δ → LT.lt (Ordinal.cof δ) κ → LE.le δ e → LE.le e (HAdd.hAdd δ (OfNat.ofNat 1)) → LE.le (Ordinal.card e) κ →
  (forall (w : RaylessOrdinals.Ix κ → Ordinal),
  (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) δ) → (forall (A : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) δ) →
  RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) e)) :=
  _

theorem RaylessOrdinals.Ascent.setMapping_succ.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {b : Ordinal},
  LE.le Ordinal.omega0 b → LE.le (Ordinal.card (HAdd.hAdd b (OfNat.ofNat 1))) κ → (Order.IsSuccLimit b → LE.le κ (Ordinal.cof b)) → (forall (A :
        Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Ascent.466053422._hygCtx._hyg.73 : Set.Elem A) => b)
      (HAdd.hAdd b (OfNat.ofNat 1))) →
  RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) (HAdd.hAdd b (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.Clocks.ChainBound.add.{u} :
  forall {κ : Cardinal} {ζ ξ : Ordinal},
  LE.le Cardinal.aleph0 κ → Not (RaylessOrdinals.Dominated κ) → (forall {P Q : Nat},
  RaylessOrdinals.Clocks.ChainBound κ ζ P → RaylessOrdinals.Clocks.ChainBound κ ξ Q → RaylessOrdinals.Clocks.ChainBound κ (HAdd.hAdd ζ ξ)
    (HAdd.hAdd P Q)) :=
  _

theorem RaylessOrdinals.Clocks.Full.anti.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1825977543._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1825977543._hygCtx._hyg.6 : WellFoundedLT V] {η ζ : Ordinal} {S : Set V},
  RaylessOrdinals.Clocks.Full η S → LE.le ζ η → RaylessOrdinals.Clocks.Full ζ S :=
  _

theorem RaylessOrdinals.Clocks.Full.card_le.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.3005986202._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.3005986202._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal} {S : Set V},
  RaylessOrdinals.Clocks.Full η S → LE.le (Ordinal.card (HPow.hPow Ordinal.omega0 η)) (Cardinal.mk V) :=
  _

theorem RaylessOrdinals.Clocks.Full.exists_blocks.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.2813348518._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.2813348518._hygCtx._hyg.6 : WellFoundedLT V] {ζ ξ : Ordinal} {S : Set V},
  RaylessOrdinals.Clocks.Full (HAdd.hAdd ζ ξ) S → Exists
    (fun (B : Ordinal.ToType (HPow.hPow Ordinal.omega0 ξ) → Set V) =>
    And (RaylessOrdinals.Descent.Consecutive B)
      (And (forall (z : Ordinal.ToType (HPow.hPow Ordinal.omega0 ξ)), LE.le (B z) S)
        (forall (z : Ordinal.ToType (HPow.hPow Ordinal.omega0 ξ)), RaylessOrdinals.Clocks.Full ζ (B z)))) :=
  _

theorem RaylessOrdinals.Clocks.Full.exists_fiber.{u u_1} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.604091020._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.604091020._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal} {A : Type u_1} (f : V → A) (F : Finset A) {S : Set V},
  RaylessOrdinals.Clocks.Full η S → (forall (x : V), Membership.mem S x → Membership.mem F (f x)) → Exists
    (fun (t : A) => And (Membership.mem F t) (RaylessOrdinals.Clocks.Full η (Min.min S (Set.ofPred (fun (x : V) => Eq (f x) t))))) :=
  _

theorem RaylessOrdinals.Clocks.Full.mono.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1178164624._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1178164624._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal} {S T : Set V},
  RaylessOrdinals.Clocks.Full η S → LE.le S T → RaylessOrdinals.Clocks.Full η T :=
  _

theorem RaylessOrdinals.Clocks.Full.nonempty.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.148012321._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.148012321._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal} {S : Set V},
  RaylessOrdinals.Clocks.Full η S → Set.Nonempty S :=
  _

theorem RaylessOrdinals.Clocks.Full.or.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.492990823._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.492990823._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal} {S : Set V},
  RaylessOrdinals.Clocks.Full η S → (forall (p : V → Sort 0),
  Or
    (RaylessOrdinals.Clocks.Full η
      (Min.min S (Set.ofPred (fun (h._@.Init.Classical.2191930617._hygCtx._hyg.317 : V) => p h._@.Init.Classical.2191930617._hygCtx._hyg.317))))
    (RaylessOrdinals.Clocks.Full η (Min.min S (Set.ofPred (fun (x : V) => Not (p x)))))) :=
  _

theorem RaylessOrdinals.Clocks.chainBound_one.{u} : forall {κ : Cardinal}, RaylessOrdinals.Clocks.ChainBound κ (OfNat.ofNat 1) (OfNat.ofNat 2) := _

theorem RaylessOrdinals.Clocks.chainBound_principal.{u} :
  forall {κ : Cardinal} {η : Ordinal},
  Not (RaylessOrdinals.Dominated κ) → Order.IsSuccLimit η → (forall (ζ : Ordinal), LT.lt ζ η → Eq (HAdd.hAdd ζ η) η) →
  RaylessOrdinals.Clocks.ChainBound κ η (OfNat.ofNat 3) :=
  _

theorem RaylessOrdinals.Clocks.chainBound_zero.{u} : forall {κ : Cardinal}, RaylessOrdinals.Clocks.ChainBound κ (OfNat.ofNat 0) (OfNat.ofNat 1) := _

theorem RaylessOrdinals.Clocks.common_witness.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1419094329._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1419094329._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ)
    (hnd : Not (RaylessOrdinals.Dominated κ)) (hV : LE.le (Cardinal.mk V) κ) {ι : Type u} (hι : LE.le (Cardinal.mk ι) κ) {η : ι → Ordinal}
    {S : ι → Set V} (a b : ι → V → Nat),
  (forall (i : ι) (n : Nat), Not (RaylessOrdinals.Clocks.Full (η i) (Min.min (S i) (Set.ofPred (fun (x : V) => LE.le (a i x) n))))) → (forall (i : ι),
    Exists (fun (h : Nat → Nat) => RaylessOrdinals.Clocks.Full (η i) (Min.min (S i) (Set.ofPred (fun (x : V) => LE.le (b i x) (h (a i x))))))) →
  Exists
    (fun (h : Nat → Nat) =>
    And (Monotone h) (forall (i : ι), RaylessOrdinals.Clocks.Full (η i) (Min.min (S i) (Set.ofPred (fun (x : V) => LE.le (b i x) (h (a i x))))))) :=
  _

theorem RaylessOrdinals.Clocks.exists_chainBound.{u} :
  forall {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → Not (RaylessOrdinals.Dominated κ) → (forall (η : Ordinal),
  Exists (fun (p : Nat) => RaylessOrdinals.Clocks.ChainBound κ η p)) :=
  _

theorem RaylessOrdinals.Clocks.exists_children.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1014083229._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1014083229._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal} {η : Ordinal} {S : Set V},
  LE.le Cardinal.aleph0 κ → LE.le (Cardinal.mk V) κ → Ne η (OfNat.ofNat 0) → RaylessOrdinals.Clocks.Full η S → Exists
    (fun (C : Type u) =>
    Exists
      (fun (x._@.RaylessOrdinals.Clocks.1014083229._hygCtx._hyg.51 : LinearOrder C) =>
      Exists
        (fun (ξ : C → Ordinal) =>
        Exists
          (fun (K : C → Set V) =>
          And (LE.le (Cardinal.mk C) κ)
            (And (forall (c : C), And (LT.lt (ξ c) η) (RaylessOrdinals.Clocks.Full (ξ c) (K c)))
              (forall (W : Set V),
              (forall (c : C), Exists (fun (c' : C) => And (GE.ge c' c) (RaylessOrdinals.Clocks.Full (ξ c') (Min.min (K c') W)))) →
              RaylessOrdinals.Clocks.Full η (Min.min S W))))))) :=
  _

theorem RaylessOrdinals.Clocks.exists_intervals.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.824184451._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.824184451._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → LE.le (Cardinal.mk V) κ → (forall (a : V → Nat) (η : Ordinal) {S : Set V},
  RaylessOrdinals.Clocks.Full η S → (forall (n : Nat), Not (RaylessOrdinals.Clocks.Full η (Min.min S (Set.ofPred (fun (x : V) => LE.le (a x) n))))) →
  Exists
    (fun (I : Type u) =>
    Exists
      (fun (m : I → Nat → Nat) =>
      And (LE.le (Cardinal.mk I) κ)
        (forall (E : Set Nat),
        (forall (i : I), Exists (fun (n : Nat) => LE.le (Set.Ioc n (m i n)) E)) → RaylessOrdinals.Clocks.Full η
          (Min.min S (Set.ofPred (fun (x : V) => Membership.mem E (a x)))))))) :=
  _

theorem RaylessOrdinals.Clocks.exists_monotone.{u} :
  forall {κ : Cardinal} (hnd : Not (RaylessOrdinals.Dominated κ)) {I : Type u},
  LE.le (Cardinal.mk I) κ → (forall (f : I → Nat → Nat),
  Exists (fun (h : Nat → Nat) => And (Monotone h) (forall (i : I), Exists (fun (n : Nat) => LT.lt (f i n) (h n))))) :=
  _

theorem RaylessOrdinals.Clocks.full_of_blocks.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1232764646._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1232764646._hygCtx._hyg.6 : WellFoundedLT V] {ζ ξ : Ordinal} {ι : Type u}
    [inst._@.RaylessOrdinals.Clocks.1232764646._hygCtx._hyg.18 : LinearOrder ι]
    [inst._@.RaylessOrdinals.Clocks.1232764646._hygCtx._hyg.21 : WellFoundedLT ι] {B : ι → Set V} (hB : RaylessOrdinals.Descent.Consecutive B)
    {T : Set ι} (hT : RaylessOrdinals.Clocks.Full ξ T) {W : Set V},
  (forall (z : ι), Membership.mem T z → RaylessOrdinals.Clocks.Full ζ (Min.min (B z) W)) → RaylessOrdinals.Clocks.Full (HAdd.hAdd ζ ξ) W :=
  _

theorem RaylessOrdinals.Clocks.full_one.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1411475287._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1411475287._hygCtx._hyg.6 : WellFoundedLT V] {S : Set V},
  Set.Infinite S → RaylessOrdinals.Clocks.Full (OfNat.ofNat 1) S :=
  _

theorem RaylessOrdinals.Clocks.full_univ.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.3896339367._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.3896339367._hygCtx._hyg.6 : WellFoundedLT V] {η : Ordinal},
  LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : V) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40)) →
  RaylessOrdinals.Clocks.Full η Set.univ :=
  _

theorem RaylessOrdinals.Clocks.full_zero.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Clocks.1083611177._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Clocks.1083611177._hygCtx._hyg.6 : WellFoundedLT V] {S : Set V},
  Iff (RaylessOrdinals.Clocks.Full (OfNat.ofNat 0) S) (Set.Nonempty S) :=
  _

theorem RaylessOrdinals.Closure.exists_closed_list.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ) (b : RaylessOrdinals.Ix κ),
  Exists
    (fun (β : RaylessOrdinals.Ix κ) =>
    And (LT.lt b β)
      (forall (s : List (RaylessOrdinals.Ix κ)), (forall (x : RaylessOrdinals.Ix κ), Membership.mem s x → LT.lt x β) → LT.lt (g s) β))) :=
  _

theorem RaylessOrdinals.Closure.exists_strict_bound.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {s : Set (RaylessOrdinals.Ix κ)},
  LT.lt (Cardinal.mk (Set.Elem s)) κ → Exists
    (fun (c : RaylessOrdinals.Ix κ) => forall (x : RaylessOrdinals.Ix κ), Membership.mem s x → LT.lt x c) :=
  _

theorem RaylessOrdinals.Closure.mk_list_Iio_lt.{u} :
  forall {κ : Cardinal}, LT.lt Cardinal.aleph0 κ → (forall (c : RaylessOrdinals.Ix κ), LT.lt (Cardinal.mk (List (Set.Elem (Set.Iio c)))) κ) :=
  _

theorem RaylessOrdinals.Cohen.Agrees.compatible.{u} :
  forall {V : Type u} {φ : V → Sort 0} {c d : RaylessOrdinals.Cohen.Part V},
  RaylessOrdinals.Cohen.Agrees φ c → RaylessOrdinals.Cohen.Agrees φ d → RaylessOrdinals.Cohen.Compatible c d :=
  _

theorem RaylessOrdinals.Cohen.Agrees.weaken.{u} :
  forall {V : Type u} {φ : V → Sort 0} {c d : RaylessOrdinals.Cohen.Part V},
  RaylessOrdinals.Cohen.Agrees φ d → RaylessOrdinals.Cohen.Ext c d → RaylessOrdinals.Cohen.Agrees φ c :=
  _

theorem RaylessOrdinals.Cohen.child_exists.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.6 : WellFoundedLT V] {r : V → V → Sort 0} (n : RaylessOrdinals.Cohen.Node r)
    (q : Prod V (Prod V (RaylessOrdinals.Cohen.Part V))),
  Exists
    (fun (m : RaylessOrdinals.Cohen.Node r) =>
    And (LE.le (RaylessOrdinals.Cohen.Node.exp m) (RaylessOrdinals.Cohen.Node.exp n))
      (RaylessOrdinals.Cohen.Valid n (Prod.fst q) (Prod.fst (Prod.snd q)) → RaylessOrdinals.Cohen.Ext (RaylessOrdinals.Cohen.Node.cond n)
          (Prod.snd (Prod.snd q)) →
      And
        (Eq (RaylessOrdinals.Cohen.Node.exp m)
          (DFunLike.coe
            (PrincipalSeg.toRelEmbedding
              (Ordinal.typein
                (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149 :
                    V) =>
                LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149
                  x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149))) (Prod.fst q)))
        (And (LE.le (RaylessOrdinals.Cohen.Node.set m) (RaylessOrdinals.Cohen.Node.set n))
          (And (RaylessOrdinals.Cohen.Ext (Prod.snd (Prod.snd q)) (RaylessOrdinals.Cohen.Node.cond m))
            (Exists
              (fun (y : V) =>
              And (Membership.mem (RaylessOrdinals.Cohen.Node.set n) y)
                (forall (k : V), Membership.mem (RaylessOrdinals.Cohen.Node.set m) k → And (LT.lt (Prod.fst (Prod.snd q)) k) (LT.lt k y)))))))) :=
  _

theorem RaylessOrdinals.Cohen.chosen_antichain.{u} :
  forall {V : Type u} (r : V → V → Sort 0) (φ : V → Sort 0) (a : V) (a._@._internal._hyg.0 : Membership.mem (RaylessOrdinals.Cohen.Chosen r φ) a)
    (b : V),
  Membership.mem (RaylessOrdinals.Cohen.Chosen r φ) b → Not (r a b) :=
  _

theorem RaylessOrdinals.Cohen.exists_antichain_power.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Cohen.4017095888._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Cohen.4017095888._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0} {l : Cardinal},
  LE.le Cardinal.aleph0 l → RaylessOrdinals.CohenMA l → (forall {j : V → RaylessOrdinals.Ix l},
  Function.Injective j → RaylessOrdinals.NormalOrder G r → (forall (γ : Ordinal),
  Eq
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.67 x2._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.67 : V) =>
        LT.lt x1._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.67 x2._@.RaylessOrdinals.Cohen.78815577._hygCtx._hyg.67)) (HPow.hPow Ordinal.omega0 γ) →
  Exists
    (fun (A : Set V) =>
    And (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b))
      (LE.le (HPow.hPow Ordinal.omega0 γ)
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem A) =>
          LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)))))) :=
  _

theorem RaylessOrdinals.Cohen.exists_meeting.{u} :
  forall {V : Type u} {l : Cardinal} (ma : RaylessOrdinals.CohenMA l) {j : V → RaylessOrdinals.Ix l} (inj : Function.Injective j)
    (c : RaylessOrdinals.Cohen.Part V) (I : Type u),
  LE.le (Cardinal.mk I) l → (forall (D : I → Set (RaylessOrdinals.Cohen.Part V)),
  (forall (i : I) (d : RaylessOrdinals.Cohen.Part V),
    RaylessOrdinals.Cohen.Ext c d → Exists (fun (e : RaylessOrdinals.Cohen.Part V) => And (Membership.mem (D i) e) (RaylessOrdinals.Cohen.Ext d e))) →
  Exists
    (fun (φ : V → Sort 0) =>
    And (RaylessOrdinals.Cohen.Agrees φ c)
      (forall (i : I), Exists (fun (d : RaylessOrdinals.Cohen.Part V) => And (Membership.mem (D i) d) (RaylessOrdinals.Cohen.Agrees φ d))))) :=
  _

theorem RaylessOrdinals.Cohen.exists_meeting_sequence.{v} :
  forall {X : Type v} (D : Nat → Set (RaylessOrdinals.Cond X)),
  (forall (i : Nat) (p : RaylessOrdinals.Cond X),
    Exists (fun (q : RaylessOrdinals.Cond X) => And (Membership.mem (D i) q) (RaylessOrdinals.Cond.Extends q p))) →
  Exists
    (fun (φ : X → Bool) =>
    forall (i : Nat),
    Exists
      (fun (q : RaylessOrdinals.Cond X) =>
      And (Membership.mem (D i) q) (forall (x : Subtype (fun (x : X) => Membership.mem (Sigma.fst q) x)), Eq (Sigma.snd q x) (φ (Subtype.val x))))) :=
  _

theorem RaylessOrdinals.Cohen.extends_refl.{v} : forall {X : Type v} (p : RaylessOrdinals.Cond X), RaylessOrdinals.Cond.Extends p p := _

theorem RaylessOrdinals.Cohen.extends_trans.{v} :
  forall {X : Type v} {p q s : RaylessOrdinals.Cond X},
  RaylessOrdinals.Cond.Extends s q → RaylessOrdinals.Cond.Extends q p → RaylessOrdinals.Cond.Extends s p :=
  _

theorem RaylessOrdinals.Cohen.mk_part_le.{u} :
  forall {V : Type u} {l : Cardinal}, LE.le Cardinal.aleph0 l → LE.le (Cardinal.mk V) l → LE.le (Cardinal.mk (RaylessOrdinals.Cohen.Part V)) l :=
  _

theorem RaylessOrdinals.Cohen.positive_power.{u} :
  forall {l : Cardinal},
  LE.le Cardinal.aleph0 l → RaylessOrdinals.CohenMA l → (forall (γ : Ordinal),
  LE.le (Ordinal.card (HPow.hPow Ordinal.omega0 γ)) l → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 γ)) :=
  _

theorem RaylessOrdinals.Descent.lexp_le_of_lt.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {α : Type u} [inst._@.RaylessOrdinals.Descent.2495765205._hygCtx._hyg.5 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.2495765205._hygCtx._hyg.8 : WellFoundedLT α] {X : Set α} {w : Ordinal},
  LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 : Set.Elem X) =>
        LT.lt x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26))
      (HPow.hPow (Cardinal.ord κ) w) →
  LE.le (RaylessOrdinals.Descent.lexp κ X) w :=
  _

theorem RaylessOrdinals.Descent.lexp_lt_of_lt.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {α : Type u} [inst._@.RaylessOrdinals.Descent.3906479162._hygCtx._hyg.5 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.3906479162._hygCtx._hyg.8 : WellFoundedLT α] {X : Set α},
  Set.Nonempty X → (forall {w : Ordinal},
  LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.2412542646._hygCtx._hyg.71 x2._@.RaylessOrdinals.SumsAux.2412542646._hygCtx._hyg.71 : Set.Elem X) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.2412542646._hygCtx._hyg.71 x2._@.RaylessOrdinals.SumsAux.2412542646._hygCtx._hyg.71))
      (HPow.hPow (Cardinal.ord κ) w) →
  LT.lt (RaylessOrdinals.Descent.lexp κ X) w) :=
  _

theorem RaylessOrdinals.Descent.one_lt_ord.{u} : forall {κ : Cardinal}, Cardinal.IsRegular κ → LT.lt (OfNat.ofNat 1) (Cardinal.ord κ) := _

theorem RaylessOrdinals.Descent.rankGE_lexp.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {α L : Type u} [inst._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.6 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.9 : WellFoundedLT α] (F : α → Finset L) {A : Set L}
    (hA : LT.lt (Cardinal.mk (Set.Elem A)) κ) (σ : Ordinal) (J : Set α),
  Eq
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.41 x2._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.41 : Set.Elem J) =>
        LT.lt x1._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.41 x2._@.RaylessOrdinals.Descent.1758819175._hygCtx._hyg.41))
      (HPow.hPow (Cardinal.ord κ) σ) →
  RaylessOrdinals.RankGE (fun (i : Set.Elem A) => RaylessOrdinals.Descent.lexp κ (Min.min (RaylessOrdinals.Descent.omitSet F (Subtype.val i)) J)) σ :=
  _

theorem RaylessOrdinals.Descent.rank_of_setMapping_regular.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {η : Ordinal},
  LT.lt (OfNat.ofNat 0) η → RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) η) → Exists
    (fun (w : RaylessOrdinals.Ix κ → Ordinal) =>
    And (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) η)
      (forall (A : Set (RaylessOrdinals.Ix κ)),
      LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) η)) :=
  _

theorem RaylessOrdinals.Descent.rank_of_setMapping_succ.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → (forall {δ : Ordinal},
  Order.IsSuccLimit δ → LT.lt (Ordinal.cof δ) κ → RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) (HAdd.hAdd δ (OfNat.ofNat 1))) →
  Exists
    (fun (w : RaylessOrdinals.Ix κ → Ordinal) =>
    And (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) δ)
      (forall (A : Set (RaylessOrdinals.Ix κ)),
      LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) δ))) :=
  _

theorem RaylessOrdinals.Descent.typeLT_lt_lexp.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {α : Type u} [inst._@.RaylessOrdinals.Descent.2658163521._hygCtx._hyg.5 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.2658163521._hygCtx._hyg.8 : WellFoundedLT α] (X : Set α),
  LT.lt
    (Ordinal.type
      (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.492932781._hygCtx._hyg.36 x2._@.Mathlib.SetTheory.Ordinal.Basic.492932781._hygCtx._hyg.36 :
          Set.Elem X) =>
      LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.492932781._hygCtx._hyg.36 x2._@.Mathlib.SetTheory.Ordinal.Basic.492932781._hygCtx._hyg.36))
    (HMul.hMul (HPow.hPow (Cardinal.ord κ) (RaylessOrdinals.Descent.lexp κ X)) (Cardinal.ord κ)) :=
  _

theorem RaylessOrdinals.Descent.typeLT_univ.{u} :
  forall {α : Type u} [inst._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.3 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.6 : WellFoundedLT α],
  Eq
    (Ordinal.type
      (fun (x1._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 x2._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 : Set.Elem Set.univ) =>
      LT.lt x1._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 x2._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21))
    (Ordinal.type
      (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : α) =>
      LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40)) :=
  _

theorem RaylessOrdinals.Dominated.mono.{u} :
  forall {μ κ : Cardinal}, Ne μ (OfNat.ofNat 0) → LE.le μ κ → RaylessOrdinals.Dominated μ → RaylessOrdinals.Dominated κ :=
  _

theorem RaylessOrdinals.Domination.clock_eq.{v} :
  forall {K : Type v} {tag : K → K} [inst._@.RaylessOrdinals.Domination.1837393848._hygCtx._hyg.12 : LinearOrder K] {d : K → Nat} {δ : K} {u : List K}
    {a : K},
  Not (LT.lt (tag a) δ) → (forall {v : List K},
  List.IsPrefix (HAppend.hAppend u (List.cons a List.nil)) v → Eq (RaylessOrdinals.Domination.clock tag d δ v)
    (RaylessOrdinals.Domination.clock tag d δ u)) :=
  _

theorem RaylessOrdinals.Domination.clock_mono.{v} :
  forall {K : Type v} {tag : K → K} [inst._@.RaylessOrdinals.Domination.978280276._hygCtx._hyg.12 : LinearOrder K] {d : K → Nat} {δ δ' : K},
  LE.le δ δ' → (forall (s : List K),
  LE.le (RaylessOrdinals.Domination.clock tag d δ s) (RaylessOrdinals.Domination.clock tag d δ' s)) :=
  _

theorem RaylessOrdinals.Domination.exists_colouring.{u} :
  forall {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → Exists
    (fun (d : RaylessOrdinals.Ix κ → Nat) =>
    forall (n : Nat) (z : RaylessOrdinals.Ix κ),
    Exists (fun (r : RaylessOrdinals.Ix κ) => And (LE.le z r) (Eq (d r) n))) :=
  _

theorem RaylessOrdinals.Domination.exists_occurrence.{v} :
  forall {K : Type v} {tag : K → K} {t : List K → K} {v : List K} {C : Set K},
  Ne C Set.univ → LE.le (RaylessOrdinals.Domination.before tag t v) C → Exists
    (fun (u : List K) =>
    Exists
      (fun (a : K) =>
      And (List.IsPrefix (HAppend.hAppend u (List.cons a List.nil)) v)
        (And (Eq (tag a) (t u)) (forall (b : K), Membership.mem u b → Membership.mem C (tag b))))) :=
  _

theorem RaylessOrdinals.Domination.exists_predictor.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → Not (RaylessOrdinals.Dominated κ) → (forall (η : Ordinal),
  LE.le (Cardinal.mk (Ordinal.ToType (HPow.hPow Ordinal.omega0 η))) κ → (forall (w :
      Ordinal.ToType (HPow.hPow Ordinal.omega0 η) → List (RaylessOrdinals.Ix κ)),
  Exists
    (fun (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ) =>
    LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Domination.2911791708._hygCtx._hyg.83 x2._@.RaylessOrdinals.Domination.2911791708._hygCtx._hyg.83 :
            Set.Elem (Set.ofPred (fun (x : Ordinal.ToType (HPow.hPow Ordinal.omega0 η)) => RaylessOrdinals.Evades g (w x)))) =>
        LT.lt x1._@.RaylessOrdinals.Domination.2911791708._hygCtx._hyg.83 x2._@.RaylessOrdinals.Domination.2911791708._hygCtx._hyg.83))))) :=
  _

theorem RaylessOrdinals.Domination.exists_selector.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) (hnd : Not (RaylessOrdinals.Dominated κ)) {X : Type u}
    [inst._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.16 : LinearOrder X]
    [inst._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.19 : WellFoundedLT X] {η : Ordinal},
  Eq
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : X) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40))
      (HPow.hPow Ordinal.omega0 η) →
  LE.le (Cardinal.mk X) κ → (forall (w : X → List (RaylessOrdinals.Ix κ)) (tag : RaylessOrdinals.Ix κ → RaylessOrdinals.Ix κ),
  Exists
    (fun (t : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ) =>
    forall (C : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem C)) κ → LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.125 x2._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.125 :
            Set.Elem (Set.ofPred (fun (x : X) => Not (LE.le (RaylessOrdinals.Domination.before tag t (w x)) C)))) =>
        LT.lt x1._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.125 x2._@.RaylessOrdinals.Domination.2500653398._hygCtx._hyg.125)))) :=
  _

theorem RaylessOrdinals.Domination.exists_tables.{v} (K : Type v) :
  forall [inst._@.RaylessOrdinals.Domination.3250902736._hygCtx._hyg.3 : Infinite K],
  Exists
    (fun (tag : K → K) =>
    Exists
      (fun (m : K → K → K) =>
      forall (σ : K) (l : List K) (f : K → K),
      Exists (fun (a : K) => And (Eq (tag a) σ) (forall (x : K), Membership.mem l x → Eq (m a x) (f x))))) :=
  _

theorem RaylessOrdinals.Domination.le_clock.{v} :
  forall {K : Type v} {tag : K → K} [inst._@.RaylessOrdinals.Domination.2595484458._hygCtx._hyg.12 : LinearOrder K] {d : K → Nat} {δ : K} {u : List K}
    {a : K},
  (forall (b : K), Membership.mem u b → LT.lt (tag b) δ) → LT.lt (tag a) δ → (forall {v : List K},
  List.IsPrefix (HAppend.hAppend u (List.cons a List.nil)) v → LE.le (d (tag a)) (RaylessOrdinals.Domination.clock tag d δ v)) :=
  _

theorem RaylessOrdinals.Domination.ne_univ.{u} :
  forall {κ : Cardinal} {C : Set (RaylessOrdinals.Ix κ)}, LT.lt (Cardinal.mk (Set.Elem C)) κ → Ne C Set.univ :=
  _

theorem RaylessOrdinals.Domination.recode_append.{v} :
  forall {K : Type v} (f : List K → K → K) (s s' acc : List K),
  Eq (RaylessOrdinals.Domination.recode f acc (HAppend.hAppend s s'))
    (HAppend.hAppend (RaylessOrdinals.Domination.recode f acc s) (RaylessOrdinals.Domination.recode f (HAppend.hAppend acc s) s')) :=
  _

theorem RaylessOrdinals.Domination.recode_prefix.{v} :
  forall {K : Type v} {v f u : List K} {a : K},
  List.IsPrefix (HAppend.hAppend u (List.cons a List.nil)) v → List.IsPrefix
    (HAppend.hAppend (RaylessOrdinals.Domination.recode f List.nil u) (List.cons (f u a) List.nil)) (RaylessOrdinals.Domination.recode f List.nil v) :=
  _

theorem RaylessOrdinals.Erdos.codeColouring_toFinset.{v} :
  forall {X : Type v} [inst._@.RaylessOrdinals.Erdos.2695594995._hygCtx._hyg.3 : LinearOrder X] (a : Finset X → Nat → X) {m : X} {l : List X}
    (h :
      List.Pairwise
        (fun (x1._@.RaylessOrdinals.Erdos.2695594995._hygCtx._hyg.27 x2._@.RaylessOrdinals.Erdos.2695594995._hygCtx._hyg.27 : X) =>
        LT.lt x1._@.RaylessOrdinals.Erdos.2695594995._hygCtx._hyg.27 x2._@.RaylessOrdinals.Erdos.2695594995._hygCtx._hyg.27) (List.cons m l)) {r k : Nat},
  Eq (List.length l) (Nat.pair r k) → Iff (Eq (RaylessOrdinals.Erdos.codeColouring a (List.toFinset (List.cons m l))) Bool.true)
    (Eq m (a (List.toFinset (List.take r l)) k)) :=
  _

theorem RaylessOrdinals.Erdos.countable_lists.{v} :
  forall {X : Type v} {S : Set X},
  Set.Countable S → Set.Countable (Set.ofPred (fun (l : List X) => forall (x : X), Membership.mem l x → Membership.mem S x)) :=
  _

theorem RaylessOrdinals.Erdos.exists_strictMono_mem.{v} :
  forall {X : Type v} [inst._@.RaylessOrdinals.Erdos.872020045._hygCtx._hyg.3 : LinearOrder X]
    [inst._@.RaylessOrdinals.Erdos.872020045._hygCtx._hyg.6 : WellFoundedLT X] {H : Set X},
  Set.Infinite H → Exists (fun (z : Nat → X) => And (StrictMono z) (forall (n : Nat), Membership.mem H (z n))) :=
  _

theorem RaylessOrdinals.Forest.NormalOn.iUnion.{v u_1} :
  forall {V : Type v} {G : SimpleGraph V} {ι : Type u_1} {S : ι → Set V} {r : ι → V → V → Sort 0},
  (forall (i : ι), RaylessOrdinals.Forest.NormalOn G (S i) (r i)) → (forall (i j : ι) (a : V),
    Membership.mem (S i) a → Membership.mem (S j) a → Eq i j) →
  (forall (i j : ι) (a b : V), Membership.mem (S i) a → Membership.mem (S j) b → SimpleGraph.Adj G a b → Eq i j) → RaylessOrdinals.Forest.NormalOn
    G (Set.iUnion (fun (x : ι) => S x)) (fun (a b : V) => Exists (fun (i : ι) => r i a b)) :=
  _

theorem RaylessOrdinals.Forest.NormalOn.insert.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0} {S : Set V} {v : V},
  RaylessOrdinals.Forest.NormalOn G S r → Not (Membership.mem S v) → RaylessOrdinals.Forest.NormalOn G (Insert.insert v S)
    (fun (a b : V) => Or (And (Eq a v) (Membership.mem S b)) (r a b)) :=
  _

theorem RaylessOrdinals.Forest.comp_eq.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D : Set V} {v w : V},
  Membership.mem (RaylessOrdinals.Forest.comp G D v) w → Eq (RaylessOrdinals.Forest.comp G D w) (RaylessOrdinals.Forest.comp G D v) :=
  _

theorem RaylessOrdinals.Forest.comp_eq_insert.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D : Set V} {v : V},
  Membership.mem D v → Eq (RaylessOrdinals.Forest.comp G D v)
    (Insert.insert v
      (Set.iUnion
        (fun (w : V) =>
        Set.iUnion
          (fun (h._@.RaylessOrdinals.Forest.2333669800._hygCtx._hyg.35 :
              Membership.mem (Set.ofPred (fun (w : V) => And (Membership.mem (SDiff.sdiff D (Singleton.singleton v)) w) (SimpleGraph.Adj G v w))) w) =>
          RaylessOrdinals.Forest.comp G (SDiff.sdiff D (Singleton.singleton v)) w)))) :=
  _

theorem RaylessOrdinals.Forest.comp_mem.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D : Set V} {v w : V},
  Membership.mem D v → Membership.mem (RaylessOrdinals.Forest.comp G D v) w → Membership.mem D w :=
  _

theorem RaylessOrdinals.Forest.comp_mono.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D D' : Set V},
  LE.le D D' → (forall (v : V),
  LE.le (RaylessOrdinals.Forest.comp G D v) (RaylessOrdinals.Forest.comp G D' v)) :=
  _

theorem RaylessOrdinals.Forest.comp_symm.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D : Set V} {v w : V},
  Membership.mem (RaylessOrdinals.Forest.comp G D v) w → Membership.mem (RaylessOrdinals.Forest.comp G D w) v :=
  _

theorem RaylessOrdinals.Forest.exists_normalOn_biUnion.{v} :
  forall {V : Type v} {G : SimpleGraph V} {D W : Set V},
  LE.le W D → (forall (w : V),
    Membership.mem W w → Exists (fun (r : V → V → Sort 0) => RaylessOrdinals.Forest.NormalOn G (RaylessOrdinals.Forest.comp G D w) r)) →
  Exists
    (fun (r : V → V → Sort 0) =>
    RaylessOrdinals.Forest.NormalOn G
      (Set.iUnion
        (fun (w : V) =>
        Set.iUnion (fun (h._@.RaylessOrdinals.Forest.125900828._hygCtx._hyg.70 : Membership.mem W w) => RaylessOrdinals.Forest.comp G D w))) r) :=
  _

theorem RaylessOrdinals.Forest.exists_normalOn_comp.{v} :
  forall {V : Type v} {G : SimpleGraph V},
  RaylessOrdinals.Rayless G → (forall (p : Prod (Set V) V),
  Membership.mem (Prod.fst p) (Prod.snd p) → Exists
    (fun (r : V → V → Sort 0) => RaylessOrdinals.Forest.NormalOn G (RaylessOrdinals.Forest.comp G (Prod.fst p) (Prod.snd p)) r)) :=
  _

theorem RaylessOrdinals.Forest.mem_comp_self.{v} :
  forall {V : Type v} {G : SimpleGraph V} (D : Set V) (v : V), Membership.mem (RaylessOrdinals.Forest.comp G D v) v :=
  _

theorem RaylessOrdinals.Forest.wellFounded_step.{v} :
  forall {V : Type v} {G : SimpleGraph V}, RaylessOrdinals.Rayless G → WellFounded (RaylessOrdinals.Forest.Step G) :=
  _

theorem RaylessOrdinals.Free.aleph0_lt.{u} : forall {θ : Cardinal}, RaylessOrdinals.Free θ → LT.lt Cardinal.aleph0 θ := _

theorem RaylessOrdinals.GoodList.of_append.{u} :
  forall {I : Type u} {T : List I → Set I} {s u : List I}, RaylessOrdinals.GoodList T (HAppend.hAppend s u) → RaylessOrdinals.GoodList T s :=
  _

theorem RaylessOrdinals.GoodList.of_append_right.{u} :
  forall {I : Type u} {T : List I → Set I} {s u : List I}, RaylessOrdinals.GoodList T (HAppend.hAppend s u) → RaylessOrdinals.GoodList T u :=
  _

theorem RaylessOrdinals.Guessing.exists_closed_gt.{u} :
  forall {Λ : Cardinal} (hΛ : Cardinal.IsRegular Λ) (hunc : LT.lt Cardinal.aleph0 Λ) {I : Type u} (hI : LT.lt (Cardinal.mk I) Λ)
    (F : I → RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ) (x : RaylessOrdinals.Ix Λ),
  Exists (fun (z : RaylessOrdinals.Ix Λ) => And (LT.lt x z) (forall (i : I), RaylessOrdinals.Guessing.Closed (F i) z)) :=
  _

theorem RaylessOrdinals.Guessing.exists_correction.{u} :
  forall {τ μ Λ : Cardinal},
  Cardinal.IsRegular τ → Cardinal.IsRegular μ → Cardinal.IsRegular Λ → LT.lt τ μ → LT.lt μ Λ → (forall (a :
      RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ),
  (forall (d : RaylessOrdinals.Ix Λ),
    Exists (fun (c : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ) => RaylessOrdinals.Guessing.Ladder c d) → RaylessOrdinals.Guessing.Ladder (a d)
      d) →
  Exists
    (fun (p : RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ) =>
    forall (F : RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ),
    Exists
      (fun (d : RaylessOrdinals.Ix Λ) =>
      And (RaylessOrdinals.Guessing.Ladder (a d) d)
        (And (forall (j : RaylessOrdinals.Ix τ), LT.lt (p (a d j)) d)
          (And (forall (e : RaylessOrdinals.Ix Λ), LT.lt e d → Exists (fun (j : RaylessOrdinals.Ix τ) => LE.le e (p (a d j))))
            (forall (j : RaylessOrdinals.Ix τ), RaylessOrdinals.Guessing.Closed F (p (a d j)))))))) :=
  _

theorem RaylessOrdinals.Guessing.exists_family.{u} :
  forall {τ μ Λ : Cardinal},
  Cardinal.IsRegular τ → Cardinal.IsRegular μ → Cardinal.IsRegular Λ → LT.lt τ μ → LT.lt μ Λ → Exists
    (fun (D : Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ)) =>
    And (LE.le (Cardinal.mk (Set.Elem D)) Λ)
      (And (forall (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ), Membership.mem D t → RaylessOrdinals.Guessing.Gaps t)
        (forall (F : RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ),
        Exists
          (fun (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ) =>
          And (Membership.mem D t) (forall (j : RaylessOrdinals.Ix τ), RaylessOrdinals.Guessing.Closed F (t j)))))) :=
  _

theorem RaylessOrdinals.Guessing.exists_floor.{u} :
  forall {α : Type u} [inst._@.RaylessOrdinals.Guessing.2951775156._hygCtx._hyg.3 : LinearOrder α]
    [inst._@.RaylessOrdinals.Guessing.2951775156._hygCtx._hyg.6 : WellFoundedLT α] («𝓕» : Set (α → α)) (x : α),
  Exists
    (fun (z : α) =>
    And (LE.le z x)
      (And (forall (F : α → α), Membership.mem «𝓕» F → RaylessOrdinals.Guessing.Closed F z)
        (forall (c : α), LE.le c x → (forall (F : α → α), Membership.mem «𝓕» F → RaylessOrdinals.Guessing.Closed F c) → LE.le c z))) :=
  _

theorem RaylessOrdinals.Guessing.exists_gaps.{u} :
  forall {τ Λ : Cardinal} (hτ : Cardinal.IsRegular τ) {c b : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ} {d : RaylessOrdinals.Ix Λ},
  RaylessOrdinals.Guessing.Ladder c d → (forall (j : RaylessOrdinals.Ix τ), LT.lt (b j) d) → (forall (e : RaylessOrdinals.Ix Λ),
    LT.lt e d → Exists (fun (j : RaylessOrdinals.Ix τ) => LE.le e (b j))) →
  Exists (fun (m : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix τ) => RaylessOrdinals.Guessing.Gaps (fun (j : RaylessOrdinals.Ix τ) => b (m j))) :=
  _

theorem RaylessOrdinals.Guessing.exists_gt.{u} :
  forall {κ : Cardinal}, Cardinal.IsRegular κ → (forall (x : RaylessOrdinals.Ix κ), Exists (fun (z : RaylessOrdinals.Ix κ) => LT.lt x z)) :=
  _

theorem RaylessOrdinals.Guessing.exists_isLUB.{u} :
  forall {α : Type u} [inst._@.RaylessOrdinals.Guessing.656732812._hygCtx._hyg.3 : LinearOrder α]
    [inst._@.RaylessOrdinals.Guessing.656732812._hygCtx._hyg.6 : WellFoundedLT α] {S : Set α},
  BddAbove S → Exists (fun (z : α) => IsLUB S z) :=
  _

theorem RaylessOrdinals.Guessing.exists_ladder.{u} :
  forall {τ Λ : Cardinal},
  Cardinal.IsRegular Λ → LT.lt Cardinal.aleph0 Λ → LT.lt τ Λ → (forall {I : Type u},
  LT.lt (Cardinal.mk I) Λ → (forall (F : I → RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ),
  Exists
    (fun (c : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ) =>
    Exists
      (fun (d : RaylessOrdinals.Ix Λ) =>
      And (RaylessOrdinals.Guessing.Ladder c d) (forall (j : RaylessOrdinals.Ix τ) (i : I), RaylessOrdinals.Guessing.Closed (F i) (c j)))))) :=
  _

theorem RaylessOrdinals.Guessing.exists_recursion.{u v} :
  forall {J : Type u} [inst._@.RaylessOrdinals.Guessing.3850525995._hygCtx._hyg.3 : LinearOrder J]
    [inst._@.RaylessOrdinals.Guessing.3850525995._hygCtx._hyg.6 : WellFoundedLT J] {D : Type v}
    [inst._@.RaylessOrdinals.Guessing.3850525995._hygCtx._hyg.10 : Nonempty D] (P : J → (J → D) → D → Sort 0),
  (forall (j : J) (f g : J → D) (d : D), (forall (i : J), LT.lt i j → Eq (f i) (g i)) → P j f d → P j g d) → (forall (j : J) (f : J → D),
    (forall (i : J), LT.lt i j → P i f (f i)) → Exists (fun (d : D) => P j f d)) →
  Exists (fun (f : J → D) => forall (j : J), P j f (f j)) :=
  _

theorem RaylessOrdinals.Guessing.exists_ub.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {X : Type u},
  LT.lt (Cardinal.mk X) κ → (forall (f : X → RaylessOrdinals.Ix κ),
  Exists (fun (z : RaylessOrdinals.Ix κ) => forall (x : X), LT.lt (f x) z)) :=
  _

theorem RaylessOrdinals.Guessing.nonempty_ix.{u} : forall {κ : Cardinal}, Cardinal.IsRegular κ → Nonempty (RaylessOrdinals.Ix κ) := _

theorem RaylessOrdinals.Machine.Chain.prefix.{u} :
  forall {K : Type u} {f : Nat → RaylessOrdinals.Machine.Word K},
  RaylessOrdinals.Machine.Chain f → (forall (n m : Nat),
  List.IsPrefix (f n) (f (HAdd.hAdd n m))) :=
  _

theorem RaylessOrdinals.Machine.Chain.shift.{u} :
  forall {K : Type u} {f : Nat → RaylessOrdinals.Machine.Word K},
  RaylessOrdinals.Machine.Chain f → (forall (n : Nat),
  RaylessOrdinals.Machine.Chain (fun (m : Nat) => f (HAdd.hAdd n m))) :=
  _

theorem RaylessOrdinals.Machine.Chain.succ_ne_nil.{u} :
  forall {K : Type u} {f : Nat → RaylessOrdinals.Machine.Word K},
  RaylessOrdinals.Machine.Chain f → (forall (n : Nat),
  Ne (f (HAdd.hAdd n (OfNat.ofNat 1))) List.nil) :=
  _

theorem RaylessOrdinals.Machine.Low.tag_ne.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} {z : RaylessOrdinals.Machine.Word K} (h : RaylessOrdinals.Machine.Low S s z) (p : Prod (List K) K),
  Membership.mem z p → Ne (Prod.fst p) s :=
  _

theorem RaylessOrdinals.Machine.Tree.eq_nil_or.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} {z : RaylessOrdinals.Machine.Word K},
  RaylessOrdinals.Machine.Tree S s z → Or (Eq z List.nil)
    (Or (RaylessOrdinals.Machine.Low S s z)
      (Exists
        (fun (z' : RaylessOrdinals.Machine.Word K) =>
        Exists
          (fun (c : K) =>
          Exists
            (fun (v : List (Prod (List K) K)) =>
            And (Eq z (HAppend.hAppend z' (List.cons (Prod.mk s c) v)))
              (And (RaylessOrdinals.Machine.Low S s z') (RaylessOrdinals.Machine.Low S s v))))))) :=
  _

theorem RaylessOrdinals.Machine.Tree.low_of_append.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} {z v : RaylessOrdinals.Machine.Word K} {c : K},
  RaylessOrdinals.Machine.Tree S s (HAppend.hAppend z (List.cons (Prod.mk s c) v)) → (forall (p : Prod (List K) K),
    Membership.mem z p → Ne (Prod.fst p) s) →
  RaylessOrdinals.Machine.Low S s v :=
  _

theorem RaylessOrdinals.Machine.Tree.prefix_tag.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} {z : RaylessOrdinals.Machine.Word K} (h : RaylessOrdinals.Machine.Tree S s z) (p : Prod (List K) K),
  Membership.mem z p → List.IsPrefix s (Prod.fst p) :=
  _

theorem RaylessOrdinals.Machine.below.eq_of_length_eq.{u v} :
  forall {K : Type u} {V : Type v} {w : V → RaylessOrdinals.Machine.Word K} {c : V → K} (hc : Function.Injective c) {x y z : V},
  RaylessOrdinals.Machine.below w c x z → RaylessOrdinals.Machine.below w c y z → Eq (List.length (w x)) (List.length (w y)) → Eq x y :=
  _

theorem RaylessOrdinals.Machine.below.length_lt.{u v} :
  forall {K : Type u} {V : Type v} {w : V → RaylessOrdinals.Machine.Word K} {c : V → K} {x y : V},
  RaylessOrdinals.Machine.below w c x y → LT.lt (List.length (w x)) (List.length (w y)) :=
  _

theorem RaylessOrdinals.Machine.below.of_length_lt.{u v} :
  forall {K : Type u} {V : Type v} {w : V → RaylessOrdinals.Machine.Word K} {c : V → K} {x y z : V},
  RaylessOrdinals.Machine.below w c x z → RaylessOrdinals.Machine.below w c y z → LT.lt (List.length (w x)) (List.length (w y)) →
  RaylessOrdinals.Machine.below w c x y :=
  _

theorem RaylessOrdinals.Machine.exists_code.{u} :
  forall {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → Exists
    (fun (code : RaylessOrdinals.Ix κ → Option (Prod (RaylessOrdinals.Machine.Word (RaylessOrdinals.Ix κ)) (RaylessOrdinals.Ix κ))) =>
    Function.Surjective code) :=
  _

theorem RaylessOrdinals.Machine.exists_predictor.{u v} :
  forall {K : Type u} {S : Set (List K)} {V : Type v} {code : K → Option (Prod (RaylessOrdinals.Machine.Word K) K)},
  Function.Surjective code → (forall (s t : List K), List.IsPrefix s t → Membership.mem S t → Membership.mem S s) → (forall {q : V → List K}
    (hq : (forall (x : V), Membership.mem S (q x))) {c : V → K} {A : Set V},
  SimpleGraph.IsIndepSet (RaylessOrdinals.compGraph (RaylessOrdinals.Machine.below (fun (x : V) => RaylessOrdinals.Machine.run S code (q x)) c)) A →
  Exists (fun (g : List K → K) => forall (x : V), Membership.mem A x → RaylessOrdinals.Evades g (q x))) :=
  _

theorem RaylessOrdinals.Machine.exists_tree_append.{u} :
  forall {K : Type u} {S : Set (List K)} (code : K → Option (Prod (RaylessOrdinals.Machine.Word K) K))
    (hS : (forall (s t : List K), List.IsPrefix s t → Membership.mem S t → Membership.mem S s)) (s t : List K) (v : RaylessOrdinals.Machine.Word K),
  Membership.mem S (HAppend.hAppend s t) → RaylessOrdinals.Machine.Tree S (HAppend.hAppend s t) v → Exists
    (fun (v' : RaylessOrdinals.Machine.Word K) =>
    And (RaylessOrdinals.Machine.Tree S s v')
      (Eq (HAppend.hAppend (RaylessOrdinals.Machine.run S code (HAppend.hAppend s t)) v) (HAppend.hAppend (RaylessOrdinals.Machine.run S code s) v'))) :=
  _

theorem RaylessOrdinals.Machine.exists_tree_of_prefix.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} (code : K → Option (Prod (RaylessOrdinals.Machine.Word K) K)),
  (forall (s t : List K), List.IsPrefix s t → Membership.mem S t → Membership.mem S s) → (forall {t : List K},
  List.IsPrefix s t → Membership.mem S t → Exists
    (fun (v : RaylessOrdinals.Machine.Word K) =>
    And (RaylessOrdinals.Machine.Tree S s v) (Eq (RaylessOrdinals.Machine.run S code t) (HAppend.hAppend (RaylessOrdinals.Machine.run S code s) v)))) :=
  _

theorem RaylessOrdinals.Machine.exists_tree_step.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K} {v : RaylessOrdinals.Machine.Word K} (code : K → Option (Prod (RaylessOrdinals.Machine.Word K) K))
    {a : K},
  Membership.mem S (HAppend.hAppend s (List.cons a List.nil)) → RaylessOrdinals.Machine.Tree S (HAppend.hAppend s (List.cons a List.nil)) v → Exists
    (fun (v' : RaylessOrdinals.Machine.Word K) =>
    And (RaylessOrdinals.Machine.Tree S s v')
      (Eq (HAppend.hAppend (RaylessOrdinals.Machine.run S code (HAppend.hAppend s (List.cons a List.nil))) v)
        (HAppend.hAppend (RaylessOrdinals.Machine.run S code s) v'))) :=
  _

theorem RaylessOrdinals.Machine.normalOrder_below.{u v} :
  forall {K : Type u} {V : Type v} {w : V → RaylessOrdinals.Machine.Word K} {c : V → K},
  Not (Exists (fun (f : Nat → V) => RaylessOrdinals.Machine.Chain (fun (n : Nat) => w (f n)))) → Function.Injective c → RaylessOrdinals.NormalOrder
    (RaylessOrdinals.compGraph (RaylessOrdinals.Machine.below w c)) (RaylessOrdinals.Machine.below w c) :=
  _

theorem RaylessOrdinals.Machine.not_chain_low.{u} :
  forall {K : Type u} {S : Set (List K)} {s : List K},
  (forall (a : K),
    Membership.mem S (HAppend.hAppend s (List.cons a List.nil)) → Not
      (Exists
        (fun (f : Nat → RaylessOrdinals.Machine.Word K) =>
        And (RaylessOrdinals.Machine.Chain f) (forall (n : Nat), RaylessOrdinals.Machine.Tree S (HAppend.hAppend s (List.cons a List.nil)) (f n))))) →
  Not
    (Exists
      (fun (f : Nat → RaylessOrdinals.Machine.Word K) =>
      And (RaylessOrdinals.Machine.Chain f) (forall (n : Nat), RaylessOrdinals.Machine.Low S s (f n)))) :=
  _

theorem RaylessOrdinals.Machine.not_chain_tree.{u} :
  forall {K : Type u} {S : Set (List K)},
  WellFounded (fun (t s : List K) => Exists (fun (a : K) => And (Eq t (HAppend.hAppend s (List.cons a List.nil))) (Membership.mem S t))) → (forall (s :
      List K),
  Not
    (Exists
      (fun (f : Nat → RaylessOrdinals.Machine.Word K) =>
      And (RaylessOrdinals.Machine.Chain f) (forall (n : Nat), RaylessOrdinals.Machine.Tree S s (f n))))) :=
  _

theorem RaylessOrdinals.Machine.run_concat.{u} :
  forall {K : Type u} (S : Set (List K)) (code : K → Option (Prod (RaylessOrdinals.Machine.Word K) K)) (s : List K) (a : K),
  Eq (RaylessOrdinals.Machine.run S code (HAppend.hAppend s (List.cons a List.nil)))
    (RaylessOrdinals.Machine.step S code s (RaylessOrdinals.Machine.run S code s) a) :=
  _

theorem RaylessOrdinals.Machine.wellFounded_extension.{u v} :
  forall {K : Type u} {I : Type v} {w : I → List K},
  Not (Exists (fun (f : Nat → K) => forall (n : Nat), Exists (fun (y : I) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (w y)))) →
  WellFounded
    (fun (t s : List K) =>
    Exists
      (fun (a : K) =>
      And (Eq t (HAppend.hAppend s (List.cons a List.nil)))
        (Membership.mem (Set.ofPred (fun (s : List K) => Exists (fun (y : I) => List.IsPrefix s (w y)))) t))) :=
  _

theorem RaylessOrdinals.NoRank.Reach.exists_stage.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I} {y : O},
  RaylessOrdinals.NoRank.Reach val B y → Exists (fun (n : Nat) => Membership.mem (RaylessOrdinals.NoRank.reachStage val B n) y) :=
  _

theorem RaylessOrdinals.NoRank.Reach.finitary.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I} {y : O},
  RaylessOrdinals.NoRank.Reach val B y → Exists
    (fun (u : List I) =>
    And (forall (x : I), Membership.mem u x → Membership.mem B x)
      (RaylessOrdinals.NoRank.Reach val (Set.ofPred (fun (x : I) => Membership.mem u x)) y)) :=
  _

theorem RaylessOrdinals.NoRank.Reach.mono.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B C : Set I} (h : LE.le B C) {y : O},
  RaylessOrdinals.NoRank.Reach val B y → RaylessOrdinals.NoRank.Reach val C y :=
  _

theorem RaylessOrdinals.NoRank.countable_reach.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I},
  Set.Countable B → Set.Countable (Set.ofPred (fun (y : O) => RaylessOrdinals.NoRank.Reach val B y)) :=
  _

theorem RaylessOrdinals.NoRank.descend_lt.{u v} :
  forall {A : Type v} {η : Ordinal} {f : A → Ordinal},
  (forall (i : A), LT.lt (f i) η) → (forall (s : List Ordinal) (i : A),
  LT.lt (RaylessOrdinals.NoRank.descend η f s i) η) :=
  _

theorem RaylessOrdinals.NoRank.exists_bounded_below.{u v} :
  forall {A : Type v} {η f a b : Ordinal},
  RaylessOrdinals.RankGE f a → (forall (i : A), LT.lt (f i) η) → LT.lt b a → Exists
    (fun (g : A → Ordinal) =>
    And (forall (i : A), LT.lt (g i) η) (And (Set.Finite (Set.ofPred (fun (i : A) => Not (LT.lt (g i) (f i))))) (RaylessOrdinals.RankGE g b))) :=
  _

theorem RaylessOrdinals.NoRank.exists_list_reach.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I} {s : List O},
  (forall (y : O),
    Membership.mem s y → Exists
      (fun (u : List I) =>
      And (forall (x : I), Membership.mem u x → Membership.mem B x)
        (RaylessOrdinals.NoRank.Reach val (Set.ofPred (fun (x : I) => Membership.mem u x)) y))) →
  Exists
    (fun (u : List I) =>
    And (forall (x : I), Membership.mem u x → Membership.mem B x)
      (forall (y : O), Membership.mem s y → RaylessOrdinals.NoRank.Reach val (Set.ofPred (fun (x : I) => Membership.mem u x)) y)) :=
  _

theorem RaylessOrdinals.NoRank.finite_descend.{u v} :
  forall {A : Type v} {η : Ordinal} {f : A → Ordinal},
  (forall (i : A), LT.lt (f i) η) → RaylessOrdinals.RankGE f η → (forall {b : Ordinal} {s : List Ordinal},
  RaylessOrdinals.NoRank.Descending η (List.cons b s) → Set.Finite
    (Set.ofPred (fun (i : A) => Not (LT.lt (RaylessOrdinals.NoRank.descend η f (List.cons b s) i) (RaylessOrdinals.NoRank.descend η f s i))))) :=
  _

theorem RaylessOrdinals.NoRank.monotone_reachStage.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I}, Monotone (RaylessOrdinals.NoRank.reachStage val B) :=
  _

theorem RaylessOrdinals.NoRank.rankGE_descend.{u v} :
  forall {A : Type v} {η : Ordinal} {f : A → Ordinal},
  (forall (i : A), LT.lt (f i) η) → RaylessOrdinals.RankGE f η → (forall {s : List Ordinal},
  RaylessOrdinals.NoRank.Descending η s → RaylessOrdinals.RankGE (RaylessOrdinals.NoRank.descend η f s) (List.headD s η)) :=
  _

theorem RaylessOrdinals.NoRank.reachStage_subset_succ.{v w} :
  forall {I : Type v} {O : Type w} {val : I → I → List O → O} {B : Set I} (n : Nat),
  LE.le (RaylessOrdinals.NoRank.reachStage val B n) (RaylessOrdinals.NoRank.reachStage val B (HAdd.hAdd n (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.NoRank.stepBelow_lt.{u v} :
  forall {A : Type v} {η : Ordinal} {f : A → Ordinal},
  (forall (i : A), LT.lt (f i) η) → (forall (b : Ordinal) (i : A),
  LT.lt (RaylessOrdinals.NoRank.stepBelow η f b i) η) :=
  _

theorem RaylessOrdinals.NormalOrder.comp.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → RaylessOrdinals.NormalOrder (RaylessOrdinals.compGraph r) r :=
  _

theorem RaylessOrdinals.NormalOrder.exists_antichain.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall {δ : Ordinal} (hP : RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ)) {S : Set V},
  LE.le (HPow.hPow Ordinal.omega0 δ)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem S) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)) →
  Exists
    (fun (A : Set V) =>
    And (LE.le A S)
      (And (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b))
        (LE.le (HPow.hPow Ordinal.omega0 δ)
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem A) =>
            LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_antichain_sum.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.264175152._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.264175152._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall (l : List Ordinal),
  (forall (ε : Ordinal), Membership.mem l ε → LT.lt (OfNat.ofNat 0) ε) → (forall (δ : Ordinal),
    Membership.mem l δ → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ)) →
  (forall {S : Set V},
  LE.le
      (List.sum
        (List.map
          (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
          HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l))
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem S) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)) →
  Exists
    (fun (A : Set V) =>
    And (LE.le A S)
      (And (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b))
        (LE.le
          (List.sum
            (List.map
              (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
              HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l))
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.140 x2._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.140 : Set.Elem A) =>
            LT.lt x1._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.140 x2._@.RaylessOrdinals.Sums.1788433180._hygCtx._hyg.140))))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_code.{u v} :
  forall {P : Type u} {A : Type v} {G : SimpleGraph P} {r : P → P → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall (c e : P → A),
  Function.Injective e → Exists
    (fun (W : P → List A) =>
    And
      (Not (Exists (fun (f : Nat → A) => forall (n : Nat), Exists (fun (p : P) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (W p)))))
      (And (forall (q p : P), r q p → List.IsPrefix (HAppend.hAppend (W q) (List.cons (c q) List.nil)) (W p))
        (forall (p q : P), (forall (x : P), Iff (r x p) (r x q)) → Eq (W p) (W q))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_list.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall (a : V),
  Exists (fun (l : List V) => And (List.Pairwise r l) (forall (x : V), Iff (Membership.mem l x) (r x a)))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_pair.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0}
    (hr : RaylessOrdinals.NormalOrder G r) {δ ε : Ordinal},
  LT.lt (OfNat.ofNat 0) δ → LT.lt (OfNat.ofNat 0) ε → (forall {A B : Set V},
  (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b)) → (forall (a : V)
      (a._@._internal._hyg.0 : Membership.mem B a) (b : V),
    Membership.mem B b → Not (r a b)) →
  LE.le (HPow.hPow Ordinal.omega0 δ)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 : Set.Elem A) =>
        LT.lt x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147)) →
  LE.le (HPow.hPow Ordinal.omega0 ε)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 : Set.Elem B) =>
        LT.lt x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170)) →
  Exists
    (fun (A' : Set V) =>
    And (LE.le A' A)
      (Exists
        (fun (B' : Set V) =>
        And (LE.le B' B)
          (And
            (LE.le (HPow.hPow Ordinal.omega0 δ)
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 : Set.Elem A') =>
                LT.lt x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86)))
            (And
              (LE.le (HPow.hPow Ordinal.omega0 ε)
                (Ordinal.type
                  (fun (x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 :
                      Set.Elem B') =>
                  LT.lt x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37)))
              (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A' a) (b : V), Membership.mem B' b → And (Not (r a b)) (Not (r b a))))))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_pair_of_below.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0}
    (hr : RaylessOrdinals.NormalOrder G r) {δ ε : Ordinal} (hδ : LT.lt (OfNat.ofNat 0) δ) {A B : Set V},
  (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b)) → LE.le (HPow.hPow Ordinal.omega0 δ)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem A) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)) →
  LE.le (HPow.hPow Ordinal.omega0 ε)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.172 x2._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.172 :
            Set.Elem (Set.ofPred (fun (b : V) => And (Membership.mem B b) (Exists (fun (a : V) => And (Membership.mem A a) (r a b)))))) =>
        LT.lt x1._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.172 x2._@.RaylessOrdinals.Sums.4222364558._hygCtx._hyg.172)) →
  Exists
    (fun (A' : Set V) =>
    And (LE.le A' A)
      (Exists
        (fun (B' : Set V) =>
        And (LE.le B' B)
          (And
            (LE.le (HPow.hPow Ordinal.omega0 δ)
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 : Set.Elem A') =>
                LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.149)))
            (And
              (LE.le (HPow.hPow Ordinal.omega0 ε)
                (Ordinal.type
                  (fun (x1._@.RaylessOrdinals.CohenAux2.3687831617._hygCtx._hyg.135 x2._@.RaylessOrdinals.CohenAux2.3687831617._hygCtx._hyg.135 :
                      Set.Elem B') =>
                  LT.lt x1._@.RaylessOrdinals.CohenAux2.3687831617._hygCtx._hyg.135 x2._@.RaylessOrdinals.CohenAux2.3687831617._hygCtx._hyg.135)))
              (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A' a) (b : V), Membership.mem B' b → And (Not (r a b)) (Not (r b a)))))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_pair_sum.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.3042940320._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.3042940320._hygCtx._hyg.6 : WellFoundedLT V] {G : SimpleGraph V} {r : V → V → Sort 0}
    (hr : RaylessOrdinals.NormalOrder G r) {δ : Ordinal} (hδ : LT.lt (OfNat.ofNat 0) δ) (l : List Ordinal)
    (hl : (forall (ε : Ordinal), Membership.mem l ε → LT.lt (OfNat.ofNat 0) ε)) {A B : Set V},
  (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b)) → (forall (a : V)
      (a._@._internal._hyg.0 : Membership.mem B a) (b : V),
    Membership.mem B b → Not (r a b)) →
  LE.le (HPow.hPow Ordinal.omega0 δ)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 : Set.Elem A) =>
        LT.lt x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.147)) →
  LE.le
      (List.sum
        (List.map
          (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
          HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l))
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 : Set.Elem B) =>
        LT.lt x1._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170 x2._@.RaylessOrdinals.Sums.549012835._hygCtx._hyg.170)) →
  Exists
    (fun (A' : Set V) =>
    And (LE.le A' A)
      (Exists
        (fun (B' : Set V) =>
        And (LE.le B' B)
          (And
            (LE.le (HPow.hPow Ordinal.omega0 δ)
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 : Set.Elem A') =>
                LT.lt x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.86)))
            (And
              (LE.le
                (List.sum
                  (List.map
                    (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
                    HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l))
                (Ordinal.type
                  (fun (x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 :
                      Set.Elem B') =>
                  LT.lt x1._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37 x2._@.RaylessOrdinals.CohenAux.2172468304._hygCtx._hyg.37)))
              (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A' a) (b : V), Membership.mem B' b → And (Not (r a b)) (Not (r b a)))))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_stem.{u} :
  forall {V : Type u} {G : SimpleGraph V} {r : V → V → Sort 0} (hr : RaylessOrdinals.NormalOrder G r) {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ)
    {X : Set V},
  LE.le κ (Cardinal.mk (Set.Elem X)) → Exists
    (fun (X' : Set V) =>
    And (LE.le X' X)
      (And (LE.le κ (Cardinal.mk (Set.Elem X')))
        (Exists
          (fun (D : Set V) =>
          And (forall (d : V) (a._@._internal._hyg.0 : Membership.mem D d) (x : V), Membership.mem X' x → r d x)
            (forall (v : V),
            Not (Membership.mem D v) → LT.lt (Cardinal.mk (Set.Elem (Set.ofPred (fun (y : V) => And (Membership.mem X' y) (r v y))))) κ))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_tame.{u} :
  forall {V : Type u} {G : SimpleGraph V} {r : V → V → Sort 0} (hr : RaylessOrdinals.NormalOrder G r) {l : Cardinal} (hl : LE.le Cardinal.aleph0 l)
    {X : Set V},
  LE.le l (Cardinal.mk (Set.Elem X)) → Exists
    (fun (X' : Set V) =>
    And (LE.le X' X)
      (And (Eq (Cardinal.mk (Set.Elem X')) l)
        (Exists
          (fun (C : Set V) =>
          And (Set.Finite C)
            (forall (v : V),
            Not (Membership.mem C v) → LT.lt (Cardinal.mk (Set.Elem (Set.ofPred (fun (y : V) => And (Membership.mem X' y) (r v y))))) l))))) :=
  _

theorem RaylessOrdinals.NormalOrder.exists_transversal.{u} :
  forall {V Y : Type u} {G : SimpleGraph V} {r : V → V → Sort 0} (hr : RaylessOrdinals.NormalOrder G r) {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → LE.le (Cardinal.mk Y) κ → (forall (X : Y → Set V),
  (forall (y : Y), LE.le κ (Cardinal.mk (Set.Elem (X y)))) → Exists
    (fun (f : Prod Y (RaylessOrdinals.Ix κ) → V) =>
    And (Function.Injective f)
      (And (forall (p : Prod Y (RaylessOrdinals.Ix κ)), Membership.mem (X (Prod.fst p)) (f p))
        (forall (q : Prod Y (RaylessOrdinals.Ix κ)) (y : Y) (i j : RaylessOrdinals.Ix κ), r (f q) (f (Prod.mk y i)) → r (f q) (f (Prod.mk y j)))))) :=
  _

theorem RaylessOrdinals.NormalOrder.isIndepSet.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall {A : Set V},
  (forall (a : V) (a._@._internal._hyg.0 : Membership.mem A a) (b : V), Membership.mem A b → Not (r a b)) → SimpleGraph.IsIndepSet G A) :=
  _

theorem RaylessOrdinals.NormalOrder.ncard_lt.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall {a b : V},
  r a b → LT.lt (Set.ncard (Set.ofPred (fun (c : V) => r c a))) (Set.ncard (Set.ofPred (fun (a : V) => r a b)))) :=
  _

theorem RaylessOrdinals.NormalOrder.rayless.{v} :
  forall {V : Type v} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → RaylessOrdinals.Rayless (RaylessOrdinals.compGraph r) :=
  _

theorem RaylessOrdinals.NormalOrder.thin_family.{u} :
  forall {V : Type u} {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall {l : Cardinal} (hl : Cardinal.IsRegular l) (hunc : LT.lt Cardinal.aleph0 l) {T : Type u}
    (hT : LT.lt (Cardinal.mk T) l) (X : T → Set V),
  (forall (t : T), LE.le l (Cardinal.mk (Set.Elem (X t)))) → Exists
    (fun (Z : T → Set V) =>
    And (forall (t : T), LE.le (Z t) (X t))
      (And (forall (t : T), Eq (Cardinal.mk (Set.Elem (Z t))) l)
        (And (forall (s t : T), Ne s t → Disjoint (Z s) (Z t))
          (forall (s t : T) (a : V), Membership.mem (Z s) a → (forall (b : V), Membership.mem (Z t) b → Not (r a b))))))) :=
  _

theorem RaylessOrdinals.Official.at_omega.{u_1} : RaylessOrdinals.Official.HasPathOrIndepSetOfType Ordinal.omega0 := _

theorem RaylessOrdinals.Official.erdos_601 (α : Ordinal) (a._@._internal._hyg.0 : Order.IsSuccLimit α) :
  Iff (RaylessOrdinals.Official.HasPathOrIndepSetOfType α) (RaylessOrdinals.Official.erdos_601.answer α) :=
  _

theorem RaylessOrdinals.Official.erdos_601.answer_of_lt :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LT.lt α (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) →
  RaylessOrdinals.Official.erdos_601.answer α :=
  _

theorem RaylessOrdinals.Official.erdos_601.not_answer_of_ch (hCH :
    Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  Not (RaylessOrdinals.Official.erdos_601.answer (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.Official.erdos_hajnal_milner_1970 (α : Ordinal) (a._@._internal._hyg.0 : Order.IsSuccLimit α)
  (a._@._internal._hyg.0 : LT.lt α (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :
  RaylessOrdinals.Official.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.Official.hasPathOrIndepSetOfType_iff.{u} (α : Ordinal) :
  Iff (RaylessOrdinals.Official.HasPathOrIndepSetOfType α) (RaylessOrdinals.HasPathOrIndepSetOfType α) :=
  _

theorem RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_ch.{u} (hCH :
    Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  Not
    (RaylessOrdinals.Official.HasPathOrIndepSetOfType
      (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.Official.not_omega_1_omega_plus_2_of_slaloms.{u} (S :
    RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Nat → Finset Nat)
  (hS :
    (forall (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (n : Nat), LE.le (Finset.card (S i n)) (HAdd.hAdd n (OfNat.ofNat 1))))
  (hcov :
    (forall (x : Nat → Nat),
    Exists (fun (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) => forall (n : Nat), Membership.mem (S i n) (x n)))) :
  Not
    (RaylessOrdinals.Official.HasPathOrIndepSetOfType
      (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.Official.not_universal_of_ch (hCH : Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  Not (forall (α : Ordinal), Order.IsSuccLimit α → RaylessOrdinals.Official.HasPathOrIndepSetOfType α) :=
  _

theorem RaylessOrdinals.Official.omega_1_omega_plus_2_iff.{u} :
  Iff
    (RaylessOrdinals.Official.HasPathOrIndepSetOfType (HPow.hPow (DFunLike.coe Ordinal.omega (OfNat.ofNat 1)) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))
    (RaylessOrdinals.HasPathOrIndepSetOfType
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.Official.universal_iff :
  Iff (forall (α : Ordinal), Order.IsSuccLimit α → RaylessOrdinals.Official.HasPathOrIndepSetOfType α) RaylessOrdinals.Universal :=
  _

theorem RaylessOrdinals.Pools.Forced.all.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → (forall {ι : Type u} (hι : LE.le (Cardinal.mk ι) κ) {P : ι → Set (RaylessOrdinals.Ix κ) → Sort 0},
  (forall (i : ι), RaylessOrdinals.Pools.Forced (P i)) → RaylessOrdinals.Pools.Forced
    (fun (J : Set (RaylessOrdinals.Ix κ)) => forall (x : ι), P x J)) :=
  _

theorem RaylessOrdinals.Pools.Forced.exists_disjoint.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → (forall {ι : Type u} (hι : LE.le (Cardinal.mk ι) κ) {P : ι → Set (RaylessOrdinals.Ix κ) → Sort 0},
  (forall (i : ι), RaylessOrdinals.Pools.Forced (P i)) → Exists
    (fun (J : ι → Set (RaylessOrdinals.Ix κ)) => And (forall (i j : ι), Ne i j → Disjoint (J i) (J j)) (forall (x : ι), P x (J x)))) :=
  _

theorem RaylessOrdinals.Pools.Forced.mono.{u} :
  forall {κ : Cardinal} {P P' : Set (RaylessOrdinals.Ix κ) → Sort 0},
  RaylessOrdinals.Pools.Forced P → (forall (J : Set (RaylessOrdinals.Ix κ)), P J → P' J) → RaylessOrdinals.Pools.Forced P' :=
  _

theorem RaylessOrdinals.Pools.Forced.single.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {P : Set (RaylessOrdinals.Ix κ) → Sort 0},
  (forall (G J : Set (RaylessOrdinals.Ix κ)), LE.le G J → P G → P J) → (forall (C : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem C)) κ → Exists
      (fun (G : Set (RaylessOrdinals.Ix κ)) => And (P G) (And (LT.lt (Cardinal.mk (Set.Elem G)) κ) (Disjoint G C)))) →
  RaylessOrdinals.Pools.Forced P :=
  _

theorem RaylessOrdinals.Pools.Hits.mono.{u} :
  forall {κ : Cardinal} {X : Type u} [inst._@.RaylessOrdinals.Pools.1178164626._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.1178164626._hygCtx._hyg.7 : WellFoundedLT X] {F : X → Set (RaylessOrdinals.Ix κ)} {S : Set X} {ξ : Ordinal}
    {G J : Set (RaylessOrdinals.Ix κ)},
  RaylessOrdinals.Pools.Hits F S ξ G → LE.le G J → RaylessOrdinals.Pools.Hits F S ξ J :=
  _

theorem RaylessOrdinals.Pools.Robust.forced.{u} :
  forall {κ : Cardinal} {X : Type u} [inst._@.RaylessOrdinals.Pools.822374496._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.822374496._hygCtx._hyg.7 : WellFoundedLT X] {F : X → Set (RaylessOrdinals.Ix κ)} {S : Set X} {ξ : Ordinal},
  Cardinal.IsRegular κ → LE.le (Cardinal.mk X) κ → RaylessOrdinals.Pools.Robust F S ξ → RaylessOrdinals.Pools.Forced
    (RaylessOrdinals.Pools.Hits F S ξ) :=
  _

theorem RaylessOrdinals.Pools.Robust.forced_step.{u} :
  forall {κ : Cardinal} {X : Type u} [inst._@.RaylessOrdinals.Pools.2338129055._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.2338129055._hygCtx._hyg.7 : WellFoundedLT X] {F : X → Set (RaylessOrdinals.Ix κ)} {S : Set X} {ζ : Ordinal},
  Cardinal.IsRegular κ → RaylessOrdinals.Pools.Robust F S (HAdd.hAdd ζ (OfNat.ofNat 1)) → (forall (e : X),
    Membership.mem S e → Not (RaylessOrdinals.Pools.Robust F (Min.min S (Set.Iio e)) (HAdd.hAdd ζ (OfNat.ofNat 1)))) →
  (forall (S' : Set X), RaylessOrdinals.Pools.Robust F S' ζ → RaylessOrdinals.Pools.Forced (RaylessOrdinals.Pools.Hits F S' ζ)) → (forall {e : X},
  Membership.mem S e → RaylessOrdinals.Pools.Forced
    (fun (J : Set (RaylessOrdinals.Ix κ)) =>
    Exists (fun (e' : X) => And (Membership.mem S e') (RaylessOrdinals.Pools.Hits F (Min.min S (Set.Ico e e')) ζ J)))) :=
  _

theorem RaylessOrdinals.Pools.Robust.mono.{u} :
  forall {κ : Cardinal} {X : Type u} [inst._@.RaylessOrdinals.Pools.1178164625._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.1178164625._hygCtx._hyg.7 : WellFoundedLT X] {F : X → Set (RaylessOrdinals.Ix κ)} {S : Set X} {ξ ζ : Ordinal}
    (h : RaylessOrdinals.Pools.Robust F S ξ) {S' : Set X},
  LE.le S S' → LE.le ζ ξ → RaylessOrdinals.Pools.Robust F S' ζ :=
  _

theorem RaylessOrdinals.Pools.Robust.of_union.{u} :
  forall {κ : Cardinal} {X : Type u} [inst._@.RaylessOrdinals.Pools.3337084485._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.3337084485._hygCtx._hyg.7 : WellFoundedLT X] {F : X → Set (RaylessOrdinals.Ix κ)} {ξ : Ordinal}
    (hκ : Cardinal.IsRegular κ) {A B : Set X},
  RaylessOrdinals.Pools.Robust F (Max.max A B) ξ → Or (RaylessOrdinals.Pools.Robust F A ξ) (RaylessOrdinals.Pools.Robust F B ξ) :=
  _

theorem RaylessOrdinals.Pools.exists_opow_le_Iio.{u} :
  forall {X : Type u} [inst._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.7 : WellFoundedLT X] {ζ : Ordinal} {T : Set X},
  LE.le (HPow.hPow Ordinal.omega0 (HAdd.hAdd ζ (OfNat.ofNat 1)))
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 : Set.Elem T) =>
        LT.lt x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26)) →
  Exists
    (fun (y : X) =>
    And (Membership.mem T y)
      (LE.le (HPow.hPow Ordinal.omega0 ζ)
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.88 x2._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.88 :
              Set.Elem (Min.min T (Set.Iio y))) =>
          LT.lt x1._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.88 x2._@.RaylessOrdinals.Pools.2255723418._hygCtx._hyg.88)))) :=
  _

theorem RaylessOrdinals.Pools.opow_succ_le_of_step.{u} :
  forall {X : Type u} [inst._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.4 : LinearOrder X]
    [inst._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.7 : WellFoundedLT X] {ζ : Ordinal} {S T : Set X},
  Set.Nonempty S → (forall (e : X),
    Membership.mem S e → Exists
      (fun (e' : X) =>
      And (Membership.mem S e')
        (LE.le (HPow.hPow Ordinal.omega0 ζ)
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.85 x2._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.85 :
                Set.Elem (Min.min T (Set.Ico e e'))) =>
            LT.lt x1._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.85 x2._@.RaylessOrdinals.Pools.325172169._hygCtx._hyg.85))))) →
  LE.le (HPow.hPow Ordinal.omega0 (HAdd.hAdd ζ (OfNat.ofNat 1)))
    (Ordinal.type
      (fun (x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 : Set.Elem T) =>
      LT.lt x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26)) :=
  _

theorem RaylessOrdinals.Predictable.ord_mul.{u} :
  forall {κ : Cardinal} (hκ : LT.lt (OfNat.ofNat 0) κ) {b : Ordinal},
  RaylessOrdinals.Predictable κ b → RaylessOrdinals.Predictable κ (HMul.hMul (Cardinal.ord κ) b) :=
  _

theorem RaylessOrdinals.Predictable.pos.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {b : Ordinal}, RaylessOrdinals.Predictable κ b → LT.lt (OfNat.ofNat 0) b :=
  _

theorem RaylessOrdinals.Predictable.setMapping.{u} :
  forall {κ : Cardinal} {b : Ordinal}, RaylessOrdinals.Predictable κ b → RaylessOrdinals.SetMapping κ b :=
  _

theorem RaylessOrdinals.RankGE.absorb.{u v} :
  forall {A : Type v} {h : A → Ordinal} {a : Ordinal} (ha : RaylessOrdinals.RankGE h a) (E : Set A) (t : A → Nat)
    (ht : (forall (n : Nat), Set.Finite (Set.ofPred (fun (i : A) => And (Membership.mem E i) (Eq (t i) n))))) (q : A → Ordinal),
  (forall (i : A), Not (Membership.mem E i) → LE.le (h i) (q i)) → (forall (i : A), Membership.mem E i → LE.le (Nat.cast (t i)) (q i)) →
  RaylessOrdinals.RankGE q a :=
  _

theorem RaylessOrdinals.RankGE.comp.{u v} :
  forall {A B : Type v} {f : A → Ordinal} {a : Ordinal} (h : RaylessOrdinals.RankGE f a) (j : B → A),
  Function.Injective j → RaylessOrdinals.RankGE (Function.comp f j) a :=
  _

theorem RaylessOrdinals.RankGE.const_of_card_le.{u v} :
  forall {A B : Type v} {b a : Ordinal},
  RaylessOrdinals.RankGE (fun (x._@.Init.Prelude.1596968041._hygCtx._hyg.15 : A) => b) a → LE.le (Cardinal.mk B) (Cardinal.mk A) →
  RaylessOrdinals.RankGE (fun (a._@._internal._hyg.0 : B) => b) a :=
  _

theorem RaylessOrdinals.RankGE.const_of_countable.{u v} :
  forall {A : Type v} [inst._@.RaylessOrdinals.MainAux.3859884109._hygCtx._hyg.3 : Countable A] {b : Ordinal},
  LE.le Ordinal.omega0 b → (forall (a : Ordinal),
  RaylessOrdinals.RankGE (fun (a._@._internal._hyg.0 : A) => b) a) :=
  _

theorem RaylessOrdinals.RankGE.const_self.{u v} :
  forall {A : Type v} (b : Ordinal), RaylessOrdinals.RankGE (fun (x._@.Init.Core.2559874634._hygCtx._hyg.24 : A) => b) b :=
  _

theorem RaylessOrdinals.RankGE.const_succ.{u v} :
  forall {A : Type v} {b : Ordinal},
  RaylessOrdinals.RankGE (fun (x._@.Init.Core.2559874634._hygCtx._hyg.24 : A) => b) (HAdd.hAdd b (OfNat.ofNat 1)) → RaylessOrdinals.RankGE
    (fun (x._@.RaylessOrdinals.Rank.3240033535._hygCtx._hyg.28 : A) => HAdd.hAdd b (OfNat.ofNat 1))
    (HAdd.hAdd (HAdd.hAdd b (OfNat.ofNat 1)) (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.RankGE.exists_comp.{u v} :
  forall {A B : Type v} {f : A → Ordinal} {a : Ordinal},
  RaylessOrdinals.RankGE f a → LE.le (Cardinal.mk B) (Cardinal.mk A) → Exists
    (fun (j : B → A) => And (Function.Injective j) (RaylessOrdinals.RankGE (Function.comp f j) a)) :=
  _

theorem RaylessOrdinals.RankGE.finite.{u v} :
  forall {A : Type v} {f : A → Ordinal} {n : Nat},
  RaylessOrdinals.RankGE f (Nat.cast n) → Set.Finite (Set.ofPred (fun (i : A) => Not (LE.le (Nat.cast n) (f i)))) :=
  _

theorem RaylessOrdinals.RankGE.mono.{u v} :
  forall {A : Type v} {f g : A → Ordinal} {a b : Ordinal},
  RaylessOrdinals.RankGE f a → Set.Finite (Set.ofPred (fun (i : A) => Not (LE.le (f i) (g i)))) → LE.le b a → RaylessOrdinals.RankGE g b :=
  _

theorem RaylessOrdinals.RankGE.of_finite_fibers.{u v} :
  forall {A : Type v} (a : Ordinal) (h : A → Nat),
  (forall (n : Nat), Set.Finite (Set.ofPred (fun (i : A) => Eq (h i) n))) → RaylessOrdinals.RankGE (fun (i : A) => Nat.cast (h i)) a :=
  _

theorem RaylessOrdinals.Rayless.comap.{u_1 u_2} :
  forall {V : Type u_1} {W : Type u_2} {G : SimpleGraph V},
  RaylessOrdinals.Rayless G → (forall {f : W → V},
  Function.Injective f → RaylessOrdinals.Rayless (SimpleGraph.comap f G)) :=
  _

theorem RaylessOrdinals.Rayless.map.{u_1 u_2} :
  forall {V : Type u_1} {W : Type u_2} {G : SimpleGraph W},
  RaylessOrdinals.Rayless G → (forall (f : Function.Embedding W V),
  RaylessOrdinals.Rayless (SimpleGraph.map (DFunLike.coe f) G)) :=
  _

theorem RaylessOrdinals.Schedule.exists_interleaved.{u} :
  forall {I : Type u} {Λ : Cardinal} (hΛ : Cardinal.IsRegular Λ) (hI : LT.lt (Cardinal.mk I) Λ) {l : I → Cardinal}
    {v w : (forall (i : I), RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix (l i))} (hv : (forall (i : I), StrictMono (v i)))
    (hw : (forall (i : I), StrictMono (w i))) {σ : (forall (i : I), RaylessOrdinals.Ix (l i))},
  (forall (i : I), IsLUB (Set.range (v i)) (σ i)) → (forall (i : I), IsLUB (Set.range (w i)) (σ i)) → Exists
    (fun (F : RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ) =>
    forall (i : I) (y : RaylessOrdinals.Ix Λ),
    And (LT.lt (w i y) (v i (F y))) (LT.lt (v i y) (w i (F y)))) :=
  _

theorem RaylessOrdinals.Schedule.exists_schedule_of_family.{u} :
  forall {τ Λ : Cardinal},
  Cardinal.IsRegular Λ → LT.lt τ Λ → (forall {D : Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ)},
  LE.le (Cardinal.mk (Set.Elem D)) Λ → (forall (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ),
    Membership.mem D t → RaylessOrdinals.Guessing.Gaps t) →
  (forall (F : RaylessOrdinals.Ix Λ → RaylessOrdinals.Ix Λ),
    Exists
      (fun (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix Λ) =>
      And (Membership.mem D t) (forall (j : RaylessOrdinals.Ix τ), RaylessOrdinals.Guessing.Closed F (t j)))) →
  (forall (l : RaylessOrdinals.Ix τ → Cardinal),
  (forall (i : RaylessOrdinals.Ix τ), Cardinal.IsRegular (l i)) → (forall (i : RaylessOrdinals.Ix τ), LT.lt Λ (l i)) → Exists
    (fun (S : (forall (i : RaylessOrdinals.Ix τ), Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i)))) =>
    And (forall (i : RaylessOrdinals.Ix τ), LE.le (Cardinal.mk (Set.Elem (S i))) (l i))
      (forall (B :
          RaylessOrdinals.Ix τ → (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i)) → (forall (i :
              RaylessOrdinals.Ix τ),
          RaylessOrdinals.Ix (l i))),
      (forall (j : RaylessOrdinals.Ix τ) (q q' : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i))),
        (forall (h k : RaylessOrdinals.Ix τ), LT.lt h k → LT.lt k j → Eq (q h k) (q' h k)) → Eq (B j q) (B j q')) →
      Exists
        (fun (q : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i))) =>
        And (forall (i : RaylessOrdinals.Ix τ), Membership.mem (S i) (q i))
          (forall (i j : RaylessOrdinals.Ix τ), LT.lt i j → LT.lt (B j q i) (q i j))))))) :=
  _

theorem RaylessOrdinals.Schedule.isLUB_congr.{u} :
  forall {L K : Type u} [inst._@.RaylessOrdinals.Schedule.3775632465._hygCtx._hyg.4 : LT L]
    [inst._@.RaylessOrdinals.Schedule.3775632465._hygCtx._hyg.7 : LinearOrder K] {v w : L → K} {F : L → L}
    (hvw : (forall (y : L), LT.lt (w y) (v (F y)))) (hwv : (forall (y : L), LT.lt (v y) (w (F y)))) {b : L} (hb : RaylessOrdinals.Guessing.Closed F b)
    {z : K},
  IsLUB (Set.image w (Set.ofPred (fun (ξ : L) => LT.lt ξ b))) z → IsLUB (Set.image v (Set.ofPred (fun (ξ : L) => LT.lt ξ b))) z :=
  _

theorem RaylessOrdinals.Schedule.play_of_schedule.{u} :
  forall {J : Type u} [inst._@.RaylessOrdinals.Schedule.4037116314._hygCtx._hyg.3 : LinearOrder J]
    [inst._@.RaylessOrdinals.Schedule.4037116314._hygCtx._hyg.6 : WellFoundedLT J] {K : J → Type u}
    [inst._@.RaylessOrdinals.Schedule.4037116314._hygCtx._hyg.12 : (forall (i : J), LT (K i))]
    [inst._@.RaylessOrdinals.Schedule.4037116314._hygCtx._hyg.21 : (forall (i : J), Nonempty (K i))] {S : (forall (i : J), Set (J → K i))}
    (hS :
      (forall (B : J → (forall (i : J), J → K i) → (forall (a : J), K a)),
      (forall (j : J) (q q' : (forall (i : J), J → K i)),
        (forall (h k : J), LT.lt h k → LT.lt k j → Eq (q h k) (q' h k)) → Eq (B j q) (B j q')) →
      Exists
        (fun (q : (forall (i : J), J → K i)) =>
        And (forall (i : J), Membership.mem (S i) (q i)) (forall (i j : J), LT.lt i j → LT.lt (B j q i) (q i j))))) {D : Type u}
    [inst._@.RaylessOrdinals.Schedule.4037116314._hygCtx._hyg.157 : Nonempty D] (P : J → (J → D) → (forall (i : J), K i) → D → Sort 0),
  (forall (j : J) (f g : J → D) (v w : (forall (i : J), K i)) (d : D),
    (forall (i : J), LT.lt i j → Eq (f i) (g i)) → (forall (i : J), LT.lt i j → Eq (v i) (w i)) → P j f v d → P j g w d) →
  (forall (j : J) (f : J → D),
    (forall (i : J), LT.lt i j → Exists (fun (v : (forall (i : J), K i)) => P i f v (f i))) → Exists
      (fun (β : (forall (i : J), K i)) =>
      forall (v : (forall (i : J), K i)),
      (forall (i : J), LT.lt i j → LT.lt (β i) (v i)) → Exists (fun (d : D) => P j f v d))) →
  Exists
    (fun (q : (forall (i : J), J → K i)) =>
    And (forall (i : J), Membership.mem (S i) (q i)) (Exists (fun (f : J → D) => forall (j : J), P j f (fun (i : J) => q i j) (f j)))) :=
  _

theorem RaylessOrdinals.Search.Closed.cons.{u} :
  forall {A : Type u} {T : List A → Set A} {C : Set A},
  RaylessOrdinals.Search.Closed T C → (forall {b : A},
  Membership.mem C b → RaylessOrdinals.Search.Closed (fun (l : List A) => T (List.cons b l)) C) :=
  _

theorem RaylessOrdinals.Search.Evades.of_block.{u} :
  forall {A : Type u} {g : List A → A} {o e : A} {s v r : List A},
  RaylessOrdinals.Evades g (HAppend.hAppend s (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r)) → RaylessOrdinals.Evades
    (fun (u : List A) => g (HAppend.hAppend (HAppend.hAppend s (RaylessOrdinals.Search.marked o u)) (List.cons o List.nil))) v :=
  _

theorem RaylessOrdinals.Search.NoBranch.block.{u} :
  forall {A : Type u} {o e : A} (hoe : Ne o e) {S R : Set (List A)},
  RaylessOrdinals.Search.NoBranch S → RaylessOrdinals.Search.NoBranch R → RaylessOrdinals.Search.NoBranch
    (Set.ofPred
      (fun (s : List A) =>
      Exists
        (fun (v : List A) =>
        And (Membership.mem S v)
          (Exists (fun (r : List A) => And (Membership.mem R r) (Eq s (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r))))))) :=
  _

theorem RaylessOrdinals.Search.block_apply.{u} :
  forall {A : Type u} (o e : A) (r v : List A) (i : Nat),
  LT.lt i (List.length v) → And
    (Eq (GetElem?.getElem? (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r) (HMul.hMul (OfNat.ofNat 2) i)) (Option.some o))
    (Eq (GetElem?.getElem? (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r) (HAdd.hAdd (HMul.hMul (OfNat.ofNat 2) i) (OfNat.ofNat 1)))
      (GetElem?.getElem? v i)) :=
  _

theorem RaylessOrdinals.Search.block_end.{u} :
  forall {A : Type u} (o e : A) (r v : List A),
  And (Eq (GetElem?.getElem? (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r) (HMul.hMul (OfNat.ofNat 2) (List.length v))) (Option.some e))
    (forall (i : Nat),
    Eq
      (GetElem?.getElem? (HAppend.hAppend (RaylessOrdinals.Search.block o e v) r)
        (HAdd.hAdd (HAdd.hAdd (HMul.hMul (OfNat.ofNat 2) (List.length v)) (OfNat.ofNat 1)) i)) (GetElem?.getElem? r i)) :=
  _

theorem RaylessOrdinals.Search.exists_bound.{u} :
  forall {A X : Type u} {C : Set A} {e : Nat → A},
  (forall (n : Nat), Membership.mem C (e n)) → (forall (a : A), Membership.mem C a → Exists (fun (n : Nat) => Eq (e n) a)) → (forall {N : Set X}
    (t : RaylessOrdinals.Search.Tree A X),
  RaylessOrdinals.Search.Null C N t → Exists
    (fun (f : List Nat → Nat) =>
    forall (h : List Nat → Nat),
    (forall (l : List Nat), LE.le (f l) (h l)) → Not (Membership.mem N (RaylessOrdinals.Search.descend e t h)))) :=
  _

theorem RaylessOrdinals.Search.exists_closed_Iio.{u} :
  forall {T :
      List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) → Set (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))},
  (forall (l : List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))), Set.Countable (T l)) → Exists
    (fun (d : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) => RaylessOrdinals.Search.Closed T (Set.Iio d)) :=
  _

theorem RaylessOrdinals.Search.exists_closed_descend.{u} :
  forall {A X : Type u} (w : X → List A) (t : RaylessOrdinals.Search.Tree A X),
  Exists
    (fun (T : List A → Set A) =>
    And (forall (l : List A), Set.Countable (T l))
      (forall (C : Set A) (a._@._internal._hyg.0 : RaylessOrdinals.Search.Closed T C) (e : Nat → A),
      (forall (n : Nat), Membership.mem C (e n)) → (forall (h : List Nat → Nat) (a : A),
      Membership.mem (w (RaylessOrdinals.Search.descend e t h)) a → Membership.mem C a))) :=
  _

theorem RaylessOrdinals.Search.exists_closed_null.{u} :
  forall {A X : Type u} {N : Set X} (t : RaylessOrdinals.Search.Tree A X),
  RaylessOrdinals.Search.Null Set.univ N t → Exists
    (fun (T : List A → Set A) =>
    And (forall (l : List A), Set.Countable (T l)) (forall (C : Set A), RaylessOrdinals.Search.Closed T C → RaylessOrdinals.Search.Null C N t)) :=
  _

theorem RaylessOrdinals.Search.exists_enum.{u} :
  forall {d : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))},
  Set.Nonempty (Set.Iio d) → Exists
    (fun (e : Nat → RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) =>
    Exists
      (fun (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Nat) =>
      And (forall (n : Nat), LT.lt (e n) d)
        (forall (a : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))), LT.lt a d → Eq (e (i a)) a))) :=
  _

theorem RaylessOrdinals.Search.exists_pick.{u} :
  forall {A : Type u} (key : A → Ordinal) (e : Nat → A) (m : Nat),
  Exists (fun (j : Nat) => forall (i : Nat), LE.le i m → LE.le (key (e i)) (key (e j))) :=
  _

theorem RaylessOrdinals.Search.exists_selector.{u} (hD : RaylessOrdinals.Dominated (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {X : Type u} (t : RaylessOrdinals.Search.Tree (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) X)
    (w : X → List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))))
    (num : Nat → RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))),
  Exists
    (fun (c : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) =>
    Exists
      (fun (sel :
          RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) →
          X) =>
      And (forall (z : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (n : Nat), LT.lt (num n) (c z))
        (And
          (forall (z : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))
            (s : List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))))
            (a : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))),
          Membership.mem (w (sel z s)) a → LT.lt a (c z))
          (forall (N : List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) → Set X),
          (forall (s : List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))), RaylessOrdinals.Search.Null Set.univ (N s) t) → Exists
            (fun (z : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) =>
            forall (s : List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))),
            (forall (a : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))), Membership.mem s a → LT.lt a (c z)) → Not
              (Membership.mem (N s) (sel z s))))))) :=
  _

theorem RaylessOrdinals.Search.exists_surjective.{u} :
  forall {L : Type u} [inst._@.RaylessOrdinals.Search.3048125770._hygCtx._hyg.3 : Nonempty L],
  LE.le (Cardinal.mk L) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (c : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → L) => Function.Surjective c) :=
  _

theorem RaylessOrdinals.Search.exists_tree.{u} :
  forall {X : Type u} [inst._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.3 : LinearOrder X]
    [inst._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.6 : WellFoundedLT X] (ξ : Ordinal)
    (a._@._internal._hyg.0 : LE.le (Ordinal.card ξ) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (S : Set X),
  LE.le (HPow.hPow Ordinal.omega0 ξ)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.24 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.24 : Set.Elem S) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.24 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.24)) →
  Exists
    (fun (t : RaylessOrdinals.Search.Tree (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) X) =>
    forall (N : Set X),
    LT.lt
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.96 x2._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.96 : Set.Elem (Min.min N S)) =>
          LT.lt x1._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.96 x2._@.RaylessOrdinals.Search.584673089._hygCtx._hyg.96))
        (HPow.hPow Ordinal.omega0 ξ) →
    RaylessOrdinals.Search.Null Set.univ N t) :=
  _

theorem RaylessOrdinals.Search.marked_append.{u} :
  forall {A : Type u} (o : A) (u v : List A),
  Eq (RaylessOrdinals.Search.marked o (HAppend.hAppend u v)) (HAppend.hAppend (RaylessOrdinals.Search.marked o u) (RaylessOrdinals.Search.marked o v)) :=
  _

theorem RaylessOrdinals.Search.mem_marked.{u} :
  forall {A : Type u} {o a : A} {v : List A}, Membership.mem (RaylessOrdinals.Search.marked o v) a → Or (Eq a o) (Membership.mem v a) :=
  _

theorem RaylessOrdinals.Search.noBranch_blocks.{u} :
  forall {A : Type u} {o e : A} (hoe : Ne o e) {S : Set (List A)} (hS : RaylessOrdinals.Search.NoBranch S) {p : A → List A → List A},
  (forall (z : A) (s : List A), Membership.mem S (p z s)) → (forall (m : Nat),
  RaylessOrdinals.Search.NoBranch
    (Set.ofPred
      (fun (r : List A) =>
      Exists (fun (l : List A) => Exists (fun (s : List A) => And (Eq (List.length l) m) (Eq r (RaylessOrdinals.Search.blocks o e p l s))))))) :=
  _

theorem RaylessOrdinals.Search.not_evades_blocks.{u} :
  forall {A : Type u} [inst._@.RaylessOrdinals.Search.4229572638._hygCtx._hyg.3 : Preorder A] {o e : A} {p : A → List A → List A} {c : A → A},
  (forall (z : A), LT.lt o (c z)) → (forall (z : A), LT.lt e (c z)) → (forall (z : A) (s : List A) (a : A),
    Membership.mem (p z s) a → LT.lt a (c z)) →
  (forall {g : List A → A} {z : A}
    (hz :
      (forall (s : List A),
      (forall (a : A), Membership.mem s a → LT.lt a (c z)) → Not
        (RaylessOrdinals.Evades (fun (u : List A) => g (HAppend.hAppend (HAppend.hAppend s (RaylessOrdinals.Search.marked o u)) (List.cons o List.nil)))
          (p z s)))) (l s : List A),
  Membership.mem l z → List.Pairwise (fun (a b : A) => LE.le (c a) (c b)) l → (forall (y : A) (a._@._internal._hyg.0 : Membership.mem l y) (a : A),
    Membership.mem s a → LT.lt a (c y)) →
  Not (RaylessOrdinals.Evades g (HAppend.hAppend s (RaylessOrdinals.Search.blocks o e p l s)))) :=
  _

theorem RaylessOrdinals.Search.ofFn_prefix_iff.{u} :
  forall {A : Type u} (f : Nat → A) {n : Nat} {v : List A},
  Iff (List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) v) (forall (i : Nat), LT.lt i n → Eq (GetElem?.getElem? v i) (Option.some (f i))) :=
  _

theorem RaylessOrdinals.SetMapping.mul.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {e q : Ordinal},
  LT.lt (OfNat.ofNat 0) e → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) e) →
  RaylessOrdinals.SetMapping κ (HMul.hMul (HPow.hPow (Cardinal.ord κ) e) q) :=
  _

theorem RaylessOrdinals.SetMapping.negative.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ) → (forall {β : Ordinal},
  LE.le (Ordinal.card β) κ → RaylessOrdinals.SetMapping κ β → Not (RaylessOrdinals.HasPathOrIndepSetOfType β)) :=
  _

theorem RaylessOrdinals.SetMapping.of_type.{u} :
  forall {κ : Cardinal} {β : Ordinal} {V : Type u} [inst._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.5 : LinearOrder V]
    [inst._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.8 : WellFoundedLT V]
    (hV :
      Eq
        (Ordinal.type
          (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : V) =>
          LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40)) β)
    (F : V → Finset (RaylessOrdinals.Ix κ)),
  (forall (i : RaylessOrdinals.Ix κ),
    LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.66 x2._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.66 :
            Set.Elem (Set.ofPred (fun (x : V) => Not (Membership.mem (F x) i)))) =>
        LT.lt x1._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.66 x2._@.RaylessOrdinals.Criterion.1094320537._hygCtx._hyg.66)) β) →
  RaylessOrdinals.SetMapping κ β :=
  _

theorem RaylessOrdinals.Singular.Apart.symm.{u} :
  forall {V : Type u} {r : V → V → Sort 0} {x y : V}, RaylessOrdinals.Singular.Apart r x y → RaylessOrdinals.Singular.Apart r y x :=
  _

theorem RaylessOrdinals.Singular.Good.congr.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.3367718672._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.3367718672._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.3367718672._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {r : V → V → Sort 0} {m : J → Cardinal}
    {S : (forall (i : J), Set (J → A i))} {j : J} {D D' : J → RaylessOrdinals.Singular.Stage J A V} {d : RaylessOrdinals.Singular.Stage J A V},
  (forall (i : J), LT.lt i j → Eq (D i) (D' i)) → RaylessOrdinals.Singular.Good κ r m S j D d → RaylessOrdinals.Singular.Good κ r m S j D' d :=
  _

theorem RaylessOrdinals.Singular.apart_of_early.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.3904917629._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.3904917629._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.3904917629._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {r : V → V → Sort 0} {m : J → Cardinal}
    {S : (forall (i : J), Set (J → A i))} {j : J} {D : J → RaylessOrdinals.Singular.Stage J A V}
    (hD : (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i))) {i k : J},
  LT.lt i j → LT.lt k j → Ne i k → (forall {x y : V},
  Membership.mem (RaylessOrdinals.Singular.early D i j) x → Membership.mem (RaylessOrdinals.Singular.early D k j) y → RaylessOrdinals.Singular.Apart r
    x y) :=
  _

theorem RaylessOrdinals.Singular.chosen_congr.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.3994757499._hygCtx._hyg.7 : LinearOrder J] {D D' : J → RaylessOrdinals.Singular.Stage J A V}
    {j : J},
  (forall (i : J), LT.lt i j → Eq (D i) (D' i)) → (forall (v : (forall (x : J), A x)),
  Eq (RaylessOrdinals.Singular.chosen D j v) (RaylessOrdinals.Singular.chosen D' j v)) :=
  _

theorem RaylessOrdinals.Singular.early_congr.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.411240724._hygCtx._hyg.7 : LinearOrder J] {D D' : J → RaylessOrdinals.Singular.Stage J A V}
    {j : J},
  (forall (i : J), LT.lt i j → Eq (D i) (D' i)) → (forall {i : J},
  LT.lt i j → Eq (RaylessOrdinals.Singular.early D i j) (RaylessOrdinals.Singular.early D' i j)) :=
  _

theorem RaylessOrdinals.Singular.exists_antichain.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Singular.1788433180._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.1788433180._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal} (hunc : LT.lt Cardinal.aleph0 κ)
    (hsing : Not (Cardinal.IsRegular κ)) {δ : Ordinal} (hδ : Eq (Ordinal.card δ) κ)
    (hV :
      Eq
        (Ordinal.type
          (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149 : V) =>
          LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.149))
        (HPow.hPow Ordinal.omega0 δ)) {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → Exists
    (fun (W : Set V) =>
    And (forall (x : V) (a._@._internal._hyg.0 : Membership.mem W x) (y : V), Membership.mem W y → Not (r x y))
      (Eq
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.CohenAux.648645078._hygCtx._hyg.279 x2._@.RaylessOrdinals.CohenAux.648645078._hygCtx._hyg.279 : Set.Elem W) =>
          LT.lt x1._@.RaylessOrdinals.CohenAux.648645078._hygCtx._hyg.279 x2._@.RaylessOrdinals.CohenAux.648645078._hygCtx._hyg.279))
        (HPow.hPow Ordinal.omega0 δ))) :=
  _

theorem RaylessOrdinals.Singular.exists_batch.{u} :
  forall {Q V : Type u} [inst._@.RaylessOrdinals.Singular.3835802253._hygCtx._hyg.4 : Nonempty Q] {G : SimpleGraph V} {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → (forall {κ c e : Cardinal} (hκ : Order.IsSuccLimit κ) (hc : LE.le Cardinal.aleph0 c) (hce : LE.le c e)
    (heκ : LT.lt e κ) {S : Set Q} (hS : LE.le (Cardinal.mk (Set.Elem S)) e) {Y : Set (Set V)},
  LE.le (Cardinal.mk (Set.Elem Y)) c → (forall (F : Set V → Set V),
  (forall (R : Set V), LE.le (F R) R) → (forall (R : Set V), Membership.mem Y R → LE.le κ (Cardinal.mk (Set.Elem (F R)))) → Exists
    (fun (B : Set V) =>
    Exists
      (fun (l : V → Q) =>
      And (forall (x : V) (a._@._internal._hyg.0 : Membership.mem B x) (y : V), Membership.mem B y → Not (r x y))
        (And (LT.lt (Cardinal.mk (Set.Elem B)) κ)
          (And (forall (x : V), Membership.mem B x → Exists (fun (R : Set V) => And (Membership.mem Y R) (Membership.mem (F R) x)))
            (forall (s : Q) (a._@._internal._hyg.0 : Membership.mem S s) (R : Set V),
            Membership.mem Y R → LE.le c
              (Cardinal.mk (Set.Elem (Set.ofPred (fun (x : V) => And (Membership.mem B x) (And (Membership.mem R x) (Eq (l x) s))))))))))))) :=
  _

theorem RaylessOrdinals.Singular.exists_bounds.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {G : SimpleGraph V} {r : V → V → Sort 0}
    {m : J → Cardinal} {S : (forall (i : J), Set (J → A i))} {j : J} {D : J → RaylessOrdinals.Singular.Stage J A V}
    [inst._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.44 : (forall (i : J), LinearOrder (A i))]
    [inst._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.53 : (forall (i : J), Nonempty (A i))],
  RaylessOrdinals.NormalOrder G r → LT.lt Cardinal.aleph0 κ → LT.lt (Cardinal.mk (Set.Elem (Set.Iio j))) (Ordinal.cof (Cardinal.ord κ)) → Monotone
      m →
  (forall (i : J), LE.le Cardinal.aleph0 (m i)) → (forall (i : J), LE.le (Cardinal.mk J) (m i)) → (forall (i : J) (T : Set (A i)),
    LE.le (Cardinal.mk (Set.Elem T)) (m i) → Exists (fun (b : A i) => forall (a : A i), Membership.mem T a → LT.lt a b)) →
  Exists
      (fun (η : Ordinal) =>
      And (LE.le (Cardinal.ord κ) η)
        (Eq
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.184 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.184 :
                Set.Elem Set.univ) =>
            LT.lt x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.184 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.184))
          (HPow.hPow Ordinal.omega0 η))) →
  (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i)) → Exists
    (fun (β : (forall (i : J), A i)) =>
    forall (q : (forall (i : J), A i)) (a._@._internal._hyg.0 : (forall (i : J), LT.lt i j → LT.lt (β i) (q i))) (R : Set V),
    Membership.mem (RaylessOrdinals.Singular.requests D (Set.Iio j)) R → LE.le
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.326 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.326 : Set.Elem R) =>
        LT.lt x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.326 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.326))
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.349 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.349 :
            Set.Elem (RaylessOrdinals.Singular.rest r D j R q)) =>
        LT.lt x1._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.349 x2._@.RaylessOrdinals.Singular.2460975217._hygCtx._hyg.349))) :=
  _

theorem RaylessOrdinals.Singular.exists_children.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.6 : WellFoundedLT V] {κ c : Cardinal},
  LT.lt Cardinal.aleph0 κ → LE.le Cardinal.aleph0 c → (forall {Y : Set (Set V)} (hY : LE.le (Cardinal.mk (Set.Elem Y)) c) (F : Set V → Set V),
  (forall (R : Set V), LE.le (F R) R) → (forall (R : Set V),
    Membership.mem Y R → LE.le
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.133 x2._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.133 : Set.Elem R) =>
        LT.lt x1._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.133 x2._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.133))
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.96 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.96 : Set.Elem (F R)) =>
        LT.lt x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.96 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.96))) →
  Exists
    (fun (N : Set (Set V)) =>
    And (LE.le (Cardinal.mk (Set.Elem N)) c)
      (And
        (forall (K : Set V),
        Membership.mem N K → Exists
          (fun (η : Ordinal) =>
          And (LE.le (Cardinal.ord κ) η)
            (Eq
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 :
                    Set.Elem K) =>
                LT.lt x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178))
              (HPow.hPow Ordinal.omega0 η))))
        (And (forall (K : Set V), Membership.mem N K → Exists (fun (R : Set V) => And (Membership.mem Y R) (LE.le K (F R))))
          (forall (R : Set V),
          Membership.mem Y R → (forall (η : Ordinal),
          Eq
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 :
                    Set.Elem R) =>
                LT.lt x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.178))
              (HPow.hPow Ordinal.omega0 η) →
          LT.lt (Cardinal.ord κ) η → LE.le (RaylessOrdinals.expansionCost η) c → Exists
            (fun (C : Set (Set V)) =>
            And (LE.le C N)
              (And
                (forall (K : Set V),
                Membership.mem C K → Exists
                  (fun (ξ : Ordinal) =>
                  And (LT.lt ξ η)
                    (And (LE.le (Cardinal.ord κ) ξ)
                      (Eq
                        (Ordinal.type
                          (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 :
                              Set.Elem K) =>
                          LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129))
                        (HPow.hPow Ordinal.omega0 ξ)))))
                (forall (W : Set V),
                (forall (K : Set V),
                  Membership.mem C K → LE.le
                    (Ordinal.type
                      (fun (x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.304 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.304 : Set.Elem K) =>
                      LT.lt x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.304 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.304))
                    (Ordinal.type
                      (fun (x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.481 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.481 :
                          Set.Elem (Min.min W K)) =>
                      LT.lt x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.481 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.481))) →
                LE.le (HPow.hPow Ordinal.omega0 η)
                  (Ordinal.type
                    (fun (x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.510 x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.510 :
                        Set.Elem (Min.min W R)) =>
                    LT.lt x1._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.510
                      x2._@.RaylessOrdinals.Singular.1014083229._hygCtx._hyg.510))))))))))) :=
  _

theorem RaylessOrdinals.Singular.exists_cofinal_cardinals.{u} :
  forall {κ : Cardinal},
  Cardinal.IsSingular κ → Exists
    (fun (m : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ))) → Cardinal) =>
    And (Monotone m)
      (And (forall (j : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ)))), LT.lt (m j) κ)
        (And (forall (j : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ)))), LE.le Cardinal.aleph0 (m j))
          (And
            (forall (j : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ)))),
            LE.le (Order.succ (Order.succ (Ordinal.cof (Cardinal.ord κ)))) (m j))
            (forall (c : Cardinal),
            LT.lt c κ → (forall (i : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ)))),
            Exists (fun (j : Ordinal.ToType (Cardinal.ord (Ordinal.cof (Cardinal.ord κ)))) => And (LT.lt i j) (LE.le c (m j))))))))) :=
  _

theorem RaylessOrdinals.Singular.exists_stage.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.10 : (forall (i : J), LinearOrder (A i))]
    [inst._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.19 : (forall (i : J), Nonempty (A i))]
    [inst._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.28 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.31 : WellFoundedLT V] {κ : Cardinal} {G : SimpleGraph V} {r : V → V → Sort 0}
    {m : J → Cardinal} {S : (forall (i : J), Set (J → A i))},
  RaylessOrdinals.NormalOrder G r → LT.lt Cardinal.aleph0 κ → Order.IsSuccLimit κ → (forall (j : J),
    LT.lt (Cardinal.mk (Set.Elem (Set.Iio j))) (Ordinal.cof (Cardinal.ord κ))) →
  Monotone m → (forall (i : J), LE.le Cardinal.aleph0 (m i)) → (forall (i : J), LE.le (Cardinal.mk J) (m i)) → (forall (i : J), LT.lt (m i) κ) →
  (forall (i : J) (T : Set (A i)),
    LE.le (Cardinal.mk (Set.Elem T)) (m i) → Exists (fun (b : A i) => forall (a : A i), Membership.mem T a → LT.lt a b)) →
  (forall (i : J), LE.le (Cardinal.mk (Set.Elem (S i))) (Order.succ (m i))) → Exists
      (fun (η : Ordinal) =>
      And (LE.le (Cardinal.ord κ) η)
        (Eq
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.210 x2._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.210 :
                Set.Elem Set.univ) =>
            LT.lt x1._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.210 x2._@.RaylessOrdinals.Singular.2853093880._hygCtx._hyg.210))
          (HPow.hPow Ordinal.omega0 η))) →
  (forall (j : J) (D : J → RaylessOrdinals.Singular.Stage J A V),
  (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i)) → Exists
    (fun (β : (forall (i : J), A i)) =>
    forall (q : (forall (i : J), A i)),
    (forall (i : J), LT.lt i j → LT.lt (β i) (q i)) → Exists
      (fun (d : RaylessOrdinals.Singular.Stage J A V) =>
      And (RaylessOrdinals.Singular.Good κ r m S j D d) (forall (i : J), LT.lt i j → Eq (RaylessOrdinals.Singular.Stage.answer d i) (q i))))) :=
  _

theorem RaylessOrdinals.Singular.exists_strict_bound.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {s : Set (RaylessOrdinals.Ix κ)},
  LT.lt (Cardinal.mk (Set.Elem s)) κ → Exists
    (fun (c : RaylessOrdinals.Ix κ) => forall (x : RaylessOrdinals.Ix κ), Membership.mem s x → LT.lt x c) :=
  _

theorem RaylessOrdinals.Singular.exists_subset_type_eq.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Singular.2043872593._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.2043872593._hygCtx._hyg.6 : WellFoundedLT V] {a : Ordinal} {S : Set V},
  LE.le a
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 : Set.Elem S) =>
        LT.lt x1._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26 x2._@.RaylessOrdinals.Clocks.1435338544._hygCtx._hyg.26)) →
  Exists
    (fun (T : Set V) =>
    And (LE.le T S)
      (Eq
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.CohenAux.1766712316._hygCtx._hyg.76 x2._@.RaylessOrdinals.CohenAux.1766712316._hygCtx._hyg.76 : Set.Elem T) =>
          LT.lt x1._@.RaylessOrdinals.CohenAux.1766712316._hygCtx._hyg.76 x2._@.RaylessOrdinals.CohenAux.1766712316._hygCtx._hyg.76)) a)) :=
  _

theorem RaylessOrdinals.Singular.le_mk_of_opow_le.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Singular.542616418._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.542616418._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → (forall {η : Ordinal} (hη : LE.le (Cardinal.ord κ) η) {R : Set V},
  LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 : Set.Elem R) =>
        LT.lt x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24)) →
  LE.le κ (Cardinal.mk (Set.Elem R))) :=
  _

theorem RaylessOrdinals.Singular.mem_chosen_of_early.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.2709660042._hygCtx._hyg.7 : LinearOrder J] {D : J → RaylessOrdinals.Singular.Stage J A V}
    {i k j : J},
  LT.lt i k → LT.lt k j → (forall {x : V},
  Membership.mem (RaylessOrdinals.Singular.early D i j) x → Membership.mem
    (RaylessOrdinals.Singular.chosen D k (RaylessOrdinals.Singular.Stage.answer (D k))) x) :=
  _

theorem RaylessOrdinals.Singular.mem_rest_or.{u} :
  forall {J : Type u} {A : J → Type u} {V : Type u} [inst._@.RaylessOrdinals.Singular.2413360948._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.2413360948._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.2413360948._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {G : SimpleGraph V} {r : V → V → Sort 0}
    {m : J → Cardinal} {S : (forall (i : J), Set (J → A i))} {j : J} {D : J → RaylessOrdinals.Singular.Stage J A V}
    (hr : RaylessOrdinals.NormalOrder G r) (hD : (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i))) {R : Set V}
    (hR : Membership.mem (RaylessOrdinals.Singular.requests D (Set.Iio j)) R) {v w : (forall (i : J), A i)}
    (hvw : (forall (i : J), LT.lt i j → Membership.mem (RaylessOrdinals.Singular.requests D (Set.Iic i)) R → Ne (v i) (w i))) {x : V},
  Membership.mem R x → Not (Membership.mem (RaylessOrdinals.Singular.shadow r D j) x) → Or (Membership.mem (RaylessOrdinals.Singular.rest r D j R v) x)
    (Membership.mem (RaylessOrdinals.Singular.rest r D j R w) x) :=
  _

theorem RaylessOrdinals.Singular.mk_iUnion_le_of_le.{u} :
  forall {c : Cardinal} (hc : LE.le Cardinal.aleph0 c) {ι V : Type u} (hι : LE.le (Cardinal.mk ι) c) (A : ι → Set V),
  (forall (i : ι), LE.le (Cardinal.mk (Set.Elem (A i))) c) → LE.le (Cardinal.mk (Set.Elem (Set.iUnion (fun (h : ι) => A h)))) c :=
  _

theorem RaylessOrdinals.Singular.mk_iUnion_lt_of_lt_cof.{u} :
  forall {κ : Cardinal} (hunc : LT.lt Cardinal.aleph0 κ) {ι V : Type u} (hι : LT.lt (Cardinal.mk ι) (Ordinal.cof (Cardinal.ord κ)))
    (A : ι → Set V),
  (forall (i : ι), LT.lt (Cardinal.mk (Set.Elem (A i))) κ) → LT.lt (Cardinal.mk (Set.Elem (Set.iUnion (fun (h : ι) => A h)))) κ :=
  _

theorem RaylessOrdinals.Singular.mk_requests_le.{u} :
  forall {J : Type u} {A : J → Type u} {V : Type u} {D : J → RaylessOrdinals.Singular.Stage J A V} {I : Set J} {c : Cardinal},
  LE.le Cardinal.aleph0 c → LE.le (Cardinal.mk J) c → (forall (i : J),
    Membership.mem I i → LE.le (Cardinal.mk (Set.Elem (RaylessOrdinals.Singular.Stage.new (D i)))) c) →
  LE.le (Cardinal.mk (Set.Elem (RaylessOrdinals.Singular.requests D I))) c :=
  _

theorem RaylessOrdinals.Singular.mk_shadow_lt.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.4242823141._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.4242823141._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.4242823141._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {G : SimpleGraph V} {r : V → V → Sort 0}
    {m : J → Cardinal} {S : (forall (i : J), Set (J → A i))} {j : J} {D : J → RaylessOrdinals.Singular.Stage J A V},
  RaylessOrdinals.NormalOrder G r → LT.lt Cardinal.aleph0 κ → LT.lt (Cardinal.mk (Set.Elem (Set.Iio j))) (Ordinal.cof (Cardinal.ord κ)) →
  (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i)) → LT.lt
    (Cardinal.mk (Set.Elem (RaylessOrdinals.Singular.shadow r D j))) κ :=
  _

theorem RaylessOrdinals.Singular.not_rel_of_early.{u} :
  forall {J A V : Type u} [inst._@.RaylessOrdinals.Singular.2336509592._hygCtx._hyg.7 : LinearOrder J]
    [inst._@.RaylessOrdinals.Singular.2336509592._hygCtx._hyg.10 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.2336509592._hygCtx._hyg.13 : WellFoundedLT V] {κ : Cardinal} {r : V → V → Sort 0} {m : J → Cardinal}
    {S : (forall (i : J), Set (J → A i))} {j : J} {D : J → RaylessOrdinals.Singular.Stage J A V}
    (hD : (forall (i : J), LT.lt i j → RaylessOrdinals.Singular.Good κ r m S i D (D i))) {i k : J},
  LT.lt i j → LT.lt k j → (forall {x y : V},
  Membership.mem (RaylessOrdinals.Singular.early D i j) x → Membership.mem (RaylessOrdinals.Singular.early D k j) y → Not (r x y)) :=
  _

theorem RaylessOrdinals.Singular.opow_le_type_diff.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal} (hunc : LT.lt Cardinal.aleph0 κ) {η : Ordinal}
    (hη : LE.le (Cardinal.ord κ) η) {R P : Set V},
  LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 : Set.Elem R) =>
        LT.lt x1._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129 x2._@.RaylessOrdinals.SumsAux.3767032311._hygCtx._hyg.129)) →
  LT.lt (Cardinal.mk (Set.Elem P)) κ → LE.le (HPow.hPow Ordinal.omega0 η)
    (Ordinal.type
      (fun (x1._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.76 x2._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.76 :
          Set.Elem (SDiff.sdiff R P)) =>
      LT.lt x1._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.76 x2._@.RaylessOrdinals.Singular.1036277017._hygCtx._hyg.76)) :=
  _

theorem RaylessOrdinals.Singular.requests_congr.{u} :
  forall {J : Type u} {A : J → Type u} {V : Type u} {D D' : J → RaylessOrdinals.Singular.Stage J A V} {I : Set J},
  (forall (i : J), Membership.mem I i → Eq (D i) (D' i)) → Eq (RaylessOrdinals.Singular.requests D I) (RaylessOrdinals.Singular.requests D' I) :=
  _

theorem RaylessOrdinals.Singular.type_univ_set.{u} :
  forall {α : Type u} [inst._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.3 : LinearOrder α]
    [inst._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.6 : WellFoundedLT α],
  Eq
    (Ordinal.type
      (fun (x1._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 x2._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 : Set.Elem Set.univ) =>
      LT.lt x1._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21 x2._@.RaylessOrdinals.Descent.2779392502._hygCtx._hyg.21))
    (Ordinal.type
      (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : α) =>
      LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40)) :=
  _

theorem RaylessOrdinals.Slalom.below_concat :
  forall {K : Nat → Nat} {v : List Nat} {a : Nat},
  Iff (RaylessOrdinals.Slalom.Below K (HAppend.hAppend v (List.cons a List.nil))) (And (RaylessOrdinals.Slalom.Below K v) (LE.le a (K (List.length v)))) :=
  _

theorem RaylessOrdinals.Slalom.exists_blocks.{v} :
  forall {A Z J : Type v} [inst._@.RaylessOrdinals.Slaloms.2813348518._hygCtx._hyg.5 : LinearOrder A] {ν : Nat → A} {dec : Nat → List Nat},
  Function.Surjective dec → (forall {e : A → Nat → A} (he : Monotone (fun (a : A) => Set.range (e a)))
    (hνe : (forall (a : A) (n : Nat), Membership.mem (Set.range (e a)) (ν n))) (δ : Z → A) (j : Z → J) {V : J → Nat → List Nat},
  (forall (j : J) (n : Nat), Eq (List.length (V j n)) (HAdd.hAdd n (OfNat.ofNat 1))) → (forall (m : Nat) (H : Finset Z),
  Exists
    (fun (L : List (List A)) =>
    And (Eq (List.length L) (Finset.card H))
      (And (forall (b : List A), Membership.mem L b → RaylessOrdinals.Slalom.Block ν b)
        (And
          (forall (x : A),
          Membership.mem (List.flatten L) x → Exists (fun (z : Z) => And (Membership.mem H z) (Membership.mem (Set.range (e (δ z))) x)))
          (forall (z : Z) (a._@._internal._hyg.0 : Membership.mem H z) (g : List A → A),
          (forall (s : List A),
            (forall (x : A), Membership.mem s x → Membership.mem (Set.range (e (δ z))) x) → Membership.mem (Set.range (e (δ z))) (g s)) →
          (forall (n : Nat), Not (RaylessOrdinals.Evades (RaylessOrdinals.Slalom.induced ν dec (e (δ z)) g n) (V (j z) n))) → Not
            (RaylessOrdinals.Evades g (List.cons (ν m) (List.flatten L))))))))) :=
  _

theorem RaylessOrdinals.Slalom.exists_bounds (G : List Nat → Nat) :
  Exists
    (fun (K : Nat → Nat) =>
    Exists
      (fun (D : Nat → Finset (List Nat)) =>
      forall (v : List Nat),
      RaylessOrdinals.Slalom.Below K v → And (Membership.mem (D (List.length v)) v) (LE.le (G v) (K (List.length v))))) :=
  _

theorem RaylessOrdinals.Slalom.exists_greedy.{v} :
  forall {ι : Type v} (K : ι → Nat → Nat) (p : ι → List Nat → Nat) (m : Nat) (T : Finset ι) (v : List Nat),
  LE.le (Finset.card T) m → (forall (c : ι), Membership.mem T c → RaylessOrdinals.Slalom.Below (K c) v) → Exists
    (fun (w : List Nat) =>
    And (Eq (List.length w) m)
      (forall (c : ι) (a._@._internal._hyg.0 : Membership.mem T c) (G : List Nat → Nat),
      (forall (u : List Nat),
        LT.lt (List.length u) (HAdd.hAdd (List.length v) m) → RaylessOrdinals.Slalom.Below (K c) u → And (Eq (G u) (p c u))
          (LE.le (G u) (K c (List.length u)))) →
      Not (RaylessOrdinals.Evades G (HAppend.hAppend v w)))) :=
  _

theorem RaylessOrdinals.Slalom.exists_not_prefix.{v} :
  forall {A : Type v} {ν : Nat → A},
  Function.Injective ν → (forall (k : Nat) (f : Nat → A),
  Exists
    (fun (N : Nat) =>
    forall (L : List (List A)),
    Eq (List.length L) k → (forall (b : List A), Membership.mem L b → RaylessOrdinals.Slalom.Block ν b) → Not
      (List.IsPrefix (List.ofFn (fun (i : Fin N) => f (Fin.val i))) (List.flatten L)))) :=
  _

theorem RaylessOrdinals.Slalom.exists_words.{v} :
  forall {J : Type v} (S : J → Nat → Finset Nat),
  (forall (i : J) (n : Nat), LE.le (Finset.card (S i n)) (HAdd.hAdd n (OfNat.ofNat 1))) → (forall (x : Nat → Nat),
    Exists (fun (i : J) => forall (n : Nat), Membership.mem (S i n) (x n))) →
  Exists
    (fun (V : J → Nat → List Nat) =>
    And (forall (j : J) (n : Nat), Eq (List.length (V j n)) (HAdd.hAdd n (OfNat.ofNat 1)))
      (forall (G : Nat → List Nat → Nat), Exists (fun (j : J) => forall (n : Nat), Not (RaylessOrdinals.Evades (G n) (V j n))))) :=
  _

theorem RaylessOrdinals.UniversalFamily.exists_graph.{u} :
  forall {κ : Cardinal} (h : RaylessOrdinals.UniversalFamily κ) (hκ : LE.le Cardinal.aleph0 κ) {V : Type u},
  LE.le (Cardinal.mk V) κ → (forall (F : V → Finset (RaylessOrdinals.Ix κ)),
  Exists
    (fun (G : SimpleGraph V) =>
    And (RaylessOrdinals.Rayless G)
      (forall (A : Set V),
      SimpleGraph.IsIndepSet G A → Exists (fun (i : RaylessOrdinals.Ix κ) => forall (x : V), Membership.mem A x → Not (Membership.mem (F x) i))))) :=
  _

theorem RaylessOrdinals.UniversalFamily.exists_rayless.{u} (h : RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {β : Ordinal},
  LE.le (Ordinal.card β) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (G : SimpleGraph (Ordinal.ToType β)) =>
    And (RaylessOrdinals.Rayless G)
      (forall (s : Set (Ordinal.ToType β)),
      SimpleGraph.IsIndepSet G s → LT.lt
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 x2._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 : Set.Elem s) =>
          LT.lt x1._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 x2._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57))
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :=
  _

theorem RaylessOrdinals.UniversalFamily.exists_sequences.{u} :
  forall {κ : Cardinal} (h : RaylessOrdinals.UniversalFamily κ) {V : Type u} (F : V → Finset (RaylessOrdinals.Ix κ)),
  Exists
    (fun (w : V → List (RaylessOrdinals.Ix κ)) =>
    And
      (Not
        (Exists
          (fun (f : Nat → RaylessOrdinals.Ix κ) =>
          forall (n : Nat),
          Exists (fun (x : V) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (w x)))))
      (forall (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ),
      Exists (fun (i : RaylessOrdinals.Ix κ) => forall (y : V), RaylessOrdinals.Evades g (w y) → Not (Membership.mem (F y) i)))) :=
  _

theorem RaylessOrdinals.UniversalFamily.exists_sequences_lt_threshold.{u} (h :
    RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {β : Ordinal},
  LE.le (Ordinal.card β) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (w : Ordinal.ToType β → List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))) =>
    And
      (Not
        (Exists
          (fun (f : Nat → RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) =>
          forall (n : Nat),
          Exists (fun (y : Ordinal.ToType β) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (w y)))))
      (forall (g :
          List (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) → RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))),
      LT.lt
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Dichotomy.2428276806._hygCtx._hyg.160 x2._@.RaylessOrdinals.Dichotomy.2428276806._hygCtx._hyg.160 :
              Set.Elem (Set.ofPred (fun (y : Ordinal.ToType β) => RaylessOrdinals.Evades g (w y)))) =>
          LT.lt x1._@.RaylessOrdinals.Dichotomy.2428276806._hygCtx._hyg.160 x2._@.RaylessOrdinals.Dichotomy.2428276806._hygCtx._hyg.160))
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :=
  _

theorem RaylessOrdinals.UniversalFamily.exists_step.{u} :
  forall {K : Type u} {φ : K → List K → K} [inst._@.RaylessOrdinals.UniversalFamily.3253722493._hygCtx._hyg.10 : LinearOrder K] {c : K → K}
    (hφ : (forall (j : K) (s : List K), LT.lt (φ j s) (c j))) {j : K} (l s : List K),
  List.Pairwise (fun (a b : K) => LE.le (c a) (c b)) l → (forall (a : K) (a._@._internal._hyg.0 : Membership.mem l a) (x : K),
    Membership.mem s x → LT.lt x (c a)) →
  Membership.mem l j → Exists
    (fun (t : List K) =>
    And (forall (x : K), Membership.mem t x → LT.lt x (c j))
      (List.IsPrefix (HAppend.hAppend t (List.cons (φ j t) List.nil)) (RaylessOrdinals.UniversalFamily.extend φ s l))) :=
  _

theorem RaylessOrdinals.UniversalFamily.length_extend.{u} :
  forall {K : Type u} {φ : K → List K → K} (l s : List K),
  Eq (List.length (RaylessOrdinals.UniversalFamily.extend φ s l)) (HAdd.hAdd (List.length s) (List.length l)) :=
  _

theorem RaylessOrdinals.UniversalFamily.predictable.{u} :
  forall {κ : Cardinal} (h : RaylessOrdinals.UniversalFamily κ) {b : Ordinal}, RaylessOrdinals.SetMapping κ b → RaylessOrdinals.Predictable κ b :=
  _

theorem RaylessOrdinals.UniversalFamily.predictable_of_threshold_le.{u} (h :
    RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {β : Ordinal},
  LE.le (Ordinal.card β) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → LE.le
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) β →
  RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) β :=
  _

theorem RaylessOrdinals.UniversalFamily.prefix_extend.{u} :
  forall {K : Type u} {φ : K → List K → K} (l s : List K), List.IsPrefix s (RaylessOrdinals.UniversalFamily.extend φ s l) :=
  _

theorem RaylessOrdinals.add_opow_add_lt.{u} :
  forall {σ δ τ μ : Ordinal},
  LT.lt τ (HPow.hPow Ordinal.omega0 (HAdd.hAdd δ (OfNat.ofNat 1))) → LT.lt μ (HPow.hPow Ordinal.omega0 δ) → LT.lt (HAdd.hAdd (HAdd.hAdd σ μ) τ)
    (HAdd.hAdd (HAdd.hAdd σ (HPow.hPow Ordinal.omega0 δ)) τ) :=
  _

theorem RaylessOrdinals.aleph_add_two_le_power.{u} (hU : RaylessOrdinals.Universal) (n : Nat) :
  LE.le (DFunLike.coe Cardinal.aleph (HAdd.hAdd (Nat.cast n) (OfNat.ofNat 2))) (HPow.hPow (OfNat.ofNat 2) (DFunLike.coe Cardinal.aleph (Nat.cast n))) :=
  _

theorem RaylessOrdinals.aleph_one_power_le.{u} (hCH : Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))
  (x : Cardinal) (hx : LT.lt x (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  LE.le (HPow.hPow (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) x) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.card_omega0_add_two_le.{u} :
  LE.le (Ordinal.card (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.card_omega0_opow.{u} :
  forall {δ : Ordinal}, LT.lt Cardinal.aleph0 (Ordinal.card δ) → Eq (Ordinal.card (HPow.hPow Ordinal.omega0 δ)) (Ordinal.card δ) :=
  _

theorem RaylessOrdinals.card_omega0_opow_le.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {δ : Ordinal},
  LE.le (Ordinal.card δ) κ → LE.le (Ordinal.card (HPow.hPow Ordinal.omega0 δ)) κ :=
  _

theorem RaylessOrdinals.card_ord_opow_le.{u} :
  forall {κ : Cardinal} (h : LE.le Cardinal.aleph0 κ) {e : Ordinal},
  LE.le (Ordinal.card e) κ → LE.le (Ordinal.card (HPow.hPow (Cardinal.ord κ) e)) κ :=
  _

theorem RaylessOrdinals.card_ord_opow_mul_le.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {η q : Ordinal},
  LE.le (Ordinal.card η) κ → LT.lt q (Cardinal.ord κ) → LE.le (Ordinal.card (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)) κ :=
  _

theorem RaylessOrdinals.card_rank_le.{u} :
  forall {X : Type u} [inst._@.RaylessOrdinals.Jump.309774708._hygCtx._hyg.3 : Infinite X] (r : X → X → Sort 0)
    [inst._@.RaylessOrdinals.Jump.309774708._hygCtx._hyg.11 : WellFounded r] (x : X),
  LE.le (Ordinal.card (WellFounded.rank r x)) (Cardinal.mk X) :=
  _

theorem RaylessOrdinals.card_threshold_le.{u} :
  LE.le (Ordinal.card (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))
    (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.classification.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ)
    (hpow : (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ)) {e q : Ordinal},
  LE.le Ordinal.omega0 e → LE.le (Ordinal.card e) κ → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → Iff
    (Not (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord κ) e) q))) (RaylessOrdinals.Obstruction κ e) :=
  _

theorem RaylessOrdinals.closureSet_mono.{u} :
  forall {I : Type u} {T : List I → Set I} {s s' : List I},
  (forall (x : I), Membership.mem s x → Membership.mem s' x) → LE.le (RaylessOrdinals.closureSet T s) (RaylessOrdinals.closureSet T s') :=
  _

theorem RaylessOrdinals.cohenMA_aleph0.{u} : RaylessOrdinals.CohenMA Cardinal.aleph0 := _

theorem RaylessOrdinals.countable_closureSet.{u} :
  forall {I : Type u} {T : List I → Set I},
  (forall (s : List I), Set.Countable (T s)) → (forall (s : List I),
  Set.Countable (RaylessOrdinals.closureSet T s)) :=
  _

theorem RaylessOrdinals.dichotomy.{u} :
  Or
    (forall (α : Ordinal),
    Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall {α : Ordinal},
    Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
      (LT.lt α (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :=
  _

theorem RaylessOrdinals.dichotomy_iff.{u} :
  Iff
    (RaylessOrdinals.HasPathOrIndepSetOfType
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))
    (forall (α : Ordinal),
    Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.HasPathOrIndepSetOfType α) :=
  _

theorem RaylessOrdinals.dominated_of_predictable.{u} :
  forall {κ : Cardinal} (hunc : LT.lt Cardinal.aleph0 κ) {b : Ordinal},
  LE.le (Ordinal.card b) κ → RaylessOrdinals.Predictable κ b → RaylessOrdinals.Dominated κ :=
  _

theorem RaylessOrdinals.dominated_of_sequences.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {η : Ordinal} (hη : LE.le (Ordinal.card η) κ)
    (w : Ordinal.ToType (HPow.hPow Ordinal.omega0 η) → List (RaylessOrdinals.Ix κ)),
  (forall (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ),
    LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Domination.70155513._hygCtx._hyg.61 x2._@.RaylessOrdinals.Domination.70155513._hygCtx._hyg.61 :
            Set.Elem (Set.ofPred (fun (y : Ordinal.ToType (HPow.hPow Ordinal.omega0 η)) => RaylessOrdinals.Evades g (w y)))) =>
        LT.lt x1._@.RaylessOrdinals.Domination.70155513._hygCtx._hyg.61 x2._@.RaylessOrdinals.Domination.70155513._hygCtx._hyg.61))
      (HPow.hPow Ordinal.omega0 η)) →
  RaylessOrdinals.Dominated κ :=
  _

theorem RaylessOrdinals.exists_absorb.{u} :
  forall {I : Type u} {T : List I → Set I} (hT : (forall (s : List I), Set.Countable (T s)))
    [inst._@.RaylessOrdinals.Jump.3799561142._hygCtx._hyg.16 : WellFounded (RaylessOrdinals.GoodExt T)] {s : List I} {a : Ordinal},
  RaylessOrdinals.RankGE (fun (i : I) => HAdd.hAdd Ordinal.omega0 (RaylessOrdinals.treeValue T s i)) a → Exists
    (fun (q : I → Ordinal) =>
    And (RaylessOrdinals.RankGE q a)
      (And (forall (i : I), Membership.mem (RaylessOrdinals.closureSet T s) i → LT.lt (q i) Ordinal.omega0)
        (forall (i : I),
        Not (Membership.mem (RaylessOrdinals.closureSet T s) i) → Eq (q i)
          (HAdd.hAdd Ordinal.omega0 (WellFounded.rank (RaylessOrdinals.GoodExt T) (List.cons i s)))))) :=
  _

theorem RaylessOrdinals.exists_bounded_on_large.{u} :
  forall {θ : Cardinal} (hθ : LE.le Cardinal.aleph0 θ) {δ : Ordinal} (w : RaylessOrdinals.Ix (Order.succ θ) → Ordinal),
  (forall (i : RaylessOrdinals.Ix (Order.succ θ)), LT.lt (w i) δ) → Exists
    (fun (c : Ordinal) =>
    And (LT.lt c δ)
      (Exists
        (fun (A : Set (RaylessOrdinals.Ix (Order.succ θ))) =>
        And (Eq (Cardinal.mk (Set.Elem A)) θ) (forall (i : RaylessOrdinals.Ix (Order.succ θ)), Membership.mem A i → LE.le (w i) c)))) :=
  _

theorem RaylessOrdinals.exists_chain_bound.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) (hnd : Not (RaylessOrdinals.Dominated κ)) {X : Type u}
    [inst._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.15 : LinearOrder X]
    [inst._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.18 : WellFoundedLT X] {η : Ordinal},
  Eq
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : X) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40))
      (HPow.hPow Ordinal.omega0 η) →
  LE.le (Cardinal.mk X) κ → Exists
    (fun (p : Nat) =>
    forall (a : Nat → X → Nat),
    (forall (i : Nat) (x : X), LE.le (a i x) (a (HAdd.hAdd i (OfNat.ofNat 1)) x)) → Exists
      (fun (i : Nat) =>
      And (LT.lt i p)
        (Exists
          (fun (h : Nat → Nat) =>
          LE.le (HPow.hPow Ordinal.omega0 η)
            (Ordinal.type
              (fun (x1._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.175 x2._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.175 :
                  Set.Elem (Set.ofPred (fun (x : X) => LE.le (a (HAdd.hAdd i (OfNat.ofNat 1)) x) (h (a i x))))) =>
              LT.lt x1._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.175 x2._@.RaylessOrdinals.Clocks.1861622067._hygCtx._hyg.175)))))) :=
  _

theorem RaylessOrdinals.exists_common_witness.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) (hnd : Not (RaylessOrdinals.Dominated κ)) {X : Type u}
    [inst._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.15 : LinearOrder X]
    [inst._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.18 : WellFoundedLT X] {η : Ordinal},
  Eq
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : X) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40))
      (HPow.hPow Ordinal.omega0 η) →
  LE.le (Cardinal.mk X) κ → (forall {ι : Type u} (hι : LE.le (Cardinal.mk ι) κ) (a : ι → X → Nat) (b : ι → X → Nat),
  (forall (i : ι) (n : Nat),
    LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.97 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.97 :
            Set.Elem (Set.ofPred (fun (x : X) => LE.le (a i x) n))) =>
        LT.lt x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.97 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.97))
      (HPow.hPow Ordinal.omega0 η)) →
  (forall (i : ι),
    Exists
      (fun (h : Nat → Nat) =>
      LE.le (HPow.hPow Ordinal.omega0 η)
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.157 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.157 :
              Set.Elem (Set.ofPred (fun (x : X) => LE.le (b i x) (h (a i x))))) =>
          LT.lt x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.157 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.157)))) →
  Exists
    (fun (h : Nat → Nat) =>
    And (Monotone h)
      (forall (i : ι),
      LE.le (HPow.hPow Ordinal.omega0 η)
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.218 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.218 :
              Set.Elem (Set.ofPred (fun (x : X) => LE.le (b i x) (h (a i x))))) =>
          LT.lt x1._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.218 x2._@.RaylessOrdinals.Clocks.1038066355._hygCtx._hyg.218))))) :=
  _

theorem RaylessOrdinals.exists_eq_add_of_mem_CNF.{u} (α : Ordinal) :
  forall (p : Prod Ordinal Ordinal),
  Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → Exists
    (fun (σ : Ordinal) =>
    Exists
      (fun (τ : Ordinal) =>
      And (Eq α (HAdd.hAdd (HAdd.hAdd σ (HPow.hPow Ordinal.omega0 (Prod.fst p))) τ))
        (LT.lt τ (HPow.hPow Ordinal.omega0 (HAdd.hAdd (Prod.fst p) (OfNat.ofNat 1)))))) :=
  _

theorem RaylessOrdinals.exists_expansion.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.6 : WellFoundedLT V] {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → (forall {η : Ordinal} (hη : LT.lt (Cardinal.ord κ) η) {R : Set V},
  LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 : Set.Elem R) =>
        LT.lt x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24)) →
  Exists
    (fun (C : Type u) =>
    Exists
      (fun (ξ : C → Ordinal) =>
      Exists
        (fun (K : C → Set V) =>
        And (LE.le (Cardinal.mk C) (RaylessOrdinals.expansionCost η))
          (And
            (forall (c : C),
            And (LE.le (K c) R)
              (And (LE.le (Cardinal.ord κ) (ξ c))
                (And (LT.lt (ξ c) η)
                  (LE.le (HPow.hPow Ordinal.omega0 (ξ c))
                    (Ordinal.type
                      (fun (x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.132 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.132 :
                          Set.Elem (K c)) =>
                      LT.lt x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.132 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.132))))))
            (forall (W : Set V),
            (forall (c : C),
              LE.le (HPow.hPow Ordinal.omega0 (ξ c))
                (Ordinal.type
                  (fun (x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.175 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.175 :
                      Set.Elem (Min.min W (K c))) =>
                  LT.lt x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.175 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.175))) →
            LE.le (HPow.hPow Ordinal.omega0 η)
              (Ordinal.type
                (fun (x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.204 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.204 :
                    Set.Elem (Min.min W R)) =>
                LT.lt x1._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.204 x2._@.RaylessOrdinals.Thinning.15477094._hygCtx._hyg.204)))))))) :=
  _

theorem RaylessOrdinals.exists_graph.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ) → (forall {V : Type u},
  LE.le (Cardinal.mk V) κ → (forall (F : V → Finset (RaylessOrdinals.Ix κ)),
  Exists
    (fun (G : SimpleGraph V) =>
    And (RaylessOrdinals.Rayless G)
      (forall (A : Set V),
      SimpleGraph.IsIndepSet G A → Exists (fun (i : RaylessOrdinals.Ix κ) => forall (x : V), Membership.mem A x → Not (Membership.mem (F x) i)))))) :=
  _

theorem RaylessOrdinals.exists_graph_of_sequences.{u} :
  forall {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → (forall {V : Type u} (hV : LE.le (Cardinal.mk V) κ) (q : V → List (RaylessOrdinals.Ix κ)),
  Not
      (Exists
        (fun (f : Nat → RaylessOrdinals.Ix κ) =>
        forall (n : Nat),
        Exists (fun (x : V) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (q x)))) →
  Exists
    (fun (G : SimpleGraph V) =>
    And (RaylessOrdinals.Rayless G)
      (forall (A : Set V),
      SimpleGraph.IsIndepSet G A → Exists
        (fun (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ) => forall (x : V), Membership.mem A x → RaylessOrdinals.Evades g (q x))))) :=
  _

theorem RaylessOrdinals.exists_guessing.{u} :
  forall {τ : Cardinal},
  Cardinal.IsRegular τ → Exists
    (fun (D : Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (Order.succ (Order.succ τ)))) =>
    And (LE.le (Cardinal.mk (Set.Elem D)) (Order.succ (Order.succ τ)))
      (And
        (forall (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (Order.succ (Order.succ τ))),
        Membership.mem D t → (forall (j : RaylessOrdinals.Ix τ),
        Exists
          (fun (a : RaylessOrdinals.Ix (Order.succ (Order.succ τ))) =>
          And (LT.lt a (t j)) (forall (k : RaylessOrdinals.Ix τ), LT.lt k j → LE.le (t k) a))))
        (forall (F : RaylessOrdinals.Ix (Order.succ (Order.succ τ)) → RaylessOrdinals.Ix (Order.succ (Order.succ τ))),
        Exists
          (fun (t : RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (Order.succ (Order.succ τ))) =>
          And (Membership.mem D t)
            (forall (j : RaylessOrdinals.Ix τ) (y : RaylessOrdinals.Ix (Order.succ (Order.succ τ))), LT.lt y (t j) → LT.lt (F y) (t j)))))) :=
  _

theorem RaylessOrdinals.exists_injective_mem.{u} :
  forall {ι V : Type u} (A : ι → Set V),
  (forall (i : ι), LE.le (Cardinal.mk ι) (Cardinal.mk (Set.Elem (A i)))) → Exists
    (fun (f : ι → V) => And (Function.Injective f) (forall (i : ι), Membership.mem (A i) (f i))) :=
  _

theorem RaylessOrdinals.exists_labels.{u} :
  forall {V Y : Type u} {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {S : Y → Set V},
  Pairwise (fun (y z : Y) => Disjoint (S y) (S z)) → (forall (y : Y), Eq (Cardinal.mk (Set.Elem (S y))) κ) → (forall (F :
      V → Finset (RaylessOrdinals.Ix κ)),
  Exists
    (fun (φ : V → RaylessOrdinals.Ix κ) =>
    forall (y : Y),
    Exists (fun (n : Nat) => forall (v : V), Membership.mem (S y) v → LE.le (Finset.card (F v)) n) → Set.Finite
      (Set.ofPred
        (fun (i : RaylessOrdinals.Ix κ) =>
        Ne (Cardinal.mk (Set.Elem (Set.ofPred (fun (v : V) => And (Membership.mem (S y) v) (And (Eq (φ v) i) (Not (Membership.mem (F v) i))))))) κ)))) :=
  _

theorem RaylessOrdinals.exists_labels_one.{u} :
  forall {V : Type u} {κ : Cardinal},
  LE.le Cardinal.aleph0 κ → (forall {X : Set V} (hX : Eq (Cardinal.mk (Set.Elem X)) κ) (F : V → Finset (RaylessOrdinals.Ix κ)) (n : Nat),
  (forall (v : V), Membership.mem X v → LE.le (Finset.card (F v)) n) → Exists
    (fun (φ : V → RaylessOrdinals.Ix κ) =>
    Set.Finite
      (Set.ofPred
        (fun (i : RaylessOrdinals.Ix κ) =>
        Ne (Cardinal.mk (Set.Elem (Set.ofPred (fun (v : V) => And (Membership.mem X v) (And (Eq (φ v) i) (Not (Membership.mem (F v) i))))))) κ)))) :=
  _

theorem RaylessOrdinals.exists_layers.{u} :
  forall {β : Ordinal},
  LE.le (Ordinal.card β) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (F : Ordinal.ToType β → Finset (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))) =>
    forall (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))),
    LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Layers.1790810556._hygCtx._hyg.66 x2._@.RaylessOrdinals.Layers.1790810556._hygCtx._hyg.66 :
            Set.Elem (Set.ofPred (fun (y : Ordinal.ToType β) => Not (Membership.mem (F y) i)))) =>
        LT.lt x1._@.RaylessOrdinals.Layers.1790810556._hygCtx._hyg.66 x2._@.RaylessOrdinals.Layers.1790810556._hygCtx._hyg.66))
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.exists_layers_opow.{u} (a : Ordinal) :
  LE.le (Ordinal.card a) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (F : Ordinal → Finset (RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))) =>
    forall (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))),
    RaylessOrdinals.Ascent.TypeBelow
      (Set.ofPred
        (fun (x : Ordinal) => And (LT.lt x (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) a)) (Not (Membership.mem (F x) i))))
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.exists_normalOrder.{v} :
  forall {V : Type v} (G : SimpleGraph V), RaylessOrdinals.Rayless G → Exists (fun (r : V → V → Sort 0) => RaylessOrdinals.NormalOrder G r) :=
  _

theorem RaylessOrdinals.exists_not_rankGE.{u} :
  forall {A : Type u} [inst._@.RaylessOrdinals.SuccessorAux.599877986._hygCtx._hyg.3 : Uncountable A] (f : A → Ordinal),
  Exists (fun (a : Ordinal) => Not (RaylessOrdinals.RankGE f a)) :=
  _

theorem RaylessOrdinals.exists_play.{u} :
  forall {τ : Cardinal} (hτ : Cardinal.IsRegular τ) (l : RaylessOrdinals.Ix τ → Cardinal),
  (forall (i : RaylessOrdinals.Ix τ), Cardinal.IsRegular (l i)) → (forall (i : RaylessOrdinals.Ix τ), LT.lt (Order.succ (Order.succ τ)) (l i)) →
  Exists
    (fun (S : (forall (i : RaylessOrdinals.Ix τ), Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i)))) =>
    And (forall (i : RaylessOrdinals.Ix τ), LE.le (Cardinal.mk (Set.Elem (S i))) (l i))
      (forall (D : Type u) [inst._@.RaylessOrdinals.Schedule.1820002274._hygCtx._hyg.72 : Nonempty D]
        (P : RaylessOrdinals.Ix τ → (RaylessOrdinals.Ix τ → D) → (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix (l i)) → D → Sort 0),
      (forall (j : RaylessOrdinals.Ix τ) (f g : RaylessOrdinals.Ix τ → D) (v w : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix (l i)))
          (d : D),
        (forall (i : RaylessOrdinals.Ix τ), LT.lt i j → Eq (f i) (g i)) → (forall (i : RaylessOrdinals.Ix τ), LT.lt i j → Eq (v i) (w i)) → P j f
            v d →
        P j g w d) →
      (forall (j : RaylessOrdinals.Ix τ) (f : RaylessOrdinals.Ix τ → D),
        (forall (i : RaylessOrdinals.Ix τ),
          LT.lt i j → Exists (fun (v : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix (l i))) => P i f v (f i))) →
        Exists
          (fun (β : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix (l i))) =>
          forall (v : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix (l i))),
          (forall (i : RaylessOrdinals.Ix τ), LT.lt i j → LT.lt (β i) (v i)) → Exists (fun (d : D) => P j f v d))) →
      Exists
        (fun (q : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i))) =>
        And (forall (i : RaylessOrdinals.Ix τ), Membership.mem (S i) (q i))
          (Exists
            (fun (f : RaylessOrdinals.Ix τ → D) => forall (j : RaylessOrdinals.Ix τ), P j f (fun (i : RaylessOrdinals.Ix τ) => q i j) (f j)))))) :=
  _

theorem RaylessOrdinals.exists_pools.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {X : Type u}
    [inst._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.11 : LinearOrder X] [inst._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.14 : WellFoundedLT X]
    {η : Ordinal},
  LT.lt (OfNat.ofNat 0) η → Eq
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : X) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40))
      (HPow.hPow Ordinal.omega0 η) →
  LE.le (Cardinal.mk X) κ → (forall (F : X → Set (RaylessOrdinals.Ix κ)),
  (forall (C : Set (RaylessOrdinals.Ix κ)),
    LT.lt (Cardinal.mk (Set.Elem C)) κ → LE.le (HPow.hPow Ordinal.omega0 η)
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.100 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.100 :
            Set.Elem (Set.ofPred (fun (x : X) => Not (LE.le (F x) C)))) =>
        LT.lt x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.100 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.100))) →
  Exists
    (fun (Q : Type u) =>
    Exists
      (fun (I : Q → Set X) =>
      Exists
        (fun (ξ : Q → Ordinal) =>
        Exists
          (fun (J : Q → Set (RaylessOrdinals.Ix κ)) =>
          And (LE.le (Cardinal.mk Q) κ)
            (And (forall (q : Q), LT.lt (ξ q) η)
              (And (forall (p q : Q), Ne p q → Disjoint (J p) (J q))
                (And
                  (forall (q : Q),
                  LE.le (HPow.hPow Ordinal.omega0 (ξ q))
                    (Ordinal.type
                      (fun (x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.238 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.238 :
                          Set.Elem (Set.ofPred (fun (x : X) => And (Membership.mem (I q) x) (Set.Nonempty (Min.min (F x) (J q)))))) =>
                      LT.lt x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.238 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.238)))
                  (forall (G : Set X),
                  (forall (q : Q),
                    LE.le (HPow.hPow Ordinal.omega0 (ξ q))
                      (Ordinal.type
                        (fun (x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.281 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.281 :
                            Set.Elem (Min.min G (I q))) =>
                        LT.lt x1._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.281 x2._@.RaylessOrdinals.Pools.561151852._hygCtx._hyg.281))) →
                  LE.le (HPow.hPow Ordinal.omega0 η)
                    (Ordinal.type
                      (fun (x1._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.159 x2._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.159 :
                          Set.Elem G) =>
                      LT.lt x1._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.159
                        x2._@.RaylessOrdinals.CohenAux.4202702461._hygCtx._hyg.159))))))))))) :=
  _

theorem RaylessOrdinals.exists_predictable_of_not_positive.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Not (RaylessOrdinals.HasPathOrIndepSetOfType α) →
  Exists
    (fun (η : Ordinal) =>
    And (LE.le (Ordinal.card η) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))
      (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) (HPow.hPow Ordinal.omega0 η))) :=
  _

theorem RaylessOrdinals.exists_rayless_of_evasion.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {b τ : Ordinal},
  LE.le (Ordinal.card b) κ → (forall (w : Ordinal.ToType b → List (RaylessOrdinals.Ix κ)),
  Not
      (Exists
        (fun (f : Nat → RaylessOrdinals.Ix κ) =>
        forall (n : Nat),
        Exists (fun (y : Ordinal.ToType b) => List.IsPrefix (List.ofFn (fun (i : Fin n) => f (Fin.val i))) (w y)))) →
  (forall (g : List (RaylessOrdinals.Ix κ) → RaylessOrdinals.Ix κ),
    LT.lt
      (Ordinal.type
        (fun (x1._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.98 x2._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.98 :
            Set.Elem (Set.ofPred (fun (y : Ordinal.ToType b) => RaylessOrdinals.Evades g (w y)))) =>
        LT.lt x1._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.98 x2._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.98))
      τ) →
  Exists
    (fun (G : SimpleGraph (Ordinal.ToType b)) =>
    And (RaylessOrdinals.Rayless G)
      (forall (s : Set (Ordinal.ToType b)),
      SimpleGraph.IsIndepSet G s → LT.lt
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.141 x2._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.141 :
              Set.Elem s) =>
          LT.lt x1._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.141 x2._@.RaylessOrdinals.EvasionSufficient.2854223796._hygCtx._hyg.141))
        τ))) :=
  _

theorem RaylessOrdinals.exists_schedule.{u} :
  forall {τ : Cardinal} (hτ : Cardinal.IsRegular τ) (l : RaylessOrdinals.Ix τ → Cardinal),
  (forall (i : RaylessOrdinals.Ix τ), Cardinal.IsRegular (l i)) → (forall (i : RaylessOrdinals.Ix τ), LT.lt (Order.succ (Order.succ τ)) (l i)) →
  Exists
    (fun (S : (forall (i : RaylessOrdinals.Ix τ), Set (RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i)))) =>
    And (forall (i : RaylessOrdinals.Ix τ), LE.le (Cardinal.mk (Set.Elem (S i))) (l i))
      (forall (B :
          RaylessOrdinals.Ix τ → (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i)) → (forall (i :
              RaylessOrdinals.Ix τ),
          RaylessOrdinals.Ix (l i))),
      (forall (j : RaylessOrdinals.Ix τ) (q q' : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i))),
        (forall (h k : RaylessOrdinals.Ix τ), LT.lt h k → LT.lt k j → Eq (q h k) (q' h k)) → Eq (B j q) (B j q')) →
      Exists
        (fun (q : (forall (i : RaylessOrdinals.Ix τ), RaylessOrdinals.Ix τ → RaylessOrdinals.Ix (l i))) =>
        And (forall (i : RaylessOrdinals.Ix τ), Membership.mem (S i) (q i))
          (forall (i j : RaylessOrdinals.Ix τ), LT.lt i j → LT.lt (B j q i) (q i j))))) :=
  _

theorem RaylessOrdinals.exists_sum_eq.{u} (α : Ordinal) :
  Exists
    (fun (l : List Ordinal) =>
    And
      (forall (δ : Ordinal),
      Membership.mem l δ → Exists (fun (p : Prod Ordinal Ordinal) => And (Membership.mem (Ordinal.CNF Ordinal.omega0 α) p) (Eq (Prod.fst p) δ)))
      (Eq
        (List.sum
          (List.map
            (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
            HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l)) α)) :=
  _

theorem RaylessOrdinals.exists_unbounded_below.{u} :
  forall {A : Type u} {f : A → Ordinal},
  (forall (a : Ordinal), RaylessOrdinals.RankGE f a) → Exists
    (fun (g : A → Ordinal) =>
    And (Set.Finite (Set.ofPred (fun (i : A) => Not (LT.lt (g i) (f i))))) (forall (a : Ordinal), RaylessOrdinals.RankGE g a)) :=
  _

theorem RaylessOrdinals.expansionCost_lt.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → Not (Cardinal.IsRegular κ) → (forall {η : Ordinal},
  LE.le (Ordinal.card η) κ → LT.lt (RaylessOrdinals.expansionCost η) κ) :=
  _

theorem RaylessOrdinals.finite_labels_of_bounded.{u} :
  forall {V ι : Type u} {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {X : Set V} (hX : Eq (Cardinal.mk (Set.Elem X)) κ) (F : V → Finset ι)
    (n : Nat),
  (forall (v : V), Membership.mem X v → LE.le (Finset.card (F v)) n) → Set.Finite
    (Set.ofPred
      (fun (i : ι) => LT.lt (Cardinal.mk (Set.Elem (Set.ofPred (fun (v : V) => And (Membership.mem X v) (Not (Membership.mem (F v) i)))))) κ)) :=
  _

theorem RaylessOrdinals.free_iff.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Iff (RaylessOrdinals.Free θ)
    (forall (b : Ordinal),
    Not
      (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.FreeSequences.1413241363._hygCtx._hyg.29 : RaylessOrdinals.Ix θ) => b)
        (HAdd.hAdd b (OfNat.ofNat 1)))) :=
  _

theorem RaylessOrdinals.free_iff_rankOf.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Iff (RaylessOrdinals.Free θ)
    (forall (b : Ordinal),
    Eq (RaylessOrdinals.rankOf (fun (x._@.RaylessOrdinals.FreeSequences.1413241363._hygCtx._hyg.29 : RaylessOrdinals.Ix θ) => b)) b) :=
  _

theorem RaylessOrdinals.free_of_erdos.{u} : forall {θ : Cardinal}, RaylessOrdinals.ErdosRelation θ → RaylessOrdinals.Free θ := _

theorem RaylessOrdinals.free_of_free_succ.{u} :
  forall {θ : Cardinal}, LE.le Cardinal.aleph0 θ → RaylessOrdinals.Free (Order.succ θ) → RaylessOrdinals.Free θ :=
  _

theorem RaylessOrdinals.free_of_universal.{u} (hU : RaylessOrdinals.Universal) :
  forall {θ : Cardinal}, LT.lt Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ) → RaylessOrdinals.Free θ :=
  _

theorem RaylessOrdinals.isSuccLimit_ord_opow.{u} :
  forall {κ : Cardinal} (h : LE.le Cardinal.aleph0 κ) {e : Ordinal}, Ne e (OfNat.ofNat 0) → Order.IsSuccLimit (HPow.hPow (Cardinal.ord κ) e) :=
  _

theorem RaylessOrdinals.isSuccLimit_threshold.{u} :
  Order.IsSuccLimit (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) :=
  _

theorem RaylessOrdinals.jump_of_not_free.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Not (RaylessOrdinals.Free θ) → Exists
    (fun (b : Ordinal) =>
    And (LE.le Ordinal.omega0 b)
      (And (LE.le (Ordinal.card b) θ)
        (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Jump.3743947108._hygCtx._hyg.46 : RaylessOrdinals.Ix θ) => b)
          (HAdd.hAdd b (OfNat.ofNat 1))))) :=
  _

theorem RaylessOrdinals.labelByHeight_eq.{u} :
  forall {V ι : Type u} [inst._@.RaylessOrdinals.Antichains.215763950._hygCtx._hyg.4 : DecidableEq ι] (d : V → Nat) (below : V → Finset V)
    (hd : (forall (v u : V), Membership.mem (below v) u → LT.lt (d u) (d v))) (C : (V → Finset ι) → V → ι) (v : V),
  Eq (RaylessOrdinals.labelByHeight d below _ C v)
    (C (fun (w : V) => ite (Eq (d w) (d v)) (Finset.image (RaylessOrdinals.labelByHeight d below _ C) (below w)) EmptyCollection.emptyCollection) v) :=
  _

theorem RaylessOrdinals.le_rankOf_const.{u} :
  forall {A : Type u} [inst._@.RaylessOrdinals.SuccessorAux.1044777535._hygCtx._hyg.3 : Uncountable A] (b : Ordinal),
  LE.le b (RaylessOrdinals.rankOf (fun (x._@.Init.PropLemmas.1638761690._hygCtx._hyg.29 : A) => b)) :=
  _

theorem RaylessOrdinals.mk_Iio_ix_lt.{u} : forall {θ : Cardinal} (a : RaylessOrdinals.Ix θ), LT.lt (Cardinal.mk (Set.Elem (Set.Iio a))) θ := _

theorem RaylessOrdinals.mk_le_mk_ix.{u} :
  forall {θ : Cardinal} {A : Set (RaylessOrdinals.Ix (Order.succ θ))},
  LT.lt (Cardinal.mk (Set.Elem A)) (Order.succ θ) → LE.le (Cardinal.mk (Set.Elem A)) (Cardinal.mk (RaylessOrdinals.Ix θ)) :=
  _

theorem RaylessOrdinals.mul_lt_opow_ord.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {t e q : Ordinal},
  LT.lt (OfNat.ofNat 0) e → LT.lt q (Cardinal.ord κ) → LT.lt t (HPow.hPow (Cardinal.ord κ) e) → LT.lt (HMul.hMul t q)
    (HPow.hPow (Cardinal.ord κ) e) :=
  _

theorem RaylessOrdinals.negative_of_ch.{u} (hCH : Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  Not
    (RaylessOrdinals.HasPathOrIndepSetOfType
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.negative_of_not_free.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ) → Not (RaylessOrdinals.Free θ) → Exists
    (fun (b : Ordinal) =>
    And (LE.le Ordinal.omega0 b)
      (And (LE.le (Ordinal.card b) θ)
        (Not (RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow (Cardinal.ord (Order.succ θ)) (HAdd.hAdd b (OfNat.ofNat 2))))))) :=
  _

theorem RaylessOrdinals.no_descending_seq.{u v} :
  forall {A : Type v} [inst._@.RaylessOrdinals.SuccessorAux.1529424989._hygCtx._hyg.3 : Uncountable A] (f : Nat → A → Ordinal),
  Not (forall (n : Nat), Set.Finite (Set.ofPred (fun (i : A) => Not (LT.lt (f (HAdd.hAdd n (OfNat.ofNat 1)) i) (f n i))))) :=
  _

theorem RaylessOrdinals.no_rank_of_free.{u} :
  forall {θ : Cardinal},
  RaylessOrdinals.Free θ → (forall (η : Ordinal),
  Exists
    (fun (a : RaylessOrdinals.Ix θ) =>
    forall (w : Set.Elem (Set.Iio a) → Ordinal),
    (forall (i : Set.Elem (Set.Iio a)), LT.lt (w i) η) → Not (RaylessOrdinals.RankGE w η))) :=
  _

theorem RaylessOrdinals.notMem_closureSet_of_good.{u} :
  forall {I : Type u} {T : List I → Set I} {j : Nat → I},
  (forall (n : Nat), RaylessOrdinals.GoodList T (List.map j (List.range n))) → (forall (n : Nat) (s : List I),
  (forall (x : I), Membership.mem s x → Exists (fun (m : Nat) => And (LT.lt n m) (Eq x (j m)))) → Not
    (Membership.mem (RaylessOrdinals.closureSet T s) (j n))) :=
  _

theorem RaylessOrdinals.not_ch_of_universal.{u} (hU : RaylessOrdinals.Universal) :
  Ne (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.not_evades_of_prefix.{v} :
  forall {A : Type v} {g : List A → A} {v w : List A}, Not (RaylessOrdinals.Evades g v) → List.IsPrefix v w → Not (RaylessOrdinals.Evades g w) :=
  _

theorem RaylessOrdinals.not_free_aleph.{u} (n : Nat) : Not (RaylessOrdinals.Free (DFunLike.coe Cardinal.aleph (Nat.cast n))) := _

theorem RaylessOrdinals.not_obstruction_aleph_one.{u} :
  forall {e : Ordinal},
  LE.le Ordinal.omega0 e → LE.le e (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1)) → Not
    (RaylessOrdinals.Obstruction (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) e) :=
  _

theorem RaylessOrdinals.not_obstruction_of_lt_limit.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → Order.IsSuccLimit κ → (forall {e : Ordinal},
  LT.lt e (Cardinal.ord κ) → Not (RaylessOrdinals.Obstruction κ e)) :=
  _

theorem RaylessOrdinals.not_obstruction_of_lt_succ.{u} :
  forall {l : Cardinal} (hl : LE.le Cardinal.aleph0 l) {e : Ordinal},
  LT.lt e (HAdd.hAdd (Cardinal.ord l) (OfNat.ofNat 2)) → Not (RaylessOrdinals.Obstruction (Order.succ l) e) :=
  _

theorem RaylessOrdinals.not_obstruction_of_small.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) {e : Ordinal},
  LT.lt (Ordinal.card e) κ → (forall (c : Ordinal),
    LT.lt c e → Not (And (Eq e (HAdd.hAdd c (OfNat.ofNat 1))) (Order.IsSuccLimit c)) → Exists
      (fun (m : Cardinal) => And (LT.lt m κ) (And (LE.le Cardinal.aleph0 m) (LT.lt (Ordinal.card c) m)))) →
  Not (RaylessOrdinals.Obstruction κ e) :=
  _

theorem RaylessOrdinals.not_positive_of_predictable.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {b : Ordinal},
  LE.le (Ordinal.card b) κ → RaylessOrdinals.Predictable κ b → Not (RaylessOrdinals.HasPathOrIndepSetOfType b) :=
  _

theorem RaylessOrdinals.not_positive_ord_mul_of_predictable.{u} :
  forall {κ : Cardinal} (hκ : LE.le Cardinal.aleph0 κ) {b : Ordinal},
  LE.le (Ordinal.card b) κ → RaylessOrdinals.Predictable κ b → Not (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (Cardinal.ord κ) b)) :=
  _

theorem RaylessOrdinals.not_predictable_aleph0.{u} :
  forall {δ : Ordinal}, LE.le (Ordinal.card δ) Cardinal.aleph0 → Not (RaylessOrdinals.Predictable Cardinal.aleph0 (HPow.hPow Ordinal.omega0 δ)) :=
  _

theorem RaylessOrdinals.not_predictable_of_cohenMA.{u} (hMA : RaylessOrdinals.CohenMA (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {b : Ordinal},
  LE.le (Ordinal.card b) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Not
    (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) b) :=
  _

theorem RaylessOrdinals.not_predictable_of_countable.{u} :
  forall {b : Ordinal}, LE.le (Ordinal.card b) Cardinal.aleph0 → Not (RaylessOrdinals.Predictable Cardinal.aleph0 b) :=
  _

theorem RaylessOrdinals.not_predictable_of_finite.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {η q : Ordinal},
  LT.lt η Ordinal.omega0 → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → Not
    (RaylessOrdinals.Predictable κ (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)) :=
  _

theorem RaylessOrdinals.not_predictable_of_lt_limit.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → Order.IsSuccLimit κ → (forall {b : Ordinal},
  LT.lt b (HPow.hPow (Cardinal.ord κ) (Cardinal.ord κ)) → Not (RaylessOrdinals.Predictable κ b)) :=
  _

theorem RaylessOrdinals.not_predictable_of_lt_opow.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall {E : Ordinal},
  LE.le Ordinal.omega0 E → LE.le (Ordinal.card E) κ → (forall (e : Ordinal), LT.lt e E → Not (RaylessOrdinals.Obstruction κ e)) → (forall {b :
      Ordinal},
  LT.lt b (HPow.hPow (Cardinal.ord κ) E) → Not (RaylessOrdinals.Predictable κ b))) :=
  _

theorem RaylessOrdinals.not_predictable_of_lt_succ.{u} :
  forall {l : Cardinal} (hl : LE.le Cardinal.aleph0 l) {b : Ordinal},
  LT.lt b (HPow.hPow (Cardinal.ord (Order.succ l)) (HAdd.hAdd (Cardinal.ord l) (OfNat.ofNat 2))) → Not (RaylessOrdinals.Predictable (Order.succ l) b) :=
  _

theorem RaylessOrdinals.not_predictable_of_lt_threshold.{u} :
  forall {b : Ordinal},
  LT.lt b (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) → Not
    (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) b) :=
  _

theorem RaylessOrdinals.not_predictable_of_singular.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → Not (Cardinal.IsRegular κ) → (forall {δ : Ordinal},
  LE.le (Ordinal.card δ) κ → Not (RaylessOrdinals.Predictable κ (HPow.hPow Ordinal.omega0 δ))) :=
  _

theorem RaylessOrdinals.not_predictable_opow_omega0_add_one.{u} :
  Not
    (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1)))) :=
  _

theorem RaylessOrdinals.not_predictable_threshold_of_cohenMA.{u} (hMA : RaylessOrdinals.CohenMA (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  Not
    (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.not_rankGE_nat.{u v} :
  forall {A : Type v} [inst._@.RaylessOrdinals.MainAux.938957714._hygCtx._hyg.3 : Infinite A] {f : A → Ordinal} {n : Nat},
  (forall (i : A), LT.lt (f i) (Nat.cast n)) → Not (RaylessOrdinals.RankGE f (Nat.cast n)) :=
  _

theorem RaylessOrdinals.not_rankGE_of_le.{u} (c : Ordinal) :
  forall {A : Type u} (f : A → Ordinal),
  LE.le Cardinal.aleph0 (Cardinal.mk A) → LT.lt (Ordinal.card c) (Cardinal.mk A) → (forall (i : A), LE.le (f i) c) → Not
    (RaylessOrdinals.RankGE f (HAdd.hAdd c (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.not_setMapping_one.{u} :
  forall {κ : Cardinal}, LE.le Cardinal.aleph0 κ → Not (RaylessOrdinals.SetMapping κ (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.not_threshold_of_slaloms.{u} (S : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Nat → Finset Nat)
  (hS :
    (forall (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (n : Nat), LE.le (Finset.card (S i n)) (HAdd.hAdd n (OfNat.ofNat 1))))
  (hcov :
    (forall (x : Nat → Nat),
    Exists (fun (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) => forall (n : Nat), Membership.mem (S i n) (x n)))) :
  Not
    (RaylessOrdinals.HasPathOrIndepSetOfType
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.obstruction_aleph_one.{u} :
  forall {e : Ordinal},
  LT.lt (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1)) e → RaylessOrdinals.Obstruction (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) e :=
  _

theorem RaylessOrdinals.obstruction_of_predictable.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall {η q : Ordinal},
  LE.le Ordinal.omega0 η → LE.le (Ordinal.card η) κ → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → RaylessOrdinals.Predictable κ
      (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q) →
  RaylessOrdinals.Obstruction κ η) :=
  _

theorem RaylessOrdinals.obstruction_of_setMapping.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {e : Ordinal},
  LE.le Ordinal.omega0 e → RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) e) → RaylessOrdinals.Obstruction κ e :=
  _

theorem RaylessOrdinals.obstruction_succ_iff.{u} :
  forall {θ : Cardinal} {b : Ordinal},
  (Order.IsSuccLimit b → LT.lt θ (Ordinal.cof b)) → Iff (RaylessOrdinals.Obstruction (Order.succ θ) (HAdd.hAdd b (OfNat.ofNat 1)))
    (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Successor.1282360371._hygCtx._hyg.34 : RaylessOrdinals.Ix θ) => b)
      (HAdd.hAdd b (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.obstruction_succ_limit_iff.{u} :
  forall {θ : Cardinal} (hθ : LE.le Cardinal.aleph0 θ) {δ e : Ordinal},
  Order.IsSuccLimit δ → Or (Eq e δ) (And (Eq e (HAdd.hAdd δ (OfNat.ofNat 1))) (LE.le (Ordinal.cof δ) θ)) → Iff
    (RaylessOrdinals.Obstruction (Order.succ θ) e)
    (Exists
      (fun (c : Ordinal) =>
      And (LT.lt c δ) (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Jump.3743947108._hygCtx._hyg.46 : RaylessOrdinals.Ix θ) => c) δ))) :=
  _

theorem RaylessOrdinals.omega0_opow_eq.{u} (δ : Ordinal) :
  Eq (HPow.hPow Ordinal.omega0 δ)
    (HMul.hMul
      (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HDiv.hDiv δ (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))))
      (HPow.hPow Ordinal.omega0 (HMod.hMod δ (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))))) :=
  _

theorem RaylessOrdinals.omega0_opow_lt_ord.{u} :
  forall {κ : Cardinal} (h : LT.lt Cardinal.aleph0 κ) {r : Ordinal},
  LT.lt r (Cardinal.ord κ) → LT.lt (HPow.hPow Ordinal.omega0 r) (Cardinal.ord κ) :=
  _

theorem RaylessOrdinals.omega0_opow_ord.{u} :
  forall {κ : Cardinal}, LT.lt Cardinal.aleph0 κ → Eq (HPow.hPow Ordinal.omega0 (Cardinal.ord κ)) (Cardinal.ord κ) :=
  _

theorem RaylessOrdinals.omega0_opow_ord_add.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → (forall (δ : Ordinal),
  Eq (HPow.hPow Ordinal.omega0 (HAdd.hAdd (Cardinal.ord κ) δ)) (HMul.hMul (Cardinal.ord κ) (HPow.hPow Ordinal.omega0 δ))) :=
  _

theorem RaylessOrdinals.one_lt_ord_aleph_one.{u} : LT.lt (OfNat.ofNat 1) (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) := _

theorem RaylessOrdinals.ord_aleph_one_ne_zero.{u} : Ne (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (OfNat.ofNat 0) := _

theorem RaylessOrdinals.ord_mul_opow_mul.{u} :
  forall {κ : Cardinal} {η : Ordinal},
  LE.le Ordinal.omega0 η → (forall (q : Ordinal),
  Eq (HMul.hMul (Cardinal.ord κ) (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)) (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)) :=
  _

theorem RaylessOrdinals.ord_mul_sum_opow.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → (forall (l : List Ordinal),
  Eq
    (HMul.hMul (Cardinal.ord κ)
      (List.sum
        (List.map
          (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
          HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l)))
    (List.sum
      (List.map
        (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
        HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37)
        (List.map
          (fun (x._@.RaylessOrdinals.LeastCandidates.1612065778._hygCtx._hyg.41 : Ordinal) =>
          HAdd.hAdd (Cardinal.ord κ) x._@.RaylessOrdinals.LeastCandidates.1612065778._hygCtx._hyg.41) l)))) :=
  _

theorem RaylessOrdinals.ord_opow.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → (forall (e : Ordinal),
  Eq (HPow.hPow (Cardinal.ord κ) e) (HPow.hPow Ordinal.omega0 (HMul.hMul (Cardinal.ord κ) e))) :=
  _

theorem RaylessOrdinals.parallel_antichains.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {V Y : Type u} (R : Y → Set V)
    (disj : Pairwise (fun (y z : Y) => Disjoint (R y) (R z))) (card : (forall (y : Y), Eq (Cardinal.mk (Set.Elem (R y))) κ)) {G : SimpleGraph V}
    {r : V → V → Sort 0},
  RaylessOrdinals.NormalOrder G r → Exists
    (fun (N : RaylessOrdinals.Ix κ → Set V) =>
    And (forall (i : RaylessOrdinals.Ix κ) (a : V), Membership.mem (N i) a → (forall (b : V), Membership.mem (N i) b → Not (r a b)))
      (forall (y : Y), Set.Finite (Set.ofPred (fun (i : RaylessOrdinals.Ix κ) => Ne (Cardinal.mk (Set.Elem (Min.min (N i) (R y)))) κ)))) :=
  _

theorem RaylessOrdinals.pos_of_mem_CNF.{u} :
  forall {α : Ordinal} (h : Order.IsSuccLimit α) (p : Prod Ordinal Ordinal),
  Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → LT.lt (OfNat.ofNat 0) (Prod.fst p) :=
  _

theorem RaylessOrdinals.positive_below.{u} :
  forall {e q : Ordinal},
  LT.lt (OfNat.ofNat 0) e → LE.le e (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1)) → LT.lt (OfNat.ofNat 0) q → LT.lt q
      (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) →
  RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) e) q) :=
  _

theorem RaylessOrdinals.positive_below_of_ch.{u} (hCH : Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {e : Ordinal},
  LT.lt (OfNat.ofNat 0) e → LE.le e (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1)) → RaylessOrdinals.HasPathOrIndepSetOfType
    (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) e) :=
  _

theorem RaylessOrdinals.positive_iff.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall (p : Prod Ordinal Ordinal),
    Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → LT.lt Cardinal.aleph0 (Ordinal.card (Prod.fst p)) → Not
      (RaylessOrdinals.Predictable (Ordinal.card (Prod.fst p))
        (HPow.hPow Ordinal.omega0 (HSub.hSub (Prod.fst p) (Cardinal.ord (Ordinal.card (Prod.fst p))))))) :=
  _

theorem RaylessOrdinals.positive_iff_lt_threshold.{u} (hCH :
    Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (LT.lt α (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.positive_iff_not_predictable.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall (p : Prod Ordinal Ordinal),
    Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → Not
      (RaylessOrdinals.Predictable (Ordinal.card (HPow.hPow Ordinal.omega0 (Prod.fst p))) (HPow.hPow Ordinal.omega0 (Prod.fst p)))) :=
  _

theorem RaylessOrdinals.positive_iff_of_ch.{u} (hCH : Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  forall {e q : Ordinal},
  LT.lt (OfNat.ofNat 0) e → LE.le (Ordinal.card e) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → LT.lt (OfNat.ofNat 0) q → LT.lt q
      (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) →
  Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) e) q))
    (LE.le e (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.positive_iff_of_gch.{u} (gch :
    (forall (θ : Cardinal), LE.le Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ))) :
  forall {α : Ordinal},
  Order.IsSuccLimit α → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall (p : Prod Ordinal Ordinal),
    Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → Cardinal.IsRegular (Ordinal.card (Prod.fst p)) → LT.lt Cardinal.aleph0
        (Ordinal.card (Prod.fst p)) →
    LE.le Ordinal.omega0 (HDiv.hDiv (Prod.fst p) (Cardinal.ord (Ordinal.card (Prod.fst p)))) → Not
      (RaylessOrdinals.Obstruction (Ordinal.card (Prod.fst p)) (HDiv.hDiv (Prod.fst p) (Cardinal.ord (Ordinal.card (Prod.fst p)))))) :=
  _

theorem RaylessOrdinals.positive_iff_of_limit.{u} :
  forall {θ : Cardinal} (hθ : LT.lt Cardinal.aleph0 θ) (hpow : Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ)) {δ e q : Ordinal},
  Order.IsSuccLimit δ → Or (Eq e δ) (And (Eq e (HAdd.hAdd δ (OfNat.ofNat 1))) (LE.le (Ordinal.cof δ) θ)) → LE.le (Ordinal.card e)
      (Order.succ θ) →
  LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord (Order.succ θ)) → Iff
    (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (Order.succ θ)) e) q))
    (forall (c : Ordinal),
    LT.lt c δ → Not (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Successor.1105853446._hygCtx._hyg.117 : RaylessOrdinals.Ix θ) => c) δ)) :=
  _

theorem RaylessOrdinals.positive_iff_of_not_threshold.{u} (h :
    Not
      (RaylessOrdinals.HasPathOrIndepSetOfType
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (LT.lt α (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2)))) :=
  _

theorem RaylessOrdinals.positive_iff_of_succ.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ) → (forall {b q : Ordinal},
  LE.le Ordinal.omega0 b → (Order.IsSuccLimit b → LT.lt θ (Ordinal.cof b)) → LE.le (Ordinal.card b) (Order.succ θ) → LT.lt (OfNat.ofNat 0) q →
  LT.lt q (Cardinal.ord (Order.succ θ)) → Iff
    (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (Order.succ θ)) (HAdd.hAdd b (OfNat.ofNat 1))) q))
    (Not
      (RaylessOrdinals.RankGE (fun (x._@.RaylessOrdinals.Successor.2450847950._hygCtx._hyg.86 : RaylessOrdinals.Ix θ) => b)
        (HAdd.hAdd b (OfNat.ofNat 1))))) :=
  _

theorem RaylessOrdinals.positive_iff_of_type.{u} :
  forall {V : Type u} [inst._@.RaylessOrdinals.Sums.3188998482._hygCtx._hyg.3 : LinearOrder V]
    [inst._@.RaylessOrdinals.Sums.3188998482._hygCtx._hyg.6 : WellFoundedLT V] {α : Ordinal},
  Eq
      (Ordinal.type
        (fun (x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 : V) =>
        LT.lt x1._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40 x2._@.Mathlib.SetTheory.Ordinal.Basic.2195432736._hygCtx._hyg.40)) α →
  Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall (G : SimpleGraph V),
    RaylessOrdinals.Rayless G → Exists
      (fun (s : Set V) =>
      And (SimpleGraph.IsIndepSet G s)
        (Eq
          (Ordinal.type
            (fun (x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 : Set.Elem s) =>
            LT.lt x1._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24 x2._@.RaylessOrdinals.CohenAux.3849003974._hygCtx._hyg.24)) α))) :=
  _

theorem RaylessOrdinals.positive_iff_rankOf_of_limit.{u} :
  forall {θ : Cardinal} (hθ : LT.lt Cardinal.aleph0 θ) (hpow : Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ)) {δ e q : Ordinal},
  Order.IsSuccLimit δ → Or (Eq e δ) (And (Eq e (HAdd.hAdd δ (OfNat.ofNat 1))) (LE.le (Ordinal.cof δ) θ)) → LE.le (Ordinal.card e)
      (Order.succ θ) →
  LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord (Order.succ θ)) → Iff
    (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (Order.succ θ)) e) q))
    (forall (c : Ordinal),
    LT.lt c δ → LT.lt (RaylessOrdinals.rankOf (fun (x._@.RaylessOrdinals.Successor.1105853446._hygCtx._hyg.117 : RaylessOrdinals.Ix θ) => c)) δ) :=
  _

theorem RaylessOrdinals.positive_iff_rankOf_of_succ.{u} :
  forall {θ : Cardinal},
  LT.lt Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ) → (forall {b q : Ordinal},
  LE.le Ordinal.omega0 b → (Order.IsSuccLimit b → LT.lt θ (Ordinal.cof b)) → LE.le (Ordinal.card b) (Order.succ θ) → LT.lt (OfNat.ofNat 0) q →
  LT.lt q (Cardinal.ord (Order.succ θ)) → Iff
    (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord (Order.succ θ)) (HAdd.hAdd b (OfNat.ofNat 1))) q))
    (Eq (RaylessOrdinals.rankOf (fun (x._@.RaylessOrdinals.Successor.2450847950._hygCtx._hyg.86 : RaylessOrdinals.Ix θ) => b)) b)) :=
  _

theorem RaylessOrdinals.positive_iff_terms.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → Iff (RaylessOrdinals.HasPathOrIndepSetOfType α)
    (forall (p : Prod Ordinal Ordinal),
    Membership.mem (Ordinal.CNF Ordinal.omega0 α) p → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 (Prod.fst p))) :=
  _

theorem RaylessOrdinals.positive_of_cohenMA.{u} :
  forall {l : Cardinal} (hl : LE.le Cardinal.aleph0 l) (h : RaylessOrdinals.CohenMA l) {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) l → RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_cohenMA_aleph_one.{u} (h : RaylessOrdinals.CohenMA (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (α : Ordinal)
  (a._@._internal._hyg.0 : Order.IsSuccLimit α) (a._@._internal._hyg.0 : LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_countable.{u} :
  forall {α : Ordinal}, Order.IsSuccLimit α → LE.le (Ordinal.card α) Cardinal.aleph0 → RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_finite_exponent.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall {n : Nat} (hn : LT.lt (OfNat.ofNat 0) n) {q : Ordinal},
  LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → RaylessOrdinals.HasPathOrIndepSetOfType
    (HMul.hMul (HPow.hPow (Cardinal.ord κ) (Nat.cast n)) q)) :=
  _

theorem RaylessOrdinals.positive_of_free.{u} :
  forall {θ : Cardinal} (h : RaylessOrdinals.Free θ) {δ : Ordinal},
  LE.le (Cardinal.ord θ) δ → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ) :=
  _

theorem RaylessOrdinals.positive_of_lt_limit.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → Order.IsSuccLimit κ → (forall {δ : Ordinal},
  LE.le (Cardinal.ord κ) δ → LT.lt δ (HMul.hMul (Cardinal.ord κ) (Cardinal.ord κ)) → RaylessOrdinals.HasPathOrIndepSetOfType
    (HPow.hPow Ordinal.omega0 δ)) :=
  _

theorem RaylessOrdinals.positive_of_lt_ord_mul.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall {E : Ordinal}
    (h : (forall (e : Ordinal), LT.lt e E → Not (RaylessOrdinals.Obstruction κ e))) {δ : Ordinal},
  LE.le (Cardinal.ord κ) δ → LT.lt δ (HMul.hMul (Cardinal.ord κ) E) → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ)) :=
  _

theorem RaylessOrdinals.positive_of_lt_succ.{u} :
  forall {l : Cardinal} (hl : LE.le Cardinal.aleph0 l) {δ : Ordinal},
  LE.le (Cardinal.ord (Order.succ l)) δ → LT.lt δ (HMul.hMul (Cardinal.ord (Order.succ l)) (HAdd.hAdd (Cardinal.ord l) (OfNat.ofNat 2))) →
  RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ) :=
  _

theorem RaylessOrdinals.positive_of_lt_threshold.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LT.lt α (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) →
  RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_no_rank.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall {η q : Ordinal},
  LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → (forall {J : Type u},
  LT.lt (Cardinal.mk J) κ → (forall (w : J → Ordinal), (forall (i : J), LT.lt (w i) η) → Not (RaylessOrdinals.RankGE w η)) →
  RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (Cardinal.ord κ) (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)))) :=
  _

theorem RaylessOrdinals.positive_of_not_dominated.{u} :
  forall {κ : Cardinal} (hD : Not (RaylessOrdinals.Dominated κ)) {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) κ → RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_not_obstruction.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {e q : Ordinal},
  LE.le Ordinal.omega0 e → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → Not (RaylessOrdinals.Obstruction κ e) →
  RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (HPow.hPow (Cardinal.ord κ) e) q) :=
  _

theorem RaylessOrdinals.positive_of_powers.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → (forall (δ : Ordinal),
    LT.lt (OfNat.ofNat 0) δ → LE.le (HPow.hPow Ordinal.omega0 δ) α → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ)) →
  RaylessOrdinals.HasPathOrIndepSetOfType α :=
  _

theorem RaylessOrdinals.positive_of_singular.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → Not (Cardinal.IsRegular κ) → (forall {δ : Ordinal},
  Eq (Ordinal.card δ) κ → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ)) :=
  _

theorem RaylessOrdinals.positive_opow_iff.{u} :
  forall {δ : Ordinal},
  LT.lt (OfNat.ofNat 0) δ → Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ))
    (LT.lt Cardinal.aleph0 (Ordinal.card δ) → Not
      (RaylessOrdinals.Predictable (Ordinal.card δ) (HPow.hPow Ordinal.omega0 (HSub.hSub δ (Cardinal.ord (Ordinal.card δ)))))) :=
  _

theorem RaylessOrdinals.positive_opow_iff_not_predictable.{u} :
  forall {δ : Ordinal},
  LT.lt (OfNat.ofNat 0) δ → Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ))
    (Not (RaylessOrdinals.Predictable (Ordinal.card (HPow.hPow Ordinal.omega0 δ)) (HPow.hPow Ordinal.omega0 δ))) :=
  _

theorem RaylessOrdinals.positive_opow_iff_of_gch.{u} (gch :
    (forall (θ : Cardinal), LE.le Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ))) :
  forall {δ : Ordinal},
  LT.lt (OfNat.ofNat 0) δ → Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ))
    (Cardinal.IsRegular (Ordinal.card δ) → LT.lt Cardinal.aleph0 (Ordinal.card δ) → LE.le Ordinal.omega0
        (HDiv.hDiv δ (Cardinal.ord (Ordinal.card δ))) →
    Not (RaylessOrdinals.Obstruction (Ordinal.card δ) (HDiv.hDiv δ (Cardinal.ord (Ordinal.card δ))))) :=
  _

theorem RaylessOrdinals.positive_opow_ord_add_iff.{u} :
  forall {κ : Cardinal} (hunc : LT.lt Cardinal.aleph0 κ) {δ : Ordinal},
  LE.le (Ordinal.card δ) κ → Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 (HAdd.hAdd (Cardinal.ord κ) δ)))
    (Not (RaylessOrdinals.Predictable κ (HPow.hPow Ordinal.omega0 δ))) :=
  _

theorem RaylessOrdinals.positive_ord_add_of_singular.{u} :
  forall {κ : Cardinal},
  LT.lt Cardinal.aleph0 κ → Not (Cardinal.IsRegular κ) → (forall {δ : Ordinal},
  LE.le (Ordinal.card δ) κ → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 (HAdd.hAdd (Cardinal.ord κ) δ))) :=
  _

theorem RaylessOrdinals.positive_ord_mul_iff.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {b : Ordinal},
  LT.lt (OfNat.ofNat 0) b → LE.le (Ordinal.card b) κ → Iff (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (Cardinal.ord κ) b))
    (Not (RaylessOrdinals.Predictable κ b)) :=
  _

theorem RaylessOrdinals.positive_sum.{u} (l : List Ordinal) (hl : (forall (ε : Ordinal), Membership.mem l ε → LT.lt (OfNat.ofNat 0) ε))
  (hP : (forall (δ : Ordinal), Membership.mem l δ → RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ))) :
  RaylessOrdinals.HasPathOrIndepSetOfType
    (List.sum
      (List.map
        (fun (x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37 : Ordinal) =>
        HPow.hPow Ordinal.omega0 x._@.Mathlib.SetTheory.Ordinal.Principal.1475827791._hygCtx._hyg.37) l)) :=
  _

theorem RaylessOrdinals.positive_term.{u} :
  forall {σ δ τ : Ordinal},
  LT.lt τ (HPow.hPow Ordinal.omega0 (HAdd.hAdd δ (OfNat.ofNat 1))) → RaylessOrdinals.HasPathOrIndepSetOfType
      (HAdd.hAdd (HAdd.hAdd σ (HPow.hPow Ordinal.omega0 δ)) τ) →
  RaylessOrdinals.HasPathOrIndepSetOfType (HPow.hPow Ordinal.omega0 δ) :=
  _

theorem RaylessOrdinals.power_le_succ_of_gch.{u} (gch :
    (forall (θ : Cardinal), LE.le Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ))) :
  forall {a b m : Cardinal}, LE.le Cardinal.aleph0 m → LE.le a m → LE.le b m → LE.le (HPow.hPow a b) (Order.succ m) :=
  _

theorem RaylessOrdinals.power_ne_of_universal.{u} (hU : RaylessOrdinals.Universal) (n : Nat) :
  Ne (HPow.hPow (OfNat.ofNat 2) (DFunLike.coe Cardinal.aleph (Nat.cast n))) (DFunLike.coe Cardinal.aleph (HAdd.hAdd (Nat.cast n) (OfNat.ofNat 1))) :=
  _

theorem RaylessOrdinals.predictable_aleph_one_iff.{u} :
  forall {b : Ordinal},
  LE.le (Ordinal.card b) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Iff
    (RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) b)
    (And (RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))
      (LE.le (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) b)) :=
  _

theorem RaylessOrdinals.predictable_iff_obstruction.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ)
    (hpow : (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ)) {η q : Ordinal},
  LE.le Ordinal.omega0 η → LE.le (Ordinal.card η) κ → LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → Iff
    (RaylessOrdinals.Predictable κ (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q)) (RaylessOrdinals.Obstruction κ η) :=
  _

theorem RaylessOrdinals.predictable_of_not_positive.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {b : Ordinal},
  LT.lt (OfNat.ofNat 0) b → LE.le (Ordinal.card b) κ → Not (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (Cardinal.ord κ) b)) →
  RaylessOrdinals.Predictable κ b :=
  _

theorem RaylessOrdinals.predictable_ord_mul_iff.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {b : Ordinal},
  LT.lt (OfNat.ofNat 0) b → LE.le (Ordinal.card b) κ → Iff (RaylessOrdinals.Predictable κ (HMul.hMul (Cardinal.ord κ) b))
    (RaylessOrdinals.Predictable κ b) :=
  _

theorem RaylessOrdinals.predictable_threshold_of_ch.{u} (hCH :
    Eq (HPow.hPow (OfNat.ofNat 2) Cardinal.aleph0) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) :
  RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))
    (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))) :=
  _

theorem RaylessOrdinals.rankGE_iff.{u v} :
  forall {A : Type v} {f : A → Ordinal} {a : Ordinal},
  Iff (RaylessOrdinals.RankGE f a)
    (forall (b : Ordinal),
    LT.lt b a → Exists
      (fun (g : A → Ordinal) => And (Set.Finite (Set.ofPred (fun (i : A) => Not (LT.lt (g i) (f i))))) (RaylessOrdinals.RankGE g b))) :=
  _

theorem RaylessOrdinals.rankGE_iff_le_rankOf.{u} :
  forall {A : Type u} [inst._@.RaylessOrdinals.SuccessorAux.2998858043._hygCtx._hyg.3 : Uncountable A] {f : A → Ordinal} {a : Ordinal},
  Iff (RaylessOrdinals.RankGE f a) (LE.le a (RaylessOrdinals.rankOf f)) :=
  _

theorem RaylessOrdinals.rankGE_treeValue.{u} :
  forall {I : Type u} {T : List I → Set I} (hT : (forall (s : List I), Set.Countable (T s))) [wf : WellFounded (RaylessOrdinals.GoodExt T)] (s : List I),
  RaylessOrdinals.GoodList T s → RaylessOrdinals.RankGE (fun (i : I) => HAdd.hAdd Ordinal.omega0 (RaylessOrdinals.treeValue T s i))
    (HAdd.hAdd Ordinal.omega0 (WellFounded.rank (RaylessOrdinals.GoodExt T) s)) :=
  _

theorem RaylessOrdinals.rank_of_setMapping.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {η : Ordinal},
  LT.lt (OfNat.ofNat 0) η → RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) η) → Exists
    (fun (w : RaylessOrdinals.Ix κ → Ordinal) =>
    And (forall (i : RaylessOrdinals.Ix κ), LT.lt (w i) η)
      (forall (A : Set (RaylessOrdinals.Ix κ)),
      LT.lt (Cardinal.mk (Set.Elem A)) κ → RaylessOrdinals.RankGE (fun (i : Set.Elem A) => w (Subtype.val i)) η)) :=
  _

theorem RaylessOrdinals.regular_power_le_of_gch.{u} (gch :
    (forall (θ : Cardinal), LE.le Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ))) :
  forall {κ : Cardinal}, Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ) :=
  _

theorem RaylessOrdinals.setMapping_of_negative.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {η q : Ordinal},
  LT.lt (OfNat.ofNat 0) q → LT.lt q (Cardinal.ord κ) → Not
      (RaylessOrdinals.HasPathOrIndepSetOfType (HMul.hMul (Cardinal.ord κ) (HMul.hMul (HPow.hPow (Cardinal.ord κ) η) q))) →
  RaylessOrdinals.SetMapping κ (HPow.hPow (Cardinal.ord κ) η) :=
  _

theorem RaylessOrdinals.setMapping_of_obstruction.{u} :
  forall {κ : Cardinal} (hκ : Cardinal.IsRegular κ) (hunc : LT.lt Cardinal.aleph0 κ) {e : Ordinal},
  LE.le Ordinal.omega0 e → LE.le (Ordinal.card e) κ → RaylessOrdinals.Obstruction κ e → RaylessOrdinals.SetMapping κ
    (HPow.hPow (Cardinal.ord κ) e) :=
  _

theorem RaylessOrdinals.strong_failure.{u} (h :
    Not
      (RaylessOrdinals.HasPathOrIndepSetOfType
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :
  forall {β : Ordinal},
  LE.le (Ordinal.card β) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Exists
    (fun (G : SimpleGraph (Ordinal.ToType β)) =>
    And (RaylessOrdinals.Rayless G)
      (forall (s : Set (Ordinal.ToType β)),
      SimpleGraph.IsIndepSet G s → LT.lt
        (Ordinal.type
          (fun (x1._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 x2._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 : Set.Elem s) =>
          LT.lt x1._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57 x2._@.RaylessOrdinals.Dichotomy.2629872627._hygCtx._hyg.57))
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :=
  _

theorem RaylessOrdinals.succ_power_le.{u} :
  forall {θ : Cardinal},
  LE.le Cardinal.aleph0 θ → Eq (HPow.hPow (OfNat.ofNat 2) θ) (Order.succ θ) → (forall (x : Cardinal),
  LT.lt x (Order.succ θ) → LE.le (HPow.hPow (Order.succ θ) x) (Order.succ θ)) :=
  _

theorem RaylessOrdinals.uncountable_ix.{u} : forall {θ : Cardinal}, LT.lt Cardinal.aleph0 θ → Uncountable (RaylessOrdinals.Ix θ) := _

theorem RaylessOrdinals.universalFamily_iff_not_threshold.{u} :
  Iff (RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)))
    (Not
      (RaylessOrdinals.HasPathOrIndepSetOfType
        (HPow.hPow (Cardinal.ord (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (HAdd.hAdd Ordinal.omega0 (OfNat.ofNat 2))))) :=
  _

theorem RaylessOrdinals.universalFamily_of_not_positive.{u} :
  forall {α : Ordinal},
  Order.IsSuccLimit α → LE.le (Ordinal.card α) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Not (RaylessOrdinals.HasPathOrIndepSetOfType α) →
  RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.universalFamily_of_power_le.{u} :
  forall {κ : Cardinal},
  Cardinal.IsRegular κ → LT.lt Cardinal.aleph0 κ → (forall (x : Cardinal), LT.lt x κ → LE.le (HPow.hPow κ x) κ) →
  RaylessOrdinals.UniversalFamily κ :=
  _

theorem RaylessOrdinals.universalFamily_of_predictable.{u} :
  forall {η : Ordinal},
  LE.le (Ordinal.card η) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))
      (HPow.hPow Ordinal.omega0 η) →
  RaylessOrdinals.Dominated (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.UniversalFamily
    (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.universalFamily_of_predictable_any.{u} :
  forall {b : Ordinal},
  LE.le (Ordinal.card b) (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → RaylessOrdinals.Predictable (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) b →
  RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.universalFamily_of_slaloms.{u} (S : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) → Nat → Finset Nat)
  (hS :
    (forall (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) (n : Nat), LE.le (Finset.card (S i n)) (HAdd.hAdd n (OfNat.ofNat 1))))
  (hcov :
    (forall (x : Nat → Nat),
    Exists (fun (i : RaylessOrdinals.Ix (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1))) => forall (n : Nat), Membership.mem (S i n) (x n)))) :
  RaylessOrdinals.UniversalFamily (DFunLike.coe Cardinal.aleph (OfNat.ofNat 1)) :=
  _

theorem RaylessOrdinals.universal_iff_not_predictable.{u} :
  Iff RaylessOrdinals.Universal (forall (b : Ordinal), LE.le Ordinal.omega0 b → Not (RaylessOrdinals.Predictable (Ordinal.card b) b)) :=
  _

theorem RaylessOrdinals.universal_iff_of_free.{u} :
  forall {θ : Cardinal},
  RaylessOrdinals.Free θ → Iff RaylessOrdinals.Universal
    (forall (α : Ordinal), LT.lt α (Cardinal.ord θ) → Order.IsSuccLimit α → RaylessOrdinals.HasPathOrIndepSetOfType α) :=
  _

theorem RaylessOrdinals.universal_of_free_of_cohenMA.{u} :
  forall {θ : Cardinal},
  RaylessOrdinals.Free θ → (forall (l : Cardinal), LE.le Cardinal.aleph0 l → LT.lt l θ → RaylessOrdinals.CohenMA l) →
  RaylessOrdinals.Universal :=
  _

theorem RaylessOrdinals.wellFounded_goodExt.{u} :
  forall {I : Type u} {T : List I → Set I} [inst._@.RaylessOrdinals.Jump.1189279508._hygCtx._hyg.8 : LinearOrder I]
    [inst._@.RaylessOrdinals.Jump.1189279508._hygCtx._hyg.11 : WellFoundedLT I],
  Not
      (Exists
        (fun (z : Nat → I) =>
        And (StrictMono z)
          (forall (n : Nat) (s : List I),
          (forall (x : I), Membership.mem s x → Exists (fun (m : Nat) => And (LT.lt n m) (Eq x (z m)))) → Not (Membership.mem (T s) (z n))))) →
  WellFounded (RaylessOrdinals.GoodExt T) :=
  _

axiom propext {a b : Sort 0} : Iff a b → Eq a b

axiom Quot.sound.{u} {α : Sort u} {r : α → α → Sort 0} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)

axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

