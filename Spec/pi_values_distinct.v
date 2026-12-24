(* Piece pi-values-distinct: the values Pi lists at one type are
   pairwise answered "not equal" by the one decider Pi built for I.
   pi_inst (pi_inst.v) lists the values of each type of I's typeside
   (pi_values: the external values, then the generators of I's type
   algebra, then rounds of the typeside's functions), and keeps a new
   value u only when pi_seen asked the decider  ask dp [] u v  for every
   value v already listed at that type and got d_not_equal each time
   (d_equal drops u; d_undecided stops the run). So in an answer, a
   value listed later is "not equal" to every value listed before it,
   with the later value on the left, the earlier on the right, as the
   definitions ask it. Nothing is said about the swapped question.
   dp is the decider pi_of_tables builds once,
     dI fuel (pi_dec_collage IP js),  js stored as po_declared.
   Two statements: one about pi_of_tables on any tables IT (what pi_trans
   computes for its target instance), one about pi_inst (pi_of_tables on
   the tables of I's own saturation).
   Not here: that every value of I is reached (pi-values-complete); that
   the listing is closed (pi-stops); the use of the fact (pi-functor).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_saturate
  Spec.base_term_type Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.pi_inst.

(* The listed values L of one type, with the decider b: for positions
   i < k of L, asking b (empty context) whether the value at k equals
   the value at i answers "not equal". *)
Definition pvd_later_not_equal {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (b : Spec.base_decide.built V Ty En Sym Fk Att Gen Sk Obj)
    (L : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) : Prop :=
  forall (i k : nat) (u w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    i < k ->
    nth_error L i = Some u ->
    nth_error L k = Some w ->
    Spec.base_decide.ask b [] w u = Spec.base_decide.d_not_equal.

(* Pi_M(I) from tables IT: whenever pi_of_tables answers o and values
   were listed (po_values o = Some vs), at every entry (ty, L) of vs the
   value at a later position is answered "not equal" to the value at
   every earlier position by dI fuel (pi_dec_collage IP (po_declared o)). *)
Definition pi_of_tables_values_distinct : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty)
         (L : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT
    = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    In (ty, L) vs ->
    pvd_later_not_equal
      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      L.

(* The same for Pi_M(I) itself: whenever pi_inst answers o and values
   were listed (po_values o = Some vs), at every entry (ty, L) of vs the
   value at a later position is answered "not equal" to the value at
   every earlier position by dI fuel (pi_dec_collage IP (po_declared o)). *)
Definition pi_values_distinct : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty)
         (L : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    In (ty, L) vs ->
    pvd_later_not_equal
      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      L.
