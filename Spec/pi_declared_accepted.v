(* Piece pi-declared-accepted: the external values Pi declares to I's
   decider are accepted at the sorts of I's collage.

   pi_inst.v lists the external values of I's types with
   pi_java_all (pi_tys IP) (type by type, each value with its type) and
   declares that list to I's decider; the answer records it in the
   field po_declared ([] when no null was free and nothing was listed).
   The statements: every pair (o, ty) in that list is accepted in the
   sense of pi_universal.v's pu_obj_accepted with the sorts
   sig_sorts (col_sig (inst_collage IP)) of I's collage: ty is one of
   those sorts, the first entry of java_tys for ty gives a class c, and
   the class test answers obj_ok for o in c.

     pi_java_all_accepted  for the list pi_java_all (pi_tys IP) itself,
                           whenever that listing ends with pi_ok;
     pi_declared_accepted  for po_declared of every answer pi_ok o of
                           pi_inst.

   No hypothesis on java_tys, obj_test, cls_enum, the deciders, the
   step limit, the size bound, M or IP is added beyond the run ending
   with pi_ok.
*)

From Stdlib Require Import List.
From CqlCoq Require Import Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_sig Spec.base_mapping Spec.base_instance.

(* Whenever listing the external values of I's types ends with the list
   js, every pair of js is accepted at the sorts of I's collage. *)
Definition pi_java_all_accepted : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (js : list (Obj * Ty)),
    Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum Ty_eq_dec
      (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj IP)
    = Spec.pi_inst.pi_ok js ->
    forall p : Obj * Ty, In p js ->
      Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts
           (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
        p = true.

(* Whenever Pi_M(I) ends with an answer o, every external value o
   records as declared to I's decider (po_declared o) is accepted at
   the sorts of I's collage. *)
Definition pi_declared_accepted : Prop :=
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
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    forall p : Obj * Ty, In p (Spec.pi_inst.po_declared o) ->
      Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts
           (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
        p = true.
