(* Piece pi-img-sorted (bridge): every labelled-null image of a row of
   Pi_M(I) has the null's type as its sort in I.
   A bridge fact about the definitions of pi_inst.v, with no
   paper item of its own. A row alpha of the part P at an entity t of T
   is a transform pe_tf alpha from Delta_M(y(t)) (the presentation
   dlo_pres (pp_delta P), called D below) to I. For each entry (g, ty)
   of inst_sks D:
     - alpha's transform has an image w of g (tf_sk_img, with the
       equality of D's labelled nulls pi_inst.v uses, pi_ygen_eq_dec);
     - w has the sort inl ty (a type) in the empty context, by sort_of,
       in the theory pu_th_with IP (po_declared o) us, for every list us
       of terms of I: I's collage with the external values pi_inst.v
       declared (po_declared o) and the accepted external values of us
       declared. us = [w] is pu_sortI IP o w (pi_universal.v); us = [w; v]
       is the theory pu_eq_with reads w = v in.
   Both kinds of null are covered: a free null (its image a value
   pi_inst.v listed, pi_null_choices) and a null the plan fixed (its
   image tf_apply of the plan's term, pi_apply_plan).
   Assumptions:
     - pu_decider_right on dI (pi_universal.v), I's decider;
     - inst_sch IP = map_src M (I is on M's source schema);
     - pi_inst... = pi_ok o.
   These are three conjuncts of pi_universal.v's pu_setting_pi. None
   on dY, on well-formedness of M, of its schemas or of I, on the step
   limit or the size bound, on NoDup of any list, on cls_enum.
   The sort is the judgment-side sort (sort_of, Ty + En), not the sort
   the transform check computes (tfc_dst_type); see the notes.
   Not here: generator images, equations (pi-rows-tf-valid); the type of
   the nulls of Delta (delta-null-types); the listed values alone
   (pi-values-sorted).*)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_decide_sound Spec.delta_inst
  Spec.pi_inst Spec.pi_universal.

(* ------------------------------------------------------------------ *)
(* The statement (to be proved in Proofs/pi_img_sorted.v)          *)
(* ------------------------------------------------------------------ *)

(* In a finished Pi run, for a row a of a part P and an entry (g, ty) of
   the labelled nulls of P's Delta_M(y(t)), a's transform sends g to a
   term w of I which has sort inl ty, in the empty context, in I's
   collage with the declared external values po_declared o and the
   accepted external values of any terms us declared. *)
Definition pi_img_sorted : Prop :=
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
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (a : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (g : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty),
    (* I's decider answers rightly whenever it is built *)
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    (* I is on M's source schema *)
    Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
    (* the Pi run finished with answer o *)
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    (* a is a row of the part P *)
    In P (Spec.pi_inst.po_parts o) ->
    In a (Spec.pi_inst.pp_elems P) ->
    (* (g, ty) is an entry of the labelled nulls of P's Delta_M(y(t)) *)
    In (g, ty)
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) ->
    exists w : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj,
      Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pe_tf a) g = Some w
      /\ (forall us : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
            Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
              (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP
                 (Spec.pi_inst.po_declared o) us)
              nil w
            = Some (inl ty)).
