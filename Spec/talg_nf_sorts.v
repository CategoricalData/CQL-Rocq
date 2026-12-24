(* Piece talg-nf-sorts: two bridge facts about I's tables IT (entity-side
   saturation finished, base-saturate's saturate_inst) and I's type
   algebra A (base-talg's talg_of on IT), with no paper item of their
   own.
     (a) talg_nf_sorts_trans_x: base-talg's trans_x keeps sorts. A term
         u of I that has the type ty by base-term-type's term_type
         against I's declarations (base-instance-check's ic_decls, both
         contexts empty, so no variable anywhere in u), when trans_x on
         IT gives a term w, gives a term w that has the type ty by
         pi-types' pi_types_sort (term_type against pi_types_decls: I's
         typeside, the same external types, A's generators as the only
         labelled nulls).
     (b) talg_nf_sorts_repr: the row of a representative is its own
         row. If row i of IT has the representative u (sat_repr), then
         talg_nf on IT finds the row i for u.
   Both are stated for any decider and any step limit: they hold for
   every finished saturation, whatever the decider answered.
   Not here: that trans_x finishes on such a term; which generators A
   has (talg-gens-exact); sorts under two declarations
   (term-sort-transport).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_collage
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.base_term_type Spec.base_instance_check Spec.pi_types.

(* (a) trans_x keeps sorts. When
     - saturating the presentation IP with the decider d and the step
       limit fuel finished with the tables IT,
     - the type algebra of IP built from IT (talg_of on IP's schema and
       IP's collage) is A,
     - the term u of I has the type ty against I's declarations
       (term_type with ic_decls java_tys IP and both contexts empty),
     - reading u into A (trans_x on IT) gives the term w,
   then w has the type ty as a term of A (pi_types_sort with I's
   typeside, the same java_tys and obj_test, and A). *)
Definition talg_nf_sorts_trans_x : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
         (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (w : Spec.base_talg.talg_term V Ty Sym Sk Att Obj)
         (ty : Ty),
    Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch IP) (Spec.base_collage.inst_collage IP) IT
      = Spec.base_talg.ta_ok A ->
    Spec.base_term_type.term_type obj_test
      (Spec.base_instance_check.ic_decls java_tys IP)
      (@nil (V * Ty)) (@nil (V * En))
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec u
      = Spec.base_term_type.type_ok (@Spec.base_term_type.s_ty Ty En ty) ->
    Spec.base_talg.trans_x Fk_eq_dec Gen_eq_dec IT u
      = Spec.base_talg.ta_ok w ->
    Spec.pi_types.pi_types_sort obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Att_eq_dec Sk_eq_dec
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP))
      java_tys A w
      = Spec.base_term_type.type_ok
          (@Spec.base_term_type.s_ty Ty Empty_set ty).

(* (b) The row of a representative is its own row. When saturating the
   presentation IP with the decider d and the step limit fuel finished
   with the tables IT, and row i of IT has the representative u, then
   the row talg_nf finds for u is i. *)
Definition talg_nf_sorts_repr : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (i : nat)
         (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.base_saturate.sat_repr IT i = Some u ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec IT u = Some i.
