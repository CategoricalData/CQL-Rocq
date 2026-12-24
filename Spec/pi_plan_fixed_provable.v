(* Piece pi-plan-fixed-provable: at a finished run of pi_inst,
   (b) a transform pi_keep keeps preserves provable equality and sorts:
       two terms provably equal in Delta_M(y(t)), the first of sort s,
       go to two terms provably equal in I with D's external values
       declared too, each of sort s there, and
   (c) under such a transform the image of a labelled null the plan
       fixes is the image of its plan term.
   That a plan-fixed null is itself provably equal to its plan term is
   not claimed here (piece pi-plan-fixed-given-faithful, which uses
   ppf_y_values from this file).
   The run is pi_inst.v's pi_inst with answer pi_ok o. Each part P of o
   was built at an entity t = pp_en P of T: its Delta_M(y(t)) is
   pp_delta P (presentation D = dlo_pres (pp_delta P)), its plan
   pp_plan P, its rows pp_elems P; the transform of a row alpha is
   pe_tf alpha, from D to I.
   Stated here:
     ppf_y_values            the accepted external values of y(t)'s
                             collage equations (both sides of each, in
                             order). Computes.
     ppf_d_values            the accepted external values of D's
                             collage equations (both sides of each, in
                             order). Computes.
     pi_kept_preserves_eqI   (b) for every part P, row alpha of P and
                             terms t, t' of D provably equal in D (the
                             values of t, t' declared), t of sort s:
                             pe_tf alpha sends t and t' to terms u, u' of
                             I provably equal in I with
                             po_declared o ++ ppf_d_values D declared
                             (and the values of u, u'), both of sort s
                             in that same theory.
     pi_plan_fixed_image     (c) for every part P, row alpha of P and
                             null g whose first plan entry is
                             (g, Some u): the image of g under pe_tf
                             alpha is the image of u under pe_tf alpha.
   Two encodings of (b), since the sources do not fix which theory
   "provably equal" is read in:
     1. D side: pu_eq_with D [] and pu_sort_with D [], that is D's
        collage theory with only the accepted values of the judged
        terms declared (empty context).
     2. I side: pu_eq_with IP (po_declared o ++ ppf_d_values D) and
        pu_sort_with with the same list. This theory is LARGER than
        pu_eqI IP o's (which declares po_declared o and the values of
        u, u' only): it also declares ppf_d_values D. See (b) below.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide
  Spec.base_collage Spec.base_saturate
  Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check
  Spec.base_mapping Spec.base_talg Spec.base_transform
  Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.pi_universal.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Definitions.                                                        *)
(* ------------------------------------------------------------------ *)

(* The external values y(t)'s collage equations hold, each with its
   type, that the class test accepts at a type of y(t)'s typeside
   (pi_universal.v's pu_term_values, on both sides of each equation in
   order). y(t) is pi_repr.v's repr_pres (map_dst M) tt t, as pi_prep
   builds it. Not used by (b) or (c); defined here for row
   pi-plan-fixed-given-faithful, which imports it. Computes. *)
Definition ppf_y_values
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (t : En2) : list (Obj * Ty) :=
  let Yc := Spec.base_collage.inst_collage
              (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set
                 Obj (Spec.base_mapping.map_dst M) tt t) in
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig Yc))
    (flat_map (fun e => [Spec.base_collage.ceq_lhs e;
                         Spec.base_collage.ceq_rhs e])
              (Spec.base_collage.col_eqs Yc)).

(* The external values D's collage equations hold, each with its type,
   that the class test accepts at a type of D's typeside
   (pi_universal.v's pu_term_values, on both sides of each equation of
   inst_collage D in order: the typeside's, the schema's, then D's own).
   D's theory gives each of these values a symbol (base_collage.v's
   kb_obj_entries), so a proof in D may pass through them; (b) declares
   them on I's side as well. Same shape as ppf_y_values, for D.
   Computes. *)
Definition ppf_d_values
    {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (D : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : list (Obj * Ty) :=
  let Dc := Spec.base_collage.inst_collage D in
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig Dc))
    (flat_map (fun e => [Spec.base_collage.ceq_lhs e;
                         Spec.base_collage.ceq_rhs e])
              (Spec.base_collage.col_eqs Dc)).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_plan_fixed_provable.v). Statements only. *)
(* ------------------------------------------------------------------ *)

(* (b) Kept transforms preserve provable equality and sorts, from D to
   I. If I's decider dI answers rightly (pu_decider_right), I's schema
   is well formed, I is well formed, I is on M's source schema, and pi_inst
   finishes with answer o, then for every part P of o, every row alpha
   of P, and every two terms t, t' of D = dlo_pres (pp_delta P) that are
   provably equal in D (empty context, D's collage with the accepted
   values of t and t' declared: pu_eq_with D []) where t has the sort
   s (pu_sort_with D [], with t's accepted values declared):
     - pe_tf alpha sends t to a term u of I and t' to a term u' of I
       (tf_apply gives inl u and inl u'),
     - u and u' are provably equal in I with the list
       po_declared o ++ ppf_d_values D declared (and the accepted values
       of u and u': pu_eq_with IP (po_declared o ++ ppf_d_values D)),
       and
     - u and u' both have the sort s in I with that same list declared
       (pu_sort_with IP (po_declared o ++ ppf_d_values D)).
   THE I-SIDE THEORY IS LARGER THAN pu_eqI IP o's (which declares
   po_declared o and the values of u, u' only): it also declares
   ppf_d_values D. Why: D's theory gives a symbol to each external value
   in D's equations, so a proof of t = t' in D may pass through such a
   value even when t and t' hold none; declaring a value can make new
   equations provable when its type had no closed term before. On the
   input "declare" (Examples/pi_inst_complete_declare.v: typeside
   equations c = d and f(y) = c in context y: ty', D's equation
   ?0.b = f(o'), po_declared o = []), c = d is provable in D but not in
   pu_eqI's theory; with o' declared it is. *)
Definition pi_kept_preserves_eqI : Prop :=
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
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (t t' : Spec.base_term.term V Ty Sym Fk1 Att1
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Empty_set Att2) Obj)
         (s : Ty + En1),
    (* I's decider answers rightly (conjunct of pu_setting_pi) *)
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    (* I's schema and I are well formed, and I is on M's source schema
       (conjuncts of pu_setting_pi) *)
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_instance.inst_sch IP) ->
    Spec.base_instance_check.inst_wf java_tys obj_test IP ->
    Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
    (* Pi_M(I) finished with answer o *)
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    (* t has the sort s in D (its accepted values declared) *)
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) [] t
      = Some s ->
    (* t and t' are provably equal in D (their accepted values declared) *)
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) [] t t' ->
    exists u u' : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj,
      Spec.base_transform.tf_apply (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pe_tf alpha) t = inl u
      /\ Spec.base_transform.tf_apply (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) t' = inl u'
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           En1_eq_dec IP
           (Spec.pi_inst.po_declared o
            ++ ppf_d_values java_tys obj_test Ty_eq_dec
                 (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
           u u'
      /\ Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           En1_eq_dec IP
           (Spec.pi_inst.po_declared o
            ++ ppf_d_values java_tys obj_test Ty_eq_dec
                 (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
           u = Some s
      /\ Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           En1_eq_dec IP
           (Spec.pi_inst.po_declared o
            ++ ppf_d_values java_tys obj_test Ty_eq_dec
                 (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
           u' = Some s.

(* (c) The image of a fixed null, in I. If pi_inst finishes with answer
   o, then for every part P of o, every row alpha of P and every null g
   whose first entry in P's plan is (g, Some u): g has an image v under
   pe_tf alpha, and u carries over under pe_tf alpha to that same v
   (tf_apply gives inl v). The two terms are equal, not only provably
   equal. *)
Definition pi_plan_fixed_image : Prop :=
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
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (g : Spec.base_talg.talg_gen Empty_set Att2)
         (u : Spec.base_term.term V Ty Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    Spec.base_saturate.key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
      (Spec.pi_inst.pp_plan P) = Some (Some u) ->
    exists v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj,
      Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pe_tf alpha) g = Some v
      /\ Spec.base_transform.tf_apply (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
           (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) u = inl v.
