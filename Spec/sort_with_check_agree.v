(* Piece sort-with-check-agree (bridge).
   Two computations give a term of an instance its sort:
     - pu_sort_with of pi_universal.v: the sort against the symbol table
       of the instance's collage theory, with a list js of external
       values declared and every accepted external value of the term
       declared (base_decide_cong.v's kb_sort; CQL: KBExp.type);
     - tfc_dst_type of base_transform_check.v: the sort the transform
       check computes for a term of the target instance
       (base_term_type.v's term_type; CQL: dst().type, Term.type).
   The statement says:
     sort_with_check_agree
        when the target instance and its schema are well formed and
        every value of js is accepted at a declared type, a sort that
        pu_sort_with gives is the sort the check computes;
     sort_with_check_eqs_sorted
        when, in addition, the source has the target's schema and its
        equations are well formed, and every generator and labelled
        null of the source has an image that pu_sort_with sorts at the
        source's entity or type (the image part of pu_tf_valid), every
        source equation carries over and both translations and both
        untranslated sides have one and the same sort, as the check
        computes them (the second hypothesis of the tf_eqs_check_complete);
     sort_with_check_no_type_error
        under the same hypotheses, tf_eqs_check, with either setting of
        the switch and any decider, answers "ok", "types only", or a
        complaint about the decider's answer ("not provable" or "did
        not decide"), never a type complaint and never a missing
        image. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_schema Spec.base_schema_check Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_decide
  Spec.base_transform Spec.base_transform_check Spec.pi_universal.

(* ------------------------------------------------------------------ *)
(* The two encodings of a sort.                                        *)
(* ------------------------------------------------------------------ *)

(* A sort as pu_sort_with gives it (Ty + En: inl a type, inr an
   entity) written as the check writes it (base_term_type.v's sort:
   s_ty a type, s_en an entity). Both are CQL's Chc<Ty, En>. *)
Definition sws_sort {Ty En : Type} (s : Ty + En)
    : Spec.base_term_type.sort Ty En :=
  match s with
  | inl ty => Spec.base_term_type.s_ty ty
  | inr en => Spec.base_term_type.s_en en
  end.

(* ------------------------------------------------------------------ *)
(* Which answers of the check are not type complaints.                 *)
(* ------------------------------------------------------------------ *)

(* true: "ok", "types only" (switch on), or a complaint about the
   decider's answer on a translated equation ("not provable", "did not
   decide"). false: a side without an image (tce_trans), a side without
   a sort in the target (tce_dst_type) or in the source (tce_src_type),
   or two sorts that differ (tce_two_types, tce_source_types,
   tce_source_target). *)
Definition sws_no_type_error {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (r : Spec.base_transform_check.tfc_result
           V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) : bool :=
  match r with
  | Spec.base_transform_check.tfc_ok => true
  | Spec.base_transform_check.tfc_types_only => true
  | Spec.base_transform_check.tfc_bad err =>
      match err with
      | Spec.base_transform_check.tce_not_provable _ _ _ => true
      | Spec.base_transform_check.tce_undecided _ _ _ _ => true
      | _ => false
      end
  end.

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

(* A sort pu_sort_with gives a term u of the target instance of T is
   the sort the check computes for u in the target of T. *)
Definition sort_with_check_agree : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (T : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (js : list (Obj * Ty))
         (u : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (s : Ty + En),
    (* the target's schema is well formed *)
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst T)) ->
    (* the target instance is well formed *)
    Spec.base_instance_check.inst_wf java_tys obj_test
      (Spec.base_transform.tf_dst T) ->
    (* every declared value is accepted at a declared type *)
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig
               (Spec.base_collage.inst_collage
                  (Spec.base_transform.tf_dst T)))) p = true) ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec (Spec.base_transform.tf_dst T) js u = Some s ->
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec T u
    = Spec.base_term_type.type_ok (sws_sort s).

(* If the images of T are sorted by pu_sort_with as pu_tf_valid asks,
   every source equation carries over and its two translations and its
   two sides have one and the same sort, as the check computes them. *)
Definition sort_with_check_eqs_sorted : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (T : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (js : list (Obj * Ty)),
    (* source and target are over one schema *)
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src T)
    = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst T) ->
    (* that schema is well formed *)
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst T)) ->
    (* the target instance is well formed *)
    Spec.base_instance_check.inst_wf java_tys obj_test
      (Spec.base_transform.tf_dst T) ->
    (* every equation of the source is well formed *)
    (forall e, In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src T)) ->
       Spec.base_instance_check.ic_eq_wf java_tys obj_test
         (Spec.base_transform.tf_src T) e) ->
    (* every declared value is accepted at a declared type *)
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig
               (Spec.base_collage.inst_collage
                  (Spec.base_transform.tf_dst T)))) p = true) ->
    (* every generator of the source, of entity en, has an image that
       pu_sort_with sorts at en (pu_tf_valid, third conjunct) *)
    (forall g en,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)) g en ->
       exists u,
         Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some u /\
         Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
           En_eq_dec (Spec.base_transform.tf_dst T) js u = Some (inr en)) ->
    (* every labelled null of the source, of type ty, has an image that
       pu_sort_with sorts at ty (pu_tf_valid, fourth conjunct) *)
    (forall k ty,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) k ty ->
       exists u,
         Spec.base_transform.tf_sk_img Sk1_eq_dec T k = Some u /\
         Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
           En_eq_dec (Spec.base_transform.tf_dst T) js u = Some (inl ty)) ->
    forall e, In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src T)) ->
      exists l r s,
        Spec.base_transform_check.tfc_images Gen1_eq_dec Sk1_eq_dec T e l r
        /\ Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
             Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
             Sk2_eq_dec T l
           = Spec.base_term_type.type_ok s
        /\ Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
             Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
             Sk2_eq_dec T r
           = Spec.base_term_type.type_ok s
        /\ Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
             Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
             Sk1_eq_dec T (Spec.base_instance.ieq_lhs e)
           = Spec.base_term_type.type_ok s
        /\ Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
             Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
             Sk1_eq_dec T (Spec.base_instance.ieq_rhs e)
           = Spec.base_term_type.type_ok s.

(* Under the same hypotheses the check, with either setting of the
   switch and any decider dp, makes no type complaint. *)
Definition sort_with_check_no_type_error : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (T : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (js : list (Obj * Ty))
         (dont_validate : bool)
         (dp : Spec.base_decide.built V Ty En Sym Fk Att Gen2 Sk2 Obj),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src T)
    = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst T) ->
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst T)) ->
    Spec.base_instance_check.inst_wf java_tys obj_test
      (Spec.base_transform.tf_dst T) ->
    (forall e, In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src T)) ->
       Spec.base_instance_check.ic_eq_wf java_tys obj_test
         (Spec.base_transform.tf_src T) e) ->
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig
               (Spec.base_collage.inst_collage
                  (Spec.base_transform.tf_dst T)))) p = true) ->
    (forall g en,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)) g en ->
       exists u,
         Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some u /\
         Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
           En_eq_dec (Spec.base_transform.tf_dst T) js u = Some (inr en)) ->
    (forall k ty,
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) k ty ->
       exists u,
         Spec.base_transform.tf_sk_img Sk1_eq_dec T k = Some u /\
         Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
           En_eq_dec (Spec.base_transform.tf_dst T) js u = Some (inl ty)) ->
    sws_no_type_error
      (Spec.base_transform_check.tf_eqs_check java_tys obj_test V_eq_dec
         Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dont_validate dp T)
    = true.
