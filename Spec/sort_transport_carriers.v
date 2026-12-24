(* Status: NOT PROVED, NOT USED. No proof file, and no other piece
   depends on this statement. *)

(* Piece sort-transport-carriers (bridge).
   A term's sort, as base-term-type's sort check term_type computes it,
   carries over from a source term over one set of generators and
   labelled nulls (Gen1, Sk1) to its image over another (Gen2, Sk2),
   the image being base-transform's tf_apply: every generator and
   labelled null replaced by its image term under a transform h; every
   variable, external value, symbol, attribute and foreign key kept.
   The two declarations Ds (source) and Dt (target) share the types of
   types, entities, symbols, foreign keys, attributes and classes, and
   differ in their generators and labelled nulls.
     stc_sort_kept   a sort declared in Ds is declared in Dt;
     stc_dst_type    term_type against Dt (the target's sort);
     stc_agree       the condition, read node by node down the source
                     term: Dt keeps what the check reads under Ds at a
                     variable, external value, symbol, attribute or
                     foreign key; a generator or labelled null of the
                     term has an image whose sort under Dt is the sort
                     Ds gives the generator or null;
     stc_gens, stc_sks
                     the generators and labelled nulls written in a
                     term, left to right;
     sort_transport_carriers
                     if term_type answers type_ok s for the source term
                     under Ds, tf_apply gives an image term, and
                     term_type answers type_ok s for it under Dt;
     sort_transport_carriers_tf
                     the transform form: with tf_src's and tf_dst's
                     declarations as the transform check builds them
                     (tfc_src_type, tfc_dst_type), when the two
                     instances have one schema and every generator and
                     labelled null of the term goes to a term of its
                     own sort.
   Rejections are not compared. Same contexts on both sides.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_transform_shape Spec.base_transform_check.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in (as in base_term_type.v). *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The generators and labelled nulls written in a term.                *)
(* ------------------------------------------------------------------ *)

Section Occurrences.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).

  (* The generators of t, left to right (arguments of a symbol in
     order), with repeats. *)
  Fixpoint stc_gens (t : tm) {struct t} : list Gen :=
    match t with
    | Spec.base_term.t_var _ => []
    | Spec.base_term.t_obj _ _ => []
    | Spec.base_term.t_sym _ args => flat_map stc_gens args
    | Spec.base_term.t_att _ arg => stc_gens arg
    | Spec.base_term.t_fk _ arg => stc_gens arg
    | Spec.base_term.t_gen g => [g]
    | Spec.base_term.t_sk _ => []
    end.

  (* The labelled nulls of t, left to right, with repeats. *)
  Fixpoint stc_sks (t : tm) {struct t} : list Sk :=
    match t with
    | Spec.base_term.t_var _ => []
    | Spec.base_term.t_obj _ _ => []
    | Spec.base_term.t_sym _ args => flat_map stc_sks args
    | Spec.base_term.t_att _ arg => stc_sks arg
    | Spec.base_term.t_fk _ arg => stc_sks arg
    | Spec.base_term.t_gen _ => []
    | Spec.base_term.t_sk s => [s]
    end.

End Occurrences.

Arguments stc_gens {V Ty Sym Fk Att Gen Sk Obj} t.
Arguments stc_sks {V Ty Sym Fk Att Gen Sk Obj} t.

(* ------------------------------------------------------------------ *)
(* The condition.                                                      *)
(* ------------------------------------------------------------------ *)

Section SortTransportCarriers.

  (* Shared: V Ty En Sym Fk Att Obj Cls. Source generators and labelled
     nulls Gen1 Sk1; target ones Gen2 Sk2 (base-transform's names). *)
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.

  Local Abbreviation stm := (Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation dtm := (Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation srt := (Spec.base_term_type.sort Ty En).

  (* The test of an external value against a class (the same on both
     sides), the source and target declarations, the two contexts (the
     same on both sides), the deciders, and the transform whose images
     replace the generators and labelled nulls. *)
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable Ds : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen1 Sk1 Cls.
  Variable Dt : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen2 Sk2 Cls.
  Variable ctxt : list (V * Ty).
  Variable ctxe : list (V * En).
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable h :
    Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  (* The sort of a target term: term_type against Dt, same contexts. *)
  Definition stc_dst_type (u : dtm)
    : Spec.base_term_type.type_result V Ty En Sym Fk Att Gen2 Sk2 Obj Cls :=
    Spec.base_term_type.term_type obj_test Dt ctxt ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen2_eq_dec Sk2_eq_dec u.

  (* The last test at every kept node: the sort found is a declared type
     (sig_sorts) or a declared entity (td_ens). If declared in Ds, it is
     declared in Dt. *)
  Definition stc_sort_kept (s : srt) : Prop :=
    Spec.base_term_type.sort_declared Ds s ->
    Spec.base_term_type.sort_declared Dt s.

  (* What the image of t needs, node by node. "First entry" is maps_to.
       variable x:      a sort the contexts give x (first entry in ctxt
                        or in ctxe) declared in Ds is declared in Dt;
       external value o of type ty:
                        if Ds's first class c for ty accepts o, then Dt
                        has a first class c' for ty that accepts o;
                        ty declared in Ds is declared in Dt;
       symbol f:        Ds's first entry (dom, cod) for f is Dt's first
                        entry for f; cod declared in Ds is declared in
                        Dt; and so for every argument;
       attribute a:     Ds's first entry (en, ty) for a is Dt's first
                        entry for a; ty declared in Ds is declared in
                        Dt; and so for the argument;
       foreign key k:   Ds's first entry (en1, en2) for k is Dt's first
                        entry for k; en2 declared in Ds is declared in
                        Dt; and so for the argument;
       generator g:     if Ds's first entry for g is en, h has an image
                        u for g (first entry of tf_gens) and u has the
                        sort s_en en under Dt;
       labelled null s: if Ds's first entry for s is ty, h has an image
                        u for s (first entry of tf_sks) and u has the
                        sort s_ty ty under Dt. *)
  Fixpoint stc_agree (t : stm) {struct t} : Prop :=
    match t with
    | Spec.base_term.t_var x =>
        (forall ty, Spec.base_term_type.maps_to ctxt x ty ->
                    stc_sort_kept (Spec.base_term_type.s_ty ty)) /\
        (forall en, Spec.base_term_type.maps_to ctxe x en ->
                    stc_sort_kept (Spec.base_term_type.s_en en))
    | Spec.base_term.t_obj o ty =>
        (forall c,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_java_tys Ds) ty c ->
           obj_test c o = Spec.base_term_type.obj_ok ->
           exists c',
             Spec.base_term_type.maps_to
               (Spec.base_term_type.td_java_tys Dt) ty c' /\
             obj_test c' o = Spec.base_term_type.obj_ok) /\
        stc_sort_kept (Spec.base_term_type.s_ty ty)
    | Spec.base_term.t_sym f args =>
        (forall dom cod,
           Spec.base_term_type.maps_to
             (Spec.base_sig.sig_syms (Spec.base_term_type.td_sig Ds))
             f (dom, cod) ->
           Spec.base_term_type.maps_to
             (Spec.base_sig.sig_syms (Spec.base_term_type.td_sig Dt))
             f (dom, cod) /\
           stc_sort_kept (Spec.base_term_type.s_ty cod)) /\
        (fix all_agree (us : list stm) {struct us} : Prop :=
           match us with
           | [] => True
           | u :: us' => stc_agree u /\ all_agree us'
           end) args
    | Spec.base_term.t_att a arg =>
        (forall en ty,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_atts Ds) a (en, ty) ->
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_atts Dt) a (en, ty) /\
           stc_sort_kept (Spec.base_term_type.s_ty ty)) /\
        stc_agree arg
    | Spec.base_term.t_fk k arg =>
        (forall en1 en2,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_fks Ds) k (en1, en2) ->
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_fks Dt) k (en1, en2) /\
           stc_sort_kept (Spec.base_term_type.s_en en2)) /\
        stc_agree arg
    | Spec.base_term.t_gen g =>
        forall en,
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_gens Ds) g en ->
          exists u,
            Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u /\
            stc_dst_type u
              = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en)
    | Spec.base_term.t_sk s =>
        forall ty,
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_sks Ds) s ty ->
          exists u,
            Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some u /\
            stc_dst_type u
              = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
    end.

End SortTransportCarriers.

Arguments stc_dst_type {V Ty En Sym Fk Att Gen2 Sk2 Obj Cls}
  obj_test Dt ctxt ctxe
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen2_eq_dec Sk2_eq_dec u.
Arguments stc_sort_kept {Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Cls} Ds Dt s.
Arguments stc_agree {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  obj_test Ds Dt ctxt ctxe
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
  Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec h t.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sort_transport_carriers.v). Statement only. *)
(* ------------------------------------------------------------------ *)

(* If the sort check gives the source term t the sort s under Ds, and
   stc_agree holds at t, then replacing t's generators and labelled
   nulls by their images under h (tf_apply) gives a term t', and the
   sort check gives t' the sort s under Dt (same contexts, same class
   test, same deciders for the shared parts). *)
Definition sort_transport_carriers : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Ds : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
         (Dt : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen2 Sk2 Cls)
         (ctxt : list (V * Ty)) (ctxe : list (V * En))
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
         (h : Spec.base_transform.transform V Ty En Sym Fk Att
                Gen1 Sk1 Gen2 Sk2 Obj)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (s : Spec.base_term_type.sort Ty En),
    stc_agree obj_test Ds Dt ctxt ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec h t ->
    Spec.base_term_type.term_type obj_test Ds ctxt ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec t = Spec.base_term_type.type_ok s ->
    exists t',
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h t = inl t' /\
      Spec.base_term_type.term_type obj_test Dt ctxt ctxe
        V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen2_eq_dec Sk2_eq_dec t' = Spec.base_term_type.type_ok s.

(* The transform form. For a transform h whose source and target
   instances have one schema, with the declarations the transform check
   builds (tfc_src_type: tf_src's; tfc_dst_type: tf_dst's; both
   contexts empty; the same java_tys and obj_test): if every generator
   of t that tf_src gives an entity en has an image of sort s_en en in
   tf_dst, every labelled null of t that tf_src gives a type ty has an
   image of sort s_ty ty in tf_dst, and t has the sort s in tf_src,
   then tf_apply (tfc_trans) gives a term of sort s in tf_dst. *)
Definition sort_transport_carriers_tf : Prop :=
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
         (h : Spec.base_transform.transform V Ty En Sym Fk Att
                Gen1 Sk1 Gen2 Sk2 Obj)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (s : Spec.base_term_type.sort Ty En),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) ->
    (forall g en,
       In g (stc_gens t) ->
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
       exists u,
         Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u /\
         Spec.base_transform_check.tfc_dst_type java_tys obj_test
           V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec h u
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en)) ->
    (forall sk ty,
       In sk (stc_sks t) ->
       Spec.base_term_type.maps_to
         (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) sk ty ->
       exists u,
         Spec.base_transform.tf_sk_img Sk1_eq_dec h sk = Some u /\
         Spec.base_transform_check.tfc_dst_type java_tys obj_test
           V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec h u
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)) ->
    Spec.base_transform_check.tfc_src_type java_tys obj_test
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec h t = Spec.base_term_type.type_ok s ->
    exists t',
      Spec.base_transform_check.tfc_trans Gen1_eq_dec Sk1_eq_dec h t = inl t' /\
      Spec.base_transform_check.tfc_dst_type java_tys obj_test
        V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen2_eq_dec Sk2_eq_dec h t' = Spec.base_term_type.type_ok s.
