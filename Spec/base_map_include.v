(* Piece base-map-include: the inclusion mapping `include S T`, and
   whether CQL accepts it.
   `include S T` is the mapping from S to T built from S alone, as the
   identity on S is built, with T put in as its target: each entity of
   S goes to itself, each foreign key k of S (declared from src) to
   (src, [k]), each attribute a of S (declared on en) to (v, en, a(v)).
   CQL: MapExpId(sch, sch2).eval0 = Mapping.id(s, Optional.of(t)).
   Building it runs CQL's Mapping.validate with doNotCheckEquations =
   true. That check is written here, for any mapping record, as
   `validate_shape`, in the order of its loops:
     1. each entity of the source has an image, and the image is a
        target entity;
     2. each attribute of the source has an image; the variable's entity
        is the image of the attribute's entity; the term has, by the
        target schema (dst.type, term_type of base_term_type.v), the
        attribute's type;
     3. each foreign key of the source has an image; the path starts at
        the image of the foreign key's source entity; the path, as the
        term Fks(path, Var v) in the context (v: start), has, by the
        target schema, the image of the foreign key's target entity as
        its sort;
     4. every key of the mapping's entity, attribute and foreign-key
        lists is a source entity, attribute, foreign key.
   No check of the source's equations (doNotCheckEquations = true), no
   comparison of the two typesides.
   What `include S T` must satisfy to be accepted, stated without
   computing anything: `include_ok`. That the check accepts exactly
   those: `include_check_correct`, to be proved. That `include S S` is
   `identity S`: `include_self_is_id`, to be proved.
   Not here: Delta or Sigma along an inclusion; `include` for queries
   and transforms; options written on `include`; which refusal is met
   first when there are several (only accept / refuse is stated).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check Spec.base_mapping Spec.base_map_id
  Spec.base_mapping_check.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.

(* ------------------------------------------------------------------ *)
(* CQL's Mapping.validate, with doNotCheckEquations = true.            *)
(* ------------------------------------------------------------------ *)

Section ValidateShape.

  (* What a mapping is built from (see base_mapping.v), and Cls as in
     base_term_type.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.

  Local Abbreviation Map := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tm  := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation srt := (sort Ty En2).
  Local Abbreviation reason :=
    (type_reason V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls).

  (* The external types of the target typeside and the test of an
     external value against its class. Given as hypotheses, as in
     base_mapping_check.v. CQL: Schema.type passes
     typeSide.js.java_tys of the target. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* The variable in which a foreign key's path is typed.
     CQL: String v = ("v"), in validate. *)
  Variable fk_var : V.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  (* Why validate refuses. One case for each error it throws with
     doNotCheckEquations = true. *)
  Inductive validate_error : Type :=
  | ve_en_no_image (e : En1)
      (* "source entity e has no mapping" *)
  | ve_en_not_target (e : En1) (e2 : En2)
      (* "source entity e maps to e2, which is not in target" *)
  | ve_att_no_image (a : Att1)
      (* "source attribute a has no mapping" *)
  | ve_att_var_entity (a : Att1) (given : En2) (expected : option En2)
      (* "the given sort for v is given but it is expected to be
         expected"; expected is None when the attribute's source entity
         has no image (CQL: ens.get(en1) is null) *)
  | ve_att_term (a : Att1) (w : tm) (r : reason)
      (* dst.type throws on the image term: term_type stops at w for r *)
  | ve_att_type (a : Att1) (got : srt) (want : Ty)
      (* "source attribute a goes to target observation..., which has
         type got, not want as expected" *)
  | ve_fk_no_image (k : Fk1)
      (* "source foreign key k:... has no mapping" *)
  | ve_fk_start (k : Fk1) (given : En2) (expected : option En2)
      (* "proposed source of foreign key mapping for k is given and not
         expected as expected"; expected is None when the foreign key's
         source entity has no image *)
  | ve_fk_path (k : Fk1) (w : tm) (r : reason)
      (* dst.type throws on Fks(path, Var v): term_type stops at w for r *)
  | ve_fk_no_target_image (k : Fk1) (t1 : En1)
      (* the target entity t1 of k has no image: Chc.inRight(null)
         fails its assertNotNull *)
  | ve_fk_end (k : Fk1) (got : srt) (want : En2)
      (* "source foreign key k maps to target path..., which has target
         entity got, not want as expected" *)
  | ve_en_extra (e : En1)
      (* "there is a mapping for e which is not a source entity" *)
  | ve_att_extra (a : Att1)
      (* "there is a mapping for a which is not a source attribute" *)
  | ve_fk_extra (k : Fk1).
      (* "there is a mapping for k which is not a source foreign key" *)

  Inductive validate_result : Type :=
  | val_ok
  | val_bad (err : validate_error).

  (* The sort check of a term over the target schema.
     CQL: dst.type(new Pair<>(v, en), term). *)
  Definition vs_dst_type (M : Map) (ctxe : list (V * En2)) (t : tm)
    : type_result V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls :=
    term_type obj_test (Spec.base_mapping_check.dst_decls java_tys M) [] ctxe
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.base_typeside_check.empty_eq_dec
      Spec.base_typeside_check.empty_eq_dec t.

  (* Is the looked-up image o the entity e?  CQL: e.equals(o), false
     when o is null. *)
  Definition opt_en2_is (o : option En2) (e : En2) : bool :=
    match o with
    | Some e' => if En2_eq_dec e e' then true else false
    | None => false
    end.

  (* Loop 1, one source entity.  CQL: lines 562-571 of validate. *)
  Definition vs_en (M : Map) (e : En1) : option validate_error :=
    match map_en_img En1_eq_dec M e with
    | None => Some (ve_en_no_image e)
    | Some e2 =>
        if mem_dec En2_eq_dec e2 (sch_ens (map_dst M)) then None
        else Some (ve_en_not_target e e2)
    end.

  (* Loop 2, one source attribute a.  CQL: lines 572-612.
     src.atts.get(a) is the first entry for a in the source's attribute
     list; a is drawn from that list, so it has one (the None branch
     cannot be taken). *)
  Definition vs_att (M : Map) (a : Att1) : option validate_error :=
    match map_att_img Att1_eq_dec M a with
    | None => Some (ve_att_no_image a)
    | Some i =>
        match assoc_lookup Att1_eq_dec a (sch_atts (map_src M)) with
        | None => None
        | Some (en1, ty1) =>
            let en2 := map_en_img En1_eq_dec M en1 in
            if opt_en2_is en2 (ai_en i) then
              match vs_dst_type M [(ai_var i, ai_en i)] (ai_term i) with
              | type_bad w r => Some (ve_att_term a w r)
              | type_ok s =>
                  if sort_eqb Ty_eq_dec En2_eq_dec s (s_ty ty1) then None
                  else Some (ve_att_type a s ty1)
              end
            else Some (ve_att_var_entity a (ai_en i) en2)
        end
    end.

  (* Loop 3, one source foreign key k.  CQL: lines 615-656.
     As for attributes, k is drawn from the source's list, so
     src.fks.get(k) exists (the None branch cannot be taken). *)
  Definition vs_fk (M : Map) (k : Fk1) : option validate_error :=
    match map_fk_img Fk1_eq_dec M k with
    | None => Some (ve_fk_no_image k)
    | Some (st, path) =>
        match assoc_lookup Fk1_eq_dec k (sch_fks (map_src M)) with
        | None => None
        | Some (s1, t1) =>
            let en2_s := map_en_img En1_eq_dec M s1 in
            if opt_en2_is en2_s st then
              match vs_dst_type M [(fk_var, st)]
                      (Spec.base_mapping_check.fk_path_term path
                         (t_var fk_var)) with
              | type_bad w r => Some (ve_fk_path k w r)
              | type_ok s =>
                  match map_en_img En1_eq_dec M t1 with
                  | None => Some (ve_fk_no_target_image k t1)
                  | Some e2t =>
                      if sort_eqb Ty_eq_dec En2_eq_dec s (s_en e2t) then None
                      else Some (ve_fk_end k s e2t)
                  end
              end
            else Some (ve_fk_start k st en2_s)
        end
    end.

  (* Loop 4: keys of the mapping that are not source keys.
     CQL: lines 657-674. *)
  Definition vs_en_extra (M : Map) (e : En1) : option validate_error :=
    if mem_dec En1_eq_dec e (sch_ens (map_src M)) then None
    else Some (ve_en_extra e).

  Definition vs_att_extra (M : Map) (a : Att1) : option validate_error :=
    match assoc_lookup Att1_eq_dec a (sch_atts (map_src M)) with
    | Some _ => None
    | None => Some (ve_att_extra a)
    end.

  Definition vs_fk_extra (M : Map) (k : Fk1) : option validate_error :=
    match assoc_lookup Fk1_eq_dec k (sch_fks (map_src M)) with
    | Some _ => None
    | None => Some (ve_fk_extra k)
    end.

  (* The check: the loops in validate's order; the first complaint is
     returned. Every loop goes down a list or a term once, so it always
     ends. *)
  Definition validate_shape (M : Map) : validate_result :=
    match Spec.base_mapping_check.first_err_in (vs_en M)
            (sch_ens (map_src M)) with
    | Some err => val_bad err
    | None =>
    match Spec.base_mapping_check.first_err_in (vs_att M)
            (map fst (sch_atts (map_src M))) with
    | Some err => val_bad err
    | None =>
    match Spec.base_mapping_check.first_err_in (vs_fk M)
            (map fst (sch_fks (map_src M))) with
    | Some err => val_bad err
    | None =>
    match Spec.base_mapping_check.first_err_in (vs_en_extra M)
            (map fst (map_ens M)) with
    | Some err => val_bad err
    | None =>
    match Spec.base_mapping_check.first_err_in (vs_att_extra M)
            (map fst (map_atts M)) with
    | Some err => val_bad err
    | None =>
    match Spec.base_mapping_check.first_err_in (vs_fk_extra M)
            (map fst (map_fks M)) with
    | Some err => val_bad err
    | None => val_ok
    end end end end end end.

End ValidateShape.

Arguments ve_en_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e.
Arguments ve_en_not_target {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e e2.
Arguments ve_att_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a.
Arguments ve_att_var_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  a given expected.
Arguments ve_att_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a w r.
Arguments ve_att_type {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a got want.
Arguments ve_fk_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k.
Arguments ve_fk_start {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  k given expected.
Arguments ve_fk_path {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k w r.
Arguments ve_fk_no_target_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  k t1.
Arguments ve_fk_end {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k got want.
Arguments ve_en_extra {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e.
Arguments ve_att_extra {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a.
Arguments ve_fk_extra {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k.
Arguments val_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}.
Arguments val_bad {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} err.
Arguments validate_shape {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec M.

(* ------------------------------------------------------------------ *)
(* The inclusion mapping.                                              *)
(* ------------------------------------------------------------------ *)

Section MapInclude.

  (* V, Ty, En, Sym, Fk, Att, Obj as in base_schema.v; source and target
     have the same entity, foreign-key and attribute types, so a key of
     S is a key of T exactly when the two are equal. Cls as in
     base_term_type.v. *)
  Variables V Ty En Sym Fk Att Obj Cls : Type.

  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).

  (* include S T, with v the variable of every attribute image
     (CQL: the string "v").
       map_src, map_dst  S and T.       CQL: id(s, Optional.of(t))
       map_ens, map_fks, map_atts  those of the identity on S
                                        (Spec.base_map_id.map_id): built
                                        from S alone. *)
  Definition map_include (v : V) (S T : sch)
    : mapping V Ty Sym En Fk Att En Fk Att Obj :=
    Build_mapping S T
      (map_ens (Spec.base_map_id.map_id v S))
      (map_fks (Spec.base_map_id.map_id v S))
      (map_atts (Spec.base_map_id.map_id v S)).

  (* What `include S T` must satisfy to be accepted, stated without
     computing anything:
     (1) every entity of S is an entity of T;
     (2) every attribute a of S, declared a: en -> ty (first entry),
         is declared on an entity of S, T declares a: en -> ty (first
         entry), and ty is a type of T's typeside;
     (3) every foreign key k of S, declared k: s1 -> t1 (first entry),
         goes between entities of S, and T declares k: s1 -> t1 (first
         entry).
     That en, s1, t1 are entities of T follows from (1). *)
  Definition include_ok (S T : sch) : Prop :=
    (forall e, In e (sch_ens S) -> In e (sch_ens T))
    /\ (forall a en ty, maps_to (sch_atts S) a (en, ty) ->
          In en (sch_ens S)
          /\ maps_to (sch_atts T) a (en, ty)
          /\ sig_has_sort (ts_sig (sch_ts T)) ty)
    /\ (forall k s1 t1, maps_to (sch_fks S) k (s1, t1) ->
          In s1 (sch_ens S) /\ In t1 (sch_ens S)
          /\ maps_to (sch_fks T) k (s1, t1)).

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  (* Building include S T: validate with doNotCheckEquations = true, the
     variable v both in the attribute images and in the foreign-key
     check (CQL: "v" in both places).  CQL: new Mapping<>(ens, atts,
     fks, s, t.get(), true). *)
  Definition include_check (v : V) (S T : sch)
    : validate_result V Ty Sym En Fk Att En Fk Att Obj Cls :=
    validate_shape java_tys obj_test v
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec (map_include v S T).

End MapInclude.

Arguments map_include {V Ty En Sym Fk Att Obj} v S T.
Arguments include_ok {V Ty En Sym Fk Att Obj} S T.
Arguments include_check {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec v S T.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_map_include.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* The check accepts include S T exactly when include_ok S T holds, for
   every variable v, every list of external types and every test of
   external values. *)
Definition include_check_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (v : V) (S T : schema V Ty En Sym Fk Att Obj),
    include_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec v S T = val_ok
    <-> include_ok S T.

(* include S S is identity S.  CQL: MapExpId(sch) is
   MapExpId(sch, Optional.of(sch)), and Mapping.id(s) is
   id(s, Optional.of(s)). *)
Definition include_self_is_id : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (v : V) (S : schema V Ty En Sym Fk Att Obj),
    map_include v S S = Spec.base_map_id.map_id v S.
