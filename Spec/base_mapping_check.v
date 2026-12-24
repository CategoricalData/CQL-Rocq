(* Piece base-mapping-check: reject a mapping of the wrong shape.
   The shape check of a mapping (base_mapping.v), as a function that
   answers "ok" or the reason for refusing, and what "of the right shape"
   means, stated without computing anything. No decider is used.
   What is checked, in this order (stopping at the first fault):
     1. no source entity, foreign key or attribute is given two different
        images, compared on the resolved images the record holds, in the
        order ens, fks, atts. This is the part of CQL's "Two distinct
        bindings for..." refusal (the MapExpRaw constructor,
        Util.toMapSafely) that the record can see; CQL compares raw
        triples before resolution, and the refusals that depend on the
        literal's raw text belong to base-mapping-read;
     2. the entity entries in order; for each: the image is a target
        entity, then the key is a source entity (CQL: the entity loop of
        MapExpRaw.eval0);
     3. the foreign-key entries in order; for each: the key is a source
        foreign key; the source entity of that foreign key has an image;
        the path starts at that image (CQL: Mapping.validate, "proposed
        source of foreign key mapping"); the path, as the term
        Fks(path, Var v) in the context (v: start), has a sort by the
        target schema (CQL: the path walk of eval0, then Schema.type in
        validate, here term_type of base_term_type.v); the target entity
        of the foreign key has an image; the sort is that image;
     4. the attribute entries in order; for each: the key is a source
        attribute; its source entity has an image; the variable's entity
        is that image; the attribute's type is a type of the target
        typeside; the term, in the context (x: that entity), has a sort
        by the target schema (term_type); that sort is the attribute's
        type (CQL: the attribute loop of eval0, then validate);
     5. every source entity has an image, then every source attribute,
        then every source foreign key (CQL: Mapping.validate, "... has no
        mapping").
   The two typesides are not compared (CQL compares neither in validate
   nor in eval0). Terms are checked against the target schema and its
   typeside only, as validate's dst.type does.
   Not here: the equation check (base-mapping-eqs), translating terms
   (base-translate), the source and target schemas' own checks
   (base-schema-check), identity, composition, imports, options.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check Spec.base_mapping.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

(* The first answer `Some` of f along the list, in order. *)
Fixpoint first_err_in {X E : Type} (f : X -> option E) (l : list X)
  : option E :=
  match l with
  | [] => None
  | x :: l' =>
      match f x with
      | Some e => Some e
      | None => first_err_in f l'
      end
  end.

Section BaseMappingCheck.

  (* What a mapping is built from (see base_mapping.v), and
       Cls  what an external type is given as its class of values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v and base_schema_check.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.

  Local Abbreviation Map  := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation img  := (att_image V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation tm   := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation srt  := (sort Ty En2).
  Local Abbreviation reason :=
    (type_reason V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls).

  (* The external types of the TARGET typeside (js.java_tys) and the test
     of an external value against its class. LEFT OPEN: passed in, as
     for the schema check. CQL: Schema.type of the target schema passes
     dst's typeSide.js.java_tys. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* The name of the one variable in which a foreign key's path is
     typed. CQL: String v = ("v"). Any name gives the same answers
     (map_wf_fk_var_irrelevant below). *)
  Variable fk_var : V.

  (* What the target schema hands to Term.type: its typeside's types and
     symbols, the external types, its entities, attributes and foreign
     keys, no generators and no labelled nulls. CQL: dst.type. *)
  Definition dst_decls (M : Map)
    : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls :=
    sch_decls java_tys (map_dst M).

  (* The path as a term: the foreign keys applied to arg, the first one
     innermost.  CQL: Term.Fks(path, arg). *)
  Fixpoint fk_path_term (path : list Fk2) (arg : tm) : tm :=
    match path with
    | [] => arg
    | k :: path' => fk_path_term path' (t_fk k arg)
    end.

  (* ---------------------------------------------------------------- *)
  (* The right shape, stated without computing anything.               *)
  (* ---------------------------------------------------------------- *)

  (* "The path, started at the target entity st, has sort s":
     Fks(path, Var v) in the context (v: st).
     CQL: dst.type(new Pair<>(v, en2_s), Term.Fks(p.second, Term.Var(v))). *)
  Definition fk_img_has_sort (M : Map) (st : En2) (path : list Fk2) (s : srt)
    : Prop :=
    has_sort obj_test (dst_decls M) [] [(fk_var, st)]
      (fk_path_term path (t_var fk_var)) s.

  (* "The attribute image's term has sort s" in the context
     (x: its entity).  CQL: dst.type(new Pair<>(v, en2), term). *)
  Definition att_img_has_sort (M : Map) (i : img) (s : srt) : Prop :=
    has_sort obj_test (dst_decls M) [] [(ai_var i, ai_en i)] (ai_term i) s.

  (* The image (st, path) of k is right: k is a source foreign key
     s1 -> t1, the path starts at the image of s1 and, as a term, has
     the image of t1 as its sort. *)
  Definition fk_image_ok (M : Map) (k : Fk1) (st : En2) (path : list Fk2)
    : Prop :=
    exists s1 t1 t2,
      maps_to (sch_fks (map_src M)) k (s1, t1)
      /\ maps_to (map_ens M) s1 st
      /\ maps_to (map_ens M) t1 t2
      /\ fk_img_has_sort M st path (s_en t2).

  (* The image i of a is right: a is a source attribute en -> ty, the
     variable's entity is the image of en, and the term has the type ty. *)
  Definition att_image_ok (M : Map) (a : Att1) (i : img) : Prop :=
    exists en ty,
      maps_to (sch_atts (map_src M)) a (en, ty)
      /\ maps_to (map_ens M) en (ai_en i)
      /\ att_img_has_sort M i (s_ty ty).

  (* A mapping has the right shape when
     (1) no source entity is given two images;
     (2) no source foreign key is given two images;
     (3) no source attribute is given two images;
     (4) every entity entry goes from a source entity to a target entity;
     (5) every foreign-key entry is right (fk_image_ok);
     (6) every attribute entry is right (att_image_ok);
     (7) every source entity has an image;
     (8) every source attribute has an image;
     (9) every source foreign key has an image. *)
  Definition map_wf (M : Map) : Prop :=
    keys_agree (map_ens M)
    /\ keys_agree (map_fks M)
    /\ keys_agree (map_atts M)
    /\ (forall e e2, In (e, e2) (map_ens M) ->
          In e2 (sch_ens (map_dst M)) /\ In e (sch_ens (map_src M)))
    /\ (forall k st path, In (k, (st, path)) (map_fks M) ->
          fk_image_ok M k st path)
    /\ (forall a i, In (a, i) (map_atts M) -> att_image_ok M a i)
    /\ (forall e, In e (sch_ens (map_src M)) -> has_key (map_ens M) e)
    /\ (forall a, has_key (sch_atts (map_src M)) a -> has_key (map_atts M) a)
    /\ (forall k, has_key (sch_fks (map_src M)) k -> has_key (map_fks M) k).

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing.                                             *)
  (* ---------------------------------------------------------------- *)

  Inductive map_error : Type :=
  | mape_en_conflict (e : En1) (was now : En2)
      (* e already has the image `was` and is given `now` *)
  | mape_fk_conflict (k : Fk1) (was now : En2 * list Fk2)
      (* k already has the image `was` and is given `now` *)
  | mape_att_conflict (a : Att1) (was now : img)
      (* a already has the image `was` and is given `now` *)
  | mape_en_image_not_target (e : En1) (e2 : En2)
      (* e is given the image e2, which is not a target entity *)
  | mape_en_not_source (e : En1)
      (* e has an image but is not a source entity *)
  | mape_fk_not_source (k : Fk1)
      (* k has an image but is not a source foreign key *)
  | mape_fk_no_source_image (k : Fk1) (s1 : En1)
      (* the source entity s1 of k has no image *)
  | mape_fk_start (k : Fk1) (given expected : En2)
      (* the path of k starts at `given`, not at the image `expected` of
         the source entity of k *)
  | mape_fk_path (k : Fk1) (w : tm) (r : reason)
      (* the path of k has no sort: term_type stops at w for r *)
  | mape_fk_no_target_image (k : Fk1) (t1 : En1)
      (* the target entity t1 of k has no image *)
  | mape_fk_end (k : Fk1) (got : srt) (want : En2)
      (* the path of k has sort `got`, not the image `want` of the target
         entity of k *)
  | mape_att_not_source (a : Att1)
      (* a has an image but is not a source attribute *)
  | mape_att_no_entity_image (a : Att1) (en : En1)
      (* the source entity en of a has no image *)
  | mape_att_var_entity (a : Att1) (given expected : En2)
      (* the variable of a's image has the entity `given`, not the image
         `expected` of the source entity of a *)
  | mape_att_type_not_in_target (a : Att1) (ty : Ty)
      (* the type ty of a is not a type of the target typeside *)
  | mape_att_term (a : Att1) (w : tm) (r : reason)
      (* the term of a's image has no sort: term_type stops at w for r *)
  | mape_att_sort (a : Att1) (got : srt) (want : Ty)
      (* the term of a's image has sort `got`, not the type `want` of a *)
  | mape_en_missing (e : En1)
      (* the source entity e has no image *)
  | mape_att_missing (a : Att1)
      (* the source attribute a has no image *)
  | mape_fk_missing (k : Fk1).
      (* the source foreign key k has no image *)

  Inductive map_check_result : Type :=
  | map_ok
  | map_bad (err : map_error).

  (* When a complaint is true of the mapping M. *)
  Definition map_error_holds (M : Map) (err : map_error) : Prop :=
    match err with
    | mape_en_conflict e was now =>
        In (e, was) (map_ens M) /\ In (e, now) (map_ens M) /\ was <> now
    | mape_fk_conflict k was now =>
        In (k, was) (map_fks M) /\ In (k, now) (map_fks M) /\ was <> now
    | mape_att_conflict a was now =>
        In (a, was) (map_atts M) /\ In (a, now) (map_atts M) /\ was <> now
    | mape_en_image_not_target e e2 =>
        In (e, e2) (map_ens M) /\ ~ In e2 (sch_ens (map_dst M))
    | mape_en_not_source e =>
        has_key (map_ens M) e /\ ~ In e (sch_ens (map_src M))
    | mape_fk_not_source k =>
        has_key (map_fks M) k /\ no_key (sch_fks (map_src M)) k
    | mape_fk_no_source_image k s1 =>
        has_key (map_fks M) k
        /\ (exists t1, maps_to (sch_fks (map_src M)) k (s1, t1))
        /\ no_key (map_ens M) s1
    | mape_fk_start k given expected =>
        (exists path, In (k, (given, path)) (map_fks M))
        /\ (exists s1 t1, maps_to (sch_fks (map_src M)) k (s1, t1)
                          /\ maps_to (map_ens M) s1 expected)
        /\ given <> expected
    | mape_fk_path k w r =>
        exists st path,
          In (k, (st, path)) (map_fks M)
          /\ first_fault obj_test (dst_decls M) [] [(fk_var, st)]
               (fk_path_term path (t_var fk_var)) w r
    | mape_fk_no_target_image k t1 =>
        has_key (map_fks M) k
        /\ (exists s1, maps_to (sch_fks (map_src M)) k (s1, t1))
        /\ no_key (map_ens M) t1
    | mape_fk_end k got want =>
        (exists st path, In (k, (st, path)) (map_fks M)
                         /\ fk_img_has_sort M st path got)
        /\ (exists s1 t1, maps_to (sch_fks (map_src M)) k (s1, t1)
                          /\ maps_to (map_ens M) t1 want)
        /\ got <> s_en want
    | mape_att_not_source a =>
        has_key (map_atts M) a /\ no_key (sch_atts (map_src M)) a
    | mape_att_no_entity_image a en =>
        has_key (map_atts M) a
        /\ (exists ty, maps_to (sch_atts (map_src M)) a (en, ty))
        /\ no_key (map_ens M) en
    | mape_att_var_entity a given expected =>
        (exists i, In (a, i) (map_atts M) /\ ai_en i = given)
        /\ (exists en ty, maps_to (sch_atts (map_src M)) a (en, ty)
                          /\ maps_to (map_ens M) en expected)
        /\ given <> expected
    | mape_att_type_not_in_target a ty =>
        has_key (map_atts M) a
        /\ (exists en, maps_to (sch_atts (map_src M)) a (en, ty))
        /\ ~ sig_has_sort (ts_sig (sch_ts (map_dst M))) ty
    | mape_att_term a w r =>
        exists i,
          In (a, i) (map_atts M)
          /\ first_fault obj_test (dst_decls M) [] [(ai_var i, ai_en i)]
               (ai_term i) w r
    | mape_att_sort a got want =>
        (exists i, In (a, i) (map_atts M) /\ att_img_has_sort M i got)
        /\ (exists en, maps_to (sch_atts (map_src M)) a (en, want))
        /\ got <> s_ty want
    | mape_en_missing e =>
        In e (sch_ens (map_src M)) /\ no_key (map_ens M) e
    | mape_att_missing a =>
        has_key (sch_atts (map_src M)) a /\ no_key (map_atts M) a
    | mape_fk_missing k =>
        has_key (sch_fks (map_src M)) k /\ no_key (map_fks M) k
    end.

  (* ---------------------------------------------------------------- *)
  (* The check. It needs to compare variables, types, symbols, source  *)
  (* and target entities, foreign keys and attributes, and external    *)
  (* values (to tell two attribute images apart), and the passed-in    *)
  (* test of external values; nothing else. Every loop goes down a     *)
  (* list or a term once, so it always ends.                           *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* Are two resolved images the same?  Entities by equality on En2,
     foreign-key images by start entity and path, attribute images by
     variable, entity and term. CQL's toMapSafely compares the raw
     literal entries instead (Pair<String,String>, and for attributes
     Triple<String, String, RawTerm>); raw-only differences are
     base-mapping-read's. *)
  Definition en_img_eqb (x y : En2) : bool :=
    if En2_eq_dec x y then true else false.

  Definition fk_img_eqb (p q : En2 * list Fk2) : bool :=
    if En2_eq_dec (fst p) (fst q) then
      (if list_eq_dec Fk2_eq_dec (snd p) (snd q) then true else false)
    else false.

  Definition att_img_eqb (i j : img) : bool :=
    if V_eq_dec (ai_var i) (ai_var j) then
      (if En2_eq_dec (ai_en i) (ai_en j) then
         term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
           empty_eq_dec empty_eq_dec Obj_eq_dec (ai_term i) (ai_term j)
       else false)
    else false.

  (* The sort check of a term over the target schema.  CQL: dst.type. *)
  Definition dst_type (M : Map) (ctxe : list (V * En2)) (t : tm)
    : type_result V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj Cls :=
    term_type obj_test (dst_decls M) [] ctxe
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      empty_eq_dec empty_eq_dec t.

  (* Step 2 for one entity entry: the image, then the key. *)
  Definition check_en_entry (M : Map) (p : En1 * En2) : option map_error :=
    let (e, e2) := p in
    if mem_dec En2_eq_dec e2 (sch_ens (map_dst M)) then
      if mem_dec En1_eq_dec e (sch_ens (map_src M)) then None
      else Some (mape_en_not_source e)
    else Some (mape_en_image_not_target e e2).

  (* Step 3 for one foreign-key entry (k, (st, path)). *)
  Definition check_fk_entry (M : Map) (p : Fk1 * (En2 * list Fk2))
    : option map_error :=
    match p with
    | (k, (st, path)) =>
        match assoc_lookup Fk1_eq_dec k (sch_fks (map_src M)) with
        | None => Some (mape_fk_not_source k)
        | Some (s1, t1) =>
            match map_en_img En1_eq_dec M s1 with
            | None => Some (mape_fk_no_source_image k s1)
            | Some e2s =>
                if En2_eq_dec st e2s then
                  match dst_type M [(fk_var, st)]
                          (fk_path_term path (t_var fk_var)) with
                  | type_bad w r => Some (mape_fk_path k w r)
                  | type_ok s =>
                      match map_en_img En1_eq_dec M t1 with
                      | None => Some (mape_fk_no_target_image k t1)
                      | Some e2t =>
                          if sort_eqb Ty_eq_dec En2_eq_dec s (s_en e2t)
                          then None
                          else Some (mape_fk_end k s e2t)
                      end
                  end
                else Some (mape_fk_start k st e2s)
            end
        end
    end.

  (* Step 4 for one attribute entry (a, i). *)
  Definition check_att_entry (M : Map) (p : Att1 * img) : option map_error :=
    let (a, i) := p in
    match assoc_lookup Att1_eq_dec a (sch_atts (map_src M)) with
    | None => Some (mape_att_not_source a)
    | Some (en, ty) =>
        match map_en_img En1_eq_dec M en with
        | None => Some (mape_att_no_entity_image a en)
        | Some e2 =>
            if En2_eq_dec (ai_en i) e2 then
              if mem_dec Ty_eq_dec ty (sig_sorts (ts_sig (sch_ts (map_dst M))))
              then
                match dst_type M [(ai_var i, ai_en i)] (ai_term i) with
                | type_bad w r => Some (mape_att_term a w r)
                | type_ok s =>
                    if sort_eqb Ty_eq_dec En2_eq_dec s (s_ty ty) then None
                    else Some (mape_att_sort a s ty)
                end
              else Some (mape_att_type_not_in_target a ty)
            else Some (mape_att_var_entity a (ai_en i) e2)
        end
    end.

  (* Step 5: a source entity, attribute or foreign key with no image. *)
  Definition check_en_has_image (M : Map) (e : En1) : option map_error :=
    match map_en_img En1_eq_dec M e with
    | None => Some (mape_en_missing e)
    | Some _ => None
    end.

  Definition check_att_has_image (M : Map) (p : Att1 * (En1 * Ty))
    : option map_error :=
    match map_att_img Att1_eq_dec M (fst p) with
    | None => Some (mape_att_missing (fst p))
    | Some _ => None
    end.

  Definition check_fk_has_image (M : Map) (p : Fk1 * (En1 * En1))
    : option map_error :=
    match map_fk_img Fk1_eq_dec M (fst p) with
    | None => Some (mape_fk_missing (fst p))
    | Some _ => None
    end.

  (* The check: steps 1 to 5. The first complaint is returned. *)
  Definition map_check (M : Map) : map_check_result :=
    match first_key_conflict En1_eq_dec en_img_eqb [] (map_ens M) with
    | Some (e, was, now) => map_bad (mape_en_conflict e was now)
    | None =>
    match first_key_conflict Fk1_eq_dec fk_img_eqb [] (map_fks M) with
    | Some (k, was, now) => map_bad (mape_fk_conflict k was now)
    | None =>
    match first_key_conflict Att1_eq_dec att_img_eqb [] (map_atts M) with
    | Some (a, was, now) => map_bad (mape_att_conflict a was now)
    | None =>
    match first_err_in (check_en_entry M) (map_ens M) with
    | Some err => map_bad err
    | None =>
    match first_err_in (check_fk_entry M) (map_fks M) with
    | Some err => map_bad err
    | None =>
    match first_err_in (check_att_entry M) (map_atts M) with
    | Some err => map_bad err
    | None =>
    match first_err_in (check_en_has_image M) (sch_ens (map_src M)) with
    | Some err => map_bad err
    | None =>
    match first_err_in (check_att_has_image M) (sch_atts (map_src M)) with
    | Some err => map_bad err
    | None =>
    match first_err_in (check_fk_has_image M) (sch_fks (map_src M)) with
    | Some err => map_bad err
    | None => map_ok
    end end end end end end end end end.

End BaseMappingCheck.

Arguments dst_decls {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} java_tys M.
Arguments fk_path_term {V Ty Sym Fk2 Att2 Obj} path arg.
Arguments fk_img_has_sort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var M st path s.
Arguments att_img_has_sort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test M i s.
Arguments fk_image_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var M k st path.
Arguments att_image_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test M a i.
Arguments map_wf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var M.
Arguments mape_en_conflict {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e was now.
Arguments mape_fk_conflict {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k was now.
Arguments mape_att_conflict {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a was now.
Arguments mape_en_image_not_target {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e e2.
Arguments mape_en_not_source {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e.
Arguments mape_fk_not_source {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k.
Arguments mape_fk_no_source_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k s1.
Arguments mape_fk_start {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k given expected.
Arguments mape_fk_path {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k w r.
Arguments mape_fk_no_target_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k t1.
Arguments mape_fk_end {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k got want.
Arguments mape_att_not_source {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a.
Arguments mape_att_no_entity_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a en.
Arguments mape_att_var_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a given expected.
Arguments mape_att_type_not_in_target {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a ty.
Arguments mape_att_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a w r.
Arguments mape_att_sort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a got want.
Arguments mape_en_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} e.
Arguments mape_att_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} a.
Arguments mape_fk_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} k.
Arguments map_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}.
Arguments map_bad {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} err.
Arguments map_error_holds {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var M err.
Arguments en_img_eqb {En2} En2_eq_dec x y.
Arguments fk_img_eqb {En2 Fk2} En2_eq_dec Fk2_eq_dec p q.
Arguments att_img_eqb {V Ty Sym En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec i j.
Arguments dst_type {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec M ctxe t.
Arguments check_en_entry {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  En1_eq_dec En2_eq_dec M p.
Arguments check_fk_entry {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec M p.
Arguments check_att_entry {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec M p.
Arguments check_en_has_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  En1_eq_dec M e.
Arguments check_att_has_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  Att1_eq_dec M p.
Arguments check_fk_has_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  Fk1_eq_dec M p.
Arguments map_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls}
  java_tys obj_test fk_var
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_mapping_check.v.             *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the mappings of the right shape. *)
Definition map_check_correct : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_check java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M = map_ok
    <-> map_wf java_tys obj_test fk_var M.

(* A complaint from the check is true of the mapping. *)
Definition map_check_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (err : map_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls),
    map_check java_tys obj_test fk_var V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M = map_bad err
    -> map_error_holds java_tys obj_test fk_var M err.

(* The name of the variable in which paths are typed does not matter. *)
Definition map_wf_fk_var_irrelevant : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (v1 v2 : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_wf java_tys obj_test v1 M <-> map_wf java_tys obj_test v2 M.
