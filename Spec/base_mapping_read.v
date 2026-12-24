(* Piece base-mapping-read: reading a mapping literal
     mapping M = literal: S -> T { entity A -> X  foreign_keys...
                                    attributes... }
   into the mapping record of base_mapping.v, as CQL's MapExpRaw
   constructor and MapExpRaw.eval0 do, with RawTerm.infer1x and
   RawTerm.infer_good for the attribute terms.
     1. The raw entries, before anything is resolved: an entity named
        twice with two different targets, a foreign key of one entity
        given two different paths, or an attribute of one entity given
        two different raw lambda terms (compared as written: variable,
        written entity, raw term), and the literal is refused ("Two
        distinct bindings for k: v and w"). Identical repeats are one.
     2. Each foreign key's path of names is walked in the target schema
        from the image of its entity; a name that is no target foreign
        key at that point refuses the literal ("No target foreign key o
        starting at s").
     3. Each attribute's term is read in its one variable, of the image
        entity, against the attribute's type, over the target schema's
        types, symbols, foreign keys and attributes, with external
        values parsed by a parser passed in (CQL: the SOURCE typeside's).
        It must have exactly one reading.
     4. The record so built is passed to the check of base_mapping_check.v.
   Not here: imports, options, the checks on the record (base-mapping-
   check), the source equations (base-mapping-eqs), the parser.*)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping.
From CqlCoq Require Spec.base_typeside_check Spec.base_schema_check
  Spec.base_mapping_check Spec.base_instance_read.

(* Coq warns that no "All" scheme is registered for a type nested in
   list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Answers that can fail.                                              *)
(* ------------------------------------------------------------------ *)

(* An answer a, or the reason e for refusing. *)
Inductive rres (E A : Type) : Type :=
| r_ok (a : A)
| r_err (e : E).

Arguments r_ok {E A} a.
Arguments r_err {E A} e.

(* ------------------------------------------------------------------ *)
(* Equality of the names CQL builds from names.                        *)
(* ------------------------------------------------------------------ *)

Section EqDec.

  Variable N : Type.
  Variable N_eq_dec : forall x y : N, {x = y} + {x <> y}.

  (* Foreign keys and attributes: CQL Fk.Fk(en, str), Att.Att(en, str). *)
  Definition name_pair_eq_dec (x y : N * N) : {x = y} + {x <> y}.
  Proof.
    destruct x as [a b], y as [a' b'].
    destruct (N_eq_dec a a') as [Ha|Ha]; [|right; congruence].
    destruct (N_eq_dec b b') as [Hb|Hb]; [|right; congruence].
    left; subst; reflexivity.
  Defined.

  (* Typeside symbols: CQL Sym.Sym(str, type), see base_sig.v. *)
  Definition csym_eq_dec (x y : cql_sym N N) : {x = y} + {x <> y}.
  Proof.
    destruct x as [a [d c]], y as [a' [d' c']].
    destruct (N_eq_dec a a') as [Ha|Ha]; [|right; congruence].
    destruct (list_eq_dec N_eq_dec d d') as [Hd|Hd]; [|right; congruence].
    destruct (N_eq_dec c c') as [Hc|Hc]; [|right; congruence].
    left; subst; reflexivity.
  Defined.

End EqDec.

Arguments name_pair_eq_dec {N} N_eq_dec x y.
Arguments csym_eq_dec {N} N_eq_dec x y.

(* ------------------------------------------------------------------ *)
(* Raw input: what the parser hands to the MapExpRaw constructor.      *)
(* ------------------------------------------------------------------ *)

Section Raw.

  (* Name: the identifiers of the text (CQL: String). *)
  Variable Name : Type.

  Local Abbreviation rw := (Spec.base_instance_read.raw Name).

  (* One attribute entry `a -> lambda x: en. t`, as CQL's
     Triple<String, String, RawTerm>:
       ra_var   the variable                         (CQL: first)
       ra_en    the entity written after `:`, if any (CQL: second, or null)
       ra_term  the raw term                         (CQL: third) *)
  Record raw_att : Type := Build_raw_att {
    ra_var  : Name;
    ra_en   : option Name;
    ra_term : rw
  }.

  (* One block `entity A -> X  foreign_keys f -> p...  attributes...`:
       rb_en    the source entity A
       rb_tgt   its target X
       rb_fks   each foreign key name with its path of names, in order
                (`identity` is the empty path)
       rb_atts  each attribute name with its entry, in order.
     A line `f g -> p` of several names is one entry per name. *)
  Record raw_block : Type := Build_raw_block {
    rb_en   : Name;
    rb_tgt  : Name;
    rb_fks  : list (Name * list Name);
    rb_atts : list (Name * raw_att)
  }.

  (* The term of the short form `a -> x.y`: the names applied to the
     variable v, first name innermost. CQL: RawTerm.fold(l, v). *)
  Definition fold_path (l : list Name) (v : Name) : rw :=
    fold_left (fun r o => Spec.base_instance_read.raw_app o [r]) l
              (Spec.base_instance_read.raw_app v []).

  (* The entry of the short form `a -> x.y`, on the variable v (CQL:
     "_x"): no entity written. *)
  Definition short_att (v : Name) (l : list Name) : raw_att :=
    Build_raw_att v None (fold_path l v).

  Variable Obj : Type.

  (* A mapping literal after parsing, its schemas already evaluated.
       rm_src     the source schema               (CQL: src.eval)
       rm_dst     the target schema               (CQL: dst.eval)
       rm_blocks  the entity blocks, in order     (CQL: list) *)
  Record raw_map : Type := Build_raw_map {
    rm_src    : schema Name Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj;
    rm_dst    : schema Name Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj;
    rm_blocks : list raw_block
  }.

  (* The raw entries, flattened as the MapExpRaw constructor does:
     (entity, target); ((entity, foreign key name), path);
     ((entity, attribute name), entry). *)
  Definition raw_ens (R : raw_map) : list (Name * Name) :=
    map (fun b => (rb_en b, rb_tgt b)) (rm_blocks R).

  Definition raw_fks (R : raw_map) : list ((Name * Name) * list Name) :=
    flat_map (fun b => map (fun p => ((rb_en b, fst p), snd p)) (rb_fks b))
             (rm_blocks R).

  Definition raw_atts (R : raw_map) : list ((Name * Name) * raw_att) :=
    flat_map (fun b => map (fun p => ((rb_en b, fst p), snd p)) (rb_atts b))
             (rm_blocks R).

  (* Each raw foreign-key entry with the target of its block, where its
     path starts: ((entity, foreign key name), start, path). *)
  Definition raw_fk_walks (R : raw_map)
    : list ((Name * Name) * Name * list Name) :=
    flat_map (fun b => map (fun p => ((rb_en b, fst p), rb_tgt b, snd p))
                           (rb_fks b))
             (rm_blocks R).

End Raw.

Arguments Build_raw_att {Name} _ _ _.
Arguments ra_var {Name} _.
Arguments ra_en {Name} _.
Arguments ra_term {Name} _.
Arguments Build_raw_block {Name} _ _ _ _.
Arguments rb_en {Name} _.
Arguments rb_tgt {Name} _.
Arguments rb_fks {Name} _.
Arguments rb_atts {Name} _.
Arguments fold_path {Name} _ _.
Arguments short_att {Name} _ _.
Arguments Build_raw_map {Name Obj} _ _ _.
Arguments rm_src {Name Obj} _.
Arguments rm_dst {Name Obj} _.
Arguments rm_blocks {Name Obj} _.
Arguments raw_ens {Name Obj} _.
Arguments raw_fks {Name Obj} _.
Arguments raw_atts {Name Obj} _.
Arguments raw_fk_walks {Name Obj} _.

(* ------------------------------------------------------------------ *)
(* Refusals.                                                           *)
(* ------------------------------------------------------------------ *)

Section Errors.

  Variables Name Obj : Type.

  Local Abbreviation rw  := (Spec.base_instance_read.raw Name).
  Local Abbreviation tm  :=
    (sch_term Name Name (cql_sym Name Name) (Name * Name) (Name * Name) Obj).
  Local Abbreviation srt := (sort Name Name).

  (* Why an attribute's term cannot be read (CQL: an exception from
     infer1x or infer_good). *)
  Inductive infer_error : Type :=
  | ie_annot_not_type (ann : Name)
      (* "Annotation ann is not a type" *)
  | ie_too_many_args (e : rw)
      (* "Wrong number of arguments to top-level application in e" *)
  | ie_parse_failed (ty text : Name)
      (* js.parse(ty, text) threw, for an annotated text@ty *)
  | ie_no_reading (e : rw) (exp : srt) (undefined : bool)
      (* "Cannot infer a well-sorted term for e", followed by
         "Undefined (or not java-parseable) symbol: h" exactly when
         undefined = true *)
  | ie_no_pair (e : rw) (exp : srt)
      (* "Cannot infer a well-sorted term for e" (no pair of readings) *)
  | ie_not_unique (e : rw) (cands : list (tm * tm)).
      (* "Cannot infer a unique well-sorted term for e", with the
         candidates *)

  (* Why a mapping literal cannot be read. *)
  Inductive read_error : Type :=
  | re_dup_en (en : Name) (was now : Name)
      (* "Two distinct bindings for en: now and was" *)
  | re_dup_fk (k : Name * Name) (was now : list Name)
      (* "Two distinct bindings for k: now and was" *)
  | re_dup_att (a : Name * Name) (was now : raw_att Name)
      (* "Two distinct bindings for a: now and was" *)
  | re_fk_path (k : Name * Name) (path : list Name) (o start : Name)
      (* "In foreign key mapping k -> path, No target foreign key o
         starting at start" *)
  | re_att_not_source (a : Name * Name)
      (* "in mapping for a, a is not a source attribute." *)
  | re_att_no_entity_image (a : Name * Name) (en : Name)
      (* "in mapping for a, no entity mapping for en, required for
         domain for a" *)
  | re_att_var_entity (a : Name * Name) (given expected : Name)
      (* "in mapping for a, the given source entity for the variable,
         given, is not expected as expected." *)
  | re_att_type_not_in_target (a : Name * Name) (ty : Name)
      (* "in mapping for a, type ty does not exist in target typeside." *)
  | re_att_term (a : Name * Name) (why : infer_error).
      (* "in mapping for a,..." from infer1x *)

End Errors.

Arguments ie_annot_not_type {Name Obj} _.
Arguments ie_too_many_args {Name Obj} _.
Arguments ie_parse_failed {Name Obj} _ _.
Arguments ie_no_reading {Name Obj} _ _ _.
Arguments ie_no_pair {Name Obj} _ _.
Arguments ie_not_unique {Name Obj} _ _.
Arguments re_dup_en {Name Obj} _ _ _.
Arguments re_dup_fk {Name Obj} _ _ _.
Arguments re_dup_att {Name Obj} _ _ _.
Arguments re_fk_path {Name Obj} _ _ _ _.
Arguments re_att_not_source {Name Obj} _.
Arguments re_att_no_entity_image {Name Obj} _ _.
Arguments re_att_var_entity {Name Obj} _ _ _.
Arguments re_att_type_not_in_target {Name Obj} _ _.
Arguments re_att_term {Name Obj} _ _.

(* ------------------------------------------------------------------ *)
(* Reading.                                                            *)
(* ------------------------------------------------------------------ *)

Section MappingRead.

  (* CQL reads a mapping literal with variables, types and entities all
     Strings, the names of the text; here all are Name. Foreign keys and
     attributes are CQL's Fk.Fk(en, str) and Att.Att(en, str): a pair
     (entity, name). Typeside symbols are CQL's Sym.Sym(str, type), as
     in base_sig.v. Obj, the external values, is LEFT OPEN, as in
     base_term.v. *)
  Variables Name Obj : Type.

  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* Reading text as an external value of a type, passed in. CQL:
     js.parse(ty, text) with js the SOURCE schema's typeside's. Some v:
     the value; None: parse throws (including when that typeside has no
     external types, or none for ty). *)
  Variable parse : Name -> Name -> option Obj.

  Local Abbreviation Sym := (cql_sym Name Name).
  Local Abbreviation FK  := (Name * Name)%type.
  Local Abbreviation SCH := (schema Name Name Name Sym FK FK Obj).
  Local Abbreviation tm  := (sch_term Name Name Sym FK FK Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw  := (Spec.base_instance_read.raw Name).
  Local Abbreviation RA  := (raw_att Name).
  Local Abbreviation RM  := (raw_map Name Obj).
  Local Abbreviation IE  := (infer_error Name Obj).
  Local Abbreviation RE  := (read_error Name Obj).
  Local Abbreviation MAP := (mapping Name Name Sym Name FK FK Name FK FK Obj).
  Local Abbreviation IMG := (att_image Name Name Name Sym FK FK Obj).

  (* A reading of a raw term: the term, the sort it gives the variable
     (if any), and its sort. CQL: the Triple (term, variable map, sort)
     of infer_good; the variable map has at most the one variable. *)
  Local Abbreviation rdg := (tm * option srt * srt)%type.

  Local Abbreviation FK_eq_dec := (name_pair_eq_dec Name_eq_dec).
  Local Abbreviation Sym_eq_dec := (csym_eq_dec Name_eq_dec).

  Definition rg_tm  (y : rdg) : tm := fst (fst y).
  Definition rg_asn (y : rdg) : option srt := snd (fst y).
  Definition rg_srt (y : rdg) : srt := snd y.

  (* ---------------------------------------------------------------- *)
  (* Equalities.                                                       *)
  (* ---------------------------------------------------------------- *)

  Definition name_eqb (x y : Name) : bool :=
    if Name_eq_dec x y then true else false.

  (* CQL: Chc.equals. *)
  Definition srt_eqb (s1 s2 : srt) : bool :=
    match s1, s2 with
    | s_ty a, s_ty b => name_eqb a b
    | s_en a, s_en b => name_eqb a b
    | _, _ => false
    end.

  Definition osrt_eqb (a b : option srt) : bool :=
    match a, b with
    | None, None => true
    | Some s, Some s' => srt_eqb s s'
    | _, _ => false
    end.

  Definition tm_eqb (t u : tm) : bool :=
    term_eqb Name_eq_dec Name_eq_dec Sym_eq_dec FK_eq_dec FK_eq_dec
             Spec.base_typeside_check.empty_eq_dec
             Spec.base_typeside_check.empty_eq_dec Obj_eq_dec t u.

  (* CQL: the readings are kept in a set. *)
  Definition rdg_eqb (y z : rdg) : bool :=
    tm_eqb (rg_tm y) (rg_tm z) && osrt_eqb (rg_asn y) (rg_asn z)
    && srt_eqb (rg_srt y) (rg_srt z).

  Definition tm_pair_eqb (p q : tm * tm) : bool :=
    tm_eqb (fst p) (fst q) && tm_eqb (snd p) (snd q).

  Definition names_eqb (l l' : list Name) : bool :=
    if list_eq_dec Name_eq_dec l l' then true else false.

  Definition oname_eqb (a b : option Name) : bool :=
    match a, b with
    | None, None => true
    | Some x, Some y => name_eqb x y
    | _, _ => false
    end.

  (* CQL: Triple.equals with RawTerm.equals, so by what is written. *)
  Definition ra_eqb (x y : RA) : bool :=
    name_eqb (ra_var x) (ra_var y) && oname_eqb (ra_en x) (ra_en y)
    && Spec.base_instance_read.raw_eqb Name_eq_dec (ra_term x) (ra_term y).

  Definition name_pair_eqb (p q : Name * Name) : bool :=
    if FK_eq_dec p q then true else false.

  (* The head name of a raw term (for head@ann: the text). CQL: e.head. *)
  Definition rhead (e : rw) : Name :=
    match e with
    | Spec.base_instance_read.raw_app h _ => h
    | Spec.base_instance_read.raw_ann h _ => h
    end.

  (* ---------------------------------------------------------------- *)
  (* Reading one attribute's term (CQL: infer_good with one variable    *)
  (* and always an expected sort).                                      *)
  (* ---------------------------------------------------------------- *)

  Section Infer.

    (* The target schema (its collage: CQL dcol), the variable, and the
       target entity it ranges over (CQL: map0 = {var: inRight(img)}). *)
    Variable Dst : SCH.
    Variable var : Name.
    Variable img : Name.

    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Dst))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Dst))).
    Local Abbreviation ens  := (sch_ens Dst).
    Local Abbreviation fks  := (sch_fks Dst).
    Local Abbreviation atts := (sch_atts Dst).

    (* Does a sort given to the variable agree with the context?
       CQL: Util.agreeOnOverlap(ret2, vars). *)
    Definition agree (a : option srt) : bool :=
      match a with
      | None => true
      | Some s => srt_eqb s (s_en img)
      end.

    (* Do two sorts given to the variable agree?
       CQL: Util.agreeOnOverlap on two one-variable maps. *)
    Definition agree2 (a b : option srt) : bool :=
      match a, b with
      | Some s, Some s' => srt_eqb s s'
      | _, _ => true
      end.

    (* The sorts the argument readings give the variable, put together
       in order; None when one disagrees with those before it or with
       the context (CQL: `continue outer`). *)
    Definition merge_asn (outs : list rdg) : option (option srt) :=
      fold_left
        (fun acc y =>
           match acc with
           | None => None
           | Some r =>
               if agree2 (rg_asn y) r && agree (rg_asn y) then
                 Some (match rg_asn y with Some s => Some s | None => r end)
               else None
           end)
        outs (Some None).

    (* An argument whose head is the variable gives it the argument's
       type, if it has no sort yet (CQL: the second loop over the
       arguments of a symbol; a variable already given a sort keeps it). *)
    Definition mark_heads (r : option srt) (args : list rw) (dom : list Name)
      : option srt :=
      fold_left
        (fun r p =>
           match r with
           | Some _ => r
           | None => if Name_eq_dec (rhead (fst p)) var
                     then Some (s_ty (snd p)) else None
           end)
        (combine args dom) r.

    (* The argument x of a foreign key or attribute whose argument sort
       is want: when x's head is the variable, the variable gets want,
       and a reading that gave it another sort is passed over (None). *)
    Definition head_asn (x : rw) (a : option srt) (want : srt)
      : option (option srt) :=
      if Name_eq_dec (rhead x) var then
        match a with
        | Some s => if srt_eqb s want then Some a else None
        | None => Some (Some want)
        end
      else Some a.

    (* Every way to extend a list of argument readings by one reading of
       the next argument, of sort ty. *)
    Definition extend (l : list (list rdg)) (ty : Name) (z : list rdg)
      : list (list rdg) :=
      flat_map
        (fun old =>
           map (fun y => old ++ [y])
               (filter (fun y => srt_eqb (rg_srt y) (s_ty ty)) z))
        l.

    (* The readings of a symbol ss: dom -> cod applied to args, from the
       combinations of argument readings outs. *)
    Definition sym_readings (ss : Sym) (dom : list Name) (cod : Name)
        (args : list rw) (exp : srt) (outs : list (list rdg)) : list rdg :=
      flat_map
        (fun o =>
           match merge_asn o with
           | None => []
           | Some r0 =>
               let r2 := mark_heads r0 args dom in
               if srt_eqb exp (s_ty cod) && agree r2
               then [(t_sym ss (map rg_tm o), r2, s_ty cod)] else []
           end)
        outs.

    (* The readings of a foreign key k: src -> tgt applied to x, from
       the readings z of x. *)
    Definition fk_readings (k : FK) (src tgt : Name) (x : rw) (exp : srt)
        (z : list rdg) : list rdg :=
      flat_map
        (fun y =>
           match head_asn x (rg_asn y) (s_en src) with
           | None => []
           | Some r2 =>
               if srt_eqb exp (s_en tgt) && srt_eqb (rg_srt y) (s_en src)
                  && agree r2
               then [(t_fk k (rg_tm y), r2, s_en tgt)] else []
           end)
        z.

    (* The readings of an attribute k: src -> ty applied to x. *)
    Definition att_readings (k : FK) (src ty : Name) (x : rw) (exp : srt)
        (z : list rdg) : list rdg :=
      flat_map
        (fun y =>
           match head_asn x (rg_asn y) (s_en src) with
           | None => []
           | Some r2 =>
               if srt_eqb exp (s_ty ty) && srt_eqb (rg_srt y) (s_en src)
                  && agree r2
               then [(t_att k (rg_tm y), r2, s_ty ty)] else []
           end)
        z.

    (* The external values the text h can be read as, as the bare-name
       fallback of infer_good: for each type equal to the expected sort,
       parse; a failure is passed over. *)
    Definition prim_readings (h : Name) (exp : srt) : list rdg :=
      flat_map
        (fun ty =>
           if srt_eqb exp (s_ty ty) then
             match parse ty h with
             | Some v => [(t_obj v ty, None, s_ty ty)]
             | None => []
             end
           else [])
        tys.

    (* All readings of e with expected sort exp, without repeats, or the
       reason it cannot be read. In CQL's order: the variable, else the
       typeside symbols named h; then for each target entity the foreign
       key and the attribute named h of it, applied to one argument; an
       annotated term is only an external value; a bare name other than
       the variable with no reading so far falls back to an external
       value of the expected type. Every argument is read whether or not
       the sort will match, so its refusals count. *)
    Fixpoint infer (e : rw) (exp : srt) {struct e} : rres IE (list rdg) :=
      match e with
      | Spec.base_instance_read.raw_ann h a =>
          if mem_dec Name_eq_dec a tys then
            match parse a h with
            | None => r_err (ie_parse_failed a h)
            | Some v =>
                r_ok (if srt_eqb exp (s_ty a) then [(t_obj v a, None, s_ty a)]
                      else [])
            end
          else r_err (ie_annot_not_type a)
      | Spec.base_instance_read.raw_app h args =>
          let is_var :=
            if Name_eq_dec h var then
              match args with [] => true | _ => false end
            else false in
          (* 1. the variable, else the typeside symbols named h *)
          let sym_res : rres IE (list rdg) :=
            if is_var then
              r_ok (if srt_eqb exp (s_en img)
                    then [(t_var var, Some exp, exp)] else [])
            else
            (fix over_syms (ents : list (Sym * (list Name * Name)))
               : rres IE (list rdg) :=
               match ents with
               | [] => r_ok []
               | (ss, (dom, cod)) :: ents' =>
                   if Name_eq_dec (fst ss) h then
                     match
                       (fix go (i : nat) (xs : list rw) (l : list (list rdg))
                          {struct xs} : rres IE (list (list rdg)) :=
                          match xs with
                          | [] => r_ok l
                          | x :: xs' =>
                              match nth_error dom i with
                              | None => r_err (ie_too_many_args e)
                              | Some ty =>
                                  match infer x (s_ty ty) with
                                  | r_err why => r_err why
                                  | r_ok z => go (Datatypes.S i) xs' (extend l ty z)
                                  end
                              end
                          end) 0 args [[]]
                     with
                     | r_err why => r_err why
                     | r_ok outs =>
                         match over_syms ents' with
                         | r_err why => r_err why
                         | r_ok rest =>
                             r_ok (sym_readings ss dom cod args exp outs ++ rest)
                         end
                     end
                   else over_syms ents'
               end) (Spec.base_instance_read.first_entries Sym_eq_dec syms) in
          (* 2. for each target entity: the foreign key, then the
                attribute, named h of that entity, on one argument *)
          let fa_res : rres IE (list rdg) :=
            match args with
            | [x] =>
                (fix over_ens (es : list Name) : rres IE (list rdg) :=
                   match es with
                   | [] => r_ok []
                   | en :: es' =>
                       let fk_res :=
                         match assoc_lookup FK_eq_dec (en, h) fks with
                         | Some (src, tgt) =>
                             match infer x (s_en src) with
                             | r_err why => r_err why
                             | r_ok z => r_ok (fk_readings (en, h) src tgt x exp z)
                             end
                         | None => r_ok []
                         end in
                       match fk_res with
                       | r_err why => r_err why
                       | r_ok fcs =>
                           let att_res :=
                             match assoc_lookup FK_eq_dec (en, h) atts with
                             | Some (src, ty) =>
                                 match infer x (s_en src) with
                                 | r_err why => r_err why
                                 | r_ok z =>
                                     r_ok (att_readings (en, h) src ty x exp z)
                                 end
                             | None => r_ok []
                             end in
                           match att_res with
                           | r_err why => r_err why
                           | r_ok acs =>
                               match over_ens es' with
                               | r_err why => r_err why
                               | r_ok rest => r_ok (fcs ++ acs ++ rest)
                               end
                           end
                       end
                   end) ens
            | _ => r_ok []
            end in
          match sym_res with
          | r_err why => r_err why
          | r_ok scs =>
              match fa_res with
              | r_err why => r_err why
              | r_ok facs =>
                  (* 3. a bare name, not the variable, with no reading so
                        far: an external value of the expected type *)
                  let pcs :=
                    match args with
                    | [] =>
                        if Name_eq_dec h var then []
                        else match scs ++ facs with
                             | [] => prim_readings h exp
                             | _ => []
                             end
                    | _ => []
                    end in
                  r_ok (Spec.base_instance_read.dedup rdg_eqb (scs ++ facs ++ pcs))
              end
          end
      end.

    (* ---------------------------------------------------------------- *)
    (* The one term (CQL: infer1x with f = null, so both sides are the  *)
    (* same term).                                                      *)
    (* ---------------------------------------------------------------- *)

    (* Is h the name of a symbol, foreign key or attribute of the target
       collage?  CQL: isSymbolAll (the collage has no generators and no
       labelled nulls). *)
    Definition is_symbol_all (h : Name) : bool :=
      existsb (fun en => name_eqb (fst (fst en)) h) syms
      || existsb (fun en => name_eqb (snd (fst en)) h) fks
      || existsb (fun en => name_eqb (snd (fst en)) h) atts.

    (* Is the line "Undefined (or not java-parseable) symbol" added? *)
    Definition undefined_head (e : rw) : bool :=
      match e with
      | Spec.base_instance_read.raw_ann _ _ => false
      | Spec.base_instance_read.raw_app h _ =>
          negb (name_eqb h var) && negb (is_symbol_all h)
      end.

    (* The pairs (p, q) of readings that agree with each other and with
       the context, both of the expected sort, as (term of p, term of q),
       without repeats. CQL: the loop over lhs x rhs, with rhs = lhs; the
       map u always has exactly the one variable. *)
    Definition pairs (exp : srt) (ls : list rdg) : list (tm * tm) :=
      Spec.base_instance_read.dedup tm_pair_eqb
        (flat_map
           (fun p =>
              flat_map
                (fun q =>
                   if agree2 (rg_asn p) (rg_asn q) && agree (rg_asn p)
                      && agree (rg_asn q) && srt_eqb (rg_srt p) (rg_srt q)
                      && srt_eqb (rg_srt p) exp && srt_eqb (rg_srt q) exp
                   then [(rg_tm p, rg_tm q)] else [])
                ls)
           ls).

    (* The term of an attribute, of sort exp: the one pair's left term. *)
    Definition infer_att (e : rw) (exp : srt) : rres IE tm :=
      match infer e exp with
      | r_err why => r_err why
      | r_ok [] => r_err (ie_no_reading e exp (undefined_head e))
      | r_ok ls =>
          match pairs exp ls with
          | [] => r_err (ie_no_pair e exp)
          | [(t, _)] => r_ok t
          | ps => r_err (ie_not_unique e ps)
          end
      end.

  End Infer.

  (* ---------------------------------------------------------------- *)
  (* Reading the literal (CQL: the MapExpRaw constructor, then eval0   *)
  (* up to the Mapping constructor).                                   *)
  (* ---------------------------------------------------------------- *)

  (* 1. Two different raw values for one key, in CQL's order: entities,
        then foreign keys, then attributes. CQL: Util.toMapSafely on
        this.ens, this.fks, this.atts. *)
  Definition dup_check (R : RM) : option RE :=
    match Spec.base_schema_check.first_key_conflict Name_eq_dec name_eqb []
            (raw_ens R) with
    | Some (k, was, now) => Some (re_dup_en k was now)
    | None =>
    match Spec.base_schema_check.first_key_conflict FK_eq_dec names_eqb []
            (raw_fks R) with
    | Some (k, was, now) => Some (re_dup_fk k was now)
    | None =>
    match Spec.base_schema_check.first_key_conflict FK_eq_dec ra_eqb []
            (raw_atts R) with
    | Some (k, was, now) => Some (re_dup_att k was now)
    | None => None
    end end end.

  (* 2. The path of names from entity s in the target schema: the
        foreign keys, or (o, s') when o is no target foreign key at s'. *)
  Fixpoint walk (Dst : SCH) (s : Name) (path : list Name)
    : rres (Name * Name) (list FK) :=
    match path with
    | [] => r_ok []
    | o :: path' =>
        match assoc_lookup FK_eq_dec (s, o) (sch_fks Dst) with
        | None => r_err (o, s)
        | Some (_, tgt) =>
            match walk Dst tgt path' with
            | r_err why => r_err why
            | r_ok ks => r_ok ((s, o) :: ks)
            end
        end
    end.

  Definition fk_walk_eqb (p q : FK * Name * list Name) : bool :=
    match p, q with
    | (k, s, l), (k', s', l') =>
        name_pair_eqb k k' && name_eqb s s' && names_eqb l l'
    end.

  Fixpoint read_fks (Dst : SCH) (l : list (FK * Name * list Name))
    : rres RE (list (FK * (Name * list FK))) :=
    match l with
    | [] => r_ok []
    | (k, st, path) :: l' =>
        match walk Dst st path with
        | r_err (o, s) => r_err (re_fk_path k path o s)
        | r_ok ks =>
            match read_fks Dst l' with
            | r_err why => r_err why
            | r_ok rest => r_ok ((k, (st, ks)) :: rest)
            end
        end
    end.

  (* 3. One attribute entry, in eval0's order: a source attribute; the
        image of its entity; the written entity, if any, is that image;
        its type is a target type; the term. *)
  Definition read_att (Src Dst : SCH) (ens : list (Name * Name))
      (p : FK * RA) : rres RE (FK * IMG) :=
    let (k, ra) := p in
    match assoc_lookup FK_eq_dec k (sch_atts Src) with
    | None => r_err (re_att_not_source k)
    | Some (en, ty) =>
        match assoc_lookup Name_eq_dec en ens with
        | None => r_err (re_att_no_entity_image k en)
        | Some e2 =>
            let rest :=
              if mem_dec Name_eq_dec ty (sig_sorts (ts_sig (sch_ts Dst))) then
                match infer_att Dst (ra_var ra) e2 (ra_term ra) (s_ty ty) with
                | r_err why => r_err (re_att_term k why)
                | r_ok t => r_ok (k, Build_att_image (ra_var ra) e2 t)
                end
              else r_err (re_att_type_not_in_target k ty) in
            match ra_en ra with
            | Some y => if Name_eq_dec y e2 then rest
                        else r_err (re_att_var_entity k y e2)
            | None => rest
            end
        end
    end.

  Fixpoint read_atts (Src Dst : SCH) (ens : list (Name * Name))
      (l : list (FK * RA)) : rres RE (list (FK * IMG)) :=
    match l with
    | [] => r_ok []
    | p :: l' =>
        match read_att Src Dst ens p with
        | r_err why => r_err why
        | r_ok q =>
            match read_atts Src Dst ens l' with
            | r_err why => r_err why
            | r_ok rest => r_ok (q :: rest)
            end
        end
    end.

  Definition att_entry_eqb (p q : FK * RA) : bool :=
    name_pair_eqb (fst p) (fst q) && ra_eqb (snd p) (snd q).

  (* The literal: the duplicate check, then the foreign keys, then the
     attributes, each set of raw entries without its identical repeats. *)
  Definition read_mapping (R : RM) : rres RE MAP :=
    match dup_check R with
    | Some why => r_err why
    | None =>
        let ens := Spec.base_instance_read.dedup name_pair_eqb (raw_ens R) in
        match read_fks (rm_dst R)
                (Spec.base_instance_read.dedup fk_walk_eqb (raw_fk_walks R)) with
        | r_err why => r_err why
        | r_ok fks =>
            match read_atts (rm_src R) (rm_dst R) ens
                    (Spec.base_instance_read.dedup att_entry_eqb (raw_atts R)) with
            | r_err why => r_err why
            | r_ok atts => r_ok (Build_mapping (rm_src R) (rm_dst R) ens fks atts)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Read, then check (CQL: eval0, then the Mapping constructor's      *)
  (* validate).                                                        *)
  (* ---------------------------------------------------------------- *)

  Section Check.

    (* As in base_mapping_check.v: the external types of the TARGET
       typeside, the test of a value against its class, and the name of
       the variable a foreign key's path is typed in. *)
    Variable Cls : Type.
    Variable java_tys : list (Name * Cls).
    Variable obj_test : Cls -> Obj -> obj_verdict.
    Variable fk_var : Name.

    Inductive verdict : Type :=
    | v_ok (M : MAP)
    | v_read (why : RE)
    | v_check (why : Spec.base_mapping_check.map_error
                       Name Name Sym Name FK FK Name FK FK Obj Cls).

    Definition read_check_mapping (R : RM) : verdict :=
      match read_mapping R with
      | r_err why => v_read why
      | r_ok M =>
          match Spec.base_mapping_check.map_check java_tys obj_test fk_var
                  Name_eq_dec Name_eq_dec Sym_eq_dec Name_eq_dec FK_eq_dec
                  FK_eq_dec Name_eq_dec FK_eq_dec FK_eq_dec Obj_eq_dec M with
          | Spec.base_mapping_check.map_ok => v_ok M
          | Spec.base_mapping_check.map_bad why => v_check why
          end
      end.

  End Check.

End MappingRead.


Arguments rg_tm {Name Obj} y.
Arguments rg_asn {Name Obj} y.
Arguments rg_srt {Name Obj} y.
Arguments v_ok {Name Obj Cls} M.
Arguments v_read {Name Obj Cls} why.
Arguments v_check {Name Obj Cls} why.

(* ------------------------------------------------------------------ *)
(* What a reading is, stated without computing.                        *)
(* ------------------------------------------------------------------ *)

Section Spec.

  Variables Name Obj : Type.
  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable parse : Name -> Name -> option Obj.

  Local Abbreviation Sym := (cql_sym Name Name).
  Local Abbreviation FK  := (Name * Name)%type.
  Local Abbreviation SCH := (schema Name Name Name Sym FK FK Obj).
  Local Abbreviation tm  := (sch_term Name Name Sym FK FK Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw  := (Spec.base_instance_read.raw Name).
  Local Abbreviation RM  := (raw_map Name Obj).
  Local Abbreviation IE  := (infer_error Name Obj).
  Local Abbreviation RE  := (read_error Name Obj).
  Local Abbreviation rdg := (tm * option srt * srt)%type.

  (* "e' is e or a subterm of e". *)
  Inductive occurs : rw -> rw -> Prop :=
  | oc_here (e : rw) : occurs e e
  | oc_arg (e' : rw) (h : Name) (args : list rw) (x : rw) :
      In x args -> occurs e' x ->
      occurs e' (Spec.base_instance_read.raw_app h args).

  (* The path names, walked from s in the target schema, are the foreign
     keys ks. *)
  Inductive walks (Dst : SCH) : Name -> list Name -> list FK -> Prop :=
  | wk_nil (s : Name) : walks Dst s [] []
  | wk_cons (s o src tgt : Name) (names : list Name) (ks : list FK) :
      maps_to (sch_fks Dst) (s, o) (src, tgt) ->
      walks Dst tgt names ks ->
      walks Dst s (o :: names) ((s, o) :: ks).

  (* The path names, walked from s, reach a name o that is no target
     foreign key at s'. *)
  Inductive walk_stops (Dst : SCH) : Name -> list Name -> Name -> Name -> Prop :=
  | ws_here (s o : Name) (names : list Name) :
      no_key (sch_fks Dst) (s, o) ->
      walk_stops Dst s (o :: names) o s
  | ws_next (s o' src tgt : Name) (names : list Name) (o s' : Name) :
      maps_to (sch_fks Dst) (s, o') (src, tgt) ->
      walk_stops Dst tgt names o s' ->
      walk_stops Dst s (o' :: names) o s'.

  Section SpecInfer.

    Variable Dst : SCH.
    Variable var : Name.
    Variable img : Name.

    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Dst))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Dst))).
    Local Abbreviation ens  := (sch_ens Dst).
    Local Abbreviation fks  := (sch_fks Dst).
    Local Abbreviation atts := (sch_atts Dst).

    (* "a sort a gives the variable agrees with the context". *)
    Definition agrees (a : option srt) : Prop :=
      a = None \/ a = Some (s_en img).

    (* "(t, a, s) is a reading of e with expected sort exp": t is the
       term, a the sort it gives the variable, if any, s its sort. *)
    Inductive reading : rw -> srt -> tm -> option srt -> srt -> Prop :=
    | rg_var (exp : srt) :
        exp = s_en img ->
        reading (Spec.base_instance_read.raw_app var []) exp
                (t_var var) (Some exp) exp
    | rg_ann (h a : Name) (exp : srt) (v : Obj) :
        In a tys -> parse a h = Some v -> exp = s_ty a ->
        reading (Spec.base_instance_read.raw_ann h a) exp
                (t_obj v a) None (s_ty a)
    | rg_sym (h : Name) (args : list rw) (exp : srt)
        (ss : Sym) (dom : list Name) (cod : Name) (outs : list rdg)
        (r0 r2 : option srt) :
        ~ (h = var /\ args = []) ->
        maps_to syms ss (dom, cod) -> fst ss = h ->
        args_reading args dom outs ->
        merge_asn Name Obj Name_eq_dec img outs = Some r0 ->
        mark_heads Name Name_eq_dec var r0 args dom = r2 ->
        exp = s_ty cod -> agrees r2 ->
        reading (Spec.base_instance_read.raw_app h args) exp
                (t_sym ss (map rg_tm outs)) r2 (s_ty cod)
    | rg_fk (h : Name) (x : rw) (exp : srt) (en src tgt : Name)
        (t : tm) (a r2 : option srt) :
        In en ens -> maps_to fks (en, h) (src, tgt) ->
        reading x (s_en src) t a (s_en src) ->
        head_asn Name Name_eq_dec var x a (s_en src) = Some r2 ->
        exp = s_en tgt -> agrees r2 ->
        reading (Spec.base_instance_read.raw_app h [x]) exp
                (t_fk (en, h) t) r2 (s_en tgt)
    | rg_att (h : Name) (x : rw) (exp : srt) (en src ty : Name)
        (t : tm) (a r2 : option srt) :
        In en ens -> maps_to atts (en, h) (src, ty) ->
        reading x (s_en src) t a (s_en src) ->
        head_asn Name Name_eq_dec var x a (s_en src) = Some r2 ->
        exp = s_ty ty -> agrees r2 ->
        reading (Spec.base_instance_read.raw_app h [x]) exp
                (t_att (en, h) t) r2 (s_ty ty)
    | rg_prim (h ty : Name) (exp : srt) (v : Obj) :
        h <> var ->
        (forall ss dom cod, maps_to syms ss (dom, cod) -> fst ss = h ->
                            exp <> s_ty cod) ->
        In ty tys -> exp = s_ty ty -> parse ty h = Some v ->
        reading (Spec.base_instance_read.raw_app h []) exp
                (t_obj v ty) None (s_ty ty)
    (* The arguments, read in order against the argument types; fewer
       arguments than argument types is allowed, more is not. *)
    with args_reading : list rw -> list Name -> list rdg -> Prop :=
    | ar_nil (dom : list Name) : args_reading [] dom []
    | ar_cons (x : rw) (xs : list rw) (ty : Name) (dom : list Name)
        (t : tm) (a : option srt) (outs : list rdg) :
        reading x (s_ty ty) t a (s_ty ty) ->
        args_reading xs dom outs ->
        args_reading (x :: xs) (ty :: dom) ((t, a, s_ty ty) :: outs).

    (* "t is the only term of a reading of e of sort exp that agrees with
       the context". *)
    Definition unique_term (e : rw) (exp : srt) (t : tm) : Prop :=
      (exists a, reading e exp t a exp /\ agrees a) /\
      forall t' a', reading e exp t' a' exp -> agrees a' -> t' = t.

    (* "h names a symbol, foreign key or attribute of the target". *)
    Definition symbol_named (h : Name) : Prop :=
      (exists ss d, In (ss, d) syms /\ fst ss = h) \/
      (exists en d, In ((en, h), d) fks) \/
      (exists en d, In ((en, h), d) atts).

    (* What each refusal of the term of e, of sort exp, says. *)
    Definition infer_error_holds (e : rw) (exp : srt) (why : IE) : Prop :=
      match why with
      | ie_annot_not_type a =>
          (exists h, occurs (Spec.base_instance_read.raw_ann h a) e) /\
          ~ In a tys
      | ie_too_many_args e' =>
          occurs e' e /\
          exists h args ss dom cod,
            e' = Spec.base_instance_read.raw_app h args /\
            maps_to syms ss (dom, cod) /\ fst ss = h /\
            length dom < length args
      | ie_parse_failed ty text =>
          occurs (Spec.base_instance_read.raw_ann text ty) e /\
          In ty tys /\ parse ty text = None
      | ie_no_reading e' exp' undef =>
          e' = e /\ exp' = exp /\
          (forall t a s, ~ reading e exp t a s) /\
          (undef = true <->
             exists h args, e = Spec.base_instance_read.raw_app h args /\
                            h <> var /\ ~ symbol_named h)
      | ie_no_pair e' exp' =>
          e' = e /\ exp' = exp /\
          (exists t a s, reading e exp t a s) /\
          (forall t a s, reading e exp t a s -> ~ (agrees a /\ s = exp))
      | ie_not_unique e' ps =>
          e' = e /\
          exists t1 a1 t2 a2,
            reading e exp t1 a1 exp /\ agrees a1 /\
            reading e exp t2 a2 exp /\ agrees a2 /\ t1 <> t2
      end.

  End SpecInfer.

  (* "Two different raw values share a key": an entity with two targets,
     a foreign key of an entity with two paths, or an attribute of an
     entity with two different raw entries. *)
  Definition raw_conflict (R : RM) : Prop :=
    (exists k v v', In (k, v) (raw_ens R) /\ In (k, v') (raw_ens R) /\ v <> v')
    \/ (exists k v v', In (k, v) (raw_fks R) /\ In (k, v') (raw_fks R) /\ v <> v')
    \/ (exists k v v', In (k, v) (raw_atts R) /\ In (k, v') (raw_atts R) /\ v <> v').

  (* What each refusal of the literal says. *)
  Definition read_error_holds (R : RM) (why : RE) : Prop :=
    match why with
    | re_dup_en k was now =>
        In (k, was) (raw_ens R) /\ In (k, now) (raw_ens R) /\ was <> now
    | re_dup_fk k was now =>
        In (k, was) (raw_fks R) /\ In (k, now) (raw_fks R) /\ was <> now
    | re_dup_att k was now =>
        In (k, was) (raw_atts R) /\ In (k, now) (raw_atts R) /\ was <> now
    | re_fk_path k path o s =>
        exists st, In (k, st, path) (raw_fk_walks R) /\
                   walk_stops (rm_dst R) st path o s
    | re_att_not_source k =>
        has_key (raw_atts R) k /\ no_key (sch_atts (rm_src R)) k
    | re_att_no_entity_image k en =>
        exists ty, has_key (raw_atts R) k /\
                   maps_to (sch_atts (rm_src R)) k (en, ty) /\
                   no_key (raw_ens R) en
    | re_att_var_entity k y e2 =>
        exists ra en ty, In (k, ra) (raw_atts R) /\
                         maps_to (sch_atts (rm_src R)) k (en, ty) /\
                         maps_to (raw_ens R) en e2 /\
                         ra_en ra = Some y /\ y <> e2
    | re_att_type_not_in_target k ty =>
        exists en, has_key (raw_atts R) k /\
                   maps_to (sch_atts (rm_src R)) k (en, ty) /\
                   has_key (raw_ens R) en /\
                   ~ In ty (sig_sorts (ts_sig (sch_ts (rm_dst R))))
    | re_att_term k w =>
        exists ra en ty e2, In (k, ra) (raw_atts R) /\
                            maps_to (sch_atts (rm_src R)) k (en, ty) /\
                            maps_to (raw_ens R) en e2 /\
                            infer_error_holds (rm_dst R) (ra_var ra) e2
                              (ra_term ra) (s_ty ty) w
    end.

End Spec.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_mapping_read.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* One term: when infer answers, its answer lists exactly the readings,
   each once. *)
Definition infer_correct : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (Dst : schema Name Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj)
         (var img : Name) (e : Spec.base_instance_read.raw Name)
         (exp : sort Name Name)
         (cs : list (sch_term Name Name (cql_sym Name Name) (Name * Name)
                              (Name * Name) Obj
                     * option (sort Name Name) * sort Name Name)),
    infer Name Obj Name_eq_dec Obj_eq_dec parse Dst var img e exp = r_ok cs ->
    NoDup cs /\
    forall t a s,
      In (t, a, s) cs <->
      reading Name Obj Name_eq_dec parse Dst var img e exp t a s.

(* The attribute's term: when the readings can be computed, the term is
   t exactly when t is the only term read, in a way that agrees with the
   context, at the expected sort. *)
Definition infer_att_correct : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (Dst : schema Name Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj)
         (var img : Name) (e : Spec.base_instance_read.raw Name)
         (exp : sort Name Name)
         (cs : list (sch_term Name Name (cql_sym Name Name) (Name * Name)
                              (Name * Name) Obj
                     * option (sort Name Name) * sort Name Name))
         (t : sch_term Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj),
    infer Name Obj Name_eq_dec Obj_eq_dec parse Dst var img e exp = r_ok cs ->
    (infer_att Name Obj Name_eq_dec Obj_eq_dec parse Dst var img e exp = r_ok t
     <-> unique_term Name Obj Name_eq_dec parse Dst var img e exp t).

(* A refusal of an attribute's term is true of it. *)
Definition infer_att_error_true : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (Dst : schema Name Name Name (cql_sym Name Name) (Name * Name)
                       (Name * Name) Obj)
         (var img : Name) (e : Spec.base_instance_read.raw Name)
         (exp : sort Name Name) (why : infer_error Name Obj),
    infer_att Name Obj Name_eq_dec Obj_eq_dec parse Dst var img e exp = r_err why ->
    infer_error_holds Name Obj Name_eq_dec parse Dst var img e exp why.

(* The raw duplicate check refuses exactly when two different raw values
   share a key. *)
Definition dup_check_correct : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (R : raw_map Name Obj),
    (exists why, dup_check Name Obj Name_eq_dec R = Some why) <->
    raw_conflict Name Obj R.

(* A refusal of the literal is true of it. *)
Definition read_error_true : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (R : raw_map Name Obj) (why : read_error Name Obj),
    read_mapping Name Obj Name_eq_dec Obj_eq_dec parse R = r_err why ->
    read_error_holds Name Obj Name_eq_dec parse R why.

(* A literal read gives the record of its raw entries: the same schemas;
   no two different raw values for one key; each key once; the entity
   images exactly the raw entity entries; every raw foreign-key entry in
   the record, and every record foreign key from a raw entry, its path
   walked from its block's target; every raw attribute entry in the
   record, and every record attribute from a raw entry, with its
   variable, the target of its source entity, and the only term of its
   raw term. No raw entry is dropped. *)
Definition read_ok_correct : Prop :=
  forall (Name Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (R : raw_map Name Obj)
         (M : mapping Name Name (cql_sym Name Name) Name (Name * Name)
                      (Name * Name) Name (Name * Name) (Name * Name) Obj),
    read_mapping Name Obj Name_eq_dec Obj_eq_dec parse R = r_ok M ->
    map_src M = rm_src R /\ map_dst M = rm_dst R /\
    ~ raw_conflict Name Obj R /\
    NoDup (map fst (map_ens M)) /\
    NoDup (map fst (map_fks M)) /\
    NoDup (map fst (map_atts M)) /\
    (forall e e2, In (e, e2) (map_ens M) <-> In (e, e2) (raw_ens R)) /\
    (forall k st ks,
       In (k, (st, ks)) (map_fks M) <->
       exists path, In (k, st, path) (raw_fk_walks R) /\
                    walks Name Obj (rm_dst R) st path ks) /\
    (forall k i,
       In (k, i) (map_atts M) <->
       exists ra en ty,
         In (k, ra) (raw_atts R) /\
         maps_to (sch_atts (rm_src R)) k (en, ty) /\
         maps_to (raw_ens R) en (ai_en i) /\
         ai_var i = ra_var ra /\
         (forall y, ra_en ra = Some y -> y = ai_en i) /\
         In ty (sig_sorts (ts_sig (sch_ts (rm_dst R)))) /\
         unique_term Name Obj Name_eq_dec parse (rm_dst R) (ra_var ra)
           (ai_en i) (ra_term ra) (s_ty ty) (ai_term i)) /\
    (forall k st path,
       In (k, st, path) (raw_fk_walks R) ->
       exists ks, In (k, (st, ks)) (map_fks M) /\
                  walks Name Obj (rm_dst R) st path ks) /\
    (forall k ra,
       In (k, ra) (raw_atts R) -> has_key (map_atts M) k).

(* Read, then check: read_check_mapping answers v_ok M exactly when the
   literal is read as M and M passes the record check of
   base_mapping_check.v (map_wf). The source equations are not checked
   here (base_mapping_eqs.v), so v_ok M is not CQL's full acceptance of
   the literal. *)
Definition read_check_correct : Prop :=
  forall (Name Obj Cls : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (parse : Name -> Name -> option Obj)
         (java_tys : list (Name * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : Name) (R : raw_map Name Obj)
         (M : mapping Name Name (cql_sym Name Name) Name (Name * Name)
                      (Name * Name) Name (Name * Name) (Name * Name) Obj),
    read_check_mapping Name Obj Name_eq_dec Obj_eq_dec parse Cls java_tys
      obj_test fk_var R = v_ok M
    <->
    read_mapping Name Obj Name_eq_dec Obj_eq_dec parse R = r_ok M /\
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.
