(* Piece rel-eds-read: reading a constraints literal
     literal: S { imports...  forall... where... -> exists [unique]... where... }
   into the constraints structure of rel_sigma_eds.v, or refusing it, as
   CQL does in the EdExpRaw constructor, EdsExpRaw.eval0, EdExpRaw.eval,
   EdExpRaw.eval1 and RawTerm.infer1x / infer_good:
     0. (EdExpRaw constructor, run by the parser) in each constraint, a
        forall variable written twice with two different sorts, or an
        exists variable written twice with two different sorts, is
        refused ("Two distinct bindings for v: s and s'"). The two lists
        are checked apart, never together.
     1. The EDs of the imports come first, then each constraint of the
        literal, in written order.
     2. One constraint (EdExpRaw.eval):
        a. each forall variable gets its sort: an entity of the schema
           (tested first), else a type, else refused ("The sort for v,
           namely s, is not declared as an entity");
        b. each forall-where equation (repeats of one raw equation
           removed) is read against the forall variables;
        c. the forall and exists variables are sorted again, in one list
           (forall first), and a variable written in both takes its
           exists sort (a later Map.put wins);
        d. each exists-where equation is read against that context;
        e. the exists variables of the ED are those not also forall
           variables;
        f. the ED is built (ED constructor): `exists unique` with no
           exists variable left is refused (Util.anomaly).
     3. An equation is read by infer1x with the variables as context and
        no expected sort: every reading of each side (as a variable, a
        typeside symbol, a foreign key or attribute of some entity, an
        annotated external value, or, for a bare name with nothing else
        to read it as, an external value of the expected type), with the
        sorts each reading forces on the variables; the left side is
        read with no expected sort, and when it has exactly one reading
        its sort is the expected sort of the right side; the equation is
        the one pair of readings of one sort that agree with each other
        and with the context. None ("Cannot infer a well-sorted term")
        or several ("Cannot infer a unique well-sorted term"), and the
        literal is refused.
     4. The list is passed to the Constraints constructor without its
        ED.validate (Spec.rel_sigma_eds.constraints_make: desugar).
   Not here: ED.validate (piece rel-eds-check); the option block of the
   literal (its keys and values, and their refusals); evaluating the
   schema expression and the import expressions (given here evaluated);
   the typing of the expression; the parser itself.*)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance_read
  Spec.rel_sigma_eds.

(* Coq warns that no "All" scheme is registered for a type nested in
   list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section EdsRead.

  (* As in base_instance_read.v: CQL reads a constraints literal with
     entities, types and variables all Strings, the names of the text;
     here all three are Name.
       Sym  typeside function symbols   (CQL: Sym, a name with a type)
       Fk   foreign keys                (CQL: Fk, an entity and a name)
       Att  attributes                  (CQL: Att, an entity and a name)
       Obj  external values. LEFT OPEN, as in base_term.v. *)
  Variables Name Sym Fk Att Obj : Type.

  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* Passed in, as in base_instance_read.v:
       sym_name s     the name of symbol s            (CQL: Sym.str)
       fk_key en n    the foreign key named n of en   (CQL: Fk.Fk(en, n))
       att_key en n   the attribute named n of en     (CQL: Att.Att(en, n))
       parse ty text  text read as a value of ty      (CQL: js.parse;
                      None: it throws)
     and, for the Constraints constructor (rel_sigma_eds.v):
       des0 v         the copy of an exists variable  (CQL: v + "_des_0") *)
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.
  Variable parse    : Name -> Name -> option Obj.
  Variable des0     : Name -> Name.

  Local Abbreviation SCH := (Spec.base_schema.schema Name Name Name Sym Fk Att Obj).
  Local Abbreviation stm := (Spec.base_schema.sch_term Name Name Sym Fk Att Obj).
  Local Abbreviation srt := (Spec.base_term_type.sort Name Name).
  Local Abbreviation rw  := (Spec.base_instance_read.raw Name).
  Local Abbreviation ED  := (Spec.rel_sigma_eds.ed Name Name Name Sym Fk Att Obj).
  Local Abbreviation CS  := (Spec.rel_sigma_eds.constraints Name Name Name Sym Fk Att Obj).
  Local Abbreviation SE  := (Spec.base_instance_read.side_error Name).
  Local Abbreviation RD  := Spec.base_instance_read.rd.

  Local Abbreviation mem x l := (Spec.base_term_type.mem_dec Name_eq_dec x l).
  Local Abbreviation srt_eqb := (Spec.base_instance_read.srt_eqb Name Name_eq_dec).
  Local Abbreviation exp_ok := (Spec.base_instance_read.exp_ok Name Name_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Raw input: what the parser hands to EdsExpRaw.eval0.              *)
  (* ---------------------------------------------------------------- *)

  (* One constraint, as parsed (CQL: EdExpRaw).
       red_as      `forall v: s...`, one entry per variable written,
                   in order, repeats kept.            CQL: As (a List)
       red_awh     the forall-where equations `l = r`. CQL: Awh
       red_es      `exists v: s...`, as red_as.      CQL: Es (a List)
       red_ewh     the exists-where equations.         CQL: Ewh
       red_unique  written `exists unique`.            CQL: isUnique
     A clause not written is [] (CQL: Util.newIfNull); with no `exists`
     clause red_unique is false. *)
  Record raw_ed : Type := Build_raw_ed {
    red_as     : list (Name * Name);
    red_awh    : list (rw * rw);
    red_es     : list (Name * Name);
    red_ewh    : list (rw * rw);
    red_unique : bool
  }.

  (* A constraints literal after parsing, with its schema and its
     imports already evaluated (CQL: schema.eval, k.eval for each
     import).
       reds_sch      the schema.
       reds_imports  the value of each import, one per distinct import
                     expression, in the order eval0 visits them.
       reds_eds      the constraints, in written order.  CQL: eds
     `empty: S` is a literal with no imports and no constraints. *)
  Record raw_eds : Type := Build_raw_eds {
    reds_sch     : SCH;
    reds_imports : list CS;
    reds_eds     : list raw_ed
  }.

  (* ---------------------------------------------------------------- *)
  (* Refusals.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Why one equation cannot be read (CQL: an exception from infer1x). *)
  Inductive eq_read_error : Type :=
  | ere_side (why : SE)
      (* an exception from infer_good: "Annotation... is not a type",
         "Wrong number of arguments to top-level application", or
         js.parse failing on an annotated text@ty *)
  | ere_no_lhs
      (* "Cannot infer a well-sorted term for" the left side *)
  | ere_no_rhs (exp : option srt)
      (* "Cannot infer a well-sorted term for" the right side *)
  | ere_no_pair
      (* "Cannot infer a well-sorted term for l = r" *)
  | ere_ambiguous (cands : list (stm * stm * srt)).
      (* "Cannot infer a unique well-sorted term for l = r", with the
         candidate pairs and their sort *)

  (* Why one constraint cannot be read (CQL: EdExpRaw.eval). *)
  Inductive ed_read_error : Type :=
  | ede_sort_undeclared (v s : Name)
      (* "The sort for v, namely s, is not declared as an entity" *)
  | ede_equation (l r : rw) (why : eq_read_error)
      (* an equation of the forall-where or exists-where part *)
  | ede_unique_no_exists.
      (* `exists unique` with no exists variable left (CQL:
         Util.anomaly in the ED constructor, "Anomaly: please report") *)

  (* Why a constraints literal is refused. *)
  Inductive eds_read_error : Type :=
  | edse_two_bindings (e : raw_ed) (v s_new s_old : Name)
      (* "Two distinct bindings for v: s_new and s_old", in the forall
         list or in the exists list of e (CQL: Util.toMapSafely in the
         EdExpRaw constructor) *)
  | edse_ed (e : raw_ed) (why : ed_read_error).

  (* ---------------------------------------------------------------- *)
  (* Step 0: two distinct bindings (CQL: Util.toMapSafely on As, on    *)
  (* Es).                                                              *)
  (* ---------------------------------------------------------------- *)

  (* The first entry (v, s_new) of l, in order, whose key already had a
     different value s_old in an earlier entry: Some (v, s_new, s_old);
     None when no key gets two different values. *)
  Fixpoint first_conflict (seen l : list (Name * Name))
    : option (Name * Name * Name) :=
    match l with
    | [] => None
    | (v, s) :: l' =>
        match Spec.base_term_type.assoc_lookup Name_eq_dec v seen with
        | Some s0 =>
            if Name_eq_dec s s0 then first_conflict seen l'
            else Some (v, s, s0)
        | None => first_conflict (seen ++ [(v, s)]) l'
        end
    end.

  (* The forall list is checked, then the exists list. *)
  Definition binding_conflict (e : raw_ed) : option (Name * Name * Name) :=
    match first_conflict [] (red_as e) with
    | Some c => Some c
    | None => first_conflict [] (red_es e)
    end.

  (* ---------------------------------------------------------------- *)
  (* Partial sort assignments to the variables of one context.         *)
  (* ---------------------------------------------------------------- *)

  (* A context: variable |-> sort, one entry per variable (CQL: the
     Map<String, Chc> As1 passed to infer1x). Its names are `names`.
     An assignment gives some of the context's variables a sort: the
     list holds, position by position along `names`, Some sort or None.
     CQL: a Map<String, Chc> whose keys are among the context's
     variables (infer1x checks this: "vars.containsAll"). *)
  Definition ea : Type := list (option srt).

  Section Asg.

    Variable names : list Name.

    (* No variable has a sort. CQL: new THashMap<>(). *)
    Definition ea_none : ea := map (fun _ => None) names.

    (* Only x has a sort, s. CQL: ret2.put(vv, s) on an empty map. *)
    Definition ea_single (x : Name) (s : srt) : ea :=
      map (fun y => if Name_eq_dec x y then Some s else None) names.

    (* The sort x has in a. CQL: ret2.get(x). *)
    Fixpoint ea_get_from (ns : list Name) (a : ea) (x : Name) : option srt :=
      match ns, a with
      | n :: ns', v :: a' => if Name_eq_dec x n then v else ea_get_from ns' a' x
      | _, _ => None
      end.

    Definition ea_get (a : ea) (x : Name) : option srt := ea_get_from names a x.

    (* Give x the sort s in a. CQL: ret2.put(x, s). *)
    Fixpoint ea_put_from (ns : list Name) (a : ea) (x : Name) (s : srt) : ea :=
      match ns, a with
      | n :: ns', v :: a' =>
          if Name_eq_dec x n then Some s :: a' else v :: ea_put_from ns' a' x s
      | _, _ => a
      end.

    Definition ea_put (a : ea) (x : Name) (s : srt) : ea := ea_put_from names a x s.

  End Asg.

  (* CQL Util.agreeOnOverlap: where both give a sort, the same sort. *)
  Fixpoint ea_agree (a b : ea) : bool :=
    match a, b with
    | x :: a', y :: b' =>
        match x, y with
        | Some s, Some t => if srt_eqb s t then ea_agree a' b' else false
        | _, _ => ea_agree a' b'
        end
    | _, _ => true
    end.

  (* CQL a.putAll(b): b's sorts, and a's where b has none. *)
  Fixpoint ea_put_all (a b : ea) : ea :=
    match a, b with
    | x :: a', y :: b' =>
        (match y with Some _ => y | None => x end) :: ea_put_all a' b'
    | _, _ => a
    end.

  (* Equality of assignments. CQL: Map.equals. *)
  Fixpoint ea_eqb (a b : ea) : bool :=
    match a, b with
    | [], [] => true
    | x :: a', y :: b' =>
        match x, y with
        | None, None => ea_eqb a' b'
        | Some s, Some t => if srt_eqb s t then ea_eqb a' b' else false
        | _, _ => false
        end
    | _, _ => false
    end.

  (* The names of a context, and the assignment it is (every variable
     its sort). CQL: vars = map0.keySet(); initial (map0 has no null
     value here). *)
  Definition ctx_names (ctx : list (Name * srt)) : list Name := map fst ctx.
  Definition ctx_asg (ctx : list (Name * srt)) : ea :=
    map (fun p => Some (snd p)) ctx.

  (* ---------------------------------------------------------------- *)
  (* Readings of one raw term (CQL: infer_good, over the collage of a  *)
  (* schema: no generators, no labelled nulls).                        *)
  (* ---------------------------------------------------------------- *)

  (* A reading: a term, the sorts it forces on variables, and its sort.
     CQL: Triple<Term, Map<String, Chc>, Chc>. *)
  Definition rdg : Type := (stm * ea * srt)%type.

  Definition stm_eqb (t u : stm) : bool :=
    Spec.base_term.term_eqb Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Spec.rel_sigma_eds.empty_set_eq_dec
      Spec.rel_sigma_eds.empty_set_eq_dec Obj_eq_dec t u.

  (* Equality of readings. CQL: Triple.equals; readings are kept in a
     THashSet. *)
  Definition rdg_eqb (x y : rdg) : bool :=
    match x, y with
    | (t, a, s), (t', a', s') => stm_eqb t t' && ea_eqb a a' && srt_eqb s s'
    end.

  (* RawTerm.head: the head of a raw term (for text@ty, the text). *)
  Definition raw_head (e : rw) : Name :=
    match e with
    | raw_app h _ => h
    | raw_ann h _ => h
    end.

  Section Side.

    Variable Sc : SCH.
    Variable ctx : list (Name * srt).

    Local Abbreviation names := (ctx_names ctx).
    Local Abbreviation init  := (ctx_asg ctx).
    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Sc))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
    Local Abbreviation ens  := (sch_ens Sc).
    Local Abbreviation fks  := (sch_fks Sc).
    Local Abbreviation atts := (sch_atts Sc).

    (* Every way to extend a list of argument readings by one reading of
       the next argument, of sort ty (RawTerm.java: `if
       (y.third.equals(Chc.inLeft(ty)))`). *)
    Definition ext_args (l : list (list rdg)) (ty : Name) (z : list rdg)
      : list (list rdg) :=
      flat_map
        (fun old =>
           map (fun y => old ++ [y])
               (filter (fun y => srt_eqb (snd y) (s_ty ty)) z))
        l.

    (* The argument readings' assignments put together, in order: each
       must agree with those before it and with the context, or the
       whole combination is dropped (`continue outer`). *)
    Fixpoint merge_args (acc : ea) (as_ : list ea) : option ea :=
      match as_ with
      | [] => Some acc
      | a :: as' =>
          if ea_agree a acc && ea_agree a init
          then merge_args (ea_put_all acc a) as'
          else None
      end.

    (* For each argument whose head is a variable with no sort yet in
       a, give it the argument type (an argument whose head has a sort
       already keeps it: the `continue` there goes to the next
       argument). *)
    Fixpoint arg_heads (args : list rw) (dom : list Name) (a : ea) : ea :=
      match args, dom with
      | x :: args', d :: dom' =>
          let v := raw_head x in
          let a' :=
            if mem v names then
              match ea_get names a v with
              | Some _ => a
              | None => ea_put names a v (s_ty d)
              end
            else a in
          arg_heads args' dom' a'
      | _, _ => a
      end.

    (* The readings of h(args) through symbol ss: dom -> cod, from the
       combinations of the arguments' readings. *)
    Definition sym_rdgs (exp : option srt) (args : list rw) (ss : Sym)
        (dom : list Name) (cod : Name) (l : list (list rdg)) : list rdg :=
      flat_map
        (fun outcome =>
           match merge_args (ea_none names) (map (fun y => snd (fst y)) outcome) with
           | None => []
           | Some a0 =>
               let a := arg_heads args dom a0 in
               if exp_ok exp (s_ty cod) && ea_agree a init
               then [(t_sym ss (map (fun y => fst (fst y)) outcome), a, s_ty cod)]
               else []
           end)
        l.

    (* For a foreign key or attribute applied to x, whose source entity
       is src: x's head, when a variable, must not have a sort other
       than src in the reading's assignment, and gets src when it has
       none. None: the reading is dropped (`continue`). *)
    Definition head_asg (x : rw) (src : Name) (a : ea) : option ea :=
      let v := raw_head x in
      if mem v names then
        match ea_get names a v with
        | Some s' => if srt_eqb s' (s_en src) then Some a else None
        | None => Some (ea_put names a v (s_en src))
        end
      else Some a.

    (* The readings of k(x), k a foreign key or attribute with source
       entity src and result sort res, built by mk, from the readings z
       of x. *)
    Definition unary_rdgs (exp : option srt) (x : rw) (src : Name) (res : srt)
        (mk : stm -> stm) (z : list rdg) : list rdg :=
      flat_map
        (fun y =>
           match y with
           | (t, a, s) =>
               match head_asg x src a with
               | None => []
               | Some a' =>
                   if exp_ok exp res && srt_eqb (s_en src) s && ea_agree a' init
                   then [(mk t, a', res)] else []
               end
           end)
        z.

    (* The external values the bare text h can be read as (the last
       branch of infer_good): for each type equal to the expected sort,
       parse; a failure is passed over. *)
    Definition prim_rdgs (h : Name) (exp : option srt) : list rdg :=
      flat_map
        (fun ty =>
           match exp with
           | Some s' =>
               if srt_eqb s' (s_ty ty) then
                 match parse ty h with
                 | Some v => [(t_obj v ty, ea_none names, s_ty ty)]
                 | None => []
                 end
               else []
           | None => []
           end)
        tys.

    (* The readings of a variable h (the first branch of infer_good).
       With an expected sort: h of that sort, if the context agrees.
       Without: h of each entity the context agrees with, and h of every
       type (CQL adds the type readings without the agreement test;
       infer1x drops the ones the context disagrees with). *)
    Definition var_rdgs (h : Name) (exp : option srt) : list rdg :=
      match exp with
      | Some s =>
          if ea_agree (ea_single names h s) init
          then [(t_var h, ea_single names h s, s)] else []
      | None =>
          flat_map (fun en =>
                      if ea_agree (ea_single names h (s_en en)) init
                      then [(t_var h, ea_single names h (s_en en), s_en en)]
                      else []) ens
          ++ map (fun ty => (t_var h, ea_single names h (s_ty ty), s_ty ty)) tys
      end.

    (* All readings of e with expected sort exp, without repeats, or the
       reason it cannot be read. In CQL's order: the annotation test;
       a variable; else each typeside symbol named h; then for each
       entity the foreign key and the attribute named h on one argument;
       an annotated term as an external value (parse failure refuses);
       a bare name, not a variable, with no reading so far, as an
       external value of the expected type. *)
    Fixpoint read_rdgs (e : rw) (exp : option srt) {struct e}
      : RD SE (list rdg) :=
      match e with
      | raw_ann h a =>
          if mem a tys then
            match parse a h with
            | None => rd_err (se_parse_failed a h)
            | Some v =>
                rd_ok (if exp_ok exp (s_ty a)
                       then [(t_obj v a, ea_none names, s_ty a)] else [])
            end
          else rd_err (se_annot_not_type a)
      | raw_app h args =>
          let is_var :=
            mem h names && match args with [] => true | _ => false end in
          (* 1. a variable *)
          let vcs := if is_var then var_rdgs h exp else [] in
          (* 2. typeside symbols named h, when not a variable *)
          let sym_res :=
            if is_var then rd_ok [] else
            (fix over_syms (ents : list (Sym * (list Name * Name)))
               : RD SE (list rdg) :=
               match ents with
               | [] => rd_ok []
               | (ss, (dom, cod)) :: ents' =>
                   if Name_eq_dec (sym_name ss) h then
                     match
                       (fix go (i : nat) (xs : list rw) (l : list (list rdg))
                          {struct xs} : RD SE (list (list rdg)) :=
                          match xs with
                          | [] => rd_ok l
                          | x :: xs' =>
                              match nth_error dom i with
                              | None => rd_err (se_too_many_args e)
                              | Some ty =>
                                  match read_rdgs x (Some (s_ty ty)) with
                                  | rd_err why => rd_err why
                                  | rd_ok z =>
                                      go (Datatypes.S i) xs' (ext_args l ty z)
                                  end
                              end
                          end) 0 args [[]]
                     with
                     | rd_err why => rd_err why
                     | rd_ok outs =>
                         match over_syms ents' with
                         | rd_err why => rd_err why
                         | rd_ok rest =>
                             rd_ok (sym_rdgs exp args ss dom cod outs ++ rest)
                         end
                     end
                   else over_syms ents'
               end) (Spec.base_instance_read.first_entries Sym_eq_dec syms) in
          (* 3. for each entity: the foreign key, then the attribute,
                named h of that entity, on one argument *)
          let fa_res :=
            match args with
            | [x] =>
                (fix over_ens (es : list Name) : RD SE (list rdg) :=
                   match es with
                   | [] => rd_ok []
                   | en :: es' =>
                       let fk_res :=
                         match Spec.base_term_type.assoc_lookup Fk_eq_dec
                                 (fk_key en h) fks with
                         | Some (src, tgt) =>
                             match read_rdgs x (Some (s_en src)) with
                             | rd_err why => rd_err why
                             | rd_ok z =>
                                 rd_ok (unary_rdgs exp x src (s_en tgt)
                                          (t_fk (fk_key en h)) z)
                             end
                         | None => rd_ok []
                         end in
                       match fk_res with
                       | rd_err why => rd_err why
                       | rd_ok fcs =>
                           let att_res :=
                             match Spec.base_term_type.assoc_lookup Att_eq_dec
                                     (att_key en h) atts with
                             | Some (src, ty) =>
                                 match read_rdgs x (Some (s_en src)) with
                                 | rd_err why => rd_err why
                                 | rd_ok z =>
                                     rd_ok (unary_rdgs exp x src (s_ty ty)
                                              (t_att (att_key en h)) z)
                                 end
                             | None => rd_ok []
                             end in
                           match att_res with
                           | rd_err why => rd_err why
                           | rd_ok acs =>
                               match over_ens es' with
                               | rd_err why => rd_err why
                               | rd_ok rest => rd_ok (fcs ++ acs ++ rest)
                               end
                           end
                       end
                   end) ens
            | _ => rd_ok []
            end in
          match sym_res with
          | rd_err why => rd_err why
          | rd_ok scs =>
              match fa_res with
              | rd_err why => rd_err why
              | rd_ok facs =>
                  (* 4. the external-value fallback *)
                  let pcs :=
                    match args with
                    | [] =>
                        if mem h names then []
                        else match vcs ++ scs ++ facs with
                             | [] => prim_rdgs h exp
                             | _ => []
                             end
                    | _ => []
                    end in
                  rd_ok (Spec.base_instance_read.dedup rdg_eqb
                           (vcs ++ scs ++ facs ++ pcs))
              end
          end
      end.

    (* ---------------------------------------------------------------- *)
    (* One equation (CQL: infer1x with the context, no expected sort).   *)
    (* ---------------------------------------------------------------- *)

    (* The expected sort of the right side: the sort of the left side's
       reading when there is exactly one. *)
    Definition lhs_sort (ls : list rdg) : option srt :=
      match ls with
      | [(_, _, s)] => Some s
      | _ => None
      end.

    Definition pair_eqb (p q : stm * stm * srt) : bool :=
      match p, q with
      | (a, b, s), (a', b', s') => stm_eqb a a' && stm_eqb b b' && srt_eqb s s'
      end.

    (* The pairs (left reading, right reading) whose assignments agree
       with each other and with the context, of one sort that meets the
       expected sort, without repeats. (CQL's assignment of a pair,
       u = p ∪ q ∪ initial, is then always the whole context, so a pair
       is told apart by its two terms and its sort.) *)
    Definition rdg_pairs (exp : option srt) (ls rs : list rdg)
      : list (stm * stm * srt) :=
      Spec.base_instance_read.dedup pair_eqb
        (flat_map
           (fun p =>
              flat_map
                (fun q =>
                   match p, q with
                   | (tl, al, sl), (tr, ar, sr) =>
                       if ea_agree al ar && ea_agree al init && ea_agree ar init
                          && srt_eqb sl sr && exp_ok exp sl
                       then [(tl, tr, sl)] else []
                   end)
                rs)
           ls).

    Definition read_eq_ctx (l r : rw) : RD eq_read_error (stm * stm) :=
      match read_rdgs l None with
      | rd_err why => rd_err (ere_side why)
      | rd_ok [] => rd_err ere_no_lhs
      | rd_ok ls =>
          let exp := lhs_sort ls in
          match read_rdgs r exp with
          | rd_err why => rd_err (ere_side why)
          | rd_ok [] => rd_err (ere_no_rhs exp)
          | rd_ok rs =>
              match rdg_pairs exp ls rs with
              | [] => rd_err ere_no_pair
              | [(a, b, _)] => rd_ok (a, b)
              | ps => rd_err (ere_ambiguous ps)
              end
          end
      end.

    (* The equations, in order (repeats of one raw equation removed, as
       CQL's set of raw pairs does); the first that cannot be read
       refuses the constraint. *)
    Fixpoint read_eqs_ctx (es : list (rw * rw)) : RD ed_read_error (list (stm * stm)) :=
      match es with
      | [] => rd_ok []
      | (l, r) :: es' =>
          match read_eq_ctx l r with
          | rd_err why => rd_err (ede_equation l r why)
          | rd_ok p =>
              match read_eqs_ctx es' with
              | rd_err why => rd_err why
              | rd_ok rest => rd_ok (p :: rest)
              end
          end
      end.

  End Side.

  (* ---------------------------------------------------------------- *)
  (* One constraint (CQL: EdExpRaw.eval and eval1).                    *)
  (* ---------------------------------------------------------------- *)

  (* The sort of a declared variable: an entity of the schema (tested
     first), else a type of the typeside, else None. *)
  Definition decl_sort (Sc : SCH) (s : Name) : option srt :=
    if mem s (sch_ens Sc) then Some (s_en s)
    else if mem s (sig_sorts (ts_sig (sch_ts Sc))) then Some (s_ty s)
    else None.

  (* Each declaration with its sort, in order; the first whose sort is
     neither refuses the constraint. *)
  Fixpoint sort_vars (Sc : SCH) (l : list (Name * Name))
    : RD ed_read_error (list (Name * srt)) :=
    match l with
    | [] => rd_ok []
    | (v, s) :: l' =>
        match decl_sort Sc s with
        | None => rd_err (ede_sort_undeclared v s)
        | Some vs =>
            match sort_vars Sc l' with
            | rd_err why => rd_err why
            | rd_ok r => rd_ok ((v, vs) :: r)
            end
        end
    end.

  (* The map the declarations make when put one after another into a
     map, a later put of a key winning: one entry per variable.
     CQL: As0.put / As1.put in eval1. *)
  Definition ctx_of (l : list (Name * srt)) : list (Name * srt) :=
    Spec.rel_sigma_eds.dedup_keys Name_eq_dec (rev l).

  Definition raw_eq_dedup (es : list (rw * rw)) : list (rw * rw) :=
    Spec.base_instance_read.dedup
      (Spec.base_instance_read.raw_pair_eqb Name Name_eq_dec) es.

  (* The forall context of e (CQL: x.first, As0 of eval1(sch, As, Awh)). *)
  Definition forall_ctx (Sc : SCH) (e : raw_ed)
    : RD ed_read_error (list (Name * srt)) :=
    match sort_vars Sc (red_as e) with
    | rd_err why => rd_err why
    | rd_ok l => rd_ok (ctx_of l)
    end.

  (* The context of the exists-where part (CQL: y.first before the
     removal, As0 of eval1(sch, Util.append(As, Es), Ewh)). *)
  Definition back_ctx (Sc : SCH) (e : raw_ed)
    : RD ed_read_error (list (Name * srt)) :=
    match sort_vars Sc (red_as e ++ red_es e) with
    | rd_err why => rd_err why
    | rd_ok l => rd_ok (ctx_of l)
    end.

  (* The exists variables of the ED: the entries of the back context
     whose variable is not a forall variable. CQL: y.first.remove(k)
     for each key k of x.first. *)
  Definition exists_part (fa back : list (Name * srt)) : list (Name * srt) :=
    filter (fun p => negb (mem (fst p) (ctx_names fa))) back.

  Definition read_ed (Sc : SCH) (e : raw_ed) : RD ed_read_error ED :=
    match forall_ctx Sc e with
    | rd_err why => rd_err why
    | rd_ok fa =>
        match read_eqs_ctx Sc fa (raw_eq_dedup (red_awh e)) with
        | rd_err why => rd_err why
        | rd_ok awh =>
            match back_ctx Sc e with
            | rd_err why => rd_err why
            | rd_ok back =>
                match read_eqs_ctx Sc back (raw_eq_dedup (red_ewh e)) with
                | rd_err why => rd_err why
                | rd_ok ewh =>
                    match Spec.rel_sigma_eds.ed_make Name_eq_dec Name_eq_dec
                            Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                            fa (exists_part fa back) awh ewh (red_unique e) with
                    | edm_ok x => rd_ok x
                    | edm_unique_no_exists => rd_err ede_unique_no_exists
                    end
                end
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The literal (CQL: the EdExpRaw constructors, then EdsExpRaw.eval0 *)
  (* up to the Constraints constructor, without ED.validate).          *)
  (* ---------------------------------------------------------------- *)

  (* Step 0 over every constraint, in written order. *)
  Fixpoint check_bindings (es : list raw_ed) : option eds_read_error :=
    match es with
    | [] => None
    | e :: es' =>
        match binding_conflict e with
        | Some (v, s1, s0) => Some (edse_two_bindings e v s1 s0)
        | None => check_bindings es'
        end
    end.

  (* Each constraint read, in written order; the first that cannot be
     read refuses the literal. *)
  Fixpoint read_ed_list (Sc : SCH) (es : list raw_ed) : RD eds_read_error (list ED) :=
    match es with
    | [] => rd_ok []
    | e :: es' =>
        match read_ed Sc e with
        | rd_err why => rd_err (edse_ed e why)
        | rd_ok x =>
            match read_ed_list Sc es' with
            | rd_err why => rd_err why
            | rd_ok rest => rd_ok (x :: rest)
            end
        end
    end.

  (* The EDs of the imports, in order. CQL: l.addAll(v.eds). *)
  Definition import_eds (R : raw_eds) : list ED :=
    flat_map (fun C => Spec.rel_sigma_eds.cs_eds C) (reds_imports R).

  Definition read_eds (R : raw_eds) : RD eds_read_error CS :=
    match check_bindings (reds_eds R) with
    | Some why => rd_err why
    | None =>
        match read_ed_list (reds_sch R) (reds_eds R) with
        | rd_err why => rd_err why
        | rd_ok xs =>
            rd_ok (Spec.rel_sigma_eds.constraints_make Name_eq_dec Name_eq_dec
                     Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0
                     (reds_sch R) (import_eds R ++ xs))
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* What a reading is, stated without computing.                      *)
  (* ---------------------------------------------------------------- *)

  Section Spec.

    Variable Sc : SCH.
    Variable ctx : list (Name * srt).

    Local Abbreviation names := (ctx_names ctx).
    Local Abbreviation init  := (ctx_asg ctx).
    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Sc))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
    Local Abbreviation ens  := (sch_ens Sc).
    Local Abbreviation fks  := (sch_fks Sc).
    Local Abbreviation atts := (sch_atts Sc).

    (* A reading of the bare name h as a symbol with no arguments, of
       type ty (what blocks the external-value fallback). *)
    Definition bare_sym (h ty : Name) : Prop :=
      exists ss dom,
        Spec.base_term_type.maps_to syms ss (dom, ty) /\ sym_name ss = h.

    (* "t is a reading of e with expected sort exp; it forces the
       assignment a and has sort s". *)
    Inductive reading : rw -> option srt -> stm -> ea -> srt -> Prop :=
    | rg_var_exp (h : Name) (s : srt) :
        In h names ->
        ea_agree (ea_single names h s) init = true ->
        reading (raw_app h []) (Some s) (t_var h) (ea_single names h s) s
    | rg_var_en (h en : Name) :
        In h names -> In en ens ->
        ea_agree (ea_single names h (s_en en)) init = true ->
        reading (raw_app h []) None (t_var h) (ea_single names h (s_en en)) (s_en en)
    | rg_var_ty (h ty : Name) :
        In h names -> In ty tys ->
        reading (raw_app h []) None (t_var h) (ea_single names h (s_ty ty)) (s_ty ty)
    | rg_sym (h : Name) (args : list rw) (exp : option srt)
        (ss : Sym) (dom : list Name) (cod : Name)
        (ts : list stm) (as_ : list ea) (a0 : ea) :
        ~ (In h names /\ args = []) ->
        Spec.base_term_type.maps_to syms ss (dom, cod) -> sym_name ss = h ->
        args_reading args dom ts as_ ->
        merge_args ctx (ea_none names) as_ = Some a0 ->
        exp_ok exp (s_ty cod) = true ->
        ea_agree (arg_heads ctx args dom a0) init = true ->
        reading (raw_app h args) exp (t_sym ss ts) (arg_heads ctx args dom a0) (s_ty cod)
    | rg_fk (h : Name) (x : rw) (exp : option srt)
        (en src tgt : Name) (t : stm) (a a' : ea) :
        In en ens ->
        Spec.base_term_type.maps_to fks (fk_key en h) (src, tgt) ->
        reading x (Some (s_en src)) t a (s_en src) ->
        head_asg ctx x src a = Some a' ->
        exp_ok exp (s_en tgt) = true ->
        ea_agree a' init = true ->
        reading (raw_app h [x]) exp (t_fk (fk_key en h) t) a' (s_en tgt)
    | rg_att (h : Name) (x : rw) (exp : option srt)
        (en src ty : Name) (t : stm) (a a' : ea) :
        In en ens ->
        Spec.base_term_type.maps_to atts (att_key en h) (src, ty) ->
        reading x (Some (s_en src)) t a (s_en src) ->
        head_asg ctx x src a = Some a' ->
        exp_ok exp (s_ty ty) = true ->
        ea_agree a' init = true ->
        reading (raw_app h [x]) exp (t_att (att_key en h) t) a' (s_ty ty)
    | rg_annot (h a : Name) (exp : option srt) (v : Obj) :
        In a tys -> parse a h = Some v -> exp_ok exp (s_ty a) = true ->
        reading (raw_ann h a) exp (t_obj v a) (ea_none names) (s_ty a)
    | rg_prim (h ty : Name) (v : Obj) :
        ~ In h names -> ~ bare_sym h ty ->
        In ty tys -> parse ty h = Some v ->
        reading (raw_app h []) (Some (s_ty ty)) (t_obj v ty) (ea_none names) (s_ty ty)
    (* The arguments, read in order against the argument types; fewer
       arguments than argument types is allowed, more is not. *)
    with args_reading : list rw -> list Name -> list stm -> list ea -> Prop :=
    | arg_nil (dom : list Name) : args_reading [] dom [] []
    | arg_cons (x : rw) (xs : list rw) (ty : Name) (dom : list Name)
        (t : stm) (a : ea) (ts : list stm) (as_ : list ea) :
        reading x (Some (s_ty ty)) t a (s_ty ty) ->
        args_reading xs dom ts as_ ->
        args_reading (x :: xs) (ty :: dom) (t :: ts) (a :: as_).

    (* "(t, a, s) is the only reading of l with no expected sort". *)
    Definition only_reading (l : rw) (t : stm) (a : ea) (s : srt) : Prop :=
      reading l None t a s /\
      forall t' a' s', reading l None t' a' s' -> t' = t /\ a' = a /\ s' = s.

    (* "exp is the expected sort of the right side". *)
    Definition lhs_expected (l : rw) (exp : option srt) : Prop :=
      (exists t a s, only_reading l t a s /\ exp = Some s) \/
      ((~ exists t a s, only_reading l t a s) /\ exp = None).

    (* "u = w, of sort s, is a reading of the equation l = r". *)
    Definition eq_reading (l r : rw) (exp : option srt) (u w : stm) (s : srt)
      : Prop :=
      exists al ar,
        reading l None u al s /\ reading r exp w ar s /\
        ea_agree al ar = true /\ ea_agree al init = true /\
        ea_agree ar init = true /\ exp_ok exp s = true.

  End Spec.

End EdsRead.

Arguments Build_raw_ed {Name} _ _ _ _ _.
Arguments red_as {Name} _.
Arguments red_awh {Name} _.
Arguments red_es {Name} _.
Arguments red_ewh {Name} _.
Arguments red_unique {Name} _.
Arguments Build_raw_eds {Name Sym Fk Att Obj} _ _ _.
Arguments reds_sch {Name Sym Fk Att Obj} _.
Arguments reds_imports {Name Sym Fk Att Obj} _.
Arguments reds_eds {Name Sym Fk Att Obj} _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/rel_eds_read.v). Statements only.          *)
(* ------------------------------------------------------------------ *)

(* One side: in a context with one entry per variable, when read_rdgs
   answers, its answer lists exactly the readings, each once. *)
Definition read_rdgs_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ctx : list (Name * sort Name Name))
         (e : raw Name) (exp : option (sort Name Name))
         (cs : list (sch_term Name Name Sym Fk Att Obj * list (option (sort Name Name))
                     * sort Name Name)),
    NoDup (map fst ctx) ->
    read_rdgs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec sym_name fk_key att_key parse Sc ctx e exp = rd_ok cs ->
    NoDup cs /\
    forall t a s,
      In (t, a, s) cs <->
      reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
              Sc ctx e exp t a s.

(* One equation: when both sides can be read (the right one against the
   left one's only sort, if it has exactly one reading), the equation is
   read as u = w exactly when (u, w) is its one and only pair of
   readings of one sort. *)
Definition read_eq_ctx_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ctx : list (Name * sort Name Name))
         (l r : raw Name) (exp : option (sort Name Name))
         (ls rs : list (sch_term Name Name Sym Fk Att Obj * list (option (sort Name Name))
                        * sort Name Name))
         (u w : sch_term Name Name Sym Fk Att Obj),
    let side := read_rdgs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                          Sc ctx in
    let eqr := eq_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key
                          att_key parse Sc ctx in
    NoDup (map fst ctx) ->
    side l None = rd_ok ls ->
    lhs_expected Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
                 Sc ctx l exp ->
    side r exp = rd_ok rs ->
    (read_eq_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Obj_eq_dec sym_name fk_key att_key parse Sc ctx l r
       = rd_ok (u, w)
     <->
     exists s,
       eqr l r exp u w s /\
       forall u' w' s', eqr l r exp u' w' s' -> u' = u /\ w' = w /\ s' = s).

(* The literal is refused exactly when some constraint has a variable
   written twice with two different sorts in its forall list or in its
   exists list, or some constraint cannot be read; otherwise the answer
   is the Constraints constructor (without ED.validate) on the imports'
   EDs followed by the constraints read one by one, in order. *)
Definition read_eds_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (des0 : Name -> Name)
         (R : raw_eds Name Sym Fk Att Obj),
    let rde := read_ed Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                       Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                       (reds_sch R) in
    let conflict (l : list (Name * Name)) :=
      exists v s1 s2, In (v, s1) l /\ In (v, s2) l /\ s1 <> s2 in
    let bad := (exists e, In e (reds_eds R) /\
                  (conflict (red_as e) \/ conflict (red_es e))) \/
               (exists e why, In e (reds_eds R) /\ rde e = rd_err why) in
    ((exists why, read_eds Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse des0 R
                  = rd_err why) <-> bad) /\
    (forall C,
       read_eds Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse des0 R
         = rd_ok C ->
       exists xs,
         Forall2 (fun e x => rde e = rd_ok x) (reds_eds R) xs /\
         C = Spec.rel_sigma_eds.constraints_make Name_eq_dec Name_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 (reds_sch R)
               (import_eds Name Sym Fk Att Obj R ++ xs)).

(* One constraint, when read: its forall variables are the variables of
   the forall list, each with the sort its written sort names (an entity,
   else a type); its exists variables are the variables of the exists
   list that are not forall variables, each with its sort; its
   forall-where equations are the readings, in the forall context, of
   the raw forall-where equations, and every raw one is read; its
   exists-where equations are the readings of the raw exists-where
   equations in the context where each variable has its exists sort if
   it is an exists variable and its forall sort otherwise, and every raw
   one is read; `unique` is as written, and then some exists variable is
   left. Each list holds one entry per key or equation. Every sort
   written in either list of variables is declared (an entity or a
   type): a constraint with an undeclared sort is never read. Given that
   neither list of variables writes one variable with two sorts (else
   the literal is refused before, read_eds_correct). *)
Definition read_ed_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (e : raw_ed Name) (x : ed Name Name Name Sym Fk Att Obj),
    let dsort := decl_sort Name Sym Fk Att Obj Name_eq_dec Sc in
    let rq := read_eq_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc in
    let no_conflict (l : list (Name * Name)) :=
      forall v s1 s2, In (v, s1) l -> In (v, s2) l -> s1 = s2 in
    let fa_ctx := fun v s => exists n, In (v, n) (red_as e) /\ dsort n = Some s in
    let ex_ctx := fun v s => exists n, In (v, n) (red_es e) /\ dsort n = Some s in
    let bk_ctx := fun v s =>
      ex_ctx v s \/ ((forall n, ~ In (v, n) (red_es e)) /\ fa_ctx v s) in
    no_conflict (red_as e) -> no_conflict (red_es e) ->
    read_ed Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Obj_eq_dec sym_name fk_key att_key parse Sc e = rd_ok x ->
    NoDup (map fst (ed_as x)) /\ NoDup (map fst (ed_es x)) /\
    NoDup (ed_awh x) /\ NoDup (ed_ewh x) /\
    (forall v s, In (v, s) (ed_as x) <-> fa_ctx v s) /\
    (forall v s, In (v, s) (ed_es x) <->
       (ex_ctx v s /\ forall n, ~ In (v, n) (red_as e))) /\
    (exists fa,
       NoDup (map fst fa) /\ (forall v s, In (v, s) fa <-> fa_ctx v s) /\
       (forall p, In p (ed_awh x) <->
          exists l r, In (l, r) (red_awh e) /\ rq fa l r = rd_ok p) /\
       (forall l r, In (l, r) (red_awh e) -> exists p, rq fa l r = rd_ok p)) /\
    (exists bk,
       NoDup (map fst bk) /\ (forall v s, In (v, s) bk <-> bk_ctx v s) /\
       (forall p, In p (ed_ewh x) <->
          exists l r, In (l, r) (red_ewh e) /\ rq bk l r = rd_ok p) /\
       (forall l r, In (l, r) (red_ewh e) -> exists p, rq bk l r = rd_ok p)) /\
    ed_unique x = red_unique e /\
    (red_unique e = true -> ed_es x <> []) /\
    (forall v n, In (v, n) (red_as e ++ red_es e) -> dsort n <> None).

(* One constraint is refused only for a reason that is true of it. *)
Definition read_ed_refuses : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (e : raw_ed Name) (why : ed_read_error Name Sym Fk Att Obj),
    read_ed Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Obj_eq_dec sym_name fk_key att_key parse Sc e = rd_err why ->
    match why with
    | ede_sort_undeclared _ _ _ _ _ v s =>
        In (v, s) (red_as e ++ red_es e) /\
        ~ In s (sch_ens Sc) /\ ~ In s (sig_sorts (ts_sig (sch_ts Sc)))
    | ede_equation _ _ _ _ _ l r _ =>
        In (l, r) (red_awh e ++ red_ewh e)
    | ede_unique_no_exists _ _ _ _ _ =>
        red_unique e = true /\
        forall v n, In (v, n) (red_es e) -> exists n', In (v, n') (red_as e)
    end.

(* Every subterm of a raw term: itself, then the subterms of its
   arguments, in order. *)
Fixpoint raw_subs {Name : Type} (e : raw Name) : list (raw Name) :=
  e :: match e with
       | raw_app _ args =>
           (fix go (xs : list (raw Name)) : list (raw Name) :=
              match xs with
              | [] => []
              | x :: xs' => raw_subs x ++ go xs'
              end) args
       | raw_ann _ _ => []
       end.

(* "why is true of the side e": a subterm of e is an annotated text
   whose annotation is not a type (se_annot_not_type), or whose type
   does not parse it (se_parse_failed), or is an application h(args)
   with more arguments than some typeside symbol named h has argument
   types (se_too_many_args). *)
Definition side_bad {Name Sym Fk Att Obj : Type} (sym_name : Sym -> Name)
    (parse : Name -> Name -> option Obj)
    (Sc : schema Name Name Name Sym Fk Att Obj) (e : raw Name)
    (why : Spec.base_instance_read.side_error Name) : Prop :=
  let tys := sig_sorts (ts_sig (sch_ts Sc)) in
  match why with
  | se_annot_not_type a =>
      exists h, In (raw_ann h a) (raw_subs e) /\ ~ In a tys
  | se_parse_failed a h =>
      In (raw_ann h a) (raw_subs e) /\ In a tys /\ parse a h = None
  | se_too_many_args t =>
      In t (raw_subs e) /\
      exists h args ss dom cod,
        t = raw_app h args /\
        Spec.base_term_type.maps_to (sig_syms (ts_sig (sch_ts Sc))) ss (dom, cod) /\
        sym_name ss = h /\ length dom < length args
  end.

(* One side is refused only for a reason true of it, and a side with
   none of the three faults anywhere in it is never refused. *)
Definition read_rdgs_refuses : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ctx : list (Name * sort Name Name))
         (e : raw Name) (exp : option (sort Name Name)),
    let rd := read_rdgs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                        Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                        Sc ctx e exp in
    (forall why, rd = rd_err why -> side_bad sym_name parse Sc e why) /\
    ((forall why, ~ side_bad sym_name parse Sc e why) -> exists cs, rd = rd_ok cs).
