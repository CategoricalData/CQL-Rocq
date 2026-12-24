(* Piece base-instance-read: reading an instance literal into an instance
   presentation (base_instance.v), as CQL's InstExpRaw.eval0 does with
   RawTerm.infer1x and RawTerm.infer_good.
     1. Each declared name `g: s` becomes a generator when s is an
        entity of the schema, else a labelled null when s is a type of the
        typeside, else the literal is refused ("The sort for g, namely s,
        is not declared as a type or entity"). Entities are tested first.
     2. Each equation `l = r` is read with no variables. Every reading of
        a side is collected: as a typeside symbol, a foreign key, an
        attribute, a generator, a labelled null, an annotated external
        value, or, for a bare name with nothing else to read it as, an
        external value of the expected type. The left side is read with
        no expected sort; when it has exactly one reading, its sort is
        the expected sort of the right side. The equation is the one
        (left, right) pair of readings of one sort; no pair, or more than
        one pair ("Cannot infer a unique well-sorted term"), and the
        literal is refused.
   Not here: the checks on the presentation once read (base-instance-check,
   including a name given two different entities or two different types),
   imports, options, interpret_as_algebra, the parser.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance.

(* Coq warns that no "All" scheme is registered for a type nested in
   list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Answers that can fail.                                              *)
(* ------------------------------------------------------------------ *)

(* An answer a, or the reason e for refusing. *)
Inductive rd (E A : Type) : Type :=
| rd_ok (a : A)
| rd_err (e : E).

Arguments rd_ok {E A} a.
Arguments rd_err {E A} e.

(* ------------------------------------------------------------------ *)
(* Small list helpers.                                                 *)
(* ------------------------------------------------------------------ *)

Section Helpers.

  Variable A : Type.
  Variable eqb : A -> A -> bool.

  (* l without its repeats, keeping the first occurrence of each element
     in place; seen holds the elements already kept. *)
  Fixpoint dedup_from (seen l : list A) : list A :=
    match l with
    | [] => []
    | x :: l' =>
        if existsb (eqb x) seen then dedup_from seen l'
        else x :: dedup_from (x :: seen) l'
    end.

  Definition dedup (l : list A) : list A := dedup_from [] l.

End Helpers.

Arguments dedup_from {A} _ _ _.
Arguments dedup {A} _ _.

Section FirstEntries.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  (* The entries of a map written as a list, one per key: the first
     entry of each key, in order (the entries l maps_to). *)
  Fixpoint first_entries_from (seen : list K) (l : list (K * X))
    : list (K * X) :=
    match l with
    | [] => []
    | (k, v) :: l' =>
        if mem_dec K_eq_dec k seen then first_entries_from seen l'
        else (k, v) :: first_entries_from (k :: seen) l'
    end.

  Definition first_entries (l : list (K * X)) : list (K * X) :=
    first_entries_from [] l.

End FirstEntries.

Arguments first_entries_from {K X} _ _ _.
Arguments first_entries {K X} _ _.

(* ------------------------------------------------------------------ *)
(* Raw input: what the parser hands to InstExpRaw.eval0.               *)
(* ------------------------------------------------------------------ *)

Section Raw.

  (* Name: the identifiers of the text (CQL: String). *)
  Variable Name : Type.

  (* A raw term, CQL's RawTerm: a head name with arguments, or a head
     name with a type annotation `head@ann` and no arguments (the
     RawTerm constructor refuses an annotation together with
     arguments). `x.a.b` is raw_app b [raw_app a [raw_app x []]]. *)
  Inductive raw : Type :=
  | raw_app (head : Name) (args : list raw)
  | raw_ann (head : Name) (ann : Name).

  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.

  (* Are two raw terms the same?  CQL: RawTerm.equals (head, args,
     annotation). *)
  Fixpoint raw_eqb (e f : raw) {struct e} : bool :=
    match e, f with
    | raw_app h xs, raw_app h' ys =>
        if Name_eq_dec h h' then
          (fix args_eqb (xs ys : list raw) {struct xs} : bool :=
             match xs, ys with
             | [], [] => true
             | x :: xs', y :: ys' =>
                 if raw_eqb x y then args_eqb xs' ys' else false
             | _, _ => false
             end) xs ys
        else false
    | raw_ann h a, raw_ann h' a' =>
        if Name_eq_dec h h' then (if Name_eq_dec a a' then true else false)
        else false
    | _, _ => false
    end.

End Raw.

Arguments raw_app {Name} head args.
Arguments raw_ann {Name} head ann.
Arguments raw_eqb {Name} _ _ _.

(* ------------------------------------------------------------------ *)
(* Reading.                                                            *)
(* ------------------------------------------------------------------ *)

Section BaseInstanceRead.

  (* CQL reads a literal with types, entities, generators and labelled
     nulls all Strings, the names of the text; here all four are Name.
     Variables are Strings too (none is ever produced: equations are
     read with no variables).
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

  (* How a name of the text is compared with the symbols of the
     schema's collage, passed in:
       sym_name s     the name of symbol s            (CQL: Sym.str)
       fk_key en n    the foreign key named n of en   (CQL: Fk.Fk(en, n))
       att_key en n   the attribute named n of en     (CQL: Att.Att(en, n)) *)
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.

  (* Reading text as an external value of a type, passed in.
     CQL: js.parse(ty, text). Some v: the value; None: parse throws
     (including when the typeside has no external types). *)
  Variable parse : Name -> Name -> option Obj.

  Local Abbreviation SCH := (schema Name Name Name Sym Fk Att Obj).
  Local Abbreviation IP  := (inst_pres Name Name Name Sym Fk Att Name Name Obj).
  Local Abbreviation tm  := (term Name Name Sym Fk Att Name Name Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw  := (raw Name).

  (* A reading of one side: a term and its sort.  CQL: the Triple
     (term, variable map, sort) of infer_good; the variable map is
     always empty here. *)
  Local Abbreviation cand := (tm * srt)%type.

  (* ---------------------------------------------------------------- *)
  (* Sorts.                                                            *)
  (* ---------------------------------------------------------------- *)

  (* Equality of sorts. CQL: Chc.equals. *)
  Definition srt_eqb (s1 s2 : srt) : bool :=
    match s1, s2 with
    | s_ty a, s_ty b => if Name_eq_dec a b then true else false
    | s_en a, s_en b => if Name_eq_dec a b then true else false
    | _, _ => false
    end.

  (* Does sort s meet the expected sort?  No expected sort: always.
     CQL: `expected != null && !expected.equals(ret3)` rejects. *)
  Definition exp_ok (exp : option srt) (s : srt) : bool :=
    match exp with
    | None => true
    | Some s' => srt_eqb s' s
    end.

  Definition tm_eqb (t u : tm) : bool :=
    term_eqb Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Name_eq_dec Name_eq_dec Obj_eq_dec t u.

  (* Equality of readings. CQL: the readings are kept in a set. *)
  Definition cand_eqb (c d : cand) : bool :=
    tm_eqb (fst c) (fst d) && srt_eqb (snd c) (snd d).

  (* ---------------------------------------------------------------- *)
  (* Raw input and refusals.                                           *)
  (* ---------------------------------------------------------------- *)

  (* An instance literal after parsing.
       ri_sch   the schema, already evaluated.     CQL: schema.eval
       ri_gens  the declarations `name: sort`, in order.
                                                   CQL: gens
       ri_eqs   the equations `l = r`, in order (multi_equations already
                turned into equations by the parser). CQL: eqs *)
  Record raw_inst : Type := Build_raw_inst {
    ri_sch  : SCH;
    ri_gens : list (Name * Name);
    ri_eqs  : list (rw * rw)
  }.

  (* Why one side cannot be read (CQL: an exception from infer_good). *)
  Inductive side_error : Type :=
  | se_annot_not_type (ann : Name)
      (* "Annotation ann is not a type" *)
  | se_too_many_args (e : rw)
      (* "Wrong number of arguments to top-level application in e" *)
  | se_parse_failed (ty text : Name).
      (* js.parse(ty, text) threw, for an annotated text@ty *)

  (* Why one equation cannot be read (CQL: an exception from infer1x). *)
  Inductive eq_error : Type :=
  | ee_side (why : side_error)
  | ee_no_lhs
      (* "Cannot infer a well-sorted term for" the left side *)
  | ee_no_rhs (exp : option srt)
      (* "Cannot infer a well-sorted term for" the right side *)
  | ee_no_pair
      (* "Cannot infer a well-sorted term for l = r" *)
  | ee_ambiguous (cands : list (tm * tm * srt)).
      (* "Cannot infer a unique well-sorted term for l = r", with the
         candidate pairs and their sort *)

  (* Why a literal cannot be read (CQL: an exception from eval0). *)
  Inductive read_error : Type :=
  | re_sort_undeclared (g s : Name)
      (* "The sort for g, namely s, is not declared as a type or entity" *)
  | re_equation (l r : rw) (why : eq_error).
      (* "In equation l = r,..." *)

  (* ---------------------------------------------------------------- *)
  (* Reading one side (CQL: infer_good with no variables).             *)
  (* ---------------------------------------------------------------- *)

  Section Side.

    (* The schema, and the generators and labelled nulls already read. *)
    Variable Sc : SCH.
    Variable gens : list (Name * Name).   (* generator |-> entity *)
    Variable sks  : list (Name * Name).   (* labelled null |-> type *)

    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Sc))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
    Local Abbreviation ens  := (sch_ens Sc).
    Local Abbreviation fks  := (sch_fks Sc).
    Local Abbreviation atts := (sch_atts Sc).

    Local Abbreviation mem x l := (mem_dec Name_eq_dec x l).

    (* Every way to extend a list of argument readings by one reading of
       the next argument, of sort ty. *)
    Definition extend (l : list (list cand)) (ty : Name) (z : list cand)
      : list (list cand) :=
      flat_map
        (fun old =>
           map (fun y => old ++ [y])
               (filter (fun y => srt_eqb (snd y) (s_ty ty)) z))
        l.

    (* The external values the text h can be read as, as the bare-name
       fallback of infer_good: for each type ty equal to the expected
       sort, parse; a failure is passed over. *)
    Definition prim_cands (h : Name) (exp : option srt) : list cand :=
      flat_map
        (fun ty =>
           match exp with
           | Some s' =>
               if srt_eqb s' (s_ty ty) then
                 match parse ty h with
                 | Some v => [(t_obj v ty, s_ty ty)]
                 | None => []
                 end
               else []
           | None => []
           end)
        tys.

    (* All readings of e with expected sort exp, without repeats, or the
       reason it cannot be read. In CQL's order: symbols, then for each
       entity a foreign key and an attribute, then generator, then
       labelled null; an annotated term is only an external value; a
       bare name with no other reading and no labelled null of that name
       falls back to an external value of the expected type. *)
    Fixpoint read_side (e : rw) (exp : option srt) {struct e}
      : rd side_error (list cand) :=
      match e with
      | raw_ann h a =>
          if mem a tys then
            match parse a h with
            | None => rd_err (se_parse_failed a h)
            | Some v =>
                rd_ok (if exp_ok exp (s_ty a) then [(t_obj v a, s_ty a)]
                       else [])
            end
          else rd_err (se_annot_not_type a)
      | raw_app h args =>
          (* 1. typeside symbols named h *)
          let sym_res :=
            (fix over_syms (ents : list (Sym * (list Name * Name)))
               : rd side_error (list cand) :=
               match ents with
               | [] => rd_ok []
               | (ss, (dom, cod)) :: ents' =>
                   if Name_eq_dec (sym_name ss) h then
                     match
                       (fix go (i : nat) (xs : list rw) (l : list (list cand))
                          {struct xs} : rd side_error (list (list cand)) :=
                          match xs with
                          | [] => rd_ok l
                          | x :: xs' =>
                              match nth_error dom i with
                              | None => rd_err (se_too_many_args e)
                              | Some ty =>
                                  match read_side x (Some (s_ty ty)) with
                                  | rd_err why => rd_err why
                                  | rd_ok z => go (Datatypes.S i) xs' (extend l ty z)
                                  end
                              end
                          end) 0 args [[]]
                     with
                     | rd_err why => rd_err why
                     | rd_ok outs =>
                         match over_syms ents' with
                         | rd_err why => rd_err why
                         | rd_ok rest =>
                             rd_ok ((if exp_ok exp (s_ty cod)
                                     then map (fun o => (t_sym ss (map fst o), s_ty cod))
                                              outs
                                     else []) ++ rest)
                         end
                     end
                   else over_syms ents'
               end) (first_entries Sym_eq_dec syms) in
          (* 2. for each entity: the foreign key, then the attribute,
                named h of that entity, applied to one argument *)
          let fa_res :=
            match args with
            | [x] =>
                (fix over_ens (es : list Name) : rd side_error (list cand) :=
                   match es with
                   | [] => rd_ok []
                   | en :: es' =>
                       let fk_res :=
                         match assoc_lookup Fk_eq_dec (fk_key en h) fks with
                         | Some (src, tgt) =>
                             match read_side x (Some (s_en src)) with
                             | rd_err why => rd_err why
                             | rd_ok z =>
                                 rd_ok (if exp_ok exp (s_en tgt) then
                                          map (fun y => (t_fk (fk_key en h) (fst y), s_en tgt))
                                              (filter (fun y => srt_eqb (snd y) (s_en src)) z)
                                        else [])
                             end
                         | None => rd_ok []
                         end in
                       match fk_res with
                       | rd_err why => rd_err why
                       | rd_ok fcs =>
                           let att_res :=
                             match assoc_lookup Att_eq_dec (att_key en h) atts with
                             | Some (src, ty) =>
                                 match read_side x (Some (s_en src)) with
                                 | rd_err why => rd_err why
                                 | rd_ok z =>
                                     rd_ok (if exp_ok exp (s_ty ty) then
                                              map (fun y => (t_att (att_key en h) (fst y), s_ty ty))
                                                  (filter (fun y => srt_eqb (snd y) (s_en src)) z)
                                            else [])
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
                  (* 3. a bare name: generator, then labelled null, else
                        the external-value fallback *)
                  let gcs :=
                    match args with
                    | [] =>
                        match assoc_lookup Name_eq_dec h gens with
                        | Some en =>
                            if exp_ok exp (s_en en) then [(t_gen h, s_en en)] else []
                        | None => []
                        end
                    | _ => []
                    end in
                  let kcs :=
                    match args with
                    | [] =>
                        match assoc_lookup Name_eq_dec h sks with
                        | Some ty =>
                            if exp_ok exp (s_ty ty) then [(t_sk h, s_ty ty)] else []
                        | None =>
                            match scs ++ facs ++ gcs with
                            | [] => prim_cands h exp
                            | _ => []
                            end
                        end
                    | _ => []
                    end in
                  rd_ok (dedup cand_eqb (scs ++ facs ++ gcs ++ kcs))
              end
          end
      end.

    (* ---------------------------------------------------------------- *)
    (* Reading one equation (CQL: infer1x with an empty variable map and *)
    (* no expected sort).                                                *)
    (* ---------------------------------------------------------------- *)

    (* The expected sort of the right side: the sort of the left side's
       reading when there is exactly one. *)
    Definition lhs_exp (ls : list cand) : option srt :=
      match ls with
      | [(_, s)] => Some s
      | _ => None
      end.

    Definition triple_eqb (p q : tm * tm * srt) : bool :=
      match p, q with
      | (a, b, s), (a', b', s') => tm_eqb a a' && tm_eqb b b' && srt_eqb s s'
      end.

    (* The pairs (left reading, right reading) of one sort that meets the
       expected sort, without repeats. *)
    Definition eq_pairs (exp : option srt) (ls rs : list cand)
      : list (tm * tm * srt) :=
      dedup triple_eqb
        (flat_map
           (fun p =>
              flat_map
                (fun q =>
                   if srt_eqb (snd p) (snd q) && exp_ok exp (snd p)
                   then [(fst p, fst q, snd p)] else [])
                rs)
           ls).

    Definition read_eq (l r : rw) : rd eq_error (tm * tm) :=
      match read_side l None with
      | rd_err why => rd_err (ee_side why)
      | rd_ok [] => rd_err ee_no_lhs
      | rd_ok ls =>
          let exp := lhs_exp ls in
          match read_side r exp with
          | rd_err why => rd_err (ee_side why)
          | rd_ok [] => rd_err (ee_no_rhs exp)
          | rd_ok rs =>
              match eq_pairs exp ls rs with
              | [] => rd_err ee_no_pair
              | [(a, b, _)] => rd_ok (a, b)
              | ps => rd_err (ee_ambiguous ps)
              end
          end
      end.

  End Side.

  (* ---------------------------------------------------------------- *)
  (* Reading the declarations (CQL: the generators loop of eval0).     *)
  (* ---------------------------------------------------------------- *)

  Definition name_pair_eqb (p q : Name * Name) : bool :=
    if Name_eq_dec (fst p) (fst q) then
      (if Name_eq_dec (snd p) (snd q) then true else false)
    else false.

  (* Sort each declaration (repeats of the same pair removed, as CQL's
     set of declarations does) into the generators (sort an entity) and
     the labelled nulls (sort a type), in order. *)
  Fixpoint sort_decls (Sc : SCH) (ds : list (Name * Name))
    : rd read_error (list (Name * Name) * list (Name * Name)) :=
    match ds with
    | [] => rd_ok ([], [])
    | (g, s) :: ds' =>
        if mem_dec Name_eq_dec s (sch_ens Sc) then
          match sort_decls Sc ds' with
          | rd_err why => rd_err why
          | rd_ok (gs, ks) => rd_ok ((g, s) :: gs, ks)
          end
        else if mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc))) then
          match sort_decls Sc ds' with
          | rd_err why => rd_err why
          | rd_ok (gs, ks) => rd_ok (gs, (g, s) :: ks)
          end
        else rd_err (re_sort_undeclared g s)
    end.

  Definition read_gens (Sc : SCH) (ds : list (Name * Name))
    : rd read_error (list (Name * Name) * list (Name * Name)) :=
    sort_decls Sc (dedup name_pair_eqb ds).

  (* ---------------------------------------------------------------- *)
  (* Reading the literal (CQL: InstExpRaw.eval0, up to building the    *)
  (* presentation).                                                    *)
  (* ---------------------------------------------------------------- *)

  Definition raw_pair_eqb (p q : rw * rw) : bool :=
    raw_eqb Name_eq_dec (fst p) (fst q) && raw_eqb Name_eq_dec (snd p) (snd q).

  (* Read the equations in order (repeats of the same raw equation
     removed, as CQL's set of equations does); the first one that cannot
     be read refuses the literal. *)
  Fixpoint read_eqs (Sc : SCH) (gens sks : list (Name * Name))
      (es : list (rw * rw)) : rd read_error (list (inst_eq Name Name Sym Fk Att Name Name Obj)) :=
    match es with
    | [] => rd_ok []
    | (l, r) :: es' =>
        match read_eq Sc gens sks l r with
        | rd_err why => rd_err (re_equation l r why)
        | rd_ok (a, b) =>
            match read_eqs Sc gens sks es' with
            | rd_err why => rd_err why
            | rd_ok rest => rd_ok (Build_inst_eq a b :: rest)
            end
        end
    end.

  Definition read_inst (R : raw_inst) : rd read_error IP :=
    match read_gens (ri_sch R) (ri_gens R) with
    | rd_err why => rd_err why
    | rd_ok (gs, ks) =>
        match read_eqs (ri_sch R) gs ks (dedup raw_pair_eqb (ri_eqs R)) with
        | rd_err why => rd_err why
        | rd_ok es => rd_ok (Build_inst_pres (ri_sch R) gs ks es)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* What a reading is, stated without computing.                      *)
  (* ---------------------------------------------------------------- *)

  Section Spec.

    Variable Sc : SCH.
    Variable gens : list (Name * Name).
    Variable sks  : list (Name * Name).

    Local Abbreviation tys  := (sig_sorts (ts_sig (sch_ts Sc))).
    Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
    Local Abbreviation ens  := (sch_ens Sc).
    Local Abbreviation fks  := (sch_fks Sc).
    Local Abbreviation atts := (sch_atts Sc).

    (* The readings of a bare name h other than as an external value:
       a symbol named h with no arguments, or the generator h. *)
    Definition bare_reading (h : Name) (exp : option srt) (t : tm) (s : srt)
      : Prop :=
      (exists ss dom cod,
          maps_to syms ss (dom, cod) /\ sym_name ss = h /\
          t = t_sym ss [] /\ s = s_ty cod /\ exp_ok exp s = true)
      \/
      (exists en,
          maps_to gens h en /\ t = t_gen h /\ s = s_en en /\
          exp_ok exp s = true).

    (* "t, of sort s, is a reading of e with expected sort exp". *)
    Inductive reading : rw -> option srt -> tm -> srt -> Prop :=
    | rd_annot (h a : Name) (exp : option srt) (v : Obj) :
        In a tys -> parse a h = Some v -> exp_ok exp (s_ty a) = true ->
        reading (raw_ann h a) exp (t_obj v a) (s_ty a)
    | rd_symb (h : Name) (args : list rw) (exp : option srt)
        (ss : Sym) (dom : list Name) (cod : Name) (ts : list tm) :
        maps_to syms ss (dom, cod) -> sym_name ss = h ->
        args_reading args dom ts -> exp_ok exp (s_ty cod) = true ->
        reading (raw_app h args) exp (t_sym ss ts) (s_ty cod)
    | rd_fkey (h : Name) (x : rw) (exp : option srt)
        (en src tgt : Name) (t : tm) :
        In en ens -> maps_to fks (fk_key en h) (src, tgt) ->
        reading x (Some (s_en src)) t (s_en src) ->
        exp_ok exp (s_en tgt) = true ->
        reading (raw_app h [x]) exp (t_fk (fk_key en h) t) (s_en tgt)
    | rd_attr (h : Name) (x : rw) (exp : option srt)
        (en src ty : Name) (t : tm) :
        In en ens -> maps_to atts (att_key en h) (src, ty) ->
        reading x (Some (s_en src)) t (s_en src) ->
        exp_ok exp (s_ty ty) = true ->
        reading (raw_app h [x]) exp (t_att (att_key en h) t) (s_ty ty)
    | rd_gene (h : Name) (exp : option srt) (en : Name) :
        maps_to gens h en -> exp_ok exp (s_en en) = true ->
        reading (raw_app h []) exp (t_gen h) (s_en en)
    | rd_null (h : Name) (exp : option srt) (ty : Name) :
        maps_to sks h ty -> exp_ok exp (s_ty ty) = true ->
        reading (raw_app h []) exp (t_sk h) (s_ty ty)
    | rd_prim (h : Name) (ty : Name) (v : Obj) :
        no_key sks h ->
        (forall t s, ~ bare_reading h (Some (s_ty ty)) t s) ->
        In ty tys -> parse ty h = Some v ->
        reading (raw_app h []) (Some (s_ty ty)) (t_obj v ty) (s_ty ty)
    (* The arguments, read in order against the argument types; fewer
       arguments than argument types is allowed, more is not. *)
    with args_reading : list rw -> list Name -> list tm -> Prop :=
    | ar_nil (dom : list Name) : args_reading [] dom []
    | ar_cons (x : rw) (xs : list rw) (ty : Name) (dom : list Name)
        (t : tm) (ts : list tm) :
        reading x (Some (s_ty ty)) t (s_ty ty) ->
        args_reading xs dom ts ->
        args_reading (x :: xs) (ty :: dom) (t :: ts).

    (* "(t, s) is the only reading of l with no expected sort". *)
    Definition unique_reading (l : rw) (t : tm) (s : srt) : Prop :=
      reading l None t s /\
      forall t' s', reading l None t' s' -> t' = t /\ s' = s.

    (* "exp is the expected sort of the right side": the sort of the
       left side's only reading, or none when it has not exactly one. *)
    Definition lhs_expect (l : rw) (exp : option srt) : Prop :=
      (exists t s, unique_reading l t s /\ exp = Some s) \/
      ((~ exists t s, unique_reading l t s) /\ exp = None).

    (* "a = b, of sort s, is a reading of the equation l = r". *)
    Definition eq_reading (l r : rw) (exp : option srt)
        (a b : tm) (s : srt) : Prop :=
      reading l None a s /\ reading r exp b s /\ exp_ok exp s = true.

  End Spec.

End BaseInstanceRead.

Arguments rd_ok {E A} a.
Arguments rd_err {E A} e.
Arguments Build_raw_inst {Name Sym Fk Att Obj} _ _ _.
Arguments ri_sch {Name Sym Fk Att Obj} _.
Arguments ri_gens {Name Sym Fk Att Obj} _.
Arguments ri_eqs {Name Sym Fk Att Obj} _.
Arguments se_annot_not_type {Name} _.
Arguments se_too_many_args {Name} _.
Arguments se_parse_failed {Name} _ _.
Arguments ee_side {Name Sym Fk Att Obj} _.
Arguments ee_no_lhs {Name Sym Fk Att Obj}.
Arguments ee_no_rhs {Name Sym Fk Att Obj} _.
Arguments ee_no_pair {Name Sym Fk Att Obj}.
Arguments ee_ambiguous {Name Sym Fk Att Obj} _.
Arguments re_sort_undeclared {Name Sym Fk Att Obj} _ _.
Arguments re_equation {Name Sym Fk Att Obj} _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_instance_read.v). Statements only.    *)
(* ------------------------------------------------------------------ *)

(* The declarations: the literal is refused exactly when some declared
   sort is neither an entity nor a type; otherwise the generators are
   the declarations whose sort is an entity, and the labelled nulls are
   those whose sort is a type and not an entity. *)
Definition read_gens_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ds : list (Name * Name)),
    (forall e, read_gens Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_err e ->
       exists g s, In (g, s) ds /\ ~ In s (sch_ens Sc) /\
                   ~ In s (sig_sorts (ts_sig (sch_ts Sc)))) /\
    ((exists g s, In (g, s) ds /\ ~ In s (sch_ens Sc) /\
                  ~ In s (sig_sorts (ts_sig (sch_ts Sc)))) ->
       exists e, read_gens Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_err e) /\
    (forall gs ks,
       read_gens Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_ok (gs, ks) ->
       (forall g s, In (g, s) gs <-> In (g, s) ds /\ In s (sch_ens Sc)) /\
       (forall g s, In (g, s) ks <->
          In (g, s) ds /\ ~ In s (sch_ens Sc) /\
          In s (sig_sorts (ts_sig (sch_ts Sc))))).

(* One side: when read_side answers, its answer lists exactly the
   readings, each once. *)
Definition read_side_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (gens sks : list (Name * Name))
         (e : raw Name) (exp : option (sort Name Name))
         (cs : list (term Name Name Sym Fk Att Name Name Obj * sort Name Name)),
    read_side Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
              Obj_eq_dec sym_name fk_key att_key parse Sc gens sks e exp
      = rd_ok cs ->
    NoDup cs /\
    forall t s,
      In (t, s) cs <->
      reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
              Sc gens sks e exp t s.

(* One equation: when both sides can be read (the right one against the
   left one's only sort, if it has one), the equation is read as a = b
   exactly when (a, b) is its one and only pair of readings of one sort;
   two or more pairs, or none, and it is refused. *)
Definition read_eq_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (gens sks : list (Name * Name))
         (l r : raw Name) (exp : option (sort Name Name))
         (ls rs : list (term Name Name Sym Fk Att Name Name Obj * sort Name Name))
         (a b : term Name Name Sym Fk Att Name Name Obj),
    let rdg := reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key
                       parse Sc gens sks in
    let side := read_side Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                          Sc gens sks in
    side l None = rd_ok ls ->
    lhs_expect Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
               Sc gens sks l exp ->
    side r exp = rd_ok rs ->
    (read_eq Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Obj_eq_dec sym_name fk_key att_key parse Sc gens sks l r
       = rd_ok (a, b)
     <->
     exists s,
       eq_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
                  Sc gens sks l r exp a b s /\
       forall a' b' s',
         eq_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key att_key parse
                    Sc gens sks l r exp a' b' s' ->
         a' = a /\ b' = b /\ s' = s).
