(* Piece eval-query-read: reading a query literal `literal: S -> T`
   into a query held as data (rel_query.v), or refusing it, as CQL's
   QueryExpRaw.eval0 does with processBlock, processAtt and
   RawTerm.infer1x, up to the hand-off to Query.makeQuery2.
     0. When some kept block has an aggregate return clause, the literal
        is refused ("To enable aggregation, set allow_aggregation_unsafe=
        true globally...."); with that option set, aggregates are a
        piece of their own and are refused here as not covered.
     1. Of several blocks for one target entity, one is kept (here: the
        last written). For each kept block, in order:
        a. its entity must be a target entity ("The proposed target
           entity X does not actually appear in the target schema");
        b. FROM: a variable bound twice to different sorts is refused
           ("Two distinct bindings for"), twice to the same sort is one
           binding; each variable is then a generator when its sort is a
           source entity (tested first), a labelled null when its sort
           is a source type, else refused ("From clause contains v:s,
           but s is not a source entity");
        c. WHERE: each equation (exact repeats removed) is read as an
           equation of an instance literal whose generators and labelled
           nulls are the FROM variables (base_instance_read.read_eq);
        d. RETURN: each attribute clause (exact repeats removed) names a
           target attribute Att(block entity, name) ("Not a target
           attribute"), and its term is read against the block of that
           attribute's entity ("Not an entity") with the attribute's
           type as the required sort; exactly one reading, or refused.
     2. Then, for each kept block, each foreign-key clause f -> { v ->
        term,... }: for each entry, f must be a target foreign key
        Fk(block entity, f) ("Not a foreign key"), v must be a FROM
        variable of the block of f's target ("Not an entity or type"),
        and the term is read against the block of f's source with v's
        sort as the required sort; the image is filed under the
        entity-sorted images or the type-sorted images by CQL's
        hasTypeType.
   A repeated attribute, foreign-key clause or foreign-key entry keeps
   the last one read; every one of them must be readable.
   Not here: imports, options, `*` (refused by the parser), `simple` and
   quotient queries, aggregates, redundancy removal (the result is what
   CQL builds with query_remove_redundancy = false), every check the
   Query constructor makes (eval-query-check), the parser.

   Constructor and field names used unqualified (rd_ok, rd_err, s_en,
   s_ty, t_*, raw_app, raw_ann, Build_q_block, qb_from, Build_q_fk,
   Build_query, Build_inst_eq, sch_ens, sch_fks, sch_atts, sch_ts,
   ts_sig, sig_sorts) are each defined in exactly one imported file. *)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_instance_read Spec.rel_query.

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

(* ------------------------------------------------------------------ *)
(* A map written as a list: putting a key replaces its old entry.      *)
(* CQL: Map.put.                                                       *)
(* ------------------------------------------------------------------ *)

Section Put.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  (* l with the entries of key k removed and (k, x) added at the end. *)
  Definition put (k : K) (x : X) (l : list (K * X)) : list (K * X) :=
    filter (fun p => if K_eq_dec (fst p) k then false else true) l
      ++ [(k, x)].

End Put.

Arguments put {K X} _ _ _ _.

(* ------------------------------------------------------------------ *)
(* Reading.                                                            *)
(* ------------------------------------------------------------------ *)

Section EvalQueryRead.

  (* As in base_instance_read.v: CQL reads a query literal with source
     and target entities, types, FROM variables and the names of the
     text all Strings; here all are Name.
       Sym  typeside function symbols   (CQL: Sym)
       Fk   foreign keys, of the source and of the target schema
                                        (CQL: Fk, an entity and a name)
       Att  attributes, of the source and of the target schema
                                        (CQL: Att, an entity and a name)
       Obj  external values. LEFT OPEN, as in base_term.v. *)
  Variables Name Sym Fk Att Obj : Type.

  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* As in base_instance_read.v, passed in:
       sym_name s     the name of symbol s            (CQL: Sym.str)
       fk_key en n    the foreign key named n of en   (CQL: Fk.Fk(en, n))
       att_key en n   the attribute named n of en     (CQL: Att.Att(en, n))
       parse ty text  text read as a value of ty      (CQL: js.parse) *)
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.
  Variable parse    : Name -> Name -> option Obj.

  Local Abbreviation SCH := (Spec.base_schema.schema Name Name Name Sym Fk Att Obj).
  Local Abbreviation tm  := (Spec.base_term.term Name Name Sym Fk Att Name Name Obj).
  Local Abbreviation srt := (Spec.base_term_type.sort Name Name).
  Local Abbreviation rw  := (Spec.base_instance_read.raw Name).
  Local Abbreviation QRY := (Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj).
  Local Abbreviation QB  := (Spec.rel_query.q_block Name Name Name Sym Fk Att Obj).
  Local Abbreviation QF  := (Spec.rel_query.q_fk Name Name Sym Fk Att Obj).
  Local Abbreviation QE  := (Spec.base_instance.inst_eq Name Name Sym Fk Att Name Name Obj).
  Local Abbreviation SE  := (Spec.base_instance_read.side_error Name).
  Local Abbreviation EE  := (Spec.base_instance_read.eq_error Name Sym Fk Att Obj).
  Local Abbreviation RD  := Spec.base_instance_read.rd.

  (* ---------------------------------------------------------------- *)
  (* Raw input: what the parser hands to QueryExpRaw.eval0.            *)
  (* ---------------------------------------------------------------- *)

  (* An aggregate return clause, as parsed. CQL: PreAgg (fields lgens,
     leqs, ret, ctx, zero, op). Only its presence is used here. *)
  Record raw_agg : Type := Build_raw_agg {
    ra_lgens : list (Name * Name);
    ra_leqs  : list (rw * rw);
    ra_ret   : rw;
    ra_ctx   : Name * Name;
    ra_zero  : rw;
    ra_op    : rw
  }.

  (* A return clause: a term, or an aggregate.
     CQL: Chc<RawTerm, PreAgg>. *)
  Inductive raw_ret : Type :=
  | rr_term (e : rw)
  | rr_agg (g : raw_agg).

  (* One block, as parsed, in written order.
       rb_en     the target entity.               CQL: the block's LocStr
       rb_from   `v: s`, repeats kept.           CQL: PreBlock.gens
       rb_where  `l = r`.                         CQL: PreBlock.eqs
       rb_atts   `a -> clause`.                   CQL: PreBlock.atts
       rb_fks    `f -> { v -> term,... }`.       CQL: PreBlock.fks (Trans.gens)
     Block options are left out. *)
  Record raw_block : Type := Build_raw_block {
    rb_en    : Name;
    rb_from  : list (Name * Name);
    rb_where : list (rw * rw);
    rb_atts  : list (Name * raw_ret);
    rb_fks   : list (Name * list (Name * rw))
  }.

  (* A query literal after parsing, with its two schemas already
     evaluated (CQL: src.eval, dst.eval). Imports and options are left
     out. *)
  Record raw_query : Type := Build_raw_query {
    rq_src    : SCH;
    rq_dst    : SCH;
    rq_blocks : list raw_block
  }.

  (* ---------------------------------------------------------------- *)
  (* Refusals.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Why one term cannot be read against a required sort (CQL: infer1x
     with no right side). *)
  Inductive term_error : Type :=
  | te_side (why : SE)
      (* an exception from infer_good *)
  | te_none
      (* "Cannot infer a well-sorted term for e" *)
  | te_ambiguous (cands : list tm).
      (* "Cannot infer a unique well-sorted term for e", with the
         candidates *)

  (* Why a block's entity, FROM or WHERE is refused (CQL: wrapped as
     "In block for target entity E,..."). *)
  Inductive block_error : Type :=
  | be_not_target_entity
      (* "The proposed target entity E does not actually appear in the
         target schema" *)
  | be_two_bindings (v s_new s_old : Name)
      (* "Two distinct bindings for v: s_new and s_old" *)
  | be_sort_undeclared (v s : Name)
      (* "From clause contains v:s, but s is not a source entity...." *)
  | be_equation (l r : rw) (why : EE).
      (* "In equation l = r,..." *)

  (* Why a return clause is refused (CQL: wrapped as "In return clause
     for A,..."). *)
  Inductive att_error : Type :=
  | ae_not_target_att
      (* "Not a target attribute: A" *)
  | ae_no_block (en : Name)
      (* "Not an entity:..." *)
  | ae_term (why : term_error).

  (* Why one foreign-key clause is refused. *)
  Inductive fk_error : Type :=
  | fe_not_fk
      (* "Not a foreign key: F" *)
  | fe_no_target_block (en : Name)
      (* the target entity of F has no block: CQL throws a
         NullPointerException (ens0.get(...).first) *)
  | fe_not_from_var (v : Name)
      (* "Not an entity or type: v" *)
  | fe_no_source_block (en : Name)
      (* the source entity of F has no block: CQL throws a
         NullPointerException (col.convert()) *)
  | fe_term (v : Name) (why : term_error)
      (* the term for v, with prefix "in foreign key F, " *)
  | fe_variable_image (v : Name).
      (* the image is a variable: CQL's hasTypeType throws
         "Encountered variable" *)

  (* Why a query literal is refused. *)
  Inductive query_error : Type :=
  | qe_aggregation_disabled
      (* "To enable aggregation, set allow_aggregation_unsafe=true
         globally.  Aggregation is not functorial." *)
  | qe_aggregation_left_out
      (* allow_aggregation_unsafe = true and an aggregate is present:
         aggregates are not covered by this piece *)
  | qe_block (en : Name) (why : block_error)
  | qe_att (en a : Name) (why : att_error)
  | qe_fk (en f : Name) (why : fk_error).

  (* ---------------------------------------------------------------- *)
  (* Reading one term against a required sort (CQL: infer1x with no    *)
  (* right side, an empty variable map, and an expected sort).         *)
  (* ---------------------------------------------------------------- *)

  (* gens / sks: the entity-sorted / type-sorted FROM variables of the
     block the term is read in. *)
  Definition read_term (Sc : SCH) (gens sks : list (Name * Name))
      (e : rw) (s : srt) : RD term_error tm :=
    match Spec.base_instance_read.read_side Name Sym Fk Att Obj
            Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
            sym_name fk_key att_key parse Sc gens sks e (Some s) with
    | rd_err why => rd_err (te_side why)
    | rd_ok [] => rd_err te_none
    | rd_ok [(t, _)] => rd_ok t
    | rd_ok cs => rd_err (te_ambiguous (map fst cs))
    end.

  (* ---------------------------------------------------------------- *)
  (* Step 0: the aggregation gate and the kept blocks.                 *)
  (* ---------------------------------------------------------------- *)

  Definition is_agg (c : Name * raw_ret) : bool :=
    match snd c with
    | rr_term _ => false
    | rr_agg _ => true
    end.

  Definition block_has_agg (b : raw_block) : bool :=
    existsb is_agg (rb_atts b).

  (* Of the blocks of one entity, the last written is kept; kept blocks
     stay in written order. *)
  Fixpoint kept_blocks (bs : list raw_block) : list raw_block :=
    match bs with
    | [] => []
    | b :: bs' =>
        if existsb (fun b' => if Name_eq_dec (rb_en b) (rb_en b')
                              then true else false) bs'
        then kept_blocks bs'
        else b :: kept_blocks bs'
    end.

  (* The return clauses as terms; None when one is an aggregate. *)
  Fixpoint plain_atts (l : list (Name * raw_ret))
    : option (list (Name * rw)) :=
    match l with
    | [] => Some []
    | (a, rr_term e) :: l' =>
        match plain_atts l' with
        | Some r => Some ((a, e) :: r)
        | None => None
        end
    | (_, rr_agg _) :: _ => None
    end.

  (* ---------------------------------------------------------------- *)
  (* Step 1a-c: one block (CQL: the entity test, then processBlock).   *)
  (* ---------------------------------------------------------------- *)

  (* The FROM clause as a map, in first-occurrence order; a variable
     given two different sorts is refused. CQL: Util.toMapSafely. *)
  Fixpoint from_map (seen : list (Name * Name)) (l : list (Name * Name))
    : RD block_error (list (Name * Name)) :=
    match l with
    | [] => rd_ok seen
    | (v, s) :: l' =>
        match Spec.base_term_type.assoc_lookup Name_eq_dec v seen with
        | Some s0 =>
            if Name_eq_dec s s0 then from_map seen l'
            else rd_err (be_two_bindings v s s0)
        | None => from_map (seen ++ [(v, s)]) l'
        end
    end.

  (* Each FROM variable with its sort: a source entity (tested first),
     else a source type, else refused. *)
  Fixpoint from_sorts (Sc : SCH) (l : list (Name * Name))
    : RD block_error (list (Name * (Name + Name))) :=
    match l with
    | [] => rd_ok []
    | (v, s) :: l' =>
        let here :=
          if Spec.base_term_type.mem_dec Name_eq_dec s (sch_ens Sc)
          then Some (inl s)
          else if Spec.base_term_type.mem_dec Name_eq_dec s
                    (sig_sorts (ts_sig (sch_ts Sc)))
          then Some (inr s)
          else None in
        match here with
        | None => rd_err (be_sort_undeclared v s)
        | Some vs =>
            match from_sorts Sc l' with
            | rd_err why => rd_err why
            | rd_ok r => rd_ok ((v, vs) :: r)
            end
        end
    end.

  (* Two WHERE equations are the same when both sides are the same raw
     terms. (Same body as base_instance_read.raw_pair_eqb; named apart
     so that no short name means two things.) *)
  Definition where_pair_eqb (p q : rw * rw) : bool :=
    Spec.base_instance_read.raw_eqb Name_eq_dec (fst p) (fst q) &&
    Spec.base_instance_read.raw_eqb Name_eq_dec (snd p) (snd q).

  (* The WHERE equations, in order; the first that cannot be read
     refuses the block. *)
  Fixpoint read_wheres (Sc : SCH) (gens sks : list (Name * Name))
      (es : list (rw * rw)) : RD block_error (list QE) :=
    match es with
    | [] => rd_ok []
    | (l, r) :: es' =>
        match Spec.base_instance_read.read_eq Name Sym Fk Att Obj
                Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                sym_name fk_key att_key parse Sc gens sks l r with
        | rd_err why => rd_err (be_equation l r why)
        | rd_ok (a, b) =>
            match read_wheres Sc gens sks es' with
            | rd_err why => rd_err why
            | rd_ok rest => rd_ok (Build_inst_eq a b :: rest)
            end
        end
    end.

  (* The entity-sorted and type-sorted FROM variables of a block. *)
  Definition block_gens (b : QB) : list (Name * Name) :=
    Spec.rel_query.qb_gens_of (qb_from b).
  Definition block_sks (b : QB) : list (Name * Name) :=
    Spec.rel_query.qb_sks_of (qb_from b).

  Definition read_block (src dst : SCH) (b : raw_block)
    : RD block_error QB :=
    if Spec.base_term_type.mem_dec Name_eq_dec (rb_en b) (sch_ens dst) then
      match from_map [] (rb_from b) with
      | rd_err why => rd_err why
      | rd_ok m =>
          match from_sorts src m with
          | rd_err why => rd_err why
          | rd_ok fr =>
              match read_wheres src (Spec.rel_query.qb_gens_of fr)
                      (Spec.rel_query.qb_sks_of fr)
                      (Spec.base_instance_read.dedup where_pair_eqb
                         (rb_where b)) with
              | rd_err why => rd_err why
              | rd_ok eqs => rd_ok (Build_q_block fr eqs)
              end
          end
      end
    else rd_err be_not_target_entity.

  (* ---------------------------------------------------------------- *)
  (* Step 1d: one return clause (CQL: processAtt, plain term).         *)
  (* ---------------------------------------------------------------- *)

  (* ens: the blocks read so far, the current one included. *)
  Definition read_att (src dst : SCH) (ens : list (Name * QB))
      (en a : Name) (e : rw) : RD att_error tm :=
    match Spec.base_term_type.assoc_lookup Att_eq_dec (att_key en a)
            (sch_atts dst) with
    | None => rd_err ae_not_target_att
    | Some (aen, ty) =>
        match Spec.base_term_type.assoc_lookup Name_eq_dec aen ens with
        | None => rd_err (ae_no_block aen)
        | Some qb =>
            match read_term src (block_gens qb) (block_sks qb) e (s_ty ty) with
            | rd_err why => rd_err (ae_term why)
            | rd_ok t => rd_ok t
            end
        end
    end.

  Definition att_clause_eqb (p q : Name * rw) : bool :=
    (if Name_eq_dec (fst p) (fst q) then true else false) &&
    Spec.base_instance_read.raw_eqb Name_eq_dec (snd p) (snd q).

  (* The return clauses of one block, in order; a later clause for the
     same attribute replaces the earlier one. *)
  Fixpoint read_atts (src dst : SCH) (ens : list (Name * QB)) (en : Name)
      (cls : list (Name * rw)) (acc : list (Att * tm))
    : RD query_error (list (Att * tm)) :=
    match cls with
    | [] => rd_ok acc
    | (a, e) :: cls' =>
        match read_att src dst ens en a e with
        | rd_err why => rd_err (qe_att en a why)
        | rd_ok t => read_atts src dst ens en cls'
                       (put Att_eq_dec (att_key en a) t acc)
        end
    end.

  (* Step 1 over the kept blocks: ens and atts so far. *)
  Fixpoint pass_blocks (src dst : SCH) (bs : list raw_block)
      (ens : list (Name * QB)) (atts : list (Att * tm))
    : RD query_error (list (Name * QB) * list (Att * tm)) :=
    match bs with
    | [] => rd_ok (ens, atts)
    | b :: bs' =>
        match read_block src dst b with
        | rd_err why => rd_err (qe_block (rb_en b) why)
        | rd_ok qb =>
            let ens' := put Name_eq_dec (rb_en b) qb ens in
            match plain_atts (rb_atts b) with
            | None => rd_err qe_aggregation_left_out
            | Some cls =>
                match read_atts src dst ens' (rb_en b)
                        (Spec.base_instance_read.dedup att_clause_eqb cls)
                        atts with
                | rd_err why => rd_err why
                | rd_ok atts' => pass_blocks src dst bs' ens' atts'
                end
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Step 2: foreign-key clauses.                                      *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Term.hasTypeType. None where CQL throws (a variable). *)
  Fixpoint has_type_type (t : tm) : option bool :=
    match t with
    | t_var _ => None
    | t_sym _ _ => Some true
    | t_att _ _ => Some true
    | t_fk _ a => has_type_type a
    | t_gen _ => Some false
    | t_sk _ => Some true
    | t_obj _ _ => Some true
    end.

  (* The entries of one foreign-key clause, for the target foreign key
     k; gs / ks: the entity-sorted / type-sorted images so far. *)
  Fixpoint read_fk_body (src dst : SCH) (ens : list (Name * QB)) (k : Fk)
      (body : list (Name * rw)) (gs ks : list (Name * tm))
    : RD fk_error (list (Name * tm) * list (Name * tm)) :=
    match body with
    | [] => rd_ok (gs, ks)
    | (v, e) :: body' =>
        match Spec.base_term_type.assoc_lookup Fk_eq_dec k (sch_fks dst) with
        | None => rd_err fe_not_fk
        | Some (fsrc, ftgt) =>
            match Spec.base_term_type.assoc_lookup Name_eq_dec ftgt ens with
            | None => rd_err (fe_no_target_block ftgt)
            | Some tb =>
                match Spec.base_term_type.assoc_lookup Name_eq_dec v
                        (qb_from tb) with
                | None => rd_err (fe_not_from_var v)
                | Some vs =>
                    match Spec.base_term_type.assoc_lookup Name_eq_dec fsrc ens with
                    | None => rd_err (fe_no_source_block fsrc)
                    | Some sb =>
                        let req := match vs with
                                   | inl en => s_en en
                                   | inr ty => s_ty ty
                                   end in
                        match read_term src (block_gens sb) (block_sks sb) e req with
                        | rd_err why => rd_err (fe_term v why)
                        | rd_ok t =>
                            match has_type_type t with
                            | Some false =>
                                read_fk_body src dst ens k body'
                                  (put Name_eq_dec v t gs) ks
                            | Some true =>
                                read_fk_body src dst ens k body'
                                  gs (put Name_eq_dec v t ks)
                            | None => rd_err (fe_variable_image v)
                            end
                        end
                    end
                end
            end
        end
    end.

  Definition body_pair_eqb (p q : Name * rw) : bool :=
    (if Name_eq_dec (fst p) (fst q) then true else false) &&
    Spec.base_instance_read.raw_eqb Name_eq_dec (snd p) (snd q).

  (* Two foreign-key clauses are the same when they have the same name
     and the same entries as sets. CQL: Pair equality on (name, Trans),
     Trans.gens a set. *)
  Definition fk_clause_eqb (p q : Name * list (Name * rw)) : bool :=
    (if Name_eq_dec (fst p) (fst q) then true else false) &&
    forallb (fun x => existsb (body_pair_eqb x) (snd q)) (snd p) &&
    forallb (fun y => existsb (body_pair_eqb y) (snd p)) (snd q).

  (* The foreign-key clauses of the block of en, in order; a later
     clause for the same foreign key replaces the earlier one. *)
  Fixpoint read_fk_clauses (src dst : SCH) (ens : list (Name * QB))
      (en : Name) (cls : list (Name * list (Name * rw)))
      (acc : list (Fk * QF)) : RD query_error (list (Fk * QF)) :=
    match cls with
    | [] => rd_ok acc
    | (f, body) :: cls' =>
        match read_fk_body src dst ens (fk_key en f) body [] [] with
        | rd_err why => rd_err (qe_fk en f why)
        | rd_ok (gs, ks) =>
            read_fk_clauses src dst ens en cls'
              (put Fk_eq_dec (fk_key en f) (Build_q_fk gs ks) acc)
        end
    end.

  (* Step 2 over the kept blocks. *)
  Fixpoint pass_fks (src dst : SCH) (ens : list (Name * QB))
      (bs : list raw_block) (acc : list (Fk * QF))
    : RD query_error (list (Fk * QF)) :=
    match bs with
    | [] => rd_ok acc
    | b :: bs' =>
        match read_fk_clauses src dst ens (rb_en b)
                (Spec.base_instance_read.dedup fk_clause_eqb (rb_fks b))
                acc with
        | rd_err why => rd_err why
        | rd_ok acc' => pass_fks src dst ens bs' acc'
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The literal (CQL: QueryExpRaw.eval0 up to makeQuery2, with        *)
  (* query_remove_redundancy = false).                                 *)
  (* allow_agg: the global option allow_aggregation_unsafe.            *)
  (* ---------------------------------------------------------------- *)

  Definition read_query (allow_agg : bool) (R : raw_query)
    : RD query_error QRY :=
    let bs := kept_blocks (rq_blocks R) in
    if existsb block_has_agg bs then
      (if allow_agg then rd_err qe_aggregation_left_out
       else rd_err qe_aggregation_disabled)
    else
      match pass_blocks (rq_src R) (rq_dst R) bs [] [] with
      | rd_err why => rd_err why
      | rd_ok (ens, atts) =>
          match pass_fks (rq_src R) (rq_dst R) ens bs [] with
          | rd_err why => rd_err why
          | rd_ok fks => rd_ok (Build_query (rq_src R) (rq_dst R) ens atts fks)
          end
      end.

End EvalQueryRead.

Arguments Build_raw_agg {Name} _ _ _ _ _ _.
Arguments rr_term {Name} e.
Arguments rr_agg {Name} g.
Arguments Build_raw_block {Name} _ _ _ _ _.
Arguments rb_en {Name} _.
Arguments rb_from {Name} _.
Arguments rb_where {Name} _.
Arguments rb_atts {Name} _.
Arguments rb_fks {Name} _.
Arguments Build_raw_query {Name Sym Fk Att Obj} _ _ _.
Arguments rq_src {Name Sym Fk Att Obj} _.
Arguments rq_dst {Name Sym Fk Att Obj} _.
Arguments rq_blocks {Name Sym Fk Att Obj} _.
Arguments te_side {Name Sym Fk Att Obj} _.
Arguments te_none {Name Sym Fk Att Obj}.
Arguments te_ambiguous {Name Sym Fk Att Obj} _.
Arguments be_not_target_entity {Name Sym Fk Att Obj}.
Arguments be_two_bindings {Name Sym Fk Att Obj} _ _ _.
Arguments be_sort_undeclared {Name Sym Fk Att Obj} _ _.
Arguments be_equation {Name Sym Fk Att Obj} _ _ _.
Arguments ae_not_target_att {Name Sym Fk Att Obj}.
Arguments ae_no_block {Name Sym Fk Att Obj} _.
Arguments ae_term {Name Sym Fk Att Obj} _.
Arguments fe_not_fk {Name Sym Fk Att Obj}.
Arguments fe_no_target_block {Name Sym Fk Att Obj} _.
Arguments fe_not_from_var {Name Sym Fk Att Obj} _.
Arguments fe_no_source_block {Name Sym Fk Att Obj} _.
Arguments fe_term {Name Sym Fk Att Obj} _ _.
Arguments fe_variable_image {Name Sym Fk Att Obj} _.
Arguments qe_aggregation_disabled {Name Sym Fk Att Obj}.
Arguments qe_aggregation_left_out {Name Sym Fk Att Obj}.
Arguments qe_block {Name Sym Fk Att Obj} _ _.
Arguments qe_att {Name Sym Fk Att Obj} _ _ _.
Arguments qe_fk {Name Sym Fk Att Obj} _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_query_read.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* Filing of foreign-key images. CQL files an image under the
   entity-sorted or the type-sorted images by the image's own sort
   (hasTypeType); the query record (rel_query.v) holds qk_gens for the
   entity-sorted FROM variables and qk_sks for the type-sorted ones. On
   every literal that is read, the two agree: for the clause of a target
   foreign key k: e1 -> e2, each variable with an image in qk_gens is
   an entity-sorted FROM variable of the block of e2, and each variable
   with an image in qk_sks is a type-sorted one. *)
Definition read_query_fk_filing : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj)
         (k : Fk) (c : Spec.rel_query.q_fk Name Name Sym Fk Att Obj)
         (e1 e2 : Name)
         (b2 : Spec.rel_query.q_block Name Name Name Sym Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    Spec.base_term_type.maps_to (q_fks Q) k c ->
    Spec.base_term_type.maps_to (sch_fks (q_dst Q)) k (e1, e2) ->
    Spec.base_term_type.maps_to (q_ens Q) e2 b2 ->
    (forall v t, In (v, t) (qk_gens c) ->
       exists en, Spec.base_term_type.maps_to (qb_from b2) v (inl en)) /\
    (forall v t, In (v, t) (qk_sks c) ->
       exists ty, Spec.base_term_type.maps_to (qb_from b2) v (inr ty)).

(* The parts of the result that are copied or built from the blocks:
   the two schemas are the literal's; each target entity has at most
   one block, and that block is read from the last block written for
   that entity, which names a target entity. *)
Definition read_query_blocks : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    q_src Q = rq_src R /\
    q_dst Q = rq_dst R /\
    NoDup (map fst (q_ens Q)) /\
    (forall en qb, In (en, qb) (q_ens Q) ->
       In en (sch_ens (rq_dst R)) /\
       exists l1 b l2, rq_blocks R = l1 ++ b :: l2 /\ rb_en b = en /\
         (forall b', In b' l2 -> rb_en b' <> en) /\
         read_block Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
           Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
           (rq_src R) (rq_dst R) b = rd_ok qb).

(* ------------------------------------------------------------------ *)
(* Return terms, foreign-key images and refusal.                       *)
(* ------------------------------------------------------------------ *)

(* "t is the one and only reading of e with expected sort s", with the
   readings of base_instance_read (`reading`, stated without computing):
   the readings CQL's infer1x collects, with the FROM variables of the
   block as generators (gens) and labelled nulls (sks). A reading with
   expected sort s has sort s (exp_ok). *)
Definition unique_term_reading
    (Name Sym Fk Att Obj : Type)
    (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
    (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
    (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
    (Sc : Spec.base_schema.schema Name Name Name Sym Fk Att Obj)
    (gens sks : list (Name * Name))
    (e : Spec.base_instance_read.raw Name)
    (s : Spec.base_term_type.sort Name Name)
    (t : Spec.base_term.term Name Name Sym Fk Att Name Name Obj) : Prop :=
  let rdg := Spec.base_instance_read.reading Name Sym Fk Att Obj Name_eq_dec
               sym_name fk_key att_key parse Sc gens sks in
  rdg e (Some s) t s /\
  (forall t' s', rdg e (Some s) t' s' -> t' = t /\ s' = s).

(* One term (CQL: infer1x with no right side and an expected sort).
   When the readings can be listed (read_side answers), the term is
   accepted exactly when it has one and only one reading at the required
   sort, and the accepted term is that reading; no reading, or two or
   more, and it is refused. An exception while listing the readings
   (read_side refuses) is passed on unchanged. *)
Definition read_term_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (Sc : Spec.base_schema.schema Name Name Name Sym Fk Att Obj)
         (gens sks : list (Name * Name))
         (e : Spec.base_instance_read.raw Name)
         (s : Spec.base_term_type.sort Name Name),
    let side := Spec.base_instance_read.read_side Name Sym Fk Att Obj
                  Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                  sym_name fk_key att_key parse Sc gens sks e (Some s) in
    let rt := read_term Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                Sc gens sks e s in
    (forall t,
       rt = rd_ok t <->
       (exists cs, side = rd_ok cs) /\
       unique_term_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key
         att_key parse Sc gens sks e s t) /\
    (forall why, rt = rd_err (te_side why) <-> side = rd_err why).

(* Return clauses. On every literal that is read: each entry (a, t) of
   the result's return terms comes from a return clause n -> e of a kept
   block b with a = att_key (rb_en b) n; a is a target attribute of type
   ty whose entity aen has a block qb in the result, and t is the one
   and only reading of e at type ty in qb. Each return clause of a kept
   block has an entry, and no attribute has two entries. *)
Definition read_query_atts : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    let bs := kept_blocks Name Name_eq_dec (rq_blocks R) in
    (forall a t, In (a, t) (q_atts Q) ->
       exists b n e aen ty qb,
         In b bs /\ In (n, rr_term e) (rb_atts b) /\
         a = att_key (rb_en b) n /\
         Spec.base_term_type.assoc_lookup Att_eq_dec a (sch_atts (rq_dst R))
           = Some (aen, ty) /\
         Spec.base_term_type.assoc_lookup Name_eq_dec aen (q_ens Q) = Some qb /\
         unique_term_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key
           att_key parse (rq_src R)
           (block_gens Name Sym Fk Att Obj qb) (block_sks Name Sym Fk Att Obj qb)
           e (s_ty ty) t) /\
    (forall b n e, In b bs -> In (n, rr_term e) (rb_atts b) ->
       exists t, In (att_key (rb_en b) n, t) (q_atts Q)) /\
    NoDup (map fst (q_atts Q)).

(* Foreign-key images. On every literal that is read: each image (v, t)
   of the clause of k in the result (entity-sorted or type-sorted) comes
   from an entry v -> e of a clause f -> {... } of a kept block b with
   k = fk_key (rb_en b) f; k: fsrc -> ftgt is a target foreign key, v is
   a FROM variable of the block of ftgt with sort vs, and t is the one
   and only reading of e, in the block of fsrc, at the sort vs (an
   entity or a type, as v's sort is; CQL: required.reverse()). *)
Definition read_query_fk_images : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    let bs := kept_blocks Name Name_eq_dec (rq_blocks R) in
    forall k c v t,
      In (k, c) (q_fks Q) ->
      In (v, t) (qk_gens c) \/ In (v, t) (qk_sks c) ->
      exists b f body e fsrc ftgt qt vs qs,
        In b bs /\ In (f, body) (rb_fks b) /\ k = fk_key (rb_en b) f /\
        In (v, e) body /\
        Spec.base_term_type.assoc_lookup Fk_eq_dec k (sch_fks (rq_dst R))
          = Some (fsrc, ftgt) /\
        Spec.base_term_type.assoc_lookup Name_eq_dec ftgt (q_ens Q) = Some qt /\
        Spec.base_term_type.assoc_lookup Name_eq_dec v (qb_from qt) = Some vs /\
        Spec.base_term_type.assoc_lookup Name_eq_dec fsrc (q_ens Q) = Some qs /\
        unique_term_reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key
          att_key parse (rq_src R)
          (block_gens Name Sym Fk Att Obj qs) (block_sks Name Sym Fk Att Obj qs)
          e (match vs with inl en => s_en en | inr ty => s_ty ty end) t.

(* Refusal. With bs the kept blocks (the last written for each entity,
   in written order), the literal is refused exactly when one of these
   holds; which one is reported is not stated (CQL: hash order).
     (A) a kept block has an aggregate return clause;
     (B) a kept block cannot be read (read_block: its entity is not a
         target entity, a FROM variable has two sorts, a FROM sort is
         neither a source entity nor a source type, or a WHERE equation
         cannot be read);
     (C) a return clause n -> e of a kept block b names no target
         attribute att_key (rb_en b) n; or that attribute's entity aen
         has no block among b and the kept blocks before it; or it has
         one, which can be read, and e cannot be read against it at the
         attribute's type;
     (D) an entry v -> e of a foreign-key clause f of a kept block b: no
         target foreign key fk_key (rb_en b) f; or it is fsrc -> ftgt
         and ftgt has no kept block; or ftgt's block can be read and v
         is not one of its FROM variables; or v is, and fsrc has no kept
         block; or fsrc's block can be read and e cannot be read against
         it at v's sort.
   A clause or entry is read in the block it is checked against, so (C)
   and (D) only look into blocks that (B) does not refuse. *)
Definition read_query_refuses : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj),
    let src := rq_src R in
    let dst := rq_dst R in
    let bs := kept_blocks Name Name_eq_dec (rq_blocks R) in
    let rb := read_block Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse src dst in
    let rt := read_term Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse src in
    let gens_of := block_gens Name Sym Fk Att Obj in
    let sks_of := block_sks Name Sym Fk Att Obj in
    (exists err,
       read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
       = rd_err err)
    <->
    (* (A) *)
    (exists b, In b bs /\ block_has_agg Name b = true) \/
    (* (B) *)
    (exists b why, In b bs /\ rb b = rd_err why) \/
    (* (C) *)
    (exists l1 b l2 n e,
       bs = l1 ++ b :: l2 /\ In (n, rr_term e) (rb_atts b) /\
       match Spec.base_term_type.assoc_lookup Att_eq_dec
               (att_key (rb_en b) n) (sch_atts dst) with
       | None => True
       | Some (aen, ty) =>
           (forall b', In b' (l1 ++ [b]) -> rb_en b' <> aen) \/
           (exists b' qb' why,
              In b' (l1 ++ [b]) /\ rb_en b' = aen /\ rb b' = rd_ok qb' /\
              rt (gens_of qb') (sks_of qb') e (s_ty ty) = rd_err why)
       end) \/
    (* (D) *)
    (exists b f body v e,
       In b bs /\ In (f, body) (rb_fks b) /\ In (v, e) body /\
       match Spec.base_term_type.assoc_lookup Fk_eq_dec
               (fk_key (rb_en b) f) (sch_fks dst) with
       | None => True
       | Some (fsrc, ftgt) =>
           (forall b', In b' bs -> rb_en b' <> ftgt) \/
           (exists bt qt,
              In bt bs /\ rb_en bt = ftgt /\ rb bt = rd_ok qt /\
              match Spec.base_term_type.assoc_lookup Name_eq_dec v
                      (qb_from qt) with
              | None => True
              | Some vs =>
                  (forall b', In b' bs -> rb_en b' <> fsrc) \/
                  (exists bs' qs why,
                     In bs' bs /\ rb_en bs' = fsrc /\ rb bs' = rd_ok qs /\
                     rt (gens_of qs) (sks_of qs) e
                        (match vs with inl en => s_en en | inr ty => s_ty ty end)
                     = rd_err why)
              end)
       end).

(* ------------------------------------------------------------------ *)
(* Completeness of blocks and foreign-key images; one block.           *)
(* ------------------------------------------------------------------ *)

(* Blocks. On every literal that is read, each kept block has an entry
   for its entity in the result's blocks (CQL: ens0.put(p.en,...) for
   each block visited). *)
Definition read_query_blocks_complete : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    forall b, In b (kept_blocks Name Name_eq_dec (rq_blocks R)) ->
      exists qb, In (rb_en b, qb) (q_ens Q).

(* Foreign-key clauses. On every literal that is read: no foreign key
   has two clauses in the result; each foreign-key clause f -> {...} of
   a kept block b has a clause under fk_key (rb_en b) f (CQL:
   fks0.put(pp.first,...), also for an empty body); and each clause c
   in the result is the reading of one written clause f -> body of a
   kept block: the variables with an image in c are exactly the
   variables of body, no variable has two images, and each image (v, t)
   is the one and only reading of an entry v -> e of body, in the block
   of the foreign key's source, at v's sort in the block of its
   target. *)
Definition read_query_fk_complete : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (allow_agg : bool)
         (R : raw_query Name Sym Fk Att Obj)
         (Q : Spec.rel_query.query Name Name Name Sym Fk Att Name Fk Att Obj),
    read_query Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse allow_agg R
      = rd_ok Q ->
    let bs := kept_blocks Name Name_eq_dec (rq_blocks R) in
    NoDup (map fst (q_fks Q)) /\
    (forall b f body, In b bs -> In (f, body) (rb_fks b) ->
       exists c, In (fk_key (rb_en b) f, c) (q_fks Q)) /\
    (forall k c, In (k, c) (q_fks Q) ->
       NoDup (map fst (qk_gens c ++ qk_sks c)) /\
       exists b f body,
         In b bs /\ In (f, body) (rb_fks b) /\ k = fk_key (rb_en b) f /\
         (forall v,
            (exists e, In (v, e) body) <->
            (exists t, In (v, t) (qk_gens c ++ qk_sks c))) /\
         (forall v t, In (v, t) (qk_gens c ++ qk_sks c) ->
            exists e fsrc ftgt qt vs qs,
              In (v, e) body /\
              Spec.base_term_type.assoc_lookup Fk_eq_dec k (sch_fks (rq_dst R))
                = Some (fsrc, ftgt) /\
              Spec.base_term_type.assoc_lookup Name_eq_dec ftgt (q_ens Q)
                = Some qt /\
              Spec.base_term_type.assoc_lookup Name_eq_dec v (qb_from qt)
                = Some vs /\
              Spec.base_term_type.assoc_lookup Name_eq_dec fsrc (q_ens Q)
                = Some qs /\
              unique_term_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                fk_key att_key parse (rq_src R)
                (block_gens Name Sym Fk Att Obj qs)
                (block_sks Name Sym Fk Att Obj qs)
                e (match vs with inl en => s_en en | inr ty => s_ty ty end) t)).

(* One block (CQL: the target-entity test in eval0, then processBlock),
   stated from the FROM and WHERE clauses as written. With from the
   written FROM pairs v: s, ens / tys the source entities / types, fe
   the first pair written for each variable in order (CQL: toMapSafely
   into a LinkedHashMap), G the pairs of fe whose sort is a source
   entity and S the others (CQL: col.gens() / col.sks()), and "well
   formed" meaning: the block's entity is a target entity; no variable
   is written with two different sorts (CQL: putSafely, "Two distinct
   bindings"); every written sort is a source entity or a source type
   (else "From clause contains v:s, but s is not a source entity"):
     - the block is read as qb exactly when it is well formed, qb's
       FROM is fe with each sort marked as an entity when it is a source
       entity (tested first) and as a type otherwise, and qb's WHERE is
       the written equations, exact repeats removed (first kept), each
       read by base_instance_read.read_eq with G as generators and S as
       labelled nulls, in that order;
     - it is refused exactly when it is not well formed, or it is and
       some written WHERE equation cannot be read so;
     - it is refused as not naming a target entity exactly when its
       entity is not one (that test comes first). *)
Definition read_block_correct : Prop :=
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
         (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
         (src dst : Spec.base_schema.schema Name Name Name Sym Fk Att Obj)
         (b : raw_block Name),
    let from := rb_from b in
    let ens := sch_ens src in
    let tys := sig_sorts (ts_sig (sch_ts src)) in
    let fe := Spec.base_instance_read.first_entries Name_eq_dec from in
    let is_en := fun p : Name * Name =>
                   Spec.base_term_type.mem_dec Name_eq_dec (snd p) ens in
    let G := filter is_en fe in
    let S := filter (fun p => negb (is_en p)) fe in
    let req := Spec.base_instance_read.read_eq Name Sym Fk Att Obj
                 Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                 sym_name fk_key att_key parse src G S in
    let well :=
      In (rb_en b) (sch_ens dst) /\
      (forall v s1 s2, In (v, s1) from -> In (v, s2) from -> s1 = s2) /\
      (forall v s, In (v, s) from -> In s ens \/ In s tys) in
    let rb := read_block Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse src dst b in
    (forall qb,
       rb = rd_ok qb <->
       well /\
       Forall2 (fun (p : Name * Name) (x : Name * (Name + Name)) =>
                  fst x = fst p /\
                  ((In (snd p) ens /\ snd x = inl (snd p)) \/
                   (~ In (snd p) ens /\ snd x = inr (snd p))))
         fe (qb_from qb) /\
       Forall2 (fun p q => req (fst p) (snd p) = rd_ok (ieq_lhs q, ieq_rhs q))
         (Spec.base_instance_read.dedup
            (where_pair_eqb Name Name_eq_dec) (rb_where b))
         (qb_where qb)) /\
    ((exists why, rb = rd_err why) <->
     ~ well \/
     (well /\ exists l r why, In (l, r) (rb_where b) /\ req l r = rd_err why)) /\
    (rb = rd_err be_not_target_entity <-> ~ In (rb_en b) (sch_ens dst)).
