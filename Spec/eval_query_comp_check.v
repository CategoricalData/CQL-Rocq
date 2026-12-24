(* Piece eval-query-comp-check: when CQL refuses the composite query
   [ Q1; Q2 ] (CQL: QueryExpCompose.type and the two "Cannot compose
   with aggregation" tests of doCompose / transT).
   Given Q1: S -> T and Q2: T' -> U, CQL
     1. at typing, refuses unless the target schema expression of Q1
        and the source schema expression of Q2, each resolved, are
        equal ("Cannot compose: target of first,... is not the same as
        source of second,..."); the composite is then typed (source
        expression of Q1, target expression of Q2);
     2. at evaluation, refuses ("Cannot compose with aggregation")
        when an attribute of U is given by an aggregate in Q2, or when
        transT, carrying a term of Q2 over to S, meets an attribute of
        T that Q1 gives by an aggregate. An aggregate of Q1 that no
        such term mentions is not refused.
   Otherwise the answer is the composite of eval_query_comp.v
   (query_comp), or its failure.
   The schema expressions are taken as written and resolved (qcc_sx);
   the schema records inside Q1 and Q2 are not compared (CQL's
   doCompose compares none). Which attributes are aggregates is passed
   in as two lists, since the query record of rel_query.v holds only
   the attributes given by terms.
   Not here: the composite itself (eval-query-comp), the checks the
   Query constructor runs on the composite (eval-query-check),
   redundancy removal (eval-query-redundancy), the global option
   allow_aggregation_unsafe (refused when a query literal is evaluated,
   before composition), options.
   Sources: CQL QueryExpCompose
   type, eval0, doCompose lines 198-313, transT; CqlTyping.eq;
   SchExpVar/SchExpRaw/SchExpLit/SchExpCod resolve and equals;
   QueryExpVar/QueryExpRaw/QueryExpId/QueryExpRawSimple type; Query
   atts, Chc; QueryExpComposeTest.*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_shape Spec.rel_query Spec.eval_query_comp.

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
(* A schema expression, resolved.  CQL: SchExp after resolve           *)
(* (CqlTyping.eq).                                                     *)
(* ------------------------------------------------------------------ *)

(* What CqlTyping.eq compares: each schema expression after resolve.
   A schema name (SchExpVar) is followed to the expression it is bound
   to and that is resolved in turn, so no name remains.  The forms:
     qsx_lit    a schema literal (SchExpRaw; resolve returns it): its
                fields as written, the record sch_xp of
                base_transform_shape.v;
     qsx_cod    the target of a `simple` query (SchExpCod; resolve
                returns it): the query expression it holds, of type QE;
     qsx_other  any other form, of type OX (among them a schema
                constant, SchExpLit, whose resolve returns it).
   Every equals quoted begins with getClass() != obj.getClass(), so two
   different forms are never equal. *)
Inductive qcc_sx (TE IM OK OV NM RT QE OX : Type) : Type :=
| qsx_lit   (x : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| qsx_cod   (q : QE)
| qsx_other (o : OX).

Arguments qsx_lit   {TE IM OK OV NM RT QE OX} x.
Arguments qsx_cod   {TE IM OK OV NM RT QE OX} q.
Arguments qsx_other {TE IM OK OV NM RT QE OX} o.

(* Why [ Q1; Q2 ] is refused.
     qcc_mismatch x1 x2  the target expression x1 of Q1 is not the
                         source expression x2 of Q2 (typing: "Cannot
                         compose: target of first, x1 is not the same
                         as source of second, x2")
     qcc_agg2 a          the attribute a of U is given by an aggregate
                         in Q2 ("Cannot compose with aggregation",
                         doCompose line 305)
     qcc_agg1 a          transT met the attribute a of T, given by an
                         aggregate in Q1 ("Cannot compose with
                         aggregation", transT line 340)
     qcc_comp er         the composite could not be built
                         (query_comp's failure er) *)
Inductive qcc_error (SX Att2 Att3 QCE : Type) : Type :=
| qcc_mismatch (x1 x2 : SX)
| qcc_agg2 (a : Att3)
| qcc_agg1 (a : Att2)
| qcc_comp (er : QCE).

Arguments qcc_mismatch {SX Att2 Att3 QCE} x1 x2.
Arguments qcc_agg2     {SX Att2 Att3 QCE} a.
Arguments qcc_agg1     {SX Att2 Att3 QCE} a.
Arguments qcc_comp     {SX Att2 Att3 QCE} er.

Section EvalQueryCompCheck.

  (* The types of eval_query_comp.v: Q1: query from S to T, Q2: query
     from T to U.
       V     names of variables (CQL: String)
       Ty    types of the typeside
       En1 Fk1 Att1   entities, foreign keys, attributes of S
       En2 Fk2 Att2   those of T
       En3 Fk3 Att3   those of U
       Sym   typeside function symbols
       Obj   external values. LEFT OPEN, as in base_term.v.
       Cls   classes of external values. LEFT OPEN, as in
             base_term_type.v. *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.

  (* The parts of a resolved schema expression.
       TE IM OK OV NM RT  the field types of sch_xp
                          (base_transform_shape.v)
       QE                 query expressions (CQL: QueryExp)
       OX                 the other resolved forms of a schema
                          expression *)
  Variables TE IM OK OV NM RT QE OX : Type.

  Local Abbreviation Q1T :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation Q2T :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation Q3T :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj).
  Local Abbreviation tm2 := (Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation eq2 := (Spec.rel_query.q_eq V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation B2 := (Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation SX := (qcc_sx TE IM OK OV NM RT QE OX).
  Local Abbreviation QCE :=
    (Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation ERR := (qcc_error SX Att2 Att3 QCE).

  (* What query_comp is given (eval_query_comp.v), passed on unchanged. *)
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable hs_order : list V -> list V.

  Variable V_eq_dec    : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.

  (* The deciders of the fields of sch_xp (CQL: TyExp.equals,
     SchExp.equals, String.equals, String.equals, String.equals,
     RawTerm.equals). *)
  Variable TE_eq_dec : forall x z : TE, {x = z} + {x <> z}.
  Variable IM_eq_dec : forall x z : IM, {x = z} + {x <> z}.
  Variable OK_eq_dec : forall x z : OK, {x = z} + {x <> z}.
  Variable OV_eq_dec : forall x z : OV, {x = z} + {x <> z}.
  Variable NM_eq_dec : forall x z : NM, {x = z} + {x <> z}.
  Variable RT_eq_dec : forall x z : RT, {x = z} + {x <> z}.

  (* The equality of two query expressions (CQL: QueryExp.equals, used
     by SchExpCod.equals) and of two other resolved schema expressions
     (CQL: the equals of that form).  Given as hypotheses. *)
  Variable qe_eqb : QE -> QE -> bool.
  Variable ox_eqb : OX -> OX -> bool.

  (* ---------------------------------------------------------------- *)
  (* Refusal 1: the middle schema expressions (typing).                *)
  (* ---------------------------------------------------------------- *)

  (* CqlTyping.eq on two resolved expressions: the same form, and that
     form's equals (SchExpRaw.equals is sch_xp_same). *)
  Definition qcc_sx_same (x1 x2 : SX) : Prop :=
    match x1, x2 with
    | qsx_lit a, qsx_lit b => Spec.base_transform_shape.sch_xp_same a b
    | qsx_cod a, qsx_cod b => qe_eqb a b = true
    | qsx_other a, qsx_other b => ox_eqb a b = true
    | _, _ => False
    end.

  Definition qcc_sx_sameb (x1 x2 : SX) : bool :=
    match x1, x2 with
    | qsx_lit a, qsx_lit b =>
        Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
          OV_eq_dec NM_eq_dec RT_eq_dec a b
    | qsx_cod a, qsx_cod b => qe_eqb a b
    | qsx_other a, qsx_other b => ox_eqb a b
    | _, _ => false
    end.

  (* QueryExpCompose.type: t1 the type of Q1, t2 that of Q2, each a
     pair (source expression, target expression), resolved.  Refused
     unless Q1's target and Q2's source are the same; then the type of
     the composite is (Q1's source, Q2's target). *)
  Definition qcc_type (t1 t2 : SX * SX) : (SX * SX) + ERR :=
    if qcc_sx_sameb (snd t1) (fst t2)
    then inl (fst t1, snd t2)
    else inr (qcc_mismatch (snd t1) (fst t2)).

  (* ---------------------------------------------------------------- *)
  (* Refusal 2: aggregation (evaluation).                              *)
  (* ---------------------------------------------------------------- *)

  (* The attributes of T that transT meets when it carries the term t
     of Q2 over to S: transT keeps an external value, goes into the
     arguments of a function symbol in order, and at an attribute a
     applied to a path tests Q1's entry for a (line 340) without going
     further into the path; a labelled null holds no attribute.  Any
     other head makes transT fail (Util.anomaly), so it is met by no
     test. *)
  Fixpoint qcc_reach_t (t : tm2) : list Att2 :=
    match t with
    | Spec.base_term.t_sym _ args =>
        let fix go (l : list tm2) : list Att2 :=
          match l with
          | [] => []
          | x :: l' => qcc_reach_t x ++ go l'
          end in
        go args
    | Spec.base_term.t_att a _ => [a]
    | _ => []
    end.

  (* The WHERE equation q of the block b2 of Q2: transT carries both sides
     when the sort of the left side, in b2, is a type (doCompose lines
     198-248: q2.ens.get(En).type(eq.first), the else branch).  The
     sort is the one query_comp reads (qc_q2_type). *)
  Definition qcc_reach_eq (Q2 : Q2T) (b2 : B2) (q : eq2) : list Att2 :=
    match Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
            Obj Cls mid_java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
            Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 b2
            (Spec.base_instance.ieq_lhs q) with
    | Spec.base_term_type.type_ok (Spec.base_term_type.s_ty _) =>
        qcc_reach_t (Spec.base_instance.ieq_lhs q)
        ++ qcc_reach_t (Spec.base_instance.ieq_rhs q)
    | _ => []
    end.

  (* The WHERE loop: every equation of the Q2 block of every entity of
     U, in U's order. *)
  Definition qcc_reach_eqs (Q2 : Q2T) : list Att2 :=
    concat (map (fun e : En3 =>
                   match Spec.rel_query.q_block_of En3_eq_dec Q2 e with
                   | None => []
                   | Some b2 =>
                       concat (map (qcc_reach_eq Q2 b2)
                                 (Spec.rel_query.qb_where b2))
                   end)
              (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2))).

  (* The foreign key k: e1 -> e2 of U (doCompose lines 256-301):
     transT carries Q2's image, in k's clause, of each type-sorted FROM
     variable of the Q2 block of e2 (line 289). *)
  Definition qcc_reach_fk (Q2 : Q2T) (k : Fk3) (e2 : En3) : list Att2 :=
    match Spec.rel_query.q_fk_of Fk3_eq_dec Q2 k,
          Spec.rel_query.q_block_of En3_eq_dec Q2 e2 with
    | Some h, Some b2 =>
        concat (map (fun p : V * Ty =>
                       match Spec.base_term_type.assoc_lookup V_eq_dec (fst p)
                               (Spec.rel_query.qk_sks h) with
                       | Some t => qcc_reach_t t
                       | None => []
                       end)
                  (Spec.rel_query.qb_sks_of
                     (Spec.eval_query_comp.qc_dedup V_eq_dec []
                        (Spec.rel_query.qb_from b2))))
    | _, _ => []
    end.

  (* The foreign-key loop: every foreign key of U, in U's order. *)
  Definition qcc_reach_fks (Q2 : Q2T) : list Att2 :=
    concat (map (fun p : Fk3 * (En3 * En3) =>
                   qcc_reach_fk Q2 (fst p) (snd (snd p)))
              (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2))).

  (* The attribute a of U (doCompose line 310): transT carries Q2's
     return term for a. *)
  Definition qcc_reach_att (Q2 : Q2T) (a : Att3) : list Att2 :=
    match Spec.rel_query.q_att_of Att3_eq_dec Q2 a with
    | Some h => qcc_reach_t h
    | None => []
    end.

  (* Every attribute of T that transT meets in composing with Q2. *)
  Definition qcc_reached (Q2 : Q2T) : list Att2 :=
    qcc_reach_eqs Q2 ++ qcc_reach_fks Q2
    ++ concat (map (fun p : Att3 * (En3 * Ty) => qcc_reach_att Q2 (fst p))
                 (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2))).

  (* The first attribute of l that Q1 gives by an aggregate. *)
  Definition qcc_first_agg1 (ag1 : list Att2) (l : list Att2) : option Att2 :=
    find (fun a => Spec.base_term_type.mem_dec Att2_eq_dec a ag1) l.

  (* The aggregation refusal, if any, in doCompose's order: the WHERE
     loop, the foreign-key loop, then for each attribute a of U, Q2's
     entry for a (line 304) and then the attributes transT meets in
     Q2's return term for a.
     ag1: the attributes of T that Q1 gives by an aggregate; ag2: the
     attributes of U that Q2 gives by an aggregate (CQL: the entries of
     q1.atts, q2.atts that are not.left). *)
  Definition qcc_agg_scan (ag1 : list Att2) (ag2 : list Att3) (Q2 : Q2T)
    : option ERR :=
    match qcc_first_agg1 ag1 (qcc_reach_eqs Q2 ++ qcc_reach_fks Q2) with
    | Some a => Some (qcc_agg1 a)
    | None =>
        let fix go (l : list (Att3 * (En3 * Ty))) : option ERR :=
          match l with
          | [] => None
          | p :: l' =>
              if Spec.base_term_type.mem_dec Att3_eq_dec (fst p) ag2
              then Some (qcc_agg2 (fst p))
              else match qcc_first_agg1 ag1 (qcc_reach_att Q2 (fst p)) with
                   | Some a => Some (qcc_agg1 a)
                   | None => go l'
                   end
          end in
        go (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2))
    end.

  (* ---------------------------------------------------------------- *)
  (* The whole: typing, then evaluation.                               *)
  (* ---------------------------------------------------------------- *)

  (* query_comp of eval_query_comp.v, its failure wrapped. *)
  Definition qcc_comp_result (Q1 : Q1T) (Q2 : Q2T) : Q3T + ERR :=
    match Spec.eval_query_comp.query_comp mid_java_tys obj_test nm y
            ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec
            Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
            Att3_eq_dec Q1 Q2 with
    | inl Q => inl Q
    | inr er => inr (qcc_comp er)
    end.

  (* [ Q1; Q2 ]: X1 the resolved target expression of Q1, X2 the
     resolved source expression of Q2; ag1, ag2 the aggregated
     attributes of Q1 and Q2.  Refused at typing unless X1 and X2 are
     the same; then refused for aggregation if qcc_agg_scan finds one;
     otherwise query_comp's answer. *)
  Definition qcc_check (ag1 : list Att2) (ag2 : list Att3) (X1 X2 : SX)
    (Q1 : Q1T) (Q2 : Q2T) : Q3T + ERR :=
    if qcc_sx_sameb X1 X2
    then match qcc_agg_scan ag1 ag2 Q2 with
         | Some er => inr er
         | None => qcc_comp_result Q1 Q2
         end
    else inr (qcc_mismatch X1 X2).

  (* ---------------------------------------------------------------- *)
  (* The propositions, inside the section.                             *)
  (* ---------------------------------------------------------------- *)

  (* The boolean comparison decides the comparison. *)
  Definition qcc_sx_sameb_prop : Prop :=
    forall x1 x2 : SX, qcc_sx_sameb x1 x2 = true <-> qcc_sx_same x1 x2.

  (* Typing: refused with the two middle expressions when they differ;
     otherwise the composite is typed (Q1's source, Q2's target). *)
  Definition qcc_type_prop : Prop :=
    forall t1 t2 : SX * SX,
      (~ qcc_sx_same (snd t1) (fst t2) ->
         qcc_type t1 t2 = inr (qcc_mismatch (snd t1) (fst t2)))
      /\ (qcc_sx_same (snd t1) (fst t2) ->
            qcc_type t1 t2 = inl (fst t1, snd t2)).

  (* An aggregation refusal names a real culprit: an attribute of U
     that Q2 aggregates, or an attribute of T that transT meets and Q1
     aggregates. *)
  Definition qcc_agg_true (ag1 : list Att2) (ag2 : list Att3) (Q2 : Q2T)
    (er : ERR) : Prop :=
    match er with
    | qcc_agg2 a =>
        In a (map fst (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)))
        /\ In a ag2
    | qcc_agg1 a => In a (qcc_reached Q2) /\ In a ag1
    | _ => False
    end.

  (* Middle expressions that differ are refused, whatever the queries
     and aggregates. *)
  Definition qcc_mismatch_prop : Prop :=
    forall ag1 ag2 (X1 X2 : SX) (Q1 : Q1T) (Q2 : Q2T),
      ~ qcc_sx_same X1 X2 ->
      qcc_check ag1 ag2 X1 X2 Q1 Q2 = inr (qcc_mismatch X1 X2).

  (* With the same middle expressions, an aggregated attribute of U in
     Q2, or an aggregated attribute of T in Q1 that transT meets, is
     refused, with an aggregation refusal that names one of them. *)
  Definition qcc_agg_prop : Prop :=
    forall ag1 ag2 (X1 X2 : SX) (Q1 : Q1T) (Q2 : Q2T),
      qcc_sx_same X1 X2 ->
      ((exists a, In a (map fst (Spec.base_schema.sch_atts
                                   (Spec.rel_query.q_dst Q2)))
                  /\ In a ag2)
       \/ (exists a, In a (qcc_reached Q2) /\ In a ag1)) ->
      exists er, qcc_check ag1 ag2 X1 X2 Q1 Q2 = inr er
                 /\ qcc_agg_true ag1 ag2 Q2 er.

  (* With the same middle expressions, no aggregated attribute of U in
     Q2 and no aggregated attribute of T met by transT, the answer is
     query_comp's: the composite, or query_comp's failure. *)
  Definition qcc_accept_prop : Prop :=
    forall ag1 ag2 (X1 X2 : SX) (Q1 : Q1T) (Q2 : Q2T),
      qcc_sx_same X1 X2 ->
      (forall a, In a (map fst (Spec.base_schema.sch_atts
                                  (Spec.rel_query.q_dst Q2)))
                 -> ~ In a ag2) ->
      (forall a, In a (qcc_reached Q2) -> ~ In a ag1) ->
      qcc_check ag1 ag2 X1 X2 Q1 Q2 = qcc_comp_result Q1 Q2.

End EvalQueryCompCheck.

(* ------------------------------------------------------------------ *)
(* The propositions, closed.                                           *)
(* ------------------------------------------------------------------ *)

(* The boolean comparison of two resolved schema expressions decides
   qcc_sx_same. *)
Definition qcc_sx_sameb_correct : Prop :=
  forall (TE IM OK OV NM RT QE OX : Type)
    (TE_eq_dec : forall x z : TE, {x = z} + {x <> z})
    (IM_eq_dec : forall x z : IM, {x = z} + {x <> z})
    (OK_eq_dec : forall x z : OK, {x = z} + {x <> z})
    (OV_eq_dec : forall x z : OV, {x = z} + {x <> z})
    (NM_eq_dec : forall x z : NM, {x = z} + {x <> z})
    (RT_eq_dec : forall x z : RT, {x = z} + {x <> z})
    (qe_eqb : QE -> QE -> bool) (ox_eqb : OX -> OX -> bool),
  @qcc_sx_sameb_prop TE IM OK OV NM RT QE OX
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.

(* Typing (QueryExpCompose.type): refused with the two middle
   expressions when they are not the same; otherwise typed (Q1's
   source, Q2's target). *)
Definition qcc_type_correct : Prop :=
  forall (V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (TE IM OK OV NM RT QE OX : Type)
    (TE_eq_dec : forall x z : TE, {x = z} + {x <> z})
    (IM_eq_dec : forall x z : IM, {x = z} + {x <> z})
    (OK_eq_dec : forall x z : OK, {x = z} + {x <> z})
    (OV_eq_dec : forall x z : OV, {x = z} + {x <> z})
    (NM_eq_dec : forall x z : NM, {x = z} + {x <> z})
    (RT_eq_dec : forall x z : RT, {x = z} + {x <> z})
    (qe_eqb : QE -> QE -> bool) (ox_eqb : OX -> OX -> bool),
  @qcc_type_prop V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    TE IM OK OV NM RT QE OX
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec qe_eqb ox_eqb.

(* Refused: middle expressions that are not the same, whatever the
   queries and their aggregates. *)
Definition qcc_refuses_mismatch : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (TE IM OK OV NM RT QE OX : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (TE_eq_dec : forall x z : TE, {x = z} + {x <> z})
    (IM_eq_dec : forall x z : IM, {x = z} + {x <> z})
    (OK_eq_dec : forall x z : OK, {x = z} + {x <> z})
    (OV_eq_dec : forall x z : OV, {x = z} + {x <> z})
    (NM_eq_dec : forall x z : NM, {x = z} + {x <> z})
    (RT_eq_dec : forall x z : RT, {x = z} + {x <> z})
    (qe_eqb : QE -> QE -> bool) (ox_eqb : OX -> OX -> bool),
  @qcc_mismatch_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    qe_eqb ox_eqb.

(* Refused: same middle expressions, and an attribute of U that Q2
   gives by an aggregate, or an attribute of T that Q1 gives by an
   aggregate and transT meets; the refusal names one such attribute. *)
Definition qcc_refuses_aggregation : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (TE IM OK OV NM RT QE OX : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (TE_eq_dec : forall x z : TE, {x = z} + {x <> z})
    (IM_eq_dec : forall x z : IM, {x = z} + {x <> z})
    (OK_eq_dec : forall x z : OK, {x = z} + {x <> z})
    (OV_eq_dec : forall x z : OV, {x = z} + {x <> z})
    (NM_eq_dec : forall x z : NM, {x = z} + {x <> z})
    (RT_eq_dec : forall x z : RT, {x = z} + {x <> z})
    (qe_eqb : QE -> QE -> bool) (ox_eqb : OX -> OX -> bool),
  @qcc_agg_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    qe_eqb ox_eqb.

(* Accepted by this check: same middle expressions, no attribute of U
   given by an aggregate in Q2, no attribute of T met by transT given
   by an aggregate in Q1; the answer is then query_comp's (the
   composite, or query_comp's own failure). *)
Definition qcc_accepts : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (TE IM OK OV NM RT QE OX : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (TE_eq_dec : forall x z : TE, {x = z} + {x <> z})
    (IM_eq_dec : forall x z : IM, {x = z} + {x <> z})
    (OK_eq_dec : forall x z : OK, {x = z} + {x <> z})
    (OV_eq_dec : forall x z : OV, {x = z} + {x <> z})
    (NM_eq_dec : forall x z : NM, {x = z} + {x <> z})
    (RT_eq_dec : forall x z : RT, {x = z} + {x <> z})
    (qe_eqb : QE -> QE -> bool) (ox_eqb : OX -> OX -> bool),
  @qcc_accept_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    TE IM OK OV NM RT QE OX
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    qe_eqb ox_eqb.
