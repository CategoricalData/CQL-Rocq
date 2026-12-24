(* Piece eval-query-redundancy: removing redundant FROM variables from a
   query, as CQL's Query.makeQuery2 does when the option
   query_remove_redundancy is true (CQL: Query.makeQuery2,
   removeRedundantVars, findRedundant, findRedundantT, elimRedundant;
   Query.java lines 262-306, 333-353, 431-509, 578-605).
   A FROM variable v of the block of a target entity is redundant when a
   WHERE equation of that block has v on one side; v is then dropped
   from the block and the other side is put in its place everywhere in
   the block, in the return terms of the entity's attributes, and in the
   clauses of the foreign keys that touch the entity.
   The function follows the code, including where the code and its help
   text disagree (see the notes on each definition):
     - a type-sorted variable on the LEFT of an equation is removed with
       no "v notin e" test (Query.java lines 582-583);
     - the images of type-sorted variables in foreign-key clauses are
       left as they were given (Query.java line 302 passes map2, not
       the updated b.sks; CQL Issue 54).
   This file is the function on a query value of rel_query.v. Not here:
   reading the option from text, the per-block options, aggregates
   (rel_query.v holds none), and every check the Query constructor runs
   on the result (totality, blocks, transforms: eval-query-check).*)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.rel_query.

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* Why removal stopped without a query.
     qr_no_att a      a return term is given for a, but a is not an
                      attribute of the target schema. CQL: line 441,
                      b.dst.atts.get(att2).first on a missing key (a
                      NullPointerException).
     qr_no_fk k       a clause is given for k, but k is not a foreign key
                      of the target schema. CQL: line 456,
                      b.dst.fks.get(fk2).first on a missing key.
     qr_out_of_steps  the step limit ran out: more variables were to be
                      removed than the limit allows. CQL has no limit
                      (the loops of lines 335 and 338 are for (;;)). *)
Inductive qr_error (Fk2 Att2 : Type) : Type :=
| qr_no_att (a : Att2)
| qr_no_fk (k : Fk2)
| qr_out_of_steps.

Arguments qr_no_att {Fk2 Att2} a.
Arguments qr_no_fk {Fk2 Att2} k.
Arguments qr_out_of_steps {Fk2 Att2}.

Section EvalQueryRedundancy.

  (* What a query is built from, as in rel_query.v.
       V     names of FROM variables (CQL: String)
       Ty    types                   (CQL: Ty)
       En1   source entities         (CQL: En1)
       Sym   function symbols        (CQL: Sym)
       Fk1   source foreign keys     (CQL: Fk1)
       Att1  source attributes       (CQL: Att1)
       En2   target entities         (CQL: En2)
       Fk2   target foreign keys     (CQL: Fk2)
       Att2  target attributes       (CQL: Att2)
       Obj   external values. LEFT OPEN, as in base_term.v. *)
  Context {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

  (* Equality tests. CQL compares names with equals, and terms with
     equals, which on its hash-consed terms is equals2 (Term.java lines
     545-585, 884-898, 1371-1412): term_eqb of base_term.v. *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Let qterm : Type := Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj.
  Let qeq : Type := Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj.
  Let qblock : Type := Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj.
  Let qfk : Type := Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj.
  Let qry : Type :=
    Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.

  (* ---------------------------------------------------------------- *)
  (* Terms: replacing a generator or a labelled null, and occurrence.  *)
  (* ---------------------------------------------------------------- *)

  (* t with every generator v replaced by r.
     CQL: t.replaceHead(Head.GenHead(v), Collections.emptyList(), r)
     (Term.java lines 1006-1032): a variable is returned as it is; the
     arguments are replaced first; a term whose head is GenHead(v) is
     replaced by r.subst(empty map), which is r (line 1058). *)
  Fixpoint qr_replace_gen (v : V) (r : qterm) (t : qterm) {struct t}
    : qterm :=
    match t with
    | Spec.base_term.t_var x => Spec.base_term.t_var x
    | Spec.base_term.t_sym f ts =>
        Spec.base_term.t_sym f
          ((fix go (l : list qterm) : list qterm :=
              match l with
              | [] => []
              | u :: l' => qr_replace_gen v r u :: go l'
              end) ts)
    | Spec.base_term.t_att a u => Spec.base_term.t_att a (qr_replace_gen v r u)
    | Spec.base_term.t_fk k u => Spec.base_term.t_fk k (qr_replace_gen v r u)
    | Spec.base_term.t_gen g =>
        if V_eq_dec g v then r else Spec.base_term.t_gen g
    | Spec.base_term.t_sk s => Spec.base_term.t_sk s
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    end.

  (* t with every labelled null v replaced by r.
     CQL: t.replaceHead(Head.SkHead(v), Collections.emptyList(), r). *)
  Fixpoint qr_replace_sk (v : V) (r : qterm) (t : qterm) {struct t}
    : qterm :=
    match t with
    | Spec.base_term.t_var x => Spec.base_term.t_var x
    | Spec.base_term.t_sym f ts =>
        Spec.base_term.t_sym f
          ((fix go (l : list qterm) : list qterm :=
              match l with
              | [] => []
              | u :: l' => qr_replace_sk v r u :: go l'
              end) ts)
    | Spec.base_term.t_att a u => Spec.base_term.t_att a (qr_replace_sk v r u)
    | Spec.base_term.t_fk k u => Spec.base_term.t_fk k (qr_replace_sk v r u)
    | Spec.base_term.t_gen g => Spec.base_term.t_gen g
    | Spec.base_term.t_sk s =>
        if V_eq_dec s v then r else Spec.base_term.t_sk s
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    end.

  (* First the generator v, then the labelled null v, each replaced by r,
     in that order (so a labelled null v inside r is replaced too).
     CQL: x.replaceHead(Head.GenHead(v), [], term.convert())
.replaceHead(Head.SkHead(v), [], term.convert())
     (Query.java lines 448-449 and 492-496). *)
  Definition qr_replace_both (v : V) (r : qterm) (t : qterm) : qterm :=
    qr_replace_sk v r (qr_replace_gen v r t).

  (* Does the generator v occur in t?  CQL: t.gens().contains(v)
     (Term.java lines 1092-1101, 1180-1184; variables contribute none). *)
  Fixpoint qr_gen_occurs (v : V) (t : qterm) {struct t} : bool :=
    match t with
    | Spec.base_term.t_var _ => false
    | Spec.base_term.t_sym _ ts =>
        (fix go (l : list qterm) : bool :=
           match l with
           | [] => false
           | u :: l' => qr_gen_occurs v u || go l'
           end) ts
    | Spec.base_term.t_att _ u => qr_gen_occurs v u
    | Spec.base_term.t_fk _ u => qr_gen_occurs v u
    | Spec.base_term.t_gen g => if V_eq_dec g v then true else false
    | Spec.base_term.t_sk _ => false
    | Spec.base_term.t_obj _ _ => false
    end.

  (* Does the labelled null v occur in t?  CQL: t.sks().contains(v)
     (Term.java lines 1086-1090, 1103-1113). *)
  Fixpoint qr_sk_occurs (v : V) (t : qterm) {struct t} : bool :=
    match t with
    | Spec.base_term.t_var _ => false
    | Spec.base_term.t_sym _ ts =>
        (fix go (l : list qterm) : bool :=
           match l with
           | [] => false
           | u :: l' => qr_sk_occurs v u || go l'
           end) ts
    | Spec.base_term.t_att _ u => qr_sk_occurs v u
    | Spec.base_term.t_fk _ u => qr_sk_occurs v u
    | Spec.base_term.t_gen _ => false
    | Spec.base_term.t_sk s => if V_eq_dec s v then true else false
    | Spec.base_term.t_obj _ _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Finding a redundant variable.                                     *)
  (* ---------------------------------------------------------------- *)

  (* The candidate an entity-sorted equation gives, if any.
     CQL, findRedundant (Query.java lines 597-601):
       if (eq.lhs.gen() != null && !eq.rhs.gens().contains(eq.lhs.gen()))
         -> (lhs generator, rhs)
       else if (eq.rhs.gen() != null && !eq.lhs.gens().contains(eq.rhs.gen()))
         -> (rhs generator, lhs).
     Only the generators of the other side are looked at. *)
  Definition qr_gen_cand (e : qeq) : option (V * qterm) :=
    let l := Spec.base_instance.ieq_lhs e in
    let r := Spec.base_instance.ieq_rhs e in
    match
      match l with
      | Spec.base_term.t_gen v =>
          if qr_gen_occurs v r then None else Some (v, r)
      | _ => None
      end
    with
    | Some p => Some p
    | None =>
        match r with
        | Spec.base_term.t_gen v =>
            if qr_gen_occurs v l then None else Some (v, l)
        | _ => None
        end
    end.

  (* The candidate a type-sorted equation gives, if any.
     CQL, findRedundantT (Query.java lines 582-587):
       if (eq.lhs.sk() != null)
         -> (lhs labelled null, rhs)              [no "not in" test]
       else if (eq.rhs.sk() != null && !eq.lhs.sks().contains(eq.rhs.sk()))
         -> (rhs labelled null, lhs).
     As in the code, the left case has no test that v does not occur in
     the right side, unlike the help text ("v notin e"). *)
  Definition qr_sk_cand (e : qeq) : option (V * qterm) :=
    let l := Spec.base_instance.ieq_lhs e in
    let r := Spec.base_instance.ieq_rhs e in
    match l with
    | Spec.base_term.t_sk v => Some (v, r)
    | _ =>
        match r with
        | Spec.base_term.t_sk v =>
            if qr_sk_occurs v l then None else Some (v, l)
        | _ => None
        end
    end.

  (* The first equation of the list that gives a candidate, and that
     candidate. CQL: the inner loop over b.ens.get(en2).second. *)
  Fixpoint qr_first_cand (cand : qeq -> option (V * qterm)) (eqs : list qeq)
    : option (V * qterm) :=
    match eqs with
    | [] => None
    | e :: eqs' =>
        match cand e with
        | Some p => Some p
        | None => qr_first_cand cand eqs'
        end
    end.

  (* The first candidate over the blocks: the blocks in list order, and in
     each block its WHERE equations in order; the result is the variable,
     the target entity of its block, and the term to put in its place.
     A block whose entity already had an earlier entry is skipped (it is
     not the block a lookup reads; `seen` holds the entities passed).
     CQL: the outer loop over b.ens.keySet() of findRedundant /
     findRedundantT, returning new Triple<>(v, en2, term). *)
  Fixpoint qr_find (cand : qeq -> option (V * qterm)) (seen : list En2)
      (ens : list (En2 * qblock)) : option (V * En2 * qterm) :=
    match ens with
    | [] => None
    | (e, b) :: ens' =>
        if Spec.base_term_type.mem_dec En2_eq_dec e seen
        then qr_find cand seen ens'
        else
          match qr_first_cand cand (Spec.rel_query.qb_where b) with
          | Some (v, t) => Some (v, e, t)
          | None => qr_find cand (e :: seen) ens'
          end
    end.

  (* ---------------------------------------------------------------- *)
  (* Removing one variable.  CQL: elimRedundant(v, en2, b, term).     *)
  (* ---------------------------------------------------------------- *)

  (* The entries of a (variable, term) list whose variable is not v.
     CQL: LinkedHashMap.remove(v) / THashMap.remove(v). *)
  Definition qr_drop_key {X : Type} (v : V) (l : list (V * X)) : list (V * X) :=
    filter (fun p => if V_eq_dec (fst p) v then false else true) l.

  (* The return terms (CQL: lines 440-453). For each return term of an
     attribute a whose target entity is en2, v is replaced (generator,
     then labelled null) by t; the others are kept. An attribute that is
     not one of the target schema stops removal (qr_no_att, line 441).
     (The aggregate case of line 443 cannot arise: rel_query.v holds no
     aggregates.) *)
  Fixpoint qr_elim_atts (v : V) (en2 : En2) (t : qterm)
      (dst_atts : list (Att2 * (En2 * Ty))) (atts : list (Att2 * qterm))
    : list (Att2 * qterm) + qr_error Fk2 Att2 :=
    match atts with
    | [] => inl []
    | (a, u) :: atts' =>
        match Spec.base_term_type.assoc_lookup Att2_eq_dec a dst_atts with
        | None => inr (qr_no_att a)
        | Some (e, _) =>
            let u' := if En2_eq_dec en2 e then qr_replace_both v t u else u in
            match qr_elim_atts v en2 t dst_atts atts' with
            | inl rest => inl ((a, u') :: rest)
            | inr err => inr err
            end
        end
    end.

  (* The foreign-key clauses (CQL: lines 455-468). For a clause of
     k: src -> dst of the target schema, whose entity-sorted images are
     a map from the variables of the block of dst to terms of the block
     of src:
       - if en2 = dst, the entry of v is removed (line 460);
       - if en2 = src, in every image the generator v is replaced by t
         (line 464; generator only).
     The type-sorted images (qk_sks) are kept as given: CQL computes
     updated ones (xsks, lines 470-483) but makeQuery2 passes the
     original map2 to the Query constructor (line 302).
     A foreign key that is not one of the target schema stops removal
     (qr_no_fk, line 456). *)
  Fixpoint qr_elim_fks (v : V) (en2 : En2) (t : qterm)
      (dst_fks : list (Fk2 * (En2 * En2))) (fks : list (Fk2 * qfk))
    : list (Fk2 * qfk) + qr_error Fk2 Att2 :=
    match fks with
    | [] => inl []
    | (k, c) :: fks' =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec k dst_fks with
        | None => inr (qr_no_fk k)
        | Some (s, d) =>
            let g1 := if En2_eq_dec en2 d
                      then qr_drop_key v (Spec.rel_query.qk_gens c)
                      else Spec.rel_query.qk_gens c in
            let g2 := if En2_eq_dec en2 s
                      then map (fun p => (fst p, qr_replace_gen v t (snd p))) g1
                      else g1 in
            match qr_elim_fks v en2 t dst_fks fks' with
            | inl rest =>
                inl ((k, Spec.rel_query.Build_q_fk g2 (Spec.rel_query.qk_sks c))
                     :: rest)
            | inr err => inr err
            end
        end
    end.

  (* The WHERE equations of the block (CQL: lines 490-501): in each side
     v is replaced (generator, then labelled null) by t; an equation
     whose two sides are then the same term is dropped, the others are
     kept in order. *)
  Fixpoint qr_elim_eqs (v : V) (t : qterm) (eqs : list qeq) : list qeq :=
    match eqs with
    | [] => []
    | e :: eqs' =>
        let l := qr_replace_both v t (Spec.base_instance.ieq_lhs e) in
        let r := qr_replace_both v t (Spec.base_instance.ieq_rhs e) in
        if Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
             Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec l r
        then qr_elim_eqs v t eqs'
        else Spec.base_instance.Build_inst_eq l r :: qr_elim_eqs v t eqs'
    end.

  (* One block with v removed: v leaves the FROM list (whatever its
     sort), and the WHERE equations are rewritten as above.
     CQL: lines 487-502 (ctx.remove(v); the per-block options, the third
     component, are not held by rel_query.v). *)
  Definition qr_elim_block (v : V) (t : qterm) (b : qblock) : qblock :=
    Spec.rel_query.Build_q_block
      (qr_drop_key v (Spec.rel_query.qb_from b))
      (qr_elim_eqs v t (Spec.rel_query.qb_where b)).

  (* The blocks (CQL: lines 485-506): the block of en2 is rewritten, the
     others are kept. *)
  Definition qr_elim_ens (v : V) (en2 : En2) (t : qterm)
      (ens : list (En2 * qblock)) : list (En2 * qblock) :=
    map (fun p => if En2_eq_dec (fst p) en2
                  then (fst p, qr_elim_block v t (snd p)) else p) ens.

  (* Removing the variable v of the block of en2, putting t in its place.
     CQL: elimRedundant(v, en2, b, term), lines 431-509: the attributes
     first, then the foreign keys, then the blocks; source and target
     schemas unchanged. *)
  Definition qr_elim (v : V) (en2 : En2) (t : qterm) (Q : qry)
    : qry + qr_error Fk2 Att2 :=
    match qr_elim_atts v en2 t
            (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q))
            (Spec.rel_query.q_atts Q) with
    | inr err => inr err
    | inl atts' =>
        match qr_elim_fks v en2 t
                (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q))
                (Spec.rel_query.q_fks Q) with
        | inr err => inr err
        | inl fks' =>
            inl (Spec.rel_query.Build_query
                   (Spec.rel_query.q_src Q) (Spec.rel_query.q_dst Q)
                   (qr_elim_ens v en2 t (Spec.rel_query.q_ens Q))
                   atts' fks')
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The two loops.  CQL: removeRedundantVars, lines 333-353.         *)
  (* ---------------------------------------------------------------- *)

  (* The second loop: remove type-sorted candidates (findRedundantT)
     until there is none. Each removal uses one step of `fuel`.
     CQL: the inner for (;;), lines 338-347; it never goes back to
     findRedundant. *)
  Fixpoint qr_loop_sk (fuel : nat) (Q : qry) {struct fuel}
    : qry + qr_error Fk2 Att2 :=
    match qr_find qr_sk_cand [] (Spec.rel_query.q_ens Q) with
    | None => inl Q
    | Some (v, e, t) =>
        match fuel with
        | O => inr qr_out_of_steps
        | S n =>
            match qr_elim v e t Q with
            | inl Q' => qr_loop_sk n Q'
            | inr err => inr err
            end
        end
    end.

  (* The first loop: remove entity-sorted candidates (findRedundant)
     until there is none, then run the second loop with the steps left.
     CQL: the outer for (;;), lines 335-352. *)
  Fixpoint qr_loop_gen (fuel : nat) (Q : qry) {struct fuel}
    : qry + qr_error Fk2 Att2 :=
    match qr_find qr_gen_cand [] (Spec.rel_query.q_ens Q) with
    | None => qr_loop_sk fuel Q
    | Some (v, e, t) =>
        match fuel with
        | O => inr qr_out_of_steps
        | S n =>
            match qr_elim v e t Q with
            | inl Q' => qr_loop_gen n Q'
            | inr err => inr err
            end
        end
    end.

  (* Redundancy removal on a query, with at most `fuel` variables
     removed. The result has the source and target schemas, blocks,
     return terms and entity-sorted foreign-key images of
     removeRedundantVars, and the type-sorted foreign-key images as
     given. CQL: makeQuery2 when the option is true, lines 296-303:
       b = removeRedundantVars(new Blob<>(ens2, atts, map, map2, src2, dst2));
       new Query<>(b.ens, b.atts, b.fks, map2, b.src, dst2,...). *)
  Definition q_remove_redundant_vars (fuel : nat) (Q : qry)
    : qry + qr_error Fk2 Att2 :=
    qr_loop_gen fuel Q.

  (* makeQuery / makeQuery2 as far as this piece goes: with the option
     false the query is passed on as given (line 287); with it true,
     redundancy removal (lines 296-303). CQL: lines 268, 285-288. *)
  Definition q_make_query (remove : bool) (fuel : nat) (Q : qry)
    : qry + qr_error Fk2 Att2 :=
    if remove then q_remove_redundant_vars fuel Q else inl Q.

End EvalQueryRedundancy.

(* The option's value: the one given at the top level of the query
   expression, else the program-wide default (env.defaults, from a
   top-level `options` block), else true. `given` is that combined value
   when one was set. (QueryExpRaw.java lines 918-919 build
   new CqlOptions(options, env.defaults); CqlOptions.java lines 392-399.)
   CQL: doNotCheckPathEqs.getOrDefault(CqlOption.query_remove_redundancy)
   (Query.java line 285; CqlOptions.java lines 516-522 and 346). *)
Definition q_redundancy_option (given : option bool) : bool :=
  match given with
  | Some b => b
  | None => true
  end.

(* ------------------------------------------------------------------ *)
(* To be proved. Statements only.                                      *)
(* ------------------------------------------------------------------ *)

(* A larger step limit changes nothing once the limit did not run out:
   every answer other than qr_out_of_steps is the answer for every larger
   limit too. *)
Definition q_remove_redundant_vars_fuel_mono : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (n m : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (r : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
              + qr_error Fk2 Att2),
    n <= m ->
    q_remove_redundant_vars V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec n Q = r ->
    r <> inr qr_out_of_steps ->
    q_remove_redundant_vars V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec m Q = r.
