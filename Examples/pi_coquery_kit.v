(* Shared helpers for the examples of piece pi-coquery. Not an example by itself.
   Nothing here is used by the spec.

   Carriers: all ten types are strings. FROM variables are named as CQL
   names them: gname n = "gen" ++ n, skname n = "sk" ++ n.

   Contents
   1. tcqn size dY fuel M = the spec's to_coquery_n; tcq = to_coquery
      (3 rounds). Deciders for y(e): dYauto (pi_inst_kit: CQL's auto).
   2. Printing: cq_stop as text; the query as readable lines (blocks,
      FROM with sorts, WHERE, attribute and foreign-key clauses).
   3. frozen Q E (rel-query's qb_frozen of the built block, CQL
      InstExpFrozen), printed in the comparison format by the
      base-talg-simplify kit (cmp_ts) with a decider for the frozen
      instance (dIauto).
   4. Boolean checks of the statements on one run (compute only).
   5. Input lines for `query Q = toCoQuery F { options.. }` and
      `instance B = frozen Q E`. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.pi_repr
  Spec.delta_inst Spec.rel_query Spec.pi_coquery
  Examples.base_schema_kit Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.delta_inst_kit Examples.pi_inst_kit
  Examples.rel_query_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. The construction at strings *)
Definition gname (n : nat) : string := "gen" ++ nat_str n.
Definition skname (n : nat) : string := "sk" ++ nat_str n.

Abbreviation CSTOP := (cq_stop string string string string string string string string string string).
Abbreviation CRUN A := (cq_run string string string string string string string string string string A).
Abbreviation CENT := (cq_ent string string string string string string string string string string).
Abbreviation STMc := (term string string string string string DROW YGEN string).
Abbreviation SRCH := (term string string string string string DROW Empty_set string).

Definition tcqn (size : nat) (dY : DECY) (fuel : nat) (M : MP) : CRUN QRY :=
  to_coquery_n string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd gname skname size dY fuel M.

Definition tcq (dY : DECY) (fuel : nat) (M : MP) : CRUN QRY :=
  to_coquery string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd gname skname dY fuel M.

(* A decider for y(e) like CQL with `second_prover = fail`: the
   entity-sorted questions go to dYauto, every type-sorted one (a term
   headed by an attribute, a symbol, a null or a value) is not decided,
   as CQL's FailProver.eq throws. *)
Definition ty_head (t : term string string string string string unit Empty_set string) : bool :=
  match t with
  | t_att _ _ _ _ _ _ _ _ _ _ | t_sym _ _ _ _ _ _ _ _ _ _
  | t_sk _ _ _ _ _ _ _ _ _ | t_obj _ _ _ _ _ _ _ _ _ _ => true
  | _ => false
  end.
Definition dYtyfail : DECY := fun fuel Z =>
  match dYauto fuel Z with
  | built_ok q => built_ok (fun c l r =>
      if ty_head l || ty_head r then d_undecided (dr_cannot "Fail") else q c l r)
  | b => b
  end.

Definition prep (dY : DECY) (fuel : nat) (M : MP) (e : string) :=
  cq_prep string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd dY fuel M e.

Definition ents (size : nat) (dY : DECY) (fuel : nat) (M : MP) : CRUN (list CENT) :=
  cq_entities string string string string string string string string string string
    sd sd sd sd sd sd sd sd sd sd gname skname size dY fuel M (sch_ens (map_dst M)) 0.

(* 2. Printing *)
Fixpoint sshow (t : SRCH) : string :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => row_str g
  | t_fk _ _ _ _ _ _ _ _ k a => sshow a ++ "." ++ k
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_att _ _ _ _ _ _ _ _ a x => sshow x ++ "." ++ a
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map sshow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ s => match s with end
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  end.

(* query terms: generators and nulls are FROM variable names *)
Fixpoint qshow (t : TM) : string :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => g
  | t_fk _ _ _ _ _ _ _ _ k a => qshow a ++ "." ++ k
  | t_var _ _ _ _ _ _ _ _ x => "var:" ++ x
  | t_att _ _ _ _ _ _ _ _ a x => qshow x ++ "." ++ a
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat "," (map qshow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ s => s
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  end.

Definition cstop_str (w : CSTOP) : string :=
  match w with
  | cqs_repr e _ => "cqs_repr " ++ e
  | cqs_talg e _ => "cqs_talg " ++ e
  | cqs_refused e r => "cqs_refused " ++ e ++ ": " ++ reason_str r
  | cqs_delta e _ => "cqs_delta " ++ e
  | cqs_undecided e p s r => "cqs_undecided " ++ e ++ " " ++ ygen_str p ++ " = " ++ sshow s ++ ": " ++ reason_str r
  | cqs_no_number r => "cqs_no_number " ++ row_str r
  | cqs_no_null p => "cqs_no_null " ++ ygen_str p
  | cqs_no_block e => "cqs_no_block " ++ e
  | cqs_fk_no_repr k x => "cqs_fk_no_repr " ++ k ++ " " ++ nat_str x
  | cqs_fk_bad_repr k _ => "cqs_fk_bad_repr " ++ k
  | cqs_fk_no_row k _ => "cqs_fk_no_row " ++ k
  | cqs_fk_delta k _ => "cqs_fk_delta " ++ k
  | cqs_no_att_mapping k p => "cqs_no_att_mapping " ++ k ++ " " ++ ygen_str p
  | cqs_att_delta a _ => "cqs_att_delta " ++ a
  end.

Definition from_str (p : string * (string + string)) : string :=
  match p with
  | (x, inl en) => x ++ ":" ++ en
  | (x, inr ty) => x ++ ":" ++ ty
  end.

Definition show_query (Q : QRY) : list string :=
  flat_map (fun eb =>
    ("block " ++ fst eb ++ " from " ++ String.concat " " (map from_str (qb_from (snd eb))))
    :: map (fun w => "  where " ++ qshow (ieq_lhs w) ++ " = " ++ qshow (ieq_rhs w))
           (qb_where (snd eb)))
    (q_ens Q)
  ++ map (fun p => "att " ++ fst p ++ " -> " ++ qshow (snd p)) (q_atts Q)
  ++ flat_map (fun kc =>
       ("fk " ++ fst kc)
       :: map (fun p => "  " ++ fst p ++ " |-> " ++ qshow (snd p)) (qk_gens (snd kc))
       ++ map (fun p => "  " ++ fst p ++ " |-> " ++ qshow (snd p)) (qk_sks (snd kc)))
     (q_fks Q).

Definition show_run (r : CRUN QRY) : list string :=
  match r with
  | cq_ok Q => show_query Q
  | cq_fail w => ["STOP " ++ cstop_str w]
  end.

Definition stop_of (r : CRUN QRY) : string :=
  match r with cq_ok _ => "ok" | cq_fail w => cstop_str w end.

(* 3. frozen Q E, compared. *)
Definition fz (Q : QRY) (e : string) : option IP :=
  match q_block_of sd Q e with
  | Some b => Some (qb_frozen (q_src Q) b)
  | None => None
  end.

(* `query Q = toCoQuery F`, then `instance <name> = frozen Q <E>` for each
   (name, E) of fr, each saturated with decider dI and printed by cmp_ts
   (equations in the written order, the.cql file's talg options opts). *)
Definition cq_cmp (r : CRUN QRY) (fr : list (string * string)) (dI : DEC) (fuel : nat)
    (opts : list (string * string)) : list string :=
  match r with
  | cq_fail w => ["error toCoQuery: " ++ cstop_str w]
  | cq_ok Q =>
      flat_map (fun p =>
        match fz Q (snd p) with
        | Some Ib => cmp_ts (fst p) dI fuel Ib (written Ib) opts
        | None => ["error frozen: no block for " ++ snd p]
        end) fr
  end.

(* 4. Checks of the statements on one run (they compute; not proofs). *)
Definition sl_eqb (xs ys : list string) : bool :=
  (Nat.eqb (List.length xs) (List.length ys)) && forallb (fun p => String.eqb (fst p) (snd p)) (combine xs ys).

(* to_coquery_keys: the names, read once at their first place, and NoDup *)
Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (String.eqb x) l') && nodupb l'
  end.
Definition chk_keys (M : MP) (r : CRUN QRY) : bool :=
  match r with
  | cq_fail _ => true
  | cq_ok Q =>
      sl_eqb (map fst (q_ens Q)) (cq_first_by string_dec (fun x => x) (sch_ens (map_dst M)))
      && sl_eqb (map fst (q_atts Q)) (map fst (cq_first_by string_dec fst (sch_atts (map_dst M))))
      && sl_eqb (map fst (q_fks Q)) (map fst (cq_first_by string_dec fst (sch_fks (map_dst M))))
      && nodupb (map fst (q_ens Q)) && nodupb (map fst (q_atts Q)) && nodupb (map fst (q_fks Q))
  end.

Definition qteqb (t u : TM) : bool := term_eqb sd sd sd sd sd sd sd sd t u.

(* to_coquery_where_proper *)
Definition chk_where (r : CRUN QRY) : bool :=
  match r with
  | cq_fail _ => true
  | cq_ok Q =>
      forallb (fun eb => forallb (fun w => negb (qteqb (ieq_lhs w) (ieq_rhs w))) (qb_where (snd eb)))
        (q_ens Q)
  end.

(* to_coquery_from, at every entity of T *)
Definition chk_from (dY : DECY) (fuel : nat) (M : MP) (r : CRUN QRY) : bool :=
  match r with
  | cq_fail _ => true
  | cq_ok Q =>
      forallb (fun e =>
        match prep dY fuel M e, q_block_of sd Q e with
        | cq_ok (_, _, DO, _), Some b =>
            sl_eqb (map snd (qb_gens_of (qb_from b))) (map snd (dlo_rows DO))
            && sl_eqb (map snd (qb_sks_of (qb_from b))) (map snd (talg_sks (dlo_talg DO)))
        | _, _ => true
        end) (sch_ens (map_dst M))
  end.

(* to_coquery_prep_stop: some entity's prep stops -> no query *)
Definition chk_prep_stop (dY : DECY) (fuel : nat) (M : MP) (r : CRUN QRY) : bool :=
  if existsb (fun e => match prep dY fuel M e with cq_fail _ => true | _ => false end)
       (sch_ens (map_dst M))
  then match r with cq_ok _ => false | cq_fail _ => true end
  else true.

(* to_coquery_schemas *)
Definition sch_names_eqb (a b : SCH) : bool :=
  sl_eqb (sch_ens a) (sch_ens b)
  && sl_eqb (map fst (sch_fks a)) (map fst (sch_fks b))
  && sl_eqb (map fst (sch_atts a)) (map fst (sch_atts b)).
Definition chk_schemas (M : MP) (r : CRUN QRY) : bool :=
  match r with
  | cq_fail _ => true
  | cq_ok Q => sch_names_eqb (q_src Q) (map_src M) && sch_names_eqb (q_dst Q) (map_dst M)
  end.

Definition chk_all (size : nat) (dY : DECY) (fuel : nat) (M : MP) : bool :=
  let r := tcqn size dY fuel M in
  chk_keys M r && chk_where r && chk_from dY fuel M r && chk_prep_stop dY fuel M r
  && chk_schemas M r.

(* 5. Input lines, in the expression format of the input check:
   `query Q = toCoQuery F { options.. }` and `instance B = frozen Q E`. *)
Definition coquery_lines (name mname : string) (xs : list cql_extra) : list string :=
  ci_sx ["expression"; ci_q "toCoQuery"; ci_q mname; ci_sx ["within"; ci_q "query"; ci_q name]]
  :: map show_cql_extra xs.

Definition frozen_lines (qname : string) (fr : list (string * string)) : list string :=
  map (fun p => ci_sx ["expression"; ci_q "frozen"; ci_q qname; ci_q (snd p);
                       ci_sx ["within"; ci_q "instance"; ci_q (fst p)]]) fr.
