(* Shared helpers for the examples of piece rel-delta-query. Not an example by itself.
   Nothing here is used by the spec. All thirteen carriers
   are strings.

   Contents
   1. Short names; mappings built from lists.
   2. rdq: the spec's rel_delta_query with string_dec everywhere, the
      congruence decider, a step limit, vname i = "v" ++ i (CQL: "v" + i)
      and the type block's null "_y_" (CQL: "_y_").
   3. Printing: a readable listing of a result query (CQL's own
      Query.toString layout, one line per FROM / WHERE / attribute), or
      one STOP line with the reason.
   4. The comparison lines for `transform T = frozen DQ lambda x:E. x.a: ty`
      (CQL's TransExpFrozen; for a bare attribute it is Query.att(a), the
      transform from the type block of ty to the frozen block of E that
      sends "_y_" to the attribute's term): the two sides as
      base_talg_simplify_kit.cmp_ts prints instances, and one nullmap
      line: the attribute's term evaluated in the saturated, simplified
      frozen block.
   5. Input lines that cql_input.v has no block for (global options,
      `query DQ = delta F Q`, `frozen`, the lambda transform). *)

From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_talg_simplify
  Spec.base_transform Spec.rel_query Spec.rel_delta_query
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit Show.cql_input.
From CqlCoq Require Examples.delta_inst_kit Examples.delta_trans_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Short names *)
Abbreviation MP := (mapping string string string string string string string string string string).
Abbreviation AI := (att_image string string string string string string string).
Abbreviation WHY := (rdq_why string string string string string string string string string
                       string string string string).
Abbreviation RES := (rdq_run string string string string string string string string string
                       string string string string QRY).

(* lambda v:en. t *)
Definition ai (v en : string) (t : STM) : AI := Build_att_image v en t.
Definition mk_map (S T : SCH) (ens : list (string * string))
    (fks : list (string * (string * list string))) (atts : list (string * AI)) : MP :=
  Build_mapping S T ens fks atts.

(* 2. The spec's function *)
Definition vnm (i : nat) : string := "v" ++ nat_str i.

Definition rdq_with (d : DEC) (fuel : nat) (F : MP) (Q : QRY) : RES :=
  rel_delta_query string string string string string string string string string
    string string string string sd sd sd sd sd sd sd sd sd sd sd sd d fuel vnm "_y_" F Q.

(* The run used by every example unless it says otherwise. *)
Definition rdq (F : MP) (Q : QRY) : RES := rdq_with dcong 200 F Q.

(* 3. Printing *)
Definition why_str (w : WHY) : string :=
  match w with
  | rw_no_block e => "no block for entity " ++ e
  | rw_sat e s => "saturating the block of " ++ e ++ ": " ++ stop_str s
  | rw_talg e s => "type algebra of the block of " ++ e ++ ": " ++ tstop_str s
  | rw_delta e s => "delta of the block of " ++ e ++ ": " ++ CqlCoq.Examples.delta_inst_kit.dstop_s s
  | rw_unnumbered_gen e g => "unnumbered generator " ++ CqlCoq.Examples.delta_inst_kit.row_str g
                              ++ " in the block of " ++ e
  | rw_unnumbered_sk e s => "unnumbered labelled null " ++ gen_null s ++ " in the block of " ++ e
  | rw_no_att a => "attribute " ++ a ++ " of Q is not an attribute of the target"
  | rw_no_delta_block a e => "attribute " ++ a ++ ": no block computed for " ++ e
  | rw_ty_sat a s => "attribute " ++ a ++ ": saturating the type block: " ++ stop_str s
  | rw_ty_talg a s => "attribute " ++ a ++ ": type algebra of the type block: " ++ tstop_str s
  | rw_delta_att a s => "attribute " ++ a ++ ": delta of its transform: "
                         ++ CqlCoq.Examples.delta_trans_kit.dts_str string (fun s => s) s
  | rw_not_one_sk a n => "attribute " ++ a ++ ": Size != 1 (" ++ nat_str n ++ " labelled nulls)"
  | rw_todo => "todo"
  end.

Definition from_str (p : string * (string + string)) : string :=
  match p with (x, inl e) => x ++ ":" ++ e | (x, inr t) => x ++ ":" ++ t end.

Definition show_q (R : QRY) : list string :=
  flat_map (fun eb =>
      ("entity " ++ fst eb ++ " from " ++ String.concat " " (map from_str (qb_from (snd eb))))
      :: map (fun w => "  where " ++ qst (ieq_lhs w) ++ " = " ++ qst (ieq_rhs w)) (qb_where (snd eb)))
    (q_ens R)
  ++ map (fun p => "att " ++ fst p ++ " -> " ++ qst (snd p)) (q_atts R)
  ++ map (fun p => "fk " ++ fst p) (q_fks R).

Definition show_rdq (r : RES) : list string :=
  match r with
  | rdq_ok R => show_q R
  | rdq_stop w => ["STOP " ++ why_str w]
  end.

(* The result, when there is one. *)
Definition ok_of (r : RES) : option QRY :=
  match r with rdq_ok R => Some R | rdq_stop _ => None end.

(* The two propositions of the spec, as statements about one run. *)
Definition shape_on (F : MP) (Q : QRY) (r : RES) : Prop :=
  match r with
  | rdq_ok R =>
      q_src R = map_src F /\ q_dst R = q_dst Q /\
      map fst (q_ens R) = sch_ens (q_dst Q) /\ q_fks R = []
  | rdq_stop _ => True
  end.

Definition refuses_on (Q : QRY) (r : RES) : Prop :=
  sch_fks (q_dst Q) <> [] -> forall R, r <> rdq_ok R.

(* 4. The lambda transform of an attribute. *)
Fixpoint row_of (T : TB) (t : TM) : option nat :=
  match t with
  | t_gen _ _ _ _ _ _ _ _ g => sat_gen sd sd T g
  | t_fk _ _ _ _ _ _ _ _ k u =>
      match row_of T u with Some x => sat_fk sd T k x | None => None end
  | _ => None
  end.

Fixpoint val_of (T : TB) (R : TSR) (t : TM) : option TTM :=
  match t with
  | t_att _ _ _ _ _ _ _ _ a u =>
      match row_of T u with Some x => ts_att_value sd sd R x a | None => None end
  | t_sk _ _ _ _ _ _ _ _ s => ts_sk_value sd sd R s
  | t_obj _ _ _ _ _ _ _ _ o ty => Some (ob o ty)
  | t_sym _ _ _ _ _ _ _ _ f args =>
      let fix go (l : list TM) : option (list TTM) :=
        match l with
        | [] => Some []
        | u :: us => match val_of T R u, go us with
                     | Some v, Some vs => Some (v :: vs)
                     | _, _ => None
                     end
        end in
      match go args with Some vs => Some (fn f vs) | None => None end
  | _ => None
  end.

(* transform tname = frozen Q lambda x:e. x.a: ty *)
Definition att_cmp (tname : string) (Q : QRY) (e a ty : string)
    (opts : list (string * string)) : list string :=
  match red_of opts with
  | None => ["error talg_reduction is not a number"]
  | Some red =>
  match blk_of Q e, att_of Q a with
  | None, _ => ["error frozen: no block for " ++ e]
  | _, None => ["error frozen: no attribute " ++ a]
  | Some b, Some t =>
      let I1 := qb_frozen (q_src Q) (q_ty_block "_y_" ty) in
      let I2 := qb_frozen (q_src Q) b in
      let o := written I2 in
      match ts_inst_in_order o I2 with
      | None => ["error bad order"]
      | Some I2' =>
          match sat dcong 200 I2', simp_inst dcong 200 I2 o red with
          | run_ok T, tsi_ok R =>
              ("transform " ++ tname) :: "side src" :: tl (cmp_ts "src" dcong 200 I1 (written I1) opts)
              ++ "side dst" :: tl (cmp_ts "dst" dcong 200 I2 o opts)
              ++ ["nullmap ?_y_ -> " ++
                  match val_of T R t with Some v => cshow gen_null v | None => "none" end]
          | _, _ => ["error frozen block of " ++ e ++ " does not saturate"]
          end
      end
  end end.

(* When rdq refuses, a comparison file prints this one line. *)
Definition rdq_error (r : RES) : list string :=
  match r with rdq_ok _ => [] | rdq_stop w => ["error " ++ why_str w] end.

(* 5. Input lines *)
Definition global_options_block (kvs : list (string * string)) : list string :=
  map (fun kv => ci_sx ["global-option"; ci_q (fst kv); ci_q (snd kv)]) kvs.

Definition delta_query_line (name mname qname : string) : list string :=
  [ci_sx ["query"; ci_q name; ci_q "delta"; ci_q mname; ci_q qname]].

Definition frozen_lambda_line (name qname x e term ty : string) : list string :=
  [ci_sx ["transform"; ci_q name; ci_q "frozen"; ci_q qname; ci_q "lambda"; ci_q x; ci_q e;
          ci_q term; ci_q ty]].
