(* Shared helpers for the examples of piece eval-coeval. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings.

   Contents
   1. cvt: the spec's coeval_tables with string_dec as every decider
      (TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj:=
      string, Gen:= string).
   2. Deciders on the coeval collage (generators CG, nulls CK of
      eval_coeval_pres_kit): auto, congruence (spec deciders on
      col_to_kb), and hand-made degenerate ones.
   3. cv_with: J given as a string presentation; its tables and raw type
      algebra from the base_saturate / base_talg kits (decider dJ,
      fuel fJ), then coeval_tables with JS:= inst_sch J.
      worder: ts_written_order of the presentation's equations, read off
      coeval_checked on the same inputs (the order every comparison file
      passes).
   4. Printing: kind of answer, readable listing, comparison format
      (J printed by base_talg_simplify_kit.cmp_ts at J's own options,
      then the co-eval from cv_out_tables / cv_out_simp).
   5. Boolean checks of the propositions on one concrete run: a
      step-by-step recomputation from the named functions of the
      propositions, which must give the same kind of answer; the
      schema and gen_rows checks. *)

From Stdlib Require Import List String Bool ZArith PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_cong Spec.base_decide_auto Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.rel_query
  Spec.eval_coeval_pres Spec.eval_coeval_check Spec.eval_coeval
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit
  Show.cql_input.
From CqlCoq Require Spec.base_talg_simplify Spec.base_consistency
  Spec.sigma_tables Spec.base_map_comp.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The spec on strings                                              *)
(* ------------------------------------------------------------------ *)

Abbreviation COLC := (collage string string string string string string CG CK string).
Abbreviation DECC := (decider string string string string string string CG CK string COLC).
Abbreviation TBC := (sat_tables string string string string string string CG CK string).
Abbreviation TMC := (term string string string string string CG CK string).
Abbreviation STOPC := (sat_stop string string string string string string CG CK string).
Abbreviation TSTOPC := (talg_stop string string string string string string CG CK string).
Abbreviation TAC := (talg string string string CK string string).
Abbreviation TTMC := (talg_term string string string CK string string).
Abbreviation TSRC := (Spec.base_talg_simplify.ts_result string string string CK string string).
Abbreviation RESC :=
  (coeval_tables_result string string string string string string string
     string string string string string string string string string string string).
Abbreviation OUTC :=
  (coeval_tables_out string string string string string string string string string string).

Definition GD := ce_gen_eq_dec (V := string) (En2 := string) sd sd.
Definition KD := ce_sk_eq_dec (V := string) (En2 := string) (Sk := string) (Att2 := string) sd sd sd sd.

Definition cvt (o : diverge_opts) (d : DECC) (fuel : nat) (order : list nat)
    (red : Z) (req fast : bool) (XJ XQ : RX) (JS : SCH) (JT : TB) (JA : TA)
    (Q : QRY) : RESC :=
  coeval_tables sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
    o d fuel order red req fast XJ XQ JS JT JA Q.

(* ------------------------------------------------------------------ *)
(* 2. Deciders on the coeval collage                                   *)
(* ------------------------------------------------------------------ *)

Definition dcongC : DECC := fun fuel Z =>
  cong_decider sd sd sd sd sd GD KD sd sd fuel (col_to_kb Z).
Definition dautoC : DECC := fun fuel Z =>
  auto_decider sd sd sd sd sd GD KD sd sd fuel (col_to_kb Z).
Definition drefuseC : DECC := fun _ _ => built_refused (dr_cannot "refused by test decider").
Definition dneverC : DECC := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "never")).
Definition dall_eqC : DECC := fun _ _ => built_ok (fun _ _ _ => d_equal).
Definition dall_neC : DECC := fun _ _ => built_ok (fun _ _ _ => d_not_equal).

Definition dv_def : diverge_opts := diverge_opts_default.          (* true, 32 *)
Definition dv_off : diverge_opts := mk_diverge_opts false 32%Z.    (* diverge_warn = false *)
Definition dv_lim0 : diverge_opts := mk_diverge_opts true 0%Z.     (* diverge_limit = 0 *)

(* ------------------------------------------------------------------ *)
(* 3. Running on J given as a presentation                             *)
(* ------------------------------------------------------------------ *)

Inductive cvrun : Type :=
| cv_jsat (w : STOP)
| cv_jtalg (w : TSTOP)
| cv_res (r : RESC).

Definition cv_with (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC) (fuel : nat)
    (order : list nat) (red : Z) (req fast : bool) (XJ XQ : RX) (Q : QRY) (J : IP)
    : cvrun :=
  match sat dJ fJ J with
  | run_stop w => cv_jsat w
  | run_ok T =>
      match ta dJ fJ J with
      | ta_stop w => cv_jtalg w
      | ta_ok A => cv_res (cvt o d fuel order red req fast XJ XQ (inst_sch J) T A Q)
      end
  end.

(* The presentation coeval_checked builds on the same inputs. *)
Definition pres_of (dJ : DEC) (fJ : nat) (XJ XQ : RX) (Q : QRY) (J : IP) : option CP :=
  match cec_with dJ fJ XJ XQ Q J with
  | cc_res _ _ (cec_ran (ce_ok P)) => Some P
  | _ => None
  end.

(* ts_written_order of the presentation's equations ([] when there is
   no presentation). *)
Definition worder (dJ : DEC) (fJ : nat) (XJ XQ : RX) (Q : QRY) (J : IP) : list nat :=
  match pres_of dJ fJ XJ XQ Q J with
  | Some P => Spec.base_talg_simplify.ts_written_order (inst_eqs P)
  | None => []
  end.

Definition rev_order (dJ : DEC) (fJ : nat) (XJ XQ : RX) (Q : QRY) (J : IP) : list nat :=
  rev (worder dJ fJ XJ XQ Q J).

(* Options as CQL reads them: require_consistency (default true). *)
Definition bool_of (k : string) (dflt : bool) (kvs : list (string * string)) : bool :=
  match lookup_opt k kvs with
  | Some v => if String.eqb v "false" then false else if String.eqb v "true" then true else dflt
  | None => dflt
  end.
Definition req_of (kvs : list (string * string)) : bool := bool_of "require_consistency" true kvs.
Definition red_or_default (kvs : list (string * string)) : Z :=
  match red_of kvs with Some z => z | None => Spec.base_talg_simplify.ts_reduction_default end.

(* ------------------------------------------------------------------ *)
(* 4. Printing                                                         *)
(* ------------------------------------------------------------------ *)

Definition ctm (t : TMC) : string := tst (rn t).

Definition csat_str (w : STOPC) : string :=
  match w with
  | ss_out_of_steps => "saturation out of steps"
  | ss_refused r => "decider refused: " ++ reason_str r
  | ss_undecided l r why => "undecided " ++ ctm l ++ " = " ++ ctm r ++ ": " ++ reason_str why
  | ss_variable e => "variable in equation " ++ ctm (ceq_lhs e) ++ " = " ++ ctm (ceq_rhs e)
  | ss_no_row en t => "no row of " ++ en ++ " for " ++ ctm t
  end.

Definition ctalg_str (w : TSTOPC) : string :=
  match w with
  | ta_sat s => "type algebra: " ++ csat_str s
  | ta_variable e => "type algebra: variable in " ++ ctm (ceq_lhs e) ++ " = " ++ ctm (ceq_rhs e)
  | ta_entity_term t => "type algebra: entity term " ++ ctm t
  | ta_no_row t => "type algebra: no row for " ++ ctm t
  | ta_no_repr x => "type algebra: no representative for row " ++ nat_str x
  end.

(* A type-algebra generator of the answer as a labelled null. *)
Definition cnull (y : talg_gen CK string) : string :=
  match y with
  | inl k => "?" ++ kname k
  | inr (x, a) => "?" ++ nat_str x ++ "." ++ a
  end.

Fixpoint vshow (t : TTMC) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ vshow a ++ " " ++ f ++ " " ++ vshow b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map vshow xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => cnull y
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition ceqs_str (es : list (TTMC * TTMC)) : string :=
  String.concat "; " (map (fun e => vshow (fst e) ++ " = " ++ vshow (snd e)) es).

Definition stop_why (w : coeval_tables_stop string string string string string string string
                       string string string string string string string string string string string)
    : string :=
  match w with
  | cv_type_refused h t => "Schema of instance is " ++ show_rx h ++ " but target of query is " ++ show_rx t
  | cv_eval_refused _ _ => "In co-eval instance, target of query is not the instance's schema"
  | cv_pres e => "presentation: " ++ err_str e
  | cv_bad_order o => "bad order [" ++ nats_str o ++ "]"
  | cv_diverge k => "may diverge at foreign key " ++ k
  | cv_sat w => csat_str w
  | cv_talg w => ctalg_str w
  | cv_simp (Spec.base_talg_simplify.ts_contradiction cs) => "Contradictions: " ++ ceqs_str cs
  | cv_simp Spec.base_talg_simplify.ts_out_of_fuel => "simplification out of fuel"
  | cv_inconsistent A => "Not necessarily conservative over the typeside: " ++ ceqs_str (talg_eqs A)
  end.

Definition kind (r : cvrun) : string :=
  match r with
  | cv_jsat _ => "stop: J saturation"
  | cv_jtalg _ => "stop: J type algebra"
  | cv_res (cv_ok _) => "cv_ok"
  | cv_res (cv_stop (cv_type_refused _ _)) => "cv_type_refused"
  | cv_res (cv_stop (cv_eval_refused _ _)) => "cv_eval_refused"
  | cv_res (cv_stop (cv_pres _)) => "cv_pres"
  | cv_res (cv_stop (cv_bad_order _)) => "cv_bad_order"
  | cv_res (cv_stop (cv_diverge _)) => "cv_diverge"
  | cv_res (cv_stop (cv_sat _)) => "cv_sat"
  | cv_res (cv_stop (cv_talg _)) => "cv_talg"
  | cv_res (cv_stop (cv_simp _)) => "cv_simp"
  | cv_res (cv_stop (cv_inconsistent _)) => "cv_inconsistent"
  end.

Definition cell_str (R : TSRC) (x : nat) (a : string) : string :=
  match Spec.base_talg_simplify.ts_att_value sd KD R x a with
  | Some t => vshow t
  | None => "none"
  end.

(* The co-eval's lines in the comparison format, over Q's source (the
   schema of cv_out_pres). *)
Definition out_lines (name : string) (o : OUTC) : list string :=
  let sc := inst_sch (cv_out_pres o) in
  let T := cv_out_tables o in
  let R := cv_out_simp o in
  ("instance " ++ name) ::
  flat_map (fun e =>
    let fs := ffrom sc e in
    let as_ := atts_of sc e in
    ("entity " ++ e)
    :: map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs
    ++ map (fun p => "att " ++ fst p) as_
    ++ map (fun x => "row " ++ nat_str x ++
             String.concat "" (map (fun p => " | " ++ opt_str (sat_fk sd T (fst p) x)) fs) ++
             String.concat "" (map (fun p => " | " ++ cell_str R x (fst p)) as_))
           (sat_en sd T e))
    (sch_ens sc).

(* Comparison lines of the whole program: J as CQL prints it at J's own
   options jopts, then the co-eval (or one `error` line). *)
Definition cmp_cv (dJ : DEC) (fJ : nat) (jname cname : string) (J : IP)
    (jopts : list (string * string)) (r : cvrun) : list string :=
  match r with
  | cv_jsat w => ["error J saturation: " ++ stop_str w]
  | cv_jtalg w => ["error J type algebra: " ++ tstop_str w]
  | cv_res (cv_stop w) => ["error " ++ stop_why w]
  | cv_res (cv_ok o) => cmp_ts jname dJ fJ J (written J) jopts ++ out_lines cname o
  end.

(* Readable: kind, then rows with representatives, then the simplified
   type algebra. *)
Definition show_cv (r : cvrun) : list string :=
  match r with
  | cv_res (cv_ok o) =>
      let T := cv_out_tables o in
      let R := cv_out_simp o in
      "cv_ok" ::
      map (fun p => match p with (x, (e, t)) => e ++ " " ++ nat_str x ++ " = " ++ ctm t end) (sat_rows T)
      ++ map (fun p => "talg gen " ++ cnull (fst p) ++ " : " ++ snd p)
             (talg_sks (Spec.base_talg_simplify.ts_talg R))
      ++ map (fun e => "talg eq " ++ vshow (fst e) ++ " = " ++ vshow (snd e))
             (talg_eqs (Spec.base_talg_simplify.ts_talg R))
      ++ map (fun p => "def " ++ cnull (fst p) ++ " := " ++ vshow (snd p))
             (Spec.base_talg_simplify.ts_defs R)
  | cv_res (cv_stop w) => [kind r ++ ": " ++ stop_why w]
  | _ => [kind r]
  end.

(* Row counts per entity of Q's source. *)
Definition sizes (r : cvrun) : list (string * nat) :=
  match r with
  | cv_res (cv_ok o) =>
      map (fun e => (e, List.length (sat_en sd (cv_out_tables o) e)))
          (sch_ens (inst_sch (cv_out_pres o)))
  | _ => []
  end.

(* ------------------------------------------------------------------ *)
(* 5. Checks of the propositions on one run                            *)
(* ------------------------------------------------------------------ *)

Definition dguardC (o : diverge_opts) (sc : SCH) (C : COLC) :=
  diverge_guard sd sd GD o sc C.
Definition satuC (d : DECC) (fuel : nat) (sc : SCH) (C : COLC) :=
  saturate sd sd GD d fuel sc C.
Definition talgC (sc : SCH) (C : COLC) (T : TBC) :=
  talg_of sd sd sd sd sd sd GD KD sd sc C T.
Definition simpC (A : TAC) (red : Z) :=
  Spec.base_talg_simplify.talg_simplify sd sd sd sd KD sd A red.
Definition sizeC (sc : SCH) (T : TBC) : nat := coeval_size sd sc T.
Definition consC (fast : bool) (sc : SCH) (A : TAC) : bool :=
  Spec.base_consistency.talg_is_cons sd sd sd sd KD sd fast (sch_ts sc) A.

(* The kind of answer each proposition's right-hand side names, worked
   out step by step from the functions the propositions mention (not
   from coeval_tables). The run must have the same kind. *)
Definition stepwise (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC) (fuel : nat)
    (order : list nat) (red : Z) (req fast : bool) (XJ XQ : RX) (Q : QRY) (J : IP)
    : string :=
  match cec_with dJ fJ XJ XQ Q J with
  | cc_sat _ => "stop: J saturation"
  | cc_talg _ => "stop: J type algebra"
  | cc_res _ _ (cec_type_refused _ _) => "cv_type_refused"
  | cc_res _ _ (cec_eval_refused _ _) => "cv_eval_refused"
  | cc_res _ _ (cec_ran (ce_err _)) => "cv_pres"
  | cc_res _ _ (cec_ran (ce_ok P)) =>
      let S := q_src Q in
      match coeval_collage order P with
      | None => "cv_bad_order"
      | Some C =>
          match dguardC o S C with
          | run_stop _ => "cv_sat"
          | run_ok (dv_may_diverge _) => "cv_diverge"
          | run_ok dv_ok =>
              match satuC d fuel S C with
              | run_stop _ => "cv_sat"
              | run_ok T =>
                  match talgC S C T with
                  | ta_stop _ => "cv_talg"
                  | ta_ok A =>
                      match simpC A red with
                      | Spec.base_talg_simplify.ts_fail _ => "cv_simp"
                      | Spec.base_talg_simplify.ts_ok R =>
                          if andb req (andb (Nat.ltb (sizeC S T) Spec.base_consistency.consistency_size_limit)
                                            (negb (consC fast S (Spec.base_talg_simplify.ts_talg R))))
                          then "cv_inconsistent" else "cv_ok"
                      end
                  end
              end
          end
      end
  end.

(* coeval_tables_schema on one run. *)
Definition chk_schema (Q : QRY) (r : cvrun) : bool :=
  match r with
  | cv_res (cv_ok o) => schb (inst_sch (cv_out_pres o)) (q_src Q)
  | _ => true
  end.

(* coeval_tables_gen_rows on one run. *)
Definition chk_gen_rows (r : cvrun) : bool :=
  match r with
  | cv_res (cv_ok o) =>
      let T := cv_out_tables o in
      forallb (fun ge =>
        match sat_gen sd GD T (fst ge) with
        | Some x => existsb (fun row => match row with (y, (e2, _)) =>
                      andb (Nat.eqb x y) (String.eqb (snd ge) e2) end) (sat_rows T)
        | None => false
        end) (first_keys GD (inst_gens (cv_out_pres o)))
  | _ => true
  end.

(* coeval_tables_ok_iff, the parts that are values: the collage of the
   answer is coeval_collage of its presentation (Some), the run and the
   recomputation agree on the number of rows. *)
Definition chk_out_col (order : list nat) (r : cvrun) : bool :=
  match r with
  | cv_res (cv_ok o) =>
      match coeval_collage order (cv_out_pres o) with
      | Some C => Nat.eqb (List.length (col_eqs C)) (List.length (col_eqs (cv_out_col o)))
                  && Nat.eqb (List.length (col_gens C)) (List.length (col_gens (cv_out_col o)))
      | None => false
      end
  | _ => true
  end.

(* All checks together, for one input. *)
Definition chk_all (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC) (fuel : nat)
    (order : list nat) (red : Z) (req fast : bool) (XJ XQ : RX) (Q : QRY) (J : IP) : bool :=
  let r := cv_with dJ fJ o d fuel order red req fast XJ XQ Q J in
  String.eqb (kind r) (stepwise dJ fJ o d fuel order red req fast XJ XQ Q J)
  && chk_schema Q r && chk_gen_rows r && chk_out_col order r.

(* The least fuel up to `upto` with which the run is not out of steps. *)
Fixpoint least_fuel_from (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC)
    (order : list nat) (red : Z) (req fast : bool) (XJ XQ : RX) (Q : QRY) (J : IP)
    (f k : nat) : option nat :=
  match k with
  | O => None
  | S k' =>
      match cv_with dJ fJ o d f order red req fast XJ XQ Q J with
      | cv_res (cv_stop (cv_sat ss_out_of_steps)) =>
          least_fuel_from dJ fJ o d order red req fast XJ XQ Q J (S f) k'
      | _ => Some f
      end
  end.

(* Options of the.cql file that sit on no block (top-level options):
   bare extra lines, as sigma_tables_kit prints them. *)
Definition opt_lines (kvs : list (string * string)) : list string :=
  map show_cql_extra (cql_options kvs).
