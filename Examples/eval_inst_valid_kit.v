(* Shared helpers for the examples of piece eval-inst-valid. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings.

   Contents
   1. One run of everything the scope (evv_scope) names, with the
      congruence decider dcong everywhere and one fuel: I's tables, its
      type algebra, the question function q that dcong builds on I's
      collage (plain, not wrapped in same_term_first, so the scope's
      "q answers rightly" is dcong_right), eval_query_check with dcong in
      every block, and eval_inst.
   2. Boolean checks of the four parts of eval_out_valid, with "provable
      in I" decided by q (dcong): a list of the failures, empty when all
      parts hold on the computed result.
   3. Boolean checks of eval_rows_transforms (a), (b), (c), on one block:
      (a) every row names a transform (evv_row_tf) whose generator images
          have the right sort (sort_of) and that sends every WHERE
          equation to a pair q answers "equal";
      (b) every assignment of I's representatives (sat_repr) to the FROM
          variables that is a valid transform in the sense of (a) is the
          same transform as one some row names (images q-equal);
          representatives stand for every term of their row, since every
          entity-sorted term of I is provably equal to its row's
          representative;
      (c) the rows are pairwise distinct (eval_row_eqb) and no two rows
          name the same transform.
   4. Comparison lines: the eval result (eval_inst_kit.cmp_eval) when all
      four parts of eval_out_valid hold, else one error line in CQL's
      words for the part that fails (checkSatisfaction:
      "error Algebra does not satisfy equation..."). *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_transform
  Spec.base_transform_check Spec.base_saturate Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_talg Spec.rel_query
  Spec.eval_query_check Spec.eval_inst Spec.eval_inst_valid.
From CqlCoq Require Import Examples.base_saturate_kit Examples.base_talg_kit
  Examples.rel_query_kit Examples.eval_inst_kit Show.cql_input.
From CqlCoq Require Examples.eval_query_check_kit Examples.base_saturate_correct_kit
  Proofs.base_instance_check Proofs.base_schema_check.
From CqlCoq Require Spec.base_schema_check Spec.pi_inst Spec.pi_universal.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Abbreviation ES := Spec.base_talg.empty_set_eq_dec.
Abbreviation EQR := (eval_query_check.eqc_result string string string string string string string
                      string string string string).
Abbreviation VTF := (transform string string string string string string string string string string string).

Definition tgd (x y : TGEN) : {x = y} + {x <> y}.
Proof. decide equality; first [apply string_dec | decide equality; first [apply string_dec | apply Nat.eq_dec]]. Defined.

(* 1. The run *)
Definition sjt : list (string * string) := Examples.eval_query_check_kit.sjt.
Definition otest : string -> string -> obj_verdict := Examples.eval_query_check_kit.otest.

Definition qI (f : nat) (I : IP) : option QF :=
  match dcong f (inst_collage I) with built_ok q => Some q | built_refused _ => None end.

Definition eqc_of (f : nat) (Q : QRY) : EQR :=
  eval_query_check.eval_query_check sjt sjt otest sd sd sd sd sd sd sd sd sd
    (fun _ => dcong) f (fun _ => false) false Q.

Definition eqc_okb (f : nat) (Q : QRY) : bool :=
  match eqc_of f Q with eval_query_check.eqc_ok => true | _ => false end.

Definition icheck_okb (I : IP) : bool :=
  match inst_check sjt otest sd sd sd sd sd sd sd sd I with inst_ok => true | _ => false end.

Definition dst_wf_b (Q : QRY) : bool :=
  match Spec.base_schema_check.sch_check sjt otest sd sd sd sd sd sd (q_dst Q) with
  | Spec.base_schema_check.sch_ok => true | _ => false end.

Definition no_sks_b (Q : QRY) : bool :=
  forallb (fun p => match qb_sks_of (qb_from (snd p)) with [] => true | _ => false end) (q_ens Q).

Inductive vrun : Type :=
| vr_stop (why : string)
| vr_ok (T : TB) (A : TA) (q : QF) (o : EOUT).

Definition vrun_of (f : nat) (Q : QRY) (I : IP) : vrun :=
  match sat dcong f I with
  | run_stop w => vr_stop ("saturation: " ++ stop_str w)
  | run_ok T =>
      match ta dcong f I with
      | ta_stop w => vr_stop ("type algebra: " ++ tstop_str w)
      | ta_ok A =>
          match qI f I with
          | None => vr_stop "no decider"
          | Some q =>
              match ev Q T A q with
              | ev_stop w => vr_stop ("eval: " ++ estop_str w)
              | ev_ok o => vr_ok T A q o
              end
          end
      end
  end.

(* The computable conjuncts of evv_valid_scope (all of vscope), by name: the ones that fail.
   (inst_sch I = q_src Q is checked by reflexivity where it is proved.) *)

(* The two scope conjuncts evv_returns_typed and
   evv_from_distinct, as booleans; soundness: returns_typed_ok,
   from_distinct_ok below. *)
Definition returns_typed_b (Q : QRY) : bool :=
  forallb (fun p : string * (string * string) =>
    let '(a, (e, ty)) := p in
    match q_att_of sd Q a, q_block_of sd Q e with
    | Some t, Some b =>
        match eval_query_check.q_frozen_type _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd (q_src Q) b t with
        | type_ok s => sort_eqb sd sd s (s_ty ty)
        | _ => false
        end
    | _, _ => true
    end) (sch_atts (q_dst Q)).

Fixpoint nodupb (l : list string) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (String.eqb x) l') && nodupb l'
  end.

Lemma nodupb_ok (l : list string) : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn; intros H; [constructor|].
  apply andb_prop in H as [H1 H2]. constructor; [|exact (IH H2)].
  intros Hin. apply negb_true_iff in H1.
  assert (existsb (String.eqb x) l = true) as E
    by (apply existsb_exists; exists x; split; [exact Hin|apply String.eqb_refl]).
  rewrite E in H1; discriminate.
Qed.

Definition from_distinct_b (Q : QRY) : bool :=
  forallb (fun p => nodupb (map fst (qb_from (snd p)))) (q_ens Q).

(* The two typesides, compared by their printed form (a
   diagnostic only; scope_tac proves the equation itself). *)
Fixpoint lines_eqb (a b : list string) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => String.eqb x y && lines_eqb a' b'
  | _, _ => false
  end.
Definition same_ts_b (Q : QRY) : bool :=
  lines_eqb (typeside_block str_shows "Ty" [] (sch_ts (q_src Q)))
            (typeside_block str_shows "Ty" [] (sch_ts (q_dst Q))).

(* evv_empty_from_where. For every
   block with an empty FROM, every WHERE equation, carried by the empty
   transform (no generator, no labelled null) to I, has two sides of one
   sort in pu_eq_with's theory for that pair (I's collage with the
   pair's accepted external values declared, built as pu_th_with builds
   it) and dcong built on that collage answers "equal". Sound by
   dcong_right; with jt = sjt the theory is I's collage itself. The java
   map jt is a parameter so that eval_inst_valid_jkit can use it too. *)
Definition efw_srt_eqb (a b : string + string) : bool :=
  match a, b with
  | inl x, inl y => String.eqb x y
  | inr x, inr y => String.eqb x y
  | _, _ => false
  end.

Definition efw_Z (jt : list (string * string)) (I : IP) (l r : TM) : COL :=
  Spec.pi_inst.pi_dec_collage I
    ([] ++ Spec.pi_universal.pu_term_values jt otest sd
            (Spec.base_sig.sig_sorts (col_sig (inst_collage I))) [l; r]).

(* l = r holds in pu_eq_with's theory, as decided by dcong. *)
Definition efw_pair_b (jt : list (string * string)) (f : nat) (I : IP) (l r : TM) : bool :=
  match dcong f (efw_Z jt I l r) with
  | built_ok q =>
      match sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] l,
            sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] r with
      | Some s1, Some s2 =>
          efw_srt_eqb s1 s2 && match q [] l r with d_equal => true | _ => false end
      | _, _ => false
      end
  | built_refused _ => false
  end.

(* dcong answers "not equal" on the same question: then l = r is not
   provable with literals (used to show an input is outside the scope). *)
Definition efw_pair_neq_b (jt : list (string * string)) (f : nat) (I : IP) (l r : TM) : bool :=
  match dcong f (efw_Z jt I l r) with
  | built_ok q =>
      match sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] l,
            sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] r with
      | Some s1, Some s2 =>
          efw_srt_eqb s1 s2 && match q [] l r with d_not_equal => true | _ => false end
      | _, _ => false
      end
  | built_refused _ => false
  end.

Definition efw_block_b (jt : list (string * string)) (f : nat) (S : SCH) (I : IP) (b : QB) : bool :=
  forallb (fun e =>
    match tf_apply sd sd (Build_transform (qb_frozen S b) I [] []) (ieq_lhs e),
          tf_apply sd sd (Build_transform (qb_frozen S b) I [] []) (ieq_rhs e) with
    | inl l, inl r => efw_pair_b jt f I l r
    | _, _ => false
    end) (qb_where b).

Definition efw_b (jt : list (string * string)) (f : nat) (Q : QRY) (I : IP) : bool :=
  forallb (fun p => match qb_from (snd p) with
                    | [] => efw_block_b jt f (q_src Q) I (snd p)
                    | _ => true
                    end) (q_ens Q).

Definition scope_fails (f : nat) (Q : QRY) (I : IP) : list string :=
  let fl (nm : string) (b : bool) := if b then [] else [nm] in
  fl "sch_ts (q_src Q) = sch_ts (q_dst Q)" (same_ts_b Q)
  ++ fl "sch_wf (q_dst Q)" (dst_wf_b Q)
  ++ fl "inst_check I = inst_ok" (icheck_okb I)
  ++ fl "eval_query_check Q = eqc_ok" (eqc_okb f Q)
  ++ fl "FROM clauses entity-only" (no_sks_b Q)
  ++ fl "evv_returns_typed" (returns_typed_b Q)
  ++ fl "evv_from_distinct" (from_distinct_b Q)
  ++ fl "evv_empty_from_where (dcong)" (efw_b sjt f Q I)
  ++ fl "eval runs" (match vrun_of f Q I with vr_ok _ _ _ _ => true | _ => false end).

(* The computable conjuncts of evv_scope alone (the scope of
   eval_rows_transforms). *)
Definition rscope_fails (f : nat) (Q : QRY) (I : IP) : list string :=
  let fl (nm : string) (b : bool) := if b then [] else [nm] in
  fl "inst_check I = inst_ok" (icheck_okb I)
  ++ fl "eval_query_check Q = eqc_ok" (eqc_okb f Q)
  ++ fl "FROM clauses entity-only" (no_sks_b Q)
  ++ fl "evv_from_distinct" (from_distinct_b Q)
  ++ fl "eval runs" (match vrun_of f Q I with vr_ok _ _ _ _ => true | _ => false end).

(* 2. eval_out_valid, part by part *)
Definition prov_b (q : QF) (l r : TM) : bool :=
  match q [] l r with d_equal => true | _ => false end.

Definition vrows (o : EOUT) (e : string) : option (list string * list EROW) :=
  assoc_lookup sd e (evo_ens o).

Definition vev (o : EOUT) (x : string) (r : EROW) (t : STM) :=
  evv_eval sd sd sd sd sd sd sd sd sd sd sd o x r t.

Definition vtype (D : SCH) (o : EOUT) (y : TTM) :=
  term_type otest (evv_value_decls sjt D o) [] [] sd sd sd sd ES ES ES tgd y.

Definition has_ty_b (D : SCH) (o : EOUT) (y : TTM) (ty : string) : bool :=
  match vtype D o y with
  | type_ok s => sort_eqb sd sd s (s_ty ty)
  | _ => false
  end.

Definition ereprT (T : TB) (y : TTM) :=
  ev_reprT string string string string string string string string string string string string T y.

Definition rowname (rs : list EROW) (e : string) (r : EROW) : string :=
  match index_of r rs 0 with Some n => rid e n | None => e ++ ".?" end.

(* (1) *)
Definition v1_fails (D : SCH) (o : EOUT) : list string :=
  flat_map (fun e => match vrows o e with Some _ => [] | None => ["(1) no rows entry for entity " ++ e] end) (sch_ens D)
  ++ flat_map (fun p => if existsb (String.eqb (fst p)) (sch_ens D) then []
                        else ["(1) entry for " ++ fst p ++ ", not an entity of the target"]) (evo_ens o).

(* (2) *)
Definition v2_fails (D : SCH) (o : EOUT) : list string :=
  flat_map (fun e =>
    match vrows o e with
    | None => []
    | Some (_, rs) =>
        flat_map (fun k =>
          match assoc_lookup sd k (sch_fks D) with
          | Some (e1, e2) =>
              if String.eqb e1 e then
                flat_map (fun r =>
                  match evv_row_lookup rowb r (evo_fks o) with
                  | None => ["(2) no fk entry for row " ++ rowname rs e r]
                  | Some fl =>
                      match assoc_lookup sd k fl with
                      | None => ["(2) row " ++ rowname rs e r ++ " has no value for " ++ k]
                      | Some r' =>
                          match vrows o e2 with
                          | Some (_, rs2) => if existsb (rowb r') rs2 then []
                                             else ["(2) " ++ k ++ " of row " ++ rowname rs e r ++ " is not a row of " ++ e2]
                          | None => ["(2) no rows for " ++ e2]
                          end
                      end
                  end) rs
              else []
          | None => []
          end) (map fst (sch_fks D))
    end) (sch_ens D).

(* (3) *)
Definition v3_fails (D : SCH) (o : EOUT) : list string :=
  flat_map (fun e =>
    match vrows o e with
    | None => []
    | Some (_, rs) =>
        flat_map (fun a =>
          match assoc_lookup sd a (sch_atts D) with
          | Some (e1, ty) =>
              if String.eqb e1 e then
                flat_map (fun r =>
                  match evv_row_lookup rowb r (evo_atts o) with
                  | None => ["(3) no att entry for row " ++ rowname rs e r]
                  | Some al =>
                      match assoc_lookup sd a al with
                      | None => ["(3) row " ++ rowname rs e r ++ " has no value for " ++ a]
                      | Some y => if has_ty_b D o y ty then []
                                  else ["(3) " ++ a ++ " of row " ++ rowname rs e r ++ " = " ++ vshow y
                                        ++ " is not of type " ++ ty ++ " (" ++
                                        match vtype D o y with
                                        | type_ok (s_ty t) => "it has type " ++ t
                                        | type_ok (s_en t) => "it has entity " ++ t
                                        | type_bad _ _ => "it has no sort"
                                        end ++ ")"]
                      end
                  end) rs
              else []
          | None => []
          end) (map fst (sch_atts D))
    end) (sch_ens D).

(* (4) *)
(* A schema term as CQL's Term.toString prints it. *)
Fixpoint stshow (t : STM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ stshow a ++ " " ++ f ++ " " ++ stshow b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map stshow xs) ++ ")"
  | t_fk _ _ _ _ _ _ _ _ k a => stshow a ++ "." ++ k
  | t_att _ _ _ _ _ _ _ _ a x => stshow x ++ "." ++ a
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  | t_sk _ _ _ _ _ _ _ _ s => match s with end
  end.

Definition eq_holds_b (q : QF) (T : TB) (o : EOUT) (eq : SEQ) (r : EROW) : bool :=
  let x := sch_eq_var eq in
  match vev o x r (sch_eq_lhs eq), vev o x r (sch_eq_rhs eq) with
  | Some (inl rl), Some (inl rr) => rowb rl rr
  | Some (inr yl), Some (inr yr) =>
      match ereprT T yl, ereprT T yr with
      | ev_ok tl, ev_ok tr => prov_b q tl tr
      | _, _ => false
      end
  | _, _ => false
  end.

Definition v4_fails (q : QF) (T : TB) (D : SCH) (o : EOUT) : list string :=
  flat_map (fun eq =>
    match vrows o (sch_eq_en eq) with
    | None => []
    | Some (_, rs) =>
        flat_map (fun r => if eq_holds_b q T o eq r then []
          else ["(4) Algebra does not satisfy equation forall " ++ sch_eq_var eq ++ ". "
                ++ stshow (sch_eq_lhs eq) ++ " = " ++ stshow (sch_eq_rhs eq)
                ++ " on ID " ++ rowname rs (sch_eq_en eq) r]) rs
    end) (sch_eqs D).

Definition valid_fails (q : QF) (T : TB) (D : SCH) (o : EOUT) : list string :=
  v1_fails D o ++ v2_fails D o ++ v3_fails D o ++ v4_fails q T D o.

Definition valid_report (f : nat) (Q : QRY) (I : IP) : list string :=
  match vrun_of f Q I with
  | vr_stop w => ["eval stops: " ++ w]
  | vr_ok T _ q o =>
      match valid_fails q T (q_dst Q) o with
      | [] => ["eval_out_valid: all four parts hold"]
      | l => l
      end
  end.

(* 3. Rows as transforms, one block *)
Definition vrow_tf (S : SCH) (b : QB) (I : IP) (T : TB) (r : EROW) : option VTF :=
  evv_row_tf sd S b I T r.

Definition vsort (I : IP) (v : TM) :=
  sort_of sd sd sd sd sd sd sd sd sd (col_theory (inst_collage I)) [] v.

(* evv_tf_valid, with provability decided by q. *)
Definition tf_ok_b (q : QF) (h : VTF) : bool :=
  let I := tf_dst h in
  forallb (fun p => match tf_gen_img sd h (fst p) with
                    | Some v => match vsort I v with Some (inr en) => String.eqb en (snd p) | _ => false end
                    | None => false end) (inst_gens (tf_src h))
  && forallb (fun p => match tf_sk_img sd h (fst p) with
                    | Some v => match vsort I v with Some (inl ty) => String.eqb ty (snd p) | _ => false end
                    | None => false end) (inst_sks (tf_src h))
  && forallb (fun e => match tf_apply sd sd h (ieq_lhs e), tf_apply sd sd h (ieq_rhs e) with
                       | inl l, inl r => prov_b q l r
                       | _, _ => false end) (inst_eqs (tf_src h)).

(* evv_tf_same, with provability decided by q. *)
Definition tf_same_b (q : QF) (h h' : VTF) : bool :=
  forallb (fun p => match tf_gen_img sd h (fst p), tf_gen_img sd h' (fst p) with
                    | Some v, Some v' => prov_b q v v'
                    | _, _ => false end) (inst_gens (tf_src h))
  && forallb (fun p => match tf_sk_img sd h (fst p), tf_sk_img sd h' (fst p) with
                    | Some v, Some v' => prov_b q v v'
                    | _, _ => false end) (inst_sks (tf_src h)).

(* Every assignment of representatives of I's rows to the FROM variables. *)
Definition reps_at (T : TB) (en : string) : list TM :=
  map (fun p => snd (snd p)) (filter (fun p => String.eqb (fst (snd p)) en) (sat_rows T)).

Fixpoint assigns (T : TB) (gs : list (string * string)) : list (list (string * TM)) :=
  match gs with
  | [] => [[]]
  | (x, en) :: gs' =>
      flat_map (fun t => map (fun l => (x, t) :: l) (assigns T gs')) (reps_at T en)
  end.

Definition all_tfs (S : SCH) (b : QB) (I : IP) (T : TB) : list VTF :=
  map (fun l => Build_transform (qb_frozen S b) I l []) (assigns T (qb_gens_of (qb_from b))).

Fixpoint pairs {X : Type} (l : list X) : list (X * X) :=
  match l with [] => [] | x :: l' => map (fun y => (x, y)) l' ++ pairs l' end.

Definition img_str (h : VTF) : string :=
  "{" ++ String.concat ", " (map (fun p => fst p ++ " -> " ++ tshow (snd p)) (tf_gens h)) ++ "}".

(* The report for block e: (a), (b), (c), each as counts and failures. *)
Definition rt_report (f : nat) (Q : QRY) (I : IP) (e : string) : list string :=
  match vrun_of f Q I, q_block_of sd Q e with
  | vr_stop w, _ => ["eval stops: " ++ w]
  | _, None => ["no block " ++ e]
  | vr_ok T _ q o, Some b =>
      match vrows o e with
      | None => ["no rows entry " ++ e]
      | Some (_, rs) =>
          let S := q_src Q in
          let tfs := map (fun r => (r, vrow_tf S b I T r)) rs in
          let a_bad := flat_map (fun p => match snd p with
                         | Some h => if tf_ok_b q h then [] else ["(a) row " ++ rowname rs e (fst p) ++ " names " ++ img_str h ++ ", not a valid transform"]
                         | None => ["(a) row " ++ rowname rs e (fst p) ++ " names no transform"] end) tfs in
          let valid := filter (tf_ok_b q) (all_tfs S b I T) in
          let b_bad := flat_map (fun h =>
                         if existsb (fun p => match snd p with Some h' => tf_same_b q h h' | None => false end) tfs
                         then [] else ["(b) valid transform " ++ img_str h ++ " is named by no row"]) valid in
          let c_dup := flat_map (fun pr => if rowb (fst pr) (snd pr)
                         then ["(c) NoDup fails: row " ++ rowname rs e (fst pr) ++ " occurs twice"] else []) (pairs rs) in
          let c_inj := flat_map (fun pr =>
                         match snd (fst pr), snd (snd pr) with
                         | Some h, Some h' =>
                             if tf_same_b q h h' then
                               ["(c) rows " ++ cells_str (fst (fst pr)) ++ " and " ++ cells_str (fst (snd pr))
                                ++ " name the same transform " ++ img_str h]
                             else []
                         | _, _ => [] end) (pairs tfs) in
          ("block " ++ e ++ ": " ++ nat_str (List.length rs) ++ " rows, " ++ nat_str (List.length valid)
           ++ " valid transforms (of " ++ nat_str (List.length (all_tfs S b I T)) ++ " assignments)")
          :: a_bad ++ b_bad ++ c_dup ++ c_inj
      end
  end.

(* 4. Comparison lines *)
Definition cmp_valid (iname jname : string) (f : nat) (Q : QRY) (I : IP) : list string :=
  match vrun_of f Q I with
  | vr_stop w => ["error " ++ w]
  | vr_ok T _ q o =>
      match valid_fails q T (q_dst Q) o with
      | [] => cmp_ta iname dcong f I ++ out_lines jname (q_dst Q) o
      | m :: _ => ["error " ++ m]
      end
  end.

(* 5. The scope, proved on a concrete input.
   The objects evv_scope names, read off the computed runs (a dummy when
   the run stops; scope_tac then fails, since the computed equation
   does not hold). *)
Definition Tof (f : nat) (I : IP) : TB :=
  match sat dcong f I with run_ok T => T | run_stop _ => {| sat_rows := []; sat_fks := []; sat_nfs := [] |} end.
Definition Aof (f : nat) (I : IP) : TA :=
  match ta_of (inst_sch I) (inst_collage I) (Tof f I) with
  | ta_ok A => A | ta_stop _ => {| talg_sks := []; talg_eqs := [] |} end.
Definition qof (f : nat) (I : IP) : QF :=
  match qI f I with Some q => q | None => fun _ _ _ => d_equal end.
Definition oof (f : nat) (Q : QRY) (I : IP) : EOUT :=
  match ev Q (Tof f I) (Aof f I) (qof f I) with
  | ev_ok o => o
  | ev_stop _ => {| evo_ens := []; evo_fks := []; evo_atts := []; evo_talg := {| talg_sks := []; talg_eqs := [] |} |}
  end.
Definition Zof (I : IP) : COL :=
  match sat_en_collage (inst_sch I) (inst_collage I) with run_ok Z => Z | run_stop _ => inst_collage I end.
Definition qzof (f : nat) (I : IP) : QF :=
  match dcong f (Zof I) with built_ok q => q | built_refused _ => fun _ _ _ => d_equal end.

(* The scope at these objects: congruence decider dcong for saturation,
   for the WHERE questions and in every block of eval_query_check; no
   external types (sjt = []) on either side; query-level and
   foreign-key-level dont_validate off. *)
(* Two scopes. vscope is the scope of
   eval_inst_valid (evv_valid_scope), rscope the scope of
   eval_rows_transforms (evv_scope, the first conjunct of vscope). *)
Definition vscope (f : nat) (Q : QRY) (I : IP) : Prop :=
  evv_valid_scope sjt sjt otest sd sd sd sd sd sd sd sd sd sd sd sd Q I dcong f
    (Tof f I) (Aof f I) (qof f I) (fun _ => dcong) f (fun _ => false) (oof f Q I).
Definition rscope (f : nat) (Q : QRY) (I : IP) : Prop :=
  evv_scope sjt sjt otest sd sd sd sd sd sd sd sd sd sd sd sd Q I dcong f
    (Tof f I) (Aof f I) (qof f I) (fun _ => dcong) f (fun _ => false) (oof f Q I).
Lemma vscope_rscope (f : nat) (Q : QRY) (I : IP) : vscope f Q I -> rscope f Q I.
Proof. intro H. exact (proj1 H). Qed.

Lemma dcong_all_right :
  evv_deciders_right sd sd sd sd sd sd sd (fun _ : string => dcong).
Proof. intros e fuel Z q H. exact (Examples.base_saturate_correct_kit.dcong_right fuel Z q H). Qed.

Lemma lookup_in {X : Type} (k : string) (l : list (string * X)) v :
  assoc_lookup sd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' w] l IH]; cbn; [discriminate|].
  destruct (sd k k') as [->|_]; [intros H; injection H as <-; left; reflexivity|].
  intros H; right; exact (IH H).
Qed.

(* qb_sks_of = [] for every block, from the computed boolean. *)
Lemma no_sks_ok (Q : QRY) : no_sks_b Q = true ->
  forall e b, q_block_of sd Q e = Some b -> qb_sks_of (qb_from b) = [].
Proof.
  unfold no_sks_b, q_block_of. intros H e b Hb.
  apply lookup_in in Hb. rewrite forallb_forall in H.
  specialize (H _ Hb). cbn in H. destruct (qb_sks_of (qb_from b)); [reflexivity|discriminate].
Qed.


Lemma returns_typed_ok (Q : QRY) : returns_typed_b Q = true ->
  evv_returns_typed sjt otest sd sd sd sd sd sd sd sd Q.
Proof.
  unfold returns_typed_b. intros H a e ty t b Ha Ht Hb.
  apply lookup_in in Ha. rewrite forallb_forall in H. specialize (H _ Ha).
  cbn in H. rewrite Ht, Hb in H.
  destruct (eval_query_check.q_frozen_type _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd (q_src Q) b t)
    as [s|w r]; [|discriminate].
  destruct s as [x|x]; cbn in H; [destruct (sd x ty) as [->|]; [reflexivity|discriminate]|discriminate].
Qed.

Lemma from_distinct_ok (Q : QRY) : from_distinct_b Q = true ->
  evv_from_distinct sd Q.
Proof.
  unfold from_distinct_b, q_block_of. intros H e b Hb.
  apply lookup_in in Hb. rewrite forallb_forall in H. specialize (H _ Hb).
  exact (nodupb_ok _ H).
Qed.

(* The scope's two literal
   conjuncts (Q-lit, D-lit) and the with-literals provability of
   evv_tf_same. With sjt = [] no external value is accepted
   (pu_obj_accepted looks the type up in the empty java map), so every
   list js the two conjuncts quantify over is [], pi_declare Z [] is Z,
   and both reduce to the plain conjuncts. *)
Lemma evk_pi_declare_nil (Z : COL) : Spec.pi_inst.pi_declare Z [] = Z.
Proof. destruct Z; unfold Spec.pi_inst.pi_declare; cbn; rewrite app_nil_r; reflexivity. Qed.

Lemma evk_not_accepted (sorts : list string) (p : string * string) :
  Spec.pi_universal.pu_obj_accepted sjt otest sd sorts p = false.
Proof. unfold Spec.pi_universal.pu_obj_accepted, sjt. cbn. apply andb_false_r. Qed.

Lemma evk_js_nil (sorts : list string) (js : list (string * string)) :
  (forall p, In p js -> Spec.pi_universal.pu_obj_accepted sjt otest sd sorts p = true) -> js = [].
Proof.
  destruct js as [|p js]; [reflexivity|]. intros H.
  specialize (H p (or_introl eq_refl)). rewrite evk_not_accepted in H. discriminate H.
Qed.

Lemma evk_term_values_nil (sorts : list string) (ts : list TM) :
  Spec.pi_universal.pu_term_values sjt otest sd sorts ts = [].
Proof.
  unfold Spec.pi_universal.pu_term_values.
  induction (flat_map term_objs ts) as [|p l IH]; [reflexivity|].
  cbn. rewrite evk_not_accepted. exact IH.
Qed.

(* (Q-lit) for any q that answers rightly on I's collage, with sjt. *)
Lemma evk_qlit_nojava (I : IP) (q : QF) :
  answers_right sd sd sd sd sd sd sd sd sd (col_theory (inst_collage I)) q ->
  forall js : list (string * string),
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted sjt otest sd
         (Spec.base_sig.sig_sorts (col_sig (inst_collage I))) p = true) ->
    answers_right sd sd sd sd sd sd sd sd sd
      (col_theory (Spec.pi_inst.pi_declare (inst_collage I) js)) q.
Proof.
  intros H js Hjs. rewrite (evk_js_nil _ js Hjs), evk_pi_declare_nil. exact H.
Qed.

(* (D-lit) for dcong, with sjt. *)
Lemma evk_dcong_lit_right : forall e : string,
  Spec.pi_universal.pu_decider_right sjt otest sd sd sd sd sd sd sd sd sd dcong.
Proof.
  intros _ fuel Z q js Hb Hjs. rewrite (evk_js_nil _ js Hjs), evk_pi_declare_nil.
  exact (Examples.base_saturate_correct_kit.dcong_right fuel Z q Hb).
Qed.

(* pu_eq_with with sjt is plain provability in I's collage. *)
Lemma evk_eq_with_plain (P : IP) (u v : TM) :
  Spec.pi_universal.pu_eq_with sjt otest sd sd sd sd sd sd sd sd sd P [] u v
  = provable sd sd sd sd sd sd sd sd sd (col_theory (inst_collage P)) [] u v.
Proof.
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite evk_term_values_nil. reflexivity.
Qed.

Lemma efw_srt_eqb_ok a b : efw_srt_eqb a b = true -> a = b.
Proof.
  destruct a as [x|x], b as [y|y]; cbn; intro H; try discriminate H;
    apply String.eqb_eq in H; subst; reflexivity.
Qed.

Lemma efw_pair_ok (jt : list (string * string)) (f : nat) (I : IP) (l r : TM) :
  efw_pair_b jt f I l r = true ->
  Spec.pi_universal.pu_eq_with jt otest sd sd sd sd sd sd sd sd sd I [] l r.
Proof.
  unfold efw_pair_b. destruct (dcong f (efw_Z jt I l r)) as [q|w] eqn:Ed; [|discriminate].
  destruct (sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] l) as [s1|] eqn:E1;
    [|discriminate].
  destruct (sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] r) as [s2|] eqn:E2;
    [|discriminate].
  intro H. apply andb_prop in H as [Hs Hq]. apply efw_srt_eqb_ok in Hs. subst s2.
  destruct (q [] l r) eqn:Eq; try discriminate Hq.
  pose proof (Examples.base_saturate_correct_kit.dcong_right f _ q Ed [] l r) as Hr.
  destruct Hr as [Hr _].
  { split; [intros x s []|exists s1; split; assumption]. }
  exact (Hr Eq).
Qed.

Lemma efw_pair_neq_ok (jt : list (string * string)) (f : nat) (I : IP) (l r : TM) :
  efw_pair_neq_b jt f I l r = true ->
  ~ Spec.pi_universal.pu_eq_with jt otest sd sd sd sd sd sd sd sd sd I [] l r.
Proof.
  unfold efw_pair_neq_b. destruct (dcong f (efw_Z jt I l r)) as [q|w] eqn:Ed; [|discriminate].
  destruct (sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] l) as [s1|] eqn:E1;
    [|discriminate].
  destruct (sort_of sd sd sd sd sd sd sd sd sd (col_theory (efw_Z jt I l r)) [] r) as [s2|] eqn:E2;
    [|discriminate].
  intro H. apply andb_prop in H as [Hs Hq]. apply efw_srt_eqb_ok in Hs. subst s2.
  destruct (q [] l r) eqn:Eq; try discriminate Hq.
  pose proof (Examples.base_saturate_correct_kit.dcong_right f _ q Ed [] l r) as Hr.
  destruct Hr as [_ Hr].
  { split; [intros x s []|exists s1; split; assumption]. }
  exact (Hr Eq).
Qed.

Lemma efw_ok (jt : list (string * string)) (f : nat) (Q : QRY) (I : IP) :
  efw_b jt f Q I = true ->
  evv_empty_from_where jt otest sd sd sd sd sd sd sd sd sd sd Q I.
Proof.
  unfold efw_b. intros H e b Hb Hfrom.
  apply lookup_in in Hb. rewrite forallb_forall in H. specialize (H _ Hb).
  cbn [snd] in H. rewrite Hfrom in H.
  unfold evv_tf_valid. cbv zeta. split; [|split].
  - intros g en (l1 & l2 & E & _).
    change (qb_gens_of (qb_from b) = (l1 ++ (g, en) :: l2)%list) in E.
    rewrite Hfrom in E. destruct l1; discriminate E.
  - intros s ty (l1 & l2 & E & _).
    change (qb_sks_of (qb_from b) = (l1 ++ (s, ty) :: l2)%list) in E.
    rewrite Hfrom in E. destruct l1; discriminate E.
  - intros e0 Hin. change (In e0 (qb_where b)) in Hin.
    unfold efw_block_b in H. rewrite forallb_forall in H. specialize (H e0 Hin).
    destruct (tf_apply sd sd (Build_transform (qb_frozen (q_src Q) b) I [] []) (ieq_lhs e0))
      as [l|m] eqn:El; [|discriminate H].
    destruct (tf_apply sd sd (Build_transform (qb_frozen (q_src Q) b) I [] []) (ieq_rhs e0))
      as [r|m] eqn:Er; [|discriminate H].
    exists l, r. split; [split; assumption|].
    exact (efw_pair_ok jt f I l r H).
Qed.

(* Proves vscope f Q I by computation, when every computed part holds. *)
(* The twelve conjuncts of evv_scope, in order, after unfolding. *)
Ltac rscope_body f I :=
  split; [reflexivity|];
  split; [apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof
                          _ _ _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd sd sd _));
          vm_compute; reflexivity|];
  split; [exists (Zof I), (qzof f I);
          split; [vm_compute; reflexivity|];
          split; [vm_compute; reflexivity|];
          apply (Examples.base_saturate_correct_kit.dcong_right f); vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [apply (Examples.base_saturate_correct_kit.dcong_right f); vm_compute; reflexivity|];
  split; [apply evk_qlit_nojava; apply (Examples.base_saturate_correct_kit.dcong_right f);
          vm_compute; reflexivity|];
  split; [exact dcong_all_right|];
  split; [vm_compute; reflexivity|];
  split; [apply no_sks_ok; vm_compute; reflexivity|];
  split; [apply from_distinct_ok; vm_compute; reflexivity|];
  vm_compute; reflexivity.

(* Proves rscope f Q I (evv_scope) by computation. *)
Ltac rscope_tac f I := unfold rscope, evv_scope; rscope_body f I.

(* Proves vscope f Q I (evv_valid_scope) by computation, when every
   computed part holds: evv_scope, then the six conjuncts only
   eval_inst_valid takes. *)
Ltac scope_tac f I :=
  unfold vscope, evv_valid_scope;
  split; [unfold evv_scope; rscope_body f I|];
  split; [reflexivity|];
  split; [vm_compute; reflexivity|];
  split; [apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof
                          _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd _));
          vm_compute; reflexivity|];
  split; [exact evk_dcong_lit_right|];
  split; [apply returns_typed_ok; vm_compute; reflexivity|];
  apply (efw_ok sjt f); vm_compute; reflexivity.

(* A transform whose generator images all have a sort, and whose source
   has no labelled null, is the same transform as itself (pv_refl). *)
Lemma same_refl (h : VTF) :
  (forall g, has_key (inst_gens (tf_src h)) g ->
     exists v s, tf_gen_img sd h g = Some v /\ vsort (tf_dst h) v = Some s) ->
  inst_sks (tf_src h) = [] ->
  evv_tf_same sjt otest sd sd sd sd sd sd sd sd sd sd sd h h.
Proof.
  intros Hg Hs. unfold evv_tf_same.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros g Hk. destruct (Hg g Hk) as [v [s [Hv Hsort]]].
    exists v, v. split; [exact Hv|]. split; [exact Hv|].
    rewrite evk_eq_with_plain. eapply pv_refl; [intros x s' []|exact Hsort].
  - intros s [v Hin]. rewrite Hs in Hin. destruct Hin.
Qed.
