(* Shared helpers for the examples of piece eval-query-check. Not an example by itself.
   Nothing here is used by the spec. All carriers are strings;
   Obj = Cls = string; no external types (src_java_tys = dst_java_tys =
   []) and an object test that accepts everything (no example uses an
   external value).

   Contents
   1. eqc: the piece with string_dec everywhere, fuel 200, and a printer
      for its answer (ok / skipped / the error's constructor and key).
   2. Boolean versions of the five conditions of the statement (q_total,
      q_blocks_sorted, q_fk_valid, q_returns_sorted, q_teq_respected),
      written from their definitions with the spec's own helpers. They
      compute; they are not proofs. Then the five propositions checked
      on one input, for any program of the piece's shape (so the same
      check can be run on trivial programs, section 3).
   3. Other programs, for the "trivial program" question.
   4. The queries of the examples: the cut-down Query.cql (from
      Examples.rel_query_kit), its variant with target equations, and
      small own pieces.
   5. Comparison helpers: the answer printed as CQL's page is compared
      (`accepted`, `error <text>`, or `frozen Q X` once accepted), the
      switches read from the option lists, and input lines for the
      foreign-key-clause options. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_decide
  Spec.base_term_type Spec.base_transform_check Spec.rel_query
  Spec.eval_query_check
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit
  Examples.eval_query_id_kit Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".
(* The spec's constructors take their section variables as explicit
   parameters; patterns below leave them out. *)
Set Asymmetric Patterns.

(* ------------------------------------------------------------------ *)
(* 1. The piece with strings                                           *)
(* ------------------------------------------------------------------ *)

Definition sjt : list (string * string) := [].
Definition otest (c o : string) : Spec.base_term_type.obj_verdict :=
  Spec.base_term_type.obj_ok.

Abbreviation EQR := (eqc_result string string string string string string string
                      string string string string).
Abbreviation EQE := (eqc_error string string string string string string string
                      string string string string).
Abbreviation SEQ := (sch_eq string string string string string string string).

Definition eqc (d_of : string -> DEC) (fk_dv : string -> bool) (q_dv : bool) (Q : QRY)
    : EQR :=
  Spec.eval_query_check.eval_query_check sjt sjt otest sd sd sd sd sd sd sd sd sd
    d_of 200 fk_dv q_dv Q.

(* Every block gets the same decider. *)
Definition all_d (d : DEC) : string -> DEC := fun _ => d.
Definition no_dv : string -> bool := fun _ => false.
Definition all_dv : string -> bool := fun _ => true.

Definition qmiss_str (m : QMISS) : string :=
  match m with
  | qm_not_fk k => "qm_not_fk " ++ k
  | qm_no_block e => "qm_no_block " ++ e
  | qm_no_fk k => "qm_no_fk " ++ k
  end.

Definition fkerr_str (e : q_fk_error string string string string string string string
                        string string string) : string :=
  match e with
  | qfe_missing m => "qfe_missing (" ++ qmiss_str m ++ ")"
  | qfe_gen_no_image x en => "qfe_gen_no_image " ++ x ++ " : " ++ en
  | qfe_gen_image_fault x u _ _ => "qfe_gen_image_fault " ++ x ++ " -> " ++ qst u
  | qfe_gen_image_sort x _ want => "qfe_gen_image_sort " ++ x ++ " (wants " ++ want ++ ")"
  | qfe_sk_no_image x ty => "qfe_sk_no_image " ++ x ++ " : " ++ ty
  | qfe_sk_image_fault x u _ _ => "qfe_sk_image_fault " ++ x ++ " -> " ++ qst u
  | qfe_sk_image_sort x _ want => "qfe_sk_image_sort " ++ x ++ " (wants " ++ want ++ ")"
  | qfe_eqs (tce_not_provable e l r) =>
      "qfe_eqs tce_not_provable " ++ qst (ieq_lhs e) ++ " = " ++ qst (ieq_rhs e)
        ++ " ~> " ++ qst l ++ " = " ++ qst r
  | qfe_eqs (tce_undecided e _ _ _) =>
      "qfe_eqs tce_undecided " ++ qst (ieq_lhs e) ++ " = " ++ qst (ieq_rhs e)
  | qfe_eqs _ => "qfe_eqs (other tfc_error)"
  end.

Definition blkerr_str (e : q_block_error string string string string string string
                         string string) : string :=
  match e with
  | qbe_gen_entity x en => "qbe_gen_entity " ++ x ++ " : " ++ en
  | qbe_sk_type x ty => "qbe_sk_type " ++ x ++ " : " ++ ty
  | qbe_eq_side e _ w _ => "qbe_eq_side " ++ qst (ieq_lhs e) ++ " = " ++ qst (ieq_rhs e)
                             ++ " at " ++ qst w
  | qbe_eq_sorts e _ _ => "qbe_eq_sorts " ++ qst (ieq_lhs e) ++ " = " ++ qst (ieq_rhs e)
  end.

Definition cf_str (f : q_carry_fail string string string string) : string :=
  match f with
  | qcf_anomaly => "qcf_anomaly"
  | qcf_no_return a => "qcf_no_return " ++ a
  | qcf_att_not_target a => "qcf_att_not_target " ++ a
  | qcf_no_transform k m => "qcf_no_transform " ++ k ++ " (" ++ qmiss_str m ++ ")"
  | qcf_no_block e => "qcf_no_block " ++ e
  | qcf_image k _ => "qcf_image " ++ k
  end.

Definition ostr (o : option string) : string :=
  match o with Some u => "at " ++ u | None => "type-sorted" end.

Definition err_str (e : EQE) : string :=
  match e with
  | qce_no_block en => "qce_no_block " ++ en
  | qce_block_not_target en => "qce_block_not_target " ++ en
  | qce_no_return a en => "qce_no_return " ++ a ++ " at " ++ en
  | qce_return_not_target a => "qce_return_not_target " ++ a
  | qce_no_fk_clause k => "qce_no_fk_clause " ++ k
  | qce_fk_clause_not_target k => "qce_fk_clause_not_target " ++ k
  | qce_block en err => "qce_block " ++ en ++ ": " ++ blkerr_str err
  | qce_fk k err => "qce_fk " ++ k ++ ": " ++ fkerr_str err
  | qce_att_missing a f => "qce_att_missing " ++ a ++ ": " ++ cf_str f
  | qce_att_type a w _ => "qce_att_type " ++ a ++ " at " ++ qst w
  | qce_teq_type _ _ _ => "qce_teq_type"
  | qce_teq_carry _ st _ f => "qce_teq_carry " ++ ostr st ++ ": " ++ cf_str f
  | qce_teq_no_block _ en => "qce_teq_no_block " ++ en
  | qce_teq_not_provable _ st l r =>
      "qce_teq_not_provable " ++ ostr st ++ ": " ++ qst l ++ " = " ++ qst r
  | qce_teq_undecided _ st l r _ =>
      "qce_teq_undecided " ++ ostr st ++ ": " ++ qst l ++ " = " ++ qst r
  | qce_fk_again k err => "qce_fk_again " ++ k ++ ": " ++ fkerr_str err
  end.

Definition res_str (r : EQR) : string :=
  match r with
  | eqc_ok => "eqc_ok"
  | eqc_skipped => "eqc_skipped"
  | eqc_bad e => "eqc_bad " ++ err_str e
  end.

(* The answer with both settings of the query-level switch. *)
Definition both (d_of : string -> DEC) (fk_dv : string -> bool) (Q : QRY) : list string :=
  ["q_dv=false: " ++ res_str (eqc d_of fk_dv false Q);
   "q_dv=true:  " ++ res_str (eqc d_of fk_dv true Q)].

(* ------------------------------------------------------------------ *)
(* 2. The five conditions as booleans, and the five propositions       *)
(* ------------------------------------------------------------------ *)

Definition hk {A : Type} (l : list (string * A)) (k : string) : bool :=
  existsb (fun p => if string_dec (fst p) k then true else false) l.

Definition srt_eqb (s t : sort string string) : bool := sort_eqb sd sd s t.

(* q_total *)
Definition b_total (Q : QRY) : bool :=
  let D := q_dst Q in
  forallb (hk (q_ens Q)) (sch_ens D)
  && forallb (fun p => smem (fst p) (sch_ens D)) (q_ens Q)
  && forallb (fun p => hk (q_atts Q) (fst p)) (sch_atts D)
  && forallb (fun p => hk (sch_atts D) (fst p)) (q_atts Q)
  && forallb (fun p => hk (q_fks Q) (fst p)) (sch_fks D)
  && forallb (fun p => hk (sch_fks D) (fst p)) (q_fks Q).

Definition ftype (S : SCH) (b : QB) (t : TM) :=
  q_frozen_type _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd S b t.

(* q_blocks_sorted: over every key e with q_block_of Q e = Some b *)
Definition b_blocks_sorted (Q : QRY) : bool :=
  let S := q_src Q in
  forallb (fun p =>
    match q_block_of sd Q (fst p) with
    | None => true
    | Some b =>
        forallb (fun g => smem (snd g) (sch_ens S)) (qb_gens_of (qb_from b))
        && forallb (fun s => smem (snd s) (sig_sorts (ts_sig (sch_ts S))))
             (qb_sks_of (qb_from b))
        && forallb (fun w =>
             match ftype S b (ieq_lhs w), ftype S b (ieq_rhs w) with
             | type_ok s1, type_ok s2 => srt_eqb s1 s2
             | _, _ => false
             end) (qb_where b)
    end) (q_ens Q).

Definition dp (d_of : string -> DEC) (e : string) (I : IP) :=
  q_dp _ _ _ _ _ _ _ _ d_of 200 e I.

Definition tftype (T : TF) (u : TM) :=
  q_tf_dst_type _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd T u.

(* q_fk_valid dv Q k *)
Definition b_fk_valid (d_of : string -> DEC) (dv : bool) (Q : QRY) (k : string) : bool :=
  match assoc_lookup sd k (sch_fks (q_dst Q)) with
  | None => true
  | Some (e1, _) =>
      match q_fk_transform sd sd Q k with
      | inr _ => false
      | inl T =>
          forallb (fun p =>
            match assoc_lookup sd (fst p) (tf_gens T) with
            | Some u => match tftype T u with
                        | type_ok s => srt_eqb s (s_en (snd p))
                        | _ => false end
            | None => false
            end) (inst_gens (tf_src T))
          && forallb (fun p =>
            match assoc_lookup sd (fst p) (tf_sks T) with
            | Some u => match tftype T u with
                        | type_ok s => srt_eqb s (s_ty (snd p))
                        | _ => false end
            | None => false
            end) (inst_sks (tf_src T))
          && match tf_eqs_check sjt otest sd sd sd sd sd sd sd sd sd sd dv
                     (dp d_of e1 (tf_dst T)) T, dv with
             | tfc_types_only, true => true
             | tfc_ok, false => true
             | _, _ => false
             end
      end
  end.

Definition b_fks_valid (d_of : string -> DEC) (fk_dv : string -> bool) (Q : QRY) : bool :=
  forallb (fun p => b_fk_valid d_of (fk_dv (fst p)) Q (fst p)) (q_fks Q).
Definition b_fks_valid_off (d_of : string -> DEC) (Q : QRY) : bool :=
  forallb (fun p => b_fk_valid d_of false Q (fst p)) (q_fks Q).

(* q_returns_sorted *)
Definition b_returns_sorted (Q : QRY) : bool :=
  forallb (fun p =>
    match q_att_of sd Q (fst p), assoc_lookup sd (fst p) (sch_atts (q_dst Q)) with
    | Some t, Some (e, _) =>
        match q_block_of sd Q e with
        | Some b => match ftype (q_src Q) b t with type_ok _ => true | _ => false end
        | None => false
        end
    | _, _ => true
    end) (q_atts Q).

(* q_block_proves and q_teq_respected *)
Definition b_proves (d_of : string -> DEC) (Q : QRY) (en : string) (l r : TM) : bool :=
  match q_block_of sd Q en with
  | Some b => match ask (dp d_of en (qb_frozen (q_src Q) b)) [] l r with
              | d_equal => true | _ => false end
  | None => false
  end.

Definition b_teq (d_of : string -> DEC) (Q : QRY) (e : SEQ) : bool :=
  let en := sch_eq_en e in
  match q_dst_type _ _ _ _ _ _ _ _ _ _ _ sjt otest sd sd sd sd sd sd Q e (sch_eq_lhs e) with
  | type_ok (s_ty _) =>
      match q_transT _ _ _ _ _ _ _ _ _ _ sd sd sd sd Q (sch_eq_lhs e),
            q_transT _ _ _ _ _ _ _ _ _ _ sd sd sd sd Q (sch_eq_rhs e) with
      | inl l, inl r => b_proves d_of Q en l r
      | _, _ => false
      end
  | type_ok (s_en rn) =>
      match q_block_of sd Q rn with
      | Some br =>
          forallb (fun p =>
            match q_carry _ _ _ _ _ _ _ _ _ _ sd sd sd Q (sch_eq_lhs e) (gen (fst p)) rn,
                  q_carry _ _ _ _ _ _ _ _ _ _ sd sd sd Q (sch_eq_rhs e) (gen (fst p)) rn with
            | inl l, inl r => b_proves d_of Q en l r
            | _, _ => false
            end) (qb_gens_of (qb_from br))
      | None => false
      end
  | type_bad _ _ => false
  end.

Definition b_teqs (d_of : string -> DEC) (Q : QRY) : bool :=
  forallb (b_teq d_of Q) (sch_eqs (q_dst Q)).

(* The answer of a program, without the error's details. *)
Inductive verdict := v_ok | v_skipped | v_bad (why : string).
Definition of_eqc (r : EQR) : verdict :=
  match r with eqc_ok => v_ok | eqc_skipped => v_skipped | eqc_bad e => v_bad (err_str e) end.
Definition PROG : Type := (string -> DEC) -> (string -> bool) -> bool -> QRY -> verdict.
Definition piece : PROG := fun d f q Q => of_eqc (eqc d f q Q).

Definition is_v_ok (v : verdict) : bool := match v with v_ok => true | _ => false end.
Definition is_v_sk (v : verdict) : bool := match v with v_skipped => true | _ => false end.

(* The five propositions on one input (d_of, fk_dv, Q), both q_dv. *)
Definition p1 (P : PROG) d f Q : bool := negb (is_v_ok (P d f true Q)).
Definition p2 (P : PROG) d f Q : bool := negb (is_v_sk (P d f false Q)).
Definition p3 (P : PROG) d f Q : bool :=
  forallb (fun qdv =>
    if is_v_ok (P d f qdv Q) || is_v_sk (P d f qdv Q)
    then b_total Q && b_blocks_sorted Q && b_fks_valid d f Q
    else true) [false; true].
Definition p4 (P : PROG) d f Q : bool :=
  if is_v_ok (P d f false Q)
  then b_returns_sorted Q && b_teqs d Q && b_fks_valid_off d Q
  else true.
Definition conds d f Q : bool :=
  b_total Q && b_blocks_sorted Q && b_fks_valid d f Q && b_returns_sorted Q
  && b_teqs d Q && b_fks_valid_off d Q.
Definition p5 (P : PROG) d f Q : bool :=
  if conds d f Q then is_v_ok (P d f false Q) else true.

Definition bstr (b : bool) : string := if b then "true" else "false".

(* One line: the conditions one by one, then the five propositions. *)
Definition props (P : PROG) d f Q : list string :=
  ["conditions: total=" ++ bstr (b_total Q) ++ " blocks_sorted=" ++ bstr (b_blocks_sorted Q)
     ++ " fk_valid(fk_dv)=" ++ bstr (b_fks_valid d f Q)
     ++ " returns_sorted=" ++ bstr (b_returns_sorted Q)
     ++ " teqs_respected=" ++ bstr (b_teqs d Q)
     ++ " fk_valid(false)=" ++ bstr (b_fks_valid_off d Q);
   "props: p1=" ++ bstr (p1 P d f Q) ++ " p2=" ++ bstr (p2 P d f Q) ++ " p3=" ++ bstr (p3 P d f Q)
     ++ " p4=" ++ bstr (p4 P d f Q) ++ " p5=" ++ bstr (p5 P d f Q)].

Definition props_ok (P : PROG) d f Q : bool :=
  p1 P d f Q && p2 P d f Q && p3 P d f Q && p4 P d f Q && p5 P d f Q.

(* Everything about one example: the piece's two answers, the
   conditions, the five propositions. *)
Definition report (d_of : string -> DEC) (fk_dv : string -> bool) (Q : QRY) : list string :=
  both d_of fk_dv Q ++ props piece d_of fk_dv Q.

(* ------------------------------------------------------------------ *)
(* 3. Other programs                                                   *)
(* ------------------------------------------------------------------ *)

(* Always refuses. *)
Definition t_refuse : PROG := fun _ _ _ _ => v_bad "always".
(* Always accepts (ok, or skipped with the switch on). *)
Definition t_accept : PROG := fun _ _ q _ => if q then v_skipped else v_ok.
(* The piece with the switch off; always refuses with the switch on. *)
Definition t_refuse_on : PROG := fun d f q Q => if q then v_bad "switch on" else piece d f false Q.
(* The piece, ignoring the foreign-key clauses' own switches. *)
Definition t_ignore_fk_dv : PROG := fun d _ q Q => piece d no_dv q Q.
(* The piece, ignoring the query-level switch (validates everything). *)
Definition t_ignore_q_dv : PROG := fun d f _ Q => piece d f false Q.

Definition trivials (d_of : string -> DEC) (fk_dv : string -> bool) (Q : QRY) : list string :=
  map (fun np => fst np ++ ": props " ++ bstr (props_ok (snd np) d_of fk_dv Q)
                 ++ "; q_dv=true answer "
                 ++ match snd np d_of fk_dv true Q with
                    | v_ok => "ok" | v_skipped => "skipped" | v_bad _ => "refused" end
                 ++ "; q_dv=false answer "
                 ++ match snd np d_of fk_dv false Q with
                    | v_ok => "ok" | v_skipped => "skipped" | v_bad _ => "refused" end)
    [("piece", piece); ("always_refuse", t_refuse); ("always_accept", t_accept);
     ("refuse_when_on", t_refuse_on); ("ignore_fk_dv", t_ignore_fk_dv);
     ("ignore_q_dv", t_ignore_q_dv)].

(* ------------------------------------------------------------------ *)
(* 4. Queries                                                          *)
(* ------------------------------------------------------------------ *)

(* Rebuild a query with other parts. *)
Definition with_ens (Q : QRY) (ens : list (string * QB)) : QRY :=
  Build_query (q_src Q) (q_dst Q) ens (q_atts Q) (q_fks Q).
Definition with_atts (Q : QRY) (atts : list (string * TM)) : QRY :=
  Build_query (q_src Q) (q_dst Q) (q_ens Q) atts (q_fks Q).
Definition with_fks (Q : QRY) (fks : list (string * QK)) : QRY :=
  Build_query (q_src Q) (q_dst Q) (q_ens Q) (q_atts Q) fks.
Definition with_dst (Q : QRY) (D : SCH) : QRY :=
  Build_query (q_src Q) D (q_ens Q) (q_atts Q) (q_fks Q).

(* Query.cql's blocks, one by one (as in rel_query_kit.qc_Q). *)
Definition gm_blk : QB := blk [ent "m" "Man"; ent "w" "Woman"]
                            [(att "fav_book_m" (gen "m"), att "fav_book_w" (gen "w"))].
Definition male_blk : QB := blk [ent "man" "Man"] [].
Definition pgm_blk : QB := blk [ent "man" "Man"; ent "woman" "Woman"]
                             [(att "fav_book_m" (gen "man"), att "fav_book_w" (gen "woman"));
                              (att "paying" (gen "man"), app "true" [])].
(* The PayingGoodMatch block without the fav_book WHERE: the is_a
   transform's equation m.fav_book_m = w.fav_book_w no longer holds. *)
Definition pgm_blk_weak : QB := blk [ent "man" "Man"; ent "woman" "Woman"]
                                  [(att "paying" (gen "man"), app "true" [])].
Definition qc_Q_weak : QRY :=
  with_ens qc_Q [("GoodMatch", gm_blk); ("Male", male_blk); ("PayingGoodMatch", pgm_blk_weak)].

(* Query.cql with target equations: Target gains pman: PayingGoodMatch -> Male, the path
   equation PayingGoodMatch.is_a.for_man = PayingGoodMatch.pman, the
   attributes paid and wname and two observation equations. *)
Definition t2_Target : SCH := mk_sch qc_Ty ["Male"; "GoodMatch"; "PayingGoodMatch"]
  [("is_a", ("PayingGoodMatch", "GoodMatch")); ("for_man", ("GoodMatch", "Male"));
   ("pman", ("PayingGoodMatch", "Male"))]
  [("man_name", ("Male", "String")); ("woman_name", ("GoodMatch", "String"));
   ("paid", ("PayingGoodMatch", "Bool")); ("wname", ("PayingGoodMatch", "String"))]
  [seq "v" "PayingGoodMatch" (spath "v" ["is_a"; "for_man"]) (spath "v" ["pman"]);
   seq "x" "PayingGoodMatch" (satt "paid" (svar "x")) (scon "true");
   seq "x" "PayingGoodMatch" (satt "wname" (svar "x")) (satt "woman_name" (spath "x" ["is_a"]))].

Definition t2_pgm (wh : list (TM * TM)) : QB :=
  blk [ent "man" "Man"; ent "woman" "Woman"; ent "man2" "Man"] wh.
Definition t2_wh_full : list (TM * TM) :=
  [(att "fav_book_m" (gen "man"), att "fav_book_w" (gen "woman"));
   (att "paying" (gen "man"), app "true" [])].
Definition t2_wh_nopay : list (TM * TM) :=
  [(att "fav_book_m" (gen "man"), att "fav_book_w" (gen "woman"))].

Definition t2_Q (wh : list (TM * TM)) (wname_ret : TM) (pman_img : TM) : QRY :=
  Build_query qc_Source t2_Target
    [("GoodMatch", gm_blk); ("Male", male_blk); ("PayingGoodMatch", t2_pgm wh)]
    [("woman_name", att "name_w" (gen "w")); ("man_name", att "name_m" (gen "man"));
     ("paid", att "paying" (gen "man")); ("wname", wname_ret)]
    [("for_man", clause [("man", gen "m")] []);
     ("is_a", clause [("m", gen "man"); ("w", gen "woman")] []);
     ("pman", clause [("man", pman_img)] [])].

Definition t2_ok : QRY := t2_Q t2_wh_full (att "name_w" (gen "woman")) (gen "man").

(* ------------------------------------------------------------------ *)
(* 5. Comparison helpers                                               *)
(* ------------------------------------------------------------------ *)

(* The switches, read from the option lists that are also printed as
   the input: the query-level options, and per foreign-key clause its
   own options. *)
Definition opt_true (opts : list (string * string)) (key : string) : bool :=
  match assoc_lookup sd key opts with
  | Some v => if string_dec v "true" then true else false
  | None => false
  end.
Definition q_dv_of (opts : list (string * string)) : bool := opt_true opts "dont_validate_unsafe".
Definition fk_dv_of (fkopts : list (string * list (string * string))) : string -> bool :=
  fun k => match assoc_lookup sd k fkopts with
           | Some o => opt_true o "dont_validate_unsafe"
           | None => false
           end.

(* Input lines for the options written inside a foreign-key clause
   (`k -> {... options key = value}`): cql_input.v has no such line;
   they are read by hand with the query lines. *)
Definition fk_option_extras (fkopts : list (string * list (string * string))) : list cql_extra :=
  flat_map (fun ko => map (fun kv => ("fk_clause_options " ++ fst ko, fst kv, snd kv)) (snd ko))
    fkopts.

(* What CQL's page shows for a file declaring only the query: the
   query accepted, or refused. *)
Definition check_cmp (d_of : string -> DEC) (fk_dv : string -> bool) (q_dv : bool) (Q : QRY)
    : list string :=
  match eqc d_of fk_dv q_dv Q with
  | eqc_bad e => ["error " ++ err_str e]
  | _ => ["accepted"]
  end.

(* A file declaring the query and `instance NAME = frozen Q X`: if the
   check accepts, the frozen instance (printed as in eval_query_id_kit
   with decider d), else the refusal. *)
Definition check_frozen_cmp (d_of : string -> DEC) (fk_dv : string -> bool) (q_dv : bool)
    (Q : QRY) (name : string) (d : DEC) (x : string) (opts : list (string * string))
    : list string :=
  match eqc d_of fk_dv q_dv Q with
  | eqc_bad e => ["error " ++ err_str e]
  | _ => frozen_cmp_d name d Q x opts
  end.
