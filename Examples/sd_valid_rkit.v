(* Helpers for the hypothesis sdv_mapping_respects of piece sd-valid.
   Not an example by itself. Nothing here is used by the spec.

   1. resp_map_b / respects_by_auto_map: a computed boolean (for every
      equation of M's source schema: its entity has an image, both sides
      translate, the context sort is declared in the target theory,
      `auto` built on the target schema's theory answers "equal", and
      both translations have one sort there) implies
      Spec.sd_valid.sdv_mapping_respects. Soundness comes from
      Proofs.base_decide_auto.auto_decider_right_proof. So an example can
      PROVE the new hypothesis.
   2. refute_map_b / not_respects_by_auto: a computed boolean (some
      source equation translates, the question is well-sorted, and
      `auto` answers "not equal") implies ~ sdv_mapping_respects. So an
      example can PROVE it lies outside the hypotheses.
   3. In CQL's string encoding: sauto (the target schema decider), rcheck (the Spec.base_mapping_eqs.map_eqs_check with its switch off, on
      target_dp sauto 1000: the check the old sdv_respects_check was),
      mcheck (the Spec.base_mapping_eqs.map_literal_eqs_check: a
      mapping literal's own check at its declaration, with its own
      dont_validate_unsafe switch), printers for eqs_check_result,
      literal_eqs_result, ov_error and sdv_switch_result. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_auto
  Spec.base_decide_free Spec.base_schema Spec.base_mapping Spec.base_translate Spec.base_collage
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.base_option_values Spec.sd_valid
  Proofs.base_decide_auto.
From CqlCoq Require Import Examples.sigma_tables_kit.
Import ListNotations.

Set Warnings "-register-all".

Section RespMap.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation Map := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

  Definition th2 (M : Map) :=
    col_to_kb (@sch_collage V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
                 (map_dst M)).

  Definition srt_dec2 (a b : Ty + En2) : {a = b} + {a <> b}.
  Proof. decide equality. Defined.

  Definition srt_eqb2 (a b : option (Ty + En2)) : bool :=
    match a, b with
    | Some x, Some y => if srt_dec2 x y then true else false
    | _, _ => false
    end.

  Lemma srt_eqb2_some : forall a b, srt_eqb2 a b = true ->
    exists s, a = Some s /\ b = Some s.
  Proof.
    intros [x|] [y|]; simpl; try discriminate.
    destruct (srt_dec2 x y); [subst; eauto | discriminate].
  Qed.

  Definition sortof2 M c t :=
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec (th2 M) c t.

  Definition sauto_g fuel M :=
    auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec fuel (th2 M).

  (* The question about equation e is well posed, and q answers a. *)
  Definition eq_answer_b (q : question_fn V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
      (a : decide_answer -> bool) (M : Map) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) : bool :=
    match map_en_img En1_eq_dec M (sch_eq_en e),
          trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e),
          trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e) with
    | Some en2, tr_ok l2, tr_ok r2 =>
        (if in_dec srt_dec2 (inr en2) (kb_tys (th2 M)) then true else false)
        && srt_eqb2 (sortof2 M (eq_ctx2 e en2) l2) (sortof2 M (eq_ctx2 e en2) r2)
        && a (q (eq_ctx2 e en2) l2 r2)
    | _, _, _ => false
    end.

  Definition is_eq (a : decide_answer) : bool :=
    match a with d_equal => true | _ => false end.
  Definition is_ne (a : decide_answer) : bool :=
    match a with d_not_equal => true | _ => false end.

  Definition resp_map_b (fuel : nat) (M : Map) : bool :=
    match sauto_g fuel M with
    | built_refused _ => false
    | built_ok q => forallb (eq_answer_b q is_eq M) (sch_eqs (map_src M))
    end.

  Definition refute_map_b (fuel : nat) (M : Map) : bool :=
    match sauto_g fuel M with
    | built_refused _ => false
    | built_ok q => existsb (eq_answer_b q is_ne M) (sch_eqs (map_src M))
    end.

  Lemma qok_of (M : Map) (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj) en2 l2 r2 s :
    In (inr en2) (kb_tys (th2 M)) ->
    sortof2 M (eq_ctx2 e en2) l2 = Some s ->
    sortof2 M (eq_ctx2 e en2) r2 = Some s ->
    question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec (th2 M)
      (eq_ctx2 e en2) l2 r2.
  Proof.
    intros Hin Hl Hr. split.
    - intros x s' [Hx|[]]. injection Hx as _ <-. exact Hin.
    - exists s. split; assumption.
  Qed.

  Lemma respects_by_auto_map : forall fuel M,
    resp_map_b fuel M = true ->
    sdv_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M.
  Proof.
    intros fuel M H e Hin.
    unfold resp_map_b in H.
    destruct (sauto_g fuel M) as [q|why] eqn:Hb; [|discriminate].
    rewrite forallb_forall in H. specialize (H e Hin).
    unfold eq_answer_b in H.
    destruct (map_en_img En1_eq_dec M (sch_eq_en e)) as [en2|] eqn:He; [|discriminate].
    destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e)) as [l2|] eqn:Hl; [|discriminate].
    destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e)) as [r2|] eqn:Hr; [|discriminate].
    destruct (in_dec srt_dec2 (inr en2) (kb_tys (th2 M))) as [Hd|]; [|discriminate].
    simpl in H. apply andb_true_iff in H. destruct H as [Hs Hq].
    apply srt_eqb2_some in Hs. destruct Hs as [s [Hsl Hsr]].
    destruct (q (eq_ctx2 e en2) l2 r2) eqn:Hqa; try discriminate.
    exists en2, l2, r2. repeat split; try assumption.
    pose proof (auto_decider_right_proof V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec fuel
                  (th2 M) q Hb) as Hright.
    exact (proj1 (Hright _ _ _ (qok_of M e en2 l2 r2 s Hd Hsl Hsr)) Hqa).
  Qed.

  Lemma not_respects_by_auto : forall fuel M,
    refute_map_b fuel M = true ->
    ~ sdv_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M.
  Proof.
    intros fuel M H Hresp.
    unfold refute_map_b in H.
    destruct (sauto_g fuel M) as [q|why] eqn:Hb; [|discriminate].
    apply existsb_exists in H. destruct H as [e [Hin H]].
    unfold eq_answer_b in H.
    destruct (map_en_img En1_eq_dec M (sch_eq_en e)) as [en2|] eqn:He; [|discriminate].
    destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e)) as [l2|] eqn:Hl; [|discriminate].
    destruct (trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e)) as [r2|] eqn:Hr; [|discriminate].
    destruct (in_dec srt_dec2 (inr en2) (kb_tys (th2 M))) as [Hd|]; [|discriminate].
    simpl in H. apply andb_true_iff in H. destruct H as [Hs Hq].
    apply srt_eqb2_some in Hs. destruct Hs as [s [Hsl Hsr]].
    destruct (q (eq_ctx2 e en2) l2 r2) eqn:Hqa; try discriminate.
    destruct (Hresp e Hin) as [en2' [l2' [r2' [He' [Hl' [Hr' Hp]]]]]].
    rewrite He in He'. injection He' as <-.
    rewrite Hl in Hl'. injection Hl' as <-.
    rewrite Hr in Hr'. injection Hr' as <-.
    pose proof (auto_decider_right_proof V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  empty_set_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec fuel
                  (th2 M) q Hb) as Hright.
    exact (proj2 (Hright _ _ _ (qok_of M e en2 l2 r2 s Hd Hsl Hsr)) Hqa Hp).
  Qed.

End RespMap.

Arguments resp_map_b {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec fuel M.
Arguments refute_map_b {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec fuel M.
Arguments respects_by_auto_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec fuel M _.
Arguments not_respects_by_auto {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec fuel M _.

(* ------------------------------------------------------------------ *)
(* 3. CQL's string encoding.                                           *)
(* ------------------------------------------------------------------ *)
Open Scope string_scope.

(* The target schema's decider: `auto`, as CQL's default theorem prover. *)
Definition sauto : decider string string string string K K Empty_set Empty_set string
                     (kb_theory string string string string K K Empty_set Empty_set string) :=
  fun fuel th => auto_decider string_dec string_dec string_dec pair_dec pair_dec
                   empty_set_eq_dec empty_set_eq_dec string_dec string_dec fuel th.

Definition tdp (fuel : nat) (M : MAP) := target_dp sauto fuel M.

(* The mapping's equation check with the switch off (CQL's
   Mapping.validate, dont_validate_unsafe false), fuel f. *)
Definition rcheckf (f : nat) (M : MAP) :=
  map_eqs_check string_dec string_dec pair_dec pair_dec string_dec string_dec
    pair_dec pair_dec string_dec false (tdp f M) M.
Definition rcheck := rcheckf 1000.

(* A mapping literal's own check at its declaration (Spec.base_mapping_eqs.map_literal_eqs_check), with the program's
   block and the literal's own block. *)
Definition mcheck (prog_opts map_opts : opt_block) (M : MAP) :=
  map_literal_eqs_check string_dec string_dec pair_dec pair_dec string_dec
    string_dec pair_dec pair_dec string_dec prog_opts map_opts (tdp 1000 M) M.

(* The hypothesis as a lemma, from the boolean. *)
Definition resp_b (M : MAP) : bool :=
  resp_map_b string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec 1000 M.
Definition refute_b (M : MAP) : bool :=
  refute_map_b string_dec string_dec string_dec string_dec pair_dec pair_dec
    string_dec pair_dec pair_dec string_dec 1000 M.

Ltac respects_by_auto_tac :=
  apply (respects_by_auto_map string_dec string_dec string_dec string_dec pair_dec
           pair_dec string_dec pair_dec pair_dec string_dec 1000);
  vm_compute; reflexivity.
Ltac not_respects_by_auto_tac :=
  apply (not_respects_by_auto string_dec string_dec string_dec string_dec pair_dec
           pair_dec string_dec pair_dec pair_dec string_dec 1000);
  vm_compute; reflexivity.

Definition eqs_err_str (e : eqs_error string string string string K K K K string) : string :=
  match e with
  | ee_trans _ _ _ => "ee_trans"
  | ee_no_en_image _ => "ee_no_en_image"
  | ee_not_provable e _ _ => "ee_not_provable (equation on " ++ sch_eq_en e ++ ")"
  | ee_undecided e _ _ _ => "ee_undecided (equation on " ++ sch_eq_en e ++ ")"
  end.

Definition rcheck_str (r : eqs_check_result string string string string K K K K string) : string :=
  match r with
  | eqs_ok => "eqs_ok"
  | eqs_skipped => "eqs_skipped"
  | eqs_bad e => "eqs_bad " ++ eqs_err_str e
  end.

Definition ow_s (w : opt_where) : string :=
  match w with ow_program => "program" | ow_mapping => "mapping" end.
Definition oe_s (e : opt_error) : string :=
  match e with
  | oe_two_bindings w k v old => "oe_two_bindings " ++ ow_s w ++ " " ++ k ++ " " ++ v ++ " " ++ old
  | oe_not_bool w k v => "oe_not_bool " ++ ow_s w ++ " " ++ k ++ " " ++ v
  end.
Definition mcheck_str (r : literal_eqs_result string string string string K K K K string) : string :=
  match r with
  | lit_opt_err e => "lit_opt_err " ++ oe_s e
  | lit_checked r' => "lit_checked " ++ rcheck_str r'
  end.
Definition mcheck_ok (r : literal_eqs_result string string string string K K K K string) : bool :=
  match r with
  | lit_checked eqs_ok | lit_checked eqs_skipped => true
  | _ => false
  end.

Definition ovw_s (w : ov_where) : string :=
  match w with ovw_program => "program" | ovw_expression => "expression" end.
Definition ove_str (e : ov_error) : string :=
  match e with
  | ove_two_bindings w k v old => "ove_two_bindings " ++ ovw_s w ++ " " ++ k ++ " " ++ v ++ " " ++ old
  | ove_unknown_option w k => "ove_unknown_option " ++ ovw_s w ++ " " ++ k
  | ove_not_bool w k v => "ove_not_bool " ++ ovw_s w ++ " " ++ k ++ " " ++ v
  | ove_bad_number w k v => "ove_bad_number " ++ ovw_s w ++ " " ++ k ++ " " ++ v
  | ove_bad_char w k v => "ove_bad_char " ++ ovw_s w ++ " " ++ k ++ " " ++ v
  | ove_bad_prover w k v => "ove_bad_prover " ++ ovw_s w ++ " " ++ k ++ " " ++ v
  | ove_unmodelled w k v => "ove_unmodelled " ++ ovw_s w ++ " " ++ k ++ " " ++ v
  end.
Definition swe_str (e : sdv_switch_error) : string :=
  match e with
  | swe_option e' => "swe_option " ++ ove_str e'
  | swe_not_allowed k => "swe_not_allowed " ++ k
  | swe_switch_value _ => "swe_switch_value"
  end.
Definition sws_str (r : sdv_switch_result) : string :=
  match r with
  | sws_ok true => "sws_ok true"
  | sws_ok false => "sws_ok false"
  | sws_err e => "sws_err " ++ swe_str e
  end.
