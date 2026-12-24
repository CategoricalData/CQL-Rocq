(* Proofs for piece base-dp-ty. Statements: Spec/base_dp_ty.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>.
   Helpers are the lemmas above the section DpTyProofs and the section
   itself. Uses only the definitions of the pieces it builds on;
   no axioms. *)

From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_decide Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_monoidal Spec.base_decide_auto Spec.base_collage
  Spec.base_decide_simplify Spec.base_talg Spec.base_option_values.
From CqlCoq Require Import Spec.base_dp_ty.

(* Two string constants whose equality test is false are not equal. *)
Lemma str_ne_of (s t : string) : (s =? t)%string = false -> s = t -> False.
Proof.
  intros Hf Heq. subst t. rewrite String.eqb_refl in Hf. discriminate.
Qed.

(* Reading a message out of dr_cannot, without decomposing the string. *)
Lemma cannot_msg_eq (s t : string) (H : dr_cannot s = dr_cannot t) : s = t.
Proof.
  exact (f_equal (fun r : decide_reason =>
                    match r with dr_cannot m => m | dr_out_of_steps => s end) H).
Qed.

(* Reading the reason out of a refusal, without decomposing it. *)
Lemma refused_why_eq {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w w' : decide_reason)
    (H : @built_refused V Ty En Sym Fk Att Gen Sk Obj w
         = @built_refused V Ty En Sym Fk Att Gen Sk Obj w') : w = w'.
Proof.
  exact (f_equal (fun b : built V Ty En Sym Fk Att Gen Sk Obj =>
                    match b with
                    | built_refused x => x
                    | built_ok _ => dr_out_of_steps
                    end) H).
Qed.

(* The simplifier's refusal reasons are never auto's refusal. *)
Lemma simp_error_reason_not_auto (e : simp_error) :
  simp_error_reason e <> dr_cannot auto_refusal_msg.
Proof.
  intro H. destruct e; cbn in H.
  - refine (str_ne_of _ _ _ (cannot_msg_eq _ _ H)). vm_compute; reflexivity.
  - refine (str_ne_of _ _ _ (cannot_msg_eq _ _ H)). vm_compute; reflexivity.
  - discriminate H.
Qed.

Section DpTyProofs.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}).

  (* A decider chosen by auto never refuses with auto's own message. *)
  Lemma chosen_refusal_not_auto (ch : auto_choice) (fuel : nat)
      (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    auto_chosen_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec ch fuel th
      <> built_refused (dr_cannot auto_refusal_msg).
  Proof.
    intro H.
    destruct ch; cbn [auto_chosen_decider] in H.
    - unfold free_decider in H. cbv beta in H.
      destruct (kb_eqs th) as [|e es] eqn:E1; rewrite ?E1 in H; cbn in H.
      + discriminate H.
      + refine (str_ne_of _ _ _ (cannot_msg_eq _ _ (refused_why_eq _ _ H))).
        vm_compute; reflexivity.
    - unfold cong_decider in H. cbv beta in H.
      repeat match type of H with
        context [if ?c then _ else _] => destruct c eqn:?
        end.
      all: cbn in H.
      all: try discriminate H.
      all: first
        [ (refine (str_ne_of _ _ _ (cannot_msg_eq _ _ (refused_why_eq _ _ H)));
           vm_compute; reflexivity)
        | (destruct (cong_closure V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th)
              as [[regs p]|] eqn:E3;
           cbn in H;
           [ discriminate H
           | refine (str_ne_of _ _ _ (cannot_msg_eq _ _ (refused_why_eq _ _ H)));
             vm_compute; reflexivity ]) ].
    - unfold monoidal_decider in H. cbv beta in H.
      repeat match type of H with
        context [if ?c then _ else _] => destruct c eqn:?
        end.
      all: cbn in H.
      all: try discriminate H.
      all: refine (str_ne_of _ _ _ (cannot_msg_eq _ _ (refused_why_eq _ _ H)));
           vm_compute; reflexivity.
  Qed.

  (* auto refuses with its own message only when it chooses nothing. *)
  Lemma auto_refused_choice (fuel : nat)
      (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
      = built_refused (dr_cannot auto_refusal_msg) ->
    auto_choose th = None.
  Proof.
    intro H. revert H. unfold auto_decider.
    destruct (auto_choose th) as [ch|] eqn:HC.
    - intro H. exfalso.
      exact (chosen_refusal_not_auto ch fuel th H).
    - intros _. reflexivity.
  Qed.

  (* The free decider, chosen by auto, builds on an empty theory. *)
  Lemma free_auto_empty (fuel : nat)
      (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    kb_eqs th = [] ->
    exists q, auto_chosen_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                ac_free fuel th = built_ok q.
  Proof.
    intro H. cbn [auto_chosen_decider]. unfold free_decider. cbv beta iota.
    rewrite H. eexists. reflexivity.
  Qed.

  (* The step of build_simplified with auto: it refuses with auto's
     message exactly when the simplification succeeds and auto chooses
     nothing for the simplified theory. *)
  Lemma build_auto_refused_iff (fuel : nat) (simax : Z)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj) :
    build_simplified V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec)
      fuel true simax C
    = built_refused (dr_cannot auto_refusal_msg)
    <-> exists o,
          simplify_for_prover V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
            Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            true simax C = simp_ok o
          /\ auto_choose (col_to_kb (so_collage o)) = None.
  Proof.
    split.
    - intro H. unfold build_simplified in H. revert H.
      destruct (simplify_for_prover V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                  true simax C) as [o|e] eqn:HS.
      + intro H. cbn in H.
        revert H.
        destruct (auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                    fuel (col_to_kb (so_collage o))) as [q|why] eqn:HD.
        * intro H. discriminate H.
        * intro H. cbn in H.
          pose proof (refused_why_eq _ _ H) as Hw.
          exists o. split.
          -- first [ reflexivity | exact HS ].
          -- apply (auto_refused_choice fuel (col_to_kb (so_collage o))).
             rewrite HD. f_equal. exact Hw.
      + intro H. cbn in H. exfalso.
        exact (simp_error_reason_not_auto e (refused_why_eq _ _ H)).
    - intros [o [HS HC]]. unfold build_simplified. rewrite HS. cbn.
      unfold auto_decider. rewrite HC. reflexivity.
  Qed.

End DpTyProofs.

Lemma dp_ty_collage_spec_proof : dp_ty_collage_spec.
Proof.
  unfold dp_ty_collage_spec.
  intros V Ty Sym Sk Att Obj T A.
  unfold dp_ty_collage, dp_ty_talg_eq.
  cbn.
  repeat split; reflexivity.
Qed.

Lemma dp_ty_builds_named_proof : dp_ty_builds_named.
Proof.
  unfold dp_ty_builds_named.
  intros V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec p ch simax fuel T A Hch.
  unfold dp_ty. rewrite Hch. reflexivity.
Qed.

Lemma dp_ty_not_in_slice_iff_proof : dp_ty_not_in_slice_iff.
Proof.
  unfold dp_ty_not_in_slice_iff.
  intros V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec p q simax fuel T A.
  unfold dp_ty.
  destruct p; cbn [dp_ty_choice_of].
  all: split.
  all: first
    [ (intro H; discriminate H)
    | (intro H; injection H as <-; split;
       [ reflexivity | repeat split; intro; discriminate ])
    | (intros [_ Hn]; exfalso;
       repeat match goal with H : _ /\ _ |- _ => destruct H end;
       match goal with H : ?a <> ?a |- _ => exact (H eq_refl) end)
    | (intros [-> _]; reflexivity) ].
Qed.

Lemma dp_ty_auto_refuses_iff_proof : dp_ty_auto_refuses_iff.
Proof.
  unfold dp_ty_auto_refuses_iff.
  intros V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec simax fuel T A.
  unfold dp_ty.
  cbn [dp_ty_choice_of dp_ty_choice_is_auto dp_ty_chosen].
  split.
  - intro H. injection H as H.
    exact (proj1 (build_auto_refused_iff
                    V_eq_dec Ty_eq_dec Sym_eq_dec
                    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                    Spec.base_talg.empty_set_eq_dec
                    (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                    Spec.base_talg.empty_set_eq_dec
                    fuel simax (dp_ty_collage T A)) H).
  - intros [o [HS HC]]. f_equal.
    exact (proj2 (build_auto_refused_iff
                    V_eq_dec Ty_eq_dec Sym_eq_dec
                    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                    Spec.base_talg.empty_set_eq_dec
                    (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                    Spec.base_talg.empty_set_eq_dec
                    fuel simax (dp_ty_collage T A))
                  (ex_intro _ o (conj HS HC))).
Qed.

Lemma dp_ty_auto_no_eqs_builds_proof : dp_ty_auto_no_eqs_builds.
Proof.
  unfold dp_ty_auto_no_eqs_builds.
  intros V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
    Sk_eq_dec Obj_eq_dec simax fuel T A Hts Hta.
  assert (HC : col_eqs (dp_ty_collage T A) = []).
  { unfold dp_ty_collage. cbn [col_eqs]. rewrite Hts, Hta. reflexivity. }
  assert (HS : simplify_for_prover V_eq_dec Ty_eq_dec Sym_eq_dec
                 Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                 Spec.base_talg.empty_set_eq_dec
                 (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
                 Spec.base_talg.empty_set_eq_dec
                 true simax (dp_ty_collage T A)
               = simp_ok (mk_simp_out (dp_ty_collage T A) [])).
  { unfold simplify_for_prover, should_simplify. rewrite HC. reflexivity. }
  assert (HK : kb_eqs (col_to_kb (dp_ty_collage T A)) = []).
  { unfold col_to_kb. cbn [kb_eqs]. rewrite HC. reflexivity. }
  assert (Hk : auto_choose (col_to_kb (dp_ty_collage T A)) = Some ac_free).
  { unfold auto_choose. rewrite HK. reflexivity. }
  destruct (free_auto_empty V_eq_dec Ty_eq_dec Sym_eq_dec
               Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
               Spec.base_talg.empty_set_eq_dec
               (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
               Spec.base_talg.empty_set_eq_dec
               fuel (col_to_kb (dp_ty_collage T A)) HK) as [q0 Hq0].
  exists (simp_wrap V_eq_dec Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
            Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
            (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
            (so_defs (mk_simp_out (dp_ty_collage T A) [])) q0).
  unfold dp_ty. cbn [dp_ty_choice_of dp_ty_choice_is_auto dp_ty_chosen].
  f_equal.
  unfold build_simplified. rewrite HS. cbv iota.
  cbn [so_collage].
  unfold auto_decider. rewrite Hk. cbv iota.
  rewrite Hq0. cbv iota. reflexivity.
Qed.
