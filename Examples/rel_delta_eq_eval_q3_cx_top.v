(* Counterexample to the statement rel_delta_coeval_iso
   (Spec/rel_delta_eq_eval.v).
   rel_delta_coeval_iso_false: ~ Spec.rel_delta_eq_eval.rel_delta_coeval_iso.

   Input: the one of Examples/rel_delta_eq_eval_q3_cx_m_sch.v (FX, JX):
     Typeside: sorts ty, ty' (ty' external, every value accepted),
       constants c, d: ty, one equation [y: ty'] c = d.
     S: entity A, attributes n1 n2: A -> ty, equation v:A. v.n1 = v.n2.
     T: entities X, Y, attribute q: Y -> ty', equation v:Y. v.q = o'.
     F: A -> X, n1 -> c, n2 -> d.
     J: one row x1: X, no row of Y.
   Every hypothesis is discharged as in cx_m_sch (same tactics, same
   runs). The conclusion's last conjunct, eil_talg_iso, fails at
   u = c, w = d, ty = ty:
     - in P (co-eval's answer) the one generator g: A has g.n1 = c and
       g.n2 = d, and S's equation gives g.n1 = g.n2, so up c = up d is
       provable in P (the auto decider answers "equal"; its answers are
       right by auto_decider_right_proof);
     - in JA (as eil_talg_pres T JA, with the shared values, here none)
       the only equation is [y: ty'] c = d, and no closed term of type
       ty' exists, so c = d is not provable (the bool model of cx_m_sch,
       thX_sound; the theory is computed equal to cx_m_sch's thX).
   So "aeq c d <-> peq (up c) (up d)" fails. *)
From Stdlib Require Import List String Ascii Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_auto
  Spec.base_term_type Spec.eval_coeval Spec.pi_coquery
  Proofs.base_decide_sound Proofs.base_decide_auto
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.pi_inst_kit Examples.eval_coeval_check_kit Examples.eval_coeval_kit
  Examples.rel_query_kit Examples.rel_delta_eq_eval_kit.
From CqlCoq Require Spec.rel_delta_eq_eval Spec.eval_id_law Spec.pi_universal Spec.pi_inst
  Spec.eval_coeval_pres Examples.rel_delta_eq_eval_met Examples.rel_delta_eq_eval_q3_cx_m_sch.
Import ListNotations.
Open Scope string_scope.
Import Examples.rel_delta_eq_eval_met Examples.rel_delta_eq_eval_q3_cx_m_sch.

(* The auto decider on a theory over co-eval's carriers: an "equal"
   answer to a well-posed closed question is a proof. *)
Definition auto_says_eq th l r : bool :=
  match auto_decider sd sd sd sd sd GD KD sd sd 200 th with
  | built_ok q => match q [] l r with d_equal => true | _ => false end
  | built_refused _ => false
  end.

Lemma auto_eq th l r :
  question_ok sd sd sd sd sd GD KD sd sd th [] l r ->
  auto_says_eq th l r = true ->
  provable sd sd sd sd sd GD KD sd sd th [] l r.
Proof.
  intros Hok Ha. unfold auto_says_eq in Ha.
  destruct (auto_decider sd sd sd sd sd GD KD sd sd 200 th) as [q|w] eqn:E;
    [|discriminate Ha].
  destruct (q [] l r) eqn:Eq; try discriminate Ha.
  exact (proj1 (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd GD KD sd sd
                  200 th q E [] l r Hok) Eq).
Qed.

Definition tc : XTM := t_sym _ _ _ _ _ _ _ _ "c" [].
Definition td : XTM := t_sym _ _ _ _ _ _ _ _ "d" [].

Theorem rel_delta_coeval_iso_false : ~ Spec.rel_delta_eq_eval.rel_delta_coeval_iso.
Proof.
  intro H.
  destruct (tcqN FX) as [Q|w] eqn:EQ;
  [|exfalso; vm_compute in EQ; discriminate EQ].
  destruct (cvrun FX JX Q) as [out|w] eqn:EC;
  [|exfalso; revert EC; vm_compute in EQ; injection EQ as <-; vm_compute;
    intro EC; discriminate EC].
  specialize (H string string string string string string string
              string string string string string string string string string string string string
              sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
              unit jtX otX "v" FX JX dcong 200 (JT0 JX) (JA0 JX) gn sn dYc 200 Q
              dv_def dautoC 200 (worder dcong 200 XJ XJ Q JX) 0%Z false true
              XJ XJ out).
  cbv zeta in H.
  next H ltac:(wf_sch (map_src FX)).
  next H ltac:(wf_sch (map_dst FX)).
  next H ltac:(reflexivity).
  next H ltac:(nodup_tac).
  next H ltac:(wf_map FX).
  next H ltac:(exact FX_respects).
  next H ltac:(reflexivity).
  next H ltac:(wf_inst JX).
  next H ltac:(dJ_right FX JX).
  next H ltac:(vm_compute; reflexivity).
  next H ltac:(vm_compute; reflexivity).
  specialize (H gn_inj sn_inj gn_sn).
  next H ltac:(intros Z q Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             cq_unit_eq_dec Spec.base_talg.empty_set_eq_dec sd sd
             200 (col_to_kb Z) q Hd)).
  specialize (H EQ).
  specialize (H EC).
  next H ltac:(intros Z q _ Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             (Spec.eval_coeval_pres.ce_gen_eq_dec sd sd)
             (Spec.eval_coeval_pres.ce_sk_eq_dec sd sd sd sd) sd sd
             200 (col_to_kb Z) q Hd)).
  (* every hypothesis holds; keep only the type-side isomorphism *)
  destruct H as (dl & _ & _ & _ & Hiso).
  vm_compute in EQ. injection EQ as EQ. subst Q.
  vm_compute in EC. injection EC as EC. subst out.
  unfold Spec.eval_id_law.eil_talg_iso in Hiso. cbv zeta in Hiso.
  destruct Hiso as (_ & Hiso & _).
  specialize (Hiso tc td "ty").
  next Hiso ltac:(vm_compute; reflexivity).
  next Hiso ltac:(vm_compute; reflexivity).
  destruct Hiso as [_ Hback].
  (* up c = up d in P *)
  next Hback ltac:(
    cbv beta; unfold Spec.pi_universal.pu_eq_with;
    apply auto_eq;
    [ split;
      [ intros x s Hx; destruct Hx
      | exists (inl "ty"); split; vm_compute; reflexivity ]
    | vm_compute; reflexivity ]).
  (* c = d is not provable in JA *)
  unfold Spec.eval_id_law.eil_talg_provable, Spec.pi_universal.pu_eq_with in Hback.
  lazymatch type of Hback with
  | provable _ _ _ _ _ _ _ _ _ ?th _ _ _ =>
      assert (Eth : th = thX) by (vm_compute; reflexivity); rewrite Eth in Hback
  end.
  assert (Hg : goodX []) by (intros x Hx; discriminate Hx).
  exact (Bool.diff_true_false (thX_sound _ _ _ Hback (fun _ => false) Hg)).
Qed.

(* Side fact: J's own presentation (the theory of inst_collage JX, which
   holds T's equation v.q = o') proves c = d in the empty context, by
   substituting o' for y in the typeside equation. JA (talg_of) and
   eil_talg_pres T JA do not: they keep neither T's schema equations nor
   their literals. *)
Lemma JX_proves_cd :
  provable sd sd sd sd sd sd sd sd sd (col_to_kb (inst_collage JX)) []
    (t_sym _ _ _ _ _ _ _ _ "c" []) (t_sym _ _ _ _ _ _ _ _ "d" []).
Proof.
  assert (A : provable sd sd sd sd sd sd sd sd sd (col_to_kb (inst_collage JX))
                [("y", inl "ty'")]
                (t_sym _ _ _ _ _ _ _ _ "c" []) (t_sym _ _ _ _ _ _ _ _ "d" [])).
  { eapply pv_ax with (s := inl "ty");
      [ inlist
      | intros x s Hx; vm_compute in Hx; destruct Hx as [E|[]]; injection E as <- <-; inlist
      | vm_compute; reflexivity
      | vm_compute; reflexivity ]. }
  exact (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] [("y", inl "ty'")] _ _
           (fun _ => t_obj _ _ _ _ _ _ _ _ "o'" "ty'") A
           ltac:(intros x s Hx; destruct Hx)
           ltac:(intros x s Hx; vm_compute; cbn in Hx;
                 destruct (string_dec x "y"); [injection Hx as <-; reflexivity | discriminate Hx])).
Qed.

Print Assumptions rel_delta_coeval_iso_false.
