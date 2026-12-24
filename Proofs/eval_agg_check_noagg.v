(* Proof of agc_no_agg. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.eval_query_check Spec.eval_agg_query Spec.rel_query
  Spec.base_schema Spec.eval_agg_check.

Lemma agc_first_nil {X E : Type} (f : X -> option E) (l : list X) :
  (forall x, f x = None) -> Spec.eval_query_check.eqc_first f l = None.
Proof.
  intro H. induction l as [|a l IH]; [reflexivity|].
  simpl. rewrite H. exact IH.
Qed.

Theorem agc_no_agg_step : agc_no_agg.
Proof.
  intros V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys dst_java_tys
    obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel allow_agg remove fk_dv q_dv A H.
  assert (Hag : Spec.eval_agg_query.aq_agg_atts A = []).
  { unfold Spec.eval_agg_query.aq_agg_atts. rewrite H. reflexivity. }
  assert (Hhas : Spec.eval_agg_query.aq_has_agg A = false).
  { unfold Spec.eval_agg_query.aq_has_agg, Spec.eval_agg_query.aq_ret_clauses.
    rewrite H, app_nil_r. induction (Spec.rel_query.q_atts (Spec.eval_agg_query.aq_base A));
      simpl; auto. }
  assert (Hbase : ac_base V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec A
                  = ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A).
  { unfold ac_base, ac_full, Spec.eval_agg_query.sch_remove_atts.
    rewrite Hag.
    destruct (Spec.eval_agg_query.aq_dst A) as [a b c d e]; simpl.
    f_equal. f_equal.
    induction d as [|x d IH]; [reflexivity|].
    simpl. rewrite IH. reflexivity. }
  assert (Hshape : ac_shape V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls Att2_eq_dec A = None).
  { unfold ac_shape. rewrite Hag. reflexivity. }
  assert (Hread : ac_read V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys
    obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Att2_eq_dec A = None).
  { unfold ac_read. rewrite H. reflexivity. }
  assert (Hext : ac_ext_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls src_java_tys
    obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Att2_eq_dec A = None).
  { unfold ac_ext_check. rewrite H. reflexivity. }
  unfold eval_agg_check.
  rewrite Hhas, Hshape, Hread, Hext, Hbase.
  rewrite !Bool.andb_false_r. cbn [andb].
  unfold eval_query_check.
  unfold ac_lift.
  repeat match goal with
  | |- context [match ?o with Some _ => _ | None => _ end] =>
      match o with
      | ac_teqs_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => fail 1
      | _ => destruct o; [reflexivity|]
      end
  end.
  destruct q_dv; [reflexivity|].
  destruct (q_atts_check _ _ _ _ _ _ _ _ _ _ _ src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A)); [reflexivity|].
  assert (Hteq : ac_teqs_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel A
    = ac_lift V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
      (q_teqs_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
            dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec d_of fuel
            (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A))).
  { unfold ac_teqs_check, q_teqs_check.
    change (sch_eqs (rel_query.q_dst (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A))) with (sch_eqs (Spec.eval_agg_query.aq_dst A)).
    induction (sch_eqs (Spec.eval_agg_query.aq_dst A)) as [|e l IH]; [reflexivity|].
    simpl. destruct (q_teq_check _ _ _ _ _ _ _ _ _ _ _ dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of fuel (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A) e) as [er|]; [|exact IH].
    unfold ac_no_return. rewrite Hag. simpl.
    destruct er; try reflexivity; destruct f; reflexivity. }
  rewrite Hteq. unfold ac_lift.
  destruct (q_teqs_check _ _ _ _ _ _ _ _ _ _ _ dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of fuel (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A)); [reflexivity|].
  destruct (q_fks_again _ _ _ _ _ _ _ _ _ _ _ src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel (ac_full V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj A)); reflexivity.
Qed.
