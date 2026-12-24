(* Proof of eval_agg_noagg and eval_agg_noagg_split. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_saturate Spec.base_talg Spec.base_decide
  Spec.rel_query Spec.eval_inst Spec.eval_agg_query Spec.eval_agg_inst
  Spec.eval_agg_noagg.

Section Proof.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Notation erun Y := (eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y).
  Local Notation agm := (ag_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Notation aof := (ag_of_ev V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Notation abind := (ag_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Notation aok := (ag_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma agmap_ev {X Y : Type} (f : X -> erun Y)
      (g : X -> agg_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
      (l : list X) :
    (forall x, g x = aof (f x)) -> agm g l = aof (ev_map f l).
  Proof.
    intro H. induction l as [|a l IH]; [reflexivity|].
    simpl. rewrite H. destruct (f a) as [b|w]; [|reflexivity].
    simpl. rewrite IH. destruct (ev_map f l); reflexivity.
  Qed.

  Lemma agmap_pair {X Y : Type} (f : X -> erun Y)
      (g : X -> agg_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y)
      (l : list X) (ys : list Y) :
    (forall x, g x = aof (f x)) -> ev_map f l = ev_ok ys ->
    agm (fun x => abind (g x) (fun y => aok _ (x, y))) l = aok _ (combine l ys).
  Proof.
    intro H. revert ys. induction l as [|a l IH]; intros ys E.
    - simpl in E. injection E as <-. reflexivity.
    - simpl in E. destruct (f a) as [b|w] eqn:Ef; [|discriminate].
      destruct (ev_map f l) as [ys'|w] eqn:Em; [|discriminate].
      injection E as <-. simpl. rewrite H, Ef. simpl.
      rewrite (IH ys' eq_refl). reflexivity.
  Qed.

  Lemma assoc_map_inl {K X Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (a : K) (l : list (K * X)) :
    Spec.base_term_type.assoc_lookup dec a
      (map (fun p => (fst p, @inl X Z (snd p))) l)
    = option_map (@inl X Z) (Spec.base_term_type.assoc_lookup dec a l).
  Proof.
    induction l as [|[k v] l IH]; [reflexivity|].
    simpl. destruct (dec a k); [reflexivity|exact IH].
  Qed.

  Local Notation aq := (agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).

  Lemma att_value_noagg (A : aq) T Ta tbl a r :
    aq_aggs A = [] ->
    ag_att_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec A T Ta tbl a r
    = aof (eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec (aq_base A) T Ta a r).
  Proof.
    intro Hn. unfold ag_att_value, aq_clause_of, aq_ret_clauses.
    rewrite Hn. simpl. rewrite app_nil_r, assoc_map_inl.
    unfold eval_att, q_att_of.
    destruct (Spec.base_term_type.assoc_lookup Att2_eq_dec a
                (q_atts (aq_base A))) eqn:E; simpl; reflexivity.
  Qed.

  Local Notation einst := (eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).

  Lemma eval_inst_ok_shape (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      T Ta q o :
    einst Q T Ta q = ev_ok o ->
    exists ens fks atts,
      o = mk_eval_out ens
            (combine (List.concat (map (fun p => snd (snd p)) ens)) fks)
            (combine (List.concat (map (fun p => snd (snd p)) ens)) atts) Ta
      /\ ev_map (fun r =>
           ev_map (fun a => ev_bind
             (eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Q T Ta a r) (fun v => ev_ok (a, v)))
             (ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
                En2_eq_dec Q (er_en r)))
           (List.concat (map (fun p => snd (snd p)) ens)) = ev_ok atts.
  Proof.
    unfold eval_inst.
    destruct (ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec En1_eq_dec En2_eq_dec Q T q) as [ens|w]; simpl;
      [|discriminate].
    destruct (ev_map _ _) as [fks|w]; simpl; [|discriminate].
    destruct (ev_map _ _) as [atts|w] eqn:Ea; simpl; [|discriminate].
    intro H. injection H as <-. eexists _, _, _. split; [reflexivity|exact Ea].
  Qed.

  Theorem noagg_main : eval_agg_noagg_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec.
  Proof.
    intros po ro A T Ta q Hn Hatts.
    unfold agg_eval_ord, eval_agg_noagg_run.
    destruct (einst (aq_base A) T Ta q) as [o|w] eqn:E; [|reflexivity].
    simpl.
    destruct (eval_inst_ok_shape _ _ _ _ _ E) as (ens & fks & atts & -> & Hm).
    unfold ag_table. rewrite Hn. simpl. unfold evo_ens, evo_atts. simpl.
    erewrite agmap_pair; [reflexivity| |exact Hm].
    intro r. rewrite Hatts.
    apply agmap_ev. intro a.
    rewrite (att_value_noagg A T Ta [] a r Hn).
    destruct (eval_att _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (aq_base A) T Ta a r);
      reflexivity.
  Qed.

  Lemma filter_true_id {X : Type} (f : X -> bool) (l : list X) :
    (forall x, f x = true) -> filter f l = l.
  Proof.
    intro H. induction l as [|a l IH]; [reflexivity|].
    simpl. rewrite H, IH. reflexivity.
  Qed.

  Theorem noagg_split : eval_agg_noagg_split_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec.
  Proof.
    intros po ro A T Ta q Hn Hs.
    apply noagg_main; [exact Hn|].
    intro e. unfold ag_atts_from, ev_atts_from.
    unfold aq_split, aq_agg_atts in Hs. rewrite Hn in Hs. simpl in Hs.
    rewrite Hs. unfold sch_remove_atts. simpl.
    f_equal. f_equal. symmetry. apply filter_true_id.
    intros x. reflexivity.
  Qed.

End Proof.

Definition eval_agg_noagg_proof : eval_agg_noagg :=
  fun V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec =>
  noagg_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.

Definition eval_agg_noagg_split_proof : eval_agg_noagg_split :=
  fun V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec =>
  noagg_split V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.

Print Assumptions eval_agg_noagg_proof.
Print Assumptions eval_agg_noagg_split_proof.
