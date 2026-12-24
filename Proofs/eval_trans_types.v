(* Proofs for piece eval-trans-types. Statements: Spec/eval_trans_types.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Plan. A finished eval_trans is mk_eval_trans_out o1 o2 gs ss with
   eval_inst finishing on both sides and ss the et_map of eval_trans_sk
   over the nulls of evo_talg o1. evo_talg o1 = A1 and evo_talg o2 = A2
   by Proofs.eval_types.eval_types_talg_proof. eval_trans_sk is,
   entry by entry, the function of ett_type_map followed by et_convert
   on the value, so ss is the converted ett_type_map; keys are kept by
   each step; query freedom follows as ss depends only on h, T1, T2, A1,
   A2; nulls by Proofs.eval_types.ev_intoY_nulls, since et_convert keeps
   the labelled nulls. The checked run answers eta_ok only after
   eval_trans finished with that o. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.eval_inst
  Spec.eval_trans Spec.eval_types Spec.eval_trans_types.
From CqlCoq Require Proofs.base_term Proofs.eval_types.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Plumbing of the run type.                                           *)
(* ------------------------------------------------------------------ *)

Section Plumbing.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}.

Local Abbreviation run A :=
  (Spec.eval_trans.eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj A).

Lemma ett_bind_inv {A B : Type} (r : run A) (f : A -> run B) (b : B) :
  Spec.eval_trans.et_bind r f = Spec.eval_trans.etr_ok b ->
  exists a, r = Spec.eval_trans.etr_ok a /\ f a = Spec.eval_trans.etr_ok b.
Proof.
  destruct r as [a|w]; cbn; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

Lemma ett_of_src_inv {A : Type}
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj A)
    (a : A) :
  @Spec.eval_trans.et_of_src V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj A r = Spec.eval_trans.etr_ok a ->
  r = Spec.eval_inst.ev_ok a.
Proof.
  destruct r as [a0|w]; cbn; intro H.
  - injection H as ->. reflexivity.
  - discriminate H.
Qed.

Lemma ett_of_dst_inv {A : Type}
    (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj A)
    (a : A) :
  @Spec.eval_trans.et_of_dst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj A r = Spec.eval_trans.etr_ok a ->
  r = Spec.eval_inst.ev_ok a.
Proof.
  destruct r as [a0|w]; cbn; intro H.
  - injection H as ->. reflexivity.
  - discriminate H.
Qed.

(* An element of the result of et_map came from an element of the input. *)
Lemma ett_map_in {A B : Type} (f : A -> run B) (l : list A) :
  forall bs, Spec.eval_trans.et_map f l = Spec.eval_trans.etr_ok bs ->
  forall b, In b bs -> exists a, In a l /\ f a = Spec.eval_trans.etr_ok b.
Proof.
  induction l as [|a l IH]; intros bs H b Hb.
  - cbn in H. injection H as <-. contradiction.
  - cbn [Spec.eval_trans.et_map] in H.
    destruct (f a) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (Spec.eval_trans.et_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity | exact Efa].
    + destruct (IH bs' eq_refl b Hb) as [a0 [Ha0 Hf]].
      exists a0. split; [right; exact Ha0 | exact Hf].
Qed.

(* Keys kept by every step are kept by et_map. *)
Lemma ett_map_keys {A B K : Type} (f : A -> run B) (ka : A -> K) (kb : B -> K)
    (Hk : forall a b, f a = Spec.eval_trans.etr_ok b -> kb b = ka a)
    (l : list A) :
  forall bs, Spec.eval_trans.et_map f l = Spec.eval_trans.etr_ok bs ->
  map kb bs = map ka l.
Proof.
  induction l as [|a l IH]; intros bs H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [Spec.eval_trans.et_map] in H.
    destruct (f a) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (Spec.eval_trans.et_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    cbn. rewrite (Hk a b0 Efa), (IH bs' eq_refl). reflexivity.
Qed.

(* A step that is another step followed by a pure map k: et_map of it
   is et_map of the other step, then map k. *)
Lemma ett_map_post {A B C : Type} (f : A -> run C) (g : A -> run B) (k : B -> C)
    (Hfg : forall a, f a = match g a with
                           | Spec.eval_trans.etr_stop w => Spec.eval_trans.etr_stop w
                           | Spec.eval_trans.etr_ok b => Spec.eval_trans.etr_ok (k b)
                           end)
    (l : list A) :
  forall cs, Spec.eval_trans.et_map f l = Spec.eval_trans.etr_ok cs ->
  exists bs, Spec.eval_trans.et_map g l = Spec.eval_trans.etr_ok bs /\ cs = map k bs.
Proof.
  induction l as [|a l IH]; intros cs H.
  - cbn in H. injection H as <-. exists []. split; reflexivity.
  - cbn [Spec.eval_trans.et_map] in H |- *.
    rewrite (Hfg a) in H.
    destruct (g a) as [b0|w]; [|discriminate H].
    destruct (Spec.eval_trans.et_map f l) as [cs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    destruct (IH cs' eq_refl) as [bs [Hbs ->]].
    rewrite Hbs. exists (b0 :: bs). split; reflexivity.
Qed.

End Plumbing.

(* ------------------------------------------------------------------ *)
(* A finished eval_trans, taken apart.                                 *)
(* ------------------------------------------------------------------ *)

Lemma ett_eval_trans_inv
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
  (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
  (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
  (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
  (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
  (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
  (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
  (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
  (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
  (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
  (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
  (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
  (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
  (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
  (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj) :
  Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2
  = Spec.eval_trans.etr_ok o ->
  Spec.eval_inst.evo_talg (Spec.eval_trans.eto_src o) = A1
  /\ Spec.eval_inst.evo_talg (Spec.eval_trans.eto_dst o) = A2
  /\ Spec.eval_trans.et_map
       (Spec.eval_trans.eval_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          Gen1 Sk1 Gen2 Sk2 Obj Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec
          Gen2_eq_dec Sk2_eq_dec h T1 T2 A2)
       (Spec.base_talg.talg_sks A1)
     = Spec.eval_trans.etr_ok (Spec.eval_trans.eto_sks o).
Proof.
  intro H.
  unfold Spec.eval_trans.eval_trans in H.
  apply ett_bind_inv in H as [o1 [E1 H]]. cbn beta in H.
  apply ett_of_src_inv in E1.
  apply ett_bind_inv in H as [o2 [E2 H]]. cbn beta zeta in H.
  apply ett_of_dst_inv in E2.
  apply ett_bind_inv in H as [gs [_ H]]. cbn beta in H.
  apply ett_bind_inv in H as [ss [Ess H]]. cbn beta in H.
  injection H as <-.
  pose proof (Proofs.eval_types.eval_types_talg_proof _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1) as Ht1.
  pose proof (Proofs.eval_types.eval_types_talg_proof _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2) as Ht2.
  cbn [Spec.eval_trans.eto_src Spec.eval_trans.eto_dst Spec.eval_trans.eto_sks].
  rewrite Ht1 in Ess.
  split; [exact Ht1 | split; [exact Ht2 | exact Ess]].
Qed.

(* ------------------------------------------------------------------ *)
(* et_convert keeps the labelled nulls.                                *)
(* ------------------------------------------------------------------ *)

Lemma ett_convert_nulls
  (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj : Type)
  (v : Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj) :
  Spec.eval_trans_types.ett_nulls
    (Spec.eval_trans.et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj v)
  = Spec.eval_types.et_nulls v.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
            Empty_set (Spec.base_talg.talg_gen Sk2 Att1) Obj
            (fun v => Spec.eval_trans_types.ett_nulls
                        (Spec.eval_trans.et_convert V Ty Sym Fk1 Att1 En2 Fk2
                           Att2 Gen2 Sk2 Obj v)
                      = Spec.eval_types.et_nulls v)
            _ _ _ _ _ _ _ v).
  - intros x. reflexivity.
  - intros f args HF.
    induction HF as [|a l Ha HF IH].
    + reflexivity.
    + change (Spec.eval_trans_types.ett_nulls
                (Spec.eval_trans.et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj a)
              ++ Spec.eval_trans_types.ett_nulls
                (Spec.eval_trans.et_convert V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                   (Spec.base_term.t_sym f l))
              = Spec.eval_types.et_nulls a
                ++ Spec.eval_types.et_nulls (Spec.base_term.t_sym f l)).
      rewrite Ha, IH. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The laws.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma eval_trans_types_talg_proof : eval_trans_types_talg.
Proof.
  unfold eval_trans_types_talg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 o H.
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H) as [H1 [H2 _]].
  split; assumption.
Qed.

Lemma eval_trans_types_keys_proof : eval_trans_types_keys.
Proof.
  unfold eval_trans_types_keys.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 o H.
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H) as [H1 [_ Hs]].
  rewrite H1.
  refine (ett_map_keys _ fst fst _ _ _ Hs).
  intros p b Hp.
  unfold Spec.eval_trans.eval_trans_sk in Hp.
  apply ett_bind_inv in Hp as [a [_ Hp]]. cbn beta in Hp.
  destruct (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [b0|m];
    [|discriminate Hp].
  apply ett_bind_inv in Hp as [v [_ Hp]]. cbn beta in Hp.
  injection Hp as <-. reflexivity.
Qed.

Lemma eval_trans_types_sks_proof : eval_trans_types_sks.
Proof.
  unfold eval_trans_types_sks.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 o H.
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H) as [_ [_ Hs]].
  unfold Spec.eval_trans_types.ett_type_map.
  refine (ett_map_post _ _ _ _ _ _ Hs).
  intros p.
  unfold Spec.eval_trans.eval_trans_sk, Spec.eval_trans_types.ett_type_term.
  destruct (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Obj T1 (Spec.base_term.t_sk (fst p))) as [a|w];
    cbn; [|reflexivity].
  destruct (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [b|m];
    cbn; [|reflexivity].
  destruct (Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen2 Sk2 Obj Fk1_eq_dec Att1_eq_dec Gen2_eq_dec Sk2_eq_dec
              T2 A2 b) as [v|w]; cbn; reflexivity.
Qed.

Lemma eval_trans_types_query_free_proof : eval_trans_types_query_free.
Proof.
  unfold eval_trans_types_query_free.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q Q' h T1 A1 q1 q1' T2 A2 q2 q2' o o' H H'.
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H) as [_ [_ Hs]].
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H') as [_ [_ Hs']].
  rewrite Hs in Hs'. injection Hs' as E. exact E.
Qed.

Lemma eval_trans_types_nulls_proof : eval_trans_types_nulls.
Proof.
  unfold eval_trans_types_nulls.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Q h T1 A1 q1 T2 A2 q2 o y t g H Hin Hg.
  destruct (ett_eval_trans_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ H) as [_ [H2 Hs]].
  rewrite H2.
  destruct (ett_map_in _ _ _ Hs _ Hin) as [p [_ Hp]].
  unfold Spec.eval_trans.eval_trans_sk in Hp.
  apply ett_bind_inv in Hp as [a [_ Hp]]. cbn beta in Hp.
  destruct (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a) as [b|m];
    [|discriminate Hp].
  apply ett_bind_inv in Hp as [v [Hv Hp]]. cbn beta in Hp.
  apply ett_of_dst_inv in Hv.
  injection Hp as _ Ht. subst t.
  rewrite ett_convert_nulls in Hg.
  exact (Proofs.eval_types.ev_intoY_nulls Fk1_eq_dec Att1_eq_dec Gen2_eq_dec
           Sk2_eq_dec T2 A2 b v Hv g Hg).
Qed.

Lemma eval_trans_types_checked_proof : eval_trans_types_checked.
Proof.
  unfold eval_trans_types_checked.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test Q h T1 A1 q1 T2 A2 q2 o H.
  unfold Spec.eval_trans.eval_trans_checked in H.
  destruct (Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen2 Sk2 Obj
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
              Q h T1 A1 q1 T2 A2 q2) as [o0|w] eqn:E;
    [|discriminate H].
  cbv zeta in H.
  repeat match type of H with
         | context [match ?x with _ => _ end] => destruct x
         end;
    try discriminate H;
    injection H as Ho; subst; reflexivity.
Qed.

Print Assumptions eval_trans_types_talg_proof.
Print Assumptions eval_trans_types_keys_proof.
Print Assumptions eval_trans_types_sks_proof.
Print Assumptions eval_trans_types_query_free_proof.
Print Assumptions eval_trans_types_nulls_proof.
Print Assumptions eval_trans_types_checked_proof.
