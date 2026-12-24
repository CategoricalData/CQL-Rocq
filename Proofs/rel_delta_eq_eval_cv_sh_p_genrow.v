(* Proof of rdec_sh_p_genrow (Proofs/rel_delta_eq_eval_cv_sh_iface.v).
   A generator (gen_name n, j, t) of P of entity e: gen_name n is the FROM
   variable of the row r = (e, x) (number n) of DO = Delta_F(y(t)), with
   F e = te and x the normal form in y(t) of a path p from t to te
   (pga_row_path). By induction on p: for p = [] the generator is g0's
   generator of the delta row (e, j); for p = k:: p' (k: t -> t1) the
   fk equation of k at row j (coeval_pres, family 5) ties
   (gen_name m, k(j), t1) to (gen_name n, j, t), where m numbers the row
   (e, x2) of Delta_F(y(t1)), x2 the normal form of p' in y(t1): the image
   of gen_name m under toCoQuery's clause of k is gen_name of the row
   (e, x') of DO, x' the normal form of k. rep(x2), which is x (pga_fc). *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.base_transform Spec.rel_query Spec.pi_repr.
From CqlCoq Require Spec.base_term_type Spec.base_mapping Spec.delta_inst
  Spec.eval_coeval_pres Spec.pi_coquery Spec.base_decide_sound
  Spec.base_saturate_correct Spec.pi_inst Spec.eval_id_law
  Spec.rel_delta_eq_eval.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.delta_inst_valid Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_gens Proofs.rel_delta_eq_eval_cv_sh_p_atteq_eqs
  Proofs.rel_delta_eq_eval_cv_sh_p_genrow_a.
From CqlCoq Require Proofs.eval_coeval Proofs.base_saturate_correct
  Proofs.base_inst_model_sound_part1 Proofs.rel_delta_eq_eval_cv_gensfun
  Proofs.rel_delta_eq_eval_cv_onto Proofs.eval_coeval_id_presents_one
  Proofs.delta_ynames_distinct Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* ---- the fk equation of coeval_pres, for an entity-sorted variable ---- *)

Section PgFk.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation G := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2).
  Local Abbreviation rtm := (term V Ty Sym Fk1 Att1 G K Obj).

  Variable JS : schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 G K Obj.
  Variable HP : Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2
      Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok P.

  Lemma pg_fk_eq (t t2 : En2) (j j' : nat) (k : Fk2)
      (Tf : transform V Ty En1 Sym Fk1 Att1 V V V V Obj) (v0 : V) (en : En1)
      (u : term V Ty Sym Fk1 Att1 V V Obj) (rhs : rtm) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    key_lookup Fk2_eq_dec k (sch_fks JS) = Some (t, t2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl Tf ->
    In (v0, en) (inst_gens (tf_src Tf)) ->
    tf_gen_img V_eq_dec Tf v0 = Some u ->
    Spec.eval_coeval_pres.ce_ent_image (Sk' := K) (fun x => (x, j, t) : G) u
      = Some rhs ->
    sat_fk Fk2_eq_dec JT k j = Some j' ->
    (t_gen ((v0, j', t2) : G) : rtm) = rhs \/
    In (Build_inst_eq (t_gen ((v0, j', t2) : G) : rtm) rhs) (inst_eqs P).
  Proof.
    intros Ht Hj Hk HT Hv Hu Hr Hj'.
    destruct (pae_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP
                t j Ht Hj) as [b [fes [aes [Hb [Ef [_ Hin]]]]]].
    assert (Hp : In (k, t2) (fks_from En2_eq_dec Fk2_eq_dec JS t)).
    { unfold fks_from. apply in_map_iff. exists (k, (t, t2)). split; [reflexivity|].
      apply filter_In. split.
      - apply Proofs.base_saturate_correct.key_first. exact Hk.
      - cbn. destruct (En2_eq_dec t t); [reflexivity|congruence]. }
    destruct (cep_all_ok _ _ _ Ef (k, t2) Hp) as [bs [Hf Hbs]].
    cbn [fst snd] in Hf. unfold Spec.eval_coeval_pres.ce_fk_eqs in Hf. rewrite HT in Hf.
    match type of Hf with context [Spec.eval_coeval_pres.ce_all ?f (inst_gens (tf_src Tf))] =>
      destruct (Spec.eval_coeval_pres.ce_all f (inst_gens (tf_src Tf))) as [gs|er] eqn:Eg;
        [|discriminate Hf] end.
    match type of Hf with context [Spec.eval_coeval_pres.ce_all ?f (inst_sks (tf_src Tf))] =>
      destruct (Spec.eval_coeval_pres.ce_all f (inst_sks (tf_src Tf))) as [ss|er];
        [|discriminate Hf] end.
    injection Hf as <-.
    destruct (cep_all_ok _ _ _ Eg (v0, en) Hv) as [cs [Hc Hcs]].
    cbn [fst snd] in Hc. rewrite Hu in Hc. rewrite Hr in Hc. rewrite Hj' in Hc.
    injection Hc as <-.
    destruct (pae_eq_if _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec
                Obj_eq_dec (t_gen ((v0, j', t2) : G)) rhs) as [E|E];
      [left; exact E|right].
    apply Hin. apply in_or_app. right. apply in_or_app. left. apply Hbs.
    apply in_or_app. left. apply Hcs. exact E.
  Qed.
End PgFk.

Import Spec.pi_coquery.

#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_ytab {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_yalg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

(* ---- cq_run, entities ---- *)

Section Run.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma pg_opt {A : Type} (o : option A) w (a : A) :
  @cq_of_option V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj A o w = cq_ok a ->
  o = Some a.
Proof.
  destruct o as [a'|]; cbn; intro H; [injection H as ->; reflexivity | discriminate H].
Qed.

Lemma pg_ent_of (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}) :
  forall cs e c,
  cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs e = Some c ->
  In c cs /\ ce_en c = e.
Proof.
  induction cs as [| c0 cs IH]; intros e c H; cbn in H; [discriminate H|].
  destruct (En2_eq_dec e (ce_en c0)) as [E | N].
  - injection H as <-. split; [left; reflexivity | symmetry; exact E].
  - destruct (IH e c H) as [H1 H2]. split; [right; exact H1 | exact H2].
Qed.

Lemma pg_block_of_ent (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}) :
  forall cs t,
  Spec.base_term_type.assoc_lookup En2_eq_dec t (map (fun c => (ce_en c, ce_block c)) cs)
  = option_map (fun c => ce_block c)
      (cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs t).
Proof.
  induction cs as [| c cs IH]; intros t; cbn; [reflexivity|].
  destruct (En2_eq_dec t (ce_en c)); [reflexivity | exact (IH t)].
Qed.
End Run.

Section Ent.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variables gen_name sk_name : nat -> V.
Variable size : nat.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Lemma pg_entity e sk0 c :
  cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = cq_ok c ->
  ce_en c = e
  /\ (exists qY,
       cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
       = cq_ok (ce_ytab c, ce_yalg c, ce_delta c, qY))
  /\ (forall v en,
        In (v, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))) ->
        exists n r, v = gen_name n /\
          In (n, (r, en)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows (ce_delta c))))
  /\ (forall m r en,
        In (m, (r, en)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows (ce_delta c))) ->
        In (gen_name m, en)
           (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c)))).
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  split; [reflexivity|]. split; [exists qY; exact Hprep|]. split.
  - intros v en. cbn [ce_block Spec.rel_query.qb_from ce_delta].
    rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
    intros H1. apply in_map_iff in H1 as [[k [r x]] [E1 I1]].
    cbn in E1. injection E1 as E1 F1. subst.
    exists k, r. split; [reflexivity | exact I1].
  - intros m r en H1. cbn [ce_block Spec.rel_query.qb_from ce_delta].
    rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
    apply in_map_iff. exists (m, (r, en)). split; [reflexivity | exact H1].
Qed.

Lemma pg_nodup e YT YA DO qY :
  cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, DO, qY) ->
  List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  List.NoDup (map fst (Spec.delta_inst.dlo_rows DO)).
Proof.
  intros Hp Hn.
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e YT YA DO qY Hp)
    as [HrepT HdelY].
  assert (Hrows : exists rows,
            Spec.delta_inst.delta_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
              En1_eq_dec En2_eq_dec M YT = Spec.delta_inst.dl_ok rows
            /\ Spec.delta_inst.dlo_rows DO = rows).
  { unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind in HdelY.
    destruct (Spec.delta_inst.delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w] eqn:HR2;
      [| discriminate].
    destruct (Spec.delta_inst.dl_map _ rows) as [data|w]; [| discriminate].
    destruct (Spec.delta_inst.dl_map _ (talg_eqs YA)) as [e1|w]; [| discriminate].
    destruct (Spec.delta_inst.dl_map _ (talg_sks YA)) as [e2|w]; [| discriminate].
    injection HdelY as <-. exists rows. split; reflexivity. }
  destruct Hrows as (rows & Hr & Hd). rewrite Hd.
  exact (Proofs.delta_ynames_distinct.dyd_delta_rows_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    En1_eq_dec En2_eq_dec M YT rows
    (Proofs.delta_ynames_distinct.dyd_repr_nodup En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
       (Spec.base_mapping.map_dst M) tt e YT HrepT) Hn Hr).
Qed.
End Ent.

Lemma pg_numbered_exists {A : Type} (l : list A) :
  forall m x, In x l -> exists n, In (n, x) (cq_numbered m l).
Proof.
  induction l as [| a l IH]; intros m x H.
  - contradiction.
  - unfold cq_numbered. cbn [length seq combine].
    destruct H as [<- | H].
    + exists m. left. reflexivity.
    + destruct (IH (Datatypes.S m) x H) as [n Hn]. exists n. right. exact Hn.
Qed.

(* ---- what remains ----
   rdec_sh_p_genrow itself is not proved; pg_gap_main names it. *)
Definition pg_gap_main : Prop := Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_p_genrow.

Print Assumptions pg_fk_eq.
Print Assumptions pg_entity.
Print Assumptions pg_nodup.
