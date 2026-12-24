(* Proof of rdec_sh_p_fkgen (Proofs/rel_delta_eq_eval_cv_sh_iface.v).
   A generator (v, j, t) of P of entity e: v = gen_name n is the FROM
   variable of the row r (number n) of DO = Delta_F(y(t)); a foreign key k
   of S sends r to r' = delta_fk k r, also a row of DO (pf_do_fk), the
   equation t_fk k r = r' is among DO's equations (ge_fk_fwd), the block's
   WHERE copies it (cq_where_eq renames the rows), and coeval_pres copies it
   to row j. *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_presents Proofs.base_saturate_roundtrip Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.eval_coeval Proofs.base_map_comp Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_sh_iface Proofs.rel_delta_eq_eval_cv_gens
  Proofs.rel_delta_eq_eval_cv_gensfun Proofs.rel_delta_eq_eval_cv_onto
  Proofs.rel_delta_eq_eval_cv_sh_p_fkgen_do
  Proofs.delta_pres_shift_eqs_gap_eqs Proofs.delta_ynames_distinct.
Import Spec.pi_coquery.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_surj {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

(* ---- list facts ---- *)

Lemma pf_index {En1 : Type} (D : forall x y : En1, {x = y} + {x <> y})
    (rows : list (Spec.delta_inst.delta_row En1 * En1)) :
  NoDup (map fst rows) ->
  forall m n r en, In (n, (r, en)) (cq_numbered m rows) ->
  cq_index_row En1 D r rows m = Some n.
Proof.
  induction rows as [| [r' en'] l IH]; intros Hnd m n r en H.
  - unfold cq_numbered in H. cbn in H. contradiction.
  - unfold cq_numbered in H. cbn [length seq combine] in H.
    destruct H as [H | H].
    + injection H as <- <- <-. cbn [cq_index_row].
      destruct (Spec.delta_inst.delta_row_eq_dec D r' r') as [_ | N];
        [reflexivity | exfalso; apply N; reflexivity].
    + cbn [cq_index_row].
      destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [E | NE].
      * exfalso. cbn [map fst] in Hnd. inversion Hnd as [| ? ? Hn1 Hn2].
        apply Hn1. rewrite <- E. apply (in_combine_r _ _ _ _) in H.
        apply in_map_iff. exists (r, en). split; [reflexivity | exact H].
      * cbn [map fst] in Hnd. inversion Hnd as [| ? ? Hn1 Hn2].
        exact (IH Hn2 (Datatypes.S m) n r en H).
Qed.

Lemma pf_numbered_exists {A : Type} (l : list A) :
  forall m x, In x l -> exists n, In (n, x) (cq_numbered m l).
Proof.
  induction l as [| a l IH]; intros m x H.
  - contradiction.
  - unfold cq_numbered. cbn [length seq combine].
    destruct H as [<- | H].
    + exists m. left. reflexivity.
    + destruct (IH (Datatypes.S m) x H) as [n Hn]. exists n. right. exact Hn.
Qed.

Section PFMap.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
Lemma pf_map_ex {A B : Type}
    (f : A -> cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj B) (l : list A) :
  forall (r : list B) (a : A),
  cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj f l = cq_ok r ->
  In a l -> exists x, f a = cq_ok x /\ In x r.
Proof.
  induction l as [| a0 l IH]; intros r a H Hin.
  - contradiction.
  - cbn in H.
    apply bind_inv in H as [b [Hb H]]. cbn in H.
    apply bind_inv in H as [bs [Hbs H]]. cbn in H.
    injection H as <-.
    destruct Hin as [<- | Hin].
    + exists b. split; [exact Hb | left; reflexivity].
    + destruct (IH _ _ Hbs Hin) as [x [Hx Hxin]].
      exists x. split; [exact Hx | right; exact Hxin].
Qed.
End PFMap.

(* ---- the entity block ---- *)

Section PFEnt.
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

Lemma pf_entity e sk0 c :
  cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = cq_ok c ->
  exists YT YA qY pre jeqs,
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, ce_delta c, qY)
    /\ (forall v en,
          In (v, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))) ->
          exists n r, v = gen_name n /\
            In (n, (r, en)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows (ce_delta c))))
    /\ (forall m r en,
          In (m, (r, en)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows (ce_delta c))) ->
          In (gen_name m, en)
             (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))))
    /\ cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
         (cq_where_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            Att2_eq_dec Obj_eq_dec gen_name
            (Spec.delta_inst.dlo_rows (ce_delta c)) (ce_surj c))
         (inst_eqs (Spec.delta_inst.dlo_pres (ce_delta c))) = cq_ok jeqs
    /\ Spec.rel_query.qb_where (ce_block c) = pre ++ List.concat jeqs.
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  exists YT, YA, qY, (flat_map snd reads), jeqs.
  split; [exact Hprep |]. split; [| split; [| split; [exact Hjeqs | reflexivity]]].
  - intros v en. cbn [ce_block Spec.rel_query.qb_from ce_delta].
    rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
    intros H1. apply in_map_iff in H1 as [[k [r x]] [E1 I1]].
    cbn in E1. injection E1 as E1 F1. subst.
    exists k, r. split; [reflexivity | exact I1].
  - intros m r en H1. cbn [ce_block Spec.rel_query.qb_from ce_delta].
    rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
    apply in_map_iff. exists (m, (r, en)). split; [reflexivity | exact H1].
Qed.

(* the facts about DO = Delta_F(y(t)) that cq_prep gives *)
Lemma pf_prep e YT YA DO qY :
  cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, DO, qY) ->
  Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
    (Spec.base_mapping.map_dst M)
    (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_mapping.map_dst M) tt e)) = run_ok YT
  /\ talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
       Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
       (Spec.base_mapping.map_dst M)
       (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
          (Spec.base_mapping.map_dst M) tt e)) YT = ta_ok YA
  /\ (List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
      List.NoDup (map fst (Spec.delta_inst.dlo_rows DO))).
Proof.
  intro Hp.
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e YT YA DO qY Hp)
    as [HrepT HdelY].
  unfold cq_prep in Hp.
  rewrite HrepT in Hp.
  destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                (Spec.base_mapping.map_dst M)
                (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                   (Spec.base_mapping.map_dst M) tt e)) YT) as [YA0 | w0] eqn:HA;
    [| discriminate Hp].
  destruct (dY fuel (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                   (Spec.base_mapping.map_dst M) tt e))) as [qY0 | w1];
    [| discriminate Hp].
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                        Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec
                        Obj_eq_dec M YT YA0) as [DO0 | w2]; [| discriminate Hp].
  inversion Hp. subst.
  assert (Hsat : Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
    (Spec.base_mapping.map_dst M)
    (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_mapping.map_dst M) tt e)) = run_ok YT).
  { unfold Spec.pi_repr.repr_tables in HrepT.
    destruct (in_dec En2_eq_dec e (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)))
      as [_ | _]; [| discriminate HrepT].
    destruct (Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
      (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
         (Spec.base_mapping.map_dst M) tt e)) as [T | w] eqn:HS; [| discriminate HrepT].
    injection HrepT as <-. exact HS. }
  split; [exact Hsat |]. split; [first [exact HA | reflexivity] |].
  intro Hn.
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
  exact (dyd_delta_rows_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    En1_eq_dec En2_eq_dec M YT rows
    (dyd_repr_nodup En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
       (Spec.base_mapping.map_dst M) tt e YT HrepT) Hn Hr).
Qed.
End PFEnt.

Theorem rdec_sh_p_fkgen_proof : Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_p_fkgen.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_p_fkgen. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    Hsw Htw Hts Hnd Hmw Hmr HIS HwfI Hex Hsat HTA Hg1 Hg2 Hg3 Hdy Hq Hcv Hd
    dl Hdl gg e k e2 Hin Hkl.
  pose proof (Proofs.rel_delta_eq_eval_cv_gensfun.rdec_step_gens_fun_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    Hsw Htw Hts Hnd Hmw Hmr HIS HwfI Hex Hsat HTA Hg1 Hg2 Hg3 Hdy Hq Hcv Hd)
    as Hgu.
  pose proof (Proofs.rel_delta_eq_eval_cv_presents.rdec_step_presents_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
    RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    Hsw Htw Hts Hnd Hmw Hmr HIS HwfI Hex Hsat HTA Hg1 Hg2 Hg3 Hdy Hq Hcv Hd)
    as [_ [HSch _]].
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P0 & C & T0 & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  assert (HPe : Spec.eval_coeval.cv_out_pres out = P0)
    by (rewrite Hout; reflexivity).
  rewrite HPe in Hgu, HSch, Hin |- *.
  destruct (cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP gg e Hin)
    as [v [j [t [b [E1 [Ht [Hj [Hb Hv]]]]]]]].
  subst gg.
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F Q Hq) as [cs [Hcs [Hqens _]]].
  pose proof (assoc_lookup_in En2_eq_dec t b _ Hb) as Hinb.
  rewrite Hqens in Hinb.
  pose proof (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F _ _ _ Hcs) as [_ Hall].
  destruct (block_of_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t b cs Hall Hinb)
    as [c [e0 [sk [Hent0 [Hce Hcb]]]]].
  destruct (entity_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F e0 sk c Hent0) as [Hcen _].
  assert (He0 : e0 = t) by congruence. rewrite He0 in Hent0.
  destruct (pf_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t sk c Hent0)
    as (YT & YA & qY & pre & jeqs & Hprep & Hgens & Hgens' & Hjeqs & Hwh).
  destruct (pf_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep)
    as (HS0 & HA0 & HND0).
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep)
    as [_ HdelY].
  pose proof (HND0 Hnd) as HND.
  rewrite <- Hcb in Hv.
  destruct (Hgens v e Hv) as (n & r & Hvn & Hnum). subst v.
  pose proof (pf_index En1_eq_dec _ HND _ _ _ _ Hnum) as Hidx.
  assert (Hrow : In (r, e) (Spec.delta_inst.dlo_rows (ce_delta c))).
  { unfold cq_numbered in Hnum. exact (in_combine_r _ _ _ _ Hnum). }
  pose proof (Proofs.base_saturate_roundtrip.fks_from_of_key En1_eq_dec Fk1_eq_dec
    _ _ _ _ Hkl) as Hfk.
  destruct (pf_do_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
    java_tys obj_test fk_var F Hsw Hmw dY fuelY _ YT YA _ r e e2 k HS0 HA0 HdelY
    Hrow Hfk) as (r' & Hdf & Hrow').
  pose proof (ge_fk_fwd
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
    F YT YA _ r e k e2 r' HdelY Hrow Hfk Hdf) as Heq.
  destruct (pf_numbered_exists _ 1000 _ Hrow') as [n' Hnum'].
  pose proof (pf_index En1_eq_dec _ HND _ _ _ _ Hnum') as Hidx'.
  destruct (pf_map_ex _ _ _ _ Hjeqs Heq) as (x & Hx & Hxin).
  unfold cq_where_eq in Hx. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs
    cq_block_term] in Hx.
  unfold cq_row_number in Hx. rewrite Hidx, Hidx' in Hx.
  cbn in Hx.
  injection Hx as Hx. subst x. subst b.
  destruct (cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP t j Ht Hj)
    as [es [Hes Hesin]].
  unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hes. rewrite Hb in Hes.
  match type of Hes with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
    destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hes] end.
  match type of Hes with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
    destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hes] end.
  injection Hes as <-.
  assert (Hcp : In (Build_inst_eq (t_fk k (t_gen ((gen_name n, j, t) : Spec.eval_coeval_pres.ce_gen V En2)))
                       (t_gen ((gen_name n', j, t) : Spec.eval_coeval_pres.ce_gen V En2))) (inst_eqs P0)).
  { apply Hesin. apply in_or_app. left. unfold Spec.eval_coeval_pres.ce_where_eqs.
    apply in_flat_map.
    exists (Build_inst_eq (t_fk k (t_gen (gen_name n))) (t_gen (gen_name n'))).
    split.
    - rewrite Hwh. apply in_or_app. right. apply in_concat.
      exists [Build_inst_eq (t_fk k (t_gen (gen_name n))) (t_gen (gen_name n'))].
      split; [exact Hxin | left; reflexivity].
    - unfold Spec.eval_coeval_pres.ce_eq_if, Spec.eval_coeval_pres.ce_term_eqb, Spec.eval_coeval_pres.ce_copy. cbn. left. reflexivity. }
  assert (Hgg2 : In (((gen_name n', j, t) : Spec.eval_coeval_pres.ce_gen V En2), e2) (inst_gens P0)).
  { exact (cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP
      (gen_name n') j t _ e2 Ht Hj Hb (Hgens' n' r' e2 Hnum')). }
  exists (gen_name n', j, t). split; [exact Hgg2 |].
  unfold Spec.base_saturate_correct.pres_provable.
  assert (Sg : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec P0 e (t_gen ((gen_name n, j, t) : Spec.eval_coeval_pres.ce_gen V En2))).
  { exact (Proofs.rel_delta_eq_eval_cv_onto.onto_gen_sort _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec
      P0 Hgu _ _ Hin). }
  assert (Sf : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec P0 e2
      (t_fk k (t_gen ((gen_name n, j, t) : Spec.eval_coeval_pres.ce_gen V En2)))).
  { exact (Proofs.rel_delta_eq_eval_cv_onto.onto_fk_sort _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec
      _ P0 HSch k _ e e2 Hkl Sg). }
  assert (Sg2 : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec P0 e2
      (t_gen ((gen_name n', j, t) : Spec.eval_coeval_pres.ce_gen V En2))).
  { exact (Proofs.rel_delta_eq_eval_cv_onto.onto_gen_sort _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) Obj_eq_dec
      P0 Hgu _ _ Hgg2). }
  eapply Spec.base_decide_sound.pv_ax;
    [ | intros x s Hx; destruct Hx | exact Sf | exact Sg2 ].
  cbn [Spec.base_decide_free.kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
  apply in_map_iff. exists (inst_eq_to_col (En:=En1) (Build_inst_eq
    (t_fk k (t_gen ((gen_name n, j, t) : Spec.eval_coeval_pres.ce_gen V En2)))
    (t_gen ((gen_name n', j, t) : Spec.eval_coeval_pres.ce_gen V En2)))).
  split; [reflexivity|]. unfold inst_collage. cbn [col_eqs].
  apply in_or_app. right. apply in_map. exact Hcp.
Qed.

Print Assumptions rdec_sh_p_fkgen_proof.
