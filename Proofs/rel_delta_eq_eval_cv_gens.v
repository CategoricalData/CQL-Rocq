(* Proof of rdec_step_gens (Proofs/rel_delta_eq_eval_cv_iface.v): g0 sends
   each row of entity e of delta's result to a generator of P of entity e.
   Route: delta_inst_rows_proof (the row (e, x), F e = t, x a row of J at t);
   repr_gen_has_row_proof (the generator tt of y(t) has a row x0 at t, so
   the identity row (e, x0) is among dlo_rows of Delta_F(y(t)));
   the shape of cq_entity's FROM clause (gen_name n for the n-th row);
   cep_gens_of (every FROM variable of the block of t, at every row of J
   at t, is a generator of coeval_pres). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.pi_repr Proofs.delta_inst_valid Proofs.eval_coeval
  Proofs.rel_delta_eq_eval_cv_iface.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- numbering ---- *)

Section Numbering.
Context {En1 : Type}.
Variable D : forall x y : En1, {x = y} + {x <> y}.

Lemma rdg_idx_some (r : Spec.delta_inst.delta_row En1)
    (l : list (Spec.delta_inst.delta_row En1 * En1)) :
  forall n, In r (map fst l) ->
  exists m, Spec.pi_coquery.cq_index_row En1 D r l n = Some m.
Proof.
  induction l as [| [r' en'] l IH]; intros n Hin.
  - destruct Hin.
  - cbn [Spec.pi_coquery.cq_index_row].
    destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [E | NE].
    + eexists; reflexivity.
    + apply IH. destruct Hin as [Hin | Hin]; [cbn in Hin; congruence | exact Hin].
Qed.

Lemma rdg_idx_in (r : Spec.delta_inst.delta_row En1)
    (l : list (Spec.delta_inst.delta_row En1 * En1)) :
  forall n m, Spec.pi_coquery.cq_index_row En1 D r l n = Some m ->
  exists en, In (r, en) l /\ In (m, (r, en)) (Spec.pi_coquery.cq_numbered n l).
Proof.
  induction l as [| [r' en'] l IH]; intros n m H.
  - discriminate H.
  - cbn [Spec.pi_coquery.cq_index_row] in H.
    destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [E | NE].
    + injection H as <-. subst r'. exists en'. split; [left; reflexivity |].
      unfold Spec.pi_coquery.cq_numbered. cbn [length seq combine]. left. reflexivity.
    + destruct (IH _ _ H) as [en [H1 H2]]. exists en. split; [right; exact H1 |].
      unfold Spec.pi_coquery.cq_numbered in *. cbn [length seq combine]. right. exact H2.
Qed.
End Numbering.

(* ---- the FROM clause of an entity block ---- *)

Section FromShape.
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

Lemma rdg_entity_from e sk0 c :
  Spec.pi_coquery.cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = Spec.pi_coquery.cq_ok c ->
  exists YT YA DO qY tail,
    Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = Spec.pi_coquery.cq_ok (YT, YA, DO, qY)
    /\ Spec.rel_query.qb_from (Spec.pi_coquery.ce_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
       = map (fun kr => (gen_name (fst kr), @inl En1 Ty (snd (snd kr))))
             (Spec.pi_coquery.cq_numbered 1000 (Spec.delta_inst.dlo_rows DO))
         ++ tail.
Proof.
  intros H. unfold Spec.pi_coquery.cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  exists YT, YA, DO, qY.
  eexists. split; [exact Hprep |]. cbn. reflexivity.
Qed.

Lemma rdg_prep_inv e YT YA DO qY :
  Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = Spec.pi_coquery.cq_ok (YT, YA, DO, qY) ->
  Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec dY fuel
    (Spec.base_mapping.map_dst M) tt e = Spec.pi_repr.rr_ok YT
  /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
       empty_set_eq_dec Obj_eq_dec M YT YA
     = Spec.delta_inst.dl_ok DO.
Proof.
  unfold Spec.pi_coquery.cq_prep.
  destruct (Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec dY fuel
    (Spec.base_mapping.map_dst M) tt e) as [YT0 | w] eqn:E1; [| intro H; discriminate H].
  destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                (Spec.base_mapping.map_dst M) (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (Spec.base_mapping.map_dst M) tt e)) YT0) as [YA0 | w0]; try (intro H; discriminate H).
  destruct (dY fuel (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (Spec.base_mapping.map_dst M) tt e))) as [qY0 | w1]; try (intro H; discriminate H).
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                        Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec
                        Obj_eq_dec M YT0 YA0) as [DO0 | w2] eqn:E4; try (intro H; discriminate H).
  intro H. inversion H as [HH]; inversion HH; subst. split; [reflexivity | exact E4].
Qed.
End FromShape.

(* ---- a row of J at t, and coeval_pres finished: t has a block ---- *)

Lemma rdg_block_exists
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : talg V Ty Sym Sk Att2 Obj)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (P : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
           (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj) t j :
  Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
    Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
  = Spec.eval_coeval_pres.ce_ok P ->
  In t (Spec.base_schema.sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
  exists b, Spec.rel_query.q_block_of En2_eq_dec Q t = Some b.
Proof.
  intros H Ht Hj. revert H. unfold Spec.eval_coeval_pres.coeval_pres, Spec.eval_coeval_pres.ce_per_row.
  destruct (Spec.eval_coeval_pres.ce_all (fun t => Spec.eval_coeval_pres.ce_all (fun j => Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (Spec.base_schema.sch_ens JS)) as [gs|e] eqn:Eg; [|discriminate].
  intros _.
  destruct (cep_per_row_ok _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ gs Eg t j Ht Hj)
    as [bs [Hf _]].
  unfold Spec.eval_coeval_pres.ce_row_gens, Spec.eval_coeval_pres.ce_block in Hf.
  destruct (Spec.rel_query.q_block_of En2_eq_dec Q t) as [b|] eqn:Eb; [|discriminate].
  exists b. reflexivity.
Qed.

Lemma rdg_sat_en_of_row
    {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en tg :
  In (x, (en, tg)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intros H. unfold sat_en, rows_of.
  apply in_map_iff. exists (x, tg). split; [reflexivity |].
  apply in_map_iff. exists (x, (en, tg)). split; [reflexivity |].
  apply filter_In. split; [exact H |]. cbn.
  destruct (En_eq_dec en en) as [_ | N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma rdec_step_gens_proof : rdec_step_gens.
Proof.
  unfold rdec_step_gens. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT Hts Hnd Hmwf Hresp HIS HwfI Hsat HsatJ HTA Hgn Hsn Hdis Hdy
    Hcq Hcv Hdd dl Hdl e l r He Hl Hr.
  (* the delta row *)
  cbn [Spec.rel_delta_eq_eval.rde_delta_view Spec.eval_id_law.eil_rows] in Hl.
  injection Hl as <-.
  apply nodup_In in Hr.
  apply in_map_iff in Hr as [[r' e'] [Hr1 Hr2]].
  apply filter_In in Hr2 as [Hr2 Hr3]. cbn in Hr1, Hr3. subst r'.
  destruct (En1_eq_dec e' e) as [-> | ]; [| discriminate].
  pose proof (proj1 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec F JT JA dl
    r e Hdl) Hr2) as [_ [t [x [Hent [Hx Hrx]]]]].
  subst r.
  assert (Ht : In t (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst F))).
  { destruct Hmwf as (_ & _ & _ & H4 & _).
    exact (proj1 (H4 e t (assoc_lookup_in En1_eq_dec e t _ Hent))). }
  (* co-eval's presentation *)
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
  rewrite HPe.
  (* the block of t in Q *)
  destruct (coquery_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F Q Hcq) as [cs [Hcs [Hqens _]]].
  destruct (rdg_block_exists V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ JT JA
    Q P0 t x HP Ht Hx) as [b Hb].
  pose proof (assoc_lookup_in En2_eq_dec t b _ Hb) as Hin.
  rewrite Hqens in Hin.
  pose proof (entities_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F _ _ _ Hcs) as [_ Hall].
  destruct (block_of_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t b cs Hall Hin)
    as [c [e0 [sk [Hent0 [Hce Hcb]]]]].
  destruct (entity_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F e0 sk c Hent0) as [Hcen _].
  assert (He0 : e0 = t) by congruence. rewrite He0 in Hent0.
  destruct (rdg_entity_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t sk c Hent0)
    as [YT [YA [DO [qY [tail [Hprep Hfrom]]]]]].
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA DO qY Hprep)
    as [HrepT HdelY].
  destruct (Proofs.pi_repr.repr_gen_has_row_proof V Ty En2 Sym Fk2 Att2 unit
    Empty_set Obj En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec dY fuelY
    (Spec.base_mapping.map_dst F) tt t YT HrepT) as [x0 [tg [Hsg Hrow]]].
  pose proof (rdg_sat_en_of_row En2_eq_dec YT x0 t tg Hrow) as Hx0.
  assert (HDO : In ((e, x0), e) (Spec.delta_inst.dlo_rows DO)).
  { refine (proj2 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec F YT YA DO
      (e, x0) e HdelY) _).
    split; [exact He |]. exists t, x0. repeat split; assumption. }
  destruct (rdg_idx_some En1_eq_dec (e, x0) (Spec.delta_inst.dlo_rows DO) 1000
    (in_map _ _ _ HDO)) as [m Hidx].
  destruct (rdg_idx_in En1_eq_dec _ _ _ _ Hidx) as [en' [Hen' Hnum]].
  assert (Hee : en' = e).
  { pose proof (proj1 (delta_inst_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec F YT YA DO
      (e, x0) en' HdelY) Hen') as [_ [t1 [x1 [_ [_ H1]]]]].
    injection H1 as H1 _. symmetry. exact H1. }
  subst en'.
  exists (gen_name m, x, t). split.
  - unfold rdec_g0, rdec_gv. rewrite Hent, Hprep.
    assert (Hnf : talg_nf Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec YT (t_gen tt)
                  = Some x0) by (cbn; exact Hsg).
    rewrite Hnf. unfold Spec.pi_coquery.cq_row_number. rewrite Hidx. reflexivity.
  - refine (cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 
      HP (gen_name m) x t b e Ht Hx Hb _).
    rewrite <- Hcb, Hfrom, gens_of_app,
      (gens_of_inl (fun kr => gen_name (fst kr)) (fun kr => snd (snd kr))).
    apply in_or_app. left. apply in_map_iff.
    exists (m, ((e, x0), e)). split; [reflexivity | exact Hnum].
Qed.

Print Assumptions rdec_step_gens_proof.
