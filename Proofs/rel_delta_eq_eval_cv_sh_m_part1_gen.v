(* Proof of rdec_m1_gen (Proofs/rel_delta_eq_eval_cv_sh_m_part1_gaps.v):
   every generator (v, j, t) of P has a value under rsh_gv, a row of v1
   at its entity. Route: v = gen_name n names the row r = (e, x1) of
   DO = Delta_F(y(t)) at number n (rows of DO are distinct, so the find
   of rsh_gv picks r); x1 is a row of y(t) at en2 = F(e), its
   representative is a path p of T from t (repr_rows_are_paths_proof);
   walking p in J from j is total (saturate_fk_total_proof) and ends in a
   row y of J at en2, so (e, y) is a row of Delta_F(J) at e. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.pi_coquery Proofs.eval_coeval_chain_pres
  Proofs.pi_repr Proofs.delta_inst_valid Proofs.eval_coeval
  Proofs.base_saturate Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_gens Proofs.delta_ynames_distinct
  Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.rel_delta_eq_eval_cv_sh_m_genval
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_gaps
  Proofs.rel_delta_eq_eval_cv_sh_m_part1_fk.
Import Spec.pi_coquery.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments ce_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
#[local] Arguments ce_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.

(* ---- list facts ---- *)

Lemma m1g_index {En1 : Type} (D : forall x y : En1, {x = y} + {x <> y})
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

(* ---- walking paths in saturated tables ---- *)

Section Walk.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.

Lemma m1g_sat_en_of_row (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) y en ty :
  In (y, (en, ty)) (sat_rows T) -> In y (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. rewrite map_map.
  apply in_map_iff. exists (y, (en, ty)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn.
  destruct (En_eq_dec en en) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma m1g_walk_path {Att' G' K' : Type}
    (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (j : nat) (p : list Fk) :
  forall u : term V Ty Sym Fk Att' G' K' Obj,
  rsh_walk Fk_eq_dec JT j (Spec.pi_repr.fk_path p u)
  = match rsh_walk Fk_eq_dec JT j u with
    | Some x => Spec.pi_repr.follow_fks Fk_eq_dec JT x p
    | None => None
    end.
Proof.
  induction p as [|k p IH]; intro u.
  - cbn. destruct (rsh_walk Fk_eq_dec JT j u); reflexivity.
  - change (Spec.pi_repr.fk_path (k :: p) u) with (Spec.pi_repr.fk_path p (t_fk k u)).
    rewrite IH. cbn [rsh_walk].
    destruct (rsh_walk Fk_eq_dec JT j u) as [x|]; [|reflexivity].
    cbn [Spec.pi_repr.follow_fks].
    destruct (sat_fk Fk_eq_dec JT k x); reflexivity.
Qed.

Lemma m1g_follow_total (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  forall p en e x tx,
  Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec sc en p = Some e ->
  In (x, (en, tx)) (sat_rows T) ->
  exists y ty, Spec.pi_repr.follow_fks Fk_eq_dec T x p = Some y
               /\ In (y, (e, ty)) (sat_rows T).
Proof.
  intros HS p. induction p as [|k p IH]; intros en e x tx He Hx.
  - cbn in He. injection He as <-. exists x, tx. split; [reflexivity | exact Hx].
  - cbn [Spec.pi_repr.fk_path_end] in He.
    destruct (key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks sc)) as [[src tgt]|] eqn:Hk;
      [|discriminate He].
    destruct (En_eq_dec src en) as [<-|_]; [|discriminate He].
    pose proof (m1fk_lookup_first Fk_eq_dec _ _ _ Hk) as Hfk.
    destruct (saturate_fk_total_proof V Ty En Sym Fk Att Gen Sk Obj En_eq_dec
                Fk_eq_dec Gen_eq_dec d fuel sc C T x src tgt tx k HS Hx Hfk)
      as [y [ty [Hy Hyr]]].
    destruct (IH tgt e y ty He Hyr) as [z [tz [Hz Hzr]]].
    exists z, tz. split; [|exact Hzr].
    cbn [Spec.pi_repr.follow_fks]. rewrite Hy. exact Hz.
Qed.
End Walk.

(* ---- the entity block and the prep ---- *)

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

Lemma m1g_entity e sk0 c :
  cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
        size dY fuel M e sk0 = cq_ok c ->
  exists YT YA qY,
    cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M e
      = cq_ok (YT, YA, ce_delta c, qY)
    /\ (forall v en,
          In (v, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from (ce_block c))) ->
          exists n r, v = gen_name n /\
            In (n, (r, en)) (cq_numbered 1000 (Spec.delta_inst.dlo_rows (ce_delta c)))).
Proof.
  intros H. unfold cq_entity in H.
  apply bind_inv in H as [prep [Hprep H]].
  destruct prep as [[[YT YA] DO] qY]. cbn in H.
  apply bind_inv in H as [reads [Hreads H]]. cbn in H.
  apply bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
  injection H as <-.
  exists YT, YA, qY.
  split; [exact Hprep |].
  intros v en. cbn [ce_block Spec.rel_query.qb_from ce_delta].
  rewrite gens_of_app, gens_of_inl, gens_of_inr, app_nil_r.
  intros H1. apply in_map_iff in H1 as [[k [r x]] [E1 I1]].
  cbn in E1. injection E1 as E1 F1. subst.
  exists k, r. split; [reflexivity | exact I1].
Qed.

Lemma m1g_prep_nodup e YT YA DO qY :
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
  exact (dyd_delta_rows_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    En1_eq_dec En2_eq_dec M YT rows
    (dyd_repr_nodup En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuel
       (Spec.base_mapping.map_dst M) tt e YT HrepT) Hn Hr).
Qed.
End Ent.

Theorem rdec_m1_gen_proof : rdec_m1_gen.
Proof.
  unfold rdec_m1_gen. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT Hts Hnd Hmwf Hresp HIS HwfI Hex HsatJ HTA Hgn Hsn Hdis Hdy
    Hq Hcv Hdd dl Hdl js ms Hincl gg e Hkl.
  apply key_lookup_in in Hkl.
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
  rewrite HPe in Hkl.
  destruct (cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP gg e Hkl)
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
  destruct (m1g_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F t sk c Hent0)
    as (YT & YA & qY & Hprep & Hgens).
  pose proof (m1g_prep_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep Hnd)
    as HND.
  destruct (rdg_prep_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t YT YA _ qY Hprep)
    as [HrepT HdelY].
  rewrite <- Hcb in Hv.
  destruct (Hgens v e Hv) as (n & r & Hvn & Hnum). subst v.
  pose proof (m1g_index En1_eq_dec _ HND _ _ _ _ Hnum) as Hidx.
  assert (Hrow : In (r, e) (Spec.delta_inst.dlo_rows (ce_delta c))).
  { unfold cq_numbered in Hnum. exact (in_combine_r _ _ _ _ Hnum). }
  set (DO := ce_delta c) in *.
  destruct (proj1 (delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ r e HdelY) Hrow)
    as [HeS [en2 [x1 [Himg [Hx1 Hr]]]]].
  subst r.
  (* the representative of x1 in y(t) is a path p from t to en2 *)
  destruct (dyd_sat_en_in En2_eq_dec YT en2 x1 Hx1) as [p1 Hp1].
  destruct (key_lookup_has _ _ Nat.eq_dec x1 _ _ Hp1) as [[en' p0] Hk].
  pose proof (key_lookup_in _ _ Nat.eq_dec _ _ _ Hk) as Hp0.
  pose proof (dyd_repr_nodup En2_eq_dec Fk2_eq_dec cq_unit_eq_dec dY fuelY
       (Spec.base_mapping.map_dst F) tt t YT HrepT) as HNY.
  pose proof (dyd_map_fst_inj _ HNY _ _ Hp0 Hp1 eq_refl) as Ep.
  injection Ep as -> ->.
  assert (Hrep : sat_repr YT x1 = Some p1)
    by (unfold sat_repr; rewrite Hk; reflexivity).
  destruct (repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              HrepT Hp1) as [p [Hp Hend]].
  (* walking p in J from j *)
  destruct (dyd_sat_en_in En2_eq_dec JT t j Hj) as [tj Htj].
  assert (HSJ : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ
                  (Spec.base_mapping.map_dst F) (inst_collage IJ) = run_ok JT).
  { unfold saturate_inst in HsatJ. rewrite HIS in HsatJ. exact HsatJ. }
  destruct (m1g_follow_total En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ _ _ JT HSJ
              p t en2 j tj Hend Htj) as [y [ty [Hy Hyr]]].
  assert (Hwalk : rsh_walk Fk2_eq_dec JT j p1 = Some y).
  { rewrite Hp, m1g_walk_path. cbn [rsh_walk]. exact Hy. }
  exists (e, y). split.
  - unfold rsh_gv. rewrite Hprep.
    destruct (find _ (Spec.delta_inst.dlo_rows DO)) as [[[e1 x1'] en1]|] eqn:Ef.
    + apply find_some in Ef as [_ Hf].
      cbv beta in Hf; cbn [fst] in Hf.
      destruct (Spec.pi_coquery.cq_row_number En1 En1_eq_dec
                  (Spec.delta_inst.dlo_rows DO) (e1, x1')) as [n'|] eqn:Hn';
        [| discriminate Hf].
      destruct (V_eq_dec (gen_name n') (gen_name n)) as [Hv'|]; [| discriminate Hf].
      pose proof (Hgn _ _ Hv') as ->.
      pose proof (mg_row_unique En1_eq_dec _ _ _ _ Hn' Hidx) as E.
      injection E as -> ->.
      rewrite Hrep, Hwalk. reflexivity.
    + exfalso.
      pose proof (find_none _ _ Ef ((e, x1), e) Hrow) as Hfn.
      cbn in Hfn. unfold Spec.pi_coquery.cq_row_number in Hfn.
      rewrite Hidx in Hfn.
      destruct (V_eq_dec (gen_name n) (gen_name n)) as [_|N];
        [discriminate Hfn | apply N; reflexivity].
  - apply (proj2 (m1fk_car En1_eq_dec Fk1_eq_dec Att1_eq_dec dl e (e, y))).
    apply (proj2 (delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ (e, y) e Hdl)).
    split; [exact HeS|].
    exists en2, y. split; [exact Himg|]. split; [|reflexivity].
    exact (m1g_sat_en_of_row En2_eq_dec JT y en2 ty Hyr).
Qed.

Print Assumptions rdec_m1_gen_proof.
