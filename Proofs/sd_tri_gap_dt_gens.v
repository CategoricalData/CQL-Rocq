(* Gap G2 of the right triangle law (sd-3): Delta_M of the counit
   finishes on every generator of delta_M(sigma_M(D)).
   Proves Proofs.sd_tri_gaps.sdt_gap_dt_gens.

   General lemmas, usable by other gaps (for instance dt_sks):
     sdg2_chain          a term of an entity of P1 is a foreign-key chain
                         on a generator, so dt_trans0 of it finishes and
                         gives a term of the same entity of P2 (given P1
                         and P2 have the same foreign keys and h sends each
                         generator of P1 to a term of its entity in P2);
     sdg2_talg_nf_sat_nf talg_nf and sat_nf are the same function;
     sdg2_inr_head       an entity-sorted head of a collage theory is a
                         generator or a foreign key. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit Spec.sd_triangles
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Proofs.base_talg Proofs.sigma_tables Proofs.sigma_trans
  Proofs.sd_unit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_decide_cong Spec.sd_natural
  Spec.base_instance_check Spec.talg_gens_exact Spec.sat_repr_total
  Spec.sigma_sat_presents Spec.delta_inst_valid.
From CqlCoq Require Proofs.sigma_types_if_eqs Proofs.base_transform_id_comp
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.sd_counit
  Proofs.sat_repr_total Proofs.sigma_sat_presents Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts.
From CqlCoq Require Import Proofs.sd_tri_gaps.
From CqlCoq Require Spec.delta_trans Proofs.sigma_pw_trans_sort
  Proofs.map_trans_respects_tables Proofs.sigma_pres
  Proofs.base_saturate_correct.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdg2_assoc_in {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [E|E].
  - intros H. injection H as <-. subst k'. left. reflexivity.
  - intros H. right. apply IH, H.
Qed.

Lemma sdg2_F2_in_r {A B : Type} (R : A -> B -> Prop) l1 l2 b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros F. induction F as [|a b' l1 l2 Hr F IH]; cbn; [contradiction|].
  intros [E|H].
  - subst b'. exists a. split; [left; reflexivity|exact Hr].
  - destruct (IH H) as [a' [Ha Hr']]. exists a'. split; [right; exact Ha|exact Hr'].
Qed.

Lemma sdg2_srt_eqb {Ty En : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}) (s s' : Ty + En) :
  Spec.base_decide_cong.srt_eqb Tyd End s s' = true -> s = s'.
Proof.
  destruct s as [a|a]; destruct s' as [b|b]; cbn; try discriminate.
  - destruct (Tyd a b); [intros _; subst; reflexivity|discriminate].
  - destruct (End a b); [intros _; subst; reflexivity|discriminate].
Qed.

Lemma sdg2_srt_eqb_refl {Ty En : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}) (s : Ty + En) :
  Spec.base_decide_cong.srt_eqb Tyd End s s = true.
Proof.
  destruct s as [a|a]; cbn.
  - destruct (Tyd a a) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
  - destruct (End a a) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
Qed.

(* talg_nf (base_talg.v) and sat_nf (base_saturate_correct.v) agree. *)
Lemma sdg2_talg_nf_sat_nf {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_talg.talg_nf Fkd Gend T t
  = Spec.base_saturate_correct.sat_nf Fkd Gend T t.
Proof.
  induction t; cbn [Spec.base_talg.talg_nf Spec.base_saturate_correct.sat_nf];
    try reflexivity.
  all: rewrite IHt; reflexivity.
Qed.

(* An entity-sorted head of a collage theory is a generator or a
   foreign key. *)
Lemma sdg2_inr_head {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) hd ss (e : En) :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Tyd Symd Fkd Attd Gend Skd Objd hd
    (Spec.base_decide_free.kb_syms (col_to_kb C)) = Some (ss, inr e) ->
  (exists g, hd = h_gen Ty Sym Fk Att Gen Sk Obj g) \/
  (exists k, hd = h_fk Ty Sym Fk Att Gen Sk Obj k).
Proof.
  intros H.
  apply (Proofs.sigma_pw_trans_sort.mem_inr C hd ss e).
  exact (Proofs.map_trans_respects_tables.lk_in _ _ _ H).
Qed.

Ltac sdg2_bad H :=
  repeat (match type of H with
          | context [match ?m with _ => _ end] =>
              let E := fresh "E" in destruct m eqn:E
          end; try discriminate H);
  match type of H with
  | Some _ = Some _ => injection H as ?; subst
  end;
  match goal with
  | E : Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        = Some (_, inr _) |- _ =>
      destruct (sdg2_inr_head _ _ _ _ _ _ _ _ _ _ _ E) as [[? Eh]|[? Eh]];
      discriminate Eh
  end.

(* The representative chain lemma. *)
Lemma sdg2_chain (En1 Fk1 Att1 : Type)
    {V Ty Sym En Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (Gen2d : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2d : forall x y : Sk2, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P1 : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
    (P2 : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (Hfks : col_fks (inst_collage P1) = col_fks (inst_collage P2))
    (Hgen : forall g e,
        assoc_lookup Gen1d g (col_gens (inst_collage P1)) = Some e ->
        exists u, Spec.base_transform.tf_gen_img Gen1d h g = Some u /\
          Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
            Gen2d Sk2d Objd End P2 e u) :
  forall a e,
    Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
      Gen1d Sk1d Objd End P1 e a ->
    exists b,
      Spec.delta_trans.dt_trans0 V Ty Sym En1 Fk1 Att1 En Fk Att
        Gen1 Sk1 Gen2 Sk2 Obj Gen1d h a = Spec.delta_trans.dtr_ok b /\
      Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
        Gen2d Sk2d Objd End P2 e b.
Proof.
  intros a; induction a as [v|f0 args|at0 u0 IHu0|kf u IHu|g|sk0|o0 ty0]; intros e H;
    unfold Spec.base_saturate_correct.pres_en_term,
      Spec.base_decide_sound.sort_of,
      Spec.base_saturate_correct.col_theory in H;
    cbn [Spec.base_decide_cong.kb_sort Spec.base_decide_cong.ctx_lookup] in H.
  - discriminate H.
  - sdg2_bad H.
  - sdg2_bad H.
  - (* foreign key *)
    rewrite Proofs.sigma_pw_trans_sort.ks_fk in H.
    destruct (assoc_lookup Fkd kf (col_fks (inst_collage P1))) as [[a1 b1]|]
      eqn:Ek; [|discriminate H].
    cbv beta iota in H.
    destruct (Spec.base_decide_cong.kb_sort _ _ _ _ _ _ _ _ _ _ _ u)
      as [s'|] eqn:Es; [|discriminate H].
    destruct (Spec.base_decide_cong.srt_eqb Tyd End (inr a1) s') eqn:Eb;
      [|discriminate H].
    injection H as <-.
    apply sdg2_srt_eqb in Eb. subst s'.
    destruct (IHu a1 Es) as [b [Hb Hpb]].
    exists (t_fk kf b).
    cbn [Spec.delta_trans.dt_trans0]. rewrite Hb.
    cbn [Spec.delta_trans.dt_bind]. split; [reflexivity|].
    unfold Spec.base_saturate_correct.pres_en_term,
      Spec.base_decide_sound.sort_of,
      Spec.base_saturate_correct.col_theory in Hpb |- *.
    cbn [Spec.base_decide_cong.kb_sort].
    rewrite Proofs.sigma_pw_trans_sort.ks_fk, <- Hfks, Ek.
    cbv beta iota. rewrite Hpb, sdg2_srt_eqb_refl. reflexivity.
  - (* generator *)
    rewrite Proofs.sigma_pw_trans_sort.ks_gen in H.
    destruct (assoc_lookup Gen1d g (col_gens (inst_collage P1))) as [e0|]
      eqn:Eg; [|discriminate H].
    cbv beta iota in H. injection H as <-.
    destruct (Hgen g e0 Eg) as [u [Hu Hpu]].
    exists u. cbn [Spec.delta_trans.dt_trans0]. rewrite Hu.
    split; [reflexivity|exact Hpu].
  - sdg2_bad H.
  - sdg2_bad H.
Qed.

Lemma sdt_gap_dt_gens_proof : Proofs.sd_tri_gaps.sdt_gap_dt_gens.
Proof.
  unfold Proofs.sd_tri_gaps.sdt_gap_dt_gens.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s
    HMok HMr HJon HdJ HdA HJT HJA HD Hs k K Hk HK p Hp.
  pose proof (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M J JT JA k Hk) as Ends.
  cbv zeta in Ends. destruct Ends as [HD' [Hs' _]].
  rewrite HD in HD'. injection HD' as ED. subst D.
  rewrite Hs in Hs'. injection Hs' as Es. subst s.
  (* J's tables present J *)
  assert (HJP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En2_eq_dec J JT).
  { pose proof HJT as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (inst_sch J) (inst_collage J))
      as [Zs|w] eqn:HZ; [|cbn in HS'; discriminate HS'].
    destruct (dJ fuelJ Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En2 Sym
             Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ
             J Zs q JT HZ Hq (HdJ fuelJ Zs q Hq) HJT). }
  destruct HJP as [JNd [JRow [JNf _]]].
  (* the sigma tables present the sigma presentation *)
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oA dA fuelA M _ _ HdA Hs) as SP.
  destruct SP as [SNd [SRow _]].
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oA dA fuelA M _ _ Hs) as SPo.
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in SPo.
  destruct SPo as [Hsch [_ [HF2 _]]].
  (* the generator p of K *)
  destruct p as [r en].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              Obj_eq_dec M _ _ K HK) as [EKg _].
  rewrite EKg in Hp.
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              Obj_eq_dec M _ _ K r en HK) Hp)
    as [_ [en2 [x [_ [Hx Er]]]]].
  subst r.
  apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
  destruct Hx as [a Ha].
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ SNd Ha) as Hrepr.
  pose proof (SRow _ _ _ Ha) as Hpa.
  (* the chain *)
  destruct (sdg2_chain En1 Fk1 Att1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
              (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)) J
              (Spec.sd_counit.sdo_trans k)) with (a := a) (e := en2)
    as [b [Hb Hpb]].
  - (* same foreign keys *)
    cbn [inst_collage col_fks sch_collage].
    rewrite Hsch, (proj1 HJon). reflexivity.
  - (* generator images *)
    intros g e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    apply sdg2_assoc_in in Hge.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec oA dA fuelA M J JT JA k g e Hk Hge)
      as [t [Ht1 Ht2]].
    exists t. split; [exact Ht2|].
    destruct (sdg2_F2_in_r _ _ _ _ HF2 Hge) as [[g0 en1] [Hin0 [Efst Emap]]].
    cbn [fst snd] in Efst, Emap. subst g.
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ HD)
      as [EDg _].
    rewrite EDg in Hin0.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ _ g0 en1 HD)
                Hin0)
      as [_ [e' [y [Hme [Hy Eg]]]]].
    subst g0. rewrite Hme in Emap. injection Emap as <-.
    cbn [snd] in Ht1.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hy.
    destruct Hy as [r Hr].
    rewrite (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd Hr) in Ht1.
    injection Ht1 as <-.
    exact (JRow _ _ _ Hr).
  - exact Hpa.
  - destruct (JNf en2 b Hpb) as [y [ry [Hy _]]].
    exists ((en, x), t_gen (en, y)).
    unfold Spec.delta_trans.delta_trans_gen. cbn [fst snd].
    rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
         Spec.delta_trans.dt_bind].
    rewrite Hb. cbn [Spec.delta_trans.dt_bind].
    rewrite sdg2_talg_nf_sat_nf, Hy. reflexivity.
Qed.
