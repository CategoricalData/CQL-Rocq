(* Piece sd-valid: the step
   sdvur_tm_step_talg of Proofs.sd_valid_uresp_tymid_iface.
   Route: delta_intoY agrees with trans_x where it succeeds
   (sdvurtt_intoY_trans_x); a ground equation of sigma's collage whose
   left side is not a generator or foreign key is kept by talg_col_eqs
   as trans_eq of its sides (sdvurtt_col_eqs_in); trans_eq keeps the
   pair of values unless they are the same term. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_transform Spec.delta_inst Spec.sd_unit
  Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_uresp_tymid_iface Proofs.base_term
  Proofs.sigma_pres Proofs.sigma_tables Proofs.sd_unit.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section Intoy.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variables (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
            (Att2d : forall x y : Att2, {x = y} + {x <> y})
            (Gend : forall x y : Gen, {x = y} + {x <> y})
            (Skd : forall x y : Sk, {x = y} + {x <> y})
            (A : talg V Ty Sym Sk Att2 Obj)
            (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

  Local Abbreviation iy :=
    (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk2d Att2d Gend Skd A J).
  Local Abbreviation tx := (trans_x Fk2d Gend J).

  Definition sdvurtt_goY (ts : list (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (list (talg_term V Ty Sym Sk Att2 Obj)) :=
    (fix go (ts : list (term V Ty Sym Fk2 Att2 Gen Sk Obj))
       : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           (list (talg_term V Ty Sym Sk Att2 Obj)) :=
       match ts with
       | [] => dl_ok []
       | u :: us =>
           dl_bind (iy u) (fun u' =>
             dl_bind (go us) (fun us' => dl_ok (u' :: us')))
       end) ts.

  Definition sdvurtt_goX (ts : list (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    : ta_run V Ty En2 Sym Fk2 Att2 Gen Sk Obj
        (list (talg_term V Ty Sym Sk Att2 Obj)) :=
    (fix go (ts : list (term V Ty Sym Fk2 Att2 Gen Sk Obj))
       : ta_run V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (list (talg_term V Ty Sym Sk Att2 Obj)) :=
       match ts with
       | [] => ta_ok []
       | u :: us =>
           match tx u with
           | ta_stop w => ta_stop w
           | ta_ok u' =>
               match go us with
               | ta_stop w => ta_stop w
               | ta_ok us' => ta_ok (u' :: us')
               end
           end
       end) ts.

  Lemma sdvurtt_goY_cons u us :
    sdvurtt_goY (u :: us)
    = dl_bind (iy u) (fun u' =>
        dl_bind (sdvurtt_goY us) (fun us' => dl_ok (u' :: us'))).
  Proof. reflexivity. Qed.

  Lemma sdvurtt_goX_cons u us :
    sdvurtt_goX (u :: us)
    = match tx u with
      | ta_stop w => ta_stop w
      | ta_ok u' =>
          match sdvurtt_goX us with
          | ta_stop w => ta_stop w
          | ta_ok us' => ta_ok (u' :: us')
          end
      end.
  Proof. reflexivity. Qed.

  Lemma sdvurtt_goY_goX ts :
    Forall (fun t => forall v, iy t = dl_ok v -> tx t = ta_ok v) ts ->
    forall vs, sdvurtt_goY ts = dl_ok vs -> sdvurtt_goX ts = ta_ok vs.
  Proof.
    intros HF. induction HF as [|a l Ha HF IH]; intros vs H.
    - unfold sdvurtt_goY in H. simpl in H. injection H as <-. reflexivity.
    - rewrite sdvurtt_goY_cons in H.
      destruct (iy a) as [a'|w] eqn:E1; [|discriminate]. simpl in H.
      destruct (sdvurtt_goY l) as [l'|w] eqn:E2; [|discriminate].
      simpl in H. injection H as <-.
      rewrite sdvurtt_goX_cons. rewrite (Ha a' eq_refl).
      rewrite (IH l' eq_refl). reflexivity.
  Qed.

  Lemma sdvurtt_intoY_trans_x :
    forall (t : term V Ty Sym Fk2 Att2 Gen Sk Obj) v,
      iy t = dl_ok v -> tx t = ta_ok v.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj
      (fun t => forall v, iy t = dl_ok v -> tx t = ta_ok v)
      _ _ _ _ _ _ _).
    - intros x v H. simpl in H. injection H as <-. reflexivity.
    - intros f args IH v H.
      assert (Hy : iy (t_sym f args)
                = dl_bind (sdvurtt_goY args) (fun a' => dl_ok (t_sym f a')))
        by reflexivity.
      assert (Hx : tx (t_sym f args)
                = match sdvurtt_goX args with
                  | ta_stop w => ta_stop w
                  | ta_ok a' => ta_ok (t_sym f a')
                  end) by reflexivity.
      rewrite Hy in H.
      destruct (sdvurtt_goY args) as [l|w] eqn:E; [|discriminate].
      simpl in H. injection H as <-.
      rewrite Hx. rewrite (sdvurtt_goY_goX args IH l E). reflexivity.
    - intros a arg IH v H. simpl in H.
      destruct (talg_nf Fk2d Gend J arg) as [x|] eqn:E1; [|discriminate].
      simpl in H.
      destruct (talg_att_value Att2d Skd A x a) as [w|] eqn:E2; [|discriminate].
      simpl in H. injection H as <-.
      unfold talg_att_value in E2.
      destruct (talg_gen_mem Att2d Skd (inr (x, a)) (talg_sks A));
        [|discriminate].
      injection E2 as <-. simpl. rewrite E1. reflexivity.
    - intros k arg IH v H. simpl in H. discriminate H.
    - intros g v H. simpl in H. discriminate H.
    - intros s v H. simpl in H.
      destruct (talg_sk_value Att2d Skd A s) as [w|] eqn:E2; [|discriminate].
      simpl in H. injection H as <-.
      unfold talg_sk_value in E2.
      destruct (talg_gen_mem Att2d Skd (inl s) (talg_sks A)); [|discriminate].
      injection E2 as <-. reflexivity.
    - intros o ty v H. simpl in H. injection H as <-. reflexivity.
  Qed.

  Lemma sdvurtt_htt (t : term V Ty Sym Fk2 Att2 Gen Sk Obj) v :
    iy t = dl_ok v -> has_type_type t <> Some false.
  Proof.
    intros H Hc. destruct t; simpl in H; try discriminate H;
      simpl in Hc; discriminate Hc.
  Qed.

End Intoy.

Section ColEqs.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (Vd : forall x y : V, {x = y} + {x <> y})
            (Tyd : forall x y : Ty, {x = y} + {x <> y})
            (Symd : forall x y : Sym, {x = y} + {x <> y})
            (Fkd : forall x y : Fk, {x = y} + {x <> y})
            (Attd : forall x y : Att, {x = y} + {x <> y})
            (Gend : forall x y : Gen, {x = y} + {x <> y})
            (Skd : forall x y : Sk, {x = y} + {x <> y})
            (Objd : forall x y : Obj, {x = y} + {x <> y})
            (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma sdvurtt_col_eqs_in :
    forall (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)) k ce,
      talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es = ta_ok k ->
      In ce es -> ceq_ctx ce = [] ->
      has_type_type (ceq_lhs ce) <> Some false ->
      exists k0, trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T
                   (ceq_lhs ce) (ceq_rhs ce) = ta_ok k0
                 /\ forall p, In p k0 -> In p k.
  Proof.
    induction es as [|e es IH]; intros k ce Hk Hin Hctx Hne.
    - destruct Hin.
    - simpl in Hk.
      destruct (ceq_ctx e) as [|c cs] eqn:Hc.
      + destruct (has_type_type (ceq_lhs e)) as [[|]|] eqn:Eh.
        * destruct (trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T
                      (ceq_lhs e) (ceq_rhs e)) as [k1|w] eqn:E1;
            [|discriminate].
          destruct (talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es)
            as [r|w] eqn:E2; [|discriminate].
          injection Hk as <-.
          destruct Hin as [<-|Hin].
          -- exists k1. split; [exact E1|].
             intros p Hp. apply in_or_app. left. exact Hp.
          -- destruct (IH r ce eq_refl Hin Hctx Hne) as (k0 & H0 & H1).
             exists k0. split; [exact H0|].
             intros p Hp. apply in_or_app. right. exact (H1 p Hp).
        * destruct Hin as [<-|Hin].
          -- exfalso. apply Hne. exact Eh.
          -- exact (IH k ce Hk Hin Hctx Hne).
        * discriminate.
      + destruct Hin as [<-|Hin].
        * rewrite Hc in Hctx. discriminate.
        * exact (IH k ce Hk Hin Hctx Hne).
  Qed.

  Lemma sdvurtt_trans_eq_in (l r : term V Ty Sym Fk Att Gen Sk Obj) v1 v2 k0 :
    trans_x Fkd Gend T l = ta_ok v1 ->
    trans_x Fkd Gend T r = ta_ok v2 ->
    trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T l r = ta_ok k0 ->
    v1 = v2 \/ In (v1, v2) k0.
  Proof.
    intros Hl Hr H. unfold trans_eq in H. rewrite Hl, Hr in H.
    destruct (talg_term_eqb Vd Tyd Symd Attd Skd Objd v1 v2) eqn:Eb.
    - injection H as <-. left.
      unfold talg_term_eqb in Eb.
      exact (proj1 (Proofs.base_term.term_eqb_correct_proof V Ty Sym
               Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj Vd Tyd Symd
               empty_set_eq_dec empty_set_eq_dec empty_set_eq_dec
               (talg_gen_eq_dec Attd Skd) Objd v1 v2) Eb).
    - injection H as <-. right. left. reflexivity.
  Qed.

End ColEqs.

Lemma sdvurtt_forall2_in {X Y : Type} (R : X -> Y -> Prop) (l : list X)
    (l' : list Y) :
  Forall2 R l l' -> forall x, In x l -> exists y, In y l' /\ R x y.
Proof.
  intros HF. induction HF as [|a b l l' Hab HF IH]; intros x Hx.
  - destruct Hx.
  - destruct Hx as [<-|Hx].
    + exists b. split; [left; reflexivity | exact Hab].
    + destruct (IH x Hx) as (y & Hy & Hr). exists y.
      split; [right; exact Hy | exact Hr].
Qed.

Lemma sdvurtt_step_proof : Proofs.sd_valid_uresp_tymid_iface.sdvur_tm_step_talg.
Proof.
  unfold Proofs.sd_valid_uresp_tymid_iface.sdvur_tm_step_talg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Vd Tyd Symd En1d
    Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test fk_var dv d
    fuel M I o e Hmok Hlits HsI Hiwf Hdec Hsdu Hin ty t1 t2 v1 v2 Hs1 Hs2
    Ht1 Ht2 Hy1 Hy2.
  assert (Hsgt :
    sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M I = sgt_ok (sdu_out_sigma o)).
  { clear - Hsdu. unfold sd_unit in Hsdu.
    destruct (sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend
                Skd Objd dv d fuel M I) as [so|w] eqn:E1; [|discriminate].
    cbv beta iota zeta in Hsdu.
    destruct (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
                (sgt_out_tables so) (sgt_out_talg so)) as [K|w] eqn:E2;
      [|discriminate].
    repeat match type of Hsdu with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsdu as <-. cbn [sdu_out_sigma]. first [reflexivity|exact E1]. }
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I (sdu_out_sigma o)) Hsgt)
    as (Hsp & Hcol & _ & _ & Htalg).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d M I _) Hsp)
    as (_ & _ & _ & HF2).
  destruct (sdvurtt_forall2_in _ _ _ HF2 e Hin) as (q' & Hq' & Hl' & Hr').
  rewrite Ht1 in Hl'. rewrite Ht2 in Hr'.
  injection Hl' as Hl'. injection Hr' as Hr'.
  set (so := sdu_out_sigma o) in *.
  assert (Hce : In (inst_eq_to_col q')
                  (col_eqs (sgt_out_col so))).
  { rewrite Hcol. unfold sigma_collage. cbn [col_eqs]. apply in_map. exact Hq'. }
  unfold talg_of in Htalg.
  destruct (talg_col_eqs Vd Tyd Symd Fk2d Att2d Gend Skd Objd
              (sgt_out_tables so) (col_eqs (sgt_out_col so)))
    as [e1|w] eqn:Ec; [|discriminate].
  destruct (talg_sch_eqs Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd
              (sgt_out_tables so) (sch_eqs (map_dst M)))
    as [e2|w] eqn:Es; [|discriminate].
  injection Htalg as Hta.
  assert (Hv1 := sdvurtt_intoY_trans_x Fk2d Att2d Gend Skd _ _ _ _ Hy1).
  assert (Hv2 := sdvurtt_intoY_trans_x Fk2d Att2d Gend Skd _ _ _ _ Hy2).
  assert (Hne := sdvurtt_htt Fk2d Att2d Gend Skd _ _ _ _ Hy1).
  destruct (sdvurtt_col_eqs_in Vd Tyd Symd Fk2d Att2d Gend Skd Objd
              (sgt_out_tables so) _ e1 (inst_eq_to_col q') Ec Hce
              eq_refl) as (k0 & Hk0 & Hsub).
  { cbn [ceq_lhs inst_eq_to_col]. rewrite <- Hl'. exact Hne. }
  cbn [ceq_lhs ceq_rhs inst_eq_to_col] in Hk0. rewrite <- Hl', <- Hr' in Hk0.
  destruct (sdvurtt_trans_eq_in Vd Tyd Symd Fk2d Att2d Gend Skd Objd
              (sgt_out_tables so) _ _ _ _ _ Hv1 Hv2 Hk0) as [H|H].
  - left. exact H.
  - right. left. rewrite <- Hta. cbn [talg_eqs]. apply in_or_app. left.
    exact (Hsub _ H).
Qed.

Lemma sdvur_tm_step_talg_proof : Proofs.sd_valid_uresp_tymid_iface.sdvur_tm_step_talg.
Proof. exact sdvurtt_step_proof. Qed.

Print Assumptions sdvur_tm_step_talg_proof.
