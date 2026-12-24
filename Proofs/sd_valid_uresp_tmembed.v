(* Piece sd-valid: the EMBED step of
   Proofs.sd_valid_uresp_tymid_iface.  No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.sd_valid_uresp_tymid_iface Proofs.base_term.

Lemma sdvurte_embed_conv
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  (y : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj) :
  forall y',
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj y
      = Spec.delta_inst.dl_ok y' ->
    y' = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj y.
Proof.
  revert y.
  refine (fun y => Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
            Empty_set (Spec.base_talg.talg_gen Sk Att2) Obj
            (fun y => forall y',
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj y
      = Spec.delta_inst.dl_ok y' ->
    y' = Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj y)
            _ _ _ _ _ _ _ y).
  - intros x y' H. cbn in H. discriminate.
  - intros f args HF. induction HF as [|u us Hu HF IH].
    + intros y' H. cbn in H. injection H as <-. reflexivity.
    + intros y' H. cbn in H.
      destruct (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen Sk Obj u) as [u'|w] eqn:Eu; [|discriminate].
      cbn in H, IH.
      destruct ((fix go (ts : list (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj))
                  : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                      Gen Sk Obj (list (Spec.base_term.term V Ty Sym Fk1 Att1
                        (Spec.delta_inst.delta_row En1)
                        (Spec.base_talg.talg_gen Sk Att2) Obj)) :=
                  match ts with
                  | [] => Spec.delta_inst.dl_ok []
                  | u0 :: us0 =>
                      Spec.delta_inst.dl_bind
                        (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                           Gen Sk Obj u0)
                        (fun u' => Spec.delta_inst.dl_bind (go us0)
                           (fun us' => Spec.delta_inst.dl_ok (u' :: us')))
                  end) us) as [l|w] eqn:Eg; [|discriminate].
      cbn in H. injection H as <-.
      specialize (Hu u' eq_refl).
      rewrite Hu.
      specialize (IH (Spec.base_term.t_sym f l)).
      cbn in IH.
      specialize (IH eq_refl).
      cbn. injection IH as ->. reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s y' H. cbn in H. injection H as <-. reflexivity.
  - intros o ty y' H. cbn in H. injection H as <-. reflexivity.
Qed.

Lemma sdvurte_bind_inv
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type)
  (r : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
  (f : A -> Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
  (b : B) :
  Spec.delta_inst.dl_bind r f = Spec.delta_inst.dl_ok b ->
  exists a, r = Spec.delta_inst.dl_ok a /\ f a = Spec.delta_inst.dl_ok b.
Proof.
  destruct r as [a|w]; cbn; intros H; [exists a; split; [reflexivity|exact H]|discriminate].
Qed.

Lemma sdvurte_dlmap_in
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type)
  (f : A -> Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
  (l : list A) (bs : list B) :
  Spec.delta_inst.dl_map f l = Spec.delta_inst.dl_ok bs ->
  forall x, In x l -> exists y, In y bs /\ f x = Spec.delta_inst.dl_ok y.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H x Hx; [destruct Hx|].
  cbn in H.
  destruct (f a) as [b|w] eqn:Ef; [|discriminate].
  destruct (Spec.delta_inst.dl_map f l) as [bs'|w] eqn:Em; [|discriminate].
  injection H as <-.
  destruct Hx as [<-|Hx].
  - exists b. split; [left; reflexivity|exact Ef].
  - destruct (IH bs' eq_refl x Hx) as (y & Hy & Ey).
    exists y. split; [right; exact Hy|exact Ey].
Qed.

Lemma sdvurte_inst_talg
  (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (En1d : forall x y : En1, {x = y} + {x <> y})
  (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
  (Att1d : forall x y : Att1, {x = y} + {x <> y})
  (En2d : forall x y : En2, {x = y} + {x <> y})
  (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
  (Att2d : forall x y : Att2, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
  (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M J A
    = Spec.delta_inst.dl_ok K ->
  forall a b, In (a, b) (Spec.base_talg.talg_eqs A) ->
  exists a' b',
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj a
      = Spec.delta_inst.dl_ok a' /\
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj b
      = Spec.delta_inst.dl_ok b' /\
    forall q, In q (Spec.delta_inst.delta_eq_if V Ty Sym En1 Fk1 Att1 Att2 Sk Obj
                      Vd Tyd Symd En1d Fk1d Att1d Att2d Skd Objd a' b') ->
      In q (Spec.base_instance.inst_eqs (Spec.delta_inst.dlo_pres K)).
Proof.
  intros H a b Hab.
  unfold Spec.delta_inst.delta_inst in H.
  apply sdvurte_bind_inv in H as (rows & E1 & H). cbv beta zeta in H.
  apply sdvurte_bind_inv in H as (data & E2 & H). cbv beta zeta in H.
  apply sdvurte_bind_inv in H as (tq & E3 & H). cbv beta zeta in H.
  apply sdvurte_bind_inv in H as (sq & E4 & H). cbv beta zeta in H.
  injection H as HK.
  destruct (sdvurte_dlmap_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3 (a, b) Hab)
    as (y & Hy & Ey).
  cbn [fst snd] in Ey.
  apply sdvurte_bind_inv in Ey as (a' & Ea & Ey).
  apply sdvurte_bind_inv in Ey as (b' & Eb & Ey).
  injection Ey as Ey'.
  exists a', b'. split; [exact Ea|]. split; [exact Eb|].
  intros q Hq. subst K. cbn [Spec.delta_inst.dlo_pres Spec.base_instance.inst_eqs].
  apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
  apply in_concat. exists y. split; [exact Hy|rewrite <- Ey'; exact Hq].
Qed.

Lemma sdvur_tm_step_embed_proof : Proofs.sd_valid_uresp_tymid_iface.sdvur_tm_step_embed.
Proof.
  unfold Proofs.sd_valid_uresp_tymid_iface.sdvur_tm_step_embed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I o e
    Hmok Hresp HsI Hiwf Hdec Hsdu He a b Hab.
  assert (Hdi : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend
                  Skd Objd M
                  (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma o))
                  (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma o))
                = Spec.delta_inst.dl_ok (Spec.sd_unit.sdu_out_delta o)).
  { clear - Hsdu. unfold Spec.sd_unit.sd_unit in Hsdu.
    destruct (Spec.sigma_tables.sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d
                Fk2d Att2d Gend Skd Objd dv d fuel M I) as [so|w] eqn:E1;
      [|discriminate].
    cbv beta iota zeta in Hsdu.
    destruct (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend
                Skd Objd M (Spec.sigma_tables.sgt_out_tables so)
                (Spec.sigma_tables.sgt_out_talg so)) as [K|w] eqn:E2;
      [|discriminate].
    repeat match type of Hsdu with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsdu as <-. cbn [Spec.sd_unit.sdu_out_sigma Spec.sd_unit.sdu_out_delta].
    exact E2. }
  destruct (sdvurte_inst_talg V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M _ _ _
              Hdi a b Hab) as (a' & b' & Ea & Eb & Hq).
  pose proof (sdvurte_embed_conv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                a a' Ea) as Ca.
  pose proof (sdvurte_embed_conv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                b b' Eb) as Cb.
  unfold Spec.delta_inst.delta_eq_if in Hq.
  destruct (Spec.delta_inst.delta_term_eqb V Ty Sym En1 Fk1 Att1 Att2 Sk Obj
              Vd Tyd Symd En1d Fk1d Att1d Att2d Skd Objd a' b') eqn:Eq.
  - left. rewrite <- Ca, <- Cb.
    unfold Spec.delta_inst.delta_term_eqb in Eq.
    exact (proj1 (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ a' b') Eq).
  - right. exists (Spec.base_instance.Build_inst_eq a' b').
    split; [apply Hq; left; reflexivity|].
    cbn. split; [exact Ca|exact Cb].
Qed.

Print Assumptions sdvur_tm_step_embed_proof.
