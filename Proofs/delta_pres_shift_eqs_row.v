(* Helper for Proofs/delta_pres_shift_eqs.v (piece delta-pres-shift-eqs):
   dpse_row on the rows of y(tm)'s tables. Every row xm of YTm, with
   representative the path term p(gen) of entity e, goes under
   dpse_row to a row x of YT of the same entity e whose representative
   is provably equal (in y(t)) to (ks ++ p)(gen). Route as
   Proofs/ytab_nf_compose_b.v yb_main. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_repr.
From CqlCoq Require Spec.delta_pres_shift_eqs Spec.delta_inst Spec.base_instance
  Spec.pi_fk_path_comp Proofs.ytab_nf_compose_b Proofs.delta_inst_valid
  Proofs.base_saturate Proofs.pi_fk_path_comp_want.
Set Warnings "-register-all".

Section DpseRow.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
               (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj).
Variable fuel : nat.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Lemma dpse_row_on_row (S : SCH) (t tm : En) (YT YTm : TAB) (ks : list Fk)
    (xm : nat) (e : En) (rep : TM) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tm = rr_ok YTm ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En_eq_dec
    (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En_eq_dec
    (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm) YTm ->
  fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm ->
  In (xm, (e, rep)) (sat_rows YTm) ->
  exists (p : list Fk) (x : nat) (r : TM),
    rep = fk_path p gen /\
    fk_path_end En_eq_dec Fk_eq_dec S tm p = Some e /\
    sat_repr YTm xm = Some rep /\
    Spec.delta_pres_shift_eqs.dpse_row Fk_eq_dec YT YTm ks xm = Some x /\
    In (x, (e, r)) (sat_rows YT) /\
    pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
      empty_set_eq_dec Obj_eq_dec En_eq_dec
      (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t)
      (fk_path (ks ++ p) gen) r.
Proof.
  intros HT HTm SP SPm Hks Hin.
  destruct (Proofs.ytab_nf_compose_b.yb_path_row V Ty En Sym Fk Att Obj
              Fk_eq_dec En_eq_dec d fuel S tm YTm xm e rep HTm Hin)
    as [p [Hrep Hp]].
  destruct SPm as [NDm _].
  assert (Er : sat_repr YTm xm = Some rep).
  { unfold sat_repr.
    rewrite (Proofs.ytab_nf_compose_b.yb_kl_in _ _ _ NDm Hin). reflexivity. }
  assert (HL : fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ p) = Some e).
  { rewrite (Proofs.ytab_nf_compose_b.yb_fpe_app V Ty En Sym Fk Att Obj
               Fk_eq_dec En_eq_dec), Hks. exact Hp. }
  destruct SP as [_ [_ [Tt _]]].
  destruct (Tt e _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj
                      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Obj_eq_dec En_eq_dec S t (ks ++ p) e HL))
    as [x [r [Hx [Hinr Hpr]]]].
  exists p, x, r.
  split; [exact Hrep|]. split; [exact Hp|]. split; [exact Er|].
  split; [|split; [exact Hinr|exact Hpr]].
  unfold Spec.delta_pres_shift_eqs.dpse_row. rewrite Er, Hrep.
  rewrite Proofs.ytab_nf_compose_b.yb_shift,
    Proofs.ytab_nf_compose_b.yb_nf. exact Hx.
Qed.

End DpseRow.

(* The generators and labelled nulls of Delta's presentation. *)
Lemma dpse_pres_gens_sks
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj)
    (out : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
  = Spec.delta_inst.dl_ok out ->
  Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres out)
    = Spec.delta_inst.dlo_rows out /\
  Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres out) = talg_sks A.
Proof.
  intro H. unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind in H.
  unfold Spec.delta_inst.delta_rows, Spec.delta_inst.dl_bind in H.
  destruct (Spec.delta_inst.dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w];
    [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (concat ls)) as [data|w]; [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  cbn in H.
  destruct (Spec.delta_inst.dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  cbn in H. injection H as <-. split; reflexivity.
Qed.

Lemma dpse_sat_en_row {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (en : En) (x : nat) :
  In x (sat_en En_eq_dec T en) -> exists r, In (x, (en, r)) (sat_rows T).
Proof.
  unfold sat_en. intro H. apply in_map_iff in H. destruct H as [[y r0] [E Hin]].
  cbn in E. subst y. exists r0.
  exact (Proofs.base_saturate.rows_of_in En_eq_dec _ _ _ _ Hin).
Qed.

Section DpseTf.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variable fuel : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation TS := (Spec.base_mapping.map_dst M).

Lemma dpse_tf_some (t tm : En2) (ks : list Fk2)
    (YT YTm : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (YAm : talg V Ty Sym Empty_set Att2 Obj)
    (DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj)
    (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (talg_gen Empty_set Att2) Obj) :
  repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt t = rr_ok YT ->
  repr_tables En2_eq_dec Fk2_eq_dec ud dY fuel TS tt tm = rr_ok YTm ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En2_eq_dec
    (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt t) YT ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud
    empty_set_eq_dec Obj_eq_dec En2_eq_dec
    (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt tm) YTm ->
  talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec ud empty_set_eq_dec Obj_eq_dec TS
    (Spec.base_collage.inst_collage
       (@repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj TS tt tm)) YTm
  = ta_ok YAm ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec ud empty_set_eq_dec Obj_eq_dec M YTm YAm
  = Spec.delta_inst.dl_ok DOm ->
  fk_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some tm ->
  exists h, Spec.delta_pres_shift_eqs.dpse_tf Fk2_eq_dec YT YTm ks
              (Spec.delta_inst.dlo_pres DOm) D = Some h.
Proof.
  intros HT HTm SP SPm HAm HDm Hks.
  assert (Hrow : forall xm en2, In xm (sat_en En2_eq_dec YTm en2) ->
            exists x, Spec.delta_pres_shift_eqs.dpse_row Fk2_eq_dec YT YTm ks xm
                      = Some x).
  { intros xm en2 Hx. destruct (dpse_sat_en_row En2_eq_dec YTm en2 xm Hx) as [r Hr].
    destruct (dpse_row_on_row V Ty En2 Sym Fk2 Att2 Obj V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                TS t tm YT YTm ks xm en2 r HT HTm SP SPm Hks Hr)
      as (p & x & r' & _ & _ & _ & Hx' & _).
    exists x. exact Hx'. }
  destruct (dpse_pres_gens_sks V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec ud
              empty_set_eq_dec Obj_eq_dec M YTm YAm DOm HDm) as [Eg Es].
  unfold Spec.delta_pres_shift_eqs.dpse_tf. rewrite Eg, Es.
  destruct (Proofs.pi_fk_path_comp_want.pfw_omap_some
              (Spec.delta_pres_shift_eqs.dpse_gen_img (Fk1:=Fk1) (Att1:=Att1) Fk2_eq_dec YT YTm ks)
              (Spec.delta_inst.dlo_rows DOm)) as [gs Hgs].
  { intros [[en xm] en'] Hin.
    apply (Proofs.delta_inst_valid.delta_inst_rows_proof V Ty Sym En1 Fk1 Att1
             En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             ud empty_set_eq_dec Obj_eq_dec M YTm YAm DOm _ _ HDm) in Hin.
    destruct Hin as [_ [en2 [x0 [_ [Hx0 Er]]]]].
    injection Er as -> ->.
    destruct (Hrow x0 en2 Hx0) as [x Hx].
    unfold Spec.delta_pres_shift_eqs.dpse_gen_img. cbn [fst]. rewrite Hx.
    eexists; reflexivity. }
  destruct (Proofs.pi_fk_path_comp_want.pfw_omap_some
              (Spec.delta_pres_shift_eqs.dpse_sk_img (En1:=En1) (Fk1:=Fk1) (Att1:=Att1) Fk2_eq_dec YT YTm ks)
              (talg_sks YAm)) as [ss Hss].
  { intros [[e|[xm att]] ty] Hin; [destruct e|].
    rewrite (Proofs.delta_inst_valid.talg_of_sks_eq V_eq_dec Ty_eq_dec En2_eq_dec
               Sym_eq_dec Fk2_eq_dec Att2_eq_dec ud empty_set_eq_dec Obj_eq_dec
               _ _ _ _ HAm) in Hin.
    destruct (Proofs.delta_inst_valid.talg_gens_row En2_eq_dec Att2_eq_dec
                empty_set_eq_dec _ _ _ xm att ty Hin) as [en2 Hx0].
    destruct (Hrow xm en2 Hx0) as [x Hx].
    unfold Spec.delta_pres_shift_eqs.dpse_sk_img. cbn [fst]. rewrite Hx.
    eexists; reflexivity. }
  rewrite Hgs, Hss. eexists; reflexivity.
Qed.

End DpseTf.

Print Assumptions dpse_tf_some.
Print Assumptions dpse_row_on_row.
Print Assumptions dpse_pres_gens_sks.
Print Assumptions dpse_sat_en_row.
