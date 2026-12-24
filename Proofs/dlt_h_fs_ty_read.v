(* dlt-h-fs-ty helper: reading of translated
   attribute terms. A schema term s (only the variable av) substituted
   with a Y-term u that reads as the row x reads as the tables_eval
   value of s at x (rows as inl, type values through delta_embed). *)
From Stdlib Require Import List. Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_saturate
  Spec.base_collage Spec.delta_inst Spec.delta_inst_valid.
From CqlCoq Require Spec.dlt_model Proofs.delta_inst_valid Proofs.base_term.
Set Warnings "-register-all".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Read.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
Variable J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
Variable A : talg V Ty Sym Sk Att2 Obj.
Local Abbreviation TM2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation TMD := (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Variable GE : Gen -> option nat.
Variable SKV : Sk -> option (nat + TMD).
Definition rd_AT (a : Att2) (x : nat) : TMD := t_sk (inr (x, a)).
Local Abbreviation DI := (Spec.dlt_model.dm_interp (sat_fk Fk2_eq_dec J) GE SKV rd_AT).
Local Abbreviation TEV := (tables_eval Fk2_eq_dec Att2_eq_dec Sk_eq_dec J A).
Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Definition rd_goD (E : V -> (nat + TMD)%type) : list TM2 -> option (list TMD) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match DI E u, go us with
                 | Some (inr a), Some r => Some (a :: r)
                 | _, _ => None end
    end.
Lemma rd_DI_sym E f args : DI E (t_sym f args) =
  match rd_goD E args with Some r => Some (inr (t_sym f r)) | None => None end.
Proof. reflexivity. Qed.

Definition rd_goM : list TTM -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list TMD) :=
  fix go ts := match ts with
    | [] => dl_ok []
    | u :: us => dl_bind (EMB u) (fun u' => dl_bind (go us) (fun us' => dl_ok (u' :: us')))
    end.
Lemma rd_EMB_sym f args : EMB (t_sym f args) = dl_bind (rd_goM args) (fun a => dl_ok (t_sym f a)).
Proof. reflexivity. Qed.

Definition rd_goE (x : nat) : list STM -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match TEV u x with
                 | Some (inr v) => match go us with Some vs => Some (v :: vs) | None => None end
                 | _ => None end
    end.
Lemma rd_goE_cons x u us : rd_goE x (u :: us) =
  match TEV u x with
  | Some (inr v) => match rd_goE x us with Some vs => Some (v :: vs) | None => None end
  | _ => None end.
Proof. reflexivity. Qed.

Lemma rd_subst (av : V) (E : V -> (nat + TMD)%type) (u : TM2) (x : nat) :
  DI E u = Some (inl x) ->
  forall s : STM, only_var V_eq_dec av s = true ->
  (forall y, TEV s x = Some (inl y) ->
     DI E (subst1 V_eq_dec av u (col_sch_lift s)) = Some (inl y)) /\
  (forall w R, TEV s x = Some (inr w) -> EMB w = dl_ok R ->
     DI E (subst1 V_eq_dec av u (col_sch_lift s)) = Some (inr R)).
Proof.
  intros Hu s. revert s.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros w Hw. cbn [only_var] in Hw.
    destruct (V_eq_dec w av) as [->|N]; [|discriminate Hw].
    cbn [col_sch_lift subst1]. destruct (V_eq_dec av av) as [_|N]; [|contradiction].
    split.
    + intros y Hy. cbn in Hy. injection Hy as <-. exact Hu.
    + intros w0 R Hw0. cbn in Hw0. discriminate Hw0.
  - intros f args HF Hs. cbn [only_var] in Hs. rewrite forallb_forall in Hs.
    cbn [col_sch_lift subst1]. split.
    + intros y Hy.
      change (TEV (t_sym f args) x) with
        (match rd_goE x args with
         | Some vs => Some (@inr nat TTM (t_sym f vs)) | None => None end) in Hy.
      destruct (rd_goE x args);
        discriminate Hy.
    + intros w R Hw HE.
      change (TEV (t_sym f args) x) with
        (match rd_goE x args with
         | Some vs => Some (@inr nat TTM (t_sym f vs)) | None => None end) in Hw.
      destruct (rd_goE x args)
        as [ws|] eqn:Ew; [|discriminate Hw].
      injection Hw as <-. rewrite rd_EMB_sym in HE.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HE) as [Rs [ERs HE1]].
      cbn in HE1. injection HE1 as <-. rewrite rd_DI_sym.
      enough (G : rd_goD E (map (subst1 V_eq_dec av u) (map col_sch_lift args)) = Some Rs)
        by (rewrite G; reflexivity).
      clear HE. revert ws Rs Ew ERs.
      induction HF as [|a0 args Ha0 HF IH]; intros ws Rs Ew ERs.
      * cbn in Ew. injection Ew as <-. cbn in ERs. injection ERs as <-. reflexivity.
      * rewrite rd_goE_cons in Ew.
        destruct (TEV a0 x) as [[y0|w0]|] eqn:E0; try discriminate Ew.
        destruct (rd_goE x args)
          as [ws'|] eqn:Ew'; [|discriminate Ew].
        injection Ew as <-. cbn [rd_goM] in ERs.
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ ERs) as [R0 [ER0 ERs1]].
        destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ ERs1) as [Rs' [ERs' ERs2]].
        cbn in ERs2. injection ERs2 as <-.
        cbn [map rd_goD].
        rewrite (proj2 (Ha0 (Hs a0 (or_introl eq_refl))) w0 R0 eq_refl ER0).
        fold (rd_goD E).
        rewrite (IH (fun w Hw => Hs w (or_intror Hw)) ws' Rs' eq_refl ERs').
        reflexivity.
  - intros a arg IH Hs. cbn [only_var] in Hs. cbn [col_sch_lift subst1].
    destruct (IH Hs) as [IH1 _]. split.
    + intros y Hy. cbn [tables_eval] in Hy.
      destruct (TEV arg x) as [[y0|w0]|]; try discriminate Hy.
      destruct (talg_att_value Att2_eq_dec Sk_eq_dec A y0 a); discriminate Hy.
    + intros w R Hw HE. cbn [tables_eval] in Hw.
      destruct (TEV arg x) as [[y0|w0]|] eqn:E0; try discriminate Hw.
      cbn [Spec.dlt_model.dm_interp]. rewrite (IH1 y0 eq_refl).
      unfold talg_att_value in Hw.
      destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y0, a)) (talg_sks A));
        [|discriminate Hw].
      cbn in Hw. injection Hw as <-. cbn in HE. injection HE as <-. reflexivity.
  - intros k arg IH Hs. cbn [only_var] in Hs. cbn [col_sch_lift subst1].
    destruct (IH Hs) as [IH1 _]. split.
    + intros y Hy. cbn [tables_eval] in Hy.
      destruct (TEV arg x) as [[y0|w0]|] eqn:E0; try discriminate Hy.
      cbn [Spec.dlt_model.dm_interp]. rewrite (IH1 y0 eq_refl).
      destruct (sat_fk Fk2_eq_dec J k y0); cbn in Hy; [|discriminate Hy].
      injection Hy as <-. reflexivity.
    + intros w R Hw. cbn [tables_eval] in Hw.
      destruct (TEV arg x) as [[y0|w0]|]; try discriminate Hw.
      destruct (sat_fk Fk2_eq_dec J k y0); discriminate Hw.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty _. split.
    + intros y Hy. discriminate Hy.
    + intros w R Hw HE. cbn in Hw. injection Hw as <-. cbn in HE. injection HE as <-.
      reflexivity.
Qed.

Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
Local Abbreviation TX := (trans_x Fk2_eq_dec Gen_eq_dec J).
Local Abbreviation NF := (talg_nf Fk2_eq_dec Gen_eq_dec J).

Definition rd_goX : list TM2 -> ta_run V Ty En2 Sym Fk2 Att2 Gen Sk Obj (list TTM) :=
  fix go ts := match ts with
    | [] => ta_ok []
    | u :: us => match TX u with
                 | ta_stop w => ta_stop w
                 | ta_ok u' => match go us with
                               | ta_stop w => ta_stop w
                               | ta_ok us' => ta_ok (u' :: us') end end
    end.
Lemma rd_TX_sym f args : TX (t_sym f args) =
  match rd_goX args with ta_stop w => ta_stop w | ta_ok a => ta_ok (t_sym f a) end.
Proof. reflexivity. Qed.

(* The same substituted term, through talg_nf and trans_x. *)
Lemma rd_subst_nf (av : V) (u : TM2) (x : nat) :
  NF u = Some x ->
  forall s : STM, only_var V_eq_dec av s = true ->
  (forall y, TEV s x = Some (inl y) ->
     NF (subst1 V_eq_dec av u (col_sch_lift s)) = Some y) /\
  (forall w, TEV s x = Some (inr w) ->
     TX (subst1 V_eq_dec av u (col_sch_lift s)) = ta_ok w).
Proof.
  intros Hu s. revert s.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros w Hw. cbn [only_var] in Hw.
    destruct (V_eq_dec w av) as [->|N]; [|discriminate Hw].
    cbn [col_sch_lift subst1]. destruct (V_eq_dec av av) as [_|N]; [|contradiction].
    split.
    + intros y Hy. cbn in Hy. injection Hy as <-. exact Hu.
    + intros w0 Hw0. cbn in Hw0. discriminate Hw0.
  - intros f args HF Hs. cbn [only_var] in Hs. rewrite forallb_forall in Hs.
    cbn [col_sch_lift subst1].
    change (TEV (t_sym f args) x) with
      (match rd_goE x args with
       | Some vs => Some (@inr nat TTM (t_sym f vs)) | None => None end).
    split.
    + intros y Hy. destruct (rd_goE x args); discriminate Hy.
    + intros w Hw.
      destruct (rd_goE x args) as [ws|] eqn:Ew; [|discriminate Hw].
      injection Hw as <-. rewrite rd_TX_sym.
      enough (G : rd_goX (map (subst1 V_eq_dec av u) (map col_sch_lift args)) = ta_ok ws)
        by (rewrite G; reflexivity).
      revert ws Ew.
      induction HF as [|a0 args Ha0 HF IH]; intros ws Ew.
      * cbn in Ew. injection Ew as <-. reflexivity.
      * rewrite rd_goE_cons in Ew.
        destruct (TEV a0 x) as [[y0|w0]|] eqn:E0; try discriminate Ew.
        destruct (rd_goE x args) as [ws'|] eqn:Ew'; [|discriminate Ew].
        injection Ew as <-.
        cbn [map rd_goX].
        rewrite (proj2 (Ha0 (Hs a0 (or_introl eq_refl))) w0 eq_refl).
        fold rd_goX.
        rewrite (IH (fun w Hw => Hs w (or_intror Hw)) ws' eq_refl).
        reflexivity.
  - intros a arg IH Hs. cbn [only_var] in Hs. cbn [col_sch_lift subst1].
    destruct (IH Hs) as [IH1 _]. split.
    + intros y Hy. cbn [tables_eval] in Hy.
      destruct (TEV arg x) as [[y0|w0]|]; try discriminate Hy.
      destruct (talg_att_value Att2_eq_dec Sk_eq_dec A y0 a); discriminate Hy.
    + intros w Hw. cbn [tables_eval] in Hw.
      destruct (TEV arg x) as [[y0|w0]|] eqn:E0; try discriminate Hw.
      cbn [trans_x]. rewrite (IH1 y0 eq_refl).
      unfold talg_att_value in Hw.
      destruct (talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (y0, a)) (talg_sks A));
        [|discriminate Hw].
      cbn in Hw. injection Hw as <-. reflexivity.
  - intros k arg IH Hs. cbn [only_var] in Hs. cbn [col_sch_lift subst1].
    destruct (IH Hs) as [IH1 _]. split.
    + intros y Hy. cbn [tables_eval] in Hy.
      destruct (TEV arg x) as [[y0|w0]|] eqn:E0; try discriminate Hy.
      cbn [talg_nf]. rewrite (IH1 y0 eq_refl).
      destruct (sat_fk Fk2_eq_dec J k y0); cbn in Hy; [|discriminate Hy].
      injection Hy as <-. reflexivity.
    + intros w Hw. cbn [tables_eval] in Hw.
      destruct (TEV arg x) as [[y0|w0]|]; try discriminate Hw.
      destruct (sat_fk Fk2_eq_dec J k y0); discriminate Hw.
  - intros g. destruct g.
  - intros s0. destruct s0.
  - intros o ty _. split.
    + intros y Hy. discriminate Hy.
    + intros w Hw. cbn in Hw. injection Hw as <-. reflexivity.
Qed.

(* A foreign-key path on a term that reads as a row. *)
Lemma rd_path (E : V -> (nat + TMD)%type) (p : list Fk2) :
  forall (a : TM2) x y, DI E a = Some (inl x) ->
  tables_path Fk2_eq_dec J p x = Some y ->
  DI E (fold_left (fun h k => t_fk k h) p a) = Some (inl y).
Proof.
  induction p as [|k p IH]; intros a x y Ha Hp; cbn [tables_path] in Hp.
  - injection Hp as <-. exact Ha.
  - destruct (sat_fk Fk2_eq_dec J k x) as [w|] eqn:Ew; [|discriminate Hp].
    cbn [fold_left]. apply (IH _ w y); [|exact Hp].
    cbn [Spec.dlt_model.dm_interp]. rewrite Ha. rewrite Ew. reflexivity.
Qed.
End Read.
