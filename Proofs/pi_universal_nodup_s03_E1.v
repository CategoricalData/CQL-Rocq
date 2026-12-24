(* Helper for step s03 (pi-universal-nodup):
   h^b on embedded type-algebra terms is pu_eval of their readback.
   For a type-algebra term y of J (nulls inl s and inr (x, att)):
     tf_apply h^b (delta_embed y) = inl l
       -> delta_reprT JT y = dl_ok w /\ pu_eval o h w = pu_ok (pv_tm l).
   (s03_embA, from the null case s03_sk_pe.)  Used by the att and talg
   cases of s03_E: both sides of those equations are embedded talg terms.
   All Qed. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.delta_inst Spec.base_transform
  Spec.base_talg Spec.base_saturate Proofs.pi_universal
  Proofs.sd_nat_gap_counit_ty Proofs.sd_valid_cresp_talg.
Set Warnings "-register-all,-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section E1.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
                 Gen Sk Obj.

  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen SkJ Att2) Obj).
  Local Abbreviation RUN := (Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation EMB := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation RT := (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 GenJ SkJ Obj JT).
  Local Abbreviation TF := (Spec.base_transform.tf_apply
                              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f).
  Local Abbreviation EV := (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                              GenJ_eq_dec SkJ_eq_dec o h).

  Fixpoint s03e_emb_list (ts : list ttm) : RUN (list tmD) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (EMB u) (fun u' =>
          Spec.delta_inst.dl_bind (s03e_emb_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint s03e_rt_list (ts : list ttm) : RUN (list tmJ) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (RT u) (fun u' =>
          Spec.delta_inst.dl_bind (s03e_rt_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint s03e_tf_list (xs : list tmD) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match TF x with
        | inr e => inr e
        | inl y =>
            match s03e_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Fixpoint s03e_ev_list (ts : list tmJ)
      : Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj (list tmI) :=
    match ts with
    | [] => Spec.pi_universal.pu_ok []
    | u :: us =>
        match EV u with
        | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) =>
            Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value u)
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm u') =>
            match s03e_ev_list us with
            | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
            | Spec.pi_universal.pu_ok us' => Spec.pi_universal.pu_ok (u' :: us')
            end
        end
    end.

  Lemma s03e_emb_sym g (args : list ttm) :
    EMB (t_sym g args) =
    Spec.delta_inst.dl_bind (s03e_emb_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
  Proof.
    cbn [Spec.delta_inst.delta_embed].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma s03e_rt_sym g (args : list ttm) :
    RT (t_sym g args) =
    Spec.delta_inst.dl_bind (s03e_rt_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
  Proof.
    cbn [Spec.delta_inst.delta_reprT].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma s03e_tf_sym g (us : list tmD) :
    TF (t_sym g us) =
    match s03e_tf_list us with
    | inl ys => inl (t_sym g ys)
    | inr e => inr e
    end.
  Proof.
    cbn [Spec.base_transform.tf_apply].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (s03e_tf_list us); [reflexivity|] end;
            induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma s03e_ev_sym g (args : list tmJ) :
    EV (t_sym g args) =
    match s03e_ev_list args with
    | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
    | Spec.pi_universal.pu_ok args' =>
        Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (t_sym g args'))
    end.
  Proof.
    cbn [Spec.pi_universal.pu_eval].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [s03e_ev_list]. rewrite <- IH. reflexivity.
  Qed.

  Definition s03e_PA (y : ttm) : Prop :=
    forall ey l, EMB y = Spec.delta_inst.dl_ok ey -> TF ey = inl l ->
      exists w, RT y = Spec.delta_inst.dl_ok w
        /\ EV w = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm l).

  Lemma s03e_embA_list (args : list ttm) :
    Forall s03e_PA args ->
    forall eys ls, s03e_emb_list args = Spec.delta_inst.dl_ok eys ->
      s03e_tf_list eys = inl ls ->
      exists ws, s03e_rt_list args = Spec.delta_inst.dl_ok ws
        /\ s03e_ev_list ws = Spec.pi_universal.pu_ok ls.
  Proof.
    induction args as [|y args IH]; intros HF eys ls He Ht.
    - cbn in He. injection He as <-. cbn in Ht. injection Ht as <-.
      exists []. split; reflexivity.
    - cbn [s03e_emb_list] in He.
      destruct (EMB y) as [ey|w] eqn:Ey;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      destruct (s03e_emb_list args) as [eys'|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      cbn [s03e_tf_list] in Ht.
      destruct (TF ey) as [l0|e] eqn:El; [|discriminate Ht].
      destruct (s03e_tf_list eys') as [ls'|e] eqn:Els; [|discriminate Ht].
      injection Ht as <-.
      destruct (Forall_inv HF ey l0 Ey El) as (w & Ew & Evw).
      destruct (IH (Forall_inv_tail HF) eys' ls' eq_refl Els) as (ws & Ews & Evs).
      exists (w :: ws). cbn [s03e_rt_list s03e_ev_list]. rewrite Ew.
      cbn [Spec.delta_inst.dl_bind]. rewrite Ews. cbn [Spec.delta_inst.dl_bind].
      split; [reflexivity|]. rewrite Evw, Evs. reflexivity.
  Qed.

  Lemma s03e_embA :
    (forall g u, Spec.base_transform.tf_sk_img
                   (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f g = Some u ->
                 exists w, RT (t_sk g) = Spec.delta_inst.dl_ok w
                   /\ EV w = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm u)) ->
    forall y, s03e_PA y.
  Proof.
    intro Himg.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros x. unfold s03e_PA. intros ey l He _.
      cbn [Spec.delta_inst.delta_embed] in He. discriminate He.
    - intros g args IH. unfold s03e_PA. intros ey l He Ht.
      rewrite s03e_emb_sym in He.
      destruct (s03e_emb_list args) as [eys|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      rewrite s03e_tf_sym in Ht.
      destruct (s03e_tf_list eys) as [ls|e] eqn:Els; [|discriminate Ht].
      injection Ht as <-.
      destruct (s03e_embA_list args IH eys ls Eys Els) as (ws & Ews & Evs).
      exists (t_sym g ws). rewrite s03e_rt_sym, Ews. cbn [Spec.delta_inst.dl_bind].
      split; [reflexivity|]. rewrite s03e_ev_sym, Evs. reflexivity.
    - intros a0. destruct a0.
    - intros k0. destruct k0.
    - intros g0. destruct g0.
    - intros g. unfold s03e_PA. intros ey l He Ht.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (Spec.base_transform.tf_sk_img
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f g)
        as [u|] eqn:Eu; [|discriminate Ht].
      injection Ht as <-. exact (Himg g u Eu).
    - intros ob ty. unfold s03e_PA. intros ey l He Ht.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      cbn [Spec.base_transform.tf_apply] in Ht. injection Ht as <-.
      exists (t_obj ob ty). split; reflexivity.
  Qed.

  (* The null case, from h^b = pu_flat... h. *)
  Lemma s03e_forall2_in {A B : Type} (l1 : list (A * B))
      (l2 : list (A * tmI)) (Q : A -> tmI -> Prop) :
    Forall2 (fun p q => fst q = fst p /\ Q (fst p) (snd q)) l1 l2 ->
    forall a u, In (a, u) l2 -> Q a u.
  Proof.
    induction 1 as [|p q l1' l2' [Hq HQ] _ IH]; intros a u Hin; [destruct Hin|].
    destruct Hin as [E|Hin]; [|exact (IH a u Hin)].
    subst q. cbn [fst snd] in Hq, HQ. rewrite <- Hq in HQ. exact HQ.
  Qed.

  Lemma s03e_sk_pe :
    Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec IP o JT D h = Spec.pi_universal.pu_ok f ->
    forall g u, Spec.base_transform.tf_sk_img
                  (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f g = Some u ->
                exists w, RT (t_sk g) = Spec.delta_inst.dl_ok w
                  /\ EV w = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm u).
  Proof.
    intros Hf g u Hg.
    destruct (Proofs.pi_universal.pu_flat_ok_inv En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h f Hf)
      as (_ & _ & _ & Hs).
    unfold Spec.base_transform.tf_sk_img in Hg.
    apply Proofs.sd_valid_cresp_talg.sdvcrt_assoc_in in Hg.
    pose proof (s03e_forall2_in _ _ (fun y w => Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec
                   GenJ_eq_dec SkJ_eq_dec o h JT y = Spec.pi_universal.pu_ok w) Hs g u Hg) as Hpf.
    cbv beta in Hpf.
    destruct g as [s|[x a]].
    - cbn [Spec.pi_universal.pu_flat_sk] in Hpf.
      exists (t_sk s). split; [reflexivity|].
      cbn [Spec.pi_universal.pu_eval].
      destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h));
        [|discriminate Hpf].
      injection Hpf as ->. reflexivity.
    - cbn [Spec.pi_universal.pu_flat_sk] in Hpf.
      unfold Spec.pi_universal.pu_eval_row in Hpf.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er;
        cbn [Spec.pi_universal.pu_bind] in Hpf; [|discriminate Hpf].
      exists (t_att a r). split.
      + cbn [Spec.delta_inst.delta_reprT]. rewrite Er. reflexivity.
      + cbn [Spec.pi_universal.pu_eval].
        destruct (EV r) as [[rw|tw]|w]; cbn [Spec.pi_universal.pu_bind] in Hpf;
          try discriminate Hpf.
        lazymatch type of Hpf with match ?L with _ => _ end = _ =>
          destruct L as [l|]; [|discriminate Hpf] end.
        lazymatch type of Hpf with match ?L with _ => _ end = _ =>
          destruct L; [|discriminate Hpf] end.
        injection Hpf as ->. reflexivity.
  Qed.

  (* Together: under h^b = f, f on an embedded talg term is pu_eval of
     its readback. *)
  Lemma s03e_emb_eval :
    Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec IP o JT D h = Spec.pi_universal.pu_ok f ->
    forall y ey l, EMB y = Spec.delta_inst.dl_ok ey -> TF ey = inl l ->
      exists w, RT y = Spec.delta_inst.dl_ok w
        /\ EV w = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm l).
  Proof.
    intros Hf y. exact (s03e_embA (s03e_sk_pe Hf) y).
  Qed.
End E1.

Print Assumptions s03e_emb_eval.
