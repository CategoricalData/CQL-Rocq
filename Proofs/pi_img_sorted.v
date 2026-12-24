(* Proofs for piece pi-img-sorted. Statement: Spec/pi_img_sorted.v.

   Proved. pi_img_sorted_proof: pi_img_sorted,
   Print Assumptions: closed under the global context.
   Route: part_inv2/prep_full invert pi_inst at P; cand_inv2 + apply_plan_inv
   with R g v:= forall ty, In (g,ty) (inst_sks D) -> sort_of (PDC IP declared) v
   = inl ty.  Free nulls: nc_sound + pi_values_sorted_proof.  Fixed nulls:
   plan_in + pas_level terms sorted in D (pi_apply_all_sorted_proof) and free of
   t_sk/t_obj (paa_tfc), transported by tfs_transport (Proofs/pi_img_sorted_tf.v)
   with generator images from pi_rows_gens_are_rows_proof + sat_presents.
   Null types are unique in D by pi_apply_all_sorted (1).  Lift to
   pu_th_with... us by pvc_so_mono / pvc_le_pdc2.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_img_sorted.
From CqlCoq Require Spec.base_term Spec.base_decide_sound Spec.base_collage
  Spec.base_instance Spec.base_saturate Spec.base_transform Spec.delta_inst
  Spec.pi_inst Spec.pi_universal Spec.pi_values_sorted Spec.pi_apply_all_sorted
  Spec.delta_null_types.
From CqlCoq Require Proofs.pi_values_sorted Proofs.pi_apply_all_sorted
  Proofs.delta_null_types Proofs.pi_img_sorted_tf Proofs.pi_inst
  Proofs.pi_inst_complete Proofs.pi_values_complete Proofs.pi_values_complete_lemmas
  Proofs.sort_with_check_agree Proofs.base_saturate_correct.

Set Warnings "-register-all,-notation-for-abbreviation".

Section Img.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Notation row := (Spec.delta_inst.delta_row En1).
  Local Notation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Notation tmD := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Notation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation presD := (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row ygen Obj).
  Local Notation PNEW := (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PAA := (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec).
  Local Notation PASL := (Spec.pi_apply_all_sorted.pas_level V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PSORTED := (Spec.pi_apply_all_sorted.pas_sorted V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
  Local Notation PARGS := (Spec.pi_inst.pi_args V Ty Sym En1 Fk1 Att1 Att2 Obj
    Ty_eq_dec En1_eq_dec).
  Local Notation TFC := (@Proofs.pi_img_sorted_tf.tfc V Ty Sym Fk1 Att1 row ygen Obj).
  Local Notation KL := Spec.base_saturate.key_lookup.

  (* pi_new keeps only terms of its second list. *)
  Lemma pnew_sub l ts p : In p (PNEW l ts) -> In p ts.
  Proof.
    revert l. induction ts as [|q ts IH]; intros l H; cbn [Spec.pi_inst.pi_new] in H.
    - destruct H.
    - destruct (Spec.pi_inst.pi_tm_mem V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec
                  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec
                  (fst q) l).
      + right. exact (IH l H).
      + destruct H as [<-|H]; [left; reflexivity|right; exact (IH _ H)].
  Qed.

  Lemma seqb_inl so ty :
    Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty) = true -> so = inl ty.
  Proof.
    destruct so as [x|x]; cbn [Spec.pi_inst.pi_sort_eqb]; [|discriminate].
    destruct (Ty_eq_dec x ty) as [<-|_]; [reflexivity|discriminate].
  Qed.

  (* Every level of the search is sorted, when one step keeps sortedness. *)
  Lemma level_sorted th (D : presD) :
    (forall l, PSORTED th l -> PSORTED th (PAA D l)) ->
    forall k, PSORTED th (PASL D k).
  Proof.
    intros H2 k. induction k as [|k IH].
    - intros p [].
    - cbn [Spec.pi_apply_all_sorted.pas_level]. cbv zeta.
      intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
      + exact (IH p Hp).
      + exact (H2 _ IH p (pnew_sub _ _ _ Hp)).
  Qed.

  (* The argument lists the search builds hold no labelled null. *)
  Lemma args_tfc (l : list (tmD * (Ty + En1))) :
    (forall p, In p l -> TFC (fst p)) ->
    forall tys us, In us (PARGS l tys) -> Forall TFC us.
  Proof.
    intros Hl tys. induction tys as [|ty tys IH]; intros us H; cbn [Spec.pi_inst.pi_args] in H.
    - destruct H as [<-|[]]. constructor.
    - cbv zeta in H. apply in_flat_map in H. destruct H as (p & Hp & H).
      match type of H with context [if ?b then _ else _] => destruct b end; [|destruct H].
      apply in_map_iff in H. destruct H as (r & <- & Hr).
      constructor; [exact (Hl p Hp)|exact (IH r Hr)].
  Qed.

  Lemma paa_tfc (D : presD) l :
    (forall p, In p l -> TFC (fst p)) ->
    forall p, In p (PAA D l) -> TFC (fst p).
  Proof.
    intros Hl p Hp. unfold Spec.pi_inst.pi_apply_all in Hp. cbv zeta in Hp.
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    { apply in_map_iff in Hp. destruct Hp as (q & <- & _). constructor. }
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    { apply in_flat_map in Hp. destruct Hp as ([fk [src dst]] & _ & Hp).
      apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
      match type of Hp with context [if ?b then _ else _] => destruct b end; [|destruct Hp].
      destruct Hp as [<-|[]]. constructor. exact (Hl q Hq). }
    apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    { apply in_flat_map in Hp. destruct Hp as ([at0 [src ty]] & _ & Hp).
      apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
      match type of Hp with context [if ?b then _ else _] => destruct b end; [|destruct Hp].
      destruct Hp as [<-|[]]. constructor. exact (Hl q Hq). }
    { apply in_flat_map in Hp. destruct Hp as ([f [args ty]] & _ & Hp).
      apply in_map_iff in Hp. destruct Hp as (us & <- & Hus).
      constructor. exact (args_tfc l Hl args us Hus). }
  Qed.

  Lemma level_tfc (D : presD) : forall k p, In p (PASL D k) -> TFC (fst p).
  Proof.
    intro k. induction k as [|k IH].
    - intros p [].
    - cbn [Spec.pi_apply_all_sorted.pas_level]. cbv zeta.
      intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
      + exact (IH p Hp).
      + exact (paa_tfc D _ IH p (pnew_sub _ _ _ Hp)).
  Qed.

  Lemma pnum_in {A : Type} (l : list A) n i v :
    In (i, v) (Spec.pi_inst.pi_number n l) -> In v l.
  Proof.
    revert n. induction l as [|x l IH]; intros n H; cbn [Spec.pi_inst.pi_number] in H.
    - destruct H.
    - destruct H as [E|H]; [injection E as _ <-; left; reflexivity|right; exact (IH _ H)].
  Qed.

  (* Soundness of pi_null_choices: each chosen value is listed at the
     null's type. *)
  Lemma nc_sound t (D : presD) vs fs ncs :
    Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Ty_eq_dec Att2_eq_dec t D vs fs = Spec.pi_inst.pi_ok ncs ->
    forall ch, In ch ncs -> forall g iv, In (g, iv) ch ->
      exists ty l, KL (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                     (Spec.base_instance.inst_sks D) = Some ty
                /\ KL Ty_eq_dec ty vs = Some l /\ In (snd iv) l.
  Proof.
    revert ncs. induction fs as [|g0 fs IH]; intros ncs H ch Hch g iv Hin;
      cbn [Spec.pi_inst.pi_null_choices] in H.
    - injection H as <-. destruct Hch as [<-|[]]. destruct Hin.
    - destruct (KL (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g0
                  (Spec.base_instance.inst_sks D)) as [ty0|] eqn:Ek; [|discriminate H].
      destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (rest & Hr & H2). cbv beta in H2.
      injection H2 as <-.
      unfold Spec.pi_inst.pi_vals_get in Hl.
      destruct (KL Ty_eq_dec ty0 vs) as [l0|] eqn:El; [|discriminate Hl].
      injection Hl as <-.
      apply in_flat_map in Hch. destruct Hch as (iv0 & Hiv0 & Hch).
      apply in_map_iff in Hch. destruct Hch as (c & <- & Hc).
      destruct Hin as [E|Hin].
      + injection E as <- <-. exists ty0, l0. split; [exact Ek|]. split; [exact El|].
        destruct iv0 as [i v]. exact (pnum_in l0 0 i v Hiv0).
      + exact (IH rest Hr c Hc g iv Hin).
  Qed.

  Lemma free_in (pl : list (ygen * option tmD)) g :
    In (g, None) pl -> Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl <> [].
  Proof.
    intros H E. unfold Spec.pi_inst.pi_free in E.
    assert (Hg : In g (map fst (filter (fun p : ygen * option tmD =>
                   match snd p with None => true | Some _ => false end) pl))).
    { apply in_map_iff. exists (g, None). split; [reflexivity|].
      apply filter_In. split; [exact H|reflexivity]. }
    rewrite E in Hg. destruct Hg.
  Qed.

  Local Notation SO th t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] t).
  Local Notation TH := Spec.base_saturate_correct.col_theory.
  Local Notation PDC := Spec.pi_inst.pi_dec_collage.

  Lemma main dI dY fuel size M IP o P a g ty :
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In a (Spec.pi_inst.pp_elems P) ->
    In (g, ty)
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) ->
    exists w : tmI,
      Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (Spec.pi_inst.pe_tf a) g = Some w
      /\ (forall us : list tmI,
            SO (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP
                 (Spec.pi_inst.po_declared o) us) w
            = Some (inl ty)).
  Proof.
    intros HdR Hsch Hpi HP Ha Hg.
    pose proof Hpi as Hpi0.
    destruct (Proofs.pi_inst_complete.part_inv2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec cls_enum
                En2_eq_dec Fk2_eq_dec dI dY fuel size M IP o Hpi) as (IT & HSat & HPs).
    destruct (HPs P HP) as (t & YT & DO & pl & vs & ncs & Hprep & HD & Ht & Hpl & Hfree
      & Hncs & Helems).
    destruct (Proofs.pi_inst_complete.prep_full V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                Att2_eq_dec Obj_eq_dec En2_eq_dec Fk2_eq_dec dY fuel size M t YT DO pl Hprep)
      as (YA & E1 & E2 & E3 & Hplan).
    (* the generator images of a: rows of I, with their entity sort *)
    assert (HPr : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT).
    { pose proof HSat as HS'.
      unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
      destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                  (Spec.base_collage.inst_collage IP)) as [Zs|w] eqn:HZ;
        [|cbn in HS'; discriminate HS'].
      destruct (dI fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
      pose proof (HdR fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
      rewrite Proofs.pi_values_complete.pvc_declare_nil in HA.
      exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En1_eq_dec dI fuel IP Zs q IT HZ Hq HA HSat). }
    destruct HPr as (HN & HR & _).
    assert (HGI : forall r en,
      In (r, en) (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DO)) ->
      exists u, Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pe_tf a) r = Some u
        /\ SO (TH (Spec.base_collage.inst_collage IP)) u = Some (inr en)).
    { intros r en Hr. rewrite <- HD in Hr.
      destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P a r en
                  HSat Hpi0 HP Ha Hr) as (i & u & _ & Hi & Hu & Hti).
      exists u. split; [exact Hti|].
      destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                  En1_eq_dec IT i en Hi) as (r0 & Hr0).
      unfold Spec.base_saturate.sat_repr in Hu.
      rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hr0) in Hu.
      injection Hu as <-. exact (HR i en r0 Hr0). }
    rewrite HD in Hg.
    set (D := Spec.delta_inst.dlo_pres DO) in *.
    assert (HschD : Spec.base_instance.inst_sch D = Spec.base_mapping.map_src M)
      by exact (proj1 (Proofs.delta_null_types.dnt_delta_out _ _ _ _ _ _ _ _ _ _ _ _
                         _ _ _ _ E3)).
    pose proof (Proofs.pi_apply_all_sorted.pi_apply_all_sorted_proof V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO E1 E2 E3) as PAS.
    cbv zeta in PAS. destruct PAS as (PA1 & PA2 & _).
    (* the type of a null of D is unique *)
    assert (Huniq : forall g0 ty1 ty2, In (g0, ty1) (Spec.base_instance.inst_sks D) ->
              In (g0, ty2) (Spec.base_instance.inst_sks D) -> ty1 = ty2).
    { intros g0 ty1 ty2 H1 H2. pose proof (PA1 g0 ty1 H1) as F1.
      rewrite (PA1 g0 ty2 H2) in F1. injection F1 as ->. reflexivity. }
    (* the row a *)
    destruct (Proofs.pi_inst.elems_inv Helems a Ha) as (asg & ch & T & Hin & Hcand & _ & Ea).
    subst a.
    destruct (Proofs.pi_inst_complete.cand_inv2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hcand) as (gens & sks & Hgens & Hap & ET).
    subst T.
    apply in_flat_map in Hin. destruct Hin as (asg' & _ & Hin).
    apply in_map_iff in Hin. destruct Hin as (ch' & Ech & Hch).
    injection Ech as _ ->.
    (* the two symbol tables *)
    set (syms1 := Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage D)).
    set (syms2 := Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage IP)).
    assert (Hsym : forall f,
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 row ygen Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
        (Spec.base_term.h_sym Ty Sym Fk1 Att1 row ygen Obj f) syms1
      = Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (Spec.base_term.h_sym Ty Sym Fk1 Att1 Gen Sk Obj f) syms2).
    { intro f. unfold syms1, syms2.
      rewrite (Proofs.sort_with_check_agree.swc_lk_sym _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage D) f).
      rewrite (Proofs.sort_with_check_agree.swc_lk_sym _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage IP) f).
      cbn [Spec.base_collage.inst_collage Spec.base_collage.sch_collage
           Spec.base_collage.col_sig].
      rewrite HschD, Hsch. reflexivity. }
    assert (Hatt : forall f,
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 row ygen Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
        (Spec.base_term.h_att Ty Sym Fk1 Att1 row ygen Obj f) syms1
      = Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (Spec.base_term.h_att Ty Sym Fk1 Att1 Gen Sk Obj f) syms2).
    { intro f. unfold syms1, syms2.
      rewrite (Proofs.sort_with_check_agree.swc_lk_att _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage D) f).
      rewrite (Proofs.sort_with_check_agree.swc_lk_att _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage IP) f).
      cbn [Spec.base_collage.inst_collage Spec.base_collage.sch_collage
           Spec.base_collage.col_atts].
      rewrite HschD, Hsch. reflexivity. }
    assert (Hfk : forall f,
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 row ygen Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
        (Spec.base_term.h_fk Ty Sym Fk1 Att1 row ygen Obj f) syms1
      = Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        (Spec.base_term.h_fk Ty Sym Fk1 Att1 Gen Sk Obj f) syms2).
    { intro f. unfold syms1, syms2.
      rewrite (Proofs.sort_with_check_agree.swc_lk_fk _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage D) f).
      rewrite (Proofs.sort_with_check_agree.swc_lk_fk _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage IP) f).
      cbn [Spec.base_collage.inst_collage Spec.base_collage.sch_collage
           Spec.base_collage.col_fks].
      rewrite HschD, Hsch. reflexivity. }
    assert (Hgen : forall acc' r s,
      Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1 row ygen Obj Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
        (Spec.base_term.h_gen Ty Sym Fk1 Att1 row ygen Obj r) syms1 = Some ([], s) ->
      exists w, Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.base_transform.Build_transform D IP gens acc') r = Some w
        /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec syms2 [] w = Some s).
    { intros acc' r s E. unfold syms1 in E.
      rewrite (Proofs.sort_with_check_agree.swc_lk_gen _ _ _ _ _ _ _
                 (Spec.base_collage.inst_collage D) r) in E.
      cbn [Spec.base_collage.inst_collage Spec.base_collage.sch_collage
           Spec.base_collage.col_gens app] in E.
      destruct (Spec.base_term_type.assoc_lookup (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) r
                  (Spec.base_instance.inst_gens D)) as [en|] eqn:Ea;
        cbn [option_map] in E; [|discriminate E].
      injection E as <-.
      destruct (HGI r en (Proofs.pi_inst_complete.al_in _ _ _ _ Ea)) as (u & Hu & Hsu).
      exists u. split.
      - unfold Spec.base_transform.tf_gen_img in Hu |- *. cbn [Spec.pi_inst.pe_tf
          Spec.base_transform.tf_gens] in Hu |- *. exact Hu.
      - exact Hsu. }
    (* the invariant of the null images *)
    set (R := fun (g0 : ygen) (v : tmI) => forall ty0,
                In (g0, ty0) (Spec.base_instance.inst_sks D) ->
                SO (TH (PDC IP (Spec.pi_inst.po_declared o))) v = Some (inl ty0)).
    destruct (Proofs.pi_inst_complete.apply_plan_inv _ _ _ _ _ _ _ _ _ _ _ _ _
                En1_eq_dec Att2_eq_dec t D IP gens ch R pl [] sks Hap) as [Hall Hkeys].
    - intros ? ? [].
    - intros g0 iv Hin Hk ty0 Hty0.
      pose proof (Hfree (free_in pl g0 Hin)) as Hvs.
      apply Proofs.pi_inst_complete.kl_in in Hk.
      destruct (nc_sound t D vs _ ncs Hncs ch Hch g0 iv Hk) as (ty1 & l & Hk1 & Hl & Hv).
      rewrite (Huniq g0 ty0 ty1 Hty0 (Proofs.pi_inst_complete.kl_in _ _ _ _ Hk1)).
      exact (Proofs.pi_values_sorted.pi_values_sorted_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
               Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
               En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty1 l (snd iv)
               HdR Hpi0 Hvs Hl Hv).
    - intros g0 u acc' v Hin _ Hv ty0 Hty0.
      destruct (Proofs.pi_inst_complete.plan_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ Hplan Hin) as (ty1 & Hty1 & Hs).
      destruct (Hs u eq_refl) as (k & so & Hnew & Hseq & _).
      apply seqb_inl in Hseq. subst so.
      pose proof (pnew_sub _ _ _ Hnew) as Hpaa.
      pose proof (PA2 _ (level_sorted _ D PA2 k) _ Hpaa) as Hsort. cbn [fst snd] in Hsort.
      pose proof (paa_tfc D _ (level_tfc D k) _ Hpaa) as Htfc. cbn [fst] in Htfc.
      destruct (Proofs.pi_img_sorted_tf.tfs_transport V_eq_dec Ty_eq_dec En1_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  (Spec.base_transform.Build_transform D IP gens acc') syms1 syms2
                  Hsym Hatt Hfk (Hgen acc') u Htfc (inl ty1) Hsort) as (w & Ew & Hw).
      rewrite Ew in Hv. injection Hv as <-.
      rewrite (Huniq g0 ty0 ty1 Hty0 Hty1).
      exact (Proofs.pi_values_complete_lemmas.pvc_so_mono _ _ _ _ _ _ _ _ _
               (TH (Spec.base_collage.inst_collage IP)) _
               (Proofs.pi_values_complete_lemmas.pvc_col_le_th _ _ _ _ _ _ _ _ _
                  (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP _)) [] w _ Hw).
    - (* the image of g *)
      pose proof (Proofs.pi_inst_complete.plan_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ _ Hplan) as Hpk.
      assert (Hgk : In g (map fst sks)).
      { rewrite Hkeys. cbn [map app]. rewrite Hpk. apply in_map_iff.
        exists (g, ty). split; [reflexivity|exact Hg]. }
      apply in_map_iff in Hgk. destruct Hgk as ([g1 v] & Eg & Hgv). cbn [fst] in Eg. subst g1.
      destruct (Proofs.pi_inst_complete.in_maps (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                  g sks v Hgv) as (v' & Ev' & _).
      exists v'. split.
      + unfold Spec.base_transform.tf_sk_img. cbn [Spec.pi_inst.pe_tf
          Spec.base_transform.tf_sks]. exact Ev'.
      + intro us.
        pose proof (Hall g v' (Proofs.pi_inst_complete.al_in _ _ _ _ Ev') ty Hg) as H0.
        unfold Spec.pi_universal.pu_th_with.
        exact (Proofs.pi_values_complete_lemmas.pvc_so_mono _ _ _ _ _ _ _ _ _ _ _
                 (Proofs.pi_values_complete_lemmas.pvc_col_le_th _ _ _ _ _ _ _ _ _
                    (Proofs.pi_values_complete_lemmas.pvc_le_pdc2 IP _ _
                       (Proofs.pi_inst_complete.incl_appl _ _))) [] v' _ H0).
  Qed.
End Img.

Theorem pi_img_sorted_proof : pi_img_sorted.
Proof.
  unfold pi_img_sorted. intros. eapply main; eassumption.
Qed.

Print Assumptions pi_img_sorted_proof.
