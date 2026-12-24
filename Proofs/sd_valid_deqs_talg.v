(* Piece sd-valid: the TYPE-ALGEBRA case of the
   delta equations sortedness (Proofs/sd_valid_delta_eqs_sorted.v, sdes_cls,
   third branch).

   Proved here (Section Transport, closed):
   1. sdtt_sym_eq: delta_embed on a t_sym term is the list walk sdtt_go.
   2. sdtt_list: the list walk keeps the sorts of its elements.
   3. sdes_transport_main: a ground term t of the type algebra with a sort
      over the declarations D1 (the pi_types_decls shape) keeps that sort
      under delta_embed, into the declarations D2 of delta's output
      presentation, when D1 and D2 have the same signature, classes and
      labelled nulls.
   Section Talg proves sdt_ty_of_tx, sdt_ty (both sides of a
   talg equation have one s_ty sort over pi_types_decls (map_dst M)), and
   sdes_talg_case (CLOSED). Section hypotheses of sdes_talg_case: HS
   (saturate... (map_dst M) (inst_collage JP) = run_ok JT), HA (talg_of... =
   ta_ok A), HD (delta_inst... M JT A = dl_ok out), Hsch (inst_sch JP =
   map_dst M), Hiwf (inst_wf java_tys obj_test JP), Hwfd (sch_wf of map_dst M,
   conjunct 2 of sdv_mapping_ok), Hts (sch_ts (map_src M) = sch_ts (map_dst M),
   conjunct 3), plus decidability variables. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_instance Spec.base_instance_check Spec.base_talg Spec.base_schema
  Spec.delta_inst.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.talg_nf_sorts
  Proofs.delta_pres_obs_eqs.
From CqlCoq Require Import Spec.base_decide Spec.base_collage Spec.base_saturate
  Spec.base_typeside Spec.base_mapping Spec.base_schema_check Spec.pi_types.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Transport.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  (* D1: the declarations of the type algebra (Spec.pi_types.pi_types_decls
     shape); D2: the declarations of delta's output presentation. *)
  Variable D1 : Spec.base_term_type.term_decls Ty Empty_set Sym Empty_set Empty_set
                  Empty_set (Spec.base_talg.talg_gen Sk Att2) Cls.
  Variable D2 : Spec.base_term_type.term_decls Ty En1 Sym Fk1 Att1
                  (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Cls.
  Hypothesis H_sig : Spec.base_term_type.td_sig D2 = Spec.base_term_type.td_sig D1.
  Hypothesis H_java : Spec.base_term_type.td_java_tys D2 = Spec.base_term_type.td_java_tys D1.
  Hypothesis H_sks : Spec.base_term_type.td_sks D2 = Spec.base_term_type.td_sks D1.

  Local Abbreviation TT := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation TM2 := (Spec.base_term.term V Ty Sym Fk1 Att1
                          (Spec.delta_inst.delta_row En1)
                          (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation EMB := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1
                           En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation RUN := (Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1
                           En2 Fk2 Att2 Gen Sk Obj).

  (* The list walk of delta_embed's t_sym case, as its own function. *)
  Fixpoint sdtt_go (ts : list TT) : RUN (list TM2) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (EMB u) (fun u' =>
          Spec.delta_inst.dl_bind (sdtt_go us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Lemma sdtt_sym_eq (f : Sym) (ts : list TT) :
    EMB (Spec.base_term.t_sym f ts)
    = Spec.delta_inst.dl_bind (sdtt_go ts) (fun args' =>
        Spec.delta_inst.dl_ok (Spec.base_term.t_sym f args')).
  Proof. reflexivity. Qed.

  (* The element statement: a sort of the talg term survives the embedding. *)
  Definition sdtt_elt (u : TT) : Prop :=
    forall (ty : Ty) el, Spec.base_term_type.has_sort obj_test D1 [] [] u (s_ty ty) ->
      EMB u = Spec.delta_inst.dl_ok el ->
      Spec.base_term_type.has_sort obj_test D2 [] [] el (s_ty ty).

  (* The list case. *)
  Lemma sdtt_list (ts : list TT) :
    Forall sdtt_elt ts ->
    forall dom, Forall2 (fun u d => Spec.base_term_type.has_sort obj_test D1 [] [] u (s_ty d))
                  ts dom ->
    forall args', sdtt_go ts = Spec.delta_inst.dl_ok args' ->
    Forall2 (fun u d => Spec.base_term_type.has_sort obj_test D2 [] [] u (s_ty d))
      args' dom.
  Proof.
    induction ts as [|u us IH]; intros HQ dom HF args' Hg.
    - inversion HF; subst. cbn in Hg. injection Hg as <-. constructor.
    - inversion HQ as [|? ? Hu HQs]; subst.
      inversion HF as [|? d ? dom' Hud HFs]; subst.
      cbn [sdtt_go] in Hg.
      destruct (EMB u) as [eu|w] eqn:Eu; cbn in Hg; [|discriminate Hg].
      destruct (sdtt_go us) as [eus|w] eqn:Eus; cbn in Hg; [|discriminate Hg].
      injection Hg as <-.
      constructor.
      + exact (Hu d eu Hud Eu).
      + exact (IH HQs dom' HFs eus eq_refl).
  Qed.

  (* The main statement, by induction on the term. *)
  Lemma sdes_transport_main (t : TT) :
    sdtt_elt t.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
      (Spec.base_talg.talg_gen Sk Att2) Obj
      (fun t => sdtt_elt t) _ _ _ _ _ _ _ t).
    - (* variable: no variables in D1 *)
      intros x ty el H _.
      inversion H; subst.
      all: first [ discriminate
                 | match goal with
                   | [ Hm : Spec.base_term_type.maps_to _ _ _ |- _ ] =>
                       destruct Hm as (l1 & l2 & E & _); destruct l1; cbn in E; discriminate E
                   end ].
    - (* symbol *)
      intros f args IH ty el H He.
      inversion H; subst.
      rewrite sdtt_sym_eq in He.
      destruct (sdtt_go args) as [args'|w] eqn:Eg; cbn in He; [|discriminate He].
      injection He as <-.
      eapply Spec.base_term_type.hs_sym.
      + rewrite H_sig. eassumption.
      + exact (sdtt_list args IH _ ltac:(eassumption) args' Eg).
      + unfold Spec.base_term_type.sort_declared in *. cbn in *.
        rewrite H_sig. assumption.
    - (* attribute: Empty_set *)
      intros a arg _ ty el _ _. destruct a.
    - (* foreign key: Empty_set *)
      intros k arg _ ty el _ _. destruct k.
    - (* generator: Empty_set *)
      intros g ty el _ _. destruct g.
    - (* labelled null *)
      intros sk ty el H He.
      inversion H; subst.
      cbn [EMB Spec.delta_inst.delta_embed] in He.
      injection He as <-.
      eapply Spec.base_term_type.hs_sk.
      + rewrite H_sks. eassumption.
      + unfold Spec.base_term_type.sort_declared in *. cbn in *.
        rewrite H_sig. assumption.
    - (* object *)
      intros o ty' ty el H He.
      inversion H; subst.
      cbn [EMB Spec.delta_inst.delta_embed] in He.
      injection He as <-.
      eapply Spec.base_term_type.hs_obj.
      + rewrite H_java. eassumption.
      + eassumption.
      + unfold Spec.base_term_type.sort_declared in *. cbn in *.
        rewrite H_sig. assumption.
  Qed.

End Transport.


(* ------------------------------------------------------------------ *)
(* Part 2: the type-algebra case.                                      *)
(* ------------------------------------------------------------------ *)

(* A ground term that trans_x reads into the type algebra has a type
   sort (entity-sorted ground terms are generators or foreign keys, which
   trans_x refuses). *)
Lemma sdt_ty_of_tx {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) srt a :
  Spec.base_term_type.has_sort obj_test D [] [] t srt ->
  trans_x Fk_eq_dec Gen_eq_dec T t = ta_ok a ->
  exists ty, srt = s_ty ty.
Proof.
  intros H E.
  destruct t as [y|f args|at0 arg|k arg|g|s0|o ty]; cbn in E;
    try discriminate E.
  - inversion H; subst;
      first [ eexists; reflexivity
            | exfalso; eapply Proofs.talg_nf_sorts.tns_maps_nil; eassumption ].
  - inversion H; subst. eexists; reflexivity.
  - inversion H; subst. eexists; reflexivity.
  - inversion H; subst. eexists; reflexivity.
  - inversion H; subst. eexists; reflexivity.
Qed.

Section Talg.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable dd : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj.
  Variable out : delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj.
  Hypothesis HS : saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel
                    (Spec.base_mapping.map_dst M) (inst_collage JP) = run_ok JT.
  Hypothesis HA : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                    (Spec.base_mapping.map_dst M) (inst_collage JP) JT = ta_ok A.
  Hypothesis HD : delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M JT A
       = dl_ok out.
  Hypothesis Hsch : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M.
  Hypothesis Hiwf : Spec.base_instance_check.inst_wf java_tys obj_test JP.
  Hypothesis Hwfd : Spec.base_schema_check.sch_wf java_tys obj_test
                      (Spec.base_mapping.map_dst M).
  Hypothesis Hts : Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
                   = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M).

  Local Abbreviation EMB := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation PDd := (pi_types_decls
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) java_tys A).

  (* Both sides of a talg equation have the same type over the declarations
     of the type algebra. *)
  Lemma sdt_ty a b :
    In (a, b) (Spec.base_talg.talg_eqs A) ->
    exists ty, Spec.base_term_type.has_sort obj_test PDd [] [] a (s_ty ty)
            /\ Spec.base_term_type.has_sort obj_test PDd [] [] b (s_ty ty).
  Proof.
    intro Hin. pose proof HA as H. unfold talg_of in H.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ JT (col_eqs (inst_collage JP))) as [e1|w] eqn:E1;
      [|discriminate].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ JT (sch_eqs (Spec.base_mapping.map_dst M)))
      as [e2|w] eqn:E2; [|discriminate].
    injection H as H. rewrite <- H in Hin. cbn [talg_eqs] in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - destruct (Proofs.delta_pres_obs_eqs.dpo_col_eqs_in _ _ _ _ _ _ _ _ JT _ _ _ E1 Hin)
        as (ce & k' & Hce & Hctx & Ek & Hp).
      destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
        as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      cbn [inst_collage col_eqs sch_collage] in Hce.
      apply in_app_or in Hce. destruct Hce as [Hce|Hce].
      + apply in_app_or in Hce. destruct Hce as [Hce|Hce].
        * apply in_map_iff in Hce. destruct Hce as (e & <- & _). discriminate Hctx.
        * apply in_map_iff in Hce. destruct Hce as (e & <- & He).
          cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Hctx, El, Er.
          unfold ts_ctx_to_col in Hctx. apply map_eq_nil in Hctx.
          destruct Hwfd as [[_ Htsw] _].
          rewrite Hsch in He.
          destruct (Htsw e He) as (_ & _ & ty & Hl & Hr). rewrite Hctx in Hl, Hr.
          destruct (Proofs.delta_pres_obs_eqs.dpo_ts java_tys obj_test Fk2_eq_dec
                      Gen_eq_dec (Spec.base_mapping.map_dst M) JT A _ ty Hl)
            as (l2 & El2 & Hl2).
          destruct (Proofs.delta_pres_obs_eqs.dpo_ts java_tys obj_test Fk2_eq_dec
                      Gen_eq_dec (Spec.base_mapping.map_dst M) JT A _ ty Hr)
            as (r2 & Er2 & Hr2).
          rewrite El in El2. rewrite Er in Er2.
          injection El2 as <-. injection Er2 as <-.
          exists ty. split; assumption.
      + apply in_map_iff in Hce. destruct Hce as (e & <- & He).
        cbn [inst_eq_to_col ceq_lhs ceq_rhs] in El, Er.
        destruct Hiwf as (_ & _ & _ & _ & Hie).
        destruct (Hie e He) as (s & Hl & Hr).
        unfold Spec.base_instance_check.ic_has_sort in Hl, Hr.
        destruct (sdt_ty_of_tx obj_test _ Fk2_eq_dec Gen_eq_dec JT _ _ _ Hl El)
          as [ty ->].
        assert (HSi : saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel JP
                      = run_ok JT).
        { unfold saturate_inst. rewrite Hsch. exact HS. }
        assert (HAi : talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                        (Spec.base_instance.inst_sch JP) (inst_collage JP) JT = ta_ok A).
        { rewrite Hsch. exact HA. }
        pose proof (Proofs.talg_nf_sorts.tns_main java_tys obj_test V_eq_dec Ty_eq_dec
          En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          dd fuel JP JT A HSi HAi (ieq_lhs e) a ty Hl El) as Pl.
        pose proof (Proofs.talg_nf_sorts.tns_main java_tys obj_test V_eq_dec Ty_eq_dec
          En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          dd fuel JP JT A HSi HAi (ieq_rhs e) b ty Hr Er) as Pr.
        rewrite Hsch in Pl, Pr.
        exists ty. split; assumption.
    - destruct (proj1 (Proofs.delta_pres_obs_eqs.dpo_sch_eqs_in _ _ _ _ _ _ _ _ _ JT _ _ E2)
                  _ Hin) as (e & x & q & k' & He & Hn & Hx & Hq & Ek & Hp).
      destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
        as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      destruct Hwfd as (_ & _ & _ & _ & _ & Heqs).
      destruct (Heqs e He) as (_ & srt & Hl & Hr).
      unfold sch_has_sort, eq_ctxt, eq_ctxe in Hl, Hr.
      destruct (Proofs.delta_pres_obs_eqs.dpo_l1 _ _ _ _ _ _ Hn Hl) as [ty ->].
      assert (HSi : saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel JP
                    = run_ok JT).
      { unfold saturate_inst. rewrite Hsch. exact HS. }
      pose proof (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof V Ty En2 Sym Fk2 Att2
        Gen Sk Obj En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel JP JT x q HSi Hq) as Hqx.
      pose proof (Proofs.delta_pres_obs_eqs.dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec
        En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        dd fuel (Spec.base_mapping.map_dst M) (inst_collage JP) JT A HS HA
        (sch_eq_var e) (sch_eq_en e) q x Hqx Hx (sch_eq_lhs e) (s_ty ty) Hl) as Tl.
      pose proof (Proofs.delta_pres_obs_eqs.dpo_tc java_tys obj_test V_eq_dec Ty_eq_dec
        En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        dd fuel (Spec.base_mapping.map_dst M) (inst_collage JP) JT A HS HA
        (sch_eq_var e) (sch_eq_en e) q x Hqx Hx (sch_eq_rhs e) (s_ty ty) Hr) as Tr.
      cbn [Proofs.delta_pres_obs_eqs.dpo_tcp] in Tl, Tr.
      destruct Tl as (l2 & El2 & Hl2). destruct Tr as (r2 & Er2 & Hr2).
      rewrite El in El2. rewrite Er in Er2.
      injection El2 as <-. injection Er2 as <-.
      exists ty. split; assumption.
  Qed.

  Lemma sdes_talg_case a b ea eb :
    In (a, b) (Spec.base_talg.talg_eqs A) ->
    EMB a = dl_ok ea -> EMB b = dl_ok eb ->
    exists s, Spec.base_term_type.has_sort obj_test
                (Spec.base_instance_check.ic_decls java_tys (dlo_pres out)) [] [] ea s
           /\ Spec.base_term_type.has_sort obj_test
                (Spec.base_instance_check.ic_decls java_tys (dlo_pres out)) [] [] eb s.
  Proof.
    intros Hin Ea Eb.
    destruct (sdt_ty a b Hin) as (ty & Ha & Hb).
    assert (Hpres : inst_sch (dlo_pres out) = Spec.base_mapping.map_src M
                    /\ inst_sks (dlo_pres out) = Spec.base_talg.talg_sks A).
    { pose proof HD as HD'. unfold delta_inst, dl_bind in HD'.
      destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M JT) as [rows|w]; [|discriminate].
      destruct (dl_map _ rows) as [data|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_eqs A)) as [e1|w]; [|discriminate].
      destruct (dl_map _ (Spec.base_talg.talg_sks A)) as [e2|w]; [|discriminate].
      injection HD' as <-. split; reflexivity. }
    destruct Hpres as [Hp1 Hp2].
    exists (s_ty ty). split.
    - refine (sdes_transport_main obj_test PDd
        (Spec.base_instance_check.ic_decls java_tys (dlo_pres out)) _ _ _ a ty ea Ha Ea).
      + cbn [td_sig Spec.base_instance_check.ic_decls pi_types_decls]. rewrite Hp1, Hts.
        reflexivity.
      + reflexivity.
      + cbn [td_sks Spec.base_instance_check.ic_decls pi_types_decls]. rewrite Hp2.
        reflexivity.
    - refine (sdes_transport_main obj_test PDd
        (Spec.base_instance_check.ic_decls java_tys (dlo_pres out)) _ _ _ b ty eb Hb Eb).
      + cbn [td_sig Spec.base_instance_check.ic_decls pi_types_decls]. rewrite Hp1, Hts.
        reflexivity.
      + reflexivity.
      + cbn [td_sks Spec.base_instance_check.ic_decls pi_types_decls]. rewrite Hp2.
        reflexivity.
  Qed.
End Talg.

Print Assumptions sdes_talg_case.
