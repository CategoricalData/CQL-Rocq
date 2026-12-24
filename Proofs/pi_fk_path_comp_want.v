(* Item R2 of Proofs/pi_fk_path_comp.v's header: the want
   list of pfc_pre_want exists for every key list.

   Route (no induction on the path):
     - a free null g of P' (the part at t') is a labelled null of
       Delta_M(y(t')), i.e. a key of talg_sks of y(t')'s type algebra
       (the plan runs over inst_sks, df_delta_inst_pres); by
       talg_gens_exact, g = inr (x', att) with x' a row of y(t') at an
       entity en of T and att: en -> ty;
     - x''s representative is a path term p from t' to en
       (repr_rows_are_paths); with ks(generator) put in, it is the path
       ks ++ p from t to en, a term of y(t) of entity en (yb_sort), so
       y(t)'s tables (sat_presents, dY answering rightly) give it a row x
       at en: pfc_path_row P P' ks x' = Some x, x a row of en;
     - then x.att is a null of y(t)'s type algebra (talg_of_att_gens),
       hence a key of P's plan, hence a key of alpha's null images
       (pi_apply_plan runs over the whole plan): alpha has an image v.
   Does NOT Require Proofs.pi_fk_path_comp (that file Requires this). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.base_talg Spec.talg_gens_exact Spec.pi_repr Spec.base_saturate_correct
  Spec.pi_universal Spec.base_decide_sound Spec.base_instance Spec.base_collage
  Spec.base_transform Spec.base_term_type Spec.pi_parts_by_prep.
From CqlCoq Require Proofs.pi_inst Proofs.pi_functor Proofs.pi_parts_by_prep
  Proofs.pi_fk_target_sound Proofs.ytab_nf_compose_b Proofs.base_talg
  Proofs.talg_gens_exact Proofs.delta_functor Proofs.declare_monotone.
Set Warnings "-register-all".

Lemma pfw_omap_some {A B : Type} (f : A -> option B) (l : list A) :
  (forall a, In a l -> exists b, f a = Some b) -> exists bs, pfc_omap f l = Some bs.
Proof.
  induction l as [|a l IH]; intro H; [exists []; reflexivity|].
  destruct (H a (or_introl eq_refl)) as (b & Hb).
  destruct IH as (bs & Hbs); [intros a' Ha'; exact (H a' (or_intror Ha'))|].
  exists (b :: bs). cbn [pfc_omap]. rewrite Hb, Hbs. reflexivity.
Qed.

Lemma pfw_omap_in {A B : Type} (f : A -> option B) (l : list A) (bs : list B) (b : B) :
  pfc_omap f l = Some bs -> In b bs -> exists a, In a l /\ f a = Some b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H Hb; cbn [pfc_omap] in H.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [b0|] eqn:Ef; [|discriminate H].
    destruct (pfc_omap f l) as [bs'|] eqn:Eo; [|discriminate H].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity|exact Ef].
    + destruct (IH bs' eq_refl Hb) as (a' & Ha' & Hf).
      exists a'. split; [right; exact Ha'|exact Hf].
Qed.

Lemma pfw_sat_en_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) (en : En) (x : nat) :
  In x (Spec.base_saturate.sat_en En_eq_dec T en) <->
  exists r, In (x, (en, r)) (Spec.base_saturate.sat_rows T).
Proof.
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of. split.
  - intro H. apply in_map_iff in H. destruct H as ([x0 r] & E & H). cbn [fst] in E. subst x0.
    apply in_map_iff in H. destruct H as ([x1 [e r1]] & E & H). cbn [fst snd] in E.
    injection E as <- <-. apply filter_In in H. destruct H as [H He]. cbn [fst snd] in He.
    destruct (En_eq_dec e en) as [<-|]; [|discriminate He].
    exists r1. exact H.
  - intros (r & H). apply in_map_iff. exists (x, r). split; [reflexivity|].
    apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn [fst snd].
    destruct (En_eq_dec en en); [reflexivity|contradiction].
Qed.

Lemma pfw_free_in {V Ty Sym En1 Fk1 Att1 Att2 Obj : Type} g pl :
  In g (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl) -> In g (map fst pl).
Proof.
  unfold Spec.pi_inst.pi_free. intro H. apply in_map_iff in H.
  destruct H as (p & <- & Hp). apply filter_In in Hp. apply in_map. exact (proj1 Hp).
Qed.

Section Want.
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation RT t := (Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec
    Spec.pi_inst.pi_unit_eq_dec dY fuel TS tt t).
Local Abbreviation ANS := (forall Z q, dY fuel Z = Spec.base_decide.built_ok q ->
  Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory Z) q).

(* What the type algebra of y(t) says about the nulls of the plan. *)
Definition pfw_nulls_ok (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (pl : list (Spec.base_talg.talg_gen Empty_set Att2
                * option (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                            (Spec.base_talg.talg_gen Empty_set Att2) Obj))) : Prop :=
  (* every key of the plan of the form x'.att is a row x' of an entity
     en of T with att: en -> ty *)
  (forall (x : nat) (att : Att2),
     In (inr (x, att)) (map fst pl) ->
     exists en ty, In en (Spec.base_schema.sch_ens TS)
       /\ In x (Spec.base_saturate.sat_en En2_eq_dec YT en)
       /\ In (att, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec
                                (Spec.base_schema.sch_atts TS)))
  (* and every such x.att is a key of the plan *)
  /\ (forall en x att ty, In en (Spec.base_schema.sch_ens TS) ->
       In x (Spec.base_saturate.sat_en En2_eq_dec YT en) ->
       In (att, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec
                             (Spec.base_schema.sch_atts TS)) ->
       In (inr (x, att)) (map fst pl)).

Lemma pfw_prep t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
  RT t = Spec.pi_repr.rr_ok YT /\ pfw_nulls_ok YT pl.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  match type of H with
  | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO0|w] eqn:E3
  end; [|discriminate H].
  cbv zeta in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & H4). cbv beta in H4.
  injection H4 as E4 E5 E6. subst YT0 DO0 pl0.
  split; [first [exact E1|reflexivity]|].
  assert (Hk : map fst pl = map fst (Spec.base_talg.talg_sks YA)).
  { destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3) as [_ Hs].
    rewrite <- Hs.
    unfold Spec.pi_inst.pi_plan in Hpl.
    refine (Proofs.pi_inst.pi_map_key _ fst fst _ _ _ Hpl).
    intros a b Hab. cbv beta in Hab.
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hab) as (r & _ & Hr). cbv beta in Hr.
    injection Hr as <-. reflexivity. }
  pose proof (Proofs.talg_gens_exact.talg_of_gens_exact_proof _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ E2) as [G1 _].
  split.
  - intros x att Hin. rewrite Hk in Hin. apply in_map_iff in Hin.
    destruct Hin as ([g ty] & Eg & Hin). cbn [fst] in Eg. subst g.
    destruct (G1 _ _ Hin) as (en & Hen & Hx & Ha & _).
    exists en, ty. split; [exact Hen|]. split; [exact Hx|exact Ha].
  - intros en x att ty Hen Hx Ha. rewrite Hk.
    apply (in_map fst (Spec.base_talg.talg_sks YA) (inr (x, att), ty)).
    exact (Proofs.base_talg.talg_of_att_gens_proof _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E2 Hen Hx Ha).
Qed.

Lemma pfw_part t (P : PART) :
  PI = Spec.pi_inst.pi_ok o -> LKP t = Some P ->
  In P (Spec.pi_inst.po_parts o)
  /\ RT t = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P)
  /\ pfw_nulls_ok (Spec.pi_inst.pp_ytab P) (Spec.pi_inst.pp_plan P).
Proof.
  intros Hpi HP.
  apply Proofs.pi_fk_target_sound.pft_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & Hin). injection Hq as Hen Hq. subst q.
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P Hin) as (t0 & _ & Ht0 & Hprep).
  rewrite <- Ht0 in Hprep. rewrite Hen in Hprep.
  split; [exact Hin|]. exact (pfw_prep _ _ _ _ Hprep).
Qed.

(* The null images of a row are keyed by the plan of its part. *)
Lemma pfw_alpha_keys (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  map fst (Spec.base_transform.tf_sks (Spec.pi_inst.pe_tf alpha))
  = map fst (Spec.pi_inst.pp_plan P).
Proof.
  intros Hpi HP Ha.
  pose proof Hpi as H0. eapply Proofs.pi_functor.part_inv2 in H0.
  destruct H0 as (IT & _ & H0).
  destruct (H0 P HP) as (YT & DO & ncs & _ & _ & HE).
  eapply Proofs.pi_fk_target_sound.pft_elems_inv in HE; [|exact Ha].
  destruct HE as (a & ch & gens & sks & _ & Hs & ->).
  cbn [Spec.pi_inst.pe_tf Spec.base_transform.tf_sks].
  eapply Proofs.pi_functor.apply_plan_inv in Hs.
  destruct Hs as (rest & -> & Hk & _). cbn [app]. exact Hk.
Qed.

Lemma pfw_dY_right :
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
    Obj_eq_dec En2_eq_dec dY -> ANS.
Proof.
  intros HdY Z q Hq.
  pose proof (HdY fuel Z q [] Hq (fun p (Hp : In p []) => False_ind _ Hp)) as H.
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in H. exact H.
Qed.

(* y(ks) on a row: a row x' of y(t') at entity en is sent to a row x of
   y(t) at the same entity en. *)
Lemma pfw_path_row (P P' : PART) t t' ks (x' : nat) (en : En2) :
  ANS ->
  RT t = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P) ->
  RT t' = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P') ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  In x' (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P') en) ->
  exists x, pfc_path_row Fk2_eq_dec P P' ks x' = Some x
    /\ In x (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) en).
Proof.
  intros Hans HT HT' Hks Hx'.
  apply pfw_sat_en_in in Hx'. destruct Hx' as (r & Hin).
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                TS t' _ HT' (fun Z q _ Hq => Hans Z q Hq)) as SP'.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec dY fuel
                TS t _ HT (fun Z q _ Hq => Hans Z q Hq)) as SP.
  destruct SP' as [ND' _].
  assert (Hr : Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') x' = Some r).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.ytab_nf_compose_b.yb_kl_in _ _ _ ND' Hin). reflexivity. }
  pose proof HT' as Hp. eapply Proofs.ytab_nf_compose_b.yb_path_row in Hp; [|exact Hin].
  destruct Hp as (p & -> & Hp).
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
  assert (Hend : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec TS t (ks ++ p)
                 = Some en).
  { rewrite Proofs.ytab_nf_compose_b.yb_fpe_app, Hks. exact Hp. }
  destruct SP as [_ [_ [Tt _]]].
  destruct (Tt en _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En2 Sym Fk2 Att2 Obj V_eq_dec
                       Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
                       TS t (ks ++ p) en Hend))
    as (x & r1 & Hx & Hin1 & _).
  exists x. split.
  - unfold pfc_path_row. rewrite Hr, Proofs.ytab_nf_compose_b.yb_shift,
      Proofs.ytab_nf_compose_b.yb_nf. exact Hx.
  - apply pfw_sat_en_in. exists r1. exact Hin1.
Qed.

(* R2: the want list exists for every key list ks from t to t'. *)
Lemma pfc_want_exists t (P : PART) (alpha : ELEM) ks t' (P' : PART) :
  PI = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
    Obj_eq_dec En2_eq_dec dY ->
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  LKP t' = Some P' ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t ks = Some t' ->
  exists want, pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want.
Proof.
  intros Hpi HdY HP Ha HP' Hks.
  pose proof (pfw_dY_right HdY) as Hans.
  destruct (pfw_part t P Hpi HP) as (HPin & HT & _ & N2).
  destruct (pfw_part t' P' Hpi HP') as (_ & HT' & N1' & _).
  pose proof (pfw_alpha_keys P alpha Hpi HPin Ha) as Hak.
  unfold pfc_pre_want. apply pfw_omap_some.
  intros [e|[x' att]] Hg; [destruct e|].
  cbv beta iota. apply pfw_free_in in Hg.
  destruct (N1' x' att Hg) as (en & ty & Hen & Hx' & Hatt).
  destruct (pfw_path_row P P' t t' ks x' en Hans HT HT' Hks Hx') as (x & Hrow & Hx).
  pose proof (N2 en x att ty Hen Hx Hatt) as Hk. rewrite <- Hak in Hk.
  destruct (Proofs.talg_gens_exact.tge_assoc (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              _ _ Hk) as (v & Hv & _).
  rewrite Hrow. unfold Spec.base_transform.tf_sk_img. rewrite Hv.
  eexists. reflexivity.
Qed.

(* What each entry of the want list is: a free null x'.att of P', the
   row x of y(t) that y(ks) sends x' to, and alpha's image v of x.att. *)
Lemma pfc_want_entry (P P' : PART) ks (alpha : ELEM) want g v :
  pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want ->
  In (g, v) want ->
  exists x' att x,
    g = inr (x', att)
    /\ In g (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_inst.pp_plan P'))
    /\ pfc_path_row Fk2_eq_dec P P' ks x' = Some x
    /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         (Spec.pi_inst.pe_tf alpha) (inr (x, att)) = Some v.
Proof.
  intros Hw Hin. unfold pfc_pre_want in Hw.
  destruct (pfw_omap_in _ _ _ _ Hw Hin) as ([e|[x' att]] & Hg & Hf); [destruct e|].
  cbv beta iota in Hf.
  destruct (pfc_path_row Fk2_eq_dec P P' ks x') as [x|] eqn:Hr; [|discriminate Hf].
  cbv iota in Hf.
  match type of Hf with
  | (match ?X with Some _ => _ | None => _ end) = _ => destruct X as [v0|] eqn:Hv
  end; [|discriminate Hf].
  cbv iota in Hf. injection Hf as E1 E2. subst g v0.
  exists x', att, x. repeat split; first [reflexivity|assumption].
Qed.

End Want.
