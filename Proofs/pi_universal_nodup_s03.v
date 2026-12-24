(* Proofs for pi-universal-nodup, step pun_step_flat_valid.
   What is here
   (all Qed, closed): pun_flat_valid_of_parts (reduction to parts G, S, E);
   Section S03G: s03_sort_drop, s03_gen_sorted (part G), s03_sk_inl_sorted
   and s03_sk_inr_sorted (part S, both kinds of null; inr via
   s03_part_att_ty / s03_D_att_ty and fk_unique on first_keys of
   sch_atts (map_dst M))), s03_flat_valid_of_E (assembly given E);
   then s03_E (part E as a named Prop) and
   pun_step_flat_valid_of_E: s03_E -> pun_step_flat_valid.
   s03_E and pun_step_flat_valid_proof are proved in
   Proofs/pi_universal_nodup_s03_E.v.
   Helper file Proofs/pi_universal_nodup_s03_cls.v: s03_cls (Delta's
   equations are fk, att or talg equations; no trivial case) and
   s03_resp_of_cases (tf_respects_eqs from those three cases). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal
  Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete
  Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Proofs.pi_universal_nodup_base Proofs.pi_plan_fixed_provable
  Proofs.pi_values_complete_lemmas Proofs.sort_with_check_agree
  Proofs.pi_declared_accepted Proofs.pi_apply_all_sorted Proofs.pi_inst
  Proofs.base_term_type Proofs.delta_functor Proofs.base_saturate
  Proofs.pi_types Proofs.pi_parts_by_prep Proofs.pi_img_sorted Proofs.pi_fk_sound
  Proofs.pi_fk_path_comp_want Proofs.pi_functor.
Set Warnings "-register-all,-notation-for-abbreviation".

Section S03.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
                 (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
                 Gen Sk Obj.

  Local Notation FLAT := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h).
  Local Notation sortP := (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IP).
  Local Notation eqP := (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IP).

  (* The reduction: the three real parts, given as hypotheses. *)
  Lemma pun_flat_valid_of_parts :
    FLAT = Spec.pi_universal.pu_ok f ->
    (forall r en u,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) r en ->
       Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
         GenJ_eq_dec SkJ_eq_dec o h JT r = Spec.pi_universal.pu_ok u ->
       sortP u = Some (inr en)) ->
    (forall y ty u,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) y ty ->
       Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
         SkJ_eq_dec o h JT y = Spec.pi_universal.pu_ok u ->
       sortP u = Some (inl ty)) ->
    Spec.base_transform_check.tf_respects_eqs
      (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
      (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) eqP f ->
    Spec.pi_universal.pu_tf_valid (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
      (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) sortP eqP D IP f.
  Proof.
    intros Hf Hg Hs He.
    destruct (Proofs.pi_universal.pu_flat_ok_inv En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec IP o JT D h f Hf) as (Hsrc & Hdst & _ & _).
    refine (conj Hsrc (conj Hdst (conj _ (conj _ He)))).
    - intros g en Hm.
      destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec IP o JT D h f g en Hf Hm) as (u & Hu & Hi).
      exists u. split; [exact Hi | exact (Hg g en u Hm Hu)].
    - intros s ty Hm.
      destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec IP o JT D h f s ty Hf Hm) as (u & Hu & Hi).
      exists u. split; [exact Hi | exact (Hs s ty u Hm Hu)].
  Qed.
End S03.


(* The labelled nulls of a type algebra are talg_gens. *)
Lemma s03_talg_of_sks {V Ty En Sym Fk Att Gen Sk Obj : Type}
    Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj) :
  @Spec.base_talg.talg_of V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd End Symd Fkd Attd Gend Skd Objd sc C T = Spec.base_talg.ta_ok A ->
  Spec.base_talg.talg_sks A = Spec.base_talg.talg_gens End Attd Skd sc C T.
Proof.
  intro H. unfold Spec.base_talg.talg_of in H.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  injection H as <-. reflexivity.
Qed.

(* A null x.a of a type algebra has a's (first) type in the schema. *)
Lemma s03_gens_att_ty {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Ad : forall x y : Att, {x = y} + {x <> y})
    (Sd : forall x y : Sk, {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) x a ty :
  In (inr (x, a), ty) (Spec.base_talg.talg_gens Ed Ad Sd sc C T) ->
  exists en, In (a, (en, ty))
    (Spec.base_saturate.first_keys Ad (Spec.base_schema.sch_atts sc)).
Proof.
  intro H. apply Proofs.pi_types.talg_gens_in in H.
  destruct H as [(s & E & _)|(x' & a' & en & E & _ & _ & Ha)]; [discriminate E|].
  injection E as _ <-. exists en. exact Ha.
Qed.

(* ------------------------------------------------------------------ *)
(* Parts G (generator sorts) and S for labelled nulls inl s.           *)
(* ------------------------------------------------------------------ *)
Section S03G.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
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
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable fk_var : V.
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation SETTING := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o).
Local Abbreviation sortI := (Spec.pi_universal.pu_sortI java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec IP o).
Local Abbreviation sortP := (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IP).
Local Abbreviation VI ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP))) ts).

(* The declared values of Pi_M(I) can be dropped from a sort: they are
   accepted, so those the term holds are declared anyway. *)
Lemma s03_sort_drop u s : SETTING -> sortI u = Some s -> sortP u = Some s.
Proof.
  intros Hset E.
  assert (Hpi := Hset). destruct Hpi as (_&_&_&_&_&_&_&_&_&Hpi).
  unfold Spec.pi_universal.pu_sortI, Spec.pi_inst_complete.pic_sort,
    Spec.pi_universal.pu_sort_with, Spec.pi_universal.pu_th_with in E |- *.
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP
              (Spec.pi_inst.po_declared o ++ VI [u]))
    as (S1 & _ & A1 & F1 & G1 & K1 & _).
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP ([] ++ VI [u]))
    as (S2 & _ & A2 & F2 & G2 & K2 & Q2).
  refine (Proofs.pi_plan_fixed_provable.g_so_objs V_eq_dec Ty_eq_dec En1_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            _ _ [] u s _ _ _ _ _ _ E).
  - rewrite <- S1, <- S2. reflexivity.
  - rewrite <- F1, <- F2. reflexivity.
  - rewrite <- A1, <- A2. reflexivity.
  - rewrite <- G1, <- G2. reflexivity.
  - rewrite <- K1, <- K2. reflexivity.
  - intros o' ty Hu Hin.
    destruct (Proofs.sort_with_check_agree.swc_pdc_eqs_objs IP _ _ Hin) as [Hi|Hi].
    + exact (Proofs.pi_values_complete_lemmas.pvc_eobjs_incl _ _ _ Q2 Hi).
    + apply Proofs.pi_values_complete_lemmas.pvc_pdc_objs.
      cbn [app].
      assert (Hacc : forall p, In p (Spec.pi_inst.po_declared o) ->
                In p (Spec.base_collage.term_objs u) -> In p (VI [u])).
      { intros p Hp Hpu. unfold Spec.pi_universal.pu_term_values.
        apply filter_In. split.
        - cbn [flat_map]. rewrite app_nil_r. exact Hpu.
        - exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof V Ty Sym
                   En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
                   cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi p Hp). }
      apply in_app_iff in Hi. destruct Hi as [Hi|Hi].
      * exact (Hacc _ Hi Hu).
      * exact Hi.
Qed.

Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ
    (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)).
Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation SETJ M dJ fuelJ JP JT JA DJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).
Local Abbreviation decJ := (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).

(* Part G: a generator (en, x) of Delta_M(J) goes to a term of sort en. *)
Lemma s03_gen_sorted (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ (h : hom) r en u :
  SETTING -> SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) r en ->
  Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    GenJ_eq_dec SkJ_eq_dec o h JT r = Spec.pi_universal.pu_ok u ->
  sortP u = Some (inr en).
Proof.
  intros Hset HJ Hm H.
  assert (Een : fst r = en).
  { destruct HJ as (_&_&_&_&_&HDJ).
    exact (Proofs.pi_apply_all_sorted.paas_delta_gens _ _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ HDJ r en (Proofs.base_term_type.maps_to_in _ _ _ Hm)). }
  unfold Spec.pi_universal.pu_flat_gen in H.
  apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (a & _ & H).
  destruct (Spec.pi_universal.pu_part En2_eq_dec o (fst a)) as [P|] eqn:HP;
    [|discriminate H].
  destruct (nth_error (Spec.pi_inst.pp_elems P) (snd a)) as [alpha|] eqn:Ha;
    [|discriminate H].
  match type of H with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [xg|]
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [u'|] eqn:Hk
  end; [|discriminate H].
  injection H as <-.
  assert (HPin := Proofs.pi_universal_nodup_base.pun_part_in _ _ _ _ _ _ _ _ _ _ _ _
                    En2_eq_dec o _ P HP).
  destruct (Proofs.pi_universal_nodup_base.pun_tf_gen_sorted V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
              P alpha _ u'
              Hset HPin (nth_error_In _ _ Ha) Hk) as (en' & Hm' & Hs).
  assert (Een' : fst (fst r, xg) = en').
  { assert (Hpi := Hset). destruct Hpi as (_&_&_&_&_&_&_&_&_&Hpi).
    apply Proofs.pi_inst.part_inv in Hpi. destruct Hpi as (IT & _ & Hp).
    destruct (Hp P HPin) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & _).
    rewrite HPd in Hm'.
    exact (Proofs.pi_apply_all_sorted.paas_delta_gens _ _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ HD _ en' (Proofs.base_term_type.maps_to_in _ _ _ Hm')). }
  cbn [fst] in Een'. subst en en'.
  exact (s03_sort_drop _ _ Hset Hs).
Qed.

Lemma s03_kl_al {K X : Type} (d : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) :
  Spec.base_saturate.key_lookup d k l = Spec.base_term_type.assoc_lookup d k l.
Proof.
  induction l as [|[k' v] l IH]; [reflexivity|].
  cbn. destruct (d k k'); [reflexivity|exact IH].
Qed.

(* A labelled null inl s of Delta_M(J), with its (first) type, is a
   labelled null of J with that (first) type. *)
Lemma s03_D_inl_maps (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ s ty :
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s) ty ->
  Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty.
Proof.
  intros (_&_&_&_&HTA&HDJ) Hm.
  apply Proofs.base_term_type.maps_to_in in Hm.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  rewrite Hs in Hm. clear Hs HDJ.
  unfold Spec.base_talg.talg_of in HTA.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  injection HTA as <-. cbn [Spec.base_talg.talg_sks] in Hm.
  unfold Spec.base_talg.talg_gens in Hm.
  apply in_app_or in Hm. destruct Hm as [Hm|Hm].
  - apply in_map_iff in Hm. destruct Hm as ([s' ty'] & E & Hp).
    cbn [fst snd] in E. injection E as -> ->.
    apply Proofs.base_saturate.first_keys_key in Hp.
    apply (Proofs.base_term_type.lk_some SkJ_eq_dec).
    rewrite <- s03_kl_al.
    unfold Spec.base_collage.inst_collage in Hp. cbn [Spec.base_collage.col_sks] in Hp.
    unfold Spec.base_collage.sch_collage in Hp. cbn [Spec.base_collage.col_sks app] in Hp.
    exact Hp.
  - apply in_flat_map in Hm. destruct Hm as [en [_ Hm]].
    apply in_flat_map in Hm. destruct Hm as [x [_ Hm]].
    apply in_map_iff in Hm. destruct Hm as [p [E _]]. discriminate E.
Qed.

(* Part S for a labelled null inl s of Delta_M(J): it goes to h(s). *)
Lemma s03_sk_inl_sorted (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ (h : hom) s ty u :
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s) ty ->
  Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec o h JT (inl s) = Spec.pi_universal.pu_ok u ->
  sortP u = Some (inl ty).
Proof.
  intros HJ (_ & Hv & _) Hm H.
  destruct (Hv s ty (s03_D_inl_maps dJ fuelJ JP JT JA DJ s ty HJ Hm)) as (u0 & Hl & Hs).
  cbn [Spec.pi_universal.pu_flat_sk] in H. rewrite Hl in H.
  injection H as <-. exact Hs.
Qed.

(* The nulls x.a of a part's Delta_M(y t) have a's type in map_dst M. *)
Lemma s03_part_att_ty (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                            Gen Sk Obj) k ty x a :
  SETTING -> In P (Spec.pi_inst.po_parts o) ->
  In (k, ty) (Spec.base_instance.inst_sks
                (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) ->
  k = inr (x, a) ->
  exists en, In (a, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec
               (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M))).
Proof.
  intros Hset HP Hin ->.
  destruct Hset as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
              size M IP o Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HP)
    as (t0 & _ & _ & H).
  unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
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
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & _ & H4). cbv beta in H4.
  injection H4 as HY HD HPl. rewrite <- HD in Hin.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3) as [_ Hs].
  rewrite Hs, (s03_talg_of_sks _ _ _ _ _ _ _ _ _ _ _ _ _ E2) in Hin.
  exact (s03_gens_att_ty _ _ _ _ _ _ _ _ _ Hin).
Qed.

(* The nulls x.a of Delta_M(J) have a's type in map_dst M. *)
Lemma s03_D_att_ty (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ x a ty :
  SETJ M dJ fuelJ JP JT JA DJ ->
  In (inr (x, a), ty)
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) ->
  exists en, In (a, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec
               (Spec.base_schema.sch_atts (Spec.base_mapping.map_dst M))).
Proof.
  intros (_&_&_&_&HTA&HDJ) Hin.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  rewrite Hs, (s03_talg_of_sks _ _ _ _ _ _ _ _ _ _ _ _ _ HTA) in Hin.
  exact (s03_gens_att_ty _ _ _ _ _ _ _ _ _ Hin).
Qed.

(* Part S for a labelled null x.att of Delta_M(J). *)
Lemma s03_sk_inr_sorted (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ (h : hom)
    x att ty u :
  SETTING -> SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inr (x, att)) ty ->
  Spec.pi_universal.pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec o h JT (inr (x, att)) = Spec.pi_universal.pu_ok u ->
  sortP u = Some (inl ty).
Proof.
  intros Hset HJ Hm H.
  destruct (s03_D_att_ty dJ fuelJ JP JT JA DJ x att ty HJ
              (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as (en & HenD).
  cbn [Spec.pi_universal.pu_flat_sk] in H.
  apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (a & _ & H).
  destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
              a (Spec.pi_inst.po_atts o)) as [l|] eqn:Hl; [|discriminate H].
  destruct (Spec.base_saturate.key_lookup Att2_eq_dec att l) as [u'|] eqn:Hu;
    [|discriminate H].
  injection H as <-.
  assert (Hset0 := Hset).
  destruct Hset0 as (_&_&_&_&_&Hsch&_&HdI&_&Hpi).
  destruct (Proofs.pi_fk_sound.pfs_inst_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
              Hpi) as [_ Hat].
  unfold Spec.pi_inst.pi_att_table in Hat.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hat) as (lsa & Hlsa & E). cbv beta in E.
  injection E as E. rewrite <- E in Hl. clear E.
  apply Proofs.base_saturate.key_lookup_in in Hl.
  apply in_concat in Hl. destruct Hl as (ls & Hls & Hal).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hlsa ls Hls) as (P & HP & Hm2).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hm2 (a, l) Hal) as ([j alpha] & Hja & Hb).
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hb) as (vs & Hvs & E). cbv beta in E.
  injection E as _ <-.
  apply Proofs.base_saturate.key_lookup_in in Hu.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hvs (att, u') Hu) as (p & _ & Hp).
  unfold Spec.pi_inst.pi_att_one in Hp. cbv zeta in Hp.
  match type of Hp with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [xg|]
  end; [|discriminate Hp].
  match type of Hp with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x as [v|] eqn:Hk
  end; [|discriminate Hp].
  injection Hp as Ep <-. rewrite Ep in Hk. cbn [snd] in Hk.
  assert (Ha : In alpha (Spec.pi_inst.pp_elems P)).
  { clear -Hja. revert Hja. generalize 0.
    induction (Spec.pi_inst.pp_elems P) as [|b l' IH]; intros n H;
      cbn [Spec.pi_inst.pi_number] in H; [destruct H|].
    destruct H as [H|H]; [injection H as _ ->; left; reflexivity|].
    right. exact (IH (S n) H). }
  assert (Hkeys : map fst (Spec.base_transform.tf_sks (Spec.pi_inst.pe_tf alpha))
                  = map fst (Spec.base_instance.inst_sks
                       (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))).
  { rewrite (Proofs.pi_fk_path_comp_want.pfw_alpha_keys V Ty Sym En1 Fk1 Att1 En2
               Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
               Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
               Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
               P alpha Hpi HP Ha).
    destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
                size M IP o Hpi) as [Hfix _].
    destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HP)
      as (t0 & _ & _ & Hprep).
    eapply Proofs.pi_functor.prep_plan_keys. exact Hprep. }
  assert (Hin : In (inr (xg, att)) (map fst (Spec.base_instance.inst_sks
                  (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))).
  { rewrite <- Hkeys.
    unfold Spec.base_transform.tf_sk_img in Hk.
    apply Proofs.base_term_type.lk_some in Hk.
    apply Proofs.base_term_type.maps_to_in in Hk.
    apply in_map_iff. exists (inr (xg, att), v). split; [reflexivity|exact Hk]. }
  apply in_map_iff in Hin. destruct Hin as ([k' ty0] & Ek & Hin).
  cbn [fst] in Ek. subst k'.
  destruct (Proofs.pi_img_sorted.pi_img_sorted_proof V Ty Sym En1 Fk1 Att1 En2
              Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
              P alpha _ ty0 HdI Hsch Hpi HP Ha Hin) as (w & Hw & Hs).
  rewrite Hk in Hw. injection Hw as <-.
  destruct (s03_part_att_ty P _ ty0 xg att Hset HP Hin eq_refl) as (en0 & HenP).
  pose proof (Proofs.pi_types.fk_unique _ _ _ _ _ HenD HenP) as E.
  injection E as _ <-.
  exact (s03_sort_drop _ _ Hset (Hs [v])).
Qed.

Local Abbreviation eqP := (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IP).

(* Assembly: with part E given, h^b is a transform in the pic reading. *)
Lemma s03_flat_valid_of_E (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ (h : hom) f :
  SETTING -> SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
  Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ) h = Spec.pi_universal.pu_ok f ->
  Spec.base_transform_check.tf_respects_eqs
    (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
    (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) eqP f ->
  Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f.
Proof.
  intros Hset HJ Hh Hf He.
  unfold Spec.pi_universal_nodup.pun_flat_valid_tf.
  eapply pun_flat_valid_of_parts; [exact Hf| | |exact He].
  - intros r en u Hm Hu.
    exact (s03_gen_sorted dJ fuelJ JP JT JA DJ h r en u Hset HJ Hm Hu).
  - intros [s|[x att]] ty u Hm Hu.
    + exact (s03_sk_inl_sorted dJ fuelJ JP JT JA DJ h s ty u HJ Hh Hm Hu).
    + exact (s03_sk_inr_sorted dJ fuelJ JP JT JA DJ h x att ty u Hset HJ Hm Hu).
Qed.

End S03G.

(* ------------------------------------------------------------------ *)
(* Part E as a named Prop, and the assembly from it.                   *)
(* ------------------------------------------------------------------ *)

(* s03_E. Plain words: in the setting of pun_step_flat_valid, h^b
   respects every equation of Delta_M(J) up to pic_eq.  STILL OPEN. *)
Definition s03_E : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    Spec.base_transform_check.tf_respects_eqs
      (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
      (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
      (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) f.

Lemma pun_step_flat_valid_of_E :
  s03_E -> Proofs.pi_universal_nodup_iface.pun_step_flat_valid.
Proof.
  intros HE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf.
  exact (s03_flat_valid_of_E V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ
           Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY
           fuel size M IP o dJ fuelJ JP JT JA DJ h f Hset HJ Hh Hf
           (HE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
              obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ
              fuelJ JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf)).
Qed.

Print Assumptions pun_flat_valid_of_parts.
Print Assumptions s03_sort_drop.
Print Assumptions s03_gen_sorted.
Print Assumptions s03_sk_inl_sorted.
Print Assumptions s03_sk_inr_sorted.
Print Assumptions s03_flat_valid_of_E.
Print Assumptions pun_step_flat_valid_of_E.
