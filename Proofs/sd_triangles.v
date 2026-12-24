(* Proofs for Spec/sd_triangles.v (left and right triangle laws).

   sd_triangle_left_proof is proved (Qed, no axioms). The right law is
   reduced: sd_triangle_right_from: sdt_gap_unit_delta -> sdt_gap_dt_gens
   -> sdt_gap_dt_sks -> sdt_gap_dt_gen_back -> sd_triangle_right (Qed,
   closed). The four gaps are proved in Proofs/sd_tri_gap_*.v, and
   sd_triangle_right_proof at the end of this file applies the reduction
   to them. A fifth gap, sdt_gap_dt_sk_back, is proved here
   (sdt_gap_dt_sk_back_proof).

   What is here: general helper lemmas: the unit finishes after sigma and
   delta (sd_unit_after_sigma), sigma on the unit finishes
   (sdt_sigma_unit_finishes), the counit finishes under explicit
   representative conditions (sdt_counit_finishes), a tf_comp
   totality lemma (sdt_tf_comp_ok), Section Left with the first
   triangle law (sdt_left), delta-on-a-transform run lemmas
   (the sdt_r_dt lemmas), the gap Props, and Section Right (sdt_right).
   Nothing assumed, no axioms. *)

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

Set Warnings "-register-all".
From CqlCoq Require Import Proofs.sd_tri_gaps.

(* sd_unit_map succeeds when every element succeeds. *)
Lemma sdu_map_total {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y : Type}
    (f : X -> Y + Spec.sd_unit.sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2
                      Att2 Gen Sk Obj) (l : list X) :
  (forall p, In p l -> exists b, f p = inl b) ->
  exists bs, Spec.sd_unit.sd_unit_map f l = inl bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [bs Hbs].
    exists (b :: bs). simpl. rewrite Hb, Hbs. reflexivity.
Qed.

(* The unit finishes when sigma_M(I) and delta_M of it finish, every
   generator of I (first entries) has a row in the tables of sigma_M(I),
   and every labelled null of I has a value in its type algebra. *)
Lemma sd_unit_finishes
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (so : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M I = Spec.sigma_tables.sgt_ok so ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M (Spec.sigma_tables.sgt_out_tables so)
    (Spec.sigma_tables.sgt_out_talg so) = Spec.delta_inst.dl_ok K ->
  (forall g e, In (g, e) (Spec.base_saturate.first_keys Gen_eq_dec
                           (Spec.base_instance.inst_gens I)) ->
     exists x, Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec
                 (Spec.sigma_tables.sgt_out_tables so) g = Some x) ->
  (forall s ty, In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                             (Spec.base_instance.inst_sks I)) ->
     exists v, Spec.base_talg.talg_sk_value Att2_eq_dec Sk_eq_dec
                 (Spec.sigma_tables.sgt_out_talg so) s = Some v) ->
  exists u,
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u.
Proof.
  intros Hs Hd Hg Hk.
  destruct (sdu_map_total
              (@Spec.sd_unit.sd_unit_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj Fk2_eq_dec Gen_eq_dec
                 (Spec.sigma_tables.sgt_out_tables so))
              (Spec.base_saturate.first_keys Gen_eq_dec
                 (Spec.base_instance.inst_gens I))) as [gs Hgs].
  { intros [g e] Hin. destruct (Hg g e Hin) as [x Hx].
    unfold Spec.sd_unit.sd_unit_gen. cbn [fst snd]. rewrite Hx.
    eexists. reflexivity. }
  destruct (sdu_map_total
              (@Spec.sd_unit.sd_unit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj Att2_eq_dec Sk_eq_dec
                 (Spec.sigma_tables.sgt_out_talg so))
              (Spec.base_saturate.first_keys Sk_eq_dec
                 (Spec.base_instance.inst_sks I))) as [ss Hss].
  { intros [s ty] Hin. destruct (Hk s ty Hin) as [v Hv].
    unfold Spec.sd_unit.sd_unit_sk. cbn [fst snd]. rewrite Hv.
    eexists. reflexivity. }
  eexists. unfold Spec.sd_unit.sd_unit. rewrite Hs. cbn [Spec.sigma_tables.sgt_out_tables].
  simpl. rewrite Hd. rewrite Hgs. rewrite Hss. reflexivity.
Qed.

(* sigma_pres keeps the labelled nulls of its input. *)
Lemma sdt_sigma_pres_sks
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
    = Spec.sigma_pres.sp_ok P ->
  Spec.base_instance.inst_sks P = Spec.base_instance.inst_sks I.
Proof.
  unfold Spec.sigma_pres.sigma_pres.
  destruct (Spec.sigma_pres.sigma_gens _ _ _) as [gs|err]; [|discriminate].
  destruct (Spec.sigma_pres.sigma_eqs _ _ _ _ _) as [qs|err]; [|discriminate].
  intro H. injection H as <-. reflexivity.
Qed.

(* The unit finishes as soon as sigma_M(I) and delta_M of its tables
   finish. *)
Lemma sd_unit_after_sigma
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (so : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M I = Spec.sigma_tables.sgt_ok so ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M (Spec.sigma_tables.sgt_out_tables so)
    (Spec.sigma_tables.sgt_out_talg so) = Spec.delta_inst.dl_ok K ->
  exists u,
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u.
Proof.
  intros Hs Hd.
  apply (sd_unit_finishes V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I so K Hs Hd).
  - intros g e Hin.
    destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I so
                g e Hs Hin) as [e' [x [tg [_ [Hx _]]]]].
    exists x. exact Hx.
  - intros s ty Hin.
    apply (Proofs.sigma_tables.sigma_tables_ok_iff_proof) in Hs.
    destruct Hs as [Hp [Hc [_ [_ Ht]]]].
    assert (Hin' : In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks
                        (Spec.sigma_tables.sgt_out_col so)))).
    { rewrite Hc. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
      rewrite (sdt_sigma_pres_sks V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 M I _ Hp). exact Hin. }
    pose proof (Proofs.base_talg.talg_of_null_gens_proof
                  _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  _ _ _ _ s ty Ht Hin') as Hm.
    eexists. unfold Spec.base_talg.talg_sk_value.
    assert (Hb : Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec (inl s)
                   (Spec.base_talg.talg_sks (Spec.sigma_tables.sgt_out_talg so))
                 = true).
    { apply Proofs.base_talg.talg_gen_mem_iff. exists ty. exact Hm. }
    rewrite Hb. reflexivity.
Qed.

(* Every key of a list has an entry among its first entries. *)
Lemma sdt_first_keys_cover {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  In (k, v) l -> exists v0, In (k, v0) (Spec.base_saturate.first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intros [E|H].
  - injection E as -> ->. exists v. left. reflexivity.
  - destruct (dec k k0) as [Ek|Nk].
    + subst k0. exists v0. left. reflexivity.
    + destruct (IH H) as [v1 Hv1]. exists v1. right.
      apply filter_In. split; [exact Hv1|]. cbn [fst].
      destruct (dec k k0) as [E|_]; [contradiction|reflexivity].
Qed.

(* st_map succeeds when every element succeeds. *)
Lemma sdt_st_map_total
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B : Type}
    (f : A -> Spec.sigma_trans.sigma_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen1 Sk1 Gen2 Sk2 Obj B) (l : list A) :
  (forall a, In a l -> exists b, f a = Spec.sigma_trans.str_ok b) ->
  exists bs, Spec.sigma_trans.st_map f l = Spec.sigma_trans.str_ok bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [bs Hbs].
    exists (b :: bs). simpl. rewrite Hb, Hbs. reflexivity.
Qed.

(* Sigma on a transform finishes when both sigma runs finish and every
   generator and labelled null of sigma of the source has an image under
   h that translates along M. *)
Lemma sdt_sigma_trans_finishes
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (o1 : Spec.base_diverge_guard.diverge_opts)
    (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
    (fuel1 : nat)
    (o2 : Spec.base_diverge_guard.diverge_opts)
    (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
    (fuel2 : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
           Gen1 Sk1 Gen2 Sk2 Obj)
    (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Obj)
    (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen2 Sk2 Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
    Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
    = Spec.sigma_tables.sgt_ok s1 ->
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
    = Spec.sigma_tables.sgt_ok s2 ->
  (forall p, In p (Spec.base_instance.inst_gens
                     (Spec.sigma_tables.sgt_out_pres s1)) ->
     exists v u, Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
       Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
         = Spec.base_translate.tr_ok u) ->
  (forall p, In p (Spec.base_instance.inst_sks
                     (Spec.sigma_tables.sgt_out_pres s1)) ->
     exists v u, Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
       Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
         = Spec.base_translate.tr_ok u) ->
  exists o,
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = Spec.sigma_trans.str_ok o /\
    Spec.sigma_trans.sto_src o = s1 /\ Spec.sigma_trans.sto_dst o = s2.
Proof.
  intros H1 H2 Hg Hk.
  destruct (sdt_st_map_total
              (Spec.sigma_trans.sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec
                 Gen1_eq_dec M h)
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)))
    as [gs Hgs].
  { intros p Hp. destruct (Hg p Hp) as [v [u [Hv Hu]]].
    unfold Spec.sigma_trans.sigma_trans_gen. rewrite Hv, Hu.
    eexists. reflexivity. }
  destruct (sdt_st_map_total
              (Spec.sigma_trans.sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec
                 Sk1_eq_dec M h)
              (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)))
    as [ss Hss].
  { intros p Hp. destruct (Hk p Hp) as [v [u [Hv Hu]]].
    unfold Spec.sigma_trans.sigma_trans_sk. rewrite Hv, Hu.
    eexists. reflexivity. }
  eexists. unfold Spec.sigma_trans.sigma_trans. rewrite H1, H2.
  cbv beta zeta. rewrite Hgs. cbn [Spec.sigma_trans.st_bind]. rewrite Hss.
  cbn [Spec.sigma_trans.st_bind].
  split; [reflexivity|]. split; reflexivity.
Qed.

(* The parts of a finished unit are the sigma and delta runs. *)
Lemma sdt_unit_shape
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (so : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (u : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M I = Spec.sigma_tables.sgt_ok so ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M (Spec.sigma_tables.sgt_out_tables so)
    (Spec.sigma_tables.sgt_out_talg so) = Spec.delta_inst.dl_ok K ->
  Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
  Spec.sd_unit.sdu_out_sigma u = so /\ Spec.sd_unit.sdu_out_delta u = K.
Proof.
  intros Hs Hd Hu. unfold Spec.sd_unit.sd_unit in Hu. rewrite Hs in Hu.
  cbv zeta in Hu. rewrite Hd in Hu.
  destruct (Spec.sd_unit.sd_unit_map _ _) as [gs|w]; [|discriminate].
  destruct (Spec.sd_unit.sd_unit_map _ _) as [ss|w]; [|discriminate].
  injection Hu as <-. split; reflexivity.
Qed.

(* Sigma on the unit finishes once sigma_M(I), delta_M of it and
   sigma_M of that finish; its two sigma runs are those. *)
Lemma sdt_sigma_unit_finishes
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (oA : Spec.base_diverge_guard.diverge_opts)
    (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuelA : nat)
    (oB : Spec.base_diverge_guard.diverge_opts)
    (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Sk Att2) Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
               (Spec.delta_inst.delta_row En1)
               (Spec.base_talg.talg_gen Sk Att2) Obj))
    (fuelB : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Sk Att2) Obj)
    (u : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec oA dA fuelA M I = Spec.sigma_tables.sgt_ok s1 ->
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M (Spec.sigma_tables.sgt_out_tables s1)
    (Spec.sigma_tables.sgt_out_talg s1) = Spec.delta_inst.dl_ok K ->
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
    Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres K)
    = Spec.sigma_tables.sgt_ok s2 ->
  Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec oA dA fuelA M I = Spec.sd_unit.sdu_ok u ->
  exists t,
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u)
    = Spec.sigma_trans.str_ok t /\
    Spec.sigma_trans.sto_src t = s1 /\ Spec.sigma_trans.sto_dst t = s2.
Proof.
  intros Hs1 Hd Hs2 Hu.
  destruct (sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K u
              Hs1 Hd Hu) as [Eso EK].
  destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Esrc [Edst _]].
  apply sdt_sigma_trans_finishes.
  - rewrite Esrc. exact Hs1.
  - rewrite Edst, EK. exact Hs2.
  - intros [g e'] Hp. cbn [fst].
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec M I _
                (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                   Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                   Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                   oA dA fuelA M I s1 Hs1)) as [Hn _].
    assert (Hg : In g (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn. apply in_map_iff. exists (g, e'). split; [reflexivity|exact Hp]. }
    apply in_map_iff in Hg. destruct Hg as [[g0 e] [Eg Hin]]. cbn [fst] in Eg. subst g0.
    destruct (sdt_first_keys_cover Gen_eq_dec _ g e Hin) as [e0 Hfk].
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I u
                g e0 Hu) as [_ [_ Him]].
    destruct (Him Hfk) as [x [_ Hx]].
    eexists. eexists. split; [exact Hx | reflexivity].
  - intros [s ty] Hp. cbn [fst].
    rewrite (sdt_sigma_pres_sks V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I _
               (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                   Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                   Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                   oA dA fuelA M I s1 Hs1)) in Hp.
    destruct (sdt_first_keys_cover Sk_eq_dec _ s ty Hp) as [ty0 Hfk].
    rewrite (Proofs.sd_unit.sd_unit_sk_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I u
                s ty0 Hu Hfk).
    eexists. eexists. split; reflexivity.
Qed.


(* sdc_map succeeds when every element succeeds. *)
Lemma sdt_sdc_map_total
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> Spec.sd_counit.sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj B) (l : list A) :
  (forall a, In a l -> exists b, f a = Spec.sd_counit.sdr_ok b) ->
  exists bs, Spec.sd_counit.sdc_map f l = Spec.sd_counit.sdr_ok bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [bs Hbs].
    exists (b :: bs). simpl. rewrite Hb, Hbs. reflexivity.
Qed.

(* The counit at J finishes when delta_M(J) and sigma_M of it finish,
   every generator (en, x) of the source has a representative of x in
   J's tables, and every labelled null of the source is a null of J or a
   value x.att with a representative of x. *)
Lemma sdt_counit_finishes
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (dv : Spec.base_diverge_guard.diverge_opts)
    (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Sk Att2) Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
               (Spec.delta_inst.delta_row En1)
               (Spec.base_talg.talg_gen Sk Att2) Obj))
    (fuel : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
    (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Sk Att2) Obj) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M JT JA = Spec.delta_inst.dl_ok D ->
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
    Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
  (forall p, In p (Spec.base_instance.inst_gens
                     (Spec.sigma_tables.sgt_out_pres s2)) ->
     exists t, Spec.base_saturate.sat_repr JT (snd (fst p)) = Some t) ->
  (forall p, In p (Spec.base_instance.inst_sks
                     (Spec.sigma_tables.sgt_out_pres s2)) ->
     (exists s, fst p = inl s) \/
     (exists x a t, fst p = inr (x, a) /\
        Spec.base_saturate.sat_repr JT x = Some t)) ->
  exists k,
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok k /\
    Spec.sd_counit.sdo_delta k = D /\ Spec.sd_counit.sdo_sigma k = s2.
Proof.
  intros HD Hs Hg Hk.
  destruct (sdt_sdc_map_total
              (@Spec.sd_counit.sd_counit_gen V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk Obj JT)
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s2)))
    as [gs Hgs].
  { intros p Hp. destruct (Hg p Hp) as [t Ht].
    unfold Spec.sd_counit.sd_counit_gen. rewrite Ht. eexists. reflexivity. }
  destruct (sdt_sdc_map_total
              (@Spec.sd_counit.sd_counit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk Obj JT)
              (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s2)))
    as [ss Hss].
  { intros [y ty] Hp. destruct (Hk _ Hp) as [[s Es]|[x [a [t [Ex Ht]]]]];
      cbn [fst] in *; subst y; unfold Spec.sd_counit.sd_counit_sk; cbn [fst].
    - eexists. reflexivity.
    - cbn [Spec.delta_inst.delta_reprT]. rewrite Ht. eexists. reflexivity. }
  eexists. unfold Spec.sd_counit.sd_counit. rewrite HD, Hs.
  cbv zeta. rewrite Hgs. cbn [Spec.sd_counit.sdc_bind]. rewrite Hss.
  cbn [Spec.sd_counit.sdc_bind].
  split; [reflexivity|]. split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The first triangle law (sd-3).                                      *)
(* ------------------------------------------------------------------ *)

(* A first entry is an entry. *)
Lemma sdt_first_keys_in {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) p :
  In p (Spec.base_saturate.first_keys dec l) -> In p l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intros [E|H]; [left; exact E|].
  right. apply filter_In in H. destruct H as [H _]. exact (IH H).
Qed.

(* A key with an entry is found by assoc_lookup. *)
Lemma sdt_assoc_some {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  In (k, v) l -> exists v', Spec.base_term_type.assoc_lookup dec k l = Some v'.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [contradiction|].
  intro H. destruct (dec k k0) as [_|N].
  - exists v0. reflexivity.
  - destruct H as [E|H].
    + injection E as E1 _. subst k0. contradiction N. reflexivity.
    + exact (IH H).
Qed.

(* tc_gens / tc_sks succeed when every element has an image that the
   second transform maps. *)
Lemma sdt_tc_gens_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (gs : list (Gen1 * En)) :
  (forall p, In p gs -> exists v w,
      Spec.base_transform.tf_gen_img G1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists l, Spec.base_transform_id_comp.tc_gens G1 G2 S2 t u gs = inl l.
Proof.
  induction gs as [|[g e] gs IH]; intro H.
  - exists []. reflexivity.
  - destruct (H (g, e) (or_introl eq_refl)) as [v [w [Hv Hw]]]. cbn [fst] in Hv.
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [l Hl].
    exists ((g, w) :: l). cbn [Spec.base_transform_id_comp.tc_gens].
    rewrite Hv, Hw, Hl. reflexivity.
Qed.

Lemma sdt_tc_sks_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (ss : list (Sk1 * Ty)) :
  (forall p, In p ss -> exists v w,
      Spec.base_transform.tf_sk_img S1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists l, Spec.base_transform_id_comp.tc_sks S1 G2 S2 t u ss = inl l.
Proof.
  induction ss as [|[s e] ss IH]; intro H.
  - exists []. reflexivity.
  - destruct (H (s, e) (or_introl eq_refl)) as [v [w [Hv Hw]]]. cbn [fst] in Hv.
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [l Hl].
    exists ((s, w) :: l). cbn [Spec.base_transform_id_comp.tc_sks].
    rewrite Hv, Hw, Hl. reflexivity.
Qed.

(* The composite exists when the middle presentations agree and every
   source name has an image that the second transform maps. *)
Lemma sdt_tf_comp_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (P2d : forall I J : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
             {I = J} + {I <> J})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj) :
  Spec.base_transform.tf_dst t = Spec.base_transform.tf_src u ->
  (forall p, In p (Spec.base_instance.inst_gens (Spec.base_transform.tf_src t)) ->
     exists v w,
      Spec.base_transform.tf_gen_img G1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  (forall p, In p (Spec.base_instance.inst_sks (Spec.base_transform.tf_src t)) ->
     exists v w,
      Spec.base_transform.tf_sk_img S1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists c, Spec.base_transform_id_comp.tf_comp G1 S1 G2 S2 P2d t u = inl c.
Proof.
  intros E HG HS. unfold Spec.base_transform_id_comp.tf_comp.
  destruct (P2d _ _) as [_|N]; [|contradiction].
  destruct (sdt_tc_gens_ok G1 G2 S2 t u _ HG) as [gs Hgs]. rewrite Hgs.
  destruct (sdt_tc_sks_ok S1 G2 S2 t u _ HS) as [ss Hss]. rewrite Hss.
  eexists. reflexivity.
Qed.

(* A generator with an entity in P is a term of that entity. *)
Lemma sdt_gen_sort {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) g en :
  Spec.base_term_type.assoc_lookup Gend g (Spec.base_instance.inst_gens P)
    = Some en ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P en (Spec.base_term.t_gen g).
Proof.
  intro H.
  unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of,
    Spec.base_saturate_correct.col_theory.
  cbn [Spec.base_decide_cong.kb_sort].
  rewrite (Proofs.sigma_types_if_eqs.ks_gen_some
             (Spec.base_collage.inst_collage P) g en H).
  reflexivity.
Qed.

(* A labelled null of P provably equals itself. *)
Lemma sdt_sk_refl {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) s ty :
  Spec.base_term_type.assoc_lookup Skd s (Spec.base_instance.inst_sks P)
    = Some ty ->
  Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P (Spec.base_term.t_sk s) (Spec.base_term.t_sk s).
Proof.
  intro H. unfold Spec.base_saturate_correct.pres_provable.
  apply Spec.base_decide_sound.pv_refl with (s := inl ty).
  - intros x s0 [].
  - unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory.
    cbn [Spec.base_decide_cong.kb_sort].
    rewrite (Proofs.sigma_types_if_eqs.ks_sk_some
               (Spec.base_collage.inst_collage P) s ty H).
    reflexivity.
Qed.

Section Left.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable PresM_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable oA : Spec.base_diverge_guard.diverge_opts.
  Variable dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Variable fuelA : nat.
  Variable oB : Spec.base_diverge_guard.diverge_opts.
  Variable dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk Att2) Obj).
  Variable fuelB : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                  Gen Sk Obj.
  Variable K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj.
  Variable s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj.

  Variable HIon : Spec.sd_natural.sdn_inst_on java_tys obj_test
                      (Spec.base_mapping.map_src M) I.
  Variable HdA : Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec
                     Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                     Obj_eq_dec En2_eq_dec dA.
  Variable Hs1 : Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec
                     Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                     Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                     oA dA fuelA M I = Spec.sigma_tables.sgt_ok s1.
  Variable HK : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec M
                    (Spec.sigma_tables.sgt_out_tables s1)
                    (Spec.sigma_tables.sgt_out_talg s1)
                  = Spec.delta_inst.dl_ok K.
  Variable Hs2 : Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec
                     Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                     Fk2_eq_dec Att2_eq_dec
                     (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                     (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                     Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres K)
                   = Spec.sigma_tables.sgt_ok s2.

  (* The presentation sigma_M(I) and its tables. *)
  Lemma sdt_l_names1 :
    map fst (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1))
      = map fst (Spec.base_instance.inst_gens I) /\
    Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)
      = Spec.base_instance.inst_sks I.
  Proof.
    exact (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec M I _
             (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1)).
  Qed.

  Lemma sdt_l_names2 :
    map fst (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s2))
      = map fst (Spec.delta_inst.dlo_rows K) /\
    Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s2)
      = Spec.base_talg.talg_sks (Spec.sigma_tables.sgt_out_talg s1).
  Proof.
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K HK)
      as [EKg EKs].
    rewrite <- EKg, <- EKs.
    exact (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec M (Spec.delta_inst.dlo_pres K) _
             (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres K) s2 Hs2)).
  Qed.

  Lemma sdt_l_talg :
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) (Spec.sigma_tables.sgt_out_col s1)
      (Spec.sigma_tables.sgt_out_tables s1)
    = Spec.base_talg.ta_ok (Spec.sigma_tables.sgt_out_talg s1) /\
    Spec.sigma_tables.sgt_out_col s1
      = Spec.sigma_tables.sigma_collage (Spec.sigma_tables.sgt_out_pres s1).
  Proof.
    pose proof Hs1 as H. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in H.
    destruct H as [_ [Hc [_ [_ Ht]]]]. split; assumption.
  Qed.

  (* The two side conditions of sdt_counit_finishes. *)
  Lemma sdt_l_counit_gens :
    forall p, In p (Spec.base_instance.inst_gens
                      (Spec.sigma_tables.sgt_out_pres s2)) ->
      exists t, Spec.base_saturate.sat_repr
                  (Spec.sigma_tables.sgt_out_tables s1) (snd (fst p)) = Some t.
  Proof.
    intros [r e2] Hin. cbn [fst].
    destruct sdt_l_names2 as [Hn2 _].
    assert (Hr : In r (map fst (Spec.delta_inst.dlo_rows K))).
    { rewrite <- Hn2. apply in_map_iff. exists (r, e2). split; [reflexivity|exact Hin]. }
    apply in_map_iff in Hr. destruct Hr as [[r' en] [Er Hrin]]. cbn [fst] in Er. subst r'.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K r en HK) Hrin)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r. cbn [snd].
    exact (Proofs.sat_repr_total.sat_repr_total_proof _ _ _ _ _ _ _ _ _ _ _ _ _ Hx).
  Qed.

  Lemma sdt_l_counit_sks :
    forall p, In p (Spec.base_instance.inst_sks
                      (Spec.sigma_tables.sgt_out_pres s2)) ->
      (exists s, fst p = inl s) \/
      (exists x a t, fst p = inr (x, a) /\
         Spec.base_saturate.sat_repr (Spec.sigma_tables.sgt_out_tables s1) x
           = Some t).
  Proof.
    intros [y ty] Hin. cbn [fst].
    destruct sdt_l_names2 as [_ Hk2]. rewrite Hk2 in Hin.
    destruct sdt_l_talg as [Hta _].
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hta) as [Hdecl _].
    pose proof (Hdecl y ty Hin) as Hy.
    destruct y as [s|[x a]].
    - left. exists s. reflexivity.
    - right. unfold Spec.talg_gens_exact.talg_gen_declared in Hy.
      destruct Hy as [en [_ [Hx _]]].
      destruct (Proofs.sat_repr_total.sat_repr_total_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as [t0 Ht0].
      exists x, a, t0. split; [reflexivity|exact Ht0].
  Qed.

  Lemma sdt_left :
    exists u t k c,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u)
      = Spec.sigma_trans.str_ok t /\
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oB dB fuelB M
        (Spec.sigma_tables.sgt_out_pres s1)
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
      = Spec.sd_counit.sdr_ok k /\
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresM_eq_dec
        (Spec.sigma_trans.sto_trans t) (Spec.sd_counit.sdo_trans k)
      = inl c /\
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En2_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.sigma_tables.sgt_out_pres s1)).
  Proof.
    destruct (sd_unit_after_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K Hs1 HK) as [u Hu].
    destruct (sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K u Hs1 HK Hu) as [Eus _].
    destruct (sdt_sigma_unit_finishes V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA oB dB fuelB M I s1 K s2 u
                Hs1 HK Hs2 Hu) as [t [Ht [Ets Etd]]].
    destruct (sdt_counit_finishes V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oB dB fuelB M
                (Spec.sigma_tables.sgt_out_pres s1)
                (Spec.sigma_tables.sgt_out_tables s1)
                (Spec.sigma_tables.sgt_out_talg s1) K s2 HK Hs2
                sdt_l_counit_gens sdt_l_counit_sks) as [k [Hk [_ Eks]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oB dB fuelB M
                _ _ _ k Hk) as [_ [_ [Eksrc [Ekdst _]]]].
    rewrite Eks in Eksrc.
    pose proof Ht as Ht'. apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Ht'.
    destruct Ht' as [_ [_ [Etsrc [Etdst _]]]].
    rewrite Ets in Etsrc. rewrite Etd in Etdst.
    destruct sdt_l_names1 as [Hn1 Hk1].
    destruct sdt_l_names2 as [Hn2 Hk2].
    destruct sdt_l_talg as [Hta Hc1].
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  oA dA fuelA M I s1 HdA Hs1) as SP.
    destruct SP as [Hnd [_ [_ [_ [_ Hsg]]]]].
    pose proof HIon as [Hsch [_ [_ [Hge _]]]].
    (* generators *)
    assert (HG : forall g,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) g ->
      exists v w,
        Spec.base_transform.tf_gen_img Gen_eq_dec (Spec.sigma_trans.sto_trans t) g
          = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
          (Spec.sd_counit.sdo_trans k) v = inl w /\
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (Spec.sigma_tables.sgt_out_pres s1) w (Spec.base_term.t_gen g)).
    { intros g [e2 Hg].
      assert (HgI : In g (map fst (Spec.base_instance.inst_gens I))).
      { rewrite <- Hn1. apply in_map_iff. exists (g, e2). split; [reflexivity|exact Hg]. }
      pose proof HgI as HgI'. apply in_map_iff in HgI'.
      destruct HgI' as [[g0 e] [Eg HinI]]. cbn [fst] in Eg. subst g0.
      destruct (sdt_first_keys_cover Gen_eq_dec _ g e HinI) as [e0 Hfk].
      destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I u
                  g e0 Hu) as [Esrc [_ Him]].
      destruct (Him Hfk) as [x [Hx Hux]]. rewrite Eus in Hx.
      destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                  oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u) t g Ht)
        as [v [v' [Hv [Hmv Htv]]]].
      { rewrite Esrc. exact HgI. }
      rewrite Hux in Hv. injection Hv as <-. simpl in Hmv. injection Hmv as <-.
      destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  oA dA fuelA M I s1 g e0 Hs1 Hfk) as [e' [x' [tg [Hme [Hx' Hrow]]]]].
      rewrite Hx in Hx'. injection Hx' as <-.
      assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec
                            (Spec.sigma_tables.sgt_out_tables s1) e')).
      { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
      assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
      { rewrite <- Hsch. exact (Hge g e0 (sdt_first_keys_in Gen_eq_dec _ _ Hfk)). }
      assert (Hrow2 : In ((e0, x), e0) (Spec.delta_inst.dlo_rows K)).
      { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                        M _ _ K (e0, x) e0 HK)).
        split; [exact He0|]. exists e', x. split; [exact Hme|].
        split; [exact Hxe|reflexivity]. }
      assert (HP2 : In (e0, x) (map fst (Spec.base_instance.inst_gens
                                          (Spec.sigma_tables.sgt_out_pres s2)))).
      { rewrite Hn2. apply in_map_iff. exists ((e0, x), e0).
        split; [reflexivity|exact Hrow2]. }
      apply in_map_iff in HP2. destruct HP2 as [[r3 e3] [Er3 HP2]].
      cbn [fst] in Er3. subst r3.
      rewrite <- Eks in HP2.
      destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oB dB fuelB M
                  _ _ _ k (e0, x) e3 Hk HP2) as [w [Hw1 Hw2]].
      cbn [snd] in Hw1.
      destruct (sdt_assoc_some Gen_eq_dec _ g e2 Hg) as [en Ea].
      destruct (Hsg g en (sdt_gen_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec _ g en Ea))
        as [x2 [r [Hx2 [Hrow' Hpr]]]].
      rewrite Hx in Hx2. injection Hx2 as <-.
      rewrite (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ Hnd Hrow') in Hw1.
      injection Hw1 as <-.
      exists (Spec.base_term.t_gen (e0, x)), r. split; [exact Htv|]. split.
      - cbn [Spec.base_transform.tf_apply]. rewrite Hw2. reflexivity.
      - unfold Spec.base_saturate_correct.pres_provable in *.
        apply Spec.base_decide_sound.pv_symm. exact Hpr. }
    (* labelled nulls *)
    assert (HS : forall s,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
      exists v w,
        Spec.base_transform.tf_sk_img Sk_eq_dec (Spec.sigma_trans.sto_trans t) s
          = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
          (Spec.sd_counit.sdo_trans k) v = inl w /\
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (Spec.sigma_tables.sgt_out_pres s1) w (Spec.base_term.t_sk s)).
    { intros s [ty Hs].
      destruct (sdt_assoc_some Sk_eq_dec _ s ty Hs) as [ty' Ea].
      pose proof Hs as HsI. rewrite Hk1 in HsI.
      destruct (sdt_first_keys_cover Sk_eq_dec _ s ty HsI) as [ty0 Hfk].
      pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I u
                    s ty0 Hu Hfk) as Hu1.
      destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Esrc _].
      destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                  oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u) t s Ht)
        as [v [v' [Hv [Hmv Htv]]]].
      { rewrite Esrc. apply in_map_iff. exists (s, ty). split; [reflexivity|exact HsI]. }
      rewrite Hu1 in Hv. injection Hv as <-. simpl in Hmv. injection Hmv as <-.
      assert (Hin' : In (s, ty0) (Spec.base_saturate.first_keys Sk_eq_dec
                       (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s1)))).
      { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
        rewrite Hk1. exact Hfk. }
      pose proof (Proofs.base_talg.talg_of_null_gens_proof
                    _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                    _ _ _ _ s ty0 Hta Hin') as Hm.
      rewrite <- Hk2, <- Eks in Hm.
      destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oB dB fuelB M
                  _ _ _ k (inl s) ty0 Hk Hm) as [w [Hw1 Hw2]].
      simpl in Hw1. injection Hw1 as <-.
      exists (Spec.base_term.t_sk (inl s)), (Spec.base_term.t_sk s).
      split; [exact Htv|]. split.
      - cbn [Spec.base_transform.tf_apply]. rewrite Hw2. reflexivity.
      - exact (sdt_sk_refl V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec _ s ty' Ea). }
    (* the composite *)
    assert (Edm : Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans t)
                  = Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans k))
      by (rewrite Etdst, Eksrc; reflexivity).
    destruct (sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                PresM_eq_dec (Spec.sigma_trans.sto_trans t)
                (Spec.sd_counit.sdo_trans k) Edm) as [c Hc].
    { intros [g e] Hp. rewrite Etsrc in Hp.
      destruct (HG g (ex_intro _ e Hp)) as [v [w [H1 [H2 _]]]].
      exists v, w. split; assumption. }
    { intros [s ty] Hp. rewrite Etsrc in Hp.
      destruct (HS s (ex_intro _ ty Hp)) as [v [w [H1 [H2 _]]]].
      exists v, w. split; assumption. }
    exists u, t, k, c.
    split; [exact Hu|]. split; [exact Ht|]. split; [exact Hk|]. split; [exact Hc|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
      as [Ecs [Ecd [Hcg Hcs]]].
    rewrite Etsrc in Hcg, Hcs.
    unfold Spec.sd_natural.tf_prov_same.
    rewrite Ecs, Etsrc, Ecd, Ekdst.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg g Hg) as [v [w [H1 [H2 H3]]]].
      destruct (HG g Hg) as [v0 [w0 [H1' [H2' H3']]]].
      rewrite H1 in H1'. injection H1' as <-.
      rewrite H2 in H2'. injection H2' as <-.
      exists w, (Spec.base_term.t_gen g). split; [exact H3|]. split.
      + apply Proofs.base_transform_id_comp.tf_id_gen_some. exact Hg.
      + exact H3'.
    - intros s Hs.
      destruct (Hcs s Hs) as [v [w [H1 [H2 H3]]]].
      destruct (HS s Hs) as [v0 [w0 [H1' [H2' H3']]]].
      rewrite H1 in H1'. injection H1' as <-.
      rewrite H2 in H2'. injection H2' as <-.
      exists w, (Spec.base_term.t_sk s). split; [exact H3|]. split.
      + apply Proofs.base_transform_id_comp.tf_id_sk_some. exact Hs.
      + exact H3'.
  Qed.

End Left.

Definition sd_triangle_left_proof : Spec.sd_triangles.sd_triangle_left.
Proof.
  unfold Spec.sd_triangles.sd_triangle_left. intros.
  eapply sdt_left; eassumption.
Qed.

(* ================================================================== *)
(* The second triangle law (sd-3, right law): reduced to five gap     *)
(* Props, each one fact about the computations.                *)
(* ================================================================== *)

(* A generator of P provably equals itself. *)
Lemma sdt_gen_refl {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) g en :
  Spec.base_term_type.assoc_lookup Gend g (Spec.base_instance.inst_gens P)
    = Some en ->
  Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P (Spec.base_term.t_gen g) (Spec.base_term.t_gen g).
Proof.
  intro H. unfold Spec.base_saturate_correct.pres_provable.
  apply Spec.base_decide_sound.pv_refl with (s := inr en).
  - intros x s0 [].
  - unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory.
    cbn [Spec.base_decide_cong.kb_sort].
    rewrite (Proofs.sigma_types_if_eqs.ks_gen_some
               (Spec.base_collage.inst_collage P) g en H).
    reflexivity.
Qed.

(* Delta on a transform: when it finishes and what it gives.  Same
   proofs as Proofs/sd_natural.v section 4 (the sdn_dt lemmas), restated here
   with full names because that file is another row's. *)
Section RightDeltaTrans.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}
  {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}
  {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}
  {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}
  {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}
  {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
  {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}
  {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}
  {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
  {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
  {Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}}
  {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
  {Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}}
  {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.

Local Abbreviation DT := (Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
Local Abbreviation DTG := (Spec.delta_trans.delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec).
Local Abbreviation DTK := (Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation DI1 := (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec).
Local Abbreviation DI2 := (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).

Lemma sdt_r_dt_ok M h J1 A1 J2 A2 o1 o2 :
  DI1 M J1 A1 = Spec.delta_inst.dl_ok o1 ->
  DI2 M J2 A2 = Spec.delta_inst.dl_ok o2 ->
  (forall p, In p (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres o1)) ->
     exists b, DTG h J1 J2 p = Spec.delta_trans.dtr_ok b) ->
  (forall p, In p (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres o1)) ->
     exists b, DTK h J1 J2 A2 p = Spec.delta_trans.dtr_ok b) ->
  exists dh, DT M h J1 A1 J2 A2 = Spec.delta_trans.dtr_ok dh /\
    Spec.delta_trans.dto_src dh = o1 /\ Spec.delta_trans.dto_dst dh = o2 /\
    Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres o1 /\
    Spec.base_transform.tf_dst (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres o2.
Proof.
  intros E1 E2 HG HK.
  destruct (Proofs.delta_functor.df_dt_map_total (DTG h J1 J2) _ HG) as [gs Hgs].
  destruct (Proofs.delta_functor.df_dt_map_total (DTK h J1 J2 A2) _ HK) as [ss Hss].
  eexists. split.
  - unfold Spec.delta_trans.delta_trans. rewrite E1.
    cbn [Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src]. rewrite E2.
    cbn [Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_dst]. rewrite Hgs.
    cbn [Spec.delta_trans.dt_bind]. rewrite Hss.
    cbn [Spec.delta_trans.dt_bind]. reflexivity.
  - cbn. repeat split.
Qed.

Lemma sdt_r_dt_gen_img M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = Spec.delta_trans.dtr_ok dh ->
  forall p, In p (Spec.base_instance.inst_gens
                    (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh))) ->
  exists b, DTG h J1 J2 p = Spec.delta_trans.dtr_ok b /\
    Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.delta_trans.dto_trans dh) (fst p) = Some (snd b).
Proof.
  intros H p Hp.
  destruct (Proofs.delta_functor.df_dt_inv H) as [o1 [o2 [gs [ss [E1 [E2 [Hg [Hk ->]]]]]]]].
  cbn in Hp |- *.
  destruct (Proofs.delta_functor.df_dt_map_some _ _ _ Hg p Hp) as [b Hb].
  exists b. split; [exact Hb|].
  unfold Spec.base_transform.tf_gen_img. cbn.
  exact (Proofs.delta_functor.df_dt_map_lookup
           (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) _ _ _ Hg
           (Proofs.delta_functor.df_dtg_key h J1 J2)
           (Proofs.delta_functor.df_dtg_fst h J1 J2) p b Hp Hb).
Qed.

Lemma sdt_r_dt_sk_img M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = Spec.delta_trans.dtr_ok dh ->
  forall p, In p (Spec.base_instance.inst_sks
                    (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh))) ->
  exists b, DTK h J1 J2 A2 p = Spec.delta_trans.dtr_ok b /\
    Spec.base_transform.tf_sk_img
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
      (Spec.delta_trans.dto_trans dh) (fst p) = Some (snd b).
Proof.
  intros H p Hp.
  destruct (Proofs.delta_functor.df_dt_inv H) as [o1 [o2 [gs [ss [E1 [E2 [Hg [Hk ->]]]]]]]].
  cbn in Hp |- *.
  destruct (Proofs.delta_functor.df_dt_map_some _ _ _ Hk p Hp) as [b Hb].
  exists b. split; [exact Hb|].
  unfold Spec.base_transform.tf_sk_img. cbn.
  exact (Proofs.delta_functor.df_dt_map_lookup
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) _ _ _ Hk
           (Proofs.delta_functor.df_dtk_key h J1 J2 A2)
           (Proofs.delta_functor.df_dtk_fst h J1 J2 A2) p b Hp Hb).
Qed.

End RightDeltaTrans.
Section Right.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable PresM_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen
                      (Spec.base_talg.talg_gen Sk Att2) Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable fk_var : V.
  Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Variable fuelJ : nat.
  Variable oA : Spec.base_diverge_guard.diverge_opts.
  Variable dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk Att2) Obj).
  Variable fuelA : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj.
  Variable D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj.
  Variable s : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj.
  Variable HMok : Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M.
  Variable HMr : Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M.
  Variable HJon : Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J.
  Variable HdJ : Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ.
  Variable HdA : Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec dA.
  Variable HJT : Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT.
  Variable HJA : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA.
  Variable HD : Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D.
  Variable Hs : Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s.
  Variable GU : sdt_gap_unit_delta.
  Variable GG : sdt_gap_dt_gens.
  Variable GS : sdt_gap_dt_sks.
  Variable GGB : sdt_gap_dt_gen_back.

  (* sigma_M(D) has D's generator names and D's labelled nulls. *)
  Lemma sdt_r_names :
    map fst (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s))
      = map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres D)) /\
    Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s)
      = Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D).
  Proof.
    exact (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
             Att1_eq_dec M (Spec.delta_inst.dlo_pres D) _
             (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D) s Hs)).
  Qed.

  Lemma sdt_r_Dpres :
    Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres D)
      = Spec.delta_inst.dlo_rows D /\
    Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D)
      = Spec.base_talg.talg_sks JA.
  Proof.
    exact (Proofs.delta_functor.df_delta_inst_pres
             _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D HD).
  Qed.

  Lemma sdt_r_counit_gens :
    forall p, In p (Spec.base_instance.inst_gens
                      (Spec.sigma_tables.sgt_out_pres s)) ->
      exists t, Spec.base_saturate.sat_repr JT (snd (fst p)) = Some t.
  Proof.
    intros [r e2] Hin. cbn [fst].
    destruct sdt_r_names as [Hn _]. destruct sdt_r_Dpres as [EDg _].
    assert (Hr : In r (map fst (Spec.delta_inst.dlo_rows D))).
    { rewrite <- EDg, <- Hn. apply in_map_iff. exists (r, e2).
      split; [reflexivity|exact Hin]. }
    apply in_map_iff in Hr. destruct Hr as [[r' en] [Er Hrin]]. cbn [fst] in Er. subst r'.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D r en HD) Hrin)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r. cbn [snd].
    exact (Proofs.sat_repr_total.sat_repr_total_proof _ _ _ _ _ _ _ _ _ _ _ _ _ Hx).
  Qed.

  Lemma sdt_r_counit_sks :
    forall p, In p (Spec.base_instance.inst_sks
                      (Spec.sigma_tables.sgt_out_pres s)) ->
      (exists s0, fst p = inl s0) \/
      (exists x a t, fst p = inr (x, a) /\
         Spec.base_saturate.sat_repr JT x = Some t).
  Proof.
    intros [y ty] Hin. cbn [fst].
    destruct sdt_r_names as [_ Hk]. destruct sdt_r_Dpres as [_ EDs].
    rewrite Hk, EDs in Hin.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJA) as [Hdecl _].
    pose proof (Hdecl y ty Hin) as Hy.
    destruct y as [s0|[x a]].
    - left. exists s0. reflexivity.
    - right. unfold Spec.talg_gens_exact.talg_gen_declared in Hy.
      destruct Hy as [en [_ [Hx _]]].
      destruct (Proofs.sat_repr_total.sat_repr_total_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as [t0 Ht0].
      exists x, a, t0. split; [reflexivity|exact Ht0].
  Qed.

  (* (G5) holds: the counit sends the null y to J's reprT of y, and
     intoY of that is the generator y of JA again. *)
  Lemma sdt_r_sk_back :
    forall k,
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA
    = Spec.sd_counit.sdr_ok k ->
    forall y ty p b,
      In (y, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D)) ->
      fst p = inl y ->
      Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Gen Sk Obj
        Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Gen_eq_dec Sk_eq_dec
        (Spec.sd_counit.sdo_trans k) (Spec.sigma_tables.sgt_out_tables s) JT JA p
      = Spec.delta_trans.dtr_ok b ->
      snd b = Spec.base_term.t_sk y.
  Proof.
    intros k Hk y ty [y0 ty0] b Hy Ey Hb. cbn [fst] in Ey. subst y0.
    destruct (sdt_counit_finishes V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA D s HD Hs
                sdt_r_counit_gens sdt_r_counit_sks) as [k' [Hk' [_ Eks]]].
    rewrite Hk in Hk'. injection Hk' as Ekk. subst k'.
    assert (Hin : In (y, ty) (Spec.base_instance.inst_sks
                    (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)))).
    { rewrite Eks. destruct sdt_r_names as [_ Hk1]. rewrite Hk1. exact Hy. }
    destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA k y ty Hk Hin) as [t [Ht Hkt]].
    destruct sdt_r_Dpres as [_ EDs]. rewrite EDs in Hy.
    assert (Hmem : Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec y
                     (Spec.base_talg.talg_sks JA) = true).
    { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk_eq_dec y _)).
      exists ty. exact Hy. }
    unfold Spec.delta_trans.delta_trans_sk in Hb. cbn [fst] in Hb.
    cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
         Spec.delta_trans.dt_of_src] in Hb.
    cbn [Spec.base_transform.tf_apply] in Hb. rewrite Hkt in Hb.
    destruct y as [s0|[x a]].
    - cbn [Spec.delta_inst.delta_reprT] in Ht. injection Ht as <-.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option] in Hb.
      unfold Spec.base_talg.talg_sk_value in Hb. rewrite Hmem in Hb.
      cbn in Hb. injection Hb as <-. reflexivity.
    - cbn [Spec.delta_inst.delta_reprT] in Ht.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er;
        cbn in Ht; [|discriminate].
      injection Ht as <-.
      pose proof (Proofs.talg_nf_sorts.talg_nf_sorts_repr_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HJT Er) as Hnf.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind] in Hb.
      rewrite Hnf in Hb.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind] in Hb.
      unfold Spec.base_talg.talg_att_value in Hb. rewrite Hmem in Hb.
      cbn in Hb. injection Hb as <-. reflexivity.
  Qed.

  Lemma sdt_right :
    exists u k e c,
      (* u = unit at D, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
      = Spec.sd_unit.sdu_ok u /\
      (* k = counit at J, block A *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* e = delta_M(k), on k's source tables and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2)
        Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M (Spec.sd_counit.sdo_trans k)
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_counit.sdo_sigma k))
        (Spec.sigma_tables.sgt_out_talg (Spec.sd_counit.sdo_sigma k))
        JT JA
      = Spec.delta_trans.dtr_ok e /\
      (* c = u; e *)
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
        PresM_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans e)
      = inl c /\
      (* c is the identity on D *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec En1_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.delta_inst.dlo_pres D)).
  Proof.
    destruct (GU V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s HMok HMr HJon HdJ HdA HJT HJA HD Hs) as [K HK].
    destruct (sd_unit_after_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                oA dA fuelA M (Spec.delta_inst.dlo_pres D) s K Hs HK) as [u Hu].
    destruct (sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                oA dA fuelA M (Spec.delta_inst.dlo_pres D) s K u Hs HK Hu)
      as [Eus Eud].
    destruct (sdt_counit_finishes V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA D s HD Hs
                sdt_r_counit_gens sdt_r_counit_sks) as [k [Hk [_ Eks]]].
    destruct (sdt_r_dt_ok M (Spec.sd_counit.sdo_trans k) (Spec.sigma_tables.sgt_out_tables s) (Spec.sigma_tables.sgt_out_talg s) JT JA K D HK HD
                (GG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s HMok HMr HJon HdJ HdA HJT HJA HD Hs k K Hk HK) (GS V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s HMok HMr HJon HdJ HdA HJT HJA HD Hs k K Hk HK))
      as [e [He [_ [_ [Ets Etd]]]]].
    destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Esrc [Edst _]].
    rewrite Eud in Edst.
    destruct sdt_r_Dpres as [EDg EDs].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec M _ _ K HK)
      as [EKg EKs].
    (* generators: g goes to (en, sat_gen sT g) and back to g *)
    assert (HG : forall g,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres D)) g ->
      exists v,
        Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.sd_unit.sdu_out_trans u) g
          = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
          (Spec.delta_trans.dto_trans e) v = inl (Spec.base_term.t_gen g)).
    { intros g [e0 Hg].
      pose proof Hg as HgR. rewrite EDg in HgR.
      destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                  _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D g e0 HD) HgR)
        as [He0 [en2 [x [_ [_ Eg]]]]].
      destruct (sdt_first_keys_cover (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) _ g e0 Hg) as [e1 Hfk].
      assert (E1 : e1 = e0).
      { pose proof (sdt_first_keys_in (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) _ _ Hfk) as H1. rewrite EDg in H1.
        destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                    _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ D g e1 HD) H1)
          as [_ [_ [x' [_ [_ Eg']]]]].
        rewrite Eg in Eg'. injection Eg' as E _. symmetry. exact E. }
      subst e1.
      destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                  oA dA fuelA M (Spec.delta_inst.dlo_pres D) u g e0 Hu)
        as [_ [_ Him]].
      destruct (Him Hfk) as [x1 [Hx1 Hux]]. rewrite Eus in Hx1.
      destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                  _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                  oA dA fuelA M (Spec.delta_inst.dlo_pres D) s g e0 Hs Hfk)
        as [e' [x' [tg [Hme [Hx' Hrow]]]]].
      rewrite Hx1 in Hx'. injection Hx' as <-.
      assert (Hxe : In x1 (Spec.base_saturate.sat_en En2_eq_dec (Spec.sigma_tables.sgt_out_tables s) e')).
      { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
      assert (HrowK : In ((e0, x1), e0) (Spec.delta_inst.dlo_rows K)).
      { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                        Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                        M _ _ K (e0, x1) e0 HK)).
        split; [exact He0|]. exists e', x1. split; [exact Hme|].
        split; [exact Hxe|reflexivity]. }
      assert (HpK : In ((e0, x1), e0) (Spec.base_instance.inst_gens
                         (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans e)))).
      { rewrite Ets, EKg. exact HrowK. }
      destruct (sdt_r_dt_gen_img _ _ _ _ _ _ e He _ HpK) as [b [Hb Hib]].
      pose proof (GGB V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dJ fuelJ oA dA fuelA M J JT JA D s HMok HMr HJon HdJ HdA HJT HJA HD Hs k Hk g e0 x1 ((e0, x1), e0) b Hg Hx1 eq_refl Hb) as Eb.
      exists (Spec.base_term.t_gen (e0, x1)). split; [exact Hux|].
      cbn [Spec.base_transform.tf_apply]. cbn [fst] in Hib. rewrite Hib, Eb.
      reflexivity. }
    (* labelled nulls: y goes to inl y and back to y *)
    assert (HS : forall y,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D)) y ->
      exists v,
        Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (Spec.sd_unit.sdu_out_trans u) y
          = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
          (Spec.delta_trans.dto_trans e) v = inl (Spec.base_term.t_sk y)).
    { intros y [ty Hy].
      destruct (sdt_first_keys_cover (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) _ y ty Hy) as [ty0 Hfk].
      pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                    En2_eq_dec Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                    oA dA fuelA M (Spec.delta_inst.dlo_pres D) u y ty0 Hu Hfk) as Hu1.
      pose proof Hs as Hs'. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in Hs'.
      destruct Hs' as [_ [Hc [_ [_ Hta]]]].
      destruct sdt_r_names as [_ Hk1].
      assert (Hin' : In (y, ty0) (Spec.base_saturate.first_keys (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                       (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s)))).
      { rewrite Hc. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
        rewrite Hk1. exact Hfk. }
      pose proof (Proofs.base_talg.talg_of_null_gens_proof
                    _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                    _ _ _ _ y ty0 Hta Hin') as Hm.
      assert (HpK : In (inl y, ty0) (Spec.base_instance.inst_sks
                         (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans e)))).
      { rewrite Ets, EKs. exact Hm. }
      destruct (sdt_r_dt_sk_img _ _ _ _ _ _ e He _ HpK) as [b [Hb Hib]].
      pose proof (sdt_r_sk_back k Hk y ty (inl y, ty0) b Hy eq_refl Hb) as Eb.
      exists (Spec.base_term.t_sk (inl y)). split; [exact Hu1|].
      cbn [Spec.base_transform.tf_apply]. cbn [fst] in Hib. rewrite Hib, Eb.
      reflexivity. }
    (* the composite *)
    assert (Edm : Spec.base_transform.tf_dst (Spec.sd_unit.sdu_out_trans u)
                  = Spec.base_transform.tf_src (Spec.delta_trans.dto_trans e))
      by (rewrite Edst, Ets; reflexivity).
    destruct (sdt_tf_comp_ok (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
                PresM_eq_dec (Spec.sd_unit.sdu_out_trans u)
                (Spec.delta_trans.dto_trans e) Edm) as [c Hc].
    { intros [g e0] Hp. rewrite Esrc in Hp.
      destruct (HG g (ex_intro _ e0 Hp)) as [v [H1 H2]].
      exists v, (Spec.base_term.t_gen g). split; assumption. }
    { intros [y ty] Hp. rewrite Esrc in Hp.
      destruct (HS y (ex_intro _ ty Hp)) as [v [H1 H2]].
      exists v, (Spec.base_term.t_sk y). split; assumption. }
    exists u, k, e, c.
    split; [exact Hu|]. split; [exact Hk|]. split; [rewrite Eks; exact He|]. split; [exact Hc|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc)
      as [Ecs [Ecd [Hcg Hcs]]].
    rewrite Esrc in Hcg, Hcs.
    unfold Spec.sd_natural.tf_prov_same.
    rewrite Ecs, Esrc, Ecd, Etd.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg g Hg) as [v [w [H1 [H2 H3]]]].
      destruct (HG g Hg) as [v0 [H1' H2']].
      assert (Ew : w = Spec.base_term.t_gen g) by congruence. subst w.
      exists (Spec.base_term.t_gen g), (Spec.base_term.t_gen g).
      split; [exact H3|]. split.
      + apply Proofs.base_transform_id_comp.tf_id_gen_some. exact Hg.
      + destruct Hg as [en Hg].
        destruct (sdt_assoc_some (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) _ g en Hg) as [en' Ea].
        exact (sdt_gen_refl V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec En1_eq_dec _ g en' Ea).
    - intros y Hy.
      destruct (Hcs y Hy) as [v [w [H1 [H2 H3]]]].
      destruct (HS y Hy) as [v0 [H1' H2']].
      assert (Ew : w = Spec.base_term.t_sk y) by congruence. subst w.
      exists (Spec.base_term.t_sk y), (Spec.base_term.t_sk y).
      split; [exact H3|]. split.
      + apply Proofs.base_transform_id_comp.tf_id_sk_some. exact Hy.
      + destruct Hy as [ty Hy].
        destruct (sdt_assoc_some (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) _ y ty Hy) as [ty' Ea].
        exact (sdt_sk_refl V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec En1_eq_dec _ y ty' Ea).
  Qed.

End Right.

(* (G5) is proved. *)
Lemma sdt_gap_dt_sk_back_proof : sdt_gap_dt_sk_back.
Proof.
  unfold sdt_gap_dt_sk_back. intros.
  eapply sdt_r_sk_back; eassumption.
Qed.

(* The right law, from the four open gaps (G1)-(G4). *)
Lemma sd_triangle_right_from :
  sdt_gap_unit_delta -> sdt_gap_dt_gens -> sdt_gap_dt_sks ->
  sdt_gap_dt_gen_back ->
  Spec.sd_triangles.sd_triangle_right.
Proof.
  intros GU GG GS GGB.
  unfold Spec.sd_triangles.sd_triangle_right. intros.
  eapply sdt_right; eassumption.
Qed.

(* The right law, with the four gaps discharged. *)
From CqlCoq Require Import Proofs.sd_tri_gap_unit_delta Proofs.sd_tri_gap_dt_gens
  Proofs.sd_tri_gap_dt_sks Proofs.sd_tri_gap_dt_gen_back.

Definition sd_triangle_right_proof : Spec.sd_triangles.sd_triangle_right :=
  sd_triangle_right_from
    Proofs.sd_tri_gap_unit_delta.sdt_gap_unit_delta_proof
    Proofs.sd_tri_gap_dt_gens.sdt_gap_dt_gens_proof
    Proofs.sd_tri_gap_dt_sks.sdt_gap_dt_sks_proof
    Proofs.sd_tri_gap_dt_gen_back.sdt_gap_dt_gen_back_proof.
