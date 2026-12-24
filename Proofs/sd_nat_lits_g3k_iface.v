(* sd-natural (repair r1): G3L' -- the gap G3L with the
   equations conjunct read with the literals of M declared.

   G3L (Proofs.sd_nat_lits_gaps.sdnl_gap_sigma_valid) is false
   (Examples/sd_natural_g3l_break.v, g3l_not_sigma_valid): a derivation in
   I2 may pass through a literal of M (an attribute image, or an equation
   of M's source schema) that occurs in neither compared term, and whose
   type has no closed term in Sigma_M(I2).  G3L'
   (Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K) concludes
   sdnl_tf_valid_lits_K (sdnl_M_lits M) (sto_trans s) instead: the same
   five conjuncts, the last one read with pu_eq_with... (sdnl_M_lits M).

   Steps 1-7 are the proved steps of Proofs/sd_nat_lits_g3_iface.v, used
   directly.  Step 8 is replaced by sdnl_g3_step_eq_K (open): the eq step
   with K = sdnl_M_lits M on the target side.  The assembly
   sdnl_g3k_assembly: sdnl_g3_step_eq_K -> G3L' is proved. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_mapping Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_transform
  Spec.sigma_pres Spec.pi_inst.
From CqlCoq Require Spec.sigma_trans Spec.sd_natural Spec.sd_natural_lits
  Spec.pi_universal Spec.map_respects_lits Spec.base_transform_id_comp
  Spec.base_transform_check Spec.base_instance_check
  Proofs.sd_nat_lits_gaps Proofs.sd_nat_lits_wk Proofs.sd_nat_lits_g3_iface
  Proofs.sd_nat_lits_g3_pres_keys Proofs.sd_nat_lits_g3_names
  Proofs.sd_nat_lits_g3_sort_decl Proofs.sd_nat_lits_g3_lits_incl
  Proofs.sd_nat_lits_g3_eq_names Proofs.sd_nat_lits_g3_commute.
Import Proofs.sd_nat_lits_g3_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Step 8, repaired.                                                   *)
(* ------------------------------------------------------------------ *)

(* a = b provable in I with the accepted literals of a, b declared
   (js = []); then M(a) = M(b) provable in J = Sigma_M(I) with the
   accepted literals of M(a), M(b) and ALL of sdnl_M_lits M declared
   (js = sdnl_M_lits M: the literals of M's attribute images and of the
   equations of M's source schema).
   Route (the sub-step 8a of the old comment, with K fixed): induction on
   the provable derivation in pu_th_with I [] [a; b], carrying the
   invariant "every literal of the current pair is accepted in I's
   collage sorts or occurs in I's collage equations".  Cases:
     typeside equation  -> the same equation in J's collage (one typeside);
     instance equation  -> its translation is in inst_eqs J (sigma_pres);
     schema equation    -> map_respects_lits, then declare_monotone from the
                           equation's own literals (term_objs of the
                           translated sides: S-equation literals plus
                           attribute-image literals, all in sdnl_M_lits M)
                           to sdnl_M_lits M ++ lits(M a, M b) ++ J's own;
     declared o = o     -> an accepted literal of a or b, translated to a
                           literal of M a or M b (step_lits_incl);
     refl/sym/trans/cong/subst -> rebuilt; substitution instances are
                           translated terms; a literal in a substituted
                           closed term of I is one of: I's collage
                           equations (translated into J's, or an S-equation
                           literal in K), or lits(a, b).
   Mirror: Proofs/sigma_pointwise_types_pres.v (pa_pres_core),
   Proofs/map_trans_respects_core.v, Proofs/sigma_pw_trans_prov.v,
   Proofs/prov_eq_cong_declared.v, Proofs/declare_monotone.v.
   Estimate: 400-600 lines; split before proving (8a-i: the plain
   translation of provable in pi_dec_collage I L into pi_dec_collage J
   (L' ++ K) for any accepted L, L' with lits-inclusion; 8a-ii: the
   L = accepted lits of a, b instance).
   Why sdnl_M_lits also holds the S-equation literals: an S-equation
   c(x) = isx("five") puts "five" into I2's collage (kb_obj_entries), so
   a derivation in I2 may pass through "five" without M's attribute
   images holding it (M c = t, M d = f, T with no equation).  Not checked
   in Coq; it is the isx_mid break with the literal moved from M's image
   into S's equation.  Including those literals only weakens the
   conclusion. *)
Definition sdnl_g3_step_eq_K : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (a b : term V Ty Sym Fk1 Att1 Gen Sk Obj)
         (a' b' : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (map_src M) I ->
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec I [] a b ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a = tr_ok a' ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M b = tr_ok b' ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec J (Proofs.sd_nat_lits_wk.sdnl_M_lits M) a' b'.

(* ------------------------------------------------------------------ *)
(* Assembly: the seven proved steps and step_eq_K give G3L'.          *)
(* ------------------------------------------------------------------ *)

Lemma sdnl_g3k_assembly :
  sdnl_g3_step_eq_K ->
  Proofs.sd_nat_lits_wk.sdnl_gap_sigma_valid_K.
Proof.
  intros S8.
  pose proof Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_shape_proof as S1.
  pose proof Proofs.sd_nat_lits_g3_pres_keys.sdnl_g3_step_pres_keys_proof as S2.
  pose proof Proofs.sd_nat_lits_g3_names.sdnl_g3_step_names_proof as S3.
  pose proof Proofs.sd_nat_lits_g3_sort_decl.sdnl_g3_step_sort_decl_proof as S4.
  pose proof Proofs.sd_nat_lits_g3_lits_incl.sdnl_g3_step_lits_incl_proof as S5.
  pose proof Proofs.sd_nat_lits_g3_eq_names.sdnl_g3_step_eq_names_proof as S6.
  pose proof Proofs.sd_nat_lits_g3_commute.sdnl_g3_step_commute_proof as S7.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var o1 d1 fuel1 o2 d2 fuel2
    M h s Hm Hresp Hon1 Hon2 Hh _ _ Hst.
  destruct (S1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
              Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
              o1 d1 fuel1 o2 d2 fuel2 M h s Hst)
    as [Hp1 [Hp2 [Hgi Hsi]]].
  set (T := Spec.sigma_trans.sto_trans s) in *.
  destruct (S2 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen1_eq_dec M _ _ Hp1)
    as [Hsk1 [Hk1 [_ [Hmt1 Heq1]]]].
  destruct (S2 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen2_eq_dec M _ _ Hp2)
    as [Hsk2 [_ [Hk2 _]]].
  destruct Hh as [[Htg Hts] [[Hng Hns] [Hsg [Hss Hre]]]].
  (* The image of a declared generator / null of P1 under T. *)
  assert (Gimg : forall g v, has_key (inst_gens (tf_src T)) g ->
            tf_gen_img Gen1_eq_dec T g = Some v ->
            exists v0, has_key (inst_gens (tf_src h)) g /\
              tf_gen_img Gen1_eq_dec h g = Some v0 /\
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v).
  { intros g v Hg Hv. pose proof (Hk1 g Hg) as Hg0.
    destruct (Hgi g Hg0) as [v0 [u [H1 [H2 H3]]]].
    rewrite Hv in H3. injection H3 as <-. exists v0. auto. }
  assert (Simg : forall k v, has_key (inst_sks (tf_src T)) k ->
            tf_sk_img Sk1_eq_dec T k = Some v ->
            exists v0, has_key (inst_sks (tf_src h)) k /\
              tf_sk_img Sk1_eq_dec h k = Some v0 /\
              map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v).
  { intros k v Hk Hv. rewrite Hsk1 in Hk.
    destruct (Hsi k Hk) as [v0 [u [H1 [H2 H3]]]].
    rewrite Hv in H3. injection H3 as <-. exists v0. auto. }
  (* names of an image of h translate to names of P2 *)
  assert (Nm : forall v0 v,
            Spec.base_transform_id_comp.tm_names_in
              (inst_gens (tf_dst h)) (inst_sks (tf_dst h)) v0 ->
            map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v0 = tr_ok v ->
            Spec.base_transform_id_comp.tm_names_in
              (inst_gens (tf_dst T)) (inst_sks (tf_dst T)) v).
  { intros v0 v Hn Htr. rewrite Hsk2.
    exact (S3 _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec Att1_eq_dec M
             _ _ _ v0 v Hk2 Hn Htr). }
  unfold Proofs.sd_nat_lits_wk.sdnl_tf_valid_lits_K.
  split; [|split; [|split; [|split]]].
  - (* total *)
    split.
    + intros g Hg. destruct (Hgi g (Hk1 g Hg)) as [v0 [u [_ [_ H]]]].
      exists u. exact H.
    + intros k Hk. rewrite Hsk1 in Hk.
      destruct (Hsi k Hk) as [v0 [u [_ [_ H]]]]. exists u. exact H.
  - (* names *)
    split.
    + intros g v Hg Hv. destruct (Gimg g v Hg Hv) as [v0 [Hg0 [H1 H2]]].
      exact (Nm v0 v (Hng g v0 Hg0 H1) H2).
    + intros k v Hk Hv. destruct (Simg k v Hk Hv) as [v0 [Hk0 [H1 H2]]].
      exact (Nm v0 v (Hns k v0 Hk0 H1) H2).
  - (* generator sorts *)
    intros g en v Hmt Hv.
    assert (Hg : has_key (inst_gens (tf_src T)) g)
      by (exists en; exact (Proofs.sd_nat_lits_g3_iface.sdnl_g3_maps_to_in _ _ _ Hmt)).
    destruct (Gimg g v Hg Hv) as [v0 [_ [H1 H2]]].
    destruct (Hmt1 g en Hmt) as [e [Hme Hen]].
    pose proof (Hsg g e v0 Hme H1) as Hsrt.
    destruct (Proofs.sd_nat_lits_g3_iface.sdnl_g3_sort_with S4 S5 _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M _ _ v0 v
                Hm Hon2 Hp2 H2) as [He _].
    exact (He e en Hsrt Hen).
  - (* null sorts *)
    intros k ty v Hmt Hv.
    assert (Hk : has_key (inst_sks (tf_src T)) k)
      by (exists ty; exact (Proofs.sd_nat_lits_g3_iface.sdnl_g3_maps_to_in _ _ _ Hmt)).
    destruct (Simg k v Hk Hv) as [v0 [_ [H1 H2]]].
    rewrite Hsk1 in Hmt.
    pose proof (Hss k ty v0 Hmt H1) as Hsrt.
    destruct (Proofs.sd_nat_lits_g3_iface.sdnl_g3_sort_with S4 S5 _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M _ _ v0 v
                Hm Hon2 Hp2 H2) as [_ Ht].
    exact (Ht ty Hsrt).
  - (* equations *)
    intros q Hq.
    destruct (Heq1 q Hq) as [q0 [Hq0 [Hl Hr]]].
    destruct (Hre q0 Hq0) as [l0 [r0 [[Hl0 Hr0] Hpe]]].
    destruct (S6 _ _ _ _ _ _ _ _ _ _ java_tys obj_test _ q0
                (proj2 Hon1) Hq0) as [Nl Nr].
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M h T _ _ _ _ l0
                Hgi Hsi Nl Hl Hl0) as [l [HTl Hl']].
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen1_eq_dec Sk1_eq_dec M h T _ _ _ _ r0
                Hgi Hsi Nr Hr Hr0) as [r [HTr Hr']].
    exists l, r. split; [split; [exact HTl | exact HTr]|].
    exact (S8 _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
             Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
             fk_var M _ _ l0 r0 l r Hm Hresp Hon2 Hp2 Hpe Hl' Hr').
Qed.

Print Assumptions sdnl_g3k_assembly.

(* The whole unit, from the one open step. *)
From CqlCoq Require Proofs.sd_nat_lits_sq_iface_k Proofs.sd_nat_lits_sq_unit_k.

Lemma sdnl_unit_from_step_eq_K :
  sdnl_g3_step_eq_K -> Spec.sd_natural_lits.sd_unit_natural_lits.
Proof.
  intros S8.
  exact (Proofs.sd_nat_lits_sq_iface_k.sdnl_unit_assembly_K3
           Proofs.sd_nat_lits_sq_unit_k.sdnl_unit_from_K_proof
           (sdnl_g3k_assembly S8)).
Qed.

Print Assumptions sdnl_unit_from_step_eq_K.
