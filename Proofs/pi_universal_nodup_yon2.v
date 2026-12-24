(* Proof of pun_yon_nf (Y2) of Proofs/pi_universal_nodup_yon_iface.v.
   Route: y(t)'s tables present y(t) (ytab_nf_compose_b.yb_presents), so
   the path fk_path p tt and the representative w of its row are provably
   equal in y(t); the transform y(t) -> J with tt |-> u (valid: u is a
   pun_path of J ending at t) carries that equation to J
   (prov_eq_transform_cong_proof); tf_apply of a path is pun_graft;
   pres_provable gives pu_eq_with JP [] (declare_monotone). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_transform
  Spec.pi_repr Spec.pi_inst Spec.prov_eq_transform_cong Spec.pi_universal
  Spec.declare_monotone.
From CqlCoq Require Proofs.pi_universal_nodup_yon_iface
  Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_iface
  Proofs.ytab_nf_compose_b Proofs.prov_eq_transform_cong Proofs.pi_repr
  Proofs.pi_fk_path_comp_reduce Proofs.base_saturate_correct
  Proofs.declare_monotone Proofs.base_term_type.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments Spec.base_term.h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments Spec.base_term.h_gen {Ty Sym Fk Att Gen Sk Obj} g.

Section YN.

Variables V Ty En Sym Fk Att GenJ SkJ Obj En1 Fk1 Att1 Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Notation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Notation ed := Spec.base_talg.empty_set_eq_dec.
Local Notation gen := (@Spec.base_term.t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

(* graft of a path is the path on u *)
Lemma yn_graft_path (u : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj) (p : list Fk) :
  Proofs.pi_universal_nodup_iface.pun_graft u (Spec.pi_repr.fk_path p gen)
  = Some (Spec.pi_repr.fk_path p u).
Proof.
  induction p as [|k p IH] using rev_ind.
  - reflexivity.
  - rewrite !Proofs.pi_repr.pr_fk_path_snoc. cbn [Proofs.pi_universal_nodup_iface.pun_graft].
    rewrite IH. reflexivity.
Qed.

Definition yn_tf (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (t : En)
    (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att GenJ SkJ Obj)
    (u : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj)
  : Spec.base_transform.transform V Ty En Sym Fk Att unit Empty_set GenJ SkJ Obj :=
  Spec.base_transform.Build_transform
    (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t)
    JP [(tt, u)] [].

Lemma yn_tf_apply S t JP u (p : list Fk) :
  Spec.base_transform.tf_apply ud ed (yn_tf S t JP u) (Spec.pi_repr.fk_path p gen)
  = inl (Spec.pi_repr.fk_path p u).
Proof.
  induction p as [|k p IH] using rev_ind.
  - reflexivity.
  - rewrite !Proofs.pi_repr.pr_fk_path_snoc. cbn [Spec.base_transform.tf_apply].
    rewrite IH. reflexivity.
Qed.

Lemma yn_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; [reflexivity|].
  cbn. destruct (dec k k0); [reflexivity|exact IH].
Qed.

Lemma yn_sl_gen (C : Spec.base_collage.collage V Ty En Sym Fk Att GenJ SkJ Obj) (g : GenJ) :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att GenJ SkJ Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    (Spec.base_term.h_gen g) (Spec.base_collage.kb_syms_of C)
  = option_map (fun v : En => ([], inr v)) (Spec.base_term_type.assoc_lookup GenJ_eq_dec g (Spec.base_collage.col_gens C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_gen (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) GenJ_eq_dec SkJ_eq_dec C g).
Qed.

Lemma yn_sl_fk (C : Spec.base_collage.collage V Ty En Sym Fk Att GenJ SkJ Obj) (k : Fk) :
  Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att GenJ SkJ Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    (Spec.base_term.h_fk k) (Spec.base_collage.kb_syms_of C)
  = option_map (fun v : En * En => ([inr (fst v)], inr (snd v)))
      (Spec.base_term_type.assoc_lookup Fk_eq_dec k (Spec.base_collage.col_fks C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_fk (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) GenJ_eq_dec SkJ_eq_dec C k).
Qed.

(* sort of a path of J *)
Lemma yn_path_sort
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj)
    (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att GenJ SkJ Obj)
    (Hsch : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M)
    (u : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj) (t : En) :
  Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP u t ->
  Spec.prov_eq_transform_cong.ptc_dst_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec JP u = Some (inr t).
Proof.
  intro H. induction H as [g t Hm | fk u t t' Hu IH Hf].
  - unfold Spec.prov_eq_transform_cong.ptc_dst_sort, Spec.base_decide_sound.sort_of.
    cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
         Spec.base_decide_free.kb_syms Spec.base_decide_cong.kb_sort].
    rewrite yn_sl_gen.
    assert (Hg : Spec.base_term_type.assoc_lookup GenJ_eq_dec g
                   (Spec.base_collage.col_gens (Spec.base_collage.inst_collage JP))
                 = Some t).
    { exact (Proofs.base_term_type.maps_to_lookup GenJ_eq_dec _ _ _ Hm). }
    rewrite Hg.
    reflexivity.
  - unfold Spec.prov_eq_transform_cong.ptc_dst_sort, Spec.base_decide_sound.sort_of in *.
    cbn [Spec.base_saturate_correct.col_theory Spec.base_collage.col_to_kb
         Spec.base_decide_free.kb_syms Spec.base_decide_cong.kb_sort] in IH |- *.
    rewrite yn_sl_fk.
    rewrite IH.
    assert (Hk : Spec.base_term_type.assoc_lookup Fk_eq_dec fk
                   (Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP))
                 = Some (t, t')).
    { cbn [Spec.base_collage.inst_collage Spec.base_collage.col_fks
           Spec.base_collage.sch_collage].
      rewrite Hsch. rewrite <- yn_kl_al.
      exact (Proofs.base_saturate_correct.fks_from_key
               En_eq_dec Fk_eq_dec _ t t' fk Hf). }
    rewrite Hk. cbn.
    destruct (En_eq_dec t t) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

(* validity of the transform y(t) -> J, tt |-> u *)
Lemma yn_tf_valid
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj)
    (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att GenJ SkJ Obj)
    (Hsch : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M)
    (u : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj) (t : En) :
  Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP u t ->
  Spec.prov_eq_transform_cong.ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec ud ed GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec
    (yn_tf (Spec.base_mapping.map_dst M) t JP u).
Proof.
  intro Hp. split; [|split].
  - intros g en [l1 [l2 [Hl _]]]. destruct g.
    cbn [yn_tf Spec.base_transform.tf_src Spec.pi_repr.repr_pres
         Spec.base_instance.inst_gens] in Hl.
    destruct l1 as [|a l1].
    + cbn in Hl. injection Hl as -> _.
      exists u. split; [reflexivity|].
      cbn [yn_tf Spec.base_transform.tf_dst].
      exact (yn_path_sort M JP Hsch u _ Hp).
    + destruct l1; cbn in Hl; discriminate Hl.
  - intros s. destruct s.
  - intros e He. cbn [yn_tf Spec.base_transform.tf_src Spec.pi_repr.repr_pres
                      Spec.base_instance.inst_eqs] in He. destruct He.
Qed.

(* pres_provable in J gives pu_eq_with with no declared values *)
Lemma yn_eq_with (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att GenJ SkJ Obj)
    (u1 u2 : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj) :
  Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec JP u1 u2 ->
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec JP [] u1 u2.
Proof.
  intro H. unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
             _ _ _ _ _ _ _ _ _ JP).
  eapply Proofs.declare_monotone.declare_monotone_provable_proof; [apply incl_nil_l|].
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
  exact H.
Qed.

Section Core.
Variable d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
  (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj).
Variable fuel : nat.

Lemma yn_core
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj)
    (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att GenJ SkJ Obj)
    (Hsch : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M)
    (YT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att unit Empty_set Obj)
    (u : Spec.base_term.term V Ty Sym Fk Att GenJ SkJ Obj) (t e : En)
    (p : list Fk) (x : nat)
    (w : Spec.base_term.term V Ty Sym Fk Att unit Empty_set Obj) :
  Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec ud d fuel (Spec.base_mapping.map_dst M) tt t
    = Spec.pi_repr.rr_ok YT ->
  (forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj) q,
     d fuel Z = Spec.base_decide.built_ok q ->
     Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       ud ed Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory Z) q) ->
  Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP u t ->
  Spec.pi_repr.fk_path_end En_eq_dec Fk_eq_dec (Spec.base_mapping.map_dst M) t p = Some e ->
  Spec.base_talg.talg_nf Fk_eq_dec ud YT (Spec.pi_repr.fk_path p gen) = Some x ->
  Spec.base_saturate.sat_repr YT x = Some w ->
  exists u1 u2,
    Proofs.pi_universal_nodup_iface.pun_graft u (Spec.pi_repr.fk_path p gen) = Some u1
    /\ Proofs.pi_universal_nodup_iface.pun_graft u w = Some u2
    /\ Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec JP u1 u2.
Proof.
  intros HT Hans Hpath Hend Hnf Hrepr.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel
                (Spec.base_mapping.map_dst M) t YT HT
                (fun Z q _ Hq => Hans Z q Hq)) as SP.
  destruct SP as [ND [_ [Tt _]]].
  rewrite Proofs.ytab_nf_compose_b.yb_nf in Hnf.
  destruct (Tt e _ (Proofs.ytab_nf_compose_b.yb_sort _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
              (Spec.base_mapping.map_dst M) t p e Hend))
    as [x1 [r [Hx1 [Hin Hp]]]].
  rewrite Hx1 in Hnf. injection Hnf as <-.
  assert (Er : Spec.base_saturate.sat_repr YT x1 = Some r).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.ytab_nf_compose_b.yb_kl_in _ _ _ ND Hin). reflexivity. }
  rewrite Er in Hrepr. injection Hrepr as <-.
  destruct (Proofs.ytab_nf_compose_b.yb_path_row _ _ _ _ _ _ _ Fk_eq_dec En_eq_dec
              d fuel (Spec.base_mapping.map_dst M) t YT x1 e _ HT Hin)
    as [p' [-> _]].
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En Sym
              Fk Att unit Empty_set GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec ud ed GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En_eq_dec
              (yn_tf (Spec.base_mapping.map_dst M) t JP u) (eq_sym Hsch)
              (yn_tf_valid M JP Hsch u t Hpath)
              _ _ Hp) as [a [b [Ha [Hb Hab]]]].
  rewrite yn_tf_apply in Ha, Hb. injection Ha as <-. injection Hb as <-.
  exists (Spec.pi_repr.fk_path p u), (Spec.pi_repr.fk_path p' u).
  rewrite !yn_graft_path. split; [reflexivity|]. split; [reflexivity|].
  exact Hab.
Qed.

End Core.

End YN.

(* ------------------------------------------------------------------ *)
(* The statement.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma pun_yon_nf_proof : Proofs.pi_universal_nodup_yon_iface.pun_yon_nf.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ u t P p e x w
    Hpi HJ Hpath HP Hend Hnf Hrepr.
  assert (Hpi' : Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o)
    by (destruct Hpi as (_&_&_&_&_&_&_&_&_&H); exact H).
  destruct Hpi as (_&_&_&_&_&_&_&_&HdY&_).
  destruct HJ as (Hsch&_).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi' HP)
    as (_ & _ & HYT & _).
  assert (Hans : forall Z q, dY fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q).
  { intros Z q Hq.
    pose proof (HdY fuel Z q [] Hq (fun p (Hp : In p []) => False_ind _ Hp)) as H.
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof in H. exact H. }
  destruct (yn_core V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj En1 Fk1 Att1
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec En2_eq_dec dY fuel M JP Hsch (Spec.pi_inst.pp_ytab P) u t e p x w
              HYT Hans Hpath Hend Hnf Hrepr) as (u1 & u2 & H1 & H2 & H3).
  exists u1, u2. split; [exact H1|]. split; [exact H2|].
  exact (yn_eq_with V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
           Obj_eq_dec En2_eq_dec JP u1 u2 H3).
Qed.

Print Assumptions pun_yon_nf_proof.
