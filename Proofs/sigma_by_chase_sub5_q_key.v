(* sbc5_q_key (piece sigma-by-chase).
   A term r of entity inl s of J, seen in the C node of the pushout J',
   reads back to a term p of P of entity M s whose theta' image is
   provably equal (in J') to link s (up r).
   Route: the claim qk_claim, by induction on r, for any two stages
   Q1 (J) and Q2 (J') related by a renaming up that keeps sorts and
   literal provability (sbc3_rename_lit), with theta' = up o theta
   (sbc3_compose_img) and the Sigma rules holding in Q2 at up w
   (sbc5_round_rules).  Generator: clause 5 of sbc2_shape, renamed.
   Foreign key src k1 over u: the fk rule at up u in Q2, then
   congruence along the path of k1 with the claim at u.  The lemmas of
   Proofs.sigma_by_chase_sub_read_r2 (one-stage version) are reused. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_saturate_correct Spec.base_decide_sound
  Spec.sigma_pointwise Spec.base_translate
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub_read_r2 Proofs.sigma_by_chase_sub3_qgens
  Proofs.sigma_by_chase_sub3_compose_img Proofs.sigma_by_chase_sub3_c_node
  Proofs.sigma_by_chase_sub3_rename_lit Proofs.sigma_by_chase_sub_rules_of_no_triggers
  Proofs.base_schema_check Proofs.base_instance_check Proofs.base_mapping_check
  Proofs.sigma_tables Proofs.sigma_pres Proofs.rel_colimit.
Import Proofs.sigma_by_chase_iface3.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Module RR := Proofs.sigma_by_chase_sub_read_r2.

(* Substituting into the fk rule's sides, any generator types. *)
Lemma qk_subst_fk1 {V Ty Sym Fk Att G S Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (x : V) (k : Fk)
    (w : term V Ty Sym Fk Att G S Obj) :
  Spec.base_translate.term_subst1 V_eq_dec x w
    (Spec.base_translate.sch_term_lift
       (t_fk (Gen := Empty_set) (Sk := Empty_set) k (t_var x))) = t_fk k w.
Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

Lemma qk_subst_fk2 {V Ty Sym Fk Att G S Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (x : V) (k1 k2 : Fk)
    (w : term V Ty Sym Fk Att G S Obj) :
  Spec.base_translate.term_subst1 V_eq_dec x w
    (Spec.base_translate.sch_term_lift
       (t_fk (Gen := Empty_set) (Sk := Empty_set) k1 (t_fk k2 (t_var x))))
    = t_fk k1 (t_fk k2 w).
Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

Section QK.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S G2 S2 Obj Cls : Type}.
  Context {java_tys : list (Ty * Cls)}.
  Context {obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict}.
  Context {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}.
  Context {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.
  Context {G_eq_dec    : forall x y : G,    {x = y} + {x <> y}}.
  Context {S_eq_dec    : forall x y : S,    {x = y} + {x <> y}}.
  Context {G2_eq_dec   : forall x y : G2,   {x = y} + {x <> y}}.
  Context {S2_eq_dec   : forall x y : S2,   {x = y} + {x <> y}}.
  Context {x : V}.
  Context {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj}.
  Context {P : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj}.
  Context {Q1 : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj}.
  Context {Q2 : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G2 S2 Obj}.
  Context {C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj}.
  Context {eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)}.
  Context {igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)}.
  Context {G' S' : Type}.
  Context {igbC : G' -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)}.
  Context {isbC : S' -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)}.
  Context {inj_g : G -> G'} {inj_s : S -> S'}.
  Context {R : G -> G2} {Rs : S -> S2}.
  Context {t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj}.
  Context {t' : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                 Gen Sk G2 S2 Obj}.

  Local Abbreviation EnQd := (sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation FkQd := (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation AttQd := (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  Local Abbreviation QS1 q := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
    (Spec.base_saturate_correct.col_theory (inst_collage Q1)) [] q).
  Local Abbreviation QS2 q := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd
    (Spec.base_saturate_correct.col_theory (inst_collage Q2)) [] q).
  Local Abbreviation PS p := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage P)) [] p).
  Local Abbreviation PP2 u v := (Spec.base_saturate_correct.pres_provable
    V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd
    Q2 u v).
  Local Abbreviation LQ1 u v := (sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q1 u v).
  Local Abbreviation LQ2 u v := (sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2 u v).
  Local Abbreviation up := (ch_rename R Rs).
  Local Abbreviation be := (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igbC isbC).
  Local Abbreviation th := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t).
  Local Abbreviation th' := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t').

  Local Abbreviation QFKI1 := (RR.rr_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q1)).
  Local Abbreviation QENT1 := (RR.rr_ent_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q1)).
  Local Abbreviation QFKS1 := (RR.rr_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q1)).
  Local Abbreviation QFKI2 := (RR.rr_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd (inst_collage Q2)).
  Local Abbreviation PFKS := (RR.rr_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation QLIT2 := (RR.rr_lit_to_pres java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2).
  Local Abbreviation QWS2 := (RR.rr_wsorted V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2).
  Local Abbreviation QTR2 := (RR.rr_trans V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2).
  Local Abbreviation QPC2 := (RR.rr_path_cong V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2).
  Local Abbreviation QPI2 := (RR.rr_path_inner V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G2_eq_dec S2_eq_dec Obj_eq_dec EnQd Q2).

  Context {HC : sbc_schema En1_eq_dec M = inl C}.
  Context {HQC1 : inst_sch Q1 = C}.
  Context {HQC2 : inst_sch Q2 = C}.
  Context {HKQ1 : keys_agree (sch_fks (inst_sch Q1))}.
  Context {HKS : keys_agree (sch_fks (map_src M))}.
  Context {HSend : forall k en1 en2, In (k, (en1, en2)) (sch_fks (map_src M)) ->
    In en2 (sch_ens (map_src M)) /\ In en1 (sch_ens (map_src M))}.
  Context {HKT : keys_agree (sch_fks (map_dst M))}.
  Context {HPT : inst_sch P = map_dst M}.
  Context {Hmapen : forall e, In e (sch_ens (map_src M)) -> has_key (map_ens M) e}.
  Context {Heds : sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
    V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0}.
  Context {HQgens1 : forall g en, In (g, en) (inst_gens Q1) ->
    In en (sch_ens (inst_sch Q1))}.
  Context {Hgens1 : forall g' (ep : En1 + En2), In (g', ep) (inst_gens Q1) ->
     exists p e2, igb g' = Some p /\ sbc2_en_back En1_eq_dec M ep = Some e2 /\
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p /\
       exists p', th p = Some p' /\
         LQ1 (match ep with
             | inl e => t_fk (sbcf_link e) (t_gen g')
             | inr _ => t_gen g'
             end) p'}.
  Context {Higb : forall g e, In (g, e) (inst_gens Q1) -> igbC (inj_g g) = igb g}.
  Context {Hsort12 : forall w srt, QS1 w = Some srt -> QS2 (up w) = Some srt}.
  Context {Hlit12 : forall w w', LQ1 w w' -> LQ2 (up w) (up w')}.
  Context {Hth12 : forall p q, th p = Some q -> th' p = Some (up q)}.
  Context {Hrules2 : forall e0 s l r w,
    In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) ->
    sbc_ed_en e0 = Some s -> In (l, r) (ed_ewh e0) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q1 (inl s) w ->
    LQ2 (Spec.base_translate.term_subst1 V_eq_dec x (up w)
           (Spec.base_translate.sch_term_lift l))
        (Spec.base_translate.term_subst1 V_eq_dec x (up w)
           (Spec.base_translate.sch_term_lift r))}.

  Lemma qk_K1 : keys_agree (col_fks (inst_collage Q1)).
  Proof. exact HKQ1. Qed.

  Lemma qk_fk1 p : In p (col_fks (inst_collage Q1)) -> In p (sch_fks C).
  Proof. intro H. rewrite <- HQC1. exact H. Qed.

  Lemma qk_fk1C p : In p (sch_fks C) -> In p (col_fks (inst_collage Q1)).
  Proof. intro H. rewrite <- HQC1 in H. exact H. Qed.

  Lemma qk_fk2 p : In p (col_fks (inst_collage Q2)) -> In p (sch_fks C).
  Proof. intro H. rewrite <- HQC2. exact H. Qed.

  Lemma qk_Pfk p : In p (sch_fks (map_dst M)) -> In p (col_fks (inst_collage P)).
  Proof. intro H. change (In p (sch_fks (inst_sch P))). rewrite HPT. exact H. Qed.

  Lemma qk_PK : keys_agree (col_fks (inst_collage P)).
  Proof. change (keys_agree (sch_fks (inst_sch P))). rewrite HPT. exact HKT. Qed.

  Lemma qk_link_sort1 e1 e2 (u : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    In e1 (sch_ens (map_src M)) -> map_en_img En1_eq_dec M e1 = Some e2 ->
    QS1 u = Some (inr (inl e1)) ->
    QS1 (t_fk (sbcf_link e1) u) = Some (inr (inr e2)).
  Proof.
    intros He Hm Hu.
    exact (QFKS1 _ u _ _ qk_K1
             (qk_fk1C _ (RR.rr_C_link En1_eq_dec M C e1 e2 HC He Hm)) Hu).
  Qed.

  (* Along a path of T's foreign keys read in Q2, the read back sorts. *)
  Lemma qk_reflect_path (path : list Fk2) :
    forall (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G2 S2 Obj)
           (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) a s,
    QS2 w = Some (inr (inr a)) -> PS p = Some (inr a) ->
    QS2 (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) w)
      = Some s ->
    exists b, s = inr (inr b) /\
      PS (Spec.base_translate.apply_path path p) = Some (inr b).
  Proof.
    induction path as [|k path IH]; intros w p a s Hw Hp Hs.
    - cbn [map Spec.base_translate.apply_path fold_left] in Hs.
      exists a. rewrite Hw in Hs. injection Hs as <-.
      split; [reflexivity|exact Hp].
    - change (QS2 (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
                (t_fk (sbcf_dst k) w)) = Some s) in Hs.
      destruct (QPI2 _ _ _ Hs) as (s1 & Hs1).
      destruct (QFKI2 _ _ _ Hs1) as (a' & b' & Hin & Hb' & Hw').
      rewrite Hw in Hw'. injection Hw' as <-.
      pose proof (RR.rr_C_fks En1_eq_dec M C _ _ _ HC (qk_fk2 _ Hin)) as Hc.
      cbv beta iota in Hc.
      destruct Hc as (a2 & b2 & Ha2 & Hb2 & Hk).
      injection Ha2 as <-. subst b' s1.
      change (exists b, s = inr (inr b) /\
        PS (Spec.base_translate.apply_path path (t_fk k p)) = Some (inr b)).
      apply (IH (t_fk (sbcf_dst k) w) (t_fk k p) b2 s Hs1); [|exact Hs].
      exact (PFKS k p a b2 qk_PK (qk_Pfk _ Hk) Hp).
  Qed.

  Lemma qk_claim (r : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    forall s, QS1 r = Some (inr (inl s)) ->
      exists e2 p q', map_en_img En1_eq_dec M s = Some e2 /\
        be (ch_rename inj_g inj_s r) = Some p /\
        PS p = Some (inr e2) /\ th' p = Some q' /\
        PP2 (t_fk (sbcf_link s) (up r)) q'.
  Proof.
    induction r as [y|f args|a u IHu|k u IHu|g|s0|o ty].
    1-3,6-7:
      intros ? Hs; exfalso;
      destruct (QENT1 _ _ Hs) as [(g0 & Hg & _)|(k0 & u0 & a0 & Hk & _)];
      discriminate.
    - (* a foreign key *)
      intros s Hs.
      destruct (QFKI1 _ _ _ Hs) as (a & b & Hin & Hb & Hu).
      pose proof (RR.rr_C_fks En1_eq_dec M C _ _ _ HC (qk_fk1 _ Hin)) as Hc.
      destruct k as [k1|k2|e1']; cbv beta iota in Hc.
      + destruct Hc as (a1 & b1 & -> & -> & Hk).
        injection Hb as <-.
        destruct (IHu a1 Hu) as (e2a & p & q' & Hma & Hbe & HPp & Hth & Hpp).
        destruct (HSend _ _ _ Hk) as (Hb1S & Ha1S).
        destruct (RR.rr_rule V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
                    k1 a1 s Heds HKS Hk Ha1S)
          as (st & path & Hfk & r0 & Hr0 & Hen & Hlr).
        destruct (RR.rr_lookup_has En1_eq_dec (map_ens M) s (Hmapen s Hb1S))
          as (e2b & Hmb).
        change (map_en_img En1_eq_dec M s = Some e2b) in Hmb.
        assert (Hl : LQ2 (t_fk (sbcf_link s) (t_fk (sbcf_src k1) (up u)))
                        (Spec.base_translate.apply_path
                           (map (@sbcf_dst En1 Fk1 Fk2) path)
                           (t_fk (sbcf_link a1) (up u)))).
        { pose proof (Hrules2 r0 a1 _ _ u Hr0 Hen Hlr Hu) as H.
          rewrite (RR.rr_subst_path V_eq_dec x (map (@sbcf_dst En1 Fk1 Fk2) path)
                     (t_fk (sbcf_link a1) (t_var x)) (up u)) in H.
          rewrite qk_subst_fk1, qk_subst_fk2 in H. exact H. }
        assert (Hsw : QS2 (t_fk (sbcf_link s) (t_fk (sbcf_src k1) (up u)))
                      = Some (inr (inr e2b)))
          by exact (Hsort12 _ _ (qk_link_sort1 s e2b _ Hb1S Hmb Hs)).
        pose proof (QLIT2 _ _ (inr e2b) Hsw Hl) as Hpp1.
        pose proof (QWS2 _ _ _ Hpp1 Hsw) as Hsr.
        pose proof (QPC2 (map (@sbcf_dst En1 Fk1 Fk2) path) _ _ _ Hpp Hsr) as Hpp2.
        assert (Hsl : QS2 (t_fk (sbcf_link a1) (up u)) = Some (inr (inr e2a)))
          by exact (Hsort12 _ _ (qk_link_sort1 a1 e2a u Ha1S Hma Hu)).
        destruct (qk_reflect_path path _ p e2a _ Hsl HPp Hsr) as (b & Hbb & HPb).
        injection Hbb as <-.
        exists e2b, (Spec.base_translate.apply_path path p),
          (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) q').
        split; [exact Hmb|].
        split.
        { change (be (t_fk (sbcf_src k1) (ch_rename inj_g inj_s u))
                  = Some (Spec.base_translate.apply_path path p)).
          cbn [sbc2_back]. rewrite Hbe, Hfk. reflexivity. }
        split; [exact HPb|].
        split; [exact (RR.rr_th_path Gen_eq_dec Sk_eq_dec I t' path p q' Hth)|].
        exact (QTR2 _ _ _ Hpp1 Hpp2).
      + destruct Hc as (a2 & b2 & _ & -> & _). discriminate Hb.
      + destruct Hc as (_ & e2' & -> & _). discriminate Hb.
    - (* a generator *)
      intros s Hs.
      destruct (QENT1 _ _ Hs) as [(g0 & Hg & Hin)|(k0 & u0 & a0 & Hk & _)];
        [|discriminate].
      injection Hg as <-.
      destruct (Hgens1 g (inl s) Hin)
        as (p & e2 & Hig & Hen & HPp & p' & Hth & Hl).
      cbn [sbc2_en_back] in Hen.
      assert (He1 : In s (sch_ens (map_src M))).
      { apply (RR.rr_C_ens En1_eq_dec M C s HC). rewrite <- HQC1.
        exact (HQgens1 _ _ Hin). }
      pose proof (qk_link_sort1 s e2 _ He1 Hen Hs) as Hsl.
      exists e2, p, (up p').
      split; [exact Hen|].
      split.
      { change (be (t_gen (inj_g g)) = Some p). cbn [sbc2_back].
        rewrite (Higb g _ Hin). exact Hig. }
      split; [exact HPp|].
      split; [exact (Hth12 _ _ Hth)|].
      exact (QLIT2 _ _ (inr e2) (Hsort12 _ _ Hsl) (Hlit12 _ _ Hl)).
  Qed.

End QK.

(* ------------------------------------------------------------------ *)
(* The piece.                                                          *)
(* ------------------------------------------------------------------ *)

Theorem sbc5_q_key_proof : Proofs.sigma_by_chase_iface5.sbc5_q_key.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_q_key.
  intros Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx s r Hr.
  pose proof (Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as Hrules2.
  pose proof (Proofs.sigma_by_chase_sub3_compose_img.sbc3_compose_img_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as HCI.
  pose proof (Proofs.sigma_by_chase_sub3_c_node.sbc3_c_node_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as (Cg & Cs & Ce & Ug & Us).
  destruct Hctx as (Hig & His & Hst & Htr & Hround & Hc).
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & Hdec & Hdecl).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (Sh1 & Sh2 & Sh3 & Sh4 & Sh5 & Sh6 & Sh7 & [Sh8g Sh8s] & Sh9).
  destruct Hh as (_ & _ & _ & _ & _ & _ & _ & HchkS & HchkT & _ & HchkM & Htab).
  destruct Hsat as (HchkQ & HichkQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkQ) as (_ & HKQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkS) as (_ & HKS & _ & _ & HSend & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkT) as (_ & HKT & _).
  destruct (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HichkQ) as (_ & _ & HQgens & _).
  destruct (proj1 (Proofs.base_mapping_check.map_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkM)
    as (_ & _ & _ & _ & _ & _ & Hmapen & _).
  assert (HPT : inst_sch (sgt_out_pres out) = map_dst M).
  { destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp)). }
  (* J' is on C *)
  destruct (Proofs.sigma_by_chase_sub3_qgens.sq_round_out _ _ _ _ _ _ _ _ _ _ _
              inj_g inj_s _ _ _ _ _ _ _ _ _ Hround)
    as (A & B & j & k & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  assert (HschJ' : inst_sch (chi_pres J') = C).
  { rewrite HJ'. exact (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                          _ _ _ _ _ _ _ Hp). }
  assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)) by congruence.
  destruct (Proofs.sigma_by_chase_sub3_rename_lit.sbc3_rename_lit_proof
              V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
              (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
              Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
              (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
              (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
              Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
              (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
              (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [Hsort12 Hlit12].
  (* theta' = up o theta *)
  assert (Hth12 : forall p q,
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t' p
      = Some (ch_rename (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0)) q)).
  { intros p0 q0 Hth.
    destruct HCI as (_ & HCg & HCs & _).
    refine (Proofs.sigma_by_chase_sub3_qgens.sq_gsub_ren
              (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
              _ _ _ _ _ _ _ q0 Hth).
    + intros g0 w H. unfold sbc2_ch_gimg in H |- *.
      destruct (sbc_lookup Gen_eq_dec g0 (inst_gens I)) as [e1|] eqn:El; [|discriminate H].
      destruct (tf_gen_img Gen_eq_dec t g0) as [u0|] eqn:Et; [|discriminate H].
      injection H as <-.
      assert (Hin0 : In g0 (map fst (inst_gens (tf_src t)))).
      { rewrite Sh8g, Proofs.sigma_by_chase_sub3_qgens.sq_place_fst.
        exact (Proofs.sigma_by_chase_sub3_qgens.sq_lookup_in _ _ _ _ El). }
      rewrite (HCg g0 Hin0), Et. reflexivity.
    + intros s0 w H. unfold sbc2_ch_simg, sbc_ch_sn in H |- *.
      destruct (tf_sk_img Sk_eq_dec t s0) as [w0|] eqn:Et; [|discriminate H].
      assert (Hin1 : In s0 (map fst (inst_sks (tf_src t)))).
      { rewrite Sh8s. exact (Sh9 s0 _ Et). }
      rewrite (HCs s0 Hin1), Et.
      destruct w0; cbn in H; try discriminate H.
      injection H as <-. reflexivity. }
  assert (Higb : forall g e, In (g, e) (inst_gens (chi_pres J)) ->
    sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb (inj_g g) = igb g).
  { intros g e Hin. unfold sbc3_igbC.
    exact (Proofs.sigma_by_chase_sub3_qgens.sq_lookup_inj _ inj_g _ igb g e Hig Hin). }
  destruct (qk_claim (java_tys := java_tys) (obj_test := obj_test)
              (V_eq_dec := V_eq_dec) (En1_eq_dec := En1_eq_dec)
              (Fk1_eq_dec := Fk1_eq_dec) (Att1_eq_dec := Att1_eq_dec)
              (Ty_eq_dec := Ty_eq_dec) (Sym_eq_dec := Sym_eq_dec)
              (En2_eq_dec := En2_eq_dec) (Fk2_eq_dec := Fk2_eq_dec)
              (Att2_eq_dec := Att2_eq_dec) (Gen_eq_dec := Gen_eq_dec)
              (Sk_eq_dec := Sk_eq_dec) (Obj_eq_dec := Obj_eq_dec)
              (G_eq_dec := G_eq_dec) (S_eq_dec := S_eq_dec)
              (G2_eq_dec := ch_g_eq_dec Gen_eq_dec V_eq_dec)
              (S2_eq_dec := ch_s_eq_dec Sk_eq_dec V_eq_dec)
              (x := x) (M := M) (I := I) (P := sgt_out_pres out)
              (Q1 := chi_pres J) (Q2 := chi_pres J') (C := C) (eds0 := eds0)
              (igb := igb)
              (igbC := sbc3_igbC Gen_eq_dec V_eq_dec inj_g J igb)
              (isbC := sbc3_isbC Sk_eq_dec V_eq_dec inj_s J isb)
              (inj_g := inj_g) (inj_s := inj_s)
              (R := fun g0 => (chn_C, inj_g g0)) (Rs := fun s0 => (chn_C, inj_s s0))
              (t := t) (t' := t')
              (HC := Hsch) (HQC1 := Sh1) (HQC2 := HschJ') (HKQ1 := HKQ)
              (HKS := HKS) (HSend := HSend) (HKT := HKT) (HPT := HPT)
              (Hmapen := Hmapen) (Heds := Heds) (HQgens1 := HQgens)
              (Hgens1 := Sh5) (Higb := Higb) (Hsort12 := Hsort12)
              (Hlit12 := Hlit12) (Hth12 := Hth12) (Hrules2 := Hrules2)
              r s Hr)
    as (e2 & p & q' & Hm & Hbe & HPp & Hth' & Hpp).
  exists p, e2.
  split; [exact Hbe|].
  split; [cbn [sbc2_en_back]; exact Hm|].
  split; [exact HPp|].
  exists q'. split; [exact Hth'|].
  unfold sbc2_litp, Spec.sigma_pointwise.lit_provable.
  exists []. split; [constructor|].
  unfold Spec.base_saturate_correct.col_theory.
  rewrite Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_with_nil.
  exact Hpp.
Qed.

Print Assumptions sbc5_q_key_proof.
