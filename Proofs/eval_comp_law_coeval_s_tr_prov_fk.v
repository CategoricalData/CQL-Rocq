(* Helpers for ecl_cv_tr_prov.
   The foreign-key case: for a checked query Q1 over an empty typeside,
   the image term sx of a FROM variable u of the target block of a
   foreign key k: e1 -> e2 (qk_gens of k's clause) uses only FROM
   variables of the block of e1 (cv_tr_prov_fk_img). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.rel_query Spec.eval_comp_law
  Spec.base_sig Spec.base_typeside.
From CqlCoq Require Spec.eval_query_check Spec.base_transform
  Spec.base_instance_check.
From CqlCoq Require Proofs.eval_query_check Proofs.eval_comp_law_o1eqs_s_carry_typed
  Proofs.eval_comp_law_coeval_s_tr_prov_cong.
Set Warnings "-register-all".

Lemma cv_tr_prov_gens_of_in {V En Ty : Type} (l : list (V * (En + Ty))) x e :
  In (x, inl e) l -> In (x, e) (qb_gens_of l).
Proof.
  induction l as [|[z [en|ty]] l IH]; cbn; [contradiction| |].
  - intros [H|H]; [injection H as -> ->; left; reflexivity|right; apply IH, H].
  - intros [H|H]; [discriminate H|apply IH, H].
Qed.

Lemma cv_tr_prov_fk_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of qfuel fk_dv Q1 ->
  ecl_empty_ts (q_src Q1) ->
  forall k e1 e2 b2 c u en sx,
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
    q_block_of En2_eq_dec Q1 e2 = Some b2 ->
    In (u, inl en) (qb_from b2) ->
    q_fk_of Fk2_eq_dec Q1 k = Some c ->
    assoc_lookup V_eq_dec u (qk_gens c) = Some sx ->
    exists b1, q_block_of En2_eq_dec Q1 e1 = Some b1 /\
      forall v, In v (Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_gens sx) ->
        exists en', In (v, inl en') (qb_from b1).
Proof.
  intros Hqok Hts k e1 e2 b2 c u en sx Hlk Hb2 Hu Hc Hsx.
  destruct Hqok as (_ & _ & _ & _ & Hchk & _ & _).
  pose proof (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec d_of qfuel fk_dv Q1 Hchk) as (_ & _ & Hfkv).
  assert (Hhk : has_key (q_fks Q1) k).
  { apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup
      Fk2_eq_dec k (q_fks Q1))). exists c. exact Hc. }
  pose proof (Hfkv k Hhk) as Hv.
  destruct (Hv e1 e2 Hlk) as (T & HT & _).
  destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
    En2_eq_dec Fk2_eq_dec Q1 k T HT)
    as (e1' & e2' & b1 & b2' & c' & Hlk' & Hb2' & Hb1 & Hc' & ET).
  rewrite Hlk in Hlk'. injection Hlk' as <- <-.
  rewrite Hb2 in Hb2'. injection Hb2' as <-.
  unfold q_fk_of in Hc. rewrite Hc in Hc'. injection Hc' as <-.
  exists b1. split; [exact Hb1|].
  assert (Hin : In (u, en) (inst_gens (Spec.base_transform.tf_src T))).
  { subst T. cbn. apply cv_tr_prov_gens_of_in. exact Hu. }
  destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fkvalid
    java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec Q1 d_of qfuel _ k T e1 e2
    Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Hv Hlk HT u en Hin)
    as (u0 & Hu0 & Hty).
  subst T. cbn [Spec.base_transform.tf_gens Spec.base_transform.tf_dst] in Hu0, Hty.
  assert (E0 : Some u0 = Some sx) by (etransitivity; [symmetry; exact Hu0|exact Hsx]).
  injection E0 as ->.
  intros v Hvin.
  destruct Hts as [Hts _].
  assert (Hsig : sig_syms (td_sig (Spec.base_instance_check.ic_decls java_tys
                   (qb_frozen (q_src Q1) b1))) = []).
  { cbn [td_sig Spec.base_instance_check.ic_decls inst_sch qb_frozen].
    rewrite Hts. reflexivity. }
  destruct (Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_gens_decl
    obj_test _ Hsig sx _ Hty v Hvin)
    as (en' & Hen').
  exists en'. cbn [td_gens Spec.base_instance_check.ic_decls inst_gens qb_frozen] in Hen'.
  exact (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in _ _ _ Hen').
Qed.
