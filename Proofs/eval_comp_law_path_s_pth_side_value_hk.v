(* Step ecl_pth_side_value (Proofs/eval_comp_law_path_iface.v), part hk
. The section hypothesis HK of part apply
   holds for an accepted query Q1: each foreign key's transform exists
   (eqc_accepted_built, q_fk_valid) and sends each FROM generator of the
   target block to a term of an entity sort over the source block's
   generators, which is a path (ecl_fkc_sort_path). Nothing is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.base_transform_check
  Spec.base_transform_shape.
From CqlCoq Require Proofs.base_term_type Proofs.eval_query_check
  Proofs.eval_query_comp_core.
From CqlCoq Require Import Proofs.eval_comp_law_s_fk_commute_gen
  Proofs.eval_comp_law_path_s_pth_side_value_apply.
Set Warnings "-register-all".

Lemma ecl_pth_side_value_hk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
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
    d_of qfuel fk_dv
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of qfuel fk_dv Q1 ->
  forall k e1 e2,
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
  exists Tk, q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl Tk
    /\ forall g, ecl_pth_side_value_gp En2_eq_dec Q1 e2 g ->
       ev_mem V V_eq_dec g (map fst (inst_gens (tf_src Tk))) = true
       /\ exists u, tf_gen_img V_eq_dec Tk g = Some u
          /\ ecl_fkc_path (ecl_pth_side_value_gp En2_eq_dec Q1 e1) u.
Proof.
  intros Hok k e1 e2 Hlk.
  destruct Hok as (_ & _ & _ & _ & Hchk1 & _ & _).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv false Q1 (or_introl Hchk1))
    as (Htot1 & _ & Hfkv1).
  assert (Hhk : has_key (q_fks Q1) k).
  { apply (proj1 (proj2 (proj2 (proj2 (proj2 Htot1))))).
    exists (e1, e2). exact (Proofs.eval_query_comp_core.qc_assoc_lookup_in _ _ _ _ Hlk). }
  destruct (Hfkv1 k Hhk e1 e2 Hlk) as (Tk & HT & Hgens & _).
  exists Tk. split; [exact HT|].
  pose proof HT as HT2. unfold q_fk_transform in HT2. rewrite Hlk in HT2.
  destruct (q_block_of En2_eq_dec Q1 e2) as [b_e2|] eqn:E2; [|discriminate HT2].
  destruct (q_block_of En2_eq_dec Q1 e1) as [b_e1|] eqn:E1; [|discriminate HT2].
  destruct (q_fk_of Fk2_eq_dec Q1 k) as [c'|] eqn:Ec; [|discriminate HT2].
  injection HT2 as HTk. subst Tk.
  intros g (bb & Hbb & Hg). rewrite E2 in Hbb. injection Hbb as <-.
  apply in_map_iff in Hg as ([g' en] & Eg & Hin). cbn in Eg. subst g'.
  destruct (Hgens g en Hin) as (u & Hu & Hty).
  split.
  - unfold ev_mem. apply existsb_exists. exists g. split.
    + exact (in_map fst _ (g, en) Hin).
    + destruct (V_eq_dec g g) as [_|n]; [reflexivity|contradiction n; reflexivity].
  - exists u. split; [exact Hu|].
    unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
      Spec.base_transform_shape.tsh_type in Hty.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                  obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec u (s_en en)) Hty) as Hs.
    refine (ecl_fkc_path_mono _ _ _ u (ecl_fkc_sort_path obj_test _ u en Hs)).
    intros g0 (en' & Hm). exists b_e1. split; [exact E1|].
    exact (in_map fst _ (g0, en') (Proofs.base_term_type.maps_to_in _ _ _ Hm)).
Qed.

Print Assumptions ecl_pth_side_value_hk.
