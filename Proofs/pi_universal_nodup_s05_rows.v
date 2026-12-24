(* pi_universal_nodup_s05_rows: piece set-up helpers for pun_s05_tf_claim. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_repr Spec.pi_fk_path_comp
  Proofs.pi_fk_path_comp_reduce Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.base_term_type Proofs.pi_values_complete Proofs.pi_repr
  Proofs.ytab_nf_compose_b Proofs.pi_parts_by_prep Proofs.pi_inst.
Set Warnings "-register-all,-notation-for-abbreviation".

(* A generator r of D(P) = Delta_M(y(t)) at en is (en, x') with x' a row
   of y(t) at M(en), whose representative is a path term out of tt. *)
Lemma s05_dp_gen (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
            (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
    (fuel size : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (t : En2) P r en :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
    r en ->
  exists e x' p,
    r = (en, x')
    /\ In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))
    /\ Spec.base_mapping.map_en_img En1_eq_dec M en = Some e
    /\ In x' (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) e)
    /\ In (x', (e, Spec.pi_repr.fk_path p (t_gen tt)))
          (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P))
    /\ Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
       = Some e.
Proof.
  intros HPI HP Hr.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P HPI HP)
    as (_ & _ & Hrt & YA & HD).
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) as [HgY _].
  rewrite HgY in Hr. apply Proofs.base_term_type.maps_to_in in Hr.
  apply (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)) in Hr.
  destruct Hr as (Hsrc & e & x' & Hme & Hx & ->).
  destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En2 Fk2 Att2 unit Empty_set Obj
              En2_eq_dec _ x' e Hx) as (rx & Hrx).
  destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _
              En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
              (Spec.base_mapping.map_dst M) tt t _ x' e rx Hrt Hrx) as (p & -> & Hpe).
  exists e, x', p. split; [reflexivity|]. split; [exact Hsrc|]. split; [exact Hme|]. split; [exact Hx|].
  split; [exact Hrx|exact Hpe].
Qed.
Print Assumptions s05_dp_gen.

(* The tables of a part P of Pi_M(I) have a type algebra from which
   P's Delta_M(y(t)) was built (pi_prep). *)
Lemma s05_part_talg (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
            (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
    (fuel size : nat)
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) P :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
  In P (Spec.pi_inst.po_parts o) ->
  exists C YA,
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) C (Spec.pi_inst.pp_ytab P)
    = Spec.base_talg.ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec M (Spec.pi_inst.pp_ytab P) YA
       = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P).
Proof.
  intros Hpi HinP.
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi) as [Hfix _].
  destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HinP) as (t0 & _ & Ht0 & H).
  unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  destruct (Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
              (Spec.base_mapping.map_dst M) tt t0) as [YT0|w] eqn:HR; [|discriminate H].
  destruct (Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              (Spec.base_mapping.map_dst M)
              (Spec.base_collage.inst_collage (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t0)) YT0)
    as [YA|w] eqn:HA; [|discriminate H].
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
              M YT0 YA) as [DO0|w] eqn:HD; [|discriminate H].
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & _ & Hf).
  cbv beta in Hf. injection Hf as E1 E2 E3.
  exists (Spec.base_collage.inst_collage
            (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t0)), YA.
  rewrite <- E1, <- E2. split; [exact HA|exact HD].
Qed.
Print Assumptions s05_part_talg.
