(* Piece eval-comp-law: proof of the sub-step ecl_o12_entry of
   eval_comp_law_o12_iface.v. The statement is not changed. Helpers are
   prefixed ecl_o12_entry_. The main work is evf_fk_of_row
   (eval_inst_valid_fks.v); the rest converts key_lookup (the view's
   lookup) to assoc_lookup and to evv_row_lookup. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_transform.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp Spec.base_schema_check Spec.eval_inst_valid.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Import Proofs.eval_inst_valid_fks.

(* key_lookup is assoc_lookup. *)
Lemma ecl_o12_entry_klk {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' x] l IH]; cbn; [reflexivity|].
  destruct (dec k k') as [_|_]; [reflexivity | exact IH].
Qed.

(* A value found by key_lookup is an entry of the list. *)
Lemma ecl_o12_entry_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' x] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [Hd|_].
  - intro H. injection H as ->. left. rewrite Hd. reflexivity.
  - intro H. right. exact (IH H).
Qed.

(* A row lookup by evv_row_lookup (eqb deciding equality) is a row
   lookup by key_lookup with any decider of equality. *)
Lemma ecl_o12_entry_key_of_evv {R X : Type}
    (dec : forall x y : R, {x = y} + {x <> y})
    (eqb : R -> R -> bool) (Heqb : forall r s, eqb r s = true <-> r = s)
    (r : R) (l : list (R * X)) (x : X) :
  Spec.eval_inst_valid.evv_row_lookup eqb r l = Some x ->
  Spec.base_saturate.key_lookup dec r l = Some x.
Proof.
  induction l as [|[r' v] l IH]; cbn; [discriminate|].
  destruct (eqb r r') eqn:E.
  - intro H. injection H as <-.
    destruct (dec r r') as [_|Hn].
    + reflexivity.
    + exfalso. apply Heqb in E. exact (Hn E).
  - destruct (dec r r') as [Hd|_].
    + exfalso. assert (eqb r r' = true) as E' by (apply Heqb; exact Hd).
      congruence.
    + exact IH.
Qed.

Theorem ecl_o12_entry_proof : ecl_o12_entry.
Proof.
  unfold ecl_o12_entry.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  cbv zeta.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 k e e' s Hk He Hs.
  (* e' is an entity of q_dst Q2: sch_wf (clause 5) of the target *)
  unfold ecl_query_ok in H4.
  destruct H4 as (_ & _ & Hwf & _).
  unfold Spec.base_schema_check.sch_wf in Hwf.
  destruct Hwf as (_ & _ & _ & _ & Hfk & _).
  assert (Hin := ecl_o12_entry_in _ _ _ _ Hk).
  destruct (Hfk _ _ _ Hin) as [He' _].
  split; [exact He'|].
  unfold ecl_out_view in Hs |- *.
  cbn [vw_rows vw_fk] in Hs |- *.
  rewrite ecl_o12_entry_klk in Hs.
  rewrite ecl_o12_entry_klk in Hk.
  destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e
              (Spec.eval_inst.evo_ens o12)) as [[vs rs]|] eqn:Hl;
    cbn in Hs; [|contradiction].
  destruct (evf_fk_of_row V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
              (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
              (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec
              _ _ _ _ _ H16
              e vs rs s k e' Hl Hs Hk) as [fl [yv [Efl [Ey Heval]]]].
  exists yv. split.
  - rewrite (ecl_o12_entry_key_of_evv _ _
               (evf_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec En3_eq_dec
                  (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                     Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                  (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec)
               _ _ _ Efl).
    cbn beta iota.
    rewrite ecl_o12_entry_klk. exact Ey.
  - exact Heval.
Qed.

Print Assumptions ecl_o12_entry_proof.
