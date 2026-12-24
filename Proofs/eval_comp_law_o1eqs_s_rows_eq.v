(* Step ecl_oe_rows_eq of eval-comp-law, a sub-step of
   ecl_o12_o1_eqs (see Proofs/eval_comp_law_o1eqs_iface.v).

   Two rows z1, z2 of o1 at the entity b of Q1's block br that agree at
   every FROM variable of br are equal. Route: ecl_pth_row_canon (proved
   in eval_comp_law_path_s_pth_row_canon.v) writes each row as the reversed
   tuple of its cells at the FROM names of br (the NoDup of those names is
   used inside that step); a FROM name of a block with no type-sorted
   variables is an entity variable (oe_rows_eq_key), so the two agreeing
   lookups make the two tuples equal. Its premise ecl_l_rows_o1 is the
   proved ecl_s_rows_o1_proof with ecl_s_block_proof and
   ecl_s_where_q1_proof. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.eval_query_check Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Import Proofs.eval_comp_law_s_block Proofs.eval_comp_law_s_where_q1
  Proofs.eval_comp_law_s_rows_o1 Proofs.eval_comp_law_path_s_pth_row_canon.
Set Warnings "-register-all".

(* A FROM name of a block whose type-sorted variables are none is an
   entity variable: it occurs among the generators. *)
Lemma oe_rows_eq_key {V En Ty : Type} (l : list (V * (En + Ty))) (u : V) :
  qb_sks_of l = [] -> In u (map fst l) -> exists en, In (u, en) (qb_gens_of l).
Proof.
  induction l as [|[x s] l IH]; intros Hs Hu.
  - destruct Hu.
  - destruct s as [en|ty].
    + cbn in Hs, Hu |- *.
      destruct Hu as [Hu|Hu].
      * subst x. exists en. left. reflexivity.
      * destruct (IH Hs Hu) as (e' & He'). exists e'. right. exact He'.
    + cbn in Hs. discriminate Hs.
Qed.

(* Equal first-match lookups give equal cell values (ecl_cell_at reads
   only the lookup). *)
Lemma oe_rows_eq_cell {V C : Type}
    (dec : forall x y : V, {x = y} + {x <> y})
    (c1 c2 : list (V * (nat + C))) (u : V) :
  Spec.base_term_type.assoc_lookup dec u c1
  = Spec.base_term_type.assoc_lookup dec u c2 ->
  ecl_cell_at dec c1 u = ecl_cell_at dec c2 u.
Proof.
  intro H. unfold ecl_cell_at. rewrite H. reflexivity.
Qed.

(* The entity-sorted FROM names of Q1's block of b are the generators of
   the step; the rows of o1 at the blocks are proved shapes. *)
Lemma oe_rows_eq_l_rows_o1 : ecl_l_rows_o1.
Proof.
  exact (Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
           Proofs.eval_comp_law_s_block.ecl_s_block_proof
           Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof).
Qed.

Theorem ecl_oe_rows_eq_proof : ecl_oe_rows_eq.
Proof.
  unfold ecl_oe_rows_eq.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  cbv zeta.
  intros Hctx b br z1 z2 Hbr Hz1 Hz2 Hag.
  assert (Hc := Hctx).
  unfold ecl_pth_ctx in Hc.
  destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                    & H12 & H13 & H14 & H15 & H16).
  unfold ecl_query_ok in H3.
  destruct H3 as (_ & _ & _ & _ & _ & Hs & _).
  pose proof (Hs b br Hbr) as Hsks.
  pose proof (ecl_pth_row_canon_proof oe_rows_eq_l_rows_o1
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hctx
    b br z1 Hbr Hz1) as E1.
  pose proof (ecl_pth_row_canon_proof oe_rows_eq_l_rows_o1
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hctx
    b br z2 Hbr Hz2) as E2.
  rewrite E1. rewrite E2.
  f_equal. f_equal.
  apply map_ext_in. intros u Hu.
  destruct (oe_rows_eq_key (qb_from br) u Hsks Hu) as (en & Hen).
  pose proof (Hag u en Hen) as Hl.
  cbn beta.
  rewrite (oe_rows_eq_cell V_eq_dec (er_cells z1) (er_cells z2) u Hl).
  reflexivity.
Qed.

Print Assumptions ecl_oe_rows_eq_proof.
