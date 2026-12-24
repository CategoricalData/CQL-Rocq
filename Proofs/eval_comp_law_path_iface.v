(* Split of the steps ecl_s_w2 and ecl_s_fk_commute of
   Proofs/eval_comp_law_iface.v into lemma-sized sub-steps.

   Each sub-step is a Prop (Definition...: Prop), not proved here.
   ecl_w2_assemble and ecl_fkc_assemble prove the two steps from them.
   Shared layer: ecl_pth_ctx (the 16 hypotheses of every step),
   ecl_pth_blk (a composite block and a tuple of it), ecl_pth_side_value
   and ecl_pth_row_canon (used by both assemblies). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_transform.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_query_comp_core
  Proofs.eval_comp_law_s_fk_commute_gen Proofs.eval_comp_law_s_maps
  Proofs.eval_comp_law_s_read Proofs.eval_comp_law_s_decl
  Proofs.eval_comp_law_s_split Proofs.eval_comp_law_s_block
  Proofs.eval_comp_law_s_where_q1 Proofs.eval_comp_law_s_where_q2.
Import CqlCoq.Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* List helpers (proved).                                               *)
(* ------------------------------------------------------------------ *)

Lemma ecl_pth_f2_in_l {A B : Type} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) a :
  Forall2 R l1 l2 -> In a l1 -> exists b, In b l2 /\ R a b.
Proof.
  intros HF. induction HF as [|x y l1' l2' Hxy HF IH]; simpl; intros Hin.
  - destruct Hin.
  - destruct Hin as [<-|Hin].
    + exists y. split; [left; reflexivity|exact Hxy].
    + destruct (IH Hin) as [b [Hb HR]]. exists b. split; [right; exact Hb|exact HR].
Qed.

Lemma ecl_pth_f2_in_r {A B : Type} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros HF. induction HF as [|x y l1' l2' Hxy HF IH]; simpl; intros Hin.
  - destruct Hin.
  - destruct Hin as [<-|Hin].
    + exists x. split; [left; reflexivity|exact Hxy].
    + destruct (IH Hin) as [a [Ha HR]]. exists a. split; [right; exact Ha|exact HR].
Qed.

Lemma ecl_pth_f2_eq_map {A B : Type} (R : A -> B -> Prop) (g : A -> B) (l : list A) (cs : list B) :
  (forall a c, In a l -> R a c -> c = g a) -> Forall2 R l cs -> cs = map g l.
Proof.
  intros Hg HF. induction HF as [|x y l' cs' Hxy HF IH]; simpl.
  - reflexivity.
  - f_equal.
    + apply (Hg x y); [left; reflexivity|exact Hxy].
    + apply IH. intros a c Ha Hr. apply (Hg a c); [right; exact Ha|exact Hr].
Qed.

Lemma ecl_pth_cell_at {V C : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (cells : list (V * (nat + C))) (u : V) (n : nat) :
  Spec.base_term_type.assoc_lookup dec u cells = Some (inl n) ->
  ecl_cell_at dec cells u = n.
Proof. intros H. unfold ecl_cell_at. rewrite H. reflexivity. Qed.


(* ------------------------------------------------------------------ *)
(* The shared context: the 16 hypotheses every step takes.             *)
(* ------------------------------------------------------------------ *)

Definition ecl_pth_ctx (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj) : Prop :=
  (q_src Q2 = q_dst Q1) /\
  ((forall i j, nm i = nm j -> i = j)) /\
  (ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec d_of1 qfuel fk_dv1 Q1) /\
  (ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec d_of2 qfuel fk_dv2 Q2) /\
  (Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q) /\
  (ecl_empty_ts (q_src Q1)) /\
  (ecl_empty_ts (q_dst Q1)) /\
  (ecl_empty_ts (q_dst Q2)) /\
  (inst_sks I = []) /\
  (inst_sch I = q_src Q1) /\
  (ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A) /\
  (Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) q) /\
  (eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o) /\
  (eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1) /\
  (ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2)) /\
  (eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Q2 T2 A2 (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) = ev_ok o12).

(* A composite block at e and a full tuple r of it whose sub-rows are
   rows of o1 (what ecl_s_w2 assumes and ecl_s_fk_commute shows). *)
Definition ecl_pth_blk (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj)
    (e : En3) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
    (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj) (ps : list (V * V * (En1 + Ty)))
    (r : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  q_block_of En3_eq_dec Q e = Some b /\
  q_block_of En3_eq_dec Q2 e = Some b2 /\
  (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e = inl ps /\
  qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps) /\
  ecl_fits En1_eq_dec T (qb_from b) e r /\
  (forall v e', In (v, inl e') (qb_from b2) ->
     In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')).

(* ------------------------------------------------------------------ *)
(* Shared layer.                                                        *)
(* ------------------------------------------------------------------ *)

(* SIDE VALUE (hard, the core). A Q2 term t of the block b2 of e of
   entity sort en: read in the T2 row ecl_f e r it is the o1 row X
   (via trans1 then intoX), whose number j is trans2 of t in T2; and
   for each FROM variable u of Q1's block of en, the composite path
   qc_trans u t evaluates in r (trans2 over T) to X's cell at u. *)
Definition ecl_pth_side_value : Prop :=
  ecl_l_rows_o1 -> ecl_s_read -> ecl_s_decl -> ecl_s_split ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e b b2 ps r, ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r ->
    forall t en b1,
      (Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2) b2 t = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en) ->
      q_block_of En2_eq_dec Q1 en = Some b1 ->
      exists t' X j,
        ev_trans1 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec T2 ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (rev (map fst (qb_from b2))) t = ev_ok (Some t')
        /\ eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A t' = ev_ok X
        /\ In X (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) en)
        /\ (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) X = Some j
        /\ ev_trans2 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec Fk2_eq_dec Att2_eq_dec (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) T2 A2 ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) t = ev_ok (inl j)
        /\ forall u, In u (map fst (qb_from b1)) ->
             exists x n,
               (Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u t = inl x
               /\ CqlCoq.Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g (map fst (qb_from b))) x
               /\ ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r x = ev_ok (inl n)
               /\ Spec.base_term_type.assoc_lookup V_eq_dec u (er_cells X) = Some (inl n).

(* ROW CANON (mechanical). A row of o1 at en is determined by its cells
   at the FROM variables of Q1's block of en. *)
Definition ecl_pth_row_canon : Prop :=
  ecl_l_rows_o1 ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall en b1 X,
      q_block_of En2_eq_dec Q1 en = Some b1 ->
      In X (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) en) ->
      X = mk_eval_row en (rev (map (fun u : V => (u, (inl (ecl_cell_at V_eq_dec (er_cells X) u) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj))) (map fst (qb_from b1)))).

(* ------------------------------------------------------------------ *)
(* ecl_s_w2.                                                            *)
(* ------------------------------------------------------------------ *)

(* EQ TYPED (mechanical). A Q2 WHERE equation that qc_q2_eq translates:
   both sides of entity sort en (the type-sort branch is ruled out by the
   empty typeside), and the translation is, for each FROM variable u of
   Q1's block of en in order, the pair of the two qc_trans images. *)
Definition ecl_w2_eq_typed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e b b2 ps r, ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r ->
    forall eq2 es, In eq2 (qb_where b2) ->
      (Spec.eval_query_comp.qc_q2_eq V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e b2 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) eq2 = inl es ->
      exists en b1,
        (Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2) b2 (ieq_lhs eq2) = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en)
        /\ (Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2) b2 (ieq_rhs eq2) = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en)
        /\ q_block_of En2_eq_dec Q1 en = Some b1
        /\ Forall2 (fun u x =>
              (Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u (ieq_lhs eq2) = inl (ieq_lhs x)
              /\ (Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u (ieq_rhs eq2) = inl (ieq_rhs x))
            (map fst (qb_from b1)) es.

(* LHS IFF (hard-ish: saturation presents I). Two paths over r's FROM
   variables whose trans2 are the rows n and n' of T: their trans1 terms
   are provably equal in I exactly when n = n'. *)
Definition ecl_w2_lhs_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e b b2 ps r, ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r ->
    forall x x' n n',
      CqlCoq.Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g (map fst (qb_from b))) x -> CqlCoq.Proofs.eval_comp_law_s_fk_commute_gen.ecl_fkc_path (fun g => In g (map fst (qb_from b))) x' ->
      ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r x = ev_ok (inl n) ->
      ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r x' = ev_ok (inl n') ->
      ((exists l r',
          ev_trans1 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T r (rev (map fst (qb_from b))) x = ev_ok (Some l)
          /\ ev_trans1 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T r (rev (map fst (qb_from b))) x' = ev_ok (Some r')
          /\ (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) l r') <-> n = n').

(* QUESTION (mechanical). Entity-sort question of the eval of Q1: two
   result terms read as rows X and Y are equal exactly when X = Y. *)
Definition ecl_w2_question : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall l r' X Y,
      eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A l = ev_ok X -> eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A r' = ev_ok Y ->
      ((eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) [] l r' = d_equal <-> X = Y).

(* ------------------------------------------------------------------ *)
(* ecl_s_fk_commute.                                                    *)
(* ------------------------------------------------------------------ *)

(* SRC (mechanical, as in the proof of ecl_s_maps). A row r of o at e
   sits on a composite block of e, fits it, and its sub-rows are rows of
   o1. *)
Definition ecl_fkc_src : Prop :=
  ecl_l_rows_o -> ecl_l_rows_o1 -> ecl_s_read -> ecl_s_decl -> ecl_s_split ->
  ecl_s_w1 ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e r, In e (sch_ens (q_dst Q2)) -> In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
      exists b b2 ps, ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r.

(* DST (mechanical). The target entity of a foreign key of U has its
   composite block, its Q2 block and its pairs. *)
Definition ecl_fkc_dst : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall k e e', key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      exists b b2 ps,
        q_block_of En3_eq_dec Q e' = Some b
        /\ q_block_of En3_eq_dec Q2 e' = Some b2
        /\ (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e' = inl ps
        /\ qb_from b = (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps).

(* Q2 IMAGES (mechanical-ish: eval_query_check of Q2). Q2's transform of
   k exists; every FROM entry of the Q2 block of e' is entity-sorted; and
   the image of each one is a term of the Q2 block of e of the entity
   sort of the variable, whose Q1 block exists. *)
Definition ecl_fkc_q2_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall k e e' b2 b2',
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      q_block_of En3_eq_dec Q2 e = Some b2 ->
      q_block_of En3_eq_dec Q2 e' = Some b2' ->
      exists t2, q_fk_transform En3_eq_dec Fk3_eq_dec Q2 k = inl t2
        /\ (forall p, In p (qb_from b2') -> exists e'', snd p = inl e'')
        /\ (forall v e'', In (v, inl e'') (qb_from b2') ->
              exists img b1,
                tf_gen_img V_eq_dec t2 v = Some img
                /\ (Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2) b2 img = Spec.base_term_type.type_ok (Spec.base_term_type.s_en e'')
                /\ q_block_of En2_eq_dec Q1 e'' = Some b1).

(* O FK (hard-ish: the fk clause of query_comp, qc_fk). The foreign key k
   of o sends r to a row z over the composite FROM of e', whose cell at
   the fresh name of (v, u) is trans2 in r of qc_trans u of the Q2 image
   of v. *)
Definition ecl_fkc_o_fk : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall k e e' b b2 ps r b' b2' ps' t2,
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r ->
      In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
      q_block_of En3_eq_dec Q e' = Some b' ->
      q_block_of En3_eq_dec Q2 e' = Some b2' ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e' = inl ps' ->
      qb_from b' = (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps') ->
      q_fk_transform En3_eq_dec Fk3_eq_dec Q2 k = inl t2 ->
      exists z,
        vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) r k = Some z
        /\ (exists cells, z = mk_eval_row e' (rev cells)
                         /\ map fst cells = map fst (qb_from b'))
        /\ forall v e'' b1 u img,
             In (v, inl e'') (qb_from b2') ->
             q_block_of En2_eq_dec Q1 e'' = Some b1 ->
             In u (map fst (qb_from b1)) ->
             tf_gen_img V_eq_dec t2 v = Some img ->
             exists w x,
               Spec.eval_query_comp.qc_iso_fwd V V_eq_dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v u = Some w
               /\ (Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u img = inl x
               /\ forall c, ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r x = ev_ok c ->
                    Spec.base_term_type.assoc_lookup V_eq_dec w (er_cells z) = Some c.

(* O12 FK (mechanical-ish: eval_fk of Q2 on T2). The foreign key k of o12
   sends a row R of o12 at e to the row over the Q2 FROM of e' whose cell
   at v is trans2 in R (over T2) of the image of v. *)
Definition ecl_fkc_o12_fk : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall k e e' R b2' t2,
      key_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
      In e (sch_ens (q_dst Q2)) ->
      In R (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec o12) e) ->
      q_block_of En3_eq_dec Q2 e' = Some b2' ->
      q_fk_transform En3_eq_dec Fk3_eq_dec Q2 k = inl t2 ->
      exists cells : list (V * eval_cell V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj),
        vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec o12) R k = Some (mk_eval_row e' (rev cells))
        /\ Forall2 (fun (p : V * (En2 + Ty)) (c : V * eval_cell V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj) =>
              fst c = fst p
              /\ forall img, tf_gen_img V_eq_dec t2 (fst p) = Some img ->
                   ev_trans2 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec Fk2_eq_dec Att2_eq_dec (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) T2 A2 R img = ev_ok (snd c))
            (qb_from b2') cells.

(* FITS (mechanical, uses split and the rows of o1). A row z over the
   composite FROM of e' with a row number at every fresh name and with
   sub-rows in o1 fits the composite FROM. *)
Definition ecl_fkc_fits : Prop :=
  ecl_l_rows_o1 -> ecl_s_split ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (nm : nat -> V) (y : V)
         (ent1_cmp : V * En1 -> V * En1 -> comparison)
         (ent2_cmp : V * En2 -> V * En2 -> comparison)
         (entT_cmp : V * Ty -> V * Ty -> comparison)
         (hs_order : list V -> list V)
         (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
         (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
         (d : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj)
         (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
         (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : eval_out V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj)
         (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
         (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj)
         (o12 : eval_out V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
                  (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                  (talg_gen Sk Att1) Obj),
    ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 ->
    forall e' b' b2' ps' z cells,
      q_block_of En3_eq_dec Q e' = Some b' ->
      q_block_of En3_eq_dec Q2 e' = Some b2' ->
      (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec) Q1 Q2 e' = inl ps' ->
      qb_from b' = (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps') ->
      z = mk_eval_row e' (rev cells) ->
      map fst cells = map fst (qb_from b') ->
      (forall v e'' b1 u, In (v, inl e'') (qb_from b2') ->
         q_block_of En2_eq_dec Q1 e'' = Some b1 ->
         In u (map fst (qb_from b1)) ->
         exists w n, Spec.eval_query_comp.qc_iso_fwd V V_eq_dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v u = Some w
           /\ Spec.base_term_type.assoc_lookup V_eq_dec w (er_cells z) = Some (inl n)) ->
      (forall v e'', In (v, inl e'') (qb_from b2') ->
         In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v e'' z) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e'')) ->
      ecl_fits En1_eq_dec T (qb_from b') e' z.

(* ------------------------------------------------------------------ *)
(* Assembly of ecl_s_w2.                                                *)
(* ------------------------------------------------------------------ *)

Theorem ecl_w2_assemble :
  ecl_s_rows_o1 ->
  ecl_pth_side_value -> ecl_pth_row_canon ->
  ecl_w2_eq_typed -> ecl_w2_lhs_iff -> ecl_w2_question ->
  ecl_s_w2.
Proof.
  intros Ro1 SV RC ET LI QU.
  pose proof (Ro1 CqlCoq.Proofs.eval_comp_law_s_block.ecl_s_block_proof CqlCoq.Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof) as Lo1.
  unfold ecl_s_w2. intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12. cbv zeta. intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16.
  intros e b b2 ps w1 w2 Hb Hb2 Hps Hw1 Hw2 Hfrom Hwhere r Hfits Hsub.
  assert (C : ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12) by exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 H16))))))))))))))).
  assert (Bk : ecl_pth_blk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 e b b2 ps r)
    by exact (conj Hb (conj Hb2 (conj Hps (conj Hfrom (conj Hfits Hsub))))).
  unfold Spec.eval_query_comp.qc_q2_eqs in Hw2.
  destruct (Spec.eval_query_comp.qc_map V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
              ((Spec.eval_query_comp.qc_q2_eq V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e b2 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps)) (qb_where b2)) as [ls|er] eqn:Hm;
    [|discriminate Hw2].
  injection Hw2 as Hw2. subst w2.
  pose proof (CqlCoq.Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hm) as F2.
  assert (PE : forall eq2 es, In eq2 (qb_where b2) ->
            (Spec.eval_query_comp.qc_q2_eq V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2) e b2 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) eq2 = inl es ->
            ((ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) []) (qb_from b) es r) <->
             exists l r',
               ev_trans1 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec T2 ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (rev (map fst (qb_from b2))) (ieq_lhs eq2) = ev_ok (Some l)
               /\ ev_trans1 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec T2 ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (rev (map fst (qb_from b2))) (ieq_rhs eq2) = ev_ok (Some r')
               /\ (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q) [] l r' = d_equal)).
  { intros eq2 es Hin Heq.
    destruct (ET V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk eq2 es Hin Heq)
      as [en [b1 [Htl [Htr [Hb1 HF]]]]].
    destruct (SV Lo1 CqlCoq.Proofs.eval_comp_law_s_read.ecl_s_read_proof CqlCoq.Proofs.eval_comp_law_s_decl.ecl_s_decl_proof CqlCoq.Proofs.eval_comp_law_s_split.ecl_s_split_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk
                (ieq_lhs eq2) en b1 Htl Hb1)
      as [tl [Xl [jl [H1l [H2l [H3l [H4l [H5l H6l]]]]]]]].
    destruct (SV Lo1 CqlCoq.Proofs.eval_comp_law_s_read.ecl_s_read_proof CqlCoq.Proofs.eval_comp_law_s_decl.ecl_s_decl_proof CqlCoq.Proofs.eval_comp_law_s_split.ecl_s_split_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk
                (ieq_rhs eq2) en b1 Htr Hb1)
      as [tr [Xr [jr [H1r [H2r [H3r [H4r [H5r H6r]]]]]]]].
    split.
    - intros Hh. exists tl, tr. split; [exact H1l|split; [exact H1r|]].
      apply (proj2 (QU V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C tl tr Xl Xr H2l H2r)).
      rewrite (RC Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C en b1 Xl Hb1 H3l), (RC Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C en b1 Xr Hb1 H3r).
      f_equal. f_equal. apply map_ext_in. intros u Hu. cbv beta.
      destruct (H6l u Hu) as [xl [nl [Hxl [Hpl [Htl2 Hal]]]]].
      destruct (H6r u Hu) as [xr [nr [Hxr [Hpr [Htr2 Har]]]]].
      destruct (ecl_pth_f2_in_l _ _ _ u HF Hu) as [eq [Heqin [Hql Hqr]]].
      rewrite Hxl in Hql. injection Hql as Hql.
      rewrite Hxr in Hqr. injection Hqr as Hqr.
      assert (Hn : nl = nr).
      { apply (proj1 (LI V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk xl xr nl nr Hpl Hpr Htl2 Htr2)).
        destruct (Hh eq Heqin) as [l [r' [Hl [Hr Hp]]]].
        exists l, r'. rewrite Hql, Hqr. split; [exact Hl|split; [exact Hr|exact Hp]]. }
      rewrite Hn in Hal. f_equal. f_equal. transitivity nr;
        [apply ecl_pth_cell_at; exact Hal|symmetry; apply ecl_pth_cell_at; exact Har].
    - intros [l [r' [Hl [Hr Hq]]]] eq Hin'.
      destruct (ecl_pth_f2_in_r _ _ _ eq HF Hin') as [u [Hu [Hql Hqr]]].
      rewrite H1l in Hl. injection Hl as Hl. subst l.
      rewrite H1r in Hr. injection Hr as Hr. subst r'.
      pose proof (proj1 (QU V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C tl tr Xl Xr H2l H2r) Hq) as HX.
      destruct (H6l u Hu) as [xl [nl [Hxl [Hpl [Htl2 Hal]]]]].
      destruct (H6r u Hu) as [xr [nr [Hxr [Hpr [Htr2 Har]]]]].
      rewrite Hxl in Hql. injection Hql as Hql.
      rewrite Hxr in Hqr. injection Hqr as Hqr.
      subst Xr. rewrite Hal in Har. injection Har as Hn.
      destruct (proj2 (LI V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk xl xr nl nr Hpl Hpr Htl2 Htr2) Hn)
        as [l [r' [Z1 [Z2 Z3]]]].
      exists l, r'. rewrite <- Hql, <- Hqr. split; [exact Z1|split; [exact Z2|exact Z3]]. }
  split.
  - intros Hh eq2 Hin.
    destruct (ecl_pth_f2_in_l _ _ _ eq2 F2 Hin) as [es [Hes Heq]].
    apply (proj1 (PE eq2 es Hin Heq)).
    intros eq Hq. apply Hh. apply in_concat. exists es. split; assumption.
  - intros Hh eq Hin. apply in_concat in Hin as [es [Hes Hin]].
    destruct (ecl_pth_f2_in_r _ _ _ es F2 Hes) as [eq2 [Hin2 Heq]].
    exact (proj2 (PE eq2 es Hin2 Heq) (Hh eq2 Hin2) eq Hin).
Qed.

(* ------------------------------------------------------------------ *)
(* Assembly of ecl_s_fk_commute.                                        *)
(* ------------------------------------------------------------------ *)

Theorem ecl_fkc_assemble :
  ecl_s_w2 -> ecl_s_rows_o12 ->
  ecl_pth_side_value -> ecl_pth_row_canon ->
  ecl_fkc_src -> ecl_fkc_dst -> ecl_fkc_q2_img -> ecl_fkc_o_fk ->
  ecl_fkc_o12_fk -> ecl_fkc_fits ->
  ecl_s_fk_commute.
Proof.
  intros W2 Ro12 SV RC SRC DST Q2I OFK O12FK FITS.
  unfold ecl_s_fk_commute. intros Lo Lo1 Rd Dc Sp W1p.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12. cbv zeta. intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16.
  intros k e e' r Hk He Hr.
  assert (C : ecl_pth_ctx V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12) by exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 H16))))))))))))))).
  pose proof (Ro12 CqlCoq.Proofs.eval_comp_law_s_block.ecl_s_block_proof CqlCoq.Proofs.eval_comp_law_s_where_q2.ecl_s_where_q2_proof) as Lo12.
  pose proof (CqlCoq.Proofs.eval_comp_law_s_maps.ecl_s_maps_proof Lo Lo1 Lo12 Rd Dc Sp W1p W2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e r He Hr) as Hm.
  destruct (SRC Lo Lo1 Rd Dc Sp W1p V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e r He Hr) as [b [b2 [ps Bk]]].
  pose proof Bk as Bk'. destruct Bk' as [Hb [Hb2 [Hps [Hfrom [Hfits Hsub]]]]].
  destruct (DST V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C k e e' Hk) as [b' [b2' [ps' [Hb' [Hb2' [Hps' Hfrom']]]]]].
  destruct (Q2I V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C k e e' b2 b2' Hk Hb2 Hb2') as [t2 [Ht2 [Hall Himg]]].
  destruct (OFK V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C k e e' b b2 ps r b' b2' ps' t2 Hk Bk Hr Hb' Hb2' Hps' Hfrom' Ht2)
    as [z [Hz [[cells [Hzc Hcf]] Hzw]]].
  assert (KEY : forall v e'', In (v, inl e'') (qb_from b2') ->
            exists img X j,
              tf_gen_img V_eq_dec t2 v = Some img
              /\ (ecl_sub_row V_eq_dec En2_eq_dec Q1) (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v e'' z = X
              /\ In X (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e'')
              /\ (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) X = Some j
              /\ ev_trans2 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj V_eq_dec Fk2_eq_dec Att2_eq_dec (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) T2 A2 ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) img = ev_ok (inl j)).
  { intros v e'' Hv.
    destruct (Himg v e'' Hv) as [img [b1 [Hi [Hty Hb1]]]].
    destruct (SV Lo1 Rd Dc Sp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk img e'' b1 Hty Hb1)
      as [t' [X [j [_ [_ [HX [Hj [Ht2j Hu]]]]]]]].
    exists img, X, j. split; [exact Hi|].
    split; [|split; [exact HX|split; [exact Hj|exact Ht2j]]].
    transitivity (mk_eval_row e'' (rev (map (fun u : V => (u, (inl (ecl_cell_at V_eq_dec (er_cells X) u) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj))) (map fst (qb_from b1)))));
      [|symmetry; exact (RC Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e'' b1 X Hb1 HX)].
    unfold ecl_sub_row. rewrite Hb1. cbv beta iota.
    f_equal. f_equal. apply map_ext_in. intros u Hu'. cbv beta.
    destruct (Hzw v e'' b1 u img Hv Hb1 Hu' Hi) as [w [x [Hw [Hx Hc]]]].
    destruct (Hu u Hu') as [x' [n [Hx' [_ [Htr Hal]]]]].
    rewrite Hx in Hx'. injection Hx' as Hx'. subst x'.
    rewrite Hw. f_equal. f_equal. transitivity n;
      [apply ecl_pth_cell_at; exact (Hc _ Htr)|symmetry; apply ecl_pth_cell_at; exact Hal]. }
  assert (KEYW : forall v e'' b1 u, In (v, inl e'') (qb_from b2') ->
            q_block_of En2_eq_dec Q1 e'' = Some b1 ->
            In u (map fst (qb_from b1)) ->
            exists w n, Spec.eval_query_comp.qc_iso_fwd V V_eq_dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v u = Some w
              /\ Spec.base_term_type.assoc_lookup V_eq_dec w (er_cells z) = Some (inl n)).
  { intros v e'' b1 u Hv Hb1 Hu'.
    destruct (Himg v e'' Hv) as [img [b1' [Hi [Hty Hb1']]]].
    rewrite Hb1 in Hb1'. injection Hb1' as Hb1'. subst b1'.
    destruct (SV Lo1 Rd Dc Sp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e b b2 ps r Bk img e'' b1 Hty Hb1)
      as [t' [X [j [_ [_ [HX [Hj [Ht2j Hu]]]]]]]].
    destruct (Hzw v e'' b1 u img Hv Hb1 Hu' Hi) as [w [x [Hw [Hx Hc]]]].
    destruct (Hu u Hu') as [x' [n [Hx' [_ [Htr Hal]]]]].
    rewrite Hx in Hx'. injection Hx' as Hx'. subst x'.
    exists w, n. split; [exact Hw|exact (Hc _ Htr)]. }
  assert (SUBS : forall v e'', In (v, inl e'') (qb_from b2') ->
            In ((ecl_sub_row V_eq_dec En2_eq_dec Q1) (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v e'' z) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e'')).
  { intros v e'' Hv. destruct (KEY v e'' Hv) as [img [X [j [_ [Hs [HX _]]]]]].
    rewrite Hs. exact HX. }
  exists z, b', b2', ps'.
  split; [exact Hz|].
  split.
  - destruct (O12FK V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C k e e' ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) b2' t2 Hk He Hm Hb2' Ht2) as [cs [Hf12 HF2]].
    rewrite Hf12. f_equal.
    unfold ecl_f. rewrite Hb2', Hps'. cbv beta iota zeta.
    f_equal. f_equal.
    refine (ecl_pth_f2_eq_map _ _ _ _ _ HF2).
    intros [v s] c Hp [Hfst Hc].
    destruct (Hall (v, s) Hp) as [e'' Hs]. simpl in Hs. subst s.
    destruct (KEY v e'' Hp) as [img [X [j [Hi [Hsub' [HX [Hj Ht2j]]]]]]].
    specialize (Hc img Hi). rewrite Ht2j in Hc.
    destruct c as [cv cc]. simpl in Hfst, Hc. injection Hc as Hc. subst cv cc.
    simpl. rewrite Hsub', Hj. reflexivity.
  - split; [exact Hb'|]. split; [exact Hb2'|]. split; [exact Hps'|].
    split; [|exact SUBS].
    exact (FITS Lo1 Sp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 C e' b' b2' ps' z cells Hb' Hb2' Hps' Hfrom' Hzc Hcf KEYW SUBS).
Qed.

Print Assumptions ecl_w2_assemble.
Print Assumptions ecl_fkc_assemble.
