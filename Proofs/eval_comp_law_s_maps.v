(* Step ecl_s_maps (conjunct 1 of ecl_iso_rows): ecl_f sends rows of o to
   rows of o12.

   Status: proved (ecl_s_maps_proof, closed under the global context).
   ecl_maps_modulo_gap covers composite blocks with a non-empty FROM;
   ecl_maps_gap_proof the empty-FROM case: then ps = [], so every Q1
   block of a Q2 FROM entity has an empty FROM, that property is closed
   under the foreign keys of Q1's target (q_fk_valid, empty typeside),
   so every WHERE equation of the Q2 block translates to no equation
   (w2 = []) and ecl_s_w2 gives the Q2 WHERE on ecl_f e r. Helpers in
   Proofs/eval_comp_law_s_maps_gap.v. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_query_check
  Proofs.base_term_type Proofs.eval_query_comp_core Proofs.eval_comp_law_s_maps_gap.
Import CqlCoq.Proofs.eval_comp_law_iface.
Import CqlCoq.Proofs.eval_comp_law_s_maps_gap.
Set Warnings "-register-all".

Lemma ecl_maps_eqs_app (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop)
    (from : list (V * (En1 + Ty))) (e1 e2 : list (q_eq V Ty Sym Fk1 Att1 Obj))
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P from (e1 ++ e2) r ->
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P from e1 r.
Proof.
  intros H eq Hin. apply H. apply in_or_app. left. exact Hin.
Qed.

Lemma ecl_maps_eqs_tl (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop)
    (from : list (V * (En1 + Ty))) (e1 e2 : list (q_eq V Ty Sym Fk1 Att1 Obj))
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P from (e1 ++ e2) r ->
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P from e2 r.
Proof.
  intros H eq Hin. apply H. apply in_or_app. right. exact Hin.
Qed.

Lemma ecl_maps_nil_dec {A : Type} (l : list A) : l = [] \/ l <> [].
Proof. destruct l; [left; reflexivity|right; discriminate]. Qed.

Lemma ecl_maps_sks_nil {V Ty En : Type} (l : list (V * (En + Ty))) :
  qb_sks_of l = [] -> forall p, In p l -> exists en, snd p = inl en.
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intros Hs p Hp.
  - destruct Hp.
  - destruct Hp as [<-|Hp]; [exists en; reflexivity|exact (IH Hs p Hp)].
  - discriminate Hs.
Qed.

Lemma ecl_maps_gens_in {V Ty En : Type} (l : list (V * (En + Ty))) v e' :
  In (v, inl e') l -> In (v, e') (qb_gens_of l).
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intros Hp.
  - destruct Hp.
  - destruct Hp as [Hp|Hp].
    + injection Hp as <- <-. left. reflexivity.
    + right. exact (IH Hp).
  - destruct Hp as [Hp|Hp]; [discriminate Hp|exact (IH Hp)].
Qed.

Lemma ecl_maps_forall2_map {A B : Type} (R : A -> B -> Prop) (g : A -> B) (l : list A) :
  (forall p, In p l -> R p (g p)) -> Forall2 R l (map g l).
Proof.
  induction l as [|p l IH]; simpl; intros H; constructor.
  - apply H. left. reflexivity.
  - apply IH. intros q Hq. apply H. right. exact Hq.
Qed.

Lemma ecl_maps_combine_map {A B C : Type} (f : A -> B) (g : A -> C) (l : list A) :
  combine (map f l) (map g l) = map (fun p => (f p, g p)) l.
Proof. induction l as [|p l IH]; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.

(* The case of ecl_s_maps left open: the composite block of e has an empty FROM (so no WHERE check in o). *)
Definition ecl_maps_gap : Prop :=
  ecl_l_rows_o ->
  ecl_l_rows_o1 ->
  ecl_l_rows_o12 ->
  ecl_s_read ->
  ecl_s_decl ->
  ecl_s_split ->
  ecl_s_w1 ->
  ecl_s_w2 ->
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
    let RD := ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
    let YD := talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (* the queries and their composite *)
    q_src Q2 = q_dst Q1 ->
    (forall i j, nm i = nm j -> i = j) ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 qfuel fk_dv1 Q1 ->
    ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
      d_of2 qfuel fk_dv2 Q2 ->
    Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q ->
    (* the empty typeside *)
    ecl_empty_ts (q_src Q1) -> ecl_empty_ts (q_dst Q1) ->
    ecl_empty_ts (q_dst Q2) ->
    inst_sks I = [] ->
    (* the instance and its decider *)
    inst_sch I = q_src Q1 ->
    ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage I)) q ->
    (* the runs *)
    eval_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = ev_ok o ->
    eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q1 T A q = ev_ok o1 ->
    ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
    eval_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3
      (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
      Att3_eq_dec RD YD Q2 T2 A2
      (eval_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q1 T A q)
      = ev_ok o12 ->
    forall e r b, q_block_of En3_eq_dec Q e = Some b -> qb_from b = [] -> In e (sch_ens (q_dst Q2)) -> In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) e) ->
      In ((ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1) e r) (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec RD YD Obj_eq_dec o12) e).
Theorem ecl_maps_modulo_gap : ecl_maps_gap -> ecl_s_maps.
Proof.
  intros Hgap Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 RD YD H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e r He Hr.
  pose proof (Lo V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho.
  pose proof (Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho1.
  pose proof (Lo12 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho12.
  pose proof (Sread V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Hread.
  destruct (Ho e He) as (b & Hb & Hiff).
  destruct (proj1 (Hiff r) Hr) as (Hfit & Hq).
  destruct (Sdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e He) as (b' & b2 & ps & w1 & w2 & Hb' & Hb2 & Hps & Hw1 & Hw2 & Hfrom & Hwhere).
  rewrite Hb in Hb'. injection Hb' as <-.
  assert (Hc : qb_from b = [] \/ qb_from b <> []).
  { destruct (qb_from b); [left; reflexivity|right; discriminate]. }
  destruct Hc as [Hfb|Hne].
  { exact (Hgap Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e r b Hb Hfb He Hr). }
  destruct Hq as [Hq|Hq]; [exfalso; exact (Hne Hq)|].
  rewrite Hwhere in Hq.
  pose proof (ecl_maps_eqs_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq) as Hq1.
  pose proof (ecl_maps_eqs_tl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq) as Hq2.
  pose proof (ecl_maps_eqs_tl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq2) as Hq3.
  destruct (Ssplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps Hb Hb2 Hps Hfrom) as (Sp1 & _ & _).
  pose proof (Sw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps w1 w2 Hb Hb2 Hps Hw1 Hw2 Hfrom Hwhere r Hfit) as Hw1iff.
  pose proof (proj1 Hw1iff Hq1) as Hw1r.
  pose proof H4 as (_ & _ & _ & _ & Hchk2 & Hsks2 & _).
  pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
  assert (Hens : forall v e', In (v, inl e') (qb_from b2) -> In e' (sch_ens (q_dst Q1))).
  { intros v e' Hin.
    destruct (Hsorted e b2 Hb2) as (Hg & _ & _).
    rewrite <- H1. exact (Hg v e' (ecl_maps_gens_in _ v e' Hin)). }
  assert (Hsub : forall v e', In (v, inl e') (qb_from b2) ->
    In (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r)
       (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')).
  { intros v e' Hin.
    destruct (Sp1 r Hfit v e' Hin) as (b1 & Hb1 & Hfit1).
    destruct (Ho1 e' (Hens v e' Hin)) as (b1' & Hb1' & Hiff1).
    rewrite Hb1 in Hb1'. injection Hb1' as <-.
    apply (proj2 (Hiff1 _)). split; [exact Hfit1|].
    destruct (ecl_maps_nil_dec (qb_from b1)) as [H|H]; [left; exact H|right].
    exact (Hw1r v e' b1 Hin Hb1). }
  destruct Hread as (R1 & R2 & R3 & R4).
  assert (Hrow : forall v e', In (v, inl e') (qb_from b2) ->
    exists j, ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1
                (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r) = Some j
              /\ In j (sat_en En2_eq_dec T2 e')).
  { intros v e' Hin.
    pose proof (Hsub v e' Hin) as Hs.
    destruct (R3 _ (R2 e' _ Hs)) as (j & Hj).
    exists j. split; [exact Hj|].
    apply (proj2 (R1 e' j)). exists (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r).
    split; [exact Hs|exact Hj]. }
  pose proof (Sw2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps w1 w2 Hb Hb2 Hps Hw1 Hw2 Hfrom Hwhere r Hfit Hsub) as Hw2iff.
  pose proof (proj1 Hw2iff Hq3) as Hres.
  destruct (Ho12 e He) as (b2' & Hb2' & Hiff12).
  rewrite Hb2 in Hb2'. injection Hb2' as <-.
  apply (proj2 (Hiff12 _)).
  split; [|right; exact Hres].
  pose (G := fun p : V * (En2 + Ty) =>
    match snd p with
    | inl e' => match ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1
                       (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) (fst p) e' r)
                with Some j => j | None => 0 end
    | inr _ => 0 end).
  unfold ecl_f. rewrite Hb2, Hps. cbv zeta.
  exists (map G (qb_from b2)). split.
  - apply ecl_maps_forall2_map. intros [v s] Hin.
    destruct (ecl_maps_sks_nil _ (Hsks2 e b2 Hb2) _ Hin) as (en & Hen). simpl in Hen. subst s.
    exists en. split; [reflexivity|].
    destruct (Hrow v en Hin) as (j & Hj & Hjin).
    subst G. simpl. rewrite Hj. exact Hjin.
  - f_equal. f_equal.
    rewrite map_map, ecl_maps_combine_map.
    try reflexivity.
Qed.

Theorem ecl_maps_gap_proof : ecl_maps_gap.
Proof.
  intros Lo Lo1 Lo12 Sread Sdecl Ssplit Sw1 Sw2.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 RD YD H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e r b Hb Hfb He Hr.
  pose proof (Lo V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho.
  pose proof (Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho1.
  pose proof (Lo12 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho12.
  pose proof (Sread V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Hread.
  destruct (Ho e He) as (b0 & Hb0 & Hiff).
  rewrite Hb in Hb0. injection Hb0 as <-.
  destruct (proj1 (Hiff r) Hr) as (Hfit & _).
  destruct (Sdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e He) as (b' & b2 & ps & w1 & w2 & Hb' & Hb2 & Hps & Hw1 & Hw2 & Hfrom & Hwhere).
  rewrite Hb in Hb'. injection Hb' as <-.
  assert (Hps0 : ps = []).
  { rewrite Hfrom in Hfb. exact (maps_gap_from_of_nil nm ps Hfb). }
  (* the two queries' checks *)
  pose proof H3 as (_ & _ & _ & _ & Hchk1 & Hsks1 & _).
  pose proof H4 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk1)) as (Htot1 & _ & Hfkv1).
  pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
  (* E en: the Q1 block of en has an empty FROM *)
  set (E := fun en : En2 => exists b1, q_block_of En2_eq_dec Q1 en = Some b1 /\ qb_from b1 = []).
  assert (HEfk : forall k e1 e2, Spec.base_term_type.maps_to (sch_fks (q_dst Q1)) k (e1, e2) -> E e1 -> E e2).
  { intros k e1 e2 Hm (b1 & Hb1 & Hf1).
    pose proof (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fk2_eq_dec _ _ _) Hm) as Hl.
    assert (Hhk : Spec.base_term_type.has_key (q_fks Q1) k).
    { destruct Htot1 as (_ & _ & _ & _ & Hk & _). apply Hk.
      exists (e1, e2). exact (maps_gap_maps_to_in _ _ _ Hm). }
    destruct (Hfkv1 k Hhk e1 e2 Hl) as (Tf & HT & Hgens & _).
    unfold q_fk_transform in HT. rewrite Hl in HT.
    destruct (q_block_of En2_eq_dec Q1 e2) as [b2'|] eqn:Hb2'; [|discriminate HT].
    rewrite Hb1 in HT.
    destruct (q_fk_of Fk2_eq_dec Q1 k) as [c|]; [|discriminate HT].
    injection HT as <-.
    exists b2'. split; [exact Hb2'|].
    apply maps_gap_gens_sks_nil; [|exact (Hsks1 e2 b2' Hb2')].
    destruct (qb_gens_of (qb_from b2')) as [|[x en] gs] eqn:Hg; [reflexivity|exfalso].
    destruct (Hgens x en) as (u & _ & Hu).
    { cbn. rewrite Hg. left. reflexivity. }
    unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
      Spec.base_transform_shape.tsh_type in Hu.
    apply Proofs.base_term_type.term_type_correct_proof in Hu.
    refine (maps_gap_hs obj_test _ (fun _ => False) _ _ _ _ (fun _ _ _ _ H => H) Hu).
    - cbn. rewrite (proj1 H6). reflexivity.
    - intros g en' Hm'. cbn in Hm'. rewrite Hf1 in Hm'. exact (maps_gap_maps_to_nil _ _ Hm'). }
  assert (HEgen : forall g en, In (g, en) (qb_gens_of (eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2))) -> E en).
  { intros g en Hin.
    unfold eval_query_comp.qc_block_pairs, eval_query_comp.qc_q2_block in Hps.
    rewrite Hb2 in Hps.
    destruct (eval_query_comp.qc_gen_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [gbs|] eqn:Hgb; [|discriminate Hps].
    destruct (eval_query_comp.qc_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [_|]; [|discriminate Hps].
    injection Hps as Hps. rewrite Hps0 in Hps.
    apply app_eq_nil in Hps. destruct Hps as [Hc _].
    unfold eval_query_comp.qc_gen_blocks in Hgb.
    apply Proofs.eval_query_comp_core.qc_map_forall2 in Hgb.
    destruct (maps_gap_f2_left _ _ _ (g, en) Hgb (maps_gap_sort_in _ _ _ Hin)) as (pb & Hpb & Hf).
    cbn beta in Hf. unfold eval_query_comp.qc_q1_block in Hf.
    destruct (q_block_of En2_eq_dec Q1 (snd (g, en))) as [b1|] eqn:Hb1; [|discriminate Hf].
    injection Hf as <-.
    exists b1. split; [exact Hb1|].
    pose proof (maps_gap_concat_nil _ Hc _ (in_map _ _ _ Hpb)) as Hn.
    apply map_eq_nil in Hn. cbn in Hn.
    exact (maps_gap_q1_vars_nil _ _ _ _ Hn). }
  assert (HEb2 : forall v e', In (v, inl e') (qb_from b2) -> E e').
  { intros v e' Hin. apply (HEgen v e').
    rewrite (maps_gap_dedup_id V_eq_dec _ [] (Hnd2 e b2 Hb2) (fun _ _ H => H)).
    exact (ecl_maps_gens_in _ v e' Hin). }
  assert (Hw2nil : w2 = []).
  { unfold eval_query_comp.qc_q2_eqs in Hw2.
    destruct (eval_query_comp.qc_map _ _ _ _ _ _ _ _ _ _ _ _ _) as [ls|] eqn:Hm; [|discriminate Hw2].
    injection Hw2 as <-. apply maps_gap_concat_all_nil. intros l Hl.
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hm l Hl) as (eq & _ & Hf).
    unfold eval_query_comp.qc_q2_eq in Hf.
    destruct (eval_query_comp.qc_q2_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [s|w why] eqn:Ht; [|discriminate Hf].
    unfold eval_query_comp.qc_q2_type in Ht.
    apply Proofs.base_term_type.term_type_correct_proof in Ht.
    assert (Hs : match s with Spec.base_term_type.s_en en => E en
                            | Spec.base_term_type.s_ty _ => False end).
    { refine (maps_gap_hs obj_test _ E _ _ _ _ _ Ht).
      - cbn. rewrite H1, (proj1 H7). reflexivity.
      - intros g en Hm'. exact (HEgen g en (maps_gap_maps_to_in _ _ _ Hm')).
      - cbn. rewrite H1. exact HEfk. }
    destruct s as [ty|en]; [destruct Hs|].
    destruct Hs as (b1 & Hb1 & Hf1).
    unfold eval_query_comp.qc_q1_block in Hf. rewrite Hb1, Hf1 in Hf. cbn in Hf.
    injection Hf as <-. reflexivity. }
  destruct (Ssplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps Hb Hb2 Hps Hfrom) as (Sp1 & _ & _).
  assert (Hens : forall v e', In (v, inl e') (qb_from b2) -> In e' (sch_ens (q_dst Q1))).
  { intros v e' Hin.
    destruct (Hsorted e b2 Hb2) as (Hg & _ & _).
    rewrite <- H1. exact (Hg v e' (ecl_maps_gens_in _ v e' Hin)). }
  assert (Hsub : forall v e', In (v, inl e') (qb_from b2) ->
    In (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r)
       (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e')).
  { intros v e' Hin.
    destruct (Sp1 r Hfit v e' Hin) as (b1 & Hb1 & Hfit1).
    destruct (Ho1 e' (Hens v e' Hin)) as (b1' & Hb1' & Hiff1).
    rewrite Hb1 in Hb1'. injection Hb1' as <-.
    apply (proj2 (Hiff1 _)). split; [exact Hfit1|left].
    destruct (HEb2 v e' Hin) as (b1'' & Hb1'' & Hf1).
    rewrite Hb1 in Hb1''. injection Hb1'' as <-. exact Hf1. }
  destruct Hread as (R1 & R2 & R3 & R4).
  assert (Hrow : forall v e', In (v, inl e') (qb_from b2) ->
    exists j, ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1
                (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r) = Some j
              /\ In j (sat_en En2_eq_dec T2 e')).
  { intros v e' Hin.
    pose proof (Hsub v e' Hin) as Hs.
    destruct (R3 _ (R2 e' _ Hs)) as (j & Hj).
    exists j. split; [exact Hj|].
    apply (proj2 (R1 e' j)). exists (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) v e' r).
    split; [exact Hs|exact Hj]. }
  pose proof (Sw2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 e b b2 ps w1 w2 Hb Hb2 Hps Hw1 Hw2 Hfrom Hwhere r Hfit Hsub) as Hw2iff.
  assert (Hq3 : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
      (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
      (qb_from b) w2 r).
  { unfold ecl_eqs_hold. intros eq Hin. rewrite Hw2nil in Hin. destruct Hin. }
  pose proof (proj1 Hw2iff Hq3) as Hres.
  destruct (Ho12 e He) as (b2' & Hb2' & Hiff12).
  rewrite Hb2 in Hb2'. injection Hb2' as <-.
  apply (proj2 (Hiff12 _)).
  split; [|right; exact Hres].
  pose (G := fun p : V * (En2 + Ty) =>
    match snd p with
    | inl e' => match ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1
                       (ecl_sub_row V_eq_dec En2_eq_dec Q1 (eval_query_comp.qc_iso_of V Ty En1 nm ps) (fst p) e' r)
                with Some j => j | None => 0 end
    | inr _ => 0 end).
  unfold ecl_f. rewrite Hb2, Hps. cbv zeta.
  exists (map G (qb_from b2)). split.
  - apply ecl_maps_forall2_map. intros [v s] Hin.
    destruct (ecl_maps_sks_nil _ (Hsks2 e b2 Hb2) _ Hin) as (en & Hen). simpl in Hen. subst s.
    exists en. split; [reflexivity|].
    destruct (Hrow v en Hin) as (j & Hj & Hjin).
    subst G. simpl. rewrite Hj. exact Hjin.
  - f_equal. f_equal.
    rewrite map_map, ecl_maps_combine_map.
    try reflexivity.
Qed.

Theorem ecl_s_maps_proof : ecl_s_maps.
Proof. exact (ecl_maps_modulo_gap ecl_maps_gap_proof). Qed.

Print Assumptions ecl_s_maps_proof.
