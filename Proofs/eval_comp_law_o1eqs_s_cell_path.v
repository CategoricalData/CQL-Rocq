(* Step ecl_oe_cell_path of eval-comp-law, a sub-step of
   ecl_o12_o1_eqs (see Proofs/eval_comp_law_o1eqs_iface.v).

   Along a side t of a target equation read from the row r to the row z,
   z's cell at a FROM variable u of b's block is VAL r of u carried
   along t. One induction on the sort derivation of t proves, at every
   subterm of entity sort b: the entity is declared, the row read is a row
   of o1 at b, and any term w0 carried to w along t has VAL r w = VAL z w0
   (when the latter has a value). The step case is the premise
   ecl_oe_fk_cell; the one fact it needs on the cells of a row (that the
   cells with a value are at FROM variables) comes from ecl_pth_row_canon. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_schema_check.
From CqlCoq Require Spec.base_term_type Spec.base_transform
  Spec.base_decide_sound Spec.base_saturate_correct Spec.eval_query_check
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Proofs.base_term_type Proofs.eval_comp_law_o12_s_o1_fks
  Proofs.eval_comp_law_path_s_pth_row_canon Proofs.eval_comp_law_s_rows_o1
  Proofs.eval_comp_law_s_block Proofs.eval_comp_law_s_where_q1.
Set Warnings "-register-all".

Lemma oe_cell_path_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

(* A source term read on a row, pushed through a transform: when each cell
   of the row with a value is read by the images of the transform on the
   row z', the value is kept. *)
Lemma oe_cell_path_val_tf
    {V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (Tr : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
    (z z' : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (H : forall g m img,
       Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells z) = Some (inl m) ->
       Spec.base_transform.tf_gen_img V_eq_dec Tr g = Some img ->
       @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T z' img = Some m) :
  forall (w0 w1 : term V Ty Sym Fk1 Att1 V V Obj) n,
    @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T z w0 = Some n ->
    Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tr w0 = inl w1 ->
    @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T z' w1 = Some n.
Proof.
  intros w0. induction w0 as [x|o ty|k a IH|a0 a IH|g|s|f args]; intros w1 n Hv Ha;
    unfold ecl_oe_val in Hv |- *; cbn [term_fold] in Hv; try discriminate Hv.
  - cbn [Spec.base_transform.tf_apply] in Ha.
    destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tr a) as [a1|e] eqn:Ea;
      [|discriminate Ha].
    injection Ha as <-. cbn [term_fold].
    destruct (term_fold (fun _ => None) (fun _ _ => None) (fun _ _ => None)
      (fun (k0 : Fk1) (m : option nat) => match m with Some n0 => sat_fk Fk1_eq_dec T k0 n0 | None => None end)
      (fun _ _ => None)
      (fun g : V => match Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells z) with
                    | Some (inl n0) => Some n0 | _ => None end) (fun _ => None) a) as [m|] eqn:Em;
      [|discriminate Hv].
    assert (E1 : ecl_oe_val V_eq_dec Fk1_eq_dec T z a = Some m) by exact Em.
    pose proof (IH a1 m E1 eq_refl) as E2. unfold ecl_oe_val in E2. rewrite E2. exact Hv.
  - cbn [Spec.base_transform.tf_apply] in Ha.
    unfold Spec.base_transform.tf_gen_img in Ha.
    destruct (Spec.base_term_type.assoc_lookup V_eq_dec g (Spec.base_transform.tf_gens Tr))
      as [img|] eqn:Eg; [|discriminate Ha].
    injection Ha as <-.
    destruct (Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells z)) as [[m|c]|] eqn:Ec;
      try discriminate Hv.
    injection Hv as Hv1; subst.
    exact (H _ _ _ Ec Eg).
Qed.

(* The cells of a row of o1 at b: a FROM variable has a number; a name with a
   value is a FROM variable. *)
Lemma oe_cell_path_lk_map {V X : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (h : V -> X) (L : list V) u :
  In u L ->
  Spec.base_term_type.assoc_lookup dec u (map (fun x => (x, h x)) L) = Some (h u).
Proof.
  induction L as [|x L IH]; cbn; intros Hu; [destruct Hu|].
  destruct (dec u x) as [->|n]; [reflexivity|].
  apply IH. destruct Hu as [->|Hu]; [exfalso; apply n; reflexivity|exact Hu].
Qed.

Lemma oe_cell_path_lk_in {V X : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (h : V -> X) (L : list V) u v :
  Spec.base_term_type.assoc_lookup dec u (map (fun x => (x, h x)) L) = Some v -> In u L.
Proof.
  induction L as [|x L IH]; cbn; intros Hu; [discriminate Hu|].
  destruct (dec u x) as [->|n]; [left; reflexivity|].
  right. exact (IH Hu).
Qed.

Lemma oe_cell_path_key {V En Ty : Type} (l : list (V * (En + Ty))) (u : V) :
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

Lemma oe_cell_path_gen_in {V En Ty : Type} (l : list (V * (En + Ty))) (u : V) en :
  In (u, en) (qb_gens_of l) -> In u (map fst l).
Proof.
  induction l as [|[x [e|ty]] l IH]; cbn; intros Hu; [destruct Hu| |].
  - destruct Hu as [E|Hu]; [injection E as <- _; left; reflexivity|right; exact (IH Hu)].
  - right. exact (IH Hu).
Qed.

Lemma oe_cell_path_maps_single {A B : Type} (a x : A) (b y : B) :
  Spec.base_term_type.maps_to [(a, b)] x y -> y = b.
Proof.
  intros (l1 & l2 & E & _).
  destruct l1 as [|p l1]; cbn in E.
  - injection E as _ <- _. reflexivity.
  - injection E as _ E. destruct l1; discriminate E.
Qed.

Lemma oe_cell_path_maps_nil {A B : Type} (x : A) (y : B) :
  Spec.base_term_type.maps_to [] x y -> False.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

(* The carry along a variable is the identity (when the block exists). *)
Lemma oe_cell_path_carry_var
    {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (x : V) (b : En2) (w0 w : term V Ty Sym Fk1 Att1 V V Obj) :
  @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec En2_eq_dec Fk2_eq_dec Q
    (@t_var V Ty Sym Fk2 Att2 Empty_set Empty_set Obj x) w0 b = inl w ->
  w = w0.
Proof.
  unfold Spec.eval_query_check.q_carry. cbn [Spec.eval_query_check.q_path].
  cbn [Spec.eval_query_check.q_compose].
  destruct (q_block_of En2_eq_dec Q b) as [bb|]; cbn [Spec.eval_query_check.q_apply];
    intro H; [|discriminate H].
  injection H as <-. reflexivity.
Qed.

(* One step of the carry: along t_fk k arg. *)
Lemma oe_cell_path_carry_fk
    {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (k : Fk2) (arg : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj)
    (e1 e2 b : En2) (w0 w : term V Ty Sym Fk1 Att1 V V Obj) :
  Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
  @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec En2_eq_dec Fk2_eq_dec Q
    (@t_fk V Ty Sym Fk2 Att2 Empty_set Empty_set Obj k arg) w0 b = inl w ->
  exists Tk w1,
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl Tk /\
    Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w0 = inl w1 /\
    @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Q arg w1 e1 = inl w.
Proof.
  intros Hl. unfold Spec.eval_query_check.q_carry. cbn [Spec.eval_query_check.q_path].
  destruct (Spec.eval_query_check.q_path V Ty Sym Fk2 Att2 Obj arg) as [l|] eqn:Ep; [|intro H; discriminate H].
  cbn [Spec.eval_query_check.q_compose]. rewrite Hl.
  destruct (@Spec.eval_query_check.q_compose V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Fk2_eq_dec Q l e1)
    as [ts|f] eqn:Ec; [|intro H; discriminate H].
  destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [Tk|m] eqn:Et;
    [|intro H; discriminate H].
  cbn [Spec.eval_query_check.q_apply].
  destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w0) as [w1|m] eqn:Ea;
    [|intro H; discriminate H].
  intro H. exists Tk, w1. split; [reflexivity|]. split; [exact Ea|].
  try rewrite Ec. exact H.
Qed.

(*... and its converse for a one-step path. *)
Lemma oe_cell_path_carry_fk1
    {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (k : Fk2) (x : V)
    (e1 e2 : En2) (w0 w1 : term V Ty Sym Fk1 Att1 V V Obj) Tk b1 :
  Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
  q_block_of En2_eq_dec Q e1 = Some b1 ->
  q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl Tk ->
  Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w0 = inl w1 ->
  @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
    V_eq_dec En2_eq_dec Fk2_eq_dec Q
    (@t_fk V Ty Sym Fk2 Att2 Empty_set Empty_set Obj k
       (@t_var V Ty Sym Fk2 Att2 Empty_set Empty_set Obj x)) w0 e2 = inl w1.
Proof.
  intros Hl Hb Ht Ha. unfold Spec.eval_query_check.q_carry.
  cbn [Spec.eval_query_check.q_path Spec.eval_query_check.q_compose].
  rewrite Hl, Hb, Ht. cbn [Spec.eval_query_check.q_apply]. rewrite Ha. reflexivity.
Qed.

(* A successful q_fk_transform needs both blocks. *)
Lemma oe_cell_path_fkt_blocks
    {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) k Tk e1 e2 :
  q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl Tk ->
  Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
  (exists b2, q_block_of En2_eq_dec Q e2 = Some b2) /\
  (exists b1, q_block_of En2_eq_dec Q e1 = Some b1).
Proof.
  unfold q_fk_transform. intros Ht Hl. rewrite Hl in Ht.
  destruct (q_block_of En2_eq_dec Q e2) as [b2|]; [|discriminate Ht].
  destruct (q_block_of En2_eq_dec Q e1) as [b1|]; [|discriminate Ht].
  split; [exists b2|exists b1]; reflexivity.
Qed.

(* A foreign key read in the view. *)
Lemma oe_cell_path_sem_fk {V Ty Sym Fk Att G K Obj En Att' R Val : Type}
    (view : ecl_view En Fk Att' R Val) (env : V -> option R)
    (genv : G -> option R) (k : Fk) (a : term V Ty Sym Fk Att G K Obj) (z : R) :
  ecl_o12_sem view env genv (t_fk k a) = Some z ->
  exists z', ecl_o12_sem view env genv a = Some z' /\ vw_fk view z' k = Some z.
Proof.
  change (ecl_o12_sem view env genv (t_fk k a)) with
    (match ecl_o12_sem view env genv a with Some r => vw_fk view r k | None => None end).
  destruct (ecl_o12_sem view env genv a) as [r|] eqn:E; intro H;
    [exists r; split; [reflexivity|exact H]|discriminate H].
Qed.

(* The cells of a row of o1: the row-canon shape gives (i) a cell with a
   value is at a generator of the block, (ii) a generator has a number. *)
Lemma oe_cell_path_rc {V En Ty C : Type}
    (dec : forall x y : V, {x = y} + {x <> y})
    (from : list (V * (En + Ty))) (h : V -> nat)
    (cells : list (V * (nat + C))) :
  qb_sks_of from = [] ->
  cells = rev (map (fun u : V => (u, (inl (h u) : nat + C))) (map fst from)) ->
  (forall g n, Spec.base_term_type.assoc_lookup dec g cells = Some (inl n) ->
     exists en, In (g, en) (qb_gens_of from)) /\
  (forall u en, In (u, en) (qb_gens_of from) ->
     exists n, Spec.base_term_type.assoc_lookup dec u cells = Some (inl n)).
Proof.
  intros Hs Ec. split.
  - intros g n Hl. rewrite Ec, <- map_rev in Hl.
    apply oe_cell_path_lk_in in Hl. apply in_rev in Hl.
    exact (oe_cell_path_key from g Hs Hl).
  - intros u en Hu. apply oe_cell_path_gen_in in Hu. apply in_rev in Hu.
    rewrite Ec, <- map_rev.
    exists (h u).
    exact (oe_cell_path_lk_map dec (fun x => (inl (h x) : nat + C)) _ u Hu).
Qed.

Lemma oe_cell_path_l_rows_o1 : ecl_l_rows_o1.
Proof.
  exact (Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
           Proofs.eval_comp_law_s_block.ecl_s_block_proof
           Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof).
Qed.

Theorem ecl_oe_cell_path_proof : ecl_oe_cell_path.
Proof.
  unfold ecl_oe_cell_path.
  intros Hfkc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  cbv zeta.
  intros Hctx eq t b br r z u en1 w Heq Hsort Hr HSEM Hbr Hu Hw.
  assert (Hc := Hctx).
  unfold ecl_pth_ctx in Hc.
  destruct Hc as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11
                    & H12 & H13 & H14 & H15 & H16).
  assert (Hq1 := H3).
  unfold ecl_query_ok in Hq1.
  destruct Hq1 as (_ & _ & _ & _ & _ & Hs & _).
  pose proof (Hfkc V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
    ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
    d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12) as FKC.
  cbv zeta in FKC.
  specialize (FKC Hctx).
  (* RC *)
  assert (RC : forall e bb X,
    q_block_of En2_eq_dec Q1 e = Some bb ->
    In X (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) e) ->
    (forall g n, Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells X) = Some (inl n) ->
       exists en', In (g, en') (qb_gens_of (qb_from bb))) /\
    (forall u0 en', In (u0, en') (qb_gens_of (qb_from bb)) ->
       exists n, Spec.base_term_type.assoc_lookup V_eq_dec u0 (er_cells X) = Some (inl n))).
  { intros e bb X Hb HX.
    pose proof (Hs e bb Hb) as Hsk.
    pose proof (Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_proof oe_cell_path_l_rows_o1
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
      ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
      d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
      Hctx e bb X Hb HX) as E.
    pose proof (f_equal (@er_cells V Ty En2 Sym Fk1 Att1 Gen Sk Obj) E) as Ec.
    cbn [er_cells] in Ec.
    exact (oe_cell_path_rc V_eq_dec (qb_from bb)
      (fun u0 => ecl_cell_at V_eq_dec (er_cells X) u0) (er_cells X) Hsk Ec). }
  (* KEY *)
  assert (KEY : forall t0 s0,
    Spec.base_term_type.has_sort obj_test (sch_decls java_tys (q_dst Q1)) (eq_ctxt eq) (eq_ctxe eq) t0 s0 ->
    forall b0, s0 = Spec.base_term_type.s_en b0 ->
    forall r0 z0,
      In r0 (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
                  (sch_eq_en eq)) ->
      ecl_o12_sem (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
                  (fun _ => Some r0) (fun g : Empty_set => match g with end) t0 = Some z0 ->
      In b0 (sch_ens (q_dst Q1)) /\
      In z0 (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) b0) /\
      (forall w0 w' n,
        @Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
          V_eq_dec En2_eq_dec Fk2_eq_dec Q1 t0 w0 b0 = inl w' ->
        @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T z0 w0 = Some n ->
        @ecl_oe_val V Ty Sym En1 Fk1 Att1 Gen Sk Obj En2 V_eq_dec Fk1_eq_dec T r0 w' = Some n)).
  { intros t0 s0 Hh.
    induction Hh as [x ty Hm Hn Hd|x en0 Hm Hn Hd|o0 ty c Hm Ho Hd|f args dom cod Hm HF2 Hd
      |a arg en0 ty Hm Ha IH Hd|k arg en1' en2' Hm Ha IH Hd|g en0 Hm Hd|sk ty Hm Hd];
      intros b0 Een r0 z0 Hr0 HS; try discriminate Een.
    - (* variable *)
      injection Een as <-.
      assert (Hbe : en0 = sch_eq_en eq) by exact (oe_cell_path_maps_single _ _ _ _ Hm).
      subst en0.
      unfold ecl_o12_sem in HS. cbn [term_fold] in HS. injection HS as <-.
      split; [exact Hd|]. split; [exact Hr0|].
      intros w0 w' n Hc Hv.
      apply oe_cell_path_carry_var in Hc. subst w'. exact Hv.
    - (* foreign key *)
      injection Een as <-.
      destruct (oe_cell_path_sem_fk _ _ _ _ _ _ HS) as (z' & Hz' & Hfk).
      destruct (IH en1' eq_refl r0 z' Hr0 Hz') as (Hen1 & Hz'rows & Hcar).
      pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hm) as Hkl.
      change (Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (en1', en2')) in Hkl.
      pose proof (Proofs.eval_comp_law_o12_s_o1_fks.ecl_o12_o1_fks_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
        Gen Sk Obj Cls
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y
        ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2
        d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
        H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16
        k en1' en2' z' (eq_trans (oe_cell_path_kl Fk2_eq_dec k _) Hkl) Hen1 Hz'rows)
        as (zz & Hzz & Hzzrows & _).
      rewrite Hzz in Hfk. injection Hfk as <-.
      split; [exact Hd|]. split; [exact Hzzrows|].
      intros w0 w' n Hc Hv.
      destruct (oe_cell_path_carry_fk V_eq_dec En2_eq_dec Fk2_eq_dec Q1 k arg en1' en2' en2' w0 w'
        Hkl Hc) as (Tk & w1 & HTk & Hap & Hc1).
      destruct (oe_cell_path_fkt_blocks En2_eq_dec Fk2_eq_dec Q1 k Tk en1' en2' HTk Hkl)
        as ((bb2 & Hbb2) & (bb1 & Hbb1)).
      refine (Hcar w1 w' n Hc1 _).
      refine (oe_cell_path_val_tf V_eq_dec Fk1_eq_dec T Tk zz z' _ w0 w1 n Hv Hap).
      intros g m img Hl Hg.
      destruct (RC en2' bb2 zz Hbb2 Hzzrows) as (Ri & _).
      destruct (Ri g m Hl) as (en'' & Hgen).
      pose proof (oe_cell_path_carry_fk1 V_eq_dec En2_eq_dec Fk2_eq_dec Q1 k
        (sch_eq_var eq) en1' en2' (@t_gen V Ty Sym Fk1 Att1 V V Obj g) img Tk bb1
        Hkl Hbb1 HTk) as Hc2.
      assert (Hap2 : Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk
                (@t_gen V Ty Sym Fk1 Att1 V V Obj g) = inl img).
      { cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_gen_img in Hg.
        unfold Spec.base_transform.tf_gen_img. rewrite Hg. reflexivity. }
      destruct (FKC k en1' en2' (sch_eq_var eq) z' zz bb2 g en'' img
        (eq_trans (oe_cell_path_kl Fk2_eq_dec k _) Hkl) Hen1 Hz'rows Hzz Hbb2 Hgen
        (Hc2 Hap2)) as (n0 & Hv0 & Hl0).
      rewrite Hl in Hl0. injection Hl0 as <-. exact Hv0.
    - (* generator *)
      exfalso. exact (oe_cell_path_maps_nil _ _ Hm).
  }
  assert (Hsort' : Spec.base_term_type.has_sort obj_test (sch_decls java_tys (q_dst Q1)) (eq_ctxt eq) (eq_ctxe eq)
                     t (Spec.base_term_type.s_en b)) by exact Hsort.
  destruct (KEY t _ Hsort' b eq_refl r z Hr HSEM) as (_ & Hz & Hcarry).
  destruct (RC b br z Hbr Hz) as (_ & Rii).
  destruct (Rii u en1 Hu) as (n & Hl).
  exists n. split; [|exact Hl].
  refine (Hcarry (@t_gen V Ty Sym Fk1 Att1 V V Obj u) w n Hw _).
  unfold ecl_oe_val. cbn [term_fold]. rewrite Hl. reflexivity.
Qed.

Print Assumptions ecl_oe_cell_path_proof.
