(* Proofs for piece eval-inst-valid, part (3) "attributes" of
   eval_out_valid.
   Statement: Spec/eval_inst_valid.v.
   evv_part3: under evv_valid_scope, conjunct (3) of
     eval_out_valid dst_java_tys obj_test... (q_dst Q) I T o
   holds, written with the let-bound req and rows_of unfolded, so that it
   can be given for that conjunct directly.
   Argument: a row r of e is among the rows eval_inst combines with the
   attribute lists; evv_row_lookup finds the first row r' with
   eval_row_eqb r r' = true (eval_row_eqb is reflexive), and r' has the
   entity of r; the attribute list of r' has the keys ev_atts_from Q e,
   among them a; its value is typed by eval_types_values_proof
   (Proofs/eval_types.v), whose return-term hypothesis follows from
   evv_returns_typed and keys_agree on the target attributes (sch_wf);
   the declarations are carried from the source side (et_value_decls,
   entities En1) to evv_value_decls (entities En2) by eva_hs_en, using
   one typeside and one java map. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_types Spec.eval_inst_valid
  Proofs.base_term Proofs.eval_types.
From CqlCoq Require Spec.base_schema_check.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Lists.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma eva_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k0) as [->|_].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma eva_assoc_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  In k (map fst l) -> exists v, assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; intro H; [contradiction|].
  cbn. destruct (dec k k0) as [->|Hne].
  - exists v0. reflexivity.
  - apply IH. destruct H as [H|H]; [cbn in H; congruence | exact H].
Qed.

Lemma eva_lookup_agree {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  keys_agree l -> In (k, v) l -> assoc_lookup dec k l = Some v.
Proof.
  intros Hag Hin.
  destruct (eva_assoc_keys dec l k (in_map fst _ _ Hin)) as [v' Hv'].
  rewrite Hv'. f_equal.
  exact (Hag k v' v (eva_assoc_in dec l k v' Hv') Hin).
Qed.

Lemma eva_combine_fst {A B : Type} (xs : list A) :
  forall (ys : list B), length xs = length ys -> map fst (combine xs ys) = xs.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H; cbn in *; try discriminate H.
  - reflexivity.
  - f_equal. apply IH. injection H as H. exact H.
Qed.

Lemma eva_map_len {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs -> length l = length bs.
Proof.
  induction l as [|a l IH]; intros bs H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [E.ev_map] in H.
    destruct (f a) as [b|w]; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-. cbn. f_equal. exact (IH _ eq_refl).
Qed.

(* ev_map of a function that pairs each key with its value: the keys of
   the result are the input. *)
Lemma eva_map_keys {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj K X : Type}
    (g : K -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X)
    (l : list K) :
  forall bs,
    E.ev_map (fun k => E.ev_bind (g k) (fun v => E.ev_ok (k, v))) l = E.ev_ok bs ->
    map fst bs = l.
Proof.
  induction l as [|k l IH]; intros bs H.
  - cbn in H. injection H as <-. reflexivity.
  - cbn [E.ev_map] in H.
    destruct (g k) as [v|w]; cbn [E.ev_bind] in H; [|discriminate H].
    destruct (E.ev_map _ l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-. cbn. f_equal. exact (IH _ eq_refl).
Qed.

(* ------------------------------------------------------------------ *)
(* Row equality.                                                       *)
(* ------------------------------------------------------------------ *)

Section RowEq.
  Context {V Ty Sym Fk1 Att1 En2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).

  Local Abbreviation req := (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma eva_cells_refl l :
    E.eval_cells_eqb V Ty Sym Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec l l = true.
  Proof.
    induction l as [|[v c] l IH]; cbn; [reflexivity|].
    destruct (V_eq_dec v v) as [_|Hn]; [|exfalso; exact (Hn eq_refl)].
    rewrite IH, andb_true_r. cbn.
    destruct c as [n|t]; cbn.
    - apply PeanoNat.Nat.eqb_refl.
    - apply (proj2 (term_eqb_correct_proof _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec t t)).
      reflexivity.
  Qed.

  Lemma eva_row_refl r : req r r = true.
  Proof.
    unfold E.eval_row_eqb.
    destruct (En2_eq_dec (E.er_en r) (E.er_en r)) as [_|Hn];
      [|exfalso; exact (Hn eq_refl)].
    cbn. apply eva_cells_refl.
  Qed.

  Lemma eva_row_en r s : req r s = true -> E.er_en r = E.er_en s.
  Proof.
    unfold E.eval_row_eqb. intro H. apply andb_prop in H as [H _].
    destruct (En2_eq_dec (E.er_en r) (E.er_en s)) as [Ee|_];
      [exact Ee|discriminate H].
  Qed.

  Lemma eva_lookup {X : Type} (l : list (E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj * X)) r :
    In r (map fst l) ->
    exists r' v, evv_row_lookup req r l = Some v /\ In (r', v) l /\ req r r' = true.
  Proof.
    induction l as [|[r0 v0] l IH]; intro H; [contradiction|].
    cbn [evv_row_lookup].
    destruct (req r r0) eqn:Hq.
    - exists r0, v0. split; [reflexivity|]. split; [left; reflexivity|exact Hq].
    - destruct H as [H|H].
      + cbn in H. subst r0. rewrite eva_row_refl in Hq. discriminate Hq.
      + destruct (IH H) as (r' & v & H1 & H2 & H3).
        exists r', v. split; [exact H1|]. split; [right; exact H2|exact H3].
  Qed.
End RowEq.

(* ------------------------------------------------------------------ *)
(* Sorts of values do not depend on the entity type of the decls.      *)
(* ------------------------------------------------------------------ *)

Lemma eva_hs_en {V Ty Sym G Obj Cls E1 E2 : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D1 : term_decls Ty E1 Sym Empty_set Empty_set Empty_set G Cls)
    (D2 : term_decls Ty E2 Sym Empty_set Empty_set Empty_set G Cls)
    (Hsig : td_sig D1 = td_sig D2)
    (Hjava : td_java_tys D1 = td_java_tys D2)
    (Hsks : td_sks D1 = td_sks D2) :
  forall (t : term V Ty Sym Empty_set Empty_set Empty_set G Obj) ty,
    has_sort obj_test D1 [] [] t (s_ty ty) ->
    has_sort obj_test D2 [] [] t (s_ty ty).
Proof.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set G Obj
            (fun t => forall ty, has_sort obj_test D1 [] [] t (s_ty ty) ->
                                 has_sort obj_test D2 [] [] t (s_ty ty))
            _ _ _ _ _ _ _).
  - intros x ty H. destruct (inv_var obj_test D1 x _ H).
  - intros f args HF ty H.
    destruct (inv_sym obj_test D1 f args _ H) as (dom & cod & Hs0 & Hmap & HF2 & Hd).
    injection Hs0 as ->.
    eapply hs_sym.
    + rewrite <- Hsig. exact Hmap.
    + clear H Hmap Hd. revert dom HF2.
      induction HF as [|u us Hu HFs IH]; intros dom HF2;
        inversion HF2 as [|? d ? ds Hud HF2']; subst; constructor.
      * exact (Hu d Hud).
      * exact (IH ds HF2').
    + cbn in Hd |- *. rewrite <- Hsig. exact Hd.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s ty H. inversion H; subst.
    apply hs_sk.
    + rewrite <- Hsks. assumption.
    + cbn in *. rewrite <- Hsig. assumption.
  - intros o ty0 ty H.
    destruct (inv_obj obj_test D1 o ty0 _ H) as (c & Hs0 & Hm & Ho & Hd).
    injection Hs0 as ->.
    eapply hs_obj.
    + rewrite <- Hjava. exact Hm.
    + exact Ho.
    + cbn in Hd |- *. rewrite <- Hsig. exact Hd.
Qed.

(* ------------------------------------------------------------------ *)
(* The rows of an entity of a finished ev_ens have that entity.        *)
(* ------------------------------------------------------------------ *)

Lemma eva_ens_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    ens e vs rs r :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  In (e, (vs, rs)) ens -> In r rs -> E.er_en r = e.
Proof.
  intros H Hp Hr. unfold E.ev_ens in H.
  destruct (ev_map_in _ _ _ H _ Hp) as [e0 [_ Hf]]. cbn beta in Hf.
  apply ev_bind_inv in Hf as [b [_ Hf]]. cbn beta in Hf.
  apply ev_bind_inv in Hf as [pr [Hpr Hf]]. cbn beta in Hf.
  injection Hf as -> ->.
  unfold E.ev_block in Hpr.
  destruct (E.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b) as [[x ty]|];
    [discriminate Hpr|].
  apply ev_bind_inv in Hpr as [rs0 [Hloop Hpr]]. cbn beta in Hpr.
  injection Hpr as _ ->.
  refine (ev_loop_en V_eq_dec En1_eq_dec T q b e _ _ _ _ Hloop _ r Hr).
  intros t [<-|[]]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part (3) of eval_out_valid.                                         *)
(* ------------------------------------------------------------------ *)

Lemma evv_part3 :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                          (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (qfuel : nat) (fk_dv : Fk2 -> bool)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    evv_valid_scope src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q I d fuel T A q d_of qfuel fk_dv o ->
    forall e vs rs r a ty,
      Spec.base_term_type.assoc_lookup En2_eq_dec e (Spec.eval_inst.evo_ens o)
      = Some (vs, rs) ->
      In r rs ->
      Spec.base_term_type.assoc_lookup Att2_eq_dec a
        (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) = Some (e, ty) ->
      exists al y,
        evv_row_lookup
          (Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
          r (Spec.eval_inst.evo_atts o) = Some al
        /\ Spec.base_term_type.assoc_lookup Att2_eq_dec a al = Some y
        /\ Spec.base_term_type.has_sort obj_test
             (evv_value_decls dst_java_tys (Spec.rel_query.q_dst Q) o) [] [] y
             (Spec.base_term_type.s_ty ty).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls src_java_tys dst_java_tys
    obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o H e vs rs r a ty Hrows Hr Ha.
  destruct H as [Hsc [Hjava [Hts [Hswf [_ [Hret _]]]]]].
  destruct Hsc as (Hsch & _ & _ & _ & Htalg & _ & _ & _ & _ & _ & _ & Hrun).
  pose proof Hrun as Hrun'.
  unfold E.eval_inst in Hrun.
  apply ev_bind_inv in Hrun as [ens [Hens Hrun]]. cbn beta zeta in Hrun.
  apply ev_bind_inv in Hrun as [fks [_ Hrun]]. cbn beta zeta in Hrun.
  apply ev_bind_inv in Hrun as [atts [Hatts Hrun]]. cbn beta zeta in Hrun.
  injection Hrun as Ho. subst o.
  cbn [E.evo_ens E.evo_atts] in Hrows |- *.
  (* the target attribute list agrees on keys *)
  destruct Hswf as (_ & _ & Hagree & _).
  pose proof (eva_assoc_in Att2_eq_dec _ _ _ Ha) as HaIn.
  (* r is a row of entity e among all rows *)
  pose proof (eva_assoc_in En2_eq_dec _ _ _ Hrows) as HeIn.
  pose proof (eva_ens_en V_eq_dec En1_eq_dec En2_eq_dec Q T q ens e vs rs r
                Hens HeIn Hr) as Hen.
  set (rows := concat (map (fun p => snd (snd p)) ens)) in *.
  assert (Hrrows : In r rows).
  { unfold rows. apply in_concat. exists rs. split; [|exact Hr].
    apply in_map_iff. exists (e, (vs, rs)). split; [reflexivity|exact HeIn]. }
  pose proof (eva_map_len _ _ _ Hatts) as Hlen.
  rewrite <- (eva_combine_fst rows atts Hlen) in Hrrows.
  destruct (eva_lookup V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ r Hrrows)
    as (r' & al & Hlk & Hin & Hreq).
  pose proof (eva_row_en V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ Hreq) as Hen'.
  rewrite Hen in Hen'.
  (* the attribute list of r' has the key a *)
  pose proof (ev_map_combine _ _ _ Hatts r' al Hin) as Hf. cbn beta in Hf.
  pose proof (eva_map_keys _ _ _ Hf) as Hkeys.
  assert (HaK : In a (map fst al)).
  { rewrite Hkeys. unfold E.ev_atts_from. apply in_map_iff.
    exists (a, (e, ty)). split; [reflexivity|].
    apply filter_In. split; [exact HaIn|]. cbn.
    destruct (En2_eq_dec e (E.er_en r')) as [_|Hn]; [reflexivity|].
    exfalso. exact (Hn Hen'). }
  destruct (eva_assoc_keys Att2_eq_dec al a HaK) as [y Hy].
  exists al, y. split; [exact Hlk|]. split; [exact Hy|].
  (* the value is typed *)
  assert (Hret' : et_returns_typed src_java_tys obj_test V_eq_dec Ty_eq_dec
                    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                    Att2_eq_dec Q).
  { intros a1 e1 ty1 t1 b1 Hin1 Ht1 Hb1.
    exact (Hret a1 e1 ty1 t1 b1 (eva_lookup_agree Att2_eq_dec _ _ _ Hagree Hin1)
              Ht1 Hb1). }
  destruct (eval_types_values_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Cls src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec Q I T A q _ r' al a y Hsch Htalg Hret' Hrun'
              Hin (eva_assoc_in Att2_eq_dec _ _ _ Hy))
    as [ty' [Hin' Hhs]].
  rewrite <- Hen' in Hin'.
  pose proof (Hagree a _ _ HaIn Hin') as Ety. injection Ety as <-.
  refine (eva_hs_en obj_test _ _ _ _ _ y ty Hhs).
  - cbn. rewrite Hts. reflexivity.
  - cbn. exact Hjava.
  - reflexivity.
Qed.
