(* Helper file for piece eval-inst-valid, part (4)
   of eval_out_valid (equations). Lemma prefix eve_. Nothing here is
   assumed. evv_part4 itself is NOT proved yet. Proved here:
     - eve_row_eqb_iff: eval_row_eqb (CQL Row.equals) is equality;
     - eve_row_lookup_map, eve_keyed_map: lookups in combine rows
       (ev_map f rows) and in keyed ev_map results;
     - eve_rows_en: a row listed under e has entity e;
     - eve_out_shape: the rows, fk and att tables of a finished run;
     - eve_fk_of_row, eve_att_of_row: evv_eval's fk/att lookups at a
       row of e give exactly eval_fk / eval_att of that row;
     - step (5), Section IntoY: eve_intoY_prov, for a term t with a sort
       in I's collage with any list L declared, ev_intoY t = ok y and
       ev_reprT y = ok t' give t = t' provable there (with eve_nf_prov,
       eve_nf_sort, eve_nf_ent, eve_lift, eve_lk_declare on the way);
     - step (4): eve_ent_case, two rows of one entity with the same
       transform (evv_tf_same) are Row.equals-equal. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.rel_query Spec.eval_inst Spec.eval_inst_valid.
From CqlCoq Require Proofs.base_term Proofs.eval_types.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

Lemma eve_bind_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (m : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  E.ev_bind m f = E.ev_ok b -> exists a, m = E.ev_ok a /\ f a = E.ev_ok b.
Proof.
  destruct m as [a|w]; cbn [E.ev_bind]; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Row equality (CQL Row.equals) is equality.                          *)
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

  Local Abbreviation ceqb := (E.eval_cell_eqb V Ty Sym Fk1 Att1 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation cseqb := (E.eval_cells_eqb V Ty Sym Fk1 Att1 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation reqb := (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma eve_cell_eqb_iff c d : ceqb c d = true <-> c = d.
  Proof.
    destruct c as [x|t], d as [y|u]; cbn; split; intro H;
      try discriminate; try (injection H as H).
    - f_equal. apply Nat.eqb_eq. exact H.
    - subst. apply Nat.eqb_refl.
    - f_equal. apply (Proofs.base_term.term_eqb_correct_proof
        _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec). exact H.
    - subst. apply (Proofs.base_term.term_eqb_correct_proof
        _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec). reflexivity.
  Qed.

  Lemma eve_cells_eqb_iff l : forall m, cseqb l m = true <-> l = m.
  Proof.
    induction l as [|[v c] l IH]; intros [|[w d] m]; cbn; split; intro H;
      try discriminate; try reflexivity.
    - apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
      destruct (V_eq_dec v w) as [->|]; [|discriminate].
      apply eve_cell_eqb_iff in H2 as ->. apply IH in H3 as ->. reflexivity.
    - injection H as -> -> ->.
      destruct (V_eq_dec w w) as [_|Hn]; [|contradiction Hn; reflexivity].
      cbn. rewrite (proj2 (eve_cell_eqb_iff d d) eq_refl).
      exact (proj2 (IH m) eq_refl).
  Qed.

  Lemma eve_row_eqb_iff r s : reqb r s = true <-> r = s.
  Proof.
    destruct r as [e cs], s as [f ds]. unfold E.eval_row_eqb. cbn.
    split; intro H.
    - apply andb_true_iff in H as [H1 H2].
      destruct (En2_eq_dec e f) as [->|]; [|discriminate].
      apply eve_cells_eqb_iff in H2 as ->. reflexivity.
    - injection H as -> ->.
      destruct (En2_eq_dec f f) as [_|Hn]; [|contradiction Hn; reflexivity].
      exact (proj2 (eve_cells_eqb_iff ds ds) eq_refl).
  Qed.
End RowEq.

(* ------------------------------------------------------------------ *)
(* Looking a row up in combine rows (ev_map f rows).                   *)
(* ------------------------------------------------------------------ *)

Lemma eve_row_lookup_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj R X : Type}
    (eqb : R -> R -> bool) (Heqb : forall r s, eqb r s = true <-> r = s)
    (f : R -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X) :
  forall (rows : list R) xs r, E.ev_map f rows = E.ev_ok xs -> In r rows ->
  exists x, f r = E.ev_ok x /\ evv_row_lookup eqb r (combine rows xs) = Some x.
Proof.
  induction rows as [|r' rows IH]; intros xs r Hm Hin; [contradiction|].
  cbn [E.ev_map] in Hm.
  destruct (f r') as [x'|w] eqn:Ef; [|discriminate].
  destruct (E.ev_map f rows) as [xs'|w] eqn:Em; [|discriminate].
  injection Hm as <-. cbn.
  destruct (eqb r r') eqn:Eq.
  - apply Heqb in Eq as ->. exists x'. split; [exact Ef|reflexivity].
  - destruct Hin as [->|Hin].
    + rewrite (proj2 (Heqb r r) eq_refl) in Eq. discriminate.
    + exact (IH xs' r eq_refl Hin).
Qed.

(* A keyed ev_map: every key of the input has its value in the output. *)
Lemma eve_keyed_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (g : K -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X) :
  forall (ks : list K) fl k,
  E.ev_map (fun k => E.ev_bind (g k) (fun y => E.ev_ok (k, y))) ks = E.ev_ok fl ->
  In k ks -> exists y, g k = E.ev_ok y /\ assoc_lookup dec k fl = Some y.
Proof.
  induction ks as [|k' ks IH]; intros fl k Hm Hin; [contradiction|].
  cbn [E.ev_map] in Hm.
  destruct (g k') as [y'|w] eqn:Eg; cbn [E.ev_bind] in Hm; [|discriminate].
  destruct (E.ev_map _ ks) as [fl'|w] eqn:Em; [|discriminate].
  injection Hm as <-. cbn.
  destruct (dec k k') as [->|Hne].
  - exists y'. split; [exact Eg|reflexivity].
  - destruct Hin as [->|Hin]; [contradiction Hne; reflexivity|].
    exact (IH fl' k eq_refl Hin).
Qed.

Lemma eve_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k k') as [<-|_].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma eve_in_fks_from {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) k e e2 :
  assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
  In k (E.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q e).
Proof.
  intro H. apply eve_assoc_in in H. unfold E.ev_fks_from.
  apply in_map_iff. exists (k, (e, e2)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn.
  destruct (En2_eq_dec e e) as [_|Hn]; [reflexivity|contradiction Hn; reflexivity].
Qed.

Lemma eve_in_atts_from {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) a e ty :
  assoc_lookup Att2_eq_dec a (sch_atts (q_dst Q)) = Some (e, ty) ->
  In a (E.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q e).
Proof.
  intro H. apply eve_assoc_in in H. unfold E.ev_atts_from.
  apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn.
  destruct (En2_eq_dec e e) as [_|Hn]; [reflexivity|contradiction Hn; reflexivity].
Qed.

Section Lookups.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (Hev : E.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             Gen_eq_dec Sk_eq_dec Q T A q = E.ev_ok o).

  Local Abbreviation reqb := (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* Every row listed under e has entity e. *)
  Lemma eve_rows_en e vs rs r :
    assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
    E.er_en r = e.
  Proof.
    intros Hl Hr. pose proof Hev as H. unfold E.eval_inst in H.
    apply eve_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
    apply eve_bind_inv in H as [fks [_ H]]. cbn beta in H.
    apply eve_bind_inv in H as [atts [_ H]]. cbn beta in H.
    injection H as <-. cbn [E.evo_ens] in Hl.
    apply eve_assoc_in in Hl. unfold E.ev_ens in Hens.
    destruct (Proofs.eval_types.ev_map_in _ _ _ Hens _ Hl) as [e' [_ Hf]].
    cbn beta in Hf.
    apply eve_bind_inv in Hf as [b [Hb Hf]].
    apply eve_bind_inv in Hf as [pr [Hpr Hf]]. cbn beta in Hf.
    injection Hf as -> ->.
    unfold E.ev_block in Hpr.
    destruct (E.ev_first_type_var _ _ _ _ _ _ _ b) as [[x ty]|];
      [discriminate Hpr|].
    apply eve_bind_inv in Hpr as [rs' [Hloop Hpr]]. injection Hpr as _ <-.
    refine (Proofs.eval_types.ev_loop_en _ _ _ _ b e _ _ _ _ Hloop _ r Hr).
    intros t [<-|[]]. reflexivity.
  Qed.

  (* The rows of the result, and its fk and att tables. *)
  Lemma eve_out_shape :
    exists rows fks atts,
      (forall e vs rs r, assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
         In r rs -> In r rows)
      /\ E.ev_map (fun r =>
               E.ev_map (fun k => E.ev_bind (E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                    Fk2_eq_dec Sk_eq_dec Q T A k r) (fun y => E.ev_ok (k, y)))
                 (E.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
                    En2_eq_dec Q (E.er_en r)))
             rows = E.ev_ok fks
      /\ E.ev_map (fun r =>
               E.ev_map (fun a => E.ev_bind (E.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2
                    Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
                    Gen_eq_dec Sk_eq_dec Q T A a r) (fun v => E.ev_ok (a, v)))
                 (E.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
                    En2_eq_dec Q (E.er_en r)))
             rows = E.ev_ok atts
      /\ E.evo_fks o = combine rows fks
      /\ E.evo_atts o = combine rows atts.
  Proof.
    pose proof Hev as H. unfold E.eval_inst in H.
    apply eve_bind_inv in H as [ens [Hens H]]. cbn zeta beta in H.
    apply eve_bind_inv in H as [fks [Hf H]]. cbn beta in H.
    apply eve_bind_inv in H as [atts [Ha H]]. cbn beta in H.
    injection H as <-.
    exists (concat (map (fun p => snd (snd p)) ens)), fks, atts.
    split; [|split; [exact Hf|split; [exact Ha|split; reflexivity]]].
    intros e vs rs r Hl Hr. cbn [E.evo_ens] in Hl.
    apply eve_assoc_in in Hl. apply in_concat. exists rs. split; [|exact Hr].
    apply in_map_iff. exists (e, (vs, rs)). split; [reflexivity|exact Hl].
  Qed.
  (* Lookup of a target fk at a row of the result: the value is eval_fk. *)
  Lemma eve_fk_of_row e vs rs r k e2 :
    assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e, e2) ->
    exists fl y,
      evv_row_lookup reqb r (E.evo_fks o) = Some fl
      /\ assoc_lookup Fk2_eq_dec k fl = Some y
      /\ E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r
         = E.ev_ok y.
  Proof.
    intros Hl Hr Hk.
    destruct eve_out_shape as (rows & fks & atts & Hin & Hf & _ & Ef & _).
    rewrite Ef.
    destruct (eve_row_lookup_map reqb
                (eve_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                _ rows fks r Hf (Hin _ _ _ _ Hl Hr)) as [fl [Efl Hlk]].
    cbn beta in Efl. rewrite (eve_rows_en e vs rs r Hl Hr) in Efl.
    destruct (eve_keyed_map Fk2_eq_dec _ _ fl k Efl
                (eve_in_fks_from En2_eq_dec Fk2_eq_dec Q k e e2 Hk))
      as [y [Ey Hy]].
    exists fl, y. split; [exact Hlk|split; [exact Hy|exact Ey]].
  Qed.

  (* Lookup of a target attribute at a row of the result: eval_att. *)
  Lemma eve_att_of_row e vs rs r a ty :
    assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) -> In r rs ->
    assoc_lookup Att2_eq_dec a (sch_atts (q_dst Q)) = Some (e, ty) ->
    exists al y,
      evv_row_lookup reqb r (E.evo_atts o) = Some al
      /\ assoc_lookup Att2_eq_dec a al = Some y
      /\ E.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
           Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r
         = E.ev_ok y.
  Proof.
    intros Hl Hr Ha.
    destruct eve_out_shape as (rows & fks & atts & Hin & _ & Hf & _ & Ea).
    rewrite Ea.
    destruct (eve_row_lookup_map reqb
                (eve_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
                _ rows atts r Hf (Hin _ _ _ _ Hl Hr)) as [al [Eal Hlk]].
    cbn beta in Eal. rewrite (eve_rows_en e vs rs r Hl Hr) in Eal.
    destruct (eve_keyed_map Att2_eq_dec _ _ al a Eal
                (eve_in_atts_from En2_eq_dec Att2_eq_dec Q a e ty Ha))
      as [y [Ey Hy]].
    exists al, y. split; [exact Hlk|split; [exact Hy|exact Ey]].
  Qed.
End Lookups.

(* ------------------------------------------------------------------ *)
(* Step (5): a value's term over S is provably equal to the term it    *)
(* came from (ev_reprT after ev_intoY), in I's collage with any list   *)
(* of external values declared.                                        *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_free
  Spec.base_decide_sound Spec.base_collage Spec.base_saturate
  Spec.base_saturate_correct Spec.base_talg Spec.base_instance.
From CqlCoq Require Proofs.base_decide_sound Proofs.declare_monotone
  Proofs.delta_inst_valid Proofs.eval_inst_valid_parta.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section IntoY.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
  Context (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (A : talg V Ty Sym Sk Att1 Obj)
          (L : list (Obj * Ty)).
  Context (HP : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I T).

  Local Abbreviation TM := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation HD := (head Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation C0 := (inst_collage I).
  Local Abbreviation TH0 := (col_theory C0).
  Local Abbreviation THL := (col_theory (Spec.pi_inst.pi_declare C0 L)).
  Local Abbreviation SO0 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec TH0 []).
  Local Abbreviation SOL := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec THL []).
  Local Abbreviation PP0 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec TH0 []).
  Local Abbreviation PPL := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec THL []).
  Local Abbreviation LK := (sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec
     Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation IY := (E.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A).
  Local Abbreviation RT := (E.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj T).

  Definition eve_isobj (h : HD) : bool :=
    match h with h_obj _ _ => true | _ => false end.

  Lemma eve_lk_skip_objs (X : Type) (f : X -> Obj * Ty) (g : X -> list (Ty + En1) * (Ty + En1))
      (xs : list X) rest h :
    eve_isobj h = false ->
    LK h (map (fun x => (h_obj (fst (f x)) (snd (f x)), g x)) xs ++ rest) = LK h rest.
  Proof.
    intro Hh. induction xs as [|x xs IH]; [reflexivity|].
    cbn [map app sym_lookup]. rewrite IH.
    destruct h; cbn in Hh |- *; first [reflexivity | discriminate Hh].
  Qed.

  Lemma eve_lk_declare h :
    eve_isobj h = false -> LK h (kb_syms THL) = LK h (kb_syms TH0).
  Proof.
    intro Hh. unfold col_theory, col_to_kb, kb_syms_of, kb_obj_entries.
    cbn [kb_syms Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app, map_app, <- app_assoc.
    rewrite (eve_lk_skip_objs (Obj * Ty) (fun p => p) (fun p => ([], inl (snd p))) _ _ h Hh).
    rewrite (eve_lk_skip_objs (Obj * Ty) (fun p => p) (fun p => ([], inl (snd p))) _ _ h Hh).
    rewrite (eve_lk_skip_objs (Obj * Ty) (fun p => p) (fun p => ([], inl (snd p))) _ _ h Hh).
    reflexivity.
  Qed.
  Lemma eve_lk_some_in (l : list (HD * (list (Ty + En1) * (Ty + En1)))) h e :
    LK h l = Some e -> exists h', In (h', e) l /\ head_eqb Ty Sym Fk1 Att1 Gen Sk Obj
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h' = true.
  Proof.
    induction l as [|[h0 e0] l IH]; intro H; [discriminate H|].
    cbn [sym_lookup] in H.
    destruct (head_eqb Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h0) eqn:E.
    - injection H as <-. exists h0. split; [left; reflexivity | exact E].
    - destruct (IH H) as [h' [Hi Hh]]. exists h'. split; [right; exact Hi | exact Hh].
  Qed.

  Lemma eve_gen_res (C : collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj) g ss r :
    LK (h_gen g) (kb_syms (col_to_kb C)) = Some (ss, r) -> exists e, r = inr e.
  Proof.
    intro Hl. destruct (eve_lk_some_in _ _ _ Hl) as [h' [Hin Hh]].
    unfold col_to_kb, kb_syms_of in Hin. cbn [kb_syms] in Hin.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in Hin.
    repeat rewrite in_app_iff in Hin.
    destruct Hin as [H1|[H1|[H1|[H1|[H1|H1]]]]]; apply in_map_iff in H1;
      destruct H1 as [p [Ep _]]; injection Ep as Eh Ess Er; subst h';
      try (cbn in Hh; discriminate Hh).
    exists (snd p). exact (eq_sym Er).
  Qed.

  Lemma eve_nf_sort (t : TM) x :
    talg_nf Fk1_eq_dec Gen_eq_dec T t = Some x -> SOL t = SO0 t.
  Proof.
    revert x. induction t as [v|f args|a u IH|k u IH|g|s|o ty]; intros x0 H;
      cbn [talg_nf] in H; try discriminate H.
    - destruct (talg_nf Fk1_eq_dec Gen_eq_dec T u) as [y|] eqn:E; [|discriminate H].
      unfold sort_of in IH |- *. cbn [kb_sort].
      rewrite (eve_lk_declare (h_fk k) eq_refl), (IH y eq_refl). reflexivity.
    - unfold sort_of. cbn [kb_sort].
      rewrite (eve_lk_declare (h_gen g) eq_refl). reflexivity.
  Qed.

  Lemma eve_nf_eq (t : TM) :
    talg_nf Fk1_eq_dec Gen_eq_dec T t = sat_nf Fk1_eq_dec Gen_eq_dec T t.
  Proof.
    induction t as [v|f args|a u IH|k u IH|g|s|o ty]; cbn [talg_nf sat_nf];
      try reflexivity; rewrite IH; reflexivity.
  Qed.

  Lemma eve_nf_ent (t : TM) x s :
    talg_nf Fk1_eq_dec Gen_eq_dec T t = Some x -> SO0 t = Some s -> exists en, s = inr en.
  Proof.
    revert x s. induction t as [v|f args|a u IH|k u IH|g|s1|o ty]; intros x0 s0 H Hs;
      cbn [talg_nf] in H; try discriminate H.
    - unfold sort_of in Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_fk k) (kb_syms TH0)) as [[ss r]|] eqn:Hl; [|discriminate Hs].
      destruct ss as [|s1 [|]]; try discriminate Hs.
      destruct (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec En1_eq_dec (kb_syms TH0) [] u) as [s2|]; [|discriminate Hs].
      destruct (srt_eqb Ty_eq_dec En1_eq_dec s1 s2); [|discriminate Hs].
      injection Hs as <-.
      exact (Proofs.delta_inst_valid.col_fk_res Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec C0 _ _ _ Hl).
    - unfold sort_of in Hs. cbn [kb_sort] in Hs.
      destruct (LK (h_gen g) (kb_syms TH0)) as [[ss r]|] eqn:Hl; [|discriminate Hs].
      destruct ss; [|discriminate Hs]. injection Hs as <-.
      exact (eve_gen_res C0 _ _ _ Hl).
  Qed.

  Lemma eve_lift (u v : TM) : PP0 u v -> PPL u v.
  Proof.
    intro H.
    pose proof (Proofs.declare_monotone.declare_monotone_provable_proof
      V Ty En1 Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec C0 [] L [] u v
      (incl_nil_l L)) as M.
    rewrite (Proofs.declare_monotone.declare_monotone_nil_proof
               V Ty En1 Sym Fk1 Att1 Gen Sk Obj C0) in M.
    exact (M H).
  Qed.

  Lemma eve_nf_prov (t : TM) x s :
    talg_nf Fk1_eq_dec Gen_eq_dec T t = Some x -> SOL t = Some s ->
    exists en r, s = inr en /\ In (x, (en, r)) (sat_rows T) /\ PPL t r.
  Proof.
    intros Hn Hs. rewrite (eve_nf_sort t x Hn) in Hs.
    destruct (eve_nf_ent t x s Hn Hs) as [en ->].
    destruct HP as (_ & _ & HP3 & _).
    destruct (HP3 en t Hs) as (x' & r & Hx' & Hin & Hp).
    rewrite <- eve_nf_eq, Hn in Hx'. injection Hx' as <-.
    exists en, r. split; [reflexivity|split; [exact Hin|exact (eve_lift _ _ Hp)]].
  Qed.
  Definition eve_iy_go :=
    fix go (ts : list TM) :=
      match ts with
      | [] => E.ev_ok []
      | u :: us => E.ev_bind (IY u) (fun u' =>
                     E.ev_bind (go us) (fun us' => E.ev_ok (u' :: us')))
      end.
  Lemma eve_iy_sym f args :
    IY (t_sym f args) = E.ev_bind (eve_iy_go args) (fun a => E.ev_ok (t_sym f a)).
  Proof. reflexivity. Qed.
  Lemma eve_iy_cons u us :
    eve_iy_go (u :: us) = E.ev_bind (IY u) (fun u' =>
      E.ev_bind (eve_iy_go us) (fun us' => E.ev_ok (u' :: us'))).
  Proof. reflexivity. Qed.

  Definition eve_rt_go :=
    fix go ts :=
      match ts with
      | [] => E.ev_ok []
      | u :: us => E.ev_bind (RT u) (fun u' =>
                     E.ev_bind (go us) (fun us' => E.ev_ok (u' :: us')))
      end.
  Lemma eve_rt_sym f args :
    RT (t_sym f args) = E.ev_bind (eve_rt_go args) (fun a => E.ev_ok (t_sym f a)).
  Proof. reflexivity. Qed.
  Lemma eve_rt_cons u us :
    eve_rt_go (u :: us) = E.ev_bind (RT u) (fun u' =>
      E.ev_bind (eve_rt_go us) (fun us' => E.ev_ok (u' :: us'))).
  Proof. reflexivity. Qed.

  Lemma eve_declL : ctx_declared THL [].
  Proof. intros ? ? []. Qed.

  Lemma eve_wsL (t u : TM) : PPL t u -> exists s, SOL t = Some s /\ SOL u = Some s.
  Proof.
    intro Hp. exact (proj2 (Proofs.base_decide_sound.provable_well_sorted_proof
      _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec _ _ _ _ Hp)).
  Qed.

  Definition eve_IYP (t : TM) : Prop :=
    forall s y t', SOL t = Some s -> IY t = E.ev_ok y -> RT y = E.ev_ok t' -> PPL t t'.

  Lemma eve_intoY_prov (t : TM) : eve_IYP t.
  Proof.
    pose proof HP as HP'. destruct HP' as (HP1 & HP2 & HP3 & _).
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ eve_IYP
              _ _ _ _ _ _ _ t); unfold eve_IYP.
    - intros v s y t' Hs Hy Hr. cbn in Hy. injection Hy as <-. cbn in Hr. discriminate Hr.
    - intros f args HF s y t' Hs Hy Hr.
      rewrite eve_iy_sym in Hy.
      destruct (eve_bind_inv _ _ _ Hy) as [ys [Hys Hy']]. injection Hy' as <-.
      rewrite eve_rt_sym in Hr.
      destruct (eve_bind_inv _ _ _ Hr) as [ts' [Hts Hr']]. injection Hr' as <-.
      assert (Ha : forall a, In a args -> exists s', SOL a = Some s').
      { intros a Hin. eapply Proofs.delta_inst_valid.ks_sym_args; [exact Hs|exact Hin]. }
      assert (G : provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec THL [] args ts'
                  /\ Forall2 (fun a b => SOL a = SOL b) args ts').
      { clear Hs Hr Hy. revert ys ts' Hys Hts Ha.
        induction HF as [|a0 args Ha0 HF IH]; intros ys ts' Hys Hts Ha.
        - cbn in Hys. injection Hys as <-. cbn in Hts. injection Hts as <-.
          split; [apply pa_nil|constructor].
        - rewrite eve_iy_cons in Hys.
          destruct (eve_bind_inv _ _ _ Hys) as [y0 [Hy0 Hys1]].
          destruct (eve_bind_inv _ _ _ Hys1) as [ys1 [Hys2 Hys3]].
          injection Hys3 as <-.
          rewrite eve_rt_cons in Hts.
          destruct (eve_bind_inv _ _ _ Hts) as [t0 [Ht0 Hts1]].
          destruct (eve_bind_inv _ _ _ Hts1) as [ts1 [Hts2 Hts3]].
          injection Hts3 as <-.
          destruct (Ha a0 (or_introl eq_refl)) as [s0 Hs0].
          pose proof (Ha0 s0 y0 t0 Hs0 Hy0 Ht0) as P0.
          destruct (IH ys1 ts1 Hys2 Hts2 (fun a Hin => Ha a (or_intror Hin))) as [P1 F1].
          split; [apply pa_cons; assumption|].
          constructor; [|exact F1].
          destruct (eve_wsL _ _ P0) as [s1 [E1 E2]]. exact (eq_trans E1 (eq_sym E2)). }
      destruct G as [Pa Fa].
      eapply pv_sym; [exact eve_declL|exact Pa|exact Hs|].
      rewrite <- Hs. symmetry. apply Proofs.delta_inst_valid.ks_sym_cong. exact Fa.
    - intros a u IH s y t' Hs Hy Hr. cbn [E.ev_intoY] in Hy.
      destruct (eve_bind_inv _ _ _ Hy) as [x [Hx Hy']].
      destruct (talg_nf Fk1_eq_dec Gen_eq_dec T u) as [x1|] eqn:En; cbn in Hx;
        [|discriminate Hx]. injection Hx as <-.
      unfold talg_att_value in Hy'.
      destruct (talg_gen_mem Att1_eq_dec Sk_eq_dec (inr (x1, a)) (talg_sks A));
        cbn in Hy'; [|discriminate Hy']. injection Hy' as <-.
      cbn [E.ev_reprT] in Hr. unfold E.ev_repr in Hr.
      destruct (eve_bind_inv _ _ _ Hr) as [r [Hr1 Hr2]]. injection Hr2 as <-.
      destruct (sat_repr T x1) as [r1|] eqn:Er; cbn in Hr1; [|discriminate Hr1].
      injection Hr1 as <-.
      destruct (Proofs.delta_inst_valid.ks_att_arg _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs)
        as [s0 Hs0].
      destruct (eve_nf_prov u x1 s0 En Hs0) as (en & r0 & _ & Hin & Hp).
      rewrite (Proofs.eval_inst_valid_parta.evp_sat_repr T x1 en r0 HP1 Hin) in Er.
      injection Er as <-.
      eapply pv_att; [exact Hp|exact Hs|].
      rewrite <- Hs. symmetry. apply Proofs.delta_inst_valid.ks_att_cong.
      destruct (eve_wsL _ _ Hp) as [s1 [E1 E2]]. exact (eq_trans E1 (eq_sym E2)).
    - intros k u IH s y t' Hs Hy Hr. cbn in Hy. discriminate Hy.
    - intros g s y t' Hs Hy Hr. cbn in Hy. discriminate Hy.
    - intros s0 s y t' Hs Hy Hr. cbn [E.ev_intoY] in Hy. unfold talg_sk_value in Hy.
      destruct (talg_gen_mem Att1_eq_dec Sk_eq_dec (inl s0) (talg_sks A));
        cbn in Hy; [|discriminate Hy]. injection Hy as <-.
      cbn in Hr. injection Hr as <-.
      eapply pv_refl; [exact eve_declL|exact Hs].
    - intros o ty s y t' Hs Hy Hr. cbn in Hy. injection Hy as <-.
      cbn in Hr. injection Hr as <-.
      eapply pv_refl; [exact eve_declL|exact Hs].
  Qed.
End IntoY.

(* ------------------------------------------------------------------ *)
(* Step (4), entity case: two rows of one target entity whose row      *)
(* transforms are the same transform are Row.equals-equal (canonicity, *)
(* evr_part_c, then eve_row_eqb_iff).                                  *)
(* ------------------------------------------------------------------ *)

From CqlCoq Require Proofs.eval_inst_valid_rows.

Lemma eve_ent_case {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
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
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    Q I d fuel T A q d_of qfuel fk_dv o e b vs rs r r' h h' :
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o ->
  q_block_of En2_eq_dec Q e = Some b ->
  assoc_lookup En2_eq_dec e (E.evo_ens o) = Some (vs, rs) ->
  In r rs -> In r' rs ->
  evv_row_tf V_eq_dec (q_src Q) b I T r = Some h ->
  evv_row_tf V_eq_dec (q_src Q) b I T r' = Some h' ->
  evv_tf_same src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec h h' ->
  E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec r r' = true.
Proof.
  intros Hsc Hb Hl Hr Hr' Hh Hh' Hs.
  destruct (Proofs.eval_inst_valid_rows.evr_part_c src_java_tys dst_java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              Q I d fuel T A q d_of qfuel fk_dv o e b vs rs Hsc Hb Hl) as [_ Hinj].
  apply (eve_row_eqb_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  exact (Hinj r r' h h' Hr Hr' Hh Hh' Hs).
Qed.
