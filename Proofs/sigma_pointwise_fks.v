(* Helper for piece sigma-pointwise: the foreign-key law
   (Spec.sigma_pointwise.sigma_pointwise_fks), proved as pwf_fks.
   Ingredients: the lift g of k is a path of the source schema
   (SORT1 of Proofs.sigma_pw_onto_src, shape1 of
   Proofs.sigma_pw_trans_prov), so path_eval follows it through the
   source tables (PATH below, from the foreign-key clause of
   sat_presents); on the Sigma side the schema equation
   trans(g) = k(v) is carried into J under substitution (LIFT, TRL,
   TRS of Proofs.sigma_pw_trans_prov, as in step_proof of
   Proofs.sigma_pw_onto), and translation keeps provable equality
   (sigma_pw_trans_prov_proof). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_onto_src.
From CqlCoq Require Proofs.sigma_pw_trans_prov Proofs.sigma_sat_presents.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- small facts about tables (copies of the ones in sigma_pointwise.v) ---- *)

Lemma pwf_key_lookup_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (Kd k k') as [->|_]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma pwf_key_lookup_some {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l -> exists v', key_lookup Kd k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intro H. destruct (Kd k k') as [_|N]; [eexists; reflexivity|].
  destruct H as [H|H]; [injection H as E _; congruence|exact (IH H)].
Qed.

Lemma pwf_nodup_fst_fun {B : Type} (l : list (nat * B)) (x : nat) (a b : B) :
  NoDup (map fst l) -> In (x, a) l -> In (x, b) l -> a = b.
Proof.
  induction l as [|[y c] l IH]; simpl; [contradiction|].
  intros N Ha Hb. inversion N as [|? ? Nc N']; subst.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
  - injection Ha as <- <-. injection Hb as <-. reflexivity.
  - injection Ha as <- <-. exfalso. apply Nc. apply in_map_iff.
    exists (y, b). split; [reflexivity|exact Hb].
  - injection Hb as <- <-. exfalso. apply Nc. apply in_map_iff.
    exists (y, a). split; [reflexivity|exact Ha].
  - exact (IH N' Ha Hb).
Qed.

Section Tab.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Local Abbreviation TB := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma pwf_sat_en_in (T : TB) (en : En) (x : nat) :
    In x (sat_en En_eq_dec T en) <-> exists r, In (x, (en, r)) (sat_rows T).
  Proof.
    unfold sat_en, rows_of. rewrite map_map. simpl. split.
    - intro H. apply in_map_iff in H. destruct H as ([x' [e r]] & E & H).
      simpl in E. subst x'. apply filter_In in H. destruct H as [H P].
      simpl in P. destruct (En_eq_dec e en) as [->|_]; [|discriminate].
      exists r. exact H.
    - intros (r & H). apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
      apply filter_In. split; [exact H|]. simpl.
      destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction].
  Qed.

  Lemma pwf_repr_of_row (T : TB) (x : nat) (e : En) r :
    NoDup (map fst (sat_rows T)) -> In (x, (e, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    intros N H. unfold sat_repr.
    destruct (pwf_key_lookup_some Nat.eq_dec x _ _ H) as ([e' r'] & K).
    rewrite K. apply (pwf_key_lookup_in Nat.eq_dec) in K.
    pose proof (pwf_nodup_fst_fun _ _ _ _ N H K) as E. injection E as _ <-.
    reflexivity.
  Qed.
End Tab.

Lemma pwf_fibre_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (t : En2) (s : En1) :
  In s (fibre En1_eq_dec En2_eq_dec M t) -> map_en_img En1_eq_dec M s = Some t.
Proof.
  unfold fibre. intro H. apply filter_In in H. destruct H as [_ H].
  destruct (map_en_img En1_eq_dec M s) as [t'|]; [|discriminate].
  destruct (En2_eq_dec t' t) as [->|_]; [reflexivity|discriminate].
Qed.

(* ---- a lift that is an entity term follows the source tables ---- *)

Section Path.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation PV1 := (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                               (col_to_kb (inst_collage I))).

  Variable RI : forall (x : nat) (en : En1) (r : tm1),
    In (x, (en, r)) (sat_rows TI) -> ks1 S1 [] r = Some (inr en).
  Variable FkI : forall (x : nat) (en e2 : En1) (r : tm1) (k : Fk1),
    In (x, (en, r)) (sat_rows TI) ->
    ks1 S1 [] (t_fk k r) = Some (inr e2) ->
    exists (y : nat) (r' : tm1),
      sat_fk Fk1d TI k x = Some y /\ In (y, (e2, r')) (sat_rows TI) /\
      PV1 [] (t_fk k r) r'.

  Variable v : V.
  Variable c : En1.
  Variable r : tm1.
  Variable Hr : ks1 S1 [] r = Some (inr c).

  Definition psg : V -> tm1 := fun z => if Vd z v then r else t_var z.

  Lemma psg_sort : forall t s, ks1 S1 [(v, inr c)] t = Some s ->
    ks1 S1 [] (tm_subst psg t) = Some s.
  Proof.
    intros t s H.
    pose proof (sort_subst _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
                  (col_to_kb (inst_collage I)) [] [(v, inr c)] psg) as A.
    unfold sort_of in A. rewrite A.
    - exact H.
    - intros x s0 Hx. unfold sort_of in Hx |- *. cbn [kb_sort ctx_lookup] in Hx.
      unfold psg. destruct (Vd x v); [|discriminate].
      injection Hx as <-. exact Hr.
    - rewrite H. discriminate.
  Qed.

  Lemma PATH : forall (g : sch_term V Ty Sym Fk1 Att1 Obj) e,
    ks1 S1 [(v, inr c)] (col_sch_lift g) = Some (inr e) ->
    forall x, In (x, (c, r)) (sat_rows TI) ->
    exists x' r', path_eval Fk1d TI g x = Some x' /\
      In (x', (e, r')) (sat_rows TI) /\
      PV1 [] (tm_subst psg (col_sch_lift g)) r'.
  Proof.
    intros g. induction g as [y|f args|a arg IH|k arg IH|g0|sk|o ty];
      intros e H x Hx;
      try (match goal with z : Empty_set |- _ => destruct z end);
      cbn [col_sch_lift] in H;
      destruct (Proofs.sigma_pw_trans_prov.shape1 M I Hsch _ _ _ H)
        as [(x0 & Ex)|[(k' & u & a' & Ex & Hk & Hu)|(g' & Ex & Hg')]];
      try discriminate.
    - (* variable *)
      cbn [kb_sort ctx_lookup] in H. destruct (Vd y v) as [->|]; [|discriminate].
      injection H as <-.
      exists x, r. split; [reflexivity|]. split; [exact Hx|].
      cbn [col_sch_lift tm_subst]. unfold psg. destruct (Vd v v) as [_|C]; [|exfalso; apply C; reflexivity].
      apply pv_refl with (s := inr c).
      + intros z s0 Hz. destruct Hz.
      + unfold sort_of. exact Hr.
    - (* foreign key *)
      inversion Ex; subst k' u.
      destruct (IH a' Hu x Hx) as (x1 & r1 & P1 & R1 & V1).
      pose proof (RI x1 a' r1 R1) as Hr1.
      assert (HL : sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
         (h_fk Ty Sym Fk1 Att1 Gen Sk Obj k) S1 = Some ([inr a'], inr e)).
      { apply (HLI M I Hsch). apply (lk_some Fk1d). exact Hk. }
      destruct (FkI x1 a' e r1 k R1 (ksort_fk_intro _ _ _ _ _ _ HL Hr1))
        as (y & r' & Sy & Ry & Py).
      exists y, r'. split; [|split; [exact Ry|]].
      + cbn [path_eval]. rewrite P1. exact Sy.
      + cbn [col_sch_lift tm_subst]. eapply pv_trans; [|exact Py].
        apply pv_fk with (s := inr e).
        * exact V1.
        * unfold sort_of. apply (ksort_fk_intro _ _ _ _ _ _ HL).
          exact (psg_sort _ _ Hu).
        * unfold sort_of. exact (ksort_fk_intro _ _ _ _ _ _ HL Hr1).
  Qed.
End Path.

(* ---- the foreign-key law ---- *)

Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.

Lemma pwf_fks : Spec.sigma_pointwise.sigma_pointwise_fks.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o t t' k s s' v g x y HS Hk Hs Hx Hlift Hrow.
  pose proof (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o HS) as G1.
  pose proof (Proofs.sigma_pw_trans_prov.sigma_pw_trans_prov_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o HS) as G2.
  destruct HS as (_ & HwfT & _ & Hwf & _ & _ & _ & Hsch & HPI & Hd & Hsgt).
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od dv d fuel M I o Hd Hsgt) as HPJ.
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & _ & _ & _).
  set (J := Spec.sigma_tables.sgt_out_pres o) in *.
  set (To := Spec.sigma_tables.sgt_out_tables o) in *.
  destruct HPI as (NI & RI & EvI & UqI & FkI & _).
  destruct HPJ as (NJ & RJ & EvJ & UqJ & FkJ & _).
  pose proof (pwf_fibre_img E1d E2d M t s Hs) as Himg.
  apply pwf_sat_en_in in Hx. destruct Hx as (r & Hr).
  pose proof (pwf_repr_of_row TI x s r NI Hr) as Rep.
  unfold pw_row in Hrow. rewrite Rep in Hrow.
  destruct (G1 s t r Himg (RI x s r Hr)) as (w & Hw & Pw).
  rewrite Hw in Hrow.
  destruct (EvJ t w Pw) as (y0 & R & Ny & HyR & PwR).
  rewrite Hrow in Ny. injection Ny as <-.
  destruct Hlift as ([L1 [_ HLs]] & Himg1 & g' & Htg & HLp).
  cbn [sort_img] in Himg1.
  destruct (map_en_img E1d M s') as [t1|] eqn:Ei; [|discriminate].
  assert (Ht1 : t1 = t') by (inversion Himg1; reflexivity). subst t1.
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory, sort_of in *.
  pose proof (SORT1 (Gend := Gd) (Skd := Skd) M I Hsch L1 g _ _ HLs) as K1.
  pose proof (RI x s r Hr) as Hrs.
  destruct (PATH M I Hsch TI RI FkI v s r Hrs g s' K1 x Hr)
    as (x' & r' & Pe & Hr' & Pv).
  exists x'. split; [exact Pe|]. split; [apply pwf_sat_en_in; exists r'; exact Hr'|].
  (* the foreign key k in the Sigma tables *)
  destruct HwfT as (_ & KA & _).
  pose proof (proj2 (maps_to_iff_in_proof _ _ F2d _ k (t, t') KA) Hk) as Hm.
  pose proof (Proofs.sigma_pw_trans_prov.HLJ (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (Tyd := Tyd) (Symd := Syd) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd) (Skd := Skd) (Objd := Od) M J HJ k t t' Hm) as HLk.
  pose proof (RJ y t R HyR) as HRs.
  destruct (FkJ y t t' R k HyR (ksort_fk_intro _ _ _ _ _ _ HLk HRs))
    as (y' & R2 & Sy & Hy' & PR).
  rewrite Sy.
  (* the row of x' *)
  unfold pw_row. rewrite (pwf_repr_of_row TI x' s' r' NI Hr').
  destruct (G1 s' t' r' Ei (RI x' s' r' Hr')) as (w' & Hw' & Pw').
  rewrite Hw'.
  destruct (EvJ t' w' Pw') as (y1 & R1 & Ny1 & Hy1 & Pw1).
  rewrite Ny1. f_equal.
  apply (UqJ y' y1 t' t' R2 R1 Hy' Hy1).
  (* the chain R2 = k(R) = k(w) = W = w' = R1 in J *)
  destruct (Proofs.sigma_pw_trans_prov.TRL M I Hsch g _ _ g' K1 Htg) as [Etr Pg].
  set (sg := psg (Vd := Vd) v r).
  set (sg' := fun z => if Vd z v then w else t_var z).
  assert (Hsg : forall x0 e0, ctx_lookup V Ty En1 Vd x0 [(v, inr s)] = Some (inr e0) ->
                  map_trans_term Vd F1d A1d M (sg x0) = tr_ok (sg' x0)).
  { intros x0 e0 Hx0. cbn [ctx_lookup] in Hx0. unfold sg, sg', psg.
    destruct (Vd x0 v); [exact Hw | discriminate]. }
  pose proof (Proofs.sigma_pw_trans_prov.TRS M I Hsch _ _ _ sg sg' K1 Hsg _ Etr)
    as EtrW.
  (* k(w) = W, from the lift's equation in the target schema *)
  assert (Pstep : provable Vd Tyd Syd F2d A2d Gd Skd Od E2d (col_to_kb (inst_collage J)) []
                    (t_fk k w) (tm_subst sg' (col_sch_lift g'))).
  { destruct HLp as [L [_ HP]].
    destruct (Proofs.sigma_pw_trans_prov.WSL M L _ _ _ HP) as [_ [s0 [Hs1 _]]].
    assert (HC : forall x0 s0', ctx_lookup V Ty En2 Vd x0 [(v, inr t)] = Some s0' ->
                   exists e0, s0' = inr e0).
    { intros x0 s0' Hx0. cbn [ctx_lookup] in Hx0.
      destruct (Vd x0 v); [|discriminate].
      injection Hx0 as <-. eexists; reflexivity. }
    destruct (Proofs.sigma_pw_trans_prov.path_inr M L g' _ s0 Pg HC Hs1) as [e2 ->].
    pose proof (Proofs.sigma_pw_trans_prov.LIFT (En1 := En1) (Gend := Gd) (Skd := Skd)
                  M J HJ L _ _ _ HP e2 Hs1) as HL.
    cbn [Proofs.sigma_pw_trans_prov.ent] in HL.
    apply pv_symm.
    assert (Hf : t_fk k w = tm_subst sg' (col_sch_lift (t_fk k (t_var v)))).
    { cbn [col_sch_lift tm_subst]. unfold sg'.
      destruct (Vd v v) as [_|C]; [reflexivity | exfalso; apply C; reflexivity]. }
    rewrite Hf.
    apply pv_subst with (theta := [(v, inr t)]).
    + exact HL.
    + intros x0 s1 Hx0. destruct Hx0.
    + intros x0 s1 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
      unfold sg'. destruct (Vd x0 v); [|discriminate].
      injection Hx0 as <-. exact Pw. }
  (* W = w', translation keeps provable equality *)
  pose proof (G2 s' r' (tm_subst sg (col_sch_lift g)) w' _ (RI x' s' r' Hr')
                (ltac:(apply pv_symm; exact Pv)) Hw' EtrW) as Pw'W.
  eapply pv_trans; [apply pv_symm; exact PR|].
  eapply pv_trans.
  { apply pv_fk with (s := inr t').
    - apply pv_symm. exact PwR.
    - unfold sort_of. exact (ksort_fk_intro _ _ _ _ _ _ HLk HRs).
    - unfold sort_of. exact (ksort_fk_intro _ _ _ _ _ _ HLk Pw). }
  eapply pv_trans; [exact Pstep|].
  eapply pv_trans; [apply pv_symm; exact Pw'W|].
  exact Pw1.
Qed.

Print Assumptions pwf_fks.
