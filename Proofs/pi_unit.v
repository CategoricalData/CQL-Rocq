(* Proofs for piece pi-unit (Spec/pi_unit.v). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type
  Spec.base_typeside_check Spec.delta_inst Spec.delta_trans Spec.pi_repr
  Spec.pi_inst Spec.pi_trans Spec.pi_universal Spec.pi_unit.

Set Warnings "-register-all".

#[local] Arguments Spec.pi_unit.pur_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A} a.
#[local] Arguments Spec.pi_unit.pur_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A} why.
#[local] Arguments Spec.pi_unit.pus_no_match {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g t.
#[local] Arguments Spec.pi_unit.pu_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A B} f l.

(* ------------------------------------------------------------------ *)
(* Key lists.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma pu_first_keys_nodup {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
  NoDup (map fst (Spec.base_saturate.first_keys dec l)).
Proof.
  induction l as [|[k v] l IH]; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin as [[k' v'] [Hk Hin]].
      apply filter_In in Hin as [_ Hq].
      simpl in Hk. subst k'. simpl in Hq.
      destruct (dec k k) as [_|n]; [discriminate Hq | apply n; reflexivity].
    + revert IH. generalize (Spec.base_saturate.first_keys dec l).
      intros l0 H0. induction l0 as [|p l0 IH0]; simpl.
      * constructor.
      * inversion H0; subst.
        destruct (dec (fst p) k); simpl.
        -- apply IH0. assumption.
        -- constructor.
           ++ intro Hin. apply H2.
              apply in_map_iff in Hin as [q [Hq Hin]].
              apply filter_In in Hin as [Hin _].
              rewrite <- Hq. apply in_map. exact Hin.
           ++ apply IH0. assumption.
Qed.

Lemma pu_key_lookup_nodup {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l ->
  Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hn Hin.
  - contradiction.
  - inversion Hn; subst.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. destruct (dec k k) as [_|n]; [reflexivity|].
      exfalso; apply n; reflexivity.
    + destruct (dec k k') as [e|_].
      * subst k'. exfalso. apply H1.
        change k with (fst (k, v)). apply in_map. exact Hin.
      * apply IH; assumption.
Qed.

Lemma pu_key_lookup_map_en {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (f : X -> K) (l : list X) k P :
  Spec.base_saturate.key_lookup dec k (map (fun q => (f q, q)) l) = Some P ->
  f P = k.
Proof.
  induction l as [|q l IH]; simpl; intros H.
  - discriminate.
  - destruct (dec k (f q)) as [e|_].
    + inversion H; subst. reflexivity.
    + apply IH. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* pu_map.                                                             *)
(* ------------------------------------------------------------------ *)

Section PuMap.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type.
  Local Abbreviation run A :=
    (pi_unit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A).
  Local Abbreviation stopT :=
    (pi_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls).

  Lemma pu_map_ok_in {A B : Type} (f : A -> run B) (l : list A) bs a :
    pu_map f l = pur_ok bs -> In a l -> exists b, f a = pur_ok b /\ In b bs.
  Proof.
    revert bs. induction l as [|a' l IH]; intros bs H Hin; simpl in H.
    - contradiction.
    - destruct (f a') as [b|w] eqn:Fa; [|discriminate].
      destruct (pu_map f l) as [bs'|w] eqn:Fl; [|discriminate].
      inversion H; subst.
      destruct Hin as [<-|Hin].
      + exists b. split; [exact Fa | left; reflexivity].
      + destruct (IH bs' eq_refl Hin) as [b' [Hb Hb']].
        exists b'. split; [exact Hb | right; exact Hb'].
  Qed.

  Lemma pu_map_ok_fst {K X Y : Type} (f : K * X -> run (K * Y))
      (l : list (K * X)) bs :
    pu_map f l = pur_ok bs ->
    (forall a b, f a = pur_ok b -> fst b = fst a) ->
    map fst bs = map fst l.
  Proof.
    revert bs. induction l as [|a l IH]; intros bs H Hf; simpl in H.
    - inversion H; subst. reflexivity.
    - destruct (f a) as [b|w] eqn:Fa; [|discriminate].
      destruct (pu_map f l) as [bs'|w] eqn:Fl; [|discriminate].
      inversion H; subst. simpl.
      rewrite (Hf a b Fa). rewrite (IH bs' eq_refl Hf). reflexivity.
  Qed.

  Lemma pu_map_stop {A B : Type} (f : A -> run B) (l : list A) (w : stopT) :
    pu_map f l = pur_stop w -> exists a, In a l /\ f a = pur_stop w.
  Proof.
    induction l as [|a l IH]; intros H; simpl in H.
    - discriminate.
    - destruct (f a) as [b|w'] eqn:Fa.
      + destruct (pu_map f l) as [bs'|w'] eqn:Fl; [discriminate|].
        inversion H; subst.
        destruct (IH eq_refl) as [a' [Hin Ha']].
        exists a'. split; [right; exact Hin | exact Ha'].
      + inversion H; subst. exists a. split; [left; reflexivity | exact Fa].
  Qed.
End PuMap.

(* ------------------------------------------------------------------ *)
(* pt_find.                                                            *)
(* ------------------------------------------------------------------ *)

Section PtFind.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Local Abbreviation ptfind := (pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj Cls En1_eq_dec Att2_eq_dec).
  Local Abbreviation ptna := (pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen1 Sk1 Gen2 Sk2 Obj Cls Att2_eq_dec).

  Lemma pu_pt_find_some dp t j a want es n k :
    ptfind dp t j a want es n = ptr_ok (Some k) ->
    exists i e, k = n + i /\ nth_error es i = Some e
      /\ pt_assign_agree En1 En1_eq_dec a (pe_assign e) = true
      /\ ptna dp t j e want = ptr_ok true
      /\ (forall i' e', i' < i -> nth_error es i' = Some e' ->
            pt_assign_agree En1 En1_eq_dec a (pe_assign e') = false
            \/ ptna dp t j e' want = ptr_ok false).
  Proof.
    revert n. induction es as [|e es IH]; intros n H; cbn [pt_find] in H.
    - discriminate.
    - destruct (pt_assign_agree En1 En1_eq_dec a (pe_assign e)) eqn:A.
      + destruct (ptna dp t j e want) as [ok|w] eqn:N; cbn [pt_bind] in H;
          [|discriminate].
        destruct ok.
        * inversion H; subst. exists 0, e.
          split; [lia|]. split; [reflexivity|]. split; [exact A|].
          split; [exact N|]. intros i' e' Hi; lia.
        * destruct (IH (S n) H) as [i [e1 [Hk [Hn [Ha [Hna Hb]]]]]].
          exists (S i), e1. split; [lia|]. split; [exact Hn|].
          split; [exact Ha|]. split; [exact Hna|].
          intros [|i'] e' Hi He'.
          -- cbn in He'. inversion He'; subst. right. exact N.
          -- apply (Hb i'); [lia | exact He'].
      + destruct (IH (S n) H) as [i [e1 [Hk [Hn [Ha [Hna Hb]]]]]].
        exists (S i), e1. split; [lia|]. split; [exact Hn|].
        split; [exact Ha|]. split; [exact Hna|].
        intros [|i'] e' Hi He'.
        -- cbn in He'. inversion He'; subst. left. exact A.
        -- apply (Hb i'); [lia | exact He'].
  Qed.
End PtFind.

(* ------------------------------------------------------------------ *)
(* Taking a run apart.                                                 *)
(* ------------------------------------------------------------------ *)

(* Destruct every match scrutinee in H, dropping the cases where H
   becomes a clash of constructors. *)
Ltac pu_crush H :=
  repeat match type of H with
  | context [match ?x with _ => _ end] =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  end.

(* The same, also reading off the reason when H says two stops are
   equal. *)
Ltac pu_crush_stop H :=
  repeat match type of H with
  | context [match ?x with _ => _ end] =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  try (injection H; clear H; intros; subst).

(* Close a branch where a step other than the last one is said to have
   stopped with pus_no_match: no such step gives that reason. *)
Ltac pu_kill :=
  match goal with
  | E : _ = pur_stop (pus_no_match _ _) |- _ =>
      first [ solve [unfold pu_delta_hg in E; pu_crush E]
            | solve [unfold pu_find in E; pu_crush E]
            | solve [unfold pu_want_rows in E; apply pu_map_stop in E;
                     destruct E as [? [_ E]]; cbv beta in E; pu_crush E]
            | solve [unfold pu_want_nulls in E; apply pu_map_stop in E;
                     destruct E as [? [_ E]]; cbv beta in E; pu_crush E] ]
  end.

(* ------------------------------------------------------------------ *)
(* The theorems.                                                       *)
(* ------------------------------------------------------------------ *)

Theorem pi_unit_parts_proof : pi_unit_parts.
Proof.
  unfold pi_unit_parts.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    dJ dK dY fuel size M JP o _ _ H.
  unfold pi_unit in H. pu_crush H.
  cbv zeta in H. unfold pu_bind in H. pu_crush H.
  inversion H; subst; clear H. cbn [puo_tables puo_talg puo_delta puo_ktables
    puo_pi puo_hom ph_gens ph_sks].
  split; [first [reflexivity | exact E]|].
  split; [first [reflexivity | exact E0]|].
  split; [first [reflexivity | exact E1]|].
  split; [first [reflexivity | exact E2]|].
  split; [unfold Spec.pi_inst.pi_inst; rewrite E2; exact E3|].
  split.
  - eapply pu_map_ok_fst; [exact E4|].
    intros p b Hb. unfold pu_gen in Hb. cbv zeta in Hb. unfold pu_bind in Hb.
    pu_crush Hb. inversion Hb; subst. reflexivity.
  - eapply pu_map_ok_fst; [exact E5|].
    intros p b Hb. unfold pu_sk in Hb. pu_crush Hb.
    inversion Hb; subst. reflexivity.
Qed.

Theorem pi_unit_gen_img_proof : pi_unit_gen_img.
Proof.
  unfold pi_unit_gen_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    dJ dK dY fuel size M JP o g t _ _ H Hin.
  unfold pi_unit in H. pu_crush H.
  cbv zeta in H. unfold pu_bind in H. pu_crush H.
  inversion H; subst; clear H. cbn [puo_tables puo_talg puo_delta puo_ktables
    puo_pi puo_hom ph_gens ph_sks].
  pose proof (@pu_map_ok_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4) as Hfst.
  destruct (@pu_map_ok_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E4 Hin)
    as [b [Hb Hbin]].
  unfold pu_gen in Hb. cbv zeta in Hb. cbn [fst snd] in Hb.
  unfold pu_bind in Hb. pu_crush Hb.
  inversion Hb; subst; clear Hb.
  match goal with Ef : context [pu_find] |- _ =>
    let Ef' := fresh "Ef" in pose proof Ef as Ef';
    unfold pu_find in Ef'; pu_crush Ef'; inversion Ef'; subst; clear Ef'
  end.
  match goal with Hf : context [pt_find] |- _ =>
    let Hf' := fresh "Hf" in pose proof Hf as Hf';
    apply pu_pt_find_some in Hf';
    destruct Hf' as [i [beta [Hk [Hn [Ha [Hna Hb]]]]]]
  end.
  cbn in Hk. subst i.
  match goal with Ep : key_lookup En2_eq_dec _ (map _ _) = Some ?P |- _ =>
    pose proof (pu_key_lookup_map_en _ _ _ _ _ Ep) as Hen
  end.
  rewrite Hen in Hna, Hb.
  do 6 eexists. exists beta.
  do 5 (split; [first [reflexivity | eassumption]|]).
  split.
  - apply pu_key_lookup_nodup; [|exact Hbin].
    rewrite Hfst.
    + apply pu_first_keys_nodup.
    + intros q b' Hq. unfold pu_gen in Hq. cbv zeta in Hq.
      unfold pu_bind in Hq. pu_crush Hq. inversion Hq; subst. reflexivity.
  - split; [exact Hn|]. split; [exact Ha|]. split; [exact Hna|].
    exact Hb.
Qed.

Theorem pi_unit_sk_img_proof : pi_unit_sk_img.
Proof.
  unfold pi_unit_sk_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    dJ dK dY fuel size M JP o s ty _ _ H Hin.
  unfold pi_unit in H. pu_crush H.
  cbv zeta in H. unfold pu_bind in H. pu_crush H.
  inversion H; subst; clear H. cbn [puo_tables puo_talg puo_delta puo_ktables
    puo_pi puo_hom ph_gens ph_sks].
  pose proof (@pu_map_ok_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E5) as Hfst.
  destruct (@pu_map_ok_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E5 Hin)
    as [b [Hb Hbin]].
  unfold pu_sk in Hb. cbn [fst] in Hb.
  destruct (talg_sk_value Att2_eq_dec SkJ_eq_dec _ s) as [v|] eqn:Sv;
    [|discriminate].
  assert (Hv : v = @t_sk _ _ _ _ _ _ _ _ (inl s)).
  { unfold talg_sk_value in Sv.
    destruct (talg_gen_mem _ _ _ _); inversion Sv; reflexivity. }
  subst v. inversion Hb; subst; clear Hb.
  split; [first [reflexivity | exact Sv]|].
  apply pu_key_lookup_nodup; [|exact Hbin].
  rewrite Hfst.
  - apply pu_first_keys_nodup.
  - intros q b' Hq. unfold pu_sk in Hq. pu_crush Hq.
    inversion Hq; subst. reflexivity.
Qed.

Theorem pi_unit_no_match_reason_proof : pi_unit_no_match_reason.
Proof.
  unfold pi_unit_no_match_reason.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    dJ dK dY fuel size M JP g t _ _ H.
  unfold pi_unit in H. pu_crush H.
  cbv zeta in H. unfold pu_bind in H.
  destruct (pu_map _ (first_keys GenJ_eq_dec (inst_gens JP))) as [gs|w] eqn:G.
  - (* the generators finished: the stop is a labelled null's *)
    exfalso.
    destruct (pu_map _ (first_keys SkJ_eq_dec (inst_sks JP))) as [ss|w] eqn:S;
      [discriminate H|].
    inversion H; subst; clear H.
    destruct (@pu_map_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as [p [_ Hp]].
    unfold pu_sk in Hp. pu_crush Hp.
  - inversion H; subst; clear H.
    destruct (@pu_map_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [[g' t'] [Hin Hp]].
    unfold pu_gen in Hp. cbv zeta in Hp. cbn [fst snd] in Hp.
    unfold pu_bind in Hp.
    pu_crush_stop Hp.
    all: try pu_kill.
    match goal with Ef : context [pu_find] |- _ =>
      unfold pu_find in Ef; pu_crush Ef; inversion Ef; subst; clear Ef
    end.
    match goal with Ep : key_lookup En2_eq_dec _ (map _ _) = Some ?P |- _ =>
      pose proof (pu_key_lookup_map_en _ _ _ _ _ Ep) as Hen
    end.
    match goal with Hf : context [pt_find] |- _ => rewrite Hen in Hf end.
    do 10 eexists.
    do 4 (split; [first [reflexivity | eassumption]|]).
    split.
    { unfold Spec.pi_inst.pi_inst.
      match goal with E : saturate_inst _ _ _ _ _ (dlo_pres _) = _ |- _ =>
        rewrite E end.
      eassumption. }
    do 6 (split; [first [reflexivity | eassumption]|]).
    eassumption.
Qed.
