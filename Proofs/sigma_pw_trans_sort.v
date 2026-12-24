From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres Spec.sigma_tables Spec.sigma_pointwise Spec.sigma_pw_trans_sort.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres.

Fixpoint pathty {Fk En : Type} (L : list (Fk * (En * En))) (path : list Fk)
  (e0 e : En) {struct path} : Prop :=
  match path with
  | [] => e0 = e
  | k :: p => exists e1, maps_to L k (e0, e1) /\ pathty L p e1 e
  end.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Lk.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma lk_sk_none : forall (C : col) h,
    (forall s, heqb h (h_sk Ty Sym Fk Att Gen Sk Obj s) = false) ->
    symlook h (kb_sk_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_sk_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma lk_gen_none : forall (C : col) h,
    (forall s, heqb h (h_gen Ty Sym Fk Att Gen Sk Obj s) = false) ->
    symlook h (kb_gen_entries C) = None.
  Proof.
    intros C h H. apply lk_none. intros e He. unfold kb_gen_entries in He.
    apply in_map_iff in He. destruct He as [p [<- _]]. apply H.
  Qed.

  Lemma ks_gen : forall (C : col) g,
    symlook (h_gen Ty Sym Fk Att Gen Sk Obj g) (kb_syms (col_to_kb C)) =
    match assoc_lookup Gend g (col_gens C) with
    | Some e => Some ([], inr e)
    | None => None
    end.
  Proof.
    intros C g. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    unfold kb_gen_entries at 1.
    assert (Hm : forall L, symlook (h_gen Ty Sym Fk Att Gen Sk Obj g)
        (map (fun p : Gen * En =>
           (h_gen Ty Sym Fk Att Gen Sk Obj (fst p), ([], inr (snd p)))) L) =
        match assoc_lookup Gend g L with
        | Some e => Some ([], inr e)
        | None => None
        end).
    { induction L as [|[g' e] L IH]; [reflexivity|]. cbn.
      destruct (Gend g g'); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Gend g (col_gens C)) as [e|]; [reflexivity|].
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  Lemma ks_fk : forall (C : col) k,
    symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms (col_to_kb C)) =
    match assoc_lookup Fkd k (col_fks C) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros C k. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    unfold kb_fk_entries at 1.
    assert (Hm : forall L, symlook (h_fk Ty Sym Fk Att Gen Sk Obj k)
        (map (fun p : Fk * (En * En) =>
           (h_fk Ty Sym Fk Att Gen Sk Obj (fst p),
            ([inr (fst (snd p))], inr (snd (snd p))))) L) =
        match assoc_lookup Fkd k L with
        | Some (a, b) => Some ([inr a], inr b)
        | None => None
        end).
    { induction L as [|[g [a b]] L IH]; [reflexivity|]. cbn.
      destruct (Fkd k g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Fkd k (col_fks C)) as [[a b]|]; [reflexivity|].
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  Lemma mem_inr : forall (C : col) h ss s,
    In (h, (ss, inr s)) (kb_syms (col_to_kb C)) ->
    (exists g, h = h_gen Ty Sym Fk Att Gen Sk Obj g) \/
    (exists k, h = h_fk Ty Sym Fk Att Gen Sk Obj k).
  Proof.
    intros C h ss s H. cbn [col_to_kb kb_syms] in H. unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq _]];
      inversion Heq; subst;
      first [ left; eexists; reflexivity | right; eexists; reflexivity ].
  Qed.

  Lemma lk_gen_forall2 : forall (En2 : Type) (f : En -> option En2)
    (L1 : list (Gen * En)) (L2 : list (Gen * En2)),
    Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
    forall g e, assoc_lookup Gend g L1 = Some e ->
    exists e', assoc_lookup Gend g L2 = Some e' /\ f e = Some e'.
  Proof.
    intros En2 f L1 L2 HF.
    induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e H;
      cbn in H; [discriminate|].
    cbn in Hf, Hm. subst g2. cbn.
    destruct (Gend g g1) as [->|n].
    - injection H as <-. exists e2. split; [reflexivity | exact Hm].
    - exact (IH g e H).
  Qed.

  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma pathB : forall (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
    (L : list (Fk * (En * En))),
    (forall k a b, maps_to L k (a, b) ->
       symlook (h_fk Ty Sym Fk Att Gen Sk Obj k) syms = Some ([inr a], inr b)) ->
    forall path e0 e (b : term V Ty Sym Fk Att Gen Sk Obj) c,
      pathty L path e0 e ->
      ksort syms c b = Some (inr e0) ->
      ksort syms c (apply_path path b) = Some (inr e).
  Proof.
    intros syms L HL path; induction path as [|k p IH]; intros e0 e b c H H1.
    - cbn in H. subst. exact H1.
    - destruct H as [e1 [Hm Hp]].
      change (apply_path (k :: p) b) with (apply_path p (t_fk k b)).
      apply (IH e1 e (t_fk k b) c Hp).
      eapply ksort_fk_intro; [exact (HL _ _ _ Hm) | exact H1].
  Qed.
End Lk.

Section Path.
  Context {V Ty Sym En Fk Att Obj Cls : Type}.
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.

  Lemma my_hs_fk_inv : forall ct ce k arg srt,
    has_sort obj_test D ct ce (t_fk k arg : stm) srt ->
    exists en1 en2, srt = s_en en2 /\ maps_to (td_fks D) k (en1, en2)
      /\ has_sort obj_test D ct ce arg (s_en en1).
  Proof. intros ct ce k arg srt H. inversion H; subst. eauto 6. Qed.

  Lemma my_hs_var1 : forall x en y srt,
    has_sort obj_test D [] [(x, en)] (t_var y : stm) srt -> y = x /\ srt = s_en en.
  Proof.
    intros x en y srt H. inversion H; subst;
    match goal with
    | Hm : maps_to [] _ _ |- _ => apply maps_to_in in Hm; destruct Hm
    | Hm : maps_to [(_, _)] _ _ |- _ =>
        apply maps_to_in in Hm; destruct Hm as [E|[]]; injection E as -> ->;
        split; reflexivity
    end.
  Qed.


  Lemma pathA : forall path (a : stm) c e,
    has_sort obj_test D [] c (fk_path_term path a) (s_en e) ->
    exists e0, has_sort obj_test D [] c a (s_en e0) /\ pathty (td_fks D) path e0 e.
  Proof.
    induction path as [|k p IH]; intros a c e H.
    - exists e. split; [exact H | reflexivity].
    - cbn [fk_path_term] in H. destruct (IH _ _ _ H) as [e1 [Hs Hp]].
      destruct (my_hs_fk_inv _ _ _ _ _ Hs) as [en1 [en2 [E [Hm Ha]]]].
      injection E as <-. exists en1. split; [exact Ha|].
      cbn. exists e1. split; [exact Hm | exact Hp].
  Qed.
End Path.

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Lemma fk_step' (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (fk_var : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Hwf : map_wf java_tys obj_test fk_var M) :
    forall k a b,
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    exists st path t2, map_fk_img Fk1d M k = Some (st, path)
      /\ map_en_img En1d M a = Some st
      /\ map_en_img En1d M b = Some t2
      /\ has_sort obj_test (dst_decls java_tys M) [] [(fk_var, st)]
           (fk_path_term path (t_var fk_var)) (s_en t2).
  Proof.
    intros k a b H.
    destruct Hwf as [_ [_ [_ [_ [W5 [_ [_ [_ W9]]]]]]]].
    apply (lk_some Fk1d) in H.
    destruct (has_key_lookup Fk1d _ _ (W9 k (maps_to_has_key _ _ _ H)))
      as [[st path] Himg].
    assert (Hin : In (k, (st, path)) (map_fks M))
      by (apply maps_to_in; apply (lk_some Fk1d); exact Himg).
    destruct (W5 k st path Hin) as [s1 [t1 [t2 [H1 [H2 [H3 H4]]]]]].
    pose proof (maps_to_fun _ _ _ _ H H1) as E. injection E as <- <-.
    exists st, path, t2. split; [exact Himg|].
    split; [unfold map_en_img; apply (maps_to_lookup En1d); exact H2|].
    split; [unfold map_en_img; apply (maps_to_lookup En1d); exact H3|].
    exact H4.
  Qed.

  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).

  Lemma trans_sort_main (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (Hwf : map_wf java_tys obj_test fk_var M)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (Hsch : inst_sch I = map_src M) (HJ : inst_sch J = map_dst M)
    (Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J)) :
    forall u s t,
      ks1 (kb_syms (col_to_kb (inst_collage I))) [] u = Some (inr s) ->
      map_en_img En1d M s = Some t ->
      exists u', map_trans_term Vd Fk1d Att1d M u = tr_ok u' /\
        ks2 (kb_syms (col_to_kb (inst_collage J))) [] u' = Some (inr t).
  Proof.
    assert (HLJ : forall k a b, maps_to (sch_fks (map_dst M)) k (a, b) ->
       sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
         (h_fk Ty Sym Fk2 Att2 Gen Sk Obj k)
         (kb_syms (col_to_kb (inst_collage J))) = Some ([inr a], inr b)).
    { intros k a b Hm. rewrite ks_fk.
      change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)).
      rewrite HJ. apply (maps_to_lookup Fk2d) in Hm. rewrite Hm. reflexivity. }
    intros u. induction u as [x|f args|a arg IH|k arg IH|g|sk|o ty];
      intros s t H Ht.
    - cbn [kb_sort ctx_lookup] in H. discriminate.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fk1d k (col_fks (inst_collage I))) as [[a b]|] eqn:E;
        [|discriminate].
      assert (Ha : s0 = inr a) by (inversion H1; reflexivity).
      assert (Hb : b = s) by (inversion H1; reflexivity).
      subst s0. subst s.
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)) in E.
      rewrite Hsch in E.
      destruct (fk_step' java_tys obj_test fk_var M Hwf k a b E)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      rewrite Hb2 in Ht. injection Ht as <-.
      destruct (IH _ _ H2 Hsa) as [u' [Htr Hk]].
      exists (apply_path path u'). split.
      + cbn [map_trans_term]. rewrite Htr, Hfk. reflexivity.
      + destruct (pathA obj_test (dst_decls java_tys M) path (t_var fk_var) _ _ Hhs)
          as [e0 [Hv Hp]].
        destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
        injection E2 as <-.
        exact (pathB (kb_syms (col_to_kb (inst_collage J))) (sch_fks (map_dst M))
                 HLJ path e0 t2 u' [] Hp Hk).
    - cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))) as [e|] eqn:E;
        [|discriminate].
      assert (Hes : e = s) by (cbn in H; inversion H; reflexivity). subst e.
      assert (E' : assoc_lookup Gend g (inst_gens I) = Some s) by exact E.
      destruct (lk_gen_forall2 _ (map_en_img En1d M) _ _ Hg g s E')
        as [e' [E2 E3]].
      assert (Het : e' = t) by (rewrite Ht in E3; inversion E3; reflexivity).
      subst e'.
      exists (t_gen g). split; [reflexivity|].
      cbn [kb_sort]. rewrite ks_gen.
      assert (E4 : assoc_lookup Gend g (col_gens (inst_collage J)) = Some t)
        by exact E2.
      rewrite E4. reflexivity.
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk Ty Sym Fk1 Att1 Gen Sk Obj sk)
        (kb_syms (col_to_kb (inst_collage I)))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
End Main.

Lemma sigma_pw_trans_sort_pres_proof : Spec.sigma_pw_trans_sort.sigma_pw_trans_sort_pres.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    M I J Hwf Hsch Hsp s t u Himg Hpe.
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I J) Hsp)
    as (HJ & _ & Hg & _).
  unfold Spec.base_saturate_correct.pres_en_term, sort_of in Hpe.
  destruct (trans_sort_main (Vd := Vd) (Tyd := Tyd) (Symd := Syd)
              (En1d := E1d) (Fk1d := F1d) (Att1d := A1d) (En2d := E2d)
              (Fk2d := F2d) (Att2d := A2d) (Gend := Gd) (Skd := Skd)
              (Objd := Od) java_tys obj_test fk_var M Hwf I J Hsch HJ Hg
              u s t Hpe Himg) as [u' [Htr Hk]].
  exists u'. split; [exact Htr|].
  unfold Spec.base_saturate_correct.pres_en_term, sort_of. exact Hk.
Qed.

Lemma sigma_pw_trans_sort_proof : Spec.sigma_pw_trans_sort.sigma_pw_trans_sort.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset.
  destruct Hset as (_ & _ & _ & Hwf & _ & _ & _ & Hsch & _ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  exact (sigma_pw_trans_sort_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj Cls
           Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
           M I (Spec.sigma_tables.sgt_out_pres o) Hwf Hsch Hsp).
Qed.

Print Assumptions sigma_pw_trans_sort_pres_proof.
Print Assumptions sigma_pw_trans_sort_proof.
