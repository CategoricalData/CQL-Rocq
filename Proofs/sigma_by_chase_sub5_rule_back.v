(* sbc5_rule_back (piece sigma-by-chase).
   Route.  A conclusion (l, r') of the round's rule e0 of entity s comes
   from one rule of sbc_eds: an fk rule (l = link s' (src k x),
   r' = path (link s x)) or an att rule (l = inl a x,
   r' = t[v:= link s x]).  Frozen at x, renamed into the B node and
   read back through igb', the variable x becomes igb' (B, k x), which
   is back (inj r) = p0 (sbc5_aaa_at, sbc5_q_key); links are dropped.
   Both sides then read back to the same term of P (apply_path path p0,
   resp. t[v:= p0]), and that term has a sort in P (the mapping check
   types the image; p0 has entity M s), so refl gives sbc2_litp.
   The sort lemmas are copies of the Hok-free parts of Section Inst of
   Proofs.sigma_by_chase_sub4_back_hom, restated on sbc_hyps. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_decide_free Spec.base_translate
  Spec.base_mapping_check Spec.base_schema_check Spec.lit_bridge
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub4_back_hom Proofs.sigma_by_chase_sub4_back_hom_srt
  Proofs.sigma_by_chase_sub_rnt_subst_sort Proofs.sigma_by_chase_sub_rnt_map_att
  Proofs.sigma_by_chase_sub5_litp_kit
  Proofs.lit_bridge Proofs.lit_bridge_b3 Proofs.base_mapping_check
  Proofs.base_term_type Proofs.check_sort_to_sort_of
  Proofs.sigma_tables Proofs.sigma_pres.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---------------- the rules' conclusions ---------------- *)

Lemma rb_sbc_all_in {A B E : Type} (f : A -> (B + E)%type) l bs b :
  sbc_all f l = inl bs -> In b bs -> exists a, In a l /\ f a = inl b.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H Hb; cbn in H.
  - injection H as <-. destruct Hb.
  - destruct (f a) as [b0|e] eqn:Ef; [|discriminate].
    destruct (sbc_all f l) as [bs'|e] eqn:Es; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity|exact Ef].
    + destruct (IH bs' eq_refl Hb) as (a' & Ha' & E').
      exists a'. split; [right; exact Ha'|exact E'].
Qed.

Lemma rb_rule_cases {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (x : V)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (ens : list En1)
    (e0 : ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (s : En1) (l r' : sch_term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj) :
  sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
    V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
  In e0 (sbc_rules En1_eq_dec x ens eds0) -> sbc_ed_en e0 = Some s ->
  In (l, r') (ed_ewh e0) ->
  (exists c s' st path,
     In (c, (s, s')) (dedup_keys Fk1_eq_dec (sch_fks (map_src M))) /\
     map_fk_img Fk1_eq_dec M c = Some (st, path) /\
     l = t_fk (sbcf_link s') (t_fk (sbcf_src c) (t_var x)) /\
     r' = Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
            (t_fk (sbcf_link s) (t_var x))) \/
  (exists a ty i,
     In (a, (s, ty)) (dedup_keys Att1_eq_dec (sch_atts (map_src M))) /\
     map_att_img Att1_eq_dec M a = Some i /\
     l = t_att (inl a) (t_var x) /\
     r' = Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
            (t_fk (sbcf_link s) (t_var x)) (sbc_lift_dst (ai_term i))).
Proof.
  intros Heds Hin Hen Hlr.
  unfold sbc_rules in Hin. apply in_flat_map in Hin as (s0 & _ & Hin).
  match type of Hin with
  | In e0 (match ?F with [] => _ | _ => _ end) =>
      destruct F as [|c0 cs] eqn:Ec; [destruct Hin|]
  end.
  destruct Hin as [<-|[]].
  cbn in Hen. injection Hen as <-.
  cbn [ed_ewh] in Hlr. rewrite <- Ec in Hlr.
  apply in_flat_map in Hlr as (e & He & Hlr).
  apply filter_In in He as (He & Hf).
  unfold sbc_eds in Heds.
  destruct (sbc_all _ (dedup_keys Fk1_eq_dec (sch_fks (map_src M)))) as [e1|err] eqn:E1;
    [|discriminate].
  destruct (sbc_all _ (dedup_keys Att1_eq_dec (sch_atts (map_src M)))) as [e2|err] eqn:E2;
    [|discriminate].
  injection Heds as <-.
  apply in_app_iff in He as [He|He].
  - left. destruct (rb_sbc_all_in _ _ _ _ E1 He) as ([c [s1 s']] & Hc & Ef).
    unfold sbc_fk_ed in Ef. cbn [fst snd] in Ef.
    destruct (map_fk_img Fk1_eq_dec M c) as [[st path]|] eqn:Ei; [|discriminate].
    injection Ef as <-. cbn in Hf.
    destruct (En1_eq_dec s0 s1) as [<-|_]; [|discriminate].
    cbn in Hlr. destruct Hlr as [E|[]]. injection E as <- <-.
    exists c, s', st, path. split; [exact Hc|]. split; [exact Ei|].
    split; reflexivity.
  - right. destruct (rb_sbc_all_in _ _ _ _ E2 He) as ([a [s1 ty]] & Ha & Ef).
    unfold sbc_att_ed in Ef. cbn [fst snd] in Ef.
    destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate].
    injection Ef as <-. cbn in Hf.
    destruct (En1_eq_dec s0 s1) as [<-|_]; [|discriminate].
    cbn in Hlr. destruct Hlr as [E|[]]. injection E as <- <-.
    exists a, ty, i. split; [exact Ha|]. split; [exact Ei|].
    split; reflexivity.
Qed.

(* ---------------- frozen at x, renamed to B, read back ---------------- *)

Lemma rb_F2_in {A B : Type} (R : A -> B -> Prop) l1 l2 a :
  Forall2 R l1 l2 -> In a l1 -> exists b, R a b.
Proof.
  intro H. induction H as [|a1 b1 l1 l2 H1 _ IH]; [intros []|].
  intros [<-|Hi]; [exists b1; exact H1|exact (IH Hi)].
Qed.

Section Back.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (ig : ch_g Gen V -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isk : ch_s Sk V -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (k : nat) (x : V) (s : En1).

  Local Abbreviation bk := (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M ig isk).
  Local Abbreviation FZ w := (bk (Proofs.sigma_by_chase_iface5.sbc5_atB k
    (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] w))).
  Local Abbreviation STM := (sch_term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj).

  Lemma rb_F_dst c (w : STM) : FZ (t_fk (sbcf_dst c) w) = option_map (t_fk c) (FZ w).
  Proof. reflexivity. Qed.

  Lemma rb_F_link e (w : STM) : FZ (t_fk (sbcf_link e) w) = FZ w.
  Proof. reflexivity. Qed.

  Lemma rb_F_src c (w : STM) : FZ (t_fk (sbcf_src c) w) =
    match FZ w, map_fk_img Fk1_eq_dec M c with
    | Some p, Some (_, path) => Some (Spec.base_translate.apply_path path p)
    | _, _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma rb_F_att_inl a (w : STM) : FZ (t_att (inl a) w) =
    match FZ w, map_att_img Att1_eq_dec M a with
    | Some p, Some i =>
        Some (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p
                (Spec.base_translate.sch_term_lift (ai_term i)))
    | _, _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma rb_F_x : FZ (t_var x) = ig (chn_B, chg_new k x).
  Proof.
    unfold ch_freeze_term. cbn.
    destruct (V_eq_dec x x) as [_|n]; [reflexivity|destruct (n eq_refl)].
  Qed.

  Lemma rb_F_path path (w : STM) :
    FZ (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) w) =
    option_map (Spec.base_translate.apply_path path) (FZ w).
  Proof.
    unfold Spec.base_translate.apply_path.
    revert w. induction path as [|c path IH]; intro w; cbn [map fold_left].
    - destruct (FZ w); reflexivity.
    - rewrite IH. rewrite rb_F_dst. destruct (FZ w); reflexivity.
  Qed.

  Lemma rb_F_att_inr a (w : STM) : FZ (t_att (inr a) w) = option_map (t_att a) (FZ w).
  Proof. reflexivity. Qed.

  Lemma rb_F_sym f (ws : list STM) : FZ (t_sym f ws) =
    option_map (t_sym f) (Proofs.sigma_by_chase_sub4_back_hom.hb_go V_eq_dec Fk1_eq_dec
      Att1_eq_dec M ig isk (map (fun w => Proofs.sigma_by_chase_iface5.sbc5_atB k
        (ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] w)) ws)).
  Proof.
    unfold ch_freeze_term, Proofs.sigma_by_chase_iface5.sbc5_atB, ch_rename.
    cbn [term_fold]. rewrite map_map. reflexivity.
  Qed.

  Lemma rb_F_subst {Cls : Type} (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      D v (e : En2) (T : sch_term V Ty Sym Fk2 Att2 Obj) srt (u : STM) p :
    Spec.base_term_type.has_sort obj_test D [] [(v, e)] T srt -> FZ u = Some p ->
    FZ (Spec.base_translate.term_subst1 V_eq_dec v u (sbc_lift_dst T)) =
    Some (Spec.base_translate.term_subst1 V_eq_dec v p
            (Spec.base_translate.sch_term_lift T)).
  Proof.
    intros Hs Hu. unfold sbc_lift_dst. revert srt Hs.
    induction T as [y|f args IH|a w IH|c w IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros srt Hs.
    - inversion Hs; subst.
      + match goal with Hm : maps_to [] _ _ |- _ =>
          apply Proofs.base_term_type.maps_to_in in Hm; destruct Hm end.
      + match goal with Hm : maps_to [(v, e)] y _ |- _ =>
          apply Proofs.base_term_type.maps_to_in in Hm; destruct Hm as [E|[]] end.
        injection E as Ev _. subst y.
        cbn [sbc_term_map Spec.base_translate.term_subst1
          Spec.base_translate.sch_term_lift].
        destruct (V_eq_dec v v) as [_|n]; [exact Hu|destruct (n eq_refl)].
    - inversion Hs; subst.
      match goal with HF : Forall2 _ args _ |- _ =>
        assert (HA : Forall (fun a =>
          FZ (Spec.base_translate.term_subst1 V_eq_dec v u
                (sbc_term_map (@sbcf_dst En1 Fk1 Fk2) (@inr Att1 Att2) a)) =
          Some (Spec.base_translate.term_subst1 V_eq_dec v p
                  (Spec.base_translate.sch_term_lift a))) args)
        by (rewrite Forall_forall in IH |- *; intros a Ha;
            destruct (rb_F2_in _ _ _ a HF Ha) as [d Hd'];
            exact (IH a Ha _ Hd'))
      end.
      cbn [sbc_term_map Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift].
      rewrite rb_F_sym, !map_map.
      rewrite (Proofs.sigma_by_chase_sub4_back_hom.hb_go_F2 V_eq_dec Fk1_eq_dec
        Att1_eq_dec M ig isk _
        (map (fun a => Spec.base_translate.term_subst1 V_eq_dec v p
                (Spec.base_translate.sch_term_lift a)) args)); [reflexivity|].
      eapply Proofs.sigma_by_chase_sub4_back_hom.ci_F2_map. exact HA.
    - inversion Hs; subst.
      cbn [sbc_term_map Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift].
      rewrite rb_F_att_inr. erewrite IH; [reflexivity|eassumption].
    - inversion Hs; subst.
      cbn [sbc_term_map Spec.base_translate.term_subst1
        Spec.base_translate.sch_term_lift].
      rewrite rb_F_dst. erewrite IH; [reflexivity|eassumption].
    - destruct g.
    - destruct sk0.
    - reflexivity.
  Qed.
End Back.

(* ---------------- sorts in P (Hok-free copies from sub4_back_hom) ---------------- *)

Section Sorts.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj).
  Variables (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj).

  Local Abbreviation P := (sgt_out_pres out).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Abbreviation lokP := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)).
  Local Abbreviation SO2 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation T2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ST2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation colP := (kb_syms_of (inst_collage P)).
  Local Abbreviation lift2 := (@Spec.base_translate.sch_term_lift V Ty Sym Fk2 Att2 Gen Sk Obj).

  Hypothesis Hmw : Spec.base_mapping_check.map_wf java_tys obj_test x M.
  Hypothesis HPT : inst_sch P = map_dst M.

  Lemma rs_att_img a1 e1 ty e2 :
    assoc_lookup Att1_eq_dec a1 (sch_atts (map_src M)) = Some (e1, ty) ->
    map_en_img En1_eq_dec M e1 = Some e2 ->
    exists i, map_att_img Att1_eq_dec M a1 = Some i /\
      Spec.base_term_type.has_sort obj_test
        (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(ai_var i, e2)]
        (ai_term i) (s_ty ty).
  Proof using Hmw HPT.
    intros Ha He.
    destruct Hmw as (_&_&_&_&_&Hatt&_&Hak&_).
    destruct (Proofs.base_term_type.has_key_lookup Att1_eq_dec (map_atts M) a1
      (Hak a1 (ex_intro _ (e1, ty)
        (Proofs.sigma_by_chase_sub4_back_hom.ci_assoc_in Att1_eq_dec a1 _ _ Ha))))
      as [i Ei].
    exists i. split; [exact Ei|].
    destruct (Hatt a1 i (Proofs.sigma_by_chase_sub4_back_hom.ci_assoc_in
      Att1_eq_dec a1 _ i Ei)) as (en & ty' & Hm1 & Hm2 & Hs).
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm1
      (Proofs.base_term_type.lk_some Att1_eq_dec _ _ _ Ha)) as E.
    injection E as -> ->.
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm2
      (Proofs.base_term_type.lk_some En1_eq_dec _ _ _ He)) as E.
    rewrite HPT, <- E. exact Hs.
  Qed.

  Lemma rs_fk_img k1 a1 b1 e2a :
    assoc_lookup Fk1_eq_dec k1 (sch_fks (map_src M)) = Some (a1, b1) ->
    map_en_img En1_eq_dec M a1 = Some e2a ->
    exists path e2b, map_fk_img Fk1_eq_dec M k1 = Some (e2a, path) /\
      map_en_img En1_eq_dec M b1 = Some e2b /\
      Spec.base_term_type.has_sort obj_test
        (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(x, e2a)]
        (Spec.base_mapping_check.fk_path_term path (t_var x)) (s_en e2b).
  Proof using Hmw HPT.
    intros Hk He.
    destruct Hmw as (_&_&_&_&Hfk&_&_&_&Hkk).
    destruct (Proofs.base_term_type.has_key_lookup Fk1_eq_dec (map_fks M) k1
      (Hkk k1 (ex_intro _ (a1, b1)
        (Proofs.sigma_by_chase_sub4_back_hom.ci_assoc_in Fk1_eq_dec k1 _ _ Hk))))
      as [[st path] Ei].
    destruct (Hfk k1 st path (Proofs.sigma_by_chase_sub4_back_hom.ci_assoc_in
      Fk1_eq_dec k1 _ _ Ei)) as (s1 & t1 & t2 & Hm1 & Hm2 & Hm3 & Hs).
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm1
      (Proofs.base_term_type.lk_some Fk1_eq_dec _ _ _ Hk)) as E.
    injection E as -> ->.
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hm2
      (Proofs.base_term_type.lk_some En1_eq_dec _ _ _ He)) as E. subst st.
    exists path, t2. split; [exact Ei|].
    split; [exact (Proofs.base_term_type.maps_to_lookup En1_eq_dec _ _ _ Hm3)|].
    rewrite HPT. exact Hs.
  Qed.

  Lemma rs_objs_ok ctxt ctxe (t0 : ST2) s0 :
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) ctxt ctxe t0 s0 ->
    Forall lokP (Spec.base_collage.term_objs t0).
  Proof.
    intro H. apply Forall_forall. intros [o ty] Hin.
    unfold Spec.sigma_pointwise.lit_ok. cbn [fst snd].
    eapply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_objs_lit; eassumption.
  Qed.

  Lemma rs_lift_sort c' L' v e2 (pu : T2) (t0 : ST2) s0 :
    SO2 (Spec.sigma_pointwise.with_lits th2 L') c' pu = Some (inr e2) ->
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(v, e2)] t0 s0 ->
    incl (Spec.base_collage.term_objs t0) L' ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L') c'
      (Spec.base_translate.term_subst1 V_eq_dec v pu (lift2 t0))
    = Some (Proofs.check_sort_to_sort_of.csso_osw s0).
  Proof.
    intros Hu Ht Hi. unfold Spec.base_decide_sound.sort_of in *.
    rewrite (Proofs.sigma_by_chase_sub_rnt_subst_sort.rnt_subst_sort_proof
      _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec _ c' v pu _ Hu).
    change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L')) with
      (colP ++ Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj L').
    eapply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_complete
      with (ctxe := [(v, e2)]).
    - apply Proofs.sigma_by_chase_sub4_back_hom_srt.bs_inst_ok.
    - intros y en Hm. apply Proofs.base_term_type.maps_to_in in Hm.
      destruct Hm as [E|[]]. injection E as -> ->. cbn.
      destruct (V_eq_dec y y) as [_|n]; [reflexivity|destruct (n eq_refl)].
    - exact Ht.
    - exact Hi.
  Qed.

  Lemma rs_path_eq (pu : T2) path :
    Spec.base_translate.term_subst1 V_eq_dec x pu
      (lift2 (Spec.base_mapping_check.fk_path_term path (t_var x))) =
    Spec.base_translate.apply_path path pu.
  Proof.
    assert (Hg : forall (w : ST2),
      Spec.base_translate.term_subst1 V_eq_dec x pu
        (lift2 (Spec.base_mapping_check.fk_path_term path w)) =
      Spec.base_translate.apply_path path
        (Spec.base_translate.term_subst1 V_eq_dec x pu (lift2 w))).
    { induction path as [|k path IH]; intro w; [reflexivity|].
      cbn [Spec.base_mapping_check.fk_path_term]. rewrite IH. reflexivity. }
    rewrite Hg. f_equal. cbn.
    destruct (V_eq_dec x x) as [_|n]; [reflexivity|destruct (n eq_refl)].
  Qed.

  (* A term of P with a sort, read with the objects of a typed schema term. *)
  Lemma rs_refl (t0 : T2) L s0 :
    Forall lokP L ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L) [] t0 = Some s0 ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P t0 t0.
  Proof.
    intros HL Hs. unfold sbc2_litp.
    apply (Proofs.lit_bridge.lit_provable_refl_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec _ _ [] t0 s0).
    - intros y s1 [].
    - exists L. split; [exact HL|exact Hs].
  Qed.

  Lemma rs_pres L e2 (p0 : T2) :
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p0 ->
    SO2 (Spec.sigma_pointwise.with_lits th2 L) [] p0 = Some (inr e2).
  Proof.
    intro H. unfold Spec.base_saturate_correct.pres_en_term in H.
    apply (Proofs.lit_bridge_b3.lb3_wl_sort_mono _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En2_eq_dec th2 [] L [] p0 _ (incl_nil_l L)).
    rewrite Proofs.sigma_by_chase_sub5_litp_kit.lk_sort_nil. exact H.
  Qed.

  Lemma rs_fk_litp c s s' st path e2 (p0 : T2) :
    In (c, (s, s')) (dedup_keys Fk1_eq_dec (sch_fks (map_src M))) ->
    map_fk_img Fk1_eq_dec M c = Some (st, path) ->
    map_en_img En1_eq_dec M s = Some e2 ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p0 ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P
      (Spec.base_translate.apply_path path p0) (Spec.base_translate.apply_path path p0).
  Proof using Hmw HPT.
    intros Hc Ei He Hp.
    pose proof (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_lookup_maps_to _ _ Fk1_eq_dec
      _ _ _ (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_dedup_first _ _ Fk1_eq_dec
        _ _ _ Hc)) as Hk.
    destruct (rs_fk_img c s s' e2 Hk He) as (path' & e2b & Ei' & _ & Hs).
    rewrite Ei in Ei'. injection Ei' as <- <-.
    rewrite <- rs_path_eq.
    eapply rs_refl; [exact (rs_objs_ok _ _ _ _ Hs)|].
    eapply rs_lift_sort; [exact (rs_pres _ _ _ Hp)|exact Hs|apply incl_refl].
  Qed.

  Lemma rs_att_litp (i : att_image V Ty En2 Sym Fk2 Att2 Obj) e2 ty (p0 : T2) :
    Spec.base_term_type.has_sort obj_test
      (Spec.base_schema_check.sch_decls java_tys (inst_sch P)) [] [(ai_var i, e2)]
      (ai_term i) (s_ty ty) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p0 ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P
      (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0 (lift2 (ai_term i)))
      (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0 (lift2 (ai_term i))).
  Proof.
    intros Hs Hp.
    eapply rs_refl; [exact (rs_objs_ok _ _ _ _ Hs)|].
    eapply rs_lift_sort; [exact (rs_pres _ _ _ Hp)|exact Hs|apply incl_refl].
  Qed.
End Sorts.

(* ---------------- the piece ---------------- *)

Theorem sbc5_rule_back_proof : Proofs.sigma_by_chase_iface5.sbc5_rule_back.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_rule_back.
  intros Hshape Haaa Hkey Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 l r' Hin Hpart Hlr.
  pose proof (Haaa Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 Hin Hpart) as Ha.
  pose proof Hpart as Hp'. unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hp'.
  destruct Hp' as (_ & Hrule & Hen & Hpr & _).
  destruct (Hkey Hrr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx s r Hpr)
    as (p0 & e2 & Hb & He2 & Hp0 & _).
  cbn [sbc2_en_back] in He2.
  destruct Hctx as (_ & _ & Hpre & _).
  unfold sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as (Hh & _ & Heds & _).
  assert (Hmw : Spec.base_mapping_check.map_wf java_tys obj_test x M).
  { unfold sbc_hyps in Hh. cbv zeta in Hh.
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&Hmc&_).
    exact (proj1 (Proofs.base_mapping_check.map_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M) Hmc). }
  assert (HPT : inst_sch (sgt_out_pres out) = map_dst M).
  { unfold sbc_hyps in Hh. cbv zeta in Hh.
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&_&Htab).
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp)). }
  set (ig := Proofs.sigma_by_chase_iface3.sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb
    inj_g inj_s J (Proofs.sigma_by_chase_iface3.sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec
      inj_g inj_s J ts)).
  set (isk := Proofs.sigma_by_chase_iface3.sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb).
  assert (Hx : ig (chn_B, chg_new (chp_pos p) x) = Some p0).
  { subst ig. unfold Proofs.sigma_by_chase_iface3.sbc3_igb'. cbn [fst snd]. rewrite Ha. exact Hb. }
  destruct (rb_rule_cases V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
    (sch_ens (map_src M)) e0 s l r' Heds Hrule Hen Hlr)
    as [(c & s' & st & path & Hc & Ei & -> & ->)|(a & ty & i & Hai & Ei & -> & ->)].
  - exists (Spec.base_translate.apply_path path p0),
      (Spec.base_translate.apply_path path p0).
    split; [|split].
    + rewrite rb_F_link, rb_F_src, rb_F_x, Hx, Ei. reflexivity.
    + rewrite rb_F_path, rb_F_link, rb_F_x, Hx. reflexivity.
    + eapply rs_fk_litp; eassumption.
  - pose proof (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_lookup_maps_to _ _
      Att1_eq_dec _ _ _ (Proofs.sigma_by_chase_sub_rnt_map_att.rnta_dedup_first _ _
        Att1_eq_dec _ _ _ Hai)) as Hk.
    destruct (rs_att_img _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test
      En1_eq_dec Att1_eq_dec x M out Hmw HPT a s ty e2 Hk He2)
      as (i' & Ei' & Hs).
    rewrite Ei in Ei'. injection Ei' as <-.
    exists (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0
              (Spec.base_translate.sch_term_lift (ai_term i))),
      (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p0
              (Spec.base_translate.sch_term_lift (ai_term i))).
    split; [|split].
    + rewrite rb_F_att_inl, rb_F_x, Hx, Ei. reflexivity.
    + eapply rb_F_subst; [exact Hs|].
      rewrite rb_F_link, rb_F_x. exact Hx.
    + eapply rs_att_litp; eassumption.
Qed.

Print Assumptions sbc5_rule_back_proof.
