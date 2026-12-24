(* Helper for piece sigma-pointwise: proof of the gap
   pw_ty_gap_land of Proofs/sigma_pointwise_types.v (translation keeps
   type-sorted terms, external values as constants). The gaps
   pw_ty_gap_pres and pw_ty_gap_att are NOT proved here yet; they stay
   the named Props of Proofs/sigma_pointwise_types.v. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_schema Spec.base_mapping
  Spec.base_instance
  Spec.base_collage Spec.base_translate Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_typeside Spec.base_typeside_check Spec.base_decide_cong
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_reflect_tab
  Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.sigma_pointwise_types.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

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

(* ------------------------------------------------------------------ *)
(* External values of well-typed terms pass the class test.            *)
(* ------------------------------------------------------------------ *)

Section Objs.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.

  Definition objP (p : Obj * Ty) : Prop :=
    exists c, maps_to (td_java_tys D) (snd p) c /\ obj_test c (fst p) = obj_ok
      /\ sig_has_sort (td_sig D) (snd p).

  Lemma hs_objs : forall (t : term V Ty Sym Fk Att Gen Sk Obj) ct ce s,
    has_sort obj_test D ct ce t s -> forall p, In p (term_objs t) -> objP p.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall ct ce s, has_sort obj_test D ct ce t s ->
         forall p, In p (term_objs t) -> objP p) _ _ _ _ _ _ _).
    - intros x ct ce s _ p [].
    - intros f args HF ct ce s H p Hp. inversion H; subst.
      cbn [term_objs] in Hp. apply in_flat_map in Hp. destruct Hp as [a [Ha Hp]].
      match goal with
      | H2 : Forall2 _ args _ |- _ =>
          destruct (Forall2_in_l _ _ _ _ _ _ H2 Ha) as [d Hd]
      end.
      rewrite Forall_forall in HF. exact (HF a Ha _ _ _ Hd p Hp).
    - intros a arg IH ct ce s H p Hp. inversion H; subst.
      cbn [term_objs] in Hp.
      match goal with
      | H2 : has_sort _ _ _ _ arg _ |- _ => exact (IH _ _ _ H2 p Hp)
      end.
    - intros k arg IH ct ce s H p Hp. inversion H; subst.
      cbn [term_objs] in Hp.
      match goal with
      | H2 : has_sort _ _ _ _ arg _ |- _ => exact (IH _ _ _ H2 p Hp)
      end.
    - intros g ct ce s _ p [].
    - intros g ct ce s _ p [].
    - intros o ty ct ce s H p [<-|[]]. inversion H; subst.
      exists c. cbn. split; [assumption|]. split; assumption.
  Qed.
End Objs.

Lemma lok_of_objP {V Ty En Sym Fk Att Obj Cls En' Fk' Att' Gen' Sk' : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (S : schema V Ty En Sym Fk Att Obj)
  (D : term_decls Ty En' Sym Fk' Att' Gen' Sk' Cls) (p : Obj * Ty) :
  td_java_tys D = java_tys -> td_sig D = ts_sig (sch_ts S) ->
  objP obj_test D p -> lit_ok java_tys obj_test S p.
Proof.
  intros E1 E2 [c [H1 [H2 H3]]]. destruct p as [o ty]. cbn in *.
  rewrite E1 in H1. rewrite E2 in H3.
  unfold lit_ok. cbn. eapply hs_obj; [exact H1 | exact H2 | exact H3].
Qed.

Lemma objP_of_lok {V Ty En Sym Fk Att Obj Cls : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (S : schema V Ty En Sym Fk Att Obj) (p : Obj * Ty) :
  lit_ok java_tys obj_test S p -> objP obj_test (sch_decls java_tys S) p.
Proof.
  intros H. destruct p as [o ty].
  exact (hs_objs (V := V) obj_test _ _ _ _ _ H (o, ty) (or_introl eq_refl)).
Qed.

Lemma lok_ts {V Ty En Sym Fk Att Obj Cls En' Fk' Att' : Type}
  (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
  (S : schema V Ty En Sym Fk Att Obj) (S' : schema V Ty En' Sym Fk' Att' Obj) p :
  sch_ts S = sch_ts S' -> lit_ok java_tys obj_test S p -> lit_ok java_tys obj_test S' p.
Proof.
  intros E H. apply objP_of_lok in H.
  apply (lok_of_objP java_tys obj_test S' (sch_decls java_tys S) p eq_refl); [|exact H].
  cbn. rewrite E. reflexivity.
Qed.

Section Lifts.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.

  Lemma objs_sch_lift : forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
    term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t) = term_objs t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => term_objs (col_sch_lift (Gen := Gen) (Sk := Sk) t) = term_objs t)
      _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_sch_lift term_objs].
      induction HF as [|a l Ha _ IH]; [reflexivity|].
      cbn [map flat_map]. rewrite Ha, IH. reflexivity.
    - intros a arg IH. exact IH.
    - intros k arg IH. exact IH.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma objs_ts_lift : forall t : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj,
    term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t) = term_objs t.
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun t => term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
                = term_objs t)
      _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_ts_lift term_objs].
      induction HF as [|a l Ha _ IH]; [reflexivity|].
      cbn [map flat_map]. rewrite Ha, IH. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.
End Lifts.

(* ------------------------------------------------------------------ *)
(* Lookups in a collage's symbol table with literal entries.           *)
(* ------------------------------------------------------------------ *)

Section LkI.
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

  Lemma lkX : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L h,
    (forall o ty, h <> h_obj o ty) ->
    symlook h (kb_syms (with_lits th L)) = symlook h (kb_syms th).
  Proof.
    intros th L h Hh. cbn [with_lits kb_syms].
    apply lk_lits; [apply objlits_map | exact Hh].
  Qed.

  Lemma lk_symI : forall (C : col) f,
    symlook (h_sym f) (kb_syms (col_to_kb C)) =
    match assoc_lookup Symd f (sig_syms (col_sig C)) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros C f. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    unfold kb_sym_entries at 1.
    assert (Hm : forall L, symlook (h_sym f)
        (map (fun p : Sym * (list Ty * Ty) =>
           (h_sym (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) (Obj := Obj) (fst p),
            (map (@inl Ty En) (fst (snd p)), @inl Ty En (snd (snd p))))) L) =
        match assoc_lookup Symd f L with
        | Some (d, c) => Some (map inl d, inl c)
        | None => None
        end).
    { induction L as [|[g [d c]] L IH]; [reflexivity|]. cbn.
      destruct (Symd f g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Symd f (sig_syms (col_sig C))) as [[d c]|];
      [reflexivity|].
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  Lemma lk_attI : forall (C : col) a,
    symlook (h_att a) (kb_syms (col_to_kb C)) =
    match assoc_lookup Attd a (col_atts C) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros C a. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    unfold kb_att_entries at 1.
    assert (Hm : forall L, symlook (h_att a)
        (map (fun p : Att * (En * Ty) =>
           (h_att (Sym := Sym) (Fk := Fk) (Gen := Gen) (Sk := Sk) (Obj := Obj) (fst p),
            ([@inr Ty En (fst (snd p))], @inl Ty En (snd (snd p))))) L) =
        match assoc_lookup Attd a L with
        | Some (e, t) => Some ([inr e], inl t)
        | None => None
        end).
    { induction L as [|[g [e t]] L IH]; [reflexivity|]. cbn.
      destruct (Attd a g); [reflexivity | exact IH]. }
    rewrite Hm.
    destruct (assoc_lookup Attd a (col_atts C)) as [[e t]|]; [reflexivity|].
    rewrite lk_gen_none by (intros; reflexivity).
    rewrite lk_sk_none by (intros; reflexivity). reflexivity.
  Qed.

  Lemma ks_sk : forall (C : col) s,
    symlook (h_sk s) (kb_syms (col_to_kb C)) =
    match assoc_lookup Skd s (col_sks C) with
    | Some t => Some ([], inl t)
    | None => None
    end.
  Proof.
    intros C s. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
    rewrite !lk_app. rewrite lk_obj_part_none by (intros; reflexivity).
    rewrite lk_sym_part_none by (intros; reflexivity).
    rewrite lk_fk_part_none by (intros; reflexivity).
    rewrite lk_att_part_none by (intros; reflexivity).
    rewrite lk_gen_none by (intros; reflexivity).
    unfold kb_sk_entries.
    induction (col_sks C) as [|[g t] L IH]; [reflexivity|]. cbn.
    destruct (Skd s g); [reflexivity | exact IH].
  Qed.

  Lemma lkO_out : forall (C : col) L o ty e,
    symlook (h_obj o ty) (kb_syms (with_lits (col_to_kb C) L)) = Some e ->
    e = ([], inl ty) /\ (In (o, ty) (col_objs C) \/ In (o, ty) L).
  Proof.
    intros C L o ty e H. cbn [with_lits kb_syms] in H. rewrite lk_app in H.
    destruct (symlook (h_obj o ty) (kb_syms (col_to_kb C))) as [e0|] eqn:E.
    - injection H as <-. apply lk_obj_out in E. destruct E as [-> Hin].
      split; [reflexivity | left; exact Hin].
    - apply lk_in in H. apply in_map_iff in H. destruct H as [[o' ty'] [Eq Hin]].
      cbn in Eq. inversion Eq; subst. split; [reflexivity | right; exact Hin].
  Qed.

  Lemma lkO_in : forall (C : col) L o ty,
    In (o, ty) L ->
    symlook (h_obj o ty) (kb_syms (with_lits (col_to_kb C) L)) = Some ([], inl ty).
  Proof.
    intros C L o ty H. cbn [with_lits kb_syms]. rewrite lk_app.
    destruct (symlook (h_obj o ty) (kb_syms (col_to_kb C))) as [e0|] eqn:E.
    - apply lk_obj_out in E. destruct E as [-> _]. reflexivity.
    - exact (lk_litmap_in L o ty H).
  Qed.
End LkI.

(* ------------------------------------------------------------------ *)
(* Translation keeps sorts, external values as constants.              *)
(* ------------------------------------------------------------------ *)

Section Land.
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

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hwf : map_wf java_tys obj_test fk_var M.
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hsk : inst_sks J = inst_sks I.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable L1 L2 : list (Obj * Ty).
  Variable HL : forall p, In p (col_objs (inst_collage I)) \/ In p L1 -> In p L2.
  Variable HA : forall a img p, In (a, img) (map_atts M) ->
    In p (term_objs (ai_term img)) -> In p L2.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation S1L := (kb_syms (with_lits (col_to_kb (inst_collage I)) L1)).
  Local Abbreviation S2L := (kb_syms (with_lits (col_to_kb (inst_collage J)) L2)).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation D2 := (dst_decls java_tys M).

  Definition simg (s : Ty + En1) : option (Ty + En2) :=
    match s with
    | inl t => Some (inl t)
    | inr e => match map_en_img En1d M e with Some e2 => Some (inr e2) | None => None end
    end.

  Definition sconv (s : sort Ty En2) : Ty + En2 :=
    match s with s_ty ty => inl ty | s_en e => inr e end.

  Lemma lk_sym1 : forall f,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_sym f) S1L =
    match assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_src M)))) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros f. rewrite lkX by discriminate. rewrite lk_symI.
    change (col_sig (inst_collage I)) with (ts_sig (sch_ts (inst_sch I))).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma lk_sym2 : forall f,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_sym f) S2L =
    match assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_dst M)))) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros f. rewrite lkX by discriminate. rewrite lk_symI.
    change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))).
    rewrite HJ. reflexivity.
  Qed.

  Lemma lk_att1 : forall a,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_att a) S1L =
    match assoc_lookup Att1d a (sch_atts (map_src M)) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros a. rewrite lkX by discriminate. rewrite lk_attI.
    change (col_atts (inst_collage I)) with (sch_atts (inst_sch I)).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma lk_att2 : forall a,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_att a) S2L =
    match assoc_lookup Att2d a (sch_atts (map_dst M)) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros a. rewrite lkX by discriminate. rewrite lk_attI.
    change (col_atts (inst_collage J)) with (sch_atts (inst_sch J)).
    rewrite HJ. reflexivity.
  Qed.

  Lemma lk_fk1 : forall k,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_fk k) S1L =
    match assoc_lookup Fk1d k (sch_fks (map_src M)) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros k. rewrite lkX by discriminate. rewrite ks_fk.
    change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma lk_fk2 : forall k,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_fk k) S2L =
    match assoc_lookup Fk2d k (sch_fks (map_dst M)) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros k. rewrite lkX by discriminate. rewrite ks_fk.
    change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)).
    rewrite HJ. reflexivity.
  Qed.

  Lemma HLJ2 : forall k a b, maps_to (sch_fks (map_dst M)) k (a, b) ->
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_fk k) S2L = Some ([inr a], inr b).
  Proof.
    intros k a b Hm. rewrite lk_fk2. apply (maps_to_lookup Fk2d) in Hm.
    rewrite Hm. reflexivity.
  Qed.

  (* The sort of a substituted attribute image in J, literals added. *)
  Lemma subst_sortJ : forall x en (r : tm2)
    (t : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj) srt,
    has_sort obj_test D2 [] [(x, en)] t srt ->
    ks2 S2L [] r = Some (inr en) ->
    (forall p, In p (term_objs t) -> In p L2) ->
    ks2 S2L [] (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
      = Some (sconv srt).
  Proof.
    intros x en r.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D2 [] [(x, en)] t srt ->
        ks2 S2L [] r = Some (inr en) ->
        (forall p, In p (term_objs t) -> In p L2) ->
        ks2 S2L [] (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
          = Some (sconv srt))
      _ _ _ _ _ _ _).
    - intros y srt H Hr _. apply hs_var1 in H. destruct H as [-> ->].
      cbn [sch_term_lift term_subst1].
      destruct (Vd x x) as [_|C]; [exact Hr | exfalso; apply C; reflexivity].
    - intros f args HF srt H Hr Ho.
      destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 sconv].
      apply (ksort_sym_intro _ _ _ _ (map inl dom)).
      + rewrite lk_sym2. cbn in H1.
        rewrite (maps_to_lookup Symd _ _ _ H1). reflexivity.
      + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
        * inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had Hr).
          intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
        * apply IH; [inversion HF; assumption|].
          intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
    - intros a arg IH srt H Hr Ho.
      destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 sconv].
      apply (ksort_att_intro _ _ _ _ (inr en')).
      + rewrite lk_att2. cbn in H1.
        rewrite (maps_to_lookup Att2d _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros k arg IH srt H Hr Ho.
      destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 sconv].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite lk_fk2. cbn in H1.
        rewrite (maps_to_lookup Fk2d _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt H _ Ho. apply hs_obj_inv in H. subst srt.
      cbn [sch_term_lift term_subst1 sconv].
      apply ksort_obj_intro. apply lkO_in. apply Ho. left. reflexivity.
  Qed.

  (* The translation of an argument list (the inline fix). *)
  Fixpoint trl (l : list tm1) : sum (list tm2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match tr x with
        | tr_err e => inr e
        | tr_ok r =>
            match trl l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Lemma tr_symG : forall f args,
    tr (t_sym f args) =
    match trl args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
  Proof.
    intros f args. cbn [map_trans_term].
    assert (E : forall l : list tm1,
      (fix trans_args (l0 : list tm1) {struct l0}
         : sum (list tm2) (trans_error Fk1 Att1) :=
         match l0 with
         | [] => inl []
         | x :: l' =>
             match tr x with
             | tr_err e => inr e
             | tr_ok r =>
                 match trans_args l' with
                 | inr e => inr e
                 | inl rs => inl (r :: rs)
                 end
             end
         end) l = trl l).
    { induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Lemma coreL : forall (u : tm1) s, ks1 S1L [] u = Some s ->
    exists u' s2, tr u = tr_ok u' /\ simg s = Some s2 /\ ks2 S2L [] u' = Some s2.
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun u => forall s, ks1 S1L [] u = Some s ->
        exists u' s2, tr u = tr_ok u' /\ simg s = Some s2 /\ ks2 S2L [] u' = Some s2)
      _ _ _ _ _ _ _).
    - intros x s H. cbn in H. discriminate.
    - intros f args HF s H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
      rewrite lk_sym1 in H1.
      destruct (assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_src M)))))
        as [[d cod]|] eqn:Ea; [|discriminate].
      injection H1 as <- <-.
      assert (A : exists us, trl args = inl us /\
                 Forall2 (fun u x => ks2 S2L [] u = Some x) us (map inl d)).
      { clear H Ea. revert d H2.
        induction HF as [|a0 l0 Ha _ IH]; intros d H2.
        - destruct d; inversion H2. exists []. split; constructor.
        - destruct d as [|ty d]; inversion H2; subst.
          destruct (Ha _ H3) as [u0 [s0 [Hu0 [Hs0 Hk0]]]].
          cbn in Hs0. injection Hs0 as <-.
          destruct (IH d H5) as [us [Hus Hf]].
          exists (u0 :: us). cbn [trl]. rewrite Hu0, Hus.
          split; [reflexivity | constructor; assumption]. }
      destruct A as [us [Hus Hf]].
      exists (t_sym f us), (inl cod). rewrite tr_symG, Hus.
      split; [reflexivity | split; [reflexivity|]].
      apply (ksort_sym_intro _ _ _ _ (map inl d)); [|exact Hf].
      rewrite lk_sym2. rewrite <- Hts, Ea. reflexivity.
    - intros a arg IH s H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      rewrite lk_att1 in H1.
      destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
        [|discriminate].
      injection H1 as <- <-.
      destruct (att_step (En1d := En1d) (Hwf := Hwf) a en ty Ea) as [img [Himg [Hin [Hen Hhs]]]].
      destruct (IH _ H2) as [r [s2 [Hr [Hs2 Hk]]]].
      cbn in Hs2. rewrite Hen in Hs2. injection Hs2 as <-.
      exists (term_subst1 Vd (ai_var img) r (sch_term_lift (ai_term img))), (inl ty).
      split; [cbn [map_trans_term]; rewrite Hr, Himg; reflexivity|].
      split; [reflexivity|].
      exact (subst_sortJ _ _ r _ _ Hhs Hk (fun p Hp => HA a img p Hin Hp)).
    - intros k arg IH s H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      rewrite lk_fk1 in H1.
      destruct (assoc_lookup Fk1d k (sch_fks (map_src M))) as [[a b]|] eqn:Ea;
        [|discriminate].
      injection H1 as <- <-.
      destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a b Ea)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      destruct (IH _ H2) as [u' [s2 [Hu [Hs2 Hk]]]].
      cbn in Hs2. rewrite Hsa in Hs2. injection Hs2 as <-.
      exists (apply_path path u'), (inr t2).
      split; [cbn [map_trans_term]; rewrite Hu, Hfk; reflexivity|].
      split; [cbn; rewrite Hb2; reflexivity|].
      destruct (pathA obj_test (dst_decls java_tys M) path (t_var fk_var) _ _ Hhs)
        as [e0 [Hv Hp]].
      destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
      injection E2 as <-.
      exact (pathB S2L (sch_fks (map_dst M)) HLJ2 path e0 t2 u' [] Hp Hk).
    - intros g s H. cbn [kb_sort] in H. rewrite lkX in H by discriminate.
      rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))) as [e|] eqn:E;
        [|discriminate].
      cbn in H. injection H as <-.
      assert (E' : assoc_lookup Gend g (inst_gens I) = Some e) by exact E.
      destruct (lk_gen_forall2 _ (map_en_img En1d M) _ _ Hg g e E')
        as [e' [E2 E3]].
      exists (t_gen g), (inr e'). split; [reflexivity|].
      split; [cbn; rewrite E3; reflexivity|].
      cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_gen.
      assert (E4 : assoc_lookup Gend g (col_gens (inst_collage J)) = Some e')
        by exact E2.
      rewrite E4. reflexivity.
    - intros sk s H. cbn [kb_sort] in H. rewrite lkX in H by discriminate.
      rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks (inst_collage I))) as [t|] eqn:E;
        [|discriminate].
      cbn in H. injection H as <-.
      exists (t_sk sk), (inl t). split; [reflexivity|]. split; [reflexivity|].
      cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_sk.
      assert (E4 : assoc_lookup Skd sk (col_sks (inst_collage J)) = Some t).
      { change (col_sks (inst_collage J)) with ([] ++ inst_sks J).
        rewrite Hsk. exact E. }
      rewrite E4. reflexivity.
    - intros o ty s H. apply ksort_obj_inv in H. apply lkO_out in H.
      destruct H as [E Hin]. injection E as Es. subst s.
      exists (t_obj o ty), (inl ty). split; [reflexivity|]. split; [reflexivity|].
      apply ksort_obj_intro. apply lkO_in. apply HL. exact Hin.
  Qed.
End Land.


Lemma pw_ty_gap_land_proof : Proofs.sigma_pointwise_types.pw_ty_gap_land.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset.
  destruct Hset as (Hws & _ & Hts & Hwf & _ & _ & Hiwf & Hsch & _ & _ & Hsgt).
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
    as (HJ & Hsk & Hg & _).
  cbv zeta. intros u [L1 [HF1 Hs]].
  set (J := sgt_out_pres o) in *.
  set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  set (L2 := L1 ++ col_objs (inst_collage I) ++ AO).
  assert (HL : forall p, In p (col_objs (inst_collage I)) \/ In p L1 -> In p L2).
  { intros p [Hp|Hp]; unfold L2; apply in_or_app; [right; apply in_or_app; left|left];
      exact Hp. }
  assert (HA : forall a img p, In (a, img) (map_atts M) ->
            In p (term_objs (ai_term img)) -> In p L2).
  { intros a img p H1 H2. unfold L2. apply in_or_app. right. apply in_or_app. right.
    unfold AO. apply in_flat_map. exists (a, img). split; assumption. }
  destruct (coreL (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
              (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
              (Skd := Skd) (Objd := Od)
              java_tys obj_test fk_var M I J Hwf Hts Hsch HJ Hsk Hg L1 L2 HL HA
              u (inl tau) Hs) as [u' [s2 [Htr [Hs2 Hk]]]].
  cbn in Hs2. injection Hs2 as <-.
  exists u'. split; [exact Htr|]. exists L2. split; [|exact Hk].
  assert (ETs : sch_ts (map_src M) = sch_ts (inst_sch J)) by (rewrite HJ; exact Hts).
  apply Forall_forall. intros p Hp. unfold L2 in Hp.
  apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
  - rewrite Forall_forall in HF1. apply (lok_ts java_tys obj_test (inst_sch I));
      [rewrite Hsch; exact ETs | exact (HF1 p Hp)].
  - apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
    + unfold col_objs in Hp. apply in_flat_map in Hp. destruct Hp as [e [He Hp]].
      cbn [inst_collage col_eqs sch_collage] in He.
      rewrite !in_app_iff in He. destruct He as [[He|He]|He];
        apply in_map_iff in He; destruct He as [q [<- Hq]].
      * cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_sch_lift in Hp.
        rewrite Hsch in Hq.
        destruct Hws as (_ & _ & _ & _ & _ & Heqw).
        destruct (Heqw q Hq) as [_ [s [Hl Hr]]].
        apply in_app_iff in Hp.
        assert (HP : objP obj_test (sch_decls java_tys (map_src M)) p)
          by (destruct Hp as [Hp|Hp];
              [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
              |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
        refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
          [reflexivity | cbn; rewrite ETs; reflexivity].
      * cbn [ts_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_ts_lift in Hp.
        rewrite Hsch in Hq.
        destruct Hws as ([_ Htw] & _).
        destruct (Htw q Hq) as [_ [_ [ty [Hl Hr]]]].
        apply in_app_iff in Hp.
        assert (HP : objP obj_test (ts_decls java_tys (ts_sig (sch_ts (map_src M)))) p)
          by (destruct Hp as [Hp|Hp];
              [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
              |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
        refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
          [reflexivity | cbn; rewrite ETs; reflexivity].
      * cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Hp.
        destruct Hiwf as (_ & _ & _ & _ & Hiq).
        destruct (Hiq q Hq) as [s [Hl Hr]].
        apply in_app_iff in Hp.
        assert (HP : objP obj_test (ic_decls java_tys I) p)
          by (destruct Hp as [Hp|Hp];
              [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
              |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
        refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
          [reflexivity | cbn; rewrite Hsch, ETs; reflexivity].
    + unfold AO in Hp. apply in_flat_map in Hp. destruct Hp as [[a img] [Hq Hp]].
      cbn [snd] in Hp.
      destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
      destruct (W6 a img Hq) as [en' [ty' [_ [_ H3]]]].
      assert (HP : objP obj_test (dst_decls java_tys M) p)
        by exact (hs_objs obj_test _ _ _ _ _ H3 p Hp).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | cbn; rewrite HJ; reflexivity].
Qed.

Print Assumptions pw_ty_gap_land_proof.
