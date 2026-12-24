(* Helper for sub-step sbc2_input_stage (piece sigma-by-chase):
   transporting has_sort along an injective renaming of entities, foreign
   keys and attributes (sbc_term_map); external values of renamed and
   substituted terms; reading a lifted source term back (sbc2_back) and
   substituting its generators by themselves (sbc2_gsub). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate
  Spec.sigma_by_chase.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_sub_sig_inst_check.
From CqlCoq Require Spec.base_collage.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---- maps_to through maps and appends ---- *)

Lemma sbit_maps_v {K X X' : Type} (fx : X -> X') (l : list (K * X)) k v :
  maps_to l k v -> maps_to (map (fun p => (fst p, fx (snd p))) l) k (fx v).
Proof.
  intros (l1 & l2 & -> & Hn).
  exists (map (fun p => (fst p, fx (snd p))) l1), (map (fun p => (fst p, fx (snd p))) l2).
  split; [rewrite map_app; reflexivity|].
  intros w Hw. apply in_map_iff in Hw. destruct Hw as ([a b] & E & Ha). cbn in E.
  injection E as E1 E2. subst a. exact (Hn b Ha).
Qed.

Lemma sbit_maps_map {K X K' X' : Type} (fk : K -> K') (fx : X -> X') (l : list (K * X)) k v :
  (forall a b, fk a = fk b -> a = b) ->
  maps_to l k v -> maps_to (map (fun p => (fk (fst p), fx (snd p))) l) (fk k) (fx v).
Proof.
  intros Hi (l1 & l2 & -> & Hn).
  exists (map (fun p => (fk (fst p), fx (snd p))) l1), (map (fun p => (fk (fst p), fx (snd p))) l2).
  split; [rewrite map_app; reflexivity|].
  intros w Hw. apply in_map_iff in Hw. destruct Hw as ([a b] & E & Ha). cbn in E.
  injection E as E1 E2. apply Hi in E1. subst a. exact (Hn b Ha).
Qed.

Lemma sbit_maps_prefix {K X : Type} (l0 l : list (K * X)) k v :
  no_key l0 k -> maps_to l k v -> maps_to (l0 ++ l) k v.
Proof.
  intros H0 (l1 & l2 & -> & Hn). exists (l0 ++ l1), l2.
  split; [rewrite <- app_assoc; reflexivity|].
  intros w Hw. apply in_app_iff in Hw. destruct Hw as [Hw|Hw]; [exact (H0 w Hw)|exact (Hn w Hw)].
Qed.

Lemma sbit_maps_suffix {K X : Type} (l l' : list (K * X)) k v :
  maps_to l k v -> maps_to (l ++ l') k v.
Proof.
  intros (l1 & l2 & -> & Hn). exists l1, (l2 ++ l').
  split; [rewrite <- app_assoc; reflexivity|exact Hn].
Qed.

(* ---- transport of has_sort ---- *)

Section Transport.
  Context {V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D1 : term_decls Ty En1 Sym Fk1 Att1 Gen Sk Cls.
  Variable D2 : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variables (fe : En1 -> En) (ff : Fk1 -> Fk) (fa : Att1 -> Att).
  Hypothesis Hsym : forall f d, maps_to (sig_syms (td_sig D1)) f d ->
    maps_to (sig_syms (td_sig D2)) f d.
  Hypothesis Hjava : forall ty c, maps_to (td_java_tys D1) ty c ->
    maps_to (td_java_tys D2) ty c.
  Hypothesis Hsorts : forall ty, sig_has_sort (td_sig D1) ty -> sig_has_sort (td_sig D2) ty.
  Hypothesis Hens : forall e, In e (td_ens D1) -> In (fe e) (td_ens D2).
  Hypothesis Hatts : forall a e ty, maps_to (td_atts D1) a (e, ty) ->
    maps_to (td_atts D2) (fa a) (fe e, ty).
  Hypothesis Hfks : forall k e1 e2, maps_to (td_fks D1) k (e1, e2) ->
    maps_to (td_fks D2) (ff k) (fe e1, fe e2).
  Hypothesis Hgens : forall g e, maps_to (td_gens D1) g e -> maps_to (td_gens D2) g (fe e).
  Hypothesis Hsks : forall s ty, maps_to (td_sks D1) s ty -> maps_to (td_sks D2) s ty.

  Definition sbit_sort (s : sort Ty En1) : sort Ty En :=
    match s with s_ty t => s_ty t | s_en e => s_en (fe e) end.

  Lemma sbit_decl s : sort_declared D1 s -> sort_declared D2 (sbit_sort s).
  Proof. destruct s; cbn; [apply Hsorts|apply Hens]. Qed.

  Lemma sbit_sort_tr (ct : list (V * Ty)) (ce : list (V * En1)) :
    forall (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) s,
      has_sort obj_test D1 ct ce t s ->
      has_sort obj_test D2 ct (map (fun p => (fst p, fe (snd p))) ce)
        (sbc_term_map ff fa t) (sbit_sort s).
  Proof.
    intro t.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall s, has_sort obj_test D1 ct ce t s ->
        has_sort obj_test D2 ct (map (fun p => (fst p, fe (snd p))) ce)
          (sbc_term_map ff fa t) (sbit_sort s)) _ _ _ _ _ _ _ t); clear t.
    - intros y s H. inversion H; subst; cbn [sbc_term_map sbit_sort].
      + match goal with
        | Hm : maps_to ct _ _, Hn : no_key ce _, Hd : sort_declared _ _ |- _ =>
          apply hs_var_ty; [exact Hm| |exact (sbit_decl _ Hd)];
          intros v Hv; apply in_map_iff in Hv; destruct Hv as ([a b] & E & Hab);
          cbn in E; injection E as E1 E2; subst a; exact (Hn b Hab)
        end.
      + match goal with
        | Hm : maps_to ce _ _, Hn : no_key ct _, Hd : sort_declared _ _ |- _ =>
          apply hs_var_en; [exact (sbit_maps_v fe _ _ _ Hm)|exact Hn
                           |exact (sbit_decl _ Hd)]
        end.
    - intros f args HF s H.
      destruct (inv_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hm & Hf & Hd).
      cbn [sbc_term_map sbit_sort].
      eapply hs_sym with (dom := dom) (cod := cod).
      + apply Hsym. exact Hm.
      + clear Hm Hd H. revert dom Hf. induction args as [|a args IH]; intros dom Hf.
        * inversion Hf; subst. constructor.
        * inversion Hf as [|? d ? dl Ha Hrest]; subst.
          inversion HF as [|? ? Ha' HF']; subst.
          cbn [map]. constructor.
          -- exact (Ha' _ Ha).
          -- exact (IH HF' _ Hrest).
      + exact (sbit_decl (s_ty cod) Hd).
    - intros a arg IH s H.
      destruct (inv_att _ _ _ _ _ _ _ H) as (en & ty & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbit_sort].
      eapply hs_att with (en := fe en) (ty := ty).
      + apply Hatts. exact Hm.
      + exact (IH _ Ha).
      + exact (sbit_decl (s_ty ty) Hd).
    - intros k arg IH s H.
      destruct (inv_fk _ _ _ _ _ _ _ H) as (e1 & e2 & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbit_sort].
      eapply hs_fk with (en1 := fe e1) (en2 := fe e2).
      + apply Hfks. exact Hm.
      + exact (IH _ Ha).
      + exact (sbit_decl (s_en e2) Hd).
    - intros g s H.
      destruct (inv_gen _ _ _ _ _ _ H) as (en & -> & Hm & Hd).
      cbn [sbc_term_map sbit_sort].
      apply hs_gen; [apply Hgens; exact Hm|exact (sbit_decl (s_en en) Hd)].
    - intros k s H.
      destruct (inv_sk _ _ _ _ _ _ H) as (ty & -> & Hm & Hd).
      cbn [sbc_term_map sbit_sort].
      apply hs_sk; [apply Hsks; exact Hm|exact (sbit_decl (s_ty ty) Hd)].
    - intros o ty s H.
      destruct (inv_obj _ _ _ _ _ _ _ H) as (-> & c & Hm & Ho & Hd).
      cbn [sbc_term_map sbit_sort].
      eapply hs_obj with (c := c).
      + apply Hjava. exact Hm.
      + exact Ho.
      + exact (sbit_decl (s_ty ty) Hd).
  Qed.
End Transport.

(* ---- external values ---- *)

Lemma sbit_objs_map {V Ty Sym FkA AttA FkB AttB Gen Sk Obj : Type}
    (ff : FkA -> FkB) (fa : AttA -> AttB) (t : term V Ty Sym FkA AttA Gen Sk Obj) :
  Spec.base_collage.term_objs (sbc_term_map ff fa t) = Spec.base_collage.term_objs t.
Proof.
  refine (term_induction_proof V Ty Sym FkA AttA Gen Sk Obj
    (fun t => Spec.base_collage.term_objs (sbc_term_map ff fa t)
              = Spec.base_collage.term_objs t) _ _ _ _ _ _ _ t); clear t.
  - reflexivity.
  - intros f args IH. simpl. induction IH as [|a l Ha _ IH']; [reflexivity|].
    simpl. rewrite Ha. f_equal. exact IH'.
  - intros a arg IH. simpl. exact IH.
  - intros k arg IH. simpl. exact IH.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma sbit_objs_subst {V Ty Sym Fk Att Gen Sk Obj : Type} (Vd : EqDec V) x
    (u t : term V Ty Sym Fk Att Gen Sk Obj) p :
  In p (Spec.base_collage.term_objs (term_subst1 Vd x u t)) ->
  In p (Spec.base_collage.term_objs u) \/ In p (Spec.base_collage.term_objs t).
Proof.
  revert t.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    (fun t => In p (Spec.base_collage.term_objs (term_subst1 Vd x u t)) ->
       In p (Spec.base_collage.term_objs u) \/ In p (Spec.base_collage.term_objs t))
    _ _ _ _ _ _ _).
  - intros y H. cbn in H. destruct (Vd x y); [left; exact H|destruct H].
  - intros f args IH H. cbn [term_subst1 Spec.base_collage.term_objs] in H |- *.
    apply in_flat_map in H. destruct H as (a' & Ha' & Hp).
    apply in_map_iff in Ha'. destruct Ha' as (a & <- & Ha).
    rewrite Forall_forall in IH. destruct (IH a Ha Hp) as [H|H]; [left; exact H|].
    right. apply in_flat_map. exists a. split; assumption.
  - intros a arg IH H. exact (IH H).
  - intros k arg IH H. exact (IH H).
  - intros g H. destruct H.
  - intros s H. destruct H.
  - intros o ty H. right. exact H.
Qed.

Lemma sbit_objs_path {V Ty Sym Fk Att Gen Sk Obj : Type} (path : list Fk) :
  forall t : term V Ty Sym Fk Att Gen Sk Obj,
    Spec.base_collage.term_objs (apply_path path t) = Spec.base_collage.term_objs t.
Proof.
  unfold apply_path. induction path as [|k p IH]; intro t; [reflexivity|].
  cbn [fold_left]. rewrite IH. reflexivity.
Qed.

Lemma sbit_objs_lift {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) :
  Spec.base_collage.term_objs (sch_term_lift (Gen := Gen) (Sk := Sk) t)
  = Spec.base_collage.term_objs t.
Proof.
  refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
    (fun t => Spec.base_collage.term_objs (sch_term_lift (Gen := Gen) (Sk := Sk) t)
              = Spec.base_collage.term_objs t) _ _ _ _ _ _ _ t); clear t.
  - reflexivity.
  - intros f args IH. simpl. induction IH as [|a l Ha _ IH']; [reflexivity|].
    simpl. rewrite Ha. f_equal. exact IH'.
  - intros a arg IH. simpl. exact IH.
  - intros k arg IH. simpl. exact IH.
  - intros [].
  - intros [].
  - reflexivity.
Qed.

(* ---- reading a lifted source term back ---- *)

Section Back.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec : EqDec V.
  Variable Fk1_eq_dec : EqDec Fk1.
  Variable Att1_eq_dec : EqDec Att1.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma sbit_back (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    forall t', map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t' ->
    sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M
      (fun g => Some (t_gen g)) (fun s => Some (t_sk s))
      (sbc_term_map (@sbcf_src En1 Fk1 Fk2) (@inl Att1 Att2) t) = Some t'.
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall t', map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t' ->
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M
          (fun g => Some (t_gen g)) (fun s => Some (t_sk s))
          (sbc_term_map (@sbcf_src En1 Fk1 Fk2) (@inl Att1 Att2) t) = Some t')
      _ _ _ _ _ _ _ t); clear t.
    - intros y t' H. cbn in H. injection H as <-. reflexivity.
    - intros f args IH t' H. cbn [map_trans_term] in H.
      match goal with
      | H : (match ?c with | inr _ => _ | inl _ => _ end) = _ |- _ =>
          destruct c as [rs|e] eqn:E; [|discriminate]
      end.
      injection H as <-.
      cbn [sbc_term_map sbc2_back].
      match goal with
      | |- option_map _ (?G ?L) = _ =>
          enough (Hg : G L = Some rs) by (rewrite Hg; reflexivity)
      end.
      revert rs E. induction IH as [|a l Ha _ IH']; intros rs E.
      + cbn in E. injection E as <-. reflexivity.
      + cbn in E.
        destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [r|e] eqn:Ea;
          [|discriminate].
        match goal with
        | E : (match ?c with | inr _ => _ | inl _ => _ end) = _ |- _ =>
            destruct c as [rs'|e] eqn:E'; [|discriminate]
        end.
        injection E as <-.
        cbn [map]. cbn.
        rewrite (Ha r eq_refl), (IH' rs' eq_refl). reflexivity.
    - intros a arg IH t' H. cbn [map_trans_term] in H.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e] eqn:Ea;
        [|discriminate].
      destruct (map_att_img Att1_eq_dec M a) as [i|] eqn:Ei; [|discriminate].
      injection H as <-. cbn [sbc_term_map sbc2_back].
      rewrite (IH r eq_refl), Ei. reflexivity.
    - intros k arg IH t' H. cbn [map_trans_term] in H.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e] eqn:Ea;
        [|discriminate].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Ei; [|discriminate].
      injection H as <-. cbn [sbc_term_map sbc2_back].
      rewrite (IH r eq_refl), Ei. reflexivity.
    - intros g t' H. cbn in H. injection H as <-. reflexivity.
    - intros s t' H. cbn in H. injection H as <-. reflexivity.
    - intros o ty t' H. cbn in H. injection H as <-. reflexivity.
  Qed.
End Back.

(* ---- generators and nulls substituted by themselves ---- *)

Section Gsub.
  Context {V Ty Sym En Fk Att FkB AttB Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variables (ff : Fk -> FkB) (fa : Att -> AttB).
  Variable gi : Gen -> option (term V Ty Sym FkB AttB Gen Sk Obj).
  Variable si : Sk -> option (term V Ty Sym FkB AttB Gen Sk Obj).
  Hypothesis Hgi : forall g e, maps_to (td_gens D) g e -> gi g = Some (t_gen g).
  Hypothesis Hsi : forall s ty, maps_to (td_sks D) s ty -> si s = Some (t_sk s).

  Lemma sbit_gsub ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) :
    forall s, has_sort obj_test D ct ce t s ->
    sbc2_gsub gi si (sbc_term_map ff fa t) = Some (sbc_term_map ff fa t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test D ct ce t s ->
        sbc2_gsub gi si (sbc_term_map ff fa t) = Some (sbc_term_map ff fa t))
      _ _ _ _ _ _ _ t); clear t.
    - intros y s H. reflexivity.
    - intros f args IH s H.
      destruct (inv_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hm & Hf & Hd).
      cbn [sbc_term_map sbc2_gsub].
      match goal with
      | |- option_map _ (?G ?L) = _ =>
          enough (Hg : G L = Some L) by (rewrite Hg; reflexivity)
      end.
      clear Hm Hd H. revert dom Hf. induction IH as [|a l Ha _ IH']; intros dom Hf.
      + reflexivity.
      + inversion Hf as [|? d ? dl Ha1 Hrest]; subst.
        cbn [map]. cbn.
        rewrite (Ha _ Ha1), (IH' _ Hrest). reflexivity.
    - intros a arg IH s H.
      destruct (inv_att _ _ _ _ _ _ _ H) as (en & ty & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbc2_gsub]. rewrite (IH _ Ha). reflexivity.
    - intros k arg IH s H.
      destruct (inv_fk _ _ _ _ _ _ _ H) as (e1 & e2 & -> & Hm & Ha & Hd).
      cbn [sbc_term_map sbc2_gsub]. rewrite (IH _ Ha). reflexivity.
    - intros g s H.
      destruct (inv_gen _ _ _ _ _ _ H) as (en & -> & Hm & Hd).
      cbn [sbc_term_map sbc2_gsub]. exact (Hgi _ _ Hm).
    - intros k s H.
      destruct (inv_sk _ _ _ _ _ _ H) as (ty & -> & Hm & Hd).
      cbn [sbc_term_map sbc2_gsub]. exact (Hsi _ _ Hm).
    - intros o ty s H. reflexivity.
  Qed.
End Gsub.
