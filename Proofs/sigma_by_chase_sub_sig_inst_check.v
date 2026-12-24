(* Proof of the leaf sbc2_sig_inst_check (Proofs/sigma_by_chase_iface2.v):
   Sigma's presentation passes the instance check.
   Route: inst_check = inst_ok iff inst_wf; sigma_pres gives J with the
   shape of sigma_pres_ok_iff; map_check gives map_wf; translation keeps
   sorts (trans_sort), by induction on the term, with a substitution
   lemma for attribute and foreign-key images. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate
  Spec.base_instance Spec.base_mapping_check Spec.sigma_pres Spec.sigma_tables
  Spec.base_diverge_guard Spec.base_decide.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_mapping_check Proofs.base_instance_check Proofs.sigma_pres
  Proofs.sigma_by_chase_step_sig_pres Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_instance_check Spec.base_schema_check
  Spec.base_mapping_check.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- inversions of has_sort ---- *)
Section Inv.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variables (ct : list (V * Ty)) (ce : list (V * En)).
  Local Notation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma inv_sym f (args : list tm) srt :
    has_sort obj_test D ct ce (t_sym f args) srt ->
    exists dom cod, srt = s_ty cod /\ maps_to (sig_syms (td_sig D)) f (dom, cod)
      /\ Forall2 (fun u d => has_sort obj_test D ct ce u (s_ty d)) args dom
      /\ sort_declared D (s_ty cod).
  Proof. intro H. inversion H; subst. eauto 8. Qed.

  Lemma inv_att a (arg : tm) srt :
    has_sort obj_test D ct ce (t_att a arg) srt ->
    exists en ty, srt = s_ty ty /\ maps_to (td_atts D) a (en, ty)
      /\ has_sort obj_test D ct ce arg (s_en en) /\ sort_declared D (s_ty ty).
  Proof. intro H. inversion H; subst. eauto 8. Qed.

  Lemma inv_fk k (arg : tm) srt :
    has_sort obj_test D ct ce (t_fk k arg) srt ->
    exists en1 en2, srt = s_en en2 /\ maps_to (td_fks D) k (en1, en2)
      /\ has_sort obj_test D ct ce arg (s_en en1) /\ sort_declared D (s_en en2).
  Proof. intro H. inversion H; subst. eauto 8. Qed.

  Lemma inv_gen g srt :
    has_sort obj_test D ct ce (t_gen g : tm) srt ->
    exists en, srt = s_en en /\ maps_to (td_gens D) g en /\ sort_declared D (s_en en).
  Proof. intro H. inversion H; subst. eauto 8. Qed.

  Lemma inv_sk s srt :
    has_sort obj_test D ct ce (t_sk s : tm) srt ->
    exists ty, srt = s_ty ty /\ maps_to (td_sks D) s ty /\ sort_declared D (s_ty ty).
  Proof. intro H. inversion H; subst. eauto 8. Qed.

  Lemma inv_obj o ty srt :
    has_sort obj_test D ct ce (t_obj o ty : tm) srt ->
    srt = s_ty ty /\ exists c, maps_to (td_java_tys D) ty c /\ obj_test c o = obj_ok
      /\ sort_declared D (s_ty ty).
  Proof. intro H. inversion H; subst. eauto 8. Qed.
End Inv.

(* ---- substitution ---- *)
Section Subst.
  Context {V Ty En Sym Fk Att Obj Cls Gen Sk : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D1 : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.
  Variable D2 : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Hypothesis E_sig : td_sig D1 = td_sig D2.
  Hypothesis E_java : td_java_tys D1 = td_java_tys D2.
  Hypothesis E_ens : td_ens D1 = td_ens D2.
  Hypothesis E_atts : td_atts D1 = td_atts D2.
  Hypothesis E_fks : td_fks D1 = td_fks D2.

  Lemma decl_sh s : sort_declared D1 s -> sort_declared D2 s.
  Proof. destruct s; cbn; rewrite ?E_sig, ?E_ens; exact (fun h => h). Qed.

  Lemma subst_ok x en (r : term V Ty Sym Fk Att Gen Sk Obj) :
    has_sort obj_test D2 [] [] r (s_en en) ->
    forall (u : term V Ty Sym Fk Att Empty_set Empty_set Obj) srt,
      has_sort obj_test D1 [] [(x, en)] u srt ->
      has_sort obj_test D2 [] [] (term_subst1 Vd x r (sch_term_lift u)) srt.
  Proof.
    intros Hr.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun u => forall srt, has_sort obj_test D1 [] [(x, en)] u srt ->
         has_sort obj_test D2 [] [] (term_subst1 Vd x r (sch_term_lift u)) srt)
      _ _ _ _ _ _ _).
    - intros y srt H. inversion H; subst.
      + match goal with Hm : maps_to [] _ _ |- _ => apply maps_to_in in Hm; destruct Hm end.
      + match goal with Hm : maps_to [(_, _)] _ _ |- _ =>
          apply maps_to_in in Hm; destruct Hm as [E|[]]; injection E as <- <- end.
        cbn. destruct (Vd _ _) as [_|C]; [exact Hr | exfalso; apply C; reflexivity].
    - intros f args HF srt H.
      destruct (inv_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hm & Hf & Hd).
      cbn [sch_term_lift term_subst1].
      eapply hs_sym with (dom := dom) (cod := cod).
      + rewrite <- E_sig. exact Hm.
      + clear Hm Hd H. revert dom Hf. induction args as [|a args IH]; intros dom Hf.
        * inversion Hf; subst. constructor.
        * inversion Hf as [|? d ? dl Ha Hrest]; subst. inversion HF as [|? ? Ha' HF']; subst.
          cbn [map]. constructor.
          -- exact (Ha' _ Ha).
          -- exact (IH HF' _ Hrest).
      + apply decl_sh. exact Hd.
    - intros a arg IH srt H.
      destruct (inv_att _ _ _ _ _ _ _ H) as (en' & ty & -> & Hm & Ha & Hd).
      cbn [sch_term_lift term_subst1].
      eapply hs_att with (en := en') (ty := ty).
      + rewrite <- E_atts. exact Hm.
      + exact (IH _ Ha).
      + apply decl_sh. exact Hd.
    - intros k arg IH srt H.
      destruct (inv_fk _ _ _ _ _ _ _ H) as (e1 & e2 & -> & Hm & Ha & Hd).
      cbn [sch_term_lift term_subst1].
      eapply hs_fk with (en1 := e1) (en2 := e2).
      + rewrite <- E_fks. exact Hm.
      + exact (IH _ Ha).
      + apply decl_sh. exact Hd.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt H.
      destruct (inv_obj _ _ _ _ _ _ _ H) as (-> & c & Hm & Ho & Hd).
      cbn [sch_term_lift term_subst1].
      eapply hs_obj with (c := c).
      + rewrite <- E_java. exact Hm.
      + exact Ho.
      + apply decl_sh. exact Hd.
  Qed.
End Subst.

(* ---- paths ---- *)
Section Path.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.

  Lemma path_subst (v : V) (r : term V Ty Sym Fk Att Gen Sk Obj) :
    forall (path : list Fk) (a : term V Ty Sym Fk Att Empty_set Empty_set Obj),
      term_subst1 Vd v r (sch_term_lift (fk_path_term path a))
      = apply_path path (term_subst1 Vd v r (sch_term_lift a)).
  Proof.
    induction path as [|k p IH]; intro a.
    - reflexivity.
    - cbn [fk_path_term apply_path fold_left].
      rewrite IH. reflexivity.
  Qed.
End Path.

Section ListFacts.
  Context {A B : Type} (R : A -> B -> Prop).
  Lemma fa2_l l1 l2 : Forall2 R l1 l2 -> forall p, In p l1 -> exists p', In p' l2 /\ R p p'.
  Proof.
    intro H. induction H as [|a b l1 l2 Hab _ IH]; intros p Hp.
    - destruct Hp.
    - destruct Hp as [<-|Hp].
      + exists b. split; [left; reflexivity | exact Hab].
      + destruct (IH p Hp) as (p' & Hp' & Hr). exists p'. split; [right; exact Hp' | exact Hr].
  Qed.
  Lemma fa2_r l1 l2 : Forall2 R l1 l2 -> forall p', In p' l2 -> exists p, In p l1 /\ R p p'.
  Proof.
    intro H. induction H as [|a b l1 l2 Hab _ IH]; intros p Hp.
    - destruct Hp.
    - destruct Hp as [<-|Hp].
      + exists a. split; [left; reflexivity | exact Hab].
      + destruct (IH p Hp) as (p' & Hp' & Hr). exists p'. split; [right; exact Hp' | exact Hr].
  Qed.
End ListFacts.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Variable Vd : EqDec V.
  Variable En1d : EqDec En1.
  Variable Fk1d : EqDec Fk1.
  Variable Att1d : EqDec Att1.
  Variable Gend : EqDec Gen.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Hypothesis Hwf : map_wf java_tys obj_test fk_var M.
  Hypothesis HI : inst_sch I = map_src M.
  Hypothesis HJ : inst_sch J = map_dst M.
  Hypothesis Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Hypothesis HkI : keys_agree (inst_gens I).
  Hypothesis HG : Forall2
    (fun (p : Gen * En1) (p' : Gen * En2) =>
       fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
    (inst_gens I) (inst_gens J).
  Hypothesis Hsk : inst_sks J = inst_sks I.

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation tmJ := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Notation DI := (Spec.base_instance_check.ic_decls java_tys I).
  Local Notation DJ := (Spec.base_instance_check.ic_decls java_tys J).

  Definition simg (s : sort Ty En1) : option (sort Ty En2) :=
    match s with
    | s_ty t => Some (s_ty t)
    | s_en e => match map_en_img En1d M e with
                | Some e' => Some (s_en e')
                | None => None
                end
    end.

  Lemma Hkg : keys_agree (inst_gens J).
  Proof.
    intros g e1 e2 H1 H2.
    destruct (fa2_r _ _ _ HG _ H2) as ([g2 a2] & I2 & Ef2 & F2).
    destruct (fa2_r _ _ _ HG _ H1) as ([g1 a1] & I1 & Ef1 & F1).
    cbn in Ef1, Ef2, F1, F2. subst g1 g2.
    assert (a1 = a2) by exact (HkI _ _ _ I1 I2). subst a2.
    rewrite F1 in F2. congruence.
  Qed.

  Lemma img_in_ens e e' : map_en_img En1d M e = Some e' -> In e' (sch_ens (map_dst M)).
  Proof.
    intro H. apply (lk_some En1d) in H. apply maps_to_in in H.
    destruct Hwf as (_ & _ & _ & W4 & _). exact (proj1 (W4 _ _ H)).
  Qed.

  Lemma Dsig : td_sig DI = td_sig DJ.
  Proof. cbn. rewrite HI, HJ. f_equal. exact Hts. Qed.

  Lemma decl_ty ty : sort_declared DI (s_ty ty) -> sort_declared DJ (s_ty ty).
  Proof. cbn. rewrite HI, HJ, Hts. exact (fun h => h). Qed.

  Lemma Dd_sig : td_sig (dst_decls java_tys M) = td_sig DJ.
  Proof. cbn. rewrite HJ. reflexivity. Qed.
  Lemma Dd_java : td_java_tys (dst_decls java_tys M) = td_java_tys DJ.
  Proof. cbn. reflexivity. Qed.
  Lemma Dd_ens : td_ens (dst_decls java_tys M) = td_ens DJ.
  Proof. cbn. rewrite HJ. reflexivity. Qed.
  Lemma Dd_atts : td_atts (dst_decls java_tys M) = td_atts DJ.
  Proof. cbn. rewrite HJ. reflexivity. Qed.
  Lemma Dd_fks : td_fks (dst_decls java_tys M) = td_fks DJ.
  Proof. cbn. rewrite HJ. reflexivity. Qed.

  Definition TS (t : tmI) : Prop :=
    forall s, has_sort obj_test DI [] [] t s ->
    forall t', map_trans_term Vd Fk1d Att1d M t = tr_ok t' ->
    exists s', simg s = Some s' /\ has_sort obj_test DJ [] [] t' s'.

  Lemma ta_ok : forall (args : list tmI) (dom : list Ty) (rs : list tmJ),
    Forall TS args ->
    Forall2 (fun u d => has_sort obj_test DI [] [] u (s_ty d)) args dom ->
    (fix ta (l : list tmI) : sum (list tmJ) (trans_error Fk1 Att1) :=
       match l with
       | [] => inl []
       | x :: l' =>
           match map_trans_term Vd Fk1d Att1d M x with
           | tr_err e => inr e
           | tr_ok r => match ta l' with
                        | inr e => inr e
                        | inl rs => inl (r :: rs)
                        end
           end
       end) args = inl rs ->
    Forall2 (fun u d => has_sort obj_test DJ [] [] u (s_ty d)) rs dom.
  Proof.
    induction args as [|a args IH]; intros dom rs HF Hf E.
    - inversion Hf; subst. cbn in E. injection E as <-. constructor.
    - inversion Hf as [|? d ? dom' Ha Hrest]; subst.
      inversion HF as [|? ? Ta HF']; subst.
      cbn in E.
      destruct (map_trans_term Vd Fk1d Att1d M a) as [r|e] eqn:Er; [|discriminate].
      match goal with
      | E : (match ?c with | inr _ => _ | inl _ => _ end) = _ |- _ =>
          destruct c as [rs'|e] eqn:Er'; [|discriminate]
      end.
      injection E as <-.
      destruct (Ta _ Ha r Er) as (s' & Hs' & Hr). cbn in Hs'. injection Hs' as <-.
      constructor.
      + exact Hr.
      + exact (IH _ _ HF' Hrest eq_refl).
  Qed.

  Lemma trans_sort : forall t : tmI, TS t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj TS _ _ _ _ _ _ _).
    - intros y s H. inversion H; subst;
      match goal with Hm : maps_to [] _ _ |- _ => apply maps_to_in in Hm; destruct Hm end.
    - intros f args HF s H t' Htr.
      destruct (inv_sym _ _ _ _ _ _ _ H) as (dom & cod & -> & Hm & Hf & Hd).
      cbn [map_trans_term] in Htr.
      match goal with
      | Htr : (match ?c with | inr _ => _ | inl _ => _ end) = _ |- _ =>
          destruct c as [rs|e] eqn:E; [|discriminate]
      end.
      injection Htr as <-.
      exists (s_ty cod). split; [reflexivity|].
      eapply hs_sym with (dom := dom) (cod := cod).
      + rewrite <- Dsig. exact Hm.
      + exact (ta_ok _ _ _ HF Hf E).
      + exact (decl_ty _ Hd).
    - intros a arg IH s H t' Htr.
      destruct (inv_att _ _ _ _ _ _ _ H) as (en & ty & -> & Hm & Ha & Hd).
      cbn [map_trans_term] in Htr.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Er; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ei; [|discriminate].
      injection Htr as <-.
      destruct (IH _ Ha r Er) as (s' & Hs' & Hr).
      cbn [simg] in Hs'.
      destruct (map_en_img En1d M en) as [e'|] eqn:Ee; [|discriminate].
      injection Hs' as <-.
      assert (Hin : In (a, img) (map_atts M))
        by (apply maps_to_in; apply (lk_some Att1d); exact Ei).
      destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
      destruct (W6 a img Hin) as (en0 & ty0 & Hm0 & Hm1 & Hh).
      cbn in Hm. rewrite HI in Hm.
      pose proof (maps_to_fun _ _ _ _ Hm0 Hm) as E1. injection E1 as <- <-.
      pose proof (maps_to_fun _ _ _ _ Hm1 (lk_some En1d _ _ _ Ee)) as E2.
      unfold att_img_has_sort in Hh. rewrite E2 in Hh.
      exists (s_ty ty0). split; [reflexivity|].
      exact (subst_ok Vd obj_test (dst_decls java_tys M) DJ Dd_sig Dd_java Dd_ens
               Dd_atts Dd_fks (ai_var img) e' r Hr _ _ Hh).
    - intros k arg IH s H t' Htr.
      destruct (inv_fk _ _ _ _ _ _ _ H) as (en1 & en2 & -> & Hm & Ha & Hd).
      cbn [map_trans_term] in Htr.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Er; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st path]|] eqn:Ek; [|discriminate].
      injection Htr as <-.
      destruct (IH _ Ha r Er) as (s' & Hs' & Hr).
      cbn [simg] in Hs'.
      destruct (map_en_img En1d M en1) as [e1'|] eqn:Ee; [|discriminate].
      injection Hs' as <-.
      assert (Hin : In (k, (st, path)) (map_fks M))
        by (apply maps_to_in; apply (lk_some Fk1d); exact Ek).
      destruct Hwf as (_ & _ & _ & _ & W5 & _).
      destruct (W5 k st path Hin) as (s1 & t1 & t2 & Hm0 & Hm1 & Hm2 & Hh).
      cbn in Hm. rewrite HI in Hm.
      pose proof (maps_to_fun _ _ _ _ Hm0 Hm) as E1. injection E1 as Ea Eb.
      subst s1 t1.
      pose proof (maps_to_fun _ _ _ _ Hm1 (lk_some En1d _ _ _ Ee)) as E2.
      subst st.
      assert (Hl : map_en_img En1d M en2 = Some t2)
        by exact (maps_to_lookup En1d _ _ _ Hm2).
      exists (s_en t2). split; [cbn [simg]; rewrite Hl; reflexivity|].
      unfold fk_img_has_sort in Hh.
      pose proof (subst_ok Vd obj_test (dst_decls java_tys M) DJ Dd_sig Dd_java Dd_ens
               Dd_atts Dd_fks fk_var e1' r Hr _ _ Hh) as Hs.
      rewrite path_subst in Hs. cbn [sch_term_lift term_subst1] in Hs.
      destruct (Vd fk_var fk_var) as [_|C]; [|exfalso; apply C; reflexivity].
      exact Hs.
    - intros g s H t' Htr.
      destruct (inv_gen _ _ _ _ _ _ H) as (en & -> & Hm & Hd).
      cbn in Htr. injection Htr as <-.
      cbn in Hm.
      destruct (fa2_l _ _ _ HG _ (maps_to_in _ _ _ Hm)) as ([g' e'] & Hin & Hf1 & Hf2).
      cbn in Hf1, Hf2. subst g'.
      exists (s_en e'). split; [cbn [simg]; rewrite Hf2; reflexivity|].
      eapply hs_gen with (en := e').
      + cbn. exact (proj2 (maps_to_iff_in_proof _ _ Gend _ _ _ Hkg) Hin).
      + cbn. rewrite HJ. exact (img_in_ens _ _ Hf2).
    - intros k s H t' Htr.
      destruct (inv_sk _ _ _ _ _ _ H) as (ty & -> & Hm & Hd).
      cbn in Htr. injection Htr as <-.
      exists (s_ty ty). split; [reflexivity|].
      eapply hs_sk with (ty := ty).
      + cbn. rewrite Hsk. exact Hm.
      + exact (decl_ty _ Hd).
    - intros o ty s H t' Htr.
      destruct (inv_obj _ _ _ _ _ _ _ H) as (-> & c & Hm & Ho & Hd).
      cbn in Htr. injection Htr as <-.
      exists (s_ty ty). split; [reflexivity|].
      eapply hs_obj with (c := c).
      + exact Hm.
      + exact Ho.
      + exact (decl_ty _ Hd).
  Qed.

  Hypothesis HE : Forall2
    (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
         (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
       map_trans_term Vd Fk1d Att1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
       map_trans_term Vd Fk1d Att1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
    (inst_eqs I) (inst_eqs J).

  Lemma inst_wf_J :
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    Spec.base_instance_check.inst_wf java_tys obj_test J.
  Proof.
    intros (K1 & K2 & G3 & S4 & E5).
    refine (conj Hkg (conj _ (conj _ (conj _ _)))).
    - rewrite Hsk. exact K2.
    - intros g en Hin.
      destruct (fa2_r _ _ _ HG _ Hin) as ([g0 e0] & I0 & _ & F). cbn in F.
      rewrite HJ. exact (img_in_ens _ _ F).
    - intros k ty Hin. rewrite Hsk in Hin. rewrite HJ, <- Hts, <- HI.
      exact (S4 _ _ Hin).
    - intros q' Hq'.
      destruct (fa2_r _ _ _ HE _ Hq') as (q & Hq & Hl & Hr).
      destruct (E5 q Hq) as (s & Hsl & Hsr).
      destruct (trans_sort _ _ Hsl _ Hl) as (s1 & Hs1 & Hh1).
      destruct (trans_sort _ _ Hsr _ Hr) as (s2 & Hs2 & Hh2).
      rewrite Hs1 in Hs2. injection Hs2 as <-.
      exists s1. split; [exact Hh1 | exact Hh2].
  Qed.
End Main.

Theorem sbc2_sig_inst_check_proof : Proofs.sigma_by_chase_iface2.sbc2_sig_inst_check.
Proof.
  unfold Proofs.sigma_by_chase_iface2.sbc2_sig_inst_check.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po
    d_s fuel_s M I out Hh.
  unfold Proofs.sigma_by_chase_iface.sbc_hyps in Hh. cbv zeta in Hh.
  destruct Hh as (_ & _ & _ & _ & _ & HIsrc & Hts & _ & _ & Hic & Hmc & Hst).
  assert (Hwf : Spec.base_mapping_check.map_wf java_tys obj_test x M).
  { exact (proj1 (map_check_correct_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Obj Cls java_tys obj_test x V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M) Hmc). }
  assert (Hiwf : Spec.base_instance_check.inst_wf java_tys obj_test I).
  { exact (proj1 (inst_check_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec I) Hic). }
  assert (Hsp : sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
                  = sp_ok (sgt_out_pres out)).
  { exact (proj1 (sbc_step_sig_pres_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o_s d_s
      fuel_s M I out Hst)). }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
              (sgt_out_pres out)) Hsp) as (HJ & Hsk & HG & HE).
  apply (proj2 (inst_check_correct_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec (sgt_out_pres out))).
  exact (inst_wf_J V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    java_tys obj_test x M I (sgt_out_pres out) Hwf HIsrc HJ Hts
    (proj1 Hiwf) HG Hsk HE Hiwf).
Qed.

Print Assumptions sbc2_sig_inst_check_proof.
