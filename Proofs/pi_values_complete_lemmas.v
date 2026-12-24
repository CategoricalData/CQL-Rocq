(* Helper lemmas for piece pi-values-complete (prefix pvc_).
   Statement: Spec/pi_values_complete.v; main proof in
   Proofs/pi_values_complete.v.
   Part A: theory comparison (provable and kb_sort keep under a larger
           theory: more sorts, the same first entries, more equations).
   Part B: the collages pi_inst.v builds, compared.
   Part C: a term with a sort over the instance's declarations has that
           sort in the collage theory, when its external values are
           declared (the converse of sort_with_check_agree's
           swc_kb_sound). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_typeside_check Spec.base_schema_check Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate Spec.base_talg Spec.base_saturate_correct
  Spec.pi_inst Spec.pi_universal Spec.sort_with_check_agree.
From CqlCoq Require Proofs.base_term Proofs.base_term_type
  Proofs.sort_with_check_agree.

Set Warnings "-register-all".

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

Scheme pvc_pv_mut := Induction for Spec.base_decide_sound.provable Sort Prop
  with pvc_pa_mut := Induction for Spec.base_decide_sound.provable_args Sort Prop.

(* ------------------------------------------------------------------ *)
(* Part A. Theory comparison.                                          *)
(* ------------------------------------------------------------------ *)

Section Mono.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation thy := (Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pa := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation sargs := (Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec
     En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* th2 extends th1: more sorts, every first entry of th1 is the first
     entry of th2, more equations. *)
  Definition pvc_le (t1 t2 : thy) : Prop :=
    (forall s, In s (Spec.base_decide_free.kb_tys t1) ->
               In s (Spec.base_decide_free.kb_tys t2)) /\
    (forall h e, lk h (Spec.base_decide_free.kb_syms t1) = Some e ->
                 lk h (Spec.base_decide_free.kb_syms t2) = Some e) /\
    (forall q, In q (Spec.base_decide_free.kb_eqs t1) ->
               In q (Spec.base_decide_free.kb_eqs t2)).

  Lemma pvc_ks_mono (s1 s2 : list entry) :
    (forall h e, lk h s1 = Some e -> lk h s2 = Some e) ->
    forall c (t : tm) s, ks s1 c t = Some s -> ks s2 c t = Some s.
  Proof.
    intros H c t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ks s1 c t = Some s -> ks s2 c t = Some s) _ _ _ _ _ _ _ t);
      clear t.
    - intros x s E. exact E.
    - intros f args IH s E.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym in E |- *.
      destruct (lk (h_sym f) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1).
      destruct (sargs s1 c args ss) eqn:EA; [|discriminate E].
      replace (sargs s2 c args ss) with true; [exact E|].
      symmetry. clear - IH EA. revert ss EA.
      induction IH as [|a args Ha _ IH']; intros [|s0 ss] EA; simpl in EA |- *;
        try discriminate EA; [reflexivity|].
      destruct (ks s1 c a) as [s'|] eqn:Ea; [|discriminate EA].
      rewrite (Ha _ eq_refl).
      apply andb_true_iff in EA. destruct EA as [Es EA].
      rewrite Es, (IH' ss EA). reflexivity.
    - intros a arg IH s E. simpl in E |- *.
      destruct (lk (h_att a) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1).
      destruct ss as [|s0 [|]]; try discriminate E.
      destruct (ks s1 c arg) as [s'|] eqn:Ea; [|discriminate E].
      rewrite (IH _ eq_refl). exact E.
    - intros k arg IH s E. simpl in E |- *.
      destruct (lk (h_fk k) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1).
      destruct ss as [|s0 [|]]; try discriminate E.
      destruct (ks s1 c arg) as [s'|] eqn:Ea; [|discriminate E].
      rewrite (IH _ eq_refl). exact E.
    - intros g s E. simpl in E |- *.
      destruct (lk (h_gen g) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1). exact E.
    - intros k s E. simpl in E |- *.
      destruct (lk (h_sk k) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1). exact E.
    - intros o ty s E. simpl in E |- *.
      destruct (lk (h_obj o ty) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      rewrite (H _ _ E1). exact E.
  Qed.

  Lemma pvc_so_mono (t1 t2 : thy) :
    pvc_le t1 t2 -> forall c (t : tm) s, so t1 c t = Some s -> so t2 c t = Some s.
  Proof.
    intros (_ & Hs & _) c t s E. exact (pvc_ks_mono _ _ Hs c t s E).
  Qed.

  Lemma pvc_pv_mono (t1 t2 : thy) :
    pvc_le t1 t2 -> forall c (a b : tm), pv t1 c a b -> pv t2 c a b.
  Proof.
    intros HL. pose proof HL as (HT & _ & HE).
    pose proof (pvc_so_mono t1 t2 HL) as HS.
    assert (HD : forall c, Spec.base_decide_sound.ctx_declared t1 c ->
                           Spec.base_decide_sound.ctx_declared t2 c).
    { intros c Hc x s Hx. exact (HT s (Hc x s Hx)). }
    intros c a b H.
    induction H as [c t s Hd Hs|c t t' _ IH|c t t' t'' _ IH1 _ IH2
                   |c l r s Hin Hd Hl Hr|c f ts us s Hd _ IH Hl Hr
                   |c a u u' s _ IH Hl Hr|c k u u' s _ IH Hl Hr
                   |gamma theta t t' sigma _ IH Hd Hm|c|c t u ts us _ IH _ IH0]
      using pvc_pv_mut with (P0 := fun c ts us _ => pa t2 c ts us).
    - eapply Spec.base_decide_sound.pv_refl; [exact (HD c Hd)|exact (HS _ _ _ Hs)].
    - eapply Spec.base_decide_sound.pv_symm; exact IH.
    - eapply Spec.base_decide_sound.pv_trans; [exact IH1|exact IH2].
    - eapply Spec.base_decide_sound.pv_ax;
        [exact (HE _ Hin)|exact (HD c Hd)|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_sym;
        [exact (HD c Hd)|exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_att; [exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_fk; [exact IH|exact (HS _ _ _ Hl)|exact (HS _ _ _ Hr)].
    - eapply Spec.base_decide_sound.pv_subst; [exact IH|exact (HD _ Hd)|].
      intros x s Hx. apply HS. apply Hm. exact Hx.
    - apply Spec.base_decide_sound.pa_nil.
    - apply Spec.base_decide_sound.pa_cons; [exact IH|exact IH0].
  Qed.

End Mono.

(* ------------------------------------------------------------------ *)
(* Part B. Collages compared.                                          *)
(* ------------------------------------------------------------------ *)

Lemma pvc_sig_lookup_maps {Ty Sym : Type}
    (dec : forall x y : Sym, {x = y} + {x <> y}) (l : list (Sym * (list Ty * Ty))) f d :
  maps_to l f d -> Spec.base_sig.sym_lookup Ty Sym dec f l = Some d.
Proof.
  intro H. apply (Proofs.base_term_type.maps_to_lookup dec) in H. revert H.
  induction l as [|[g e] l IH]; simpl; [discriminate|].
  destruct (dec f g); [exact (fun h => h)|exact IH].
Qed.

Section Col.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation heq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation eobjs := (@Proofs.sort_with_check_agree.swc_eq_objs V Ty En Sym Fk Att Gen Sk Obj).

  Definition pvc_col_le (Z1 Z2 : col) : Prop :=
    Spec.base_collage.col_sig Z1 = Spec.base_collage.col_sig Z2 /\
    Spec.base_collage.col_ens Z1 = Spec.base_collage.col_ens Z2 /\
    Spec.base_collage.col_atts Z1 = Spec.base_collage.col_atts Z2 /\
    Spec.base_collage.col_fks Z1 = Spec.base_collage.col_fks Z2 /\
    Spec.base_collage.col_gens Z1 = Spec.base_collage.col_gens Z2 /\
    Spec.base_collage.col_sks Z1 = Spec.base_collage.col_sks Z2 /\
    (forall q, In q (Spec.base_collage.col_eqs Z1) -> In q (Spec.base_collage.col_eqs Z2)).

  Lemma pvc_lk_app_some h (l1 l2 : list entry) e :
    lk h l1 = Some e -> lk h (l1 ++ l2) = Some e.
  Proof.
    induction l1 as [|[h' e'] l1 IH]; simpl; [discriminate|].
    destruct (heq h h'); [exact (fun x => x)|exact IH].
  Qed.

  Lemma pvc_lk_obj_found (Z : col) o ty :
    In (o, ty) (eobjs (Spec.base_collage.col_eqs Z)) ->
    lk (h_obj o ty) (Spec.base_collage.kb_syms_of Z) = Some ([], inl ty).
  Proof.
    intro Hin. unfold Spec.base_collage.kb_syms_of. apply pvc_lk_app_some.
    unfold Spec.base_collage.kb_obj_entries.
    unfold Proofs.sort_with_check_agree.swc_eq_objs in Hin.
    induction (flat_map _ (Spec.base_collage.col_eqs Z)) as [|[o' ty'] L IH];
      [destruct Hin|].
    simpl. destruct (Ty_eq_dec ty ty') as [<-|n1].
    - destruct (Obj_eq_dec o o') as [<-|n2]; [reflexivity|].
      destruct Hin as [Hin|Hin]; [injection Hin as E1; exact (False_ind _ (n2 (eq_sym E1)))|].
      exact (IH Hin).
    - destruct Hin as [Hin|Hin]; [injection Hin as _ E2; exact (False_ind _ (n1 (eq_sym E2)))|].
      exact (IH Hin).
  Qed.

  Lemma pvc_eobjs_incl (l1 l2 : list (Spec.base_collage.col_eq V Ty En Sym Fk Att Gen Sk Obj)) p :
    (forall q, In q l1 -> In q l2) -> In p (eobjs l1) -> In p (eobjs l2).
  Proof.
    unfold Proofs.sort_with_check_agree.swc_eq_objs. intros H Hp.
    apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
    apply in_flat_map. exists q. split; [exact (H q Hq)|exact Hp].
  Qed.

  Lemma pvc_col_le_th (Z1 Z2 : col) :
    pvc_col_le Z1 Z2 ->
    pvc_le Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_saturate_correct.col_theory Z1) (Spec.base_saturate_correct.col_theory Z2).
  Proof.
    intros (Esig & Eens & Eatts & Efks & Egens & Esks & Heqs).
    unfold pvc_le, Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_tys Spec.base_decide_free.kb_syms Spec.base_decide_free.kb_eqs].
    split; [|split].
    - unfold Spec.base_collage.kb_tys_of. rewrite Esig, Eens. exact (fun s h => h).
    - intros h e E. destruct h as [f|k|a|g|k|o ty].
      + rewrite Proofs.sort_with_check_agree.swc_lk_sym in E |- *. rewrite <- Esig. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_fk in E |- *. rewrite <- Efks. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_att in E |- *. rewrite <- Eatts. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_gen in E |- *. rewrite <- Egens. exact E.
      + rewrite Proofs.sort_with_check_agree.swc_lk_sk in E |- *. rewrite <- Esks. exact E.
      + apply Proofs.sort_with_check_agree.swc_lk_obj in E. destruct E as [-> Hin].
        apply pvc_lk_obj_found. exact (pvc_eobjs_incl _ _ _ Heqs Hin).
    - intros q Hq. apply in_map_iff in Hq. destruct Hq as (x & <- & Hx).
      apply in_map. exact (Heqs x Hx).
  Qed.

  Lemma pvc_col_le_refl (Z : col) : pvc_col_le Z Z.
  Proof. repeat split; exact (fun q h => h). Qed.

  Lemma pvc_col_le_trans (Z1 Z2 Z3 : col) :
    pvc_col_le Z1 Z2 -> pvc_col_le Z2 Z3 -> pvc_col_le Z1 Z3.
  Proof.
    intros (A1 & A2 & A3 & A4 & A5 & A6 & A7) (B1 & B2 & B3 & B4 & B5 & B6 & B7).
    repeat split; try congruence. intros q Hq. exact (B7 q (A7 q Hq)).
  Qed.

  Lemma pvc_le_declare (C : col) (l : list (Obj * Ty)) :
    pvc_col_le C (Spec.pi_inst.pi_declare C l).
  Proof.
    repeat split. intros q Hq. unfold Spec.pi_inst.pi_declare. simpl.
    apply in_or_app. left. exact Hq.
  Qed.

  Lemma pvc_le_declare2 (C : col) (l1 l2 : list (Obj * Ty)) :
    (forall p, In p l1 -> In p l2) ->
    pvc_col_le (Spec.pi_inst.pi_declare C l1) (Spec.pi_inst.pi_declare C l2).
  Proof.
    intro H. repeat split. intros q Hq. unfold Spec.pi_inst.pi_declare in *. simpl in *.
    apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq|Hq]; [left; exact Hq|right].
    apply in_map_iff in Hq. destruct Hq as (p & <- & Hp). exact (in_map _ _ _ (H p Hp)).
  Qed.

  Lemma pvc_le_pdc (P : IP) (l : list (Obj * Ty)) :
    pvc_col_le (Spec.base_collage.inst_collage P) (Spec.pi_inst.pi_dec_collage P l).
  Proof.
    destruct l as [|p l]; [apply pvc_col_le_refl|apply pvc_le_declare].
  Qed.

  Lemma pvc_le_pdc2 (P : IP) (l1 l2 : list (Obj * Ty)) :
    (forall p, In p l1 -> In p l2) ->
    pvc_col_le (Spec.pi_inst.pi_dec_collage P l1) (Spec.pi_inst.pi_dec_collage P l2).
  Proof.
    intro H. destruct l1 as [|p l1]; [apply pvc_le_pdc|].
    destruct l2 as [|p2 l2]; [destruct (H p (or_introl eq_refl))|].
    apply pvc_le_declare2. exact H.
  Qed.

  (* The external values the equations of pi_dec_collage P l hold
     include l. *)
  Lemma pvc_declare_objs (C : col) (L : list (Obj * Ty)) p :
    In p L -> In p (eobjs (Spec.base_collage.col_eqs (Spec.pi_inst.pi_declare C L))).
  Proof.
    intro Hp. unfold Spec.pi_inst.pi_declare, Proofs.sort_with_check_agree.swc_eq_objs.
    cbn [Spec.base_collage.col_eqs].
    rewrite flat_map_app. apply in_or_app. right.
    apply in_flat_map. exists (Spec.base_collage.Build_col_eq [] (t_obj (fst p) (snd p))
                                  (t_obj (fst p) (snd p))).
    split; [apply in_map_iff; exists p; split; [reflexivity|exact Hp]|].
    cbn. left. destruct p; reflexivity.
  Qed.

  Lemma pvc_pdc_objs (P : IP) (l : list (Obj * Ty)) p :
    In p l -> In p (eobjs (Spec.base_collage.col_eqs (Spec.pi_inst.pi_dec_collage P l))).
  Proof.
    intro Hp. destruct l as [|p0 l]; [destruct Hp|].
    exact (pvc_declare_objs _ _ _ Hp).
  Qed.

End Col.

(* ------------------------------------------------------------------ *)
(* Part C. A sort over the declarations is a sort in the theory.       *)
(* ------------------------------------------------------------------ *)

Definition pvc_unsort {Ty En : Type} (s : sort Ty En) : Ty + En :=
  match s with
  | s_ty ty => inl ty
  | s_en en => inr en
  end.

Section HsKs.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation eobjs := (@Proofs.sort_with_check_agree.swc_eq_objs V Ty En Sym Fk Att Gen Sk Obj).

  Lemma pvc_srt_eqb_refl (s : srt) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; simpl;
      [destruct (Ty_eq_dec a a) as [_|n]|destruct (En_eq_dec a a) as [_|n]];
      first [reflexivity|exact (False_ind _ (n eq_refl))].
  Qed.

  Lemma pvc_hs_ks (syms : list entry) (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
      (Objs : list (Obj * Ty)) :
    (forall f dom cod, maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod) ->
        lk (h_sym f) syms = Some (map inl dom, inl cod)) ->
    (forall a en ty, maps_to (td_atts D) a (en, ty) ->
        lk (h_att a) syms = Some ([inr en], inl ty)) ->
    (forall k en1 en2, maps_to (td_fks D) k (en1, en2) ->
        lk (h_fk k) syms = Some ([inr en1], inr en2)) ->
    (forall g en, maps_to (td_gens D) g en -> lk (h_gen g) syms = Some ([], inr en)) ->
    (forall k ty, maps_to (td_sks D) k ty -> lk (h_sk k) syms = Some ([], inl ty)) ->
    (forall o ty, In (o, ty) Objs -> lk (h_obj o ty) syms = Some ([], inl ty)) ->
    forall (t : tm) s, has_sort obj_test D [] [] t s ->
      (forall p, In p (Spec.base_collage.term_objs t) -> In p Objs) ->
      ks syms [] t = Some (pvc_unsort s).
  Proof.
    intros Hsym Hatt Hfk Hgen Hsk Hobj t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
        (forall p, In p (Spec.base_collage.term_objs t) -> In p Objs) ->
        ks syms [] t = Some (pvc_unsort s)) _ _ _ _ _ _ _ t); clear t.
    - intros x s H _. exfalso.
      inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          exact (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H Ho.
      inversion H as [| | |f' args' dom cod Hm Hf Hd| | | |]; subst.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym. rewrite (Hsym _ _ _ Hm).
      assert (Ho' : forall u, In u args -> forall p,
                 In p (Spec.base_collage.term_objs u) -> In p Objs).
      { intros u Hu p Hp. apply Ho.
        change (In p (flat_map Spec.base_collage.term_objs args)).
        apply in_flat_map. exists u. split; [exact Hu|exact Hp]. }
      replace (Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec En_eq_dec
                 Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                 syms [] args (map inl dom)) with true; [reflexivity|].
      symmetry. clear - IH Hf Ho'. revert dom Hf.
      induction IH as [|a args Ha _ IH']; intros dom Hf;
        inversion Hf as [|a' d args' dom' Had Hrest]; subst; [reflexivity|].
      cbn [Proofs.sort_with_check_agree.swc_args_ok map].
      rewrite (Ha (s_ty d) Had (Ho' a (or_introl eq_refl))). cbn [pvc_unsort].
      rewrite pvc_srt_eqb_refl. cbn [andb].
      apply IH'; [|exact Hrest]. intros u Hu. exact (Ho' u (or_intror Hu)).
    - intros a arg IH s H Ho.
      inversion H as [| | | |a' arg' en ty Hm Ha Hd| | |]; subst.
      simpl. rewrite (Hatt _ _ _ Hm). rewrite (IH (s_en en) Ha Ho). simpl.
      destruct (En_eq_dec en en) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
    - intros k arg IH s H Ho.
      inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      simpl. rewrite (Hfk _ _ _ Hm). rewrite (IH (s_en en1) Ha Ho). simpl.
      destruct (En_eq_dec en1 en1) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
    - intros g s H _.
      inversion H as [| | | | | |g' en Hm Hd|]; subst.
      simpl. rewrite (Hgen _ _ Hm). reflexivity.
    - intros k s H _.
      inversion H as [| | | | | | |k' ty Hm Hd]; subst.
      simpl. rewrite (Hsk _ _ Hm). reflexivity.
    - intros o ty s H Ho.
      inversion H as [| |o' ty' c Hm Ht Hd| | | | |]; subst.
      simpl. rewrite (Hobj o ty (Ho (o, ty) (or_introl eq_refl))). reflexivity.
  Qed.

  (* An entity-sorted term holds no external value. *)
  Lemma pvc_en_no_objs (D : term_decls Ty En Sym Fk Att Gen Sk Cls) :
    forall (t : tm) en, has_sort obj_test D [] [] t (s_en en) ->
      Spec.base_collage.term_objs t = [].
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall en, has_sort obj_test D [] [] t (s_en en) ->
        Spec.base_collage.term_objs t = []) _ _ _ _ _ _ _ t); clear t.
    - intros x en _. reflexivity.
    - intros f args _ en H. inversion H.
    - intros a arg _ en H. inversion H.
    - intros k arg IH en H. inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
      exact (IH en1 Ha).
    - intros g en _. reflexivity.
    - intros k en H. inversion H.
    - intros o ty en H. inversion H.
  Qed.

  (* An attribute applied to a term of its source entity has its type. *)
  Lemma pvc_ks_att (syms : list entry) a en ty (r : tm) :
    lk (h_att a) syms = Some ([inr en], inl ty) ->
    ks syms [] r = Some (inr en) -> ks syms [] (t_att a r) = Some (inl ty).
  Proof.
    intros H1 H2. simpl. rewrite H1, H2. simpl.
    destruct (En_eq_dec en en) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
  Qed.
  (* A function symbol applied to arguments of its argument types. *)
  Lemma pvc_ks_sym (syms : list entry) f dom cod (us : list tm) :
    lk (h_sym f) syms = Some (map inl dom, inl cod) ->
    Forall2 (fun u d => ks syms [] u = Some (inl d)) us dom ->
    ks syms [] (t_sym f us) = Some (inl cod).
  Proof.
    intros H1 H2. rewrite Proofs.sort_with_check_agree.swc_ks_sym, H1.
    replace (Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
               syms [] us (map inl dom)) with true; [reflexivity|].
    symmetry. clear H1. induction H2 as [|u d us dom Hu _ IH]; [reflexivity|].
    cbn [Proofs.sort_with_check_agree.swc_args_ok map]. rewrite Hu.
    rewrite pvc_srt_eqb_refl. cbn [andb]. exact IH.
  Qed.
End HsKs.

(* The tables of pi_inst.v's collages meet pvc_hs_ks. *)
Section HsKsInst.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation eobjs := (@Proofs.sort_with_check_agree.swc_eq_objs V Ty En Sym Fk Att Gen Sk Obj).

  Lemma pvc_hs_so (P : IP) (J : list (Obj * Ty)) (t : tm) s :
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] t s ->
    (forall p, In p (Spec.base_collage.term_objs t) ->
       In p (eobjs (Spec.base_collage.col_eqs (Spec.pi_inst.pi_dec_collage P J)))) ->
    so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)) [] t
    = Some (pvc_unsort s).
  Proof.
    intros H Ho.
    set (C := Spec.pi_inst.pi_dec_collage P J) in *.
    assert (Esig : Spec.base_collage.col_sig C
                   = Spec.base_typeside.ts_sig
                       (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))
      by (subst C; destruct J; reflexivity).
    assert (Eatts : Spec.base_collage.col_atts C
                    = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Efks : Spec.base_collage.col_fks C
                   = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Egens : Spec.base_collage.col_gens C = Spec.base_instance.inst_gens P)
      by (subst C; destruct J; reflexivity).
    assert (Esks : Spec.base_collage.col_sks C = Spec.base_instance.inst_sks P)
      by (subst C; destruct J; reflexivity).
    unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_syms].
    apply (pvc_hs_ks obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec _ (Spec.base_instance_check.ic_decls java_tys P) (eobjs (Spec.base_collage.col_eqs C)));
      [| | | | | | exact H | exact Ho].
    - intros f dom cod Hm. rewrite Proofs.sort_with_check_agree.swc_lk_sym, Esig.
      cbn in Hm. rewrite (pvc_sig_lookup_maps Sym_eq_dec _ _ _ Hm). reflexivity.
    - intros a en ty Hm. rewrite Proofs.sort_with_check_agree.swc_lk_att, Eatts.
      cbn in Hm. rewrite (Proofs.base_term_type.maps_to_lookup Att_eq_dec _ _ _ Hm).
      reflexivity.
    - intros k en1 en2 Hm. rewrite Proofs.sort_with_check_agree.swc_lk_fk, Efks.
      cbn in Hm. rewrite (Proofs.base_term_type.maps_to_lookup Fk_eq_dec _ _ _ Hm).
      reflexivity.
    - intros g en Hm. rewrite Proofs.sort_with_check_agree.swc_lk_gen, Egens.
      cbn in Hm. rewrite (Proofs.base_term_type.maps_to_lookup Gen_eq_dec _ _ _ Hm).
      reflexivity.
    - intros k ty Hm. rewrite Proofs.sort_with_check_agree.swc_lk_sk, Esks.
      cbn in Hm. rewrite (Proofs.base_term_type.maps_to_lookup Sk_eq_dec _ _ _ Hm).
      reflexivity.
    - intros o ty Hin. apply pvc_lk_obj_found. exact Hin.
  Qed.

  Lemma pvc_so_att (P : IP) (J : list (Obj * Ty)) a en ty (r : tm) :
    maps_to (Spec.base_schema.sch_atts (Spec.base_instance.inst_sch P)) a (en, ty) ->
    so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)) [] r
      = Some (inr en) ->
    so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)) []
      (t_att a r) = Some (inl ty).
  Proof.
    intros Hm Hr.
    set (C := Spec.pi_inst.pi_dec_collage P J) in *.
    assert (Eatts : Spec.base_collage.col_atts C
                    = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb in *.
    cbn [Spec.base_decide_free.kb_syms] in *.
    eapply pvc_ks_att; [|exact Hr].
    rewrite Proofs.sort_with_check_agree.swc_lk_att, Eatts.
    rewrite (Proofs.base_term_type.maps_to_lookup Att_eq_dec _ _ _ Hm). reflexivity.
  Qed.
  Lemma pvc_so_sym (P : IP) (J : list (Obj * Ty)) f dom cod (us : list tm) :
    Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f
      (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig
         (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))) = Some (dom, cod) ->
    Forall2 (fun u d =>
      so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)) [] u
      = Some (inl d)) us dom ->
    so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P J)) []
      (t_sym f us) = Some (inl cod).
  Proof.
    intros Hl Hus.
    set (C := Spec.pi_inst.pi_dec_collage P J) in *.
    assert (Esig : Spec.base_collage.col_sig C
                   = Spec.base_typeside.ts_sig
                       (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))
      by (subst C; destruct J; reflexivity).
    unfold Spec.base_decide_sound.sort_of, Spec.base_saturate_correct.col_theory,
      Spec.base_collage.col_to_kb in *.
    cbn [Spec.base_decide_free.kb_syms] in *.
    eapply pvc_ks_sym; [|exact Hus].
    rewrite Proofs.sort_with_check_agree.swc_lk_sym, Esig, Hl. reflexivity.
  Qed.
End HsKsInst.
