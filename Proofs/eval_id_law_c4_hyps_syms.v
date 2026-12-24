(* Piece eval-id-law, c4 step c4_hyps_syms: the symbol-table premises of
   c4_rename_sort and the declared-sorts-kept premise, for the two judgment
   theories of the run. Proved from the generic lookup lemmas below (the
   first entry of a symbol table; the layout of kb_syms_of), the run's
   presentation (inst_sch P = S, P's labelled nulls inr y) and
   pu_term_values being unchanged by eil_up. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Spec.base_collage Spec.base_diverge_guard.
From CqlCoq Require Spec.eval_coeval_id_presents Spec.base_inst_model_sound
  Spec.pi_universal Spec.pi_inst Spec.base_decide_sound
  Spec.base_decide_cong Spec.base_decide_free Spec.eval_coeval_pres
  Spec.eval_coeval Spec.base_saturate_correct Spec.base_sig
  Spec.base_schema_check Spec.base_instance_check Spec.sigma_check
  Spec.eval_coeval_check Spec.base_typeside.
From CqlCoq Require Import Proofs.eval_id_law_c4.
From CqlCoq Require Proofs.eval_coeval_id_presents_two.

Set Warnings "-register-all".
Set Warnings "-notation-for-abbreviation".
Set Warnings "-deprecated".

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Generic lemmas on the first-entry lookup.                           *)
(* ------------------------------------------------------------------ *)

Section Lk.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Notation HE := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation LK := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition hkind (h : hd) : nat :=
    match h with
    | h_sym _ => 0 | h_fk _ => 1 | h_att _ => 2
    | h_gen _ => 3 | h_sk _ => 4 | h_obj _ _ => 5
    end.

  Lemma he_kind h h' : HE h h' = true -> hkind h = hkind h'.
  Proof.
    unfold Spec.base_decide_cong.head_eqb.
    destruct h, h'; cbn; try discriminate; reflexivity.
  Qed.

  Lemma lk_split h (l1 l2 : list (hd * (list (Ty + En) * (Ty + En)))) :
    LK h (l1 ++ l2) = match LK h l1 with Some e => Some e | None => LK h l2 end.
  Proof.
    induction l1 as [|[h' e] l1 IH]; [reflexivity|].
    cbn [app Spec.base_decide_cong.sym_lookup].
    destruct (HE h h'); [reflexivity|exact IH].
  Qed.

  Lemma lk_none_kind h (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    (forall e, In e l -> hkind (fst e) <> hkind h) -> LK h l = None.
  Proof.
    induction l as [|[h' e] l IH]; intro H; [reflexivity|].
    cbn [Spec.base_decide_cong.sym_lookup].
    destruct (HE h h') eqn:E.
    - exfalso. apply (H (h', e) (or_introl eq_refl)). cbn.
      symmetry. exact (he_kind _ _ E).
    - apply IH. intros e' He'. apply H. right. exact He'.
  Qed.

  Lemma lk_in h (l : list (hd * (list (Ty + En) * (Ty + En)))) e :
    LK h l = Some e -> exists h', In (h', e) l /\ HE h h' = true.
  Proof.
    induction l as [|[h' e'] l IH]; intro H; [discriminate|].
    cbn [Spec.base_decide_cong.sym_lookup] in H.
    destruct (HE h h') eqn:E.
    - injection H as <-. exists h'. split; [left; reflexivity|exact E].
    - destruct (IH H) as [h'' [Hi Hh]]. exists h''. split; [right; exact Hi|exact Hh].
  Qed.

  Lemma lk_in_conv h h' e (l : list (hd * (list (Ty + En) * (Ty + En)))) :
    In (h', e) l -> HE h h' = true -> exists e', LK h l = Some e'.
  Proof.
    induction l as [|[h'' e''] l IH]; intros Hi Hh; [destruct Hi|].
    cbn [Spec.base_decide_cong.sym_lookup].
    destruct (HE h h'') eqn:E; [eexists; reflexivity|].
    destruct Hi as [Hi|Hi].
    - injection Hi as <- <-. congruence.
    - exact (IH Hi Hh).
  Qed.

  Definition objE (L : list (Obj * Ty)) : list (hd * (list (Ty + En) * (Ty + En))) :=
    map (fun p : Obj * Ty => (h_obj (fst p) (snd p), ([], inl (snd p)))) L.

  Lemma obj_lk1 o ty L e :
    LK (h_obj o ty) (objE L) = Some e -> e = ([], inl ty) /\ In (o, ty) L.
  Proof.
    intro H. destruct (lk_in _ _ _ H) as [h' [Hi Hh]].
    unfold objE in Hi. apply in_map_iff in Hi.
    destruct Hi as [[o' ty'] [Heq Hin]]. cbn in Heq. injection Heq as <- <-.
    unfold Spec.base_decide_cong.head_eqb in Hh. cbn in Hh.
    destruct (Ty_eq_dec ty ty') as [->|N]; [|discriminate].
    destruct (Obj_eq_dec o o') as [->|N]; [|discriminate].
    split; [reflexivity|exact Hin].
  Qed.

  Lemma obj_lk2 o ty L :
    In (o, ty) L -> LK (h_obj o ty) (objE L) = Some ([], inl ty).
  Proof.
    intro H.
    assert (Hi : In (h_obj o ty, ([], inl ty)) (objE L)).
    { unfold objE. apply in_map_iff. exists (o, ty). split; [reflexivity|exact H]. }
    assert (Hh : HE (h_obj o ty) (h_obj o ty) = true).
    { unfold Spec.base_decide_cong.head_eqb.
      destruct (Ty_eq_dec ty ty) as [_|N]; [|congruence].
      destruct (Obj_eq_dec o o) as [_|N]; [reflexivity|congruence]. }
    destruct (lk_in_conv _ _ _ _ Hi Hh) as [e' He'].
    pose proof (obj_lk1 _ _ _ _ He') as [-> _]. exact He'.
  Qed.

  (* the layout of the symbol table of a collage with values declared *)
  Lemma pdc_syms (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l :
    Spec.base_decide_free.kb_syms
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP l))
    = kb_obj_entries (Spec.pi_inst.pi_dec_collage IP l)
      ++ (kb_sym_entries (inst_collage IP) ++ kb_fk_entries (inst_collage IP)
      ++ kb_att_entries (inst_collage IP) ++ kb_gen_entries (inst_collage IP)
      ++ kb_sk_entries (inst_collage IP)).
  Proof. destruct l; reflexivity. Qed.

  Lemma syms_lk_obj (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l o ty :
    LK (h_obj o ty) (Spec.base_decide_free.kb_syms
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP l)))
    = LK (h_obj o ty) (kb_obj_entries (Spec.pi_inst.pi_dec_collage IP l)).
  Proof.
    rewrite pdc_syms, lk_split.
    destruct (LK (h_obj o ty) (kb_obj_entries (Spec.pi_inst.pi_dec_collage IP l)))
      as [e|]; [reflexivity|].
    apply lk_none_kind. intros e He.
    repeat (apply in_app_iff in He; destruct He as [He|He]);
      apply in_map_iff in He; destruct He as [x [<- _]]; cbn; discriminate.
  Qed.

  Lemma syms_lk_sym (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l f :
    LK (h_sym f) (Spec.base_decide_free.kb_syms
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP l)))
    = LK (h_sym f) (kb_sym_entries (inst_collage IP)).
  Proof.
    rewrite pdc_syms, lk_split.
    rewrite (lk_none_kind (h_sym f) (kb_obj_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    rewrite lk_split.
    destruct (LK (h_sym f) (kb_sym_entries (inst_collage IP))) as [e|]; [reflexivity|].
    apply lk_none_kind. intros e He.
    repeat (apply in_app_iff in He; destruct He as [He|He]);
      apply in_map_iff in He; destruct He as [x [<- _]]; cbn; discriminate.
  Qed.

  Lemma syms_lk_sk (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l y :
    LK (h_sk y) (Spec.base_decide_free.kb_syms
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP l)))
    = LK (h_sk y) (kb_sk_entries (inst_collage IP)).
  Proof.
    rewrite pdc_syms, lk_split.
    rewrite (lk_none_kind (h_sk y) (kb_obj_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    rewrite !lk_split.
    rewrite (lk_none_kind (h_sk y) (kb_sym_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    rewrite (lk_none_kind (h_sk y) (kb_fk_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    rewrite (lk_none_kind (h_sk y) (kb_att_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    rewrite (lk_none_kind (h_sk y) (kb_gen_entries _)).
    2:{ intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. cbn. discriminate. }
    reflexivity.
  Qed.

  (* the external values of the equations of a collage with values declared *)
  Lemma pdc_objs (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l p :
    In p (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
            (col_eqs (Spec.pi_inst.pi_dec_collage IP l)))
    -> In p (Spec.base_inst_model_sound.ims_col_values IP) \/ In p l.
  Proof.
    destruct l as [|q l]; [intro H; left; exact H|].
    cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app, in_app_iff. intros [H|H]; [left; exact H|right].
    apply in_flat_map in H. destruct H as [e [He Hp]].
    apply in_map_iff in He. destruct He as [[o ty] [<- Hi]].
    cbn in Hp. destruct Hp as [Hp|[Hp|[]]]; (subst p; exact Hi).
  Qed.

  Lemma pdc_objs_conv (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l o ty :
    In (o, ty) l ->
    In (o, ty) (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
            (col_eqs (Spec.pi_inst.pi_dec_collage IP l))).
  Proof.
    intro H. destruct l as [|q l]; [destruct H|].
    cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app, in_app_iff. right.
    apply in_flat_map. exists (Build_col_eq [] (t_obj o ty) (t_obj o ty)).
    split.
    - apply in_map_iff. exists (o, ty). split; [reflexivity|exact H].
    - cbn. left. reflexivity.
  Qed.

  Lemma pdc_sig (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj) l :
    col_sig (Spec.pi_inst.pi_dec_collage IP l) = col_sig (inst_collage IP).
  Proof. destruct l; reflexivity. Qed.
End Lk.

(* ------------------------------------------------------------------ *)
(* eil_up keeps the external values of a term.                         *)
(* ------------------------------------------------------------------ *)

Lemma term_ind_gen {V Ty Sym Fk Att Gen Sk Obj : Type}
  (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
  (Hvar : forall x, P (t_var x))
  (Hsym : forall f args, Forall P args -> P (t_sym f args))
  (Hatt : forall a arg, P arg -> P (t_att a arg))
  (Hfk  : forall k arg, P arg -> P (t_fk k arg))
  (Hgen : forall g, P (t_gen g))
  (Hsk  : forall s, P (t_sk s))
  (Hobj : forall o ty, P (t_obj o ty)) :
  forall t, P t.
Proof.
  fix F 1.
  intro t.
  destruct t as [x|f args|a arg|k arg|g|s|o ty].
  - apply Hvar.
  - apply Hsym.
    refine ((fix G (l : list (term V Ty Sym Fk Att Gen Sk Obj))
               : Forall P l :=
               match l with
               | [] => Forall_nil P
               | a :: l' => Forall_cons a (F a) (G l')
               end) args).
  - apply Hatt. apply F.
  - apply Hfk. apply F.
  - apply Hgen.
  - apply Hsk.
  - apply Hobj.
Qed.

Lemma up_objs {V Ty Sym Fk Att En Sk Obj : Type}
    (t : talg_term V Ty Sym Sk Att Obj) :
  term_objs (@eil_up V Ty Sym Fk Att En Sk Obj t) = term_objs t.
Proof.
  unfold eil_up.
  induction t as [x|f args IH|a u IH|k u IH|g|s|o ty] using term_ind_gen;
    try reflexivity.
  - revert IH. induction args as [|a args IHa]; intro IH; [reflexivity|].
    inversion IH as [|? ? Ha Hr]; subst.
    specialize (IHa Hr).
    cbn [Spec.eval_coeval_pres.ce_term_map term_objs flat_map] in IHa |- *.
    rewrite Ha, IHa. reflexivity.
  - destruct a.
  - destruct k.
Qed.

Lemma ups_objs {V Ty Sym Fk Att En Sk Obj : Type}
    (ts : list (talg_term V Ty Sym Sk Att Obj)) :
  flat_map term_objs (map (@eil_up V Ty Sym Fk Att En Sk Obj) ts)
  = flat_map term_objs ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [map flat_map]. rewrite up_objs, IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The core, for any list l of declared values.                         *)
(* ------------------------------------------------------------------ *)

Section Core.
  Variables V Ty Sym En Fk Att Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable S : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
  Variable JA : talg V Ty Sym Sk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                 (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj.
  Variable l : list (Obj * Ty).
  Hypothesis HsP : inst_sch P = S.
  Hypothesis HkP : inst_sks P
    = map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En Sk Att, snd p))
          (talg_sks JA).
  Hypothesis Hincl : incl (Spec.base_inst_model_sound.ims_col_values
                             (eil_talg_pres S JA)) l.

  Local Notation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Notation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec
                          Sk_eq_dec Att_eq_dec).
  Local Notation EP := (eil_talg_pres S JA).
  Local Notation thA := (Spec.base_saturate_correct.col_theory
                           (Spec.pi_inst.pi_dec_collage EP l)).
  Local Notation thP := (Spec.base_saturate_correct.col_theory
                           (Spec.pi_inst.pi_dec_collage P l)).
  Local Notation LKA h L := (Spec.base_decide_cong.sym_lookup Ty Empty_set Sym
                Empty_set Empty_set Empty_set (talg_gen Sk Att) Obj
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec h L).
  Local Notation LKP h L := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att
                (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec h L).

  Lemma srt_up_map_inl (a : list Ty) :
    map (@c4_srt_up Ty En) (map inl a) = map inl a.
  Proof. rewrite map_map. reflexivity. Qed.

  Lemma core_sig : col_sig (inst_collage P) = Spec.base_typeside.ts_sig (sch_ts S).
  Proof. exact (f_equal (fun X => Spec.base_typeside.ts_sig (sch_ts X)) HsP). Qed.

  Lemma ysym (L : list (Sym * (list Ty * Ty))) f ss r :
    LKA (h_sym f) (map (fun p : Sym * (list Ty * Ty) =>
        (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p))))) L)
      = Some (ss, r) ->
    exists a b, ss = map inl a /\ r = inl b /\
    LKP (h_sym f) (map (fun p : Sym * (list Ty * Ty) =>
        (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p))))) L)
      = Some (map inl a, inl b).
  Proof.
    induction L as [|[g [a b]] L IH]; intro H; [discriminate|].
    cbn [map Spec.base_decide_cong.sym_lookup fst snd] in H |- *.
    unfold Spec.base_decide_cong.head_eqb in H |- *.
    destruct (Sym_eq_dec f g) as [E|N].
    - injection H as <- <-. exists a, b. repeat split; reflexivity.
    - exact (IH H).
  Qed.

  Lemma ysk (L : list (talg_gen Sk Att * Ty)) y ss r :
    LKA (h_sk y) (map (fun p : talg_gen Sk Att * Ty =>
        (h_sk (fst p), ([], inl (snd p)))) L) = Some (ss, r) ->
    LKP (h_sk (inr y)) (map (fun p : Spec.eval_coeval_pres.ce_sk V En Sk Att * Ty =>
        (h_sk (fst p), ([], inl (snd p))))
        (map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En Sk Att, snd p)) L))
      = Some (map (@c4_srt_up Ty En) ss, c4_srt_up r).
  Proof.
    induction L as [|[z ty] L IH]; intro H; [discriminate|].
    cbn [map Spec.base_decide_cong.sym_lookup fst snd] in H |- *.
    unfold Spec.base_decide_cong.head_eqb in H |- *.
    destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y z) as [E|N];
      destruct (KD (inr y) (inr z)) as [E'|N'].
    - injection H as <- <-. reflexivity.
    - exfalso. apply N'. congruence.
    - exfalso. apply N. congruence.
    - exact (IH H).
  Qed.

  Lemma core :
    ((forall f ss r, LKA (h_sym f) (Spec.base_decide_free.kb_syms thA) = Some (ss, r) ->
        LKP (h_sym f) (Spec.base_decide_free.kb_syms thP)
        = Some (map (@c4_srt_up Ty En) ss, c4_srt_up r))
     /\ (forall y ss r, LKA (h_sk y) (Spec.base_decide_free.kb_syms thA) = Some (ss, r) ->
           LKP (h_sk (inr y)) (Spec.base_decide_free.kb_syms thP)
           = Some (map (@c4_srt_up Ty En) ss, c4_srt_up r))
     /\ (forall o ty ss r, LKA (h_obj o ty) (Spec.base_decide_free.kb_syms thA)
           = Some (ss, r) ->
           LKP (h_obj o ty) (Spec.base_decide_free.kb_syms thP)
           = Some (map (@c4_srt_up Ty En) ss, c4_srt_up r)))
    /\ (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
          In (@c4_srt_up Ty En s) (Spec.base_decide_free.kb_tys thP)).
  Proof.
    split; [split; [|split]|].
    - intros f ss r H.
      rewrite syms_lk_sym in H |- *.
      unfold kb_sym_entries in H |- *. rewrite core_sig.
      change (col_sig (inst_collage EP)) with (Spec.base_typeside.ts_sig (sch_ts S)) in H.
      destruct (ysym _ _ _ _ H) as (a & b & -> & -> & H2).
      rewrite H2, srt_up_map_inl. reflexivity.
    - intros y ss r H.
      rewrite syms_lk_sk in H |- *.
      unfold kb_sk_entries in H |- *.
      change (col_sks (inst_collage EP)) with (talg_sks JA) in H.
      change (col_sks (inst_collage P)) with (inst_sks P). rewrite HkP.
      exact (ysk _ _ _ _ H).
    - intros o ty ss r H.
      rewrite syms_lk_obj in H |- *.
      unfold kb_obj_entries in H |- *.
      destruct (obj_lk1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [E Hin]. injection E as H1 H2; subst ss r.
      destruct (pdc_objs _ _ _ _ _ _ _ _ _ _ _ _ Hin) as [Hi|Hi].
      + assert (Hl := Hincl _ Hi).
        exact (obj_lk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (pdc_objs_conv _ _ _ _ _ _ _ _ _ _ _ _ _ Hl)).
      + exact (obj_lk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (pdc_objs_conv _ _ _ _ _ _ _ _ _ _ _ _ _ Hi)).
    - intros s Hs. destruct s as [ty|e]; [|destruct e].
      cbn [Spec.base_decide_free.kb_tys Spec.base_saturate_correct.col_theory
           col_to_kb kb_tys_of] in Hs |- *.
      apply in_app_iff in Hs. destruct Hs as [Hs|Hs].
      + apply in_or_app. left. apply in_map_iff in Hs.
        destruct Hs as [ty' [E Hin]]. injection E as <-.
        apply in_map_iff. exists ty'. split; [reflexivity|].
        rewrite pdc_sig, core_sig. cbn in Hin |- *. rewrite pdc_sig in Hin.
        exact Hin.
      + apply in_map_iff in Hs. destruct Hs as [x [E _]]. discriminate E.
  Qed.
End Core.
(* ------------------------------------------------------------------ *)

Section CoevalPresCopyS.

  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma c4hs_cv_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.

End CoevalPresCopyS.

Arguments c4hs_cv_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

Lemma c4_hyps_syms_proof : Proofs.eval_id_law_c4.c4_hyps_syms.
Proof.
  unfold Proofs.eval_id_law_c4.c4_hyps_syms. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd Hincl ts.
  pose proof (c4hs_cv_ok_pres o d fuel order reduction require fast XJ XQ _ _ _
    _ out Hcv) as HP.
  pose proof (Proofs.eval_coeval_id_presents_two.idp_sch _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ HP) as HS.
  pose proof (Proofs.eval_coeval_id_presents_two.idp_sks _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ HP) as HK.
  assert (Hsig : col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))
    = col_sig (inst_collage (eil_talg_pres (inst_sch IJ) JA))).
  { unfold col_sig. cbn. rewrite HS. reflexivity. }
  unfold Spec.pi_universal.pu_th_with. rewrite Hsig.
  unfold Spec.pi_universal.pu_term_values. rewrite ups_objs.
  eapply core; try eassumption.
  intros x Hx. apply in_or_app. left. apply Hincl, Hx.
Qed.

Print Assumptions c4_hyps_syms_proof.
