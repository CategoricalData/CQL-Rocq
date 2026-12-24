(* Proofs for piece base-translate. Statements: Spec/base_translate.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are in the Section below. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_mapping Spec.base_translate.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Helpers.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  (* The argument list of a symbol, translated left to right: the same
     computation as the inline fix inside map_trans_term. *)
  Fixpoint tr_list (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
    : sum (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
        | tr_err e => inr e
        | tr_ok r =>
            match tr_list M l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  (* The inline fix of map_trans_term (copied from the spec) is tr_list. *)
  Lemma args_eq M (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
    (fix trans_args (l0 : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
         {struct l0} : sum (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) (trans_error Fk1 Att1) :=
       match l0 with
       | [] => inl []
       | x :: l' =>
           match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
           | tr_err e => inr e
           | tr_ok r =>
               match trans_args l' with
               | inr e => inr e
               | inl rs => inl (r :: rs)
               end
           end
       end) l = tr_list M l.
  Proof.
    induction l as [|x l' IH]; simpl.
    - reflexivity.
    - rewrite IH.
      destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x) as [r|e].
      + reflexivity.
      + reflexivity.
  Qed.

  (* Equations for map_trans_term. *)
  Lemma eq_sym M f args :
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_sym f args)
    = match tr_list M args with
      | inr e => tr_err e
      | inl rs => tr_ok (t_sym f rs)
      end.
  Proof.
    cbn [map_trans_term].
    rewrite args_eq.
    reflexivity.
  Qed.

  Lemma eq_fk (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (k : Fk1) (arg : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_fk k arg)
    = match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg with
      | tr_err e => tr_err e
      | tr_ok r =>
          match map_fk_img Fk1_eq_dec M k with
          | None => tr_err (te_no_fk_image k)
          | Some (_, path) => tr_ok (apply_path path r)
          end
      end.
  Proof. reflexivity. Qed.

  Lemma eq_att (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (a : Att1) (arg : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_att a arg)
    = match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg with
      | tr_err e => tr_err e
      | tr_ok r =>
          match map_att_img Att1_eq_dec M a with
          | None => tr_err (te_no_att_image a)
          | Some img =>
              tr_ok (term_subst1 V_eq_dec (ai_var img) r
                       (sch_term_lift (ai_term img)))
          end
      end.
  Proof. reflexivity. Qed.

  (* Induction on terms with the property for every argument of a symbol. *)
  Lemma term_ind_loc (P : term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop)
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
      refine ((fix G (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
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

  (* A failing element of a list makes the list translation fail. *)
  Lemma tr_list_has_err M (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
    x e : In x l ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x = tr_err e ->
    exists e', tr_list M l = inr e'.
  Proof.
    induction l as [|y l' IHl]; intros Hin Hx.
    - contradiction.
    - simpl. destruct Hin as [-> | Hin].
      + rewrite Hx. eauto.
      + destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M y) as [r|e'].
        * destruct (IHl Hin Hx) as [e'' He]. rewrite He. eauto.
        * eauto.
  Qed.

  (* An inr from the list traces back to an element that failed. *)
  Lemma tr_list_inr M (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) e :
    tr_list M l = inr e ->
    exists x, In x l /\ map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x = tr_err e.
  Proof.
    induction l as [|y l' IHl]; simpl; intro H.
    - discriminate.
    - destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M y) as [r|e'] eqn:Hy.
      + case_eq (tr_list M l'); [intros rs Hl | intros e'' Hl]; rewrite Hl in H.
        * discriminate.
        * injection H as He. subst e.
          destruct (IHl Hl) as [x [Hin Hx]].
          exists x. split; [right; exact Hin | exact Hx].
      + injection H as <-. exists y. split; [left; reflexivity | exact Hy].
  Qed.

  (* Every list element translates: the list translates. *)
  Lemma tr_list_inl M (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
    (forall x, In x l -> exists r,
       map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x = tr_ok r) ->
    exists rs, tr_list M l = inl rs.
  Proof.
    induction l as [|y l' IHl]; intro H.
    - exists []. reflexivity.
    - destruct (H y (or_introl eq_refl)) as [r Hr].
      destruct (IHl (fun x Hx => H x (or_intror Hx))) as [rs Hrs].
      exists (r :: rs). simpl. rewrite Hr. rewrite Hrs. reflexivity.
  Qed.

  (* Error part: the reported key or attribute really has no image. *)
  Definition err_ok (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (e : trans_error Fk1 Att1) : Prop :=
    match e with
    | te_no_fk_image k => map_fk_img Fk1_eq_dec M k = None
    | te_no_att_image a => map_att_img Att1_eq_dec M a = None
    end.

  Lemma L_error_true (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    forall e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e ->
              err_ok M e.
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t => forall e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e -> err_ok M e)
      _ _ _ _ _ _ _).
    - intros x e H. cbn [map_trans_term] in H. inversion H.
    - intros f args Hargs e H.
      rewrite eq_sym in H.
      destruct (tr_list M args) as [rs|e'] eqn:Hl; try discriminate.
      injection H as He. subst e.
      destruct (tr_list_inr M args e' Hl) as [x [Hin Hx]].
      rewrite Forall_forall in Hargs. exact (Hargs x Hin e' Hx).
    - intros a arg IH e H.
      rewrite eq_att in H.
      case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg);
        [intros r Ha | intros e' Ha]; rewrite Ha in H; simpl in H.
      + destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Hi.
        * inversion H.
        * inversion H. subst e. exact Hi.
      + inversion H. subst e. exact (IH _ Ha).
    - intros k arg IH e H.
      rewrite eq_fk in H.
      case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg);
        [intros r Ha | intros e' Ha]; rewrite Ha in H; simpl in H.
      + destruct (map_fk_img Fk1_eq_dec M k) as [img|] eqn:Hi.
        * destruct img as [en path]. inversion H.
        * inversion H. subst e. exact Hi.
      + inversion H. subst e. exact (IH _ Ha).
    - intros g e H. cbn [map_trans_term] in H. inversion H.
    - intros s e H. cbn [map_trans_term] in H. inversion H.
    - intros o ty e H. cbn [map_trans_term] in H. inversion H.
  Qed.

  (* Membership of a sub-term's keys in the whole symbol's keys. *)
  Lemma sym_fk_in f (args : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) x k :
    In x args -> In k (term_fks x) -> In k (term_fks (t_sym f args)).
  Proof.
    intros Hx Hk. cbn [term_fks]. apply in_flat_map. exists x. split; assumption.
  Qed.

  Lemma sym_att_in f (args : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) x a :
    In x args -> In a (term_atts x) -> In a (term_atts (t_sym f args)).
  Proof.
    intros Hx Ha. cbn [term_atts]. apply in_flat_map. exists x. split; assumption.
  Qed.

  (* Success: every key and attribute has an image, so the term translates. *)
  Lemma L_ok (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    (forall k, In k (term_fks t) -> exists img, map_fk_img Fk1_eq_dec M k = Some img) ->
    (forall a, In a (term_atts t) -> exists img, map_att_img Att1_eq_dec M a = Some img) ->
    exists t', map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t'.
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t => (forall k, In k (term_fks t) -> exists img, map_fk_img Fk1_eq_dec M k = Some img) ->
                (forall a, In a (term_atts t) -> exists img, map_att_img Att1_eq_dec M a = Some img) ->
                exists t', map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t')
      _ _ _ _ _ _ _).
    - intros x _ _. exists (t_var x). reflexivity.
    - intros f args Hargs Hk Ha.
      assert (Hall : forall x, In x args -> exists r,
                map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x = tr_ok r).
      { intros x Hx. rewrite Forall_forall in Hargs.
        exact (Hargs x Hx
          (fun k Hkx => Hk k (sym_fk_in f args x k Hx Hkx))
          (fun a Hax => Ha a (sym_att_in f args x a Hx Hax))). }
      destruct (tr_list_inl M args Hall) as [rs Hrs].
      exists (t_sym f rs). rewrite eq_sym, Hrs. reflexivity.
    - intros a arg IH Hk Ha.
      destruct (IH (fun k Hkx => Hk k Hkx)
                   (fun a' Hax => Ha a' (proj2 (in_app_iff _ _ _) (or_introl Hax))))
        as [t' Ht].
      destruct (Ha a (proj2 (in_app_iff (term_atts arg) [a] a) (or_intror (or_introl eq_refl))))
        as [img Himg].
      exists (term_subst1 V_eq_dec (ai_var img) t' (sch_term_lift (ai_term img))).
      rewrite eq_att, Ht, Himg. reflexivity.
    - intros k arg IH Hk Ha.
      destruct (IH (fun k' Hkx => Hk k' (proj2 (in_app_iff _ _ _) (or_introl Hkx)))
                   (fun a' Hax => Ha a' Hax))
        as [t' Ht].
      destruct (Hk k (proj2 (in_app_iff (term_fks arg) [k] k) (or_intror (or_introl eq_refl))))
        as [img Himg].
      destruct img as [en path].
      exists (apply_path path t').
      rewrite eq_fk, Ht, Himg. reflexivity.
    - intros g _ _. exists (t_gen g). reflexivity.
    - intros s _ _. exists (t_sk s). reflexivity.
    - intros o ty _ _. exists (t_obj o ty). reflexivity.
  Qed.

  (* Failure: some key or attribute of the term has no image, so the
     translation is an error. *)
  Lemma L_err (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
    ((exists k, In k (term_fks t) /\ map_fk_img Fk1_eq_dec M k = None) \/
     (exists a, In a (term_atts t) /\ map_att_img Att1_eq_dec M a = None)) ->
    exists e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e.
  Proof.
    revert t.
    refine (term_ind_loc
      (fun t => ((exists k, In k (term_fks t) /\ map_fk_img Fk1_eq_dec M k = None) \/
                 (exists a, In a (term_atts t) /\ map_att_img Att1_eq_dec M a = None)) ->
                exists e, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_err e)
      _ _ _ _ _ _ _).
    - intros x [[k [Hk _]] | [a [Ha _]]].
      + simpl in Hk. contradiction.
      + simpl in Ha. contradiction.
    - intros f args Hargs [[k [Hk Hn]] | [a [Ha Hn]]].
      + apply in_flat_map in Hk. destruct Hk as [x [Hx Hkx]].
        rewrite Forall_forall in Hargs.
        destruct (Hargs x Hx (or_introl (ex_intro _ k (conj Hkx Hn)))) as [e He].
        destruct (tr_list_has_err M args x e Hx He) as [e' Htl].
        exists e'. rewrite eq_sym, Htl. reflexivity.
      + apply in_flat_map in Ha. destruct Ha as [x [Hx Hax]].
        rewrite Forall_forall in Hargs.
        destruct (Hargs x Hx (or_intror (ex_intro _ a (conj Hax Hn)))) as [e He].
        destruct (tr_list_has_err M args x e Hx He) as [e' Htl].
        exists e'. rewrite eq_sym, Htl. reflexivity.
    - intros a arg IH [[k [Hk Hn]] | [a' [Ha' Hn]]].
      + destruct (IH (or_introl (ex_intro _ k (conj Hk Hn)))) as [e He].
        exists e. rewrite eq_att, He. reflexivity.
      + apply in_app_or in Ha'. destruct Ha' as [Hin | Hin].
        * destruct (IH (or_intror (ex_intro _ a' (conj Hin Hn)))) as [e He].
          exists e. rewrite eq_att, He. reflexivity.
        * destruct Hin as [Heq | []]. subst a'.
          case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg);
            [intros r Ha | intros e' Ha].
          -- exists (te_no_att_image a). rewrite eq_att, Ha. simpl. rewrite Hn. reflexivity.
          -- exists e'. rewrite eq_att, Ha. reflexivity.
    - intros k arg IH [[k' [Hk Hn]] | [a [Ha Hn]]].
      + apply in_app_or in Hk. destruct Hk as [Hin | Hin].
        * destruct (IH (or_introl (ex_intro _ k' (conj Hin Hn)))) as [e He].
          exists e. rewrite eq_fk, He. reflexivity.
        * destruct Hin as [Heq | []]. subst k'.
          case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg);
            [intros r Ha | intros e' Ha].
          -- exists (te_no_fk_image k). rewrite eq_fk, Ha. simpl. rewrite Hn. reflexivity.
          -- exists e'. rewrite eq_fk, Ha. reflexivity.
      + destruct (IH (or_intror (ex_intro _ a (conj Ha Hn)))) as [e He].
        exists e. rewrite eq_fk, He. reflexivity.
    - intros g [[k [Hk _]] | [a [Ha _]]].
      + simpl in Hk. contradiction.
      + simpl in Ha. contradiction.
    - intros s [[k [Hk _]] | [a [Ha _]]].
      + simpl in Hk. contradiction.
      + simpl in Ha. contradiction.
    - intros o ty [[k [Hk _]] | [a [Ha _]]].
      + simpl in Hk. contradiction.
      + simpl in Ha. contradiction.
  Qed.

End Helpers.

(* ------------------------------------------------------------------ *)
(* The three statements.                                               *)
(* ------------------------------------------------------------------ *)

Lemma map_trans_term_error_true_proof : map_trans_term_error_true.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec M t e H.
  exact (@L_error_true V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec Fk1_eq_dec Att1_eq_dec M t e H).
Qed.

Lemma map_trans_term_ok_if_images_proof : map_trans_term_ok_if_images.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec M t Hk Ha.
  exact (@L_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec Fk1_eq_dec Att1_eq_dec M t Hk Ha).
Qed.

Lemma map_trans_term_err_if_missing_proof : map_trans_term_err_if_missing.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec M t H.
  exact (@L_err V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec Fk1_eq_dec Att1_eq_dec M t H).
Qed.

Print Assumptions map_trans_term_error_true_proof.
Print Assumptions map_trans_term_ok_if_images_proof.
Print Assumptions map_trans_term_err_if_missing_proof.
