(* Proofs for piece base-map-id. Statements: Spec/base_map_id.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas are above the proofs. No axioms.
   Imports the proved translation results of Proofs.base_translate
   (qualified, not Imported, to keep its helper names out of scope). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_map_id.
From CqlCoq Require Proofs.base_translate.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Lemmas on association lists.                                        *)
(* ------------------------------------------------------------------ *)

Lemma assoc_has {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list (K * X)) :
  (exists v, In (k, v) l) -> exists v, assoc_lookup K_eq_dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros [v Hin].
  - contradiction.
  - cbn [assoc_lookup]. destruct (K_eq_dec k k') as [Hk|Hne].
    + exists v'. reflexivity.
    + apply IH. destruct Hin as [Heq | Hin].
      * exfalso. injection Heq as Hk _. apply Hne. congruence.
      * exists v. exact Hin.
Qed.

Lemma assoc_none {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list (K * X)) :
  (forall v, ~ In (k, v) l) -> assoc_lookup K_eq_dec k l = None.
Proof.
  induction l as [|[k' v'] l IH]; intro H.
  - reflexivity.
  - cbn [assoc_lookup]. destruct (K_eq_dec k k') as [Hk|Hne].
    + exfalso. apply (H v'). rewrite Hk. left. reflexivity.
    + apply IH. intros w Hw. apply (H w). right. exact Hw.
Qed.

Lemma assoc_map_key {K X Y : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (F : K -> X -> Y) (l : list (K * X)) (k : K) :
  assoc_lookup K_eq_dec k (map (fun p => (fst p, F (fst p) (snd p))) l)
  = option_map (F k) (assoc_lookup K_eq_dec k l).
Proof.
  induction l as [|[k' x] l IH]; cbn [map fst snd assoc_lookup].
  - reflexivity.
  - destruct (K_eq_dec k k') as [Hk|Hne].
    + subst k'. reflexivity.
    + exact IH.
Qed.

Lemma assoc_ident {K : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list K) :
  assoc_lookup K_eq_dec k (map (fun x => (x, x)) l)
  = if mem_dec K_eq_dec k l then Some k else None.
Proof.
  induction l as [|x l IH]; cbn [map assoc_lookup mem_dec].
  - reflexivity.
  - destruct (K_eq_dec k x) as [Hk|Hne].
    + cbn. rewrite Hk. reflexivity.
    + cbn. exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading the identity mapping.                                       *)
(* ------------------------------------------------------------------ *)

Lemma en_img_eq {V Ty En Sym Fk Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y}) (v : V) (S : schema V Ty En Sym Fk Att Obj) (e : En) :
  map_en_img En_eq_dec (map_id v S) e
  = if mem_dec En_eq_dec e (sch_ens S) then Some e else None.
Proof.
  unfold map_en_img, map_id. cbn [map_ens].
  exact (assoc_ident En_eq_dec e (sch_ens S)).
Qed.

Lemma fk_img_eq {V Ty En Sym Fk Att Obj : Type}
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}) (v : V) (S : schema V Ty En Sym Fk Att Obj) (k : Fk) :
  map_fk_img Fk_eq_dec (map_id v S) k
  = option_map (fun d : En * En => (fst d, [k])) (assoc_lookup Fk_eq_dec k (sch_fks S)).
Proof.
  unfold map_fk_img, map_id. cbn [map_fks].
  exact (assoc_map_key Fk_eq_dec (fun k' d => (fst d, [k'])) (sch_fks S) k).
Qed.

Lemma att_img_eq {V Ty En Sym Fk Att Obj : Type}
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y}) (v : V) (S : schema V Ty En Sym Fk Att Obj) (a : Att) :
  map_att_img Att_eq_dec (map_id v S) a
  = option_map (fun d : En * Ty => map_id_att_image v a (fst d)) (assoc_lookup Att_eq_dec a (sch_atts S)).
Proof.
  unfold map_att_img, map_id. cbn [map_atts].
  exact (assoc_map_key Att_eq_dec (fun a' d => map_id_att_image v a' (fst d)) (sch_atts S) a).
Qed.

(* The image of an attribute is a term whose translation substitutes the
   argument for the variable: the attribute's own term, applied to arg. *)
Lemma subst_att_image {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (v : V) (a : Att) (en : En)
  (arg : term V Ty Sym Fk Att Gen Sk Obj) :
  term_subst1 V_eq_dec (@ai_var V Ty En Sym Fk Att Obj (map_id_att_image v a en))
    arg (sch_term_lift (ai_term (map_id_att_image v a en)))
  = t_att a arg.
Proof.
  unfold map_id_att_image. cbn [ai_var ai_term sch_term_lift term_subst1].
  destruct (V_eq_dec v v) as [_|Hne].
  - reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Induction on terms, and the identity on argument lists.            *)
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

(* The inline argument fix of map_trans_term, on a list whose elements
   all translate to themselves, gives the list back. *)
Lemma trans_args_id {V Ty Sym En Fk Att Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
  (M : mapping V Ty Sym En Fk Att En Fk Att Obj)
  (l : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  (forall x, In x l -> map_trans_term V_eq_dec Fk_eq_dec Att_eq_dec M x = tr_ok x) ->
  (fix trans_args (l0 : list (term V Ty Sym Fk Att Gen Sk Obj)) {struct l0}
     : sum (list (term V Ty Sym Fk Att Gen Sk Obj)) (trans_error Fk Att) :=
     match l0 with
     | [] => inl []
     | x :: l' =>
         match map_trans_term V_eq_dec Fk_eq_dec Att_eq_dec M x with
         | tr_err e => inr e
         | tr_ok r =>
             match trans_args l' with
             | inr e => inr e
             | inl rs => inl (r :: rs)
             end
         end
     end) l = inl l.
Proof.
  induction l as [|x l IH]; intro H.
  - reflexivity.
  - simpl. rewrite (H x (or_introl eq_refl)).
    rewrite (IH (fun y Hy => H y (or_intror Hy))).
    reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The three readings.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma map_id_en_img_proof : map_id_en_img.
Proof.
  intros V Ty En Sym Fk Att Obj En_eq_dec v S e.
  exact (en_img_eq En_eq_dec v S e).
Qed.

Lemma map_id_fk_img_proof : map_id_fk_img.
Proof.
  intros V Ty En Sym Fk Att Obj Fk_eq_dec v S k.
  exact (fk_img_eq Fk_eq_dec v S k).
Qed.

Lemma map_id_att_img_proof : map_id_att_img.
Proof.
  intros V Ty En Sym Fk Att Obj Att_eq_dec v S a.
  exact (att_img_eq Att_eq_dec v S a).
Qed.

(* ------------------------------------------------------------------ *)
(* The law.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma map_id_trans_term_proof : map_id_trans_term.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Att_eq_dec v S t.
  revert t.
  refine (term_ind_gen
    (fun t => (forall k, In k (term_fks t) -> has_key (sch_fks S) k) ->
              (forall a, In a (term_atts t) -> has_key (sch_atts S) a) ->
              map_trans_term V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) t = tr_ok t)
    _ _ _ _ _ _ _).
  - (* variable *)
    intros x _ _. cbn [map_trans_term]. reflexivity.
  - (* symbol *)
    intros f args Hargs Hk Ha.
    assert (Hid : forall x, In x args ->
              map_trans_term V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) x = tr_ok x).
    { intros x Hx. rewrite Forall_forall in Hargs.
      apply (Hargs x Hx).
      - intros k Hkx. apply Hk. cbn [term_fks]. apply in_flat_map.
        exists x. split; assumption.
      - intros a Hax. apply Ha. cbn [term_atts]. apply in_flat_map.
        exists x. split; assumption. }
    cbn [map_trans_term].
    rewrite (trans_args_id V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) args Hid).
    reflexivity.
  - (* attribute *)
    intros a arg IH Hk Ha.
    assert (Hat : has_key (sch_atts S) a).
    { apply Ha. cbn [term_atts]. apply in_or_app. right. left. reflexivity. }
    destruct (assoc_has Att_eq_dec a (sch_atts S) Hat) as [d Hd].
    cbn [map_trans_term].
    rewrite (IH (fun k Hkx => Hk k Hkx)
                (fun a' Hax => Ha a' (in_or_app _ _ _ (or_introl Hax)))).
    rewrite (att_img_eq Att_eq_dec v S a), Hd.
    cbn [option_map].
    rewrite (subst_att_image V_eq_dec v a (fst d) arg).
    reflexivity.
  - (* foreign key *)
    intros k arg IH Hk Ha.
    assert (Hfk : has_key (sch_fks S) k).
    { apply Hk. cbn [term_fks]. apply in_or_app. right. left. reflexivity. }
    destruct (assoc_has Fk_eq_dec k (sch_fks S) Hfk) as [d Hd].
    cbn [map_trans_term].
    rewrite (IH (fun k' Hkx => Hk k' (in_or_app _ _ _ (or_introl Hkx)))
                (fun a' Hax => Ha a' Hax)).
    rewrite (fk_img_eq Fk_eq_dec v S k), Hd.
    cbn [option_map apply_path fold_left].
    reflexivity.
  - (* generator *)
    intros g _ _. cbn [map_trans_term]. reflexivity.
  - (* labelled null *)
    intros s _ _. cbn [map_trans_term]. reflexivity.
  - (* external value *)
    intros o ty _ _. cbn [map_trans_term]. reflexivity.
Qed.

(* Undeclared: the translation of a term with an undeclared key is an
   error, by the already proved error lemma of base_translate. *)
Lemma map_id_trans_term_undeclared_proof : map_id_trans_term_undeclared.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Att_eq_dec v S t H.
  apply (Proofs.base_translate.map_trans_term_err_if_missing_proof
           V Ty Sym En Fk Att En Fk Att Gen Sk Obj
           V_eq_dec Fk_eq_dec Att_eq_dec (map_id v S) t).
  destruct H as [[k [Hk Hn]] | [a [Ha Hn]]].
  - left. exists k. split.
    + exact Hk.
    + rewrite (fk_img_eq Fk_eq_dec v S k), (assoc_none Fk_eq_dec k (sch_fks S) Hn).
      reflexivity.
  - right. exists a. split.
    + exact Ha.
    + rewrite (att_img_eq Att_eq_dec v S a), (assoc_none Att_eq_dec a (sch_atts S) Hn).
      reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The five proofs.                                                    *)
(* ------------------------------------------------------------------ *)

Print Assumptions map_id_en_img_proof.
Print Assumptions map_id_fk_img_proof.
Print Assumptions map_id_att_img_proof.
Print Assumptions map_id_trans_term_proof.
Print Assumptions map_id_trans_term_undeclared_proof.
