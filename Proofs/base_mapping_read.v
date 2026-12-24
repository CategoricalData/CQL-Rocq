(* Proofs for piece base-mapping-read. Statements: Spec/base_mapping_read.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Helper lemmas are above the theorems. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping.
From CqlCoq Require Import Spec.base_mapping_read Spec.base_mapping_check.
From CqlCoq Require Import Proofs.base_mapping_check.
From CqlCoq Require Import Proofs.base_instance_read Proofs.base_term_type
  Proofs.base_term Proofs.base_schema_check.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Equality tests.                                                     *)
(* ------------------------------------------------------------------ *)

Section RawEqb.
  Variable Name : Type.
  Variable D : forall x y : Name, {x = y} + {x <> y}.

  Fixpoint args_eqb_ (xs ys : list (Spec.base_instance_read.raw Name)) : bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' =>
        if Spec.base_instance_read.raw_eqb D x y then args_eqb_ xs' ys' else false
    | _, _ => false
    end.

  Lemma raw_eqb_app_ (h h' : Name) (xs ys : list (Spec.base_instance_read.raw Name)) :
    Spec.base_instance_read.raw_eqb D (Spec.base_instance_read.raw_app h xs)
      (Spec.base_instance_read.raw_app h' ys) =
    if D h h' then args_eqb_ xs ys else false.
  Proof. reflexivity. Qed.

  Lemma raw_eqb_ann_ (h a h' a' : Name) :
    Spec.base_instance_read.raw_eqb D (Spec.base_instance_read.raw_ann h a)
      (Spec.base_instance_read.raw_ann h' a') =
    if D h h' then (if D a a' then true else false) else false.
  Proof. reflexivity. Qed.

  Lemma mr_raw_eqb_iff (e f : Spec.base_instance_read.raw Name) :
    Spec.base_instance_read.raw_eqb D e f = true <-> e = f.
  Proof.
    revert f. induction e as [h args IH | h a] using raw_induction_proof; intro f.
    - destruct f as [h' ys | h' a'].
      + rewrite raw_eqb_app_. destruct (D h h') as [E | N].
        * subst h'.
          assert (Ha : forall xs, Forall (fun e => forall f, Spec.base_instance_read.raw_eqb D e f = true <-> e = f) xs ->
                         forall ys, args_eqb_ xs ys = true <-> xs = ys).
          { intros xs Hf. induction Hf as [|x xs Hx Hxs IHa]; intro zs.
            - destruct zs; simpl; split; intro H; try discriminate; try reflexivity.
            - destruct zs as [|z zs]; simpl; [split; intro H; discriminate |].
              destruct (Spec.base_instance_read.raw_eqb D x z) eqn:Ez.
              + apply (proj1 (Hx z)) in Ez. subst z. rewrite IHa. split.
                * intro H. f_equal. exact H.
                * intro H. injection H as H. exact H.
              + split; [intro H; discriminate |].
                intro H. injection H as H1 H2. subst z. rewrite (proj2 (Hx x) eq_refl) in Ez. discriminate. }
          rewrite (Ha args IH ys). split.
          -- intro H. f_equal. exact H.
          -- intro H. injection H as H. exact H.
        * split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
      + split; [intro H; discriminate | intro H; discriminate].
    - destruct f as [h' ys | h' a'].
      + split; [intro H; discriminate | intro H; discriminate].
      + rewrite raw_eqb_ann_. destruct (D h h') as [E | N].
        * destruct (D a a') as [E2 | N2].
          -- subst. split; reflexivity || intros _; reflexivity.
          -- split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
        * split; [intro H; discriminate |]. intro H. injection H as H1 H2. contradiction.
  Qed.

  Lemma mr_name_eqb_iff x y : name_eqb Name D x y = true <-> x = y.
  Proof. unfold name_eqb. destruct (D x y); split; congruence. Qed.

  Lemma mr_oname_eqb_iff x y : oname_eqb Name D x y = true <-> x = y.
  Proof.
    destruct x as [a|], y as [b|]; cbn; try (split; congruence).
    rewrite mr_name_eqb_iff. split; congruence.
  Qed.

  Lemma mr_names_eqb_iff l l' : names_eqb Name D l l' = true <-> l = l'.
  Proof. unfold names_eqb. destruct (list_eq_dec D l l'); split; congruence. Qed.

  Lemma mr_name_pair_eqb_iff p q : name_pair_eqb Name D p q = true <-> p = q.
  Proof. unfold name_pair_eqb. destruct (name_pair_eq_dec D p q); split; congruence. Qed.

  Lemma mr_ra_eqb_iff x y : ra_eqb Name D x y = true <-> x = y.
  Proof.
    destruct x as [v e t], y as [v' e' t']. unfold ra_eqb. cbn.
    rewrite !andb_true_iff, mr_name_eqb_iff, mr_oname_eqb_iff, mr_raw_eqb_iff.
    split.
    - intros [[A B] C]. subst. reflexivity.
    - intro H. injection H as A B C. subst. tauto.
  Qed.

End RawEqb.

(* ------------------------------------------------------------------ *)
(* dup_check_correct.                                                  *)
(* ------------------------------------------------------------------ *)

Section DupCheck.
  Variable Name : Type.
  Variable Obj : Type.
  Variable D : forall x y : Name, {x = y} + {x <> y}.

  Lemma fkc_sound_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (Xe : X -> X -> bool) (Xr : forall a, Xe a a = true)
    (L : list (K * X)) (k : K) (a b : X) :
    Spec.base_schema_check.first_key_conflict Kd Xe [] L = Some (k, a, b) ->
    In (k, a) L /\ In (k, b) L /\ a <> b.
  Proof.
    intro H. eapply sch_fkc_sound; [exact Xr | | | exact H].
    - intros p [].
    - intros p Hp. exact Hp.
  Qed.

  Lemma fkc_none_agree {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (Xe : X -> X -> bool) (Xr : forall a b, Xe a b = true -> a = b)
    (L : list (K * X)) :
    Spec.base_schema_check.first_key_conflict Kd Xe [] L = None -> keys_agree L.
  Proof.
    intro H. pose proof (sch_fkc_none K X Kd Xe Xr L [] H) as Hk.
    simpl in Hk. apply Hk. intros k v1 v2 [].
  Qed.

  Lemma name_eqb_refl x : name_eqb Name D x x = true.
  Proof. apply mr_name_eqb_iff. reflexivity. Qed.

  Lemma dup_check_correct_core :
    forall R : raw_map Name Obj,
    (exists why, dup_check Name Obj D R = Some why) <-> raw_conflict Name Obj R.
  Proof.
    intro R. unfold dup_check, raw_conflict.
    split.
    - intros [why H]. revert H.
      destruct (Spec.base_schema_check.first_key_conflict D (name_eqb Name D) []
                  (raw_ens R)) as [[[k a] b]|] eqn:E1.
      + apply fkc_sound_in in E1 as [A [B C]]; [| exact name_eqb_refl].
        left. exists k, a, b. auto.
      + destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                    (names_eqb Name D) [] (raw_fks R)) as [[[k a] b]|] eqn:E2.
        * apply fkc_sound_in in E2 as [A [B C]].
          -- right; left. exists k, a, b. auto.
          -- intro a0. apply mr_names_eqb_iff. reflexivity.
        * destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                      (ra_eqb Name D) [] (raw_atts R)) as [[[k a] b]|] eqn:E3.
          -- apply fkc_sound_in in E3 as [A [B C]].
             ++ right; right. exists k, a, b. auto.
             ++ intro a0. apply mr_ra_eqb_iff. reflexivity.
          -- intro H. discriminate H.
    - intro Hc.
      destruct (Spec.base_schema_check.first_key_conflict D (name_eqb Name D) []
                  (raw_ens R)) as [[[k a] b]|] eqn:E1.
      + eexists. reflexivity.
      + destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                    (names_eqb Name D) [] (raw_fks R)) as [[[k a] b]|] eqn:E2.
        * eexists. reflexivity.
        * destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                      (ra_eqb Name D) [] (raw_atts R)) as [[[k a] b]|] eqn:E3.
          -- eexists. reflexivity.
          -- exfalso.
             apply fkc_none_agree in E1; [| intros a0 b0; apply mr_name_eqb_iff].
             apply fkc_none_agree in E2; [| intros a0 b0; apply mr_names_eqb_iff].
             apply fkc_none_agree in E3; [| intros a0 b0; apply mr_ra_eqb_iff].
             destruct Hc as [[k [v [v' [A [B C]]]]] | [[k [v [v' [A [B C]]]]] | [k [v [v' [A [B C]]]]]]].
             ++ apply C. exact (E1 _ _ _ A B).
             ++ apply C. exact (E2 _ _ _ A B).
             ++ apply C. exact (E3 _ _ _ A B).
  Qed.

End DupCheck.

Theorem dup_check_correct_proof : Spec.base_mapping_read.dup_check_correct.
Proof.
  unfold Spec.base_mapping_read.dup_check_correct.
  intros Name Obj D R. apply dup_check_correct_core.
Qed.


(* ------------------------------------------------------------------ *)
(* Reading one term: the pieces of infer, each against its meaning.    *)
(* ------------------------------------------------------------------ *)

Section InferProofs.
  Variables Name Obj : Type.
  Variable D : forall x y : Name, {x = y} + {x <> y}.
  Variable OD : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : Name -> Name -> option Obj.
  Variable Dst : schema Name Name Name (cql_sym Name Name) (Name * Name)
                        (Name * Name) Obj.
  Variables var img : Name.

  Local Abbreviation Sym := (cql_sym Name Name).
  Local Abbreviation FK := (Name * Name)%type.
  Local Abbreviation tm := (sch_term Name Name Sym FK FK Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw := (Spec.base_instance_read.raw Name).
  Local Abbreviation rdg := (tm * option srt * srt)%type.
  Local Abbreviation IE := (infer_error Name Obj).
  Local Abbreviation tys := (sig_sorts (ts_sig (sch_ts Dst))).
  Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Dst))).
  Local Abbreviation ens := (sch_ens Dst).
  Local Abbreviation fks := (sch_fks Dst).
  Local Abbreviation atts := (sch_atts Dst).
  Local Abbreviation SEQ := (srt_eqb Name D).
  Local Abbreviation FKD := (name_pair_eq_dec D).
  Local Abbreviation SYD := (csym_eq_dec D).
  Local Abbreviation RES := (rres IE (list rdg)).
  Local Abbreviation RDG := (reading Name Obj D parse Dst var img).
  Local Abbreviation ARD := (args_reading Name Obj D parse Dst var img).
  Local Abbreviation INF := (infer Name Obj D OD parse Dst var img).

  Lemma mr_srt_iff (a b : srt) : SEQ a b = true <-> a = b.
  Proof.
    destruct a as [x|x], b as [y|y]; unfold srt_eqb, name_eqb;
      try (split; discriminate).
    - destruct (D x y); split; congruence.
    - destruct (D x y); split; congruence.
  Qed.

  Lemma mr_osrt_iff (a b : option srt) : osrt_eqb Name D a b = true <-> a = b.
  Proof.
    destruct a as [s|], b as [s'|]; cbn; try (split; congruence).
    rewrite mr_srt_iff. split; congruence.
  Qed.

  Lemma mr_tm_iff (t u : tm) : tm_eqb Name Obj D OD t u = true <-> t = u.
  Proof.
    exact (term_eqb_correct_proof Name Name Sym FK FK Empty_set Empty_set Obj
             D D SYD FKD FKD Spec.base_typeside_check.empty_eq_dec
             Spec.base_typeside_check.empty_eq_dec OD t u).
  Qed.

  Lemma mr_rdg_iff (y z : rdg) : rdg_eqb Name Obj D OD y z = true <-> y = z.
  Proof.
    destruct y as [[t a] s], z as [[t' a'] s']. unfold rdg_eqb, rg_tm, rg_asn, rg_srt.
    cbn [fst snd]. rewrite !andb_true_iff, mr_tm_iff, mr_osrt_iff, mr_srt_iff.
    split.
    - intros [[A B] C]. subst. reflexivity.
    - intro H. injection H as A B C. subst. tauto.
  Qed.

  Lemma mr_agree_iff (a : option srt) :
    agree Name D img a = true <-> agrees Name img a.
  Proof.
    destruct a as [s|]; unfold agree, agrees; cbn.
    - rewrite mr_srt_iff. split; [intro H; right; congruence | intros [H|H]; congruence].
    - split; [intros _; left; reflexivity | intros _; reflexivity].
  Qed.

  Lemma mr_agree2_agrees a b :
    agrees Name img a -> agrees Name img b -> agree2 Name D a b = true.
  Proof.
    intros [Ha|Ha] [Hb|Hb]; subst; try reflexivity.
    change (SEQ (s_en img) (s_en img) = true). apply mr_srt_iff. reflexivity.
  Qed.

  (* Every reading of e at exp has sort exp. *)
  Lemma reading_sort e exp t a s : RDG e exp t a s -> s = exp.
  Proof.
    intro H. inversion H; subst; reflexivity.
  Qed.

  Lemma extend_in (l : list (list rdg)) (ty : Name) (z : list rdg) (o : list rdg) :
    In o (extend Name Obj D l ty z) <->
    exists old y, o = old ++ [y] /\ In old l /\ In y z /\
                  SEQ (rg_srt y) (s_ty ty) = true.
  Proof.
    unfold extend. rewrite in_flat_map. split.
    - intros [old [Hold Ho]]. apply in_map_iff in Ho as [y [Hy Hf]].
      apply filter_In in Hf as [Hz Hs].
      exists old, y. split; [symmetry; exact Hy | split; [exact Hold | split; assumption]].
    - intros [old [y [-> [Hold [Hz Hs]]]]]. exists old. split; [exact Hold |].
      apply in_map_iff. exists y. split; [reflexivity |].
      apply filter_In. split; assumption.
  Qed.

  (* ---- the pieces of infer, with the recursive reader R as parameter ---- *)

  Definition Sound (R : rw -> srt -> RES) (x : rw) : Prop :=
    forall exp z, R x exp = r_ok z ->
      NoDup z /\ forall t a s, In (t, a, s) z <-> RDG x exp t a s.

  Definition go_ (R : rw -> srt -> RES) (dom : list Name) (e : rw)
    : nat -> list rw -> list (list rdg) -> rres IE (list (list rdg)) :=
    fix go (i : nat) (xs : list rw) (l : list (list rdg)) {struct xs}
      : rres IE (list (list rdg)) :=
      match xs with
      | [] => r_ok l
      | x :: xs' =>
          match nth_error dom i with
          | None => r_err (ie_too_many_args e)
          | Some ty =>
              match R x (s_ty ty) with
              | r_err why => r_err why
              | r_ok z => go (Datatypes.S i) xs' (extend Name Obj D l ty z)
              end
          end
      end.

  Definition over_syms_ (R : rw -> srt -> RES) (h : Name) (args : list rw)
      (exp : srt) (e : rw)
    : list (Sym * (list Name * Name)) -> RES :=
    fix over_syms (ents : list (Sym * (list Name * Name))) : RES :=
      match ents with
      | [] => r_ok []
      | (ss, (dom, cod)) :: ents' =>
          if D (fst ss) h then
            match go_ R dom e 0 args [[]] with
            | r_err why => r_err why
            | r_ok outs =>
                match over_syms ents' with
                | r_err why => r_err why
                | r_ok rest =>
                    r_ok (sym_readings Name Obj D var img ss dom cod args exp outs
                          ++ rest)
                end
            end
          else over_syms ents'
      end.

  Definition fk_res_ (R : rw -> srt -> RES) (h : Name) (x : rw) (exp : srt)
      (en : Name) : RES :=
    match assoc_lookup FKD (en, h) fks with
    | Some (src, tgt) =>
        match R x (s_en src) with
        | r_err why => r_err why
        | r_ok z => r_ok (fk_readings Name Obj D var img (en, h) src tgt x exp z)
        end
    | None => r_ok []
    end.

  Definition att_res_ (R : rw -> srt -> RES) (h : Name) (x : rw) (exp : srt)
      (en : Name) : RES :=
    match assoc_lookup FKD (en, h) atts with
    | Some (src, ty) =>
        match R x (s_en src) with
        | r_err why => r_err why
        | r_ok z => r_ok (att_readings Name Obj D var img (en, h) src ty x exp z)
        end
    | None => r_ok []
    end.

  Definition over_ens_ (R : rw -> srt -> RES) (h : Name) (x : rw) (exp : srt)
    : list Name -> RES :=
    fix over_ens (es : list Name) : RES :=
      match es with
      | [] => r_ok []
      | en :: es' =>
          match fk_res_ R h x exp en with
          | r_err why => r_err why
          | r_ok fcs =>
              match att_res_ R h x exp en with
              | r_err why => r_err why
              | r_ok acs =>
                  match over_ens es' with
                  | r_err why => r_err why
                  | r_ok rest => r_ok (fcs ++ acs ++ rest)
                  end
              end
          end
      end.

  Definition fa_ (R : rw -> srt -> RES) (h : Name) (args : list rw) (exp : srt)
    : RES :=
    match args with
    | [x] => over_ens_ R h x exp ens
    | _ => r_ok []
    end.

  Definition is_var_ (h : Name) (args : list rw) : bool :=
    if D h var then match args with [] => true | _ => false end else false.

  Definition sym_res_ (R : rw -> srt -> RES) (h : Name) (args : list rw)
      (exp : srt) : RES :=
    if is_var_ h args then
      r_ok (if SEQ exp (s_en img) then [(t_var var, Some exp, exp)] else [])
    else over_syms_ R h args exp (Spec.base_instance_read.raw_app h args)
           (Spec.base_instance_read.first_entries SYD syms).

  Definition pcs_ (h : Name) (args : list rw) (exp : srt) (pre : list rdg)
    : list rdg :=
    match args with
    | [] =>
        if D h var then []
        else match pre with
             | [] => prim_readings Name Obj D parse Dst h exp
             | _ => []
             end
    | _ => []
    end.

  Definition app_ (R : rw -> srt -> RES) (h : Name) (args : list rw) (exp : srt)
    : RES :=
    match sym_res_ R h args exp with
    | r_err why => r_err why
    | r_ok scs =>
        match fa_ R h args exp with
        | r_err why => r_err why
        | r_ok facs =>
            r_ok (Spec.base_instance_read.dedup (rdg_eqb Name Obj D OD)
                    (scs ++ facs ++ pcs_ h args exp (scs ++ facs)))
        end
    end.

  Lemma infer_app (h : Name) (args : list rw) (exp : srt) :
    INF (Spec.base_instance_read.raw_app h args) exp = app_ INF h args exp.
  Proof. reflexivity. Qed.

  Lemma infer_ann (h a : Name) (exp : srt) :
    INF (Spec.base_instance_read.raw_ann h a) exp =
      if mem_dec D a tys then
        match parse a h with
        | None => r_err (ie_parse_failed a h)
        | Some v =>
            r_ok (if SEQ exp (s_ty a) then [(t_obj v a, None, s_ty a)] else [])
        end
      else r_err (ie_annot_not_type a).
  Proof. reflexivity. Qed.

  Lemma go_nil R dom e i l : go_ R dom e i [] l = r_ok l.
  Proof. reflexivity. Qed.

  Lemma go_cons R dom e i x xs l :
    go_ R dom e i (x :: xs) l =
      match nth_error dom i with
      | None => r_err (ie_too_many_args e)
      | Some ty =>
          match R x (s_ty ty) with
          | r_err why => r_err why
          | r_ok z => go_ R dom e (Datatypes.S i) xs (extend Name Obj D l ty z)
          end
      end.
  Proof. reflexivity. Qed.

  Lemma over_syms_nil R h args exp e : over_syms_ R h args exp e [] = r_ok [].
  Proof. reflexivity. Qed.

  Lemma over_syms_cons R h args exp e ss dom cod ents :
    over_syms_ R h args exp e ((ss, (dom, cod)) :: ents) =
      if D (fst ss) h then
        match go_ R dom e 0 args [[]] with
        | r_err why => r_err why
        | r_ok outs =>
            match over_syms_ R h args exp e ents with
            | r_err why => r_err why
            | r_ok rest =>
                r_ok (sym_readings Name Obj D var img ss dom cod args exp outs ++ rest)
            end
        end
      else over_syms_ R h args exp e ents.
  Proof. reflexivity. Qed.

  Lemma over_ens_nil R h x exp : over_ens_ R h x exp [] = r_ok [].
  Proof. reflexivity. Qed.

  Lemma over_ens_cons R h x exp en es :
    over_ens_ R h x exp (en :: es) =
      match fk_res_ R h x exp en with
      | r_err why => r_err why
      | r_ok fcs =>
          match att_res_ R h x exp en with
          | r_err why => r_err why
          | r_ok acs =>
              match over_ens_ R h x exp es with
              | r_err why => r_err why
              | r_ok rest => r_ok (fcs ++ acs ++ rest)
              end
          end
      end.
  Proof. reflexivity. Qed.

  (* ---- the readings of a list of arguments ---- *)

  Lemma ard_nil_inv dom os : ARD [] dom os -> os = [].
  Proof. intros H. inversion H. reflexivity. Qed.

  Lemma ard_cons_inv x xs ty dom os :
    ARD (x :: xs) (ty :: dom) os ->
    exists t a os', os = (t, a, s_ty ty) :: os' /\
      RDG x (s_ty ty) t a (s_ty ty) /\ ARD xs dom os'.
  Proof.
    intros H. inversion H.
    eexists. eexists. eexists. split; [reflexivity |]. split; eassumption.
  Qed.

  Lemma go_spec (R : rw -> srt -> RES) (dom : list Name) (e : rw)
      (xs : list rw) :
    Forall (Sound R) xs ->
    forall i l l', go_ R dom e i xs l = r_ok l' ->
      forall o, In o l' <->
        exists o0 os, o = o0 ++ os /\ In o0 l /\ ARD xs (skipn i dom) os.
  Proof.
    intros HF. induction HF as [|x xs Hx HF IH]; intros i l l' H o.
    - rewrite go_nil in H. injection H as <-. split.
      + intros Ho. exists o, []. split; [symmetry; apply app_nil_r |].
        split; [exact Ho | constructor].
      + intros [o0 [os [-> [Ho Ha]]]]. rewrite (ard_nil_inv _ _ Ha), app_nil_r.
        exact Ho.
    - revert H. rewrite go_cons.
      destruct (nth_error dom i) as [ty|] eqn:Hn; [| intro H; discriminate H].
      destruct (R x (s_ty ty)) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H.
      pose proof (IH (Datatypes.S i) _ _ H o) as IHo.
      pose proof (Hx _ _ Hr) as [_ Hz].
      rewrite IHo. rewrite (nth_skipn dom i ty Hn).
      split.
      + intros [o0 [os [-> [Hin Ha]]]].
        apply extend_in in Hin as [old [y [-> [Hold [Hy Hs]]]]].
        exists old, (y :: os). split; [rewrite <- app_assoc; reflexivity |].
        split; [exact Hold |].
        destruct y as [[t a] s]. unfold rg_srt in Hs. cbn [snd] in Hs.
        apply mr_srt_iff in Hs. subst s.
        econstructor; [apply Hz; exact Hy | exact Ha].
      + intros [o0 [os [-> [Hin Ha]]]].
        destruct (ard_cons_inv _ _ _ _ _ Ha) as [t [a [os' [-> [Hrd Ha']]]]].
        exists (o0 ++ [(t, a, s_ty ty)]), os'. split;
          [rewrite <- app_assoc; reflexivity |].
        split; [| exact Ha'].
        apply extend_in. exists o0, (t, a, s_ty ty).
        split; [reflexivity |]. split; [exact Hin |]. split.
        * apply Hz. exact Hrd.
        * apply mr_srt_iff. reflexivity.
  Qed.

  Lemma sym_readings_in ss dom cod args exp (L : list (list rdg)) c :
    In c (sym_readings Name Obj D var img ss dom cod args exp L) <->
    exists o r0, In o L /\ merge_asn Name Obj D img o = Some r0 /\
      exp = s_ty cod /\
      agrees Name img (mark_heads Name D var r0 args dom) /\
      c = (t_sym ss (map rg_tm o), mark_heads Name D var r0 args dom, s_ty cod).
  Proof.
    unfold sym_readings. rewrite in_flat_map. split.
    - intros [o [Ho Hc]]. cbv beta in Hc.
      destruct (merge_asn Name Obj D img o) as [r0|] eqn:Hm; [| contradiction].
      cbv zeta in Hc.
      destruct (SEQ exp (s_ty cod)
                && agree Name D img (mark_heads Name D var r0 args dom)) eqn:Hb;
        [| contradiction].
      rewrite andb_true_iff in Hb. destruct Hb as [H1 H2].
      apply mr_srt_iff in H1. apply mr_agree_iff in H2.
      destruct Hc as [<- | []].
      exists o, r0. split; [exact Ho |]. split; [exact Hm |].
      split; [exact H1 |]. split; [exact H2 | reflexivity].
    - intros [o [r0 [Ho [Hm [Hexp [Hag ->]]]]]].
      exists o. split; [exact Ho |]. cbv beta. rewrite Hm. cbv zeta.
      pose proof (proj2 (mr_srt_iff _ _) Hexp) as H1.
      pose proof (proj2 (mr_agree_iff _) Hag) as H2.
      rewrite H1, H2. simpl. left. reflexivity.
  Qed.

  Definition gen_rd (mkt : tm -> tm) (src : Name) (rs : srt) (x : rw)
      (exp : srt) (z : list rdg) : list rdg :=
    flat_map
      (fun y =>
         match head_asn Name D var x (rg_asn y) (s_en src) with
         | None => []
         | Some r2 =>
             if SEQ exp rs && SEQ (rg_srt y) (s_en src) && agree Name D img r2
             then [(mkt (rg_tm y), r2, rs)] else []
         end)
      z.

  Lemma gen_rd_in mkt src rs x exp z c :
    In c (gen_rd mkt src rs x exp z) <->
    exists t a r2, In (t, a, s_en src) z /\
      head_asn Name D var x a (s_en src) = Some r2 /\ exp = rs /\
      agrees Name img r2 /\ c = (mkt t, r2, rs).
  Proof.
    unfold gen_rd. rewrite in_flat_map. split.
    - intros [y [Hy Hc]]. cbv beta in Hc. destruct y as [[t a] s].
      cbn [rg_asn rg_tm rg_srt fst snd] in Hc.
      destruct (head_asn Name D var x a (s_en src)) as [r2|] eqn:Hh;
        [| contradiction].
      destruct (SEQ exp rs && SEQ s (s_en src) && agree Name D img r2) eqn:Hb;
        [| contradiction].
      rewrite !andb_true_iff in Hb. destruct Hb as [[H1 H2] H3].
      apply mr_srt_iff in H1. apply mr_srt_iff in H2. apply mr_agree_iff in H3.
      subst s. destruct Hc as [<- | []].
      exists t, a, r2. split; [exact Hy |]. split; [exact Hh |].
      split; [exact H1 |]. split; [exact H3 | reflexivity].
    - intros [t [a [r2 [Hy [Hh [Hexp [Hag ->]]]]]]].
      exists (t, a, s_en src). split; [exact Hy |].
      cbv beta. cbn [rg_asn rg_tm rg_srt fst snd]. rewrite Hh.
      pose proof (proj2 (mr_srt_iff _ _) Hexp) as H1.
      pose proof (proj2 (mr_srt_iff (s_en src) (s_en src)) eq_refl) as H2.
      pose proof (proj2 (mr_agree_iff _) Hag) as H3.
      rewrite H1, H2, H3. simpl. left. reflexivity.
  Qed.

  Lemma fk_readings_gen k src tgt x exp z :
    fk_readings Name Obj D var img k src tgt x exp z =
      gen_rd (fun t => t_fk k t) src (s_en tgt) x exp z.
  Proof. reflexivity. Qed.

  Lemma att_readings_gen k src ty x exp z :
    att_readings Name Obj D var img k src ty x exp z =
      gen_rd (fun t => t_att k t) src (s_ty ty) x exp z.
  Proof. reflexivity. Qed.

  Lemma ga_branch R x (Hx : Sound R x) src mkt rs exp z :
    R x (s_en src) = r_ok z -> forall c,
    In c (gen_rd mkt src rs x exp z) <->
    exists t a r2, RDG x (s_en src) t a (s_en src) /\
      head_asn Name D var x a (s_en src) = Some r2 /\ exp = rs /\
      agrees Name img r2 /\ c = (mkt t, r2, rs).
  Proof.
    intros Hr c. destruct (Hx _ _ Hr) as [_ Hz]. rewrite gen_rd_in.
    split.
    - intros [t [a [r2 [Hin Hrest]]]]. exists t, a, r2.
      split; [apply Hz; exact Hin | exact Hrest].
    - intros [t [a [r2 [Hrd Hrest]]]]. exists t, a, r2.
      split; [apply Hz; exact Hrd | exact Hrest].
  Qed.

  Definition fk_alt (h : Name) (x : rw) (exp : srt) (en : Name) (c : rdg) : Prop :=
    exists src tgt t a r2,
      assoc_lookup FKD (en, h) fks = Some (src, tgt) /\
      RDG x (s_en src) t a (s_en src) /\
      head_asn Name D var x a (s_en src) = Some r2 /\ exp = s_en tgt /\
      agrees Name img r2 /\ c = (t_fk (en, h) t, r2, s_en tgt).

  Definition att_alt (h : Name) (x : rw) (exp : srt) (en : Name) (c : rdg) : Prop :=
    exists src ty t a r2,
      assoc_lookup FKD (en, h) atts = Some (src, ty) /\
      RDG x (s_en src) t a (s_en src) /\
      head_asn Name D var x a (s_en src) = Some r2 /\ exp = s_ty ty /\
      agrees Name img r2 /\ c = (t_att (en, h) t, r2, s_ty ty).

  Lemma fk_res_spec R h x exp en (Hx : Sound R x) fcs :
    fk_res_ R h x exp en = r_ok fcs ->
    forall c, In c fcs <-> fk_alt h x exp en c.
  Proof.
    unfold fk_res_. intros H c. revert H.
    destruct (assoc_lookup FKD (en, h) fks) as [[src tgt]|] eqn:Hl.
    - destruct (R x (s_en src)) as [z|why] eqn:Hr; [| intro H; discriminate H].
      intro H. injection H as <-.
      rewrite fk_readings_gen, (ga_branch R x Hx src _ (s_en tgt) exp z Hr c).
      split.
      + intros [t [a [r2 [Hrd [Hh [He [Hag Hc]]]]]]].
        exists src, tgt, t, a, r2. split; [exact Hl |].
        split; [exact Hrd |]. split; [exact Hh |]. split; [exact He |].
        split; [exact Hag | exact Hc].
      + intros [src' [tgt' [t [a [r2 [Hs [Hrd [Hh [He [Hag Hc]]]]]]]]]].
        rewrite Hl in Hs; injection Hs as E1 E2; subst src' tgt'.
        exists t, a, r2. split; [exact Hrd |]. split; [exact Hh |].
        split; [exact He |]. split; [exact Hag | exact Hc].
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [tgt [t [a [r2 [Hs _]]]]]]. rewrite Hl in Hs. discriminate Hs.
  Qed.

  Lemma att_res_spec R h x exp en (Hx : Sound R x) acs :
    att_res_ R h x exp en = r_ok acs ->
    forall c, In c acs <-> att_alt h x exp en c.
  Proof.
    unfold att_res_. intros H c. revert H.
    destruct (assoc_lookup FKD (en, h) atts) as [[src ty]|] eqn:Hl.
    - destruct (R x (s_en src)) as [z|why] eqn:Hr; [| intro H; discriminate H].
      intro H. injection H as <-.
      rewrite att_readings_gen, (ga_branch R x Hx src _ (s_ty ty) exp z Hr c).
      split.
      + intros [t [a [r2 [Hrd [Hh [He [Hag Hc]]]]]]].
        exists src, ty, t, a, r2. split; [exact Hl |].
        split; [exact Hrd |]. split; [exact Hh |]. split; [exact He |].
        split; [exact Hag | exact Hc].
      + intros [src' [ty' [t [a [r2 [Hs [Hrd [Hh [He [Hag Hc]]]]]]]]]].
        rewrite Hl in Hs; injection Hs as E1 E2; subst src' ty'.
        exists t, a, r2. split; [exact Hrd |]. split; [exact Hh |].
        split; [exact He |]. split; [exact Hag | exact Hc].
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [ty [t [a [r2 [Hs _]]]]]]. rewrite Hl in Hs. discriminate Hs.
  Qed.

  Lemma over_ens_spec R h x exp (Hx : Sound R x) :
    forall es res, over_ens_ R h x exp es = r_ok res ->
      forall c, In c res <->
        exists en, In en es /\ (fk_alt h x exp en c \/ att_alt h x exp en c).
  Proof.
    intros es. induction es as [|en es IH]; intros res H c.
    - rewrite over_ens_nil in H. injection H as <-. simpl.
      split; [intros [] | intros [en [[] _]]].
    - revert H. rewrite over_ens_cons.
      destruct (fk_res_ R h x exp en) as [fcs|why] eqn:Hf;
        [| intro H; discriminate H].
      destruct (att_res_ R h x exp en) as [acs|why] eqn:Ha;
        [| intro H; discriminate H].
      destruct (over_ens_ R h x exp es) as [rest|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (fk_res_spec R h x exp en Hx fcs Hf) as Hfs.
      pose proof (att_res_spec R h x exp en Hx acs Ha) as Has.
      assert (Ihs : forall c, In c rest <->
        exists en, In en es /\ (fk_alt h x exp en c \/ att_alt h x exp en c)).
      { exact (IH rest eq_refl). }
      rewrite !in_app_iff. split.
      + intros [Hc | [Hc | Hc]].
        * exists en. split; [left; reflexivity | left; apply Hfs; exact Hc].
        * exists en. split; [left; reflexivity | right; apply Has; exact Hc].
        * apply Ihs in Hc as [en' [Hin Hr']].
          exists en'. split; [right; exact Hin | exact Hr'].
      + intros [en' [[E | Hin] Halt]].
        * subst en'. destruct Halt as [Hk | Ha'].
          -- left. apply Hfs. exact Hk.
          -- right. left. apply Has. exact Ha'.
        * right. right. apply Ihs. exists en'. split; assumption.
  Qed.

  Lemma fa_spec R h args exp facs :
    Forall (Sound R) args -> fa_ R h args exp = r_ok facs ->
    forall c, In c facs <->
      exists x, args = [x] /\
        exists en, In en ens /\ (fk_alt h x exp en c \/ att_alt h x exp en c).
  Proof.
    intros HF H c. destruct args as [|x [|y args']]; cbn [fa_] in H.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x [Hx _]]. discriminate Hx.
    - pose proof (Forall_inv HF) as Hx.
      rewrite (over_ens_spec R h x exp Hx ens facs H c). split.
      + intros [en Hen]. exists x. split; [reflexivity |]. exists en. exact Hen.
      + intros [x' [Ex [en Hen]]]. injection Ex as Ex. subst x'.
        exists en. exact Hen.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x' [Hx _]]. discriminate Hx.
  Qed.

  Definition syms_prop (h : Name) (args : list rw) (exp : srt)
      (ents : list (Sym * (list Name * Name))) (res : list rdg) : Prop :=
    forall c, In c res <->
      exists ss dom cod outs r0,
        In (ss, (dom, cod)) ents /\ fst ss = h /\ ARD args dom outs /\
        merge_asn Name Obj D img outs = Some r0 /\ exp = s_ty cod /\
        agrees Name img (mark_heads Name D var r0 args dom) /\
        c = (t_sym ss (map rg_tm outs), mark_heads Name D var r0 args dom,
             s_ty cod).

  Lemma over_syms_spec (R : rw -> srt -> RES) (h : Name) (args : list rw)
      (exp : srt) (e : rw) :
    Forall (Sound R) args ->
    forall ents res, over_syms_ R h args exp e ents = r_ok res ->
      syms_prop h args exp ents res.
  Proof.
    intros HF ents. induction ents as [|[ss [dom cod]] ents IH]; intros res H c.
    - rewrite over_syms_nil in H. injection H as <-. simpl.
      split; [intros [] | intros [ss [dom [cod [outs [r0 [[] _]]]]]]].
    - revert H. rewrite over_syms_cons.
      destruct (D (fst ss) h) as [E | N].
      + destruct (go_ R dom e 0 args [[]]) as [outs|why] eqn:Hg;
          [| intro H; discriminate H].
        destruct (over_syms_ R h args exp e ents) as [rest|why] eqn:Hr;
          [| intro H; discriminate H].
        intro H. injection H as <-.
        pose proof (go_spec R dom e args HF 0 [[]] outs Hg) as Gs.
        assert (Ihs : syms_prop h args exp ents rest).
        { exact (IH rest eq_refl). }
        rewrite in_app_iff, sym_readings_in. split.
        * intros [[o [r0 [Ho [Hm [Hk [Hag Hc]]]]]] | Hc].
          -- apply Gs in Ho as [o0 [os [-> [Ho0 Hos]]]].
             simpl in Ho0. destruct Ho0 as [<- | []]. simpl in Hos.
             exists ss, dom, cod, os, r0. split; [left; reflexivity |].
             split; [exact E |]. split; [exact Hos |]. split; [exact Hm |].
             split; [exact Hk |]. split; [exact Hag |]. exact Hc.
          -- apply Ihs in Hc as [ss' [dom' [cod' [outs' [r0 Hr']]]]].
             exists ss', dom', cod', outs', r0.
             destruct Hr' as [Hin Hr']. split; [right; exact Hin | exact Hr'].
        * intros [ss' [dom' [cod' [outs' [r0 [[Heq | Hin] [Hn [Hos [Hm [Hk [Hag Hc]]]]]]]]]]].
          -- left. injection Heq as H1 H2 H3. subst ss' dom' cod'.
             exists outs', r0. split.
             ++ apply Gs. exists [], outs'. split; [reflexivity |].
                split; [left; reflexivity | exact Hos].
             ++ split; [exact Hm |]. split; [exact Hk |]. split; [exact Hag | exact Hc].
          -- right. apply Ihs. exists ss', dom', cod', outs', r0.
             split; [exact Hin |]. split; [exact Hn |]. split; [exact Hos |].
             split; [exact Hm |]. split; [exact Hk |]. split; [exact Hag | exact Hc].
      + intro H.
        assert (Ihs : syms_prop h args exp ents res).
        { exact (IH res H). }
        rewrite (Ihs c). split.
        * intros [ss' [dom' [cod' [outs' [r0 [Hin Hr]]]]]].
          exists ss', dom', cod', outs', r0. split; [right; exact Hin | exact Hr].
        * intros [ss' [dom' [cod' [outs' [r0 [[Heq | Hin] Hr]]]]]].
          -- exfalso. injection Heq as H1 H2 H3. subst ss' dom' cod'.
             destruct Hr as [Hn _]. apply N. exact Hn.
          -- exists ss', dom', cod', outs', r0. split; assumption.
  Qed.

  Lemma prim_in h exp c :
    In c (prim_readings Name Obj D parse Dst h exp) <->
    exists ty v, In ty tys /\ exp = s_ty ty /\ parse ty h = Some v /\
                 c = (t_obj v ty, None, s_ty ty).
  Proof.
    unfold prim_readings. rewrite in_flat_map. split.
    - intros [ty [Hty Hc]]. cbv beta in Hc.
      destruct (SEQ exp (s_ty ty)) eqn:Hs; [| contradiction].
      destruct (parse ty h) as [v|] eqn:Hp; [| contradiction].
      destruct Hc as [<- | []]. apply mr_srt_iff in Hs.
      exists ty, v. split; [exact Hty |]. split; [exact Hs |].
      split; [exact Hp | reflexivity].
    - intros [ty [v [Hty [He [Hp ->]]]]]. exists ty. split; [exact Hty |].
      cbv beta. rewrite (proj2 (mr_srt_iff _ _) He), Hp. left. reflexivity.
  Qed.

  Lemma is_var_iff h args : is_var_ h args = true <-> h = var /\ args = [].
  Proof.
    unfold is_var_. destruct (D h var) as [E|N]; destruct args as [|a args'];
      split; intro H; try discriminate H; try tauto;
      try (destruct H as [H1 H2]; try discriminate H2; try contradiction).
  Qed.

  (* ---- the variable, else the symbols named h ---- *)

  Lemma sym_res_spec R h args exp scs :
    Forall (Sound R) args -> sym_res_ R h args exp = r_ok scs ->
    forall c, In c scs <->
      (h = var /\ args = [] /\ exp = s_en img /\ c = (t_var var, Some exp, exp)) \/
      (~ (h = var /\ args = []) /\
       exists ss dom cod outs r0,
         maps_to syms ss (dom, cod) /\ fst ss = h /\ ARD args dom outs /\
         merge_asn Name Obj D img outs = Some r0 /\ exp = s_ty cod /\
         agrees Name img (mark_heads Name D var r0 args dom) /\
         c = (t_sym ss (map rg_tm outs), mark_heads Name D var r0 args dom,
              s_ty cod)).
  Proof.
    intros HF H c. unfold sym_res_ in H.
    destruct (is_var_ h args) eqn:Hv.
    - apply is_var_iff in Hv as [-> ->]. injection H as <-.
      destruct (SEQ exp (s_en img)) eqn:Hs.
      + apply mr_srt_iff in Hs. split.
        * intros [<- | []]. left. split; [reflexivity |]. split; [reflexivity |].
          split; [exact Hs | reflexivity].
        * intros [[_ [_ [_ ->]]] | [Hn _]].
          -- left. reflexivity.
          -- exfalso. apply Hn. split; reflexivity.
      + split; [intros [] |].
        intros [[_ [_ [He _]]] | [Hn _]].
        * rewrite (proj2 (mr_srt_iff _ _) He) in Hs. discriminate Hs.
        * exfalso. apply Hn. split; reflexivity.
    - assert (Hn : ~ (h = var /\ args = [])).
      { intro Hc. apply is_var_iff in Hc. rewrite Hc in Hv. discriminate Hv. }
      rewrite (over_syms_spec R h args exp _ HF _ _ H c). split.
      + intros [ss [dom [cod [outs [r0 [Hin Hr]]]]]]. right. split; [exact Hn |].
        exists ss, dom, cod, outs, r0.
        split; [exact (proj1 (first_entries_spec SYD syms ss (dom, cod)) Hin) | exact Hr].
      + intros [[E1 [E2 _]] | [_ [ss [dom [cod [outs [r0 [Hm Hr]]]]]]]].
        * exfalso. apply Hn. split; assumption.
        * exists ss, dom, cod, outs, r0.
          split; [exact (proj2 (first_entries_spec SYD syms ss (dom, cod)) Hm) | exact Hr].
  Qed.

  Lemma nil_of_no_in' {A : Type} (l : list A) : (forall x, ~ In x l) -> l = [].
  Proof.
    destruct l as [|a l]; [reflexivity |]. intro H. exfalso.
    apply (H a). left. reflexivity.
  Qed.

  Lemma app_spec R h args exp cs :
    Forall (Sound R) args -> app_ R h args exp = r_ok cs ->
    NoDup cs /\ forall t a s,
      In (t, a, s) cs <-> RDG (Spec.base_instance_read.raw_app h args) exp t a s.
  Proof.
    intros HF H. unfold app_ in H. revert H.
    destruct (sym_res_ R h args exp) as [scs|why] eqn:Hs;
      [| intro H; discriminate H].
    destruct (fa_ R h args exp) as [facs|why] eqn:Hf;
      [| intro H; discriminate H].
    intro H. injection H as <-.
    pose proof (sym_res_spec R h args exp scs HF Hs) as Sp.
    pose proof (fa_spec R h args exp facs HF Hf) as Fp.
    split.
    { unfold Spec.base_instance_read.dedup. apply dedup_from_nodup. exact mr_rdg_iff. }
    intros t a s. rewrite (dedup_spec _ mr_rdg_iff). rewrite !in_app_iff.
    split.
    - intros [Hc | [Hc | Hc]].
      + apply Sp in Hc as [[E1 [E2 [E3 Hc]]]
                          | [Hn [ss [dom [cod [outs [r0 [Hm [Hfs [Har [Hmg [Hk [Hag Hc]]]]]]]]]]]]].
        * injection Hc as E4 E5 E6. subst. apply rg_var. reflexivity.
        * injection Hc as E4 E5 E6. subst t a s.
          eapply rg_sym; [exact Hn | exact Hm | exact Hfs | exact Har | exact Hmg
                         | reflexivity | exact Hk | exact Hag].
      + apply Fp in Hc as [x [-> [en [Hen [Hfk | Hat]]]]].
        * destruct Hfk as [src [tgt [t' [a' [r2 [Hl [Hrd [Hh [Hk [Hag Hc]]]]]]]]]].
          injection Hc as E1 E2 E3. subst.
          eapply rg_fk; [exact Hen | eapply lk_some; exact Hl | exact Hrd | exact Hh
                        | reflexivity | exact Hag].
        * destruct Hat as [src [ty [t' [a' [r2 [Hl [Hrd [Hh [Hk [Hag Hc]]]]]]]]]].
          injection Hc as E1 E2 E3. subst.
          eapply rg_att; [exact Hen | eapply lk_some; exact Hl | exact Hrd | exact Hh
                         | reflexivity | exact Hag].
      + unfold pcs_ in Hc. destruct args as [|x args']; [| contradiction].
        destruct (D h var) as [E | Nv]; [contradiction |].
        destruct (scs ++ facs) as [|c0 rest] eqn:Hpre; [| contradiction].
        apply prim_in in Hc as [ty [v [Hty [Hexp [Hp Hc]]]]].
        injection Hc as E1 E2 E3. subst t a s.
        eapply rg_prim; [exact Nv | | exact Hty | exact Hexp | exact Hp].
        intros ss dom cod Hm Hfs Hk.
        assert (Hin : In (t_sym ss [], None, s_ty cod) scs).
        { apply Sp. right. split; [intros [Hx _]; exact (Nv Hx) |].
          exists ss, dom, cod, [], None. split; [exact Hm |].
          split; [exact Hfs |]. split; [constructor |]. split; [reflexivity |].
          split; [exact Hk |]. split; [left; reflexivity | reflexivity]. }
        apply app_eq_nil in Hpre as [Hscs _]. rewrite Hscs in Hin. exact Hin.
    - intro Hrd. inversion Hrd; subst.
      + left. apply Sp. left. repeat split.
      + left. apply Sp. right. split; [assumption |].
        eexists _, _, _, _, _.
        split; [eassumption |]. split; [reflexivity |]. split; [eassumption |].
        split; [eassumption |]. split; [reflexivity |]. split; [eassumption |].
        reflexivity.
      + right. left. apply Fp. eexists. split; [reflexivity |].
        eexists. split; [eassumption | left].
        eexists _, _, _, _, _. split; [eapply maps_to_lookup; eassumption |].
        split; [eassumption |]. split; [eassumption |]. split; [reflexivity |].
        split; [eassumption | reflexivity].
      + right. left. apply Fp. eexists. split; [reflexivity |].
        eexists. split; [eassumption | right].
        eexists _, _, _, _, _. split; [eapply maps_to_lookup; eassumption |].
        split; [eassumption |]. split; [eassumption |]. split; [reflexivity |].
        split; [eassumption | reflexivity].
      + right. right.
        assert (Hsn : scs = []).
        { apply nil_of_no_in'. intros c Hc.
          apply Sp in Hc as [[E _] | [_ [ss [dom [cod [outs [r0 [Hm [Hfs [_ [_ [Hk _]]]]]]]]]]]].
          - contradiction.
          - match goal with
            | Hb : forall ss dom cod, maps_to _ ss (dom, cod) -> _ -> _ <> _ |- _ =>
                exact (Hb ss dom cod Hm Hfs Hk)
            end. }
        assert (Hfn : facs = []).
        { unfold fa_ in Hf. congruence. }
        rewrite Hsn, Hfn. unfold pcs_.
        destruct (D h var) as [E | _]; [contradiction |]. simpl.
        apply prim_in. eexists _, _. split; [eassumption |].
        split; [reflexivity |]. split; [eassumption | reflexivity].
  Qed.

  Lemma infer_sound : forall e, Sound INF e.
  Proof.
    apply (raw_induction_proof Name (Sound INF)).
    - intros h args HF exp z H. rewrite infer_app in H.
      exact (app_spec INF h args exp z HF H).
    - intros h a exp z H. rewrite infer_ann in H. revert H.
      destruct (mem_dec D a tys) eqn:Hm; [| intro H; discriminate H].
      destruct (parse a h) as [v|] eqn:Hp; [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (proj1 (mem_dec_in_iff D a tys) Hm) as Hin.
      destruct (SEQ exp (s_ty a)) eqn:Hk.
      + apply mr_srt_iff in Hk. subst exp. split.
        * constructor; [intros [] | constructor].
        * intros t a' s. simpl. split.
          -- intros [E | []]. injection E as <- <- <-.
             apply rg_ann; [exact Hin | exact Hp | reflexivity].
          -- intro Hr. inversion Hr; subst. left. match goal with H2 : parse a h = Some ?w |- _ => rewrite H2 in Hp; injection Hp as Hv; rewrite Hv; reflexivity end.
      + split; [constructor |]. intros t a' s. simpl. split; [intros [] |].
        intro Hr. inversion Hr; subst.
        rewrite (proj2 (mr_srt_iff (s_ty a) (s_ty a)) eq_refl) in Hk.
        discriminate Hk.
  Qed.

  (* ---- refusals of infer ---- *)

  Definition errP (e : rw) (why : IE) : Prop :=
    match why with
    | ie_annot_not_type a =>
        (exists h, occurs Name (Spec.base_instance_read.raw_ann h a) e) /\ ~ In a tys
    | ie_too_many_args e' =>
        occurs Name e' e /\
        exists h args ss dom cod,
          e' = Spec.base_instance_read.raw_app h args /\
          maps_to syms ss (dom, cod) /\ fst ss = h /\ length dom < length args
    | ie_parse_failed ty text =>
        occurs Name (Spec.base_instance_read.raw_ann text ty) e /\
        In ty tys /\ parse ty text = None
    | _ => False
    end.

  Lemma errP_holds e exp why :
    errP e why -> infer_error_holds Name Obj D parse Dst var img e exp why.
  Proof. destruct why; cbn [errP infer_error_holds]; intro H; tauto. Qed.

  Lemma errP_lift x h args why :
    In x args -> errP x why -> errP (Spec.base_instance_read.raw_app h args) why.
  Proof.
    intros Hx. destruct why; cbn [errP]; try tauto.
    - intros [[h0 Ho] Hn]. split; [| exact Hn]. exists h0. eapply oc_arg; eassumption.
    - intros [Ho Hr]. split; [| exact Hr]. eapply oc_arg; eassumption.
    - intros [Ho Hr]. split; [| exact Hr]. eapply oc_arg; eassumption.
  Qed.

  Lemma go_err R dom e : forall xs i l why,
    go_ R dom e i xs l = r_err why ->
    (exists x ty, In x xs /\ R x (s_ty ty) = r_err why) \/
    (why = ie_too_many_args e /\ length dom < i + length xs).
  Proof.
    intros xs. induction xs as [|x xs IH]; intros i l why H.
    - rewrite go_nil in H. discriminate H.
    - rewrite go_cons in H.
      destruct (nth_error dom i) as [ty|] eqn:Hn.
      + destruct (R x (s_ty ty)) as [z|w] eqn:Hr.
        * destruct (IH _ _ _ H) as [[x' [ty' [Hin Hr']]] | [Hw Hl]].
          -- left. exists x', ty'. split; [right; exact Hin | exact Hr'].
          -- right. split; [exact Hw |]. simpl. lia.
        * left. exists x, ty. split; [left; reflexivity |]. injection H as <-. exact Hr.
      + injection H as <-. right. split; [reflexivity |].
        apply nth_error_None in Hn. simpl. lia.
  Qed.

  Lemma over_syms_err R h args exp e : forall ents why,
    over_syms_ R h args exp e ents = r_err why ->
    exists ss dom cod, In (ss, (dom, cod)) ents /\ fst ss = h /\
      go_ R dom e 0 args [[]] = r_err why.
  Proof.
    intros ents. induction ents as [|[ss [dom cod]] ents IH]; intros why H.
    - rewrite over_syms_nil in H. discriminate H.
    - rewrite over_syms_cons in H. destruct (D (fst ss) h) as [E | N].
      + destruct (go_ R dom e 0 args [[]]) as [outs|w] eqn:Hg.
        * destruct (over_syms_ R h args exp e ents) as [rest|w'] eqn:Hr;
            [discriminate H |].
          injection H as <-. destruct (IH w' eq_refl) as [ss' [dom' [cod' [Hin Hrest]]]].
          exists ss', dom', cod'. split; [right; exact Hin | exact Hrest].
        * injection H as <-. exists ss, dom, cod.
          split; [left; reflexivity |]. split; [exact E | exact Hg].
      + destruct (IH why H) as [ss' [dom' [cod' [Hin Hrest]]]].
        exists ss', dom', cod'. split; [right; exact Hin | exact Hrest].
  Qed.

  Lemma fk_res_err R h x exp en why :
    fk_res_ R h x exp en = r_err why -> exists s, R x s = r_err why.
  Proof.
    unfold fk_res_. destruct (assoc_lookup FKD (en, h) fks) as [[src tgt]|];
      [| intro H; discriminate H].
    destruct (R x (s_en src)) as [z|w] eqn:Hr; intro H; [discriminate H |].
    injection H as <-. exists (s_en src). exact Hr.
  Qed.

  Lemma att_res_err R h x exp en why :
    att_res_ R h x exp en = r_err why -> exists s, R x s = r_err why.
  Proof.
    unfold att_res_. destruct (assoc_lookup FKD (en, h) atts) as [[src ty]|];
      [| intro H; discriminate H].
    destruct (R x (s_en src)) as [z|w] eqn:Hr; intro H; [discriminate H |].
    injection H as <-. exists (s_en src). exact Hr.
  Qed.

  Lemma over_ens_err R h x exp : forall es why,
    over_ens_ R h x exp es = r_err why -> exists s, R x s = r_err why.
  Proof.
    intros es. induction es as [|en es IH]; intros why H.
    - rewrite over_ens_nil in H. discriminate H.
    - rewrite over_ens_cons in H.
      destruct (fk_res_ R h x exp en) as [fcs|w] eqn:Hf.
      + destruct (att_res_ R h x exp en) as [acs|w] eqn:Ha.
        * destruct (over_ens_ R h x exp es) as [rest|w] eqn:Hr; [discriminate H |].
          injection H as <-. exact (IH w eq_refl).
        * injection H as <-. exact (att_res_err R h x exp en w Ha).
      + injection H as <-. exact (fk_res_err R h x exp en w Hf).
  Qed.

  Lemma infer_err : forall e exp why, INF e exp = r_err why -> errP e why.
  Proof.
    apply (raw_induction_proof Name
      (fun e => forall exp why, INF e exp = r_err why -> errP e why)).
    - intros h args HF exp why H. rewrite infer_app in H. unfold app_ in H.
      rewrite Forall_forall in HF.
      destruct (sym_res_ INF h args exp) as [scs|w] eqn:Hs.
      + destruct (fa_ INF h args exp) as [facs|w] eqn:Hf; [discriminate H |].
        injection H as <-.
        destruct args as [|x [|y args']]; cbn [fa_] in Hf; try discriminate Hf.
        destruct (over_ens_err INF h x exp ens w Hf) as [s Hr].
        apply (errP_lift x); [left; reflexivity |].
        exact (HF x (or_introl eq_refl) s w Hr).
      + injection H as <-. unfold sym_res_ in Hs.
        destruct (is_var_ h args); [discriminate Hs |].
        destruct (over_syms_err INF h args exp _ _ w Hs)
          as [ss [dom [cod [Hin [Hfs Hg]]]]].
        destruct (go_err INF dom _ args 0 [[]] w Hg) as [[x [ty [Hx Hr]]] | [Hw Hl]].
        * apply (errP_lift x); [exact Hx |]. exact (HF x Hx _ w Hr).
        * subst w. cbn [errP]. split; [apply oc_here |].
          exists h, args, ss, dom, cod. split; [reflexivity |].
          split; [exact (proj1 (first_entries_spec SYD syms ss (dom, cod)) Hin) |].
          split; [exact Hfs | simpl in Hl; exact Hl].
    - intros h a exp why H. rewrite infer_ann in H.
      destruct (mem_dec D a tys) eqn:Hm.
      + destruct (parse a h) as [v|] eqn:Hp; [discriminate H |].
        injection H as <-. cbn [errP]. split; [apply oc_here |].
        split; [exact (proj1 (mem_dec_in_iff D a tys) Hm) | exact Hp].
      + injection H as <-. cbn [errP]. split; [exists h; apply oc_here |].
        intro Hin. rewrite (proj2 (mem_dec_in_iff D a tys) Hin) in Hm. discriminate Hm.
  Qed.

  (* ---- the pairs of readings ---- *)

  Lemma mr_tmp_iff (p q : tm * tm) : tm_pair_eqb Name Obj D OD p q = true <-> p = q.
  Proof.
    destruct p as [t1 t2], q as [u1 u2]. unfold tm_pair_eqb. cbn [fst snd].
    rewrite andb_true_iff, !mr_tm_iff. split.
    - intros [-> ->]. reflexivity.
    - intro H. injection H as A B. split; assumption.
  Qed.

  Definition good (e : rw) (exp : srt) (t : tm) : Prop :=
    exists a, RDG e exp t a exp /\ agrees Name img a.

  Lemma pairs_good e exp ls : INF e exp = r_ok ls -> forall u w,
    In (u, w) (pairs Name Obj D OD img exp ls) <-> good e exp u /\ good e exp w.
  Proof.
    intros Hi u w. destruct (infer_sound e exp ls Hi) as [_ Sd].
    unfold pairs. rewrite (dedup_spec _ mr_tmp_iff), in_flat_map. split.
    - intros [p [Hp Hq]]. rewrite in_flat_map in Hq. destruct Hq as [q [Hq Hc]].
      destruct p as [[t a] s], q as [[t' a'] s'].
      unfold rg_asn, rg_tm, rg_srt in Hc. cbn [fst snd] in Hc.
      match type of Hc with
      | In _ (if ?b then _ else _) => destruct b eqn:Hb; [| contradiction]
      end.
      destruct Hc as [E | []]. injection E as <- <-.
      rewrite !andb_true_iff in Hb. destruct Hb as [[[[[H1 H2] H3] H4] H5] H6].
      apply mr_agree_iff in H2. apply mr_agree_iff in H3.
      apply mr_srt_iff in H5. apply mr_srt_iff in H6. subst s s'.
      split.
      + exists a. split; [apply Sd; exact Hp | exact H2].
      + exists a'. split; [apply Sd; exact Hq | exact H3].
    - intros [[a [Ha Hag]] [a' [Ha' Hag']]]. exists (u, a, exp).
      split; [apply Sd; exact Ha |]. rewrite in_flat_map. exists (w, a', exp).
      split; [apply Sd; exact Ha' |]. unfold rg_asn, rg_tm, rg_srt. cbn [fst snd].
      rewrite (mr_agree2_agrees a a' Hag Hag'), (proj2 (mr_agree_iff a) Hag),
        (proj2 (mr_agree_iff a') Hag'), (proj2 (mr_srt_iff exp exp) eq_refl).
      simpl. left. reflexivity.
  Qed.

  Lemma pairs_nodup exp ls : NoDup (pairs Name Obj D OD img exp ls).
  Proof.
    unfold pairs, Spec.base_instance_read.dedup. apply dedup_from_nodup.
    exact mr_tmp_iff.
  Qed.

  Local Abbreviation IATT := (infer_att Name Obj D OD parse Dst var img).
  Local Abbreviation UT := (unique_term Name Obj D parse Dst var img).

  Lemma ut_good e exp t : UT e exp t <-> good e exp t /\ forall t', good e exp t' -> t' = t.
  Proof.
    unfold unique_term, good. split.
    - intros [Hg Hu]. split; [exact Hg |]. intros t' [a' [Hr Ha]]. exact (Hu t' a' Hr Ha).
    - intros [Hg Hu]. split; [exact Hg |]. intros t' a' Hr Ha. apply Hu. exists a'. split; assumption.
  Qed.

  Lemma infer_att_iff e exp cs t :
    INF e exp = r_ok cs -> (IATT e exp = r_ok t <-> UT e exp t).
  Proof.
    intros Hi. pose proof (pairs_good e exp cs Hi) as Pg.
    pose proof (pairs_nodup exp cs) as Pn.
    destruct (infer_sound e exp cs Hi) as [_ Sd].
    rewrite ut_good. unfold infer_att. rewrite Hi.
    destruct cs as [|c cs'].
    - split; [intro H; discriminate H |].
      intros [[a [Hr _]] _]. apply Sd in Hr. destruct Hr.
    - destruct (pairs Name Obj D OD img exp (c :: cs')) as [|[u w] [|p ps]] eqn:Hp;
        try rewrite Hp in Pg; try rewrite Hp in Pn.
      + split; [intro H; discriminate H |]. intros [Hg _].
        destruct (proj2 (Pg t t) (conj Hg Hg)).
      + split.
        * intro H. injection H as <-.
          destruct (proj1 (Pg u w) (or_introl eq_refl)) as [Hu _].
          split; [exact Hu |]. intros t' Ht'.
          destruct (proj2 (Pg t' t') (conj Ht' Ht')) as [E | []].
          injection E as E1 E2. symmetry. exact E1.
        * intros [Hg Hu]. destruct (proj2 (Pg t t) (conj Hg Hg)) as [E | []].
          injection E as E1 E2. rewrite E1. reflexivity.
      + split; [intro H; discriminate H |]. intros [Hg Hu]. exfalso.
        destruct p as [u' w'].
        destruct (proj1 (Pg u w) (or_introl eq_refl)) as [Gu Gw].
        destruct (proj1 (Pg u' w') (or_intror (or_introl eq_refl))) as [Gu' Gw'].
        apply NoDup_cons_iff in Pn as [Hn _]. apply Hn. left.
        rewrite (Hu u Gu), (Hu w Gw), (Hu u' Gu'), (Hu w' Gw'). reflexivity.
  Qed.

  Lemma infer_att_unique e exp t : IATT e exp = r_ok t -> UT e exp t.
  Proof.
    intro H. destruct (INF e exp) as [cs|w] eqn:Hi.
    - exact (proj1 (infer_att_iff e exp cs t Hi) H).
    - unfold infer_att in H. rewrite Hi in H. discriminate H.
  Qed.

  Lemma is_symbol_all_iff h :
    is_symbol_all Name Obj D Dst h = true <-> symbol_named Name Obj Dst h.
  Proof.
    unfold is_symbol_all, symbol_named. rewrite !orb_true_iff, !existsb_exists.
    split.
    - intros [[[[ss d] [Hin Hn]] | [[[en k] d] [Hin Hn]]] | [[[en k] d] [Hin Hn]]];
        apply mr_name_eqb_iff in Hn; cbn [fst snd] in Hn; subst.
      + left. exists ss, d. split; [exact Hin | reflexivity].
      + right. left. exists en, d. exact Hin.
      + right. right. exists en, d. exact Hin.
    - intros [[ss [d [Hin Hn]]] | [[en [d Hin]] | [en [d Hin]]]].
      + left. left. exists (ss, d). split; [exact Hin |]. apply mr_name_eqb_iff. exact Hn.
      + left. right. exists ((en, h), d). split; [exact Hin |]. apply mr_name_eqb_iff. reflexivity.
      + right. exists ((en, h), d). split; [exact Hin |]. apply mr_name_eqb_iff. reflexivity.
  Qed.

  Lemma undefined_head_iff e :
    undefined_head Name Obj D Dst var e = true <->
    exists h args, e = Spec.base_instance_read.raw_app h args /\ h <> var /\
                   ~ symbol_named Name Obj Dst h.
  Proof.
    destruct e as [h args | h a]; cbn [undefined_head].
    - rewrite andb_true_iff, !negb_true_iff. split.
      + intros [H1 H2]. exists h, args. split; [reflexivity |]. split.
        * intro E. apply (proj2 (mr_name_eqb_iff Name D h var)) in E.
          rewrite E in H1. discriminate H1.
        * intro Hs. apply is_symbol_all_iff in Hs. rewrite Hs in H2. discriminate H2.
      + intros [h' [args' [E [Hn Hs]]]]. injection E as E1 E2. subst h' args'. split.
        * destruct (name_eqb Name D h var) eqn:Ee; [| reflexivity].
          apply mr_name_eqb_iff in Ee. contradiction.
        * destruct (is_symbol_all Name Obj D Dst h) eqn:Ei; [| reflexivity].
          apply is_symbol_all_iff in Ei. contradiction.
    - split; [intro H; discriminate H |]. intros [h' [args' [E _]]]. discriminate E.
  Qed.

  Lemma tm_eq_dec_ (t u : tm) : {t = u} + {t <> u}.
  Proof.
    destruct (tm_eqb Name Obj D OD t u) eqn:E.
    - left. apply mr_tm_iff. exact E.
    - right. intro H. apply mr_tm_iff in H. rewrite H in E. discriminate E.
  Qed.

  Lemma infer_att_err e exp why :
    IATT e exp = r_err why -> infer_error_holds Name Obj D parse Dst var img e exp why.
  Proof.
    intro H. unfold infer_att in H.
    destruct (INF e exp) as [cs|w] eqn:Hi.
    - destruct (infer_sound e exp cs Hi) as [_ Sd].
      pose proof (pairs_good e exp cs Hi) as Pg.
      pose proof (pairs_nodup exp cs) as Pn.
      destruct cs as [|c cs'].
      + injection H as <-. cbn [infer_error_holds].
        split; [reflexivity |]. split; [reflexivity |]. split.
        * intros t a s Hr. apply Sd in Hr. destruct Hr.
        * apply undefined_head_iff.
      + destruct (pairs Name Obj D OD img exp (c :: cs')) as [|[u w] [|p ps]] eqn:Hp;
          try rewrite Hp in Pg; try rewrite Hp in Pn.
        * injection H as <-. cbn [infer_error_holds].
          split; [reflexivity |]. split; [reflexivity |]. split.
          -- destruct c as [[t a] s]. exists t, a, s. apply Sd. left. reflexivity.
          -- intros t a s Hr [Ha Hs]. subst s.
             assert (Hg : good e exp t) by (exists a; split; assumption).
             destruct (proj2 (Pg t t) (conj Hg Hg)).
        * discriminate H.
        * injection H as <-. cbn [infer_error_holds]. split; [reflexivity |].
          destruct p as [u' w'].
          destruct (proj1 (Pg u w) (or_introl eq_refl)) as [Gu Gw].
          destruct (proj1 (Pg u' w') (or_intror (or_introl eq_refl))) as [Gu' Gw'].
          apply NoDup_cons_iff in Pn as [Hn _].
          destruct Gu as [a1 [R1 A1]], Gw as [a2 [R2 A2]],
                   Gu' as [a3 [R3 A3]], Gw' as [a4 [R4 A4]].
          destruct (tm_eq_dec_ u u') as [E1 | N1].
          -- destruct (tm_eq_dec_ w w') as [E2 | N2].
             ++ exfalso. apply Hn. left. subst. reflexivity.
             ++ exists w, a2, w', a4. tauto.
          -- exists u, a1, u', a3. tauto.
    - injection H as <-. apply errP_holds. apply (infer_err e exp). exact Hi.
  Qed.
End InferProofs.

Theorem infer_correct_proof : Spec.base_mapping_read.infer_correct.
Proof.
  unfold Spec.base_mapping_read.infer_correct.
  intros Name Obj D OD parse Dst var img e exp cs H.
  exact (infer_sound Name Obj D OD parse Dst var img e exp cs H).
Qed.

Theorem infer_att_correct_proof : Spec.base_mapping_read.infer_att_correct.
Proof.
  unfold Spec.base_mapping_read.infer_att_correct.
  intros Name Obj D OD parse Dst var img e exp cs t H.
  exact (infer_att_iff Name Obj D OD parse Dst var img e exp cs t H).
Qed.

Theorem infer_att_error_true_proof : Spec.base_mapping_read.infer_att_error_true.
Proof.
  unfold Spec.base_mapping_read.infer_att_error_true.
  intros Name Obj D OD parse Dst var img e exp why H.
  exact (infer_att_err Name Obj D OD parse Dst var img e exp why H).
Qed.

(* ------------------------------------------------------------------ *)
(* Reading the literal.                                                *)
(* ------------------------------------------------------------------ *)

Section ReadProofs.
  Variables Name Obj : Type.
  Variable D : forall x y : Name, {x = y} + {x <> y}.
  Variable OD : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : Name -> Name -> option Obj.

  Local Abbreviation FK := (Name * Name)%type.
  Local Abbreviation FKD := (name_pair_eq_dec D).
  Local Abbreviation SCH := (schema Name Name Name (cql_sym Name Name) (Name * Name)
                               (Name * Name) Obj).
  Local Abbreviation RA := (raw_att Name).

  Lemma walk_err (Dst : SCH) : forall path s o s',
    walk Name Obj D Dst s path = r_err (o, s') -> walk_stops Name Obj Dst s path o s'.
  Proof.
    intros path. induction path as [|o0 path IH]; intros s o s' H.
    - discriminate H.
    - revert H. cbn [walk].
      destruct (assoc_lookup FKD (s, o0) (sch_fks Dst)) as [[src tgt]|] eqn:Hl.
      + destruct (walk Name Obj D Dst tgt path) as [ks|[o1 s1]] eqn:Hw;
          intro H; [discriminate H |].
        injection H as E1 E2. subst o1 s1.
        eapply ws_next; [eapply lk_some; exact Hl | apply IH; exact Hw].
      + intro H. injection H as E1 E2. subst o0 s'.
        apply ws_here. eapply lk_none. exact Hl.
  Qed.

  Lemma walk_ok (Dst : SCH) : forall path s ks,
    walk Name Obj D Dst s path = r_ok ks <-> walks Name Obj Dst s path ks.
  Proof.
    intros path. induction path as [|o0 path IH]; intros s ks.
    - cbn [walk]. split.
      + intro H. injection H as <-. apply wk_nil.
      + intro H. inversion H. reflexivity.
    - cbn [walk]. split.
      + destruct (assoc_lookup FKD (s, o0) (sch_fks Dst)) as [[src tgt]|] eqn:Hl;
          [| intro H; discriminate H].
        destruct (walk Name Obj D Dst tgt path) as [ks'|w] eqn:Hw;
          intro H; [| discriminate H].
        injection H as <-. eapply wk_cons; [eapply lk_some; exact Hl |].
        apply IH. exact Hw.
      + intro H. inversion H; subst.
        match goal with
        | Hm : maps_to _ (s, o0) (?a, ?b), Hk : walks _ _ _ _ _ _ |- _ =>
            rewrite (maps_to_lookup FKD _ _ _ Hm), (proj2 (IH _ _) Hk)
        end.
        reflexivity.
  Qed.

  Lemma walks_fun (Dst : SCH) s path ks ks' :
    walks Name Obj Dst s path ks -> walks Name Obj Dst s path ks' -> ks = ks'.
  Proof.
    intros H1 H2. apply (walk_ok Dst) in H1. apply (walk_ok Dst) in H2.
    rewrite H1 in H2. injection H2 as E. exact E.
  Qed.

  Lemma read_fks_err (Dst : SCH) : forall l why,
    read_fks Name Obj D Dst l = r_err why ->
    exists k st path o s, why = re_fk_path k path o s /\ In (k, st, path) l /\
      walk Name Obj D Dst st path = r_err (o, s).
  Proof.
    intros l. induction l as [|[[k st] path] l IH]; intros why H.
    - discriminate H.
    - revert H. cbn [read_fks].
      destruct (walk Name Obj D Dst st path) as [ks|[o s]] eqn:Hw.
      + destruct (read_fks Name Obj D Dst l) as [rest|w] eqn:Hr;
          intro H; [discriminate H |].
        injection H as <-. destruct (IH w eq_refl) as [k' [st' [p' [o [s [E [Hin Hw']]]]]]].
        exists k', st', p', o, s. split; [exact E |]. split; [right; exact Hin | exact Hw'].
      + intro H. injection H as <-. exists k, st, path, o, s.
        split; [reflexivity |]. split; [left; reflexivity | exact Hw].
  Qed.

  Lemma read_fks_ok (Dst : SCH) : forall l out,
    read_fks Name Obj D Dst l = r_ok out ->
    (forall k st ks, In (k, (st, ks)) out ->
       exists path, In (k, st, path) l /\ walks Name Obj Dst st path ks) /\
    (forall k st path, In (k, st, path) l ->
       exists ks, In (k, (st, ks)) out /\ walks Name Obj Dst st path ks) /\
    map fst out = map (fun p => fst (fst p)) l.
  Proof.
    intros l. induction l as [|[[k st] path] l IH]; intros out H.
    - cbn [read_fks] in H. injection H as <-. split; [intros k st ks [] |].
      split; [intros k st path [] | reflexivity].
    - revert H. cbn [read_fks].
      destruct (walk Name Obj D Dst st path) as [ks|[o s]] eqn:Hw;
        [| intro H; discriminate H].
      destruct (read_fks Name Obj D Dst l) as [rest|w] eqn:Hr;
        intro H; [| discriminate H].
      injection H as <-. destruct (IH rest eq_refl) as [A [B C]].
      apply (walk_ok Dst) in Hw. split; [| split].
      + intros k' st' ks' [E | Hin].
        * injection E as E1 E2 E3. subst. exists path.
          split; [left; reflexivity | exact Hw].
        * destruct (A _ _ _ Hin) as [p [Hp Hwk]]. exists p.
          split; [right; exact Hp | exact Hwk].
      + intros k' st' p' [E | Hin].
        * injection E as E1 E2 E3. subst. exists ks.
          split; [left; reflexivity | exact Hw].
        * destruct (B _ _ _ Hin) as [ks' [Hk Hwk]]. exists ks'.
          split; [right; exact Hk | exact Hwk].
      + cbn [map]. rewrite C. reflexivity.
  Qed.

  Lemma read_atts_err (Src Dst : SCH) ens : forall l why,
    read_atts Name Obj D OD parse Src Dst ens l = r_err why ->
    exists p, In p l /\ read_att Name Obj D OD parse Src Dst ens p = r_err why.
  Proof.
    intros l. induction l as [|p l IH]; intros why H.
    - discriminate H.
    - revert H. cbn [read_atts].
      destruct (read_att Name Obj D OD parse Src Dst ens p) as [q|w] eqn:Hq.
      + destruct (read_atts Name Obj D OD parse Src Dst ens l) as [rest|w] eqn:Hr;
          intro H; [discriminate H |].
        injection H as <-. destruct (IH w eq_refl) as [p' [Hin Hp']].
        exists p'. split; [right; exact Hin | exact Hp'].
      + intro H. injection H as <-. exists p. split; [left; reflexivity | exact Hq].
  Qed.

  Lemma read_atts_ok (Src Dst : SCH) ens : forall l out,
    read_atts Name Obj D OD parse Src Dst ens l = r_ok out ->
    (forall q, In q out -> exists p, In p l /\
       read_att Name Obj D OD parse Src Dst ens p = r_ok q) /\
    (forall p, In p l -> exists q, In q out /\
       read_att Name Obj D OD parse Src Dst ens p = r_ok q).
  Proof.
    intros l. induction l as [|p l IH]; intros out H.
    - cbn [read_atts] in H. injection H as <-. split; [intros q [] | intros p []].
    - revert H. cbn [read_atts].
      destruct (read_att Name Obj D OD parse Src Dst ens p) as [q|w] eqn:Hq;
        [| intro H; discriminate H].
      destruct (read_atts Name Obj D OD parse Src Dst ens l) as [rest|w] eqn:Hr;
        intro H; [| discriminate H].
      injection H as <-. destruct (IH rest eq_refl) as [A B]. split.
      + intros q' [E | Hin].
        * subst q'. exists p. split; [left; reflexivity | exact Hq].
        * destruct (A q' Hin) as [p' [Hp Hp']]. exists p'.
          split; [right; exact Hp | exact Hp'].
      + intros p' [E | Hin].
        * subst p'. exists q. split; [left; reflexivity | exact Hq].
        * destruct (B p' Hin) as [q' [Hq' Hr']]. exists q'.
          split; [right; exact Hq' | exact Hr'].
  Qed.

  Local Abbreviation TYS Dst := (sig_sorts (ts_sig (sch_ts Dst))).

  Lemma read_att_ok (Src Dst : SCH) ens k ra q :
    read_att Name Obj D OD parse Src Dst ens (k, ra) = r_ok q ->
    exists en ty e2 t,
      maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
      (forall y, ra_en ra = Some y -> y = e2) /\
      In ty (sig_sorts (ts_sig (sch_ts Dst))) /\
      infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty) = r_ok t /\
      q = (k, Build_att_image (ra_var ra) e2 t).
  Proof.
    unfold read_att. cbv beta iota zeta.
    destruct (assoc_lookup FKD k (sch_atts Src)) as [[en ty]|] eqn:H1;
      [| intro H; discriminate H].
    destruct (assoc_lookup D en ens) as [e2|] eqn:H2; [| intro H; discriminate H].
    destruct (mem_dec D ty (sig_sorts (ts_sig (sch_ts Dst)))) eqn:H4.
    - destruct (infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty))
        as [t|w] eqn:H5.
      + destruct (ra_en ra) as [y|] eqn:H3.
        * destruct (D y e2) as [E | N]; intro H; [| discriminate H].
          injection H as <-. exists en, ty, e2, t.
          split; [eapply lk_some; exact H1 |]. split; [eapply lk_some; exact H2 |].
          split; [intros y' Hy; injection Hy as <-; exact E |].
          split; [exact (proj1 (mem_dec_in_iff D ty _) H4) |].
          split; [exact H5 | reflexivity].
        * intro H. injection H as <-. exists en, ty, e2, t.
          split; [eapply lk_some; exact H1 |]. split; [eapply lk_some; exact H2 |].
          split; [intros y' Hy; discriminate Hy |].
          split; [exact (proj1 (mem_dec_in_iff D ty _) H4) |].
          split; [exact H5 | reflexivity].
      + destruct (ra_en ra) as [y|]; [destruct (D y e2) |]; intro H; discriminate H.
    - destruct (ra_en ra) as [y|]; [destruct (D y e2) |]; intro H; discriminate H.
  Qed.

  Lemma read_att_err (Src Dst : SCH) ens k ra why :
    read_att Name Obj D OD parse Src Dst ens (k, ra) = r_err why ->
    (why = re_att_not_source k /\ no_key (sch_atts Src) k) \/
    (exists en ty, why = re_att_no_entity_image k en /\
       maps_to (sch_atts Src) k (en, ty) /\ no_key ens en) \/
    (exists en ty e2 y, why = re_att_var_entity k y e2 /\
       maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
       ra_en ra = Some y /\ y <> e2) \/
    (exists en ty e2, why = re_att_type_not_in_target k ty /\
       maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
       ~ In ty (sig_sorts (ts_sig (sch_ts Dst)))) \/
    (exists en ty e2 w, why = re_att_term k w /\
       maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
       infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty) = r_err w).
  Proof.
    unfold read_att. cbv beta iota zeta.
    destruct (assoc_lookup FKD k (sch_atts Src)) as [[en ty]|] eqn:H1.
    2:{ intro H. injection H as <-. left. split; [reflexivity |].
        eapply lk_none. exact H1. }
    destruct (assoc_lookup D en ens) as [e2|] eqn:H2.
    2:{ intro H. injection H as <-. right. left. exists en, ty.
        split; [reflexivity |]. split; [eapply lk_some; exact H1 |].
        eapply lk_none. exact H2. }
    apply (lk_some FKD) in H1. apply (lk_some D) in H2.
    assert (Hrest : forall w,
      (if mem_dec D ty (sig_sorts (ts_sig (sch_ts Dst))) then
         match infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty) with
         | r_err why0 => r_err (re_att_term k why0)
         | r_ok t => r_ok (k, Build_att_image (ra_var ra) e2 t)
         end
       else r_err (re_att_type_not_in_target k ty)) = r_err w ->
      (exists en ty e2, w = re_att_type_not_in_target k ty /\
         maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
         ~ In ty (sig_sorts (ts_sig (sch_ts Dst)))) \/
      (exists en ty e2 w', w = re_att_term k w' /\
         maps_to (sch_atts Src) k (en, ty) /\ maps_to ens en e2 /\
         infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty) = r_err w')).
    { intros w0. destruct (mem_dec D ty (sig_sorts (ts_sig (sch_ts Dst)))) eqn:H4.
      - destruct (infer_att Name Obj D OD parse Dst (ra_var ra) e2 (ra_term ra) (s_ty ty))
          as [t|w'] eqn:H5; intro H; [discriminate H |].
        injection H as <-. right. exists en, ty, e2, w'. tauto.
      - intro H. injection H as <-. left. exists en, ty, e2.
        split; [reflexivity |]. split; [exact H1 |]. split; [exact H2 |].
        intro Hin. rewrite (proj2 (mem_dec_in_iff D ty _) Hin) in H4. discriminate H4. }
    destruct (ra_en ra) as [y|] eqn:H3.
    - destruct (D y e2) as [E | N].
      + intro H. right. right. right. exact (Hrest why H).
      + intro H. injection H as <-. right. right. left. exists en, ty, e2, y. tauto.
    - intro H. right. right. right. exact (Hrest why H).
  Qed.

  Lemma nodup_map_inj {A B : Type} (f : A -> B) : forall l,
    NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
  Proof.
    intros l Hn. induction Hn as [|x l Hx Hn IH]; intros Hi; cbn [map].
    - constructor.
    - constructor.
      + intro Hin. apply in_map_iff in Hin as [y [Hy Hyl]].
        assert (E : y = x) by (apply Hi; [right; exact Hyl | left; reflexivity | exact Hy]).
        subst y. contradiction.
      + apply IH. intros a b Ha Hb. apply Hi; right; assumption.
  Qed.

  Lemma raw_fk_walks_in (R : raw_map Name Obj) k st path :
    In (k, st, path) (raw_fk_walks R) ->
    In (k, path) (raw_fks R) /\ In (fst k, st) (raw_ens R).
  Proof.
    unfold raw_fk_walks, raw_fks, raw_ens. rewrite in_flat_map.
    intros [b [Hb Hin]]. apply in_map_iff in Hin as [p [E Hp]].
    injection E as E1 E2 E3. subst. split.
    - apply in_flat_map. exists b. split; [exact Hb |].
      apply in_map_iff. exists p. split; [reflexivity | exact Hp].
    - apply in_map_iff. exists b. split; [reflexivity | exact Hb].
  Qed.

  Lemma raw_fks_walk_in (R : raw_map Name Obj) k path :
    In (k, path) (raw_fks R) -> exists st, In (k, st, path) (raw_fk_walks R).
  Proof.
    unfold raw_fk_walks, raw_fks. rewrite in_flat_map.
    intros [b [Hb Hin]]. apply in_map_iff in Hin as [p [E Hp]].
    injection E as E1 E2. subst. exists (rb_tgt b).
    apply in_flat_map. exists b. split; [exact Hb |].
    apply in_map_iff. exists p. split; [reflexivity | exact Hp].
  Qed.

  Lemma fk_walk_eqb_iff p q : fk_walk_eqb Name D p q = true <-> p = q.
  Proof.
    destruct p as [[k s] l], q as [[k' s'] l']. unfold fk_walk_eqb.
    rewrite !andb_true_iff, mr_name_pair_eqb_iff, mr_name_eqb_iff, mr_names_eqb_iff.
    split.
    - intros [[A B] C]. subst. reflexivity.
    - intro H. injection H as A B C. subst. tauto.
  Qed.

  Lemma att_entry_eqb_iff p q : att_entry_eqb Name D p q = true <-> p = q.
  Proof.
    destruct p as [k ra], q as [k' ra']. unfold att_entry_eqb. cbn [fst snd].
    rewrite andb_true_iff, mr_name_pair_eqb_iff, mr_ra_eqb_iff.
    split.
    - intros [A B]. subst. reflexivity.
    - intro H. injection H as A B. subst. tauto.
  Qed.

  Lemma maps_to_dedup_raw (l : list (Name * Name)) k v :
    keys_agree l ->
    maps_to (Spec.base_instance_read.dedup (name_pair_eqb Name D) l) k v -> maps_to l k v.
  Proof.
    intros Ha Hm. apply maps_to_in in Hm.
    apply (proj1 (dedup_spec _ (mr_name_pair_eqb_iff Name D) l (k, v))) in Hm.
    exact (proj2 (maps_to_iff_in_proof Name Name D l k v Ha) Hm).
  Qed.

  Lemma no_key_dedup_raw (l : list (Name * Name)) k :
    no_key (Spec.base_instance_read.dedup (name_pair_eqb Name D) l) k -> no_key l k.
  Proof.
    intros Hn v Hin. apply (Hn v).
    exact (proj2 (dedup_spec _ (mr_name_pair_eqb_iff Name D) l (k, v)) Hin).
  Qed.

  Lemma dup_none_agree (R : raw_map Name Obj) :
    dup_check Name Obj D R = None ->
    keys_agree (raw_ens R) /\ keys_agree (raw_fks R) /\ keys_agree (raw_atts R).
  Proof.
    unfold dup_check.
    destruct (Spec.base_schema_check.first_key_conflict D (name_eqb Name D) []
                (raw_ens R)) as [[[k a] b]|] eqn:E1; [intro H; discriminate H |].
    destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                (names_eqb Name D) [] (raw_fks R)) as [[[k a] b]|] eqn:E2;
      [intro H; discriminate H |].
    destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                (ra_eqb Name D) [] (raw_atts R)) as [[[k a] b]|] eqn:E3;
      [intro H; discriminate H |].
    intros _.
    apply fkc_none_agree in E1; [| intros a0 b0; apply mr_name_eqb_iff].
    apply fkc_none_agree in E2; [| intros a0 b0; apply mr_names_eqb_iff].
    apply fkc_none_agree in E3; [| intros a0 b0; apply mr_ra_eqb_iff].
    tauto.
  Qed.

  Lemma dup_some_holds (R : raw_map Name Obj) why :
    dup_check Name Obj D R = Some why -> read_error_holds Name Obj D parse R why.
  Proof.
    unfold dup_check.
    destruct (Spec.base_schema_check.first_key_conflict D (name_eqb Name D) []
                (raw_ens R)) as [[[k a] b]|] eqn:E1.
    { intro H. injection H as <-. cbn [read_error_holds].
      apply fkc_sound_in in E1; [exact E1 | exact (name_eqb_refl Name D)]. }
    destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                (names_eqb Name D) [] (raw_fks R)) as [[[k a] b]|] eqn:E2.
    { intro H. injection H as <-. cbn [read_error_holds].
      apply fkc_sound_in in E2; [exact E2 |]. intro a0. apply mr_names_eqb_iff. reflexivity. }
    destruct (Spec.base_schema_check.first_key_conflict (name_pair_eq_dec D)
                (ra_eqb Name D) [] (raw_atts R)) as [[[k a] b]|] eqn:E3.
    { intro H. injection H as <-. cbn [read_error_holds].
      apply fkc_sound_in in E3; [exact E3 |]. intro a0. apply mr_ra_eqb_iff. reflexivity. }
    intro H. discriminate H.
  Qed.

  Lemma read_error_core (R : raw_map Name Obj) why :
    read_mapping Name Obj D OD parse R = r_err why -> read_error_holds Name Obj D parse R why.
  Proof.
    unfold read_mapping.
    destruct (dup_check Name Obj D R) as [w|] eqn:Hd.
    { intro H. injection H as <-. exact (dup_some_holds R w Hd). }
    destruct (dup_none_agree R Hd) as [Ae [Af Aa]].
    cbv zeta.
    destruct (read_fks Name Obj D (rm_dst R)
                (Spec.base_instance_read.dedup (fk_walk_eqb Name D) (raw_fk_walks R)))
      as [fks|w] eqn:Hf.
    2:{ intro H. injection H as <-.
        destruct (read_fks_err _ _ w Hf) as [k [st [path [o [s [-> [Hin Hw]]]]]]].
        cbn [read_error_holds]. exists st. split.
        - exact (proj1 (dedup_spec _ fk_walk_eqb_iff _ _) Hin).
        - exact (walk_err _ _ _ _ _ Hw). }
    destruct (read_atts Name Obj D OD parse (rm_src R) (rm_dst R)
                (Spec.base_instance_read.dedup (name_pair_eqb Name D) (raw_ens R))
                (Spec.base_instance_read.dedup (att_entry_eqb Name D) (raw_atts R)))
      as [atts|w] eqn:Ha.
    { intro H. discriminate H. }
    intro H. injection H as <-.
    destruct (read_atts_err _ _ _ _ w Ha) as [[k ra] [Hin Hr]].
    apply (proj1 (dedup_spec _ att_entry_eqb_iff _ _)) in Hin.
    assert (Hk : has_key (raw_atts R) k) by (exists ra; exact Hin).
    destruct (read_att_err _ _ _ k ra w Hr)
      as [[-> Hn] | [[en [ty [-> [Hm Hn]]]] | [[en [ty [e2 [y [-> [Hm [He [Hy Hne]]]]]]]]
         | [[en [ty [e2 [-> [Hm [He Hni]]]]]] | [en [ty [e2 [w' [-> [Hm [He Hi]]]]]]]]]]];
      cbn [read_error_holds].
    - split; assumption.
    - exists ty. split; [exact Hk |]. split; [exact Hm |].
      exact (no_key_dedup_raw _ _ Hn).
    - exists ra, en, ty. split; [exact Hin |]. split; [exact Hm |].
      split; [exact (maps_to_dedup_raw _ _ _ Ae He) |]. split; assumption.
    - exists en. split; [exact Hk |]. split; [exact Hm |].
      split; [| exact Hni]. exists e2.
      exact (maps_to_in _ _ _ (maps_to_dedup_raw _ _ _ Ae He)).
    - exists ra, en, ty, e2. split; [exact Hin |]. split; [exact Hm |].
      split; [exact (maps_to_dedup_raw _ _ _ Ae He) |].
      exact (infer_att_err Name Obj D OD parse (rm_dst R) (ra_var ra) e2
               (ra_term ra) (s_ty ty) w' Hi).
  Qed.


  Lemma dedup_nodup' {A : Type} (eqb : A -> A -> bool)
    (Heq : forall x y, eqb x y = true <-> x = y) (l : list A) :
    NoDup (Spec.base_instance_read.dedup eqb l).
  Proof. unfold Spec.base_instance_read.dedup. apply dedup_from_nodup. exact Heq. Qed.

  Lemma read_atts_fst (Src Dst : SCH) ens : forall l out,
    read_atts Name Obj D OD parse Src Dst ens l = r_ok out -> map fst out = map fst l.
  Proof.
    intros l. induction l as [|[k ra] l IH]; intros out H.
    - cbn [read_atts] in H. injection H as <-. reflexivity.
    - revert H. cbn [read_atts].
      destruct (read_att Name Obj D OD parse Src Dst ens (k, ra)) as [q|w] eqn:Hq;
        [| intro H; discriminate H].
      destruct (read_atts Name Obj D OD parse Src Dst ens l) as [rest|w] eqn:Hr;
        intro H; [| discriminate H].
      injection H as <-.
      destruct (read_att_ok _ _ _ _ _ _ Hq) as [en [ty [e2 [t [_ [_ [_ [_ [_ ->]]]]]]]]].
      cbn [map fst]. rewrite (IH rest eq_refl). reflexivity.
  Qed.

  Lemma read_ok_core (R : raw_map Name Obj)
    (M : mapping Name Name (cql_sym Name Name) Name (Name * Name)
                 (Name * Name) Name (Name * Name) (Name * Name) Obj) :
    read_mapping Name Obj D OD parse R = r_ok M ->
    map_src M = rm_src R /\ map_dst M = rm_dst R /\
    ~ raw_conflict Name Obj R /\
    NoDup (map fst (map_ens M)) /\
    NoDup (map fst (map_fks M)) /\
    NoDup (map fst (map_atts M)) /\
    (forall e e2, In (e, e2) (map_ens M) <-> In (e, e2) (raw_ens R)) /\
    (forall k st ks,
       In (k, (st, ks)) (map_fks M) <->
       exists path, In (k, st, path) (raw_fk_walks R) /\
                    walks Name Obj (rm_dst R) st path ks) /\
    (forall k i,
       In (k, i) (map_atts M) <->
       exists ra en ty,
         In (k, ra) (raw_atts R) /\
         maps_to (sch_atts (rm_src R)) k (en, ty) /\
         maps_to (raw_ens R) en (ai_en i) /\
         ai_var i = ra_var ra /\
         (forall y, ra_en ra = Some y -> y = ai_en i) /\
         In ty (sig_sorts (ts_sig (sch_ts (rm_dst R)))) /\
         unique_term Name Obj D parse (rm_dst R) (ra_var ra)
           (ai_en i) (ra_term ra) (s_ty ty) (ai_term i)) /\
    (forall k st path,
       In (k, st, path) (raw_fk_walks R) ->
       exists ks, In (k, (st, ks)) (map_fks M) /\
                  walks Name Obj (rm_dst R) st path ks) /\
    (forall k ra,
       In (k, ra) (raw_atts R) -> has_key (map_atts M) k).
  Proof.
    unfold read_mapping.
    destruct (dup_check Name Obj D R) as [w|] eqn:Hd; [intro H; discriminate H |].
    destruct (dup_none_agree R Hd) as [Ae [Af Aa]].
    cbv zeta.
    destruct (read_fks Name Obj D (rm_dst R)
                (Spec.base_instance_read.dedup (fk_walk_eqb Name D) (raw_fk_walks R)))
      as [fks|w] eqn:Hf; [| intro H; discriminate H].
    destruct (read_atts Name Obj D OD parse (rm_src R) (rm_dst R)
                (Spec.base_instance_read.dedup (name_pair_eqb Name D) (raw_ens R))
                (Spec.base_instance_read.dedup (att_entry_eqb Name D) (raw_atts R)))
      as [atts|w] eqn:Ha; [| intro H; discriminate H].
    intro H. injection H as <-. cbn [map_src map_dst map_ens map_fks map_atts].
    destruct (read_fks_ok _ _ _ Hf) as [F1 [F2 F3]].
    destruct (read_atts_ok _ _ _ _ _ Ha) as [A1 A2].
    pose proof (dedup_spec _ (mr_name_pair_eqb_iff Name D) (raw_ens R)) as Hens.
    pose proof (dedup_spec _ fk_walk_eqb_iff (raw_fk_walks R)) as Hfw.
    pose proof (dedup_spec _ att_entry_eqb_iff (raw_atts R)) as Hat.
    split; [reflexivity |]. split; [reflexivity |].
    split.
    { intro Hc. apply (proj2 (dup_check_correct_core Name Obj D R)) in Hc as [w Hw].
      rewrite Hd in Hw. discriminate Hw. }
    split.
    { apply nodup_map_inj; [apply dedup_nodup'; exact (mr_name_pair_eqb_iff Name D) |].
      intros [k v] [k' v'] Hx Hy E. cbn [fst] in E. subst k'.
      rewrite (Ae k v v' (proj1 (Hens _) Hx) (proj1 (Hens _) Hy)). reflexivity. }
    split.
    { rewrite F3. apply nodup_map_inj; [apply dedup_nodup'; exact fk_walk_eqb_iff |].
      intros [[k st] p] [[k' st'] p'] Hx Hy E. cbn [fst] in E. subst k'.
      apply (proj1 (Hfw _)) in Hx. apply (proj1 (Hfw _)) in Hy.
      apply raw_fk_walks_in in Hx as [Hx1 Hx2]. apply raw_fk_walks_in in Hy as [Hy1 Hy2].
      rewrite (Af _ _ _ Hx1 Hy1), (Ae _ _ _ Hx2 Hy2). reflexivity. }
    split.
    { rewrite (read_atts_fst _ _ _ _ _ Ha).
      apply nodup_map_inj; [apply dedup_nodup'; exact att_entry_eqb_iff |].
      intros [k ra] [k' ra'] Hx Hy E. cbn [fst] in E. subst k'.
      apply (proj1 (Hat _)) in Hx. apply (proj1 (Hat _)) in Hy.
      rewrite (Aa _ _ _ Hx Hy). reflexivity. }
    split.
    { intros e e2. exact (Hens (e, e2)). }
    split.
    { intros k st ks. split.
      - intro Hin. destruct (F1 _ _ _ Hin) as [path [Hp Hw]]. exists path.
        split; [exact (proj1 (Hfw _) Hp) | exact Hw].
      - intros [path [Hp Hw]].
        destruct (F2 _ _ _ (proj2 (Hfw _) Hp)) as [ks' [Hk Hw']].
        rewrite (walks_fun _ _ _ _ _ Hw Hw'). exact Hk. }
    split.
    { intros k [iv ien it]. cbn [ai_var ai_en ai_term]. split.
      - intro Hin. destruct (A1 _ Hin) as [[k' ra] [Hp Hr]].
        destruct (read_att_ok _ _ _ _ _ _ Hr)
          as [en [ty [e2 [t [Hm [He [Hy [Hty [Hi Hq]]]]]]]]].
        injection Hq as E1 E2 E3 E4. subst k' iv ien it.
        exists ra, en, ty. split; [exact (proj1 (Hat _) Hp) |]. split; [exact Hm |].
        split; [exact (maps_to_dedup_raw _ _ _ Ae He) |]. split; [reflexivity |].
        split; [exact Hy |]. split; [exact Hty |].
        exact (infer_att_unique Name Obj D OD parse (rm_dst R) (ra_var ra) e2
                 (ra_term ra) (s_ty ty) t Hi).
      - intros [ra [en [ty [Hin [Hm [He [Hv [Hy [Hty Hu]]]]]]]]].
        destruct (A2 _ (proj2 (Hat _) Hin)) as [q [Hq Hr]].
        destruct (read_att_ok _ _ _ _ _ _ Hr)
          as [en' [ty' [e2 [t [Hm' [He' [Hy' [Hty' [Hi Hqe]]]]]]]]].
        pose proof (maps_to_fun _ _ _ _ Hm Hm') as E. injection E as E1 E2.
        subst en' ty'.
        pose proof (maps_to_fun _ _ _ _ He (maps_to_dedup_raw _ _ _ Ae He')) as E3.
        subst e2.
        destruct (infer_att_unique Name Obj D OD parse (rm_dst R) (ra_var ra) ien
                    (ra_term ra) (s_ty ty) t Hi) as [[a [Hra Hag]] _].
        pose proof (proj2 Hu t a Hra Hag) as Et.
        rewrite Hqe, Et, <- Hv in Hq. exact Hq. }
    split.
    { intros k st path Hin.
      destruct (F2 _ _ _ (proj2 (Hfw _) Hin)) as [ks [Hk Hw]].
      exists ks. split; assumption. }
    { intros k ra Hin. destruct (A2 _ (proj2 (Hat _) Hin)) as [q [Hq Hr]].
      destruct (read_att_ok _ _ _ _ _ _ Hr)
        as [en [ty [e2 [t [_ [_ [_ [_ [_ Hqe]]]]]]]]].
      rewrite Hqe in Hq. eexists. exact Hq. }
  Qed.

End ReadProofs.

Theorem read_error_true_proof : Spec.base_mapping_read.read_error_true.
Proof.
  unfold Spec.base_mapping_read.read_error_true.
  intros Name Obj D OD parse R why H.
  exact (read_error_core Name Obj D OD parse R why H).
Qed.

Theorem read_ok_correct_proof : Spec.base_mapping_read.read_ok_correct.
Proof.
  unfold Spec.base_mapping_read.read_ok_correct.
  intros Name Obj D OD parse R M H.
  exact (read_ok_core Name Obj D OD parse R M H).
Qed.

(* read_check_correct: read, then check. The check verdict is ok exactly
   when the read succeeded with M and M passes map_wf. *)
Theorem read_check_correct_proof : Spec.base_mapping_read.read_check_correct.
Proof.
  unfold Spec.base_mapping_read.read_check_correct.
  intros Name Obj Cls Name_eq_dec Obj_eq_dec parse java_tys obj_test fk_var R M.
  unfold Spec.base_mapping_read.read_check_mapping.
  pose proof Proofs.base_mapping_check.map_check_correct_proof as Hm.
  unfold Spec.base_mapping_check.map_check_correct in Hm.
  destruct (Spec.base_mapping_read.read_mapping Name Obj Name_eq_dec Obj_eq_dec
              parse R) as [M' | why] eqn:E.
  - match goal with
    | |- context [ match Spec.base_mapping_check.map_check ?a1 ?a2 ?a3 ?a4 ?a5
                       ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 with _ => _ end ] =>
        destruct (Spec.base_mapping_check.map_check a1 a2 a3 a4 a5 a6 a7 a8 a9
                    a10 a11 a12 a13 a14) as [ | w] eqn:Hc
    end.
    + split.
      * intro H. injection H as <-.
        split; [reflexivity | exact (proj1 (Hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hc)].
      * intros [H _]. injection H as <-. reflexivity.
    + split.
      * intro H. discriminate H.
      * intros [H Hw]. injection H as <-.
        match type of Hc with
        | Spec.base_mapping_check.map_check ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7
            ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 = _ =>
            pose proof (proj2 (Hm _ _ _ _ _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9
                          a10 a11 a12 a13 a14) Hw) as Hok;
            rewrite Hc in Hok; discriminate Hok
        end.
  - cbn. split.
    + intro H. discriminate H.
    + intros [H _]. discriminate H.
Qed.
