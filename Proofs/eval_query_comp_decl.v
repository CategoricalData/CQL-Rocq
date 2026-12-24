(* Proofs for piece eval-query-comp, part "decl": the propositions
   query_comp_blocks, query_comp_atts and query_comp_fks.  Statements:
   Spec/eval_query_comp.v.
   The key lemma, qcd_phase1, reads the state built by qc_phase1 off
   qc_block_pairs: its FROM is qc_from_of ps, its fresh names qc_iso_of ps,
   its WHERE w1 ++ w1 with w1 = qc_q1_eqs with the full fresh names.  The
   first copy of w1 is renamed in qc_phase1 with the fresh names known so
   far; they agree with the full ones because the Q2 FROM names are
   distinct (qc_dedup, and qc_sort is a permutation).  No axioms. *)

From CqlCoq Require Import Spec.eval_query_comp.
From Stdlib Require Import List Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.rel_query.
From CqlCoq Require Import Proofs.eval_query_comp_core.
Import Spec.eval_query_comp.

(* Implicit parameters of the block-state projections, in this file only. *)
#[local] Arguments st_i {V Ty En1 Sym Fk1 Att1 Obj} _.
#[local] Arguments st_from {V Ty En1 Sym Fk1 Att1 Obj} _.
#[local] Arguments st_where {V Ty En1 Sym Fk1 Att1 Obj} _.
#[local] Arguments st_iso {V Ty En1 Sym Fk1 Att1 Obj} _.

(* ------------------------------------------------------------------ *)
(* Generic helpers.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma qcd_combine_snoc {A B : Type} (a : list A) (b : list B) (x : A) (z : B) :
  length a = length b -> combine (a ++ [x]) (b ++ [z]) = combine a b ++ [(x, z)].
Proof.
  revert b. induction a as [|a0 a IH]; intros [|b0 b] H; simpl in *;
    try discriminate; [reflexivity|].
  f_equal. apply IH. injection H as H. exact H.
Qed.

Lemma qcd_nodup_app_disj {A : Type} (l m : list A) (x : A) :
  NoDup (l ++ m) -> In x l -> In x m -> False.
Proof.
  induction l as [|a l IH]; simpl; intros H Hl Hm; [destruct Hl|].
  apply NoDup_cons_iff in H as [Ha H].
  destruct Hl as [<-|Hl].
  - apply Ha. apply in_or_app. right. exact Hm.
  - exact (IH H Hl Hm).
Qed.

Section Decl.

  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable hs_order : list V -> list V.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.

  Local Abbreviation qmap := (qc_map V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation qfold := (qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation iso_fwd := (qc_iso_fwd V V_eq_dec).
  Local Abbreviation iso_of := (qc_iso_of V Ty En1 nm).
  Local Abbreviation from_of := (qc_from_of V Ty En1 nm).
  Local Abbreviation add := (qc_add V Ty En1 Sym Fk1 Att1 Obj nm).
  Local Abbreviation rename := (qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation rename_eq :=
    (qc_rename_eq V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation gen_step := (qc_gen_step V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Obj Cls nm ent1_cmp entT_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation sk_step := (qc_sk_step V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Obj Cls nm y Ty_eq_dec).
  Local Abbreviation eqs_again := (qc_eqs_again V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls V_eq_dec En2_eq_dec).
  Local Abbreviation q1_block := (qc_q1_block V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Obj Cls En2_eq_dec).
  Local Abbreviation q2_block := (qc_q2_block V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    En3_eq_dec).
  Local Abbreviation q1_vars := (qc_q1_vars ent1_cmp entT_cmp V_eq_dec).
  Local Abbreviation has_ty := (qc_src_has_ty V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Ty_eq_dec).
  Local Abbreviation phase1 := (qc_phase1 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Obj Cls nm y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec).
  Local Abbreviation block_pairs := (qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec).
  Local Abbreviation q1_eqs := (qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation gen_blocks := (qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation fk := (qc_fk V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec).

  Local Abbreviation ST := (qc_st V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation B1 := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation tm1 := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation PS := (list ((V * V) * (En1 + Ty))).
  Local Abbreviation Q1T := (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation Q2T := (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).

  (* ---------------------------------------------------------------- *)
  (* Renaming is extensional in the renaming function.                 *)
  (* ---------------------------------------------------------------- *)

  Definition qcd_tm_ind (P : tm1 -> Prop)
      (Hv : forall x, P (t_var _ _ _ _ _ _ _ _ x))
      (Hs : forall f args, Forall P args -> P (t_sym _ _ _ _ _ _ _ _ f args))
      (Ha : forall a u, P u -> P (t_att _ _ _ _ _ _ _ _ a u))
      (Hf : forall k u, P u -> P (t_fk _ _ _ _ _ _ _ _ k u))
      (Hg : forall g, P (t_gen _ _ _ _ _ _ _ _ g))
      (Hk : forall s, P (t_sk _ _ _ _ _ _ _ _ s))
      (Ho : forall o ty, P (t_obj _ _ _ _ _ _ _ _ o ty)) : forall t, P t :=
    fix go (t : tm1) : P t :=
      match t with
      | t_var _ _ _ _ _ _ _ _ x => Hv x
      | t_sym _ _ _ _ _ _ _ _ f args =>
          Hs f args ((fix gol (l : list tm1) : Forall P l :=
                        match l with
                        | [] => Forall_nil P
                        | u :: l' => Forall_cons u (go u) (gol l')
                        end) args)
      | t_att _ _ _ _ _ _ _ _ a u => Ha a u (go u)
      | t_fk _ _ _ _ _ _ _ _ k u => Hf k u (go u)
      | t_gen _ _ _ _ _ _ _ _ g => Hg g
      | t_sk _ _ _ _ _ _ _ _ s => Hk s
      | t_obj _ _ _ _ _ _ _ _ o ty => Ho o ty
      end.

  Lemma qcd_rename_ext (b : bool) (f g : V -> V + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls) :
    (forall u, f u = g u) -> forall t : tm1, rename b f t = rename b g t.
  Proof.
    intros Hfg t.
    induction t as [x|s args HF|a u IH|k u IH|gg|s|o ty] using qcd_tm_ind; simpl;
      try reflexivity.
    - match goal with
      | |- match ?F1 args with _ => _ end = match ?F2 args with _ => _ end =>
          assert (G : F1 args = F2 args); [|rewrite G; reflexivity]
      end.
      induction HF as [|x l Hx HF IHF]; simpl; [reflexivity|].
      rewrite Hx, IHF. reflexivity.
    - rewrite IH. reflexivity.
    - rewrite IH. reflexivity.
    - rewrite Hfg. reflexivity.
    - destruct b; [rewrite Hfg|]; reflexivity.
  Qed.

  Lemma qcd_rename_eq_ext (f g : V -> V + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls) e :
    (forall u, f u = g u) -> rename_eq f e = rename_eq g e.
  Proof.
    intro H. unfold qc_rename_eq.
    rewrite (qcd_rename_ext true f g H (ieq_lhs e)).
    rewrite (qcd_rename_ext true f g H (ieq_rhs e)).
    reflexivity.
  Qed.

  Lemma qcd_map_ext {A B : Type} (f g : A -> B + qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
    (l : list A) : (forall x, f x = g x) -> qmap f l = qmap g l.
  Proof.
    intro H. induction l as [|a l IH]; simpl; [reflexivity|].
    rewrite H, IH. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The FROM names and fresh names of a list of pairs.                *)
  (* ---------------------------------------------------------------- *)

  Lemma qcd_names_snoc n : qc_names V nm (S n) = qc_names V nm n ++ [nm n].
  Proof. unfold qc_names. rewrite seq_S, map_app. reflexivity. Qed.

  Lemma qcd_names_length n : length (qc_names V nm n) = n.
  Proof. unfold qc_names. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma qcd_from_snoc (P : PS) x :
    from_of (P ++ [x]) = from_of P ++ [(nm (length P), snd x)].
  Proof.
    unfold qc_from_of. rewrite length_app, map_app.
    replace (length P + length [x]) with (S (length P)) by (simpl; lia).
    rewrite qcd_names_snoc. apply qcd_combine_snoc.
    rewrite qcd_names_length, length_map. reflexivity.
  Qed.

  Lemma qcd_iso_snoc (P : PS) x :
    iso_of (P ++ [x]) = (fst x, nm (length P)) :: iso_of P.
  Proof.
    unfold qc_iso_of. rewrite length_app, map_app.
    replace (length P + length [x]) with (S (length P)) by (simpl; lia).
    change (map fst [x]) with [fst x].
    rewrite qcd_names_snoc, qcd_combine_snoc.
    - rewrite rev_app_distr. reflexivity.
    - rewrite qcd_names_length, length_map. reflexivity.
  Qed.

  Lemma qcd_iso_of_app (X Y : PS) v u :
    (forall q, In q Y -> fst (fst q) <> v) ->
    iso_fwd (iso_of (X ++ Y)) v u = iso_fwd (iso_of X) v u.
  Proof.
    induction Y as [|x Y IH] using rev_ind; intro H.
    - rewrite app_nil_r. reflexivity.
    - rewrite app_assoc, qcd_iso_snoc.
      destruct x as [[a b] s]. simpl.
      destruct (V_eq_dec a v) as [E|E].
      + exfalso. apply (H ((a, b), s)); [apply in_or_app; right; left; reflexivity|].
        exact E.
      + apply IH. intros q Hq. apply H. apply in_or_app. left. exact Hq.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A block state that holds exactly the pairs P.                     *)
  (* ---------------------------------------------------------------- *)

  Definition qcd_rep (P : PS) (st : ST) : Prop :=
    st_i st = length P /\ st_from st = from_of P /\ st_iso st = iso_of P.

  Lemma qcd_add_rep v (P : PS) st (q : V * (En1 + Ty)) :
    qcd_rep P st ->
    qcd_rep (P ++ [((v, fst q), snd q)]) (add v st q) /\
    st_where (add v st q) = st_where st.
  Proof.
    intros [Hi [Hf Hiso]]. unfold qc_add. simpl.
    split; [split; [|split]|reflexivity]; simpl.
    - rewrite length_app, Hi. simpl. lia.
    - rewrite qcd_from_snoc, Hf, Hi. reflexivity.
    - rewrite qcd_iso_snoc, Hiso, Hi. reflexivity.
  Qed.

  Lemma qcd_fold_add v (qs : list (V * (En1 + Ty))) : forall (P : PS) st,
    qcd_rep P st ->
    qcd_rep (P ++ map (fun q : V * (En1 + Ty) => ((v, fst q), snd q)) qs)
      (fold_left (add v) qs st) /\
    st_where (fold_left (add v) qs st) = st_where st.
  Proof.
    induction qs as [|q qs IH]; intros P st H; simpl.
    - rewrite app_nil_r. split; [exact H | reflexivity].
    - destruct (qcd_add_rep v P st q H) as [H1 H2].
      destruct (IH _ _ H1) as [H3 H4].
      rewrite <- app_assoc in H3. split; [exact H3 | rewrite H4, H2; reflexivity].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The three loops of qc_phase1.                                     *)
  (* ---------------------------------------------------------------- *)

  Definition qcd_psA (gbs : list ((V * En2) * B1)) : PS :=
    concat (map (fun pb : (V * En2) * B1 =>
                   map (fun q : V * (En1 + Ty) => ((fst (fst pb), fst q), snd q))
                     (q1_vars (snd pb)))
              gbs).

  Definition qcd_psB (ss : list (V * Ty)) : PS :=
    map (fun p : V * Ty => ((fst p, y), @inr En1 Ty (snd p))) ss.

  Definition qcd_genblk (Q1 : Q1T) :=
    fun p : V * En2 =>
      match q1_block Q1 (snd p) with
      | inr er => inr er
      | inl b1 => inl (p, b1)
      end.

  Definition qcd_blockren (e : En3) (iso : list ((V * V) * V)) :=
    fun pb : (V * En2) * B1 =>
      let v := fst (fst pb) in
      qmap (rename_eq (fun u : V =>
                match iso_fwd iso v u with
                | Some w => inl w
                | None => inr (qc_no_iso e v u)
                end))
        (Spec.rel_query.qb_where (snd pb)).

  Lemma qcd_genblk_keys Q1 gs gbs :
    qmap (qcd_genblk Q1) gs = inl gbs -> map fst gbs = gs.
  Proof.
    intro H. rewrite <- (map_id gs).
    refine (qc_map_keys _ fst (fun x => x) _ _ _ H).
    intros p pb Hp. unfold qcd_genblk in Hp.
    destruct (q1_block Q1 (snd p)); [|discriminate].
    injection Hp as <-. reflexivity.
  Qed.

  Lemma qcd_phaseA (Q1 : Q1T) (e : En3) (Aft : PS) :
    forall gs (P : PS) st s1,
      NoDup (map fst gs) ->
      (forall p q, In p gs -> In q Aft -> fst (fst q) <> fst p) ->
      qcd_rep P st ->
      qfold (gen_step Q1 e) st gs = inl s1 ->
      exists gbs ws,
        qmap (qcd_genblk Q1) gs = inl gbs /\
        qcd_rep (P ++ qcd_psA gbs) s1 /\
        qmap (qcd_blockren e (iso_of (P ++ qcd_psA gbs ++ Aft))) gbs = inl ws /\
        st_where s1 = st_where st ++ concat ws.
  Proof.
    induction gs as [|p gs IH]; intros P st s1 Hnd Hdis Hrep Hf.
    - simpl in Hf. injection Hf as <-.
      exists [], []. simpl. rewrite !app_nil_r.
      split; [reflexivity | split; [exact Hrep | split; reflexivity]].
    - cbn [qc_fold] in Hf.
      destruct (gen_step Q1 e st p) as [st1|er] eqn:Hg; [|discriminate].
      unfold qc_gen_step in Hg.
      destruct (q1_block Q1 (snd p)) as [b1|er] eqn:Hb; [|discriminate].
      destruct (qcd_fold_add (fst p) (q1_vars b1) P st Hrep) as [Hrv Hwv].
      set (stv := fold_left (add (fst p)) (q1_vars b1) st) in *.
      unfold qc_add_eqs in Hg. cbv zeta in Hg.
      match type of Hg with
      | match ?m with _ => _ end = _ => destruct m as [es|er] eqn:Hes; [|discriminate]
      end.
      injection Hg as <-.
      set (blk := map (fun q : V * (En1 + Ty) => ((fst p, fst q), snd q)) (q1_vars b1))
        in *.
      apply NoDup_cons_iff in Hnd as [Hp Hnd].
      assert (Hdis' : forall p' q, In p' gs -> In q Aft -> fst (fst q) <> fst p').
      { intros p' q Hp' Hq. apply Hdis; [right; exact Hp' | exact Hq]. }
      destruct (IH (P ++ blk) (Build_qc_st _ _ _ _ _ _ _ (st_i stv) (st_from stv)
                  (st_where stv ++ es) (st_iso stv)) s1 Hnd Hdis' Hrv Hf)
        as [gbs [ws [H1 [H2 [H3 H4]]]]].
      { exists ((p, b1) :: gbs), (es :: ws).
        assert (Epsa : qcd_psA ((p, b1) :: gbs) = blk ++ qcd_psA gbs) by reflexivity.
        rewrite Epsa.
        split; [|split; [|split]].
        * cbn [qc_map]. rewrite H1. unfold qcd_genblk. rewrite Hb. reflexivity.
        * rewrite app_assoc. exact H2.
        * replace (P ++ (blk ++ qcd_psA gbs) ++ Aft)
            with ((P ++ blk) ++ (qcd_psA gbs ++ Aft)) by (rewrite !app_assoc; reflexivity).
          cbn [qc_map]. unfold qcd_blockren at 1. cbn [fst snd]. cbv zeta.
          rewrite H3.
          match goal with
          | |- match ?m with _ => _ end = _ =>
              assert (E : m = inl es); [|rewrite E; reflexivity]
          end.
          rewrite <- Hes. apply qcd_map_ext. intro eq0. apply qcd_rename_eq_ext.
          intro u. destruct Hrv as [_ [_ Hiso]]. rewrite Hiso.
          rewrite qcd_iso_of_app; [reflexivity|].
          intros q Hq E. apply in_app_or in Hq as [Hq|Hq].
          -- unfold qcd_psA in Hq. apply in_concat in Hq as [l0 [Hl0 Hq]].
             apply in_map_iff in Hl0 as [pb [<- Hpb]].
             apply in_map_iff in Hq as [q0 [<- _]]. simpl in E.
             apply Hp. rewrite <- (qcd_genblk_keys Q1 gs gbs H1).
             rewrite <- E. apply in_map. apply in_map. exact Hpb.
          -- apply (Hdis p q (or_introl eq_refl) Hq). exact E.
        * rewrite H4. simpl. rewrite Hwv, app_assoc. reflexivity. }
  Qed.

  Lemma qcd_phaseB (Q1 : Q1T) :
    forall (ss : list (V * Ty)) (P : PS) st s2,
      qcd_rep P st ->
      qfold (sk_step Q1) st ss = inl s2 ->
      qcd_rep (P ++ qcd_psB ss) s2 /\ st_where s2 = st_where st /\
      qfold (fun (_ : unit) (p : V * Ty) =>
               if has_ty Q1 (snd p) then inl tt
               else inr (qc_no_ty_block (snd p))) tt ss = inl tt.
  Proof.
    induction ss as [|p ss IH]; intros P st s2 Hrep Hf.
    - simpl in Hf. injection Hf as <-. unfold qcd_psB. simpl. rewrite app_nil_r.
      split; [exact Hrep | split; reflexivity].
    - cbn [qc_fold] in Hf. unfold qc_sk_step in Hf.
      destruct (has_ty Q1 (snd p)) eqn:Hh; [|discriminate].
      destruct (qcd_add_rep (fst p) P st (y, @inr En1 Ty (snd p)) Hrep) as [H1 H2].
      destruct (IH _ _ _ H1 Hf) as [H3 [H4 H5]].
      split; [|split].
      + unfold qcd_psB in *. rewrite <- app_assoc in H3. exact H3.
      + rewrite H4, H2. reflexivity.
      + cbn [qc_fold]. rewrite Hh. exact H5.
  Qed.

  Lemma qcd_phaseC (Q1 : Q1T) (e : En3) :
    forall gs gbs st s',
      qmap (qcd_genblk Q1) gs = inl gbs ->
      qfold (eqs_again Q1 e) st gs = inl s' ->
      exists ws, qmap (qcd_blockren e (st_iso st)) gbs = inl ws /\
        st_where s' = st_where st ++ concat ws /\
        st_i s' = st_i st /\ st_from s' = st_from st /\ st_iso s' = st_iso st.
  Proof.
    induction gs as [|p gs IH]; intros gbs st s' Hm Hf.
    - simpl in Hm, Hf. injection Hm as <-. injection Hf as <-.
      exists []. simpl. rewrite app_nil_r. auto.
    - cbn [qc_map] in Hm. unfold qcd_genblk at 1 in Hm.
      destruct (q1_block Q1 (snd p)) as [b1|er] eqn:Hb; [|discriminate].
      destruct (qmap (qcd_genblk Q1) gs) as [l|er] eqn:Hgs; [|discriminate].
      injection Hm as <-.
      cbn [qc_fold] in Hf.
      destruct (eqs_again Q1 e st p) as [st1|er] eqn:He; [|discriminate].
      unfold qc_eqs_again in He. rewrite Hb in He.
      unfold qc_add_eqs in He. cbv zeta in He.
      match type of He with
      | match ?m with _ => _ end = _ => destruct m as [es|er] eqn:Hes; [|discriminate]
      end.
      injection He as <-.
      destruct (IH l _ s' eq_refl Hf) as [ws [H1 [H2 [H3 [H4 H5]]]]].
      simpl in H1, H2, H3, H4, H5.
      exists (es :: ws). split; [|split; [|split; [|split]]].
      + cbn [qc_map]. unfold qcd_blockren at 1. cbn [fst snd]. cbv zeta.
        rewrite Hes. rewrite H1. reflexivity.
      + rewrite H2. simpl. rewrite app_assoc. reflexivity.
      + exact H3.
      + exact H4.
      + exact H5.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The Q2 FROM names are distinct.                                   *)
  (* ---------------------------------------------------------------- *)

  Lemma qcd_insert_perm {X : Type} (cmp : V * X -> V * X -> comparison) p l :
    Permutation (qc_insert cmp p l) (p :: l).
  Proof.
    induction l as [|a l IH]; simpl; [reflexivity|].
    destruct (cmp p a); try reflexivity;
      (eapply Permutation_trans; [apply perm_skip; exact IH | apply perm_swap]).
  Qed.

  Lemma qcd_sort_perm {X : Type} (cmp : V * X -> V * X -> comparison) l :
    Permutation (qc_sort cmp l) l.
  Proof.
    unfold qc_sort.
    assert (G : forall l acc, Permutation
              (fold_left (fun acc p => qc_insert cmp p acc) l acc) (l ++ acc)).
    { induction l0 as [|a l0 IH]; intro acc; simpl; [reflexivity|].
      eapply Permutation_trans; [apply IH|].
      eapply Permutation_trans; [apply Permutation_app_head; apply qcd_insert_perm|].
      apply Permutation_sym. apply Permutation_middle. }
    rewrite <- (app_nil_r l) at 2. apply G.
  Qed.

  Lemma qcd_mem_false x (l : list V) :
    Spec.base_term_type.mem_dec V_eq_dec x l = false -> ~ In x l.
  Proof.
    induction l as [|a l IH]; simpl; [intros _ []|].
    destruct (V_eq_dec x a) as [E|E]; [discriminate|].
    intros H [H'|H']; [apply E; symmetry; exact H' | exact (IH H H')].
  Qed.

  Lemma qcd_dedup_nodup {X : Type} : forall (l : list (V * X)) seen,
    NoDup (map fst (qc_dedup V_eq_dec seen l)) /\
    (forall x, In x (map fst (qc_dedup V_eq_dec seen l)) -> ~ In x seen).
  Proof.
    induction l as [|[x s] l IH]; intro seen; simpl.
    - split; [constructor | intros _ []].
    - destruct (Spec.base_term_type.mem_dec V_eq_dec x seen) eqn:Hm.
      + apply IH.
      + destruct (IH (x :: seen)) as [H1 H2]. simpl. split.
        * constructor; [|exact H1]. intro Hx. apply (H2 x Hx). left. reflexivity.
        * intros z [<-|Hz].
          -- apply qcd_mem_false. exact Hm.
          -- intro Hs. apply (H2 z Hz). right. exact Hs.
  Qed.

  Lemma qcd_split_perm {E : Type} (l : list (V * (E + Ty))) :
    Permutation (map fst l)
      (map fst (Spec.rel_query.qb_gens_of l) ++ map fst (Spec.rel_query.qb_sks_of l)).
  Proof.
    induction l as [|[x [en|ty]] l IH]; simpl; [reflexivity| |].
    - apply perm_skip. exact IH.
    - eapply Permutation_trans; [apply perm_skip; exact IH|].
      apply Permutation_middle.
  Qed.

  Lemma qcd_from_nodup {E : Type} (cg : V * E -> V * E -> comparison)
    (ct : V * Ty -> V * Ty -> comparison) (from : list (V * (E + Ty))) :
    let fr := qc_dedup V_eq_dec [] from in
    NoDup (map fst (qc_sort cg (Spec.rel_query.qb_gens_of fr))
           ++ map fst (qc_sort ct (Spec.rel_query.qb_sks_of fr))).
  Proof.
    intro fr.
    apply (Permutation_NoDup (l := map fst fr)); [|apply qcd_dedup_nodup].
    eapply Permutation_trans; [apply qcd_split_perm|].
    apply Permutation_app; apply Permutation_map; apply Permutation_sym;
      apply qcd_sort_perm.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The state built by qc_phase1.                                     *)
  (* ---------------------------------------------------------------- *)

  Lemma qcd_phase1 (Q1 : Q1T) (Q2 : Q2T) (e : En3) st :
    phase1 Q1 Q2 e = inl st ->
    exists b2 ps w1,
      q2_block Q2 e = inl b2 /\
      block_pairs Q1 Q2 e = inl ps /\
      qcd_rep ps st /\
      q1_eqs Q1 e (iso_of ps) b2 = inl w1 /\
      st_where st = w1 ++ w1.
  Proof.
    intro H. unfold qc_phase1 in H.
    destruct (q2_block Q2 e) as [b2|er] eqn:Hb2; [|discriminate].
    cbv zeta in H.
    set (fr := qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b2)) in *.
    set (gs := qc_sort ent2_cmp (Spec.rel_query.qb_gens_of fr)) in *.
    set (ss := qc_sort entT_cmp (Spec.rel_query.qb_sks_of fr)) in *.
    destruct (qfold (gen_step Q1 e) (Build_qc_st _ _ _ _ _ _ _ 0 [] [] []) gs)
      as [s1|er] eqn:HA; [|discriminate].
    destruct (qfold (sk_step Q1) s1 ss) as [s2|er] eqn:HB; [|discriminate].
    pose proof (qcd_from_nodup ent2_cmp entT_cmp (Spec.rel_query.qb_from b2)) as Hnd.
    cbv zeta in Hnd. fold fr gs ss in Hnd.
    destruct (qcd_phaseA Q1 e (qcd_psB ss) gs [] (Build_qc_st _ _ _ _ _ _ _ 0 [] [] []) s1
                (NoDup_app_remove_r _ _ Hnd)) as [gbs [ws [A1 [A2 [A3 A4]]]]].
    { intros p q Hp Hq E. unfold qcd_psB in Hq.
      apply in_map_iff in Hq as [p' [<- Hp']]. simpl in E.
      apply (qcd_nodup_app_disj _ _ (fst p) Hnd).
      - apply in_map. exact Hp.
      - rewrite <- E. apply in_map. exact Hp'. }
    { unfold qcd_rep. simpl. auto. }
    { exact HA. }
    simpl in A2, A3, A4.
    destruct (qcd_phaseB Q1 ss _ _ _ A2 HB) as [B1 [B2 B3]].
    destruct (qcd_phaseC Q1 e gs gbs s2 st A1 H) as [wsC [C1 [C2 [C3 [C4 C5]]]]].
    assert (Egb : gen_blocks Q1 b2 = inl gbs) by exact A1.
    assert (Hps : block_pairs Q1 Q2 e = inl (qcd_psA gbs ++ qcd_psB ss)).
    { unfold qc_block_pairs. rewrite Hb2, Egb.
      match goal with
      | |- match ?m with _ => _ end = _ =>
          assert (E : m = inl tt) by exact B3; rewrite E
      end.
      reflexivity. }
    destruct B1 as [Bi [Bf Biso]].
    rewrite Biso in C1. rewrite A3 in C1. injection C1 as <-.
    exists b2, (qcd_psA gbs ++ qcd_psB ss), (concat ws).
    split; [reflexivity|]. split; [exact Hps|]. split; [|split].
    - unfold qcd_rep. rewrite C3, C4, C5. auto.
    - unfold qc_q1_eqs. rewrite Egb.
      match goal with
      | |- match ?m with _ => _ end = _ =>
          assert (E : m = inl ws) by exact A3; rewrite E
      end.
      reflexivity.
    - rewrite C2, B2, A4. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The block states of query_comp, and qc_fk reads only part of them. *)
  (* ---------------------------------------------------------------- *)

  Lemma qcd_tabs (Q1 : Q1T) (Q2 : Q2T) (l : list En3) (tabs : list (En3 * ST)) e st :
    qmap (fun e : En3 => match phase1 Q1 Q2 e with
                         | inr er => inr er
                         | inl st => inl (e, st)
                         end) l = inl tabs ->
    Spec.base_term_type.assoc_lookup En3_eq_dec e tabs = Some st ->
    phase1 Q1 Q2 e = inl st.
  Proof.
    intros Hm Hl. apply qc_assoc_lookup_in in Hl.
    destruct (qc_map_in_inv _ _ _ Hm _ Hl) as [x [_ Hx]].
    cbv beta in Hx.
    destruct (phase1 Q1 Q2 x) as [s|er] eqn:Hp; [|discriminate].
    injection Hx as H1 H2. subst. exact Hp.
  Qed.

  Lemma qcd_fk_tabs (Q1 : Q1T) (Q2 : Q2T) (tabs tabs' : list (En3 * ST)) k e1 e2
    (s1 s2 s1' s2' : ST) :
    Spec.base_term_type.assoc_lookup En3_eq_dec e1 tabs = Some s1 ->
    Spec.base_term_type.assoc_lookup En3_eq_dec e2 tabs = Some s2 ->
    Spec.base_term_type.assoc_lookup En3_eq_dec e1 tabs' = Some s1' ->
    Spec.base_term_type.assoc_lookup En3_eq_dec e2 tabs' = Some s2' ->
    st_iso s1 = st_iso s1' -> st_iso s2 = st_iso s2' -> st_from s2 = st_from s2' ->
    fk Q1 Q2 tabs k e1 e2 = fk Q1 Q2 tabs' k e1 e2.
  Proof.
    intros L1 L2 L1' L2' I1 I2 F2. unfold qc_fk.
    rewrite L1, L2, L1', L2'. cbv beta iota. rewrite I1, I2, F2. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The three propositions.                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma qcd_blocks : @qc_blocks_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.
  Proof.
    unfold qc_blocks_prop. intros Q1 Q2 Q e b Hq Hb.
    unfold query_comp in Hq.
    apply qc_bind_inv in Hq as [tabs [E1 Hq]].
    apply qc_bind_inv in Hq as [ens [E2 Hq]].
    apply qc_bind_inv in Hq as [fks [E3 Hq]].
    apply qc_bind_inv in Hq as [atts [E4 Hq]].
    injection Hq as <-.
    unfold Spec.rel_query.q_block_of in Hb. cbn [Spec.rel_query.q_ens] in Hb.
    assert (HK : forall (x : En3 * ST) w,
      (fun p : En3 * ST =>
         match qc_phase2 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
                 mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                 Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 (fst p) (snd p) with
         | inr er => inr er
         | inl es => inl (fst p, Spec.rel_query.Build_q_block (st_from (snd p))
                                   (st_where (snd p) ++ es))
         end) x = inl w -> fst w = fst x).
    { intros x w H. cbv beta in H.
      match type of H with
      | (match ?m with _ => _ end) = _ => destruct m; [|discriminate]
      end.
      injection H as <-. reflexivity. }
    assert (K2 : map fst ens = map fst tabs) by exact (qc_map_keys _ fst fst _ _ HK E2).
    assert (Hin : In e (map fst tabs)).
    { rewrite <- K2. apply in_map_iff. exists (e, b). split; [reflexivity|].
      exact (qc_assoc_lookup_in _ _ _ _ Hb). }
    destruct (qc_assoc_lookup_some En3_eq_dec e tabs Hin) as [st Hst].
    destruct (qc_map_assoc En3_eq_dec _ tabs ens e st HK E2 Hst) as [c [Hc Hf]].
    rewrite Hc in Hb. injection Hb as <-.
    cbv beta in Hf. cbn [fst snd] in Hf.
    destruct (qc_phase2 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
                 mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                 Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 e st) as [es|er] eqn:Hp2;
      [|discriminate].
    injection Hf as <-.
    pose proof (qcd_tabs Q1 Q2 _ tabs e st E1 Hst) as Hp1.
    destruct (qcd_phase1 Q1 Q2 e st Hp1)
      as [b2 [ps [w1 [H1 [H2 [[Ri [Rf Riso]] [H4 H5]]]]]]].
    unfold qc_phase2 in Hp2. rewrite H1 in Hp2. cbv beta iota in Hp2.
    rewrite Riso in Hp2.
    unfold qc_block_decl. rewrite H1, H2, H4. cbv beta iota.
    unfold qc_q2_eqs.
    match type of Hp2 with
    | (match ?m with _ => _ end) = _ => destruct m as [ls|er] eqn:Hm; [|discriminate]
    end.
    injection Hp2 as <-. rewrite Rf, H5, <- app_assoc. reflexivity.
  Qed.

  Lemma qcd_atts : @qc_atts_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.
  Proof.
    unfold qc_atts_prop. intros Q1 Q2 Q a e ty Hq Ha.
    unfold query_comp in Hq.
    apply qc_bind_inv in Hq as [tabs [E1 Hq]].
    apply qc_bind_inv in Hq as [ens [E2 Hq]].
    apply qc_bind_inv in Hq as [fks [E3 Hq]].
    apply qc_bind_inv in Hq as [atts [E4 Hq]].
    injection Hq as <-.
    refine (_ (qc_map_assoc Att3_eq_dec _ _ atts a (e, ty) _ E4 Ha)).
    2:{ intros x w H. cbv beta in H.
        match type of H with
        | (match ?m with _ => _ end) = _ => destruct m; [|discriminate]
        end.
        injection H as <-. reflexivity. }
    intros [t [Ht Hf]]. exists t. split.
    2:{ unfold Spec.rel_query.q_att_of. cbn [Spec.rel_query.q_atts]. exact Ht. }
    cbv beta in Hf. cbn [fst snd] in Hf.
    match type of Hf with
    | (match ?m with _ => _ end) = _ => destruct m as [t0|er] eqn:Hat; [|discriminate]
    end.
    injection Hf as <-.
    unfold qc_att in Hat.
    match type of Hat with
    | (match ?m with _ => _ end) = _ => destruct m as [h|] eqn:Hh; [|discriminate]
    end.
    destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e tabs) as [st|] eqn:Hst;
      [|discriminate].
    pose proof (qcd_tabs Q1 Q2 _ tabs e st E1 Hst) as Hp1.
    destruct (qcd_phase1 Q1 Q2 e st Hp1)
      as [b2 [ps [w1 [H1 [H2 [[Ri [Rf Riso]] [H4 H5]]]]]]].
    unfold qc_att_decl. rewrite H2, Hh. cbv beta iota. rewrite <- Riso. exact Hat.
  Qed.

  Lemma qcd_fks : @qc_fks_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.
  Proof.
    unfold qc_fks_prop. intros Q1 Q2 Q k e1 e2 Hq Hk.
    unfold query_comp in Hq.
    apply qc_bind_inv in Hq as [tabs [E1 Hq]].
    apply qc_bind_inv in Hq as [ens [E2 Hq]].
    apply qc_bind_inv in Hq as [fks [E3 Hq]].
    apply qc_bind_inv in Hq as [atts [E4 Hq]].
    injection Hq as <-.
    refine (_ (qc_map_assoc Fk3_eq_dec _ _ fks k (e1, e2) _ E3 Hk)).
    2:{ intros x w H. cbv beta in H.
        match type of H with
        | (match ?m with _ => _ end) = _ => destruct m; [|discriminate]
        end.
        injection H as <-. reflexivity. }
    intros [c [Hc Hf]]. exists c. split.
    2:{ unfold Spec.rel_query.q_fk_of. cbn [Spec.rel_query.q_fks]. exact Hc. }
    cbv beta in Hf. cbn [fst snd] in Hf.
    match type of Hf with
    | (match ?m with _ => _ end) = _ => destruct m as [c0|er] eqn:Hfk; [|discriminate]
    end.
    injection Hf as <-.
    pose proof Hfk as Hfk'. unfold qc_fk in Hfk'.
    match type of Hfk' with
    | (match ?m with _ => _ end) = _ => destruct m as [h|]; [|discriminate]
    end.
    destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e2 tabs) as [s2|] eqn:L2;
      [|discriminate].
    destruct (Spec.base_term_type.assoc_lookup En3_eq_dec e1 tabs) as [s1|] eqn:L1;
      [|discriminate].
    clear Hfk'.
    destruct (qcd_phase1 Q1 Q2 e1 s1 (qcd_tabs Q1 Q2 _ tabs e1 s1 E1 L1))
      as [b1 [ps1 [v1 [_ [P1 [[_ [F1 I1]] _]]]]]].
    destruct (qcd_phase1 Q1 Q2 e2 s2 (qcd_tabs Q1 Q2 _ tabs e2 s2 E1 L2))
      as [b2 [ps2 [v2 [_ [P2 [[_ [F2 I2]] _]]]]]].
    unfold qc_fk_decl. rewrite P1, P2. cbv beta iota. rewrite <- Hfk.
    symmetry.
    destruct (En3_eq_dec e2 e1) as [<-|Hne].
    - rewrite L1 in L2. injection L2 as <-.
      apply (qcd_fk_tabs Q1 Q2 tabs _ k e2 e2 s1 s1
               (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps1)
               (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps1)); try assumption.
      + simpl. destruct (En3_eq_dec e2 e2) as [_|n]; [reflexivity | contradiction n; reflexivity].
      + simpl. destruct (En3_eq_dec e2 e2) as [_|n]; [reflexivity | contradiction n; reflexivity].
    - apply (qcd_fk_tabs Q1 Q2 tabs _ k e1 e2 s1 s2
               (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps1)
               (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps2)); try assumption.
      + simpl. destruct (En3_eq_dec e1 e1) as [_|n]; [reflexivity | contradiction n; reflexivity].
      + simpl. destruct (En3_eq_dec e2 e1) as [E|_]; [contradiction Hne|].
        destruct (En3_eq_dec e2 e2) as [_|n]; [reflexivity | contradiction n; reflexivity].
  Qed.

End Decl.

Lemma query_comp_blocks_proof : query_comp_blocks.
Proof. unfold query_comp_blocks. intros. apply qcd_blocks. Qed.

Lemma query_comp_atts_proof : query_comp_atts.
Proof. unfold query_comp_atts. intros. apply qcd_atts. Qed.

Lemma query_comp_fks_proof : query_comp_fks.
Proof. unfold query_comp_fks. intros. apply qcd_fks. Qed.

Print Assumptions query_comp_blocks_proof.
Print Assumptions query_comp_atts_proof.
Print Assumptions query_comp_fks_proof.
