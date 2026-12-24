(* Proofs for piece eval-query-comp, part "ok": the proof of query_comp_ok
   (qc_ok_prop). Statement: Spec/eval_query_comp.v.
   Helpers are prefixed qco_. No axioms.

   Plan: for each entity e of U whose block declaration builds,
   qc_phase1 builds a state whose fresh names (st_iso) and FROM
   (st_from) are those of qc_block_pairs (qc_iso_of ps, qc_from_of ps);
   the renamings of phase 1 with the fresh names known so far agree with
   those with all the fresh names, as the FROM names of a Q2 block are
   distinct.  Then phase 2, the foreign keys and the attributes compute
   what qc_block_decl, qc_fk_decl and qc_att_decl compute. *)

From CqlCoq Require Import Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_query_comp_core.
From Stdlib Require Import List Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.rel_query.
From CqlCoq Require Proofs.base_term.
Import Spec.eval_query_comp.

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section QCO.

  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable hs_order : list V -> list V.
  Variable V_eq_dec    : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.

  Local Abbreviation ERR := (qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation TM1 := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation EQ1 := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation B1 := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation PAIR := ((V * V) * (En1 + Ty))%type.
  Local Abbreviation QMAP := (qc_map V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation QFOLD := (qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation RENAME :=
    (qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation RENEQ :=
    (qc_rename_eq V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation FWD := (qc_iso_fwd V V_eq_dec).
  Local Abbreviation ISOOF := (qc_iso_of V Ty En1 nm).
  Local Abbreviation FROMOF := (qc_from_of V Ty En1 nm).
  Local Abbreviation ADD := (qc_add V Ty En1 Sym Fk1 Att1 Obj nm).
  Local Abbreviation GSTEP := (qc_gen_step V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls nm ent1_cmp entT_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation SSTEP := (qc_sk_step V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls nm y Ty_eq_dec).
  Local Abbreviation AGAIN := (qc_eqs_again V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls V_eq_dec En2_eq_dec).
  Local Abbreviation PH1 := (qc_phase1 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls nm y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
    En3_eq_dec).
  Local Abbreviation PH2 := (qc_phase2 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec).
  Local Abbreviation FK := (qc_fk V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls mid_java_tys obj_test hs_order V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec).
  Local Abbreviation ATT := (qc_att V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Att3_eq_dec).
  Local Abbreviation BDECL := (qc_block_decl V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec).
  Local Abbreviation BPAIRS := (qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
    En3_eq_dec).
  Local Abbreviation GBLOCKS := (qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation Q1EQS := (qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation Q2EQS := (qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls mid_java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec).
  Local Abbreviation FKDECL := (qc_fk_decl V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec).
  Local Abbreviation ATTDECL := (qc_att_decl V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
    Fk3 Att3 Obj Cls mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Att3_eq_dec).
  Local Abbreviation Q1B := (qc_q1_block V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
    Att3 Obj Cls En2_eq_dec).
  Local Abbreviation Q2B := (qc_q2_block V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    En3_eq_dec).
  Local Abbreviation HASTY := (qc_src_has_ty V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
    Ty_eq_dec).
  Local Abbreviation Q1VARS := (qc_q1_vars ent1_cmp entT_cmp V_eq_dec).
  Local Abbreviation MK pre W :=
    (Build_qc_st V Ty En1 Sym Fk1 Att1 Obj (length pre) (FROMOF pre) W (ISOOF pre)).
  Local Abbreviation BLK := (fun pb : (V * En2) * B1 =>
    map (fun q : V * (En1 + Ty) => ((fst (fst pb), fst q), snd q))
      (Q1VARS (snd pb))).
  Local Abbreviation SKP := (fun p : V * Ty => ((fst p, y), @inr En1 Ty (snd p))).
  Local Abbreviation FF iso e v := (fun u : V =>
    match FWD iso v u with
    | Some w => inl w
    | None => inr (qc_no_iso e v u)
    end).

  (* ---------------------------------------------------------------- *)
  (* Renaming with pointwise equal functions.                          *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_rename_ext (b : bool) (f g : V -> V + ERR) :
    (forall u, f u = g u) -> forall t : TM1, RENAME b f t = RENAME b g t.
  Proof.
    intros Hfg.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj
              (fun t => RENAME b f t = RENAME b g t) _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros s args HF.
      assert (Hgo :
        (fix go (l : list TM1) : list TM1 + ERR :=
           match l with
           | [] => inl []
           | x :: l' =>
               match RENAME b f x with
               | inr er => inr er
               | inl x' =>
                   match go l' with
                   | inr er => inr er
                   | inl xs => inl (x' :: xs)
                   end
               end
           end) args =
        (fix go (l : list TM1) : list TM1 + ERR :=
           match l with
           | [] => inl []
           | x :: l' =>
               match RENAME b g x with
               | inr er => inr er
               | inl x' =>
                   match go l' with
                   | inr er => inr er
                   | inl xs => inl (x' :: xs)
                   end
               end
           end) args).
      { induction HF as [|a l Ha Hl IH]; [reflexivity|].
        cbv beta iota. rewrite Ha, IH. reflexivity. }
      exact (f_equal (fun r : list TM1 + ERR =>
                        match r with
                        | inr er => inr er
                        | inl xs => inl (Spec.base_term.t_sym s xs)
                        end) Hgo).
    - intros a u Hu. simpl. rewrite Hu. reflexivity.
    - intros k u Hu. simpl. rewrite Hu. reflexivity.
    - intros x. simpl. rewrite Hfg. reflexivity.
    - intros x. simpl. destruct b; [rewrite Hfg|]; reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma qco_map_reneq_ext (f g : V -> V + ERR) (l : list EQ1) :
    (forall u, f u = g u) -> QMAP (RENEQ f) l = QMAP (RENEQ g) l.
  Proof.
    intro Hfg. induction l as [|q l IH]; [reflexivity|].
    assert (E : RENEQ f q = RENEQ g q).
    { unfold qc_rename_eq.
      rewrite (qco_rename_ext true f g Hfg (ieq_lhs q)).
      rewrite (qco_rename_ext true f g Hfg (ieq_rhs q)).
      reflexivity. }
    simpl. rewrite E, IH. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The fresh names.                                                  *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_combine_snoc {A B : Type} (a : list A) (b : list B) (x : A) (z : B) :
    length a = length b -> combine (a ++ [x]) (b ++ [z]) = combine a b ++ [(x, z)].
  Proof.
    revert b. induction a as [|a0 a IH]; intros [|b0 b] H; simpl in *;
      try discriminate; [reflexivity|].
    rewrite IH by (injection H; auto). reflexivity.
  Qed.

  Lemma qco_names_snoc (n : nat) : qc_names V nm (S n) = qc_names V nm n ++ [nm n].
  Proof.
    unfold qc_names. rewrite seq_S, map_app. reflexivity.
  Qed.

  Lemma qco_names_length (n : nat) : length (qc_names V nm n) = n.
  Proof. unfold qc_names. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma qco_from_snoc (pre : list PAIR) (x : PAIR) :
    FROMOF (pre ++ [x]) = FROMOF pre ++ [(nm (length pre), snd x)].
  Proof.
    unfold qc_from_of. rewrite length_app. simpl.
    rewrite PeanoNat.Nat.add_1_r, qco_names_snoc, map_app.
    apply qco_combine_snoc. rewrite qco_names_length, length_map. reflexivity.
  Qed.

  Lemma qco_iso_snoc (pre : list PAIR) (x : PAIR) :
    ISOOF (pre ++ [x]) = (fst x, nm (length pre)) :: ISOOF pre.
  Proof.
    unfold qc_iso_of.
    replace (combine (map fst (pre ++ [x])) (qc_names V nm (length (pre ++ [x]))))
      with (combine (map fst pre) (qc_names V nm (length pre))
            ++ [(fst x, nm (length pre))]).
    - rewrite rev_app_distr. reflexivity.
    - rewrite length_app. simpl length.
      rewrite PeanoNat.Nat.add_1_r, qco_names_snoc, map_app.
      symmetry. apply qco_combine_snoc.
      rewrite qco_names_length, length_map. reflexivity.
  Qed.

  Lemma qco_add_mk (v : V) (pre : list PAIR) (W : list EQ1) (q : V * (En1 + Ty)) :
    ADD v (MK pre W) q = MK (pre ++ [((v, fst q), snd q)]) W.
  Proof.
    unfold qc_add. cbn [st_i st_from st_where st_iso].
    rewrite qco_from_snoc, qco_iso_snoc, length_app. simpl.
    rewrite PeanoNat.Nat.add_1_r. reflexivity.
  Qed.

  Lemma qco_add_fold (v : V) (qs : list (V * (En1 + Ty))) :
    forall (pre : list PAIR) (W : list EQ1),
    fold_left (ADD v) qs (MK pre W)
    = MK (pre ++ map (fun q : V * (En1 + Ty) => ((v, fst q), snd q)) qs) W.
  Proof.
    induction qs as [|q qs IH]; intros pre W; simpl.
    - rewrite app_nil_r. reflexivity.
    - rewrite qco_add_mk, IH, <- app_assoc. reflexivity.
  Qed.

  Lemma qco_iso_app (rest : list PAIR) :
    forall pre : list PAIR, exists X,
      ISOOF (pre ++ rest) = X ++ ISOOF pre /\
      (forall z, In z X -> In (fst z) (map fst rest)).
  Proof.
    induction rest as [|r rest IH]; intro pre.
    - exists []. rewrite app_nil_r. split; [reflexivity | intros z []].
    - destruct (IH (pre ++ [r])) as [X [HX HXin]].
      exists (X ++ [(fst r, nm (length pre))]).
      split.
      + replace (pre ++ r :: rest) with ((pre ++ [r]) ++ rest)
          by (rewrite <- app_assoc; reflexivity).
        rewrite HX, qco_iso_snoc, <- app_assoc. reflexivity.
      + intros z Hz. apply in_app_or in Hz as [Hz|[<-|[]]].
        * right. apply HXin. exact Hz.
        * left. reflexivity.
  Qed.

  Lemma qco_fwd_app (X L : list ((V * V) * V)) (v u : V) :
    (forall z, In z X -> fst (fst z) <> v) -> FWD (X ++ L) v u = FWD L v u.
  Proof.
    induction X as [|[[a b] w] X IH]; intro H; [reflexivity|].
    simpl. destruct (V_eq_dec a v) as [->|Hn].
    - exfalso. apply (H ((v, b), w)); [left; reflexivity | reflexivity].
    - apply IH. intros z Hz. apply H. right. exact Hz.
  Qed.

  Lemma qco_fwd_agree (pre rest : list PAIR) (v u : V) :
    ~ In v (map (fun r : PAIR => fst (fst r)) rest) ->
    FWD (ISOOF (pre ++ rest)) v u = FWD (ISOOF pre) v u.
  Proof.
    intro Hv. destruct (qco_iso_app rest pre) as [X [HX HXin]].
    rewrite HX. apply qco_fwd_app.
    intros z Hz Heq. apply Hv. specialize (HXin z Hz).
    apply in_map_iff in HXin as [r [Hr Hin]].
    apply in_map_iff. exists r. split; [|exact Hin].
    rewrite Hr. exact Heq.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Distinct FROM names.                                              *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_mem_false (x : V) (l : list V) :
    mem_dec V_eq_dec x l = false -> ~ In x l.
  Proof.
    induction l as [|a l IH]; simpl; [intros _ []|].
    destruct (V_eq_dec x a) as [_|Hn]; [discriminate|].
    intros H [->|Hin]; [apply Hn; reflexivity | exact (IH H Hin)].
  Qed.

  Lemma qco_dedup_nodup {X : Type} (l : list (V * X)) :
    forall seen : list V,
      NoDup (map fst (qc_dedup V_eq_dec seen l)) /\
      (forall x, In x (map fst (qc_dedup V_eq_dec seen l)) -> ~ In x seen).
  Proof.
    induction l as [|[x s] l IH]; intro seen; simpl.
    - split; [constructor | intros _ []].
    - destruct (mem_dec V_eq_dec x seen) eqn:Hm.
      + apply IH.
      + apply qco_mem_false in Hm.
        destruct (IH (x :: seen)) as [H1 H2]. simpl.
        split.
        * constructor; [|exact H1].
          intro Hin. apply (H2 x Hin). left. reflexivity.
        * intros z [<-|Hz]; [exact Hm|].
          intro Hs. apply (H2 z Hz). right. exact Hs.
  Qed.

  Lemma qco_insert_perm {X : Type} (cmp : V * X -> V * X -> comparison)
    (p : V * X) (l : list (V * X)) :
    Permutation (qc_insert cmp p l) (p :: l).
  Proof.
    induction l as [|q l IH]; simpl; [reflexivity|].
    destruct (cmp p q); try reflexivity;
      (eapply perm_trans; [apply perm_skip; exact IH | apply perm_swap]).
  Qed.

  Lemma qco_sort_perm {X : Type} (cmp : V * X -> V * X -> comparison)
    (l : list (V * X)) : Permutation (qc_sort cmp l) l.
  Proof.
    unfold qc_sort.
    assert (H : forall acc, Permutation
              (fold_left (fun acc p => qc_insert cmp p acc) l acc) (l ++ acc)).
    { induction l as [|p l IH]; intro acc; simpl; [reflexivity|].
      eapply perm_trans; [apply IH|].
      eapply perm_trans; [apply Permutation_app_head; apply qco_insert_perm|].
      apply Permutation_sym. apply Permutation_middle. }
    eapply perm_trans; [apply H|]. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma qco_gens_sks_perm (l : list (V * (En2 + Ty))) :
    Permutation (map fst (qb_gens_of l) ++ map fst (qb_sks_of l)) (map fst l).
  Proof.
    induction l as [|[x [en|ty]] l IH]; simpl; [reflexivity | |].
    - apply perm_skip. exact IH.
    - eapply perm_trans; [apply Permutation_sym; apply Permutation_middle|].
      apply perm_skip. exact IH.
  Qed.

  Lemma qco_from_nodup (fr0 : list (V * (En2 + Ty))) :
    let fr := qc_dedup V_eq_dec [] fr0 in
    NoDup (map fst (qc_sort ent2_cmp (qb_gens_of fr))
           ++ map fst (qc_sort entT_cmp (qb_sks_of fr))).
  Proof.
    intro fr.
    apply (Permutation_NoDup (l := map fst fr)).
    - eapply perm_trans; [apply Permutation_sym; apply qco_gens_sks_perm|].
      apply Permutation_app; apply Permutation_map; apply Permutation_sym;
        apply qco_sort_perm.
    - apply (qco_dedup_nodup fr0 []).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The three folds of phase 1.                                       *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation GREL Q1 := (fun (p : V * En2) (pb : (V * En2) * B1) =>
    (match Q1B Q1 (snd p) with
     | inr er => inr er
     | inl b1 => inl (p, b1)
     end) = inl pb).

  Lemma qco_grel_names Q1 gs gbs :
    Forall2 (GREL Q1) gs gbs ->
    map (fun pb : (V * En2) * B1 => fst (fst pb)) gbs = map fst gs.
  Proof.
    induction 1 as [|p pb gs gbs Hp _ IH]; [reflexivity|].
    simpl. rewrite IH. f_equal.
    destruct (Q1B Q1 (snd p)); [|discriminate]. injection Hp as <-. reflexivity.
  Qed.

  Lemma qco_fold_cons {A St : Type} (f : St -> A -> St + ERR) (s : St) (x : A)
    (l : list A) :
    QFOLD f s (x :: l) = match f s x with inr er => inr er | inl s' => QFOLD f s' l end.
  Proof. reflexivity. Qed.

  Lemma qco_gen_fold Q1 e (rest : list PAIR) :
    forall gs gbs (pre : list PAIR) (W : list EQ1),
    Forall2 (GREL Q1) gs gbs ->
    NoDup (map (fun pb : (V * En2) * B1 => fst (fst pb)) gbs
           ++ map (fun r : PAIR => fst (fst r)) rest) ->
    (forall pb, In pb gbs -> exists es,
        QMAP (RENEQ (FF (ISOOF (pre ++ concat (map BLK gbs) ++ rest)) e
                        (fst (fst pb))))
          (qb_where (snd pb)) = inl es) ->
    exists W', QFOLD (GSTEP Q1 e) (MK pre W) gs
               = inl (MK (pre ++ concat (map BLK gbs)) W').
  Proof.
    intros gs gbs pre W HF. revert pre W.
    induction HF as [|p pb gs gbs Hp HF IH]; intros pre W Hnd Hw.
    - exists W. simpl. rewrite app_nil_r. reflexivity.
    - destruct (Q1B Q1 (snd p)) as [b1|er] eqn:Hb1; [|discriminate].
      injection Hp as <-.
      rewrite qco_fold_cons. unfold qc_gen_step. rewrite Hb1.
      rewrite qco_add_fold. unfold qc_add_eqs. cbn [st_i st_from st_where st_iso].
      set (pre' := pre ++ map (fun q : V * (En1 + Ty) => ((fst p, fst q), snd q))
                      (Q1VARS b1)).
      assert (Hfull : pre ++ concat (map BLK ((p, b1) :: gbs)) ++ rest
                      = pre' ++ (concat (map BLK gbs) ++ rest)).
      { unfold pre'. simpl. rewrite <- !app_assoc. reflexivity. }
      simpl in Hnd. apply NoDup_cons_iff in Hnd as [Hv Hnd].
      assert (Hv' : ~ In (fst p)
                      (map (fun r : PAIR => fst (fst r)) (concat (map BLK gbs) ++ rest))).
      { intro Hin. apply Hv. rewrite map_app in Hin.
        apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left|right; exact Hin].
        apply in_map_iff in Hin as [r [Hr Hin]].
        apply in_concat in Hin as [bl [Hbl Hin]].
        apply in_map_iff in Hbl as [pb [<- Hpb]].
        apply in_map_iff in Hin as [q [<- _]].
        apply in_map_iff. exists pb. split; [exact Hr | exact Hpb]. }
      destruct (Hw (p, b1) (or_introl eq_refl)) as [es Hes].
      rewrite Hfull in Hes. simpl in Hes.
      rewrite (qco_map_reneq_ext _ (FF (ISOOF pre') e (fst p))) in Hes
        by (intro u; rewrite qco_fwd_agree by exact Hv'; reflexivity).
      rewrite Hes. cbv beta iota.
      destruct (IH pre' (W ++ es)) as [W' HW'].
      + exact Hnd.
      + intros pb Hpb. destruct (Hw pb (or_intror Hpb)) as [es' Hes'].
        exists es'. rewrite Hfull in Hes'. exact Hes'.
      + exists W'.
        replace (pre ++ concat (map BLK ((p, b1) :: gbs)))
          with (pre' ++ concat (map BLK gbs))
          by (unfold pre'; simpl; rewrite <- app_assoc; reflexivity).
        exact HW'.
  Qed.

  Lemma qco_sk_fold Q1 (ss : list (V * Ty)) :
    forall (pre : list PAIR) (W : list EQ1),
    (forall p, In p ss -> HASTY Q1 (snd p) = true) ->
    QFOLD (SSTEP Q1) (MK pre W) ss = inl (MK (pre ++ map SKP ss) W).
  Proof.
    induction ss as [|p ss IH]; intros pre W H.
    - simpl. rewrite app_nil_r. reflexivity.
    - rewrite qco_fold_cons. unfold qc_sk_step.
      rewrite (H p (or_introl eq_refl)).
      rewrite (qco_add_mk (fst p) pre W (y, @inr En1 Ty (snd p))).
      rewrite IH by (intros q Hq; apply H; right; exact Hq).
      simpl. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma qco_again_fold Q1 e (ps : list PAIR) :
    forall gs gbs (W : list EQ1),
    Forall2 (GREL Q1) gs gbs ->
    (forall pb, In pb gbs -> exists es,
        QMAP (RENEQ (FF (ISOOF ps) e (fst (fst pb)))) (qb_where (snd pb)) = inl es) ->
    exists W', QFOLD (AGAIN Q1 e) (MK ps W) gs = inl (MK ps W').
  Proof.
    intros gs gbs W HF. revert W.
    induction HF as [|p pb gs gbs Hp HF IH]; intros W Hw.
    - exists W. reflexivity.
    - destruct (Q1B Q1 (snd p)) as [b1|er] eqn:Hb1; [|discriminate].
      injection Hp as <-.
      rewrite qco_fold_cons. unfold qc_eqs_again. rewrite Hb1.
      unfold qc_add_eqs. cbn [st_i st_from st_where st_iso].
      destruct (Hw (p, b1) (or_introl eq_refl)) as [es Hes].
      simpl in Hes. rewrite Hes.
      apply IH. intros pb Hpb. apply Hw. right. exact Hpb.
  Qed.

  Lemma qco_check_fold Q1 (l : list (V * Ty)) (u : unit) :
    QFOLD (fun (_ : unit) (p : V * Ty) =>
             if HASTY Q1 (snd p) then inl tt
             else inr (qc_no_ty_block (snd p))) tt l = inl u ->
    forall p, In p l -> HASTY Q1 (snd p) = true.
  Proof.
    induction l as [|q l IH]; intros H p Hp; [simpl in Hp; contradiction|].
    rewrite qco_fold_cons in H.
    destruct (HASTY Q1 (snd q)) eqn:Hq; [|discriminate].
    destruct Hp as [<-|Hp]; [exact Hq | exact (IH H p Hp)].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Phase 1 and phase 2 of one block.                                 *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_decl_parts Q1 Q2 e b :
    BDECL Q1 Q2 e = inl b ->
    exists b2 ps w1 w2,
      Q2B Q2 e = inl b2 /\ BPAIRS Q1 Q2 e = inl ps /\
      Q1EQS Q1 e (ISOOF ps) b2 = inl w1 /\ Q2EQS Q1 Q2 e (ISOOF ps) b2 = inl w2.
  Proof.
    unfold qc_block_decl. intro H.
    destruct (Q2B Q2 e) as [b2|er] eqn:E1; [|discriminate].
    destruct (BPAIRS Q1 Q2 e) as [ps|er] eqn:E2; [|discriminate].
    destruct (Q1EQS Q1 e (ISOOF ps) b2) as [w1|er] eqn:E3; [|discriminate].
    destruct (Q2EQS Q1 Q2 e (ISOOF ps) b2) as [w2|er] eqn:E4; [|discriminate].
    exists b2, ps, w1, w2. auto.
  Qed.

  Lemma qco_phase1 Q1 Q2 e b2 ps w1 :
    Q2B Q2 e = inl b2 -> BPAIRS Q1 Q2 e = inl ps ->
    Q1EQS Q1 e (ISOOF ps) b2 = inl w1 ->
    exists st, PH1 Q1 Q2 e = inl st /\ st_iso _ _ _ _ _ _ _ st = ISOOF ps /\
               st_from _ _ _ _ _ _ _ st = FROMOF ps.
  Proof.
    intros Hb2 Hps Hw1.
    unfold qc_block_pairs in Hps. rewrite Hb2 in Hps.
    destruct (GBLOCKS Q1 b2) as [gbs|er] eqn:Hg; [|discriminate].
    destruct (QFOLD (fun (_ : unit) (p : V * Ty) =>
                       if HASTY Q1 (snd p) then inl tt
                       else inr (qc_no_ty_block (snd p))) tt
                (qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp V_eq_dec b2))
      as [u|er] eqn:Hc; [|discriminate].
    injection Hps as Hps.
    unfold qc_q1_eqs in Hw1. rewrite Hg in Hw1.
    match type of Hw1 with
    | match ?M with inr _ => _ | inl _ => _ end = _ =>
        destruct M as [ls|er] eqn:Hls; [|discriminate]
    end.
    assert (Hw : forall pb, In pb gbs ->
                 exists es, QMAP (RENEQ (FF (ISOOF ps) e (fst (fst pb))))
                              (qb_where (snd pb)) = inl es).
    { intros pb Hpb.
      apply qc_map_forall2 in Hls.
      clear -Hls Hpb. revert Hpb.
      induction Hls as [|x yy l0 ls0 Hx _ IH]; intro Hpb;
        [simpl in Hpb; contradiction|].
      destruct Hpb as [<-|Hpb]; [exists yy; exact Hx | exact (IH Hpb)]. }
    unfold qc_gen_blocks in Hg.
    apply qc_map_forall2 in Hg.
    unfold qc_phase1. rewrite Hb2. cbv zeta.
    set (gs := qc_sort ent2_cmp (qb_gens_of (qc_dedup V_eq_dec [] (qb_from b2)))) in *.
    set (ss := qc_sort entT_cmp (qb_sks_of (qc_dedup V_eq_dec [] (qb_from b2)))).
    change (qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp V_eq_dec b2) with ss in *.
    destruct (qco_gen_fold Q1 e (map SKP ss) gs gbs [] [] Hg) as [W1 HW1].
    - rewrite (qco_grel_names Q1 gs gbs Hg), map_map. apply qco_from_nodup.
    - intros pb Hpb. rewrite app_nil_l, Hps. apply Hw. exact Hpb.
    - change (Build_qc_st V Ty En1 Sym Fk1 Att1 Obj 0 [] [] [])
        with (MK (@nil PAIR) (@nil EQ1)).
      rewrite HW1, app_nil_l.
      rewrite (qco_sk_fold Q1 ss (concat (map BLK gbs)) W1
                 (qco_check_fold Q1 ss u Hc)).
      rewrite Hps.
      destruct (qco_again_fold Q1 e ps gs gbs W1 Hg Hw) as [W2 HW2].
      rewrite HW2. eexists. split; [reflexivity | split; reflexivity].
  Qed.

  Lemma qco_fields Q1 Q2 e b st :
    BDECL Q1 Q2 e = inl b -> PH1 Q1 Q2 e = inl st ->
    exists ps, BPAIRS Q1 Q2 e = inl ps /\ st_iso _ _ _ _ _ _ _ st = ISOOF ps /\
               st_from _ _ _ _ _ _ _ st = FROMOF ps.
  Proof.
    intros Hb Hst.
    destruct (qco_decl_parts Q1 Q2 e b Hb) as [b2 [ps [w1 [w2 [H1 [H2 [H3 H4]]]]]]].
    destruct (qco_phase1 Q1 Q2 e b2 ps w1 H1 H2 H3) as [st' [E1 [E2 E3]]].
    rewrite Hst in E1. injection E1 as <-. exists ps. auto.
  Qed.

  Lemma qco_phase2 Q1 Q2 e b st :
    BDECL Q1 Q2 e = inl b -> PH1 Q1 Q2 e = inl st ->
    exists es, PH2 Q1 Q2 e st = inl es.
  Proof.
    intros Hb Hst.
    destruct (qco_decl_parts Q1 Q2 e b Hb) as [b2 [ps [w1 [w2 [H1 [H2 [H3 H4]]]]]]].
    destruct (qco_fields Q1 Q2 e b st Hb Hst) as [ps' [H2' [Ei Ef]]].
    rewrite H2 in H2'. injection H2' as <-.
    unfold qc_phase2. rewrite H1, Ei.
    unfold qc_q2_eqs in H4.
    destruct (QMAP _ _) as [ls|er]; [|discriminate].
    eexists. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Foreign keys and attributes read only the fresh names and FROM.   *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_fk_same Q1 Q2 tabs tabs' k e1 e2 s1 s2 s1' s2' :
    assoc_lookup En3_eq_dec e1 tabs = Some s1 ->
    assoc_lookup En3_eq_dec e2 tabs = Some s2 ->
    assoc_lookup En3_eq_dec e1 tabs' = Some s1' ->
    assoc_lookup En3_eq_dec e2 tabs' = Some s2' ->
    st_iso _ _ _ _ _ _ _ s1 = st_iso _ _ _ _ _ _ _ s1' ->
    st_iso _ _ _ _ _ _ _ s2 = st_iso _ _ _ _ _ _ _ s2' ->
    st_from _ _ _ _ _ _ _ s2 = st_from _ _ _ _ _ _ _ s2' ->
    FK Q1 Q2 tabs k e1 e2 = FK Q1 Q2 tabs' k e1 e2.
  Proof.
    intros L1 L2 L1' L2' I1 I2 F2.
    unfold qc_fk. rewrite L1, L2, L1', L2', I1, I2, F2. reflexivity.
  Qed.

  Lemma qco_att_same Q1 Q2 tabs a e st ps :
    assoc_lookup En3_eq_dec e tabs = Some st ->
    BPAIRS Q1 Q2 e = inl ps ->
    st_iso _ _ _ _ _ _ _ st = ISOOF ps ->
    ATT Q1 Q2 tabs a e = ATTDECL Q1 Q2 a e.
  Proof.
    intros L Hps I.
    unfold qc_att, qc_att_decl. rewrite L, Hps, I. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The composite is built.                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma qco_ok :
    qc_ok_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec.
  Proof.
    unfold qc_ok_prop. intros Q1 Q2. cbv zeta. intros HB HF HA.
    unfold query_comp.
    set (U := q_dst Q2) in *.
    (* the blocks of phase 1 *)
    set (F1 := fun e : En3 =>
                 match PH1 Q1 Q2 e with
                 | inr er => inr er
                 | inl st => inl (e, st)
                 end).
    assert (Ht : exists tabs, QMAP F1 (sch_ens U) = inl tabs).
    { apply qc_map_total. intros e He. destruct (HB e He) as [b Hb].
      destruct (qco_decl_parts Q1 Q2 e b Hb) as [b2 [ps [w1 [w2 [H1 [H2 [H3 H4]]]]]]].
      destruct (qco_phase1 Q1 Q2 e b2 ps w1 H1 H2 H3) as [st [E1 _]].
      exists (e, st). unfold F1. rewrite E1. reflexivity. }
    destruct Ht as [tabs Etabs].
    rewrite Etabs.
    assert (Hkeys : map fst tabs = sch_ens U).
    { rewrite <- (map_id (sch_ens U)).
      refine (qc_map_keys F1 fst (fun e : En3 => e) _ _ _ Etabs).
      intros x w H. unfold F1 in H.
      destruct (PH1 Q1 Q2 x) as [st|er]; [|discriminate].
      injection H as <-. reflexivity. }
    assert (Hlook : forall e, In e (sch_ens U) ->
              exists st, assoc_lookup En3_eq_dec e tabs = Some st /\
                         PH1 Q1 Q2 e = inl st).
    { intros e He. rewrite <- Hkeys in He.
      destruct (qc_assoc_lookup_some En3_eq_dec e tabs He) as [st Hst].
      exists st. split; [exact Hst|].
      apply qc_assoc_lookup_in in Hst.
      destruct (qc_map_in_inv F1 _ _ Etabs (e, st) Hst) as [x [_ Hx]].
      unfold F1 in Hx. destruct (PH1 Q1 Q2 x) as [st'|er] eqn:Ex; [|discriminate].
      injection Hx as -> ->. exact Ex. }
    (* phase 2 *)
    match goal with
    | |- context [qc_map ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?G tabs] =>
        assert (Hens : exists r, qc_map a b c d e f g h i j k G tabs = inl r)
    end.
    { apply qc_map_total. intros [e st] Hin. cbv beta. cbn [fst snd].
      destruct (qc_map_in_inv F1 _ _ Etabs (e, st) Hin) as [x [Hx Hfx]].
      unfold F1 in Hfx. destruct (PH1 Q1 Q2 x) as [st'|er] eqn:Ex; [|discriminate].
      injection Hfx as -> ->.
      destruct (HB e Hx) as [b Hb].
      destruct (qco_phase2 Q1 Q2 e b st Hb Ex) as [es Hes].
      rewrite Hes. eexists. reflexivity. }
    destruct Hens as [ens Eens]. rewrite Eens.
    (* foreign keys *)
    match goal with
    | |- context [qc_map ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?G (sch_fks U)] =>
        assert (Hfks : exists r, qc_map a b c d e f g h i j k G (sch_fks U) = inl r)
    end.
    { apply qc_map_total. intros [k [e1 e2]] Hin. cbv beta. cbn [fst snd].
      destruct (HF k e1 e2 Hin) as [He1 [He2 [c Hc]]].
      destruct (Hlook e1 He1) as [s1 [L1 P1]].
      destruct (Hlook e2 He2) as [s2 [L2 P2]].
      destruct (HB e1 He1) as [b1 Hb1]. destruct (HB e2 He2) as [b2 Hb2].
      destruct (qco_fields Q1 Q2 e1 b1 s1 Hb1 P1) as [ps1 [Q1p [I1 _]]].
      destruct (qco_fields Q1 Q2 e2 b2 s2 Hb2 P2) as [ps2 [Q2p [I2 F2]]].
      unfold qc_fk_decl in Hc. rewrite Q1p, Q2p in Hc.
      rewrite (qco_fk_same Q1 Q2 tabs
                 [(e1, qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps1);
                  (e2, qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps2)]
                 k e1 e2 s1 s2
                 (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps1)
                 (qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps2)).
      - rewrite Hc. eexists. reflexivity.
      - exact L1.
      - exact L2.
      - simpl. destruct (En3_eq_dec e1 e1) as [_|Hn]; [reflexivity | congruence].
      - simpl. destruct (En3_eq_dec e2 e1) as [->|Hn].
        + rewrite Q1p in Q2p. injection Q2p as <-. reflexivity.
        + destruct (En3_eq_dec e2 e2) as [_|Hn']; [reflexivity | congruence].
      - exact I1.
      - exact I2.
      - exact F2. }
    destruct Hfks as [fks Efks]. rewrite Efks.
    (* attributes *)
    match goal with
    | |- context [qc_map ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?G (sch_atts U)] =>
        assert (Hatts : exists r, qc_map a b c d e f g h i j k G (sch_atts U) = inl r)
    end.
    { apply qc_map_total. intros [a [e ty]] Hin. cbv beta. cbn [fst snd].
      destruct (HA a e ty Hin) as [He [t Ht]].
      destruct (Hlook e He) as [st [L P]].
      destruct (HB e He) as [b Hb].
      destruct (qco_fields Q1 Q2 e b st Hb P) as [ps [Hps [I _]]].
      rewrite (qco_att_same Q1 Q2 tabs a e st ps L Hps I), Ht.
      eexists. reflexivity. }
    destruct Hatts as [atts Eatts]. rewrite Eatts.
    eexists. reflexivity.
  Qed.

End QCO.

Definition query_comp_ok_proof : query_comp_ok.
Proof.
  unfold query_comp_ok. intros. apply qco_ok.
Qed.

Print Assumptions query_comp_ok_proof.
