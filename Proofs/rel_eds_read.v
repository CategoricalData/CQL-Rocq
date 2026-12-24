(* Proofs for piece rel-eds-read. Statements: Spec/rel_eds_read.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   All six propositions are proved here; helper lemmas come first. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance_read
  Spec.rel_sigma_eds Spec.rel_eds_read.
From CqlCoq Require Proofs.rel_sigma_eds Proofs.base_mapping_read.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_instance_read.

(* ------------------------------------------------------------------ *)
(* Helpers.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma rer_mem_false {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = false -> ~ In x l.
Proof.
  induction l as [|y l IH]; simpl; intro H.
  - intros [].
  - destruct (dec x y) as [e | n].
    + discriminate H.
    + intros [Hin | Hin].
      * apply n. symmetry. exact Hin.
      * exact (IH H Hin).
Qed.

(* sort_vars: an error names a declaration whose sort is undeclared. *)
Lemma rer_sv_err {Name Sym Fk Att Obj : Type}
  (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (Sc : schema Name Name Name Sym Fk Att Obj)
  (l : list (Name * Name)) (w : ed_read_error Name Sym Fk Att Obj) :
  sort_vars Name Sym Fk Att Obj Name_eq_dec Sc l = rd_err w ->
  exists v s, w = ede_sort_undeclared Name Sym Fk Att Obj v s /\
              In (v, s) l /\ decl_sort Name Sym Fk Att Obj Name_eq_dec Sc s = None.
Proof.
  revert w. induction l as [|[v' s'] l IH]; intros w H; simpl in H.
  - discriminate H.
  - destruct (decl_sort Name Sym Fk Att Obj Name_eq_dec Sc s') as [vs|] eqn:Ed.
    + remember (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc l) as t eqn:Es in H.
      destruct t as [r|w'].
      * discriminate H.
      * injection H as Hw. subst w.
        destruct (IH w' (eq_sym Es)) as (v & s & Hw2 & Hin & Hd).
        exists v, s. repeat split; try assumption. right. exact Hin.
    + injection H as <-.
      exists v', s'. repeat split. left. reflexivity. exact Ed.
Qed.

(* forall_ctx and back_ctx fail only when sort_vars does. *)
Lemma rer_fc_err {Name Sym Fk Att Obj : Type}
  (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (Sc : schema Name Name Name Sym Fk Att Obj) (e : raw_ed Name)
  (w : ed_read_error Name Sym Fk Att Obj) :
  forall_ctx Name Sym Fk Att Obj Name_eq_dec Sc e = rd_err w ->
  sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e) = rd_err w.
Proof.
  unfold forall_ctx.
  destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e)) as [l|w'];
    intro H; [discriminate H | injection H as <-; reflexivity].
Qed.

Lemma rer_bc_err {Name Sym Fk Att Obj : Type}
  (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (Sc : schema Name Name Name Sym Fk Att Obj) (e : raw_ed Name)
  (w : ed_read_error Name Sym Fk Att Obj) :
  back_ctx Name Sym Fk Att Obj Name_eq_dec Sc e = rd_err w ->
  sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e ++ red_es e) = rd_err w.
Proof.
  unfold back_ctx.
  destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e ++ red_es e))
    as [l|w']; intro H; [discriminate H | injection H as <-; reflexivity].
Qed.

(* Equation lists: an error names an equation of the list. *)
Lemma rer_eqs_err {Name Sym Fk Att Obj : Type}
  (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
  (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
  (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
  (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
  (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
  (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
  (Sc : schema Name Name Name Sym Fk Att Obj)
  (ctx : list (Name * sort Name Name))
  (es : list (raw Name * raw Name))
  (w : ed_read_error Name Sym Fk Att Obj) :
  read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc ctx es = rd_err w ->
  exists l r x, w = ede_equation Name Sym Fk Att Obj l r x /\ In (l, r) es.
Proof.
  revert w. induction es as [|[a b] es IH]; intros w H; simpl in H.
  - discriminate H.
  - destruct (read_eq_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc ctx a b)
      as [p|why] eqn:EqA.
    + remember (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc ctx es) as t eqn:Es in H.
      destruct t as [rest|why'].
      * discriminate H.
      * injection H as Hw. subst w.
        destruct (IH why' (eq_sym Es)) as (l & r & x & Hw' & Hin).
        exists l, r, x. split; [exact Hw' | right; exact Hin].
    + injection H as Hw. subst w.
      exists a, b, why. split; [reflexivity | left; reflexivity].
Qed.


(* ------------------------------------------------------------------ *)
(* Reading one side: the proof, inside one section.                    *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section XRead.

  Variables Name Sym Fk Att Obj : Type.
  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.
  Variable parse : Name -> Name -> option Obj.
  Variable Sc : schema Name Name Name Sym Fk Att Obj.
  Variable ctx : list (Name * sort Name Name).

  Local Abbreviation stm := (sch_term Name Name Sym Fk Att Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw := (raw Name).
  Local Abbreviation rdgT := (rdg Name Sym Fk Att Obj).
  Local Abbreviation names := (ctx_names Name ctx).
  Local Abbreviation init := (ctx_asg Name ctx).
  Local Abbreviation tys := (sig_sorts (ts_sig (sch_ts Sc))).
  Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
  Local Abbreviation ens := (sch_ens Sc).
  Local Abbreviation fks := (sch_fks Sc).
  Local Abbreviation atts := (sch_atts Sc).
  Local Abbreviation SEQ := (srt_eqb Name Name_eq_dec).
  Local Abbreviation EOK := (exp_ok Name Name_eq_dec).
  Local Abbreviation AG := (ea_agree Name Name_eq_dec).
  Local Abbreviation SER := (side_error Name).
  Local Abbreviation RDR := (rd SER (list rdgT)).
  Local Abbreviation RDQ := (rdg_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation RS := (read_rdgs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key
                              att_key parse Sc ctx).
  Local Abbreviation RDG := (reading Name Sym Fk Att Obj Name_eq_dec sym_name
                              fk_key att_key parse Sc ctx).
  Local Abbreviation ARD := (args_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                              fk_key att_key parse Sc ctx).
  Local Abbreviation MERGE := (merge_args Name Name_eq_dec ctx).
  Local Abbreviation AHEADS := (arg_heads Name Name_eq_dec ctx).
  Local Abbreviation HASG := (head_asg Name Name_eq_dec ctx).
  Local Abbreviation ENONE := (ea_none Name names).
  Local Abbreviation ESING := (ea_single Name Name_eq_dec names).

  (* The pieces of read_rdgs, written out with the recursive reader as a
     parameter R. *)
  Definition xgo (R : rw -> option srt -> RDR) (dom : list Name) (e : rw)
    : nat -> list rw -> list (list rdgT) -> rd SER (list (list rdgT)) :=
    fix go (i : nat) (xs : list rw) (l : list (list rdgT)) {struct xs}
      : rd SER (list (list rdgT)) :=
    match xs with
    | [] => rd_ok l
    | x :: xs' =>
        match nth_error dom i with
        | None => rd_err (se_too_many_args e)
        | Some ty =>
            match R x (Some (s_ty ty)) with
            | rd_err why => rd_err why
            | rd_ok z => go (Datatypes.S i) xs'
                           (ext_args Name Sym Fk Att Obj Name_eq_dec l ty z)
            end
        end
    end.

  Definition xover_syms (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) (e : rw)
    : list (Sym * (list Name * Name)) -> RDR :=
    fix over_syms (ents : list (Sym * (list Name * Name))) : RDR :=
    match ents with
    | [] => rd_ok []
    | (ss, (dom, cod)) :: ents' =>
        if Name_eq_dec (sym_name ss) h then
          match xgo R dom e 0 args [[]] with
          | rd_err why => rd_err why
          | rd_ok outs =>
              match over_syms ents' with
              | rd_err why => rd_err why
              | rd_ok rest =>
                  rd_ok (sym_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp args
                           ss dom cod outs ++ rest)
              end
          end
        else over_syms ents'
    end.

  Definition xfk_res (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) (en : Name) : RDR :=
    match assoc_lookup Fk_eq_dec (fk_key en h) fks with
    | Some (src, tgt) =>
        match R x (Some (s_en src)) with
        | rd_err why => rd_err why
        | rd_ok z =>
            rd_ok (unary_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp x src
                     (s_en tgt) (t_fk (fk_key en h)) z)
        end
    | None => rd_ok []
    end.

  Definition xatt_res (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) (en : Name) : RDR :=
    match assoc_lookup Att_eq_dec (att_key en h) atts with
    | Some (src, ty) =>
        match R x (Some (s_en src)) with
        | rd_err why => rd_err why
        | rd_ok z =>
            rd_ok (unary_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp x src
                     (s_ty ty) (t_att (att_key en h)) z)
        end
    | None => rd_ok []
    end.

  Definition xover_ens (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) : list Name -> RDR :=
    fix over_ens (es : list Name) : RDR :=
    match es with
    | [] => rd_ok []
    | en :: es' =>
        match xfk_res R h x exp en with
        | rd_err why => rd_err why
        | rd_ok fcs =>
            match xatt_res R h x exp en with
            | rd_err why => rd_err why
            | rd_ok acs =>
                match over_ens es' with
                | rd_err why => rd_err why
                | rd_ok rest => rd_ok (fcs ++ acs ++ rest)
                end
            end
        end
    end.

  Definition xfa (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) : RDR :=
    match args with
    | [x] => xover_ens R h x exp ens
    | _ => rd_ok []
    end.

  Definition xis_var (h : Name) (args : list rw) : bool :=
    mem_dec Name_eq_dec h names && match args with [] => true | _ => false end.

  Definition xpcs (h : Name) (args : list rw) (exp : option srt)
      (pre : list rdgT) : list rdgT :=
    match args with
    | [] =>
        if mem_dec Name_eq_dec h names then []
        else match pre with
             | [] => prim_rdgs Name Sym Fk Att Obj Name_eq_dec parse Sc ctx h exp
             | _ => []
             end
    | _ => []
    end.

  Definition xapp (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) : RDR :=
    match (if xis_var h args then rd_ok []
           else xover_syms R h args exp (raw_app h args)
                  (first_entries Sym_eq_dec syms)) with
    | rd_err why => rd_err why
    | rd_ok scs =>
        match xfa R h args exp with
        | rd_err why => rd_err why
        | rd_ok facs =>
            let vcs := if xis_var h args
                       then var_rdgs Name Sym Fk Att Obj Name_eq_dec Sc ctx h exp
                       else [] in
            rd_ok (dedup RDQ (vcs ++ scs ++ facs ++ xpcs h args exp (vcs ++ scs ++ facs)))
        end
    end.

  Lemma read_rdgs_app (h : Name) (args : list rw) (exp : option srt) :
    RS (raw_app h args) exp = xapp RS h args exp.
  Proof. reflexivity. Qed.

  (* ---- equalities of sorts, assignments, readings ---- *)

  Lemma xsrt_eqb_iff (a b : srt) : SEQ a b = true <-> a = b.
  Proof.
    destruct a as [x|x], b as [y|y]; unfold srt_eqb;
      try (split; discriminate).
    - destruct (Name_eq_dec x y); split; congruence.
    - destruct (Name_eq_dec x y); split; congruence.
  Qed.

  Lemma xexp_ok_some (s' s : srt) : EOK (Some s') s = true <-> s' = s.
  Proof. exact (xsrt_eqb_iff s' s). Qed.

  Lemma xea_eqb_iff (a b : ea Name) : ea_eqb Name Name_eq_dec a b = true <-> a = b.
  Proof.
    revert b. induction a as [|x a IH]; intros [|y b]; simpl;
      try (split; [discriminate | intro H; discriminate H]).
    - split; reflexivity.
    - destruct x as [s|], y as [t|].
      + destruct (SEQ s t) eqn:Hs.
        * apply xsrt_eqb_iff in Hs. subst t. rewrite IH. split.
          -- intros ->. reflexivity.
          -- intro H. injection H as H. exact H.
        * split; [discriminate |]. intro H. injection H as H1 H2.
          subst t. assert (SEQ s s = true) by (apply xsrt_eqb_iff; reflexivity).
          congruence.
      + split; [discriminate | intro H; discriminate H].
      + split; [discriminate | intro H; discriminate H].
      + rewrite IH. split.
        * intros ->. reflexivity.
        * intro H. injection H as H. exact H.
  Qed.

  Lemma xstm_eqb_iff (t u : stm) :
    stm_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Obj_eq_dec t u = true <-> t = u.
  Proof.
    exact (term_eqb_correct_proof Name Name Sym Fk Att Empty_set Empty_set Obj
             Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             empty_set_eq_dec empty_set_eq_dec Obj_eq_dec t u).
  Qed.

  Lemma xrdg_eqb_iff (c d : rdgT) : RDQ c d = true <-> c = d.
  Proof.
    destruct c as [[t a] s], d as [[t' a'] s']. unfold rdg_eqb.
    rewrite !andb_true_iff, xstm_eqb_iff, xea_eqb_iff, xsrt_eqb_iff. split.
    - intros [[A B] C]. congruence.
    - intros H. injection H as A B C. subst. repeat split.
  Qed.

  Lemma xext_args_in (l : list (list rdgT)) (ty : Name) (z : list rdgT) (o : list rdgT) :
    In o (ext_args Name Sym Fk Att Obj Name_eq_dec l ty z) <->
    exists old y, o = old ++ [y] /\ In old l /\ In y z /\ SEQ (snd y) (s_ty ty) = true.
  Proof.
    unfold ext_args. rewrite in_flat_map. split.
    - intros [old [Hold Ho]]. apply in_map_iff in Ho as [y [Hy Hf]].
      apply filter_In in Hf as [Hz Hs].
      exists old, y. split; [symmetry; exact Hy | split; [exact Hold | split; assumption]].
    - intros [old [y [-> [Hold [Hz Hs]]]]]. exists old. split; [exact Hold |].
      apply in_map_iff. exists y. split; [reflexivity |].
      apply filter_In. split; assumption.
  Qed.

  (* ---- the readings of a list of arguments, with their sorts ---- *)

  Inductive xargs_rd : list rw -> list Name -> list rdgT -> Prop :=
  | xard_nil (dom : list Name) : xargs_rd [] dom []
  | xard_cons (x : rw) (xs : list rw) (ty : Name) (dom : list Name)
      (t : stm) (a : ea Name) (os : list rdgT) :
      RDG x (Some (s_ty ty)) t a (s_ty ty) -> xargs_rd xs dom os ->
      xargs_rd (x :: xs) (ty :: dom) ((t, a, s_ty ty) :: os).

  Lemma xard_nil_inv dom os : xargs_rd [] dom os -> os = [].
  Proof. intros H. inversion H. reflexivity. Qed.

  Lemma xard_cons_inv x xs ty dom os :
    xargs_rd (x :: xs) (ty :: dom) os ->
    exists t a os', os = (t, a, s_ty ty) :: os' /\
      RDG x (Some (s_ty ty)) t a (s_ty ty) /\ xargs_rd xs dom os'.
  Proof.
    intros H. inversion H.
    eexists. eexists. eexists. split; [reflexivity |]. split; eassumption.
  Qed.

  Lemma xard_of_ar (args : list rw) :
    forall dom ts as_, ARD args dom ts as_ ->
      exists os, xargs_rd args dom os /\ ts = map (fun y => fst (fst y)) os /\
                 as_ = map (fun y => snd (fst y)) os.
  Proof.
    induction args as [|x xs IH]; intros dom ts as_ H;
      inversion H as [| x0 xs0 ty0 dom0 t0 a0 ts0 as0 Hr0 Har0].
    - exists []. repeat split; constructor.
    - destruct (IH _ _ _ Har0) as [os [Hos [Hts Has]]].
      exists ((t0, a0, s_ty ty0) :: os). split.
      + econstructor; eassumption.
      + simpl. split; f_equal; assumption.
  Qed.

  Lemma xar_of_ard (args : list rw) (dom : list Name) (os : list rdgT) :
    xargs_rd args dom os ->
    ARD args dom (map (fun y => fst (fst y)) os) (map (fun y => snd (fst y)) os).
  Proof.
    intros H. induction H; simpl; econstructor; eassumption.
  Qed.

  (* ---- the reader is sound on a term ---- *)

  Definition xSound (R : rw -> option srt -> RDR) (x : rw) : Prop :=
    forall exp z, R x exp = rd_ok z -> forall t a s, In (t, a, s) z <-> RDG x exp t a s.

  Lemma xgo_spec (R : rw -> option srt -> RDR) (dom : list Name) (e : rw)
      (xs : list rw) :
    Forall (xSound R) xs ->
    forall i l l', xgo R dom e i xs l = rd_ok l' ->
      forall o, In o l' <->
        exists o0 os, o = o0 ++ os /\ In o0 l /\ xargs_rd xs (skipn i dom) os.
  Proof.
    intros HF. induction HF as [|x xs Hx HF IH]; intros i l l' H o.
    - simpl in H. injection H as <-. split.
      + intros Ho. exists o, []. split; [symmetry; apply app_nil_r |].
        split; [exact Ho | constructor].
      + intros [o0 [os [-> [Ho Ha]]]]. rewrite (xard_nil_inv _ _ Ha), app_nil_r.
        exact Ho.
    - revert H. cbn [xgo].
      destruct (nth_error dom i) as [ty|] eqn:Hn; [| intro H; discriminate H].
      destruct (R x (Some (s_ty ty))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H.
      pose proof (IH (Datatypes.S i) _ _ H o) as IHo.
      pose proof (Hx _ _ Hr) as Hz.
      rewrite IHo. rewrite (nth_skipn dom i ty Hn).
      split.
      + intros [o0 [os [-> [Hin Ha]]]].
        apply xext_args_in in Hin as [old [y [-> [Hold [Hy Hs]]]]].
        exists old, (y :: os). split; [rewrite <- app_assoc; reflexivity |].
        split; [exact Hold |].
        apply xsrt_eqb_iff in Hs. destruct y as [[t a] s]. simpl in Hs. subst s.
        constructor; [apply Hz; exact Hy | exact Ha].
      + intros [o0 [os [-> [Hin Ha]]]].
        destruct (xard_cons_inv _ _ _ _ _ Ha) as [t [a [os' [-> [Hrd Ha']]]]].
        exists (o0 ++ [(t, a, s_ty ty)]), os'. split;
          [rewrite <- app_assoc; reflexivity |].
        split; [| exact Ha'].
        apply xext_args_in. exists o0, (t, a, s_ty ty).
        split; [reflexivity |]. split; [exact Hin |]. split.
        * apply Hz. exact Hrd.
        * apply xsrt_eqb_iff. reflexivity.
  Qed.

  Lemma xsym_rdgs_in exp args ss dom cod outs c :
    In c (sym_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp args ss dom cod outs) <->
    exists o a0, In o outs /\
      MERGE ENONE (map (fun y => snd (fst y)) o) = Some a0 /\
      EOK exp (s_ty cod) = true /\ AG (AHEADS args dom a0) init = true /\
      c = (t_sym ss (map (fun y => fst (fst y)) o), AHEADS args dom a0, s_ty cod).
  Proof.
    unfold sym_rdgs. rewrite in_flat_map. split.
    - intros [o [Ho Hc]]. cbv beta in Hc. revert Hc.
      destruct (MERGE _ _) as [a0|] eqn:Hm;
        [| intros []].
      cbv zeta.
      destruct (EOK exp (s_ty cod) && AG _ init) eqn:Hb;
        [| intros []].
      intros Hc.
      apply andb_true_iff in Hb as [H1 H2].
      destruct Hc as [<- | []].
      exists o, a0. repeat split; try assumption.
    - intros [o [a0 [Ho [Hm [H1 [H2 ->]]]]]].
      exists o. split; [exact Ho |]. cbv beta.
      destruct (MERGE _ _) as [a1|] eqn:Hm'; [| discriminate Hm].
      injection Hm as <-.
      cbv zeta. rewrite H1, H2. left. reflexivity.
  Qed.

  Definition xsyms_prop (h : Name) (args : list rw) (exp : option srt)
      (ents : list (Sym * (list Name * Name))) (res : list rdgT) : Prop :=
    forall c, In c res <->
      exists ss dom cod, In (ss, (dom, cod)) ents /\ sym_name ss = h /\
        exists os a0, xargs_rd args dom os /\
          MERGE ENONE (map (fun y => snd (fst y)) os) = Some a0 /\
          EOK exp (s_ty cod) = true /\ AG (AHEADS args dom a0) init = true /\
          c = (t_sym ss (map (fun y => fst (fst y)) os), AHEADS args dom a0, s_ty cod).

  Lemma xover_syms_spec (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) (e : rw) :
    Forall (xSound R) args ->
    forall ents res, xover_syms R h args exp e ents = rd_ok res ->
      xsyms_prop h args exp ents res.
  Proof.
    intros HF ents. induction ents as [|[ss [dom cod]] ents IH]; intros res H c.
    - simpl in H. injection H as <-. simpl.
      split; [intros [] | intros [ss [dom [cod [[] _]]]]].
    - revert H. cbn [xover_syms].
      destruct (Name_eq_dec (sym_name ss) h) as [E | N].
      + destruct (xgo R dom e 0 args [[]]) as [outs|why] eqn:Hg;
          [| intro H; discriminate H].
        destruct (xover_syms R h args exp e ents) as [rest|why] eqn:Hr;
          [| intro H; discriminate H].
        intro H. injection H as <-.
        pose proof (xgo_spec R dom e args HF 0 [[]] outs Hg) as Gs.
        assert (Ihs : xsyms_prop h args exp ents rest).
        { exact (IH rest eq_refl). }
        rewrite in_app_iff. split.
        * intros [Hc | Hc].
          -- apply xsym_rdgs_in in Hc as [o [a0 [Ho [Hm [Hk [Ha Hc]]]]]].
             apply Gs in Ho as [o0 [os [-> [Ho0 Hos]]]].
             simpl in Ho0. destruct Ho0 as [<- | []]. simpl in Hos.
             exists ss, dom, cod. split; [left; reflexivity |].
             split; [exact E |].
             exists os, a0. simpl in Hm. repeat split; assumption.
          -- apply Ihs in Hc as [ss' [dom' [cod' [Hin Hr']]]].
             exists ss', dom', cod'. split; [right; exact Hin | exact Hr'].
        * intros [ss' [dom' [cod' [[Heq | Hin] [Hn [os [a0 [Hos [Hm [Hk [Ha Hc]]]]]]]]]]].
          -- left. injection Heq as H1 H2 H3.
             subst. apply xsym_rdgs_in. exists os, a0.
             split.
             ++ apply Gs. exists [], os. split; [reflexivity |].
                split; [left; reflexivity |]. exact Hos.
             ++ simpl. repeat split; assumption.
          -- right. apply Ihs. exists ss', dom', cod'.
             split; [exact Hin |]. split; [exact Hn |].
             exists os, a0. repeat split; assumption.
      + intro H.
        assert (Ihs : xsyms_prop h args exp ents res).
        { exact (IH res H). }
        rewrite (Ihs c). split.
        * intros [ss' [dom' [cod' [Hin Hr]]]].
          exists ss', dom', cod'. split; [right; exact Hin | exact Hr].
        * intros [ss' [dom' [cod' [[Heq | Hin] Hr]]]].
          -- exfalso. injection Heq as H1 H2 H3. subst.
             destruct Hr as [Hn _]. apply N. exact Hn.
          -- exists ss', dom', cod'. split; assumption.
  Qed.

  (* ---- foreign keys and attributes ---- *)

  Lemma xunary_in exp x src res mk z c :
    In c (unary_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp x src res mk z) <->
    exists t a s a', In (t, a, s) z /\ HASG x src a = Some a' /\
      EOK exp res = true /\ SEQ (s_en src) s = true /\ AG a' init = true /\
      c = (mk t, a', res).
  Proof.
    unfold unary_rdgs. rewrite in_flat_map. split.
    - intros [[[t a] s] [Hz Hc]]. cbv beta in Hc.
      revert Hc.
      destruct (HASG x src a) as [a'|] eqn:Hh; [| intros []].
      destruct (EOK exp res && SEQ (s_en src) s && AG a' init) eqn:Hb;
        [| intros []].
      intros Hc. apply andb_true_iff in Hb as [Hb H3].
      apply andb_true_iff in Hb as [H1 H2].
      destruct Hc as [<- | []].
      exists t, a, s, a'. repeat split; assumption.
    - intros [t [a [s [a' [Hz [Hh [H1 [H2 [H3 ->]]]]]]]]].
      exists (t, a, s). split; [exact Hz |]. cbv beta.
      destruct (HASG x src a) as [a1|] eqn:Hh'; [| discriminate Hh].
      injection Hh as <-.
      rewrite H1, H2, H3. left. reflexivity.
  Qed.

  Lemma xunary_gen (x : rw) (src : Name) exp res mk (z : list rdgT) :
    (forall t a s, In (t, a, s) z <-> RDG x (Some (s_en src)) t a s) ->
    forall c, In c (unary_rdgs Name Sym Fk Att Obj Name_eq_dec ctx exp x src res mk z) <->
    exists t a a', RDG x (Some (s_en src)) t a (s_en src) /\ HASG x src a = Some a' /\
      EOK exp res = true /\ AG a' init = true /\ c = (mk t, a', res).
  Proof.
    intros Hz c. rewrite xunary_in. split.
    - intros [t [a [s [a' [Hin [Hh [H1 [H2 [H3 ->]]]]]]]]].
      apply xsrt_eqb_iff in H2. subst s.
      exists t, a, a'. repeat split; try assumption. apply Hz. exact Hin.
    - intros [t [a [a' [Hr [Hh [H1 [H3 ->]]]]]]].
      exists t, a, (s_en src), a'. repeat split; try assumption.
      + apply Hz. exact Hr.
      + apply xsrt_eqb_iff. reflexivity.
  Qed.

  Definition xfk_alt (h : Name) (x : rw) (exp : option srt) (en : Name) (c : rdgT) : Prop :=
    exists src tgt t a a',
      assoc_lookup Fk_eq_dec (fk_key en h) fks = Some (src, tgt) /\
      RDG x (Some (s_en src)) t a (s_en src) /\ HASG x src a = Some a' /\
      EOK exp (s_en tgt) = true /\ AG a' init = true /\
      c = (t_fk (fk_key en h) t, a', s_en tgt).

  Definition xatt_alt (h : Name) (x : rw) (exp : option srt) (en : Name) (c : rdgT) : Prop :=
    exists src ty t a a',
      assoc_lookup Att_eq_dec (att_key en h) atts = Some (src, ty) /\
      RDG x (Some (s_en src)) t a (s_en src) /\ HASG x src a = Some a' /\
      EOK exp (s_ty ty) = true /\ AG a' init = true /\
      c = (t_att (att_key en h) t, a', s_ty ty).

  Lemma xfk_res_spec R h x exp en (Hx : xSound R x) fcs :
    xfk_res R h x exp en = rd_ok fcs ->
    forall c, In c fcs <-> xfk_alt h x exp en c.
  Proof.
    unfold xfk_res. intros H c. revert H.
    destruct (assoc_lookup Fk_eq_dec (fk_key en h) fks) as [[src tgt]|] eqn:Hl.
    - destruct (R x (Some (s_en src))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (Hx _ _ Hr) as Hz.
      rewrite (xunary_gen x src exp (s_en tgt) (t_fk (fk_key en h)) z Hz c).
      split.
      + intros [t [a [a' [Hrd [Hh [Hk [Ha Hc]]]]]]].
        exists src, tgt, t, a, a'. repeat split; assumption.
      + intros [src' [tgt' [t [a [a' [Hs [Hrd [Hh [Hk [Ha Hc]]]]]]]]]].
        rewrite Hl in Hs. destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2]. subst src' tgt'.
        exists t, a, a'. repeat split; assumption.
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [tgt [t [a [a' [Hs _]]]]]]. rewrite Hl in Hs. discriminate Hs.
  Qed.

  Lemma xatt_res_spec R h x exp en (Hx : xSound R x) acs :
    xatt_res R h x exp en = rd_ok acs ->
    forall c, In c acs <-> xatt_alt h x exp en c.
  Proof.
    unfold xatt_res. intros H c. revert H.
    destruct (assoc_lookup Att_eq_dec (att_key en h) atts) as [[src ty]|] eqn:Hl.
    - destruct (R x (Some (s_en src))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (Hx _ _ Hr) as Hz.
      rewrite (xunary_gen x src exp (s_ty ty) (t_att (att_key en h)) z Hz c).
      split.
      + intros [t [a [a' [Hrd [Hh [Hk [Ha Hc]]]]]]].
        exists src, ty, t, a, a'. repeat split; assumption.
      + intros [src' [ty' [t [a [a' [Hs [Hrd [Hh [Hk [Ha Hc]]]]]]]]]].
        rewrite Hl in Hs. destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2]. subst src' ty'.
        exists t, a, a'. repeat split; assumption.
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [ty [t [a [a' [Hs _]]]]]]. rewrite Hl in Hs. discriminate Hs.
  Qed.

  Lemma xover_ens_spec R h x exp (Hx : xSound R x) :
    forall es res, xover_ens R h x exp es = rd_ok res ->
      forall c, In c res <->
        exists en, In en es /\ (xfk_alt h x exp en c \/ xatt_alt h x exp en c).
  Proof.
    intros es. induction es as [|en es IH]; intros res H c.
    - simpl in H. injection H as <-. simpl.
      split; [intros [] | intros [en [[] _]]].
    - revert H. cbn [xover_ens].
      destruct (xfk_res R h x exp en) as [fcs|why] eqn:Hf;
        [| intro H; discriminate H].
      destruct (xatt_res R h x exp en) as [acs|why] eqn:Ha;
        [| intro H; discriminate H].
      destruct (xover_ens R h x exp es) as [rest|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (xfk_res_spec R h x exp en Hx fcs Hf) as Hfs.
      pose proof (xatt_res_spec R h x exp en Hx acs Ha) as Has.
      assert (Ihs : forall c, In c rest <->
        exists en, In en es /\ (xfk_alt h x exp en c \/ xatt_alt h x exp en c)).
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

  Lemma xfa_spec R h args exp facs :
    Forall (xSound R) args -> xfa R h args exp = rd_ok facs ->
    forall c, In c facs <->
      exists x, args = [x] /\
        exists en, In en ens /\ (xfk_alt h x exp en c \/ xatt_alt h x exp en c).
  Proof.
    intros HF H c. destruct args as [|x [|y args']]; cbn [xfa] in H.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x [Hx _]]. discriminate Hx.
    - pose proof (Forall_inv HF) as Hx.
      rewrite (xover_ens_spec R h x exp Hx ens facs H c). split.
      + intros [en Hen]. exists x. split; [reflexivity |]. exists en. exact Hen.
      + intros [x' [Ex [en Hen]]]. injection Ex as Ex. subst x'.
        exists en. exact Hen.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x' [Hx _]]. discriminate Hx.
  Qed.

  (* ---- variables, external values ---- *)

  Lemma xea_agree_none : AG ENONE init = true.
  Proof.
    unfold ctx_names, ctx_asg, ea_none. induction ctx as [|[v s] c IH]; simpl.
    - reflexivity.
    - exact IH.
  Qed.

  Lemma xvar_in h exp c :
    In c (var_rdgs Name Sym Fk Att Obj Name_eq_dec Sc ctx h exp) <->
      (exists s, exp = Some s /\ AG (ESING h s) init = true /\
                 c = (t_var h, ESING h s, s)) \/
      (exp = None /\
        ((exists en, In en ens /\ AG (ESING h (s_en en)) init = true /\
                     c = (t_var h, ESING h (s_en en), s_en en)) \/
         (exists ty, In ty tys /\ c = (t_var h, ESING h (s_ty ty), s_ty ty)))).
  Proof.
    unfold var_rdgs. destruct exp as [s|].
    - destruct (AG (ESING h s) init) eqn:Hag.
      + split.
        * intros [<- | []]. left. exists s. repeat split; auto.
        * intros [[s' [E [H ->]]] | [E _]]; [| discriminate E].
          injection E as <-. left. reflexivity.
      + split; [intros [] |].
        intros [[s' [E [H ->]]] | [E _]]; [| discriminate E].
        injection E as <-. congruence.
    - rewrite in_app_iff, in_flat_map, in_map_iff. split.
      + intros [[en [Hen Hc]] | [ty [Hc Hty]]].
        * right. split; [reflexivity |]. left.
          destruct (AG (ESING h (s_en en)) init) eqn:Hag; [| contradiction].
          destruct Hc as [<- | []]. exists en. repeat split; auto.
        * right. split; [reflexivity |]. right. exists ty.
          split; [exact Hty | symmetry; exact Hc].
      + intros [[s [E _]] | [_ [[en [Hen [Hag ->]]] | [ty [Hty ->]]]]];
          [discriminate E | | ].
        * left. exists en. split; [exact Hen |]. rewrite Hag. left. reflexivity.
        * right. exists ty. split; [reflexivity | exact Hty].
  Qed.

  Lemma xprim_in h exp c :
    In c (prim_rdgs Name Sym Fk Att Obj Name_eq_dec parse Sc ctx h exp) <->
      exists ty v, In ty tys /\ exp = Some (s_ty ty) /\ parse ty h = Some v /\
        c = (t_obj v ty, ENONE, s_ty ty).
  Proof.
    unfold prim_rdgs. rewrite in_flat_map. split.
    - intros [ty [Hty Hc]]. cbv beta in Hc.
      destruct exp as [s'|]; [| contradiction].
      destruct (SEQ s' (s_ty ty)) eqn:Hs; [| contradiction].
      destruct (parse ty h) as [v|] eqn:Hp; [| contradiction].
      destruct Hc as [<- | []]. apply xsrt_eqb_iff in Hs.
      exists ty, v. split; [exact Hty |]. split; [rewrite Hs; reflexivity |].
      split; [exact Hp | reflexivity].
    - intros [ty [v [Hty [-> [Hp ->]]]]]. exists ty. split; [exact Hty |].
      cbv beta.
      assert (Hs : SEQ (s_ty ty) (s_ty ty) = true)
        by (apply xsrt_eqb_iff; reflexivity).
      rewrite Hs, Hp. left. reflexivity.
  Qed.

  (* ---- the application case ---- *)

  Lemma xnil_of_no_in {A : Type} (l : list A) : (forall x, ~ In x l) -> l = [].
  Proof.
    destruct l as [|a l]; [reflexivity |]. intro H. exfalso.
    apply (H a). left. reflexivity.
  Qed.

  Lemma xmem_true h : In h names -> mem_dec Name_eq_dec h names = true.
  Proof. intro H. apply (proj2 (mem_dec_in_iff Name_eq_dec h names) H). Qed.

  Lemma xmem_false h : mem_dec Name_eq_dec h names = false -> ~ In h names.
  Proof.
    intros H Hin. apply xmem_true in Hin. congruence.
  Qed.

  Lemma xapp_list R h args exp cs :
    Forall (xSound R) args -> xapp R h args exp = rd_ok cs ->
    exists L, cs = dedup RDQ L /\
      forall t a s, In (t, a, s) L <-> RDG (raw_app h args) exp t a s.
  Proof.
    intros HF H. unfold xapp in H.
    destruct (xis_var h args) eqn:Hv.
    - unfold xis_var in Hv. apply andb_true_iff in Hv as [Hm Ha].
      destruct args as [|a0 args']; [| discriminate Ha].
      cbv iota in H. cbn [xfa xpcs] in H. rewrite Hm in H.
      injection H as <-.
      exists (var_rdgs Name Sym Fk Att Obj Name_eq_dec Sc ctx h exp).
      split.
      + simpl. rewrite app_nil_r. reflexivity.
      + intros t a s. rewrite xvar_in. apply mem_dec_in_iff in Hm.
        split.
        * intros [[s0 [E [Hag E2]]] | [E [[en [Hen [Hag E2]]] | [ty [Hty E2]]]]].
          -- injection E2 as H1 H2 H3. subst. constructor; assumption.
          -- injection E2 as H1 H2 H3. subst. constructor; assumption.
          -- injection E2 as H1 H2 H3. subst. constructor; assumption.
        * intro Hrd.
          inversion Hrd as [h0 s0 Hn0 Hag0 | h0 en0 Hn0 He0 Hag0 | h0 ty0 Hn0 Hty0
            | h0 args0 exp0 ss dom cod ts as_ a0 Hnv Hm0 Hn Har Hmg Hk Hag
            | h0 x0 exp0 en src tgt t0 a0 a1 Hen Hm0 Hr Hh Hk Hag
            | h0 x0 exp0 en src ty t0 a0 a1 Hen Hm0 Hr Hh Hk Hag
            | h0 a0 exp0 v Hin Hp Hk | h0 ty0 v Hn Hb Hty Hp ]; subst.
          -- left. eexists. repeat split; try reflexivity; assumption.
          -- right. split; [reflexivity |]. left. exists en0. repeat split; auto.
          -- right. split; [reflexivity |]. right. exists ty0. split; auto.
          -- exfalso. apply Hnv. split; [exact Hm | reflexivity].
          -- exfalso. apply Hn. exact Hm.
    - cbv iota in H.
      destruct (xover_syms R h args exp (raw_app h args)
                  (first_entries Sym_eq_dec syms)) as [scs|why] eqn:Hs;
        [| discriminate H].
      destruct (xfa R h args exp) as [facs|why] eqn:Hf; [| discriminate H].
      injection H as <-.
      pose proof (xover_syms_spec R h args exp _ HF _ _ Hs) as Sp.
      pose proof (xfa_spec R h args exp facs HF Hf) as Fp.
      exists ([] ++ scs ++ facs ++ xpcs h args exp ([] ++ scs ++ facs)).
      split; [reflexivity |].
      intros t a s. simpl. rewrite !in_app_iff.
      assert (Hnv : ~ (In h names /\ args = [])).
      { intros [Hin Ha]. subst args. apply xmem_true in Hin.
        unfold xis_var in Hv. rewrite Hin in Hv. discriminate Hv. }
      split.
      + intros [Hc | [Hc | Hc]].
        * apply Sp in Hc as [ss [dom [cod [Hin [Hn [os [a0 [Hos [Hm [Hk [Hag Hc]]]]]]]]]]].
          injection Hc as -> -> ->.
          apply first_entries_spec in Hin.
          eapply rg_sym; [exact Hnv | exact Hin | exact Hn
            | apply xar_of_ard; exact Hos | exact Hm | exact Hk | exact Hag].
        * apply Fp in Hc as [x [-> [en [Hen [Hfk | Hat]]]]].
          -- destruct Hfk as [src [tgt [t' [a' [a'' [Hl [Hrd [Hh [Hk [Hag Hc]]]]]]]]]].
             injection Hc as -> -> ->.
             eapply rg_fk; [exact Hen | apply lk_some in Hl; exact Hl | exact Hrd
               | exact Hh | exact Hk | exact Hag].
          -- destruct Hat as [src [ty [t' [a' [a'' [Hl [Hrd [Hh [Hk [Hag Hc]]]]]]]]]].
             injection Hc as -> -> ->.
             eapply rg_att; [exact Hen | apply lk_some in Hl; exact Hl | exact Hrd
               | exact Hh | exact Hk | exact Hag].
        * unfold xpcs in Hc. destruct args as [|a0 args']; [| contradiction].
          destruct (mem_dec Name_eq_dec h names) eqn:Hm; [contradiction |].
          destruct (scs ++ facs) as [|p q] eqn:Hpre; [| contradiction].
          apply xprim_in in Hc as [ty [v [Hty [-> [Hp Hc]]]]].
          injection Hc as -> -> ->.
          apply app_eq_nil in Hpre as [Hscs Hfacs].
          apply rg_prim; [apply xmem_false; exact Hm | | exact Hty | exact Hp].
          intros [ss [dom [Hmt Hn]]].
          assert (Hin : In (t_sym ss [], ENONE, s_ty ty) scs).
          { apply Sp. exists ss, dom, ty.
            split; [apply first_entries_spec; exact Hmt |].
            split; [exact Hn |]. exists [], ENONE.
            split; [constructor |]. split; [reflexivity |].
            split.
            - apply xexp_ok_some. reflexivity.
            - split; [exact xea_agree_none | reflexivity]. }
          rewrite Hscs in Hin. exact Hin.
      + intro Hrd.
        inversion Hrd as [h0 s0 Hn0 Hag0 | h0 en0 Hn0 He0 Hag0 | h0 ty0 Hn0 Hty0
            | h0 args0 exp0 ss dom cod ts as_ a0 Hnv0 Hm0 Hn Har Hmg Hk Hag
            | h0 x0 exp0 en src tgt t0 a0 a1 Hen Hm0 Hr Hh Hk Hag
            | h0 x0 exp0 en src ty t0 a0 a1 Hen Hm0 Hr Hh Hk Hag
            | h0 a0 exp0 v Hin Hp Hk | h0 ty0 v Hn Hb Hty Hp ]; subst.
        * exfalso. apply Hnv. split; [exact Hn0 | reflexivity].
        * exfalso. apply Hnv. split; [exact Hn0 | reflexivity].
        * exfalso. apply Hnv. split; [exact Hn0 | reflexivity].
        * left. apply Sp. destruct (xard_of_ar _ _ _ _ Har) as [os [Hos [-> ->]]].
          exists ss, dom, cod. split; [apply first_entries_spec; exact Hm0 |].
          split; [reflexivity |]. exists os, a0. repeat split; assumption.
        * right. left. apply Fp. exists x0. split; [reflexivity |].
          exists en. split; [exact Hen | left].
          do 5 eexists. split; [apply maps_to_lookup; exact Hm0 |].
          repeat split; first [eassumption | reflexivity].
        * right. left. apply Fp. exists x0. split; [reflexivity |].
          exists en. split; [exact Hen | right].
          do 5 eexists. split; [apply maps_to_lookup; exact Hm0 |].
          repeat split; first [eassumption | reflexivity].
        * right. right. cbn [xpcs].
          destruct (mem_dec Name_eq_dec h names) eqn:Hm.
          -- exfalso. apply Hn. exact (proj1 (mem_dec_in_iff Name_eq_dec h names) Hm).
          -- assert (Hfa : facs = []).
             { cbn [xfa] in Hf. injection Hf as <-. reflexivity. }
             assert (Hsc : scs = []).
             { apply xnil_of_no_in. intros c Hc. apply Sp in Hc as
                 [ss [dom [cod [Hin [Hn' [os [a0 [Hos [Hm' [Hk [Hag Hc']]]]]]]]]]].
               apply xexp_ok_some in Hk. injection Hk as E. subst cod.
               apply Hb. exists ss, dom.
               split; [exact (proj1 (first_entries_spec _ _ _ _) Hin) | exact Hn']. }
             rewrite Hfa, Hsc. simpl.
             apply xprim_in. exists ty0, v. repeat split; auto.
  Qed.



  Lemma xapp_spec R h args exp cs :
    Forall (xSound R) args -> xapp R h args exp = rd_ok cs ->
    NoDup cs /\ forall t a s, In (t, a, s) cs <-> RDG (raw_app h args) exp t a s.
  Proof.
    intros HF H. destruct (xapp_list R h args exp cs HF H) as [L [-> HL]].
    split.
    - unfold dedup. apply dedup_from_nodup. exact xrdg_eqb_iff.
    - intros t a s. rewrite (dedup_spec RDQ xrdg_eqb_iff). apply HL.
  Qed.

  Lemma read_rdgs_sound (e : rw) :
    forall exp cs, RS e exp = rd_ok cs ->
      NoDup cs /\ forall t a s, In (t, a, s) cs <-> RDG e exp t a s.
  Proof.
    revert e.
    refine (raw_induction_proof Name
      (fun e => forall exp cs, RS e exp = rd_ok cs ->
         NoDup cs /\ forall t a s, In (t, a, s) cs <-> RDG e exp t a s) _ _).
    - intros h args HF exp cs H. rewrite read_rdgs_app in H.
      eapply xapp_spec; [| exact H].
      eapply Forall_impl; [| exact HF].
      intros x Hx exp0 z Hz t a s. cbv beta in Hx.
      exact (proj2 (Hx exp0 z Hz) t a s).
    - intros h a exp cs H. cbn [read_rdgs] in H. revert H.
      destruct (mem_dec Name_eq_dec a tys) eqn:Hm; [| intro H; discriminate H].
      destruct (parse a h) as [v|] eqn:Hp; [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (proj1 (mem_dec_in_iff Name_eq_dec a tys) Hm) as Hin.
      destruct (EOK exp (s_ty a)) eqn:Hk.
      + split.
        * constructor; [intros [] | constructor].
        * intros t a' s. simpl. split.
          -- intros [E | []]. injection E as <- <- <-.
             apply rg_annot; assumption.
          -- intro Hr.
             inversion Hr as [| | | | | | h0 a0 exp0 v0 Hin0 Hp0 Hk0 | ].
             left. replace v0 with v by congruence. reflexivity.
      + split.
        * constructor.
        * intros t a' s. simpl. split; [intros [] |].
          intro Hr.
          inversion Hr as [| | | | | | h0 a0 exp0 v0 Hin0 Hp0 Hk0 | ].
          congruence.
  Qed.


  (* ---- one equation ---- *)

  Local Abbreviation PQ := (pair_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation PAIRS := (rdg_pairs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec ctx).
  Local Abbreviation ER := (eq_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                              fk_key att_key parse Sc ctx).
  Local Abbreviation LEXP := (lhs_expected Name Sym Fk Att Obj Name_eq_dec sym_name
                              fk_key att_key parse Sc ctx).
  Local Abbreviation READEQ := (read_eq_ctx Name Sym Fk Att Obj Name_eq_dec
                              Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name
                              fk_key att_key parse Sc ctx).

  Lemma xpair_eqb_iff (p q : stm * stm * srt) : PQ p q = true <-> p = q.
  Proof.
    destruct p as [[a b] s], q as [[a' b'] s']. unfold pair_eqb.
    rewrite !andb_true_iff, !xstm_eqb_iff, xsrt_eqb_iff.
    split.
    - intros [[A B] C]. congruence.
    - intro H. inversion H. subst. repeat split.
  Qed.

  Lemma xrdg_pairs_in exp ls rs u w s :
    In (u, w, s) (PAIRS exp ls rs) <->
    exists al ar, In (u, al, s) ls /\ In (w, ar, s) rs /\ AG al ar = true /\
      AG al init = true /\ AG ar init = true /\ EOK exp s = true.
  Proof.
    unfold rdg_pairs. rewrite (dedup_spec PQ xpair_eqb_iff), in_flat_map. split.
    - intros [[[tl al] sl] [Hp Hin]]. apply in_flat_map in Hin as [[[tr ar] sr] [Hq Hc]].
      cbv beta in Hc.
      destruct (AG al ar && AG al init && AG ar init && SEQ sl sr && EOK exp sl)
        eqn:Hb; [| contradiction].
      rewrite !andb_true_iff in Hb. destruct Hb as [[[[H1 H2] H3] H4] H5].
      apply xsrt_eqb_iff in H4. subst sr.
      destruct Hc as [E | []]. injection E as <- <- <-.
      exists al, ar. repeat split; assumption.
    - intros [al [ar [Hp [Hq [H1 [H2 [H3 H5]]]]]]].
      exists (u, al, s). split; [exact Hp |].
      apply in_flat_map. exists (w, ar, s). split; [exact Hq |]. cbv beta.
      assert (Hs : SEQ s s = true) by (apply xsrt_eqb_iff; reflexivity).
      rewrite H1, H2, H3, Hs, H5. left. reflexivity.
  Qed.

  Lemma xrdg_pairs_nodup exp ls rs : NoDup (PAIRS exp ls rs).
  Proof.
    unfold rdg_pairs, dedup. apply dedup_from_nodup. exact xpair_eqb_iff.
  Qed.

  Lemma xlhs_sort_ok l exp ls :
    RS l None = rd_ok ls -> LEXP l exp ->
    lhs_sort Name Sym Fk Att Obj ls = exp.
  Proof.
    intros Hl Hexp.
    destruct (read_rdgs_sound l None ls Hl) as [Nd Iff].
    destruct Hexp as [[t [a [s [[Hu1 Hu2] ->]]]] | [Hnu ->]].
    - destruct ls as [|[[tc ac] sc] [|[[tc2 ac2] sc2] rest]].
      + exfalso. pose proof (proj2 (Iff t a s) Hu1) as Hin. destruct Hin.
      + pose proof (Hu2 tc ac sc (proj1 (Iff tc ac sc) (or_introl eq_refl)))
          as [E1 [E2 E3]].
        subst. reflexivity.
      + exfalso.
        pose proof (Hu2 tc ac sc (proj1 (Iff tc ac sc) (or_introl eq_refl)))
          as [E1 [E2 E3]].
        pose proof (Hu2 tc2 ac2 sc2
          (proj1 (Iff tc2 ac2 sc2) (or_intror (or_introl eq_refl)))) as [E4 [E5 E6]].
        inversion Nd as [| x xs Hni ND']. apply Hni. left.
        subst. reflexivity.
    - destruct ls as [|[[t a] s] [|c2 rest]]; [reflexivity | | reflexivity].
      exfalso. apply Hnu. exists t, a, s. split; [apply Iff; left; reflexivity |].
      intros t' a' s' Hr. apply Iff in Hr. simpl in Hr. destruct Hr as [E | []].
      injection E as E1 E2 E3. repeat split; congruence.
  Qed.

  Definition xpick (P : list (stm * stm * srt)) : option (stm * stm) :=
    match P with
    | [(a, b, _)] => Some (a, b)
    | _ => None
    end.

  Lemma xread_eq_match l r exp ls rs a b :
    RS l None = rd_ok ls -> LEXP l exp -> RS r exp = rd_ok rs ->
    (READEQ l r = rd_ok (a, b) <-> xpick (PAIRS exp ls rs) = Some (a, b)).
  Proof.
    intros Hl Hexp Hr. unfold read_eq_ctx. rewrite Hl.
    destruct ls as [|c0 ls0].
    - assert (HP : PAIRS exp [] rs = []) by reflexivity. rewrite HP.
      unfold xpick. split; intro H; discriminate H.
    - cbv zeta. rewrite (xlhs_sort_ok l exp (c0 :: ls0) Hl Hexp). rewrite Hr.
      destruct rs as [|d rs0].
      + assert (HP : PAIRS exp (c0 :: ls0) [] = []).
        { apply xnil_of_no_in. intros [[a1 b1] s1] Hin.
          apply xrdg_pairs_in in Hin as [al [ar [_ [Hb _]]]]. exact Hb. }
        rewrite HP. unfold xpick. split; intro H; discriminate H.
      + unfold xpick.
        destruct (PAIRS exp (c0 :: ls0) (d :: rs0))
          as [|[[a1 b1] s1] [|p2 ps]]; cbv iota; split; intro H;
          first [discriminate H | inversion H; subst; reflexivity].
  Qed.

  Lemma xread_eq_iff l r exp ls rs a b :
    RS l None = rd_ok ls -> LEXP l exp -> RS r exp = rd_ok rs ->
    (READEQ l r = rd_ok (a, b) <->
     exists s, ER l r exp a b s /\
       forall a' b' s', ER l r exp a' b' s' -> a' = a /\ b' = b /\ s' = s).
  Proof.
    intros Hl Hexp Hr.
    rewrite (xread_eq_match l r exp ls rs a b Hl Hexp Hr). unfold xpick.
    destruct (read_rdgs_sound l None ls Hl) as [Nl Il].
    destruct (read_rdgs_sound r exp rs Hr) as [Nr Ir].
    assert (Mem : forall a0 b0 s0, In (a0, b0, s0) (PAIRS exp ls rs) <->
                                   ER l r exp a0 b0 s0).
    { intros a0 b0 s0. rewrite xrdg_pairs_in. unfold eq_reading. split.
      - intros [al [ar [H1 [H2 H3]]]]. exists al, ar.
        apply Il in H1. apply Ir in H2. tauto.
      - intros [al [ar [H1 [H2 H3]]]]. exists al, ar.
        apply Il in H1. apply Ir in H2. tauto. }
    pose proof (xrdg_pairs_nodup exp ls rs) as ND.
    destruct (PAIRS exp ls rs) as [|[[a1 b1] s1] [|[[a2 b2] s2] ps]] eqn:HP;
      cbv iota.
    - split; [intro H; discriminate H |].
      intros [s [Her _]]. apply Mem in Her. destruct Her.
    - split.
      + intro H. inversion H. subst. exists s1. split.
        * apply Mem. left. reflexivity.
        * intros a' b' s' Her. apply Mem in Her. destruct Her as [E | []].
          inversion E. subst. repeat split.
      + intros [s [Her Hu]]. apply Mem in Her. destruct Her as [E | []].
        inversion E. subst. reflexivity.
    - split; [intro H; discriminate H |].
      intros [s [Her Hu]]. exfalso.
      pose proof (Hu a1 b1 s1 (proj1 (Mem a1 b1 s1) (or_introl eq_refl)))
        as [E1 [E2 E3]].
      pose proof (Hu a2 b2 s2
        (proj1 (Mem a2 b2 s2) (or_intror (or_introl eq_refl)))) as [E4 [E5 E6]].
      inversion ND as [| x xs Hni ND']. apply Hni. left.
      subst. reflexivity.
  Qed.


  (* ---- refusals ---- *)

  Lemma xsubs_app (h : Name) (args : list rw) :
    raw_subs (raw_app h args) = raw_app h args :: flat_map raw_subs args.
  Proof.
    cbn [raw_subs]. f_equal.
  Qed.

  Lemma xsubs_arg (h : Name) (args : list rw) (x : rw) :
    In x args -> forall y, In y (raw_subs x) -> In y (raw_subs (raw_app h args)).
  Proof.
    intros Hx y Hy. rewrite xsubs_app. right. apply in_flat_map.
    exists x. split; assumption.
  Qed.

  Local Abbreviation SBAD := (side_bad sym_name parse Sc).

  Lemma xbad_sub (h : Name) (args : list rw) (x : rw) (why : SER) :
    In x args -> SBAD x why -> SBAD (raw_app h args) why.
  Proof.
    intros Hx. destruct why as [a | t | a h0]; simpl.
    - intros [h1 [Hin Hn]]. exists h1. split; [exact (xsubs_arg h args x Hx _ Hin) | exact Hn].
    - intros [Hin Hex]. split; [exact (xsubs_arg h args x Hx _ Hin) | exact Hex].
    - intros [Hin [Hty Hp]]. split; [exact (xsubs_arg h args x Hx _ Hin) |].
      split; assumption.
  Qed.

  Definition xErr (R : rw -> option srt -> RDR) (x : rw) : Prop :=
    forall exp why, R x exp = rd_err why -> SBAD x why.

  Definition xTot (R : rw -> option srt -> RDR) (x : rw) : Prop :=
    (forall why, ~ SBAD x why) -> forall exp, exists z, R x exp = rd_ok z.

  Lemma xgo_err R dom e xs :
    Forall (xErr R) xs ->
    forall i l why, xgo R dom e i xs l = rd_err why ->
      (why = se_too_many_args e /\ length dom < i + length xs) \/
      (exists x, In x xs /\ exists exp, R x exp = rd_err why).
  Proof.
    intros HF. induction HF as [|x xs Hx HF IH]; intros i l why H.
    - discriminate H.
    - revert H. cbn [xgo].
      destruct (nth_error dom i) as [ty|] eqn:Hn.
      + destruct (R x (Some (s_ty ty))) as [z|w] eqn:Hr.
        * intro H. destruct (IH _ _ _ H) as [[E L] | [y [Hy Hr']]].
          -- left. split; [exact E |]. simpl in L. simpl. lia.
          -- right. exists y. split; [right; exact Hy | exact Hr'].
        * intro H. injection H as <-. right. exists x.
          split; [left; reflexivity |]. exists (Some (s_ty ty)). exact Hr.
      + intro H. injection H as <-. left. split; [reflexivity |].
        apply nth_error_None in Hn. simpl. lia.
  Qed.

  Lemma xover_syms_err R h args exp e :
    Forall (xErr R) args -> e = raw_app h args ->
    forall ents why, xover_syms R h args exp e ents = rd_err why ->
      (forall ss dom cod, In (ss, (dom, cod)) ents -> sym_name ss = h ->
         maps_to syms ss (dom, cod)) ->
      SBAD e why.
  Proof.
    intros HF He. induction ents as [|[ss [dom cod]] ents IH]; intros why H Hm.
    - discriminate H.
    - revert H. cbn [xover_syms].
      destruct (Name_eq_dec (sym_name ss) h) as [E | N].
      + destruct (xgo R dom e 0 args [[]]) as [outs|w] eqn:Hg.
        * destruct (xover_syms R h args exp e ents) as [rest|w] eqn:Hr;
            [intro H; discriminate H |].
          intro H. injection H as <-.
          apply (IH w eq_refl).
          intros ss0 dom0 cod0 Hin Hn. apply Hm; [right; exact Hin | exact Hn].
        * intro H. injection H as H'. subst why.
          destruct (xgo_err R dom e args HF 0 [[]] w Hg) as [[E1 L] | [x [Hx [exp0 Hr]]]].
          -- subst w e. simpl. split.
             ++ left. reflexivity.
             ++ exists h, args, ss, dom, cod. repeat split.
                ** apply Hm; [left; reflexivity | exact E].
                ** exact E.
                ** simpl in L. exact L.
          -- subst e. eapply xbad_sub; [exact Hx |].
             rewrite Forall_forall in HF. exact (HF x Hx exp0 w Hr).
      + intro H. apply (IH why H). intros ss0 dom0 cod0 Hin Hn.
        apply Hm; [right; exact Hin | exact Hn].
  Qed.

  Lemma xover_ens_err R h x exp :
    xErr R x -> forall es why, xover_ens R h x exp es = rd_err why -> SBAD x why.
  Proof.
    intros Hx es. induction es as [|en es IH]; intros why H.
    - discriminate H.
    - revert H. cbn [xover_ens].
      destruct (xfk_res R h x exp en) as [fcs|w] eqn:Hf.
      + destruct (xatt_res R h x exp en) as [acs|w'] eqn:Ha.
        * destruct (xover_ens R h x exp es) as [rest|w''] eqn:Hr;
            [intro H; discriminate H |].
          intro H. injection H as <-. exact (IH w'' eq_refl).
        * intro H. injection H as <-. revert Ha. unfold xatt_res.
          destruct (assoc_lookup Att_eq_dec (att_key en h) atts) as [[src ty]|];
            [| intro H; discriminate H].
          destruct (R x (Some (s_en src))) as [z|w2] eqn:Hr;
            [intro H; discriminate H |].
          intro H. injection H as <-. exact (Hx _ _ Hr).
      + intro H. injection H as <-. revert Hf. unfold xfk_res.
        destruct (assoc_lookup Fk_eq_dec (fk_key en h) fks) as [[src tgt]|];
          [| intro H; discriminate H].
        destruct (R x (Some (s_en src))) as [z|w2] eqn:Hr;
          [intro H; discriminate H |].
        intro H. injection H as <-. exact (Hx _ _ Hr).
  Qed.

  Lemma xapp_err R h args exp why :
    Forall (xErr R) args -> xapp R h args exp = rd_err why ->
    SBAD (raw_app h args) why.
  Proof.
    intros HF H. unfold xapp in H.
    destruct (if xis_var h args then rd_ok [] else
              xover_syms R h args exp (raw_app h args)
                (first_entries Sym_eq_dec syms)) as [scs|w] eqn:Hs.
    - destruct (xfa R h args exp) as [facs|w'] eqn:Hf; [discriminate H |].
      injection H as <-. unfold xfa in Hf.
      destruct args as [|x [|y args']]; try discriminate Hf.
      pose proof (Forall_inv HF) as Hx.
      eapply xbad_sub; [left; reflexivity |].
      eapply xover_ens_err; eassumption.
    - injection H as <-.
      destruct (xis_var h args); [discriminate Hs |].
      eapply xover_syms_err; [exact HF | reflexivity | exact Hs |].
      intros ss dom cod Hin Hn. apply first_entries_spec in Hin. exact Hin.
  Qed.

  Lemma xgo_tot R dom e xs :
    Forall (fun x => forall exp, exists z, R x exp = rd_ok z) xs ->
    forall i l, i + length xs <= length dom ->
      exists l', xgo R dom e i xs l = rd_ok l'.
  Proof.
    intros HF. induction HF as [|x xs Hx HF IH]; intros i l L.
    - exists l. reflexivity.
    - cbn [xgo]. simpl in L.
      destruct (nth_error dom i) as [ty|] eqn:Hn.
      + destruct (Hx (Some (s_ty ty))) as [z Hz]. rewrite Hz.
        apply IH. lia.
      + exfalso. apply nth_error_None in Hn. lia.
  Qed.

  Lemma xover_syms_tot R h args exp e :
    Forall (fun x => forall exp, exists z, R x exp = rd_ok z) args ->
    forall ents, (forall ss dom cod, In (ss, (dom, cod)) ents -> sym_name ss = h ->
                    length args <= length dom) ->
      exists res, xover_syms R h args exp e ents = rd_ok res.
  Proof.
    intros HF ents. induction ents as [|[ss [dom cod]] ents IH]; intros Hl.
    - exists []. reflexivity.
    - cbn [xover_syms].
      destruct (IH (fun ss0 dom0 cod0 Hin Hn => Hl ss0 dom0 cod0 (or_intror Hin) Hn))
        as [rest Hr].
      destruct (Name_eq_dec (sym_name ss) h) as [E | N].
      + destruct (xgo_tot R dom e args HF 0 [[]]) as [outs Ho].
        { simpl. exact (Hl ss dom cod (or_introl eq_refl) E). }
        rewrite Ho. cbn [xover_syms] in Hr. rewrite Hr.
        eexists. reflexivity.
      + cbn [xover_syms] in Hr. exists rest. exact Hr.
  Qed.

  Lemma xover_ens_tot R h x exp :
    (forall exp, exists z, R x exp = rd_ok z) ->
    forall es, exists res, xover_ens R h x exp es = rd_ok res.
  Proof.
    intros Hx es. induction es as [|en es IH].
    - exists []. reflexivity.
    - cbn [xover_ens]. destruct IH as [rest Hr].
      assert (Hf : exists fcs, xfk_res R h x exp en = rd_ok fcs).
      { unfold xfk_res.
        destruct (assoc_lookup Fk_eq_dec (fk_key en h) fks) as [[src tgt]|];
          [| eexists; reflexivity].
        destruct (Hx (Some (s_en src))) as [z Hz]. rewrite Hz. eexists. reflexivity. }
      assert (Ha : exists acs, xatt_res R h x exp en = rd_ok acs).
      { unfold xatt_res.
        destruct (assoc_lookup Att_eq_dec (att_key en h) atts) as [[src ty]|];
          [| eexists; reflexivity].
        destruct (Hx (Some (s_en src))) as [z Hz]. rewrite Hz. eexists. reflexivity. }
      destruct Hf as [fcs Hf]. destruct Ha as [acs Ha].
      rewrite Hf, Ha, Hr. eexists. reflexivity.
  Qed.

  Lemma xapp_tot R h args exp :
    Forall (fun x => forall exp, exists z, R x exp = rd_ok z) args ->
    (forall why, ~ SBAD (raw_app h args) why) ->
    exists cs, xapp R h args exp = rd_ok cs.
  Proof.
    intros HF Hnb. unfold xapp.
    assert (Hs : exists scs, (if xis_var h args then rd_ok [] else
              xover_syms R h args exp (raw_app h args)
                (first_entries Sym_eq_dec syms)) = rd_ok scs).
    { destruct (xis_var h args); [exists []; reflexivity |].
      apply xover_syms_tot; [exact HF |].
      intros ss dom cod Hin Hn. apply first_entries_spec in Hin.
      assert (Hd : length args <= length dom \/ length dom < length args) by lia.
      destruct Hd as [L | L]; [exact L |].
      exfalso. apply (Hnb (se_too_many_args (raw_app h args))). simpl.
      split; [left; reflexivity |].
      exists h, args, ss, dom, cod. repeat split; assumption. }
    destruct Hs as [scs Hs]. rewrite Hs.
    assert (Hf : exists facs, xfa R h args exp = rd_ok facs).
    { unfold xfa. destruct args as [|x [|y args']]; try (exists []; reflexivity).
      apply xover_ens_tot. exact (Forall_inv HF). }
    destruct Hf as [facs Hf]. rewrite Hf. eexists. reflexivity.
  Qed.

  Lemma read_rdgs_err_tot (e : rw) :
    xErr RS e /\ xTot RS e.
  Proof.
    induction e as [h args IH | h a] using raw_induction_proof.
    - assert (HE : Forall (xErr RS) args).
      { eapply Forall_impl; [| exact IH]. intros x Hx. exact (proj1 Hx). }
      assert (HT : Forall (xTot RS) args).
      { eapply Forall_impl; [| exact IH]. intros x Hx. exact (proj2 Hx). }
      split.
      + intros exp why H. rewrite read_rdgs_app in H.
        eapply xapp_err; eassumption.
      + intros Hnb exp. rewrite read_rdgs_app.
        apply xapp_tot; [| exact Hnb].
        rewrite Forall_forall in HT |- *. intros x Hx exp0.
        apply HT; [exact Hx |].
        intros why Hb. apply (Hnb why). eapply xbad_sub; eassumption.
    - split.
      + intros exp why H. cbn [read_rdgs] in H. revert H.
        destruct (mem_dec Name_eq_dec a tys) eqn:Hm.
        * destruct (parse a h) as [v|] eqn:Hp; [intro H; discriminate H |].
          intro H. injection H as <-. simpl.
          split; [left; reflexivity |].
          split; [exact (proj1 (mem_dec_in_iff Name_eq_dec a tys) Hm) | exact Hp].
        * intro H. injection H as <-. simpl. exists h.
          split; [left; reflexivity |]. exact (rer_mem_false _ _ _ Hm).
      + intros Hnb exp. cbn [read_rdgs].
        destruct (mem_dec Name_eq_dec a tys) eqn:Hm.
        * destruct (parse a h) as [v|] eqn:Hp.
          -- eexists. reflexivity.
          -- exfalso. apply (Hnb (se_parse_failed a h)). simpl.
             split; [left; reflexivity |].
             split; [exact (proj1 (mem_dec_in_iff Name_eq_dec a tys) Hm) | exact Hp].
        * exfalso. apply (Hnb (se_annot_not_type a)). simpl. exists h.
          split; [left; reflexivity |]. exact (rer_mem_false _ _ _ Hm).
  Qed.

End XRead.

Definition read_rdgs_correct_proof : read_rdgs_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc ctx e exp cs _ H.
  eapply read_rdgs_sound. exact H.
Qed.

Definition read_eq_ctx_correct_proof : read_eq_ctx_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc ctx l r exp ls rs u w.
  cbv zeta. intros _ Hl Hexp Hr.
  eapply xread_eq_iff; eassumption.
Qed.

Definition read_rdgs_refuses_proof : read_rdgs_refuses.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc ctx e exp.
  cbv zeta. destruct (read_rdgs_err_tot Name Sym Fk Att Obj Name_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
    Sc ctx e) as [HE HT].
  split.
  - intros why H. exact (HE exp why H).
  - intro Hnb. exact (HT Hnb exp).
Qed.

(* ------------------------------------------------------------------ *)
(* The literal: bindings and the list of constraints.                  *)
(* ------------------------------------------------------------------ *)

Section XEds.

  Variables Name Sym Fk Att Obj : Type.
  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.
  Variable parse : Name -> Name -> option Obj.

  Local Abbreviation FC := (first_conflict Name Name_eq_dec).
  Local Abbreviation RDE := (read_ed Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key
                              att_key parse).
  Local Abbreviation RDL := (read_ed_list Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key
                              att_key parse).

  Definition NC (l : list (Name * Name)) : Prop :=
    forall v s1 s2, In (v, s1) l -> In (v, s2) l -> s1 = s2.

  Definition Conf (l : list (Name * Name)) : Prop :=
    exists v s1 s2, In (v, s1) l /\ In (v, s2) l /\ s1 <> s2.

  Lemma NC_not_Conf l : NC l -> ~ Conf l.
  Proof.
    intros H [v [s1 [s2 [H1 [H2 N]]]]]. apply N. exact (H v s1 s2 H1 H2).
  Qed.

  Lemma Conf_mono l l' : (forall p, In p l -> In p l') -> Conf l -> Conf l'.
  Proof.
    intros Hm [v [s1 [s2 [H1 [H2 N]]]]]. exists v, s1, s2.
    repeat split; [apply Hm; exact H1 | apply Hm; exact H2 | exact N].
  Qed.

  Lemma NC_nodup (l : list (Name * Name)) : NoDup (map fst l) -> NC l.
  Proof.
    intros Hn v s1 s2 H1 H2.
    destruct (Name_eq_dec s1 s2) as [E | N]; [exact E |]. exfalso.
    revert Hn H1 H2. induction l as [|[k x] l IH]; intros Hn H1 H2.
    - destruct H1.
    - simpl in Hn. apply NoDup_cons_iff in Hn. destruct Hn as [Hk Hn].
      destruct H1 as [E1 | H1], H2 as [E2 | H2].
      + injection E1 as A1 B1. injection E2 as A2 B2. apply N. congruence.
      + injection E1 as A1 B1. subst. apply Hk. apply in_map_iff.
        exists (v, s2). split; [reflexivity | exact H2].
      + injection E2 as A2 B2. subst. apply Hk. apply in_map_iff.
        exists (v, s1). split; [reflexivity | exact H1].
      + exact (IH Hn H1 H2).
  Qed.

  Lemma NC_equiv (l l' : list (Name * Name)) :
    (forall p, In p l <-> In p l') -> NC l -> NC l'.
  Proof.
    intros Heq H v s1 s2 H1 H2. apply (H v); apply Heq; assumption.
  Qed.

  Lemma first_conflict_none (l : list (Name * Name)) :
    forall seen, NoDup (map fst seen) ->
      (FC seen l = None <-> NC (seen ++ l)).
  Proof.
    induction l as [|[v s] l IH]; intros seen Hn; simpl.
    - rewrite app_nil_r. split; [intros _; apply NC_nodup; exact Hn | reflexivity].
    - destruct (assoc_lookup Name_eq_dec v seen) as [s0|] eqn:Hl.
      + apply lk_some in Hl. pose proof (maps_to_in _ _ _ Hl) as Hin.
        destruct (Name_eq_dec s s0) as [E | N].
        * subst s0. rewrite (IH seen Hn). split.
          -- intros H. apply (NC_equiv (seen ++ l)); [| exact H].
             intros p. rewrite !in_app_iff. simpl. split.
             ++ intros [H1 | H1]; [left; exact H1 | right; right; exact H1].
             ++ intros [H1 | [<- | H1]]; [left; exact H1 | left; exact Hin | right; exact H1].
          -- intros H. apply (NC_equiv (seen ++ (v, s) :: l)); [| exact H].
             intros p. rewrite !in_app_iff. simpl. split.
             ++ intros [H1 | [<- | H1]]; [left; exact H1 | left; exact Hin | right; exact H1].
             ++ intros [H1 | H1]; [left; exact H1 | right; right; exact H1].
        * split; [intro H; discriminate H |].
          intros H. exfalso. apply N.
          apply (H v); rewrite in_app_iff; [right; left; reflexivity | left; exact Hin].
      + assert (Hnk : ~ In v (map fst seen)).
        { intros Hv. apply in_map_iff in Hv. destruct Hv as [[k x] [Hk Hin]].
          simpl in Hk. subst k. apply lk_none in Hl. exact (Hl x Hin). }
        assert (Hn' : NoDup (map fst (seen ++ [(v, s)]))).
        { clear IH Hl. revert Hn Hnk. induction seen as [|[k x] seen IHs]; intros Hn Hnk.
          - simpl. constructor; [intros [] | constructor].
          - simpl in *. apply NoDup_cons_iff in Hn. destruct Hn as [Hk Hn].
            apply NoDup_cons_iff. split.
            + rewrite map_app. simpl. intros Hin. apply in_app_or in Hin.
              destruct Hin as [Hin | [Hin | []]].
              * exact (Hk Hin).
              * apply Hnk. left. symmetry. exact Hin.
            + apply IHs; [exact Hn |]. intro H. apply Hnk. right. exact H. }
        rewrite (IH _ Hn'). split.
        * intros H. apply (NC_equiv ((seen ++ [(v, s)]) ++ l)); [| exact H].
          intros p. rewrite !in_app_iff. simpl. tauto.
        * intros H. apply (NC_equiv (seen ++ (v, s) :: l)); [| exact H].
          intros p. rewrite !in_app_iff. simpl. tauto.
  Qed.

  Lemma first_conflict_some (l : list (Name * Name)) :
    forall seen c, FC seen l = Some c -> Conf (seen ++ l).
  Proof.
    induction l as [|[v s] l IH]; intros seen c H; simpl in H.
    - discriminate H.
    - destruct (assoc_lookup Name_eq_dec v seen) as [s0|] eqn:Hl.
      + apply lk_some in Hl. pose proof (maps_to_in _ _ _ Hl) as Hin.
        destruct (Name_eq_dec s s0) as [E | N].
        * eapply Conf_mono; [| exact (IH seen c H)].
          intros p. rewrite !in_app_iff. simpl. tauto.
        * exists v, s, s0. repeat split.
          -- rewrite in_app_iff. right. left. reflexivity.
          -- rewrite in_app_iff. left. exact Hin.
          -- exact N.
      + eapply Conf_mono; [| exact (IH _ c H)].
        intros p. rewrite !in_app_iff. simpl. tauto.
  Qed.

  Lemma binding_some (e : raw_ed Name) c :
    binding_conflict Name Name_eq_dec e = Some c ->
    Conf (red_as e) \/ Conf (red_es e).
  Proof.
    unfold binding_conflict.
    destruct (FC [] (red_as e)) as [c0|] eqn:H1.
    - intros _. left. exact (first_conflict_some _ [] c0 H1).
    - intros H2. right. exact (first_conflict_some _ [] c H2).
  Qed.

  Lemma binding_of_conf (e : raw_ed Name) :
    Conf (red_as e) \/ Conf (red_es e) ->
    binding_conflict Name Name_eq_dec e <> None.
  Proof.
    unfold binding_conflict. intros Hc Hn.
    destruct (FC [] (red_as e)) as [c0|] eqn:H1; [discriminate Hn |].
    pose proof (proj1 (first_conflict_none _ [] (NoDup_nil _)) H1) as A.
    pose proof (proj1 (first_conflict_none _ [] (NoDup_nil _)) Hn) as B.
    simpl in A, B. destruct Hc as [Hc | Hc];
      [exact (NC_not_Conf _ A Hc) | exact (NC_not_Conf _ B Hc)].
  Qed.

  Lemma check_bindings_none (es : list (raw_ed Name)) :
    check_bindings Name Sym Fk Att Obj Name_eq_dec es = None ->
    forall e, In e es -> binding_conflict Name Name_eq_dec e = None.
  Proof.
    induction es as [|e es IH]; simpl; intro H.
    - intros e [].
    - destruct (binding_conflict Name Name_eq_dec e) as [[[v s1] s0]|] eqn:Hb;
        [discriminate H |].
      intros e' [<- | Hin]; [exact Hb | exact (IH H e' Hin)].
  Qed.

  Lemma check_bindings_some (es : list (raw_ed Name)) why :
    check_bindings Name Sym Fk Att Obj Name_eq_dec es = Some why ->
    exists e, In e es /\ (Conf (red_as e) \/ Conf (red_es e)).
  Proof.
    induction es as [|e es IH]; simpl; intro H.
    - discriminate H.
    - destruct (binding_conflict Name Name_eq_dec e) as [[[v s1] s0]|] eqn:Hb.
      + exists e. split; [left; reflexivity |]. exact (binding_some e _ Hb).
      + destruct (IH H) as [e' [Hin Hn]]. exists e'. split; [right; exact Hin | exact Hn].
  Qed.

  Lemma read_ed_list_ok (Sc : schema Name Name Name Sym Fk Att Obj)
      (es : list (raw_ed Name)) xs :
    RDL Sc es = rd_ok xs -> Forall2 (fun e x => RDE Sc e = rd_ok x) es xs.
  Proof.
    revert xs. induction es as [|e es IH]; intros xs H; simpl in H.
    - injection H as <-. constructor.
    - destruct (RDE Sc e) as [x|w] eqn:Hr; [| discriminate H].
      destruct (RDL Sc es) as [rest|w'] eqn:Hl; [| discriminate H].
      injection H as <-. constructor; [exact Hr | exact (IH _ eq_refl)].
  Qed.

  Lemma read_ed_list_err (Sc : schema Name Name Name Sym Fk Att Obj)
      (es : list (raw_ed Name)) why :
    RDL Sc es = rd_err why ->
    exists e w, In e es /\ RDE Sc e = rd_err w.
  Proof.
    revert why. induction es as [|e es IH]; simpl; intros why H.
    - discriminate H.
    - destruct (RDE Sc e) as [x|w] eqn:Hr.
      + destruct (RDL Sc es) as [rest|w'] eqn:Hl; [discriminate H |].
        injection H as <-.
        destruct (IH w' eq_refl) as [e' [w2 [Hin Hr2]]].
        exists e', w2. split; [right; exact Hin | exact Hr2].
      + exists e, w. split; [left; reflexivity | exact Hr].
  Qed.

  Lemma forall2_in_left {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
    Forall2 R l m -> forall a, In a l -> exists b, R a b.
  Proof.
    intros H. induction H as [|x y l m Hr Hf IH]; intros a Hin.
    - destruct Hin.
    - destruct Hin as [<- | Hin]; [exists y; exact Hr | exact (IH a Hin)].
  Qed.

End XEds.

Definition read_eds_correct_proof : read_eds_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse des0 R.
  cbv zeta.
  split.
  - split.
    + intros [why H]. unfold read_eds in H.
      destruct (check_bindings Name Sym Fk Att Obj Name_eq_dec (reds_eds R)) as [w|] eqn:Hc.
      * destruct (check_bindings_some Name Sym Fk Att Obj Name_eq_dec fk_key att_key parse _ _ Hc) as [e [Hin Hn]].
        left. exists e. split; [exact Hin | exact Hn].
      * destruct (read_ed_list Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                    (reds_sch R) (reds_eds R)) as [xs|w] eqn:Hl; [discriminate H |].
        right. destruct (read_ed_list_err Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                    Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                    _ _ _ Hl) as [e [w' [Hin Hr]]].
        exists e, w'. split; assumption.
    + intros Hbad. unfold read_eds.
      destruct (check_bindings Name Sym Fk Att Obj Name_eq_dec (reds_eds R)) as [w|] eqn:Hc.
      * exists w. reflexivity.
      * destruct Hbad as [[e [Hin Hcf]] | [e [w [Hin Hr]]]].
        -- exfalso. apply (binding_of_conf Name Fk Att Obj Name_eq_dec fk_key att_key parse e Hcf).
           exact (check_bindings_none Name Sym Fk Att Obj Name_eq_dec _ Hc e Hin).
        -- destruct (read_ed_list Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                    (reds_sch R) (reds_eds R)) as [xs|w2] eqn:Hl.
           ++ exfalso.
              pose proof (read_ed_list_ok Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                _ _ _ Hl) as HF.
              destruct (forall2_in_left _ _ _ HF e Hin) as [x Hx].
              cbv beta in Hx. rewrite Hr in Hx. discriminate Hx.
           ++ exists w2. reflexivity.
  - intros C H. unfold read_eds in H.
    destruct (check_bindings Name Sym Fk Att Obj Name_eq_dec (reds_eds R)) as [w|] eqn:Hc;
      [discriminate H |].
    destruct (read_ed_list Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                    (reds_sch R) (reds_eds R)) as [xs|w2] eqn:Hl;
      [| discriminate H].
    injection H as <-. exists xs. split.
    + exact (read_ed_list_ok Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse
                _ _ _ Hl).
    + reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* One constraint: helpers.                                            *)
(* ------------------------------------------------------------------ *)

Lemma rer_raw_pair_iff {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (p q : raw Name * raw Name) :
  Spec.base_instance_read.raw_pair_eqb Name D p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d].
  unfold Spec.base_instance_read.raw_pair_eqb. simpl.
  rewrite andb_true_iff, (Proofs.base_mapping_read.mr_raw_eqb_iff Name D a c),
    (Proofs.base_mapping_read.mr_raw_eqb_iff Name D b d).
  split.
  - intros [-> ->]. reflexivity.
  - intro H. injection H as -> ->. split; reflexivity.
Qed.

Lemma rer_dedup_pairs_in {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (l : list (raw Name * raw Name)) p :
  In p (raw_eq_dedup Name D l) <-> In p l.
Proof.
  unfold raw_eq_dedup. exact (dedup_spec _ (rer_raw_pair_iff D) l p).
Qed.

Lemma rer_sv_ok {Name Sym Fk Att Obj : Type}
  (D : forall x y : Name, {x = y} + {x <> y})
  (Sc : schema Name Name Name Sym Fk Att Obj)
  (l : list (Name * Name)) (r : list (Name * sort Name Name)) :
  sort_vars Name Sym Fk Att Obj D Sc l = rd_ok r ->
  Forall2 (fun p q => fst p = fst q /\
             decl_sort Name Sym Fk Att Obj D Sc (snd p) = Some (snd q)) l r.
Proof.
  revert r. induction l as [|[v s] l IH]; intros r H; simpl in H.
  - injection H as <-. constructor.
  - destruct (decl_sort Name Sym Fk Att Obj D Sc s) as [vs|] eqn:Hd;
      [| discriminate H].
    remember (sort_vars Name Sym Fk Att Obj D Sc l) as t eqn:Es in H.
    destruct t as [r'|w]; [| discriminate H].
    injection H as <-.
    constructor; [split; [reflexivity | exact Hd] | exact (IH _ (eq_sym Es))].
Qed.

Lemma rer_f2_left {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall a, In a l -> exists b, In b m /\ R a b.
Proof.
  intro H. induction H as [|x y l m Hr Hf IH]; intros a Hin.
  - destruct Hin.
  - destruct Hin as [<- | Hin].
    + exists y. split; [left; reflexivity | exact Hr].
    + destruct (IH a Hin) as [b [Hb Rb]]. exists b. split; [right; exact Hb | exact Rb].
Qed.

Lemma rer_f2_right {A B : Type} (R : A -> B -> Prop) (l : list A) (m : list B) :
  Forall2 R l m -> forall b, In b m -> exists a, In a l /\ R a b.
Proof.
  intro H. induction H as [|x y l m Hr Hf IH]; intros b Hin.
  - destruct Hin.
  - destruct Hin as [<- | Hin].
    + exists x. split; [left; reflexivity | exact Hr].
    + destruct (IH b Hin) as [a [Ha Ra]]. exists a. split; [right; exact Ha | exact Ra].
Qed.

Lemma rer_assoc_some {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) k v :
  In (k, v) l -> exists v', Spec.base_term_type.assoc_lookup D k l = Some v'.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; intro H.
  - destruct H.
  - destruct (D k k0) as [->|n]; [eexists; reflexivity |].
    destruct H as [H|H].
    + injection H as H1 H2. exfalso. apply n. symmetry. exact H1.
    + exact (IH H).
Qed.

Lemma rer_ctx_of_in {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (l : list (Name * sort Name Name)) v s :
  In (v, s) (ctx_of Name D l) <->
  Spec.base_term_type.assoc_lookup D v (rev l) = Some s.
Proof.
  unfold ctx_of. exact (Proofs.rel_sigma_eds.in_dedup_keys_iff_dd D (rev l) v s).
Qed.

Lemma rer_ctx_of_keys {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (l : list (Name * sort Name Name)) v :
  (exists s, In (v, s) (ctx_of Name D l)) <-> (exists s, In (v, s) l).
Proof.
  split.
  - intros [s H]. apply rer_ctx_of_in in H.
    exists s. apply in_rev. exact (Proofs.rel_sigma_eds.assoc_lookup_in_dd D _ _ _ H).
  - intros [s H]. apply (in_rev l) in H.
    destruct (rer_assoc_some D _ _ _ H) as [s' Hs'].
    exists s'. apply rer_ctx_of_in. exact Hs'.
Qed.

Lemma rer_ep_no {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (fa back : list (Name * sort Name Name)) p :
  exists_part Name D fa back = [] -> In p back -> In (fst p) (map fst fa).
Proof.
  intros H Hp. unfold exists_part in H.
  destruct (Spec.base_term_type.mem_dec D (fst p) (ctx_names Name fa)) eqn:M.
  - exact (proj1 (Proofs.base_instance_read.mem_dec_in_iff D _ _) M).
  - exfalso.
    assert (Hin : In p (filter (fun p => negb (Spec.base_term_type.mem_dec D (fst p) (ctx_names Name fa))) back)).
    { apply filter_In. split; [exact Hp | simpl; rewrite M; reflexivity]. }
    rewrite H in Hin. destruct Hin.
Qed.

Definition read_ed_refuses_proof : read_ed_refuses.
Proof.
  unfold read_ed_refuses.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc e why H.
  unfold read_ed in H.
  destruct (forall_ctx Name Sym Fk Att Obj Name_eq_dec Sc e) as [fa|w1] eqn:E1; swap 1 2.
  - simpl in H. injection H as Hw. subst why.
    apply rer_fc_err in E1.
    destruct (rer_sv_err Name_eq_dec Sc (red_as e) w1 E1)
      as (v & s & -> & Hin & Hd).
    unfold decl_sort in Hd.
    destruct (Spec.base_term_type.mem_dec Name_eq_dec s (sch_ens Sc)) eqn:M1;
      [discriminate Hd |].
    destruct (Spec.base_term_type.mem_dec Name_eq_dec s
                (sig_sorts (ts_sig (sch_ts Sc)))) eqn:M2; [discriminate Hd |].
    simpl. split.
    + apply in_or_app. left. exact Hin.
    + split.
      * exact (rer_mem_false Name_eq_dec s _ M1).
      * exact (rer_mem_false Name_eq_dec s _ M2).
  - simpl in H.
    destruct (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc fa
                (raw_eq_dedup Name Name_eq_dec (red_awh e))) as [awh|w2] eqn:E2; swap 1 2.
    + simpl in H. injection H as Hw. subst why.
      destruct (rer_eqs_err Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                  sym_name fk_key att_key parse Sc fa _ w2 E2)
        as (l & r & x & -> & Hin).
      apply rer_dedup_pairs_in in Hin. simpl.
      apply in_or_app. left. exact Hin.
    + simpl in H.
      destruct (back_ctx Name Sym Fk Att Obj Name_eq_dec Sc e) as [back|w3] eqn:E3; swap 1 2.
      * simpl in H. injection H as Hw. subst why.
        apply rer_bc_err in E3.
        destruct (rer_sv_err Name_eq_dec Sc _ w3 E3)
          as (v & s & -> & Hin & Hd).
        unfold decl_sort in Hd.
        destruct (Spec.base_term_type.mem_dec Name_eq_dec s (sch_ens Sc)) eqn:M1;
          [discriminate Hd |].
        destruct (Spec.base_term_type.mem_dec Name_eq_dec s
                    (sig_sorts (ts_sig (sch_ts Sc)))) eqn:M2; [discriminate Hd |].
        simpl. split; [exact Hin |]. split.
        -- exact (rer_mem_false Name_eq_dec s _ M1).
        -- exact (rer_mem_false Name_eq_dec s _ M2).
      * simpl in H.
        destruct (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc back
                    (raw_eq_dedup Name Name_eq_dec (red_ewh e))) as [ewh|w4] eqn:E4; swap 1 2.
        -- simpl in H. injection H as Hw. subst why.
           destruct (rer_eqs_err Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                       sym_name fk_key att_key parse Sc back _ w4 E4)
             as (l & r & x & -> & Hin).
           apply rer_dedup_pairs_in in Hin. simpl.
           apply in_or_app. right. exact Hin.
        -- simpl in H.
           destruct (Spec.rel_sigma_eds.ed_make Name_eq_dec Name_eq_dec
                       Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                       fa (exists_part Name Name_eq_dec fa back) awh ewh
                       (red_unique e)) as [x|] eqn:E5;
             [discriminate H |].
           injection H as <-. simpl.
           unfold Spec.rel_sigma_eds.ed_make in E5.
           revert E5.
           destruct (red_unique e) eqn:Hu;
             destruct (exists_part Name Name_eq_dec fa back) as [|p ps] eqn:Hep;
             intro E5; try discriminate E5.
           split; [reflexivity |].
           intros v n Hvn.
           unfold forall_ctx in E1.
           destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e))
             as [rl1|w] eqn:Hs1; [| discriminate E1].
           injection E1 as <-.
           unfold back_ctx in E3.
           destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e ++ red_es e))
             as [rl2|w] eqn:Hs2; [| discriminate E3].
           injection E3 as <-.
           pose proof (rer_sv_ok _ _ _ _ Hs2) as F2.
           destruct (rer_f2_left _ _ _ F2 (v, n)
                       (in_or_app _ _ _ (or_intror Hvn))) as [[v2 s2] [Hb [Hk _]]].
           simpl in Hk. subst v2.
           assert (Hback : exists s, In (v, s) (ctx_of Name Name_eq_dec rl2)).
           { apply rer_ctx_of_keys. exists s2. exact Hb. }
           destruct Hback as [s3 Hs3].
           pose proof (rer_ep_no Name_eq_dec _ _ _ Hep Hs3) as Hfa.
           simpl in Hfa. apply in_map_iff in Hfa.
           destruct Hfa as [[v4 s4] [Hv4 Hin4]]. simpl in Hv4. subst v4.
           assert (Hr : exists s, In (v, s) rl1).
           { apply (proj1 (rer_ctx_of_keys Name_eq_dec rl1 v)). exists s4. exact Hin4. }
           destruct Hr as [s5 Hr].
           pose proof (rer_sv_ok _ _ _ _ Hs1) as F1.
           destruct (rer_f2_right _ _ _ F1 _ Hr) as [[v6 n6] [Ha [Hk6 _]]].
           simpl in Hk6. subst v6.
           exists n6. exact Ha.
Qed.

(* ------------------------------------------------------------------ *)
(* read_ed_correct: helpers.                                           *)
(* ------------------------------------------------------------------ *)

Lemma rer_f2_keys {K N S : Type} (ds : N -> option S)
  (l : list (K * N)) (r : list (K * S)) :
  Forall2 (fun p q => fst p = fst q /\ ds (snd p) = Some (snd q)) l r ->
  forall v, (exists s, In (v, s) r) <-> (exists n, In (v, n) l).
Proof.
  intros F v. split.
  - intros [s Hs]. destruct (rer_f2_right _ _ _ F _ Hs) as [[v0 n0] [Hi [Hk _]]].
    simpl in Hk. subst v0. exists n0. exact Hi.
  - intros [n Hn]. destruct (rer_f2_left _ _ _ F _ Hn) as [[v0 s0] [Hi [Hk _]]].
    simpl in Hk. subst v0. exists s0. exact Hi.
Qed.

Lemma rer_lookup_app {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (a b : list (K * X)) v :
  Spec.base_term_type.assoc_lookup D v (a ++ b) =
  match Spec.base_term_type.assoc_lookup D v a with
  | Some x => Some x
  | None => Spec.base_term_type.assoc_lookup D v b
  end.
Proof.
  induction a as [|[k0 v0] a IH]; simpl; [reflexivity |].
  destruct (D v k0); [reflexivity | exact IH].
Qed.

Lemma rer_lookup_none {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) v :
  Spec.base_term_type.assoc_lookup D v l = None -> forall s, ~ In (v, s) l.
Proof.
  intros H s Hin.
  destruct (rer_assoc_some D _ _ _ Hin) as [s' Hs']. congruence.
Qed.

Lemma rer_ctx_A {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (ds : Name -> option (sort Name Name))
  (l : list (Name * Name)) (r : list (Name * sort Name Name)) :
  (forall v s1 s2, In (v, s1) l -> In (v, s2) l -> s1 = s2) ->
  Forall2 (fun p q => fst p = fst q /\ ds (snd p) = Some (snd q)) l r ->
  forall v s, In (v, s) (ctx_of Name D r) <->
              (exists n, In (v, n) l /\ ds n = Some s).
Proof.
  intros NC F v s. rewrite rer_ctx_of_in. split.
  - intro H. apply Proofs.rel_sigma_eds.assoc_lookup_in_dd in H.
    apply in_rev in H.
    destruct (rer_f2_right _ _ _ F _ H) as [[v0 n0] [Hi [Hk Hd]]].
    simpl in Hk, Hd. subst v0. exists n0. split; assumption.
  - intros [n [Hn Hd]].
    destruct (rer_f2_left _ _ _ F _ Hn) as [[v0 s0] [Hi [Hk Hd0]]].
    simpl in Hk, Hd0. subst v0. rewrite Hd in Hd0. injection Hd0 as <-.
    destruct (rer_assoc_some D (rev r) v s (proj1 (in_rev r _) Hi)) as [s' Hs'].
    rewrite Hs'. f_equal.
    apply Proofs.rel_sigma_eds.assoc_lookup_in_dd in Hs'.
    apply in_rev in Hs'.
    destruct (rer_f2_right _ _ _ F _ Hs') as [[v1 n1] [Hi1 [Hk1 Hd1]]].
    simpl in Hk1, Hd1. subst v1.
    pose proof (NC _ _ _ Hn Hi1) as ->. rewrite Hd in Hd1.
    injection Hd1 as <-. reflexivity.
Qed.

Lemma rer_ctx_A' {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (ds : Name -> option (sort Name Name))
  (l1 l2 : list (Name * Name)) (r : list (Name * sort Name Name)) :
  (forall v s1 s2, In (v, s1) l1 -> In (v, s2) l1 -> s1 = s2) ->
  (forall v s1 s2, In (v, s1) l2 -> In (v, s2) l2 -> s1 = s2) ->
  Forall2 (fun p q => fst p = fst q /\ ds (snd p) = Some (snd q)) (l1 ++ l2) r ->
  forall v s, In (v, s) (ctx_of Name D r) <->
    ((exists n, In (v, n) l2 /\ ds n = Some s) \/
     ((forall n, ~ In (v, n) l2) /\ (exists n, In (v, n) l1 /\ ds n = Some s))).
Proof.
  intros N1 N2 F v s.
  destruct (Forall2_app_inv_l _ _ F) as (r1 & r2 & F1 & F2 & ->).
  pose proof (rer_ctx_A D ds _ _ N1 F1 v s) as A1.
  pose proof (rer_ctx_A D ds _ _ N2 F2 v s) as A2.
  rewrite rer_ctx_of_in in A1, A2.
  rewrite rer_ctx_of_in. rewrite rev_app_distr, rer_lookup_app.
  destruct (Spec.base_term_type.assoc_lookup D v (rev r2)) as [s2|] eqn:L2.
  - assert (Hex : exists n, In (v, n) l2 /\ ds n = Some s2)
      by (apply (proj1 (rer_ctx_A D ds _ _ N2 F2 v s2)); rewrite rer_ctx_of_in; exact L2).
    split.
    + intro H. injection H as <-. left. exact Hex.
    + intros [H | [Hn _]].
      * f_equal. destruct H as [n [Hn Hd]]. destruct Hex as [n2 [Hn2 Hd2]].
        rewrite (N2 _ _ _ Hn Hn2) in Hd. rewrite Hd in Hd2.
        injection Hd2 as <-. reflexivity.
      * destruct Hex as [n2 [Hn2 _]]. exfalso. exact (Hn n2 Hn2).
  - assert (Hno : forall n, ~ In (v, n) l2).
    { intros n Hn. destruct (proj2 (rer_f2_keys _ _ _ F2 v) (ex_intro _ n Hn))
        as [s0 Hs0].
      apply (rer_lookup_none D _ _ L2 s0). exact (proj1 (in_rev r2 _) Hs0). }
    split.
    + intro H. right. split; [exact Hno | apply A1; exact H].
    + intros [[n [Hn _]] | [_ H]].
      * exfalso. exact (Hno n Hn).
      * apply A1. exact H.
Qed.

Lemma rer_ep_in {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (fa back : list (Name * sort Name Name)) v s :
  In (v, s) (exists_part Name D fa back) <->
  In (v, s) back /\ ~ In v (map fst fa).
Proof.
  unfold exists_part. rewrite filter_In. simpl.
  rewrite Bool.negb_true_iff.
  destruct (Spec.base_term_type.mem_dec D v (ctx_names Name fa)) eqn:M.
  - pose proof (proj1 (Proofs.base_instance_read.mem_dec_in_iff D _ _) M) as Hm.
    split; [intros [_ H]; discriminate H | intros [_ H]; exfalso; exact (H Hm)].
  - pose proof (rer_mem_false D _ _ M) as Hm.
    split; [intros [H _]; split; [exact H | exact Hm] | intros [H _]; split; [exact H | reflexivity]].
Qed.

Lemma rer_ep_fix {Name : Type} (D : forall x y : Name, {x = y} + {x <> y})
  (fa : list (Name * sort Name Name)) r :
  Spec.rel_sigma_eds.dedup_keys D (exists_part Name D fa (ctx_of Name D r)) =
  exists_part Name D fa (ctx_of Name D r).
Proof.
  unfold exists_part, ctx_of, Spec.rel_sigma_eds.dedup_keys.
  apply Proofs.rel_sigma_eds.dedup_by_EF_id.
  apply Proofs.rel_sigma_eds.EF_filter_dd.
  apply Proofs.rel_sigma_eds.EF_dedup_by.
Qed.

Lemma rer_eqs_ok {Name Sym Fk Att Obj : Type}
  (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
  (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
  (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
  (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
  (sym_name : Sym -> Name) (fk_key : Name -> Name -> Fk)
  (att_key : Name -> Name -> Att) (parse : Name -> Name -> option Obj)
  (Sc : schema Name Name Name Sym Fk Att Obj)
  (ctx : list (Name * sort Name Name))
  (es : list (raw Name * raw Name)) ps :
  read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc ctx es = rd_ok ps ->
  Forall2 (fun lr p => read_eq_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc
              ctx (fst lr) (snd lr) = rd_ok p) es ps.
Proof.
  revert ps. induction es as [|[a b] es IH]; intros ps H; simpl in H.
  - injection H as <-. constructor.
  - destruct (read_eq_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc ctx a b)
      as [p|why] eqn:EqA; [| discriminate H].
    remember (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc ctx es)
      as t eqn:Es in H.
    destruct t as [rest|why']; [| discriminate H].
    injection H as <-. constructor; [exact EqA | exact (IH _ (eq_sym Es))].
Qed.

Lemma rer_eqs_set {E P R : Type} (f : R -> R -> rd E P) (eqb : P -> P -> bool)
  (Hc : forall a b, eqb a b = true -> a = b)
  (es orig : list (R * R)) ps :
  (forall lr, In lr es <-> In lr orig) ->
  Forall2 (fun lr p => f (fst lr) (snd lr) = rd_ok p) es ps ->
  (forall p, In p (Spec.rel_sigma_eds.dedup_by eqb ps) <->
     exists l r, In (l, r) orig /\ f l r = rd_ok p) /\
  (forall l r, In (l, r) orig -> exists p, f l r = rd_ok p).
Proof.
  intros Hes F. split.
  - intro p. rewrite (Proofs.rel_sigma_eds.in_dedup_by_iff_dd eqb ps p Hc). split.
    + intro Hp. destruct (rer_f2_right _ _ _ F _ Hp) as [[l r] [Hi Hf]].
      exists l, r. split; [apply Hes; exact Hi | exact Hf].
    + intros [l [r' [Hi Hf]]]. destruct (rer_f2_left _ _ _ F (l, r') (proj2 (Hes _) Hi))
        as [q [Hq Hfq]]. simpl in Hfq. rewrite Hf in Hfq. injection Hfq as <-. exact Hq.
  - intros l r Hi. destruct (rer_f2_left _ _ _ F (l, r) (proj2 (Hes _) Hi))
      as [q [_ Hfq]]. exists q. exact Hfq.
Qed.

Lemma rer_mk {Name Sym Fk Att Obj : Type}
  (D1 : forall x y : Name, {x = y} + {x <> y})
  (D3 : forall x y : Sym, {x = y} + {x <> y})
  (D4 : forall x y : Fk, {x = y} + {x <> y})
  (D5 : forall x y : Att, {x = y} + {x <> y})
  (D6 : forall x y : Obj, {x = y} + {x <> y})
  (as_ es' : list (Name * sort Name Name))
  (awh ewh : list (sch_term Name Name Sym Fk Att Obj * sch_term Name Name Sym Fk Att Obj))
  (u : bool)
  (x : Spec.rel_sigma_eds.ed Name Name Name Sym Fk Att Obj) :
  Spec.rel_sigma_eds.ed_make D1 D1 D3 D4 D5 D6 as_ es' awh ewh u
    = Spec.rel_sigma_eds.edm_ok x ->
  Spec.rel_sigma_eds.ed_as x = Spec.rel_sigma_eds.dedup_keys D1 as_ /\
  Spec.rel_sigma_eds.ed_es x = Spec.rel_sigma_eds.dedup_keys D1 es' /\
  Spec.rel_sigma_eds.ed_awh x =
    Spec.rel_sigma_eds.dedup_by (Spec.rel_sigma_eds.eq_pair_eqb D1 D1 D3 D4 D5 D6) awh /\
  Spec.rel_sigma_eds.ed_ewh x =
    Spec.rel_sigma_eds.dedup_by (Spec.rel_sigma_eds.eq_pair_eqb D1 D1 D3 D4 D5 D6) ewh /\
  Spec.rel_sigma_eds.ed_unique x = u /\ (u = true -> es' <> []).
Proof.
  unfold Spec.rel_sigma_eds.ed_make.
  destruct u, es'; intro H; try discriminate H;
    injection H as <-; cbn; repeat split; try reflexivity; intros; discriminate.
Qed.

Definition read_ed_correct_proof : read_ed_correct.
Proof.
  unfold read_ed_correct.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc e x.
  cbv zeta.
  intros NCa NCe H.
  unfold read_ed in H.
  destruct (forall_ctx Name Sym Fk Att Obj Name_eq_dec Sc e) as [fa|w1] eqn:E1;
    simpl in H; [| discriminate H].
  destruct (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc fa
              (raw_eq_dedup Name Name_eq_dec (red_awh e))) as [awh|w2] eqn:E2;
    simpl in H; [| discriminate H].
  destruct (back_ctx Name Sym Fk Att Obj Name_eq_dec Sc e) as [back|w3] eqn:E3;
    simpl in H; [| discriminate H].
  destruct (read_eqs_ctx Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc back
              (raw_eq_dedup Name Name_eq_dec (red_ewh e))) as [ewh|w4] eqn:E4;
    simpl in H; [| discriminate H].
  destruct (Spec.rel_sigma_eds.ed_make Name_eq_dec Name_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
              fa (exists_part Name Name_eq_dec fa back) awh ewh
              (red_unique e)) as [x0|] eqn:E5; [| discriminate H].
  injection H as <-.
  destruct (rer_mk _ _ _ _ _ _ _ _ _ _ _ E5)
    as (F_as & F_es & F_awh & F_ewh & F_u & F_ne).
  unfold forall_ctx in E1.
  destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e))
    as [rl1|w] eqn:Hs1; [| discriminate E1].
  injection E1 as <-.
  unfold back_ctx in E3.
  destruct (sort_vars Name Sym Fk Att Obj Name_eq_dec Sc (red_as e ++ red_es e))
    as [rl2|w] eqn:Hs2; [| discriminate E3].
  injection E3 as <-.
  pose proof (rer_sv_ok _ _ _ _ Hs1) as F1.
  pose proof (rer_sv_ok _ _ _ _ Hs2) as F2.
  set (dsort := decl_sort Name Sym Fk Att Obj Name_eq_dec Sc) in *.
  assert (HA := rer_ctx_A Name_eq_dec dsort _ _ NCa F1).
  assert (HA' := rer_ctx_A' Name_eq_dec dsort _ _ _ NCa NCe F2).
  assert (Hfa : Spec.rel_sigma_eds.dedup_keys Name_eq_dec (ctx_of Name Name_eq_dec rl1)
                = ctx_of Name Name_eq_dec rl1)
    by (unfold ctx_of; apply Proofs.rel_sigma_eds.dedup_keys_idem_dd).
  assert (Hrefl : forall p, Spec.rel_sigma_eds.eq_pair_eqb Name_eq_dec Name_eq_dec
                     Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec p p = true).
  { intro p. apply (proj2 (Proofs.rel_sigma_eds.eq_pair_eqb_correct_dd Name Name Sym Fk
      Att Obj Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec p p)).
    reflexivity. }
  assert (Hcorr : forall a b, Spec.rel_sigma_eds.eq_pair_eqb Name_eq_dec Name_eq_dec
                     Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec a b = true -> a = b).
  { intros a b Hab. exact (proj1 (Proofs.rel_sigma_eds.eq_pair_eqb_correct_dd Name Name Sym Fk
      Att Obj Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec a b) Hab). }
  pose proof (rer_eqs_set _ _ Hcorr _ _ _ (rer_dedup_pairs_in Name_eq_dec _)
                (rer_eqs_ok Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc _ _ _ E2)) as Hawh.
  pose proof (rer_eqs_set _ _ Hcorr _ _ _ (rer_dedup_pairs_in Name_eq_dec _)
                (rer_eqs_ok Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key att_key parse Sc _ _ _ E4)) as Hewh.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))
    .
  - rewrite F_as. apply Proofs.rel_sigma_eds.dedup_keys_nodup_dd.
  - rewrite F_es. apply Proofs.rel_sigma_eds.dedup_keys_nodup_dd.
  - apply (Proofs.rel_sigma_eds.NoDup_of_EF_dd _ _ Hrefl).
    rewrite F_awh. apply Proofs.rel_sigma_eds.EF_dedup_by.
  - apply (Proofs.rel_sigma_eds.NoDup_of_EF_dd _ _ Hrefl).
    rewrite F_ewh. apply Proofs.rel_sigma_eds.EF_dedup_by.
  - intros v s. rewrite F_as, Hfa. apply HA.
  - intros v s. rewrite F_es, rer_ep_fix, rer_ep_in, HA'.
    assert (Hno : ~ In v (map fst (ctx_of Name Name_eq_dec rl1)) <->
                  forall n, ~ In (v, n) (red_as e)).
    { split.
      - intros Hn n Hin. apply Hn. apply in_map_iff.
        destruct (rer_f2_left _ _ _ F1 _ Hin) as [[v0 s0] [Hi [Hk _]]].
        simpl in Hk. subst v0.
        destruct (proj2 (rer_ctx_of_keys Name_eq_dec rl1 v) (ex_intro _ s0 Hi))
          as [s1 Hs1']. exists (v, s1). split; [reflexivity | exact Hs1'].
      - intros Hn Hin. apply in_map_iff in Hin.
        destruct Hin as [[v0 s0] [Hk Hi]]. simpl in Hk. subst v0.
        destruct (proj1 (rer_ctx_of_keys Name_eq_dec rl1 v) (ex_intro _ s0 Hi))
          as [s1 Hs1'].
        destruct (rer_f2_right _ _ _ F1 _ Hs1') as [[v2 n2] [Hi2 [Hk2 _]]].
        simpl in Hk2. subst v2. exact (Hn n2 Hi2). }
    rewrite Hno. split.
    + intros [[Hex | [_ [n [Hn _]]]] Hn0].
      * split; [exact Hex | exact Hn0].
      * exfalso. exact (Hn0 n Hn).
    + intros [Hex Hn0]. split; [left; exact Hex | exact Hn0].
  - exists (ctx_of Name Name_eq_dec rl1).
    split; [apply Proofs.rel_sigma_eds.dedup_keys_nodup_dd |].
    split; [exact HA |].
    rewrite F_awh. exact Hawh.
  - exists (ctx_of Name Name_eq_dec rl2).
    split; [apply Proofs.rel_sigma_eds.dedup_keys_nodup_dd |].
    split; [exact HA' |].
    rewrite F_ewh. exact Hewh.
  - exact F_u.
  - intros Hu Hnil. rewrite F_es in Hnil.
    apply (F_ne Hu). unfold Spec.rel_sigma_eds.dedup_keys in Hnil.
    exact (Proofs.rel_sigma_eds.dedup_by_nil_dd _ _ Hnil).
  - intros v n Hin Hnone.
    destruct (rer_f2_left _ _ _ F2 _ Hin) as [[v0 s0] [_ [_ Hd]]].
    simpl in Hd. rewrite Hnone in Hd. discriminate Hd.
Qed.
