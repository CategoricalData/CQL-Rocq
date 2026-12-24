(* dlt-h-ax-ts, proof. PROVED: dlt_h_AX_ts_all_proof.

   Plan used: kit_subst_ax (an equation of the theory under closed
   substitutions); symbol-table lookups (SymLk, ColLk); sort transfer of a
   lifted typeside term between two collages with the same signature
   (ks_transfer); reading a lifted typeside term in the model (dm_read);
   Core (the equation read in the model, via kit_subst_ax); final assembly
   with dpo_DO (inst_sch D = map_src M) and the setting's typeside equality. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Proofs.base_term Proofs.delta_pres_obs_eqs Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_sound Spec.base_decide_cong Spec.base_collage.
From CqlCoq Require Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_mapping
  Spec.base_sig Spec.base_saturate Spec.base_saturate_correct Spec.base_talg Spec.delta_inst
  Spec.pi_inst Spec.pi_repr Spec.pi_universal Spec.delta_pres_decider_faithful
  Spec.dpf_l_transfer Spec.dlt_model Spec.dlt_h_ax_ts.
Import ListNotations.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* A term with no attribute, foreign key, generator or labelled null: the
   shape of a lifted typeside term (base_collage.col_ts_lift). *)

(* The derivation used by every example: an equation of a theory, in a
   declared context, whose two sides have one sort s, substituted by
   closed terms of the right sorts, is provable. Same proof as
   Examples/dlt_h_ax_ts_kit.v. *)
Lemma kit_subst_ax {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (c : list (V * (Ty + En))) (l r : term V Ty Sym Fk Att Gen Sk Obj)
    (s : Ty + En) (sigma : V -> term V Ty Sym Fk Att Gen Sk Obj) :
  In (c, l, r) (kb_eqs th) ->
  ctx_declared th c ->
  sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec th c l = Some s ->
  sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec th c r = Some s ->
  (forall x s', Spec.base_decide_cong.ctx_lookup V Ty En V_eq_dec x c = Some s' ->
     sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec En_eq_dec th [] (sigma x) = Some s') ->
  provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec th []
    (tm_subst sigma l) (tm_subst sigma r).
Proof.
  intros Hin Hdc Hl Hr Hsig.
  apply pv_subst with (theta := c).
  - apply pv_ax with (s := s); assumption.
  - intros ? ? [].
  - intros x s' Hx. apply Hsig. exact Hx.
Qed.

Print Assumptions kit_subst_ax.

(* ------------------------------------------------------------------ *)
(* Symbol table lookups.                                               *)
(* ------------------------------------------------------------------ *)
Section SymLk.
  Context {Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation entry := (hd * (list (Ty + En) * (Ty + En)))%type.
  Local Abbreviation slk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heq := (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma slk_app (h : hd) (l1 l2 : list entry) :
    slk h (l1 ++ l2) = match slk h l1 with Some e => Some e | None => slk h l2 end.
  Proof.
    induction l1 as [|[h1 e1] l1 IH]; cbn; [reflexivity|].
    destruct (heq h h1); [reflexivity|exact IH].
  Qed.

  Lemma slk_nosym (f : Sym) (l : list entry) :
    (forall h e, In (h, e) l -> match h with h_sym _ => False | _ => True end) ->
    slk (h_sym f) l = None.
  Proof.
    induction l as [|[h1 e1] l IH]; intros H; cbn; [reflexivity|].
    destruct h1 as [g|g|g|g|g|g o].
    1: { exfalso. exact (H _ _ (or_introl eq_refl)). }
    all: cbn; apply IH; intros h e Hin; exact (H h e (or_intror Hin)).
  Qed.

  Lemma slk_objs (L : list (Obj * Ty)) (o : Obj) (ty : Ty) :
    In (o, ty) L ->
    slk (h_obj o ty)
      (map (fun p : Obj * Ty => (h_obj (fst p) (snd p), (@nil (Ty + En), inl (snd p)))) L)
    = Some (@nil (Ty + En), inl ty).
  Proof.
    induction L as [|[o1 t1] L IH]; intros H; [destruct H|].
    cbn [map fst snd sym_lookup head_eqb].
    destruct (Tyd ty t1) as [->|n1].
    - destruct (Objd o o1) as [->|n2]; [reflexivity|].
      apply IH. destruct H as [H|H]; [|exact H].
      injection H as H1. exfalso. exact (n2 (eq_sym H1)).
    - apply IH. destruct H as [H|H]; [|exact H].
      injection H as H1 H2. exfalso. exact (n1 (eq_sym H2)).
  Qed.

  (* The entries of the typeside symbols: the lookup of h_sym f. *)
  Lemma slk_syms (L : list (Sym * (list Ty * Ty))) (f : Sym) :
    slk (h_sym f)
      (map (fun p : Sym * (list Ty * Ty) =>
              (h_sym (fst p), (map inl (fst (snd p)), @inl Ty En (snd (snd p))))) L)
    = match find (fun p => if Symd f (fst p) then true else false) L with
      | Some p => Some (map inl (fst (snd p)), @inl Ty En (snd (snd p)))
      | None => None
      end.
  Proof.
    induction L as [|[g q] L IH]; [reflexivity|].
    cbn [map fst snd sym_lookup head_eqb find].
    destruct (Symd f g); [reflexivity|exact IH].
  Qed.
End SymLk.

(* ------------------------------------------------------------------ *)
(* The sort of a term, unfolded at a symbol.                           *)
(* ------------------------------------------------------------------ *)
Section KS.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable Endd : forall x y : En,  {x = y} + {x <> y}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ks := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Abbreviation slk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Fixpoint aok (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))))
      (c : dp_ctx V Ty En) (ts : list tm) (ss : list (Ty + En)) : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match ks syms c u with
        | Some s' => srt_eqb Tyd Endd s s' && aok syms c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma ksort_sym syms c f args :
    ks syms c (t_sym f args) =
    match slk (h_sym f) syms with
    | Some (ss, r) => if aok syms c args ss then Some r else None
    | None => None
    end.
  Proof.
    cbn [kb_sort].
    destruct (slk (h_sym f) syms) as [[ss r]|]; [|reflexivity].
    match goal with
    | |- (if ?A then _ else _) = (if ?B then _ else _) =>
        assert (HAB : A = B); [|rewrite HAB; reflexivity]
    end.
    revert ss. induction args as [|u args IH]; intros ss.
    - destruct ss; reflexivity.
    - destruct ss as [|s ss]; [reflexivity|].
      cbn [aok].
      destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Endd syms c u); [|reflexivity].
      cbn. f_equal. apply IH.
  Qed.

  Lemma aok_some syms c args ss :
    aok syms c args ss = true -> List.Forall (fun u => ks syms c u <> None) args.
  Proof.
    revert ss. induction args as [|u args IH]; intros ss H; [constructor|].
    destruct ss as [|s ss]; [discriminate|].
    cbn [aok] in H.
    destruct (ks syms c u) as [s'|] eqn:E; [|discriminate].
    apply andb_prop in H as [_ H].
    constructor; [rewrite E; discriminate|exact (IH _ H)].
  Qed.

  Lemma aok_len syms c args ss :
    aok syms c args ss = true -> List.length args = List.length ss.
  Proof.
    revert ss. induction args as [|u args IH]; intros ss H.
    - destruct ss; [reflexivity|discriminate].
    - destruct ss as [|s ss]; [discriminate|].
      cbn [aok] in H.
      destruct (ks syms c u) as [s'|]; [|discriminate].
      apply andb_prop in H as [_ H]. cbn. f_equal. exact (IH _ H).
  Qed.
End KS.

(* ------------------------------------------------------------------ *)
(* Transfer of the sort of a lifted typeside term between two theories *)
(* ------------------------------------------------------------------ *)
Section Transfer.
  Context {V Ty Sym Obj : Type}.
  Context {En Fk Att Gen Sk : Type} {En' Fk' Att' Gen' Sk' : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Endd : forall x y : En,  {x = y} + {x <> y}.
  Variable Fkd'  : forall x y : Fk',  {x = y} + {x <> y}.
  Variable Attd' : forall x y : Att', {x = y} + {x <> y}.
  Variable Gend' : forall x y : Gen', {x = y} + {x <> y}.
  Variable Skd'  : forall x y : Sk',  {x = y} + {x <> y}.
  Variable Endd' : forall x y : En',  {x = y} + {x <> y}.
  Variable syms1 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))).
  Variable syms2 : list (head Ty Sym Fk' Att' Gen' Sk' Obj * (list (Ty + En') * (Ty + En'))).
  Variable c1 : dp_ctx V Ty En.
  Variable c2 : dp_ctx V Ty En'.
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fkd' Attd' Gend' Skd' Objd Endd').
  Local Abbreviation slk1 := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation slk2 := (sym_lookup Ty En' Sym Fk' Att' Gen' Sk' Obj Tyd Symd Fkd' Attd' Gend' Skd' Objd).

  Variable Hc : forall x s,
    ctx_lookup V Ty En Vd x c1 = Some s ->
    exists ty, s = inl ty /\ ctx_lookup V Ty En' Vd x c2 = Some (inl ty).
  Variable Hs : forall f ss r,
    slk1 (h_sym f) syms1 = Some (ss, r) ->
    exists tys rty, ss = map inl tys /\ r = inl rty /\
      slk2 (h_sym f) syms2 = Some (map inl tys, inl rty).

  Let lift1 (t : Spec.base_typeside.ts_term V Ty Sym Obj) : term V Ty Sym Fk Att Gen Sk Obj := col_ts_lift t.
  Let lift2 (t : Spec.base_typeside.ts_term V Ty Sym Obj) : term V Ty Sym Fk' Att' Gen' Sk' Obj := col_ts_lift t.

  Definition HoT (t : Spec.base_typeside.ts_term V Ty Sym Obj) : Prop :=
    forall o ty, In (o, ty) (term_objs (lift1 t)) ->
      slk1 (h_obj o ty) syms1 = Some (@nil (Ty + En), inl ty) /\
      slk2 (h_obj o ty) syms2 = Some (@nil (Ty + En'), inl ty).

  Definition TrP (t : Spec.base_typeside.ts_term V Ty Sym Obj) : Prop :=
    forall s, ks1 syms1 c1 (lift1 t) = Some s ->
      exists ty, s = inl ty /\ ks2 syms2 c2 (lift2 t) = Some (inl ty).

  Lemma aok_transfer (args : list (Spec.base_typeside.ts_term V Ty Sym Obj)) (tys : list Ty) :
    List.Forall TrP args ->
    aok Vd Tyd Symd Fkd Attd Gend Skd Objd Endd syms1 c1 (map lift1 args) (map inl tys) = true ->
    aok Vd Tyd Symd Fkd' Attd' Gend' Skd' Objd Endd' syms2 c2 (map lift2 args) (map inl tys) = true.
  Proof.
    revert tys. induction args as [|u args IH]; intros tys HF H.
    - destruct tys; [reflexivity|discriminate].
    - destruct tys as [|ty0 tys]; [discriminate|].
      inversion HF as [|? ? Hu HF']; subst.
      cbn [map aok] in H |- *.
      destruct (ks1 syms1 c1 (lift1 u)) as [s'|] eqn:E1; [|discriminate].
      apply andb_prop in H as [H1 H2].
      destruct (Hu s' E1) as (a & -> & E2).
      cbn [srt_eqb] in H1.
      destruct (Tyd ty0 a) as [->|]; [|discriminate].
      rewrite E2.
      cbn [srt_eqb]. destruct (Tyd a a) as [_|n]; [|exfalso; apply n; reflexivity].
      cbn. exact (IH tys HF' H2).
  Qed.

  Lemma ks_transfer (t : Spec.base_typeside.ts_term V Ty Sym Obj) : HoT t -> TrP t.
  Proof.
    revert t.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
              (fun t => HoT t -> TrP t) _ _ _ _ _ _ _).
    - intros x _ sx H. unfold lift1, lift2 in *. cbn [col_ts_lift kb_sort] in H |- *.
      destruct (Hc _ _ H) as (ty & -> & H2). exists ty. split; [reflexivity|exact H2].
    - intros f args IH Ho sx H.
      unfold lift1, lift2 in *.
      cbn [col_ts_lift] in H |- *.
      rewrite ksort_sym in H. rewrite ksort_sym.
      destruct (slk1 (h_sym f) syms1) as [[ss r]|] eqn:E1; [|discriminate].
      destruct (Hs _ _ _ E1) as (tys & rty & -> & -> & E2).
      rewrite E2.
      destruct (aok Vd Tyd Symd Fkd Attd Gend Skd Objd Endd syms1 c1 (map col_ts_lift args)
                  (map inl tys)) eqn:Ea; [|discriminate].
      assert (Ha : aok Vd Tyd Symd Fkd' Attd' Gend' Skd' Objd Endd' syms2 c2
                  (map col_ts_lift args) (map inl tys) = true).
      { apply (aok_transfer args tys); [|exact Ea].
        apply Forall_forall. intros u Hu. rewrite Forall_forall in IH.
        apply (IH u Hu). intros o ty' Hin. apply Ho. cbn [term_objs].
        apply in_flat_map. exists (col_ts_lift u). split; [apply in_map; exact Hu|exact Hin]. }
      rewrite Ha. assert (Hr : inl rty = sx) by congruence. subst. exists rty. split; reflexivity.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros g; destruct g.
    - intros s; destruct s.
    - intros o ty0 Ho sx H. unfold lift1, lift2 in *.
      cbn [col_ts_lift kb_sort] in H |- *.
      destruct (Ho o ty0 (or_introl eq_refl)) as [E1 E2].
      rewrite E1 in H. rewrite E2.
      assert (Hr : inl ty0 = sx) by congruence. subst. exists ty0. split; reflexivity.
  Qed.
End Transfer.

(* ------------------------------------------------------------------ *)
(* Reading a lifted typeside term.                                     *)
(* ------------------------------------------------------------------ *)
Section Read.
  Context {V Ty Sym Obj En Fk Att Gen Sk FkD AttD GenD SkD : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Endd : forall x y : En,  {x = y} + {x <> y}.
  Local Abbreviation tmD := (term V Ty Sym FkD AttD GenD SkD Obj).
  Local Abbreviation tsT := (Spec.base_typeside.ts_term V Ty Sym Obj).
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.
  Variable E : V -> (nat + tmD)%type.
  Variable sigma : V -> tmD.
  Local Abbreviation interp := (Spec.dlt_model.dm_interp FK GE SKV AT E).
  Local Abbreviation ks := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd Endd).

  Lemma tm_subst_sym (f : Sym) (args : list tmD) :
    tm_subst sigma (t_sym f args) = t_sym f (map (tm_subst sigma) args).
  Proof.
    cbn [tm_subst]. f_equal.
  Qed.

  Local Abbreviation tmS := (term V Ty Sym Fk Att Gen Sk Obj).

  Fixpoint igo (ts : list tmS) : option (list tmD) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match interp u, igo us with
        | Some (inr a), Some r => Some (a :: r)
        | _, _ => None
        end
    end.

  Lemma interp_sym_eq (f : Sym) (ts : list tmS) :
    interp (t_sym f ts) =
    match igo ts with Some r => Some (inr (t_sym f r)) | None => None end.
  Proof. reflexivity. Qed.

  Lemma igo_lift (args : list tsT) (r : tsT -> tmD) :
    List.Forall (fun u => interp (col_ts_lift u : tmS) = Some (inr (r u))) args ->
    igo (map (fun u => (col_ts_lift u : tmS)) args) = Some (map r args).
  Proof.
    induction args as [|u args IH]; intros HF; [reflexivity|].
    inversion HF as [|? ? Hu HF']; subst.
    cbn [map igo]. rewrite Hu, (IH HF'). reflexivity.
  Qed.

  Local Abbreviation slk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Variable syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))).
  Variable c : dp_ctx V Ty En.

  Variable HE : forall x ty,
    ctx_lookup V Ty En Vd x c = Some (inl ty) -> E x = inr (sigma x).
  Variable Hsy : forall f ss r,
    slk (h_sym f) syms = Some (ss, r) -> exists tys rty, ss = map inl tys /\ r = inl rty.

  Lemma aok_inl (args : list tmS) (tys : list Ty) :
    aok Vd Tyd Symd Fkd Attd Gend Skd Objd Endd syms c args (map inl tys) = true ->
    List.Forall2 (fun u ty => ks syms c u = Some (inl ty)) args tys.
  Proof.
    revert tys. induction args as [|u args IH]; intros tys H.
    - destruct tys; [constructor|discriminate].
    - destruct tys as [|ty0 tys]; [discriminate|].
      cbn [map aok] in H.
      destruct (ks syms c u) as [s'|] eqn:E1; [|discriminate].
      apply andb_prop in H as [H1 H2].
      destruct s' as [a|b]; [|discriminate].
      cbn [srt_eqb] in H1.
      destruct (Tyd ty0 a) as [->|]; [|discriminate].
      constructor; [exact E1|exact (IH _ H2)].
  Qed.

  Lemma forall2_forall (args : list tsT) (tys : list Ty) (r : tsT -> tmD) :
    List.Forall2 (fun u ty => interp (col_ts_lift u : tmS) = Some (inr (r u))) args tys ->
    List.Forall (fun u => interp (col_ts_lift u : tmS) = Some (inr (r u))) args.
  Proof.
    intros H. induction H; constructor; assumption.
  Qed.

  Lemma dm_read (t : tsT) (ty : Ty) :
    ks syms c (col_ts_lift t : tmS) = Some (inl ty) ->
    interp (col_ts_lift t : tmS) = Some (inr (tm_subst sigma (col_ts_lift t : tmD))).
  Proof.
    revert t ty.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
              (fun t => forall ty, ks syms c (col_ts_lift t : tmS) = Some (inl ty) ->
                 interp (col_ts_lift t : tmS) = Some (inr (tm_subst sigma (col_ts_lift t : tmD))))
              _ _ _ _ _ _ _).
    - intros x ty H. cbn [col_ts_lift kb_sort] in H |- *.
      cbn [Spec.dlt_model.dm_interp tm_subst].
      rewrite (HE _ _ H). reflexivity.
    - intros f args IH ty H.
      cbn [col_ts_lift] in H |- *.
      rewrite ksort_sym in H.
      destruct (slk (h_sym f) syms) as [[ss r0]|] eqn:E1; [|discriminate].
      destruct (Hsy _ _ _ E1) as (tys & rty & -> & ->).
      destruct (aok Vd Tyd Symd Fkd Attd Gend Skd Objd Endd syms c
                  (map col_ts_lift args) (map inl tys)) eqn:Ea; [|discriminate].
      rewrite interp_sym_eq. rewrite tm_subst_sym.
      assert (Hmap : forall l : list tsT,
                map (tm_subst sigma) (map (fun u => (col_ts_lift u : tmD)) l)
                = map (fun u => tm_subst sigma (col_ts_lift u : tmD)) l).
      { intros l. rewrite map_map. reflexivity. }
      rewrite Hmap.
      assert (Hi : igo (map col_ts_lift args : list tmS)
                   = Some (map (fun u : tsT => tm_subst sigma (col_ts_lift u : tmD)) args)).
      { refine (igo_lift args (fun u => tm_subst sigma (col_ts_lift u : tmD)) _).
        apply (forall2_forall args tys).
        pose proof (aok_inl _ _ Ea) as HF.
        assert (HF2 : List.Forall2 (fun u ty => ks syms c (col_ts_lift u : tmS) = Some (inl ty)) args tys).
        { clear -HF. remember (map col_ts_lift args) as L. revert args HeqL.
          induction HF; intros [|a args] HL; try discriminate; [constructor|].
          cbn in HL. injection HL as H1 H2. constructor; [rewrite <- H1; assumption|exact (IHHF _ H2)]. }
        rewrite List.Forall_forall in IH.
        clear - HF2 IH. revert IH.
        induction HF2; intros IH; constructor.
        * eapply IH; [left; reflexivity|eassumption].
        * apply IHHF2. intros u Hu ty' Hk. eapply IH; [right; exact Hu|exact Hk]. }
      rewrite Hi. reflexivity.
    - intros a; destruct a.
    - intros a; destruct a.
    - intros g; destruct g.
    - intros s; destruct s.
    - intros o ty0 ty H. cbn [col_ts_lift Spec.dlt_model.dm_interp tm_subst]. reflexivity.
  Qed.

End Read.

(* ------------------------------------------------------------------ *)
(* Lookups in the symbol table of a collage.                           *)
(* ------------------------------------------------------------------ *)
Section ColLk.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Local Abbreviation slk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.

  Lemma kbs_sym (f : Sym) :
    slk (h_sym f) (kb_syms_of C) =
    match find (fun p => if Symd f (fst p) then true else false)
               (Spec.base_sig.sig_syms (col_sig C)) with
    | Some p => Some (map inl (fst (snd p)), @inl Ty En (snd (snd p)))
    | None => None
    end.
  Proof.
    unfold kb_syms_of. rewrite slk_app.
    rewrite (slk_nosym Tyd Symd Fkd Attd Gend Skd Objd f (kb_obj_entries C)).
    2: { intros h e Hin. unfold kb_obj_entries in Hin. rewrite in_map_iff in Hin.
         destruct Hin as (q & Hq & _). injection Hq as H1 H2. subst. exact I. }
    rewrite slk_app. unfold kb_sym_entries. rewrite slk_syms.
    destruct (find _ _) as [p|]; [reflexivity|].
    apply slk_nosym. intros h e Hin.
    rewrite !in_app_iff in Hin.
    unfold kb_fk_entries, kb_att_entries, kb_gen_entries, kb_sk_entries in Hin.
    rewrite !in_map_iff in Hin.
    destruct Hin as [(q & Hq & _)|[(q & Hq & _)|[(q & Hq & _)|(q & Hq & _)]]];
      (injection Hq as H1 H2; subst; exact I).
  Qed.

  Lemma kbs_obj (e : col_eq V Ty En Sym Fk Att Gen Sk Obj) (o : Obj) (ty : Ty) :
    In e (col_eqs C) ->
    In (o, ty) (term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e)) ->
    slk (h_obj o ty) (kb_syms_of C) = Some (@nil (Ty + En), @inl Ty En ty).
  Proof.
    intros He Ho. unfold kb_syms_of. rewrite slk_app.
    unfold kb_obj_entries. rewrite slk_objs; [reflexivity|].
    apply in_flat_map. exists e. split; assumption.
  Qed.
End ColLk.

Lemma ctx_ts_lookup {V Ty En En' : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (x : V) (c : Spec.base_typeside.ts_ctx V Ty) (s : Ty + En) :
  ctx_lookup V Ty En Vd x (ts_ctx_to_col c : dp_ctx V Ty En) = Some s ->
  exists ty, s = inl ty /\
    ctx_lookup V Ty En' Vd x (ts_ctx_to_col c : dp_ctx V Ty En') = Some (inl ty).
Proof.
  unfold ts_ctx_to_col. induction c as [|[y ty] c IH]; cbn; intros H; [discriminate|].
  destruct (Vd x y) as [e|n].
  - injection H as <-. exists ty. split; reflexivity.
  - exact (IH H).
Qed.

Lemma ctx_ts_declared {V Ty En En' Sym Fk Att Gen Sk Obj Fk' Att' Gen' Sk' : Type}
    (C1 : collage V Ty En Sym Fk Att Gen Sk Obj)
    (C2 : collage V Ty En' Sym Fk' Att' Gen' Sk' Obj)
    (Hsig : col_sig C1 = col_sig C2) (c : Spec.base_typeside.ts_ctx V Ty) :
  ctx_declared (Spec.base_saturate_correct.col_theory C1) (ts_ctx_to_col c) ->
  ctx_declared (Spec.base_saturate_correct.col_theory C2) (ts_ctx_to_col c).
Proof.
  intros H x s Hin.
  unfold ts_ctx_to_col in Hin. apply in_map_iff in Hin.
  destruct Hin as (p & Hp & Hpin). injection Hp as H1 H2. subst x s.
  assert (Hin1 : In (fst p, @inl Ty En (snd p)) (ts_ctx_to_col c)).
  { unfold ts_ctx_to_col. apply in_map_iff. exists p. split; [reflexivity|exact Hpin]. }
  specialize (H _ _ Hin1).
  cbn [Spec.base_saturate_correct.col_theory col_to_kb kb_tys] in H |- *.
  unfold kb_tys_of in H |- *.
  apply in_app_iff in H.
  destruct H as [H|H]; [|apply in_map_iff in H; destruct H as (q & Hq & _); discriminate].
  apply in_map_iff in H. destruct H as (q & Hq & Hqin). injection Hq as Hq. subst q.
  apply in_app_iff. left. apply in_map_iff. exists (snd p). split; [reflexivity|].
  rewrite <- Hsig. exact Hqin.
Qed.

Lemma tobj_lift {V Ty Sym Obj Fk Att Gen Sk Fk' Att' Gen' Sk' : Type}
    (t : Spec.base_typeside.ts_term V Ty Sym Obj) :
  term_objs (col_ts_lift t : term V Ty Sym Fk Att Gen Sk Obj)
  = term_objs (col_ts_lift t : term V Ty Sym Fk' Att' Gen' Sk' Obj).
Proof.
  revert t.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
            (fun t => term_objs (col_ts_lift t : term V Ty Sym Fk Att Gen Sk Obj)
                    = term_objs (col_ts_lift t : term V Ty Sym Fk' Att' Gen' Sk' Obj))
            _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros f args IH. cbn [col_ts_lift term_objs].
    induction IH as [|u args Hu IH IH']; [reflexivity|].
    cbn [map flat_map]. rewrite Hu. f_equal. exact IH'.
  - intros a; destruct a.
  - intros a; destruct a.
  - intros g; destruct g.
  - intros s; destruct s.
  - intros o ty. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The core: a typeside equation read in the model.                    *)
(* ------------------------------------------------------------------ *)
Section Core.
  Context {V Ty Sym Obj En1 Fk1 Att1 Gen1 Sk1 En2 Fk2 Att2 Gen2 Sk2 : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable Fkd1  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Attd1 : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gend1 : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Skd1  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Endd1 : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fkd2  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Attd2 : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend2 : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Skd2  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Endd2 : forall x y : En2,  {x = y} + {x <> y}.
  Variable C1 : collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj.
  Variable C2 : collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj.
  Variable te : Spec.base_typeside.ts_eq V Ty Sym Obj.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation th1 := (Spec.base_saturate_correct.col_theory C1).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory C2).
  Local Abbreviation ctx1 := (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx te) : dp_ctx V Ty En2).
  Local Abbreviation ctx2 := (ts_ctx_to_col (Spec.base_typeside.ts_eq_ctx te) : dp_ctx V Ty En1).
  Variable FK : Fk2 -> nat -> option nat.
  Variable GE : Gen2 -> option nat.
  Variable SKV : Sk2 -> option (nat + tm1).
  Variable AT : Att2 -> nat -> tm1.
  Variable E : V -> (nat + tm1)%type.
  Variable Hsig : col_sig C1 = col_sig C2.
  Variable H1 : In (ts_eq_to_col te : col_eq V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj) (col_eqs C1).
  Variable H2 : In (ts_eq_to_col te : col_eq V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj) (col_eqs C2).
  Variable Hgood : forall x ty,
    ctx_lookup V Ty En2 Vd x ctx1 = Some (inl ty) ->
    exists a, E x = inr a /\
      sort_of Vd Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd Endd1 th2 [] a = Some (inl ty).

  Lemma core (srt : Ty + En2) :
    ctx_declared th1 ctx1 ->
    sort_of Vd Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd Endd2 th1 ctx1
      (col_ts_lift (Spec.base_typeside.ts_eq_lhs te)) = Some srt ->
    sort_of Vd Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd Endd2 th1 ctx1
      (col_ts_lift (Spec.base_typeside.ts_eq_rhs te)) = Some srt ->
    exists a b,
      Spec.dlt_model.dm_interp FK GE SKV AT E
        (col_ts_lift (Spec.base_typeside.ts_eq_lhs te) : tm2) = Some (inr a) /\
      Spec.dlt_model.dm_interp FK GE SKV AT E
        (col_ts_lift (Spec.base_typeside.ts_eq_rhs te) : tm2) = Some (inr b) /\
      provable Vd Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd Endd1 th2 [] a b.
  Proof.
    intros Hd Hl Hr.
    assert (Hs : forall f ss r,
      sym_lookup Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd
        (h_sym f) (kb_syms_of C1) = Some (ss, r) ->
      exists tys rty, ss = map inl tys /\ r = inl rty /\
        sym_lookup Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd
          (h_sym f) (kb_syms_of C2) = Some (map inl tys, inl rty)).
    { intros f ss r. rewrite kbs_sym. rewrite kbs_sym. rewrite <- Hsig.
      destruct (find (fun p => if Symd f (fst p) then true else false)
                  (Spec.base_sig.sig_syms (col_sig C1))) as [p|]; [|discriminate].
      intros H. injection H as <- <-.
      exists (fst (snd p)), (snd (snd p)). repeat split. }
    assert (HcX : forall x s,
      ctx_lookup V Ty En2 Vd x ctx1 = Some s ->
      exists ty, s = inl ty /\ ctx_lookup V Ty En1 Vd x ctx2 = Some (inl ty)).
    { intros x s H. exact (ctx_ts_lookup Vd x _ s H). }
    assert (side : forall t srt0,
      (t = Spec.base_typeside.ts_eq_lhs te \/ t = Spec.base_typeside.ts_eq_rhs te) ->
      kb_sort Vd Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd Endd2 (kb_syms_of C1) ctx1
        (col_ts_lift t) = Some srt0 ->
      exists ty, srt0 = inl ty /\
        kb_sort Vd Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd Endd1 (kb_syms_of C2) ctx2
          (col_ts_lift t) = Some (inl ty)).
    { intros t srt0 Ht Hk.
      refine (ks_transfer Vd Tyd Symd Objd Fkd2 Attd2 Gend2 Skd2 Endd2 Fkd1 Attd1 Gend1 Skd1 Endd1
                (kb_syms_of C1) (kb_syms_of C2) ctx1 ctx2 HcX Hs t _ srt0 Hk).
      unfold HoT. intros o ty Hin. split.
      - apply (kbs_obj Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd C1 _ o ty H1).
        rewrite in_app_iff. destruct Ht as [-> | ->]; [left|right]; exact Hin.
      - rewrite (tobj_lift (Fk' := Fk1) (Att' := Att1) (Gen' := Gen1) (Sk' := Sk1)) in Hin.
        apply (kbs_obj Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd C2 _ o ty H2).
        rewrite in_app_iff. destruct Ht as [-> | ->]; [left|right]; exact Hin. }
    destruct (side _ _ (or_introl eq_refl) Hl) as (tyl & -> & Hl2).
    destruct (side _ _ (or_intror eq_refl) Hr) as (tyr & Etr & Hr2).
    assert (Etl : tyr = tyl) by congruence. subst tyr.
    set (sigma := fun x => match E x with inr a => a | inl _ => (t_var x : tm1) end).
    assert (HEr : forall x ty, ctx_lookup V Ty En2 Vd x ctx1 = Some (inl ty) ->
                  E x = inr (sigma x)).
    { intros x ty H. destruct (Hgood x ty H) as (a & Ea & _).
      unfold sigma. rewrite Ea. reflexivity. }
    assert (Hsy : forall f ss r,
      sym_lookup Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj Tyd Symd Fkd2 Attd2 Gend2 Skd2 Objd
        (h_sym f) (kb_syms_of C1) = Some (ss, r) ->
      exists tys rty, ss = map inl tys /\ r = inl rty).
    { intros f ss r H. destruct (Hs _ _ _ H) as (tys & rty & E1 & E2 & _).
      exists tys, rty. split; assumption. }
    refine (ex_intro _ (tm_subst sigma (col_ts_lift (Spec.base_typeside.ts_eq_lhs te) : tm1))
             (ex_intro _ (tm_subst sigma (col_ts_lift (Spec.base_typeside.ts_eq_rhs te) : tm1))
               (conj _ (conj _ _)))).
    - exact (dm_read Vd Tyd Symd Objd Fkd2 Attd2 Gend2 Skd2 Endd2 FK GE SKV AT E sigma
               (kb_syms_of C1) ctx1 HEr Hsy _ _ Hl).
    - exact (dm_read Vd Tyd Symd Objd Fkd2 Attd2 Gend2 Skd2 Endd2 FK GE SKV AT E sigma
               (kb_syms_of C1) ctx1 HEr Hsy _ _ Hr).
    - eapply (kit_subst_ax Vd Tyd Symd Fkd1 Attd1 Gend1 Skd1 Objd Endd1 th2 ctx2 _ _ (inl tyl) sigma).
      + cbn [Spec.base_saturate_correct.col_theory col_to_kb kb_eqs].
        apply in_map_iff. exists (ts_eq_to_col te). split; [reflexivity|exact H2].
      + exact (ctx_ts_declared C1 C2 Hsig _ Hd).
      + exact Hl2.
      + exact Hr2.
      + intros x s' Hx. destruct (ctx_ts_lookup (En' := En2) Vd x _ s' Hx) as (ty' & -> & Hx2).
        destruct (Hgood x ty' Hx2) as (a & Ea & Sa).
        unfold sigma. rewrite Ea. exact Sa.
  Qed.
End Core.

(* ------------------------------------------------------------------ *)
(* Facts on the collages of the run.                                    *)
(* ------------------------------------------------------------------ *)
Lemma decl_sig {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) :
  col_sig (Spec.pi_inst.pi_declare C js) = col_sig C.
Proof. reflexivity. Qed.

Lemma dec_sig {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) :
  col_sig (Spec.pi_inst.pi_dec_collage I js) = col_sig (inst_collage I).
Proof. destruct js; reflexivity. Qed.

Lemma decl_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty))
    (e : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
  In e (col_eqs C) -> In e (col_eqs (Spec.pi_inst.pi_declare C js)).
Proof. intros H. cbn [Spec.pi_inst.pi_declare col_eqs]. apply in_app_iff. left. exact H. Qed.

Lemma dec_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty))
    (e : col_eq V Ty En Sym Fk Att Gen Sk Obj) :
  In e (col_eqs (inst_collage I)) -> In e (col_eqs (Spec.pi_inst.pi_dec_collage I js)).
Proof. destruct js as [|j js]; [exact (fun H => H)|]. apply decl_in. Qed.

Lemma inst_ts_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (te : Spec.base_typeside.ts_eq V Ty Sym Obj) :
  In te (Spec.base_typeside.ts_eqs (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I))) ->
  In (ts_eq_to_col te : col_eq V Ty En Sym Fk Att Gen Sk Obj) (col_eqs (inst_collage I)).
Proof.
  intros H. cbn [inst_collage col_eqs sch_collage]. apply in_app_iff. left.
  apply in_app_iff. right. apply in_map_iff. exists te. split; [reflexivity|exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* The theorem.                                                         *)
(* ------------------------------------------------------------------ *)
Theorem dlt_h_AX_ts_all_proof : Spec.dlt_h_ax_ts.dlt_h_AX_ts_all.
Proof.
  unfold Spec.dlt_h_ax_ts.dlt_h_AX_ts_all, Spec.dlt_model.dlt_all.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec fk_var dY fuel M t YT YA DO.
  unfold Spec.dlt_h_ax_ts.dlt_h_AX_ts.
  intros g s g' s' Hrun e srt He.
  destruct Hrun as (Hset & HdY & Hq & Ht1 & Ht2).
  destruct Hset as (HsS & HsT & Hts & Hmw & Hrt & Hta & HD).
  apply in_map_iff in He. destruct He as (te & <- & Hte).
  destruct (Proofs.delta_pres_obs_eqs.dpo_DO
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Obj_eq_dec M YT YA DO HD) as (Hsch & _).
  unfold Spec.dlt_model.dlt_ax_ok.
  intros Hdecl Hl Hr E Hgood.
  unfold Spec.dlt_model.dlt_relT, Spec.dlt_model.dm_relT.
  refine (match core V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                En1_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                Spec.base_talg.empty_set_eq_dec En2_eq_dec _ _ te
                (Spec.dlt_model.dlt_FK Fk2_eq_dec YT)
                (Spec.dlt_model.dlt_GE Fk2_eq_dec YT)
                (Spec.dlt_model.dlt_SKV) (Spec.dlt_model.dlt_AT) E _ _ _ _ srt Hdecl Hl Hr
          with ex_intro _ a (ex_intro _ b (conj Ia (conj Ib Pab))) =>
            ex_intro _ (inr a) (ex_intro _ (inr b) (conj Ia (conj Ib Pab))) end).
  - rewrite decl_sig, dec_sig.
    unfold Spec.dpf_l_transfer.dlt_Yc, Spec.dpf_l_transfer.dlt_D.
    change (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M))
            = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts
                (Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DO)))).
    rewrite Hsch, Hts. reflexivity.
  - apply decl_in. unfold Spec.dpf_l_transfer.dlt_Yc.
    apply inst_ts_in. exact Hte.
  - apply dec_in. apply inst_ts_in. unfold Spec.dpf_l_transfer.dlt_D.
    rewrite Hsch, Hts. exact Hte.
  - intros x ty Hlk.
    pose proof (Hgood x (inl ty) Hlk) as Hv.
    unfold Spec.dlt_model.dlt_valid in Hv.
    destruct (E x) as [n|a]; [contradiction|].
    exists a. split; [reflexivity|exact Hv].
Qed.

Print Assumptions dlt_h_AX_ts_all_proof.
