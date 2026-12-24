(* pi-inst-complete: the declare input.

   With the statement's readings pic_sort / pic_eq, the conclusion
   HOLDS on this input. declare_holds: every h valid under pic_sort /
   pic_eq is pic_eq-same as the one row. h0 (null -> c) is now the same
   as the row (null -> d), because pic_eq lets o' be declared and then
   c = d (c_d_new). h0_valid_new, h0_same_new.

   With the readings pu_sort_with / pu_eq_with over
   po_declared o0 = [], the conclusion fails: h0_valid_old and
   h0_no_row_old give the counterexample (declare_break). The text
   below describes that reading.

   Input. Typeside: types ty, ty'; ty' is external, java class C, whose
   only accepted value is o' and whose listing is [o'];
   symbols d: ty, c: ty, f: ty' -> ty; equations in context y: ty'
   c = d and f(y) = c. S = {s}. T = {t; b: t -> ty; forall x:t.
   b(x) = f(o')}. M: s |-> t. I = {e: s}.

   What happens. Delta_M(y(t)) has one generator (s,0) and one null
   ?0.b with ?0.b = f(o'). The null is fixed (not free), so pi_inst.v
   lists and declares no external value (po_declared = []), fixes
   ?0.b:= d (Y's decider: b(tt) = d holds in y(t), whose collage
   mentions o'), and keeps the one row because I's decider says
   d = f(o'). h sends ?0.b to c instead. h is valid: its equation
   c = f(o') is judged with o' declared (pu_eq_with declares the
   terms' own values). But the row and h are compared on c = d, whose
   terms hold no external value, in I's theory with nothing declared,
   where no closed term of sort ty' exists and c = d is not provable
   (a two-valued model, th0_sound). So no row is the same as h.

   Deciders. dIq and dYq answer "equal" to the one question each is
   asked, on the one collage it is asked about, and "did not decide"
   otherwise; both are proved right for every accepted js (dIq_right,
   dYq_right): with js = [] I's question is not well sorted (o' has no
   sort), with js <> [] d = f(o') is provable by substituting o' for y. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_transform Spec.base_term_type
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_sound Spec.delta_inst Spec.pi_repr
  Spec.pi_inst Spec.pi_universal Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Examples.base_schema_kit Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit Examples.pi_universal_kit.
From CqlCoq Require Import Spec.eval_trans Spec.base_decide_cong Spec.base_decide_free Spec.base_saturate_correct Spec.base_transform_check.
From CqlCoq Require Spec.pi_inst_complete.
From CqlCoq Require Proofs.base_term Proofs.base_schema_check Proofs.base_mapping_check Proofs.base_instance_check.
Import ListNotations.
Open Scope string_scope.

Definition java : list (string * string) := [("ty'", "C")].
Definition otest (c o : string) : obj_verdict :=
  if string_dec c "C" then (if string_dec o "o'" then obj_ok else obj_not_instance) else obj_no_class.
Definition oenum (c : string) : option (list string) :=
  if string_dec c "C" then Some ["o'"] else None.

Definition Tys : TS := mk_ts ["ty"; "ty'"]
  [("d", ([], "ty")); ("c", ([], "ty")); ("f", (["ty'"], "ty"))]
  [tseq [("y", "ty'")] (tcon "c") (tcon "d");
   tseq [("y", "ty'")] (tapp "f" [tvar "y"]) (tcon "c")].
Definition Ssch : SCH := mk_sch Tys ["s"] [] [] [].
Definition Tsch : SCH := mk_sch Tys ["t"] [] [("b", ("t", "ty"))]
  [seq "x" "t" (satt "b" (svar "x")) (sapp "f" [t_obj _ _ _ _ _ _ _ _ "o'" "ty'"])].
Definition Mst : MP := mk_map Ssch Tsch [("s", "t")] [] [].
Definition Ie : IP := mk_inst Ssch [("e", "s")] [] [].

Definition run (dI : DEC) (dY : DECY) : PRUN :=
  pi_inst java otest oenum sd sd sd sd sd sd sd sd sd sd sd sd dI dY 50 3 Mst Ie.
Definition show (dI : DEC) (dY : DECY) : list string :=
  match run dI dY with
  | pi_ok o => flat_map part_lines (po_parts o) ++ values_lines o
  | pi_fail w => ["STOP " ++ pstop_str w]
  end.

Set Warnings "-register-all".

(* A decidable equality on collages, so a decider can check which
   collage it was built on. *)
Section ColDec.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Definition tdec := et_term_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.
  Definition srt_dec : forall x y : Ty + En, {x = y} + {x <> y}.
  Proof. decide equality. Defined.
  Definition pdec {A B : Type} (da : forall x y : A, {x = y} + {x <> y})
    (db : forall x y : B, {x = y} + {x <> y}) : forall x y : A * B, {x = y} + {x <> y}.
  Proof. intros [a b] [a' b']. destruct (da a a') as [<-|n]; [|right; congruence].
    destruct (db b b') as [<-|n]; [left; reflexivity | right; congruence]. Defined.
  Definition ceq_dec : forall x y : col_eq V Ty En Sym Fk Att Gen Sk Obj, {x = y} + {x <> y}.
  Proof.
    intros [c1 l1 r1] [c2 l2 r2].
    destruct (list_eq_dec (pdec V_eq_dec srt_dec) c1 c2) as [<-|n]; [|right; congruence].
    destruct (tdec l1 l2) as [<-|n]; [|right; congruence].
    destruct (tdec r1 r2) as [<-|n]; [left; reflexivity|right; congruence].
  Defined.
  Definition col_dec : forall x y : collage V Ty En Sym Fk Att Gen Sk Obj, {x = y} + {x <> y}.
  Proof.
    intros [[s1 y1] e1 a1 f1 g1 k1 q1] [[s2 y2] e2 a2 f2 g2 k2 q2].
    destruct (list_eq_dec Ty_eq_dec s1 s2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec (pdec Sym_eq_dec (pdec (list_eq_dec Ty_eq_dec) Ty_eq_dec)) y1 y2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec En_eq_dec e1 e2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec (pdec Att_eq_dec (pdec En_eq_dec Ty_eq_dec)) a1 a2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec (pdec Fk_eq_dec (pdec En_eq_dec En_eq_dec)) f1 f2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec (pdec Gen_eq_dec En_eq_dec) g1 g2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec (pdec Sk_eq_dec Ty_eq_dec) k1 k2) as [<-|n]; [|right; congruence].
    destruct (list_eq_dec ceq_dec q1 q2) as [<-|n]; [left; reflexivity|right; congruence].
  Defined.
End ColDec.

Definition YC : COLY := inst_collage (@repr_pres string string string string string string unit Empty_set string Tsch tt "t").
Definition IC : COL := inst_collage Ie.
Definition ycol_dec := col_dec sd sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd.
Definition icol_dec := col_dec sd sd sd sd sd sd sd sd sd.
Abbreviation YTM := (term string string string string string unit Empty_set string).
Definition ytdec := @tdec string string string string string unit Empty_set string sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd.
Definition itdec := @tdec string string string string string string string string sd sd sd sd sd sd sd sd.
Definition yb : YTM := t_att _ _ _ _ _ _ _ _ "b" (t_gen _ _ _ _ _ _ _ _ tt).
Definition yd : YTM := t_sym _ _ _ _ _ _ _ _ "d" [].
Definition ifo : TM := t_sym _ _ _ _ _ _ _ _ "f" [t_obj _ _ _ _ _ _ _ _ "o'" "ty'"].

(* The deciders: "equal" on the one question each must answer, on the
   one collage it is asked about; "did not decide" on everything else. *)
Definition dYq : DECY := fun _ Z => built_ok (fun c l r =>
  if ycol_dec Z YC then
    match c with [] => if ytdec l yb then if ytdec r yd then d_equal else d_undecided (dr_cannot "no")
                       else d_undecided (dr_cannot "no")
    | _ => d_undecided (dr_cannot "no") end
  else d_undecided (dr_cannot "no")).
Definition dIq : DEC := fun _ Z => built_ok (fun c l r =>
  if icol_dec Z IC then
    match c with [] => if itdec l (con "d") then if itdec r ifo then d_equal else d_undecided (dr_cannot "no")
                       else d_undecided (dr_cannot "no")
    | _ => d_undecided (dr_cannot "no") end
  else d_undecided (dr_cannot "no")).

(* The run: pi_ok, one part at t, the null ?0.b fixed to d, one row,
   nothing declared. *)
Compute show dIq dYq.
(* For the record: the default auto deciders stop at "?0.b = d"
   (out of steps), so this input needs deciders that answer it. *)
Compute show dIauto dYauto.

(* ------------------------------------------------------------------ *)
(* Symbol tables: a run of copies of one external value's entry in     *)
(* front changes no lookup beyond the first copy.                      *)
(* ------------------------------------------------------------------ *)
Section Tables.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Abbreviation ENT := (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))%type.
  Definition SL := sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.
  Definition KS := kb_sort (En:=En) V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec.

  Lemma sl_cons h h' e (l : list ENT) :
    SL h ((h', e) :: l) =
    if head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec h h' then Some e else SL h l.
  Proof. reflexivity. Qed.

  Lemma sl_copies (E : ENT) (L R : list ENT) h :
    Forall (eq E) L -> SL h (E :: L ++ R) = SL h (E :: R).
  Proof.
    intro HL. destruct E as [h0 e0]. rewrite !sl_cons.
    destruct (head_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h0) eqn:Hb; [reflexivity|].
    induction HL as [|x L Hx HL IH]; [reflexivity|]. subst x.
    rewrite <- app_comm_cons, sl_cons, Hb. exact IH.
  Qed.

  Lemma ks_ext (l1 l2 : list ENT) :
    (forall h, SL h l1 = SL h l2) -> forall c t, KS l1 c t = KS l2 c t.
  Proof.
    intros Hl c t. unfold SL in Hl. revert t.
    apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
             (fun t => KS l1 c t = KS l2 c t)); unfold KS.
    - intros x. reflexivity.
    - intros f args HF. cbn [kb_sort]. rewrite Hl.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l2) as [[ss r]|]; [|reflexivity].
      match goal with |- (if ?a then _ else _) = (if ?b then _ else _) =>
        replace a with b; [reflexivity|] end.
      symmetry. revert ss. induction HF as [|u us Hu HF IH]; intros ss; [reflexivity|].
      destruct ss as [|s ss]; [reflexivity|]. cbn. rewrite Hu.
      destruct (kb_sort _ _ _ _ _ _ _ _ _ l2 c u); [|reflexivity]. rewrite IH. reflexivity.
    - intros a u Hu. cbn [kb_sort]. rewrite Hl, Hu. reflexivity.
    - intros k u Hu. cbn [kb_sort]. rewrite Hl, Hu. reflexivity.
    - intros g. cbn [kb_sort]. rewrite Hl. reflexivity.
    - intros g. cbn [kb_sort]. rewrite Hl. reflexivity.
    - intros o ty. cbn [kb_sort]. rewrite Hl. reflexivity.
  Qed.
End Tables.

(* The symbol table of Z with js declared: Z's own external values,
   then two copies of each declared value, then the rest of Z's table. *)
Lemma kb_syms_declare {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) :
  kb_syms (col_theory (pi_declare Z js)) =
  (kb_obj_entries Z
  ++ map (fun p : Obj * Ty => (h_obj Ty Sym Fk Att Gen Sk Obj (fst p) (snd p), ([], @inl Ty En (snd p))))
         (flat_map (fun p => [p; p]) js)
  ++ (kb_sym_entries Z ++ kb_fk_entries Z ++ kb_att_entries Z ++ kb_gen_entries Z ++ kb_sk_entries Z))%list.
Proof.
  destruct Z. unfold col_theory, col_to_kb, kb_syms_of, kb_obj_entries, pi_declare. simpl.
  rewrite flat_map_app, map_app, <- app_assoc. f_equal. f_equal.
  induction js as [|p js IH]; [reflexivity|]. simpl. rewrite IH. reflexivity.
Qed.

Lemma kb_tys_declare {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) :
  kb_tys (col_theory (pi_declare Z js)) = kb_tys (col_theory Z).
Proof. destruct Z. reflexivity. Qed.

Lemma kb_eqs_declare {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) e :
  In e (kb_eqs (col_theory Z)) -> In e (kb_eqs (col_theory (pi_declare Z js))).
Proof.
  destruct Z. unfold col_theory, col_to_kb, pi_declare. simpl. rewrite map_app.
  intro H. apply in_or_app. left. exact H.
Qed.

(* The one accepted external value. *)
Definition p0 : string * string := ("o'", "ty'").
Lemma accepted_p0 sorts p :
  pu_obj_accepted java otest sd sorts p = true -> p = p0.
Proof.
  destruct p as [o ty]. unfold pu_obj_accepted, otest, java. simpl.
  repeat match goal with |- context [string_dec ?a ?b] => destruct (string_dec a b) end;
  subst; try reflexivity; destruct (mem_dec sd _ sorts); simpl; discriminate.
Qed.

Lemma js_p0 (js : list (string * string)) sorts :
  (forall p, In p js -> pu_obj_accepted java otest sd sorts p = true) -> Forall (eq p0) js.
Proof.
  intro H. apply Forall_forall. intros p Hp. symmetry. exact (accepted_p0 sorts p (H p Hp)).
Qed.

Lemma dbl_p0 (js : list (string * string)) :
  Forall (eq p0) js -> forall {Sym Fk Att Gen Sk En : Type},
  Forall (eq (h_obj string Sym Fk Att Gen Sk string "o'" "ty'", (@nil (string + En), @inl string En "ty'")))
    (map (fun p : string * string => (h_obj string Sym Fk Att Gen Sk string (fst p) (snd p), (@nil (string + En), @inl string En (snd p))))
       (flat_map (fun p => [p; p]) js)).
Proof.
  intros H Sym Fk Att Gen Sk En. induction H as [|p js Hp H IH]; [constructor|].
  subst p. simpl. constructor; [reflexivity|]. constructor; [reflexivity|]. exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Sorts in I's theory and y(t)'s theory with values declared.         *)
(* ------------------------------------------------------------------ *)
Abbreviation ICTX := (list (string * (string + string))).
Definition thI (js : list (string * string)) := col_theory (pi_declare IC js).
Definition thY (js : list (string * string)) := col_theory (pi_declare YC js).
Definition sortI js c (t : TM) := sort_of sd sd sd sd sd sd sd sd sd (thI js) c t.
Definition sortY js c (t : YTM) :=
  sort_of sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) c t.
Definition provI js c (u v : TM) := provable sd sd sd sd sd sd sd sd sd (thI js) c u v.
Definition provY js c (u v : YTM) :=
  provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) c u v.

Lemma sortI_p0 js : Forall (eq p0) js -> js <> [] -> forall c t, sortI js c t = sortI [p0] c t.
Proof.
  intros HF Hne c t. destruct js as [|p js']; [congruence|]. inversion HF as [|? ? Hp HF']; subst p.
  unfold sortI, sort_of, thI. rewrite !kb_syms_declare.
  replace (kb_obj_entries IC) with (@nil (head string string string string string string string * (list (string + string) * (string + string)))) by (vm_compute; reflexivity).
  generalize (kb_sym_entries IC ++ kb_fk_entries IC ++ kb_att_entries IC ++ kb_gen_entries IC ++ kb_sk_entries IC)%list as R. intro R.
  assert (Hd := dbl_p0 js' HF' (Sym:=string) (Fk:=string) (Att:=string) (Gen:=string) (Sk:=string) (En:=string)).
  refine (ks_ext sd sd sd sd sd sd sd sd sd _ _ _ c t). intro h.
  match goal with |- SL _ _ _ _ _ _ _ _ (_ ++ map ?f _ ++ _) = _ =>
    transitivity (SL sd sd sd sd sd sd sd h (f p0 :: (f p0 :: map f (flat_map (fun p => [p; p]) js')) ++ R));
    [reflexivity|];
    transitivity (SL sd sd sd sd sd sd sd h (f p0 :: [f p0] ++ R)); [|reflexivity];
    apply eq_trans with (SL sd sd sd sd sd sd sd h (f p0 :: R));
    [apply sl_copies; constructor; [reflexivity | exact Hd]
    |symmetry; apply sl_copies; constructor; [reflexivity | constructor]] end.
Qed.

Lemma sortY_p0 js : Forall (eq p0) js -> forall c t, sortY js c t = sortY [] c t.
Proof.
  intros HF c t. unfold sortY, sort_of, thY. rewrite !kb_syms_declare.
  replace (kb_obj_entries YC) with [(h_obj string string string string unit Empty_set string "o'" "ty'", (@nil (string + string), @inl string string "ty'"))] by (vm_compute; reflexivity).
  generalize (kb_sym_entries YC ++ kb_fk_entries YC ++ kb_att_entries YC ++ kb_gen_entries YC ++ kb_sk_entries YC)%list as R. intro R.
  assert (Hd := dbl_p0 js HF (Sym:=string) (Fk:=string) (Att:=string) (Gen:=unit) (Sk:=Empty_set) (En:=string)).
  refine (ks_ext sd sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd _ _ _ c t). intro h.
  match goal with |- SL _ _ _ _ _ _ _ _ ([?E] ++ map ?f _ ++ _) = _ =>
    transitivity (SL sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd h (E :: map f (flat_map (fun p => [p; p]) js) ++ R));
    [reflexivity|];
    transitivity (SL sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd h (E :: R)); [|reflexivity];
    apply sl_copies; exact Hd end.
Qed.

(* ------------------------------------------------------------------ *)
(* With o' declared, c = d is provable (substitute o' for y).          *)
(* ------------------------------------------------------------------ *)
Definition Gy : ICTX := [("y", inl "ty'")].
Definition Gx : ICTX := [("x", inr "t")].
Definition ify : TM := t_sym _ _ _ _ _ _ _ _ "f" [var "y"].
Definition sigI : string -> TM := fun _ => t_obj _ _ _ _ _ _ _ _ "o'" "ty'".

Ltac varsort H := unfold sort_of in H; cbn in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b end;
  try discriminate H; injection H as <-.
Ltac sI HF Hne := match goal with |- sort_of _ _ _ _ _ _ _ _ _ (thI ?js) ?c ?t = ?r =>
  change (sortI js c t = r); rewrite (sortI_p0 js HF Hne); vm_compute; reflexivity end.
Ltac declI := intros x s Hin; unfold thI; rewrite kb_tys_declare;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; vm_compute; auto|]); destruct Hin.

Lemma I_steps js : Forall (eq p0) js -> js <> [] ->
  provI js [] ifo (con "c") /\ provI js [] (con "c") (con "d").
Proof.
  intros HF Hne. unfold provI.
  assert (A1 : provable sd sd sd sd sd sd sd sd sd (thI js) Gy (con "c") (con "d")).
  { apply pv_ax with (s := inl "ty"); [apply kb_eqs_declare; vm_compute; auto | declI | sI HF Hne | sI HF Hne]. }
  assert (A2 : provable sd sd sd sd sd sd sd sd sd (thI js) Gy ify (con "c")).
  { apply pv_ax with (s := inl "ty"); [apply kb_eqs_declare; vm_compute; auto | declI | sI HF Hne | sI HF Hne]. }
  assert (Hmor : ctx_morphism sd sd sd sd sd sd sd sd sd (thI js) [] Gy sigI).
  { intros x s H. varsort H. sI HF Hne. }
  split.
  - change (provable sd sd sd sd sd sd sd sd sd (thI js) [] (tm_subst sigI ify) (tm_subst sigI (con "c"))).
    apply pv_subst with (theta := Gy); [exact A2 | intros ? ? [] | exact Hmor].
  - change (provable sd sd sd sd sd sd sd sd sd (thI js) [] (tm_subst sigI (con "c")) (tm_subst sigI (con "d"))).
    apply pv_subst with (theta := Gy); [exact A1 | intros ? ? [] | exact Hmor].
Qed.

Lemma I_d_fo js : Forall (eq p0) js -> js <> [] -> provI js [] (con "d") ifo.
Proof.
  intros HF Hne. destruct (I_steps js HF Hne) as [H1 H2]. unfold provI in *.
  apply pv_symm. eapply pv_trans; [exact H1 | exact H2].
Qed.

(* The same in y(t)'s theory, where o' is in t's own equation. *)
Definition YV (x : string) : YTM := t_var _ _ _ _ _ _ _ _ x.
Definition ysym (f : string) (xs : list YTM) : YTM := t_sym _ _ _ _ _ _ _ _ f xs.
Definition yo : YTM := t_obj _ _ _ _ _ _ _ _ "o'" "ty'".
Definition ybx : YTM := t_att _ _ _ _ _ _ _ _ "b" (YV "x").
Definition sigY1 : string -> YTM := fun _ => t_gen _ _ _ _ _ _ _ _ tt.
Definition sigY2 : string -> YTM := fun _ => yo.

Ltac sY HF := match goal with |- sort_of _ _ _ _ _ _ _ _ _ (thY ?js) ?c ?t = ?r =>
  change (sortY js c t = r); rewrite (sortY_p0 js HF); vm_compute; reflexivity end.
Ltac declY := intros x s Hin; unfold thY; rewrite kb_tys_declare;
  repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; vm_compute; auto|]); destruct Hin.

Lemma Y_b_d js : Forall (eq p0) js -> provY js [] yb yd.
Proof.
  intro HF. unfold provY.
  assert (A1 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) Gy (ysym "c" []) (ysym "d" [])).
  { apply pv_ax with (s := inl "ty"); [apply kb_eqs_declare; vm_compute; auto | declY | sY HF | sY HF]. }
  assert (A2 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) Gy (ysym "f" [YV "y"]) (ysym "c" [])).
  { apply pv_ax with (s := inl "ty"); [apply kb_eqs_declare; vm_compute; auto | declY | sY HF | sY HF]. }
  assert (A3 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) Gx ybx (ysym "f" [yo])).
  { apply pv_ax with (s := inl "ty"); [apply kb_eqs_declare; vm_compute; auto | declY | sY HF | sY HF]. }
  assert (M2 : ctx_morphism sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) [] Gy sigY2).
  { intros x s H. varsort H. sY HF. }
  assert (M1 : ctx_morphism sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) [] Gx sigY1).
  { intros x s H. varsort H. sY HF. }
  assert (S1 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) []
                 (tm_subst sigY2 (ysym "c" [])) (tm_subst sigY2 (ysym "d" [])))
    by (apply pv_subst with (theta := Gy); [exact A1 | intros ? ? [] | exact M2]).
  assert (S2 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) []
                 (tm_subst sigY2 (ysym "f" [YV "y"])) (tm_subst sigY2 (ysym "c" [])))
    by (apply pv_subst with (theta := Gy); [exact A2 | intros ? ? [] | exact M2]).
  assert (S3 : provable sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd (thY js) []
                 (tm_subst sigY1 ybx) (tm_subst sigY1 (ysym "f" [yo])))
    by (apply pv_subst with (theta := Gx); [exact A3 | intros ? ? [] | exact M1]).
  simpl in S1, S2, S3.
  eapply pv_trans; [exact S3|]. eapply pv_trans; [exact S2|]. exact S1.
Qed.

(* ------------------------------------------------------------------ *)
(* With nothing declared, c = d is not provable in I: a model in bool. *)
(* c and f(_) are true, d is false; y: ty' has no closed value, so    *)
(* the two typeside equations (both in context y: ty') never fire.    *)
(* ------------------------------------------------------------------ *)
Definition th0 := col_theory IC.
Definition ev (rho : string -> bool) (t : TM) : bool :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => rho x
  | t_sym _ _ _ _ _ _ _ _ f _ => if string_dec f "d" then false else true
  | _ => false
  end.
Definition good (G : ICTX) : Prop :=
  forall x, sort_of sd sd sd sd sd sd sd sd sd th0 G (var x) <> Some (inl "ty'").

Ltac killif H := cbn in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b end;
  try discriminate H.

Lemma no_tyq G u : good G -> sort_of sd sd sd sd sd sd sd sd sd th0 G u <> Some (inl "ty'").
Proof.
  intros Hg H. destruct u as [x|f args|a w|k w|g|s|ob ty].
  - exact (Hg x H).
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
Qed.

Lemma ev_subst rho sigma t : ev rho (tm_subst sigma t) = ev (fun x => ev rho (sigma x)) t.
Proof. destruct t; reflexivity. Qed.

Lemma th0_sound G u v :
  provable sd sd sd sd sd sd sd sd sd th0 G u v -> forall rho, good G -> ev rho u = ev rho v.
Proof.
  intro H. induction H as [c t s Hd Hs|c t t' H IH|c t t' t'' H1 IH1 H2 IH2
    |c l r s Hin Hd Hl Hr|c f ts us s Hd Ha Hs1 Hs2|c a u u' s H IH Hs1 Hs2
    |c k u u' s H IH Hs1 Hs2|gamma theta t t' sigma H IH Hd Hm]; intros rho Hg.
  - reflexivity.
  - symmetry. apply IH. exact Hg.
  - rewrite (IH1 rho Hg). apply IH2. exact Hg.
  - exfalso. vm_compute in Hin.
    destruct Hin as [E|[E|[]]]; injection E as <- _ _; apply (Hg "y"); reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite !ev_subst. apply IH. intros x Hx. exact (no_tyq gamma (sigma x) Hg (Hm x _ Hx)).
Qed.

Lemma not_cd : ~ provable sd sd sd sd sd sd sd sd sd th0 [] (con "c") (con "d").
Proof.
  intro H. assert (E := th0_sound _ _ _ H (fun _ => false)).
  assert (Hg : good []) by (intros x Hx; discriminate Hx).
  specialize (E Hg). discriminate E.
Qed.

(* ------------------------------------------------------------------ *)
(* The deciders answer rightly (pu_decider_right).                     *)
(* ------------------------------------------------------------------ *)
Ltac undec := split; intro; discriminate.

Lemma dIq_right : pu_decider_right java otest sd sd sd sd sd sd sd sd sd dIq.
Proof.
  intros fuel Z q js Hb Hjs. unfold dIq in Hb. injection Hb as Hq. subst q.
  intros c l r Hok. cbv beta.
  destruct (icol_dec Z IC) as [->|_]; [|undec].
  destruct c as [|x c]; [|undec].
  destruct (itdec l (con "d")) as [->|_]; [|undec].
  destruct (itdec r ifo) as [->|_]; [|undec].
  split; [intros _|intro E; discriminate E].
  assert (HF := js_p0 js _ Hjs).
  destruct js as [|p js'].
  - exfalso. destruct Hok as [_ [s [_ Hs]]]. vm_compute in Hs. discriminate Hs.
  - exact (I_d_fo (p :: js') HF (fun E => nil_cons (eq_sym E))).
Qed.

Lemma dYq_right : pu_decider_right java otest sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd dYq.
Proof.
  intros fuel Z q js Hb Hjs. unfold dYq in Hb. injection Hb as Hq. subst q.
  intros c l r Hok. cbv beta.
  destruct (ycol_dec Z YC) as [->|_]; [|undec].
  destruct c as [|x c]; [|undec].
  destruct (ytdec l yb) as [->|_]; [|undec].
  destruct (ytdec r yd) as [->|_]; [|undec].
  split; [intros _|intro E; discriminate E].
  exact (Y_b_d js (js_p0 js _ Hjs)).
Qed.

(* ------------------------------------------------------------------ *)
(* The run, its one part, and the setting.                             *)
(* ------------------------------------------------------------------ *)
Ltac get_o := let v := eval vm_compute in (run dIq dYq) in
  match v with pi_ok ?o => exact o end.
Definition o0 : POUT := ltac:(get_o).
Ltac get_P := let v := eval vm_compute in (po_parts o0) in
  match v with [?P] => exact P end.
Definition P0 : PPART := ltac:(get_P).

Lemma enum_complete : pu_enum_complete java otest oenum.
Proof.
  intros ty c os o Hm He Ho. destruct Hm as (l1 & l2 & Hl & _).
  destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
  injection Hl as <- <- _. unfold oenum in He. simpl in He. injection He as <-.
  unfold otest in Ho. simpl in Ho. destruct (string_dec o "o'") as [->|_]; [left; reflexivity|discriminate Ho].
Qed.

Lemma setting :
  pu_setting_pi java otest oenum sd sd sd sd sd sd sd sd sd sd sd sd "v" dIq dYq 50 3 Mst Ie o0.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))));
  [ apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof string string string string string string string string java otest sd sd sd sd sd sd _)); vm_compute; reflexivity
  | apply (proj1 (Proofs.base_schema_check.sch_check_correct_proof string string string string string string string string java otest sd sd sd sd sd sd _)); vm_compute; reflexivity
  | reflexivity
  | apply (proj1 (Proofs.base_mapping_check.map_check_correct_proof string string string string string string string string string string string java otest "v" sd sd sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity
  | intros e He; simpl in He; contradiction
  | reflexivity
  | apply (proj1 (Proofs.base_instance_check.inst_check_correct_proof string string string string string string string string string string java otest sd sd sd sd sd sd sd sd _)); vm_compute; reflexivity
  | exact dIq_right
  | exact dYq_right
  | vm_compute; reflexivity ].
Qed.

Lemma P0_in : In P0 (po_parts o0).
Proof. left. reflexivity. Qed.

(* What the run holds: nothing declared, one row, sending the null
   ?0.b to d. *)
Lemma o0_declared : po_declared o0 = [].
Proof. reflexivity. Qed.
Lemma P0_rows : map (fun a => tf_sks (pe_tf a)) (pp_elems P0) = [[(inr (0, "b"), con "d")]].
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* h: Delta_M(y(t)) -> I sending the null ?0.b to c: valid, and the   *)
(* same as no row.                                                     *)
(* ------------------------------------------------------------------ *)
Definition D0 := dlo_pres (pp_delta P0).
Definition h0 : transform string string string string string string DROW YGEN string string string :=
  {| tf_src := D0; tf_dst := Ie;
     tf_gens := [(("s", 0), gen "e")];
     tf_sks := [(inr (0, "b"), con "c")] |}.

(* ---- The reading pu_sort_with / pu_eq_with. ----------------------- *)
(* Validity and sameness read with pu_sort_with / pu_eq_with over
   po_declared o0 = []. Under that reading h0 is valid and no row is
   the same as h0 (declare_break). *)
Abbreviation SRT := (pu_sort_with java otest sd sd sd sd sd sd sd sd sd Ie (po_declared o0)).
Abbreviation EQV := (pu_eq_with java otest sd sd sd sd sd sd sd sd sd Ie (po_declared o0)).

Lemma h0_valid_old : pu_tf_valid row_dec ygen_dec SRT EQV D0 Ie h0.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"). split; vm_compute; reflexivity.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "c"). split; vm_compute; reflexivity.
  - intros e He. destruct He as [<-|[]]. exists (con "c"), ifo.
    split; [split; vm_compute; reflexivity|].
    unfold pu_eq_with, pu_th_with. rewrite o0_declared.
    replace (pu_term_values java otest sd _ [con "c"; ifo]) with [p0] by (vm_compute; reflexivity).
    change (provI [p0] [] (con "c") ifo). unfold provI. apply pv_symm.
    exact (proj1 (I_steps [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E)))).
Qed.

Lemma h0_no_row_old : ~ exists a, In a (pp_elems P0) /\ pu_tf_same row_dec ygen_dec EQV D0 h0 (pe_tf a).
Proof.
  intros [a [Ha [_ Hsk]]]. destruct Ha as [<-|[]].
  assert (Hm : maps_to (inst_sks D0) (inr (0, "b")) "ty")
    by (exists [], []; split; [reflexivity | intros v []]).
  destruct (Hsk _ _ Hm) as (u1 & u2 & H1 & H2 & H3).
  vm_compute in H1, H2. injection H1 as <-. injection H2 as <-.
  unfold pu_eq_with, pu_th_with in H3. rewrite o0_declared in H3.
  replace (pu_term_values java otest sd (Spec.base_sig.sig_sorts (col_sig (inst_collage Ie))) [con "c"; con "d"]) with (@nil (string * string)) in H3 by (vm_compute; reflexivity).
  exact (not_cd H3).
Qed.

(* ---- The statement's reading pic_sort / pic_eq. ------------------- *)
(* pic_sort / pic_eq of Spec.pi_inst_complete at this input. *)
Abbreviation PSRT := (Spec.pi_inst_complete.pic_sort java otest sd sd sd sd sd sd sd sd sd Ie).
Abbreviation PEQV := (Spec.pi_inst_complete.pic_eq java otest sd sd sd sd sd sd sd sd sd Ie).

(* Provability carries over between two theories with the same types,
   the same sorts and at least the equations. *)
Scheme dcl_pv_mut := Induction for provable Sort Prop
  with dcl_pa_mut := Induction for provable_args Sort Prop.

Lemma prov_ext (th1 th2 : kb_theory string string string string string string string string string) :
  kb_tys th1 = kb_tys th2 ->
  (forall c t, sort_of sd sd sd sd sd sd sd sd sd th1 c t = sort_of sd sd sd sd sd sd sd sd sd th2 c t) ->
  (forall e, In e (kb_eqs th1) -> In e (kb_eqs th2)) ->
  forall c u v, provable sd sd sd sd sd sd sd sd sd th1 c u v ->
                provable sd sd sd sd sd sd sd sd sd th2 c u v.
Proof.
  intros Ht Hs He c u v H.
  assert (Hd : forall c, ctx_declared th1 c -> ctx_declared th2 c)
    by (intros c' Hc x s Hx; rewrite <- Ht; exact (Hc x s Hx)).
  induction H using dcl_pv_mut with
    (P0 := fun c ts us _ => provable_args sd sd sd sd sd sd sd sd sd th2 c ts us).
  - apply pv_refl with s; [apply Hd; assumption | rewrite <- Hs; assumption].
  - apply pv_symm; assumption.
  - eapply pv_trans; eassumption.
  - apply pv_ax with s; [apply He; assumption | apply Hd; assumption
                        | rewrite <- Hs; assumption | rewrite <- Hs; assumption].
  - apply pv_sym with s; [apply Hd; assumption | assumption
                         | rewrite <- Hs; assumption | rewrite <- Hs; assumption].
  - apply pv_att with s; [assumption | rewrite <- Hs; assumption | rewrite <- Hs; assumption].
  - apply pv_fk with s; [assumption | rewrite <- Hs; assumption | rewrite <- Hs; assumption].
  - apply pv_subst with theta; [assumption | apply Hd; assumption |].
    intros x s Hx. rewrite <- Hs. apply c0. rewrite Hs. exact Hx.
  - apply pa_nil.
  - apply pa_cons; assumption.
Qed.

Definition decl_eq {V Ty En Sym Fk Att Gen Sk Obj : Type} (p : Obj * Ty)
  : kb_eq V Ty En Sym Fk Att Gen Sk Obj :=
  col_eq_to_kb (Build_col_eq [] (t_obj _ _ _ _ _ _ _ _ (fst p) (snd p)) (t_obj _ _ _ _ _ _ _ _ (fst p) (snd p))).

Lemma kb_eqs_declare_app {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty)) :
  kb_eqs (col_theory (pi_declare Z js)) = List.app (kb_eqs (col_theory Z)) (map decl_eq js).
Proof.
  destruct Z. unfold col_theory, col_to_kb, pi_declare. simpl. rewrite map_app, map_map. reflexivity.
Qed.

(* With any nonempty list of copies of p0 declared, I's theory proves
   what it proves with [p0] declared, and the other way round. *)
Lemma provI_p0 js : Forall (eq p0) js -> js <> [] ->
  forall c u v, provI js c u v <-> provI [p0] c u v.
Proof.
  intros HF Hne.
  assert (HS : forall c t, sortI js c t = sortI [p0] c t) by exact (sortI_p0 js HF Hne).
  assert (HT : forall l, kb_tys (thI l) = kb_tys (col_theory IC)) by (intro l; apply kb_tys_declare).
  intros c u v. unfold provI. split; apply prov_ext.
  - rewrite !HT. reflexivity.
  - exact HS.
  - intros e. unfold thI. rewrite !kb_eqs_declare_app. intro H. apply in_app_or in H. apply in_or_app.
    destruct H as [H|H]; [left; exact H|right]. apply in_map_iff in H. destruct H as (p & <- & Hp).
    rewrite Forall_forall in HF. rewrite <- (HF p Hp). left. reflexivity.
  - rewrite !HT. reflexivity.
  - intros c' t. symmetry. exact (HS c' t).
  - intros e. unfold thI. rewrite !kb_eqs_declare_app. intro H. apply in_app_or in H. apply in_or_app.
    destruct H as [H|H]; [left; exact H|right]. destruct H as [<-|[]].
    destruct js as [|q js']; [congruence|]. inversion HF; subst q. left. reflexivity.
Qed.

Definition isorts0 := Spec.base_sig.sig_sorts (col_sig (inst_collage Ie)).

Lemma tv_p0 (ts : list TM) : Forall (eq p0) (pu_term_values java otest sd isorts0 ts).
Proof.
  apply Forall_forall. intros p Hp. unfold pu_term_values in Hp. apply filter_In in Hp.
  symmetry. exact (accepted_p0 _ p (proj2 Hp)).
Qed.

Definition jt (js : list (string * string)) (ts : list TM) :=
  List.app js (pu_term_values java otest sd isorts0 ts).

(* pu_th_with at Ie with an all-p0 list: plain I when nothing is
   declared, I with that list declared otherwise. *)
Lemma th_with_cases (js : list (string * string)) (ts : list TM) :
  Forall (eq p0) js ->
  (jt js ts = [] /\ pu_th_with java otest sd Ie js ts = col_theory IC) \/
  (Forall (eq p0) (jt js ts) /\ jt js ts <> [] /\
   pu_th_with java otest sd Ie js ts = thI (jt js ts)).
Proof.
  intro HF. unfold pu_th_with, thI. fold isorts0. fold (jt js ts).
  assert (HF2 : Forall (eq p0) (jt js ts))
    by (apply Forall_app; split; [exact HF | apply tv_p0]).
  revert HF2. unfold pi_dec_collage.
  destruct (jt js ts) as [|q l] eqn:E; intro HF2.
  - left. split; reflexivity.
  - right. split; [exact HF2|]. split; [discriminate|reflexivity].
Qed.

(* pic_eq at this input, when the two terms hold o' between them: it is
   provability with [p0] declared. *)
Lemma pic_eq_to_p0 u v :
  pu_term_values java otest sd isorts0 [u; v] <> [] ->
  PEQV u v -> provI [p0] [] u v.
Proof.
  intros Hv (js & Hjs & H). assert (HF := js_p0 js _ Hjs).
  unfold pu_eq_with in H. destruct (th_with_cases js [u; v] HF) as [[Ee _]|(HF' & Hne & E)].
  - exfalso. apply Hv. unfold jt in Ee. destruct js; [exact Ee | discriminate Ee].
  - rewrite E in H. exact (proj1 (provI_p0 _ HF' Hne [] u v) H).
Qed.

Lemma p0_to_pic_eq u v : provI [p0] [] u v -> PEQV u v.
Proof.
  intro H. exists [p0]. split; [intros p [<-|[]]; vm_compute; reflexivity|].
  unfold pu_eq_with.
  destruct (th_with_cases [p0] [u; v] (Forall_cons _ eq_refl (Forall_nil _)))
    as [[Ee _]|(HF' & Hne & E)]; [discriminate Ee|]. rewrite E.
  exact (proj2 (provI_p0 _ HF' Hne [] u v) H).
Qed.

(* The statement's two readings at h0: h0 is valid and the same as
   the one row (c = d with o' declared). *)
Lemma h0_valid_new : pu_tf_valid row_dec ygen_dec PSRT PEQV D0 Ie h0.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros g en Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (gen "e"). split; vm_compute; reflexivity.
  - intros s ty Hm. destruct Hm as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _. exists (con "c"). split; vm_compute; reflexivity.
  - intros e He. destruct He as [<-|[]]. exists (con "c"), ifo.
    split; [split; vm_compute; reflexivity|]. apply p0_to_pic_eq. unfold provI. apply pv_symm.
    exact (proj1 (I_steps [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E)))).
Qed.

Lemma c_d_new : PEQV (con "c") (con "d").
Proof.
  apply p0_to_pic_eq.
  exact (proj2 (I_steps [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E)))).
Qed.

(* The only term of entity sort s, in I with nothing or with o'
   declared, is the generator e. *)
Ltac crush H :=
  cbn -[string_dec] in H;
  repeat (match type of H with
          | context [string_dec ?a ?b] => destruct (string_dec a b)
          | context [match ?x with _ => _ end] => destruct x
          end; subst; try discriminate H; cbn -[string_dec] in H);
  try discriminate H.

Lemma sort_s_th (th : kb_theory string string string string string string string string string) u :
  (th = col_theory IC \/ th = thI [p0]) ->
  sort_of sd sd sd sd sd sd sd sd sd th [] u = Some (inr "s") -> u = gen "e".
Proof.
  intros Hth H. destruct Hth as [->| ->];
  destruct u as [x|f args|a w|k w|g|s|ob ty];
  unfold sort_of in H; try (vm_compute in H; discriminate H);
  try (unfold thI in H; vm_compute in H; discriminate H);
  crush H; try reflexivity.
Qed.

Lemma pic_sort_s u : PSRT u = Some (inr "s") -> u = gen "e".
Proof.
  unfold Spec.pi_inst_complete.pic_sort, pu_sort_with. intro H.
  destruct (th_with_cases [] [u] (Forall_nil _)) as [[_ E]|(HF & Hne & E)]; rewrite E in H.
  - exact (sort_s_th _ u (or_introl eq_refl) H).
  - change (sortI (([] ++ pu_term_values java otest sd isorts0 [u])%list) [] u = Some (inr "s")) in H.
    rewrite (sortI_p0 _ HF Hne) in H. exact (sort_s_th _ u (or_intror eq_refl) H).
Qed.

(* ---- The statement holds on this input. -------------------------- *)
Ltac get_a := let v := eval vm_compute in (pp_elems P0) in
  match v with [?a] => exact a end.
Definition a0 : PELEM := ltac:(get_a).
Lemma a0_only : pp_elems P0 = [a0].
Proof. reflexivity. Qed.
Lemma parts_only : po_parts o0 = [P0].
Proof. reflexivity. Qed.

Ltac get_e := let v := eval vm_compute in (inst_eqs D0) in
  match v with [?e] => exact e end.
Definition e0 := ltac:(get_e).
Lemma D0_eqs : inst_eqs D0 = [e0].
Proof. reflexivity. Qed.

Lemma declare_holds :
  forall (P : PPART) (h : transform string string string string string string DROW YGEN string string string),
    In P (po_parts o0) ->
    pu_tf_valid row_dec ygen_dec PSRT PEQV (dlo_pres (pp_delta P)) Ie h ->
    exists a, In a (pp_elems P) /\
      pu_tf_same row_dec ygen_dec PEQV (dlo_pres (pp_delta P)) h (pe_tf a).
Proof.
  intros P h HP Hv. rewrite parts_only in HP. destruct HP as [<-|[]].
  change (dlo_pres (pp_delta P0)) with D0 in *.
  destruct Hv as (Hsrc & _ & Hg & Hs & He).
  exists a0. split; [rewrite a0_only; left; reflexivity|]. split.
  - intros g en Hm.
    assert (Hm' := Hm). destruct Hm' as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _.
    destruct (Hg _ _ Hm) as (u & Hu & Hsu). apply pic_sort_s in Hsu. subst u.
    exists (gen "e"), (gen "e"). split; [exact Hu|]. split; [vm_compute; reflexivity|].
    exists []. split; [intros p []|]. unfold pu_eq_with.
    eapply pv_refl; [intros ? ? [] | vm_compute; reflexivity].
  - intros s ty Hm.
    assert (Hm' := Hm). destruct Hm' as (l1 & l2 & Hl & _).
    destruct l1 as [|x l1]; [|destruct l1; discriminate Hl].
    injection Hl as <- <- _.
    destruct (Hs _ _ Hm) as (u & Hu & _).
    exists u, (con "d"). split; [exact Hu|]. split; [vm_compute; reflexivity|].
    destruct (He e0) as (l & r & [Hl Hr] & Hlr).
    { rewrite Hsrc, D0_eqs. left. reflexivity. }
    unfold tfc_trans in Hl, Hr. cbn -[tf_sk_img] in Hl, Hr.
    rewrite Hu in Hl. injection Hl as <-. injection Hr as <-.
    apply p0_to_pic_eq. apply pic_eq_to_p0 in Hlr.
    + unfold provI in *. eapply pv_trans; [exact Hlr|].
      apply pv_symm. exact (I_d_fo [p0] (Forall_cons _ eq_refl (Forall_nil _)) (fun E => nil_cons (eq_sym E))).
    + unfold pu_term_values. cbn [flat_map]. rewrite filter_app.
      replace (filter _ (Spec.base_collage.term_objs ifo ++ [])) with [p0] by (vm_compute; reflexivity).
      intro E. destruct (filter _ _); discriminate E.
Qed.

(* The statement does not break here: declare_break does not apply
   (h0 is the same as the row). *)
Lemma h0_same_new : pu_tf_same row_dec ygen_dec PEQV D0 h0 (pe_tf a0).
Proof.
  destruct (declare_holds P0 h0 (or_introl eq_refl) h0_valid_new) as (a & Ha & H).
  rewrite a0_only in Ha. destruct Ha as [<-|[]]. exact H.
Qed.

Print Assumptions dIq_right.
Print Assumptions dYq_right.
Print Assumptions setting.
Print Assumptions h0_valid_old.
Print Assumptions h0_no_row_old.
Print Assumptions h0_valid_new.
Print Assumptions declare_holds.
