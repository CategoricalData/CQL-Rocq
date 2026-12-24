(* Piece pi-universal-nodup, the att case of part E of step s03:
   Lemma R, as pure evaluation facts. The J side of the att case: M's term u for an attribute,
   evaluated in J at row x0 (delta_att_y), read back as a term of J
   (delta_reprT), evaluates under h (pu_eval) to what u evaluates to at
   the row a of Pi (pfs_eval), given the same for the path arguments of
   the attributes (s03R_eval, hypothesis HPATH). s03R_path gives HPATH
   from the row of x0 and one foreign key step (hypothesis HSTEP). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_fk_sound Spec.delta_inst
  Spec.base_saturate Spec.base_talg Spec.base_schema Spec.pi_inst
  Proofs.pi_universal.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

Section S03R.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y}.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
                 (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable x0 : nat.
  Variable x : V.
  Variable a : En2 * nat.

  Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation PFS u :=
    (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x a u).
  Local Abbreviation PUE t :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
       o h t).
  Local Abbreviation DAX p :=
    (Spec.delta_inst.delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2_eq_dec JT p x0).
  Local Abbreviation DAY u :=
    (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2_eq_dec Att2_eq_dec SkJ_eq_dec JA JT u x0).
  Local Abbreviation DRT y :=
    (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT y).

  Lemma s03R_att_value y b v :
    Spec.base_talg.talg_att_value Att2_eq_dec SkJ_eq_dec JA y b = Some v ->
    v = @Spec.base_term.t_sk _ _ _ _ _ _ _ _ (inr (y, b)).
  Proof.
    unfold Spec.base_talg.talg_att_value.
    destruct (Spec.base_talg.talg_gen_mem _ _ _ _) ; [|discriminate].
    intros E. injection E as <-. reflexivity.
  Qed.

  (* QT: the terms the induction visits (for the caller: well sorted);
     QP: the path arguments of their attributes. *)
  Variable QT QP : stm -> Prop.
  Hypothesis HQatt : forall b arg,
    QT (@Spec.base_term.t_att _ _ _ _ _ _ _ _ b arg) -> QP arg.
  Hypothesis HQsym : forall f args,
    QT (@Spec.base_term.t_sym _ _ _ _ _ _ _ _ f args) -> Forall QT args.

  Hypothesis HPATH : forall (p : stm) y b, QP p ->
    DAX p = Spec.delta_inst.dl_ok y ->
    PFS p = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b) ->
    exists ry, Spec.base_saturate.sat_repr JT y = Some ry
      /\ PUE ry = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b).

  Lemma s03R_eval (u : stm) : QT u -> forall ret t1 w,
    DAY u = Spec.delta_inst.dl_ok ret ->
    DRT ret = Spec.delta_inst.dl_ok t1 ->
    PFS u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w) ->
    PUE t1 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w).
  Proof.
    induction u as [v|f args IH|b arg IH|k arg IH|g|s|c ty]
      using Proofs.pi_universal.pu_term_ind; intros HQ ret t1 w H1 H2 H3.
    - discriminate H1.
    - pose proof (HQsym f args HQ) as HF. clear HQ.
      cbn [Spec.delta_inst.delta_att_y] in H1.
      unfold Spec.delta_inst.dl_bind in H1.
      match type of H1 with
      | match ?G with _ => _ end = _ => destruct G as [rets|e] eqn:EG1; [|discriminate H1]
      end.
      injection H1 as <-.
      cbn [Spec.delta_inst.delta_reprT] in H2. unfold Spec.delta_inst.dl_bind in H2.
      match type of H2 with
      | match ?G with _ => _ end = _ => destruct G as [ts|e] eqn:EG2; [|discriminate H2]
      end.
      injection H2 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H3.
      match type of H3 with
      | match ?G with _ => _ end = _ => destruct G as [ws|e] eqn:EG3; [|discriminate H3]
      end.
      injection H3 as <-.
      cbn [Spec.pi_universal.pu_eval].
      enough (EG4 : (fix go (l : list (Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj))
                     : Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj
                         (list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
                     match l with
                     | [] => Spec.pi_universal.pu_ok []
                     | u :: us =>
                         match PUE u with
                         | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
                         | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) =>
                             Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value u)
                         | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm u') =>
                             match go us with
                             | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
                             | Spec.pi_universal.pu_ok us' => Spec.pi_universal.pu_ok (u' :: us')
                             end
                         end
                     end) ts = Spec.pi_universal.pu_ok ws).
      { rewrite EG4. reflexivity. }
      induction IH as [|u l Hu Hl IHl] in rets, ts, ws, EG1, EG2, EG3, HF |- *.
      + cbn in EG1. injection EG1 as <-. cbn in EG2. injection EG2 as <-.
        cbn in EG3. injection EG3 as <-. reflexivity.
      + cbn in EG1. unfold Spec.delta_inst.dl_bind in EG1.
        destruct (DAY u) as [ru|e] eqn:Eu; [|discriminate EG1].
        match type of EG1 with
        | match ?G with _ => _ end = _ => destruct G as [rs|e] eqn:EG1'; [|discriminate EG1]
        end.
        injection EG1 as <-.
        cbn in EG2. unfold Spec.delta_inst.dl_bind in EG2.
        destruct (DRT ru) as [tu|e] eqn:Etu; [|discriminate EG2].
        match type of EG2 with
        | match ?G with _ => _ end = _ => destruct G as [ts'|e] eqn:EG2'; [|discriminate EG2]
        end.
        injection EG2 as <-.
        cbn in EG3.
        destruct (PFS u) as [[rw|wu]|e] eqn:Ewu; [discriminate EG3| |discriminate EG3].
        match type of EG3 with
        | match ?G with _ => _ end = _ => destruct G as [ws'|e] eqn:EG3'; [|discriminate EG3]
        end.
        injection EG3 as <-.
        cbn. inversion HF as [|? ? HFu HFl]; subst.
        rewrite (Hu HFu ru tu wu ltac:(first [exact Eu|reflexivity])
                   ltac:(first [exact Etu|reflexivity]) ltac:(first [exact Ewu|reflexivity])).
        rewrite (IHl rs ltac:(first [exact EG1'|reflexivity])
                   ts' ltac:(first [exact EG2'|reflexivity])
                   ws' ltac:(first [exact EG3'|reflexivity]) HFl).
        reflexivity.
    - cbn [Spec.delta_inst.delta_att_y] in H1.
      unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H1.
      destruct (DAX arg) as [y|e] eqn:Ey; [|discriminate H1].
      destruct (Spec.base_talg.talg_att_value Att2_eq_dec SkJ_eq_dec JA y b) as [v|]
        eqn:Ev; [|discriminate H1].
      injection H1 as <-.
      rewrite (s03R_att_value y b v Ev) in H2.
      cbn [Spec.delta_inst.delta_reprT] in H2.
      unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H2.
      destruct (Spec.base_saturate.sat_repr JT y) as [ry|] eqn:Ery; [|discriminate H2].
      injection H2 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H3.
      destruct (PFS arg) as [[r0|wa]|e] eqn:Ea; [|discriminate H3|discriminate H3].
      destruct (HPATH arg y r0 (HQatt b arg HQ) Ey Ea) as (ry' & Ery' & Eu).
      rewrite Ery in Ery'. injection Ery' as <-.
      cbn [Spec.pi_universal.pu_eval]. rewrite Eu.
      destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0 (Spec.pi_inst.po_atts o)) as [l|];
        [|discriminate H3].
      destruct (Spec.base_saturate.key_lookup Att2_eq_dec b l) as [w'|];
        [|discriminate H3].
      injection H3 as <-. reflexivity.
    - discriminate H1.
    - destruct g.
    - destruct s.
    - cbn [Spec.delta_inst.delta_att_y] in H1. injection H1 as <-.
      cbn [Spec.delta_inst.delta_reprT] in H2. injection H2 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H3. injection H3 as <-.
      reflexivity.
  Qed.

End S03R.

Section S03Path.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y}.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
                 (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable x0 : nat.
  Variable x : V.
  Variable a : En2 * nat.

  Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation PFS u :=
    (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x a u).
  Local Abbreviation PUE t :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
       o h t).
  Local Abbreviation DAX p :=
    (Spec.delta_inst.delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2_eq_dec JT p x0).

  (* The path argument p of an attribute: Q p holds of it and of its
     subterms (for the caller: p is well sorted). *)
  Variable Q : stm -> Prop.
  Hypothesis HQfk : forall k arg, Q (@Spec.base_term.t_fk _ _ _ _ _ _ _ _ k arg) -> Q arg.
  Hypothesis HBASE : exists r0, Spec.base_saturate.sat_repr JT x0 = Some r0
      /\ PUE r0 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a).
  (* One foreign key step, J side: the representative of the row the
     tables give for k evaluates like t_fk k of the old representative. *)
  Hypothesis HSTEP : forall k (arg : stm) y y' ry b',
    Q (@Spec.base_term.t_fk _ _ _ _ _ _ _ _ k arg) ->
    DAX arg = Spec.delta_inst.dl_ok y ->
    Spec.base_saturate.sat_fk Fk2_eq_dec JT k y = Some y' ->
    Spec.base_saturate.sat_repr JT y = Some ry ->
    PUE (@Spec.base_term.t_fk _ _ _ _ _ _ _ _ k ry) = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b') ->
    exists ry', Spec.base_saturate.sat_repr JT y' = Some ry'
      /\ PUE ry' = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b').

  Lemma s03R_path (p : stm) : Q p -> forall y b,
    DAX p = Spec.delta_inst.dl_ok y ->
    PFS p = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b) ->
    exists ry, Spec.base_saturate.sat_repr JT y = Some ry
      /\ PUE ry = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b).
  Proof.
    induction p as [v|f args IH|c arg IH|k arg IH|g|s|c ty]
      using Proofs.pi_universal.pu_term_ind; intros HQ y b H1 H2.
    - cbn [Spec.delta_inst.delta_att_x] in H1. injection H1 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H2.
      destruct (V_eq_dec v x) as [_|_]; [|discriminate H2].
      injection H2 as <-. exact HBASE.
    - discriminate H1.
    - discriminate H1.
    - cbn [Spec.delta_inst.delta_att_x] in H1.
      unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H1.
      destruct (DAX arg) as [y0|e] eqn:Ey0; [|discriminate H1].
      destruct (Spec.base_saturate.sat_fk Fk2_eq_dec JT k y0) as [y1|] eqn:Ey1;
        [|discriminate H1].
      injection H1 as <-.
      cbn [Spec.pi_fk_sound.pfs_eval] in H2.
      destruct (PFS arg) as [[r0|wa]|e] eqn:Ea; [|discriminate H2|discriminate H2].
      destruct (IH (HQfk k arg HQ) y0 r0 ltac:(first [exact Ey0|reflexivity])
                 ltac:(first [exact Ea|reflexivity])) as (ry & Ery & Eu).
      apply (HSTEP k arg y0 y1 ry b HQ Ey0 Ey1 Ery).
      cbn [Spec.pi_universal.pu_eval]. rewrite Eu.
      destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0 (Spec.pi_inst.po_fks o)) as [l|];
        [|discriminate H2].
      destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k l) as [r'|];
        [|discriminate H2].
      injection H2 as <-. reflexivity.
    - destruct g.
    - destruct s.
    - discriminate H1.
  Qed.

End S03Path.

Print Assumptions s03R_eval.
Print Assumptions s03R_path.
