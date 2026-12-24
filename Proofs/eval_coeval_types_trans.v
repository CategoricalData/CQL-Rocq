(* Proofs for piece eval-coeval-types-trans. Statement: Spec/eval_coeval_types_trans.v
  . Proves coeval_types_trans_repr_proof: coeval_types_trans_repr.
   Uses the object half, Proofs.eval_coeval_types (coeval_types_repr_proof). *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_typeside Spec.base_term_type
  Spec.rel_query Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_coeval_types
  Spec.eval_coeval_trans Spec.eval_inst Spec.eval_trans Spec.base_talg_simplify.
From CqlCoq Require Import Spec.eval_coeval_types_trans.
From CqlCoq Require Import Proofs.eval_coeval_types.

(* ------------------------------------------------------------------ *)
(* Terms over one null: the renaming of their nulls.                   *)
(* ------------------------------------------------------------------ *)

Section TyHelpers.
  Context {V Ty Sym Obj : Type}.

  (* ce_term_map on a list of terms (the body of ce_term_map's t_sym case). *)
  Fixpoint cl {Fk Att Gen Sk Fk' Att' Gen' Sk' : Type}
      (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
      (l : list (term V Ty Sym Fk Att Gen Sk Obj))
      : list (term V Ty Sym Fk' Att' Gen' Sk' Obj) :=
    match l with
    | [] => []
    | u :: l' => Spec.eval_coeval_pres.ce_term_map ff fa fg fs u
                 :: cl ff fa fg fs l'
    end.

  Lemma ce_sym_def {Fk Att Gen Sk Fk' Att' Gen' Sk' : Type}
      (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
      (f : Sym) (args : list (term V Ty Sym Fk Att Gen Sk Obj)) :
    Spec.eval_coeval_pres.ce_term_map ff fa fg fs
      (@t_sym V Ty Sym Fk Att Gen Sk Obj f args)
    = @t_sym V Ty Sym Fk' Att' Gen' Sk' Obj f (cl ff fa fg fs args).
  Proof.
    cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
    induction args as [|u l IH]; cbn [cl].
    - reflexivity.
    - cbn. f_equal. exact IH.
  Qed.

  (* The empty renaming: nothing to rename on an empty type. *)
  Definition E0 {X : Type} (e : Empty_set) : X := match e with end.

  (* Fusion of two renamings on the terms of ty_term, the nulls read at
     g and then renamed by f: the t_sym step. *)
  Lemma nat_sym (A B Fk' Att' Gen' : Type) (g : unit -> A) (f : A -> B)
      (s : Sym) (args : list (ty_term V Ty Sym Obj))
      (H : cl (@E0 Fk') (@E0 Att') (@E0 Gen') f
              (cl (@E0 Empty_set) (@E0 Empty_set) (@E0 Empty_set) g args)
         = cl (@E0 Fk') (@E0 Att') (@E0 Gen') (fun x => f (g x)) args) :
    Spec.eval_coeval_pres.ce_term_map (@E0 Fk') (@E0 Att') (@E0 Gen') f
      (Spec.eval_coeval_pres.ce_term_map (@E0 Empty_set) (@E0 Empty_set)
         (@E0 Empty_set) g (@t_sym V Ty Sym Empty_set Empty_set Empty_set unit Obj s args))
    = Spec.eval_coeval_pres.ce_term_map (@E0 Fk') (@E0 Att') (@E0 Gen') (fun x => f (g x))
        (@t_sym V Ty Sym Empty_set Empty_set Empty_set unit Obj s args).
  Proof.
    rewrite ce_sym_def, ce_sym_def, ce_sym_def. f_equal. exact H.
  Qed.

  (* Naturality of renaming on ty_term. The list of arguments of a t_sym
     is handled by a fix inside the t_sym case (nested structural
     recursion), so that the recursive call is on a subterm of u. *)
  Fixpoint nat_t (A B Fk' Att' Gen' : Type) (g : unit -> A) (f : A -> B)
      (u : ty_term V Ty Sym Obj) {struct u} :
    Spec.eval_coeval_pres.ce_term_map (@E0 Fk') (@E0 Att') (@E0 Gen') f
      (Spec.eval_coeval_pres.ce_term_map (@E0 Empty_set) (@E0 Empty_set)
         (@E0 Empty_set) g u)
    = Spec.eval_coeval_pres.ce_term_map (@E0 Fk') (@E0 Att') (@E0 Gen')
        (fun x => f (g x)) u :=
    match u with
    | @t_var _ _ _ _ _ _ _ _ x => eq_refl
    | @t_obj _ _ _ _ _ _ _ _ o ty => eq_refl
    | @t_sym _ _ _ _ _ _ _ _ s args =>
        nat_sym A B Fk' Att' Gen' g f s args
          ((fix go (l : list (ty_term V Ty Sym Obj)) {struct l} :
              cl (@E0 Fk') (@E0 Att') (@E0 Gen') f
                 (cl (@E0 Empty_set) (@E0 Empty_set) (@E0 Empty_set) g l)
              = cl (@E0 Fk') (@E0 Att') (@E0 Gen') (fun x => f (g x)) l :=
              match l with
              | [] => eq_refl
              | w :: l' => f_equal2 cons (nat_t A B Fk' Att' Gen' g f w) (go l')
              end) args)
    | @t_sk _ _ _ _ _ _ _ _ _ => eq_refl
    | @t_att _ _ _ _ _ _ _ _ a _ => match a with end
    | @t_fk _ _ _ _ _ _ _ _ k _ => match k with end
    | @t_gen _ _ _ _ _ _ _ _ x => match x with end
    end.

End TyHelpers.

(* ------------------------------------------------------------------ *)
(* Reading a term over one null in the target algebra (ev_intoY).      *)
(* ------------------------------------------------------------------ *)

Section EvPart.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj : Type}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}.

  Definition ev_into T A (t : term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) :=
    Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen2 Sk2 Obj
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec T A t.

  Lemma ev_sk_case T A (s : Sk2)
      (HA : Spec.base_talg.talg_sk_value Att2_eq_dec Sk2_eq_dec A s
            = Some (@t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk2 Att2) Obj (inl s))) :
    ev_into T A (@t_sk V Ty Sym Fk2 Att2 Gen2 Sk2 Obj s)
    = Spec.eval_inst.ev_ok (@t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk2 Att2) Obj (inl s)).
  Proof.
    unfold ev_into. cbn [Spec.eval_inst.ev_intoY]. rewrite HA. reflexivity.
  Qed.

End EvPart.

Section EvPart2.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj : Type}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj.
  Variable A : talg V Ty Sym Sk2 Att2 Obj.

  Local Abbreviation intoY := (Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
      Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec T A).

  Fixpoint ev_list (ts : list (term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj))
    : Spec.eval_inst.eval_run V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen2 Sk2 Obj
        (list (talg_term V Ty Sym Sk2 Att2 Obj)) :=
    match ts with
    | [] => Spec.eval_inst.ev_ok []
    | u :: us => Spec.eval_inst.ev_bind (intoY u) (fun u' =>
                   Spec.eval_inst.ev_bind (ev_list us) (fun us' =>
                     Spec.eval_inst.ev_ok (u' :: us')))
    end.

  Lemma ev_into_sym (f : Sym) (args : list (term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj)) :
    intoY (@t_sym V Ty Sym Fk2 Att2 Gen2 Sk2 Obj f args)
    = Spec.eval_inst.ev_bind (ev_list args) (fun a => Spec.eval_inst.ev_ok
        (@t_sym V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk2 Att2) Obj f a)).
  Proof.
    reflexivity.
  Qed.

  Definition ZE {X : Type} : Empty_set -> X := fun e => match e with end.

  Variable s : Sk2.
  Variable HA : Spec.base_talg.talg_sk_value Att2_eq_dec Sk2_eq_dec A s
            = Some (@t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk2 Att2) Obj (inl s)).

  Lemma into_sym_step (f : Sym) (args : list (ty_term V Ty Sym Obj))
    (H : ev_list (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Fk2) (Att':=Att2) (Gen':=Gen2)
                   ZE ZE ZE (fun _ : unit => s) args)
         = Spec.eval_inst.ev_ok (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Empty_set) (Att':=Empty_set) (Gen':=Empty_set)
                   ZE ZE ZE (fun _ : unit => inl s) args)) :
    intoY (ty_term_at (Fk:=Fk2) (Att:=Att2) (Gen:=Gen2) (@t_sym V Ty Sym Empty_set Empty_set Empty_set unit Obj f args) s)
    = Spec.eval_inst.ev_ok (ty_term_at (Fk:=Empty_set) (Att:=Empty_set) (Gen:=Empty_set)
         (@t_sym V Ty Sym Empty_set Empty_set Empty_set unit Obj f args) (inl s : talg_gen Sk2 Att2)).
  Proof.
    unfold ty_term_at. rewrite ce_sym_def, ce_sym_def. rewrite ev_into_sym.
    unfold ZE in H. rewrite H. reflexivity.
  Qed.

  Lemma into_sk (x : unit) :
    intoY (ty_term_at (Fk:=Fk2) (Att:=Att2) (Gen:=Gen2) (@t_sk V Ty Sym Empty_set Empty_set Empty_set unit Obj x) s)
    = Spec.eval_inst.ev_ok (ty_term_at (Fk:=Empty_set) (Att:=Empty_set) (Gen:=Empty_set)
         (@t_sk V Ty Sym Empty_set Empty_set Empty_set unit Obj x) (inl s : talg_gen Sk2 Att2)).
  Proof.
    unfold ty_term_at. cbn [Spec.eval_coeval_pres.ce_term_map Spec.eval_inst.ev_intoY].
    rewrite HA. reflexivity.
  Qed.

  Lemma list_step (w : ty_term V Ty Sym Obj) (l : list (ty_term V Ty Sym Obj))
    (Hw : intoY (ty_term_at (Fk:=Fk2) (Att:=Att2) (Gen:=Gen2) w s)
          = Spec.eval_inst.ev_ok (ty_term_at (Fk:=Empty_set) (Att:=Empty_set) (Gen:=Empty_set)
               w (inl s : talg_gen Sk2 Att2)))
    (Hl : ev_list (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Fk2) (Att':=Att2) (Gen':=Gen2)
                   ZE ZE ZE (fun _ : unit => s) l)
         = Spec.eval_inst.ev_ok (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Empty_set) (Att':=Empty_set) (Gen':=Empty_set)
                   ZE ZE ZE (fun _ : unit => inl s) l)) :
    ev_list (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Fk2) (Att':=Att2) (Gen':=Gen2)
                   ZE ZE ZE (fun _ : unit => s) (w :: l))
    = Spec.eval_inst.ev_ok (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Empty_set) (Att':=Empty_set) (Gen':=Empty_set)
                   ZE ZE ZE (fun _ : unit => inl s) (w :: l)).
  Proof.
    cbn [cl ev_list]. unfold ty_term_at in Hw. unfold ZE in *.
    rewrite Hw, Hl. reflexivity.
  Qed.

  Fixpoint intoY_ty (u : ty_term V Ty Sym Obj) {struct u} :
    intoY (ty_term_at (Fk:=Fk2) (Att:=Att2) (Gen:=Gen2) u s)
    = Spec.eval_inst.ev_ok (ty_term_at (Fk:=Empty_set) (Att:=Empty_set) (Gen:=Empty_set)
         u (inl s : talg_gen Sk2 Att2)) :=
    match u with
    | @t_var _ _ _ _ _ _ _ _ x => eq_refl
    | @t_obj _ _ _ _ _ _ _ _ o ty => eq_refl
    | @t_sym _ _ _ _ _ _ _ _ f args =>
        into_sym_step f args
          ((fix go (l : list (ty_term V Ty Sym Obj)) {struct l} :
              ev_list (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Fk2) (Att':=Att2) (Gen':=Gen2)
                   ZE ZE ZE (fun _ : unit => s) l)
              = Spec.eval_inst.ev_ok (cl (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) (Fk':=Empty_set) (Att':=Empty_set) (Gen':=Empty_set)
                   ZE ZE ZE (fun _ : unit => inl s) l) :=
              match l with
              | [] => eq_refl
              | w :: l' => list_step w l' (intoY_ty w) (go l')
              end) args)
    | @t_sk _ _ _ _ _ _ _ _ x => into_sk x
    | @t_att _ _ _ _ _ _ _ _ a _ => match a with end
    | @t_fk _ _ _ _ _ _ _ _ k _ => match k with end
    | @t_gen _ _ _ _ _ _ _ _ x => match x with end
    end.

End EvPart2.

Lemma reprT_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (T : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (s : Sk) :
  Spec.eval_inst.ev_reprT V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj T
    (@t_sk V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj (inl s))
  = Spec.eval_inst.ev_ok (@t_sk V Ty Sym Fk2 Att2 Gen Sk Obj s).
Proof. reflexivity. Qed.

Lemma up_ty {V Ty Sym Fk1 Att1 En2 Att2 Sk2 Obj : Type}
    (u : ty_term V Ty Sym Obj) (s : Sk2) :
  Spec.eval_coeval_pres.ce_up V Ty Sym Fk1 Att1 En2 Att2 Sk2 Obj
    (ty_term_at (Fk:=Empty_set) (Att:=Empty_set) (Gen:=Empty_set) u
       (inl s : talg_gen Sk2 Att2))
  = ty_term_at u (inr (inl s) : Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2).
Proof.
  unfold Spec.eval_coeval_pres.ce_up, ty_term_at.
  exact (nat_t (V:=V) (Ty:=Ty) (Sym:=Sym) (Obj:=Obj) _ _ Fk1 Att1 _
    (fun _ : unit => inl s : talg_gen Sk2 Att2)
    (fun x => inr x : Spec.eval_coeval_pres.ce_sk V En2 Sk2 Att2) u).
Qed.

Lemma talg_mem_self {Ty Att Sk : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}) (s : Sk) (t : Ty) :
  Spec.base_talg.talg_gen_mem Att_eq_dec Sk_eq_dec (inl s) [(inl s, t)] = true.
Proof.
  cbn [Spec.base_talg.talg_gen_mem].
  destruct (Spec.base_talg.talg_gen_eq_dec Att_eq_dec Sk_eq_dec (inl s) (inl s)) as [_|n].
  - reflexivity.
  - exfalso. apply n. reflexivity.
Qed.

Theorem coeval_types_trans_repr_proof : coeval_types_trans_repr.
Proof.
  unfold coeval_types_trans_repr.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    Cls java_tys obj_test o fuel reduction fast c1 c2 Q JS h T1 T2 s1 s2 t1 t2 u0 res
    Hin1 Hin2 Hs Hd Hr1 Hr2 Himg Hrun.
  unfold Spec.eval_coeval_trans.coeval_trans_checked in Hrun.
  assert (Es : Spec.base_instance.inst_sch (tf_src h) = JS) by (rewrite Hs; reflexivity).
  assert (Ed : Spec.base_instance.inst_sch (tf_dst h) = JS) by (rewrite Hd; reflexivity).
  rewrite Es, Ed in Hrun.
  lazymatch type of Hrun with
  | context [match ?e with Spec.eval_coeval.cv_stop _ => _ | Spec.eval_coeval.cv_ok _ => _ end] =>
      destruct e as [o1|w] eqn:E1
  end.
  - cbv iota in Hrun.
    pose proof (coeval_types_repr_proof unit unit unit unit unit unit unit
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk1_eq_dec Obj_eq_dec o _ fuel _ reduction _ fast (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
      JS T1 Q s1 t1 o1 Hin1 Hr1 E1) as (Hp1 & Ht1 & Ha1 & Hsi1).
    lazymatch type of Hrun with
    | context [match ?e with Spec.base_dp_ty.dpt_not_in_slice _ => _ | Spec.base_dp_ty.dpt_built _ => _ end] =>
        destruct e as [[?|?]|?]
    end.
    2,3: cbn in Hrun; discriminate.
    cbv iota in Hrun.
    lazymatch type of Hrun with
    | context [match ?e with Spec.eval_coeval.cv_stop _ => _ | Spec.eval_coeval.cv_ok _ => _ end] =>
        destruct e as [o2|w] eqn:E2
    end.
    + cbv iota in Hrun.
      pose proof (coeval_types_repr_proof unit unit unit unit unit unit unit
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec Spec.eval_coeval_trans.ect_unit_eq_dec
      Spec.eval_coeval_trans.ect_unit_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk2_eq_dec Obj_eq_dec o _ fuel _ reduction _ fast (Spec.sigma_check.rx_other tt) (Spec.sigma_check.rx_other tt)
      JS T2 Q s2 t2 o2 Hin2 Hr2 E2) as (Hp2 & Ht2 & Ha2 & Hsi2).
      lazymatch type of Hrun with
      | context [match ?e with Spec.base_dp_ty.dpt_not_in_slice _ => _ | Spec.base_dp_ty.dpt_built _ => _ end] =>
          destruct e as [[?|?]|?]
      end.
      2,3: cbn in Hrun; discriminate.
      cbv iota in Hrun.
      rewrite Hp1 in Hrun.
      cbn [Spec.base_instance.inst_gens Spec.base_instance.inst_sks Spec.eval_coeval_types.ty_repr_pres
        Spec.eval_coeval_trans.ect_gens_loop Spec.eval_coeval_trans.ect_sks_loop] in Hrun.
      unfold Spec.eval_coeval_types.ce_ty_null in Hrun.
      cbv iota in Hrun.
      unfold Spec.eval_coeval_trans.coeval_trans_sk in Hrun.
      cbv iota in Hrun.
      rewrite reprT_sk in Hrun.
      cbn [Spec.eval_trans.et_of_src Spec.eval_trans.et_bind tf_apply] in Hrun.
      rewrite Himg in Hrun.
      rewrite (intoY_ty Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec T2
        (Spec.eval_coeval_types.ty_repr_talg s2 t2) s2) in Hrun.
      2: { unfold Spec.base_talg.talg_sk_value, Spec.eval_coeval_types.ty_repr_talg.
           cbn [Spec.base_talg.talg_sks].
           rewrite talg_mem_self. reflexivity. }
      cbn [Spec.eval_trans.et_of_dst Spec.eval_trans.et_bind] in Hrun.
      rewrite up_ty in Hrun.
      lazymatch type of Hrun with
      | context [match ?e with Some _ => _ | None => _ end] =>
          destruct e as [?|] eqn:Eb
      end;
        [cbn in Hrun; discriminate|].
      cbv iota in Hrun.
      lazymatch type of Hrun with
      | context [match ?e with Spec.eval_inst.ev_ok _ => _ | Spec.eval_inst.ev_stop _ => _ end] =>
          destruct e as [eqs1|?]
      end;
        [|cbn in Hrun; discriminate].
      cbv iota in Hrun.
      lazymatch type of Hrun with
      | context [match ?e with Spec.base_transform_check.tfc_bad _ => _ | _ => _ end] =>
          destruct e
      end;
        cbv iota in Hrun; try discriminate;
        (injection Hrun as <-; cbn; split; reflexivity).
    + exfalso. destruct w; cbn in Hrun; try discriminate.
      lazymatch type of Hrun with
      | context [match ?e with Spec.base_dp_ty.dpt_not_in_slice _ => _ | Spec.base_dp_ty.dpt_built _ => _ end] =>
          destruct e as [[?|?]|?]
      end; cbn in Hrun; discriminate.
  - exfalso. destruct w; cbn in Hrun; try discriminate.
    lazymatch type of Hrun with
    | context [match ?e with Spec.base_dp_ty.dpt_not_in_slice _ => _ | Spec.base_dp_ty.dpt_built _ => _ end] =>
        destruct e as [[?|?]|?]
    end; cbn in Hrun; discriminate.
Qed.
