(* dlt-h-fs-ty-en: helper lemmas for the readback of D-terms in the model
   Spec.dlt_model (shared by dlt-h-fs-ty and possibly dlt-h-fs-en).
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.dlt_model Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_repr Spec.pi_inst.
From CqlCoq Require Proofs.base_saturate_roundtrip Proofs.pi_repr.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

(* talg_nf (a row read from the tables) is what dm_interp reads, when the
   model's fk and generator data are the tables'. *)
Lemma nf_read {V Ty En Sym Fk Att Gen Sk Obj FkD AttD GenD SkD : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (SKV : Sk -> option (nat + Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj))
    (AT : Att -> nat -> Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj)
    (E : V -> (nat + Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj)%type) :
  forall (r : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) x,
    Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec J r = Some x ->
    Spec.dlt_model.dm_interp (Spec.base_saturate.sat_fk Fk_eq_dec J)
      (Spec.base_saturate.sat_gen Fk_eq_dec Gen_eq_dec J) SKV AT E r
    = Some (inl x).
Proof.
  induction r as [v|f args|a arg|k arg IH|g|s|o ty]; intros x H; cbn in H;
    try discriminate.
  - cbn. destruct (Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec J arg) as [y|] eqn:E1;
      [|discriminate].
    rewrite (IH y eq_refl). rewrite H. reflexivity.
  - cbn. rewrite H. reflexivity.
Qed.

From CqlCoq Require Proofs.base_saturate.

(* A representative row of y(t)'s tables reads as its own row. *)
Lemma sat_repr_read {V Ty Sym En2 Fk2 Att2 Obj FkD AttD GenD SkD : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
    (fuel : nat) (S : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (t : En2)
    (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (SKV : Empty_set -> option (nat + Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj))
    (AT : Att2 -> nat -> Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj)
    (E : V -> (nat + Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj)%type) :
  Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY
    fuel S tt t = Spec.pi_repr.rr_ok YT ->
  forall x r, Spec.base_saturate.sat_repr YT x = Some r ->
    Spec.dlt_model.dm_interp (Spec.base_saturate.sat_fk Fk2_eq_dec YT)
      (Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT) SKV AT E r
    = Some (inl x).
Proof.
  intros HR x r Hx.
  destruct (Proofs.pi_repr.repr_ok_is_saturation_proof _ _ _ _ _ _ _ _ _
    En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel S tt t YT HR)
    as [_ HS].
  unfold Spec.base_saturate.saturate_inst in HS.
  unfold Spec.base_saturate.sat_repr in Hx.
  destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x (Spec.base_saturate.sat_rows YT))
    as [[e r0]|] eqn:Hk; [|discriminate].
  injection Hx as <-.
  apply (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _) in Hk.
  apply nf_read.
  exact (@Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ _
    En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec _ _ _ _ _ HS _ _ _ Hk).
Qed.
