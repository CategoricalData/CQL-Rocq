(* Helpers for s10_HE_ty (type-sorted equations of J), prefix s10t_.
   Proofs/pi_universal_nodup_s10.v holds the entity case. Nothing admitted. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.delta_inst.
From CqlCoq Require Import Proofs.base_term Proofs.delta_pres_obs_eqs.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section DeltaTalg.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation DI := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation emb := (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* Every type-algebra equation (l, r) of A embeds into Delta's presentation:
     either both sides embed to the same term or the equation is in inst_eqs. *)
  Lemma s10t_delta_talg_eq M J A out l r :
    DI M J A = dl_ok out ->
    In (l, r) (talg_eqs A) ->
    exists a b, emb l = dl_ok a /\ emb r = dl_ok b
      /\ (a = b \/ In (Build_inst_eq a b) (inst_eqs (dlo_pres out))).
  Proof.
    intros H Hin.
    unfold delta_inst, dl_bind in H.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:E1; [|discriminate].
    destruct (dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
    injection H as H. rewrite <- H. cbn [dlo_pres inst_eqs].
    destruct (dpo_dl_map_in _ _ _ (l, r) E1 Hin) as (b0 & Eb & Hb).
    cbn [fst snd] in Eb. unfold dl_bind in Eb.
    destruct (emb l) as [a|w]; [|discriminate].
    destruct (emb r) as [b|w]; [|discriminate].
    injection Eb as <-. exists a, b. split; [reflexivity|split; [reflexivity|]].
    unfold delta_eq_if in Hb.
    match type of Hb with
    | In (if ?c then _ else _) _ => destruct c eqn:Eq
    end.
    - left. unfold delta_term_eqb in Eq.
      exact (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b) Eq).
    - right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left.
      apply in_concat. exists [Build_inst_eq a b]. split; [exact Hb|left; reflexivity].
  Qed.
End DeltaTalg.

Print Assumptions s10t_delta_talg_eq.
