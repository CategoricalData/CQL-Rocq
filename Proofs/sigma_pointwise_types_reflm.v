(* Helper for piece sigma-pointwise.
   Target was pw_ty_refl_model (Proofs/sigma_pointwise_types_refl.v).
   FINDING: pw_ty_refl_model is false as stated, because the record
   ty_model cannot be satisfied in the presence of a typeside equation
   whose sides have different variables (e.g. forall x:Int. x = zero,
   or forall x:Int. times(x, zero) = zero), as soon as the right side
   denotes something (which clause 2 of pw_ty_refl_model forces when
   the right side is the translation of an I-term of type tau).
   Reason: m_eqsT quantifies over every rho with validE and validT, and
   validT does not ask rho x to be inhabited at type sorts. With
   rho = (fun _ _ => False) and a context of type variables only, a side
   that mentions a variable denotes nothing, while a closed side may
   denote something; m_eqsT then claims an iff between False and True.
   This file proves that obstruction in general (no axioms):
     ty_model_eq_closed  m_eqsT read at the empty rho;
     ty_model_var_eq_empty  for an equation (c, t_var x, r) of type
       variables only, r denotes nothing in any ty_model. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_translate
  Spec.base_saturate Spec.base_saturate_correct Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Import Proofs.sigma_pw_reflect_sem
  Proofs.sigma_pointwise_types_refl.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.

Section Refute.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Variable th : kb_theory V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation srtof := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End th).

  Variable A : Type.
  Variable el : En -> A -> Prop.
  Variable eqv : A -> A -> Prop.
  Variable Gi : Gen -> A -> Prop.
  Variable Fi : Fk -> A -> A -> Prop.
  Variable eqT : A -> A -> Prop.
  Variable Si : Sym -> list A -> A -> Prop.
  Variable Ai : Att -> A -> A -> Prop.
  Variable Ki : Sk -> A -> Prop.
  Variable Oi : Obj -> Ty -> A -> Prop.

  Local Abbreviation dA := (denA A Gi Fi Si Ai Ki Oi).

  (* m_eqsT at the empty valuation: for an equation whose context binds
     no entity variable, whatever the right side denotes, the left side
     denotes too. *)
  Lemma ty_model_eq_closed :
    @ty_model V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
      th A el eqv Gi Fi eqT Si Ai Ki Oi ->
    forall c l r ty a,
      In (c, l, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c l = Some (inl ty) -> srtof c r = Some (inl ty) ->
      (forall x e, srtof c (t_var x) = Some (inr e) -> False) ->
      dA (fun _ _ => False) r a -> dA (fun _ _ => False) l a.
  Proof.
    intros [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20
            H21 H22 H23 H24 H25 H26].
    intros c l r ty a Hin Hd Hl Hr Hnoe Ha.
    apply (proj2 (H26 c l r ty (fun _ _ => False) a Hin Hd Hl Hr
                    (fun x e Hx => match Hnoe x e Hx with end)
                    (fun x ty' _ => conj (fun _ _ (F : False) _ => F)
                                         (fun _ _ (F : False) _ => match F with end)))).
    exact Ha.
  Qed.

  (* Hence an equation (c, x, r) with x a variable and c binding type
     variables only (e.g. the typeside equation forall x:Int. x = zero)
     forces r to denote nothing in every ty_model. Clause 2 of
     pw_ty_refl_model asks the translation of zero (zero itself) to
     denote emb zero, so pw_ty_refl_model fails for such a typeside. *)
  Corollary ty_model_var_eq_empty :
    @ty_model V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
      th A el eqv Gi Fi eqT Si Ai Ki Oi ->
    forall c x r ty a,
      In (c, t_var x, r) (kb_eqs th) -> ctx_declared th c ->
      srtof c (t_var x) = Some (inl ty) -> srtof c r = Some (inl ty) ->
      (forall y e, srtof c (t_var y) = Some (inr e) -> False) ->
      ~ dA (fun _ _ => False) r a.
  Proof.
    intros Hm c x r ty a Hin Hd Hl Hr Hnoe Ha.
    exact (ty_model_eq_closed Hm c (t_var x) r ty a Hin Hd Hl Hr Hnoe Ha).
  Qed.
End Refute.
