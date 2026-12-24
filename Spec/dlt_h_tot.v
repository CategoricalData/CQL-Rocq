(* dlt-h-tot: obligation TOT of the reduction of dpf-l-transfer.

   In plain words: take the run of Spec.dpf_l_transfer.dpf_l_transfer,
   two terms g, s of D and their translations g', s' into y(t)
   (Spec.dlt_model.dlt_run). Take a context c, a term u of y(t), a sort
   srt, and an environment E that gives every variable of c a valid
   value of the variable's sort (Spec.dlt_model.dlt_good). If u has the
   sort srt in context c in y(t)'s declared theory
   (Spec.dlt_model.dlt_sortY), then u has a reading w under E
   (Spec.dlt_model.dlt_I) and w is a valid value of the sort srt
   (Spec.dlt_model.dlt_valid): a row of the entity in YT, or a term of D
   with that type in the goal's theory.

   dlt_h_TOT is stated at fixed section data (the same section data, in
   the same order, as Spec.dlt_model's DLTM); dlt_h_TOT_all closes it
   over every choice of that data with Spec.dlt_model.dlt_all.

   Statements only; no proof. The bodies are those of the definitions of
   the same names in the reduction of dpf-l-transfer, written with the
   model names of Spec.dlt_model in full. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_mapping Spec.base_saturate Spec.base_talg
  Spec.delta_inst Spec.dlt_model.

Section DLTM.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable fk_var : V.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj).
  Variable fuel : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable t : En2.
  Variable YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj.
  Variable YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj.
  Variable DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj.

  (* Terms of D (tm1), terms of y(t) (tm2), values of the model (mv). *)
  Local Abbreviation tm1 :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation mv := (nat + tm1)%type.

  (* Obligation TOT: every term with a sort in y(t)'s declared theory
     has a valid reading of that sort under a good environment. *)
  Definition dlt_h_TOT : Prop :=
    forall (g s : tm1) (g' s' : tm2),
      Spec.dlt_model.dlt_run java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO g s g' s' ->
    forall c (u : tm2) srt (E : V -> mv),
      Spec.dlt_model.dlt_good java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Att2_eq_dec Obj_eq_dec M t YT DO g s c E ->
      Spec.dlt_model.dlt_sortY java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M t
        g' s' c u = Some srt ->
      exists w,
        Spec.dlt_model.dlt_I Fk2_eq_dec YT E u = Some w /\
        Spec.dlt_model.dlt_valid java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Att2_eq_dec Obj_eq_dec M t YT DO g s srt w.

End DLTM.

(* TOT closed over every choice of the run's data, as
   Spec.dpf_l_transfer.dpf_l_transfer is. *)
Definition dlt_h_TOT_all : Prop := Spec.dlt_model.dlt_all (@dlt_h_TOT).
