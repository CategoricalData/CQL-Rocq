(* dlt-h-fs-en: the forward step for entity-sorted terms, one of the
   obligations of the proof of Spec.dpf_l_transfer.dpf_l_transfer.

   In plain words: take a run of the Delta construction (dlt_run g s g' s':
   the run's premises hold, and the D-terms g and s translate to the
   y(t)-terms g' and s'). Let u be g or s, and u' its translation. If u has
   an entity sort en1 in D's own collage theory (dlt_sortD0, nothing
   declared), then, under any environment E, reading u' in the model
   (Spec.dlt_model.dlt_I) gives a row number x, and the goal's theory
   (Spec.dlt_model.dlt_eqD g s: D's theory with dpf_y_values and the values
   of g and s declared, empty context) proves u equal to the row (en1, x)
   of D, the generator t_gen (en1, x).

   - dlt_h_FS_en: the statement, at one choice of the run's data (the
     section variables below, in the order of
     Spec.dpf_l_transfer.dpf_l_transfer).
   - dlt_h_FS_en_all: the same, closed over every choice of the run's data
     with Spec.dlt_model.dlt_all.

   The model's definitions come from Spec.dlt_model; inside the section
   each is abbreviated under its own name, applied to the section's data,
   so the body reads as written in the obligation.

   Statements only, no proofs. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_decide Spec.base_collage Spec.base_mapping
  Spec.base_saturate Spec.base_talg Spec.base_term_type Spec.delta_inst
  Spec.dlt_model.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section FSEN.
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

  (* Terms of D (tm1), terms of y(t) (tm2), and model values (mv: a row
     number or a term of D). *)
  Local Abbreviation tm1 :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation mv := (nat + tm1)%type.

  (* The model's definitions at this run's data. *)
  Local Abbreviation dlt_run :=
    (Spec.dlt_model.dlt_run java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Obj_eq_dec fk_var dY fuel M t YT YA DO).
  Local Abbreviation dlt_sortD0 :=
    (Spec.dlt_model.dlt_sortD0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
       Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec DO).
  Local Abbreviation dlt_I := (Spec.dlt_model.dlt_I Fk2_eq_dec YT).
  Local Abbreviation dlt_eqD :=
    (Spec.dlt_model.dlt_eqD java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec M t DO).

  (* ---------------------------------------------------------------- *)
  (* Obligation FS_en: g or s of an entity en1 of S reads (through its  *)
  (* translation) as a row x, and the goal's theory proves it equal to *)
  (* the row (en1, x) of D.                                            *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_FS_en : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall (u : tm1) (u' : tm2) (en1 : En1) (E : V -> mv),
      (u = g /\ u' = g') \/ (u = s /\ u' = s') ->
      dlt_sortD0 u = Some (inr en1) ->
      exists x, dlt_I E u' = Some (inl x) /\
                dlt_eqD g s u (Spec.base_term.t_gen (en1, x)).
End FSEN.

(* The obligation closed over every choice of the run's data, as
   Spec.dpf_l_transfer.dpf_l_transfer is. *)
Definition dlt_h_FS_en_all : Prop := Spec.dlt_model.dlt_all (@dlt_h_FS_en).
