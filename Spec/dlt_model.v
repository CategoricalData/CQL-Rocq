(* dlt-model: the model used to read terms of y(t) (the representable
   instance of the generator t, its theory Spec.dpf_l_transfer.dlt_Yth)
   inside D (the Delta instance Spec.dpf_l_transfer.dlt_D), and its
   concrete instance at the run of Spec.dpf_l_transfer.dpf_l_transfer.
   Definitions only; no theorems. Every name, body and argument order is
   the same as in the definitions of the reduction of dpf-l-transfer, so
   each is convertible with that one.

   The generic model (section DM; parameters FK, GE, SKV, AT, eqD, Vd,
   valid):
   - dm_interp E t: reads a term t, its variables given by E. A value
     is inl x (a row number) or inr a (a term of the target). Foreign
     keys go through FK, generators through GE, labelled nulls through
     SKV, attributes x.a give AT a x, typeside symbols are applied to
     the readings of their arguments, objects read as themselves.
     None when a step is undefined (a missing row, a row where a
     target term is needed, or the reverse).
   - dm_rel w w': two values are related: the same row, or target terms
     related by eqD. A row and a term are never related.
   - dm_relT E t t': both terms have readings under E and the readings
     are related.
   - dm_good c E: E gives each variable of the context c a value that
     valid accepts for the variable's sort (looked up with
     Spec.base_decide_cong.ctx_lookup).

   The concrete model (section DLTM; the same section data as
   Spec.dpf_l_transfer's DLT):
   - dlt_run g s g' s': the run's premises: dlt_setting, dlt_dY_right,
     dlt_qok_D for g and s, and g, s translate to g', s'.
   - dlt_DT g s: the goal's theory: D's collage with dpf_y_values and the
     values of g and s declared (Spec.pi_universal.pu_th_with).
   - dlt_eqD g s a b: a and b are provably equal in dlt_DT g s, in the
     empty context.
   - dlt_sortDT g s a: the sort of the closed term a in dlt_DT g s.
   - dlt_sortD0 a: the sort of the closed term a in D's own collage
     theory, nothing declared.
   - dlt_sortY g' s' c u: the sort of u in context c in y(t)'s declared
     theory dlt_Yth g' s'.
   - dlt_FK, dlt_GE, dlt_SKV, dlt_AT: the model's data: YT's foreign
     keys, the row of y(t)'s one generator tt, no labelled nulls (Sk is
     Empty_set), and x.a read as D's labelled null t_sk (inr (x, a)).
   - dlt_I E u: dm_interp at that data.
   - dlt_valid g s srt w: w is a valid value of sort srt: a row of entity
     en in YT (In x (sat_en YT en)), or a term of D whose sort in
     dlt_DT g s is the type ty.
   - dlt_good g s c E: dm_good with dlt_valid.
   - dlt_relT g s E l r: dm_relT at the model's data with dlt_eqD g s.
   - dlt_ax_ok g s g' s' srt c l r: an equation (c, l, r) of y(t) whose
     sides have sort srt in a declared context c is read as related
     values under every good environment.
   - dlt_all P: P holds at every choice of the run's data (types,
     java_tys, obj_test, deciders of equality, fk_var, dY, fuel, M, t,
     YT, YA, DO), in the order of Spec.dpf_l_transfer.dpf_l_transfer. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_free
  Spec.base_decide_sound Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_mapping Spec.base_saturate
  Spec.base_saturate_correct Spec.base_talg Spec.delta_inst Spec.pi_inst
  Spec.pi_universal Spec.delta_pres_decider_faithful Spec.dpf_l_transfer.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The generic model (same bodies as Proofs/dpf_l_transfer_model.v).   *)
(* ------------------------------------------------------------------ *)
Section DM.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tmD := (Spec.base_term.term V Ty Sym FkD AttD GenD SkD Obj).
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.

  (* The reading of a term under the environment E: inl x a row,
     inr a a term of the target. None when a step is undefined. *)
  Fixpoint dm_interp (E : V -> (nat + tmD)%type) (t : tm) {struct t}
      : option (nat + tmD)%type :=
    match t with
    | Spec.base_term.t_var x => Some (E x)
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list tm) : option (list tmD) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match dm_interp E u, go us with
              | Some (inr a), Some r => Some (a :: r)
              | _, _ => None
              end
          end in
        match go args with
        | Some r => Some (inr (Spec.base_term.t_sym f r))
        | None => None
        end
    | Spec.base_term.t_att a u =>
        match dm_interp E u with
        | Some (inl x) => Some (inr (AT a x))
        | _ => None
        end
    | Spec.base_term.t_fk k u =>
        match dm_interp E u with
        | Some (inl x) =>
            match FK k x with Some y => Some (inl y) | None => None end
        | _ => None
        end
    | Spec.base_term.t_obj o ty => Some (inr (Spec.base_term.t_obj o ty))
    | Spec.base_term.t_gen g => match GE g with Some x => Some (inl x) | None => None end
    | Spec.base_term.t_sk s => SKV s
    end.

  Variable eqD : tmD -> tmD -> Prop.

  (* Related values: the same row, or related target terms. *)
  Definition dm_rel (w w' : (nat + tmD)%type) : Prop :=
    match w, w' with
    | inl x, inl x' => x = x'
    | inr a, inr b => eqD a b
    | _, _ => False
    end.

  Definition dm_relT (E : V -> (nat + tmD)%type) (t t' : tm) : Prop :=
    exists w w', dm_interp E t = Some w /\ dm_interp E t' = Some w' /\
                 dm_rel w w'.

  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable valid : (Ty + En)%type -> (nat + tmD)%type -> Prop.

  (* E gives every variable of c a valid value of its sort. *)
  Definition dm_good (c : list (V * (Ty + En))) (E : V -> (nat + tmD)%type)
      : Prop :=
    forall x s, Spec.base_decide_cong.ctx_lookup V Ty En Vd x c = Some s ->
      valid s (E x).
End DM.

(* ------------------------------------------------------------------ *)
(* The concrete model at the run of dpf_l_transfer (the obligations   *)
(* are in the Spec.dlt_h_ files). Same data as Spec.dpf_l_transfer DLT.*)
(* ------------------------------------------------------------------ *)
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

  Local Abbreviation tm1 :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation mv := (nat + tm1)%type.
  Local Abbreviation D := (Spec.dpf_l_transfer.dlt_D DO).
  Local Abbreviation Yth := (Spec.dpf_l_transfer.dlt_Yth java_tys obj_test
                               Ty_eq_dec M t).

  (* The run's premises for g, s and their translations g', s'. *)
  Definition dlt_run (g s : tm1) (g' s' : tm2) : Prop :=
    Spec.dpf_l_transfer.dlt_setting java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO /\
    Spec.dpf_l_transfer.dlt_dY_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY /\
    Spec.dpf_l_transfer.dlt_qok_D V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec DO g s /\
    Spec.dpf_l_transfer.dlt_translate V_eq_dec Fk1_eq_dec Att1_eq_dec M YT g
      = Spec.delta_inst.dl_ok g' /\
    Spec.dpf_l_transfer.dlt_translate V_eq_dec Fk1_eq_dec Att1_eq_dec M YT s
      = Spec.delta_inst.dl_ok s'.

  (* The goal's theory: D's collage with dpf_y_values and the accepted
     values of g and s declared (pi_universal.v's pu_th_with). *)
  Definition dlt_DT (g s : tm1) :=
    Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec D
      (Spec.delta_pres_decider_faithful.dpf_y_values java_tys obj_test
         Ty_eq_dec M t) [g; s].

  (* Related target terms: provably equal in the goal's theory. *)
  Definition dlt_eqD (g s : tm1) (a b : tm1) : Prop :=
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (dlt_DT g s) [] a b.

  (* The sort of a closed term of D in the goal's theory. *)
  Definition dlt_sortDT (g s : tm1) (a : tm1) : option (Ty + En1) :=
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (dlt_DT g s) [] a.

  (* The sort of a closed term of D in D's own collage theory (the
     theory of dlt_qok_D). *)
  Definition dlt_sortD0 (a : tm1) : option (Ty + En1) :=
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage D)) [] a.

  (* The sort of a term of y(t) in y(t)'s declared theory. *)
  Definition dlt_sortY (g' s' : tm2) (c : list (V * (Ty + En2))) (u : tm2)
      : option (Ty + En2) :=
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (Yth g' s') c u.

  (* The model's data: YT's foreign keys, the row of the generator tt,
     no labelled nulls, and x.a read as D's labelled null inr (x, a). *)
  Definition dlt_FK (k : Fk2) (x : nat) : option nat :=
    Spec.base_saturate.sat_fk Fk2_eq_dec YT k x.
  Definition dlt_GE (u : unit) : option nat :=
    Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT u.
  Definition dlt_SKV (e : Empty_set) : option mv := match e with end.
  Definition dlt_AT (a : Att2) (x : nat) : tm1 := Spec.base_term.t_sk (inr (x, a)).

  Definition dlt_I (E : V -> mv) (u : tm2) : option mv :=
    dm_interp dlt_FK dlt_GE dlt_SKV dlt_AT E u.

  (* A valid value of a sort of y(t): a row of the entity in YT, or a
     term of D with that type in the goal's theory. *)
  Definition dlt_valid (g s : tm1) (srt : (Ty + En2)%type) (w : mv) : Prop :=
    match srt, w with
    | inr en, inl x => In x (Spec.base_saturate.sat_en En2_eq_dec YT en)
    | inl ty, inr a => dlt_sortDT g s a = Some (inl ty)
    | _, _ => False
    end.

  Definition dlt_good (g s : tm1) (c : list (V * (Ty + En2))) (E : V -> mv)
      : Prop := dm_good V_eq_dec (dlt_valid g s) c E.

  Definition dlt_relT (g s : tm1) (E : V -> mv) (l r : tm2) : Prop :=
    dm_relT dlt_FK dlt_GE dlt_SKV dlt_AT (dlt_eqD g s) E l r.

  (* An equation (c, l, r) of y(t) of sort srt is read as related
     values under every good environment. *)
  Definition dlt_ax_ok (g s : tm1) (g' s' : tm2) (srt : (Ty + En2)%type)
      (c : list (V * (Ty + En2))) (l r : tm2) : Prop :=
    Spec.base_decide_sound.ctx_declared (Yth g' s') c ->
    dlt_sortY g' s' c l = Some srt -> dlt_sortY g' s' c r = Some srt ->
    forall E, dlt_good g s c E -> dlt_relT g s E l r.

End DLTM.

(* ------------------------------------------------------------------ *)
(* dlt_all: closes a property over every choice of the run's data, as *)
(* Spec.dpf_l_transfer.dpf_l_transfer is; the obligations' _all forms  *)
(* (in the Spec.dlt_h_ files) use it.                               *)
(* ------------------------------------------------------------------ *)
Definition dlt_all (P : forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2
                 Obj), Prop) : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2
                 Obj),
    P V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO.
