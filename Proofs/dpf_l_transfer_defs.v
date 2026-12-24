(* dpf-l-transfer, reduction: the model used to prove
   Spec.dpf_l_transfer.dpf_l_transfer, and the obligations it reduces to.
   Imports only Stdlib and Spec files, so it can later become a Spec
   file. Proofs/dpf_l_transfer_reduce.v proves that the obligations
   below imply dpf_l_transfer (theorem dlt_reduce); the obligations are
   proved in Proofs/dlt_h_*.v and combined in Proofs/dpf_l_transfer.v.

   The model (one step):
   a closed term of y(t)'s theory (dlt_Yth g' s') is read with entity
   values = row numbers of YT and type values = terms of D. Two type
   values are related when D's theory with declared values (the very
   theory of the goal, pu_th_with D dpf_y_values [g; s]) proves them
   equal. Proofs/dpf_l_transfer_model.v's SOUND then says that a
   provable equation of y(t) is read as related values, given TOT and
   AX (SYMC, Rel_refl, SUBST and the equations o = o of the declared
   values are discharged in the reduce file). The forward steps FS_en,
   FS_ty say that g and s are D-provably equal to the readings of g', s'.

   The generic part (dm_interp,...) has the same bodies as the
   definitions in Proofs/dpf_l_transfer_model.v; the reduce file uses
   them interchangeably (they are convertible). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_free
  Spec.base_decide_sound Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_mapping Spec.base_saturate
  Spec.base_saturate_correct Spec.base_talg Spec.delta_inst Spec.pi_inst
  Spec.pi_universal Spec.delta_pres_decider_faithful Spec.dpf_l_transfer.
Set Warnings "-register-all".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The generic model (same bodies as Proofs/dpf_l_transfer_model.v).   *)
(* ------------------------------------------------------------------ *)
Section DM.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {FkD AttD GenD SkD : Type}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tmD := (term V Ty Sym FkD AttD GenD SkD Obj).
  Variable FK : Fk -> nat -> option nat.
  Variable GE : Gen -> option nat.
  Variable SKV : Sk -> option (nat + tmD).
  Variable AT : Att -> nat -> tmD.

  (* The reading of a term under the environment E: inl x a row,
     inr a a term of the target. None when a step is undefined. *)
  Fixpoint dm_interp (E : V -> (nat + tmD)%type) (t : tm) {struct t}
      : option (nat + tmD)%type :=
    match t with
    | t_var x => Some (E x)
    | t_sym f args =>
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
        | Some r => Some (inr (t_sym f r))
        | None => None
        end
    | t_att a u =>
        match dm_interp E u with
        | Some (inl x) => Some (inr (AT a x))
        | _ => None
        end
    | t_fk k u =>
        match dm_interp E u with
        | Some (inl x) =>
            match FK k x with Some y => Some (inl y) | None => None end
        | _ => None
        end
    | t_obj o ty => Some (inr (t_obj o ty))
    | t_gen g => match GE g with Some x => Some (inl x) | None => None end
    | t_sk s => SKV s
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
(* The concrete model at the run of dpf_l_transfer, and the            *)
(* obligations. Same section data as Spec.dpf_l_transfer's DLT.        *)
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
    (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
       (Spec.base_talg.talg_gen Empty_set Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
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
  Definition dlt_AT (a : Att2) (x : nat) : tm1 := t_sk (inr (x, a)).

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

  (* ---------------------------------------------------------------- *)
  (* Obligation TOT: every term with a sort in y(t)'s declared theory   *)
  (* has a valid reading of that sort under a good environment.         *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_TOT : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall c (u : tm2) srt (E : V -> mv),
      dlt_good g s c E -> dlt_sortY g' s' c u = Some srt ->
      exists w, dlt_I E u = Some w /\ dlt_valid g s srt w.

  (* An equation (c, l, r) of y(t) of sort srt is read as related
     values under every good environment. *)
  Definition dlt_ax_ok (g s : tm1) (g' s' : tm2) (srt : (Ty + En2)%type)
      (c : list (V * (Ty + En2))) (l r : tm2) : Prop :=
    Spec.base_decide_sound.ctx_declared (Yth g' s') c ->
    dlt_sortY g' s' c l = Some srt -> dlt_sortY g' s' c r = Some srt ->
    forall E, dlt_good g s c E -> dlt_relT g s E l r.

  (* ---------------------------------------------------------------- *)
  (* Obligation AX_ts: the typeside equations of T.                    *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_AX_ts : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall (e : Spec.base_collage.col_eq V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           srt,
      In e (map Spec.base_collage.ts_eq_to_col
              (Spec.base_typeside.ts_eqs
                 (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)))) ->
      dlt_ax_ok g s g' s' srt (Spec.base_collage.ceq_ctx e)
        (Spec.base_collage.ceq_lhs e) (Spec.base_collage.ceq_rhs e).

  (* ---------------------------------------------------------------- *)
  (* Obligation AX_obs: T's schema equations of a type sort            *)
  (* (observation equations).                                          *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_AX_obs : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall (e : Spec.base_collage.col_eq V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           (ty : Ty),
      In e (map Spec.base_collage.sch_eq_to_col
              (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M))) ->
      dlt_ax_ok g s g' s' (inl ty) (Spec.base_collage.ceq_ctx e)
        (Spec.base_collage.ceq_lhs e) (Spec.base_collage.ceq_rhs e).

  (* ---------------------------------------------------------------- *)
  (* Obligation AX_ent: T's schema equations of an entity sort (path   *)
  (* equations).                                                       *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_AX_ent : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall (e : Spec.base_collage.col_eq V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
           (en : En2),
      In e (map Spec.base_collage.sch_eq_to_col
              (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M))) ->
      dlt_ax_ok g s g' s' (inr en) (Spec.base_collage.ceq_ctx e)
        (Spec.base_collage.ceq_lhs e) (Spec.base_collage.ceq_rhs e).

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
                dlt_eqD g s u (t_gen (en1, x)).

  (* ---------------------------------------------------------------- *)
  (* Obligation FS_ty: g or s of a type ty reads (through its          *)
  (* translation) as a term a of D that the goal's theory proves equal *)
  (* to it.                                                            *)
  (* ---------------------------------------------------------------- *)
  Definition dlt_h_FS_ty : Prop :=
    forall (g s : tm1) (g' s' : tm2), dlt_run g s g' s' ->
    forall (u : tm1) (u' : tm2) (ty : Ty) (E : V -> mv),
      (u = g /\ u' = g') \/ (u = s /\ u' = s') ->
      dlt_sortD0 u = Some (inl ty) ->
      exists a, dlt_I E u' = Some (inr a) /\ dlt_eqD g s u a.
End DLTM.

(* ------------------------------------------------------------------ *)
(* The obligations closed over every choice of the run's data, as     *)
(* Spec.dpf_l_transfer.dpf_l_transfer is.                              *)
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

Definition dlt_h_TOT_all : Prop := dlt_all (@dlt_h_TOT).
Definition dlt_h_AX_ts_all : Prop := dlt_all (@dlt_h_AX_ts).
Definition dlt_h_AX_obs_all : Prop := dlt_all (@dlt_h_AX_obs).
Definition dlt_h_AX_ent_all : Prop := dlt_all (@dlt_h_AX_ent).
Definition dlt_h_FS_en_all : Prop := dlt_all (@dlt_h_FS_en).
Definition dlt_h_FS_ty_all : Prop := dlt_all (@dlt_h_FS_ty).
