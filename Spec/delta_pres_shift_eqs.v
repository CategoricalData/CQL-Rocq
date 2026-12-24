(* Piece delta-pres-shift-eqs: Delta_M of y(ks0) on presentations carries
   provable equations of Delta_M(y(tm)) to provable equations of
   Delta_M(y(t)), sorts kept.
   A bridge fact about definitions, with no paper item of its
   own. For a mapping M: S -> T, entities t and tm of T and a path ks0
   of T's foreign keys from t to tm (Spec.pi_fk_path_comp.pfc_path_end),
   y(ks0) sends row xm of y(tm) to the row of y(t) of xm's representative
   with ks0(generator) for its generator (Spec.pi_fk_path_comp.pfc_shift,
   read in y(t)'s tables as Spec.pi_fk_path_comp.pfc_path_row reads it).
   Delta_M(y(tm)) and Delta_M(y(t)) (Spec.delta_inst.delta_inst on the
   tables and type algebras of y(tm) and y(t)) have the presentations
   Dm and D over S.
     dpse_row           y(ks0) on rows: row xm of y(tm)'s tables YTm to
                        a row of y(t)'s tables YT, None when xm has no
                        representative or the shifted term has no row.
                        Computes.
     dpse_row_is_pfc    dpse_row on the tables of two parts is
                        pfc_path_row on the parts (a named proposition).
     dpse_tf            Delta_M(y(ks0)) on presentations, as a transform
                        from Dm to D: generator (en, xm) of Dm to the
                        generator (en, dpse_row xm) of D, labelled null
                        (xm, att) of Dm to the labelled null
                        (dpse_row xm, att) of D. None when a row of Dm
                        has no image. Computes.
     dpse_dm_values     the accepted external values of Dm's collage
                        equations (both sides of each, in order).
                        Computes.
     delta_pres_shift_eqs
                        every equation a = b provable in Dm (Dm's theory
                        with the values of a, b declared, empty context,
                        a of sort s) goes under dpse_tf to an equation
                        a' = b' provable in D with dpse_dm_values Dm
                        declared (and the values of a', b'), a' and b'
                        of sort s in that theory.
   The theory of D in the conclusion declares the values of Dm's
   collage equations: an external value has a sort in a collage only
   when one of its equations holds it, and Dm's equations can hold
   values that D's do not (Delta's presentation leaves out equations
   with two equal sides, and a row pair kept apart in y(tm) can be one
   row in y(t)).
   Hypotheses: T well formed, S and T on the same typeside, the runs of
   y(t) and y(tm) finished, the decider answering rightly on the
   entity-side collages of y(t) and y(tm), ks0 leading from t to tm.
   Not here: the step from D's theory with dpse_dm_values Dm declared
   down to D's own theory (declare-conservative-inhabited); pi_inst's
   parts (pi-parts-by-prep); Pi rows (pi-fk-path-comp).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_sig Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_decide_sound
  Spec.base_saturate_correct Spec.delta_inst Spec.pi_repr Spec.pi_inst
  Spec.pi_universal Spec.pi_fk_path_comp.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section DeltaPresShiftEqs.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source);
     En2, Fk2, Att2 those of T (M's target). *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.

  Local Abbreviation ytab :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation presD :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation tmD :=
    (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation tfD :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row ygen row ygen Obj).

  (* y(ks) on rows: the row xm of y(tm) (tables YTm) goes to the row, in
     y(t)'s tables YT, of xm's representative with ks(generator) for its
     generator. The body of pfc_path_row, on tables instead of parts.
     None when xm has no representative or the term has no row. *)
  Definition dpse_row (YT YTm : ytab) (ks : list Fk2) (xm : nat)
      : option nat :=
    match Spec.base_saturate.sat_repr YTm xm with
    | None => None
    | Some rep =>
        Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT
          (Spec.pi_fk_path_comp.pfc_shift ks rep)
    end.

  (* The image of one generator (en, xm) of Dm: the generator (en, x) of
     D, x = dpse_row xm. *)
  Definition dpse_gen_img (YT YTm : ytab) (ks : list Fk2)
      (ge : row * En1) : option (row * tmD) :=
    match fst ge with
    | (en, xm) =>
        match dpse_row YT YTm ks xm with
        | Some x => Some (fst ge, Spec.base_term.t_gen (en, x))
        | None => None
        end
    end.

  (* The image of one labelled null of Dm: (xm, att) goes to the null
     (x, att) of D, x = dpse_row xm. Delta of y(tm) has no nulls of the
     form inl _ (y(tm) has none: Empty_set). *)
  Definition dpse_sk_img (YT YTm : ytab) (ks : list Fk2)
      (st : ygen * Ty) : option (ygen * tmD) :=
    match fst st with
    | inl e => match e return option (ygen * tmD) with end
    | inr (xm, att) =>
        match dpse_row YT YTm ks xm with
        | Some x => Some (fst st, Spec.base_term.t_sk (inr (x, att)))
        | None => None
        end
    end.

  (* Delta_M(y(ks)) on presentations: the transform from Dm to D whose
     generators and labelled nulls are Dm's own (inst_gens Dm,
     inst_sks Dm, in order), each sent by dpse_gen_img / dpse_sk_img.
     None as soon as one row of Dm has no image. *)
  Definition dpse_tf (YT YTm : ytab) (ks : list Fk2) (Dm D : presD)
      : option tfD :=
    match Spec.pi_fk_path_comp.pfc_omap (dpse_gen_img YT YTm ks)
            (Spec.base_instance.inst_gens Dm),
          Spec.pi_fk_path_comp.pfc_omap (dpse_sk_img YT YTm ks)
            (Spec.base_instance.inst_sks Dm) with
    | Some gs, Some ss => Some (Spec.base_transform.Build_transform Dm D gs ss)
    | _, _ => None
    end.

End DeltaPresShiftEqs.

(* The accepted external values of the collage equations of the
   presentation Dm, both sides of each equation, in the order of the
   collage's equation list. *)
Definition dpse_dm_values {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Dm : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : list (Obj * Ty) :=
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage Dm)))
    (flat_map
       (fun e => [Spec.base_collage.ceq_lhs e; Spec.base_collage.ceq_rhs e])
       (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage Dm))).

(* ------------------------------------------------------------------ *)
(* To be proved. Statements only.                                      *)
(* ------------------------------------------------------------------ *)

(* dpse_row on the tables of two parts of pi_inst is pfc_path_row on
   those parts. *)
Definition dpse_row_is_pfc : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (P Pm : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj)
         (ks : list Fk2) (xm : nat),
    dpse_row Fk2_eq_dec (Spec.pi_inst.pp_ytab P) (Spec.pi_inst.pp_ytab Pm) ks xm
    = Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P Pm ks xm.

(* The bridge. Quantifies over the type names (Cls: the external
   classes), the external types and their test, the ten equality tests,
   the decider dY of the representables, the step limit, the mapping M,
   the entities t, tm of T and the path ks from t to tm, and the
   finished runs of y(t) (YT, YA, DO) and y(tm) (YTm, YAm, DOm).
   When T is well formed, S and T have the same typeside, the runs
   finished, dY answers rightly on the entity-side collages of y(t) and
   y(tm), and ks leads from t to tm, then, with D:= dlo_pres DO and
   Dm:= dlo_pres DOm:
     - dpse_tf builds a transform h from Dm to D, and
     - for all terms a, b of Dm with a of sort s in Dm (pu_sort_with
       Dm []) and a = b provable in Dm (pu_eq_with Dm []), h sends a and
       b to terms a', b' (tf_apply) with a' = b' provable in D with
       dpse_dm_values Dm declared, and a' and b' of sort s in that
       theory. *)
Definition delta_pres_shift_eqs : Prop :=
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
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t tm : En2) (ks : list Fk2)
         (YT YTm : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (YA YAm : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO DOm : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj),
    (* T well formed; one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
    (* the run of y(t): tables, type algebra, Delta *)
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t
    = Spec.pi_repr.rr_ok YT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_mapping.map_dst M) tt t))
      YT
    = Spec.base_talg.ta_ok YA ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA
    = Spec.delta_inst.dl_ok DO ->
    (* the run of y(tm) *)
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt tm
    = Spec.pi_repr.rr_ok YTm ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (Spec.base_mapping.map_dst M) tt tm))
      YTm
    = Spec.base_talg.ta_ok YAm ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YTm YAm
    = Spec.delta_inst.dl_ok DOm ->
    (* dY answers rightly for y(t)'s entity-side collage *)
    (forall (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
            (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 unit
                   Empty_set Obj),
       Spec.base_saturate.sat_en_collage
         (Spec.base_instance.inst_sch
            (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
               (Spec.base_mapping.map_dst M) tt t))
         (Spec.base_collage.inst_collage
            (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
               (Spec.base_mapping.map_dst M) tt t))
       = Spec.base_saturate.run_ok Z ->
       dY fuel Z = Spec.base_decide.built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    (* and for y(tm)'s *)
    (forall (Z : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
            (q : Spec.base_decide.question_fn V Ty En2 Sym Fk2 Att2 unit
                   Empty_set Obj),
       Spec.base_saturate.sat_en_collage
         (Spec.base_instance.inst_sch
            (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
               (Spec.base_mapping.map_dst M) tt tm))
         (Spec.base_collage.inst_collage
            (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
               (Spec.base_mapping.map_dst M) tt tm))
       = Spec.base_saturate.run_ok Z ->
       dY fuel Z = Spec.base_decide.built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    (* ks leads from t to tm *)
    Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
      (Spec.base_mapping.map_dst M) t ks = Some tm ->
    exists h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Empty_set Att2)
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Empty_set Att2) Obj,
      dpse_tf Fk2_eq_dec YT YTm ks
        (Spec.delta_inst.dlo_pres DOm) (Spec.delta_inst.dlo_pres DO)
      = Some h
      /\ forall (a b : Spec.base_term.term V Ty Sym Fk1 Att1
                         (Spec.delta_inst.delta_row En1)
                         (Spec.base_talg.talg_gen Empty_set Att2) Obj)
                (s : Ty + En1),
           Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
             (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
             Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres DOm) [] a
           = Some s ->
           Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
             (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
             Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres DOm) [] a b ->
           exists a' b' : Spec.base_term.term V Ty Sym Fk1 Att1
                            (Spec.delta_inst.delta_row En1)
                            (Spec.base_talg.talg_gen Empty_set Att2) Obj,
             Spec.base_transform.tf_apply
               (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
               (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) h a = inl a'
             /\ Spec.base_transform.tf_apply
                  (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) h b = inl b'
             /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                  Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                  Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres DO)
                  (dpse_dm_values java_tys obj_test Ty_eq_dec
                     (Spec.delta_inst.dlo_pres DOm))
                  a' b'
             /\ Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
                  Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                  Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres DO)
                  (dpse_dm_values java_tys obj_test Ty_eq_dec
                     (Spec.delta_inst.dlo_pres DOm))
                  a'
                = Some s
             /\ Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
                  Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                  (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                  Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres DO)
                  (dpse_dm_values java_tys obj_test Ty_eq_dec
                     (Spec.delta_inst.dlo_pres DOm))
                  b'
                = Some s.
