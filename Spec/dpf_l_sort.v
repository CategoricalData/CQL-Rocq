(* Piece dpf-l-sort: delta_translate keeps sorts. Two terms g, s of
   Delta_M(y(t)) that have one sort in D's collage theory, empty
   context, translate (delta_translate along M with y(t)'s tables) to
   terms g', s' that have one sort in y(t)'s collage theory, empty
   context, with the accepted external values of g' and s' declared.

   The run is the one of delta_pres_decider_faithful
   (Spec/delta_pres_decider_faithful.v), pi_inst.v's pi_prep at an
   entity t of T:
     - YT: the tables of y(t) (pi_repr.v's repr_tables with decider dY,
       step limit fuel, generator tt);
     - YA: y(t)'s type algebra (base_talg.v's talg_of on y(t)'s collage
       and YT);
     - DO: Delta_M of (YT, YA) (delta_inst.v's delta_inst); its
       presentation dlo_pres DO is D.

   The fact: in that setting, for terms g, s of D with
   base_decide_sound.v's question_ok in D's collage theory and the
   empty context, if delta_translate sends g to g' and s to s', then
   question_ok holds for g', s' in the empty context in the collage
   theory of y(t)'s collage with the accepted external values of g' and
   s' declared (pi_universal.v's pu_term_values over y(t)'s collage
   sorts, pi_inst.v's pi_declare).

   Assumptions, all from the setting of delta_pres_decider_faithful:
   both schemas of M well formed, one typeside, M well formed, and the
   three steps of the run finished (repr_tables, talg_of, delta_inst
   return ok). dY is the decider the run used for y(t)'s tables; no
   assumption is made about its answers here.

   The statement does not say which sort g', s' share; only that they
   share one (question_ok is "ctx_declared and a common sort").

   Not here: provability (piece dpf-l-transfer); the decider's answers;
   the assembly into delta_pres_decider_faithful.

   Statement only; the proof goes in Proofs/dpf_l_sort.v.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_schema Spec.base_mapping
  Spec.base_saturate Spec.base_saturate_correct Spec.base_sig
  Spec.base_talg Spec.base_schema_check Spec.base_mapping_check Spec.pi_repr
  Spec.delta_inst Spec.pi_inst Spec.pi_universal.

Section DLS.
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

  (* y(t)'s collage: the collage of pi_repr.v's repr_pres (map_dst M) tt t. *)
  Definition dls_Yc :=
    Spec.base_collage.inst_collage
      (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
         (Spec.base_mapping.map_dst M) tt t).

  (* D, the presentation of Delta_M(y(t)). *)
  Definition dls_D := Spec.delta_inst.dlo_pres DO.

  (* Terms of D (generators delta_row En1, labelled nulls talg_gen) and
     terms of y(t) (generator unit, no labelled nulls). *)
  Definition dls_tm1 :=
    Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
      (Spec.base_talg.talg_gen Empty_set Att2) Obj.
  Definition dls_tm2 := Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj.

  (* The setting: M well formed between well-formed schemas over one
     typeside, and the three steps of the run at t finished. *)
  Definition dls_setting : Prop :=
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_src M) /\
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_dst M) /\
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) /\
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M /\
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t
      = Spec.pi_repr.rr_ok YT /\
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) dls_Yc YT
      = Spec.base_talg.ta_ok YA /\
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M YT YA
      = Spec.delta_inst.dl_ok DO.

  (* delta_inst.v's delta_translate along M with YT. *)
  Definition dls_translate (g : dls_tm1) :=
    Spec.delta_inst.delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT g.

  (* g and s have one sort in D's collage theory, empty context. *)
  Definition dls_qok_D (g s : dls_tm1) : Prop :=
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage dls_D)) nil g s.

  (* The accepted external values of g' and s', each with its type, at
     the sorts of y(t)'s collage. *)
  Definition dls_js (g' s' : dls_tm2) : list (Obj * Ty) :=
    Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig dls_Yc)) [g'; s'].

  (* y(t)'s collage theory with those values declared. *)
  Definition dls_Yth (g' s' : dls_tm2) :=
    Spec.base_saturate_correct.col_theory
      (Spec.pi_inst.pi_declare dls_Yc (dls_js g' s')).

  (* Sort preservation, for one choice of the run's data. *)
  Definition dls_sort_at : Prop :=
    forall (g s : dls_tm1) (g' s' : dls_tm2),
      dls_setting -> dls_qok_D g s ->
      dls_translate g = Spec.delta_inst.dl_ok g' ->
      dls_translate s = Spec.delta_inst.dl_ok s' ->
      Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
        (dls_Yth g' s') nil g' s'.
End DLS.

(* The closed proposition: sort preservation for every choice of types,
   type table, class test, equality deciders, fk_var, dY, fuel, M, t,
   YT, YA and DO. *)
Definition dpf_l_sort : Prop :=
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
    @dls_sort_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel
      M t YT YA DO.
