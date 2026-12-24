(* Piece dpf-l-transfer: provability in y(t)'s collage theory of the
   translations g', s' of two terms g, s of Delta_M(y(t)) gives
   provability of g = s in D's collage theory, with external values
   declared.

   The run is the one of delta_pres_decider_faithful
   (Spec/delta_pres_decider_faithful.v), pi_inst.v's pi_prep at an
   entity t of T:
     - YT: the tables of y(t) (pi_repr.v's repr_tables with decider dY,
       step limit fuel, generator tt);
     - YA: y(t)'s type algebra (base_talg.v's talg_of on y(t)'s collage
       and YT);
     - DO: Delta_M of (YT, YA) (delta_inst.v's delta_inst); its
       presentation dlo_pres DO is D.

   The fact: in that setting, for terms g, s of D that have one sort in
   D's collage theory in the empty context, if delta_translate along M
   with YT sends g to g' and s to s', and g' = s' is provable in the
   empty context in y(t)'s collage theory with the accepted external
   values of g' and s' declared (pi_universal.v's pu_term_values over
   y(t)'s collage sorts, pi_inst.v's pi_declare), then g = s is
   provable in the empty context in D's collage theory with declared
   external values (pi_universal.v's pu_eq_with): the accepted external
   values of y(t)'s collage equations (delta_pres_decider_faithful.v's
   dpf_y_values) and the accepted values of g and s.

   Assumptions, all among those of delta_pres_decider_faithful: both
   schemas of M well formed, one typeside, M well formed, the three
   steps of the run finished (repr_tables, talg_of, delta_inst return
   ok), and dY, the decider the run used for y(t)'s tables, answers
   rightly (pi_universal.v's pu_decider_right). The last one is not in
   the source statement dpf_L_transfer; it is the parent's premise
   pu_decider_right... dY (delta_pres_decider_faithful's assumption
   "dY answers rightly"), added to this piece's setting. It is needed: a decider that answers "not
   equal" to every question still lets repr_tables finish on an
   acyclic schema, with rows that T's equations identify left apart;
   y(t)'s collage theory then proves an equation between translations
   that D, built from those tables, does not. M respecting the
   equations of S is not assumed.

   Not here: sort preservation of delta_translate (piece dpf-l-sort); the
   decider's answer to the question; the assembly into
   delta_pres_decider_faithful.

   Statement only; the proof is in Proofs/dpf_l_transfer.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.delta_pres_decider_faithful.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_schema Spec.base_mapping
  Spec.base_saturate Spec.base_saturate_correct Spec.base_sig
  Spec.base_talg Spec.base_schema_check Spec.base_mapping_check Spec.pi_repr
  Spec.delta_inst Spec.pi_inst Spec.pi_universal.

Section DLT.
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
  Definition dlt_Yc :=
    Spec.base_collage.inst_collage
      (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
         (Spec.base_mapping.map_dst M) tt t).

  (* D, the presentation of Delta_M(y(t)). *)
  Definition dlt_D := Spec.delta_inst.dlo_pres DO.

  (* Terms of D (generators delta_row En1, labelled nulls talg_gen) and
     terms of y(t) (generator unit, no labelled nulls). *)
  Definition dlt_tm1 :=
    Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
      (Spec.base_talg.talg_gen Empty_set Att2) Obj.
  Definition dlt_tm2 := Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj.

  (* The setting: M well formed between well-formed schemas over one
     typeside, and the three steps of the run at t finished. *)
  Definition dlt_setting : Prop :=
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
      (Spec.base_mapping.map_dst M) dlt_Yc YT
      = Spec.base_talg.ta_ok YA /\
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M YT YA
      = Spec.delta_inst.dl_ok DO.

  (* dY answers rightly: pi_universal.v's pu_decider_right, with the
     arguments delta_pres_decider_faithful gives it. Assumed here as in
     the parent statement, word for word. *)
  Definition dlt_dY_right : Prop :=
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY.

  (* delta_inst.v's delta_translate along M with YT. *)
  Definition dlt_translate (g : dlt_tm1) :=
    Spec.delta_inst.delta_translate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT g.

  (* g and s have one sort in D's collage theory, empty context. *)
  Definition dlt_qok_D (g s : dlt_tm1) : Prop :=
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage dlt_D)) nil g s.

  (* The accepted external values of g' and s', each with its type, at
     the sorts of y(t)'s collage. *)
  Definition dlt_js (g' s' : dlt_tm2) : list (Obj * Ty) :=
    Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig dlt_Yc)) [g'; s'].

  (* y(t)'s collage theory with those values declared. *)
  Definition dlt_Yth (g' s' : dlt_tm2) :=
    Spec.base_saturate_correct.col_theory
      (Spec.pi_inst.pi_declare dlt_Yc (dlt_js g' s')).

  (* g' = s' provable in that theory, empty context. *)
  Definition dlt_prov_Y (g' s' : dlt_tm2) : Prop :=
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En2_eq_dec (dlt_Yth g' s') nil g' s'.

  (* The transfer, for one choice of the run's data. *)
  Definition dlt_transfer_at : Prop :=
    forall (g s : dlt_tm1) (g' s' : dlt_tm2),
      dlt_setting -> dlt_dY_right -> dlt_qok_D g s ->
      dlt_translate g = Spec.delta_inst.dl_ok g' ->
      dlt_translate s = Spec.delta_inst.dl_ok s' ->
      dlt_prov_Y g' s' ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
        dlt_D
        (Spec.delta_pres_decider_faithful.dpf_y_values
           java_tys obj_test Ty_eq_dec M t) g s.
End DLT.

(* The closed proposition: the transfer for every choice of types,
   type table, class test, equality deciders, fk_var, dY, fuel, M, t,
   YT, YA and DO. *)
Definition dpf_l_transfer : Prop :=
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
    @dlt_transfer_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel
      M t YT YA DO.
