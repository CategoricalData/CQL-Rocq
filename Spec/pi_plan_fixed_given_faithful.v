(* Piece pi-plan-fixed-given-faithful: at a finished run of pi_inst,
   each labelled null the plan fixes is provably equal to its plan term
   in Delta_M(y(t)), with y(t)'s accepted external values declared,
   GIVEN a premise on y(t)'s decider that the caller must show.
   The run is pi_inst.v's pi_inst with answer pi_ok o. Each part P of o
   was built at an entity t = pp_en P of T: its Delta_M(y(t)) is
   pp_delta P (presentation D = dlo_pres (pp_delta P)) and its plan is
   pp_plan P. An entry (g, Some s) of the plan says that the search
   found the term s and D's decider answered "equal" to t_sk g = s.
   Stated here:
     ppf_delta_faithful            THE PREMISE THE CALLER MUST SHOW
                                   (open border; no source promises
                                   it): when D's decider, as pi_prep
                                   builds it, answers d_equal to a
                                   question the plan asks (empty
                                   context, a labelled null t_sk g of D
                                   on the left, t_sk g and s of one
                                   sort in D's collage theory), then
                                   t_sk g = s is provable in D with
                                   y(t)'s accepted external values
                                   declared. Taken under the setting
                                   conditions: both schemas of M well
                                   formed, one typeside, M well formed,
                                   dY answers rightly.
     pi_plan_fixed_given_faithful  under those setting conditions, the
                                   premise and the run: for every part
                                   P of o and every entry (g, Some s) of
                                   pp_plan P, t_sk g = s is provable in
                                   D with ppf_y_values M (pp_en P)
                                   declared (pu_eq_with).
   ppf_y_values is pi_plan_fixed_provable.v's, used by its full name.
   Not here: whether the premise holds (that is a question about which
   promise y(t)'s decider makes on Delta_M(y(t))); the image of a fixed
   null under a kept transform (pi_plan_fixed_provable.v).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_saturate
  Spec.base_saturate_correct Spec.base_schema Spec.base_schema_check
  Spec.base_instance Spec.base_mapping Spec.base_mapping_check
  Spec.base_talg Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.pi_universal Spec.pi_plan_fixed_provable.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The premise. A parameterised proposition, not a claim of this file. *)
(* ------------------------------------------------------------------ *)

(* THE CALLER MUST SHOW THIS. No source gives it.
   For the decider dY, the step limit fuel, the mapping M and fk_var:
   if both schemas of M are well formed, M is over one typeside, M is
   well formed (with fk_var) and dY answers rightly (pu_decider_right),
   then at every entity t of T whose three steps of pi_prep finish
   (y(t)'s tables YT, its type algebra YA, Delta_M with answer DO,
   presentation D = dlo_pres DO), for every labelled null g of D (an
   entry (g, ty) of inst_sks D) and every term s of D such that t_sk g
   and s have one sort in D's collage theory in the empty context
   (question_ok), if D's decider as pi_prep builds it (delta_question
   along M with YT, put to dY built on y(t)'s collage with step limit
   fuel) answers d_equal to t_sk g = s in the empty context, then
   t_sk g = s is provable in D's collage theory with ppf_y_values M t
   declared, and the accepted values of t_sk g and s (pu_eq_with). *)
Definition ppf_delta_faithful
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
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
    : Prop :=
  (* M is a well-formed mapping between well-formed schemas over one
     typeside (conjuncts of pu_setting_pi). *)
  Spec.base_schema_check.sch_wf java_tys obj_test
    (Spec.base_mapping.map_src M) ->
  Spec.base_schema_check.sch_wf java_tys obj_test
    (Spec.base_mapping.map_dst M) ->
  Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
    = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
  Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
  (* dY answers rightly (conjunct of pu_setting_pi). *)
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
  forall (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit
                 Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2
                 Obj)
         (g : Spec.base_talg.talg_gen Empty_set Att2)
         (ty : Ty)
         (s : Spec.base_term.term V Ty Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj),
    (* pi_prep's run at t: y(t)'s tables, its type algebra, Delta. *)
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t
      = Spec.pi_repr.rr_ok YT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
      YT
      = Spec.base_talg.ta_ok YA ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      M YT YA
      = Spec.delta_inst.dl_ok DO ->
    (* g is a labelled null of D, at type ty *)
    In (g, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)) ->
    (* t_sk g and s have one sort in D's collage theory, empty context *)
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.delta_inst.dlo_pres DO)))
      [] (Spec.base_term.t_sk V Ty Sym Fk1 Att1
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s ->
    (* D's decider, as pi_prep builds it, answers "equal", empty context *)
    Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
      (Spec.base_decide.ask
         (dY fuel
            (Spec.base_collage.inst_collage
               (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))))
      [] (Spec.base_term.t_sk V Ty Sym Fk1 Att1
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s
      = Spec.base_decide.d_equal ->
    (* t_sk g = s is provable in D with y(t)'s accepted values declared *)
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.delta_inst.dlo_pres DO)
      (Spec.pi_plan_fixed_provable.ppf_y_values java_tys obj_test Ty_eq_dec
         M t)
      (Spec.base_term.t_sk V Ty Sym Fk1 Att1
         (Spec.delta_inst.delta_row En1)
         (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_plan_fixed_given_faithful.v).           *)
(* Statement only.                                                     *)
(* ------------------------------------------------------------------ *)

(* Plan-fixed nulls, in Delta_M(y(t)). If both schemas of M are well
   formed, M is over one typeside, M is well formed, dY answers
   rightly, the caller's premise ppf_delta_faithful holds for dY, fuel,
   M and fk_var (THE CALLER MUST SHOW IT; no source gives it), and
   pi_inst finishes with answer o, then for every part P of o and every
   entry (g, Some s) of P's plan, t_sk g = s is provable in
   D = dlo_pres (pp_delta P) with ppf_y_values M (pp_en P) declared,
   and the accepted values of t_sk g and s (pu_eq_with). *)
Definition pi_plan_fixed_given_faithful : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (g : Spec.base_talg.talg_gen Empty_set Att2)
         (s : Spec.base_term.term V Ty Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Obj),
    (* M is a well-formed mapping between well-formed schemas over one
       typeside (conjuncts of pu_setting_pi) *)
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_src M) ->
    Spec.base_schema_check.sch_wf java_tys obj_test
      (Spec.base_mapping.map_dst M) ->
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* dY answers rightly (conjunct of pu_setting_pi) *)
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
    (* the caller's premise on D's decider: THE CALLER MUST SHOW IT *)
    ppf_delta_faithful java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec fk_var dY fuel M ->
    (* Pi_M(I) finished with answer o *)
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    In (g, Some s) (Spec.pi_inst.pp_plan P) ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
      (Spec.pi_plan_fixed_provable.ppf_y_values java_tys obj_test Ty_eq_dec
         M (Spec.pi_inst.pp_en P))
      (Spec.base_term.t_sk V Ty Sym Fk1 Att1
         (Spec.delta_inst.delta_row En1)
         (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s.
