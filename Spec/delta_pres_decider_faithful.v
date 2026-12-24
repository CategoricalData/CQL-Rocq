(* Piece delta-pres-decider-faithful: when the decider of
   Delta_M(y(t)) answers "equal", the equation is provable from
   Delta_M(y(t))'s presentation.
   The run is pi_inst.v's pi_prep at an entity t of T:
     - YT: the tables of y(t) (pi_repr.v's repr_tables, decider dY,
       step limit fuel, generator tt);
     - YA: y(t)'s type algebra (base_talg.v's talg_of on y(t)'s
       collage and YT);
     - DO: Delta_M of (YT, YA) (delta_inst.v's delta_inst), whose
       presentation dlo_pres DO is D;
     - the question: delta_inst.v's delta_question along M with YT, put
       to dY built on y(t)'s collage with the same step limit (pi_prep's
       qJ).
   The fact: for any context c (delta_question does not look at it) and
   any terms g, s that have one sort in D's collage theory in the empty
   context, if the question answers d_equal then g = s is provable in
   the empty context in D's collage theory with external values
   declared (pi_universal.v's pu_eq_with): the accepted external values
   of y(t)'s collage equations (dpf_y_values), and the accepted values
   of g and s.
   Why these values: in CQL, Delta's decider is y(t)'s decider on the
   translated terms (DeltaInstance.java line 73), and, with
   prover_allow_fresh_constants, the values of each question are added
   as constants before it is answered (KBtoDP.java lines 63-68 and
   84-97). Translation passes an external value on unchanged
   (DeltaAlgebra.java lines 44-45), so the question's values are those
   of g and s, plus any in M's attribute terms. The y(t) values come
   from the assumption, not from Java: pu_decider_right is about the
   theory of y(t)'s collage, which gives a sort to every external value
   of y(t)'s collage equations (base_collage.v's kb_obj_entries). D's
   own equations may not mention such a value (an equation at an entity
   of T that M does not reach, or one with two identical sides, which
   neither base_talg.v's trans_eq nor Instance.java's eqs keeps); in
   y(t)'s theory that value is a term, and it can inhabit a type that
   has no other ground term. When y(t)'s equations hold no accepted
   external value and g, s hold none, the conclusion is D's own
   presentation theory (pi_dec_collage D [] = inst_collage D).
   What is not claimed about Java CQL: its decider answers type-side
   questions with dp_ty (InitialAlgebra.java line 417), built over the
   type algebra and the typeside only (lines 165-167, 257-259), so a
   value that only y(t)'s schema equations mention never reaches it.
   On such an input Java CQL answers "not equal" on an equation that
   y(t)'s collage theory proves (a Java CQL run on a small example:
   Transform.java refuses c = d as "not provable in the target
   instance"), so there Java's decider does not meet pu_decider_right.
   The statement covers every decider that meets pu_decider_right; it
   does not claim that Java's decider meets it.
   Scope: CQL's default prover_allow_fresh_constants = true
   (CqlOptions.java line 292), with a CQL prover that accepts fresh
   constants (FreeProver, CongruenceProverUniform, ProgramProver;
   CompletionProver refuses them, CompletionProver.java line 91). That
   is the setting in which y(t)'s theorem prover answers with a question's
   values added, and the question's values in the declared list are
   chosen for it. With
   the option false, KBtoDP's dealWithNew raises an error (KBtoDP.java
   line 96) on every question whose sides still differ after
   simplification; with completion it raises one when a question's
   value is not yet in the theorem prover's signature. The statement
   itself asks only that dY answers rightly, whatever theorem prover dY
   stands for.
   Assumptions: both schemas well formed, one typeside, M well formed,
   dY answers rightly (pu_decider_right), and the three steps of the
   run finished. M respecting the equations of S is not assumed.
   Not here: the converse (provable gives "equal"), conservativity of
   declared external values, congruence for transforms.*)

From CqlCoq Require Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_collage Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_saturate_correct Spec.base_talg Spec.base_schema_check
  Spec.base_mapping_check Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.pi_universal.
From Stdlib Require Import List.
Import ListNotations.

(* The external values y(t)'s collage equations hold, each with its
   type, that the class test accepts at a type of y(t)'s typeside
   (pi_universal.v's pu_term_values, on both sides of each equation in
   order). y(t) is pi_repr.v's repr_pres (map_dst M) tt t, as pi_prep
   builds it. These are the values y(t)'s collage theory, the theory
   pu_decider_right is about, gives a sort to (base_collage.v's
   kb_obj_entries; CQL's Collage.java toKbObj, lines 483-490, does the
   same for a theorem prover built on a collage), less any the class test
   refuses (Term.java lines 378-395). This is not a claim that Java
   CQL's decider for y(t) holds these values: it answers type-side
   questions with dp_ty, built over the type algebra and the typeside
   only (InitialAlgebra.java lines 165-167, 417). *)
Definition dpf_y_values
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (t : En2) : list (Obj * Ty) :=
  let Yc := Spec.base_collage.inst_collage
              (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set
                 Obj (Spec.base_mapping.map_dst M) tt t) in
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig Yc))
    (flat_map (fun e => [Spec.base_collage.ceq_lhs e;
                         Spec.base_collage.ceq_rhs e])
              (Spec.base_collage.col_eqs Yc)).

Definition delta_pres_decider_faithful : Prop :=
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
                 Obj)
         (c : Spec.base_decide.dp_ctx V Ty En1)
         (g s : Spec.base_term.term V Ty Sym Fk1 Att1
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Empty_set Att2) Obj),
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
    (* g and s have one sort in D's collage theory, empty context. *)
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.delta_inst.dlo_pres DO)))
      nil g s ->
    (* D's decider, as pi_prep builds it, answers "equal". *)
    Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
      Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
      (Spec.base_decide.ask
         (dY fuel
            (Spec.base_collage.inst_collage
               (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))))
      c g s
      = Spec.base_decide.d_equal ->
    (* g = s is provable in D's collage theory with y(t)'s accepted
       external values declared, and those of g and s. *)
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      (Spec.delta_inst.dlo_pres DO)
      (dpf_y_values java_tys obj_test Ty_eq_dec M t) g s.
