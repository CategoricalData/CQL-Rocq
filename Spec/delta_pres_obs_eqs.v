(* Piece delta-pres-obs-eqs: Delta_M(y(t))'s presentation proves y(t)'s
   type-algebra equations, among them T's observation equations at each
   row of y(t).
   A bridge fact about definitions, with no paper item of its
   own. For a mapping M: S -> T and an entity t of T, pi_inst.v
   (Spec.pi_inst.pi_prep) builds at t: the tables YT of y(t)
   (Spec.pi_repr.repr_tables, one generator tt of entity t), y(t)'s type
   algebra YA (Spec.base_talg.talg_of on T = map_dst M), and
   Delta_M(y(t)) as Spec.delta_inst.delta_inst M YT YA = dl_ok DO. Its
   presentation D:= dlo_pres DO is over S. D's labelled nulls are YA's
   generators; YA's equations enter D's equation list embedded by
   delta_embed (and are left out when the two sides are the same term).
   Stated, in D's theory as Spec.pi_universal.pu_eq_with reads it (D's
   collage with the accepted external values of the two terms declared,
   empty context, no extra declared values):
     (a) delta_pres_talg_eqs: every equation (l, r) of talg_eqs YA
         embeds (delta_embed) as two terms a, b over S that are provably
         equal in D;
     (b) delta_pres_obs_eqs: for every equation forall (v: en).
         lhs = rhs of T whose left side is not entity-sorted (an
         observation equation), and every term w of y(t) whose row
         (talg_nf on YT) is a row x of en: both sides, v replaced by w,
         translate (trans_x on YT) and embed, and the two results are
         provably equal in D. With w = t_gen tt this is the row
         sat_gen YT tt that pi_inst.v's pi_att_one reads the nulls
         inr (xg, att) at;
     (c) delta_pres_obs_eqs_prep: (a) and (b) in the terms of pi_prep:
         when pi_prep at t finishes with (YT, (DO, pl)), (b) holds for
         YT and DO, and (a) for the type algebra dlo_talg DO.
   Hypotheses: T well formed (sch_wf), S and T on the same typeside, the
   runs finished. As in Spec.pi_universal.pu_setting_pi.
   Not here: which part of pi_inst's answer is pi_prep's at which entity
   (pi-parts-by-prep); evaluating T's equation from a Pi row through
   po_fks and po_atts (pi-fk-target-sound, pi-fk-path-comp); carrying
   provability in D along a transform into I (prov-eq-transform-cong);
   the decider of D (delta-pres-decider-faithful); path equations.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.delta_inst Spec.pi_repr Spec.pi_inst Spec.pi_universal.

Set Warnings "-register-all".

(* "The terms l and r of a type algebra (generators: nulls Empty_set,
   attributes Att2) embed (delta_embed) as terms a and b over S, and a
   and b are provably equal in D" (empty context; D's collage with the
   accepted external values of a and b declared, no other values). *)
Definition dpoe_proves
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    (l r : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj) : Prop :=
  exists a b : Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Empty_set Att2) Obj,
    Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj l
      = Spec.delta_inst.dl_ok a
    /\ Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj r
      = Spec.delta_inst.dl_ok b
    /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
         (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
         Obj_eq_dec En1_eq_dec D [] a b.

(* "Every observation equation of T at every term of y(t) whose row is a
   row of the equation's entity is proved by D": for e in sch_eqs T with
   a left side that is not entity-sorted, and w a term of y(t) whose row
   on YT is x, x a row of e's entity, both sides with e's variable
   replaced by w translate (trans_x on YT) to l and r, and l, r are
   proved by D (dpoe_proves). *)
Definition dpoe_obs_eqs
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
    (sc : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
    (D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen Empty_set Att2) Obj) : Prop :=
  forall (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)
         (w : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj)
         (x : nat),
    In e (Spec.base_schema.sch_eqs sc) ->
    Spec.base_saturate.sch_side_is_entity (Spec.base_schema.sch_eq_lhs e) = false ->
    Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT w = Some x ->
    In x (Spec.base_saturate.sat_en En2_eq_dec YT (Spec.base_schema.sch_eq_en e)) ->
    exists l r : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj,
      Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT
        (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var e) w
           (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_lhs e)))
      = Spec.base_talg.ta_ok l
      /\ Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT
           (Spec.base_talg.subst1 V_eq_dec (Spec.base_schema.sch_eq_var e) w
              (Spec.base_collage.col_sch_lift (Spec.base_schema.sch_eq_rhs e)))
         = Spec.base_talg.ta_ok r
      /\ @dpoe_proves V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
           java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec D l r.

(* ------------------------------------------------------------------ *)
(* To be proved. Statements only.                                      *)
(* Each quantifies over: the type names (Cls: the external classes;   *)
(* in (c) also Gen and Sk, I's generators and labelled nulls, which    *)
(* pi_prep reads no value of: they only type its error answers), the  *)
(* external types and their test, the ten equality tests, the decider *)
(* dY of y(t), the step limit, the mapping M and the entity t of T.    *)
(* ------------------------------------------------------------------ *)

(* (a) Every equation of y(t)'s type algebra is proved by D. When T is
   well formed, S and T have the same typeside, y(t)'s tables YT, its
   type algebra YA and Delta_M (YT, YA) = DO were built, then every
   (l, r) in talg_eqs YA embeds as terms provably equal in
   D:= dlo_pres DO. *)
Definition delta_pres_talg_eqs : Prop :=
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
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj)
         (l r : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj),
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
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
    In (l, r) (Spec.base_talg.talg_eqs YA) ->
    @dpoe_proves V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec
      (Spec.delta_inst.dlo_pres DO) l r.

(* (b) T's observation equations at each row of y(t), in the form the
   consumer reads them: under the hypotheses of (a), for every
   observation equation e of T and every term w of y(t) whose row on YT
   is a row of e's entity, both sides at w translate and embed as terms
   provably equal in D:= dlo_pres DO (dpoe_obs_eqs). *)
Definition delta_pres_obs_eqs : Prop :=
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
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (YA : Spec.base_talg.talg V Ty Sym Empty_set Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj),
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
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
    @dpoe_obs_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M) YT (Spec.delta_inst.dlo_pres DO).

(* (c) The same in the terms of pi_prep, the form pi_inst's parts are
   made from (pp_ytab, pp_delta). When T is well formed, S and T have
   the same typeside, and pi_prep at t finishes with (YT, (DO, pl)),
   then, for D:= dlo_pres DO,
     (1) every equation (l, r) of the type algebra dlo_talg DO embeds as
         terms provably equal in D;
     (2) T's observation equations at each row of y(t) are proved by D
         (dpoe_obs_eqs on YT). *)
Definition delta_pres_obs_eqs_prep : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj)
         (pl : list (Spec.base_talg.talg_gen Empty_set Att2
                     * option (Spec.base_term.term V Ty Sym Fk1 Att1
                                 (Spec.delta_inst.delta_row En1)
                                 (Spec.base_talg.talg_gen Empty_set Att2) Obj))),
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
      = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M) ->
    Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
    = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
    (* (1) *)
    (forall l r : Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj,
       In (l, r) (Spec.base_talg.talg_eqs (Spec.delta_inst.dlo_talg DO)) ->
       @dpoe_proves V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
         java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec
         (Spec.delta_inst.dlo_pres DO) l r)
    (* (2) *)
    /\ @dpoe_obs_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
         java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
         (Spec.base_mapping.map_dst M) YT (Spec.delta_inst.dlo_pres DO).
