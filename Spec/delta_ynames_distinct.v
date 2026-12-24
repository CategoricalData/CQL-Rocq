(* delta-ynames-distinct.

   Bridge: if neither schema of M lists an entity twice, Delta_M(y(t))
   (as Pi computes it at an entity t of M's target) has distinct
   generator names, distinct labelled-null names, and its plan lists
   each free null once.

   Why it should hold (for the reader; the proof is elsewhere):
     - the generators of Delta_M(y(t)) are delta_rows: for each entity
       en of S = map_src M in order, the pairs (en, x) for x in
       sat_en YT (M en). A repeated en in sch_ens S would repeat them;
       the row ids x of one entity are listed once, because saturation
       gives each new row the fresh id st_fresh and then moves st_fresh
       on (base_saturate.v, add);
     - the labelled nulls are talg_sks of y(t)'s type algebra, which is
       talg_gens: no inl part (y(t) has no labelled nulls; Sk is
       Empty_set), then, for each entity of T = map_dst M in order,
       each row x of it and each attribute att of atts_from (filtered
       from first_keys, so each attribute once), the name inr (x, att).
       A repeated entity of T would repeat them; rows of different
       entities have different ids;
     - the plan is pi_map over inst_sks in order, keeping each null's
       name as the first component, and pi_free keeps a sub-list of
       those names.

   Nothing CQL can show on its own: CQL holds these as maps. *)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_decide Spec.base_saturate
  Spec.base_talg Spec.base_term Spec.delta_inst Spec.pi_inst.

(* The core fact, at pi_prep: whenever pi_prep at an entity t of M's
   target finishes with the tables YT of y(t), Delta_M(y(t)) as DO, and
   the plan pl, and neither M's source nor M's target lists an entity
   twice, then the generator names of DO's presentation are pairwise
   distinct, its labelled-null names are pairwise distinct, and the
   free nulls of pl are pairwise distinct. *)
Definition delta_ynames_distinct_prep : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
    Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
    = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    List.NoDup (map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DO)))
    /\ List.NoDup (map fst (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)))
    /\ List.NoDup (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl).

(* The same fact for a part of an answer, in the consumers' terms:
   whenever Pi_M(I) finishes with answer o, neither M's source nor M's
   target lists an entity twice, and P is a part of o, then
   Delta_M(y(t)) of P has pairwise distinct generator names and
   pairwise distinct labelled-null names, and P's plan has pairwise
   distinct free nulls. *)
Definition delta_ynames_distinct : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    In P (Spec.pi_inst.po_parts o) ->
    List.NoDup (map fst (Spec.base_instance.inst_gens
                           (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))
    /\ List.NoDup (map fst (Spec.base_instance.inst_sks
                              (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))
    /\ List.NoDup (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
                     (Spec.pi_inst.pp_plan P)).
