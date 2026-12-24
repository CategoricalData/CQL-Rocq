(* Piece pi-parts-by-prep: each part of Pi_M(I) is fixed by pi_prep at
   its entity.
   pi_inst.v computes Pi_M(I) part by part: for each entity t of T, in
   the order of T's entities, pi_prep computes, without looking at I,
   the tables of y(t), Delta_M(y(t)) and the plan for its labelled
   nulls; then pi_part_of adds the rows, which do depend on I. So:
     - the k-th part of an answer has the k-th entity t of T, and its
       tables, Delta and plan are what pi_prep answers at t
       (pi_parts_fixed);
     - two parts of one answer at the same entity are the same part,
       rows included: an entity listed twice in T gives two copies of
       one part, one at each of its positions;
     - two answers for two instances on S (any generators and labelled
       nulls; computed by pi_inst, or by pi_of_tables from tables, as
       pi_trans.v computes its two sides), with the same mapping, the
       same decider for each y(t), the same step limit and size bound,
       have at each entity of T the same tables of y(t), the same
       Delta_M(y(t)) and the same plan.
   No well-formedness is assumed: these facts hold of every finished
   computation, whatever the inputs, and in particular whether or not
   S or T lists an entity twice.
   Not here: the definitions (pi-inst, pi-trans); I's side, the rows,
   representatives and nulls of I's saturation (pi-inst-sat-finish);
   their use in the functor laws (pi-functor).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.pi_inst.

(* The list parts is, position by position, the entities of T (the
   target schema of M) with what pi_prep answers there: the k-th part
   has the k-th entity t, and pi_prep at t (decider dY for each y(t),
   step limit fuel, size bound size, mapping M) finishes with that
   part's tables of y(t), Delta_M(y(t)) and plan. Gen, Sk and Cls are
   the instance's generators, labelled nulls and external classes;
   pi_prep reads no value of them, they only type its error answers. *)
Definition pi_parts_fixed
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type} (Cls : Type)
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
    (parts : list (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj))
    : Prop :=
  Forall2
    (fun (t : En2)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) =>
       Spec.pi_inst.pp_en P = t
       /\ Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
          = Spec.pi_inst.pi_ok
              (Spec.pi_inst.pp_ytab P,
               (Spec.pi_inst.pp_delta P, Spec.pi_inst.pp_plan P)))
    (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))
    parts.

(* Pi_M(I) from I's tables IT (pi_of_tables, the second step of pi_inst
   and the way pi_trans.v computes its target side): when it finishes
   with answer o, its parts are fixed by pi_prep (pi_parts_fixed), and
   two of its parts at the same entity are equal. *)
Definition pi_parts_by_prep_tables : Prop :=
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
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT
    = Spec.pi_inst.pi_ok o ->
    pi_parts_fixed Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M
      (Spec.pi_inst.po_parts o)
    /\ (forall P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                        Gen Sk Obj,
          In P (Spec.pi_inst.po_parts o) ->
          In P' (Spec.pi_inst.po_parts o) ->
          Spec.pi_inst.pp_en P = Spec.pi_inst.pp_en P' ->
          P = P').

(* The same for Pi_M(I) itself (pi_inst: I saturated, then
   pi_of_tables). *)
Definition pi_parts_by_prep : Prop :=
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
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    pi_parts_fixed Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M
      (Spec.pi_inst.po_parts o)
    /\ (forall P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                        Gen Sk Obj,
          In P (Spec.pi_inst.po_parts o) ->
          In P' (Spec.pi_inst.po_parts o) ->
          Spec.pi_inst.pp_en P = Spec.pi_inst.pp_en P' ->
          P = P').

(* Two lists of parts fixed by pi_prep for the same M, dY, fuel and
   size, one for instances with generators Gen1, labelled nulls Sk1 and
   classes Cls1, the other with Gen2, Sk2, Cls2: a part of the first and
   a part of the second at the same entity have the same tables of
   y(t), the same Delta_M(y(t)) and the same plan. With the two
   propositions above, this covers two answers each computed by pi_inst
   or by pi_of_tables, on any two instances. *)
Definition pi_parts_same_prep : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (Gen1 Sk1 Cls1 Gen2 Sk2 Cls2 : Type)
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
         (parts1 : list (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                           Gen1 Sk1 Obj))
         (parts2 : list (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                           Gen2 Sk2 Obj))
         (P1 : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj)
         (P2 : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj),
    pi_parts_fixed Cls1 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M
      parts1 ->
    pi_parts_fixed Cls2 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M
      parts2 ->
    In P1 parts1 ->
    In P2 parts2 ->
    Spec.pi_inst.pp_en P1 = Spec.pi_inst.pp_en P2 ->
    Spec.pi_inst.pp_ytab P1 = Spec.pi_inst.pp_ytab P2
    /\ Spec.pi_inst.pp_delta P1 = Spec.pi_inst.pp_delta P2
    /\ Spec.pi_inst.pp_plan P1 = Spec.pi_inst.pp_plan P2.
