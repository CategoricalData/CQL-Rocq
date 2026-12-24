(* Piece sigma-talg-presents-repr: at a represented instance, the type
   algebra talg_of builds presents the observables.

   At the instance y(c) = repr_inst S g c (one generator g of entity c,
   no labelled nulls, no equations), once saturation and talg_of have
   finished, an observable t on c (a term of type sort in the context
   (v: c)) is read in the tables by putting g for v and translating
   with trans_x. This piece states three facts about that reading:
     (tot)   it is defined, and has the observable's type in the type
             algebra;
     (back)  every type-algebra term of a type is the reading of some
             observable of that type;
     (faith) two readings are provably equal in the type algebra exactly
             when the two observables are provably equal over the schema
             in the context (v: c).
   The same three facts on the target side: the type algebra of
   Sigma_M(y c), as sigma_tables returns it, read against observables
   on c2 = F c over M's target.

   The readings and the six facts are written here as the consumer
   (Proofs/sigma_types_iff.v, section ReprBridges) writes them, with
   the same bodies, so a proof of the statements below can be used there
   after unfolding.

   Not here: c has an image (br_img), translation along M (br_tr_sorted,
   br_tr_eq), the canonical map on readings (br_commute), saturation
   correctness, arbitrary instances.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_mapping
  Spec.base_collage Spec.base_decide Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.sigma_tables Spec.base_schema_check
  Spec.base_mapping_check Spec.sigma_types_iff.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* As in the consumer: the eight type arguments of t_gen are left for
   Coq to fill in. *)
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* Readings, sorts, equalities and the six facts (as in ReprBridges).  *)
(* ------------------------------------------------------------------ *)

Section ReprBridges.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj.
  Variable o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  (* Read the observable t on c in I's tables: g for v, then trans_x. *)
  Definition rdS (v : V) (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) :=
    Spec.base_talg.trans_x Fk1_eq_dec Gen_eq_dec TI
      (Spec.base_talg.subst1 V_eq_dec v (Spec.base_term.t_gen g)
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) t)).

  (* Read the observable u (over M's target) in Sigma_M I's tables. *)
  Definition rdT (v : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :=
    Spec.base_talg.trans_x Fk2_eq_dec Gen_eq_dec (Spec.sigma_tables.sgt_out_tables o)
      (Spec.base_talg.subst1 V_eq_dec v (Spec.base_term.t_gen g)
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) u)).

  (* Sorts and provable equality of observables: on c over M's source,
     on c2 over M's target, in the context (v: c) resp. (v: c2). *)
  Definition sortS (v : V) t :=
    Spec.sigma_types_iff.obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_mapping.map_src M) v c t.
  Definition sortT (v : V) (c2 : En2) u :=
    Spec.sigma_types_iff.obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec En2_eq_dec (Spec.base_mapping.map_dst M) v c2 u.
  Definition eqS (v : V) t t' :=
    Spec.sigma_types_iff.obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_mapping.map_src M) v c t t'.
  Definition eqT (v : V) (c2 : En2) u u' :=
    Spec.sigma_types_iff.obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec En2_eq_dec (Spec.base_mapping.map_dst M) v c2 u u'.

  (* Sorts and provable equality of closed type-algebra terms: in AI
     (with the typeside of y(c)'s schema) and in Sigma_M I's type
     algebra (with the typeside of M's target). *)
  Definition sortI s :=
    Spec.sigma_types_iff.talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
      Sk_eq_dec Obj_eq_dec
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c)))
      AI s.
  Definition sortJ w :=
    Spec.sigma_types_iff.talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
      Sk_eq_dec Obj_eq_dec
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M))
      (Spec.sigma_tables.sgt_out_talg o) w.
  Definition eqI s s' :=
    Spec.sigma_types_iff.talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
      Sk_eq_dec Obj_eq_dec
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c)))
      AI s s'.
  Definition eqJ w w' :=
    Spec.sigma_types_iff.talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
      Sk_eq_dec Obj_eq_dec
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M))
      (Spec.sigma_tables.sgt_out_talg o) w w'.

  (* (tot), source: reading in I's tables is total and keeps the type. *)
  Definition br_tot_S : Prop :=
    forall v tau t, sortS v t = Some (inl tau) ->
      exists s, rdS v t = Spec.base_talg.ta_ok s /\ sortI s = Some (inl tau).

  (* (tot), target: reading in Sigma_M I's tables is total and keeps the
     type, for observables on the image c2 of c. *)
  Definition br_tot_T : Prop :=
    forall c2 v tau u, Spec.base_mapping.map_en_img En1_eq_dec M c = Some c2 ->
      sortT v c2 u = Some (inl tau) ->
      exists w, rdT v u = Spec.base_talg.ta_ok w /\ sortJ w = Some (inl tau).

  (* (back), source: every term of I's type algebra of type tau is the
     reading of an observable on c of type tau. *)
  Definition br_back_S : Prop :=
    forall v tau s, sortI s = Some (inl tau) ->
      exists t, sortS v t = Some (inl tau) /\ rdS v t = Spec.base_talg.ta_ok s.

  (* (back), target: every term of Sigma_M I's type algebra of type tau
     is the reading of an observable on c2 of type tau. *)
  Definition br_back_T : Prop :=
    forall c2 v tau w, Spec.base_mapping.map_en_img En1_eq_dec M c = Some c2 ->
      sortJ w = Some (inl tau) ->
      exists u, sortT v c2 u = Some (inl tau) /\ rdT v u = Spec.base_talg.ta_ok w.

  (* (faith), source: readings are provably equal in I's type algebra
     exactly when the observables are provably equal over M's source in
     the context (v: c). *)
  Definition br_faith_S : Prop :=
    forall v tau t t' s s',
      sortS v t = Some (inl tau) -> sortS v t' = Some (inl tau) ->
      rdS v t = Spec.base_talg.ta_ok s -> rdS v t' = Spec.base_talg.ta_ok s' ->
      (eqS v t t' <-> eqI s s').

  (* (faith), target: the same for Sigma_M I and M's target at c2. *)
  Definition br_faith_T : Prop :=
    forall c2 v tau u u' w w', Spec.base_mapping.map_en_img En1_eq_dec M c = Some c2 ->
      sortT v c2 u = Some (inl tau) -> sortT v c2 u' = Some (inl tau) ->
      rdT v u = Spec.base_talg.ta_ok w -> rdT v u' = Spec.base_talg.ta_ok w' ->
      (eqT v c2 u u' <-> eqJ w w').

End ReprBridges.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_talg_presents_repr.v). Statements.   *)
(* ------------------------------------------------------------------ *)

(* Source side. M's source is well formed, c is one of its entities,
   the decider dI answers rightly whenever it is built, and y(c)
   saturated to TI with type algebra AI: then (tot), (back) and (faith)
   hold for readings in TI. *)
Definition sigma_talg_presents_repr_src : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj),
    (* M's source is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M) ->
    (* the source decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
    (* c is an entity of M's source *)
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    (* y(c) saturated to TI *)
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.base_saturate.run_ok TI ->
    (* its type algebra is AI *)
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch
         (Spec.sigma_types_iff.repr_inst (Sk := Sk) (Spec.base_mapping.map_src M) g c))
      (Spec.base_collage.inst_collage
         (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c))
      TI
      = Spec.base_talg.ta_ok AI ->
    br_tot_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI
    /\ br_back_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI
    /\ br_faith_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI.

(* Target side. M's target is well formed, M has the right shape, the
   decider dJ answers rightly whenever it is built, and Sigma along M of
   y(c) finished with o: then (tot), (back) and (faith) hold for
   readings in o's tables, against observables on the image c2 of c. *)
Definition sigma_talg_presents_repr_tgt : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelJ : nat)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* M's target is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M) ->
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* the target decider answers rightly whenever it is built *)
    Spec.sigma_types_iff.col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    (* Sigma along M of y(c) finished with o *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv dJ fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c)
      = Spec.sigma_tables.sgt_ok o ->
    br_tot_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o
    /\ br_back_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o
    /\ br_faith_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.

(* Both sides at once, under exactly the hypotheses of the consumer's
   sigma_repr_bridges: the setting of sigma-types-iff, c an entity of
   M's source, and the runs on y(c) finished. The six facts in the
   consumer's order (repr_bridges). *)
Definition sigma_talg_presents_repr : Prop :=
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
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI fuelJ : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    Spec.sigma_types_iff.sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.sigma_types_iff.runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv dI dJ fuelI fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c) TI AI o ->
    br_tot_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI
    /\ br_tot_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o
    /\ br_back_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI
    /\ br_back_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o
    /\ br_faith_S V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI
    /\ br_faith_T V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g o.
