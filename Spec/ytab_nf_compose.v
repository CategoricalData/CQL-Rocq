(* Piece ytab-nf-compose: two bridge facts about the tables of the
   representable instances y(t) (pi-repr's repr_tables: saturation of
   repr_pres, the presentation with one generator and no equations), with
   no paper item of their own.
     (a) ytab_nf_repr: every row x of y(t)'s tables at an entity e has a
         representative, and talg_nf finds the row x for it.
     (b) ytab_nf_compose: y(p) on the tables composes along ks ++ [k].
         Take a row of y(t_n) with representative rep. Put k(generator)
         for its generator (pi_shift k), read the term as a row xm of
         y(t_m), and take that row's representative rep'. Then putting
         ks(generator) for rep''s generator and reading the term in y(t)
         gives the same answer as putting (ks ++ [k])(generator) for
         rep's generator and reading the term in y(t).
   (a) holds for every finished saturation, whatever the decider
   answered. (b) also needs the decider to answer rightly on the
   entity-side collages of y(t) and of y(t_m). Without that it can fail:
   a wrong "equal" in y(t_m) joins two rows that y(t) keeps apart.
   Not here: NoDup of Delta_M(y(t))'s generators and first-match lookups
   (pi-nodup-unique-match); the labelled nulls (pi-decider-to-eqI,
   pi-plan-fixed-provable); y(p) on Delta_M(y(t)) and on rows of
   Pi_M(I) (pi-fk-path-comp).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_collage
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.base_decide_sound Spec.base_saturate_correct Spec.pi_repr
  Spec.pi_inst Spec.pi_fk_path_comp.

(* (a) The row of a representative, in y(t)'s tables. When the tables of
   y(en) (repr_tables with the decider d, the step limit fuel, the
   schema S and the generator g) are T, every row x of T at an entity e
   (sat_en) has a representative u (sat_repr), and talg_nf on T finds
   the row x for u. *)
Definition ytab_nf_repr : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En)
         (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (e : En) (x : nat),
    Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en
      = Spec.pi_repr.rr_ok T ->
    In x (Spec.base_saturate.sat_en En_eq_dec T e) ->
    exists u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_saturate.sat_repr T x = Some u /\
      Spec.base_talg.talg_nf Fk_eq_dec Gen_eq_dec T u = Some x.

(* (b) y(p) on the tables composes along ks ++ [k]. Over one schema S,
   with Pi's generator tt and no labelled nulls (Gen = unit,
   Sk = Empty_set, as in pi_inst.v's pi_prep), one decider d and one
   step limit fuel:
     - YT, YTm, YTn are the tables of y(t), y(tm), y(tn) (repr_tables);
     - the decider d, built on the entity-side collage of y(t), and the
       one built on the entity-side collage of y(tm), answer rightly for
       those collages' theories (saturate_correct's hypotheses);
     - the foreign keys ks go from t to tm, and k goes from tm to tn
       (pfc_path_end, each key's first entry in S);
     - rep is the representative of the row xn of YTn;
     - the one step is defined: rep with k(generator) for its generator
       (pfc_shift [k]) is the row xm of YTm, whose representative is
       rep'.
   Then reading in YT rep' with ks(generator) for its generator gives
   the same answer as reading in YT rep with (ks ++ [k])(generator) for
   its generator. *)
Definition ytab_nf_compose : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj))
         (fuel : nat) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (t tm tn : En)
         (YT YTm YTn : Spec.base_saturate.sat_tables V Ty En Sym Fk Att
                         unit Empty_set Obj)
         (ks : list Fk) (k : Fk) (xn xm : nat)
         (rep rep' : Spec.base_term.term V Ty Sym Fk Att unit Empty_set Obj),
    (* the three tables *)
    Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec
      d fuel S tt t = Spec.pi_repr.rr_ok YT ->
    Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec
      d fuel S tt tm = Spec.pi_repr.rr_ok YTm ->
    Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec
      d fuel S tt tn = Spec.pi_repr.rr_ok YTn ->
    (* the decider answers rightly for y(t)'s entity-side collage *)
    (forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj)
            (q : Spec.base_decide.question_fn V Ty En Sym Fk Att unit
                   Empty_set Obj),
       Spec.base_saturate.sat_en_collage
         (Spec.base_instance.inst_sch
            (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj
               S tt t))
         (Spec.base_collage.inst_collage
            (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj
               S tt t))
       = Spec.base_saturate.run_ok Z ->
       d fuel Z = Spec.base_decide.built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    (* and for y(tm)'s *)
    (forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj)
            (q : Spec.base_decide.question_fn V Ty En Sym Fk Att unit
                   Empty_set Obj),
       Spec.base_saturate.sat_en_collage
         (Spec.base_instance.inst_sch
            (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj
               S tt tm))
         (Spec.base_collage.inst_collage
            (@Spec.pi_repr.repr_pres V Ty En Sym Fk Att unit Empty_set Obj
               S tt tm))
       = Spec.base_saturate.run_ok Z ->
       d fuel Z = Spec.base_decide.built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    (* ks leads from t to tm, k from tm to tn *)
    Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks = Some tm ->
    Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S tm [k] = Some tn ->
    (* rep is the representative of row xn of y(tn) *)
    Spec.base_saturate.sat_repr YTn xn = Some rep ->
    (* the one step: its row xm in y(tm), and xm's representative rep' *)
    Spec.base_talg.talg_nf Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec YTm
      (Spec.pi_fk_path_comp.pfc_shift [k] rep) = Some xm ->
    Spec.base_saturate.sat_repr YTm xm = Some rep' ->
    Spec.base_talg.talg_nf Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec YT
      (Spec.pi_fk_path_comp.pfc_shift ks rep')
    = Spec.base_talg.talg_nf Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec YT
        (Spec.pi_fk_path_comp.pfc_shift (ks ++ [k]) rep).
