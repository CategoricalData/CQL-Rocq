(* Piece pi-apply-all-sorted: the questions pi_fix_ask puts to the
   decider of Delta_M(y(t)) are well sorted in D's collage theory.
   A bridge fact about definitions, with no paper item of its
   own. The run is pi_inst.v's pi_prep at an entity t of T, in the form
   delta_pres_decider_faithful takes it:
     - YT: the tables of y(t) (pi_repr.v's repr_tables, decider dY,
       step limit fuel, generator tt);
     - YA: y(t)'s type algebra (base_talg.v's talg_of on y(t)'s
       collage and YT);
     - DO: Delta_M of (YT, YA) (delta_inst.v's delta_inst), whose
       presentation dlo_pres DO is D.
   th is D's collage theory, col_theory (inst_collage D); every sort
   below is sort_of in th in the empty context.
   Stated:
     (1) each labelled null g of D, at each entry (g, ty) of inst_sks D
         (the entries pi_plan runs over), has sort inl ty;
     (2) one step of the search keeps terms well sorted: if every term
         of l has the sort l attaches to it, every term of
         pi_apply_all D l has the sort pi_apply_all attaches to it;
     (3) every question pi_fix_ask asks during the search is one
         question_ok accepts: at level n of the search (pas_level), for
         an entry (g, ty) of inst_sks D and a new term (s, so) of that
         level whose attached sort is inl ty (pi_sort_eqb, the test
         pi_fix_ask makes), question_ok th [] (t_sk g) s.
   No hypothesis beyond the three runs finishing: no well-formedness of
   M or of its schemas, no equality of the two typesides, nothing about
   dY.
   Not here: that the decider's answers are right; external values (the
   search builds no t_obj).*)

From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_sound Spec.base_collage Spec.base_saturate
  Spec.base_saturate_correct Spec.base_instance Spec.base_mapping
  Spec.base_talg Spec.pi_repr Spec.delta_inst Spec.pi_inst.
From Stdlib Require Import List.
Import ListNotations.

(* "Every term of l has, in the theory th and the empty context, the
   sort l attaches to it." th has S's sorts and D's generators and
   labelled nulls (the type of D's collage theory). *)
Definition pas_sorted {V Ty Sym En1 Fk1 Att1 Att2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (th : Spec.base_decide_free.kb_theory V Ty En1 Sym Fk1 Att1
            (Spec.delta_inst.delta_row En1)
            (Spec.base_talg.talg_gen Empty_set Att2) Obj)
    (l : list (Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Empty_set Att2) Obj
               * (Ty + En1))) : Prop :=
  forall p, In p l ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
      th [] (fst p)
    = Some (snd p).

(* The terms the search for one null holds after n levels (CQL's set
   after n rounds of toCoQuery's loop): none at level 0; at each level,
   those of the level before followed by the terms of one step
   (pi_apply_all) not already held (pi_new). This is the list l that
   pi_fix_search, started by pi_plan with [], holds at its n-th level,
   whatever the null. *)
Fixpoint pas_level {V Ty Sym En1 Fk1 Att1 Att2 Obj : Type}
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
    (n : nat)
    : list (Spec.base_term.term V Ty Sym Fk1 Att1
              (Spec.delta_inst.delta_row En1)
              (Spec.base_talg.talg_gen Empty_set Att2) Obj
            * (Ty + En1)) :=
  match n with
  | O => []
  | S n' =>
      let l := pas_level V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                 Att1_eq_dec Att2_eq_dec Obj_eq_dec D n' in
      l ++ Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             Att2_eq_dec Obj_eq_dec l
             (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l)
  end.

Definition pi_apply_all_sorted : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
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
    let D := Spec.delta_inst.dlo_pres DO in
    let th := Spec.base_saturate_correct.col_theory
                (Spec.base_collage.inst_collage D) in
    (* (1) the nulls, at every entry pi_plan runs over *)
    (forall (g : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty),
       In (g, ty) (Spec.base_instance.inst_sks D) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
         (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
         th [] (Spec.base_term.t_sk V Ty Sym Fk1 Att1
                         (Spec.delta_inst.delta_row En1)
                         (Spec.base_talg.talg_gen Empty_set Att2) Obj g)
       = Some (inl ty))
    (* (2) one step of the search keeps the attached sorts right *)
    /\ (forall l,
          pas_sorted V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec Att2_eq_dec Obj_eq_dec th l ->
          pas_sorted V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec Att2_eq_dec Obj_eq_dec th
            (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
               Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l))
    (* (3) every question pi_fix_ask asks passes question_ok *)
    /\ (forall (n : nat) (g : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty)
               (s : Spec.base_term.term V Ty Sym Fk1 Att1
                      (Spec.delta_inst.delta_row En1)
                      (Spec.base_talg.talg_gen Empty_set Att2) Obj)
               (so : Ty + En1),
          In (g, ty) (Spec.base_instance.inst_sks D) ->
          let l := pas_level V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                     Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec D n in
          In (s, so)
            (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               Att2_eq_dec Obj_eq_dec l
               (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
                  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l)) ->
          Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty)
            = true ->
          Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
            (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
            th [] (Spec.base_term.t_sk V Ty Sym Fk1 Att1
                         (Spec.delta_inst.delta_row En1)
                         (Spec.base_talg.talg_gen Empty_set Att2) Obj g) s).
