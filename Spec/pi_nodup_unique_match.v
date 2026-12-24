(* Piece pi-nodup-unique-match: in a finished answer of pi_inst.v, the
   names of Delta_M(y(t))'s generators and labelled nulls are distinct
   when M's entity lists have no repeats, the first-match lookups in
   pi_inst.v's tables find the entry that is there, and the row pi_index
   returns is the only matching row.

   pi_inst.v reads its lists by first match (base_saturate.v's
   key_lookup: "The value of the first entry of k"). A first-match
   lookup returns the value of an entry (k, v) of a list exactly when no
   earlier entry has the key k with another value. This file states,
   for a finished run  pi_inst... M IP = pi_ok o  and every part P of o
   (D the presentation of Delta_M(y(t)) in P):

     pi_nodup_gens    if S (M's source) lists no entity twice: the
                      generator names of D are distinct, and in every
                      row of P the lookup on its assignment pe_assign
                      finds the row the assignment holds;
     pi_nodup_nulls   if T (M's target) lists no entity twice: the
                      labelled-null names of D are distinct, and so are
                      the free nulls of P's plan;
     pi_nodup_tables  with no further hypothesis: the lookup of a part
                      by its entity, and the lookups on po_fks and
                      po_atts (by row, then by foreign key or attribute),
                      find the entry that is there;
     pi_nodup_index   if T lists no entity twice, I's decider answers
                      rightly, and each wanted value has, in I, the type
                      of its free null: the row pi_index returns is the
                      only row of the part that passes pi_index's two
                      tests (the wanted assignment, and the free nulls
                      agreeing with the wanted values by the decider).

   The first three assume nothing about the deciders: the row ids of a
   saturation come from a counter (base_saturate.v's add), whatever the
   decider says. pi_nodup_index needs a right decider, since whether a
   null agrees with a value is the decider's answer, and well-sorted
   wanted values, since a right decider's answer on a question whose two
   sides have different sorts (or none) claims nothing.

   Not here: that the row pi_index returns agrees with the precomposed
   transform, or that some row matches (pi-fk-target-sound); the lookups
   inside a row's transform pe_tf (base_transform.v); that the parts' rows satisfy T's equations (pi-fk-sound).*)

From Stdlib Require Import List.
From CqlCoq Require Spec.pi_inst Spec.pi_universal Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_decide
  Spec.base_collage Spec.base_term_type Spec.base_term Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* If S lists no entity twice: the generators of Delta_M(y(t)) in each
   part have distinct names, and in each row of the part the first-match
   lookup of a generator on the row's assignment gives the row of I the
   assignment holds for it. *)
Definition pi_nodup_gens : Prop :=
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
    In P (Spec.pi_inst.po_parts o) ->
    List.NoDup
      (map fst (Spec.base_instance.inst_gens
                  (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))
    /\ (forall (a : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
               (r : Spec.delta_inst.delta_row En1) (i : nat),
          In a (Spec.pi_inst.pp_elems P) ->
          In (r, i) (Spec.pi_inst.pe_assign a) ->
          Spec.base_saturate.key_lookup (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
            r (Spec.pi_inst.pe_assign a)
          = Some i).

(* If T lists no entity twice: the labelled nulls of Delta_M(y(t)) in
   each part have distinct names, and so do the nulls the part's plan
   leaves free. *)
Definition pi_nodup_nulls : Prop :=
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
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    In P (Spec.pi_inst.po_parts o) ->
    List.NoDup
      (map fst (Spec.base_instance.inst_sks
                  (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))
    /\ List.NoDup (Spec.pi_inst.pi_free _ _ _ _ _ _ _ _ (Spec.pi_inst.pp_plan P)).

(* With no hypothesis beyond a finished run: a part looked up by its
   own entity is found (the first part of that entity is that part);
   the row key of an entry of po_fks or po_atts finds that entry's
   list; and inside such a list, a foreign key or attribute finds its
   entry's value. *)
Definition pi_nodup_tables : Prop :=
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
    (* parts, by entity (pi_fk_one, pu_part) *)
    (forall P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj,
       In P (Spec.pi_inst.po_parts o) ->
       Spec.base_saturate.key_lookup En2_eq_dec (Spec.pi_inst.pp_en P)
         (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))
       = Some P)
    (* po_fks, by row *)
    /\ (forall (k : En2 * nat) (l : list (Fk2 * (En2 * nat))),
          In (k, l) (Spec.pi_inst.po_fks o) ->
          Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
            k (Spec.pi_inst.po_fks o)
          = Some l)
    (* po_fks, inside a row's list, by foreign key *)
    /\ (forall (k : En2 * nat) (l : list (Fk2 * (En2 * nat)))
               (fk : Fk2) (r : En2 * nat),
          In (k, l) (Spec.pi_inst.po_fks o) -> In (fk, r) l ->
          Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some r)
    (* po_atts, by row *)
    /\ (forall (k : En2 * nat)
               (l : list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
          In (k, l) (Spec.pi_inst.po_atts o) ->
          Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
            k (Spec.pi_inst.po_atts o)
          = Some l)
    (* po_atts, inside a row's list, by attribute *)
    /\ (forall (k : En2 * nat)
               (l : list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
               (att : Att2) (w : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
          In (k, l) (Spec.pi_inst.po_atts o) -> In (att, w) l ->
          Spec.base_saturate.key_lookup Att2_eq_dec att l = Some w).

(* pi_index, the search for a foreign key's target row (pi_fk_one), takes
   the first row of a part with the wanted assignment a whose free nulls
   the decider says have the wanted values want. If T lists no entity
   twice and I's decider answers rightly, that row is the only one: any
   row of the part, at position m, that passes the same two tests is the
   row at the position n pi_index returned.
   - want is keyed, as in pi_fk_one, by the free nulls of the part's plan
     in order (map fst want = pi_free (pp_plan P));
   - each wanted value v, for the free null g, has sort ty in I, ty the
     type of g in Delta_M(y(t)) (its first entry in inst_sks, the type
     pi_null_choices lists values of). "The sort in I" is pi_universal.v's
     pu_sortI: the theory of I's collage with the values the answer
     declared (po_declared o) and the accepted external values of v
     declared. (pi_fk_one's wanted value for x'.att is a row's image of
     the null x.att of another part, att the same attribute.);
   - dp is the decider pi_of_tables built and used for the foreign keys:
     dI on I's collage with the values the answer records as declared
     (po_declared o);
   - t and fk are arbitrary: pi_index and pi_nulls_agree use them only in
     their error values. *)
Definition pi_nodup_index : Prop :=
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
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (fk : Fk2)
         (a : list (Spec.delta_inst.delta_row En1 * nat))
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (n m : nat)
         (e : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    In P (Spec.pi_inst.po_parts o) ->
    map fst want = Spec.pi_inst.pi_free _ _ _ _ _ _ _ _ (Spec.pi_inst.pp_plan P) ->
    (forall (g : Spec.base_talg.talg_gen Empty_set Att2)
            (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj) (ty : Ty),
       In (g, v) want ->
       Spec.base_saturate.key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
         (Spec.base_instance.inst_sks
            (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))
       = Some ty ->
       Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o v
       = Some (inl ty)) ->
    let dp := dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)) in
    Spec.pi_inst.pi_index V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      En1_eq_dec Att2_eq_dec t fk dp a want (Spec.pi_inst.pp_elems P) 0
    = Spec.pi_inst.pi_ok (Some n) ->
    nth_error (Spec.pi_inst.pp_elems P) m = Some e ->
    Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (Spec.pi_inst.pe_assign e) = true ->
    Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Att2_eq_dec t fk dp e want
    = Spec.pi_inst.pi_ok true ->
    m = n.
