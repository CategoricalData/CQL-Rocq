(* Piece delta-null-types: in Delta_M(y(t)) the labelled null of
   attribute att has att's type in T.
   A bridge fact about definitions, with no paper item of its
   own. Delta_M(y(t)) is the presentation dlo_pres DO that
   Spec.pi_inst.pi_prep builds at the entity t of T: the tables YT of
   y(t), its type algebra YA (Spec.base_talg.talg_of on T = map_dst M),
   then Spec.delta_inst.delta_inst M YT YA = dl_ok DO. Its labelled
   nulls (inst_sks) are YA's generators (Spec.delta_types), and those
   are (Spec.base_talg.talg_gens) the nulls x.att, for x a row of an
   entity en of T and att: en -> ty an attribute of T leaving en
   (y(t) has no labelled nulls of its own).
   Stated:
     - D is a presentation over S = map_src M (what the sort of a term
       of D is computed against);
     - the null (xg, att) of the row xg of y(t)'s generator, for each
       (att, ty) of atts_from (map_dst M) t, has type ty, read the three
       ways the code reads it: maps_to (the sort check's rule),
       key_lookup and assoc_lookup with any equality decider (the first
       entry); the same for every row x of every entity en of T;
     - every entry of inst_sks D is such a null with that type, and no
       null is given two types (keys_agree), so the readings that go
       through every entry (pi_plan) see the same type.
   Two forms: delta_null_types_gen for Delta of any tables with the
   type algebra talg_of builds from them, and delta_null_types in the
   terms of pi_prep, the form pi_inst's parts are made from.
   No hypothesis beyond the runs finishing: no well-formedness, no
   NoDup on entity lists (a repeated entity gives repeated entries
   with the same type), no equality of the two typesides.
   Not here: sorts of terms built from these nulls; names being
   distinct; which part of pi_inst's answer is pi_prep's at which
   entity.*)

From Stdlib Require Import List.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.delta_inst Spec.pi_inst.

Set Warnings "-register-all".

(* "In the list l of (key, type) entries, k has type v", in every way the
   specs read such a list: maps_to (the first entry of k holds v; the
   sort check's rule hs_sk), and the first-entry lookups key_lookup
   (pi_null_choices) and assoc_lookup (the sort check's function), each
   with any equality decider on the keys. *)
Definition dnt_typed {K X : Type} (l : list (K * X)) (k : K) (v : X) : Prop :=
  Spec.base_term_type.maps_to l k v
  /\ (forall dec : forall x y : K, {x = y} + {x <> y},
        Spec.base_saturate.key_lookup dec k l = Some v
        /\ Spec.base_term_type.assoc_lookup dec k l = Some v).

(* General form. J any tables over T's types (En2 Fk2 Att2, generators
   Gen, labelled nulls Sk), sc any schema and C any collage over them, A
   the type algebra talg_of builds from sc, C and J, and Delta along M of
   (J, A) finished with DO. Then D:= dlo_pres DO
     (1) is over map_src M;
     (2) gives the null x.att the type ty, for x a row of an entity en of
         sc and (att, ty) an attribute of sc leaving en (atts_from);
     (3) gives the null inl s the type ty, for (s, ty) an entry of the
         collage's labelled nulls (first entries);
     (4) has no other labelled nulls: each entry is one of (2) or (3),
         with that type;
     (5) gives no null two types. *)
Definition delta_null_types_gen : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (sc : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
         (C : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj),
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C J
    = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M J A
    = Spec.delta_inst.dl_ok DO ->
    (* (1) *)
    Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DO)
      = Spec.base_mapping.map_src M
    (* (2) *)
    /\ (forall (en : En2) (x : nat) (att : Att2) (ty : Ty),
          In en (Spec.base_schema.sch_ens sc) ->
          In x (Spec.base_saturate.sat_en En2_eq_dec J en) ->
          In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec sc en) ->
          dnt_typed (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO))
            (inr (x, att) : Spec.base_talg.talg_gen Sk Att2) ty)
    (* (3) *)
    /\ (forall (s : Sk) (ty : Ty),
          In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                        (Spec.base_collage.col_sks C)) ->
          dnt_typed (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO))
            (inl s : Spec.base_talg.talg_gen Sk Att2) ty)
    (* (4) *)
    /\ (forall (g : Spec.base_talg.talg_gen Sk Att2) (ty : Ty),
          In (g, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)) ->
          (exists s : Sk,
              g = inl s
              /\ In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                               (Spec.base_collage.col_sks C)))
          \/ (exists (en : En2) (x : nat) (att : Att2),
                g = inr (x, att)
                /\ In en (Spec.base_schema.sch_ens sc)
                /\ In x (Spec.base_saturate.sat_en En2_eq_dec J en)
                /\ In (att, ty)
                      (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec sc en)))
    (* (5) *)
    /\ Spec.base_term_type.keys_agree
         (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)).

(* The form in pi_prep's terms (the consumer's: pi_att_one reads the
   null inr (xg, att) with xg = sat_gen Fk2_eq_dec pi_unit_eq_dec of
   the tables of y(t) at tt, for each (att, ty) of
   atts_from (map_dst M) t). When pi_prep at t finishes with
   (YT, (DO, pl)), then D:= dlo_pres DO
     (1) is over map_src M;
     (2) gives the null (xg, att) of y(t)'s generator row xg the type ty
         of att in T, for every (att, ty) of atts_from (map_dst M) t;
     (3) gives the null x.att the type ty, for x any row of any entity
         en of T and (att, ty) of atts_from (map_dst M) en;
     (4) has no other labelled nulls: each entry of inst_sks D is a null
         x.att of (3), with that type (y(t) has no labelled nulls of its
         own, so there is no inl entry);
     (5) gives no null two types.
   Gen, Sk, Cls are I's generators, labelled nulls and external classes:
   pi_prep reads no value of them, they only type its error answers. *)
Definition delta_null_types : Prop :=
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
    (* (1) *)
    Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres DO)
      = Spec.base_mapping.map_src M
    (* (2) *)
    /\ (forall (xg : nat) (att : Att2) (ty : Ty),
          Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec YT tt
          = Some xg ->
          In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                          (Spec.base_mapping.map_dst M) t) ->
          dnt_typed (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO))
            (inr (xg, att) : Spec.base_talg.talg_gen Empty_set Att2) ty)
    (* (3) *)
    /\ (forall (en : En2) (x : nat) (att : Att2) (ty : Ty),
          In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
          In x (Spec.base_saturate.sat_en En2_eq_dec YT en) ->
          In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                          (Spec.base_mapping.map_dst M) en) ->
          dnt_typed (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO))
            (inr (x, att) : Spec.base_talg.talg_gen Empty_set Att2) ty)
    (* (4) *)
    /\ (forall (g : Spec.base_talg.talg_gen Empty_set Att2) (ty : Ty),
          In (g, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)) ->
          exists (en : En2) (x : nat) (att : Att2),
            g = inr (x, att)
            /\ In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))
            /\ In x (Spec.base_saturate.sat_en En2_eq_dec YT en)
            /\ In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                               (Spec.base_mapping.map_dst M) en))
    (* (5) *)
    /\ Spec.base_term_type.keys_agree
         (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)).
