(* Piece delta-id-comp: Delta along the identity mapping, and Delta along
   a composite mapping.
   Two laws, stated over the computed function delta_inst (delta_inst.v)
   on instances given as saturated tables plus their type algebra:
     - identity: Delta along the identity mapping on S (base_map_id.v)
       of the instance J gives back J: the rows of entity e are the
       pairs (e, x), x a row of J at e, in J's order; foreign keys and
       attribute values are J's; the type algebra is J's (Lean
       `deltaIdIso: delta (SchemaMapping.id R) ≅ 𝟭 (Instance R)`, with
       identity components);
     - composite: for M1: S1 -> S2 and M2: S2 -> S3 whose composite
       [M1; M2] (base_map_comp.v) is M, Delta along M of J is
       isomorphic to Delta along M1 of (Delta along M2 of J): a
       bijection of rows, entity by entity, that commutes with foreign
       keys and attributes (Lean `deltaCompIso: delta (F.comp G) ≅
       delta G ⋙ delta F`).
   Applying Delta twice needs the output of the first Delta read back
   as the tables and type algebra the second Delta takes. dic_read does
   this from the output's own fields (rows, foreign keys, attributes,
   type algebra) with no saturation: each row gets a number (its place
   among the rows); its representative is the generator of that row; the
   type algebra is the first output's, with one more generator (row,
   attribute) for each attribute value, set equal to that value by one
   equation (the delta_inst reads an attribute value only as such
   a generator). dic_unfold undoes that last step when the two sides are
   compared. A read-back that cannot be done gives an error value.
   Both laws cover only the case where every run succeeds. They assume
   the instance comes from saturation (decider d, step limit fuel) and
   base_talg.talg_of, as in delta_functor.v. The composite law also
   assumes what the paper's definition of a schema mapping gives for
   M1 (entities go to entities of S2, foreign keys to paths of S2 between
   the images of their ends) and what base_map_comp.v's law assumes of
   M2 (each attribute image uses only its own variable).
   Not here: Delta on transforms along identity or composite mappings
   (naturality); what happens when one side runs and the other refuses;
   refusing an instance on the wrong schema (delta-inst-check); the
   identity and composite mappings themselves (base-map-id,
   base-map-comp); `include S T`.
   Sources: paper Def. `Deltadef`,
   `sch_mapping`, Remark `collagefunctor`; Lean `deltaIdIso`,
   `deltaCompIso`, `SchemaMapping.id`, `comp`; CQL DeltaAlgebra,
   MapExpComp, Mapping.compose; specs delta_inst.v, base_map_id.v,
   base_map_comp.v.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_map_id Spec.base_map_comp Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Reading the output of Delta back as tables and a type algebra.      *)
(* ------------------------------------------------------------------ *)

(* Why an output cannot be read back.
     dre_no_row r        a foreign key of the output points at r, which
                         is not one of the output's rows
     dre_no_att_type a   the output has a value for attribute a, and a
                         is not an attribute of the output's schema, so
                         its type is unknown *)
Inductive dic_read_error (En Att : Type) : Type :=
| dre_no_row (r : Spec.delta_inst.delta_row En)
| dre_no_att_type (a : Att).

Arguments dre_no_row {En Att} r.
Arguments dre_no_att_type {En Att} a.

Section Read.

  (* The output o = delta_M(J) is over the schema S (En, Fk, Att); Sk
     and AttY are the labelled nulls and the attributes of J, so the
     values of o are terms of J's type algebra over talg_gen Sk AttY. *)
  Variables V Ty Sym En Fk Att Sk AttY Obj : Type.

  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  Local Abbreviation out := (Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk AttY Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk AttY).
  Local Abbreviation yterm := (Spec.base_talg.talg_term V Ty Sym Sk AttY Obj).
  Local Abbreviation zgen := (Spec.base_talg.talg_gen ygen Att).
  Local Abbreviation zterm := (Spec.base_talg.talg_term V Ty Sym ygen Att Obj).
  Local Abbreviation rtm := (Spec.base_term.term V Ty Sym Fk Att row ygen Obj).
  Local Abbreviation rtables :=
    (Spec.base_saturate.sat_tables V Ty En Sym Fk Att row ygen Obj).
  Local Abbreviation rtalg := (Spec.base_talg.talg V Ty Sym ygen Att Obj).
  Local Abbreviation err := (dic_read_error En Att).

  Definition dic_row_eq_dec := Spec.delta_inst.delta_row_eq_dec En_eq_dec.

  Definition dic_row_eqb (r s : row) : bool :=
    if dic_row_eq_dec r s then true else false.

  (* The rows of a list of (row, entity), each row once: the first entry
     of a row counts (CQL: the generators of a DeltaInstance are a map
     keyed by row). *)
  Fixpoint dic_first_rows (l : list (row * En)) : list (row * En) :=
    match l with
    | [] => []
    | p :: l' =>
        p :: filter (fun q => negb (dic_row_eqb (fst q) (fst p)))
                    (dic_first_rows l')
    end.

  (* The rows of o, each once, in o's order. *)
  Definition dic_rows (o : out) : list (row * En) :=
    dic_first_rows (Spec.delta_inst.dlo_rows o).

  (* Number the entries of l from n on. *)
  Fixpoint dic_numbered {A : Type} (l : list A) (n : nat) : list (nat * A) :=
    match l with
    | [] => []
    | a :: l' => (n, a) :: dic_numbered l' (S n)
    end.

  (* The number of row r: its place among the rows of o (from 0). None
     when r is not a row of o. *)
  Fixpoint dic_index (r : row) (l : list (row * En)) (n : nat) : option nat :=
    match l with
    | [] => None
    | p :: l' => if dic_row_eqb r (fst p) then Some n else dic_index r l' (S n)
    end.

  Definition dic_row_id (o : out) (r : row) : option nat :=
    dic_index r (dic_rows o) 0.

  (* The row with number i. *)
  Fixpoint dic_nth_row (l : list (row * En)) (i : nat) : option row :=
    match l, i with
    | [], _ => None
    | p :: _, O => Some (fst p)
    | _ :: l', S i' => dic_nth_row l' i'
    end.

  Definition dic_id_row (o : out) (i : nat) : option row :=
    dic_nth_row (dic_rows o) i.

  (* sat_rows: number |-> (entity, the generator of the row).  CQL:
     DeltaAlgebra.repr(en, x) = Term.Gen(x). *)
  Definition dic_sat_rows (o : out) : list (nat * (En * rtm)) :=
    map (fun p => (fst p, (snd (snd p), t_gen (fst (snd p)))))
        (dic_numbered (dic_rows o) 0).

  (* sat_nfs: the generator of each row |-> its number.  CQL:
     DeltaAlgebra.gen is the identity. *)
  Definition dic_sat_nfs (o : out) : list (rtm * nat) :=
    map (fun p => (t_gen (fst (snd p)), fst p))
        (dic_numbered (dic_rows o) 0).

  (* One foreign-key entry (fk, target row) with the target numbered. *)
  Definition dic_fk_entry (o : out) (p : Fk * row) : (Fk * nat) + err :=
    match dic_row_id o (snd p) with
    | Some j => inl (fst p, j)
    | None => inr (dre_no_row (snd p))
    end.

  (* sat_fks: for each numbered row that has a foreign-key entry in o
     (the first entry of the row counts), its foreign keys with their
     targets numbered. A row with no entry gets none. *)
  Fixpoint dic_fks_of (o : out) (ids : list (nat * (row * En)))
      : list (nat * list (Fk * nat)) + err :=
    match ids with
    | [] => inl []
    | (i, (r, _)) :: ids' =>
        match Spec.base_saturate.key_lookup dic_row_eq_dec r
                (Spec.delta_inst.dlo_fks o) with
        | None => dic_fks_of o ids'
        | Some l =>
            match Spec.base_map_comp.mc_traverse (dic_fk_entry o) l with
            | inr e => inr e
            | inl l' =>
                match dic_fks_of o ids' with
                | inr e => inr e
                | inl rest => inl ((i, l') :: rest)
                end
            end
        end
    end.

  (* A value of o (a term of J's type algebra) as a term of the read-back
     type algebra: the generator y becomes inl y. *)
  Fixpoint dic_lift (t : yterm) {struct t} : zterm :=
    match t with
    | t_var x => t_var x
    | t_sym f args =>
        let fix go (ts : list yterm) : list zterm :=
          match ts with
          | [] => []
          | u :: us => dic_lift u :: go us
          end in
        t_sym f (go args)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk y => t_sk (inl y)
    | t_obj o ty => t_obj o ty
    end.

  (* The generator (i, a) for the value of attribute a at row number i,
     with its type, and its equation  (i, a) = value. *)
  Definition dic_att_gen (o : out) (i : nat) (p : Att * yterm)
      : ((zgen * Ty) * (zterm * zterm)) + err :=
    match Spec.base_saturate.key_lookup Att_eq_dec (fst p)
            (Spec.base_schema.sch_atts
               (Spec.base_instance.inst_sch (Spec.delta_inst.dlo_pres o))) with
    | None => inr (dre_no_att_type (fst p))
    | Some (_, ty) =>
        inl ((inr (i, fst p), ty), (t_sk (inr (i, fst p)), dic_lift (snd p)))
    end.

  (* All such generators: rows in order, for each the attribute entry of
     o (the first entry of the row counts), attributes in its order. *)
  Fixpoint dic_att_gens (o : out) (ids : list (nat * (row * En)))
      : list ((zgen * Ty) * (zterm * zterm)) + err :=
    match ids with
    | [] => inl []
    | (i, (r, _)) :: ids' =>
        match Spec.base_saturate.key_lookup dic_row_eq_dec r
                (Spec.delta_inst.dlo_atts o) with
        | None => dic_att_gens o ids'
        | Some l =>
            match Spec.base_map_comp.mc_traverse (dic_att_gen o i) l with
            | inr e => inr e
            | inl gs =>
                match dic_att_gens o ids' with
                | inr e => inr e
                | inl rest => inl (gs ++ rest)
                end
            end
        end
    end.

  (* The read-back type algebra: o's generators (as inl), then the
     attribute generators; o's equations (lifted), then the attribute
     equations. *)
  Definition dic_talg (o : out) : rtalg + err :=
    match dic_att_gens o (dic_numbered (dic_rows o) 0) with
    | inr e => inr e
    | inl gs =>
        let A := Spec.delta_inst.dlo_talg o in
        inl (Spec.base_talg.mk_talg
               (map (fun p => (inl (fst p), snd p)) (Spec.base_talg.talg_sks A)
                ++ map fst gs)
               (map (fun e => (dic_lift (fst e), dic_lift (snd e)))
                    (Spec.base_talg.talg_eqs A)
                ++ map snd gs))
    end.

  (* The output o read back as the tables and the type algebra that
     delta_inst takes. *)
  Definition dic_read (o : out) : (rtables * rtalg) + err :=
    match dic_fks_of o (dic_numbered (dic_rows o) 0) with
    | inr e => inr e
    | inl fks =>
        match dic_talg o with
        | inr e => inr e
        | inl A =>
            inl (Spec.base_saturate.mk_sat_tables (dic_sat_rows o) fks
                   (dic_sat_nfs o), A)
        end
    end.

  (* A term of the read-back type algebra as a term of J's type algebra:
     inl y is y again; the attribute generator (i, a) is o's value of a
     at row number i. None when there is no such value. *)
  Fixpoint dic_unfold (o : out) (t : zterm) {struct t} : option yterm :=
    match t with
    | t_var x => Some (t_var x)
    | t_sym f args =>
        let fix go (ts : list zterm) : option (list yterm) :=
          match ts with
          | [] => Some []
          | u :: us =>
              match dic_unfold o u with
              | None => None
              | Some u' =>
                  match go us with
                  | None => None
                  | Some us' => Some (u' :: us')
                  end
              end
          end in
        match go args with
        | None => None
        | Some args' => Some (t_sym f args')
        end
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk (inl y) => Some (t_sk y)
    | t_sk (inr (i, a)) =>
        match dic_id_row o i with
        | None => None
        | Some r =>
            match Spec.base_saturate.key_lookup dic_row_eq_dec r
                    (Spec.delta_inst.dlo_atts o) with
            | None => None
            | Some l => Spec.base_saturate.key_lookup Att_eq_dec a l
            end
        end
    | t_obj o' ty => Some (t_obj o' ty)
    end.

End Read.

Arguments dic_row_eq_dec {En} En_eq_dec r s.
Arguments dic_row_eqb {En} En_eq_dec r s.
Arguments dic_first_rows {En} En_eq_dec l.
Arguments dic_rows {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o.
Arguments dic_index {En} En_eq_dec r l n.
Arguments dic_row_id {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o r.
Arguments dic_nth_row {En} l i.
Arguments dic_id_row {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o i.
Arguments dic_sat_rows {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o.
Arguments dic_sat_nfs {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o.
Arguments dic_fk_entry {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o p.
Arguments dic_fks_of {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec o ids.
Arguments dic_lift {V Ty Sym Att Sk AttY Obj} t.
Arguments dic_att_gen {V Ty Sym En Fk Att Sk AttY Obj} Att_eq_dec o i p.
Arguments dic_att_gens {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec Att_eq_dec o ids.
Arguments dic_talg {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec Att_eq_dec o.
Arguments dic_read {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec Att_eq_dec o.
Arguments dic_unfold {V Ty Sym En Fk Att Sk AttY Obj} En_eq_dec Att_eq_dec o t.

(* ------------------------------------------------------------------ *)
(* An instance as rows, foreign keys and attribute values.             *)
(* ------------------------------------------------------------------ *)

(* What the laws compare. R is the type of rows, Val that of values.
     dv_rows e    the rows of entity e, in order
     dv_fk r k    the row foreign key k sends r to
     dv_att r a   the value of attribute a at r *)
Record dic_view (En Fk Att R Val : Type) : Type := mk_dic_view {
  dv_rows : En -> list R;
  dv_fk   : R -> Fk -> option R;
  dv_att  : R -> Att -> option Val
}.

Arguments mk_dic_view {En Fk Att R Val} _ _ _.
Arguments dv_rows {En Fk Att R Val} _ _.
Arguments dv_fk {En Fk Att R Val} _ _ _.
Arguments dv_att {En Fk Att R Val} _ _ _.

(* Saturated tables J with type algebra A: rows sat_en, foreign keys
   sat_fk, values talg_att_value (the generator x.a). *)
Definition dic_tables_view {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
    : dic_view En Fk Att nat (Spec.base_talg.talg_term V Ty Sym Sk Att Obj) :=
  mk_dic_view
    (fun e => Spec.base_saturate.sat_en En_eq_dec J e)
    (fun x k => Spec.base_saturate.sat_fk Fk_eq_dec J k x)
    (fun x a => Spec.base_talg.talg_att_value Att_eq_dec Sk_eq_dec A x a).

(* An output of Delta: rows of e are the rows of entity e (each row once,
   first entry counts), foreign keys and values are read from dlo_fks
   and dlo_atts (first entry counts). *)
Definition dic_out_view {V Ty Sym En Fk Att Sk AttY Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (o : Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk AttY Obj)
    : dic_view En Fk Att (Spec.delta_inst.delta_row En)
               (Spec.base_talg.talg_term V Ty Sym Sk AttY Obj) :=
  mk_dic_view
    (fun e => map fst (filter (fun p => if En_eq_dec (snd p) e then true else false)
                              (dic_rows En_eq_dec o)))
    (fun r k =>
       match Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r
               (Spec.delta_inst.dlo_fks o) with
       | Some l => Spec.base_saturate.key_lookup Fk_eq_dec k l
       | None => None
       end)
    (fun r a =>
       match Spec.base_saturate.key_lookup (dic_row_eq_dec En_eq_dec) r
               (Spec.delta_inst.dlo_atts o) with
       | Some l => Spec.base_saturate.key_lookup Att_eq_dec a l
       | None => None
       end).

(* Two instances over the schema S are isomorphic by f (rows, entity by
   entity) and g (values of the second read as values of the first):
     - for each entity e of S, f e sends the rows of e in v1 one to one
       onto the rows of e in v2, in order;
     - for each foreign key k of S from e to e' (the first entry of k
       counts) and each row r of e in v1, k has a value y at r in v1 and
       the value f e' y at f e r in v2;
     - for each attribute a of S on e and each row r of e in v1, a has a
       value u at r in v1 and a value w at f e r in v2, and g w = u. *)
Definition dic_iso {V Ty En Sym Fk Att Obj R1 R2 Val1 Val2 : Type}
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (v1 : dic_view En Fk Att R1 Val1) (v2 : dic_view En Fk Att R2 Val2)
    (f : En -> R1 -> R2) (g : Val2 -> option Val1) : Prop :=
  (forall e, In e (Spec.base_schema.sch_ens S) ->
     map (f e) (dv_rows v1 e) = dv_rows v2 e)
  /\ (forall e r s, In e (Spec.base_schema.sch_ens S) ->
        In r (dv_rows v1 e) -> In s (dv_rows v1 e) -> f e r = f e s -> r = s)
  /\ (forall k e e' r,
        Spec.base_saturate.key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks S)
          = Some (e, e') ->
        In e (Spec.base_schema.sch_ens S) ->
        In r (dv_rows v1 e) ->
        exists y, dv_fk v1 r k = Some y /\ dv_fk v2 (f e r) k = Some (f e' y))
  /\ (forall a e ty r,
        Spec.base_saturate.key_lookup Att_eq_dec a (Spec.base_schema.sch_atts S)
          = Some (e, ty) ->
        In e (Spec.base_schema.sch_ens S) ->
        In r (dv_rows v1 e) ->
        exists u w, dv_att v1 r a = Some u /\ dv_att v2 (f e r) a = Some w
                    /\ g w = Some u).

(* ------------------------------------------------------------------ *)
(* What the composite law assumes of M1 (paper Def. `sch_mapping`: the *)
(* entity part of a schema mapping is a functor between the entity     *)
(* categories).                                                        *)
(* ------------------------------------------------------------------ *)

(* Where the path p of foreign keys of a schema (fks) ends when it starts
   at entity a: each foreign key must start where the last one ended
   (the first entry of a key counts). None when it does not. *)
Fixpoint dic_path_end {En Fk : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (fks : list (Fk * (En * En))) (a : En) (p : list Fk) : option En :=
  match p with
  | [] => Some a
  | k :: p' =>
      match Spec.base_saturate.key_lookup Fk_eq_dec k fks with
      | Some (s, t) =>
          if En_eq_dec s a then dic_path_end En_eq_dec Fk_eq_dec fks t p' else None
      | None => None
      end
  end.

(* Every entity of M1's source goes to an entity of M1's target. *)
Definition dic_ens_into
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  forall e1 e2,
    In e1 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M1)) ->
    Spec.base_mapping.map_en_img En1_eq_dec M1 e1 = Some e2 ->
    In e2 (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M1)).

(* Every foreign key k: e -> e' of M1's source goes to a path of M1's
   target from the image of e to the image of e'. *)
Definition dic_paths_typed
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  forall k e e' s p,
    Spec.base_saturate.key_lookup Fk1_eq_dec k
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M1)) = Some (e, e') ->
    Spec.base_mapping.map_fk_img Fk1_eq_dec M1 k = Some (s, p) ->
    exists a b,
      Spec.base_mapping.map_en_img En1_eq_dec M1 e = Some a
      /\ Spec.base_mapping.map_en_img En1_eq_dec M1 e' = Some b
      /\ dic_path_end En2_eq_dec Fk2_eq_dec
           (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M1)) a p = Some b.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/delta_id_comp.v).              *)
(* ------------------------------------------------------------------ *)

(* Identity law. I is an instance presentation over S, saturated with
   decider d and step limit fuel to the tables J, with type algebra A.
   If Delta along the identity mapping on S (variable v) of J, A
   finishes with o, then o is J: the rows of entity e of o are (e, x)
   for the rows x of J at e, in J's order; foreign keys and attribute
   values are J's; and o's type algebra is A. *)
Definition delta_id_iso : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (v : V)
         (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
         (o : Spec.delta_inst.delta_out V Ty Sym En Fk Att Sk Att Obj),
    Spec.base_saturate.saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
      = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_map_id.map_id v (Spec.base_instance.inst_sch I)) J A
      = Spec.delta_inst.dl_ok o ->
    dic_iso Fk_eq_dec Att_eq_dec (Spec.base_instance.inst_sch I)
      (dic_tables_view En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec J A)
      (dic_out_view En_eq_dec Fk_eq_dec Att_eq_dec o)
      (fun e x => (e, x)) (fun w => Some w)
    /\ Spec.delta_inst.dlo_talg o = A.

(* Composite law. M1: S1 -> S2 and M2: S2 -> S3 compose to M
   (Mapping.compose). I is an instance presentation over S3, saturated
   with decider d and step limit fuel to the tables J, with type algebra
   A. Delta along M of J, A finishes with o; Delta along M2 of J, A
   finishes with o2; o2 reads back as the tables J2 and type algebra A2;
   Delta along M1 of J2, A2 finishes with o12. Assumed: M1 sends
   entities to entities and foreign keys to paths between the images of
   their ends; every attribute image of M2 uses only its own variable.
   Then o and o12 are isomorphic over S1 by some row bijection f, the
   values of o12 read through dic_unfold o2; and o's type algebra is A. *)
Definition delta_comp_iso : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                (Spec.base_collage.collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (fuel : nat)
         (I : Spec.base_instance.inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att3 Obj)
         (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : Spec.base_mapping.mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att3 Obj)
         (o2 : Spec.delta_inst.delta_out V Ty Sym En2 Fk2 Att2 Sk Att3 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En2)
                 (Spec.base_talg.talg_gen Sk Att3) Obj)
         (A2 : Spec.base_talg.talg V Ty Sym (Spec.base_talg.talg_gen Sk Att3) Att2 Obj)
         (o12 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1
                  (Spec.base_talg.talg_gen Sk Att3) Att2 Obj),
    Spec.base_saturate.saturate_inst En3_eq_dec Fk3_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
      Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
      = Spec.base_talg.ta_ok A ->
    Spec.base_map_comp.map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2
      = Spec.base_map_comp.cr_ok M ->
    dic_ens_into En1_eq_dec M1 ->
    dic_paths_typed En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec M1 ->
    Spec.base_map_comp.att_images_one_var M2 ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
      = Spec.delta_inst.dl_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M2 J A
      = Spec.delta_inst.dl_ok o2 ->
    dic_read En2_eq_dec Att2_eq_dec o2 = inl (J2, A2) ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      (Spec.delta_inst.delta_row En2) (Spec.base_talg.talg_gen Sk Att3) Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec
      M1 J2 A2
      = Spec.delta_inst.dl_ok o12 ->
    (exists f : En1 -> Spec.delta_inst.delta_row En1
                    -> Spec.delta_inst.delta_row En1,
       dic_iso Fk1_eq_dec Att1_eq_dec (Spec.base_mapping.map_src M1)
         (dic_out_view En1_eq_dec Fk1_eq_dec Att1_eq_dec o)
         (dic_out_view En1_eq_dec Fk1_eq_dec Att1_eq_dec o12)
         f (dic_unfold En2_eq_dec Att2_eq_dec o2))
    /\ Spec.delta_inst.dlo_talg o = A.
