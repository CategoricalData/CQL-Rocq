(* Piece sigma-pointwise: the pointwise formula for Sigma along a
   discrete opfibration (paper Section 7.11, `sec:pointwise_sigma`;
   Lean S7_11_pointwise_formula_paper, S7_11_pointwise_formula,
   S7_11_preserves_type_algebras_paper).
   When the mapping M: S -> T induces a discrete opfibration on
   collages, Sigma_M(I)(t) is the disjoint union, over the source
   entities s with M(s) = t (the fibre of t), of the rows I(s). Stated
   as laws about the tables sigma_tables (sigma_tables.v) computes:
     - the number of rows of each target entity is the sum of the
       numbers of rows over its fibre (sigma_pointwise_sizes);
     - the map (s, x) |-> the row of the translation of x is a
       bijection from the disjoint union onto the rows of t
       (sigma_pointwise_rows);
     - that bijection is compatible with the target's foreign keys,
       which act on the disjoint union through their unique lifts
       (sigma_pointwise_fks);
     - at a type, Sigma_M(I)(tau) = I(tau) through translation, and
       attributes act through their unique lifts
       (sigma_pointwise_types).
   When sigma_tables stops (presentation error, divergence pre-check,
   saturation out of steps or refused, type algebra not built) the laws
   claim nothing: each is stated under "sigma_tables... = sgt_ok o".*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_schema Spec.base_mapping
  Spec.base_instance
  Spec.base_collage Spec.base_translate Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_diverge_guard Spec.sigma_tables.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The two schema theories, and lifts along M.                         *)
(* ------------------------------------------------------------------ *)

(* The theory of a schema's collage (typeside and schema, no generators,
   no labelled nulls): its arrows ent c -> X are the terms in the
   context (v: c), up to provable equality. *)
Definition sch_theory {V Ty En Sym Fk Att Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj)
    : kb_theory V Ty En Sym Fk Att Empty_set Empty_set Obj :=
  col_to_kb (@sch_collage V Ty En Sym Fk Att Empty_set Empty_set Obj S).

(* External values.  The typeside's constants are all the external
   values (o, ty) that CQL's Term.type accepts: ty has a class in
   java_tys and o passes obj_test for it, and ty is a declared type
   (base_term_type, rule hs_obj). They are constants of every collage
   over the typeside. The symbol table col_to_kb builds lists only the
   external values that occur in some equation (kb_obj_entries), so the
   theories below are read with any finite list of accepted external
   values added. *)

(* (o, ty) is an external value of the typeside of the schema S. *)
Definition lit_ok {V Ty En Sym Fk Att Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (S : schema V Ty En Sym Fk Att Obj) (p : Obj * Ty) : Prop :=
  has_sort obj_test (sch_decls java_tys S)
    ([] : list (V * Ty)) ([] : list (V * En))
    (t_obj (fst p) (snd p)) (s_ty (snd p)).

(* The theory th with the external values L added to its symbol table,
   each a symbol with no arguments and its type as result sort (the
   entry kb_obj_entries makes for an external value of an equation). *)
Definition with_lits {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (L : list (Obj * Ty))
    : kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  mk_kb_theory (kb_tys th)
    (kb_syms th ++
     map (fun p : Obj * Ty =>
            (h_obj (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen) (Sk:=Sk)
               (fst p) (snd p),
             (@nil (Ty + En), @inl Ty En (snd p)))) L)
    (kb_eqs th).

(* t has sort s in the context c, in th with all accepted external
   values: in th with some finite list of them added (lok says which
   are accepted). *)
Definition lit_sort {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (lok : Obj * Ty -> Prop) (c : dp_ctx V Ty En)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En) : Prop :=
  exists L, Forall lok L /\
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec (with_lits th L) c t = Some s.

(* t and u are provably equal in the context c, in th with all accepted
   external values: in th with some finite list of them added. *)
Definition lit_provable {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (lok : Obj * Ty -> Prop) (c : dp_ctx V Ty En)
    (t u : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  exists L, Forall lok L /\
    provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec (with_lits th L) c t u.

(* The image of a source sort under M on collages: a type is sent to
   itself (M on collages is the identity on the type side), an entity
   to its image. *)
Definition sort_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (s : Ty + En1) : option (Ty + En2) :=
  match s with
  | inl ty => Some (inl ty)
  | inr e =>
      match map_en_img En1_eq_dec M e with
      | Some e2 => Some (inr e2)
      | None => None
      end
  end.

(* (s1, g) lifts the target arrow f at the source entity c (Lean
   IsDiscreteOpfibration: a pair (c', g: c -> c') with G c' = d and
   G g = f):
     - g is a source schema term of sort s1 in the context (v: c),
     - s1 is sent by M to s2, the sort of f in the context (v: M(c)),
     - g translates along M to a term provably equal to f in the
       target theory, in the context (v: M(c)).
   Sorts and provable equality are read with every external value of
   the typeside a constant (lit_sort, lit_provable). *)
Definition is_lift {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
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
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (c : En1) (c2 : En2) (v : V)
    (f : sch_term V Ty Sym Fk2 Att2 Obj) (s2 : Ty + En2)
    (s1 : Ty + En1) (g : sch_term V Ty Sym Fk1 Att1 Obj) : Prop :=
  lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Spec.base_mapping_eqs.empty_set_eq_dec
    Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En1_eq_dec
    (sch_theory (map_src M)) (lit_ok java_tys obj_test (map_src M))
    [(v, inr c)] g s1 /\
  sort_img En1_eq_dec M s1 = Some s2 /\
  exists g',
    trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M g = tr_ok g' /\
    lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
      [(v, inr c2)] g' f.

(* M induces a discrete opfibration on collages (Lean
   IsDiscreteOpfibration F.collage): for every source entity c, every
   arrow f out of M(c) in the target collage (a target schema term of
   some sort s2 in the context (v: M(c))) has a lift at c, and any two
   lifts have the same sort and are provably equal in the source
   theory, in the context (v: c). Objects of the type side need no
   condition: M is the identity there and there are no arrows from a
   type to an entity. A property, not a computation. *)
Definition is_dopf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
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
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) : Prop :=
  forall (c : En1) (c2 : En2) (v : V)
         (f : sch_term V Ty Sym Fk2 Att2 Obj) (s2 : Ty + En2),
    In c (sch_ens (map_src M)) ->
    map_en_img En1_eq_dec M c = Some c2 ->
    lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec
      Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
      (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
      [(v, inr c2)] f s2 ->
    (exists s1 g,
        is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          java_tys obj_test M c c2 v f s2 s1 g) /\
    (forall s1 g s1' g',
        is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          java_tys obj_test M c c2 v f s2 s1 g ->
        is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          java_tys obj_test M c c2 v f s2 s1' g' ->
        s1 = s1' /\
        lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Spec.base_mapping_eqs.empty_set_eq_dec
          Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En1_eq_dec
          (sch_theory (map_src M)) (lit_ok java_tys obj_test (map_src M))
          [(v, inr c)] g g').

(* ------------------------------------------------------------------ *)
(* The fibre, the pointwise count, and the comparison map.  Computed.  *)
(* ------------------------------------------------------------------ *)

(* The fibre of the target entity t (Lean dfFib: {X // F X = t}): the
   source entities whose image under M is t, each once. *)
Definition fibre {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (t : En2)
    : list En1 :=
  filter (fun s => match map_en_img En1_eq_dec M s with
                   | Some t' => if En2_eq_dec t' t then true else false
                   | None => false
                   end)
         (nodup En1_eq_dec (sch_ens (map_src M))).

(* The size of the disjoint union over the fibre of t of the rows of I
   (given as the tables TI): the sum of the numbers of rows. *)
Definition pointwise_count {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (t : En2) : nat :=
  list_sum (map (sat_size En1_eq_dec TI) (fibre En1_eq_dec En2_eq_dec M t)).

(* The row of the source tables that a path g (a source term made of
   the variable and foreign keys) reaches from row x. None for any
   other term, or when the tables have no entry. *)
Fixpoint path_eval {V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type}
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (g : sch_term V Ty Sym Fk1 Att1 Obj) (x : nat) : option nat :=
  match g with
  | t_var _ => Some x
  | t_fk k u =>
      match path_eval Fk1_eq_dec TI u x with
      | Some y => sat_fk Fk1_eq_dec TI k y
      | None => None
      end
  | _ => None
  end.

(* The comparison map, from the disjoint union to the rows of Sigma:
   row x of the source tables is sent to the row, in the Sigma tables
   To, of the translation along M of its representative (the component
   at x of the unit I -> Delta_M Sigma_M I). None when x has no
   representative, the translation fails, or To has no row for it. *)
Definition pw_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (To : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (x : nat) : option nat :=
  match sat_repr TI x with
  | None => None
  | Some r =>
      match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r with
      | tr_ok r' => sat_nf Fk2_eq_dec Gen_eq_dec To r'
      | tr_err _ => None
      end
  end.

(* ------------------------------------------------------------------ *)
(* The setting of the laws.                                            *)
(* ------------------------------------------------------------------ *)

(* S = map_src M and T = map_dst M are schemas over one typeside, M is
   a schema mapping S -> T inducing a discrete opfibration on
   collages, I is an S-instance, TI are tables of the instance I
   presents, the target decider d answers rightly whenever it is built,
   and sigma_tables finished with the answer o. *)
Definition pw_setting
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (fk_var : V)
    (dv : diverge_opts)
    (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  (* S and T are schemas over one typeside *)
  sch_wf java_tys obj_test (map_src M) /\
  sch_wf java_tys obj_test (map_dst M) /\
  sch_ts (map_src M) = sch_ts (map_dst M) /\
  (* M is a schema mapping S -> T *)
  map_wf java_tys obj_test fk_var M /\
  map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    (fun c l r =>
       lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
         c l r)
    M /\
  (* M induces a discrete opfibration on collages *)
  is_dopf V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec java_tys obj_test M /\
  (* I is an S-instance, and TI are its tables *)
  inst_wf java_tys obj_test I /\
  inst_sch I = map_src M /\
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I TI /\
  (* the target decider answers rightly whenever it is built *)
  (forall (fuel' : nat) (Z : collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
          (q : question_fn V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
      d fuel' Z = built_ok q ->
      answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (col_theory Z) q) /\
  (* sigma_tables finished *)
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I = sgt_ok o.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_pointwise.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* Sigma_M(I)(t) = coprod_{p in dF(t)} I(t,p), counted: every target
   entity t has as many rows in the Sigma tables as the rows of I over
   the fibre of t, added up. *)
Definition sigma_pointwise_sizes : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (t : En2),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    In t (sch_ens (map_dst M)) ->
    sat_size En2_eq_dec (sgt_out_tables o) t
      = pointwise_count En1_eq_dec En2_eq_dec M TI t.

(* Sigma_M(I)(t) = coprod_{p in dF(t)} I(t,p), as a bijection (Lean
   S7_11_pointwise_formula_paper), given by the comparison map pw_row:
   for every target entity t, pw_row sends each pair (s, x) with s in
   the fibre of t and x a row of s in TI to a row of t in the Sigma
   tables; two such pairs sent to one row are one pair; and every row
   of t is reached. *)
Definition sigma_pointwise_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (t : En2),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    In t (sch_ens (map_dst M)) ->
    let To := sgt_out_tables o in
    let row := pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
                      M TI To in
    let fib := fibre En1_eq_dec En2_eq_dec M t in
    (* into the rows of t *)
    (forall (s : En1) (x : nat),
        In s fib -> In x (sat_en En1_eq_dec TI s) ->
        exists y, row x = Some y /\ In y (sat_en En2_eq_dec To t)) /\
    (* one to one *)
    (forall (s s' : En1) (x x' y : nat),
        In s fib -> In x (sat_en En1_eq_dec TI s) ->
        In s' fib -> In x' (sat_en En1_eq_dec TI s') ->
        row x = Some y -> row x' = Some y ->
        s = s' /\ x = x') /\
    (* onto *)
    (forall (y : nat),
        In y (sat_en En2_eq_dec To t) ->
        exists (s : En1) (x : nat),
          In s fib /\ In x (sat_en En1_eq_dec TI s) /\ row x = Some y).

(* The bijection is natural on the entity side (Lean
   S7_11_pointwise_formula, an isomorphism of functors with
   pointwiseSigma): for a foreign key k: t -> t' of T and a row x of
   the source entity s in the fibre of t, the foreign key k of the row
   pw_row x of Sigma is the row pw_row x', where x' is the row that
   the unique lift g of k at s, landing at s', reaches from x in TI
   (dF(k) sends s to s', and I(g) sends x to x'). *)
Definition sigma_pointwise_fks : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (t t' : En2) (k : Fk2) (s s' : En1) (v : V)
         (g : sch_term V Ty Sym Fk1 Att1 Obj) (x y : nat),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    In (k, (t, t')) (sch_fks (map_dst M)) ->
    In s (fibre En1_eq_dec En2_eq_dec M t) ->
    In x (sat_en En1_eq_dec TI s) ->
    is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      java_tys obj_test M s t v (t_fk k (t_var v)) (inr t') (inr s') g ->
    pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
      M TI (sgt_out_tables o) x = Some y ->
    exists x',
      path_eval Fk1_eq_dec TI g x = Some x' /\
      In x' (sat_en En1_eq_dec TI s') /\
      sat_fk Fk2_eq_dec (sgt_out_tables o) k y
        = pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
            M TI (sgt_out_tables o) x'.

(* The type side (paper: "In particular, Sigma_F preserves
   Type-algebras in this case, i.e. Sigma_F(I)(tau) = I(tau)"; Lean
   S7_11_preserves_type_algebras_paper), and the naturality of the
   formula on the arrows from entities to types. Sigma_M(I)(tau) is
   the terms of sort tau of the presentation Sigma made (sgt_out_pres
   o) up to provable equality; I(tau) the same for I. External values
   of the typeside are constants on both sides (lit_sort,
   lit_provable). Translation along M is a bijection between them:
     - every term of sort tau of I translates to one of the Sigma
       presentation;
     - two terms of I are provably equal exactly when their
       translations are;
     - every term of sort tau of the Sigma presentation is provably
       equal to a translation.
   And for an attribute a: t -> tau of T, a row x of the source
   entity s in the fibre of t, and the unique lift g of a at s, the
   attribute a of the representative of the Sigma row pw_row x is
   provably equal to the translation of g applied to the
   representative of x (I(g)(x)). *)
Definition sigma_pointwise_types : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (* translation lands in Sigma_M(I)(tau) *)
    (forall u, ty1 u -> exists u', tr u = tr_ok u' /\ ty2 u') /\
    (* well defined and one to one on classes *)
    (forall u1 u2 u1' u2',
        ty1 u1 -> ty1 u2 -> tr u1 = tr_ok u1' -> tr u2 = tr_ok u2' ->
        (eq2 u1' u2' <-> eq1 u1 u2)) /\
    (* onto classes *)
    (forall w, ty2 w ->
        exists u u', ty1 u /\ tr u = tr_ok u' /\ eq2 w u') /\
    (* attributes act through their lifts *)
    (forall (t : En2) (a : Att2) (s : En1) (v : V)
            (g : sch_term V Ty Sym Fk1 Att1 Obj) (x y : nat)
            (r : term V Ty Sym Fk1 Att1 Gen Sk Obj)
            (ry : term V Ty Sym Fk2 Att2 Gen Sk Obj),
        In (a, (t, tau)) (sch_atts (map_dst M)) ->
        In s (fibre En1_eq_dec En2_eq_dec M t) ->
        In x (sat_en En1_eq_dec TI s) ->
        is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          java_tys obj_test M s t v (t_att a (t_var v)) (inl tau) (inl tau) g ->
        sat_repr TI x = Some r ->
        pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
          M TI (sgt_out_tables o) x = Some y ->
        sat_repr (sgt_out_tables o) y = Some ry ->
        exists w,
          tr (tm_subst (fun _ => r) (sch_term_lift g)) = tr_ok w /\
          eq2 (t_att a ry) w).
