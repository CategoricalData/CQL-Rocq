(* Piece eval-id-law: eval and co-eval along the identity query give the
   instance back, up to isomorphism.
   The identity query is query_id v S (eval_query_id.v): one block
   "from v:en" per entity of S, return term v.att per attribute, clause
   v -> v.fk per foreign key.
     - eval_id_iso    for I on S (its tables T and type algebra A), a
                      run of eval_inst (eval_inst.v) of query_id v S on
                      I that finishes keeps I's type algebra, and its
                      result is isomorphic to I: per entity a bijection
                      between I's rows and the result's rows, commuting
                      with every foreign key, sending each attribute
                      value to the equal value of I's type algebra;
     - coeval_id_iso  for J on S (its tables JT and type algebra JA), a
                      run of coeval_tables (eval_coeval.v) of
                      query_id v S on J that finishes is isomorphic to
                      J: the labelled nulls of the answer are J's
                      type-algebra generators y, renamed inr y; per
                      entity a bijection between J's rows and the
                      answer's rows, commuting with every foreign key;
                      under it each attribute value of the answer is
                      provably equal (in the answer's presentation) to
                      J's value with its nulls renamed; and on the type
                      side the same renaming is an isomorphism from J's
                      type algebra to the answer's: at each type it
                      keeps the type, two terms are equal in J's type
                      algebra exactly when their renamings are equal in
                      the answer, and every closed term of the type in
                      the answer equals the renaming of one. Equality
                      and sorts on the co-eval side are read with the
                      accepted external values (literals) declared: a
                      literal is a closed term of its type (has_sort,
                      rule hs_obj) whether or not an equation holds it.
   Both are claimed only for well-formed schemas S (sch_wf) and
   well-formed instance presentations on S (inst_wf).
   Nothing is claimed about runs that stop.*)

From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.eval_query_id
  Spec.eval_inst Spec.eval_coeval_pres Spec.sigma_check Spec.eval_coeval
  Spec.base_term_type Spec.base_schema_check Spec.base_instance_check
  Spec.pi_inst Spec.pi_universal.

Set Warnings "-register-all".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.

(* ------------------------------------------------------------------ *)
(* An isomorphism of instances, read through views.                    *)
(* ------------------------------------------------------------------ *)

(* An instance on S as it is read here: the rows of each entity (None:
   the instance holds no entry for the entity), the row a foreign key
   sends a row to, and the value of an attribute at a row (None: no
   entry). Rows of type R, values of type W. *)
Record eil_view (En Fk Att R W : Type) : Type := mk_eil_view {
  eil_rows : En -> option (list R);
  eil_fk   : R -> Fk -> option R;
  eil_att  : R -> Att -> option W
}.

Arguments mk_eil_view {En Fk Att R W} _ _ _.
Arguments eil_rows {En Fk Att R W} _ _.
Arguments eil_fk {En Fk Att R W} _ _ _.
Arguments eil_att {En Fk Att R W} _ _ _.

(* f is an isomorphism from the instance read by v1 to the one read by
   v2, over the schema S, values related by vrel:
     - rows: for each entity e of S both instances have an entry, and
       f e maps the rows of e in v1 one to one onto the rows of e in v2
       (each row of v2 hit as often as it occurs; any order), distinct
       rows to distinct rows;
     - foreign keys: for a foreign key k: e -> e' of S (its first
       entry in sch_fks) and a row x of e in v1, k is defined at x in
       v1, at f e x in v2, and the two images correspond under f e';
     - attributes: for an attribute a: e -> ty of S (its first entry
       in sch_atts) and a row x of e in v1, a is defined at x in v1 and
       at f e x in v2, and the two values are related by vrel. *)
Definition eil_iso {V Ty En Sym Fk Att Obj R1 R2 W1 W2 : Type}
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (v1 : eil_view En Fk Att R1 W1) (v2 : eil_view En Fk Att R2 W2)
    (vrel : W1 -> W2 -> Prop) (f : En -> R1 -> R2) : Prop :=
  (forall e,
     In e (Spec.base_schema.sch_ens S) ->
     exists l1 l2,
       eil_rows v1 e = Some l1 /\ eil_rows v2 e = Some l2
       /\ Permutation (map (f e) l1) l2
       /\ (forall x y, In x l1 -> In y l1 -> f e x = f e y -> x = y))
  /\ (forall k e e' x l1,
        key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks S) = Some (e, e') ->
        eil_rows v1 e = Some l1 ->
        In x l1 ->
        exists y,
          eil_fk v1 x k = Some y /\ eil_fk v2 (f e x) k = Some (f e' y))
  /\ (forall a e ty x l1,
        key_lookup Att_eq_dec a (Spec.base_schema.sch_atts S) = Some (e, ty) ->
        eil_rows v1 e = Some l1 ->
        In x l1 ->
        exists w1 w2,
          eil_att v1 x a = Some w1 /\ eil_att v2 (f e x) a = Some w2
          /\ vrel w1 w2).

(* ------------------------------------------------------------------ *)
(* The views.                                                          *)
(* ------------------------------------------------------------------ *)

(* An instance given by its saturated tables T and its type algebra A:
   the rows of en (sat_en), the foreign keys (sat_fk), and the value of
   an attribute at a row in A (talg_att_value). Every entity has an
   entry (sat_en of an entity with no row is []). *)
Definition eil_tables_view {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    : eil_view En Fk Att nat (talg_term V Ty Sym Sk Att Obj) :=
  mk_eil_view
    (fun e => Some (sat_en En_eq_dec T e))
    (fun x k => sat_fk Fk_eq_dec T k x)
    (fun x a => talg_att_value Att_eq_dec Sk_eq_dec A x a).

(* The value of the first entry of l whose key is equal to r by the test
   eqb. *)
Fixpoint eil_row_lookup {R X : Type} (eqb : R -> R -> bool) (r : R)
    (l : list (R * X)) {struct l} : option X :=
  match l with
  | [] => None
  | (r', x) :: l' => if eqb r r' then Some x else eil_row_lookup eqb r l'
  end.

(* The result of eval of a query from S to S (one En, Fk, Att on both
   sides), read as an instance on S: the rows of e are those of the
   first entry of e in evo_ens; the foreign keys and attributes of a row
   are those of its first entry in evo_fks and evo_atts (rows compared
   by eval_row_eqb, CQL's Row.equals), each key's first entry. *)
Definition eil_eval_view {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (o : Spec.eval_inst.eval_out V Ty Sym En Fk Att En Fk Att Gen Sk Obj)
    : eil_view En Fk Att
        (Spec.eval_inst.eval_row V Ty En Sym Fk Att Gen Sk Obj)
        (talg_term V Ty Sym Sk Att Obj) :=
  let eqb := Spec.eval_inst.eval_row_eqb V Ty Sym Fk Att En Gen Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec
               Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  mk_eil_view
    (fun e =>
       match key_lookup En_eq_dec e (Spec.eval_inst.evo_ens o) with
       | Some p => Some (snd p)
       | None => None
       end)
    (fun r k =>
       match eil_row_lookup eqb r (Spec.eval_inst.evo_fks o) with
       | Some l => key_lookup Fk_eq_dec k l
       | None => None
       end)
    (fun r a =>
       match eil_row_lookup eqb r (Spec.eval_inst.evo_atts o) with
       | Some l => key_lookup Att_eq_dec a l
       | None => None
       end).

(* The answer of co-eval of a query from S to S, read as an instance on
   S through its tables CT (rows: sat_en; foreign keys: sat_fk) and its
   presentation: the value of an attribute a at a row x is the term
   a(r), r the representative of x (sat_repr); None when x has none. *)
Definition eil_coeval_view {V Ty Sym En Fk Att G K Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (CT : sat_tables V Ty En Sym Fk Att G K Obj)
    : eil_view En Fk Att nat (term V Ty Sym Fk Att G K Obj) :=
  mk_eil_view
    (fun e => Some (sat_en En_eq_dec CT e))
    (fun x k => sat_fk Fk_eq_dec CT k x)
    (fun x a =>
       match sat_repr CT x with
       | Some r => Some (t_att a r)
       | None => None
       end).

(* A term of J's type algebra as a term of co-eval's answer: each
   generator y of J's type algebra becomes the labelled null inr y
   (the tag co-eval gives it, eval_coeval_pres.v ce_talg_sks). *)
Definition eil_up {V Ty Sym Fk Att En Sk Obj : Type}
    (u : talg_term V Ty Sym Sk Att Obj)
    : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
        (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj :=
  Spec.eval_coeval_pres.ce_term_map
    (fun e : Empty_set => match e return Fk with end)
    (fun e : Empty_set => match e return Att with end)
    (fun e : Empty_set => match e return Spec.eval_coeval_pres.ce_gen V En with end)
    (fun y => inr y : Spec.eval_coeval_pres.ce_sk V En Sk Att)
    u.

(* ------------------------------------------------------------------ *)
(* The type side.                                                      *)
(* ------------------------------------------------------------------ *)

(* A type algebra A over the typeside of S, as an instance presentation
   (base_talg.v: "The type algebra as a presentation. CQL: TAlg, fields
   sks and eqs"): over the schema with S's typeside and no entities,
   foreign keys, attributes or schema equations; no generators; A's
   generators as its labelled nulls, with their types; A's equations as
   its equations. Its collage (inst_collage) therefore holds the
   typeside's symbols and equations, A's generators and A's equations,
   and nothing else. *)
Definition eil_talg_pres {V Ty En Sym Fk Att Sk Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    : inst_pres V Ty Empty_set Sym Empty_set Empty_set Empty_set
        (talg_gen Sk Att) Obj :=
  Build_inst_pres
    (Spec.base_schema.Build_schema (Spec.base_schema.sch_ts S) [] [] [] [])
    []
    (talg_sks A)
    (map (fun p => Build_inst_eq (fst p) (snd p)) (talg_eqs A)).

(* External values (literals). A closed term t_obj o ty has sort ty
   when the first entry of java_tys for ty gives a class c and the class
   test accepts o in c (base_term_type.v, has_sort, rule hs_obj); it
   needs no equation to mention it. The theory of a collage gives a
   literal a sort only when one of its equations holds it
   (base_collage.v, kb_obj_entries). So every judgment below is read in
   the theory of the presentation with accepted literals declared
   (Spec.pi_universal.pu_sort_with / pu_eq_with: the collage plus one
   equation o = o per declared value, pi_inst.v pi_declare): the values
   in the list js, and the accepted values of the terms judged. *)

(* The accepted external values of a presentation P: each value, with
   its type, that occurs in an equation of P's collage (typeside,
   schema and instance equations, left side then right side, in order)
   and that the class test accepts at one of P's declared types
   (Spec.pi_universal.pu_obj_accepted). *)
Definition eil_pres_values {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) : list (Obj * Ty) :=
  Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P)))
    (flat_map
       (fun e => [Spec.base_collage.ceq_lhs e; Spec.base_collage.ceq_rhs e])
       (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P))).

(* The sort of a closed term t in a presentation P, with the values js
   and the accepted values of t declared (pu_sort_with: the sort against
   the symbol table of that theory, in the empty context, the same
   reading as pres_en_term of base_saturate_correct.v). None: no sort. *)
Definition eil_pres_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    (t : term V Ty Sym Fk Att Gen Sk Obj) : option (Ty + En) :=
  Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En_eq_dec P js t.

(* The sort of a closed term of the type algebra A over S's typeside:
   its sort in eil_talg_pres S A, with js and u's accepted values
   declared. *)
Definition eil_talg_sort {V Ty En Sym Fk Att Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (js : list (Obj * Ty))
    (u : talg_term V Ty Sym Sk Att Obj) : option (Ty + Empty_set) :=
  eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec
    (eil_talg_pres S A) js u.

(* Two closed terms of the type algebra A are equal in it: provably
   equal (pu_eq_with, in the empty context) in eil_talg_pres S A with
   js and the accepted values of u and w declared, i.e. from the
   typeside's equations, A's equations and the equations o = o of the
   declared values. *)
Definition eil_talg_provable {V Ty En Sym Fk Att Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (js : list (Obj * Ty))
    (u w : talg_term V Ty Sym Sk Att Obj) : Prop :=
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec
    (eil_talg_pres S A) js u w.

(* The external values both sides of the type-side isomorphism are read
   with: the accepted values of the presentation of A over S
   (eil_talg_pres S A), then those of P. So a literal that only one of
   the two presentations' equations mentions is declared on both
   sides. *)
Definition eil_shared_values {V Ty En Sym Fk Att Sk Obj En' Fk' Att' G K Cls
                              : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (P : inst_pres V Ty En' Sym Fk' Att' G K Obj) : list (Obj * Ty) :=
  eil_pres_values java_tys obj_test Ty_eq_dec (eil_talg_pres S A)
  ++ eil_pres_values java_tys obj_test Ty_eq_dec P.

(* up is an isomorphism of the type sides, from the type algebra A over
   S's typeside to the presentation P, both read with the shared values
   js = eil_shared_values S A P declared (and, in each judgment, the
   accepted values of the terms judged): for every type ty,
     - up keeps the type: a closed term of type ty in A goes to a
       closed term of type ty in P;
     - up is well defined and one to one on values: two terms of type
       ty are equal in A exactly when their images are provably equal
       in P;
     - up is onto: every closed term of type ty in P is provably equal
       in P to the image of a term of type ty in A.
   So for each type ty, up gives a bijection from the closed terms of
   type ty modulo equality in A to the closed terms of type ty modulo
   provable equality in P: the type components of an isomorphism of
   instances. External values are closed terms of their type on both
   sides (rule hs_obj), whether or not an equation mentions them. *)
Definition eil_talg_iso {V Ty En Sym Fk Att Sk Obj En' Fk' Att' G K Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (Fk'_eq_dec  : forall x y : Fk',  {x = y} + {x <> y})
    (Att'_eq_dec : forall x y : Att', {x = y} + {x <> y})
    (G_eq_dec    : forall x y : G,    {x = y} + {x <> y})
    (K_eq_dec    : forall x y : K,    {x = y} + {x <> y})
    (En'_eq_dec  : forall x y : En',  {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (P : inst_pres V Ty En' Sym Fk' Att' G K Obj)
    (up : talg_term V Ty Sym Sk Att Obj -> term V Ty Sym Fk' Att' G K Obj)
    : Prop :=
  let js := eil_shared_values java_tys obj_test Ty_eq_dec S A P in
  let asort := eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 Att_eq_dec Sk_eq_dec Obj_eq_dec S A js in
  let psort := eil_pres_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk'_eq_dec Att'_eq_dec G_eq_dec K_eq_dec Obj_eq_dec
                 En'_eq_dec P js in
  let aeq := eil_talg_provable java_tys obj_test V_eq_dec Ty_eq_dec
               Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S A js in
  let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
               Ty_eq_dec Sym_eq_dec Fk'_eq_dec Att'_eq_dec G_eq_dec K_eq_dec
               Obj_eq_dec En'_eq_dec P js in
  (forall u ty, asort u = Some (inl ty) -> psort (up u) = Some (inl ty))
  /\ (forall u w ty,
        asort u = Some (inl ty) -> asort w = Some (inl ty) ->
        (aeq u w <-> peq (up u) (up w)))
  /\ (forall t ty,
        psort t = Some (inl ty) ->
        exists u, asort u = Some (inl ty) /\ peq t (up u)).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_id_law.v). Statements only.           *)
(* ------------------------------------------------------------------ *)

(* Eval along the identity query. I is an instance presentation, S its
   schema, both well formed (sch_wf of base_schema_check.v and inst_wf
   of base_instance_check.v, for one choice of external types java_tys
   and test obj_test), T its saturation (with any decider d and step
   limit), A its type algebra; q is any decider for eval's WHERE questions. When eval
   of query_id v S on T, A, q finishes with o, then o's type algebra is
   A, and some f is an isomorphism from I (eil_tables_view of T, A) to
   o (eil_eval_view) under which each attribute value is the same term
   of A. *)
Definition eval_id_iso : Prop :=
  forall (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (o : Spec.eval_inst.eval_out V Ty Sym En Fk Att En Fk Att Gen Sk Obj),
    let S := inst_sch I in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* I is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage I) T = ta_ok A ->
    Spec.eval_inst.eval_inst V Ty Sym En Fk Att En Fk Att Gen Sk Obj
      V_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec (Spec.eval_query_id.query_id v S) T A q
    = Spec.eval_inst.ev_ok o ->
    Spec.eval_inst.evo_talg o = A
    /\ exists f,
         eil_iso Fk_eq_dec Att_eq_dec S
           (eil_tables_view En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A)
           (eil_eval_view V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o)
           (fun w1 w2 => w1 = w2) f.

(* Co-eval along the identity query. IJ is an instance presentation, S
   its schema, both well formed (sch_wf of base_schema_check.v and
   inst_wf of base_instance_check.v, for one choice of external types
   java_tys and test obj_test); JT is its saturation with a decider dJ that answers
   rightly on the entity-side collage saturation builds for IJ, and JA
   its type algebra: J. When coeval_tables of query_id v S on J (J's
   schema S; any options o, decider d, step limit fuel, equation order,
   reduction rounds, consistency switches, schema-expression forms XJ,
   XQ) finishes with out, and d answers rightly on the entity-side
   collage saturation builds from out's collage, then, with P the
   answer's presentation and CT its tables:
     - labelled nulls: (inr y, ty) is a labelled null of P exactly when
       (y, ty) is a generator of JA, and P has no other labelled null;
     - some f is an isomorphism from J (eil_tables_view of JT, JA) to
       the answer (eil_coeval_view of CT) under which the answer's
       value a(r) at f e x is provably equal in P to J's value at x
       with each generator y renamed inr y (eil_up); provably equal in
       P with the shared external values (eil_shared_values S JA P)
       and those of the two terms declared (pu_eq_with);
     - the type side: eil_up is an isomorphism from J's type algebra JA
       (over S's typeside) to P at every type (eil_talg_iso, both sides
       read with the same external values declared): it keeps types,
       two terms are equal in JA exactly when their renamings are
       provably equal in P, and every closed term of a type in P is
       provably equal to the renaming of a term of JA.
   java_tys and obj_test are the ones S and IJ are well formed for. *)
Definition coeval_id_iso : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En Fk Att Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (v : V)
         (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (dJ : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att Obj)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj
                (collage V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En Fk Att En Att
                  Sk Obj),
    let S := inst_sch IJ in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
                Att_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that answers rightly *)
    (exists Z qz,
       sat_en_collage S (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* the run finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z q,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok q ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory Z) q) ->
    (forall y ty,
       In (y, ty) (talg_sks JA) <-> In (inr y, ty) (inst_sks P))
    /\ (forall k ty, In (k, ty) (inst_sks P) -> exists y, k = inr y)
    /\ exists f,
         eil_iso Fk_eq_dec Att_eq_dec S
           (eil_tables_view En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec JT JA)
           (eil_coeval_view En_eq_dec Fk_eq_dec CT)
           (fun w1 w2 =>
              Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
                En_eq_dec P
                (eil_shared_values java_tys obj_test Ty_eq_dec S JA P)
                w2 (eil_up w1))
           f
    /\ eil_talg_iso java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
         Att_eq_dec Sk_eq_dec Obj_eq_dec Fk_eq_dec Att_eq_dec GD KD En_eq_dec
         S JA P (fun u => eil_up u).
