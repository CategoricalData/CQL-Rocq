(* Status: PARTLY PROVED. `eval_rows_transforms` is proved
   (Proofs/eval_inst_valid.v). `eval_inst_valid` is not proved yet. *)

(* Piece eval-inst-valid: the result of eval is a valid instance, and its
   rows are the transforms from the frozen instance (paper defGamma).
   Here, for runs of eval_inst that finish, on a query that
   eval_query_check accepts, on the tables and type algebra of a
   well-formed instance on the query's source schema, with FROM clauses
   of entity-sorted variables only (evv_scope); eval_inst_valid also
   assumes, among others, the WHERE clause of every block with an empty
   FROM clause provable in I (evv_valid_scope):
     - eval_out_valid        validity of an eval result as an instance on
                             the target schema: the conditions CQL's
                             Instance.validate / validateMore /
                             checkSatisfaction check on it (defined here;
                             reusable);
     - eval_inst_valid       eval's result satisfies eval_out_valid;
     - eval_rows_transforms  the rows of a target entity correspond to the
                             transforms from the frozen instance of its
                             block to I, up to provable equality in I.
   Nothing is claimed about runs that stop.
   "Provably equal in I" is read with literals declared: an external
   value the class test accepts is a term of I even when none of I's
   equations mentions it, as the sort rule hs_obj makes it a well-sorted
   term. In part (4) of eval_out_valid (the target equations) it is the
   project's shared wide rule Spec.sigma_pointwise.lit_provable over I's
   collage theory, with lit_ok of I's schema: some finite list of
   accepted literals added. In evv_tf_valid, evv_tf_same and evv_empty_from_where it
   stays Spec.pi_universal.pu_eq_with... [] (only the accepted literals
   of the two terms compared declared). The deciders eval and
   eval_query_check ask are taken to answer rightly with literals
   declared too (scope).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_decide
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.rel_query Spec.eval_query_check Spec.eval_inst.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema_check Spec.pi_inst Spec.pi_universal
  Spec.sigma_pointwise.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Reading the result.                                                 *)
(* ------------------------------------------------------------------ *)

(* The value of the first entry of l whose key is equal to r by the test
   eqb. Used with eval_inst.eval_row_eqb (CQL: Row.equals), the equality
   CQL's maps from rows use. *)
Fixpoint evv_row_lookup {R X : Type} (eqb : R -> R -> bool) (r : R)
    (l : list (R * X)) {struct l} : option X :=
  match l with
  | [] => None
  | (r', v) :: l' => if eqb r r' then Some v else evv_row_lookup eqb r l'
  end.

(* A term of the target schema in the variable x, evaluated in the
   result o at the row r: x stands for r (CQL: Gen(r) substituted for
   the equation's variable); a foreign key is read from evo_fks, an
   attribute from evo_atts (the first entry of the row, then of the
   key); a typeside symbol is kept on the values of its arguments; an
   external value stays. inl: a row of the result; inr: a value in the
   type algebra. None when a variable other than x occurs, the tables
   hold no entry, or the term mixes sorts. It goes down the term once,
   so it always ends. *)
Fixpoint evv_eval {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (x : V)
    (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (t : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) {struct t}
    : option (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj
              + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) :=
  let req := Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  match t with
  | t_var v => if V_eq_dec v x then Some (inl r) else None
  | t_fk k arg =>
      match evv_eval V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec o x r arg with
      | Some (inl r') =>
          match evv_row_lookup req r' (Spec.eval_inst.evo_fks o) with
          | Some fl =>
              option_map inl (Spec.base_term_type.assoc_lookup Fk2_eq_dec k fl)
          | None => None
          end
      | _ => None
      end
  | t_att a arg =>
      match evv_eval V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec o x r arg with
      | Some (inl r') =>
          match evv_row_lookup req r' (Spec.eval_inst.evo_atts o) with
          | Some al =>
              option_map inr (Spec.base_term_type.assoc_lookup Att2_eq_dec a al)
          | None => None
          end
      | _ => None
      end
  | t_sym f args =>
      let fix go (ts : list (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj))
          : option (list (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match evv_eval V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                    Sk_eq_dec Obj_eq_dec o x r u with
            | Some (inr v) =>
                match go us with
                | Some vs => Some (v :: vs)
                | None => None
                end
            | _ => None
            end
        end in
      match go args with
      | Some vs => Some (inr (t_sym f vs))
      | None => None
      end
  | t_obj ob ty => Some (inr (t_obj ob ty))
  | t_gen g => match g with end
  | t_sk s => match s with end
  end.

(* The declarations a value of the result's type algebra is sort-checked
   against: the target schema's typeside signature, the passed-in Java
   classes of its types, and as labelled nulls the type algebra's
   generators with their types (CQL: the result's sks are the type
   algebra's generators, EvalAlgebra.sk(y) = Term.Sk(y)). A value has no
   entity, foreign key, attribute or generator in it, so those lists are
   empty. *)
Definition evv_value_decls {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (D : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : Spec.base_term_type.term_decls Ty En2 Sym Empty_set Empty_set Empty_set
        (Spec.base_talg.talg_gen Sk Att1) Cls :=
  Spec.base_term_type.Build_term_decls
    (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts D))
    java_tys
    []
    []
    []
    []
    (Spec.base_talg.talg_sks (Spec.eval_inst.evo_talg o)).

(* ------------------------------------------------------------------ *)
(* Validity of an eval result.                                         *)
(* ------------------------------------------------------------------ *)

(* One equation of the target schema D holds at the row r of the result
   o: both sides evaluated at r (evv_eval, the equation's variable
   standing for r) give rows that are equal by CQL's Row.equals
   (eval_inst.eval_row_eqb), or give values whose terms over the source
   schema (eval_inst.ev_reprT, I's reprT) are provably equal in I with
   all accepted literals: provable in I's collage theory, in the empty context,
   with some finite list of external values added that I's schema
   accepts (Spec.sigma_pointwise.lit_provable over
   col_theory (inst_collage I), with Spec.sigma_pointwise.lit_ok on
   inst_sch I). A literal is a constant of the typeside, so a type that
   accepts one has a value whether or not I mentions it. CQL:
   checkSatisfaction, with the result's dp().eq = EvalInstance.eq; CQL
   reads the equation without literals I does not mention. *)
Definition evv_eq_holds {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj)
    (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  let ev t := evv_eval V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec o (Spec.base_schema.sch_eq_var e) r t in
  match ev (Spec.base_schema.sch_eq_lhs e), ev (Spec.base_schema.sch_eq_rhs e) with
  | Some (inl rl), Some (inl rr) =>
      Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec rl rr = true
  | Some (inr yl), Some (inr yr) =>
      exists tl tr,
        Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          T yl = Spec.eval_inst.ev_ok tl
        /\ Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             T yr = Spec.eval_inst.ev_ok tr
        /\ Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
             (Spec.base_saturate_correct.col_theory
                (Spec.base_collage.inst_collage I))
             (Spec.sigma_pointwise.lit_ok java_tys obj_test
                (Spec.base_instance.inst_sch I))
             [] tl tr
  | _, _ => False
  end.

(* The result o is a valid instance on the target schema D. I and T are
   the input instance and its tables: the result's type-sorted equality
   is decided in I (CQL: EvalInstance.eq asks I's dp after I's reprT).
   The conditions, as CQL's Instance.validate, validateMore and
   checkSatisfaction check them on the result:
     (1) every entity of D has an entry in evo_ens (the result's rows of
         that entity), and every entry is at an entity of D;
     (2) foreign keys: for every row r of an entity e and every foreign
         key k: e -> e2 of D, the result's foreign-key table has an entry
         for r, which sends k to a row of e2;
     (3) attributes: for every row r of an entity e and every attribute
         a: e -> ty of D, the result's attribute table has an entry for
         r, which gives a a value of the type ty in the result's type
         algebra (base_term_type.has_sort, against evv_value_decls);
     (4) equations: every equation of D holds at every row of its entity
         (evv_eq_holds: provable equality in I read the wide way,
         Spec.sigma_pointwise.lit_provable with lit_ok of I's schema,
         java_tys and obj_test saying which literals are accepted). *)
Definition eval_out_valid {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (D : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : Prop :=
  let req := Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec in
  let rows_of e := Spec.base_term_type.assoc_lookup En2_eq_dec e
                     (Spec.eval_inst.evo_ens o) in
  (* (1) entities *)
  (forall e, In e (Spec.base_schema.sch_ens D) -> exists p, rows_of e = Some p)
  /\ (forall e p, In (e, p) (Spec.eval_inst.evo_ens o) ->
        In e (Spec.base_schema.sch_ens D))
  (* (2) foreign keys *)
  /\ (forall e vs rs r k e2,
        rows_of e = Some (vs, rs) -> In r rs ->
        Spec.base_term_type.assoc_lookup Fk2_eq_dec k (Spec.base_schema.sch_fks D)
        = Some (e, e2) ->
        exists fl r' vs2 rs2,
          evv_row_lookup req r (Spec.eval_inst.evo_fks o) = Some fl
          /\ Spec.base_term_type.assoc_lookup Fk2_eq_dec k fl = Some r'
          /\ rows_of e2 = Some (vs2, rs2)
          /\ In r' rs2)
  (* (3) attributes *)
  /\ (forall e vs rs r a ty,
        rows_of e = Some (vs, rs) -> In r rs ->
        Spec.base_term_type.assoc_lookup Att2_eq_dec a (Spec.base_schema.sch_atts D)
        = Some (e, ty) ->
        exists al y,
          evv_row_lookup req r (Spec.eval_inst.evo_atts o) = Some al
          /\ Spec.base_term_type.assoc_lookup Att2_eq_dec a al = Some y
          /\ Spec.base_term_type.has_sort obj_test
               (evv_value_decls java_tys D o) [] [] y
               (Spec.base_term_type.s_ty ty))
  (* (4) equations *)
  /\ (forall eq vs rs r,
        In eq (Spec.base_schema.sch_eqs D) ->
        rows_of (Spec.base_schema.sch_eq_en eq) = Some (vs, rs) -> In r rs ->
        evv_eq_holds java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
          En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec I T o eq r).

(* ------------------------------------------------------------------ *)
(* Rows as transforms.                                                 *)
(* ------------------------------------------------------------------ *)

(* The transform a row r of a block b names: from the frozen instance of
   b on S (rel_query.qb_frozen) to I, sending each entity-sorted FROM
   variable x to I's representative (base_saturate.sat_repr) of the row
   of I held in r's cell for x. No labelled-null images (the FROM clause
   has no type-sorted variable in the scope below). None when a cell is
   missing, is not a row of I, or the row has no representative. *)
Definition evv_row_tf {V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
    (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    : option (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V Gen Sk Obj) :=
  let fix imgs (gs : list (V * En1))
      : option (list (V * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
    match gs with
    | [] => Some []
    | (x, _) :: gs' =>
        match Spec.base_term_type.assoc_lookup V_eq_dec x
                (Spec.eval_inst.er_cells r) with
        | Some (inl n) =>
            match Spec.base_saturate.sat_repr T n, imgs gs' with
            | Some t, Some l => Some ((x, t) :: l)
            | _, _ => None
            end
        | _ => None
        end
    end in
  match imgs (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) with
  | Some l => Some (Spec.base_transform.Build_transform
                      (Spec.rel_query.qb_frozen S b) I l [])
  | None => None
  end.

(* h is a transform of presented instances from its source to its target
   (paper: a morphism of presentations; Lean AlgPresentation.Hom): every
   generator and labelled null of the source has an image, of the right
   sort in the target's collage theory, and every equation of the source
   holds after translation, up to provable equality in the target with
   literals (base_transform_check.tf_respects_eqs with
   Spec.pi_universal.pu_eq_with... (tf_dst h) []: the target's collage
   equations, with the accepted external values of the two translated
   sides declared). *)
Definition evv_tf_valid {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : Prop :=
  let th := Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h)) in
  (forall g en,
     Spec.base_term_type.maps_to
       (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
     exists v,
       Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v
       /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
            Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th [] v
          = Some (inr en))
  /\ (forall s ty,
        Spec.base_term_type.maps_to
          (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ty ->
        exists v,
          Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v
          /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
               th [] v
             = Some (inl ty))
  /\ Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
       (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
          En_eq_dec (Spec.base_transform.tf_dst h) [])
       h.

(* h and h' are the same transform: same source, same target, and every
   generator and labelled null of the source has images under both that
   are provably equal in the target with literals
   (Spec.pi_universal.pu_eq_with... (tf_dst h) []). *)
Definition evv_tf_same {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
    (h h' : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : Prop :=
  let prov := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
                Sk2_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_transform.tf_dst h) [] in
  Spec.base_transform.tf_src h = Spec.base_transform.tf_src h'
  /\ Spec.base_transform.tf_dst h = Spec.base_transform.tf_dst h'
  /\ (forall g,
        Spec.base_term_type.has_key
          (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g ->
        exists v v',
          Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v
          /\ Spec.base_transform.tf_gen_img Gen1_eq_dec h' g = Some v'
          /\ prov v v')
  /\ (forall s,
        Spec.base_term_type.has_key
          (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ->
        exists v v',
          Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v
          /\ Spec.base_transform.tf_sk_img Sk1_eq_dec h' s = Some v'
          /\ prov v v').

(* ------------------------------------------------------------------ *)
(* The scope.                                                          *)
(* ------------------------------------------------------------------ *)

(* Every decider d_of e builds answers rightly on the collage it was
   built for. *)
Definition evv_deciders_right {V Ty En1 Sym Fk1 Att1 En2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
    : Prop :=
  forall e fuel Z q,
    d_of e fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q.

(* Every return term has the type of the target attribute it fills:
   for a target attribute a: e -> ty of q_dst Q, its return term, read
   in the frozen instance of the block of e, has sort ty. Sources: the
   Lean Query's RETURN is "the context morphism Q_r: Q_f -> Q_a", which
   gives each return variable a term of its own sort; CQL compares the
   two sorts while reading a query literal ("the comparison of a return
   term's sort with the target attribute's type, QueryExpRaw.processAtt",
   in the notes of eval_query_check.v), a check eval_query_check does
   not make. *)
Definition evv_returns_typed {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (src_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  forall a e ty t b,
    Spec.base_term_type.assoc_lookup Att2_eq_dec a
      (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q)) = Some (e, ty) ->
    Spec.rel_query.q_att_of Att2_eq_dec Q a = Some t ->
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    Spec.eval_query_check.q_frozen_type V Ty En1 Sym Fk1 Att1 Obj Cls
      src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec (Spec.rel_query.q_src Q) b t
    = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty).

(* The FROM variables of each block are pairwise distinct. Sources: CQL
   holds a FROM clause as "LinkedHashMap<String, Chc<En1, Ty>>" (one
   entry per variable). When it reads a query literal, a repeat with the
   same entity is merged into one variable (Util.toMapSafely; comparison
   dup_from: CQL gives 2 rows where
   Spec.eval_inst gives 4), so this conjunct excludes some inputs CQL
   accepts; eval_query_check does not test it. *)
Definition evv_from_distinct {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  forall e b,
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    NoDup (map fst (Spec.rel_query.qb_from b)).

(* Every block with an empty FROM clause has its WHERE clause provable in
   I: the empty transform from the block's frozen instance to I (the
   transform evv_row_tf names for the one row of such a block) is valid
   (evv_tf_valid, with literals declared), that is every WHERE equation,
   carried over unchanged, is provably equal in I. Sources: eval_inst and
   CQL give such a block one row and check WHERE only when a FROM variable
   is added (Spec.eval_inst.ev_block, EvalAlgebra.eval/extend); the
   paper's rows are the transforms out of the frozen instance
   FROM/WHERE (defGamma, 9-queries.tex 3.11), which has one exactly when
   WHERE is provable. On blocks that meet this conjunct the two readings
   give the same one row; blocks that do not are left out of the scope
   of eval_inst_valid (evv_valid_scope). It
   is not an assumption of eval_rows_transforms. *)
Definition evv_empty_from_where {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : Prop :=
  forall e b,
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    Spec.rel_query.qb_from b = [] ->
    evv_tf_valid src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En1_eq_dec
      (Spec.base_transform.Build_transform
         (Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b) I [] []).

(* The scope shared by both statements,
   and the scope of eval_rows_transforms:
     - I is an instance presentation on Q's source schema, well formed
       (base_instance_check.inst_wf);
     - T is the saturation of I (base_saturate.saturate_inst) with a
       decider d that answers rightly on the collage saturation builds,
       and A is the type algebra of I built from T (base_talg.talg_of);
     - q, the decider eval asks WHERE questions, answers rightly for I's
       collage theory, and also for I's collage theory with any list of
       accepted external values declared (the theory the conclusion's
       provability reads);
     - eval_query_check accepts Q (eqc_ok, query-level switch off), with
       deciders d_of that answer rightly (evv_deciders_right);
     - every FROM clause of Q binds entity-sorted variables only;
     - the FROM variables of each block are pairwise distinct
       (evv_from_distinct);
     - eval_inst on Q, T, A, q finishes with the result o.
   The conjuncts only eval_inst_valid takes are in evv_valid_scope
   below. *)
Definition evv_scope {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
           (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (fuel : nat)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : Prop :=
  Spec.base_instance.inst_sch I = Spec.rel_query.q_src Q
  /\ Spec.base_instance_check.inst_wf src_java_tys obj_test I
  /\ (exists Z qz,
        Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch I)
          (Spec.base_collage.inst_collage I)
        = Spec.base_saturate.run_ok Z
        /\ d fuel Z = Spec.base_decide.built_ok qz
        /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
             (Spec.base_saturate_correct.col_theory Z) qz)
  /\ Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec d fuel I
     = Spec.base_saturate.run_ok T
  /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) T
     = Spec.base_talg.ta_ok A
  /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I))
       q
  (* q answers rightly with literals declared: for every list js of
     external values the class test accepts at a type of I's collage,
     q's answers are right for I's collage with js declared
     (Spec.pi_inst.pi_declare, an equation o = o each). This is the body
     of Spec.pi_universal.pu_decider_right for the one question function
     q, built on I's collage. The conclusion reads provability in such a
     theory (Spec.pi_universal.pu_eq_with), and q's answers decide which
     rows eval keeps; without this conjunct q may answer "equal" to a
     question about two literals I's equations never mention (not a
     question of I's collage theory alone), and eval keeps a row whose
     WHERE equation is not provable with literals either. *)
  /\ (forall js : list (Obj * Ty),
        (forall p, In p js ->
           Spec.pi_universal.pu_obj_accepted src_java_tys obj_test Ty_eq_dec
             (Spec.base_sig.sig_sorts
                (Spec.base_collage.col_sig (Spec.base_collage.inst_collage I)))
             p = true) ->
        Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
          (Spec.base_saturate_correct.col_theory
             (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) js))
          q)
  /\ evv_deciders_right V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec Obj_eq_dec d_of
  /\ Spec.eval_query_check.eval_query_check src_java_tys dst_java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q
     = Spec.eval_query_check.eqc_ok
  /\ (forall e b,
        Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
        Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b) = [])
  /\ evv_from_distinct En2_eq_dec Q
  /\ Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
     = Spec.eval_inst.ev_ok o.

(* The scope of eval_inst_valid (borders 1 and 2): evv_scope, and
     - one map of external (Java) types for source and target
       (src_java_tys = dst_java_tys);
     - one typeside for source and target: the typeside of Q's source
       schema is that of its target schema;
     - Q's target schema is well formed (base_schema_check.sch_wf);
     - the deciders d_of answer rightly also with any list of accepted
       external values declared (Spec.pi_universal.pu_decider_right);
     - every return term has the type of its target attribute
       (evv_returns_typed);
     - every block with an empty FROM clause has its WHERE clause
       provable in I (evv_empty_from_where; this exclusion is an
       assumption of the eval_inst_valid proposition only).
   Each is needed by eval_out_valid on the target side (parts (3), (4))
   or by border 2; eval_rows_transforms reads none of them. *)
Definition evv_valid_scope {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (src_java_tys dst_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
           (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
    (fuel : nat)
    (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
    (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : Prop :=
  evv_scope src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q I d fuel T A q d_of qfuel fk_dv o
  (* one java-type map for both sides: Ty, Sym, Obj are "shared" between
     source and target (rel_query.v, eval_inst.v) *)
  /\ src_java_tys = dst_java_tys
  (* one typeside for source and target: the paper's bimodules and the
     Lean's Bimodule (R S: Schema 𝒯) and Query are over one typeside 𝒯;
     CQL compares no typesides when it reads a query literal
     (QueryExpRaw.type) *)
  /\ Spec.base_schema.sch_ts (Spec.rel_query.q_src Q)
     = Spec.base_schema.sch_ts (Spec.rel_query.q_dst Q)
  (* the target schema is well formed (base_schema_check.sch_wf):
     CQL refuses a schema that fails it when it reads the
     schema (Schema.validate), for instance an equation
     whose sides have different sorts ("lhs sort is... but rhs sort
     is...") *)
  /\ Spec.base_schema_check.sch_wf dst_java_tys obj_test
       (Spec.rel_query.q_dst Q)
  (* each d_of e answers rightly with literals declared
     (Spec.pi_universal.pu_decider_right, with the source java map: the
     frozen instances are on the source schema). eval_query_check asks
     d_of about target equations carried to the frozen instance; without
     this conjunct d_of may answer "equal" to two different literals the
     frozen instance never mentions, and part (4) of eval_out_valid
     fails with literals declared. *)
  /\ (forall e : En2,
        Spec.pi_universal.pu_decider_right src_java_tys obj_test V_eq_dec
          Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
          Obj_eq_dec En1_eq_dec (d_of e))
  /\ evv_returns_typed src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Q
  /\ evv_empty_from_where src_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec Q I.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/eval_inst_valid.v.                *)
(* ------------------------------------------------------------------ *)

(* Eval's result is a valid instance on Q's target schema. Paper:
   Gamma_M(J) is an R-instance (defGamma); CQL: EvalInstance runs
   validate and validateMore on it (below a size, not modelled), and
   SaturatedInstance runs checkSatisfaction. *)
Definition eval_inst_valid : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                          (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (qfuel : nat) (fk_dv : Fk2 -> bool)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    evv_valid_scope src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q I d fuel T A q d_of qfuel fk_dv o ->
    eval_out_valid dst_java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.rel_query.q_dst Q) I T o.

(* The rows of a target entity e, whose block is b, are the transforms
   from the frozen instance of b to I, up to provable equality in I.
   Paper defGamma: (Gamma_Q J)(e) = S-Inst(M_e, J).
     (a) every row of e names a transform from the frozen instance to I
         (evv_row_tf) that is valid (evv_tf_valid); stated for blocks
         with a non-empty FROM clause (an empty FROM clause gives one
         row with no WHERE equation checked); this proposition does not take evv_empty_from_where;
     (b) every valid transform from the frozen instance to I is the same
         transform (evv_tf_same) as the one some row of e names;
     (c) the rows of e are pairwise distinct, and two rows that name the
         same transform are the same row. *)
Definition eval_rows_transforms : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                          (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (qfuel : nat) (fk_dv : Fk2 -> bool)
         (o : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (e : En2) (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
         (vs : list V)
         (rs : list (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)),
    evv_scope src_java_tys dst_java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q I d fuel T A q d_of qfuel fk_dv o ->
    Spec.rel_query.q_block_of En2_eq_dec Q e = Some b ->
    Spec.base_term_type.assoc_lookup En2_eq_dec e (Spec.eval_inst.evo_ens o)
    = Some (vs, rs) ->
    let row_tf := evv_row_tf V_eq_dec (Spec.rel_query.q_src Q) b I T in
    let valid := evv_tf_valid src_java_tys obj_test V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec in
    let same := evv_tf_same src_java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec in
    (* (a) *)
    (Spec.rel_query.qb_from b <> [] ->
     forall r, In r rs -> exists h, row_tf r = Some h /\ valid h)
    (* (b) *)
    /\ (forall h,
          Spec.base_transform.tf_src h
          = Spec.rel_query.qb_frozen (Spec.rel_query.q_src Q) b ->
          Spec.base_transform.tf_dst h = I ->
          valid h ->
          exists r h', In r rs /\ row_tf r = Some h' /\ same h h')
    (* (c) *)
    /\ NoDup rs
    /\ (forall r r' h h',
          In r rs -> In r' rs -> row_tf r = Some h -> row_tf r' = Some h' ->
          same h h' -> r = r').
