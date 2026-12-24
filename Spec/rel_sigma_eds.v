(* Piece rel-sigma-eds: Sigma on constraints, `sigma F C`.
   Also here, because no other piece defines them and Sigma rebuilds its
   answer through them: one constraint (an embedded dependency, ED), a
   list of constraints over a schema, and what CQL's `Constraints`
   constructor does to its EDs (copy into maps and sets, `desugar`,
   `uniqueness`).
   Sigma on one ED (CQL ED.sigma): every variable keeps its name; a
   variable whose sort is an entity gets that entity's image under F; a
   variable whose sort is a type keeps it; both sides of every equation
   of the forall-where and the exists-where part are translated along F
   (base_translate.v); `unique` is kept.  Sigma on constraints (CQL
   Constraints.sigma): Sigma on each ED, in order, and the list rebuilt
   over the target schema of F through the constructor.
   An image F does not have gives an error value naming it; no
   constraint is made up (CQL throws there).
   Typing of the expression (CQL EdsExpSigma.type): the source schema
   expression of the mapping must equal the schema expression of the
   constraints; the answer is the mapping's target expression.
   Not here: ED.validate (the sort check of an ED against a schema, run
   by the constructor), reading a constraints literal, the chase.
   Sources: CQL EdsExpSigma.java, Constraints.java, ED.java, Chc.java,
   Pair.java, Term.java, Mapping.java, EdsExpRaw.java.*)

From Stdlib Require Import List.
Import ListNotations.
Local Open Scope bool_scope.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_translate.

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
(* Small list tools.                                                   *)
(* ------------------------------------------------------------------ *)

Section ListTools.

  Variable A : Type.
  Variable eqb : A -> A -> bool.

  (* The elements of l without repeats, by eqb: the first occurrence is
     kept, every later one equal to it is dropped. CQL: copying a
     collection into a THashSet. *)
  Fixpoint dedup_by (l : list A) : list A :=
    match l with
    | [] => []
    | x :: l' => x :: filter (fun y => negb (eqb x y)) (dedup_by l')
    end.

End ListTools.

Arguments dedup_by {A} eqb l.

Section KeyTools.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.

  (* The entries of l with one entry per key: the first entry of each
     key is kept, later entries of the same key are dropped. Read with
     maps_to (first entry counts), the map is unchanged. CQL: copying a
     map into a THashMap. *)
  Definition dedup_keys (l : list (K * X)) : list (K * X) :=
    dedup_by (fun p q => if K_eq_dec (fst p) (fst q) then true else false) l.

End KeyTools.

Arguments dedup_keys {K X} K_eq_dec l.

(* Equality on Empty_set (no generators, no labelled nulls). *)
Definition empty_set_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

(* ------------------------------------------------------------------ *)
(* One constraint (ED) and a list of constraints.                      *)
(* ------------------------------------------------------------------ *)

Section Ed.

  (* V names of variables (CQL: String); Ty, En, Sym, Fk, Att, Obj as
     in base_schema.v. *)
  Variables V Ty En Sym Fk Att Obj : Type.

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).

  (* An embedded dependency
       forall ed_as where ed_awh -> exists [unique] ed_es where ed_ewh
     CQL ED.java:
       ed_as      forall variables |-> sort.             CQL: As
       ed_es      exists variables |-> sort.             CQL: Es
       ed_awh     forall-where equations, (left, right). CQL: Awh
       ed_ewh     exists-where equations, (left, right). CQL: Ewh
       ed_unique  written with `exists unique`.          CQL: isUnique
     A sort is s_ty (CQL Chc left, a type) or s_en (CQL Chc right, an
     entity). ed_as and ed_es are maps written as lists, read with
     maps_to (first entry of a key counts); ed_awh and ed_ewh are sets
     written as lists. *)
  Record ed : Type := Build_ed {
    ed_as     : list (V * sort Ty En);
    ed_es     : list (V * sort Ty En);
    ed_awh    : list (stm * stm);
    ed_ewh    : list (stm * stm);
    ed_unique : bool
  }.

  (* A list of constraints over a schema.  CQL Constraints.java:
       cs_schema  the schema.        CQL: schema
       cs_eds     the EDs, in order. CQL: eds (a List) *)
  Record constraints : Type := Build_constraints {
    cs_schema : schema V Ty En Sym Fk Att Obj;
    cs_eds    : list ed
  }.

End Ed.

Arguments ed V Ty En Sym Fk Att Obj : clear implicits.
Arguments Build_ed {V Ty En Sym Fk Att Obj} _ _ _ _ _.
Arguments ed_as {V Ty En Sym Fk Att Obj} _.
Arguments ed_es {V Ty En Sym Fk Att Obj} _.
Arguments ed_awh {V Ty En Sym Fk Att Obj} _.
Arguments ed_ewh {V Ty En Sym Fk Att Obj} _.
Arguments ed_unique {V Ty En Sym Fk Att Obj} _.
Arguments constraints V Ty En Sym Fk Att Obj : clear implicits.
Arguments Build_constraints {V Ty En Sym Fk Att Obj} _ _.
Arguments cs_schema {V Ty En Sym Fk Att Obj} _.
Arguments cs_eds {V Ty En Sym Fk Att Obj} _.

(* ------------------------------------------------------------------ *)
(* Building an ED, desugar, uniqueness (the Constraints constructor    *)
(* without ED.validate).                                               *)
(* ------------------------------------------------------------------ *)

Section Build.

  Variables V Ty En Sym Fk Att Obj : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation ED := (ed V Ty En Sym Fk Att Obj).

  (* Are two equations the same pair of terms?  CQL: Pair.equals, with
     Term equality (== on terms made through the shared cache, that is
     equals2, which term_eqb of base_term.v encodes). *)
  Definition eq_pair_eqb (p q : stm * stm) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec (fst p) (fst q)
    && term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec (snd p) (snd q).

  (* What the data constructor of ED stores (ED.java lines 979-982):
     the two variable maps copied into maps, the two equation
     collections copied into sets. No check. *)
  Definition ed_copy (as_ es : list (V * sort Ty En))
      (awh ewh : list (stm * stm)) (u : bool) : ED :=
    Build_ed (dedup_keys V_eq_dec as_) (dedup_keys V_eq_dec es)
      (dedup_by eq_pair_eqb awh) (dedup_by eq_pair_eqb ewh) u.

  (* The answer of the data constructor of ED.
       edm_ok x            the ED
       edm_unique_no_exists
                           refused: `unique` with no exists variables
                           (CQL: Util.anomaly, "Anomaly: please
                           report", ED.java lines 984-986) *)
  Inductive ed_make_result : Type :=
  | edm_ok (x : ED)
  | edm_unique_no_exists.

  (* The data constructor of ED (ED.java lines 963-1012). *)
  Definition ed_make (as_ es : list (V * sort Ty En))
      (awh ewh : list (stm * stm)) (u : bool) : ed_make_result :=
    match u, es with
    | true, [] => edm_unique_no_exists
    | _, _ => edm_ok (ed_copy as_ es awh ewh u)
    end.

  (* Simultaneous renaming of variables: each variable that is a key of
     s is replaced by its value (first entry counts), every other
     variable is kept. CQL: Term.subst with a map from variable to a
     variable term. *)
  Fixpoint term_rename (s : list (V * V)) (t : stm) {struct t} : stm :=
    match t with
    | t_var y =>
        match assoc_lookup V_eq_dec y s with
        | Some y' => t_var y'
        | None => t_var y
        end
    | t_sym f args => t_sym f (map (term_rename s) args)
    | t_att a arg => t_att a (term_rename s arg)
    | t_fk k arg => t_fk k (term_rename s arg)
    | t_gen g => t_gen g
    | t_sk sk => t_sk sk
    | t_obj o ty => t_obj o ty
    end.

  (* The new name of a copied exists variable. CQL: v + "_des_0".
     Passed in, because V is any type here. *)
  Variable des0 : V -> V.

  (* The second half of `exists unique` (Constraints.uniqueness,
     Constraints.java lines 159-190): for x
       forall As Es Es' where Awh Ewh Ewh'  ->  where v = v' (v in Es)
     with Es' the exists variables renamed by des0 and Ewh' the
     exists-where equations with every exists variable renamed.
     The forall variables are As, then Es, then Es' put into one map,
     a later put winning (as.putAll three times); written here as
     Es' ++ Es ++ As read first entry wins, then copied. *)
  Definition uniqueness (x : ED) : ED :=
    let es2 := map (fun p => (des0 (fst p), snd p)) (ed_es x) in
    let subst := map (fun p => (fst p, des0 (fst p))) (ed_es x) in
    let ewh := map (fun p => (t_var (fst p), t_var (des0 (fst p))))
                   (ed_es x) in
    let as_ := es2 ++ ed_es x ++ ed_as x in
    let awh := ed_awh x ++ ed_ewh x
               ++ map (fun p => (term_rename subst (fst p),
                                 term_rename subst (snd p))) (ed_ewh x) in
    ed_copy as_ [] awh ewh false.

  (* Constraints.desugar (Constraints.java lines 137-151): each ED
     rebuilt with unique = false, followed by its uniqueness ED when it
     was written with `unique`. *)
  Definition desugar (l : list ED) : list ED :=
    flat_map (fun x =>
      ed_copy (ed_as x) (ed_es x) (ed_awh x) (ed_ewh x) false
      :: (if ed_unique x then [uniqueness x] else [])) l.

  (* The Constraints constructor from data (Constraints.java lines
     123-130), without its call of ED.validate on each ED. *)
  Definition constraints_make (S : schema V Ty En Sym Fk Att Obj)
      (l : list ED) : constraints V Ty En Sym Fk Att Obj :=
    Build_constraints S (desugar l).

End Build.

Arguments eq_pair_eqb {V Ty Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec p q.
Arguments ed_copy {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  as_ es awh ewh u.
Arguments ed_make_result V Ty En Sym Fk Att Obj : clear implicits.
Arguments edm_ok {V Ty En Sym Fk Att Obj} x.
Arguments edm_unique_no_exists {V Ty En Sym Fk Att Obj}.
Arguments ed_make {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
  as_ es awh ewh u.
Arguments term_rename {V Ty Sym Fk Att Obj} V_eq_dec s t.
Arguments uniqueness {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 x.
Arguments desugar {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 l.
Arguments constraints_make {V Ty En Sym Fk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 S l.

(* ------------------------------------------------------------------ *)
(* Sigma on one ED and on a list of constraints.                       *)
(* ------------------------------------------------------------------ *)

Section Sigma.

  (* As in base_mapping.v: V, Ty, Sym shared; En1, Fk1, Att1 the
     source schema's; En2, Fk2, Att2 the target schema's. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable des0 : V -> V.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation ED1 := (ed V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation ED2 := (ed V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation stm1 := (sch_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).

  (* Why Sigma gives no ED.
       sge_no_en_image v e   the variable v has entity sort e, and e has
                             no entry in map_ens (CQL:
                             Chc.inRight(null), "Anomaly: please
                             report ")
       sge_trans e           an equation side has a foreign key or an
                             attribute with no image (CQL: null pointer
                             inside Mapping.trans)
       sge_unique_no_exists  `unique` with no exists variables (CQL:
                             Util.anomaly in the ED constructor) *)
  Inductive sigma_ed_error : Type :=
  | sge_no_en_image (v : V) (e : En1)
  | sge_trans (e : trans_error Fk1 Att1)
  | sge_unique_no_exists.

  (* The image of a sort: a type is kept, an entity goes to its image.
     None when the entity has none. *)
  Definition sort_sigma (M : mp) (s : sort Ty En1) : option (sort Ty En2) :=
    match s with
    | s_ty t => Some (s_ty t)
    | s_en e =>
        match map_en_img En1_eq_dec M e with
        | Some e' => Some (s_en e')
        | None => None
        end
    end.

  (* The translation of a schema term, as an option. *)
  Definition term_sigma (M : mp) (t : stm1) : option stm2 :=
    match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
            V_eq_dec Fk1_eq_dec Att1_eq_dec M t with
    | tr_ok r => Some r
    | tr_err _ => None
    end.

  (* The translation of an equation: both sides. *)
  Definition eq_sigma (M : mp) (p : stm1 * stm1) : option (stm2 * stm2) :=
    match term_sigma M (fst p), term_sigma M (snd p) with
    | Some l, Some r => Some (l, r)
    | _, _ => None
    end.

  (* A variable map: each entry, in order. The first variable whose
     entity has no image is reported. *)
  Fixpoint ctx_sigma (M : mp) (l : list (V * sort Ty En1))
    : sum (list (V * sort Ty En2)) sigma_ed_error :=
    match l with
    | [] => inl []
    | (v, s) :: l' =>
        match s with
        | s_ty t =>
            match ctx_sigma M l' with
            | inl r => inl ((v, s_ty t) :: r)
            | inr e => inr e
            end
        | s_en en =>
            match map_en_img En1_eq_dec M en with
            | None => inr (sge_no_en_image v en)
            | Some en' =>
                match ctx_sigma M l' with
                | inl r => inl ((v, s_en en') :: r)
                | inr e => inr e
                end
            end
        end
    end.

  (* An equation list: each equation, in order, left side before right
     side. The first missing image is reported. *)
  Fixpoint eqs_sigma (M : mp) (l : list (stm1 * stm1))
    : sum (list (stm2 * stm2)) sigma_ed_error :=
    match l with
    | [] => inl []
    | (a, b) :: l' =>
        match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                V_eq_dec Fk1_eq_dec Att1_eq_dec M a with
        | tr_err e => inr (sge_trans e)
        | tr_ok a' =>
            match map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                    V_eq_dec Fk1_eq_dec Att1_eq_dec M b with
            | tr_err e => inr (sge_trans e)
            | tr_ok b' =>
                match eqs_sigma M l' with
                | inl r => inl ((a', b') :: r)
                | inr e => inr e
                end
            end
        end
    end.

  (* The answer of Sigma on one ED. *)
  Inductive sigma_ed_result : Type :=
  | sge_ok (y : ED2)
  | sge_err (e : sigma_ed_error).

  (* Sigma on one ED.  CQL: ED.sigma (ED.java lines 1052-1092). The
     parts are done in the order As, Es, Awh, Ewh; the first error met
     is reported. The variable lists are first cut to one entry per key
     (dedup_keys, first entry kept): the map CQL iterates has only the
     entries maps_to reads, so a later entry for a key already listed
     is not looked at. *)
  Definition ed_sigma (M : mp) (x : ED1) : sigma_ed_result :=
    match ctx_sigma M (dedup_keys V_eq_dec (ed_as x)) with
    | inr e => sge_err e
    | inl as0 =>
      match ctx_sigma M (dedup_keys V_eq_dec (ed_es x)) with
      | inr e => sge_err e
      | inl es0 =>
        match eqs_sigma M (ed_awh x) with
        | inr e => sge_err e
        | inl awh0 =>
          match eqs_sigma M (ed_ewh x) with
          | inr e => sge_err e
          | inl ewh0 =>
              match ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec Obj_eq_dec as0 es0 awh0 ewh0
                      (ed_unique x) with
              | edm_ok y => sge_ok y
              | edm_unique_no_exists => sge_err sge_unique_no_exists
              end
          end
        end
      end
    end.

  (* Sigma on each ED of a list, in order; the first error is
     reported. *)
  Fixpoint eds_sigma (M : mp) (l : list ED1)
    : sum (list ED2) sigma_ed_error :=
    match l with
    | [] => inl []
    | x :: l' =>
        match ed_sigma M x with
        | sge_err e => inr e
        | sge_ok y =>
            match eds_sigma M l' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  (* The answer of Sigma on constraints. *)
  Inductive sigma_cs_result : Type :=
  | scs_ok (c : constraints V Ty En2 Sym Fk2 Att2 Obj)
  | scs_err (e : sigma_ed_error).

  (* Sigma on constraints.  CQL: Constraints.sigma (Constraints.java
     lines 72-78): Sigma on each ED, then `new Constraints(F.dst, ret,
     options)`, here constraints_make (desugar; ED.validate is another
     piece). The schema of C is not read, as in CQL's evaluation. *)
  Definition constraints_sigma (M : mp)
      (C : constraints V Ty En1 Sym Fk1 Att1 Obj) : sigma_cs_result :=
    match eds_sigma M (cs_eds C) with
    | inr e => scs_err e
    | inl ys =>
        scs_ok (constraints_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec Obj_eq_dec des0 (map_dst M) ys)
    end.

End Sigma.

Arguments sge_no_en_image {V En1 Fk1 Att1} v e.
Arguments sge_trans {V En1 Fk1 Att1} e.
Arguments sge_unique_no_exists {V En1 Fk1 Att1}.
Arguments sort_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  En1_eq_dec M s.
Arguments term_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec M t.
Arguments eq_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec M p.
Arguments ctx_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  En1_eq_dec M l.
Arguments eqs_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec M l.
Arguments sigma_ed_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
  : clear implicits.
Arguments sge_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} y.
Arguments sge_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e.
Arguments ed_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x.
Arguments eds_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec M l.
Arguments sigma_cs_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
  : clear implicits.
Arguments scs_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} c.
Arguments scs_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} e.
Arguments constraints_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0 M C.

(* ------------------------------------------------------------------ *)
(* Typing of the expression `sigma F C`.                               *)
(* ------------------------------------------------------------------ *)

Section Typing.

  (* SX: schema expressions. SX_equals: CQL's SchExp.equals, called as
     (mapping source expression).equals(constraints expression).
     Both passed in. *)
  Variable SX : Type.
  Variable SX_equals : SX -> SX -> bool.

  (* The answer of typing `sigma F C`.
       est_ok t                 the type: a schema expression
       est_src_differs src s    refused: src, the mapping's source
                                expression, is not equal to s, the
                                constraints' schema expression ("In
..., mapping source is src but
                                constraint schema is s") *)
  Inductive eds_sigma_type_result : Type :=
  | est_ok (t : SX)
  | est_src_differs (src s : SX).

  (* EdsExpSigma.type (EdsExpSigma.java lines 60-90), given the type
     (source, target) of F and the type of C. *)
  Definition eds_exp_sigma_type (fty : SX * SX) (s : SX)
    : eds_sigma_type_result :=
    if SX_equals (fst fty) s then est_ok (snd fty)
    else est_src_differs (fst fty) s.

End Typing.

Arguments est_ok {SX} t.
Arguments est_src_differs {SX} src s.
Arguments eds_exp_sigma_type {SX} SX_equals fty s.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/rel_sigma_eds.v). Statements only.         *)
(* ------------------------------------------------------------------ *)

(* Sigma on one ED succeeds exactly when every entity sort of a
   variable (the sort maps_to reads: first entry of a key) has an image, every foreign key and attribute in every
   equation side has an image, and the ED is not `unique` with no
   exists variables. *)
Definition ed_sigma_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (x : ed V Ty En1 Sym Fk1 Att1 Obj),
    (exists y,
       ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y)
    <->
    ((forall v e, (maps_to (ed_as x) v (s_en e) \/ maps_to (ed_es x) v (s_en e)) ->
        exists e', map_en_img En1_eq_dec M e = Some e')
     /\ (forall p, In p (ed_awh x ++ ed_ewh x) ->
           forall k, In k (term_fks (fst p) ++ term_fks (snd p)) ->
             exists img, map_fk_img Fk1_eq_dec M k = Some img)
     /\ (forall p, In p (ed_awh x ++ ed_ewh x) ->
           forall a, In a (term_atts (fst p) ++ term_atts (snd p)) ->
             exists img, map_att_img Att1_eq_dec M a = Some img)
     /\ ~ (ed_unique x = true /\ ed_es x = [])).

(* What Sigma on one ED computes, field by field: each variable keeps
   its name and gets the image of its sort; the equations are the
   translations of the equations, without repeats; `unique` is kept;
   no variable is listed twice. *)
Definition ed_sigma_fields : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (x : ed V Ty En1 Sym Fk1 Att1 Obj)
         (y : ed V Ty En2 Sym Fk2 Att2 Obj),
    ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y ->
    ed_unique y = ed_unique x
    /\ (forall v s, maps_to (ed_as y) v s <->
          exists s0, maps_to (ed_as x) v s0
                     /\ sort_sigma En1_eq_dec M s0 = Some s)
    /\ (forall v s, maps_to (ed_es y) v s <->
          exists s0, maps_to (ed_es x) v s0
                     /\ sort_sigma En1_eq_dec M s0 = Some s)
    /\ (forall p, In p (ed_awh y) <->
          exists q, In q (ed_awh x)
                    /\ eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p)
    /\ (forall p, In p (ed_ewh y) <->
          exists q, In q (ed_ewh x)
                    /\ eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p)
    /\ NoDup (map fst (ed_as y))
    /\ NoDup (map fst (ed_es y))
    /\ NoDup (ed_awh y)
    /\ NoDup (ed_ewh y).

(* Every ED desugar gives has unique = false, and desugar adds one
   uniqueness ED, with no exists variables, after each `unique` ED. *)
Definition desugar_shape : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (des0 : V -> V)
         (l : list (ed V Ty En Sym Fk Att Obj)),
    (forall y, In y (desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                       Att_eq_dec Obj_eq_dec des0 l) ->
       ed_unique y = false)
    /\ length (desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Obj_eq_dec des0 l)
       = length l + length (filter (fun x => ed_unique x) l)
    /\ (forall x : ed V Ty En Sym Fk Att Obj,
          ed_es (uniqueness V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                           Att_eq_dec Obj_eq_dec des0 x) = []).

(* Sigma on constraints succeeds exactly when Sigma succeeds on every
   ED, and its schema is the target schema of the mapping. *)
Definition constraints_sigma_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (des0 : V -> V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (C : constraints V Ty En1 Sym Fk1 Att1 Obj),
    ((exists D,
        constraints_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0
          M C = scs_ok D)
     <->
     Forall (fun x => exists y,
               ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                 Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x
               = sge_ok y) (cs_eds C))
    /\
    (forall D,
        constraints_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
          Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0
          M C = scs_ok D ->
        cs_schema D = map_dst M).

(* When no ED of C is `unique` (as for the EDs of any constraints the
   constructor built, since desugar sets unique = false), the rebuild
   after Sigma changes nothing: the EDs of the answer are exactly the
   Sigma images of the EDs of C, in order, one for one. *)
Definition constraints_sigma_desugared : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (des0 : V -> V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (C : constraints V Ty En1 Sym Fk1 Att1 Obj)
         (D : constraints V Ty En2 Sym Fk2 Att2 Obj),
    Forall (fun x => ed_unique x = false) (cs_eds C) ->
    constraints_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0
      M C = scs_ok D ->
    eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M (cs_eds C)
    = inl (cs_eds D).
