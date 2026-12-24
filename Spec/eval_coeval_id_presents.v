(* Piece eval-coeval-id-presents: co-eval along the identity query
   presents J. Its equations hold in J's model, and every entity term is
   provably a generator.

   J is an instance presentation IJ on its schema S, saturated into
   tables JT (base_saturate.v) with type algebra JA (base_talg.v). P is
   the presentation of co-eval of J along the identity query
   query_id v S (eval_query_id.v), as coeval_tables returns it
   (eval_coeval.v, cv_out_pres). Its generators are triples (v', j, en),
   a FROM variable, a row j of J and an entity en; its labelled nulls are
   inr y, y a generator of JA, or inl (v', j, en), copies of type-sorted
   FROM variables (eval_coeval_pres.v, ce_gen and ce_sk).

   P's terms are read in J's model (base_inst_model_sound.v: rows of JT
   at entities, closed terms of JA at types) by cip_eval: the generator
   (v', j, en) as the row j, when j is a row of en in JT; the labelled
   null inr y as the generator y of JA, when JA has it; foreign keys,
   attributes, external values, typeside symbols and variables as
   ims_eval reads them. No value (None) for a null inl _, a row not in
   JT, a generator JA does not have, or a step with no value.

   Two statements, in eval_coeval_id_presents:
     (1) every equation provable in P's theory (its whole collage:
         typeside, schema and P's equations, with external values js
         declared; cip_theory), its left side of sort s, holds in J's
         model: under two valuations of its context that agree in the
         model, both sides have a value under cip_eval and the two are
         one value of sort s (ims_same), for any list of declared
         values ms enough for IJ's theory with js declared
         (ims_declares_enough);
     (2) every entity term of P is provably, in P's theory, equal to a
         generator of P of that entity.
   Claimed for a well-formed schema and presentation IJ (sch_wf,
   inst_wf), J's saturation with a decider that is built and answers
   rightly, talg_of finishing, and coeval_tables of query_id v S on J
   finishing.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.eval_query_id Spec.eval_coeval_pres
  Spec.sigma_check Spec.eval_coeval Spec.base_inst_model_sound
  Spec.base_decide_free Spec.pi_inst.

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
(* Reading co-eval's terms in J's model.                               *)
(* ------------------------------------------------------------------ *)

(* The value, in J's model (tables T, type algebra A), of a generator
   (v', j, en) of co-eval: the row j, when j is a row of en in T. The
   FROM variable v' is not read. None when j is not a row of en. *)
Definition cip_gen_value {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (g : Spec.eval_coeval_pres.ce_gen V En)
    : option (Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj) :=
  match g with
  | (_, j, en) =>
      if existsb (Nat.eqb j) (sat_en En_eq_dec T en) then Some (inl j)
      else None
  end.

(* The value, in J's model, of a labelled null of co-eval: for inr y,
   the generator y of A, when A has it (as talg_sk_value reads a null);
   None for inr y when A does not have y, and for every inl _ (a copy of
   a type-sorted FROM variable, which has no value in J). *)
Definition cip_sk_value {V Ty En Sym Sk Att Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (A : talg V Ty Sym Sk Att Obj)
    (k : Spec.eval_coeval_pres.ce_sk V En Sk Att)
    : option (Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj) :=
  match k with
  | inr y =>
      if talg_gen_mem Att_eq_dec Sk_eq_dec y (talg_sks A)
      then Some (inr (@t_sk V Ty Sym Empty_set Empty_set Empty_set
                        (talg_gen Sk Att) Obj y))
      else None
  | inl _ => None
  end.

(* The value of a term t of co-eval (generators ce_gen, labelled nulls
   ce_sk) under the valuation rho, read in J's tables T and type algebra
   A:
     t_var x      rho x
     t_gen g      cip_gen_value g
     t_fk k u     the row k sends u's row to (sat_fk)
     t_att a u    the generator of A for u's row and a (talg_att_value)
     t_sk s       cip_sk_value s
     t_obj o ty   the external value itself
     t_sym f us   the term f applied to the values of us, left to right.
   The same reading as base_inst_model_sound.v's ims_eval except at
   generators and labelled nulls. None when a step has no value. *)
Fixpoint cip_eval {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (rho : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj)
    (t : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
           (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj) {struct t}
    : option (Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj) :=
  match t with
  | t_var x => Some (rho x)
  | t_gen g => cip_gen_value En_eq_dec T g
  | t_fk k u =>
      match cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A rho u with
      | Some (inl x) =>
          match sat_fk Fk_eq_dec T k x with
          | Some y => Some (inl y)
          | None => None
          end
      | _ => None
      end
  | t_att a u =>
      match cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A rho u with
      | Some (inl x) =>
          match talg_att_value Att_eq_dec Sk_eq_dec A x a with
          | Some w => Some (inr w)
          | None => None
          end
      | _ => None
      end
  | t_sk s => cip_sk_value Att_eq_dec Sk_eq_dec A s
  | t_obj o ty => Some (inr (t_obj o ty))
  | t_sym f args =>
      let fix go (ts : list (term V Ty Sym Fk Att
                               (Spec.eval_coeval_pres.ce_gen V En)
                               (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj))
          : option (list (talg_term V Ty Sym Sk Att Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A rho u
            with
            | Some (inr w) =>
                match go us with
                | Some ws => Some (w :: ws)
                | None => None
                end
            | _ => None
            end
        end in
      match go args with
      | Some ws => Some (inr (t_sym f ws))
      | None => None
      end
  end.

(* The theory P's judgments are read in: the theory of P's whole collage
   (typeside, schema and P's equations) with the external values js
   declared (pi_inst.v's pi_dec_collage: an equation o = o for each),
   as base_inst_model_sound.v's ims_theory reads an instance. *)
Definition cip_theory {V Ty En Sym Fk Att Sk Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
           (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj)
    (js : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att
        (Spec.eval_coeval_pres.ce_gen V En)
        (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj :=
  Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P js).

(* l under rho and r under rho' both have a value under cip_eval, and
   the two values are one value of J's model at sort s (ims_same, the
   model's type side declaring ms). *)
Definition cip_holds {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty)) (s : Ty + En)
    (rho rho' : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj)
    (l r : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
             (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj) : Prop :=
  exists w w' : Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj,
    cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A rho l = Some w /\
    cip_eval En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec T A rho' r = Some w' /\
    Spec.base_inst_model_sound.ims_same V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S T A ms s w w'.

(* rho and rho' are valuations of the context c that agree in J's
   model: every variable c gives a sort s in P's theory th (its first
   entry, as sort_of reads it) gets one value of s from both
   (ims_same, the model's type side declaring ms). As
   base_inst_model_sound.v's ims_vals_same, with P's theory. *)
Definition cip_vals_same {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty))
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att
            (Spec.eval_coeval_pres.ce_gen V En)
            (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj)
    (c : dp_ctx V Ty En)
    (rho rho' : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk Att Obj)
    : Prop :=
  forall (x : V) (s : Ty + En),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
         Att_eq_dec)
      Obj_eq_dec En_eq_dec th c (t_var x) = Some s ->
    Spec.base_inst_model_sound.ims_same V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec S T A ms s (rho x) (rho' x).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_coeval_id_presents.v). Statement only.*)
(* ------------------------------------------------------------------ *)

(* Co-eval along the identity query presents J. IJ is an instance
   presentation, S its schema, both well formed (for one choice of
   external types java_tys and test obj_test); JT is its saturation with
   a decider dJ that is built (on the entity-side collage ZJ saturation
   builds for IJ) and answers rightly, and JA its type algebra. When
   coeval_tables of query_id v S on J (any options o, decider d, step
   limit fuel, equation order, reduction rounds, consistency switches,
   schema-expression forms XJ, XQ) finishes with out, then, with P the
   answer's presentation:
     (1) soundness of P's theory in J's model: for any lists js, ms of
         external values with ms enough for IJ's theory with js declared
         (ims_declares_enough), every equation c |- l = r provable in
         P's theory with js declared (cip_theory P js), l of sort s in
         that theory and context, holds in J's model: under any two
         valuations of c that agree in the model (cip_vals_same), l and
         r have one value of sort s (cip_holds);
     (2) every term t of P of an entity en (pres_en_term) is provably
         equal in P's theory (pres_provable) to t_gen g for some
         generator g of P of entity en. *)
Definition eval_coeval_id_presents : Prop :=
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
         (ZJ : collage V Ty En Sym Fk Att Gen Sk Obj)
         (qz : question_fn V Ty En Sym Fk Att Gen Sk Obj)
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
    (* S is a well-formed schema *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    (* IJ is a well-formed presentation on S *)
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (* J: IJ saturated with a decider that is built and answers rightly *)
    sat_en_collage S (inst_collage IJ) = run_ok ZJ ->
    dJ fuelJ ZJ = built_ok qz ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory ZJ) qz ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec S (inst_collage IJ) JT = ta_ok JA ->
    (* co-eval along the identity query finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ S JT JA (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (* (1) every equation provable in P's theory holds in J's model *)
    (forall (js ms : list (Obj * Ty)) (c : dp_ctx V Ty En)
            (l r : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                     (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj)
            (s : Ty + En)
            (rho rho' : V -> Spec.base_inst_model_sound.ims_value V Ty Sym Sk
                               Att Obj),
        Spec.base_inst_model_sound.ims_declares_enough IJ js ms ->
        Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
          (cip_theory P js) c l r ->
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
          (cip_theory P js) c l = Some s ->
        cip_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
          Sk_eq_dec Obj_eq_dec En_eq_dec S JT JA ms (cip_theory P js) c
          rho rho' ->
        cip_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
          Sk_eq_dec Obj_eq_dec En_eq_dec S JT JA ms s rho rho' l r)
    /\
    (* (2) every entity term of P is provably a generator of P *)
    (forall (en : En)
            (t : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                   (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj),
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P en t ->
        exists g : Spec.eval_coeval_pres.ce_gen V En,
          In (g, en) (inst_gens P) /\
          Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec P t
            (t_gen g)).
