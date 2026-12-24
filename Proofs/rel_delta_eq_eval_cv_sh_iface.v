(* Shared split of the co-eval half (piece rel-delta-eq-eval):
   the eight open steps of Proofs/rel_delta_eq_eval_cv_iface.v
   (rdec_step_inj, onto, fk, att, talg_keep, talg_eq_fwd, talg_eq_bwd,
   talg_onto) cut into closed pieces around shared layers. No proofs
   here. Proofs/rel_delta_eq_eval_cv_sh_asm.v proves each open step from
   the pieces named there.

   Layers.
     GENERIC  model soundness for any presentation and any evaluator of
              the shape below (copy of eval_coeval_id_presents_core's
              sound_of_model), and renaming along rde_up (two attribute
              types, copy of eval_id_law_c4_rename_pv).
     MODEL    the model of P in Delta_F(J) and JA: a generator (v, j, t)
              is read as the delta row of v's row of y(t) moved to J by
              the path of that row from tt, starting at row j; a copied
              null inl (v, j, t) as JA's null of the moved row; inr y as
              t_sk y. The pieces: P's theory's equations hold in it
              (cut by family) and terms have values (part 1).
     PATHS    the facts the generic onto proof (Proofs/
              rel_delta_eq_eval_cv_onto.v, onto_terms) needs: a generator
              moves along foreign keys to a generator, and every
              generator is provably one of g0's; the attribute equation.
     NULLS    every type value of P is provably rde_up of a JA term: the
              copied nulls and t_att of entity terms are tied; the term
              induction.
     SHAPE    P against JA's own presentation on T: symbol tables,
              equations, literals, accepted values (analogs of
              eval_id_law_c4's hyps_syms, hyps_eqs, lits, vals_up, with
              rde_up in place of eil_up).

   Each concrete piece carries the full hypothesis list of the step it
   serves, then its own
   conclusion. *)

From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ================================================================== *)
(* Helpers (not propositions).                                         *)
(* ================================================================== *)

(* A model evaluator of the shape of base_inst_model_sound's ims_eval,
   with the reading of generators, nulls, foreign keys and attributes
   given as functions: values are rows R (entity sorts) or closed terms
   of a type algebra (type sorts). *)
Fixpoint rsh_ev {V Ty Sym Fk Att G K Obj R K' : Type}
    (gv : G -> option R)
    (kv : K -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (fkf : Fk -> R -> option R)
    (attf : Att -> R -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (rho : V -> (R + term V Ty Sym Empty_set Empty_set Empty_set K' Obj)%type)
    (t : term V Ty Sym Fk Att G K Obj) {struct t}
    : option (R + term V Ty Sym Empty_set Empty_set Empty_set K' Obj) :=
  match t with
  | t_var x => Some (rho x)
  | t_gen gg =>
      match gv gg with Some x => Some (inl x) | None => None end
  | t_fk k u =>
      match rsh_ev gv kv fkf attf rho u with
      | Some (inl x) =>
          match fkf k x with Some y => Some (inl y) | None => None end
      | _ => None
      end
  | t_att a u =>
      match rsh_ev gv kv fkf attf rho u with
      | Some (inl x) =>
          match attf a x with Some w => Some (inr w) | None => None end
      | _ => None
      end
  | t_sk s =>
      match kv s with Some w => Some (inr w) | None => None end
  | t_obj o ty => Some (inr (t_obj o ty))
  | t_sym f args =>
      let fix go (ts : list (term V Ty Sym Fk Att G K Obj))
          : option (list (term V Ty Sym Empty_set Empty_set Empty_set K' Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match rsh_ev gv kv fkf attf rho u with
            | Some (inr w) =>
                match go us with Some ws => Some (w :: ws) | None => None end
            | _ => None
            end
        end in
      match go args with
      | Some ws => Some (inr (t_sym f ws))
      | None => None
      end
  end.

(* One value of the model at sort s (ims_same with the carrier car of
   each entity and the type side's sort TS and equality TP). *)
Definition rsh_same {Ty En R W : Type} (car : En -> R -> Prop)
    (TS : W -> option (Ty + Empty_set)) (TP : W -> W -> Prop)
    (s : Ty + En) (v v' : (R + W)%type) : Prop :=
  match s, v, v' with
  | inr e, inl x, inl y => car e x /\ x = y
  | inl ty, inr u, inr w =>
      TS u = Some (inl ty) /\ TS w = Some (inl ty) /\ TP u w
  | _, _, _ => False
  end.

(* l under rho and r under rho' have one value of sort s. *)
Definition rsh_holds {V Tm Ty En R W : Type}
    (EV : (V -> (R + W)%type) -> Tm -> option (R + W))
    (SAME : Ty + En -> (R + W)%type -> (R + W)%type -> Prop)
    (s : Ty + En) (rho rho' : V -> (R + W)%type) (l r : Tm) : Prop :=
  exists v v', EV rho l = Some v /\ EV rho' r = Some v' /\ SAME s v v'.

(* rho and rho' agree on the variables of c (their sorts read by SO). *)
Definition rsh_vs {V Tm C Ty En R W : Type}
    (SO : C -> Tm -> option (Ty + En)) (var : V -> Tm)
    (SAME : Ty + En -> (R + W)%type -> (R + W)%type -> Prop)
    (c : C) (rho rho' : V -> (R + W)%type) : Prop :=
  forall x s, SO c (var x) = Some s -> SAME s (rho x) (rho' x).

(* The row of J reached from row j along the foreign-key path p (a term
   of y(t) built from its one generator tt): t_gen _ is j itself. *)
Fixpoint rsh_walk {V Ty En2 Sym Fk2 Att2 Gen Sk Obj Att' G' K' : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (j : nat)
    (p : term V Ty Sym Fk2 Att' G' K' Obj) : option nat :=
  match p with
  | t_gen _ => Some j
  | t_fk k u =>
      match rsh_walk Fk2_eq_dec JT j u with
      | Some x => sat_fk Fk2_eq_dec JT k x
      | None => None
      end
  | _ => None
  end.

(* The null numbered v among l, the first numbered n (sk_name). *)
Fixpoint rsh_null {V Y Ty : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (sk_name : nat -> V) (v : V) (n : nat) (l : list (Y * Ty)) : option Y :=
  match l with
  | [] => None
  | (p, _) :: l' =>
      if V_eq_dec (sk_name n) v then Some p
      else rsh_null V_eq_dec sk_name v (Datatypes.S n) l'
  end.

(* The model's reading of a generator (v, j, t) of co-eval's P: the row
   of Delta_F(y(t)) numbered v (gen_name), say (e, x'), names the path
   p0 = sat_repr of x' in y(t)'s tables; walking p0 from row j of J
   gives row x, and the value is the delta row (e, x). *)
Definition rsh_gv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
    (gen_name : nat -> V)
    (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
    (fuelY : nat)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (gg : Spec.eval_coeval_pres.ce_gen V En2)
    : option (Spec.delta_inst.delta_row En1) :=
  match gg with
  | (v, j, t) =>
      match Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuelY F t with
      | Spec.pi_coquery.cq_ok (YT, _, DO, _) =>
          match find (fun p =>
                   match Spec.pi_coquery.cq_row_number En1 En1_eq_dec
                           (Spec.delta_inst.dlo_rows DO) (fst p) with
                   | Some n => if V_eq_dec (gen_name n) v then true else false
                   | None => false
                   end) (Spec.delta_inst.dlo_rows DO) with
          | Some ((e, x'), _) =>
              match sat_repr YT x' with
              | Some p0 =>
                  match rsh_walk Fk2_eq_dec JT j p0 with
                  | Some x => Some (e, x)
                  | None => None
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  end.

(* The entities toCoQuery F builds (empty when the search fails; under
   the step hypotheses it does not). *)
Definition rsh_cs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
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
    (gen_name sk_name : nat -> V)
    (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
            (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
    (fuelY : nat)
    (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : list (Spec.pi_coquery.cq_ent V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :=
  match Spec.pi_coquery.cq_entities V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
          Spec.pi_coquery.cq_max_term_size dY fuelY F
          (Spec.pi_coquery.cq_first_by En2_eq_dec (fun x => x)
             (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst F))) 0 with
  | Spec.pi_coquery.cq_ok cs => cs
  | _ => []
  end.

(* The model's reading of a null of P: inr y is J's null y itself; the
   copy inl (v, j, t) of the type-sorted FROM variable v of t's block
   is y(t)'s null numbered v (sk_name, from the entity's ce_sk0), an
   attribute a at row x' of y(t); walking x''s path from row j of J
   gives row x, and the value is JA's value of a at x. *)
Definition rsh_kv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (sk_name : nat -> V)
    (cs : list (Spec.pi_coquery.cq_ent V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj))
    (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (JA : talg V Ty Sym Sk Att2 Obj)
    (k : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2)
    : option (talg_term V Ty Sym Sk Att2 Obj) :=
  match k with
  | inr y => Some (t_sk y)
  | inl (v, j, t) =>
      match Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
              En2_eq_dec cs t with
      | Some c =>
          match rsh_null V_eq_dec sk_name v
                  (Spec.pi_coquery.ce_sk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)
                  (Spec.pi_coquery.cq_nulls V Ty Sym En1 Fk1 Att1 Att2 Obj
                     (Spec.pi_coquery.ce_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c)) with
          | Some (inr (x', a)) =>
              match sat_repr (Spec.pi_coquery.ce_ytab V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj c) x' with
              | Some p0 =>
                  match rsh_walk Fk2_eq_dec JT j p0 with
                  | Some x => talg_att_value Att2_eq_dec Sk_eq_dec JA x a
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      | None => None
      end
  end.

(* A delta row r is a row of entity e in the view v1. *)
Definition rsh_car {En1 Fk1 Att1 W : Type}
    (v1 : Spec.eval_id_law.eil_view En1 Fk1 Att1 (Spec.delta_inst.delta_row En1) W)
    (e : En1) (r : Spec.delta_inst.delta_row En1) : Prop :=
  exists l, Spec.eval_id_law.eil_rows v1 e = Some l /\ In r l.

(* ================================================================== *)
(* GENERIC                                                             *)
(* ================================================================== *)

(* rdec_sh_gen_sound. Model soundness for any theory th and any model
   of the rsh_ev shape whose type values are closed terms of a type
   algebra A read in ims_talg_theory SA A ms: if every well-sorted term
   in a declared context has a value of its sort (part 1) and every
   axiom of th holds (part 2), every provable equation holds. Source:
   Proofs/eval_coeval_id_presents_core.v, sound_of_model and the lemmas
   above it (same_sym/trans, ev_list, ev_subst, pv_ws, talg_ctx_nil),
   with cip_eval replaced by rsh_ev and ims_same by rsh_same; use
   inr (t_var x) (not inl 0) as the default value in the subst case,
   since R may be empty. Estimate 300-380 lines. Mechanical (copy). *)
Definition rdec_sh_gen_sound : Prop :=
  forall (V Ty En Sym Fk Att G K Obj R En' Fk' Att' Sk' : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
         (K_eq_dec   : forall x y : K,   {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Att'_eq_dec : forall x y : Att', {x = y} + {x <> y})
         (Sk'_eq_dec : forall x y : Sk', {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att G K Obj)
         (SA : Spec.base_schema.schema V Ty En' Sym Fk' Att' Obj)
         (A : talg V Ty Sym Sk' Att' Obj)
         (ms : list (Obj * Ty))
         (car : En -> R -> Prop)
         (gv : G -> option R)
         (kv : K -> option (talg_term V Ty Sym Sk' Att' Obj))
         (fkf : Fk -> R -> option R)
         (attf : Att -> R -> option (talg_term V Ty Sym Sk' Att' Obj)),
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th in
    let PV := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev gv kv fkf attf in
    let SAME := rsh_same car
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att'_eq_dec Sk'_eq_dec Obj_eq_dec SA A ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att'_eq_dec Sk'_eq_dec Obj_eq_dec
                     SA A ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    (* part 1 *)
    (forall c t s rho rho', CD c -> SO c t = Some s -> VS c rho rho' ->
       HOLDS s rho rho' t t) ->
    (* part 2 *)
    (forall c l r s rho rho',
       In (c, l, r) (Spec.base_decide_free.kb_eqs th) -> CD c ->
       SO c l = Some s -> SO c r = Some s -> VS c rho rho' ->
       HOLDS s rho rho' l r) ->
    forall c l r, PV c l r ->
    forall s rho rho', SO c l = Some s -> VS c rho rho' -> HOLDS s rho rho' l r.

(* rdec_sh_rename_pv. Provability is kept by rde_up between any theory
   thA over a type algebra's signature and any theory thP over co-eval's
   signature (P's attribute type Att may differ from A's Att2), given
   that sorts and declared sorts are kept and every axiom of thA is
   provable in thP after rde_up. Source: Proofs/eval_id_law_c4_rename_pv.v
   with eil_up replaced by rde_up (two attribute types). Estimate
   150-250 lines. Mechanical (copy). Used by talg_eq_fwd. *)
Definition rdec_sh_rename_pv : Prop :=
  forall (V Ty Sym Fk Att En Sk Att2 Obj En2 : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (thA : Spec.base_decide_free.kb_theory V Ty Empty_set Sym Empty_set
                  Empty_set Empty_set (talg_gen Sk Att2) Obj)
         (thP : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att
                  (Spec.eval_coeval_pres.ce_gen V En2)
                  (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj),
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    let PA := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let PP := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec thP in
    let up := @Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj in
    (forall c t s, SA c t = Some s ->
       SP (Proofs.eval_id_law_c4.c4_ctx_up c) (up t)
       = Some (Proofs.eval_id_law_c4.c4_srt_up s)) ->
    (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
       In (Proofs.eval_id_law_c4.c4_srt_up s) (Spec.base_decide_free.kb_tys thP)) ->
    (forall c l r s,
       In (c, l, r) (Spec.base_decide_free.kb_eqs thA) ->
       Spec.base_decide_sound.ctx_declared thA c ->
       SA c l = Some s -> SA c r = Some s ->
       PP (Proofs.eval_id_law_c4.c4_ctx_up c) (up l) (up r)) ->
    forall c t t', PA c t t' ->
      PP (Proofs.eval_id_law_c4.c4_ctx_up c) (up t) (up t').

(* rdec_sh_eval_up. A closed term u of a type algebra A that has a type
   (in eil_talg_sort) evaluates under rde_up, in any rsh_ev model whose
   null reading sends inr y to t_sk y, to u itself. Source:
   Proofs/eval_id_law_c4_eval_up.v with cip_eval replaced by rsh_ev.
   Estimate 60-120 lines. Mechanical. Used by talg_eq_bwd. *)
Definition rdec_sh_eval_up : Prop :=
  forall (V Ty En Sym Fk Att Sk Att2 Obj En2 En' Fk' R Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (SA : Spec.base_schema.schema V Ty En' Sym Fk' Att2 Obj)
         (A : talg V Ty Sym Sk Att2 Obj)
         (js : list (Obj * Ty))
         (gv : Spec.eval_coeval_pres.ce_gen V En2 -> option R)
         (kv : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 ->
               option (talg_term V Ty Sym Sk Att2 Obj))
         (fkf : Fk -> R -> option R)
         (attf : Att -> R -> option (talg_term V Ty Sym Sk Att2 Obj))
         (rho : V -> (R + talg_term V Ty Sym Sk Att2 Obj)%type)
         (u : talg_term V Ty Sym Sk Att2 Obj) (ty : Ty),
    (forall y, kv (inr y) = Some (t_sk y)) ->
    Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec SA A js u = Some (inl ty) ->
    rsh_ev gv kv fkf attf rho
      (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk Att En2 Sk Att2 Obj u)
    = Some (inr u).

(* ================================================================== *)
(* MODEL. Each piece: the hypotheses of rdec_step_inj (dl and its view  *)
(* v1 included), then the model lets (th = P's theory with js declared, *)
(* EV = rsh_ev of rsh_gv / rsh_kv / v1's fk and att, SAME, HOLDS, VS),  *)
(* then its claim. Used by inj, fk (js = []) and talg_eq_bwd (js = the  *)
(* shared values and the judged terms' values, ms = js ++ A's values).  *)
(* ================================================================== *)

(* rdec_sh_m_part1. Every term of P well sorted in a declared context
   has a value of its sort in the model (VS-related valuations give
   one value): generators via rsh_gv land on rows of v1 of their entity;
   fks/atts of rows are defined in v1 (delta_inst's tables are total);
   nulls via rsh_kv land on closed JA terms of their type (inr y: y's
   type in JA; inl copies: JA's att value at the walked row); symbols
   and declared literals (in ms) have their types in ims_talg_theory.
   Source: part (1) of the core (cip_holds) proof
   Proofs/eval_coeval_id_presents_one.v, plus the reading of P's
   generators and nulls (coeval_pres's ce_row_gens / ce_row_sks:
   (v, j, t) for a FROM variable v of t's block, j a row of t in JT).
   Estimate 250-400 lines; may need its own split (gens / nulls / rest).
   Not mechanical. *)
Definition rdec_sh_m_part1 : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall c t s rho rho', CD c -> SO c t = Some s -> VS c rho rho' ->
      HOLDS s rho rho' t t.

(* rdec_sh_m_sch. The equations of P's schema collage (S's path
   equations, one entity variable, and the typeside's equations) hold
   in the model. Source: inst_sch P = S (step presents); S's equations
   hold in Delta_F(J) because F respects them (map_respects_eqs) and J
   satisfies T's (saturate/talg_of); the typeside's equations hold in
   ims_talg_theory since it contains them. Estimate 200-300 lines. Not
   mechanical (path equations go through F's translation and v1's
   fk table). *)
Definition rdec_sh_m_sch : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall ce s rho rho',
      In ce (col_eqs (sch_collage (inst_sch P))) ->
      CD (ceq_ctx ce) ->
      SO (ceq_ctx ce) (ceq_lhs ce) = Some s ->
      SO (ceq_ctx ce) (ceq_rhs ce) = Some s ->
      VS (ceq_ctx ce) rho rho' ->
      HOLDS s rho rho' (ceq_lhs ce) (ceq_rhs ce).

(* rdec_sh_m_eqsplit. Every equation of P is one of JA's equations
   lifted (ce_talg_eqs) or one of the per-row equations of some entity
   t of T and row j of t in JT. Source: coeval_tables runs
   coeval_pres T JT JA Q and P is its presentation (cv_out_pres), as in
   step presents' proof (Proofs/rel_delta_eq_eval_cv_presents.v);
   ce_per_row is ce_all over ce_all. Estimate 60-150 lines. Mechanical
   given presents' unfolding of coeval_tables. *)
Definition rdec_sh_m_eqsplit : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall eq,
      In eq (inst_eqs P) ->
      In eq (Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
               Att2_eq_dec Sk_eq_dec Obj_eq_dec JA)
      \/ exists t j es,
           In t (Spec.base_schema.sch_ens T)
           /\ In j (sat_en En2_eq_dec JT t)
           /\ Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                Obj_eq_dec T JT JA Q t j = inl es
           /\ In eq es.

(* rdec_sh_m_talg. JA's equations, lifted by ce_up, hold in the model:
   both sides evaluate to themselves (as rdec_sh_eval_up) and JA's
   equation is an axiom of ims_talg_theory T JA ms. Source:
   ce_talg_eqs (Spec/eval_coeval_pres.v), ims_talg_pres's equations.
   Estimate 80-150 lines. Mostly mechanical. *)
Definition rdec_sh_m_talg : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall eq,
      In eq (Spec.eval_coeval_pres.ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj
               V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
               Att2_eq_dec Sk_eq_dec Obj_eq_dec JA) ->
      forall s rho rho',
        SO [] (ieq_lhs eq) = Some s -> SO [] (ieq_rhs eq) = Some s ->
        HOLDS s rho rho' (ieq_lhs eq) (ieq_rhs eq).

(* rdec_sh_m_where. The WHERE equations of t's block copied to row j
   hold in the model: the block's WHERE clause is the equations of
   y(t)'s Delta_F presentation among its FROM rows (toCoQuery,
   cq_block), and walking a path of y(t) from j commutes with reading
   it in J (rsh_walk / rsh_gv agree with JT's fk table; y(t)'s
   equations are T's, which J satisfies). Source: pi_coquery's cq_block
   / cq_where, eval_coeval_pres's ce_where_eqs. Estimate 250-400 lines;
   the hardest MODEL piece, likely to need a split (gens, then nulls).
   Not mechanical. *)
Definition rdec_sh_m_where : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall t j b eq,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      Spec.eval_coeval_pres.ce_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
        En2_eq_dec Q t = inl b ->
      In eq (Spec.eval_coeval_pres.ce_where_eqs V Ty Sym En1 Fk1 Att1 En2
               Att2 Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec b t j) ->
      forall s rho rho',
        SO [] (ieq_lhs eq) = Some s -> SO [] (ieq_rhs eq) = Some s ->
        HOLDS s rho rho' (ieq_lhs eq) (ieq_rhs eq).

(* rdec_sh_m_fkeq. The foreign-key equations at row j of t (for each fk
   k: t -> t2 of T: the copy at j of the query's fk assignment equals
   the generator/null at row JT.k(j) of t2) hold in the model: the
   path of the identity row of y(t2) pushed along k is the row of
   y(t) the fk assignment names (cq_fk), so the walks from j and from
   JT.k(j) meet. Source: ce_fk_eqs, pi_coquery's cq_fk. Estimate
   200-350 lines. Not mechanical. *)
Definition rdec_sh_m_fkeq : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall t j k t2 fes eq,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      In (k, t2) (fks_from En2_eq_dec Fk2_eq_dec T t) ->
      Spec.eval_coeval_pres.ce_fk_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
        Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JT Q t j k t2
      = inl fes ->
      In eq fes ->
      forall s rho rho',
        SO [] (ieq_lhs eq) = Some s -> SO [] (ieq_rhs eq) = Some s ->
        HOLDS s rho rho' (ieq_lhs eq) (ieq_rhs eq).

(* rdec_sh_m_atteq. The attribute equations at row j of t (for each att
   a: t -> ty of T: JA's value of a at j, lifted, equals the copy at
   j of the query's return term for a) hold in the model: the return
   term (cq_att) read at the identity variable gives Delta_F(y(t))'s
   value, a null of y(t) whose rsh_kv reading is JA's value at the
   walked row. Source: ce_att_eqs, pi_coquery's cq_att. Estimate
   150-300 lines. Not mechanical. *)
Definition rdec_sh_m_atteq : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall t j a ty aes eq,
      In t (Spec.base_schema.sch_ens T) ->
      In j (sat_en En2_eq_dec JT t) ->
      In (a, ty) (atts_from En2_eq_dec Att2_eq_dec T t) ->
      Spec.eval_coeval_pres.ce_att_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk
        Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec JA Q t j a
      = inl aes ->
      In eq aes ->
      forall s rho rho',
        SO [] (ieq_lhs eq) = Some s -> SO [] (ieq_rhs eq) = Some s ->
        HOLDS s rho rho' (ieq_lhs eq) (ieq_rhs eq).

(* rdec_sh_m_genval. The model reads g0's generator back: for a delta
   row r of e (e of S), rsh_gv (g e r) = Some r. Source: rdec_g0 /
   rdec_gv number the row (e, x0) of Delta_F(y(F e)) with x0 the row of
   tt; rsh_gv finds that row again (cq_row_number is one to one on
   dlo_rows, gen_name is one to one), sat_repr of x0 is t_gen tt, so the
   walk from j = snd r stops at once; fst r = e (delta rows of e carry
   e, delta_inst). Estimate 100-200 lines. Not mechanical (needs the
   first-row facts of cq_prep's tables). *)
Definition rdec_sh_m_genval : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall e l r gg,
      In e (Spec.base_schema.sch_ens S) ->
      Spec.eval_id_law.eil_rows v1 e = Some l -> In r l ->
      g e r = Some gg ->
      rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
        gen_name dY fuelY F JT gg = Some r.

(* rdec_sh_m_sound. NOT A PIECE: the layer statement the MODEL pieces
   give, proved in Proofs/rel_delta_eq_eval_cv_sh_asm.v
   (rdec_sh_m_sound_proof) from rdec_sh_gen_sound and the MODEL pieces.
   Every equation provable in P's theory (js declared) holds in the
   model. Used by inj, fk, talg_eq_bwd. *)
Definition rdec_sh_m_sound : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall js ms : list (Obj * Ty),
    incl (js ++ Spec.base_inst_model_sound.ims_col_values P) ms ->
    let th := Spec.base_saturate_correct.col_theory
                (Spec.pi_inst.pi_dec_collage P js) in
    let SO := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th in
    let CD := Spec.base_decide_sound.ctx_declared th in
    let EV := rsh_ev
                (rsh_gv V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   gen_name dY fuelY F JT)
                (rsh_kv V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
                   sk_name
                   (rsh_cs V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                      gen_name sk_name dY fuelY F) JT JA)
                (fun k r => Spec.eval_id_law.eil_fk v1 r k)
                (fun a r => Spec.eval_id_law.eil_att v1 r a) in
    let SAME := rsh_same (rsh_car v1)
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     T JA ms) in
    let HOLDS := rsh_holds EV SAME in
    let VS := rsh_vs SO (fun x => t_var x) SAME in
    forall c l r,
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec th c l r ->
      forall s rho rho', SO c l = Some s -> VS c rho rho' ->
        HOLDS s rho rho' l r.

(* ================================================================== *)
(* PATHS. Hypotheses of the steps (with dl), then the claim.           *)
(* ================================================================== *)

(* rdec_sh_p_fkgen. A foreign key k: e -> e2 of S sends a generator of
   P of entity e to a term provably equal to a generator of entity e2
   (Hfkgen of Proofs/rel_delta_eq_eval_cv_onto.v). Source: the generator
   (v, j, t) has FROM variable v: e in t's block; F k is a path of T
   from F e; the block's WHERE / fk equations give t_fk k (v, j, t) =
   (v', j, t) where v' is the FROM variable of e2 whose row is the
   pushed row of y(t) (cq_block's search found it, since rows of
   Delta_F(y(t)) are closed under fks). Estimate 200-350 lines. Not
   mechanical; needs the search to have numbered the pushed row (see
   doubts: cq_max_term_size). *)
Definition rdec_sh_p_fkgen : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall gg e k e2,
      In (gg, e) (inst_gens P) ->
      key_lookup Fk1_eq_dec k (Spec.base_schema.sch_fks S) = Some (e, e2) ->
      exists gg2, In (gg2, e2) (inst_gens P) /\
        PPR (t_fk k (t_gen gg)) (t_gen gg2).

(* rdec_sh_p_genrow. Every generator (v, j, t) of P of entity e is
   provably equal to g0's generator of a delta row of e (Hgenrow of
   Proofs/rel_delta_eq_eval_cv_onto.v): the row is (e, x) with x the
   walk of v's path from j, and the WHERE equations of t's block (with
   the fk equations of J along the path) tie (v, j, t) to the identity
   variable of F e's block at row x. Source: as
   Proofs/eval_coeval_id_presents_two.v for the identity query.
   Estimate 250-400 lines; likely its own split. Not mechanical. *)
Definition rdec_sh_p_genrow : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall gg e,
      In (gg, e) (inst_gens P) ->
      exists l r gg',
        Spec.eval_id_law.eil_rows v1 e = Some l /\ In r l /\
        g e r = Some gg' /\ PPR (t_gen gg) (t_gen gg').

(* rdec_sh_p_attrow. delta's attribute tables are total: for a: e -> ty
   of S and a delta row r of e, eil_att v1 r a has a value. Source:
   delta_inst_atts (Spec/delta_inst.v), tables_eval of F's attribute
   term at the row's J row is defined (J's tables are total, talg_of
   succeeded). Estimate 80-150 lines. Mostly mechanical. *)
Definition rdec_sh_p_attrow : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall a e ty l r,
      key_lookup Att1_eq_dec a (Spec.base_schema.sch_atts S) = Some (e, ty) ->
      Spec.eval_id_law.eil_rows v1 e = Some l -> In r l ->
      exists w, Spec.eval_id_law.eil_att v1 r a = Some w.

(* rdec_sh_p_atteq. The attribute equation: t_att a (g0 r) is PEQ-equal
   to rde_up of delta's value at r. Source: the attribute equation of
   F e's block at row x (ce_att_eqs: ce_up (JA value of the T-att) =
   copy of the return term), with F's attribute term a path then a T
   attribute (or a type term over such), step fk along the path inside
   y(F e), and lifting PPR to PEQ (c3_lift). Estimate 200-350 lines.
   Not mechanical. *)
Definition rdec_sh_p_atteq : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let g := rdec_g0 V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
               gen_name sk_name dY fuelY F in
    let PPR := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PET := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P in
    let PEQ := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P
                 (Spec.eval_id_law.eil_shared_values java_tys obj_test
                    Ty_eq_dec T JA P) in
    forall a e ty l r gg w,
      key_lookup Att1_eq_dec a (Spec.base_schema.sch_atts S) = Some (e, ty) ->
      Spec.eval_id_law.eil_rows v1 e = Some l -> In r l -> g e r = Some gg ->
      Spec.eval_id_law.eil_att v1 r a = Some w ->
      PEQ (t_att a (t_gen gg)) (Spec.rel_delta_eq_eval.rde_up w).

(* ================================================================== *)
(* SHAPE. Hypotheses of the steps (without dl), then the claim. The    *)
(* analogs of eval_id_law_c4's steps for P against JA's presentation   *)
(* on T, with rde_up in place of eil_up.                               *)
(* ================================================================== *)

(* rdec_sh_lits. Every literal of the collage equations of
   eil_talg_pres T JA and of P is a shared value. Source:
   Proofs/eval_id_law_c4_lits.v (the shared values contain both
   collages' literals by eil_shared_values' definition, filtered by
   acceptance; the well-formedness checks accept them). Estimate
   80-200 lines. Mechanical given c4_lits. *)
Definition rdec_sh_lits : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    incl (Spec.base_inst_model_sound.ims_col_values
            (Spec.eval_id_law.eil_talg_pres T JA)) js
    /\ incl (Spec.base_inst_model_sound.ims_col_values P) js.

(* rdec_sh_syms. Symbol tables and sorts correspond between thA (JA's
   presentation on T with js and ts's values) and thP (P with js and
   rde_up ts's values): typeside symbols, nulls y / inr y (ce_talg_sks),
   literals; and the declared sorts. Source:
   Proofs/eval_id_law_c4_hyps_syms.v with S:= T, eil_up:= rde_up;
   P's typeside is S's, equal to T's (hypothesis sch_ts S = sch_ts T).
   Estimate 150-300 lines. Mostly mechanical. *)
Definition rdec_sh_syms : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    incl (Spec.base_inst_model_sound.ims_col_values
            (Spec.eval_id_law.eil_talg_pres T JA)) js ->
    forall ts : list (talg_term V Ty Sym Sk Att2 Obj),
    let thA := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 (Spec.eval_id_law.eil_talg_pres T JA) js ts in
    let thP := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 P js (map (fun u => Spec.rel_delta_eq_eval.rde_up u) ts) in
    let LA := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thA) in
    let LP := fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thP) in
    ((forall f ss r, LA (h_sym f) = Some (ss, r) ->
        LP (h_sym f) = Some (map Proofs.eval_id_law_c4.c4_srt_up ss,
                             Proofs.eval_id_law_c4.c4_srt_up r))
     /\ (forall y ss r, LA (h_sk y) = Some (ss, r) ->
           LP (h_sk (inr y)) = Some (map Proofs.eval_id_law_c4.c4_srt_up ss,
                                     Proofs.eval_id_law_c4.c4_srt_up r))
     /\ (forall o ty ss r, LA (h_obj o ty) = Some (ss, r) ->
           LP (h_obj o ty) = Some (map Proofs.eval_id_law_c4.c4_srt_up ss,
                                   Proofs.eval_id_law_c4.c4_srt_up r)))
    /\ (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
          In (Proofs.eval_id_law_c4.c4_srt_up s)
             (Spec.base_decide_free.kb_tys thP)).

(* rdec_sh_eqs. Every axiom of thA (typeside equations, JA's equations,
   o = o for declared values), well sorted in a declared context, is
   provable in thP after rde_up: its lift is in ce_talg_eqs JA (an
   equation of P), or a typeside equation of P's schema, or o = o
   declared in thP. Source: Proofs/eval_id_law_c4_hyps_eqs.v with S:=
   T, eil_up:= rde_up. Estimate 150-300 lines. Mostly mechanical. *)
Definition rdec_sh_eqs : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    forall ts : list (talg_term V Ty Sym Sk Att2 Obj),
    let thA := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 (Spec.eval_id_law.eil_talg_pres T JA) js ts in
    let thP := Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
                 P js (map (fun u => Spec.rel_delta_eq_eval.rde_up u) ts) in
    let SA := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA in
    let SP := Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec thP in
    let PP := Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec thP in
    (forall c t s, SA c t = Some s ->
       SP (Proofs.eval_id_law_c4.c4_ctx_up c) (Spec.rel_delta_eq_eval.rde_up t)
       = Some (Proofs.eval_id_law_c4.c4_srt_up s)) ->
    (forall s, In s (Spec.base_decide_free.kb_tys thA) ->
       In (Proofs.eval_id_law_c4.c4_srt_up s) (Spec.base_decide_free.kb_tys thP)) ->
    forall c l r s,
      In (c, l, r) (Spec.base_decide_free.kb_eqs thA) ->
      Spec.base_decide_sound.ctx_declared thA c ->
      SA c l = Some s -> SA c r = Some s ->
      PP (Proofs.eval_id_law_c4.c4_ctx_up c) (Spec.rel_delta_eq_eval.rde_up l)
        (Spec.rel_delta_eq_eval.rde_up r).

(* rdec_sh_vals. The accepted values of lifted terms in P are those of
   the terms in eil_talg_pres T JA (rde_up keeps literals; P's collage
   has S's typeside's sorts, the same as T's). Source:
   Proofs/eval_id_law_c4_vals_up.v. Estimate 40-100 lines. Mechanical. *)
Definition rdec_sh_vals : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall ts : list (talg_term V Ty Sym Sk Att2 Obj),
      Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts (col_sig (inst_collage P)))
        (map (fun u => @Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk1 Att1 En2
                         Sk Att2 Obj u) ts)
      = Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts
             (col_sig (inst_collage (Spec.eval_id_law.eil_talg_pres T JA))))
          ts.

(* ================================================================== *)
(* NULLS. Hypotheses of the steps (without dl), then the claim.        *)
(* ================================================================== *)

(* rdec_sh_n_sk. A copied null inl (v, j, t) of a type ty in P is
   provably (peq) rde_up of a JA term of type ty: the att equation of
   t's block at j ties the null of y(t) numbered v (an attribute a at a
   row x' of y(t)) to... only when that null is the value of a T
   attribute at the identity row; otherwise the fk equations (fk sk
   equations of ce_fk_eqs) move it to the row x' as the identity row of
   another block. Source: ce_att_eqs / ce_fk_eqs, cq_att / cq_fk.
   Estimate 200-350 lines. Not mechanical; see doubts (a null of y(t)
   at a row reached by a path longer than the search bound). *)
Definition rdec_sh_n_sk : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    forall (k : Spec.eval_coeval_pres.ce_gen V En2) ty,
      psort (t_sk (inl k)) = Some (inl ty) ->
      exists u, asort u = Some (inl ty)
        /\ peq (t_sk (inl k)) (Spec.rel_delta_eq_eval.rde_up u).

(* rdec_sh_n_att_of. From steps onto and att: t_att a t of type ty (t
   an entity term of P) is peq-equal to rde_up of a JA term of type ty.
   Source: dl from step delta_ok; onto gives t = g e r (PPR), att gives
   t_att a (g e r) = rde_up w (PEQ); PPR lifted to peq under t_att
   (c3_lift, pv_att), declared values grown by declare_monotone; w's
   sort in JA (the attribute's type; delta_inst_atts). Estimate
   150-250 lines. Not mechanical (values lists of peq differ per
   judged pair). *)
Definition rdec_sh_n_att_of : Prop :=
  rdec_step_delta_ok -> rdec_step_onto -> rdec_step_att ->
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    forall a t ty,
      psort (t_att a t) = Some (inl ty) ->
      exists u, asort u = Some (inl ty)
        /\ peq (t_att a t) (Spec.rel_delta_eq_eval.rde_up u).

(* rdec_sh_n_ind. The term induction for talg_onto: given the copied
   nulls (n_sk) and attribute terms (n_att), every closed P term of a
   type is peq-equal to rde_up of a JA term of that type: t_sym by
   congruence (pv_sym in pu_th_with, the declared values of the parts
   grown to those of the whole by declare_monotone), t_sk (inr y) is
   rde_up (t_sk y), t_obj is rde_up of itself (its value is shared),
   t_var / t_gen / t_fk have no type sort in []. Estimate 200-300 lines.
   Not mechanical (declared-values bookkeeping across peq). *)
Definition rdec_sh_n_ind : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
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
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    let psort := Spec.eval_id_law.eil_pres_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                   En1_eq_dec P js in
    let peq := Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec
                 En1_eq_dec P js in
    (forall (k : Spec.eval_coeval_pres.ce_gen V En2) ty,
      psort (t_sk (inl k)) = Some (inl ty) ->
      exists u, asort u = Some (inl ty)
        /\ peq (t_sk (inl k)) (Spec.rel_delta_eq_eval.rde_up u)) ->
    (forall a t ty,
      psort (t_att a t) = Some (inl ty) ->
      exists u, asort u = Some (inl ty)
        /\ peq (t_att a t) (Spec.rel_delta_eq_eval.rde_up u)) ->
    rdec_talg_onto java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec Fk1_eq_dec Att1_eq_dec
      GD KD En1_eq_dec T JA P (fun u => Spec.rel_delta_eq_eval.rde_up u).
