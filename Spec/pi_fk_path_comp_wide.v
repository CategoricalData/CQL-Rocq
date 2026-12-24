(* Piece pi-fk-path-comp-wide: following a path of T in po_fks reaches
   the row that is alpha precomposed with Delta_M(y(path)), with
   "provably equal in I" read by the wide rule for external values.

   For a mapping M: S -> T and an instance I on S, pi_inst.v computes
   Pi_M(I) as tables; a row (t, j) is a transform
       alpha: Delta_M(y(t)) -> I.
   Following a path p = f1.....fn of T from t one foreign key at a
   time (pi_fk_sound.v's pfs_eval) reaches a row beta such that
     - beta's assignment is alpha's assignment precomposed with y(p);
     - each free null of beta's part has, under beta, a value provably
       equal in I to alpha's image of the null y(p) sends it to.

   This is the statement pi_fk_path_comp of pi_fk_path_comp.v, with the
   same setting, the same hypotheses and the same first conjuncts, and
   one change in the last conjunct: "provably equal in I" is
   sigma_pointwise.v's lit_provable, on the theory of I's collage
   (col_theory (inst_collage IP)), with I's accepted-value test (lit_ok
   on inst_sch IP), in the empty context. That is: the equation is
   provable in I's collage theory with SOME finite list of accepted
   external values added as constants, not only the values pi_inst.v
   declared (po_declared o) and those of the two terms.

   The path, y(p) and the precomposition (pfc_path_fks, pfc_path_end,
   pfc_pre_assign, pfc_pre_want) are pi_fk_path_comp.v's, imported and
   not redefined.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_fk_path_comp Spec.sigma_pointwise
  Spec.pi_inst Spec.pi_fk_sound Spec.pi_universal
  Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_decide Spec.base_collage Spec.base_term_type Spec.base_talg
  Spec.base_transform Spec.base_saturate_correct Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_fk_path_comp_wide.v). Statement only.   *)
(* ------------------------------------------------------------------ *)

(* In pi_universal.v's setting (S, T and M well formed over one
   typeside, M respecting S's equations, I a well-formed instance on
   M's source schema, the deciders dI and dY answering rightly, and
   Pi_M(I) finished with answer o), with no entity listed twice in S:
   for every row (t, j) of Pi_M(I) (alpha) and every path u of T in the
   variable x whose foreign keys ks go from t to t', following u from
   (t, j) in po_fks reaches a row (t', j') (beta) such that
     - beta's assignment is alpha's precomposed with y(p);
     - each free null of beta's part has, under beta, a value w such
       that w = v is provable in the theory of I's collage with some
       finite list of external values added, each accepted by lit_ok of
       I's schema (empty context), v being alpha's image of the null
       y(p) sends it to. *)
Definition pi_fk_path_comp_wide : Prop :=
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
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (ks : list Fk2) (t' : En2),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec x u = Some ks ->
    Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
      (Spec.base_mapping.map_dst M) t ks
      = Some t' ->
    exists (j' : nat)
           (beta : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
           (P P' : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj)
           (a : list (Spec.delta_inst.delta_row En1 * nat))
           (want : list (Spec.base_talg.talg_gen Empty_set Att2
                         * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
      Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
      /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
      /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
      /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
      /\ Spec.pi_fk_path_comp.pfc_pre_assign En1_eq_dec Fk2_eq_dec
           P P' ks alpha = Some a
      /\ Spec.pi_inst.pe_assign beta = a
      /\ Spec.pi_fk_path_comp.pfc_pre_want Fk2_eq_dec Att2_eq_dec
           P P' ks alpha = Some want
      /\ (forall g v,
            In (g, v) want ->
            exists w,
              Spec.base_transform.tf_sk_img
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_inst.pe_tf beta) g = Some w
              /\ Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                   Obj_eq_dec En1_eq_dec
                   (Spec.base_saturate_correct.col_theory
                      (Spec.base_collage.inst_collage IP))
                   (Spec.sigma_pointwise.lit_ok java_tys obj_test
                      (Spec.base_instance.inst_sch IP))
                   [] w v).
