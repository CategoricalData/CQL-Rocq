(* Proofs for piece sigma-types-iff, the "if" half (sigma_types_if).
   Statement: Spec/sigma_types_iff.v. Status: REDUCED.
   sigma_types_if is reduced, closed under the global context, to nine
   named gaps gap_* below (each a Prop over the same hypotheses as
   sigma_types_if; map_cartesian assumed only by gap_full and
   gap_conserv). Proved here:
     talg_equal_sym, talg_equal_trans   provable equality in a type
                                        algebra is symmetric, transitive;
     unit_t_iso_of_gaps                 at one instance, the nine gaps
                                        give unit_t_iso;
     sigma_types_if_of_gaps             the nine gap Props give
                                        sigma_types_if.
   The argument: closed type-sorted terms of I's collage present AI
   (tot, back, faith: G1-G3) and those of Sigma_M I's collage present
   AJ (back, faith: G4-G5); the unit on the reading of t is provably
   equal to the reading of t's translation (G6); translation keeps
   provable equality (G7); when M is cartesian, translation of closed
   type-sorted terms is full (G8) and conservative (G9).
   No Admitted, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_instance_check
  Spec.base_mapping Spec.base_talg Spec.base_saturate
  Spec.base_decide_sound Spec.sigma_tables Spec.base_collage
  Spec.base_translate Spec.base_diverge_guard Spec.base_decide
  Spec.sigma_types_iff Spec.base_mapping_check Spec.base_typeside.
From CqlCoq Require Proofs.map_trans_respects_tables.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Provable equality in a type algebra is an equivalence on the terms  *)
(* it relates.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma talg_equal_sym {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ts : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj) t u :
  talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A t u ->
  talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A u t.
Proof.
  intros [l H]. exists l. apply pv_symm. exact H.
Qed.

Lemma talg_equal_trans {V Ty Sym Sk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (ts : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj) t u w :
  talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A t u ->
  talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A u w ->
  talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A t w.
Proof.
  intros [l1 H1] [l2 H2]. exists (l1 ++ l2).
  eapply pv_trans.
  - eapply Proofs.map_trans_respects_tables.pv_mono; [| exact H1].
    apply incl_appl, incl_refl.
  - eapply Proofs.map_trans_respects_tables.pv_mono; [| exact H2].
    apply incl_appr, incl_refl.
Qed.

(* ------------------------------------------------------------------ *)
(* The gaps, at one instance. Closed terms are read in the empty       *)
(* context; I's terms over inst_collage I, Sigma_M I's over the        *)
(* collage of the presentation sigma_tables hands back (schema M's     *)
(* target, with typeside and schema equations).                        *)
(* ------------------------------------------------------------------ *)

(* (G1, I presents AI: reading is total) every closed term of I's
   collage of type tau reads, in I's tables, to a term of AI of type tau. *)
Definition gap_tot_I_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) tau,
    csort1 t = Some (inl tau) ->
    exists s, rd1 t = ta_ok s /\ sortI s = Some (inl tau).

(* (G2, I presents AI: onto) every term of AI of type tau is the reading
   of a closed term of I's collage of type tau. *)
Definition gap_back_I_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall s tau, sortI s = Some (inl tau) ->
    exists t, csort1 t = Some (inl tau) /\ rd1 t = ta_ok s.

(* (G3, I presents AI: faithful) two readings of closed terms of type tau
   are equal in AI exactly when the terms are provably equal in I's
   collage. *)
Definition gap_faith_I_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (t t' : term V Ty Sym Fk1 Att1 Gen Sk Obj) tau s s',
    csort1 t = Some (inl tau) -> csort1 t' = Some (inl tau) ->
    rd1 t = ta_ok s -> rd1 t' = ta_ok s' ->
    (ceq1 t t' <-> eqI s s').

(* (G4, Sigma_M I presents AJ: onto) every term of AJ of type tau is the
   reading, in Sigma_M I's tables, of a closed term of type tau of the
   collage of Sigma_M I's presentation. *)
Definition gap_back_J_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall w tau, sortJ w = Some (inl tau) ->
    exists u, csort2 u = Some (inl tau) /\ rd2 u = ta_ok w.

(* (G5, Sigma_M I presents AJ: faithful) as G3, for Sigma_M I. *)
Definition gap_faith_J_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (u u' : term V Ty Sym Fk2 Att2 Gen Sk Obj) tau w w',
    csort2 u = Some (inl tau) -> csort2 u' = Some (inl tau) ->
    rd2 u = ta_ok w -> rd2 u' = ta_ok w' ->
    (ceq2 u u' <-> eqJ w w').

(* (G6, the unit on readings) for a closed term t of I of type tau read
   to s: t translates along M to a closed term u of Sigma_M I's
   collage of type tau, the unit is defined on s, of type tau, and is
   provably equal in AJ to the reading of u. *)
Definition gap_commute_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) tau s,
    csort1 t = Some (inl tau) -> rd1 t = ta_ok s ->
    exists u w w',
      tr t = tr_ok u /\ csort2 u = Some (inl tau)
      /\ ut s = ut_ok w /\ sortJ w = Some (inl tau)
      /\ rd2 u = ta_ok w' /\ eqJ w w'.

(* (G7, translation keeps provable equality) provably equal closed terms
   of I of type tau translate to provably equal closed terms of
   Sigma_M I. *)
Definition gap_trans_eq_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (t t' : term V Ty Sym Fk1 Att1 Gen Sk Obj) u u' tau,
    csort1 t = Some (inl tau) -> csort1 t' = Some (inl tau) ->
    tr t = tr_ok u -> tr t' = tr_ok u' ->
    ceq1 t t' -> ceq2 u u'.

(* (G8, cartesian: full) every closed term of Sigma_M I's collage of type
   tau is provably equal to the translation of a closed term of I of
   type tau. *)
Definition gap_full_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (u : term V Ty Sym Fk2 Att2 Gen Sk Obj) tau,
    csort2 u = Some (inl tau) ->
    exists t u', csort1 t = Some (inl tau) /\ tr t = tr_ok u' /\ ceq2 u' u.

(* (G9, cartesian: conservative) closed terms of I of type tau whose
   translations are provably equal in Sigma_M I are provably equal
   in I. *)
Definition gap_conserv_at {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (AI : talg V Ty Sym Sk Att1 Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let tsI := sch_ts (inst_sch I) in
  let tsJ := sch_ts (map_dst M) in
  let AJ := sgt_out_talg o in
  let TJ := sgt_out_tables o in
  let J := sgt_out_pres o in
  let csort1 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let ceq1 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I) [] in
  let csort2 := vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let ceq2 := vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage J) [] in
  let rd1 := trans_x Fk1_eq_dec Gen_eq_dec TI in
  let rd2 := trans_x Fk2_eq_dec Gen_eq_dec TJ in
  let tr := map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
  let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
  let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
               Obj_eq_dec tsI AI in
  let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
               Obj_eq_dec tsJ AJ in
  let ut := unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
              M TI TJ in
  forall (t t' : term V Ty Sym Fk1 Att1 Gen Sk Obj) u u' tau,
    csort1 t = Some (inl tau) -> csort1 t' = Some (inl tau) ->
    tr t = tr_ok u -> tr t' = tr_ok u' ->
    ceq2 u u' -> ceq1 t t'.

(* The gaps, each under the hypotheses of sigma_types_if (cartesian
   only where named). *)
Definition gap_tot_I : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_tot_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_back_I : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_back_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_faith_I : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_faith_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_back_J : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_back_J_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_faith_J : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_faith_J_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_commute : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_commute_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_trans_eq : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    gap_trans_eq_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_full : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    gap_full_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

Definition gap_conserv : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dI dJ fuelI fuelJ M I TI AI o ->
    map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    gap_conserv_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M I TI AI o.

(* ------------------------------------------------------------------ *)
(* The reduction, at one instance.                                     *)
(* ------------------------------------------------------------------ *)

Section Reduce.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable AI : talg V Ty Sym Sk Att1 Obj.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Variable G1 : gap_tot_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G2 : gap_back_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G3 : gap_faith_I_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G4 : gap_back_J_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G5 : gap_faith_J_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G6 : gap_commute_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G7 : gap_trans_eq_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G8 : gap_full_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Variable G9 : gap_conserv_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.

  Lemma unit_t_iso_of_gaps :
    unit_t_iso V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M I TI AI o.
  Proof.
    pose proof G1 as H1. pose proof G2 as H2. pose proof G3 as H3.
    pose proof G4 as H4. pose proof G5 as H5. pose proof G6 as H6.
    pose proof G7 as H7. pose proof G8 as H8. pose proof G9 as H9.
    unfold gap_tot_I_at, gap_back_I_at, gap_faith_I_at, gap_back_J_at,
      gap_faith_J_at, gap_commute_at, gap_trans_eq_at, gap_full_at,
      gap_conserv_at in *.
    cbv zeta in *.
    unfold unit_t_iso. cbv zeta.
    pose proof (talg_equal_sym V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
                  Sk_eq_dec Obj_eq_dec (sch_ts (map_dst M)) (sgt_out_talg o))
      as Sy.
    pose proof (talg_equal_trans V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec
                  Sk_eq_dec Obj_eq_dec (sch_ts (map_dst M)) (sgt_out_talg o))
      as Tr.
    intro tau. split; [| split; [| split]].
    - (* total *)
      intros s Hs.
      destruct (H2 s tau Hs) as [t [Ht Hr]].
      destruct (H6 t tau s Ht Hr) as (u & w & w' & _ & _ & Hut & Hw & _ & _).
      exists w. split; assumption.
    - (* injective *)
      intros s s' u u' Hs Hs' Hu Hu' HJ.
      destruct (H2 s tau Hs) as [t [Ht Hr]].
      destruct (H2 s' tau Hs') as [t' [Ht' Hr']].
      destruct (H6 t tau s Ht Hr) as (v & w & w1 & Htr & Hv & Hut & _ & Hrd & E1).
      destruct (H6 t' tau s' Ht' Hr') as (v' & w' & w1' & Htr' & Hv' & Hut' & _ & Hrd' & E1').
      assert (w = u) by congruence. assert (w' = u') by congruence. subst w w'.
      apply (proj1 (H3 t t' tau s s' Ht Ht' Hr Hr')).
      apply (H9 t t' v v' tau Ht Ht' Htr Htr').
      apply (proj2 (H5 v v' tau w1 w1' Hv Hv' Hrd Hrd')).
      apply (Tr _ u); [apply Sy; exact E1 |].
      apply (Tr _ u'); [exact HJ | exact E1'].
    - (* well defined *)
      intros s s' u u' Hs Hs' Hu Hu' HI.
      destruct (H2 s tau Hs) as [t [Ht Hr]].
      destruct (H2 s' tau Hs') as [t' [Ht' Hr']].
      destruct (H6 t tau s Ht Hr) as (v & w & w1 & Htr & Hv & Hut & _ & Hrd & E1).
      destruct (H6 t' tau s' Ht' Hr') as (v' & w' & w1' & Htr' & Hv' & Hut' & _ & Hrd' & E1').
      assert (w = u) by congruence. assert (w' = u') by congruence. subst w w'.
      pose proof (proj2 (H3 t t' tau s s' Ht Ht' Hr Hr') HI) as C1.
      pose proof (H7 t t' v v' tau Ht Ht' Htr Htr' C1) as C2.
      pose proof (proj1 (H5 v v' tau w1 w1' Hv Hv' Hrd Hrd') C2) as C3.
      apply (Tr _ w1); [exact E1 |].
      apply (Tr _ w1'); [exact C3 | apply Sy; exact E1'].
    - (* onto *)
      intros w Hw.
      destruct (H4 w tau Hw) as [v [Hv Hrv]].
      destruct (H8 v tau Hv) as (t & v' & Ht & Htr & Hc).
      destruct (H1 t tau Ht) as [s [Hr Hs]].
      destruct (H6 t tau s Ht Hr) as (v'' & w0 & w1 & Htr' & Hv'' & Hut & _ & Hrd & E).
      assert (v'' = v') by congruence. subst v''.
      exists s, w0. split; [exact Hs | split; [exact Hut |]].
      apply (Tr _ w1); [exact E |].
      exact (proj1 (H5 v' v tau w1 w Hv'' Hv Hrd Hrv) Hc).
  Qed.

End Reduce.

(* ------------------------------------------------------------------ *)
(* The reduction of sigma_types_if.                                    *)
(* ------------------------------------------------------------------ *)

Lemma sigma_types_if_of_gaps :
  gap_tot_I -> gap_back_I -> gap_faith_I -> gap_back_J -> gap_faith_J ->
  gap_commute -> gap_trans_eq -> gap_full -> gap_conserv ->
  sigma_types_if.
Proof.
  intros G1 G2 G3 G4 G5 G6 G7 G8 G9.
  unfold sigma_types_if, sigma_keeps_talg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv dI dJ M Hset Hcart
    I fuelI fuelJ TI AI o Hwf Hsch Hrun.
  apply (unit_t_iso_of_gaps V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec M I TI AI o).
  - eapply G1; eassumption.
  - eapply G2; eassumption.
  - eapply G3; eassumption.
  - eapply G4; eassumption.
  - eapply G5; eassumption.
  - eapply G6; eassumption.
  - eapply G7; eassumption.
  - eapply G8; eassumption.
  - eapply G9; eassumption.
Qed.
