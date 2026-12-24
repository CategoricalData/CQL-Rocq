(* Helper for piece sigma-pointwise:
   toward pw_ty_gap_onto and pw_ty_gap_reflect of
   Proofs/sigma_pointwise_types.v. NOT finished: neither gap is proved
   here yet. Proved so far: the external values allowed over the source
   schema and over the target schema are the same (lit_ok depends only on
   the typeside), so ty1/ty2 and eq1/eq2 use one literal predicate.
   Plan for onto (by term_induction on the J-term w, claim:
   forall L2 tau, Forall lok L2 -> sort of w in with_lits J L2 is inl tau
   -> exists u u' L1, Forall lok L1 /\ u has sort inl tau in with_lits I L1
   /\ tr u = tr_ok u' /\ w = u' provable in with_lits J (L2 ++ L1)):
   var: empty context; gen/fk: entity sort, impossible; sk: inst_sks J =
   inst_sks I, u = t_sk; obj: L1 = [(o,ty)]; sym: same typeside symbol,
   combine argument IHs with ksL_mono / pvL_mono of sigma_pw_reflect_pl;
   att: onto_main of sigma_pw_onto on the entity argument, then the
   is_dopf lift of the attribute (needs type-sort SORT1 / TRS / TRL /
   LIFT, the same pieces pw_ty_gap_att needs).
   Plan for reflect: extend the relational J-model of
   sigma_pw_reflect_sem to type sorts (carrier: I-terms modulo eq1). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.sigma_pres.

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* lit_ok reads only the typeside and java_tys of the schema. *)
Lemma lit_ok_ts {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (S1 : schema V Ty En1 Sym Fk1 Att1 Obj)
    (S2 : schema V Ty En2 Sym Fk2 Att2 Obj) :
  sch_ts S1 = sch_ts S2 ->
  forall p, lit_ok java_tys obj_test S1 p -> lit_ok java_tys obj_test S2 p.
Proof.
  intros Hts [ob ty] H. unfold lit_ok in *. cbn in *.
  inversion H; subst.
  eapply hs_obj; [eassumption | eassumption |].
  cbn in *. unfold sch_decls in *. cbn in *. rewrite <- Hts. assumption.
Qed.

(* Under pw_setting, lok1 and lok2 of the type gaps agree. *)
Lemma pw_lok_iff :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (Vd : forall x y : V, {x = y} + {x <> y})
         (E1d : forall x y : En1, {x = y} + {x <> y})
         (F1d : forall x y : Fk1, {x = y} + {x <> y})
         (A1d : forall x y : Att1, {x = y} + {x <> y})
         (Tyd : forall x y : Ty, {x = y} + {x <> y})
         (Syd : forall x y : Sym, {x = y} + {x <> y})
         (E2d : forall x y : En2, {x = y} + {x <> y})
         (F2d : forall x y : Fk2, {x = y} + {x <> y})
         (A2d : forall x y : Att2, {x = y} + {x <> y})
         (Gd : forall x y : Gen, {x = y} + {x <> y})
         (Skd : forall x y : Sk, {x = y} + {x <> y})
         (Od : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od
      java_tys obj_test fk_var dv d fuel M I TI o ->
    forall p,
      lit_ok java_tys obj_test (inst_sch I) p <->
      lit_ok java_tys obj_test (inst_sch (sgt_out_pres o)) p.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset p.
  destruct Hset as (_ & _ & Hts & _ & _ & _ & _ & Hsch & _ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & _).
  rewrite HJ, Hsch. split; apply lit_ok_ts; [exact Hts | symmetry; exact Hts].
Qed.

Print Assumptions pw_lok_iff.
