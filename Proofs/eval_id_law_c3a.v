(* Piece eval-id-law: conjunct 3 of coeval_id_iso (the iso of
   rows, with attribute values provably equal in P), from the same
   hypotheses as coeval_id_iso. Assembles Proofs.eval_id_law_c3.c3_iso
   with eval_coeval_id_presents_proof, eil_sat_presents and sch_wf. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.eval_id_law.
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.eval_query_id
  Spec.eval_inst Spec.eval_coeval_pres Spec.sigma_check Spec.eval_coeval
  Spec.base_term_type Spec.base_schema_check Spec.base_instance_check
  Spec.pi_inst Spec.pi_universal Spec.eval_coeval_check
  Spec.eval_coeval_id_presents Spec.base_inst_model_sound.
From CqlCoq Require Proofs.eval_id_law_c3 Proofs.eval_coeval
  Proofs.eval_coeval_id_presents Proofs.base_saturate_correct
  Proofs.eval_coeval_id_presents_one.

Set Warnings "-register-all".

#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.

Lemma coeval_id_c3 :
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
    exists f,
      eil_iso Fk_eq_dec Att_eq_dec S
        (eil_tables_view En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec JT JA)
        (eil_coeval_view En_eq_dec Fk_eq_dec CT)
        (fun w1 w2 =>
           Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec
             En_eq_dec P
             (eil_shared_values java_tys obj_test Ty_eq_dec S JA P)
             w2 (eil_up w1))
        f.
Proof.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HJ HT HA Hcv Hd.
  destruct HJ as (ZJ & qz & HZ & Hq & Har).
  pose proof (Proofs.eval_id_law_c3.eil_sat_presents TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out Hd Hcv) as HC.
  pose proof (Proofs.eval_coeval_id_presents.eval_coeval_id_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ ZJ qz JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HZ Hq Har HT HA Hcv) as [H1 H2].
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables] in *.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec dJ fuelJ IJ ZJ qz JT HZ Hq Har HT) as Hsat.
  pose proof (Proofs.eval_coeval_id_presents_one.one_fkrow _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ IJ JT JA [] Hsat) as Hfkrow.
  eapply (Proofs.eval_id_law_c3.c3_iso V Ty Sym En Fk Att Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test v (inst_sch IJ) JT JA P T).
  - exact HP.
  - exact HC.
  - intros e x x' He Hx Hpr.
    assert (Hgs : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec)
        Obj_eq_dec En_eq_dec
        (Spec.eval_coeval_id_presents.cip_theory P []) [] (t_gen (v, x, e))
        = Some (inr e)).
    { exact (Proofs.eval_id_law_c3.c3_gen_sort _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
        Obj_eq_dec v (inst_sch IJ) JT JA P HP _ e []
        (Proofs.eval_id_law_c3.c3_gens_of _ _ _ _ _ _ _ _ _
          V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
          Obj_eq_dec v (inst_sch IJ) JT JA P HP x e He Hx)). }
    destruct (H1 [] (Spec.base_inst_model_sound.ims_col_values IJ) []
      (t_gen (v, x, e)) (t_gen (v, x', e)) (inr e) (fun _ => inl 0) (fun _ => inl 0)
      (fun a Ha => Ha) Hpr Hgs) as [w [w' [E1 [E2 Hs]]]].
    { intros y s0 Hy. discriminate Hy. }
    cbn in E1, E2.
    destruct (existsb (Nat.eqb x) (sat_en En_eq_dec JT e)); [|discriminate E1].
    destruct (existsb (Nat.eqb x') (sat_en En_eq_dec JT e)); [|discriminate E2].
    injection E1 as <-. injection E2 as <-. cbn in Hs. exact (proj2 Hs).
  - exact H2.
  - intro e. apply Proofs.eval_id_law_c3.c3_sat_en_nodup. exact (proj1 Hsat).
  - exact Hfkrow.
  - intros k e1 e2 H. destruct HwfS as [_ [_ [_ [_ [Hfk _]]]]]. exact (Hfk k e1 e2 H).
  - intros a e ty H. destruct HwfS as [_ [_ [_ [Hat _]]]]. exact (proj2 (Hat a e ty H)).
  - intros e x a ty He Hx Ha.
    exact (Proofs.eval_id_law_c3.c3_talg_att_ty V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (inst_sch IJ) (inst_collage IJ) JT JA e x a ty HA He Hx Ha).
Qed.

Print Assumptions coeval_id_c3.
