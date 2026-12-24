(* Helpers for piece sigma-pw-reflect (part 5): the assembly core. reflect_core
   derives the conclusion from soundness of the J-model, relative to the two
   obligations K1 (translation reflects to I) and EQ (eqs_ok). No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1 Proofs.sigma_pw_reflect_j.
From CqlCoq Require Proofs.base_map_comp.
From CqlCoq Require Proofs.sigma_pw_trans_prov Proofs.sigma_pw_onto.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section RK.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hwf : map_wf java_tys obj_test v M.
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation srtG := (sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation PJ a b :=
    (provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G [] a b).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation denM := (den tm1 GiM FiM).
  Local Abbreviation validM := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G tm1 elM (fun a b => PI a b)).

  (* The two obligations still open (see the hand-back note). *)
  Variable K1 : forall (u : tm1) s (w : tm2) rho a,
    ks1 S1 [] u = Some (inr s) -> tr u = tr_ok w -> denM rho w a -> PI a u.
  Variable EQ : forall c l r e rho a a',
    In (c, l, r) (kb_eqs G) -> ctx_declared G c ->
    srtG c l = Some (inr e) -> srtG c r = Some (inr e) ->
    validM rho c -> denM rho l a -> denM rho r a' -> PI a a'.

  Lemma reflect_core : forall (u u' : tm1) s s' t (w w' : tm2),
    ks1 S1 [] u = Some (inr s) -> ks1 S1 [] u' = Some (inr s') ->
    img s = Some t -> img s' = Some t -> tr u = tr_ok w -> tr u' = tr_ok w' ->
    PJ w w' -> s = s' /\ PI u u'.
  Proof.
    intros u u' s s' t w w' Hu Hu' Hi Hi' Hw Hw' Hp.
    destruct (trans_sort_main (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d) (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd) java_tys obj_test v M Hwf I J Hsch HJ Hg u s t Hu Hi)
      as [w0 [E0 Hs0]].
    rewrite Hw in E0. injection E0 as <-.
    set (rho := fun (_ : V) (_ : tm1) => False).
    assert (Hv : validM rho []).
    { intros x e H. unfold sort_of in H. cbn in H. discriminate. }
    pose (NS := j_no_sym (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NA := j_no_att (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NK := j_no_sk (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (NO := j_no_obj (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (GO := j_gen_ok (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fk1d := Fk1d)
                  (Att1d := Att1d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) M I J Hg).
    pose (FS := j_fk_shape (Tyd := Tyd) (Symd := Symd) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd) (V := V) J).
    pose (FT := j_fk_tot (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ).
    pose (FE := j_fk_el (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J Hsch HJ).
    pose (FF := j_fk_fun (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d) (Fk1d := Fk1d)
                  (Att1d := Att1d) (En2d := En2d) (Fk2d := Fk2d) (Att2d := Att2d)
                  (Gend := Gend) (Skd := Skd) (Objd := Objd)
                  java_tys obj_test v M I J HsS Hdopf Hiwf Hsch HJ).
    destruct (den_good (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fk2d) (Attd := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := En2d) G tm1 elM (fun a b => PI a b) GiM FiM NS NA NK NO GO FS FT FE FF
                rho [] Hv w t Hs0) as [[a [Ha _]] _].
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G [] w w' Hp)
      as [_ [s2 [E1 E2]]].
    unfold sort_of in E1, E2. rewrite Hs0 in E1. injection E1 as <-.
    destruct (den_good (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fk2d) (Attd := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := En2d) G tm1 elM (fun a b => PI a b) GiM FiM NS NA NK NO GO FS FT FE FF
                rho [] Hv w' t E2) as [[a' [Ha' _]] _].
    pose proof (sound (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fkd := Fk2d) (Attd := Att2d) (Gend := Gend) (Skd := Skd) (Objd := Objd) (End := En2d) G tm1 elM (fun a b => PI a b) GiM FiM
                  (fun a b (H : PI a b) => ltac:(apply pv_symm; exact H))
                  (fun a b c (H1 : PI a b) (H2 : PI b c) => ltac:(eapply pv_trans; [exact H1 | exact H2]))
                  NS NA NK NO GO FS FT FE FF EQ [] w w' Hp t rho a a' Hs0 Hv Ha Ha') as Haa.
    pose proof (K1 u s w rho a Hu Hw Ha) as H1.
    pose proof (K1 u' s' w' rho a' Hu' Hw' Ha') as H2.
    assert (Huu : PI u u').
    { eapply pv_trans; [apply pv_symm; exact H1|].
      eapply pv_trans; [exact Haa | exact H2]. }
    destruct (PIs (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (Fk1d := Fk1d) (Att1d := Att1d)
                (Gend := Gend) (Skd := Skd) (Objd := Objd) (En1d := En1d) I u u' Huu)
      as [s3 [E3 E4]].
    rewrite Hu in E3. rewrite Hu' in E4. rewrite <- E3 in E4. injection E4 as ->.
    split; [reflexivity | exact Huu].
  Qed.
End RK.

(* Final assembly, checked in a scratch build up to the two goals K1 and EQ
   (it compiled and left exactly those two goals). Once K1 and EQ are proved
   in Section RK form, Proofs/sigma_pw_reflect.v can use this script:

Lemma sigma_pw_reflect_proof: Spec.sigma_pw_reflect.sigma_pw_reflect.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset t s s' u u' w w' Hs Hs' Hu Hu' Hw Hw' Hp.
  destruct Hset as (HsS & _ & _ & Hwf & _ & Hdopf & Hiwf & Hsch & _ & _ & Hsgt).
  assert (Hsp: Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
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
    as (HJ & _ & Hg & _).
  apply (Proofs.sigma_pw_onto.fib_in (En1d:= E1d) (En2d:= E2d) M) in Hs, Hs'.
  unfold Spec.base_saturate_correct.pres_provable,
    Spec.base_saturate_correct.pres_en_term in *.
  unfold col_theory, sort_of in *.
  eapply (reflect_core (Vd:= Vd) (Tyd:= Tyd) (Symd:= Syd) (En1d:= E1d) (Fk1d:= F1d)
            (Att1d:= A1d) (En2d:= E2d) (Fk2d:= F2d) (Att2d:= A2d) (Gend:= Gd)
            (Skd:= Skd) (Objd:= Od) java_tys obj_test fk_var M I _ Hwf HsS Hdopf Hiwf
            Hsch HJ Hg); try eassumption.
   (then: 2 goals remain, K1 and EQ for this instance.)
   Imports: Spec.sigma_pw_reflect Spec.sigma_pres Spec.sigma_tables
   Spec.base_saturate_correct Proofs.sigma_pres Proofs.sigma_pw_reflect_k
   Proofs.sigma_pw_onto. *)
