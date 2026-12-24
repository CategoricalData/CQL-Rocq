(* Piece rdec_sh_m_talg (piece rel-delta-eq-eval): JA's equations,
   lifted by ce_up, hold in the model. *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check Spec.eval_coeval_check
  Spec.pi_inst Spec.base_inst_model_sound Spec.base_decide_free
  Spec.base_decide_cong Spec.base_typeside.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
From CqlCoq Require Proofs.eval_id_law_c4 Proofs.base_term
  Proofs.eval_id_law_c4_eval_up Proofs.base_inst_model_sound_lookup
  Proofs.eval_coeval Proofs.eval_coeval_chain_pres Proofs.pi_coquery.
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
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.


Lemma ctm_sym {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (f : Sym) (args : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.eval_coeval_pres.ce_term_map ff fa fg fs (t_sym f args)
  = t_sym f (map (Spec.eval_coeval_pres.ce_term_map ff fa fg fs) args).
Proof.
  cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
Qed.

Definition up_tm {V Ty Sym Fk Att En Sk Att2 Obj : Type}
    (t : talg_term V Ty Sym Sk Att2 Obj)
    : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
        (Spec.eval_coeval_pres.ce_sk V En Sk Att2) Obj :=
  Spec.eval_coeval_pres.ce_term_map
    (fun e : Empty_set => match e with end)
    (fun e : Empty_set => match e with end)
    (fun e : Empty_set => match e with end)
    (fun y => inr y : Spec.eval_coeval_pres.ce_sk V En Sk Att2) t.

Lemma up_sym {V Ty Sym Fk Att En Sk Att2 Obj : Type} f
    (args : list (talg_term V Ty Sym Sk Att2 Obj)) :
  @up_tm V Ty Sym Fk Att En Sk Att2 Obj (t_sym f args)
  = t_sym f (map (@up_tm V Ty Sym Fk Att En Sk Att2 Obj) args).
Proof. unfold up_tm. apply ctm_sym. Qed.

Lemma srt_up_inj {Ty En : Type} (a b : Ty + Empty_set) :
  Proofs.eval_id_law_c4.c4_srt_up (En := En) a
  = Proofs.eval_id_law_c4.c4_srt_up (En := En) b -> a = b.
Proof.
  destruct a as [a|[]], b as [b|[]]; cbn; intro H; congruence.
Qed.

(* ---- sorts of up t in P's theory come from sorts of t in JA's ---- *)
Section SortBack.
  Variables V Ty Sym Fk Att E1 En Sk Att2 Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable E1_eq_dec  : forall x y : E1,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable thA : Spec.base_decide_free.kb_theory V Ty Empty_set Sym Empty_set
                  Empty_set Empty_set (talg_gen Sk Att2) Obj.
  Variable thP : Spec.base_decide_free.kb_theory V Ty E1 Sym Fk Att
                  (Spec.eval_coeval_pres.ce_gen V En)
                  (Spec.eval_coeval_pres.ce_sk V En Sk Att2) Obj.
  Variable OS : list (Obj * Ty).
  Local Notation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Notation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec
                Sk_eq_dec Att2_eq_dec).
  Local Notation LA := (fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thA)).
  Local Notation LP := (fun h => Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec h
                (Spec.base_decide_free.kb_syms thP)).
  Local Notation SA := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
                Spec.base_talg.empty_set_eq_dec
                (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) Obj_eq_dec
                Spec.base_talg.empty_set_eq_dec thA).
  Local Notation SP := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec E1_eq_dec thP).

  Variable Hs : forall f ss r, LP (h_sym f) = Some (ss, r) ->
    exists ss' r', LA (h_sym f) = Some (ss', r')
      /\ ss = map Proofs.eval_id_law_c4.c4_srt_up ss'
      /\ r = Proofs.eval_id_law_c4.c4_srt_up r'.
  Variable Hk : forall y ss r, LP (h_sk (inr y)) = Some (ss, r) ->
    exists ss' r', LA (h_sk y) = Some (ss', r')
      /\ ss = map Proofs.eval_id_law_c4.c4_srt_up ss'
      /\ r = Proofs.eval_id_law_c4.c4_srt_up r'.
  Variable Ho : forall o ty ss r, In (o, ty) OS -> LP (h_obj o ty) = Some (ss, r) ->
    exists ss' r', LA (h_obj o ty) = Some (ss', r')
      /\ ss = map Proofs.eval_id_law_c4.c4_srt_up ss'
      /\ r = Proofs.eval_id_law_c4.c4_srt_up r'.

  Lemma sort_back : forall (t : talg_term V Ty Sym Sk Att2 Obj) s,
    (forall o ty, In (o, ty) (term_objs t) -> In (o, ty) OS) ->
    SP [] (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t) = Some s ->
    exists s', s = Proofs.eval_id_law_c4.c4_srt_up s' /\ SA [] t = Some s'.
  Proof.
    intro t. revert t.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
      (fun t => forall s,
        (forall o ty, In (o, ty) (term_objs t) -> In (o, ty) OS) ->
        SP [] (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t) = Some s ->
        exists s', s = Proofs.eval_id_law_c4.c4_srt_up s' /\ SA [] t = Some s')
      _ _ _ _ _ _ _).
    - intros x s _ H. discriminate H.
    - intros f args HF s Hob H.
      unfold Spec.base_decide_sound.sort_of in H.
      rewrite up_sym in H.
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in H as [ss [Hl Ha]].
      destruct (Hs _ _ _ Hl) as [ss' [r' [Hl' [Hss Hr]]]]. subst ss s.
      exists r'. split; [reflexivity|].
      unfold Spec.base_decide_sound.sort_of.
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff.
      exists ss'. split; [exact Hl'|].
      clear Hl Hl'.
      revert ss' Ha Hob HF.
      induction args as [|u us IH]; intros ss' Ha Hob HF.
      + destruct ss' as [|s0 ss'']; [constructor|].
        cbn in Ha. inversion Ha.
      + destruct ss' as [|s0 ss'']; [cbn in Ha; inversion Ha|].
        cbn [map] in Ha.
        inversion Ha as [|a b c d Hu Hus]; subst.
        inversion HF as [|u1 us1 Hu' Hus']; subst.
        constructor.
        * destruct (Hu' _ (fun o ty Hin => Hob o ty (in_or_app _ _ _ (or_introl Hin))) Hu)
            as [s'' [E Hs'']].
          pose proof (srt_up_inj (En := E1) _ _ E) as ->. exact Hs''.
        * exact (IH _ Hus (fun o ty Hin => Hob o ty (in_or_app _ _ _ (or_intror Hin))) Hus').
    - intros [].
    - intros [].
    - intros [].
    - intros y s _ H.
      unfold Spec.base_decide_sound.sort_of in H.
      cbn [up_tm Spec.eval_coeval_pres.ce_term_map] in H.
      apply Proofs.base_inst_model_sound_lookup.ks_sk_iff in H.
      destruct (Hk _ _ _ H) as [ss' [r' [Hl' [Hss Hr]]]]. subst s.
      destruct ss' as [|? ?]; [|discriminate Hss].
      exists r'. split; [reflexivity|].
      unfold Spec.base_decide_sound.sort_of.
      apply Proofs.base_inst_model_sound_lookup.ks_sk_iff. exact Hl'.
    - intros o ty s Hob H.
      unfold Spec.base_decide_sound.sort_of in H.
      cbn [up_tm Spec.eval_coeval_pres.ce_term_map] in H.
      apply Proofs.base_inst_model_sound_lookup.ks_obj_iff in H.
      destruct (Ho o ty _ _ (Hob o ty (or_introl eq_refl)) H)
        as [ss' [r' [Hl' [Hss Hr]]]]. subst s.
      destruct ss' as [|? ?]; [|discriminate Hss].
      exists r'. split; [reflexivity|].
      unfold Spec.base_decide_sound.sort_of.
      apply Proofs.base_inst_model_sound_lookup.ks_obj_iff. exact Hl'.
  Qed.
End SortBack.

(* ---- evaluation of up t in the rsh_ev model ---- *)
Fixpoint rgo {V Ty Sym Fk Att G K Obj R K' : Type}
    (gv : G -> option R)
    (kv : K -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (fkf : Fk -> R -> option R)
    (attf : Att -> R -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (rho : V -> (R + term V Ty Sym Empty_set Empty_set Empty_set K' Obj)%type)
    (ts : list (term V Ty Sym Fk Att G K Obj)) {struct ts}
    : option (list (term V Ty Sym Empty_set Empty_set Empty_set K' Obj)) :=
  match ts with
  | [] => Some []
  | u :: us =>
      match rsh_ev gv kv fkf attf rho u with
      | Some (inr w) =>
          match rgo gv kv fkf attf rho us with
          | Some ws => Some (w :: ws)
          | None => None
          end
      | _ => None
      end
  end.

Lemma rsh_ev_sym_eq {V Ty Sym Fk Att G K Obj R K' : Type}
    (gv : G -> option R)
    (kv : K -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (fkf : Fk -> R -> option R)
    (attf : Att -> R -> option (term V Ty Sym Empty_set Empty_set Empty_set K' Obj))
    (rho : V -> (R + term V Ty Sym Empty_set Empty_set Empty_set K' Obj)%type)
    f ts :
  rsh_ev gv kv fkf attf rho (t_sym f ts)
  = match rgo gv kv fkf attf rho ts with
    | Some ws => Some (inr (t_sym f ws))
    | None => None
    end.
Proof.
  cbn [rsh_ev].
  assert (E : forall ts0 : list (term V Ty Sym Fk Att G K Obj),
    (fix go (ts : list (term V Ty Sym Fk Att G K Obj)) :
           option (list (term V Ty Sym Empty_set Empty_set Empty_set K' Obj)) :=
         match ts with
         | [] => Some []
         | u :: us =>
             match rsh_ev gv kv fkf attf rho u with
             | Some (inr w) =>
                 match go us with
                 | Some ws => Some (w :: ws)
                 | None => None
                 end
             | _ => None
             end
         end) ts0 = rgo gv kv fkf attf rho ts0).
  { induction ts0 as [|u us IH]; [reflexivity|].
    cbn [rgo]. rewrite <- IH. reflexivity. }
  rewrite E. reflexivity.
Qed.

Section EvUp.
  Variables V Ty Sym Fk Att E1 En Sk Att2 Obj R : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable E1_eq_dec  : forall x y : E1,  {x = y} + {x <> y}.
  Variable GD : forall x y : Spec.eval_coeval_pres.ce_gen V En, {x = y} + {x <> y}.
  Variable KD : forall x y : Spec.eval_coeval_pres.ce_sk V En Sk Att2, {x = y} + {x <> y}.
  Variable syms : list (head Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                          (Spec.eval_coeval_pres.ce_sk V En Sk Att2) Obj
                        * (list (Ty + E1) * (Ty + E1))).
  Variable gv : Spec.eval_coeval_pres.ce_gen V En -> option R.
  Variable kv : Spec.eval_coeval_pres.ce_sk V En Sk Att2 ->
                option (talg_term V Ty Sym Sk Att2 Obj).
  Variable fkf : Fk -> R -> option R.
  Variable attf : Att -> R -> option (talg_term V Ty Sym Sk Att2 Obj).
  Variable rho : V -> (R + talg_term V Ty Sym Sk Att2 Obj)%type.
  Variable Hkv : forall y, kv (inr y) = Some (t_sk y).

  Lemma ev_up : forall (t : talg_term V Ty Sym Sk Att2 Obj) s,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec GD KD Obj_eq_dec E1_eq_dec syms []
      (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t) = Some s ->
    rsh_ev gv kv fkf attf rho (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t)
    = Some (inr t).
  Proof.
    intro t. revert t.
    refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _
      (fun t => forall s,
        Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec GD KD Obj_eq_dec E1_eq_dec syms []
          (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t) = Some s ->
        rsh_ev gv kv fkf attf rho (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t)
        = Some (inr t))
      _ _ _ _ _ _ _).
    - intros x s H. discriminate H.
    - intros f args HF s H.
      rewrite up_sym in H.
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in H as [ss [_ Ha]].
      rewrite up_sym, rsh_ev_sym_eq.
      assert (G : rgo gv kv fkf attf rho (map (@up_tm V Ty Sym Fk Att En Sk Att2 Obj) args)
                  = Some args).
      { revert ss Ha HF.
        induction args as [|u us IH]; intros ss Ha HF; [reflexivity|].
        destruct ss as [|s0 ss']; [cbn in Ha; inversion Ha|].
        cbn [map] in Ha. inversion Ha as [|a b c d Hu Hus]; subst.
        inversion HF as [|u1 us1 Hu' Hus']; subst.
        cbn [map rgo]. rewrite (Hu' _ Hu), (IH _ Hus Hus'). reflexivity. }
      rewrite G. reflexivity.
    - intros [].
    - intros [].
    - intros [].
    - intros y s _. cbn [up_tm Spec.eval_coeval_pres.ce_term_map rsh_ev].
      rewrite Hkv. reflexivity.
    - intros o ty s _. reflexivity.
  Qed.
End EvUp.

(* ---- keys of co-eval's labelled nulls ---- *)
Lemma ce_all_forall {A B E : Type} (f : A -> list B + E) (Pr : B -> Prop) :
  (forall a bs, f a = inl bs -> Forall Pr bs) ->
  forall l ss, Spec.eval_coeval_pres.ce_all f l = inl ss -> Forall Pr ss.
Proof.
  intro Hf. induction l as [|a l IH]; intros ss H; cbn in H.
  - injection H as <-. constructor.
  - destruct (f a) as [bs|e] eqn:Ef; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e] eqn:Ec; [|discriminate].
    injection H as <-. apply Forall_app; split; [exact (Hf _ _ Ef)|exact (IH cs eq_refl)].
Qed.

Lemma kl_map_inr {K1 K2 Ty : Type}
    (D1 : forall x y : K1 + K2, {x = y} + {x <> y})
    (D2 : forall x y : K2, {x = y} + {x <> y})
    (y : K2) (l : list (K2 * Ty)) :
  key_lookup D1 (inr y) (map (fun p => (inr (fst p), snd p)) l)
  = key_lookup D2 y l.
Proof.
  induction l as [|[y' ty] l IH]; [reflexivity|]. cbn.
  destruct (D1 (inr y) (inr y')) as [e|n]; destruct (D2 y y') as [e'|n'].
  - reflexivity.
  - exfalso. apply n'. congruence.
  - exfalso. apply n. congruence.
  - exact IH.
Qed.

Lemma kl_none_inr {K1 K2 Ty : Type}
    (D1 : forall x y : K1 + K2, {x = y} + {x <> y})
    (y : K2) (l : list ((K1 + K2) * Ty)) :
  (forall p, In p l -> forall y', fst p <> inr y') ->
  key_lookup D1 (inr y) l = None.
Proof.
  induction l as [|[k ty] l IH]; [reflexivity|]. intro H. cbn.
  destruct (D1 (inr y) k) as [e|n].
  - exfalso. apply (H (k, ty) (or_introl eq_refl) y). cbn. symmetry. exact e.
  - apply IH. intros p Hp. apply H. right. exact Hp.
Qed.

(* ---- the labelled nulls of co-eval's presentation ---- *)
Section CoSks.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Local Abbreviation CP := (Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).
  Variable JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj.
  Variable HP : CP JS JT JA Q = Spec.eval_coeval_pres.ce_ok P.

  Lemma cep_sks_form :
    exists ss, inst_sks P = map (fun p => (inr (fst p), snd p)) (talg_sks JA) ++ ss
      /\ forall p, In p ss -> forall y, fst p <> inr y.
  Proof.
    revert HP. unfold Spec.eval_coeval_pres.coeval_pres, Spec.eval_coeval_pres.ce_per_row.
    destruct (Spec.eval_coeval_pres.ce_all (fun t => Spec.eval_coeval_pres.ce_all (fun j => Spec.eval_coeval_pres.ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (Spec.base_schema.sch_ens JS)) as [gs|e]; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all (fun t => Spec.eval_coeval_pres.ce_all (fun j => Spec.eval_coeval_pres.ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (Spec.base_schema.sch_ens JS)) as [ss|e] eqn:Es; [|discriminate].
    destruct (Spec.eval_coeval_pres.ce_all (fun t => Spec.eval_coeval_pres.ce_all (fun j => Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (Spec.base_schema.sch_ens JS)) as [es|e]; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    exists ss. split; [reflexivity|].
    intros p Hp y.
    destruct (Proofs.eval_coeval_chain_pres.cep_per_row_in _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ ss Es _ Hp)
      as [t [j [bs [Ht [Hj [Hf Hb]]]]]].
    unfold Spec.eval_coeval_pres.ce_row_sks, Spec.eval_coeval_pres.ce_block in Hf.
    destruct (Spec.rel_query.q_block_of En2_eq_dec Q t) as [b|]; [|discriminate].
    inversion Hf; subst bs; clear Hf.
    apply in_map_iff in Hb. destruct Hb as [[v ty] [He Hv]]. subst p. simpl.
    discriminate.
  Qed.
End CoSks.


Lemma kl_app_none {K X : Type} (D : forall x y : K, {x = y} + {x <> y})
    (k : K) (l1 l2 : list (K * X)) :
  key_lookup D k l1 = None -> key_lookup D k (l1 ++ l2) = key_lookup D k l2.
Proof.
  induction l1 as [|[k' v] l1 IH]; [reflexivity|]. cbn.
  destruct (D k k') as [e|n]; [discriminate|]. exact IH.
Qed.

Lemma kl_inr_app {K1 K2 Ty : Type}
    (D1 : forall x y : K1 + K2, {x = y} + {x <> y})
    (D2 : forall x y : K2, {x = y} + {x <> y})
    (l1 : list (K2 * Ty)) (ss : list ((K1 + K2) * Ty))
    (Hss : forall p, In p ss -> forall y, fst p <> inr y) (y : K2) (ty : Ty) :
  key_lookup D1 (inr y) (map (fun p => (inr (fst p), snd p)) l1 ++ ss) = Some ty ->
  key_lookup D2 y l1 = Some ty.
Proof.
  destruct (key_lookup D2 y l1) as [t|] eqn:E.
  - intro H.
    rewrite (Proofs.base_saturate.key_lookup_app_some _ _ D1 (inr y)
      (map (fun p => (inr (fst p), snd p)) l1) ss t
      (eq_trans (kl_map_inr D1 D2 y l1) E)) in H.
    exact H.
  - intro H.
    rewrite (kl_app_none D1 (inr y) _ ss (eq_trans (kl_map_inr D1 D2 y l1) E)) in H.
    rewrite (kl_none_inr D1 y ss Hss) in H. discriminate.
Qed.

(* ---- sort_back for collages ---- *)
Section SortBackCol.
  Variables V Ty Sym Fk Att E1 En Sk Att2 Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable E1_eq_dec  : forall x y : E1,  {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable XA : collage V Ty Empty_set Sym Empty_set Empty_set Empty_set
                  (talg_gen Sk Att2) Obj.
  Variable XP : collage V Ty E1 Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                  (Spec.eval_coeval_pres.ce_sk V En Sk Att2) Obj.
  Variable Hsig : col_sig XP = col_sig XA.
  Variable Hsk : forall y ty,
    key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
      (inr y) (col_sks XP) = Some ty ->
    key_lookup (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) y (col_sks XA) = Some ty.

  Lemma sort_back_col : forall (t : talg_term V Ty Sym Sk Att2 Obj) s,
    (forall o ty, In (o, ty) (term_objs t) ->
       In (o, ty) (Proofs.base_inst_model_sound_lookup.col_objs XA)) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec E1_eq_dec (col_to_kb XP) []
      (@up_tm V Ty Sym Fk Att En Sk Att2 Obj t) = Some s ->
    exists s', s = Proofs.eval_id_law_c4.c4_srt_up s' /\
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec Spec.base_talg.empty_set_eq_dec (col_to_kb XA) [] t = Some s'.
  Proof.
    intros t s Hob H.
    refine (sort_back V Ty Sym Fk Att E1 En Sk Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec E1_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      (col_to_kb XA) (col_to_kb XP) (Proofs.base_inst_model_sound_lookup.col_objs XA)
      _ _ _ t s Hob H).
    - intros f ss r Hl.
      change (Spec.base_decide_free.kb_syms (col_to_kb XP)) with (kb_syms_of XP) in Hl.
      rewrite (Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
        Obj_eq_dec XP f) in Hl.
      destruct (key_lookup Sym_eq_dec f (Spec.base_sig.sig_syms (col_sig XP)))
        as [p|] eqn:Ep; [|discriminate].
      cbn in Hl. inversion Hl; subst ss r; clear Hl.
      exists (map inl (fst p)), (inl (snd p)).
      change (Spec.base_decide_free.kb_syms (col_to_kb XA)) with (kb_syms_of XA).
      rewrite (Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec XA f).
      rewrite <- Hsig, Ep. cbn. split; [reflexivity|]. split.
      + rewrite map_map. apply map_ext. intro a. reflexivity.
      + reflexivity.
    - intros y ss r Hl.
      change (Spec.base_decide_free.kb_syms (col_to_kb XP)) with (kb_syms_of XP) in Hl.
      pose proof (eq_trans (eq_sym (Proofs.base_inst_model_sound_lookup.sk_lk _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
        Obj_eq_dec XP (inr y))) Hl) as Hl2.
      clear Hl. rename Hl2 into Hl.
      destruct (key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
        (inr y) (col_sks XP)) as [ty|] eqn:Ep; [|discriminate].
      cbn in Hl. inversion Hl; subst ss r; clear Hl.
      exists [], (inl ty).
      change (Spec.base_decide_free.kb_syms (col_to_kb XA)) with (kb_syms_of XA).
      rewrite (Proofs.base_inst_model_sound_lookup.sk_lk _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec XA y).
      rewrite (Hsk y ty Ep). cbn. repeat split; reflexivity.
    - intros o ty ss r Hin Hl.
      change (Spec.base_decide_free.kb_syms (col_to_kb XP)) with (kb_syms_of XP) in Hl.
      destruct (Proofs.base_inst_model_sound_lookup.obj_lk_some _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att2_eq_dec)
        Obj_eq_dec XP o ty _ Hl) as [E _].
      inversion E; subst ss r.
      exists [], (inl ty).
      change (Spec.base_decide_free.kb_syms (col_to_kb XA)) with (kb_syms_of XA).
      rewrite (Proofs.base_inst_model_sound_lookup.obj_lk_in _ _ _ _ _ _ _ _ _
        Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec XA o ty Hin).
      repeat split; reflexivity.
  Qed.
End SortBackCol.

Theorem rdec_sh_m_talg_proof :
  Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_talg.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_talg. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd.
  intros dl hdl. cbv zeta.
  intros js ms Hms.
  cbv zeta.
  intros eq Heq s rho rho' Hl Hr.
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcoe) as (P & C & T0 & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables] in *.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ HP) as Hsch0.
  destruct (cep_sks_form V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ HP) as [ss [Hsks Hss]].
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  assert (Hsch : inst_sch P = Spec.base_mapping.map_src F)
    by (rewrite Hsch0; exact Hqs).
  unfold Spec.eval_coeval_pres.ce_talg_eqs in Heq.
  apply in_flat_map in Heq as [[u w] [Huw He']].
  unfold Spec.eval_coeval_pres.ce_eq_if in He'.
  match type of He' with In _ (if ?b then _ else _) => destruct b end;
    [destruct He'|].
  destruct He' as [<-|[]].
  cbn [ieq_lhs ieq_rhs] in Hl, Hr |- *.
  set (XA := Spec.pi_inst.pi_dec_collage
    (Spec.base_inst_model_sound.ims_talg_pres (Spec.base_mapping.map_dst F) JA) ms).
  assert (Hin : In (Build_col_eq [] u w) (col_eqs XA)).
  { unfold XA, Spec.pi_inst.pi_dec_collage.
    destruct ms as [|m ms'].
    - cbn [Spec.base_collage.inst_collage col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists (Build_inst_eq u w). split; [reflexivity|].
      cbn [inst_eqs Spec.base_inst_model_sound.ims_talg_pres].
      apply in_map_iff. exists (u, w). split; [reflexivity|exact Huw].
    - unfold Spec.pi_inst.pi_declare. cbn [col_eqs]. apply in_or_app. left.
      cbn [Spec.base_collage.inst_collage col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists (Build_inst_eq u w). split; [reflexivity|].
      cbn [inst_eqs Spec.base_inst_model_sound.ims_talg_pres].
      apply in_map_iff. exists (u, w). split; [reflexivity|exact Huw]. }
  assert (Hsig : col_sig (Spec.pi_inst.pi_dec_collage P js) = col_sig XA).
  { unfold XA. rewrite !Proofs.eval_id_law_c4_eval_up.ceu_sig.
    cbn [inst_sch Spec.base_inst_model_sound.ims_talg_pres].
    rewrite Hsch. cbn [Spec.base_mapping.map_src]. rewrite HTS. reflexivity. }
  assert (Hsk : forall y ty,
    key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      (inr y) (col_sks (Spec.pi_inst.pi_dec_collage P js)) = Some ty ->
    key_lookup (talg_gen_eq_dec Att2_eq_dec Sk_eq_dec) y (col_sks XA) = Some ty).
  { intros y ty H. unfold XA in *.
    rewrite Proofs.eval_id_law_c4_eval_up.ceu_sks, Hsks in H.
    rewrite Proofs.eval_id_law_c4_eval_up.ceu_sks.
    exact (kl_inr_app _ _ _ ss Hss y ty H). }
  assert (Hobs : forall (x y : talg_term V Ty Sym Sk Att2 Obj),
    In (Build_col_eq [] x y) (col_eqs XA) ->
    (forall o ty, In (o, ty) (term_objs x) ->
       In (o, ty) (Proofs.base_inst_model_sound_lookup.col_objs XA)) /\
    (forall o ty, In (o, ty) (term_objs y) ->
       In (o, ty) (Proofs.base_inst_model_sound_lookup.col_objs XA))).
  { intros x y Hxy. split; intros ob ty Ho;
      unfold Proofs.base_inst_model_sound_lookup.col_objs;
      apply in_flat_map; exists (Build_col_eq [] x y); split; try exact Hxy;
      cbn [ceq_lhs ceq_rhs]; apply in_or_app; [left|right]; exact Ho. }
  destruct (Hobs u w Hin) as [Hou How].
  destruct (sort_back_col V Ty Sym Fk1 Att1 En1 En2 Sk Att2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En1_eq_dec Sk_eq_dec Att2_eq_dec
    Obj_eq_dec XA (Spec.pi_inst.pi_dec_collage P js) Hsig Hsk u s Hou Hl)
    as [s1 [E1 Hu]].
  destruct (sort_back_col V Ty Sym Fk1 Att1 En1 En2 Sk Att2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec En1_eq_dec Sk_eq_dec Att2_eq_dec
    Obj_eq_dec XA (Spec.pi_inst.pi_dec_collage P js) Hsig Hsk w s How Hr)
    as [s2 [E2 Hw]].
  assert (E12 : s1 = s2) by (apply (srt_up_inj (En := En1)); congruence).
  subst s2.
  destruct s1 as [ty|[]].
  cbn in E1. subst s.
  unfold rsh_holds.
  exists (inr u), (inr w). split; [|split].
  - refine (ev_up V Ty Sym Fk1 Att1 En1 En2 Sk Att2 Obj (Spec.delta_inst.delta_row En1)
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec En1_eq_dec
      _ _ _ _ _ _ _ rho (fun y => eq_refl) u (inl ty) Hl).
  - refine (ev_up V Ty Sym Fk1 Att1 En1 En2 Sk Att2 Obj (Spec.delta_inst.delta_row En1)
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec En1_eq_dec
      _ _ _ _ _ _ _ rho' (fun y => eq_refl) w (inl ty) Hr).
  - refine (conj Hu (conj Hw _)).
    eapply Spec.base_decide_sound.pv_ax with (s := inl ty).
    + change (In ([], u, w) (map col_eq_to_kb (col_eqs XA))).
      apply in_map_iff. exists (Build_col_eq [] u w). split; [reflexivity|exact Hin].
    + intros x s0 H. destruct H.
    + exact Hu.
    + exact Hw.
Qed.

Print Assumptions rdec_sh_m_talg_proof.
