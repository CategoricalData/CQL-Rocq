(* Short paths for piece pi-fk-path-comp (Spec/pi_fk_path_comp.v):
   the want part (conjuncts 7-8) of the statement for ks = [] and
   ks = [k]. Required by Proofs/pi_fk_path_comp.v (next to
   pi_fk_path_comp_want.v), which uses pfs_want_nil and pfs_want_one in
   pfc_main_of_long.
     - pfc_ask_sorted_eq_with and pfc_want_one: moved here from
       pi_fk_path_comp.v, unchanged, so that this
       file need not Require that one.
     - pfs_want_nil (ks = []): every free null x'.att of P has
       pfc_path_row P P [] x' = Some x' (ytab_nf_repr), so the wanted
       value is alpha's own image v; pu_eqI v v by pv_refl, the sort of
       v from pi_img_sorted.
     - pfs_want_one (ks = [k]): pfc_want_one gives the decider's
       d_equal; pi_img_sorted at beta (null x'.att of P') and at alpha
       (null x.att of P) give both one sort inl ty (delta_null_types (3):
       both nulls get the type of att in T, and x, x' lie at the same
       entity by pfw_path_row); then pfc_ask_sorted_eq_with.
   Does NOT Require Proofs.pi_fk_path_comp. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.base_talg Spec.pi_repr Spec.base_saturate_correct Spec.pi_universal
  Spec.base_decide_sound Spec.base_instance Spec.base_collage Spec.base_transform
  Spec.base_term_type Spec.pi_parts_by_prep Spec.delta_null_types Spec.pi_img_sorted
  Spec.ytab_nf_compose.
From CqlCoq Require Proofs.pi_fk_path_comp_want Proofs.pi_img_sorted Proofs.delta_null_types
  Proofs.ytab_nf_compose Proofs.declare_monotone.
From CqlCoq Require Import Proofs.pi_parts_by_prep Proofs.pi_fk_target_sound.
Set Warnings "-register-all".

Lemma pfs_omap_Forall2 {A B : Type} (f : A -> option B) (l : list A) (bs : list B) :
  pfc_omap f l = Some bs -> Forall2 (fun a b => f a = Some b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H; simpl in H.
  - inversion H; constructor.
  - destruct (f a) as [b|] eqn:Ef; [|discriminate].
    destruct (pfc_omap f l) as [bs'|] eqn:Eo; [|discriminate].
    inversion H; subst. constructor; auto.
Qed.

(* A right decider built on I's collage with js declared answers
   d_equal to w = v, and w and v have one sort in the judgment theory
   pu_th_with IP js [w; v] (the accepted values of w, v declared too):
   then pu_eq_with IP js w v. Unlike pi_decider_to_eq_with this asks
   for the sorts in the theory the judgment is read in, which is where
   check_sort_to_sort_of / sort_with_check_agree put them. *)
Lemma pfc_ask_sorted_eq_with {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (w v : term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En) :
  Spec.pi_universal.pu_decider_right java_tys obj_test Vd Tyd Symd Fkd Attd Gend Skd
    Objd End d ->
  Spec.base_decide.ask (d fuel (Spec.pi_inst.pi_dec_collage IP js)) [] w v
    = Spec.base_decide.d_equal ->
  Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (Spec.pi_universal.pu_th_with java_tys obj_test Tyd IP js [w; v]) [] w = Some s ->
  Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
    (Spec.pi_universal.pu_th_with java_tys obj_test Tyd IP js [w; v]) [] v = Some s ->
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend Skd Objd End
    IP js w v.
Proof.
  intros R A Sw Sv.
  destruct (d fuel (Spec.pi_inst.pi_dec_collage IP js)) as [q|why] eqn:Eb;
    [|discriminate A].
  simpl in A.
  assert (Hacc : forall p, In p (Spec.pi_universal.pu_term_values java_tys obj_test Tyd
                   (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                      (Spec.base_collage.inst_collage IP))) [w; v]) ->
            Spec.pi_universal.pu_obj_accepted java_tys obj_test Tyd
              (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                 (Spec.pi_inst.pi_dec_collage IP js))) p = true).
  { intros p Hp. unfold Spec.pi_universal.pu_term_values in Hp.
    apply filter_In in Hp. destruct Hp as [_ Hp].
    rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof. exact Hp. }
  pose proof (R fuel _ q _ Eb Hacc) as H.
  rewrite Proofs.declare_monotone.declare_monotone_compose_proof in H.
  unfold Spec.pi_universal.pu_eq_with.
  unfold Spec.pi_universal.pu_th_with in Sw, Sv |- *.
  refine (proj1 (H [] w v _) A).
  split; [intros x0 s0 Hin; destruct Hin|].
  exists s. split; assumption.
Qed.


Section Short.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation DIR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI).
Local Abbreviation DYR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY).
Local Abbreviation EQI w v := (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
Local Abbreviation IMG a g := (Spec.base_transform.tf_sk_img
    (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf a) g).

(* One foreign key (ks = [k]): the wanted values exist, and for each the
   decider of pi_inst says beta's value equals it. What is left for the
   pu_eqI conjunct on such a path is question_ok of (w, v) in
   pde_dec_theory IP (po_declared o) (then pi_decider_to_eqI_proof). *)
Lemma pfc_want_one IT t j (P : PART) (alpha : ELEM) l k t' j1 (P' : PART) (beta : ELEM) :
  Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
    = Spec.base_saturate.run_ok IT ->
  PI = Spec.pi_inst.pi_ok o ->
  LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
    (t, j) (Spec.pi_inst.po_fks o) = Some l ->
  Spec.base_saturate.key_lookup Fk2_eq_dec k l = Some (t', j1) ->
  LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j1 = Some beta ->
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' [k] alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf beta) g = Some w
         /\ Spec.base_decide.ask
              (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
              [] w v = Spec.base_decide.d_equal.
Proof.
  intros HIT Hpi HP Ha Hl Hk HP' Hb.
  destruct (pi_fk_target_sound_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o t j P alpha l k t' j1
              HIT Hpi HP Ha Hl Hk) as (_ & P0 & beta0 & HP0 & Hb0 & _ & HB & _).
  rewrite HP' in HP0. injection HP0 as <-. rewrite Hb in Hb0. injection Hb0 as <-.
  cbv zeta in HB.
  assert (Hrow : forall x' xx,
            Spec.pi_inst.pi_fk_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Fk2_eq_dec P P' k x' = Spec.pi_inst.pi_ok xx ->
            pfc_path_row Fk2_eq_dec P P' [k] x' = Some xx).
  { intros x' xx H. unfold Spec.pi_inst.pi_fk_row in H. unfold pfc_path_row.
    destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') x');
      [|discriminate H].
    cbn [pfc_shift fold_right].
    destruct (Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                (Spec.pi_inst.pp_ytab P) _); [|discriminate H].
    injection H as ->. reflexivity. }
  destruct (Proofs.pi_fk_path_comp_want.pfw_omap_some
     (fun g : Spec.base_talg.talg_gen Empty_set Att2 =>
        match g with
        | inl e => Empty_set_rect (fun _ => option _) e
        | inr (x', att) =>
            match pfc_path_row Fk2_eq_dec P P' [k] x' with
            | None => None
            | Some x =>
                match Spec.base_transform.tf_sk_img
                        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                        (Spec.pi_inst.pe_tf alpha) (inr (x, att)) with
                | None => None
                | Some v => Some (g, v)
                end
            end
        end)
     (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj (Spec.pi_inst.pp_plan P')))
    as (want & Hw).
  { intros [e|[x' att]] Hin; [destruct e|].
    destruct (HB x' att Hin) as (xx & v & w & Hr & Hv & _ & _).
    rewrite (Hrow _ _ Hr), Hv. eexists. reflexivity. }
  exists want. split; [exact Hw|].
  intros g v Hgv.
  apply pfs_omap_Forall2 in Hw.
  destruct (forall2_in_r _ _ _ Hw _ Hgv) as ([e|[x' att]] & Hin & Hf); [destruct e|].
  destruct (HB x' att Hin) as (xx & v0 & w & Hr & Hv & Hw' & Hask).
  rewrite (Hrow _ _ Hr), Hv in Hf. injection Hf as <- <-.
  exists w. split; [exact Hw'|exact Hask].
Qed.


(* The part of entity t is pi_prep's answer at t. *)
Lemma pfs_prep t (P : PART) :
  PI = Spec.pi_inst.pi_ok o -> LKP t = Some P ->
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
  = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_ytab P,
                        (Spec.pi_inst.pp_delta P, Spec.pi_inst.pp_plan P)).
Proof.
  intros Hpi HP.
  apply pft_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & Hin). injection Hq as Hen Hq. subst q.
  destruct (pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (forall2_in_r _ _ _ Hfix P Hin) as (t0 & _ & Ht0 & Hprep).
  rewrite <- Ht0 in Hprep. rewrite Hen in Hprep. exact Hprep.
Qed.

(* A null x.att of P's Delta_M(y(t)), x a row of y(t) at en and
   att: en -> ty in T, is listed with type ty. *)
Lemma pfs_typed t (P : PART) en x att ty :
  PI = Spec.pi_inst.pi_ok o -> LKP t = Some P ->
  In en (Spec.base_schema.sch_ens TS) ->
  In x (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) en) ->
  In (att, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec (Spec.base_schema.sch_atts TS)) ->
  In (inr (x, att), ty)
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
Proof.
  intros Hpi HP Hen Hx Hatt.
  destruct (Proofs.delta_null_types.delta_null_types_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
              _ _ _ (pfs_prep t P Hpi HP)) as (_ & _ & H3 & _).
  assert (Ha : In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec TS en)).
  { unfold Spec.base_talg.atts_from. apply in_map_iff. exists (att, (en, ty)).
    split; [reflexivity|]. apply filter_In. split; [exact Hatt|]. cbn [fst snd].
    destruct (En2_eq_dec en en); [reflexivity|contradiction]. }
  destruct (H3 en x att ty Hen Hx Ha) as [(l1 & l2 & E & _) _].
  rewrite E. apply in_or_app. right. left. reflexivity.
Qed.

(* pi_img_sorted for such a null. *)
Lemma pfs_img t (P : PART) (a : ELEM) en x att ty :
  PI = Spec.pi_inst.pi_ok o -> DIR ->
  Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
  LKP t = Some P -> In a (Spec.pi_inst.pp_elems P) ->
  In en (Spec.base_schema.sch_ens TS) ->
  In x (Spec.base_saturate.sat_en En2_eq_dec (Spec.pi_inst.pp_ytab P) en) ->
  In (att, (en, ty)) (Spec.base_saturate.first_keys Att2_eq_dec (Spec.base_schema.sch_atts TS)) ->
  exists w, IMG a (inr (x, att)) = Some w
    /\ forall us, Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
         (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP
            (Spec.pi_inst.po_declared o) us) [] w = Some (inl ty).
Proof.
  intros Hpi HdI Hsch HP Ha Hen Hx Hatt.
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t P Hpi HP) as (HPin & _ & _).
  exact (Proofs.pi_img_sorted.pi_img_sorted_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
           Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec dI dY fuel size M IP o P a (inr (x, att)) ty HdI Hsch Hpi HPin Ha
           (pfs_typed t P en x att ty Hpi HP Hen Hx Hatt)).
Qed.

(* ks = []: the wanted value of each free null of P is alpha's own. *)
Lemma pfs_want_nil t (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> DIR -> DYR ->
  Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P [] alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w, IMG alpha g = Some w /\ EQI w v.
Proof.
  intros Hpi HdI HdY Hsch HP Ha.
  destruct (Proofs.pi_fk_path_comp_want.pfc_want_exists V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P alpha [] t P
              Hpi HdY HP Ha HP eq_refl) as (want & Hw).
  exists want. split; [exact Hw|]. intros g v Hin.
  destruct (Proofs.pi_fk_path_comp_want.pfc_want_entry V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Fk2_eq_dec Att2_eq_dec P P [] alpha want g v Hw Hin)
    as (x' & att & x & -> & Hfree & Hrow & Hv).
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t P Hpi HP) as (_ & HT & N1 & _).
  destruct (N1 x' att (Proofs.pi_fk_path_comp_want.pfw_free_in _ _ Hfree))
    as (en & ty & Hen & Hx' & Hatt).
  destruct (Proofs.ytab_nf_compose.ytab_nf_repr_proof V Ty En2 Sym Fk2 Att2 unit Empty_set
              Obj En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel TS tt t
              (Spec.pi_inst.pp_ytab P) en x' HT Hx') as (r & Hr & Hnf).
  unfold pfc_path_row in Hrow. rewrite Hr in Hrow. cbn [pfc_shift fold_right] in Hrow.
  rewrite Hnf in Hrow. injection Hrow as <-.
  exists v. split; [exact Hv|].
  destruct (pfs_img t P alpha en x' att ty Hpi HdI Hsch HP Ha Hen Hx' Hatt) as (v0 & Hv0 & Hs).
  rewrite Hv in Hv0. injection Hv0 as <-.
  unfold Spec.pi_universal.pu_eqI, Spec.pi_universal.pu_eq_with.
  apply Spec.base_decide_sound.pv_refl with (s := inl ty).
  - intros x0 s0 Hin0. destruct Hin0.
  - exact (Hs [v; v]).
Qed.

(* ks = [k]: beta's value at each free null of P' is pu_eqI-equal to
   alpha's value at the null y(k) sends it to. *)
Lemma pfs_want_one t j (P : PART) (alpha : ELEM) l k t' j1 (P' : PART) (beta : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> DIR -> DYR ->
  Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
  LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
    (t, j) (Spec.pi_inst.po_fks o) = Some l ->
  Spec.base_saturate.key_lookup Fk2_eq_dec k l = Some (t', j1) ->
  LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j1 = Some beta ->
  pfc_path_end En2_eq_dec Fk2_eq_dec TS t [k] = Some t' ->
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' [k] alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w, IMG beta g = Some w /\ EQI w v.
Proof.
  intros Hpi HdI HdY Hsch HP Ha Hl Hk HP' Hb Hend.
  assert (Hsat : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                   Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { unfold Spec.pi_inst.pi_inst in Hpi.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
      as [IT|w]; [exists IT; reflexivity | discriminate Hpi]. }
  destruct Hsat as (IT & HIT).
  destruct (pfc_want_one IT t j P alpha l k t' j1 P' beta HIT Hpi HP Ha Hl Hk HP' Hb)
    as (want & Hw & HA).
  exists want. split; [exact Hw|]. intros g v Hin.
  destruct (HA g v Hin) as (w & Hw' & Hask).
  exists w. split; [exact Hw'|].
  destruct (Proofs.pi_fk_path_comp_want.pfc_want_entry V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Fk2_eq_dec Att2_eq_dec P P' [k] alpha want g v Hw Hin)
    as (x' & att & x & -> & Hfree & Hrow & Hv).
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t P Hpi HP) as (_ & HT & _).
  destruct (Proofs.pi_fk_path_comp_want.pfw_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dI dY fuel size M IP o t' P' Hpi HP') as (_ & HT' & N1' & _).
  destruct (N1' x' att (Proofs.pi_fk_path_comp_want.pfw_free_in _ _ Hfree))
    as (en & ty & Hen & Hx' & Hatt).
  destruct (Proofs.pi_fk_path_comp_want.pfw_path_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Obj_eq_dec dY fuel M P P' t t' [k] x' en
              (Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
                 java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                 Att2_eq_dec Obj_eq_dec dY fuel HdY)
              HT HT' Hend Hx') as (x0 & Hrow0 & Hx).
  rewrite Hrow in Hrow0. injection Hrow0 as <-.
  apply nth_error_In in Ha. apply nth_error_In in Hb.
  destruct (pfs_img t' P' beta en x' att ty Hpi HdI Hsch HP' Hb Hen Hx' Hatt)
    as (w0 & Hw0 & Sw).
  rewrite Hw' in Hw0. injection Hw0 as <-.
  destruct (pfs_img t P alpha en x att ty Hpi HdI Hsch HP Ha Hen Hx Hatt)
    as (v0 & Hv0 & Sv).
  rewrite Hv in Hv0. injection Hv0 as <-.
  exact (pfc_ask_sorted_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI fuel IP
           (Spec.pi_inst.po_declared o) w v (inl ty) HdI Hask (Sw [w; v]) (Sv [w; v])).
Qed.

End Short.

Print Assumptions pfs_want_nil.
Print Assumptions pfs_want_one.
