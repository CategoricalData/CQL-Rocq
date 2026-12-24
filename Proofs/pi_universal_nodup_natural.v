(* Piece pi-universal-nodup: naturality in J (pun_natural_J).
   Pieces proved here, all with Qed, closed under the global context:
     - pnn_kl_assoc: key_lookup and assoc_lookup agree.
     - pnn_precomp_ok: h o k (pu_precomp) is found when every image
       under k of a generator of J' evaluates under h to a row, and
       every image of a labelled null of J' to a term; the result is
       described entry by entry (pnn_gen_rel / pnn_sk_rel).
     - pnn_precomp_gen / pnn_precomp_sk: the lookups of h o k.
     - pnn_transport: eval_{h o k} t = eval_h (k t) for t on J''s
       generators and labelled nulls.
     - pnn_hk_valid: h o k is found and pun_hom_valid at J', from
       k's validity plus four named facts (HTrow, HTtm, HEQ, HON).
     - pnn_heq: HEQ at eqv = pu_eq_with JP [], from pun_eval_sound.
   Open: HTrow / HTtm (typed evaluation soundness, with the I-sort read
   as pic_sort), HON (from inst_wf KP), claim (1) at J', and the two
   agreement conditions with Delta_M(k). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_universal_nodup
  Spec.base_transform Spec.base_instance Spec.base_saturate
  Spec.base_term_type Proofs.base_term_type Proofs.pi_universal
  Proofs.pi_universal_nodup_evalsound Spec.pi_fk_sound.
Set Warnings "-register-all".

Lemma pnn_kl_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Section Natural.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
    Obj : Type}.

  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.

  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presK :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation TFK :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ tmI).
  Local Abbreviation homK := (Spec.pi_universal.pu_hom En2 GenK SkK tmI).
  Local Abbreviation run A :=
    (Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A).
  Local Abbreviation evalJ :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
  Local Abbreviation precomp :=
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec
       GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec).

  Lemma pnn_map_ok' {A B : Type} (F : A -> run B) (l : list A) :
    (forall a, In a l -> exists b, F a = Spec.pi_universal.pu_ok b) ->
    exists bs, Spec.pi_universal.pu_map F l = Spec.pi_universal.pu_ok bs.
  Proof.
    induction l as [|a l IH]; intro H.
    - exists []. reflexivity.
    - destruct (H a (or_introl eq_refl)) as (b & Hb).
      destruct IH as (bs & Hbs); [intros a' Ha'; exact (H a' (or_intror Ha'))|].
      exists (b :: bs). cbn [Spec.pi_universal.pu_map].
      rewrite Hb. cbn [Spec.pi_universal.pu_bind]. rewrite Hbs. reflexivity.
  Qed.

  (* A key that occurs in a list has a first entry. *)
  Lemma pnn_in_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (l : list (K * X)) k v :
    In (k, v) l -> exists v', Spec.base_term_type.maps_to l k v'.
  Proof.
    intro Hin.
    destruct (Proofs.base_term_type.has_key_lookup dec l k (ex_intro _ v Hin))
      as (v' & E).
    exists v'. exact (Proofs.base_term_type.lk_some dec l k v' E).
  Qed.

  Definition pnn_gen_rel (o : out) (h : hom) (k : TFK)
      (p : GenK * En2) (q : GenK * (En2 * nat)) : Prop :=
    fst q = fst p /\
    exists u, Spec.base_transform.tf_gen_img GenK_eq_dec k (fst p) = Some u /\
      evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (snd q)).

  Definition pnn_sk_rel (o : out) (h : hom) (k : TFK)
      (p : SkK * Ty) (q : SkK * tmI) : Prop :=
    fst q = fst p /\
    exists u, Spec.base_transform.tf_sk_img SkK_eq_dec k (fst p) = Some u /\
      evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (snd q)).

  (* h o k is found, when the images under k evaluate under h to values
     of the right kind. *)
  Lemma pnn_precomp_ok (o : out) (KP : presK) (h : hom) (k : TFK) :
    (forall g en,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en ->
       exists u r,
         Spec.base_transform.tf_gen_img GenK_eq_dec k g = Some u /\
         evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r)) ->
    (forall s ty,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty ->
       exists u w,
         Spec.base_transform.tf_sk_img SkK_eq_dec k s = Some u /\
         evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w)) ->
    exists hk : homK,
      precomp o KP h k = Spec.pi_universal.pu_ok hk /\
      Forall2 (pnn_gen_rel o h k) (Spec.base_instance.inst_gens KP)
        (Spec.pi_universal.ph_gens hk) /\
      Forall2 (pnn_sk_rel o h k) (Spec.base_instance.inst_sks KP)
        (Spec.pi_universal.ph_sks hk).
  Proof.
    intros Hg Hs.
    set (FG := fun p : GenK * En2 =>
         match Spec.base_transform.tf_gen_img GenK_eq_dec k (fst p) with
         | None => Spec.pi_universal.pu_fail Spec.pi_universal.pus_k_no_gen_img
         | Some u =>
             match evalJ o h u with
             | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
             | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm _) =>
                 Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_row u)
             | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r) =>
                 Spec.pi_universal.pu_ok (fst p, r)
             end
         end : run (GenK * (En2 * nat))).
    set (FS := fun p : SkK * Ty =>
         match Spec.base_transform.tf_sk_img SkK_eq_dec k (fst p) with
         | None => Spec.pi_universal.pu_fail Spec.pi_universal.pus_k_no_sk_img
         | Some u =>
             match evalJ o h u with
             | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
             | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) =>
                 Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value u)
             | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm v) =>
                 Spec.pi_universal.pu_ok (fst p, v)
             end
         end : run (SkK * tmI)).
    destruct (pnn_map_ok' FG (Spec.base_instance.inst_gens KP)) as (gens & Eg).
    { intros [g e] Hin.
      destruct (pnn_in_maps GenK_eq_dec _ g e Hin) as (e' & Hm).
      destruct (Hg g e' Hm) as (u & r & Hu & Hr).
      exists (g, r). unfold FG. cbn [fst]. rewrite Hu, Hr. reflexivity. }
    destruct (pnn_map_ok' FS (Spec.base_instance.inst_sks KP)) as (sks & Es).
    { intros [s ty] Hin.
      destruct (pnn_in_maps SkK_eq_dec _ s ty Hin) as (ty' & Hm).
      destruct (Hs s ty' Hm) as (u & w & Hu & Hw).
      exists (s, w). unfold FS. cbn [fst]. rewrite Hu, Hw. reflexivity. }
    exists (Spec.pi_universal.mk_pu_hom gens sks).
    split.
    { unfold Spec.pi_universal.pu_precomp. fold FG. fold FS.
      rewrite Eg. cbn [Spec.pi_universal.pu_bind]. rewrite Es. reflexivity. }
    cbn [Spec.pi_universal.ph_gens Spec.pi_universal.ph_sks].
    split.
    - apply Proofs.pi_universal.pu_map_ok_forall2 in Eg.
      refine (Forall2_impl _ _ Eg). intros [g e] [g' r] H. unfold FG in H. cbn [fst snd] in H |- *.
      unfold pnn_gen_rel. cbn [fst snd].
      destruct (Spec.base_transform.tf_gen_img GenK_eq_dec k g) as [u|]; [|discriminate H].
      destruct (evalJ o h u) as [[r0|t0]|w] eqn:E; try discriminate H.
      injection H as <- <-. split; [reflexivity|]. exists u. split; [reflexivity|exact E].
    - apply Proofs.pi_universal.pu_map_ok_forall2 in Es.
      refine (Forall2_impl _ _ Es). intros [s ty] [s' v] H. unfold FS in H. cbn [fst snd] in H |- *.
      unfold pnn_sk_rel. cbn [fst snd].
      destruct (Spec.base_transform.tf_sk_img SkK_eq_dec k s) as [u|]; [|discriminate H].
      destruct (evalJ o h u) as [[r0|t0]|w] eqn:E; try discriminate H.
      injection H as <- <-. split; [reflexivity|]. exists u. split; [reflexivity|exact E].
  Qed.

  (* The lookups of h o k, from its description. *)
  Lemma pnn_precomp_gen (o : out) (KP : presK) (h : hom) (k : TFK) (hk : homK) g en :
    Forall2 (pnn_gen_rel o h k) (Spec.base_instance.inst_gens KP)
      (Spec.pi_universal.ph_gens hk) ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en ->
    exists r u,
      Spec.base_saturate.key_lookup GenK_eq_dec g (Spec.pi_universal.ph_gens hk) = Some r /\
      Spec.base_transform.tf_gen_img GenK_eq_dec k g = Some u /\
      evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r).
  Proof.
    intros HF Hm.
    destruct (Proofs.pi_universal.assoc_lookup_forall2_maps_to GenK_eq_dec
                (fun p r => exists u,
                   Spec.base_transform.tf_gen_img GenK_eq_dec k (fst p) = Some u /\
                   evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r))
                _ _ g en HF Hm) as (r & Hl & u & Hu & He).
    exists r, u. rewrite pnn_kl_assoc. split; [exact Hl|]. split; [exact Hu|exact He].
  Qed.

  Lemma pnn_precomp_sk (o : out) (KP : presK) (h : hom) (k : TFK) (hk : homK) s ty :
    Forall2 (pnn_sk_rel o h k) (Spec.base_instance.inst_sks KP)
      (Spec.pi_universal.ph_sks hk) ->
    Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty ->
    exists w u,
      Spec.base_saturate.key_lookup SkK_eq_dec s (Spec.pi_universal.ph_sks hk) = Some w /\
      Spec.base_transform.tf_sk_img SkK_eq_dec k s = Some u /\
      evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w).
  Proof.
    intros HF Hm.
    destruct (Proofs.pi_universal.assoc_lookup_forall2_maps_to SkK_eq_dec
                (fun p w => exists u,
                   Spec.base_transform.tf_sk_img SkK_eq_dec k (fst p) = Some u /\
                   evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w))
                _ _ s ty HF Hm) as (w & Hl & u & Hu & He).
    exists w, u. rewrite pnn_kl_assoc. split; [exact Hl|]. split; [exact Hu|exact He].
  Qed.

  Local Abbreviation evalK :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec).
  Local Abbreviation tmK := (term V Ty Sym Fk2 Att2 GenK SkK Obj).

  (* Evaluation of a term t of J' under h o k is evaluation of its image
     k(t) under h, when every generator and labelled null of t is one of
     J'. *)
  Lemma pnn_transport (o : out) (KP : presK) (h : hom) (k : TFK) (hk : homK) :
    Forall2 (pnn_gen_rel o h k) (Spec.base_instance.inst_gens KP)
      (Spec.pi_universal.ph_gens hk) ->
    Forall2 (pnn_sk_rel o h k) (Spec.base_instance.inst_sks KP)
      (Spec.pi_universal.ph_sks hk) ->
    forall t : tmK,
      Proofs.pi_universal.pu_tm_on
        (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en)
        (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty)
        t ->
      forall t' a,
        Spec.base_transform.tf_apply GenK_eq_dec SkK_eq_dec k t = inl t' ->
        evalJ o h t' = Spec.pi_universal.pu_ok a ->
        evalK o hk t = Spec.pi_universal.pu_ok a.
  Proof.
    intros HG HS t.
    induction t as [x|f args IH|att u IH|fk u IH|g|s|c ty]
      using Proofs.pi_universal.pu_term_ind;
      intros Hon t' a Ht He; cbn [Proofs.pi_universal.pu_tm_on] in Hon;
      cbn [Spec.base_transform.tf_apply] in Ht.
    - injection Ht as <-. cbn in He. discriminate He.
    - match type of Ht with
      | match ?G with _ => _ end = _ => destruct G as [ys|e] eqn:EX; [|discriminate Ht]
      end.
      injection Ht as <-. cbn [Spec.pi_universal.pu_eval] in He.
      match type of He with
      | match ?G with _ => _ end = _ => destruct G as [vs|w] eqn:EY; [|discriminate He]
      end.
      injection He as <-. cbn [Spec.pi_universal.pu_eval].
      match goal with
      | |- match ?G with _ => _ end = _ =>
          enough (EK : G = Spec.pi_universal.pu_ok vs) by (rewrite EK; reflexivity)
      end.
      induction IH as [|u l Hu Hl IHl] in ys, vs, EX, EY, Hon |- *.
      + cbn in EX. injection EX as <-. cbn in EY. injection EY as <-. reflexivity.
      + destruct Hon as [Hon0 Hon1].
        cbn in EX.
        destruct (Spec.base_transform.tf_apply GenK_eq_dec SkK_eq_dec k u) as [y|e] eqn:Ey;
          [|discriminate EX].
        match type of EX with
        | match ?G with _ => _ end = _ => destruct G as [ys'|e] eqn:EX'; [|discriminate EX]
        end.
        injection EX as <-. cbn in EY.
        destruct (evalJ o h y) as [[r|w]|w] eqn:Ev; try discriminate EY.
        match type of EY with
        | match ?G with _ => _ end = _ => destruct G as [vs'|w'] eqn:EY'; [|discriminate EY]
        end.
        injection EY as <-. cbn.
        rewrite (Hu Hon0 y (Spec.pi_universal.pv_tm w) eq_refl Ev).
        erewrite IHl; [reflexivity|try reflexivity; eassumption ..].
    - match type of Ht with
      | match ?G with _ => _ end = _ => destruct G as [b|e] eqn:EB; [|discriminate Ht]
      end.
      injection Ht as <-. cbn [Spec.pi_universal.pu_eval] in He |- *.
      destruct (evalJ o h b) as [v|w] eqn:Ev; [|discriminate He].
      rewrite (IH Hon b v eq_refl Ev). destruct v as [r|w']; [|discriminate He]; repeat (match type of He with match ?X with _ => _ end = _ => destruct X end); try discriminate He; injection He as <-; reflexivity.
    - match type of Ht with
      | match ?G with _ => _ end = _ => destruct G as [b|e] eqn:EB; [|discriminate Ht]
      end.
      injection Ht as <-. cbn [Spec.pi_universal.pu_eval] in He |- *.
      destruct (evalJ o h b) as [v|w] eqn:Ev; [|discriminate He].
      rewrite (IH Hon b v eq_refl Ev). destruct v as [r|w']; [|discriminate He]; repeat (match type of He with match ?X with _ => _ end = _ => destruct X end); try discriminate He; injection He as <-; reflexivity.
    - destruct Hon as (en & Hm).
      destruct (pnn_precomp_gen o KP h k hk g en HG Hm) as (r & u & Hl & Hu & Hr).
      rewrite Hu in Ht. injection Ht as <-. rewrite Hr in He. injection He as <-.
      cbn [Spec.pi_universal.pu_eval]. rewrite Hl. reflexivity.
    - destruct Hon as (ty & Hm).
      destruct (pnn_precomp_sk o KP h k hk s ty HS Hm) as (w & u & Hl & Hu & Hw).
      rewrite Hu in Ht. injection Ht as <-. rewrite Hw in He. injection He as <-.
      cbn [Spec.pi_universal.pu_eval]. rewrite Hl. reflexivity.
    - injection Ht as <-. cbn in He |- *. injection He as <-. reflexivity.
  Qed.

End Natural.

(* ------------------------------------------------------------------ *)
(* h o k is found and is a transform J' -> Pi_M(I), from four named    *)
(* facts about h and k (see the hand-back note for which are open).    *)
(* ------------------------------------------------------------------ *)

Section Valid.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
    Obj Cls : Type}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presK :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation TFK :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ tmI).
  Local Abbreviation homK := (Spec.pi_universal.pu_hom En2 GenK SkK tmI).
  Local Abbreviation evalJ :=
    (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
  Local Abbreviation precomp :=
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec
       GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec).
  Local Abbreviation sortI :=
    (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       En1_eq_dec).
  Local Abbreviation valSame :=
    (Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation PGK KP :=
    (fun g => exists en, Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en).
  Local Abbreviation PSK KP :=
    (fun s => exists ty, Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s ty).

  (* srt / eqv are the judgments of J in which k is valid (in the
     statement: pu_sort_with JP [] and pu_eq_with JP []).
     HTrow / HTtm: typed evaluation soundness of h at J.
     HEQ: untyped evaluation soundness of h at J (pun_eval_sound).
     HON: the equations of J' mention only generators and labelled
     nulls of J'. *)
  Theorem pnn_hk_valid (IP : presI) (o : out) (JP : presJ) (KP : presK)
      (h : hom) (k : TFK)
      (srt : tmJ -> option (Ty + En2)) (eqv : tmJ -> tmJ -> Prop) :
    Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec srt eqv KP JP k ->
    (forall u en, srt u = Some (inr en) ->
       exists j alpha, evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (en, j))
         /\ Spec.pi_universal.pu_row En2_eq_dec o (en, j) = Some alpha) ->
    (forall u ty, srt u = Some (inl ty) ->
       exists w, evalJ o h u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w)
         /\ sortI IP w = Some (inl ty)) ->
    (forall l r, eqv l r ->
       exists a b, evalJ o h l = Spec.pi_universal.pu_ok a
         /\ evalJ o h r = Spec.pi_universal.pu_ok b /\ valSame IP a b) ->
    (forall e, In e (Spec.base_instance.inst_eqs KP) ->
       Proofs.pi_universal.pu_tm_on (PGK KP) (PSK KP) (Spec.base_instance.ieq_lhs e) /\
       Proofs.pi_universal.pu_tm_on (PGK KP) (PSK KP) (Spec.base_instance.ieq_rhs e)) ->
    exists hk : homK,
      precomp o KP h k = Spec.pi_universal.pu_ok hk /\
      Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec GenK_eq_dec SkK_eq_dec IP o KP hk.
  Proof.
    intros (Hsrc & _ & Hkg & Hks & Hke) HTrow HTtm HEQ HON.
    destruct (pnn_precomp_ok En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                GenK_eq_dec SkK_eq_dec o KP h k) as (hk & Ehk & HG & HS).
    { intros g en Hm. destruct (Hkg g en Hm) as (u & Hu & Hsu).
      destruct (HTrow u en Hsu) as (j & al & Ev & _).
      exists u, (en, j). split; [exact Hu|exact Ev]. }
    { intros s ty Hm. destruct (Hks s ty Hm) as (u & Hu & Hsu).
      destruct (HTtm u ty Hsu) as (w & Ev & _).
      exists u, w. split; [exact Hu|exact Ev]. }
    exists hk. split; [exact Ehk|].
    split; [|split].
    - intros g en Hm.
      destruct (pnn_precomp_gen En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  GenK_eq_dec o KP h k hk g en HG Hm) as (r & u & Hl & Hu & Hr).
      destruct (Hkg g en Hm) as (u' & Hu' & Hsu).
      rewrite Hu in Hu'. injection Hu' as <-.
      destruct (HTrow u en Hsu) as (j & al & Ev & Hrow).
      rewrite Hr in Ev. injection Ev as ->.
      exists j, al. split; [exact Hl|exact Hrow].
    - intros s ty Hm.
      destruct (pnn_precomp_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  SkK_eq_dec o KP h k hk s ty HS Hm) as (w & u & Hl & Hu & Hw).
      destruct (Hks s ty Hm) as (u' & Hu' & Hsu).
      rewrite Hu in Hu'. injection Hu' as <-.
      destruct (HTtm u ty Hsu) as (w' & Ev & Hsw).
      rewrite Hw in Ev. injection Ev as ->.
      exists w'. split; [exact Hl|exact Hsw].
    - intros e He.
      assert (He' : In e (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src k)))
        by (rewrite Hsrc; exact He).
      destruct (Hke e He') as (l & r & (El & Er) & Hlr).
      destruct (HEQ l r Hlr) as (a & b & Ea & Eb & Hab).
      destruct (HON e He) as (Hl & Hr).
      exists a, b.
      split; [exact (pnn_transport En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                       GenK_eq_dec SkK_eq_dec o KP h k hk HG HS _ Hl l a El Ea)|].
      split; [exact (pnn_transport En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                       GenK_eq_dec SkK_eq_dec o KP h k hk HG HS _ Hr r b Er Eb)|].
      exact Hab.
  Qed.

  (* HEQ of pnn_hk_valid, at eqv = pu_eq_with JP [], from
     pun_eval_sound (pi_fk_sound is the one open hypothesis there). *)
  Lemma pnn_heq (cls_enum : Cls -> option (list Obj)) (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat) (IP : presI) (o : out) (JP : presJ)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj) (h : hom) :
    Spec.pi_fk_sound.pi_fk_sound ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DO ->
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h ->
    forall l r : tmJ,
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] l r ->
      exists a b, evalJ o h l = Spec.pi_universal.pu_ok a
        /\ evalJ o h r = Spec.pi_universal.pu_ok b /\ valSame IP a b.
  Proof.
    intros Hfk Hset Hsrc Hdst HsJ Hhom l r H.
    exact (Proofs.pi_universal_nodup_evalsound.pun_eval_sound _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h _
             cls_enum fk_var dI dY fuel size M dJ fuelJ JT JA DO
             Hfk Hset Hsrc Hdst HsJ Hhom l r eq_refl H).
  Qed.

End Valid.

Print Assumptions pnn_transport.
Print Assumptions pnn_hk_valid.
Print Assumptions pnn_heq.
