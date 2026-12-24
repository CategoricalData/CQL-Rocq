(* Helper file for sub-step sbc4_theta_hom (piece sigma-by-chase).
   A generic sort transfer along a partial term map back: if every head of
   the source symbol table is matched by a head of the target table with
   the mapped sorts (typeside symbols, attributes through fa, foreign keys
   through fk, external values), and the leaves (variables, generators,
   labelled nulls) carry over, then every sorted source term has a sorted
   image.  Induction on the term (Proofs.base_term.term_induction_proof). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_cong.
From CqlCoq Require Proofs.base_term Proofs.map_trans_respects_tables.

Section HSgen.
  Variables (V Ty Sym Obj E1 Fk1 Att1 G1 S1 E2 Fk2 Att2 G2 S2 : Type).
  Variables (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (E1d : forall x y : E1, {x = y} + {x <> y})
    (Fk1d : forall x y : Fk1, {x = y} + {x <> y})
    (Att1d : forall x y : Att1, {x = y} + {x <> y})
    (G1d : forall x y : G1, {x = y} + {x <> y})
    (S1d : forall x y : S1, {x = y} + {x <> y})
    (E2d : forall x y : E2, {x = y} + {x <> y})
    (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
    (Att2d : forall x y : Att2, {x = y} + {x <> y})
    (G2d : forall x y : G2, {x = y} + {x <> y})
    (S2d : forall x y : S2, {x = y} + {x <> y}).

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 G1 S1 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 G2 S2 Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d G1d S1d Objd E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d G2d S2d Objd E2d).
  Local Abbreviation lk1 :=
    (sym_lookup Ty E1 Sym Fk1 Att1 G1 S1 Obj Tyd Symd Fk1d Att1d G1d S1d Objd).
  Local Abbreviation lk2 :=
    (sym_lookup Ty E2 Sym Fk2 Att2 G2 S2 Obj Tyd Symd Fk2d Att2d G2d S2d Objd).

  Variables (sf : Ty + E1 -> Ty + E2) (fa : Att1 -> Att2) (fk : Fk1 -> Fk2)
    (back : tm1 -> option tm2)
    (syms1 : list (head Ty Sym Fk1 Att1 G1 S1 Obj * (list (Ty + E1) * (Ty + E1))))
    (syms2 : list (head Ty Sym Fk2 Att2 G2 S2 Obj * (list (Ty + E2) * (Ty + E2))))
    (c1 : dp_ctx V Ty E1) (c2 : dp_ctx V Ty E2).

  Hypothesis Hvar : forall x s, ks1 syms1 c1 (@t_var V Ty Sym Fk1 Att1 G1 S1 Obj x) = Some s ->
    exists p, back (@t_var V Ty Sym Fk1 Att1 G1 S1 Obj x) = Some p /\ ks2 syms2 c2 p = Some (sf s).
  Hypothesis Hgen : forall g s, ks1 syms1 c1 (@t_gen V Ty Sym Fk1 Att1 G1 S1 Obj g) = Some s ->
    exists p, back (@t_gen V Ty Sym Fk1 Att1 G1 S1 Obj g) = Some p /\ ks2 syms2 c2 p = Some (sf s).
  Hypothesis Hsk : forall g s, ks1 syms1 c1 (@t_sk V Ty Sym Fk1 Att1 G1 S1 Obj g) = Some s ->
    exists p, back (@t_sk V Ty Sym Fk1 Att1 G1 S1 Obj g) = Some p /\ ks2 syms2 c2 p = Some (sf s).
  Hypothesis Hobj : forall o ty s, ks1 syms1 c1 (@t_obj V Ty Sym Fk1 Att1 G1 S1 Obj o ty) = Some s ->
    exists p, back (@t_obj V Ty Sym Fk1 Att1 G1 S1 Obj o ty) = Some p /\ ks2 syms2 c2 p = Some (sf s).
  Hypothesis Hsym : forall f ss r,
    lk1 (@h_sym Ty Sym Fk1 Att1 G1 S1 Obj f) syms1 = Some (ss, r) ->
    lk2 (@h_sym Ty Sym Fk2 Att2 G2 S2 Obj f) syms2 = Some (map sf ss, sf r).
  Hypothesis Hbsym : forall f args ps, Forall2 (fun a p => back a = Some p) args ps ->
    back (@t_sym V Ty Sym Fk1 Att1 G1 S1 Obj f args) = Some (@t_sym V Ty Sym Fk2 Att2 G2 S2 Obj f ps).
  Hypothesis Hatt : forall a s0 r,
    lk1 (@h_att Ty Sym Fk1 Att1 G1 S1 Obj a) syms1 = Some ([s0], r) ->
    lk2 (@h_att Ty Sym Fk2 Att2 G2 S2 Obj (fa a)) syms2 = Some ([sf s0], sf r).
  Hypothesis Hbatt : forall a u p, back u = Some p ->
    back (@t_att V Ty Sym Fk1 Att1 G1 S1 Obj a u) = Some (@t_att V Ty Sym Fk2 Att2 G2 S2 Obj (fa a) p).
  Hypothesis Hfk : forall k s0 r,
    lk1 (@h_fk Ty Sym Fk1 Att1 G1 S1 Obj k) syms1 = Some ([s0], r) ->
    lk2 (@h_fk Ty Sym Fk2 Att2 G2 S2 Obj (fk k)) syms2 = Some ([sf s0], sf r).
  Hypothesis Hbfk : forall k u p, back u = Some p ->
    back (@t_fk V Ty Sym Fk1 Att1 G1 S1 Obj k u) = Some (@t_fk V Ty Sym Fk2 Att2 G2 S2 Obj (fk k) p).

  Lemma hs_main : forall t s, ks1 syms1 c1 t = Some s ->
    exists p, back t = Some p /\ ks2 syms2 c2 p = Some (sf s).
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 G1 S1 Obj
      (fun t => forall s, ks1 syms1 c1 t = Some s ->
         exists p, back t = Some p /\ ks2 syms2 c2 p = Some (sf s))
      _ _ _ _ _ _ _).
    - exact Hvar.
    - intros f args HF s H.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [H1 H2]].
      assert (Hps : exists ps, Forall2 (fun a p => back a = Some p) args ps /\
        Forall2 (fun a x => ks2 syms2 c2 a = Some x) ps (map sf ss)).
      { clear H H1. revert ss H2.
        induction HF as [|a l Ha Hl IHl]; intros ss0 H2.
        - inversion H2; subst. exists []. split; constructor.
        - destruct ss0 as [|s1 ss1]; [inversion H2|].
          assert (Hh : ks1 syms1 c1 a = Some s1) by (inversion H2; assumption).
          assert (Ht : Forall2 (fun a x => ks1 syms1 c1 a = Some x) l ss1)
            by (inversion H2; assumption).
          destruct (Ha _ Hh) as [p [Ep Sp]].
          destruct (IHl _ Ht) as [ps [Fa Fb]].
          exists (p :: ps). split; constructor; assumption. }
      destruct Hps as [ps [Fa Fb]].
      exists (@t_sym V Ty Sym Fk2 Att2 G2 S2 Obj f ps). split; [exact (Hbsym _ _ _ Fa)|].
      exact (Proofs.map_trans_respects_tables.ksort_sym_intro _ _ _ _ _ _ (Hsym _ _ _ H1) Fb).
    - intros a u IH s H.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s0 [H1 H2]].
      destruct (IH _ H2) as [p [Ep Sp]].
      exists (@t_att V Ty Sym Fk2 Att2 G2 S2 Obj (fa a) p). split; [exact (Hbatt _ _ _ Ep)|].
      exact (Proofs.map_trans_respects_tables.ksort_att_intro _ _ _ _ _ _ (Hatt _ _ _ H1) Sp).
    - intros k u IH s H.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s0 [H1 H2]].
      destruct (IH _ H2) as [p [Ep Sp]].
      exists (@t_fk V Ty Sym Fk2 Att2 G2 S2 Obj (fk k) p). split; [exact (Hbfk _ _ _ Ep)|].
      exact (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ _ _ (Hfk _ _ _ H1) Sp).
    - exact Hgen.
    - exact Hsk.
    - exact Hobj.
  Qed.
End HSgen.
