(* Piece sigma-types-commute: sort transfer. An entity-sorted schema
   term on (v: c) becomes, with g for v, an entity term of the same
   entity in the represented instance y(c) = repr_inst S g c. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_talg Spec.sigma_types_iff
  Proofs.base_term Proofs.map_trans_respects_tables.
From CqlCoq Require Proofs.sigma_pw_trans_sort.
Set Warnings "-register-all".

Section SortTransfer.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Variable S : schema V Ty En Sym Fk Att Obj.
  Local Abbreviation ks_fk2 := (@Proofs.sigma_pw_trans_sort.ks_fk V Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ks_gen2 := (@Proofs.sigma_pw_trans_sort.ks_gen V Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Variable l : list (Obj * Ty).
  Variable v : V.
  Variable c : En.
  Variable g : Gen.

  Local Abbreviation syms1 :=
    (kb_syms (col_to_kb (with_vals (sch_col S) l))).
  Local Abbreviation syms2 :=
    (kb_syms (col_to_kb (inst_collage
       (@Build_inst_pres V Ty En Sym Fk Att Gen Sk Obj S [(g, c)] [] [])))).
  Local Abbreviation ks1 :=
    (kb_sort Vd Tyd Symd Fkd Attd empty_set_eq_dec empty_set_eq_dec Objd End syms1).
  Local Abbreviation ks2 :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End syms2).

  Lemma sort_transfer :
    forall (p : term V Ty Sym Fk Att Empty_set Empty_set Obj) e,
      ks1 [(v, inr c)] p = Some (inr e) ->
      ks2 [] (subst1 Vd v (t_gen V Ty Sym Fk Att Gen Sk Obj g)
                (col_sch_lift (Gen := Gen) (Sk := Sk) p)) = Some (inr e).
  Proof.
    apply (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun p => forall e, ks1 [(v, inr c)] p = Some (inr e) ->
         ks2 [] (subst1 Vd v (t_gen V Ty Sym Fk Att Gen Sk Obj g)
                (col_sch_lift (Gen := Gen) (Sk := Sk) p)) = Some (inr e))).
    - intros y e H. cbn in H. revert H.
      destruct (Vd y v) as [->|n]; intro H; [|discriminate].
      injection H as <-. cbn [col_sch_lift subst1].
      destruct (Vd v v) as [_|n]; [|contradiction].
      cbn [kb_sort]. rewrite ks_gen2. cbn.
      destruct (Gend g g) as [_|n]; [reflexivity|contradiction].
    - intros f args _ e H. apply ksort_sym_inv in H. destruct H as [ss [Hk _]].
      rewrite lk_nonobj_wv in Hk by (intros; reflexivity).
      rewrite lk_sym in Hk by reflexivity.
      destruct (assoc_lookup Symd f _) as [[d r]|]; discriminate.
    - intros a q _ e H. apply ksort_att_inv in H. destruct H as [s0 [Hk _]].
      rewrite lk_nonobj_wv in Hk by (intros; reflexivity).
      rewrite lk_att in Hk by reflexivity.
      destruct (assoc_lookup Attd a _) as [[d r]|]; discriminate.
    - intros k q IH e H. apply ksort_fk_inv in H. destruct H as [s1 [Hk Hq]].
      rewrite lk_nonobj_wv in Hk by (intros; reflexivity).
      rewrite lk_fk in Hk by reflexivity.
      destruct (assoc_lookup Fkd k (col_fks (sch_col S))) as [[a b]|] eqn:Ea;
        [|discriminate].
      injection Hk as <- <-.
      cbn [col_sch_lift subst1].
      apply ksort_fk_intro with (s0 := inr a); [|exact (IH a Hq)].
      rewrite ks_fk2. cbn [inst_collage col_fks sch_collage inst_sch].
      cbn [with_vals sch_col col_fks sch_collage] in Ea. rewrite Ea. reflexivity.
    - intros z. destruct z.
    - intros z. destruct z.
    - intros o ty e H. apply ksort_obj_inv in H.
      apply lk_obj_out in H. destruct H as [E _]. discriminate.
  Qed.
End SortTransfer.
