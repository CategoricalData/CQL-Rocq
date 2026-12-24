(* Step cwf_struct of eval-coeval-chain-wf. *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.rel_query.
From CqlCoq Require Spec.base_term_type Spec.eval_query_comp.
From CqlCoq Require Proofs.eval_query_comp_decl Proofs.eval_query_comp_core
  Proofs.eval_comp_law_s_split Proofs.eval_coeval_chain_wf_iface.
Set Warnings "-register-all".

Lemma cwfs_sks_nil {V En Ty : Type} (l : list (V * (En + Ty))) :
  (forall p, In p l -> exists en, snd p = inl en) -> qb_sks_of l = [].
Proof.
  induction l as [|[x [en|ty]] l IH]; simpl; intro H; [reflexivity| |].
  - apply IH. intros p Hp. apply H. right. exact Hp.
  - exfalso. destruct (H (x, inr ty) (or_introl eq_refl)) as [en E]. discriminate E.
Qed.

Theorem cwf_struct_proof : Proofs.eval_coeval_chain_wf_iface.cwf_struct.
Proof.
  intros Hdi Hdn V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
    ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2
    e b2 ps Hb2 Hbp Hfun Hs.
  unfold Spec.eval_query_comp.qc_block_pairs in Hbp.
  assert (Hq2 : Spec.eval_query_comp.qc_q2_block V Ty Sym En2 Fk2 Att2 En3 Fk3
                  Att3 Obj Cls En3_eq_dec Q2 e = inl b2).
  { unfold Spec.eval_query_comp.qc_q2_block. rewrite Hb2. reflexivity. }
  rewrite Hq2 in Hbp.
  destruct (Spec.eval_query_comp.qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2
              Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 b2)
    as [gbs|er] eqn:Hgb; [|discriminate].
  destruct (Spec.eval_query_comp.qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
              (fun (_ : unit) (p : V * Ty) => _) tt
              (Spec.eval_query_comp.qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp
                 V_eq_dec b2)) as [t|er] eqn:Hf; [|discriminate].
  injection Hbp as Hps.
  assert (Hin : forall v s, In (v, s) (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2))
                  <-> In (v, s) (qb_from b2)).
  { intros v s. rewrite (Hdi V (sum En2 Ty) V_eq_dec (qb_from b2) [] v s Hfun).
    split; [tauto|]. intro H. split; [exact H | intros []]. }
  assert (Hs' : qb_sks_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2)) = []).
  { apply cwfs_sks_nil. intros [v s] Hp. apply Hin in Hp.
    exact (Proofs.eval_comp_law_s_split.ecs_all_inl _ Hs _ Hp). }
  assert (Htv : Spec.eval_query_comp.qc_type_vars V Ty Sym En2 Fk2 Att2 Obj entT_cmp
                  V_eq_dec b2 = []).
  { unfold Spec.eval_query_comp.qc_type_vars. rewrite Hs'. reflexivity. }
  rewrite Htv in Hps. simpl in Hps. rewrite app_nil_r in Hps.
  unfold Spec.eval_query_comp.qc_gen_blocks in Hgb.
  apply Proofs.eval_query_comp_core.qc_map_forall2 in Hgb.
  set (gs := Spec.eval_query_comp.qc_sort ent2_cmp
               (qb_gens_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2)))) in *.
  assert (Hkeys : map fst gbs = gs /\ forall pb, In pb gbs ->
            q_block_of En2_eq_dec Q1 (snd (fst pb)) = Some (snd pb)).
  { clear - Hgb. revert gbs Hgb. generalize gs. intros l gbs H.
    induction H as [|p pb l gbs Hp H IH]; [split; [reflexivity | intros pb []]|].
    destruct IH as [IH1 IH2].
    destruct (Spec.eval_query_comp.qc_q1_block V Ty En1 Sym Fk1 Att1 En2 Fk2
                Att2 En3 Fk3 Att3 Obj Cls En2_eq_dec Q1 (snd p)) as [b1|er] eqn:E;
      [|discriminate Hp].
    injection Hp as <-. split.
    - simpl. rewrite IH1. reflexivity.
    - intros pb' [<-|Hi]; [|exact (IH2 pb' Hi)].
      simpl. unfold Spec.eval_query_comp.qc_q1_block in E.
      destruct (q_block_of En2_eq_dec Q1 (snd p)) as [b1'|]; [|discriminate E].
      injection E as <-. reflexivity. }
  destruct Hkeys as [Hk1 Hk2].
  assert (Hgsin : forall v e', In (v, e') gs <-> In (v, inl e') (qb_from b2)).
  { intros v e'. subst gs. split; intro H.
    - apply Hin. apply Proofs.eval_comp_law_s_split.ecs_gens_in. eapply Permutation_in;
        [apply Proofs.eval_query_comp_decl.qcd_sort_perm | exact H].
    - eapply Permutation_in; [apply Permutation_sym; apply Proofs.eval_query_comp_decl.qcd_sort_perm|].
      apply Proofs.eval_comp_law_s_split.ecs_gens_in. apply Hin. exact H. }
  exists gbs. split; [symmetry; exact Hps|]. split.
  - pose proof (Proofs.eval_query_comp_decl.qcd_from_nodup V Ty V_eq_dec
                  ent2_cmp entT_cmp (qb_from b2)) as Hnd.
    cbv zeta in Hnd. set (fr := Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2)) in *.
    apply NoDup_app_remove_r in Hnd.
    assert (Hm : map (fun pb : (V * En2) * q_block V Ty En1 Sym Fk1 Att1 Obj
                        => fst (fst pb)) gbs = map fst gs).
    { rewrite <- Hk1, map_map. reflexivity. }
    rewrite Hm. subst gs fr. exact Hnd.
  - split.
    + intros pb Hpb. split; [exact (Hk2 pb Hpb)|].
      destruct pb as [[v e'] b1]. simpl.
      apply Hgsin. rewrite <- Hk1. apply in_map_iff. exists ((v, e'), b1).
      split; [reflexivity | exact Hpb].
    + intros v e' Hi. apply Hgsin in Hi. rewrite <- Hk1 in Hi.
      apply in_map_iff in Hi as [[[v' e''] b1] [Hx Hpb]].
      simpl in Hx. injection Hx as <- <-. exists b1. exact Hpb.
Qed.

Print Assumptions cwf_struct_proof.
