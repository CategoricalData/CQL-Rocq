(* Helper for step ecl_o12_dst_where of eval-comp-law:
   the view, read with ecl_o12_sem, is a model of the theory of an
   instance's collage (no typeside equations), so two terms provable
   equal in the empty context read the same. Built on ecl_o12_dw_c_sound
   (eval_comp_law_o12_s_dst_where_snd.v) with M = option row and
   W (inr en) = the rows of the view at en, None everywhere allowed.
   Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_instance Spec.base_saturate_correct Spec.eval_comp_law.
From CqlCoq Require Import Proofs.eval_comp_law_o12_iface
  Proofs.eval_comp_law_o12_s_dst_where_snd Proofs.eval_comp_law_o12_s_dst_where_sem.
Set Warnings "-register-all".

Lemma ecl_o12_dw_lk_fk {Ty En Sym Fk Att Gen Sk Obj : Type} Tyd Symd Fkd Attd Gend Skd Objd
    (k : Fk) (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) v :
  sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
    (h_fk Ty Sym Fk Att Gen Sk Obj k) l = Some v ->
  In (h_fk Ty Sym Fk Att Gen Sk Obj k, v) l.
Proof.
  induction l as [|[h' e] l IH]; cbn; intro H; [discriminate|].
  destruct h' as [f|k'|a|g|s|o ty]; cbn in H; try (right; exact (IH H)).
  destruct (Fkd k k') as [<-|_]; cbn in H; [left; congruence|right; exact (IH H)].
Qed.

Lemma ecl_o12_dw_lk_gen {Ty En Sym Fk Att Gen Sk Obj : Type} Tyd Symd Fkd Attd Gend Skd Objd
    (g : Gen) (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) v :
  sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
    (h_gen Ty Sym Fk Att Gen Sk Obj g) l = Some v ->
  In (h_gen Ty Sym Fk Att Gen Sk Obj g, v) l.
Proof.
  induction l as [|[h' e] l IH]; cbn; intro H; [discriminate|].
  destruct h' as [f|k'|a|g'|s|o ty]; cbn in H; try (right; exact (IH H)).
  destruct (Gend g g') as [<-|_]; cbn in H; [left; congruence|right; exact (IH H)].
Qed.

Definition ecl_o12_dw_W {Ty En Fk Att' R Val : Type} (view : ecl_view En Fk Att' R Val)
    (s : Ty + En) (m : option R) : Prop :=
  match m with
  | None => True
  | Some x => match s with inl _ => False | inr en => In x (vw_rows view en) end
  end.


Section DwModel.
  Context {V Ty Sym En Fk Att Obj Att' R Val : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Variable view : ecl_view En Fk Att' R Val.
  Variable P : inst_pres V Ty En Sym Fk Att V V Obj.
  Variable genv : V -> option R.

  Hypothesis Hfkv : forall k a b x, In (k, (a, b)) (sch_fks (inst_sch P)) ->
    In x (vw_rows view a) -> exists z, vw_fk view x k = Some z /\ In z (vw_rows view b).
  Hypothesis Hgv : forall g en, In (g, en) (inst_gens P) ->
    ecl_o12_dw_W (Ty := Ty) view (inr en) (genv g).
  Hypothesis Hts : ts_eqs (sch_ts (inst_sch P)) = [].
  Hypothesis Hseq : forall eq, In eq (sch_eqs (inst_sch P)) ->
    forall x, In x (vw_rows view (sch_eq_en eq)) ->
    ecl_o12_sem view (fun _ => Some x) (fun g : Empty_set => match g with end) (sch_eq_lhs eq)
    = ecl_o12_sem view (fun _ => Some x) (fun g : Empty_set => match g with end) (sch_eq_rhs eq).
  Hypothesis Hieq : forall w, In w (inst_eqs P) ->
    ecl_o12_sem view (fun _ => None) genv (ieq_lhs w)
    = ecl_o12_sem view (fun _ => None) genv (ieq_rhs w).

  Lemma ecl_o12_dw_model : forall l r,
    provable Vd Tyd Symd Fkd Attd Vd Vd Objd End (col_theory (inst_collage P)) [] l r ->
    ecl_o12_sem view (fun _ => None) genv l = ecl_o12_sem view (fun _ => None) genv r.
  Proof.
    intros l r Hpv.
    refine (ecl_o12_dw_c_sound V Ty En Sym Fk Att V V Obj Vd Tyd Symd Fkd Attd Vd Vd Objd End
      (option R) (ecl_o12_dw_W view) (fun _ _ => None)
      (fun k m => match m with Some x => vw_fk view x k | None => None end)
      (fun _ _ => None) genv (fun _ => None) (fun _ _ => None)
      (col_theory (inst_collage P)) _ _ _ _ _ _ _ [] l r Hpv (fun _ => None) _).
    - intros; exact I.
    - intros k s0 r0 m Hl Hw.
      destruct m as [x|]; [|exact I].
      apply ecl_o12_dw_lk_fk in Hl.
      destruct s0 as [ty|a]; [destruct Hw|]. cbn in Hw.
      unfold col_theory, col_to_kb, kb_syms_of in Hl. cbn [kb_syms] in Hl.
      rewrite !in_app_iff in Hl.
      destruct Hl as [Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]; apply in_map_iff in Hl;
        destruct Hl as [p [Hp Hin]]; try discriminate Hp.
      destruct p as [k' [a' b']]. cbn in Hp. inversion Hp; subst.
      cbn in Hin. destruct (Hfkv k a b' x Hin Hw) as (z & Hz & Hzr).
      cbn. rewrite Hz. exact Hzr.
    - intros; exact I.
    - intros g r0 Hl.
      apply ecl_o12_dw_lk_gen in Hl.
      unfold col_theory, col_to_kb, kb_syms_of in Hl. cbn [kb_syms] in Hl.
      rewrite !in_app_iff in Hl.
      destruct Hl as [Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]; apply in_map_iff in Hl;
        destruct Hl as [p [Hp Hin]]; try discriminate Hp.
      destruct p as [g' en]. cbn in Hp. inversion Hp; subst.
      cbn in Hin. exact (Hgv g en Hin).
    - intros; exact I.
    - intros; exact I.
    - intros c l0 r0 s Hin Hd Hsl Hsr env Henv.
      unfold col_theory, col_to_kb in Hin. cbn [kb_eqs] in Hin.
      apply in_map_iff in Hin. destruct Hin as [e [He Hine]].
      unfold inst_collage, sch_collage in Hine. cbn [col_eqs] in Hine.
      rewrite Hts in Hine. rewrite !in_app_iff in Hine.
      destruct Hine as [[Hine|Hine]|Hine].
      + apply in_map_iff in Hine. destruct Hine as [eq [<- Hq]].
        unfold col_eq_to_kb, sch_eq_to_col in He. cbn in He. inversion He; subst. clear He.
        assert (Hag : forall x, ctx_lookup V Ty En Vd x
                    [(sch_eq_var eq, inr (sch_eq_en eq))] <> None ->
                  env x = env (sch_eq_var eq)).
        { intros x Hx. cbn in Hx.
          destruct (Vd x (sch_eq_var eq)) as [->|_]; [reflexivity|].
          exfalso. apply Hx. reflexivity. }
        assert (Hw : ecl_o12_dw_W (Ty := Ty) view (inr (sch_eq_en eq)) (env (sch_eq_var eq))).
        { apply Henv. cbn. destruct (Vd (sch_eq_var eq) (sch_eq_var eq)) as [_|n];
            [reflexivity|exfalso; apply n; reflexivity]. }
        change (ecl_o12_sem (K := V) view env genv (col_sch_lift (sch_eq_lhs eq))
              = ecl_o12_sem (K := V) view env genv (col_sch_lift (sch_eq_rhs eq))).
        rewrite (ecl_o12_dw_agree view Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env _ genv Hag _ _ Hsl).
        rewrite (ecl_o12_dw_agree view Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env _ genv Hag _ _ Hsr).
        rewrite !(ecl_o12_dw_lift view).
        destruct (env (sch_eq_var eq)) as [x|] eqn:Ev.
        * exact (Hseq eq Hq x Hw).
        * rewrite !(ecl_o12_dw_none view). reflexivity.
      + cbn in Hine. destruct Hine.
      + apply in_map_iff in Hine. destruct Hine as [w [<- Hw]].
        unfold col_eq_to_kb, inst_eq_to_col in He. cbn in He. inversion He; subst. clear He.
        assert (Hag : forall x, ctx_lookup V Ty En Vd x [] <> None -> env x = None).
        { intros x Hx. exfalso. apply Hx. reflexivity. }
        change (ecl_o12_sem view env genv (ieq_lhs w) = ecl_o12_sem view env genv (ieq_rhs w)).
        rewrite (ecl_o12_dw_agree view Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env (fun _ => None) genv Hag _ _ Hsl).
        rewrite (ecl_o12_dw_agree view Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env (fun _ => None) genv Hag _ _ Hsr).
        exact (Hieq w Hw).
    - intros x s Hx. discriminate Hx.
  Qed.
End DwModel.
