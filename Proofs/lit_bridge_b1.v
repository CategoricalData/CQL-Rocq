(* Proofs for piece lit-bridge, helper b1.
   Closes the four B1 propositions of Spec/lit_bridge.v:
     lit_bridge_declare_sort, lit_bridge_declare_provable,
     lit_bridge_dec_collage_sort, lit_bridge_dec_collage_provable.
   Idea: sort_of and provable read the symbol table only through
   Spec.base_decide_cong.sym_lookup (first matching entry). pi_declare C L adds
   equations o = o (whose external values also get obj entries), and with_lits
   appends obj entries at the end of the table. Every head gets the same first
   match in both tables, so sorts agree; the added equations are reflexivity
   instances in the other theory. No axioms; statements are not changed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_collage
  Spec.base_saturate_correct Spec.sigma_pointwise Spec.pi_inst.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Spec.lit_bridge.

(* Implicit type parameters for the constructors used below (local to this file). *)
Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
Arguments Spec.base_term.h_sym {Ty Sym Fk Att Gen Sk Obj} f.
Arguments Spec.base_term.h_fk {Ty Sym Fk Att Gen Sk Obj} k.
Arguments Spec.base_term.h_att {Ty Sym Fk Att Gen Sk Obj} a.
Arguments Spec.base_term.h_gen {Ty Sym Fk Att Gen Sk Obj} g.
Arguments Spec.base_term.h_sk {Ty Sym Fk Att Gen Sk Obj} s.
Arguments Spec.base_term.h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Set Warnings "-register-all".

(* Mutual induction principle of provable / provable_args (as in
   Proofs/base_decide_sound.v). *)
Scheme b1_pv := Induction for provable Sort Prop
  with b1_pa := Induction for provable_args Sort Prop.

Lemma b1_fm_app {A B : Type} (f : A -> list B) (l m : list A) :
  flat_map f (l ++ m) = flat_map f l ++ flat_map f m.
Proof.
  induction l as [|a l IH]; cbn [app flat_map].
  - reflexivity.
  - rewrite IH, app_assoc. reflexivity.
Qed.

Section B1.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation hd := (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ctx := (Spec.base_decide.dp_ctx V Ty En).
  Local Abbreviation thy :=
    (Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ent := (hd * (list srt * srt))%type.
  Local Abbreviation coll :=
    (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).

  Local Abbreviation SO :=
    (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation PV :=
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation CM :=
    (Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation PA :=
    (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  (* ------------------------------------------------------------------ *)
  (* Lookups in a symbol table (wrappers with the decs passed by name).  *)
  (* ------------------------------------------------------------------ *)

  Definition b1SL (h : hd) (l : list ent) : option (list srt * srt) :=
    @Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h l.

  Definition b1HE (h1 h2 : hd) : bool :=
    @Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h1 h2.

  Definition b1SE (s1 s2 : srt) : bool :=
    @Spec.base_decide_cong.srt_eqb Ty En Ty_eq_dec En_eq_dec s1 s2.

  Definition b1KS (syms : list ent) (c : ctx) (t : tm) : option srt :=
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c t.

  Definition b1_is_obj (h : hd) : bool :=
    match h with Spec.base_term.h_obj _ _ => true | _ => false end.

  (* The argument check of kb_sort for a function symbol: the same fix term as
     the inline one in kb_sort (Spec.base_decide_cong), in a non-recursive wrapper. *)
  Definition b1_argsF (syms : list ent) (c : ctx) (args : list tm) (ss : list srt) : bool :=
    (fix args_ok (ts : list tm) (ss : list srt) {struct ts} : bool :=
       match ts with
       | [] => match ss with [] => true | _ :: _ => false end
       | u :: ts' =>
           match ss with
           | [] => false
           | s0 :: ss' =>
               match Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                       Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c u with
               | Some s' => andb (b1SE s0 s') (args_ok ts' ss')
               | None => false
               end
           end
       end) args ss.

  Definition b1E (p : Obj * Ty) : ent :=
    (Spec.base_term.h_obj (fst p) (snd p), (@nil srt, @inl Ty En (snd p))).

  Lemma b1SL_cons (h : hd) (e : ent) (l : list ent) :
    b1SL h (e :: l) = if b1HE h (fst e) then Some (snd e) else b1SL h l.
  Proof. destruct e as [h' e']. reflexivity. Qed.

  Lemma b1HE_obj_nonobj (h h' : hd) :
    b1_is_obj h = true -> b1_is_obj h' = false -> b1HE h h' = false.
  Proof.
    unfold b1HE, Spec.base_decide_cong.head_eqb, b1_is_obj.
    destruct h; destruct h'; cbn; intros; try discriminate; try reflexivity.
  Qed.

  Lemma b1HE_nonobj_obj (h h' : hd) :
    b1_is_obj h = false -> b1_is_obj h' = true -> b1HE h h' = false.
  Proof.
    unfold b1HE, Spec.base_decide_cong.head_eqb, b1_is_obj.
    destruct h; destruct h'; cbn; intros; try discriminate; try reflexivity.
  Qed.

  Lemma b1_none_obj (h : hd) (X : list ent) :
    b1_is_obj h = true -> (forall e, In e X -> b1_is_obj (fst e) = false) ->
    b1SL h X = None.
  Proof.
    induction X as [|e X IH].
    - intros _ _. reflexivity.
    - intros Hh HX.
      rewrite b1SL_cons, (b1HE_obj_nonobj h (fst e) Hh (HX e (or_introl eq_refl))).
      cbn. apply IH.
      + exact Hh.
      + intros e0 He0. apply HX. right. exact He0.
  Qed.

  Lemma b1_none_nonobj (h : hd) (X : list ent) :
    b1_is_obj h = false -> (forall e, In e X -> b1_is_obj (fst e) = true) ->
    b1SL h X = None.
  Proof.
    induction X as [|e X IH].
    - intros _ _. reflexivity.
    - intros Hh HX.
      rewrite b1SL_cons, (b1HE_nonobj_obj h (fst e) Hh (HX e (or_introl eq_refl))).
      cbn. apply IH.
      + exact Hh.
      + intros e0 He0. apply HX. right. exact He0.
  Qed.

  Lemma b1_sl_app (h : hd) (A B : list ent) :
    b1SL h (A ++ B) = match b1SL h A with Some e => Some e | None => b1SL h B end.
  Proof.
    induction A as [|e A IH].
    - reflexivity.
    - change ((e :: A) ++ B) with (e :: (A ++ B)).
      rewrite (b1SL_cons h e (A ++ B)), IH, (b1SL_cons h e A).
      destruct (b1HE h (fst e)); reflexivity.
  Qed.

  Lemma b1_dup (h : hd) (L : list (Obj * Ty)) :
    b1SL h (flat_map (fun p => [b1E p; b1E p]) L) = b1SL h (map b1E L).
  Proof.
    induction L as [|p L IH].
    - reflexivity.
    - change (b1SL h (b1E p :: b1E p :: flat_map (fun q => [b1E q; b1E q]) L)
              = b1SL h (b1E p :: map b1E L)).
      rewrite !b1SL_cons, IH.
      destruct (b1HE h (fst (b1E p))); reflexivity.
  Qed.

  Lemma b1_table (h : hd) (O DL R M : list ent)
    (Hdl : b1SL h DL = b1SL h M)
    (Hdis : b1SL h R = None \/ b1SL h M = None) :
    b1SL h ((O ++ DL) ++ R) = b1SL h ((O ++ R) ++ M).
  Proof.
    repeat rewrite b1_sl_app.
    destruct (b1SL h O) as [e|] eqn:EO.
    - reflexivity.
    - rewrite Hdl.
      destruct (b1SL h R) as [r|] eqn:ER; destruct (b1SL h M) as [m|] eqn:EM;
        destruct Hdis as [HR | HM]; try congruence; reflexivity.
  Qed.

  (* Symbol entries of a collage other than the obj entries. *)
  Definition b1R0 (C : coll) : list ent :=
    Spec.base_collage.kb_sym_entries C ++ Spec.base_collage.kb_fk_entries C
    ++ Spec.base_collage.kb_att_entries C ++ Spec.base_collage.kb_gen_entries C
    ++ Spec.base_collage.kb_sk_entries C.

  Lemma b1R0_nonobj (C : coll) :
    forall e, In e (b1R0 C) -> b1_is_obj (fst e) = false.
  Proof.
    intros e He. unfold b1R0 in He.
    repeat rewrite in_app_iff in He.
    destruct He as [He | [He | [He | [He | He]]]].
    - unfold Spec.base_collage.kb_sym_entries in He.
      apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
    - unfold Spec.base_collage.kb_fk_entries in He.
      apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
    - unfold Spec.base_collage.kb_att_entries in He.
      apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
    - unfold Spec.base_collage.kb_gen_entries in He.
      apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
    - unfold Spec.base_collage.kb_sk_entries in He.
      apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
  Qed.

  Lemma b1_map_E_obj (L : list (Obj * Ty)) :
    forall e, In e (map b1E L) -> b1_is_obj (fst e) = true.
  Proof.
    intros e He. apply in_map_iff in He. destruct He as [x [<- _]]. reflexivity.
  Qed.

  Lemma b1_disj (C : coll) (L : list (Obj * Ty)) (h : hd) :
    b1SL h (b1R0 C) = None \/ b1SL h (map b1E L) = None.
  Proof.
    destruct (b1_is_obj h) eqn:Eh.
    - left. apply b1_none_obj.
      + exact Eh.
      + apply b1R0_nonobj.
    - right. apply b1_none_nonobj.
      + exact Eh.
      + apply b1_map_E_obj.
  Qed.

  Lemma b1_syms_of (C : coll) :
    Spec.base_collage.kb_syms_of C = Spec.base_collage.kb_obj_entries C ++ b1R0 C.
  Proof. unfold Spec.base_collage.kb_syms_of, b1R0. reflexivity. Qed.

  Lemma b1_obj_decl (C : coll) (L : list (Obj * Ty)) :
    Spec.base_collage.kb_obj_entries (Spec.pi_inst.pi_declare C L)
    = Spec.base_collage.kb_obj_entries C ++ flat_map (fun p => [b1E p; b1E p]) L.
  Proof.
    unfold Spec.base_collage.kb_obj_entries, Spec.pi_inst.pi_declare.
    cbn [Spec.base_collage.col_eqs].
    rewrite b1_fm_app, map_app.
    f_equal.
    induction L as [|p L IH].
    - reflexivity.
    - cbn [map flat_map].
      rewrite map_app, IH.
      reflexivity.
  Qed.

  Lemma b1_syms_decl (C : coll) (L : list (Obj * Ty)) :
    Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_declare C L)
    = (Spec.base_collage.kb_obj_entries C ++ flat_map (fun p => [b1E p; b1E p]) L)
      ++ b1R0 C.
  Proof.
    unfold Spec.base_collage.kb_syms_of, b1R0.
    rewrite b1_obj_decl.
    reflexivity.
  Qed.

  Lemma b1_declare_lookup (C : coll) (L : list (Obj * Ty)) (h : hd) :
    b1SL h (Spec.base_decide_free.kb_syms
              (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)))
    = b1SL h (Spec.base_decide_free.kb_syms
                (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L)).
  Proof.
    change (b1SL h (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_declare C L))
            = b1SL h (Spec.base_collage.kb_syms_of C ++ map b1E L)).
    rewrite b1_syms_decl, b1_syms_of.
    apply b1_table.
    - apply b1_dup.
    - apply b1_disj.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Unfolding lemmas for sort computation.                              *)
  (* ------------------------------------------------------------------ *)

  Lemma b1_sym_unf (s : list ent) (c : ctx) (f : Sym) (args : list tm) :
    b1KS s c (Spec.base_term.t_sym f args)
    = match b1SL (Spec.base_term.h_sym f) s with
      | Some (ss, r) => if b1_argsF s c args ss then Some r else None
      | None => None
      end.
  Proof. unfold b1KS, b1SL, b1SE. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_att_unf (s : list ent) (c : ctx) (a : Att) (u : tm) :
    b1KS s c (Spec.base_term.t_att a u)
    = match b1SL (Spec.base_term.h_att a) s with
      | Some ([s0], r) =>
          match b1KS s c u with
          | Some s' => if b1SE s0 s' then Some r else None
          | None => None
          end
      | _ => None
      end.
  Proof. unfold b1KS, b1SL, b1SE. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_fk_unf (s : list ent) (c : ctx) (k : Fk) (u : tm) :
    b1KS s c (Spec.base_term.t_fk k u)
    = match b1SL (Spec.base_term.h_fk k) s with
      | Some ([s0], r) =>
          match b1KS s c u with
          | Some s' => if b1SE s0 s' then Some r else None
          | None => None
          end
      | _ => None
      end.
  Proof. unfold b1KS, b1SL, b1SE. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_gen_unf (s : list ent) (c : ctx) (g : Gen) :
    b1KS s c (Spec.base_term.t_gen g)
    = match b1SL (Spec.base_term.h_gen g) s with
      | Some ([], r) => Some r
      | _ => None
      end.
  Proof. unfold b1KS, b1SL. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_sk_unf (s : list ent) (c : ctx) (k : Sk) :
    b1KS s c (Spec.base_term.t_sk k)
    = match b1SL (Spec.base_term.h_sk k) s with
      | Some ([], r) => Some r
      | _ => None
      end.
  Proof. unfold b1KS, b1SL. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_obj_unf (s : list ent) (c : ctx) (o : Obj) (ty : Ty) :
    b1KS s c (Spec.base_term.t_obj o ty)
    = match b1SL (Spec.base_term.h_obj o ty) s with
      | Some ([], r) => Some r
      | _ => None
      end.
  Proof. unfold b1KS, b1SL. cbn [Spec.base_decide_cong.kb_sort]. reflexivity. Qed.

  Lemma b1_args_eq (s1 s2 : list ent) (c : ctx) (ts : list tm) (ss : list srt)
      (HF : Forall (fun u => forall c', b1KS s1 c' u = b1KS s2 c' u) ts) :
    b1_argsF s1 c ts ss = b1_argsF s2 c ts ss.
  Proof.
    unfold b1_argsF. unfold b1KS in HF.
    revert ss. induction HF as [|u ts Hu HF' IH]; intros ss.
    - destruct ss as [|s ss]; reflexivity.
    - destruct ss as [|s ss]; [reflexivity|].
      cbn.
      rewrite (Hu c).
      destruct (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec s2 c u) as [s'|];
        [|reflexivity].
      rewrite IH.
      reflexivity.
  Qed.

  (* Sorts depend on the symbol table only through its lookups. *)
  Lemma b1KS_congr (s1 s2 : list ent)
    (H : forall h, b1SL h s1 = b1SL h s2) (t : tm) :
    forall c : ctx, b1KS s1 c t = b1KS s2 c t.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall c : ctx, b1KS s1 c t = b1KS s2 c t) _ _ _ _ _ _ _ t).
    - intros x c. reflexivity.
    - intros f args HF c.
      rewrite (b1_sym_unf s1 c f args), (b1_sym_unf s2 c f args), (H (Spec.base_term.h_sym f)).
      destruct (b1SL (Spec.base_term.h_sym f) s2) as [[ss r]|]; [|reflexivity].
      rewrite (b1_args_eq s1 s2 c args ss HF).
      reflexivity.
    - intros a u IH c.
      rewrite (b1_att_unf s1 c a u), (b1_att_unf s2 c a u), (H (Spec.base_term.h_att a)), (IH c).
      reflexivity.
    - intros k u IH c.
      rewrite (b1_fk_unf s1 c k u), (b1_fk_unf s2 c k u), (H (Spec.base_term.h_fk k)), (IH c).
      reflexivity.
    - intros g c.
      rewrite (b1_gen_unf s1 c g), (b1_gen_unf s2 c g), (H (Spec.base_term.h_gen g)).
      reflexivity.
    - intros k c.
      rewrite (b1_sk_unf s1 c k), (b1_sk_unf s2 c k), (H (Spec.base_term.h_sk k)).
      reflexivity.
    - intros o ty c.
      rewrite (b1_obj_unf s1 c o ty), (b1_obj_unf s2 c o ty), (H (Spec.base_term.h_obj o ty)).
      reflexivity.
  Qed.

  Lemma b1_so_tr (th1 th2 : thy)
    (Hs : forall h, b1SL h (Spec.base_decide_free.kb_syms th1)
                  = b1SL h (Spec.base_decide_free.kb_syms th2))
    (c : ctx) (t : tm) :
    SO th1 c t = SO th2 c t.
  Proof. exact (b1KS_congr _ _ Hs t c). Qed.

  Lemma b1_cd (th1 th2 : thy)
    (Hty : Spec.base_decide_free.kb_tys th1 = Spec.base_decide_free.kb_tys th2)
    (c : ctx) :
    Spec.base_decide_sound.ctx_declared th1 c -> Spec.base_decide_sound.ctx_declared th2 c.
  Proof.
    unfold Spec.base_decide_sound.ctx_declared.
    intros H x s Hin. rewrite <- Hty. exact (H x s Hin).
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Transfer of provability along an equal sort function.               *)
  (* ------------------------------------------------------------------ *)

  Lemma b1_transfer (th1 th2 : thy)
    (Hty : Spec.base_decide_free.kb_tys th1 = Spec.base_decide_free.kb_tys th2)
    (Hs : forall h, b1SL h (Spec.base_decide_free.kb_syms th1)
                  = b1SL h (Spec.base_decide_free.kb_syms th2))
    (Hax : forall c l r s, In (c, l, r) (Spec.base_decide_free.kb_eqs th1) ->
       Spec.base_decide_sound.ctx_declared th1 c ->
       SO th1 c l = Some s -> SO th1 c r = Some s -> PV th2 c l r) :
    forall c t u, PV th1 c t u -> PV th2 c t u.
  Proof.
    intros c t u H.
    assert (Hcd : forall c0, Spec.base_decide_sound.ctx_declared th1 c0
                    -> Spec.base_decide_sound.ctx_declared th2 c0)
      by (intros c0; apply b1_cd; exact Hty).
    assert (Hso : forall c0 t0, SO th1 c0 t0 = SO th2 c0 t0)
      by (intros c0 t0; apply b1_so_tr; exact Hs).
    assert (Hcm : forall g th' sg,
              CM th1 g th' sg ->
              CM th2 g th' sg).
    { intros g th' sg Hm.
      unfold Spec.base_decide_sound.ctx_morphism in *.
      intros x s Hv.
      rewrite <- (Hso th' (Spec.base_term.t_var x)) in Hv.
      rewrite <- (Hso g (sg x)).
      exact (Hm x s Hv). }
    induction H using b1_pv with (P0 := fun c ts us _ => PA th2 c ts us).
    - eapply pv_refl.
      + apply Hcd; assumption.
      + erewrite <- Hso; eassumption.
    - apply pv_symm; assumption.
    - eapply pv_trans; eassumption.
    - eapply Hax; eassumption.
    - eapply pv_sym.
      + apply Hcd; assumption.
      + assumption.
      + erewrite <- Hso; eassumption.
      + erewrite <- Hso; eassumption.
    - eapply pv_att.
      + assumption.
      + erewrite <- Hso; eassumption.
      + erewrite <- Hso; eassumption.
    - eapply pv_fk.
      + assumption.
      + erewrite <- Hso; eassumption.
      + erewrite <- Hso; eassumption.
    - eapply pv_subst.
      + eassumption.
      + apply Hcd; assumption.
      + apply Hcm; assumption.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* Facts about the equations of the declared theory.                   *)
  (* ------------------------------------------------------------------ *)

  Lemma b1_in_decl (C : coll) (L : list (Obj * Ty)) (c : ctx) (l r : tm) :
    In (c, l, r) (Spec.base_decide_free.kb_eqs
                    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L))) ->
    In (c, l, r) (Spec.base_decide_free.kb_eqs
                    (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L))
    \/ (c = [] /\ l = r).
  Proof.
    intros Hin.
    unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb in Hin.
    cbn [Spec.base_decide_free.kb_eqs
         Spec.pi_inst.pi_declare Spec.base_collage.col_eqs] in Hin.
    apply in_map_iff in Hin. destruct Hin as [e [He Hin]].
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - left. cbn [Spec.base_decide_free.kb_eqs Spec.sigma_pointwise.with_lits
                 Spec.base_collage.col_to_kb].
      apply in_map_iff. exists e. split; assumption.
    - right.
      apply in_map_iff in Hin. destruct Hin as [p [<- _]].
      cbn in He. inversion He; subst. split; reflexivity.
  Qed.

  Lemma b1_in_lits (C : coll) (L : list (Obj * Ty)) (c : ctx) (l r : tm) :
    In (c, l, r) (Spec.base_decide_free.kb_eqs
                    (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L)) ->
    In (c, l, r) (Spec.base_decide_free.kb_eqs
                    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L))).
  Proof.
    intros Hin.
    cbn [Spec.base_decide_free.kb_eqs Spec.sigma_pointwise.with_lits
         Spec.base_collage.col_to_kb] in Hin.
    unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb.
    cbn [Spec.base_decide_free.kb_eqs
         Spec.pi_inst.pi_declare Spec.base_collage.col_eqs].
    apply in_map_iff in Hin. destruct Hin as [e [He Hin]].
    apply in_map_iff. exists e. split; [exact He|].
    apply in_or_app. left. exact Hin.
  Qed.

  Lemma b1_wl_nil (th : thy) :
    Spec.sigma_pointwise.with_lits th [] = th.
  Proof.
    destruct th as [a b d]. unfold Spec.sigma_pointwise.with_lits. cbn.
    rewrite app_nil_r. reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (* The general statements used by the four closed terms.               *)
  (* ------------------------------------------------------------------ *)

  Lemma b1_decl_sort (C : coll) (L : list (Obj * Ty)) (c : ctx) (t : tm) :
    SO (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) c t
    = SO (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) c t.
  Proof.
    exact (b1KS_congr _ _ (b1_declare_lookup C L) t c).
  Qed.

  Lemma b1_decl_prov (C : coll) (L : list (Obj * Ty)) (c : ctx) (t u : tm) :
    PV (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) c t u
    <-> PV (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) c t u.
  Proof.
    split.
    - apply (b1_transfer (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) eq_refl (b1_declare_lookup C L)).
      intros c0 l0 r0 s0 Hin Hd H1 H2.
      destruct (b1_in_decl C L c0 l0 r0 Hin) as [Hl | [Hc Hlr]].
      + eapply pv_ax.
        * exact Hl.
        * exact (b1_cd (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) eq_refl c0 Hd).
        * exact (eq_trans (eq_sym (b1_so_tr (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (b1_declare_lookup C L) c0 l0)) H1).
        * exact (eq_trans (eq_sym (b1_so_tr (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (b1_declare_lookup C L) c0 r0)) H2).
      + subst c0. subst r0.
        eapply pv_refl.
        * exact (b1_cd (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) eq_refl _ Hd).
        * rewrite <- (b1_so_tr (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (b1_declare_lookup C L)). exact H1.
    - apply (b1_transfer (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) eq_refl (fun h => eq_sym (b1_declare_lookup C L h))).
      intros c0 l0 r0 s0 Hin Hd H1 H2.
      eapply pv_ax.
      + exact (b1_in_lits C L c0 l0 r0 Hin).
      + exact (b1_cd (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) eq_refl c0 Hd).
      + exact (eq_trans (eq_sym (b1_so_tr (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (fun h => eq_sym (b1_declare_lookup C L h)) c0 l0)) H1).
      + exact (eq_trans (eq_sym (b1_so_tr (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L) (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L)) (fun h => eq_sym (b1_declare_lookup C L h)) c0 r0)) H2).
  Qed.

  Lemma b1_dec_sort (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (c : ctx) (t : tm) :
    SO (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP js)) c t
    = SO (Spec.sigma_pointwise.with_lits
            (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP)) js) c t.
  Proof.
    destruct js as [|p js'].
    - cbn [Spec.pi_inst.pi_dec_collage].
      rewrite b1_wl_nil.
      reflexivity.
    - cbn [Spec.pi_inst.pi_dec_collage].
      apply b1_decl_sort.
  Qed.

  Lemma b1_dec_prov (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (c : ctx) (t u : tm) :
    PV (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP js)) c t u
    <-> PV (Spec.sigma_pointwise.with_lits
              (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP)) js) c t u.
  Proof.
    destruct js as [|p js'].
    - cbn [Spec.pi_inst.pi_dec_collage].
      rewrite b1_wl_nil.
      tauto.
    - cbn [Spec.pi_inst.pi_dec_collage].
      apply b1_decl_prov.
  Qed.

End B1.

(* The four closed terms of Spec/lit_bridge.v. *)

Lemma lit_bridge_declare_sort_proof : Spec.lit_bridge.lit_bridge_declare_sort.
Proof.
  unfold Spec.lit_bridge.lit_bridge_declare_sort.
  intros. apply b1_decl_sort.
Qed.

Lemma lit_bridge_declare_provable_proof : Spec.lit_bridge.lit_bridge_declare_provable.
Proof.
  unfold Spec.lit_bridge.lit_bridge_declare_provable.
  intros. apply b1_decl_prov.
Qed.

Lemma lit_bridge_dec_collage_sort_proof : Spec.lit_bridge.lit_bridge_dec_collage_sort.
Proof.
  unfold Spec.lit_bridge.lit_bridge_dec_collage_sort.
  intros. apply b1_dec_sort.
Qed.

Lemma lit_bridge_dec_collage_provable_proof : Spec.lit_bridge.lit_bridge_dec_collage_provable.
Proof.
  unfold Spec.lit_bridge.lit_bridge_dec_collage_provable.
  intros. apply b1_dec_prov.
Qed.

