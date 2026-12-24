(* Proofs for piece base-typeside-read. Statements: Spec/base_typeside_read.v
  . Proved here: ts_read_ok, ts_read_bad, read_eq_ok_ctx.
   Not yet proved (no <thm>_proof in this file): infer_ok_exact,
   infer_err_holds, read_eq_ok_unique, read_eq_err_holds. Plan: infer
   soundness and completeness by induction on the raw term (needs the
   nested fixpoints of infer unfolded through a helper with the same
   body), then read_eq_err_holds (needs NoDup from first_dup_var and the
   completeness of pair_typings), then read_eq_ok_unique (same
   completeness, plus dedup of typing_eqb, which needs a reflexivity
   lemma for term_eqb; base_term.v states it but does not prove it). *)

From Stdlib Require Import List Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_typeside_check Spec.base_typeside_read
  Proofs.base_term Proofs.base_typeside_check.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* read_eqs: the list reader.                                          *)
(* ------------------------------------------------------------------ *)

Lemma read_eqs_ok_spec :
  forall (N Obj : Type)
         (N_eq_dec : forall x y : N, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (parse : N -> N -> option Obj) (S : base_sig N (cql_sym N N))
         (es : list (req N)) (qs : list (ts_eq N N (cql_sym N N) Obj)),
    read_eqs N Obj N_eq_dec Obj_eq_dec parse S es = inl qs ->
    Forall2 (fun e q => read_eq N Obj N_eq_dec Obj_eq_dec parse S e = rd_ok q)
            es qs.
Proof.
  intros N Obj Ned Oed parse S es.
  induction es as [|e es IH]; intros qs H; simpl in H.
  - injection H as <-. constructor.
  - destruct (read_eq N Obj Ned Oed parse S e) as [q|w] eqn:Hq; [|discriminate].
    destruct (read_eqs N Obj Ned Oed parse S es) as [qs'|bad] eqn:Hs;
      [|discriminate].
    injection H as <-. constructor; [exact Hq | exact (IH _ eq_refl)].
Qed.

Lemma read_eqs_err_spec :
  forall (N Obj : Type)
         (N_eq_dec : forall x y : N, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (parse : N -> N -> option Obj) (S : base_sig N (cql_sym N N))
         (es : list (req N)) (e : req N) (w : read_reason N),
    read_eqs N Obj N_eq_dec Obj_eq_dec parse S es = inr (e, w) ->
    In e es /\ read_eq N Obj N_eq_dec Obj_eq_dec parse S e = rd_err w.
Proof.
  intros N Obj Ned Oed parse S es.
  induction es as [|e0 es IH]; intros e w H; simpl in H.
  - discriminate.
  - destruct (read_eq N Obj Ned Oed parse S e0) as [q|w0] eqn:Hq.
    + destruct (read_eqs N Obj Ned Oed parse S es) as [qs'|bad] eqn:Hs;
        [discriminate|].
      destruct (IH e w H) as [Hin Hr].
      split; [right; exact Hin | exact Hr].
    + injection H as <- <-. split; [left; reflexivity | exact Hq].
Qed.

(* ------------------------------------------------------------------ *)
(* ts_read_ok and ts_read_bad.                                         *)
(* ------------------------------------------------------------------ *)

Lemma ts_read_ok_proof : ts_read_ok.
Proof.
  unfold ts_read_ok. intros N Obj Ned Oed parse lit T H.
  unfold ts_read in H.
  destruct (read_eqs N Obj Ned Oed parse (lit_sig lit) (rl_eqs lit)) as [qs|bad]
    eqn:Hr.
  - simpl in H. injection H as <-. simpl. split; [reflexivity|].
    exists qs. split; [reflexivity|].
    exact (read_eqs_ok_spec N Obj Ned Oed parse (lit_sig lit) (rl_eqs lit) qs Hr).
  - destruct bad as [e w]. simpl in H. discriminate.
Qed.

Lemma ts_read_bad_proof : ts_read_bad.
Proof.
  unfold ts_read_bad. intros N Obj Ned Oed parse lit e w H.
  unfold ts_read in H.
  destruct (read_eqs N Obj Ned Oed parse (lit_sig lit) (rl_eqs lit)) as [qs|bad]
    eqn:Hr.
  - simpl in H. discriminate.
  - destruct bad as [e' w']. simpl in H. injection H as <- <-.
    exact (read_eqs_err_spec N Obj Ned Oed parse (lit_sig lit) (rl_eqs lit) _ _ Hr).
Qed.

(* ------------------------------------------------------------------ *)
(* Helpers: membership in dedup, and in the pair typings.              *)
(* ------------------------------------------------------------------ *)

Lemma dedup_in_gen : forall (A : Type) (eqb : A -> A -> bool)
  (go : list A -> list A -> list A),
  (forall seen l, go seen l = match l with
     | [] => []
     | x :: l' => if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
     end) ->
  forall l seen x, In x (go seen l) -> In x l.
Proof.
  intros A eqb go Hgo l. induction l as [|y l IH]; intros seen x H.
  - rewrite Hgo in H. simpl in H. contradiction.
  - rewrite Hgo in H.
    case_eq (existsb (eqb y) seen); intros E; rewrite E in H; simpl in H.
    + right. exact (IH seen x H).
    + destruct H as [H|H]; [left; exact H | right; exact (IH _ x H)].
Qed.

Lemma dedup_in : forall (A : Type) (eqb : A -> A -> bool) (l : list A) (x : A),
  In x (dedup eqb l) -> In x l.
Proof.
  intros A eqb l x H. unfold dedup in H.
  refine (dedup_in_gen A eqb _ _ l [] x H).
  intros seen l'. destruct l'; reflexivity.
Qed.

Lemma put_all_nil_r : forall (N : Type) (a : list (option N)),
  put_all N a [] = a.
Proof. intros N a. destruct a; reflexivity. Qed.

(* A complete assignment gives the context's names, and its sorts agree
   with every written sort. *)
Lemma full_ctx : forall (N : Type) (ctx : list (N * option N))
                        (a : list (option N)) (c : list (N * N)),
  asg_full N (map fst ctx) (put_all N a (map snd ctx)) = Some c ->
  map fst c = map fst ctx /\
  Forall2 (fun p w => forall s, snd w = Some s -> snd p = s) c ctx.
Proof.
  intros N ctx. induction ctx as [|[n w] ctx IH]; intros a c H.
  - destruct a as [|x a']; simpl in H.
    + injection H as <-. split; [reflexivity | constructor].
    + discriminate.
  - destruct a as [|x a']; simpl in H; [discriminate|].
    destruct w as [s0|].
    + simpl in H.
      case_eq (asg_full N (map fst ctx) (put_all N a' (map snd ctx))).
      2: { intros Hf. rewrite Hf in H. discriminate. }
      intros c' Hf. rewrite Hf in H. simpl in H. injection H as <-.
      destruct (IH a' c' Hf) as [Hn Hr].
      split; [simpl; f_equal; exact Hn|].
      constructor; [|exact Hr].
      intros s Hs. simpl in Hs. injection Hs as <-. reflexivity.
    + destruct x as [s1|]; [|simpl in H; discriminate].
      simpl in H.
      case_eq (asg_full N (map fst ctx) (put_all N a' (map snd ctx))).
      2: { intros Hf. rewrite Hf in H. discriminate. }
      intros c' Hf. rewrite Hf in H. simpl in H. injection H as <-.
      destruct (IH a' c' Hf) as [Hn Hr].
      split; [simpl; f_equal; exact Hn|].
      constructor; [|exact Hr].
      intros s Hs. simpl in Hs. discriminate.
Qed.

(* A typing of the pair of sides, in pair_typings, comes from a typing
   of each side whose variable sorts put together give the context. *)
Lemma pair_asg : forall (N Obj : Type)
    (Ned : forall x y : N, {x = y} + {x <> y})
    (Oed : forall x y : Obj, {x = y} + {x <> y})
    (names : list N) (written : list (option N)) (exp : option N)
    (lhs rhs : list (typing N Obj)) c t1 t2 s,
  In (c, t1, t2, s) (pair_typings N Obj Ned Oed names written exp lhs rhs) ->
  exists a1 a2, asg_full N names (put_all N (put_all N a1 a2) written) = Some c.
Proof.
  intros N Obj Ned Oed names written exp lhs rhs c t1 t2 s H.
  unfold pair_typings in H. apply dedup_in in H.
  apply in_flat_map in H. destruct H as [p [Hp Hq]].
  apply in_flat_map in Hq. destruct Hq as [q [Hq Hin]].
  destruct p as [[t1' a1] s1]. destruct q as [[t2' a2] s2].
  exists a1, a2.
  revert Hin.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b eqn:?
         end.
  all: try (destruct (asg_full N names (put_all N (put_all N a1 a2) written))
              as [c0|] eqn:Hf).
  all: intro Hin; simpl in Hin.
  all: try contradiction.
  all: try (destruct Hin as [Hin|[]]; injection Hin as <- _ _ _; reflexivity).
Qed.

(* What a successful read_eq went through. *)
Lemma read_eq_unfold : forall (N Obj : Type)
    (Ned : forall x y : N, {x = y} + {x <> y})
    (Oed : forall x y : Obj, {x = y} + {x <> y})
    (parse : N -> N -> option Obj) (S : base_sig N (cql_sym N N))
    (e : req N) (q : ts_eq N N (cql_sym N N) Obj),
  read_eq N Obj Ned Oed parse S e = rd_ok q ->
  exists lhs rhs c t1 t2 s,
    infer N Obj Ned Oed parse S (map fst (req_ctx e)) (map snd (req_ctx e))
          None (req_lhs e) = rd_ok lhs /\    infer N Obj Ned Oed parse S (map fst (req_ctx e)) (map snd (req_ctx e))
          (match lhs with [y] => Some (snd y) | _ => None end) (req_rhs e)
      = rd_ok rhs /\    pair_typings N Obj Ned Oed (map fst (req_ctx e)) (map snd (req_ctx e))
          (match lhs with [y] => Some (snd y) | _ => None end) lhs rhs
      = [(c, t1, t2, s)] /\    q = Build_ts_eq c t1 t2.
Proof.
  intros N Obj Ned Oed parse S e q H.
  unfold read_eq in H. cbv zeta in H.
  destruct (first_dup_var N (option N) Ned [] (req_ctx e)) as [x|] eqn:Hd;
    [simpl in H; discriminate|].
  destruct (infer N Obj Ned Oed parse S (map fst (req_ctx e))
               (map snd (req_ctx e)) None (req_lhs e)) as [lhs|w1] eqn:Hl;
    [|simpl in H; discriminate].
  destruct lhs as [|y1 lhs'] eqn:Elhs; [simpl in H; discriminate|].
  destruct (infer N Obj Ned Oed parse S (map fst (req_ctx e))
               (map snd (req_ctx e))
               (match y1 :: lhs' with [y] => Some (snd y) | _ => None end)
               (req_rhs e)) as [rhs|w2] eqn:Hr;
    [|simpl in H; discriminate].
  destruct rhs as [|y2 rhs'] eqn:Erhs; [simpl in H; discriminate|].
  destruct (pair_typings N Obj Ned Oed (map fst (req_ctx e))
               (map snd (req_ctx e))
               (match y1 :: lhs' with [y] => Some (snd y) | _ => None end)
               (y1 :: lhs') (y2 :: rhs')) as [|p ps] eqn:Hp;
    [simpl in H; discriminate|].
  destruct p as [[[c t1] t2] s0].
  destruct ps as [|p2 ps]; [|simpl in H; discriminate].
  simpl in H. injection H as <-.
  exists (y1 :: lhs'), (y2 :: rhs'), c, t1, t2, s0.
  split; [reflexivity|].
  split; [exact Hr|].
  split; [exact Hp|reflexivity].
Qed.

Lemma read_eq_ok_ctx_proof : read_eq_ok_ctx.
Proof.
  unfold read_eq_ok_ctx. intros N Obj Ned Oed parse S e q H.
  destruct (read_eq_unfold N Obj Ned Oed parse S e q H)
    as (lhs & rhs & c & t1 & t2 & s & _ & _ & Hp & Hq).
  subst q. simpl.
  destruct (pair_asg N Obj Ned Oed (map fst (req_ctx e)) (map snd (req_ctx e))
                     (match lhs with [y] => Some (snd y) | _ => None end)
                     lhs rhs c t1 t2 s) as (a1 & a2 & Hf).
  { rewrite Hp. left. reflexivity. }
  exact (full_ctx N (req_ctx e) (put_all N a1 a2) c Hf).
Qed.

(* ------------------------------------------------------------------ *)
(* Small lemmas.                                                       *)
(* ------------------------------------------------------------------ *)

Lemma dedup_in_rev_gen : forall (A : Type) (eqb : A -> A -> bool)
  (Hc : forall a b, eqb a b = true <-> a = b)
  (go : list A -> list A -> list A),
  (forall seen l, go seen l = match l with
     | [] => []
     | x :: l' => if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
     end) ->
  forall l seen x, In x l -> In x (go seen l) \/ In x seen.
Proof.
  intros A eqb Hc go Hgo l. induction l as [|y l IH]; intros seen x H.
  - destruct H.
  - rewrite Hgo.
    case_eq (existsb (eqb y) seen); intros E.
    + destruct H as [H|H].
      * right. subst y. apply existsb_exists in E. destruct E as [z [Hz Hb]].
        apply Hc in Hb. subst z. exact Hz.
      * exact (IH seen x H).
    + destruct H as [H|H].
      * left. left. exact H.
      * destruct (IH (y :: seen) x H) as [H1|[H1|H1]].
        -- left. right. exact H1.
        -- left. left. exact H1.
        -- right. exact H1.
Qed.

Lemma dedup_in_rev : forall (A : Type) (eqb : A -> A -> bool)
  (Hc : forall a b, eqb a b = true <-> a = b) (l : list A) (x : A),
  In x l -> In x (dedup eqb l).
Proof.
  intros A eqb Hc l x H. unfold dedup.
  match goal with |- In x (?g [] l) =>
    destruct (dedup_in_rev_gen A eqb Hc g
      ltac:(intros seen l'; destruct l'; reflexivity) l [] x H) as [h|[]];
    exact h
  end.
Qed.

Lemma mem_dec_iff : forall (N : Type) (Ned : forall x y : N, {x = y} + {x <> y})
  (x : N) (l : list N), mem_dec Ned x l = true <-> In x l.
Proof.
  intros N Ned x l. induction l as [|y l IH]; simpl.
  - split; [discriminate | contradiction].
  - destruct (Ned x y) as [e|n].
    + split; [intros _; left; congruence | reflexivity].
    + rewrite IH. split; [intros H; right; exact H|].
      intros [H|H]; [congruence | exact H].
Qed.

Lemma asg_eqb_iff : forall (N : Type) (Ned : forall x y : N, {x = y} + {x <> y})
  (a b : asg N), asg_eqb N Ned a b = true <-> a = b.
Proof.
  intros N Ned a. induction a as [|x a IH]; intros [|y b]; simpl;
    try (split; congruence).
  destruct x as [s|], y as [t|]; try (split; congruence).
  - destruct (Ned s t) as [e|n]; [|split; [discriminate|congruence]].
    subst t. rewrite IH. split; congruence.
  - rewrite IH. split; congruence.
Qed.

Lemma typing_eqb_iff : forall (N Obj : Type)
  (Ned : forall x y : N, {x = y} + {x <> y})
  (Oed : forall x y : Obj, {x = y} + {x <> y}) (x y : typing N Obj),
  typing_eqb N Obj Ned Oed x y = true <-> x = y.
Proof.
  intros N Obj Ned Oed [[t a] s] [[t' a'] s']. unfold typing_eqb.
  rewrite !Bool.andb_true_iff.
  unfold tm_eqb.
  rewrite (term_eqb_correct_proof N N (cql_sym N N) Empty_set Empty_set
    Empty_set Empty_set Obj Ned Ned (csym_eq_dec N Ned) empty_eq_dec
    empty_eq_dec empty_eq_dec empty_eq_dec Oed t t').
  rewrite (asg_eqb_iff N Ned a a').
  destruct (Ned s s') as [e|n]; split.
  - intros [[H1 H2] _]. congruence.
  - intros H. injection H as H1 H2 H3. split; [split; congruence | reflexivity].
  - intros [[H1 H2] H3]. discriminate.
  - intros H. injection H as H1 H2 H3. congruence.
Qed.

Lemma agreeb_none_l : forall (N : Type) (Ned : forall x y : N, {x = y} + {x <> y})
  (names : list N) (w : asg N), agreeb N Ned (asg_none N names) w = true.
Proof.
  intros N Ned names. induction names as [|n names IH]; intros [|v w]; simpl;
    try reflexivity.
  apply IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Induction on raw terms with the hypothesis on every argument.       *)
(* ------------------------------------------------------------------ *)

Fixpoint rterm_ind' (N : Type) (P : rterm N -> Prop)
  (Ha : forall h args, Forall P args -> P (r_app h args))
  (Hb : forall t ty, P (r_ann t ty)) (r : rterm N) : P r :=
  match r as r0 return P r0 with
  | r_app h args =>
      Ha h args
        ((fix G (l : list (rterm N)) : Forall P l :=
            match l as l0 return Forall P l0 with
            | [] => Forall_nil P
            | a :: l' => Forall_cons a (rterm_ind' N P Ha Hb a) (G l')
            end) args)
  | r_ann t ty => Hb t ty
  end.

Lemma rsub_trans : forall (N : Type) (a b c : rterm N),
  rsub N b c -> rsub N a b -> rsub N a c.
Proof.
  intros N a b c H. induction H as [|r' h args u Hin Hs IH]; intros Hab.
  - exact Hab.
  - apply (rsub_arg N a h args u Hin). apply IH. exact Hab.
Qed.

(* ------------------------------------------------------------------ *)
(* The pieces of infer, as functions of the recursive call.            *)
(* ------------------------------------------------------------------ *)

Local Open Scope bool_scope.

Section Inf.
  Variables N Obj : Type.
  Variable Ned : forall x y : N, {x = y} + {x <> y}.
  Variable Oed : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : N -> N -> option Obj.
  Variable S : base_sig N (cql_sym N N).
  Variable names : list N.
  Variable written : asg N.

  Local Abbreviation tp := (typing N Obj).
  Local Abbreviation INF := (infer N Obj Ned Oed parse S names written).
  Local Abbreviation TYPED := (typed N Obj Ned parse S names written).

  Definition bare (args : list (rterm N)) : bool :=
    match args with [] => true | _ => false end.

  Definition go_f (inf : option N -> rterm N -> rd N (list tp)) (r : rterm N)
      : list (rterm N) -> list N -> list (list tp) -> rd N (list (list tp)) :=
    fix go (us : list (rterm N)) (ds : list N) (l : list (list tp)) {struct us}
      : rd N (list (list tp)) :=
    match us with
    | [] => rd_ok l
    | u :: us' =>
        match ds with
        | [] => rd_err (rr_too_many_args r)
        | d :: ds' =>
            match inf (Some d) u with
            | rd_err w => rd_err w
            | rd_ok z =>
                go us' ds'
                  (flat_map
                     (fun old =>
                        map (fun y => old ++ [y])
                          (filter (fun y => if Ned (snd y) d then true else false) z))
                     l)
            end
        end
    end.

  Definition over_f (inf : option N -> rterm N -> rd N (list tp))
      (exp : option N) (h : N) (args : list (rterm N))
      : list (cql_sym N N * (list N * N)) -> rd N (list tp) :=
    fix over_syms (es : list (cql_sym N N * (list N * N))) {struct es}
      : rd N (list tp) :=
    match es with
    | [] => rd_ok []
    | (ss, (dom, cod)) :: es' =>
        if Ned (fst ss) h then
          match go_f inf (r_app h args) args dom [[]] with
          | rd_err w => rd_err w
          | rd_ok l =>
              match over_syms es' with
              | rd_err w => rd_err w
              | rd_ok rest =>
                  rd_ok (sym_typings N Obj Ned names written exp args ss dom cod l
                         ++ rest)
              end
          end
        else over_syms es'
    end.

  Definition step1_f (exp : option N) (h : N) (args : list (rterm N)) : list tp :=
    if mem_dec Ned h names && bare args then
      match exp with
      | Some s =>
          if agreeb N Ned (asg_single N Ned names h s) written
          then [(t_var h, asg_single N Ned names h s, s)] else []
      | None =>
          map (fun ty => (t_var h, asg_single N Ned names h ty, ty)) (sig_sorts S)
      end
    else [].

  Definition step2_f (inf : option N -> rterm N -> rd N (list tp))
      (exp : option N) (h : N) (args : list (rterm N)) : rd N (list tp) :=
    if mem_dec Ned h names && bare args then rd_ok []
    else over_f inf exp h args (sig_syms S).

  Definition prim_f (exp : option N) (h : N) (args : list (rterm N))
      (found : list tp) : list tp :=
    if bare args && negb (mem_dec Ned h names)
       && (match found with [] => true | _ => false end) then
      match exp with
      | Some s =>
          if mem_dec Ned s (sig_sorts S) then
            match parse s h with
            | Some o => [(t_obj o s, asg_none N names, s)]
            | None => []
            end
          else []
      | None => []
      end
    else [].

  Definition app_f (inf : option N -> rterm N -> rd N (list tp))
      (exp : option N) (h : N) (args : list (rterm N)) : rd N (list tp) :=
    match step2_f inf exp h args with
    | rd_err w => rd_err w
    | rd_ok c2 =>
        rd_ok (dedup (typing_eqb N Obj Ned Oed)
                 ((step1_f exp h args ++ c2)
                  ++ prim_f exp h args (step1_f exp h args ++ c2)))
    end.

  Definition ann_f (exp : option N) (t ty : N) : rd N (list tp) :=
    if mem_dec Ned ty (sig_sorts S) then
      match parse ty t with
      | None => rd_err (rr_parse t ty)
      | Some o =>
          rd_ok (if exp_ok N Ned exp ty then [(t_obj o ty, asg_none N names, ty)]
                 else [])
      end
    else rd_err (rr_annot_not_type t ty).

  Lemma infer_app : forall exp h args,
    INF exp (r_app h args) = app_f INF exp h args.
  Proof. intros. reflexivity. Qed.

  Lemma infer_ann : forall exp t ty,
    INF exp (r_ann t ty) = ann_f exp t ty.
  Proof. intros. reflexivity. Qed.


  Definition okiff (inf : option N -> rterm N -> rd N (list tp)) (u : rterm N)
    : Prop :=
    forall e z, inf e u = rd_ok z -> forall y, In y z <-> TYPED e u y.

  Definition ext (d : N) (z : list tp) (l : list (list tp)) : list (list tp) :=
    flat_map
      (fun old =>
         map (fun y => old ++ [y])
           (filter (fun y => if Ned (snd y) d then true else false) z))
      l.

  Lemma go_f_nil : forall inf r ds l, go_f inf r [] ds l = rd_ok l.
  Proof. reflexivity. Qed.

  Lemma go_f_cons : forall inf r u us ds l,
    go_f inf r (u :: us) ds l =
    match ds with
    | [] => rd_err (rr_too_many_args r)
    | d :: ds' =>
        match inf (Some d) u with
        | rd_err w => rd_err w
        | rd_ok z => go_f inf r us ds' (ext d z l)
        end
    end.
  Proof. reflexivity. Qed.

  Lemma over_f_nil : forall inf exp h args, over_f inf exp h args [] = rd_ok [].
  Proof. reflexivity. Qed.

  Lemma over_f_cons : forall inf exp h args ss dom cod es,
    over_f inf exp h args ((ss, (dom, cod)) :: es) =
    if Ned (fst ss) h then
      match go_f inf (r_app h args) args dom [[]] with
      | rd_err w => rd_err w
      | rd_ok l =>
          match over_f inf exp h args es with
          | rd_err w => rd_err w
          | rd_ok rest =>
              rd_ok (sym_typings N Obj Ned names written exp args ss dom cod l
                     ++ rest)
          end
      end
    else over_f inf exp h args es.
  Proof. reflexivity. Qed.

  Lemma go_ok : forall inf r us ds l0 l,
    (forall u, In u us -> okiff inf u) ->
    go_f inf r us ds l0 = rd_ok l ->
    length us <= length ds /\
    forall o, In o l <-> exists old outs, In old l0 /\ o = old ++ outs /\
      Forall2 (fun ad y => TYPED (Some (snd ad)) (fst ad) y /\ snd y = snd ad)
              (combine us ds) outs.
  Proof.
    intros inf r us. induction us as [|u us IH]; intros ds l0 l Hu H.
    - rewrite go_f_nil in H. injection H as <-.
      split; [simpl; lia|]. intros o. split.
      + intros Ho. exists o, []. rewrite app_nil_r.
        split; [exact Ho|]. split; [reflexivity|]. constructor.
      + intros (old & outs & Hold & Ho & HF). simpl in HF.
        inversion HF; subst. rewrite app_nil_r. exact Hold.
    - rewrite go_f_cons in H.
      destruct ds as [|d ds]; [discriminate|].
      destruct (inf (Some d) u) as [z|w] eqn:Hi; [|discriminate].
      destruct (IH ds _ l (fun u' Hin => Hu u' (or_intror Hin)) H)
        as [Hlen Hiff].
      assert (Hz : forall y, In y z <-> TYPED (Some d) u y)
        by exact (Hu u (or_introl eq_refl) _ _ Hi).
      split; [simpl; lia|].
      intros o. rewrite Hiff. split.
      + intros (old1 & outs' & H1 & H2 & H3).
        unfold ext in H1. apply in_flat_map in H1 as [old [Hold H1]].
        apply in_map_iff in H1 as [y [Hy H1]].
        apply filter_In in H1 as [Hyz Hyd].
        exists old, (y :: outs'). split; [exact Hold|]. split.
        * subst. rewrite <- app_assoc. reflexivity.
        * simpl. constructor; [|exact H3]. split; [apply Hz; exact Hyz|].
          simpl. destruct (Ned (snd y) d) as [e|n]; [exact e | discriminate].
      + intros (old & outs & Hold & Ho & HF). simpl in HF.
        inversion HF as [|x0 y0 l1 l2 Hr HF']; subst.
        destruct Hr as [Hty Hsnd]. simpl in Hsnd.
        exists (old ++ [y0]), l2. split.
        * unfold ext. apply in_flat_map. exists old. split; [exact Hold|].
          apply in_map_iff. exists y0. split; [reflexivity|].
          apply filter_In. split; [apply Hz; exact Hty|].
          destruct (Ned (snd y0) d) as [e|n]; [reflexivity | congruence].
        * split; [rewrite <- app_assoc; reflexivity | exact HF'].
  Qed.

  Lemma go_err : forall inf r us ds l0 w,
    go_f inf r us ds l0 = rd_err w ->
    (w = rr_too_many_args r /\ length ds < length us) \/
    (exists u, In u us /\ exists e, inf e u = rd_err w).
  Proof.
    intros inf r us. induction us as [|u us IH]; intros ds l0 w H.
    - rewrite go_f_nil in H. discriminate.
    - rewrite go_f_cons in H.
      destruct ds as [|d ds].
      + injection H as <-. left. split; [reflexivity | simpl; lia].
      + destruct (inf (Some d) u) as [z|w'] eqn:Hi.
        * destruct (IH _ _ _ H) as [[E L]|[u' [Hin He]]].
          -- left. split; [exact E | simpl; lia].
          -- right. exists u'. split; [right; exact Hin | exact He].
        * injection H as <-. right. exists u. split; [left; reflexivity|].
          exists (Some d). exact Hi.
  Qed.

  Lemma over_ok : forall inf exp h args es res,
    over_f inf exp h args es = rd_ok res ->
    (forall ss dom cod, In (ss, (dom, cod)) es -> fst ss = h ->
       exists l, go_f inf (r_app h args) args dom [[]] = rd_ok l) /\
    (forall y, In y res <-> exists ss dom cod l,
       In (ss, (dom, cod)) es /\ fst ss = h /\
       go_f inf (r_app h args) args dom [[]] = rd_ok l /\
       In y (sym_typings N Obj Ned names written exp args ss dom cod l)).
  Proof.
    intros inf exp h args es.
    induction es as [|[ss [dom cod]] es IH]; intros res H.
    - rewrite over_f_nil in H. injection H as <-. split.
      + intros ss dom cod [].
      + intros y. split; [intros [] | intros (ss & dom & cod & l & [] & _)].
    - rewrite over_f_cons in H.
      destruct (Ned (fst ss) h) as [e|n].
      + destruct (go_f inf (r_app h args) args dom [[]]) as [l|w] eqn:Hg;
          [|discriminate].
        destruct (over_f inf exp h args es) as [rest|w] eqn:Ho; [|discriminate].
        injection H as <-.
        destruct (IH rest eq_refl) as [IH1 IH2]. split.
        * intros ss' dom' cod' [Hin|Hin] Hf.
          -- injection Hin as <- <- <-. exists l. exact Hg.
          -- exact (IH1 _ _ _ Hin Hf).
        * intros y. rewrite in_app_iff, IH2. split.
          -- intros [Hy|(ss' & dom' & cod' & l' & Hin & Hf & Hg' & Hy)].
             ++ exists ss, dom, cod, l. repeat split; [left; reflexivity|exact e|exact Hg|exact Hy].
             ++ exists ss', dom', cod', l'. repeat split; [right; exact Hin|exact Hf|exact Hg'|exact Hy].
          -- intros (ss' & dom' & cod' & l' & [Hin|Hin] & Hf & Hg' & Hy).
             ++ injection Hin as <- <- <-. rewrite Hg in Hg'.
                injection Hg' as <-. left. exact Hy.
             ++ right. exists ss', dom', cod', l'. repeat split; assumption.
      + destruct (IH res H) as [IH1 IH2]. split.
        * intros ss' dom' cod' [Hin|Hin] Hf.
          -- injection Hin as <- <- <-. contradiction.
          -- exact (IH1 _ _ _ Hin Hf).
        * intros y. rewrite IH2. split.
          -- intros (ss' & dom' & cod' & l' & Hin & Hf & Hg' & Hy).
             exists ss', dom', cod', l'. repeat split; try assumption.
             right. exact Hin.
          -- intros (ss' & dom' & cod' & l' & [Hin|Hin] & Hf & Hg' & Hy).
             ++ injection Hin as <- <- <-. contradiction.
             ++ exists ss', dom', cod', l'. repeat split; assumption.
  Qed.

  Lemma over_err : forall inf exp h args es w,
    over_f inf exp h args es = rd_err w ->
    exists ss dom cod, In (ss, (dom, cod)) es /\ fst ss = h /\
      go_f inf (r_app h args) args dom [[]] = rd_err w.
  Proof.
    intros inf exp h args es.
    induction es as [|[ss [dom cod]] es IH]; intros w H.
    - rewrite over_f_nil in H. discriminate.
    - rewrite over_f_cons in H.
      destruct (Ned (fst ss) h) as [e|n].
      + destruct (go_f inf (r_app h args) args dom [[]]) as [l|w'] eqn:Hg.
        * destruct (over_f inf exp h args es) as [rest|w'] eqn:Ho; [discriminate|].
          injection H as <-. destruct (IH _ eq_refl) as (ss' & dom' & cod' & Hin & Hf & Hg').
          exists ss', dom', cod'. repeat split; [right; exact Hin|exact Hf|exact Hg'].
        * injection H as <-. exists ss, dom, cod. repeat split; [left; reflexivity|exact e|exact Hg].
      + destruct (IH _ H) as (ss' & dom' & cod' & Hin & Hf & Hg').
        exists ss', dom', cod'. repeat split; [right; exact Hin|exact Hf|exact Hg'].
  Qed.


  Lemma bare_nil : forall args : list (rterm N), bare args = true -> args = [].
  Proof. intros [|a args]; [reflexivity | discriminate]. Qed.

  Lemma var_bare_iff : forall h args,
    mem_dec Ned h names && bare args = true <-> (In h names /\ args = []).
  Proof.
    intros h args. rewrite Bool.andb_true_iff, mem_dec_iff. split.
    - intros [H1 H2]. split; [exact H1 | apply bare_nil; exact H2].
    - intros [H1 H2]. subst. split; [exact H1 | reflexivity].
  Qed.

  Definition Tsym (exp : option N) (h : N) (args : list (rterm N)) (y : tp)
    : Prop :=
    exists ss dom cod outs a0,
      In (ss, (dom, cod)) (sig_syms S) /\ fst ss = h /\
      length args <= length dom /\
      Forall2 (fun ad y => TYPED (Some (snd ad)) (fst ad) y /\ snd y = snd ad)
              (combine args dom) outs /\
      merge_args N Ned names written (map (fun y => snd (fst y)) outs) = Some a0 /\
      exp_ok N Ned exp cod = true /\
      agreeb N Ned (arg_heads N Ned names args dom a0) written = true /\
      y = (t_sym ss (map (fun y => fst (fst y)) outs),
           arg_heads N Ned names args dom a0, cod).

  Definition one_typing (exp : option N) (args : list (rterm N)) (ss : cql_sym N N)
      (dom : list N) (cod : N) (outcome : list tp) : list tp :=
    match merge_args N Ned names written (map (fun y => snd (fst y)) outcome) with
    | None => []
    | Some a0 =>
        let a := arg_heads N Ned names args dom a0 in
        if exp_ok N Ned exp cod && agreeb N Ned a written
        then [(t_sym ss (map (fun y => fst (fst y)) outcome), a, cod)]
        else []
    end.

  Lemma sym_typings_in : forall exp args ss dom cod l y,
    In y (sym_typings N Obj Ned names written exp args ss dom cod l) <->
    exists outcome, In outcome l /\ In y (one_typing exp args ss dom cod outcome).
  Proof.
    intros exp args ss dom cod l y. unfold sym_typings, one_typing.
    rewrite in_flat_map. split; intros (o & H1 & H2); exists o; split; assumption.
  Qed.

  Lemma one_typing_in : forall exp args ss dom cod outs y,
    In y (one_typing exp args ss dom cod outs) <->
    exists a0,
      merge_args N Ned names written (map (fun y => snd (fst y)) outs) = Some a0 /\
      exp_ok N Ned exp cod = true /\
      agreeb N Ned (arg_heads N Ned names args dom a0) written = true /\
      y = (t_sym ss (map (fun y => fst (fst y)) outs),
           arg_heads N Ned names args dom a0, cod).
  Proof.
    intros exp args ss dom cod outs y. unfold one_typing.
    destruct (merge_args N Ned names written (map (fun y => snd (fst y)) outs))
      as [a0|] eqn:Hm.
    - cbv zeta.
      destruct (exp_ok N Ned exp cod
                && agreeb N Ned (arg_heads N Ned names args dom a0) written)
        eqn:Hc.
      + apply Bool.andb_true_iff in Hc as [Hc1 Hc2]. split.
        * intros [<-|[]]. exists a0. repeat split; assumption.
        * intros (a1 & Hm1 & _ & _ & ->). left. injection Hm1 as <-. reflexivity.
      + split; [intros [] |].
        intros (a1 & Hm1 & H1 & H2 & _). injection Hm1 as <-.
        rewrite H1, H2 in Hc. discriminate.
    - split; [intros [] |].
      intros (a1 & Hm1 & _). discriminate.
  Qed.

  Lemma step2_char : forall inf exp h args c2,
    (forall u, In u args -> okiff inf u) ->
    step2_f inf exp h args = rd_ok c2 ->
    forall y, In y c2 <->
      (mem_dec Ned h names && bare args = false /\ Tsym exp h args y).
  Proof.
    intros inf exp h args c2 Hu H y. unfold step2_f in H.
    destruct (mem_dec Ned h names && bare args) eqn:Hb.
    - injection H as <-. split; [intros [] | intros [Hc _]; discriminate].
    - destruct (over_ok _ _ _ _ _ _ H) as [O1 O2].
      rewrite O2. split.
      + intros (ss & dom & cod & l & Hin & Hf & Hg & Hy).
        split; [reflexivity|].
        destruct (go_ok _ _ _ _ _ _ Hu Hg) as [Hlen Hiff].
        apply sym_typings_in in Hy as [outcome [Hout Hy]].
        destruct (proj1 (Hiff outcome) Hout) as (old & outs & Hold & Ho & HF).
        destruct Hold as [<-|[]]. simpl in Ho. subst outcome.
        apply one_typing_in in Hy as (a0 & Hm & Hc1 & Hc2 & ->).
        exists ss, dom, cod, outs, a0. repeat split; assumption.
      + intros [_ (ss & dom & cod & outs & a0 & Hin & Hf & Hlen & HF & Hm & Hex
                   & Hag & Hy)].
        destruct (O1 ss dom cod Hin Hf) as [l Hg].
        exists ss, dom, cod, l. repeat split; try assumption.
        destruct (go_ok _ _ _ _ _ _ Hu Hg) as [_ Hiff].
        apply sym_typings_in. exists outs. split.
        * apply (proj2 (Hiff outs)). exists [], outs.
          split; [left; reflexivity|]. split; [reflexivity|exact HF].
        * apply one_typing_in. exists a0. repeat split; try assumption.
  Qed.

  Lemma Tsym_nil : forall ss dom cod h exp,
    In (ss, (dom, cod)) (sig_syms S) -> fst ss = h ->
    exp_ok N Ned exp cod = true ->
    Tsym exp h []
      (t_sym ss [], arg_heads N Ned names [] dom (asg_none N names), cod).
  Proof.
    intros ss dom cod h exp Hin Hf He.
    exists ss, dom, cod, [], (asg_none N names).
    repeat split; try assumption.
    - simpl. lia.
    - constructor.
    - destruct dom; simpl; apply agreeb_none_l.
  Qed.

  Lemma nvar : forall h args,
    mem_dec Ned h names && bare args = false -> ~ (In h names /\ args = []).
  Proof.
    intros h args Hb [Hh Ha].
    pose proof (proj2 (var_bare_iff h args) (conj Hh Ha)) as H.
    rewrite Hb in H. discriminate.
  Qed.

  Lemma prim_in : forall exp h args found y,
    In y (prim_f exp h args found) <->
    (bare args = true /\ mem_dec Ned h names = false /\ found = [] /\
     exists s o, exp = Some s /\ In s (sig_sorts S) /\ parse s h = Some o /\
       y = (t_obj o s, asg_none N names, s)).
  Proof.
    intros exp h args found y. unfold prim_f.
    destruct (bare args) eqn:Hba; simpl.
    2: { split; [intros [] | intros (H & _); discriminate]. }
    destruct (mem_dec Ned h names) eqn:Hm; simpl.
    1: { split; [intros [] | intros (_ & H & _); discriminate]. }
    destruct found as [|f fs]; simpl.
    2: { split; [intros [] | intros (_ & _ & H & _); discriminate]. }
    destruct exp as [s|].
    2: { split; [intros [] | intros (_ & _ & _ & s & o & H & _); discriminate]. }
    destruct (mem_dec Ned s (sig_sorts S)) eqn:Hs.
    - destruct (parse s h) as [o|] eqn:Hp.
      + split.
        * intros [<-|[]]. refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
          exists s, o. refine (conj eq_refl (conj _ (conj Hp eq_refl))).
          exact (proj1 (mem_dec_iff N Ned _ _) Hs).
        * intros (_ & _ & _ & s' & o' & He & Hin & Hp' & ->).
          injection He as <-. rewrite Hp in Hp'. injection Hp' as <-.
          left. reflexivity.
      + split; [intros [] |].
        intros (_ & _ & _ & s' & o' & He & Hin & Hp' & ->).
        injection He as <-. rewrite Hp in Hp'. discriminate.
    - split; [intros [] |].
      intros (_ & _ & _ & s' & o' & He & Hin & Hp' & ->).
      injection He as <-.
      pose proof (proj2 (mem_dec_iff N Ned _ _) Hin) as Hin'.
      rewrite Hs in Hin'. discriminate.
  Qed.

  Lemma step1_in : forall exp h args y,
    In y (step1_f exp h args) <->
    (In h names /\ args = [] /\
     ((exists s, exp = Some s /\
         agreeb N Ned (asg_single N Ned names h s) written = true /\
         y = (t_var h, asg_single N Ned names h s, s)) \/
      (exp = None /\ exists ty, In ty (sig_sorts S) /\
         y = (t_var h, asg_single N Ned names h ty, ty)))).
  Proof.
    intros exp h args y. unfold step1_f.
    destruct (mem_dec Ned h names && bare args) eqn:Hb.
    - apply var_bare_iff in Hb as [Hh Ha]. subst args.
      split.
      + intros Hy. refine (conj Hh (conj eq_refl _)).
        destruct exp as [s|].
        * destruct (agreeb N Ned (asg_single N Ned names h s) written) eqn:Hag;
            [|destruct Hy].
          destruct Hy as [<-|[]]. left. exists s. repeat split; assumption.
        * apply in_map_iff in Hy as [ty [<- Hty]]. right.
          split; [reflexivity|]. exists ty. split; [exact Hty | reflexivity].
      + intros (_ & _ & [(s & He & Hag & ->)|(He & ty & Hty & ->)]).
        * subst exp. rewrite Hag. left. reflexivity.
        * subst exp. apply in_map_iff. exists ty. split; [reflexivity | exact Hty].
    - split; [intros [] |].
      intros (Hh & Ha & _). subst args.
      pose proof (proj2 (var_bare_iff h []) (conj Hh eq_refl)) as H.
      rewrite Hb in H. discriminate.
  Qed.

  Theorem infer_ok_gen : forall r, okiff INF r.
  Proof.
    apply (rterm_ind' N (fun r => okiff INF r)).
    - intros h args HF exp l H y.
      assert (Hu : forall u, In u args -> okiff INF u)
        by (intros u Hin; exact (proj1 (Forall_forall _ _) HF u Hin)).
      rewrite infer_app in H. unfold app_f in H.
      destruct (step2_f INF exp h args) as [c2|w] eqn:H2; [|discriminate].
      injection H as <-.
      pose proof (step2_char _ _ _ _ _ Hu H2) as Hc2.
      split.
      + intros Hy. apply dedup_in in Hy.
        apply in_app_iff in Hy. destruct Hy as [Hy|Hy3].
        * apply in_app_iff in Hy. destruct Hy as [Hy1|Hy2].
          -- apply step1_in in Hy1 as (Hin & Ha & [(s & -> & Hag & ->)|(-> & ty & Hty & ->)]).
             ++ subst args. apply ty_var_exp; assumption.
             ++ subst args. apply ty_var_free; assumption.
          -- apply Hc2 in Hy2 as [Hb (ss & dom & cod & outs & a0 & Hin & Hf &
               Hlen & HF' & Hm & Hex & Hag & ->)].
             apply (ty_sym N Obj Ned parse S names written exp h args ss dom
                      cod outs a0); try assumption.
             apply nvar. exact Hb.
        * apply prim_in in Hy3 as (Hba & Hm & Hfound & s & o & -> & Hs & Hp & ->).
          apply bare_nil in Hba. subst args.
          apply ty_prim; try assumption.
          -- intros Hin.
             pose proof (proj2 (mem_dec_iff N Ned _ _) Hin) as Hin'.
             rewrite Hm in Hin'. discriminate.
          -- intros ss dom cod Hin Hf Hcs.
             assert (Hy2 : In (t_sym ss [], arg_heads N Ned names [] dom (asg_none N names), cod) c2).
             { apply Hc2. split.
               - rewrite Hm. reflexivity.
               - apply Tsym_nil; try assumption.
                 unfold exp_ok. destruct (Ned s cod) as [e|n]; [reflexivity|].
                 exfalso. apply n. symmetry. exact Hcs. }
             assert (Hn : In (t_sym ss [], arg_heads N Ned names [] dom (asg_none N names), cod)
                          (step1_f (Some s) h [] ++ c2))
               by (apply in_or_app; right; exact Hy2).
             rewrite Hfound in Hn. destruct Hn.
      + intros Ht. apply dedup_in_rev; [exact (typing_eqb_iff N Obj Ned Oed)|].
        inversion Ht as [x s Hx Hag Ee1 Ee2 Ee3 | x ty Hx Hty Ee1 Ee2 Ee3 | exp0 h0 args0 ss dom cod outs a0 HN Hin Hf Hlen HF' Hm Hex Hag Ee1 Ee2 Ee3 | exp0 text0 ty0 o0 Hs0 Hp0 He0 Ee1 Ee2 Ee3 | h0 s o Hnh Hs Hc Hp Ee1 Ee2 Ee3]; subst.
        * apply in_or_app. left. apply in_or_app. left.
          apply step1_in. split; [exact Hx|]. split; [reflexivity|].
          left. exists s. repeat split; assumption.
        * apply in_or_app. left. apply in_or_app. left.
          apply step1_in. split; [exact Hx|]. split; [reflexivity|].
          right. split; [reflexivity|]. exists ty. split; [exact Hty | reflexivity].
        * apply in_or_app. left. apply in_or_app. right.
          apply Hc2. split.
          -- destruct (mem_dec Ned (fst ss) names && bare args) eqn:Hb; [|reflexivity].
             exfalso. apply HN. apply var_bare_iff. exact Hb.
          -- exists ss, dom, cod, outs, a0. repeat split; assumption.
        * assert (Hm : mem_dec Ned h names = false).
          { destruct (mem_dec Ned h names) eqn:E; [|reflexivity].
            exfalso. apply Hnh. exact (proj1 (mem_dec_iff N Ned _ _) E). }
          assert (Hs1 : step1_f (Some s) h [] = []).
          { unfold step1_f. rewrite Hm. reflexivity. }
          assert (Hc2e : c2 = []).
          { destruct c2 as [|y' c2']; [reflexivity|].
            exfalso. assert (Hy' : In y' (y' :: c2')) by (left; reflexivity).
            apply Hc2 in Hy' as [_ (ss & dom & cod & outs & a0 & Hin & Hf & _ & _ & _ & Hex & _)].
            apply (Hc ss dom cod Hin Hf).
            unfold exp_ok in Hex.
            destruct (Ned s cod) as [e|n]; [symmetry; exact e | discriminate]. }
          subst c2. rewrite Hs1. apply in_or_app. right. apply prim_in.
          refine (conj eq_refl (conj Hm (conj eq_refl _))).
          exists s, o. exact (conj eq_refl (conj Hs (conj Hp eq_refl))).
    - intros t ty exp l H y.
      rewrite infer_ann in H. unfold ann_f in H.
      destruct (mem_dec Ned ty (sig_sorts S)) eqn:Hm; [|discriminate].
      destruct (parse ty t) as [o|] eqn:Hp; [|discriminate].
      injection H as <-. split.
      + intros Hy. destruct (exp_ok N Ned exp ty) eqn:He; [|destruct Hy].
        destruct Hy as [<-|[]].
        apply ty_ann; [exact (proj1 (mem_dec_iff N Ned _ _) Hm) | exact Hp | exact He].
      + intros Ht.
        inversion Ht as [x s Hx Hag Ee1 Ee2 Ee3 | x ty0 Hx Hty Ee1 Ee2 Ee3 | exp0 h0 args0 ss dom cod outs a0 HN Hin Hf Hlen HF' Hm0 Hex Hag Ee1 Ee2 Ee3 | exp0 text0 ty0 o0 Hs0 Hp0 He0 Ee1 Ee2 Ee3 | h0 s o0 Hnh Hs Hc Hp0 Ee1 Ee2 Ee3]; subst.
        rewrite Hp in Hp0. injection Hp0 as <-. rewrite He0. left. reflexivity.
  Qed.

  Lemma infer_reason_mono : forall u r w,
    rsub N u r -> infer_reason_holds N Obj parse S u w ->
    infer_reason_holds N Obj parse S r w.
  Proof.
    intros u r w Hs H. destruct w; simpl in H |- *; try exact H.
    - destruct H as [H1 H2]. split; [exact (rsub_trans N _ u r Hs H1) | exact H2].
    - destruct H as [H1 H2]. split; [exact (rsub_trans N _ u r Hs H1) | exact H2].
    - destruct H as [H1 H2]. split; [exact (rsub_trans N _ u r Hs H1) | exact H2].
  Qed.

  Theorem infer_err_gen : forall r exp w,
    INF exp r = rd_err w -> infer_reason_holds N Obj parse S r w.
  Proof.
    apply (rterm_ind' N (fun r => forall exp w,
             INF exp r = rd_err w -> infer_reason_holds N Obj parse S r w)).
    - intros h args HF exp w H.
      rewrite infer_app in H. unfold app_f in H.
      destruct (step2_f INF exp h args) as [c2|w'] eqn:H2; [discriminate|].
      injection H as <-.
      unfold step2_f in H2.
      destruct (mem_dec Ned h names && bare args); [discriminate|].
      destruct (over_err _ _ _ _ _ _ H2) as (ss & dom & cod & Hin & Hf & Hg).
      destruct (go_err _ _ _ _ _ _ Hg) as [[E L]|(u & Hu & e & He)].
      + rewrite E. simpl. split; [apply rsub_refl|].
        exists h, args. split; [reflexivity|].
        exists ss, dom, cod. repeat split; assumption.
      + pose proof (proj1 (Forall_forall _ _) HF u Hu) as IH.
        apply (infer_reason_mono u).
        * exact (rsub_arg N u h args u Hu (rsub_refl N u)).
        * exact (IH _ _ He).
    - intros t ty exp w H.
      rewrite infer_ann in H. unfold ann_f in H.
      destruct (mem_dec Ned ty (sig_sorts S)) eqn:Hm.
      + destruct (parse ty t) as [o|] eqn:Hp; [|injection H as <-].
        * discriminate.
        * simpl. split; [apply rsub_refl|]. split; [|exact Hp].
          exact (proj1 (mem_dec_iff N Ned _ _) Hm).
      + injection H as <-. simpl. split; [apply rsub_refl|].
        intros Hin. pose proof (proj2 (mem_dec_iff N Ned _ _) Hin) as H'.
        rewrite Hm in H'. discriminate.
  Qed.

End Inf.

Lemma infer_ok_exact_proof : infer_ok_exact.
Proof.
  unfold infer_ok_exact. intros N Obj Ned Oed parse S names written exp r l _ _ H y.
  exact (infer_ok_gen N Obj Ned Oed parse S names written r exp l H y).
Qed.

Lemma infer_err_holds_proof : infer_err_holds.
Proof.
  unfold infer_err_holds. intros N Obj Ned Oed parse S names written exp r w H.
  exact (infer_err_gen N Obj Ned Oed parse S names written r exp w H).
Qed.

(* ------------------------------------------------------------------ *)
(* No repeats in what dedup returns.                                   *)
(* ------------------------------------------------------------------ *)

Lemma dedup_nodup_gen : forall (A : Type) (eqb : A -> A -> bool)
  (Hc : forall a b, eqb a b = true <-> a = b)
  (go : list A -> list A -> list A),
  (forall seen l, go seen l = match l with
     | [] => []
     | x :: l' => if existsb (eqb x) seen then go seen l' else x :: go (x :: seen) l'
     end) ->
  forall l seen, NoDup (go seen l) /\ (forall x, In x (go seen l) -> ~ In x seen).
Proof.
  intros A eqb Hc go Hgo l. induction l as [|y l IH]; intros seen.
  - rewrite Hgo. split; [constructor | intros x []].
  - rewrite Hgo. case_eq (existsb (eqb y) seen); intros E.
    + exact (IH seen).
    + destruct (IH (y :: seen)) as [IH1 IH2]. split.
      * constructor; [|exact IH1].
        intros Hin. apply (IH2 y Hin). left. reflexivity.
      * intros x [<-|Hx] Hs.
        --            assert (existsb (eqb y) seen = true) as E2.
           { apply existsb_exists. exists y. split; [exact Hs|].
             apply Hc. reflexivity. }
           rewrite E in E2. discriminate.
        -- apply (IH2 x Hx). right. exact Hs.
Qed.

Lemma dedup_nodup : forall (A : Type) (eqb : A -> A -> bool)
  (Hc : forall a b, eqb a b = true <-> a = b) (l : list A),
  NoDup (dedup eqb l).
Proof.
  intros A eqb Hc l. unfold dedup.
  match goal with |- NoDup (?g [] l) =>
    exact (proj1 (dedup_nodup_gen A eqb Hc g
      ltac:(intros seen l'; destruct l'; reflexivity) l []))
  end.
Qed.

Lemma ctx_eqb_iff : forall (N : Type) (Ned : forall x y : N, {x = y} + {x <> y})
  (c d : list (N * N)), ctx_eqb N Ned c d = true <-> c = d.
Proof.
  intros N Ned c. induction c as [|[x s] c IH]; intros [|[y t] d]; simpl;
    try (split; congruence).
  destruct (Ned x y) as [e|n]; simpl; [|split; [discriminate | intros H; injection H; intros; congruence]].
  destruct (Ned s t) as [e2|n2]; simpl; [|split; [discriminate | intros H; injection H; intros; congruence]].
  rewrite IH. split.
  - intros ->. subst. reflexivity.
  - intros H. injection H as H1 H2 H3. exact H3.
Qed.

Lemma eq_typing_eqb_iff : forall (N Obj : Type)
  (Ned : forall x y : N, {x = y} + {x <> y})
  (Oed : forall x y : Obj, {x = y} + {x <> y}) (x y : eq_typing N Obj),
  eq_typing_eqb N Obj Ned Oed x y = true <-> x = y.
Proof.
  intros N Obj Ned Oed [[[c t1] t2] s] [[[c' t1'] t2'] s']. unfold eq_typing_eqb.
  rewrite !Bool.andb_true_iff.
  unfold tm_eqb.
  rewrite (term_eqb_correct_proof N N (cql_sym N N) Empty_set Empty_set
    Empty_set Empty_set Obj Ned Ned (csym_eq_dec N Ned) empty_eq_dec
    empty_eq_dec empty_eq_dec empty_eq_dec Oed t1 t1').
  rewrite (term_eqb_correct_proof N N (cql_sym N N) Empty_set Empty_set
    Empty_set Empty_set Obj Ned Ned (csym_eq_dec N Ned) empty_eq_dec
    empty_eq_dec empty_eq_dec empty_eq_dec Oed t2 t2').
  rewrite (ctx_eqb_iff N Ned c c').
  destruct (Ned s s') as [e|n]; split.
  - intros [[[H1 H2] H3] _]. subst. reflexivity.
  - intros H. injection H as H1 H2 H3 H4. split; [split; [split|]|]; congruence.
  - intros [[[H1 H2] H3] H4]. discriminate.
  - intros H. injection H as H1 H2 H3 H4. congruence.
Qed.

Lemma single_nodup : forall (A : Type) (l : list A) (y : A),
  In y l -> (forall z, In z l -> z = y) -> NoDup l -> l = [y].
Proof.
  intros A l y Hy Hall HN. destruct l as [|a [|b l']].
  - destruct Hy.
  - f_equal. apply Hall. left. reflexivity.
  - exfalso. inversion HN as [|x0 l0 Hni HN']; subst. apply Hni. left.
    transitivity y; [apply Hall; right; left; reflexivity | symmetry; apply Hall; left; reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Equations: reading a pair of sides.                                 *)
(* ------------------------------------------------------------------ *)

Section Rd.
  Variables N Obj : Type.
  Variable Ned : forall x y : N, {x = y} + {x <> y}.
  Variable Oed : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : N -> N -> option Obj.
  Variable S : base_sig N (cql_sym N N).
  Variable names : list N.
  Variable written : asg N.

  Local Abbreviation tp := (typing N Obj).

  Lemma infer_nodup : forall exp r l,
    infer N Obj Ned Oed parse S names written exp r = rd_ok l -> NoDup l.
  Proof.
    intros exp r l H. destruct r as [h args|t ty].
    - rewrite infer_app in H. unfold app_f in H.
      destruct (step2_f N Obj Ned S names written
                  (infer N Obj Ned Oed parse S names written) exp h args)
        as [c2|w] eqn:H2; [|discriminate].
      injection H as <-. apply dedup_nodup. exact (typing_eqb_iff N Obj Ned Oed).
    - rewrite infer_ann in H. unfold ann_f in H.
      destruct (mem_dec Ned ty (sig_sorts S)); [|discriminate].
      destruct (parse ty t) as [o|]; [|discriminate].
      injection H as <-. destruct (exp_ok N Ned exp ty);
        [apply NoDup_cons; [intros [] | constructor] | constructor].
  Qed.

End Rd.

(* ------------------------------------------------------------------ *)
(* Reading an equation: the pair step, and the expected sort.          *)
(* ------------------------------------------------------------------ *)

Section Rd2.
  Variables N Obj : Type.
  Variable Ned : forall x y : N, {x = y} + {x <> y}.
  Variable Oed : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : N -> N -> option Obj.
  Variable S : base_sig N (cql_sym N N).

  Lemma pair_iff : forall names written exp L R c t1 t2 s,
    In (c, t1, t2, s) (pair_typings N Obj Ned Oed names written exp L R) <->
    exists a1 a2, In (t1, a1, s) L /\ In (t2, a2, s) R /\
      agreeb N Ned a1 a2 = true /\ agreeb N Ned a1 written = true /\
      agreeb N Ned a2 written = true /\ exp_ok N Ned exp s = true /\
      asg_full N names (put_all N (put_all N a1 a2) written) = Some c.
  Proof.
    intros names written exp L R c t1 t2 s. split.
    - intros H. unfold pair_typings in H. apply dedup_in in H.
      apply in_flat_map in H. destruct H as [p [Hp Hq]].
      apply in_flat_map in Hq. destruct Hq as [q [Hq Hin]].
      destruct p as [[t1' a1] s1]. destruct q as [[t2' a2] s2].
      cbv beta iota in Hin.
      lazymatch type of Hin with
      | In _ (if ?b then _ else _) => destruct b eqn:Hc
      end; [|destruct Hin].
      destruct (asg_full N names (put_all N (put_all N a1 a2) written))
        as [c0|] eqn:Hf; [|destruct Hin].
      destruct Hin as [Hin|[]]. injection Hin as <- <- <- <-.
      rewrite !Bool.andb_true_iff in Hc.
      destruct Hc as [[[[[H1 H2] H3] H4] H5] H6].
      destruct (Ned s1 s2) as [e|]; [subst s2|discriminate].
      exists a1, a2. repeat split; assumption.
    - intros (a1 & a2 & H1 & H2 & H3 & H4 & H5 & H6 & Hf).
      unfold pair_typings. apply dedup_in_rev;
        [exact (eq_typing_eqb_iff N Obj Ned Oed)|].
      apply in_flat_map. exists (t1, a1, s). split; [exact H1|].
      apply in_flat_map. exists (t2, a2, s). split; [exact H2|].
      cbv beta iota. rewrite H3, H4, H5, H6.
      destruct (Ned s s) as [_|n]; [|exfalso; apply n; reflexivity].
      cbv beta iota. rewrite Hf. left. reflexivity.
  Qed.

  Lemma lhs_exp_of : forall names written lhs (L : list (typing N Obj)),
    NoDup L ->
    (forall y, In y L <-> typed N Obj Ned parse S names written None lhs y) ->
    lhs_exp N Obj Ned parse S names written lhs
      (match L with [y] => Some (snd y) | _ => None end).
  Proof.
    intros names written lhs L HN HI. unfold lhs_exp.
    destruct L as [|y [|z L']].
    - right. split; [|reflexivity].
      intros [y0 Hy0]. pose proof (proj2 (HI y0) (proj2 (Hy0 y0) eq_refl)) as H.
      destruct H.
    - left. exists y. split; [|reflexivity]. intros y'. rewrite <- HI.
      split; [intros [<-|[]]; reflexivity | intros ->; left; reflexivity].
    - right. split; [|reflexivity].
      intros [y0 Hy0].
      assert (Hin : In y0 (y :: z :: L'))
        by (apply HI; exact (proj2 (Hy0 y0) eq_refl)).
      assert (Hall : forall w, In w (y :: z :: L') -> w = y0)
        by (intros w Hw; apply (proj1 (Hy0 w)); apply HI; exact Hw).
      pose proof (single_nodup _ _ _ Hin Hall HN) as E. discriminate.
  Qed.

  Lemma exp_unique : forall names written lhs (L : list (typing N Obj)) exp',
    NoDup L ->
    (forall y, In y L <-> typed N Obj Ned parse S names written None lhs y) ->
    lhs_exp N Obj Ned parse S names written lhs exp' ->
    exp' = match L with [y] => Some (snd y) | _ => None end.
  Proof.
    intros names written lhs L exp' HN HI H.
    destruct H as [(y & Hy & ->)|[Hne ->]].
    - assert (Hin : In y L) by (apply HI; exact (proj2 (Hy y) eq_refl)).
      assert (Hall : forall w, In w L -> w = y)
        by (intros w Hw; apply (proj1 (Hy w)); apply HI; exact Hw).
      rewrite (single_nodup _ _ _ Hin Hall HN). reflexivity.
    - destruct L as [|y [|z L']]; [reflexivity| |reflexivity].
      exfalso. apply Hne. exists y. intros y'. rewrite <- HI.
      split; [intros [<-|[]]; reflexivity | intros ->; left; reflexivity].
  Qed.

End Rd2.

Section Rd3.
  Variables N Obj : Type.
  Variable Ned : forall x y : N, {x = y} + {x <> y}.
  Variable Oed : forall x y : Obj, {x = y} + {x <> y}.
  Variable parse : N -> N -> option Obj.
  Variable S : base_sig N (cql_sym N N).

  Lemma eqread_iff : forall (e : req N) L R c t1 t2 s,
    infer N Obj Ned Oed parse S (map fst (req_ctx e)) (map snd (req_ctx e))
      None (req_lhs e) = rd_ok L ->
    infer N Obj Ned Oed parse S (map fst (req_ctx e)) (map snd (req_ctx e))
      (match L with [y] => Some (snd y) | _ => None end) (req_rhs e) = rd_ok R ->
    (eq_read N Obj Ned parse S e (c, t1, t2, s) <->
     In (c, t1, t2, s)
        (pair_typings N Obj Ned Oed (map fst (req_ctx e)) (map snd (req_ctx e))
           (match L with [y] => Some (snd y) | _ => None end) L R)).
  Proof.
    intros e L R c t1 t2 s HL HR.
    pose proof (infer_nodup N Obj Ned Oed parse S _ _ _ _ _ HL) as HNL.
    pose proof (infer_ok_gen N Obj Ned Oed parse S (map fst (req_ctx e))
      (map snd (req_ctx e)) (req_lhs e) None L HL) as HIL.
    rewrite pair_iff. unfold eq_read. cbv zeta beta iota. split.
    - intros (exp & a1 & a2 & Hle & Ht1 & Ht2 & H3 & H4 & H5 & H6 & Hf).
      pose proof (exp_unique N Obj Ned parse S _ _ _ L exp HNL HIL Hle) as ->.
      exists a1, a2. repeat split; try assumption.
      + apply HIL. exact Ht1.
      + apply (infer_ok_gen N Obj Ned Oed parse S (map fst (req_ctx e))
          (map snd (req_ctx e)) (req_rhs e) _ R HR). exact Ht2.
    - intros (a1 & a2 & H1 & H2 & H3 & H4 & H5 & H6 & Hf).
      exists (match L with [y] => Some (snd y) | _ => None end), a1, a2.
      repeat split; try assumption.
      + exact (lhs_exp_of N Obj Ned parse S _ _ _ L HNL HIL).
      + apply HIL. exact H1.
      + apply (infer_ok_gen N Obj Ned Oed parse S (map fst (req_ctx e))
          (map snd (req_ctx e)) (req_rhs e) _ R HR). exact H2.
  Qed.

  Lemma no_side_holds : forall (e : req N) r exp,
    NoDup (map fst (req_ctx e)) ->
    ((r = req_lhs e /\ exp = None) \/
     (r = req_rhs e /\ lhs_exp N Obj Ned parse S (map fst (req_ctx e))
                         (map snd (req_ctx e)) (req_lhs e) exp)) ->
    (forall y, ~ typed N Obj Ned parse S (map fst (req_ctx e))
                  (map snd (req_ctx e)) exp r y) ->
    reason_holds N Obj Ned parse S e
      (no_side_reason N Ned S (map fst (req_ctx e)) r exp).
  Proof.
    intros e r exp HN Ho Hn. unfold no_side_reason.
    destruct r as [h args|text ty].
    - destruct (negb (mem_dec Ned h (map fst (req_ctx e)))
                && negb (is_sym_name N Ned S h)) eqn:Hc.
      + unfold reason_holds. cbv zeta. rewrite Bool.andb_true_iff in Hc.
        destruct Hc as [H1 H2]. rewrite Bool.negb_true_iff in H1, H2.
        split; [exact HN|]. split; [exact Ho|]. split; [exact Hn|].
        exists h, args. split; [reflexivity|]. split.
        * intros Hin. pose proof (proj2 (mem_dec_iff N Ned _ _) Hin) as H.
          rewrite H in H1. discriminate.
        * intros ss dom cod Hin Hfs.
          assert (Ht : is_sym_name N Ned S h = true).
          { unfold is_sym_name. apply existsb_exists.
            exists (ss, (dom, cod)). split; [exact Hin|].
            simpl. destruct (Ned (fst ss) h) as [_|n]; [reflexivity|contradiction]. }
          rewrite Ht in H2. discriminate.
      + unfold reason_holds. cbv zeta. split; [exact HN|]. split; assumption.
    - unfold reason_holds. cbv zeta. split; [exact HN|]. split; assumption.
  Qed.

  Lemma lift_infer : forall (e : req N) w,
    NoDup (map fst (req_ctx e)) ->
    (infer_reason_holds N Obj parse S (req_lhs e) w \/
     infer_reason_holds N Obj parse S (req_rhs e) w) ->
    reason_holds N Obj Ned parse S e w.
  Proof.
    intros e w HN Hh. unfold reason_holds. cbv zeta.
    destruct w; simpl in Hh |- *;
      try (destruct Hh as [H|H]; contradiction);
      exact (conj HN Hh).
  Qed.

End Rd3.

Lemma read_eq_ok_unique_proof : read_eq_ok_unique.
Proof.
  unfold read_eq_ok_unique. intros N Obj Ned Oed parse S e q H.
  destruct (read_eq_unfold N Obj Ned Oed parse S e q H)
    as (L & R & c & t1 & t2 & s & HL & HR & Hp & ->).
  exists s. simpl. split.
  - apply (proj2 (eqread_iff N Obj Ned Oed parse S e L R c t1 t2 s HL HR)).
    rewrite Hp. left. reflexivity.
  - intros [[[c' u1] u2] s'] Hx.
    apply (proj1 (eqread_iff N Obj Ned Oed parse S e L R c' u1 u2 s' HL HR)) in Hx.
    rewrite Hp in Hx. destruct Hx as [Hx|[]]. symmetry. exact Hx.
Qed.

Lemma read_eq_err_holds_proof : read_eq_err_holds.
Proof.
  unfold read_eq_err_holds. intros N Obj Ned Oed parse S e w H.
  unfold read_eq in H. cbv zeta in H.
  destruct (first_dup_var N (option N) Ned [] (req_ctx e)) as [x|] eqn:Hd.
  - injection H as <-. unfold reason_holds. cbv zeta.
    destruct (fdv_some N (option N) Ned (req_ctx e) [] x Hd) as [[Hx _]|Hd2].
    + destruct Hx.
    + destruct Hd2 as (l1 & ty1 & l2 & ty2 & l3 & E).
      exists l1, l2, l3, ty1, ty2. exact E.
  - pose proof (proj1 (fdv_none N (option N) Ned (req_ctx e) [] Hd)) as HN.
    destruct (infer N Obj Ned Oed parse S (map fst (req_ctx e))
                (map snd (req_ctx e)) None (req_lhs e)) as [L|w1] eqn:Hl.
    2: { injection H as <-. apply lift_infer; [exact HN|]. left.
         exact (infer_err_gen N Obj Ned Oed parse S _ _ _ _ _ Hl). }
    pose proof (infer_nodup N Obj Ned Oed parse S _ _ _ _ _ Hl) as HNL.
    pose proof (infer_ok_gen N Obj Ned Oed parse S (map fst (req_ctx e))
      (map snd (req_ctx e)) (req_lhs e) None L Hl) as HIL.
    destruct L as [|y1 L'] eqn:EL.
    { injection H as <-. apply no_side_holds; [exact HN|left; split; reflexivity|].
      intros y Hy. apply (proj2 (HIL y)) in Hy. destruct Hy. }
    destruct (infer N Obj Ned Oed parse S (map fst (req_ctx e))
                (map snd (req_ctx e)) (match y1 :: L' with [y] => Some (snd y) | _ => None end) (req_rhs e)) as [R|w2] eqn:Hr.
    2: { injection H as <-. apply lift_infer; [exact HN|]. right.
         exact (infer_err_gen N Obj Ned Oed parse S _ _ _ _ _ Hr). }
    pose proof (infer_ok_gen N Obj Ned Oed parse S (map fst (req_ctx e))
      (map snd (req_ctx e)) (req_rhs e) (match y1 :: L' with [y] => Some (snd y) | _ => None end) R Hr) as HIR.
    destruct R as [|y2 R'] eqn:ER.
    { injection H as <-. apply no_side_holds; [exact HN| |].
      - right. split; [reflexivity|].
        exact (lhs_exp_of N Obj Ned parse S _ _ _ _ HNL HIL).
      - intros y Hy. apply (proj2 (HIR y)) in Hy. destruct Hy. }
    destruct (pair_typings N Obj Ned Oed (map fst (req_ctx e))
                (map snd (req_ctx e)) (match y1 :: L' with [y] => Some (snd y) | _ => None end) (y1 :: L') (y2 :: R')) as [|p ps] eqn:Hp.
    { injection H as <-. unfold reason_holds. cbv zeta.
      split; [reflexivity|]. split; [exact HN|].
      intros [[[c t1] t2] s] Hx.
      apply (proj1 (eqread_iff N Obj Ned Oed parse S e _ _ c t1 t2 s Hl Hr)) in Hx.
      rewrite Hp in Hx. destruct Hx. }
    destruct p as [[[c t1] t2] s0].
    destruct ps as [|p2 ps]; [simpl in H; discriminate|].
    injection H as <-. unfold reason_holds. cbv zeta.
    split; [reflexivity|]. split; [exact HN|].
    destruct p2 as [[[c2 u1] u2] s2].
    exists (c, t1, t2, s0), (c2, u1, u2, s2).
    split; [|split].
    + apply (proj2 (eqread_iff N Obj Ned Oed parse S e _ _ c t1 t2 s0 Hl Hr)).
      rewrite Hp. left. reflexivity.
    + apply (proj2 (eqread_iff N Obj Ned Oed parse S e _ _ c2 u1 u2 s2 Hl Hr)).
      rewrite Hp. right. left. reflexivity.
    + assert (HND : forall l, pair_typings N Obj Ned Oed (map fst (req_ctx e))
          (map snd (req_ctx e)) (match y1 :: L' with [y] => Some (snd y) | _ => None end)
          (y1 :: L') (y2 :: R') = l -> NoDup l).
      { intros l Hl'. subst l. unfold pair_typings.
        apply dedup_nodup. exact (eq_typing_eqb_iff N Obj Ned Oed). }
      pose proof (HND _ Hp) as HND'.
      inversion HND' as [|? ? Hni _]; subst.
      intros Heq. apply Hni. left. symmetry. exact Heq.
Qed.
