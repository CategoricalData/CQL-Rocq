(* Pieces of Part E of the sub-step sbc2_rules_of_no_triggers
   (Proofs.sigma_by_chase_sub_rules_of_no_triggers.rnt_typed_goal),
   piece sigma-by-chase.
   rnt_typed_goal: the two sides of every rule conclusion have one sort
   in the stage's collage theory, x of sort inl s. By rnt_rule_cases a
   conclusion is
     fk case   link b (src k x)  =  (map dst path) applied to link s x
     att case  inl a x           =  (image term of a)[v:= link s x].
   Both right sides are a lifted T term with its one variable put to
   link s x (the fk path is the term fk_path_term path (t_var x) of the
   mapping check, with x put to link s x). So the pieces are:
     rnt_map_att    what the mapping check says of the image of an
                    attribute of S (its entity, its typing in T);
     rnt_map_fk     the same for the image path of a foreign key of S;
     rnt_C_sorts    the sorts, in the stage's theory, of a source key,
                    a link and a source attribute applied to a term;
     rnt_lit_sort   a literal declared by o = o has its type;
     rnt_lift_sort  a term typed in T keeps its sort when lifted into
                    the one schema C and read in the stage's theory;
     rnt_subst_sort substitution of a sorted term for a variable.
   The assembly (Proofs/sigma_by_chase_rnt_assembly.v) puts them
   together with the syntax lemmas (lift and substitution commute; the
   path as a substitution; literals of a substituted term). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_query Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_translate Spec.base_mapping_check
  Spec.base_schema_check.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* A sort of T read as a sort of the one schema C. *)
Definition rnt_srt {Ty En1 En2 : Type} (s : sort Ty En2) : Ty + (En1 + En2) :=
  match s with
  | s_ty ty => inl ty
  | s_en e => inr (inr e)
  end.

(* ------------------------------------------------------------------ *)
(* 1. The mapping check, attribute images.                             *)
(* For the first entry a: s -> ty of S (dedup_keys keeps it) with     *)
(* image i: s goes to the entity of i's variable, s is an entity of S, *)
(* and i's term has the type ty in T with its variable of that entity. *)
(* ------------------------------------------------------------------ *)
Definition rnt_map_att : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (x : V)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (En2_eq_dec : EqDec En2)
         (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Obj_eq_dec : EqDec Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (a : Att1) (s : En1) (ty : Ty)
         (i : att_image V Ty En2 Sym Fk2 Att2 Obj),
    Spec.base_mapping_check.map_check java_tys obj_test x V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M = Spec.base_mapping_check.map_ok ->
    In (a, (s, ty)) (dedup_keys Att1_eq_dec (sch_atts (map_src M))) ->
    map_att_img Att1_eq_dec M a = Some i ->
    map_en_img En1_eq_dec M s = Some (ai_en i) /\
    In s (sch_ens (map_src M)) /\
    has_sort obj_test (Spec.base_mapping_check.dst_decls java_tys M) []
      [(ai_var i, ai_en i)] (ai_term i) (s_ty ty).

(* ------------------------------------------------------------------ *)
(* 2. The mapping check, foreign-key images.                           *)
(* For the first entry k: s -> b of S with image (st, path): s goes   *)
(* to st, b goes to some e2, both are entities of S, and the path as a *)
(* term in x: st has the entity e2 in T.                              *)
(* ------------------------------------------------------------------ *)
Definition rnt_map_fk : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (x : V)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (En2_eq_dec : EqDec En2)
         (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Obj_eq_dec : EqDec Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (k : Fk1) (s b : En1) (st : En2) (path : list Fk2),
    Spec.base_mapping_check.map_check java_tys obj_test x V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec M = Spec.base_mapping_check.map_ok ->
    In (k, (s, b)) (dedup_keys Fk1_eq_dec (sch_fks (map_src M))) ->
    map_fk_img Fk1_eq_dec M k = Some (st, path) ->
    map_en_img En1_eq_dec M s = Some st /\
    In s (sch_ens (map_src M)) /\
    exists e2,
      map_en_img En1_eq_dec M b = Some e2 /\
      In b (sch_ens (map_src M)) /\
      has_sort obj_test (Spec.base_mapping_check.dst_decls java_tys M) []
        [(x, st)]
        (Spec.base_mapping_check.fk_path_term path (t_var x)) (s_en e2).

(* ------------------------------------------------------------------ *)
(* 3. Sorts of the source keys, links and source attributes of C in   *)
(* the theory of any presentation Q on C (C's keys and attributes     *)
(* agree, as sch_check of C says), in any context.                     *)
(* ------------------------------------------------------------------ *)
Definition rnt_C_sorts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj : Type)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (En2_eq_dec : EqDec En2)
         (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S) (Obj_eq_dec : EqDec Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_schema En1_eq_dec M = inl C ->
    inst_sch Q = C ->
    keys_agree (sch_fks C) ->
    keys_agree (sch_atts C) ->
    forall c (u : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj),
    (forall k e e',
       In (k, (e, e')) (sch_fks (map_src M)) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c u
         = Some (inr (inl e)) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
         (t_fk (sbcf_src k) u) = Some (inr (inl e'))) /\
    (forall e e2,
       In e (sch_ens (map_src M)) ->
       map_en_img En1_eq_dec M e = Some e2 ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c u
         = Some (inr (inl e)) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
         (t_fk (sbcf_link e) u) = Some (inr (inr e2))) /\
    (forall a e ty,
       In (a, (e, ty)) (sch_atts (map_src M)) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c u
         = Some (inr (inl e)) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
         (t_att (@inl Att1 Att2 a) u) = Some (inl ty)).

(* ------------------------------------------------------------------ *)
(* 4. A literal o: ty that Q declares (the equation o = o) has the    *)
(* sort ty in Q's theory, in any context. Any types.                   *)
(* ------------------------------------------------------------------ *)
Definition rnt_lit_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
         (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (o : Obj) (ty : Ty) c,
    In (Build_inst_eq (t_obj o ty) (t_obj o ty)) (inst_eqs Q) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
      (t_obj o ty) = Some (inl ty).

(* ------------------------------------------------------------------ *)
(* 5. A term t of T typed by the mapping check's declarations, with    *)
(* its one variable v of the entity e2 of T, keeps its sort when       *)
(* lifted into C (sbc_lift_dst) and read in the theory of a            *)
(* presentation Q on C: in any context giving v the sort inr e2,       *)
(* provided the literals of t have their types there.                  *)
(* Route: induction on has_sort. A typeside symbol: the first entry   *)
(* of sig_syms (the obj entries before it have other heads; C has T's *)
(* typeside). An attribute or key of T: its inr / sbcf_dst entry in C, *)
(* the first by keys_agree. A literal: the hypothesis.                *)
(* ------------------------------------------------------------------ *)
Definition rnt_lift_sort : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (En2_eq_dec : EqDec En2)
         (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S) (Obj_eq_dec : EqDec Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (v : V) (e2 : En2) (t : sch_term V Ty Sym Fk2 Att2 Obj)
         (srt : sort Ty En2),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_schema En1_eq_dec M = inl C ->
    inst_sch Q = C ->
    keys_agree (sch_fks C) ->
    keys_agree (sch_atts C) ->
    has_sort obj_test (Spec.base_mapping_check.dst_decls java_tys M) []
      [(v, e2)] t srt ->
    forall c,
    Spec.base_decide_cong.ctx_lookup V Ty (En1 + En2) V_eq_dec v c
      = Some (inr (inr e2)) ->
    (forall o ty, In (o, ty) (term_objs t) ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
         (t_obj o ty) = Some (inl ty)) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage Q)) c
      (Spec.base_translate.sch_term_lift (Gen := G) (Sk := S)
         (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) t))
      = Some (rnt_srt (En1 := En1) srt).

(* ------------------------------------------------------------------ *)
(* 6. Substitution: putting w, of sort sv in c, for v gives the sort   *)
(* of the term in c with v first given the sort sv. Any symbol table.  *)
(* ------------------------------------------------------------------ *)
Definition rnt_subst_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
         (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         syms c (v : V) (w : term V Ty Sym Fk Att Gen Sk Obj) sv,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c w = Some sv ->
    forall t,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms c
      (Spec.base_translate.term_subst1 V_eq_dec v w t)
    = Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec syms ((v, sv) :: c) t.
