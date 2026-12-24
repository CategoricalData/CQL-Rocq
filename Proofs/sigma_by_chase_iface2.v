(* Second interface for the proof of Spec.sigma_by_chase.sigma_by_chase_iso.
   Statements only: every sub-step below
   is a closed Prop, no proofs here.
   Proofs/sigma_by_chase_assembly2.v proves, for each of the five
   large steps of Proofs/sigma_by_chase_iface.v,
     (its sub-steps) -> sbc_step_<name>.

   Route.
   Sigma side. Sigma's tables and type algebra are "saturated" for
   P:= sgt_out_pres out (sbc2_saturated: P and its schema check,
   the tables present P, rows are typed, the type algebra is talg_of of
   the tables). A generic lemma (sbc2_talg_sound / sbc2_talg_complete)
   says that the type algebra of saturated tables presents the
   instance's provable value equalities (with T's literals). Sigma's
   view is that full view, so sbc_step_sig_vals follows.
   Chase side. A run ends in (J, t) with an invariant sbc2_stage_pre
   (J is saturated on the one schema C, its presentation has the shape
   of I placed and chased, with read-back witnesses igb / isb) and no
   triggers; then every rule holds in J (sbc2_rules_of_no_triggers).
   With the rules holding, J's provable equalities read over T through
   the links are exactly P's (sbc2_reads, four clauses R1..R4), and the
   rows / values steps follow by the generic lemmas
   (sbc2_stage_rows / sbc2_stage_vals). *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.rel_colimit Spec.map_respects_lits Spec.base_typeside
  Spec.base_instance_check Spec.base_mapping_check Spec.base_schema_check
  Spec.sigma_pointwise Spec.base_translate Spec.base_transform_id_comp.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ------------------------------------------------------------------ *)
(* Shared definitions (not sub-steps).                                 *)
(* ------------------------------------------------------------------ *)

(* Provable with accepted literals, in a presentation's collage theory
   (the left side of sbc_vvals). *)
Definition sbc2_litp {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (t u : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage Q))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)) [] t u.

(* Tables and type algebra read as a view, attribute names kept. Sigma's
   view (sbc_sigma_view) is this view of its tables. *)
Definition sbc2_full_view {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (En_eq_dec : EqDec En) (Fk_eq_dec : EqDec Fk)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj) : sbc_view V Ty Sym En Fk Att Obj Sk Att :=
  mk_sbc_view (fun e => sat_en En_eq_dec T e)
              (fun k y => sat_fk Fk_eq_dec T k y)
              (sbc_talg_nulls A) (fun a => a) A.

(* Rows are typed: a generator's row is a row of a declared entity of
   the generator; a foreign key joins rows of its declared entities. *)
Definition sbc2_typed {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : EqDec Fk) (Gen_eq_dec : EqDec Gen)
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  (forall g y, sat_gen Fk_eq_dec Gen_eq_dec T g = Some y ->
     exists en r, In (y, (en, r)) (sat_rows T) /\ In (g, en) (inst_gens Q)) /\
  (forall k y z, sat_fk Fk_eq_dec T k y = Some z ->
     exists e1 e2 r r', In (y, (e1, r)) (sat_rows T) /\
       In (z, (e2, r')) (sat_rows T) /\ In (k, (e1, e2)) (sch_fks (inst_sch Q))).

(* Saturated: Q and its schema check, T presents Q and is typed, A is
   the type algebra of T over the collage Cq (Q's own collage, or
   Sigma's instance-only collage). *)
Definition sbc2_saturated {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
    (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (Cq : collage V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec (inst_sch Q)
    = Spec.base_schema_check.sch_ok /\
  Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
    En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Q
    = Spec.base_instance_check.inst_ok /\
  Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q T /\
  sbc2_typed Fk_eq_dec Gen_eq_dec Q T /\
  talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch Q) Cq T = ta_ok A /\
  (Cq = inst_collage Q \/ Cq = sigma_collage Q).

(* A term with its generators and labelled nulls replaced (None when a
   replacement is missing); everything else kept. *)
Fixpoint sbc2_gsub {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj))
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : option (term V Ty Sym Fk Att G S Obj) :=
  match t with
  | t_var y => Some (t_var y)
  | t_sym f args =>
      option_map (t_sym f)
        ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj))
             : option (list (term V Ty Sym Fk Att G S Obj)) :=
            match l with
            | [] => Some []
            | a :: l' =>
                match sbc2_gsub gi si a, go l' with
                | Some a', Some r => Some (a' :: r)
                | _, _ => None
                end
            end) args)
  | t_att a e => option_map (t_att a) (sbc2_gsub gi si e)
  | t_fk k e => option_map (t_fk k) (sbc2_gsub gi si e)
  | t_gen g => gi g
  | t_sk s => si s
  | t_obj o ty => Some (t_obj o ty)
  end.

(* The chase's image of a generator g of P (= of I, of entity e of S):
   link_e applied to t's image of g. *)
Definition sbc2_ch_gimg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (Gen_eq_dec : EqDec Gen)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj) (g : Gen)
    : option (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :=
  match sbc_lookup Gen_eq_dec g (inst_gens I), tf_gen_img Gen_eq_dec t g with
  | Some e, Some u => Some (t_fk (sbcf_link e) u)
  | _, _ => None
  end.

(* The chase's image of a labelled null: t's image, when a null. *)
Definition sbc2_ch_simg {V Ty Sym En Fk Att Gen Sk G S Obj : Type}
    (Sk_eq_dec : EqDec Sk)
    (t : transform V Ty En Sym Fk Att Gen Sk G S Obj) (s : Sk)
    : option (term V Ty Sym Fk Att G S Obj) :=
  match sbc_ch_sn Sk_eq_dec t s with
  | Some s' => Some (t_sk s')
  | None => None
  end.

(* theta: a term of P (over T) as a term of J (over the one schema):
   T's foreign keys and attributes lifted, generators by sbc2_ch_gimg,
   nulls by sbc2_ch_simg. *)
Definition sbc2_theta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj)
    (p : term V Ty Sym Fk2 Att2 Gen Sk Obj)
    : option (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :=
  sbc2_gsub (sbc2_ch_gimg Gen_eq_dec I t) (sbc2_ch_simg Sk_eq_dec t)
    (sbc_lift_dst (En1 := En1) p).

(* The same for a term of I (over S), generators by t's image. *)
Definition sbc2_theta_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj)
    (p : term V Ty Sym Fk1 Att1 Gen Sk Obj)
    : option (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :=
  sbc2_gsub (fun g => tf_gen_img Gen_eq_dec t g) (sbc2_ch_simg Sk_eq_dec t)
    (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) p).

(* beta: a term of J read back as a term of P: S's foreign keys and
   attributes translated along M (as map_trans_term), T's kept, links
   dropped, J's generators and nulls by igb / isb. *)
Fixpoint sbc2_back {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (t : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) {struct t}
    : option (term V Ty Sym Fk2 Att2 Gen Sk Obj) :=
  match t with
  | t_var y => Some (t_var y)
  | t_sym f args =>
      option_map (t_sym f)
        ((fix go (l : list (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj))
             : option (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :=
            match l with
            | [] => Some []
            | a :: l' =>
                match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb a, go l' with
                | Some a', Some r => Some (a' :: r)
                | _, _ => None
                end
            end) args)
  | t_att (inl a) e =>
      match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb e,
            map_att_img Att1_eq_dec M a with
      | Some p, Some i =>
          Some (Spec.base_translate.term_subst1 V_eq_dec (ai_var i) p
                  (Spec.base_translate.sch_term_lift (ai_term i)))
      | _, _ => None
      end
  | t_att (inr a) e =>
      option_map (t_att a) (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb e)
  | t_fk (sbcf_src k) e =>
      match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb e,
            map_fk_img Fk1_eq_dec M k with
      | Some p, Some (_, path) => Some (Spec.base_translate.apply_path path p)
      | _, _ => None
      end
  | t_fk (sbcf_dst k) e =>
      option_map (t_fk k) (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb e)
  | t_fk (sbcf_link _) e => sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb e
  | t_gen g => igb g
  | t_sk s => isb s
  | t_obj o ty => Some (t_obj o ty)
  end.

(* The entity of T a J-entity reads back to. *)
Definition sbc2_en_back {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : EqDec En1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (e : En1 + En2)
    : option En2 :=
  match e with
  | inl e1 => map_en_img En1_eq_dec M e1
  | inr e2 => Some e2
  end.

(* The shape of a chase stage (J's presentation Q, transform t from the
   placed I) against P = sigma_pres M I, with read-back witnesses igb
   (J's generators) and isb (J's nulls):
   - Q is on the one schema C;
   - each generator g: e of I goes by t to a term of entity inl e that
     reads back to a term equal to g in P;
   - each null of I goes by t to a null of Q of the same type, that
     reads back to a term equal to it in P;
   - I's equations hold in Q, read through t;
   - each generator of Q reads back to a term of P of the read-back
     entity, and is linked to that term's theta image (for an S-entity
     generator g', link(g'); for a T-entity one, g' itself);
   - each null of Q reads back to a term of P of its type, and equals
     that term's theta image;
   - Q's equations read back to equations of P;
   - t's source has the placed I's generators and I's nulls (the input
     stage's source is the placed I with the rules' literals declared;
     ch_compose keeps the source);
   - t gives a null image only to nulls of I (no stray entries in
     tf_sks: tf_id and ch_compose make none). *)
Definition sbc2_shape {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj) : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  let LQ := sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec Q in
  let LP := sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P in
  let back := sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb in
  let th := sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t in
  let ths := sbc2_theta_src Gen_eq_dec Sk_eq_dec t in
  inst_sch Q = C /\
  (forall g e, In (g, e) (inst_gens I) ->
     exists u, tf_gen_img Gen_eq_dec t g = Some u /\
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec Q (inl e) u /\
       exists p, back u = Some p /\ LP p (t_gen g)) /\
  (forall s ty, In (s, ty) (inst_sks I) ->
     exists s', sbc_ch_sn Sk_eq_dec t s = Some s' /\ In (s', ty) (inst_sks Q) /\
       exists p, isb s' = Some p /\ LP p (t_sk s)) /\
  (forall q, In q (inst_eqs I) ->
     exists l r, ths (ieq_lhs q) = Some l /\ ths (ieq_rhs q) = Some r /\ LQ l r) /\
  (forall g' (ep : En1 + En2), In (g', ep) (inst_gens Q) ->
     exists p e2, igb g' = Some p /\ sbc2_en_back En1_eq_dec M ep = Some e2 /\
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p /\
       exists p', th p = Some p' /\
         LQ (match ep with
             | inl e => t_fk (sbcf_link e) (t_gen g')
             | inr _ => t_gen g'
             end) p') /\
  (forall s' ty, In (s', ty) (inst_sks Q) ->
     exists p, isb s' = Some p /\
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage P)) [] p
         = Some (inl ty) /\
       exists p', th p = Some p' /\ LQ (t_sk s') p') /\
  (forall q, In q (inst_eqs Q) ->
     exists l r, back (ieq_lhs q) = Some l /\ back (ieq_rhs q) = Some r /\ LP l r) /\
  (inst_gens (tf_src t) = inst_gens (sbc_place C I) /\
   inst_sks (tf_src t) = inst_sks I) /\
  (forall s u, tf_sk_img Sk_eq_dec t s = Some u -> In s (map fst (inst_sks I))).

(* Every rule the chase runs holds in Q: for the rule on inl s, each
   conclusion l = r at every term w of entity inl s, with literals. *)
Definition sbc2_rules_hold {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S) (Obj_eq_dec : EqDec Obj)
    (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  forall e0 s l r w,
    In e0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) ->
    sbc_ed_en e0 = Some s ->
    In (l, r) (ed_ewh e0) ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec Q (inl s) w ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec Q
      (Spec.base_translate.term_subst1 V_eq_dec x w
         (Spec.base_translate.sch_term_lift l))
      (Spec.base_translate.term_subst1 V_eq_dec x w
         (Spec.base_translate.sch_term_lift r)).

(* J declares every literal of the rules: for each (o, ty) of
   sbc_rule_lits of the rules, the equation o = o is one of J's
   equations (as sbc_declare puts it into the input stage; renaming
   keeps it). Without it a decider right only on question_ok questions
   may answer "equal" to a WHERE question with an undeclared literal
   (Examples/sigma_by_chase_cex_rules_of_no_triggers.v). *)
Definition sbc2_declared {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj : Type}
    (En1_eq_dec : EqDec En1) (x : V)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    : Prop :=
  forall o ty,
    In (o, ty) (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)) ->
    In (Build_inst_eq (t_obj o ty) (t_obj o ty)) (inst_eqs (chi_pres J)).

(* A chase stage (J, t): the theorem's hypotheses, the recipe's schema
   and rules, the shape above, J saturated over its own collage, and
   J's question function a right decider's, J declaring the rules'
   literals. *)
Definition sbc2_stage_pre {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj) : Prop :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out /\
  sbc_schema En1_eq_dec M = inl C /\
  sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
    V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 /\
  sbc2_shape java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec M I (sgt_out_pres out) C igb isb
    (chi_pres J) t /\
  sbc2_saturated java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec (chi_pres J)
    (chi_tables J) (chi_talg J) (inst_collage (chi_pres J)) /\
  (exists fuel' (d : decider V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
                       (Att1 + Att2) G S Obj
                       (collage V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
                          (Att1 + Att2) G S Obj)),
     sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
       Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec d /\
     chi_q J = ask (d fuel' (inst_collage (chi_pres J)))) /\
  sbc2_declared En1_eq_dec x M eds0 J.

(* A finished stage: the stage and every rule holding in it. *)
Definition sbc2_stage_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj) : Prop :=
  sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
    C eds0 igb isb J t /\
  sbc2_rules_hold java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec
    Obj_eq_dec x M eds0 (chi_pres J).

(* J read over T through theta (P to J) and beta (J back to P). *)
(* R1: every entity term of P has a theta image, of the T-entity in J. *)
Definition sbc2_r1 {V Ty Sym En1 En2 FkP AttP Gen Sk FkQ AttQ G S Obj : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Obj_eq_dec : EqDec Obj) (En1_eq_dec : EqDec En1) (En2_eq_dec : EqDec En2)
    (FkP_eq_dec : EqDec FkP) (AttP_eq_dec : EqDec AttP)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (FkQ_eq_dec : EqDec FkQ) (AttQ_eq_dec : EqDec AttQ)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (P : inst_pres V Ty En2 Sym FkP AttP Gen Sk Obj)
    (Q : inst_pres V Ty (En1 + En2) Sym FkQ AttQ G S Obj)
    (th : term V Ty Sym FkP AttP Gen Sk Obj -> option (term V Ty Sym FkQ AttQ G S Obj))
    : Prop :=
  forall e p,
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      FkP_eq_dec AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e p ->
    exists q, th p = Some q /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        FkQ_eq_dec AttQ_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
        (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Q (inr e) q.

(* R2: every term of J of a T-entity reads back to an entity term of P
   whose theta image is provably equal to it. *)
Definition sbc2_r2 {V Ty Sym En1 En2 FkP AttP Gen Sk FkQ AttQ G S Obj : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Obj_eq_dec : EqDec Obj) (En1_eq_dec : EqDec En1) (En2_eq_dec : EqDec En2)
    (FkP_eq_dec : EqDec FkP) (AttP_eq_dec : EqDec AttP)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (FkQ_eq_dec : EqDec FkQ) (AttQ_eq_dec : EqDec AttQ)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (P : inst_pres V Ty En2 Sym FkP AttP Gen Sk Obj)
    (Q : inst_pres V Ty (En1 + En2) Sym FkQ AttQ G S Obj)
    (th : term V Ty Sym FkP AttP Gen Sk Obj -> option (term V Ty Sym FkQ AttQ G S Obj))
    (be : term V Ty Sym FkQ AttQ G S Obj -> option (term V Ty Sym FkP AttP Gen Sk Obj))
    : Prop :=
  forall e q,
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      FkQ_eq_dec AttQ_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
      (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Q (inr e) q ->
    exists p q', be q = Some p /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        FkP_eq_dec AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e p /\
      th p = Some q' /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        FkQ_eq_dec AttQ_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
        (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Q q q'.

(* R3: on entity terms of one entity of P, theta images are provably
   equal in J exactly when the terms are in P. *)
Definition sbc2_r3 {V Ty Sym En1 En2 FkP AttP Gen Sk FkQ AttQ G S Obj : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Obj_eq_dec : EqDec Obj) (En1_eq_dec : EqDec En1) (En2_eq_dec : EqDec En2)
    (FkP_eq_dec : EqDec FkP) (AttP_eq_dec : EqDec AttP)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (FkQ_eq_dec : EqDec FkQ) (AttQ_eq_dec : EqDec AttQ)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (P : inst_pres V Ty En2 Sym FkP AttP Gen Sk Obj)
    (Q : inst_pres V Ty (En1 + En2) Sym FkQ AttQ G S Obj)
    (th : term V Ty Sym FkP AttP Gen Sk Obj -> option (term V Ty Sym FkQ AttQ G S Obj))
    : Prop :=
  forall e p p' q q',
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      FkP_eq_dec AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e p ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      FkP_eq_dec AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e p' ->
    th p = Some q -> th p' = Some q' ->
    (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
       FkQ_eq_dec AttQ_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
       (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Q q q' <->
     Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
       FkP_eq_dec AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P p p').

(* R4: on any terms of P with theta images, the images are provably
   equal in J with literals exactly when the terms are in P. *)
Definition sbc2_r4 {V Ty Sym En1 En2 FkP AttP Gen Sk FkQ AttQ G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Obj_eq_dec : EqDec Obj) (En1_eq_dec : EqDec En1) (En2_eq_dec : EqDec En2)
    (FkP_eq_dec : EqDec FkP) (AttP_eq_dec : EqDec AttP)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (FkQ_eq_dec : EqDec FkQ) (AttQ_eq_dec : EqDec AttQ)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (P : inst_pres V Ty En2 Sym FkP AttP Gen Sk Obj)
    (Q : inst_pres V Ty (En1 + En2) Sym FkQ AttQ G S Obj)
    (th : term V Ty Sym FkP AttP Gen Sk Obj -> option (term V Ty Sym FkQ AttQ G S Obj))
    : Prop :=
  forall p p' q q', th p = Some q -> th p' = Some q' ->
    (sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec FkQ_eq_dec
       AttQ_eq_dec G_eq_dec S_eq_dec Obj_eq_dec
       (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Q q q' <->
     sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec FkP_eq_dec
       AttP_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P p p').

(* ------------------------------------------------------------------ *)
(* Sub-steps: generic type-algebra lemmas.                              *)
(* ------------------------------------------------------------------ *)

(* sbc2_talg_sound
   Saturated tables: a provable value equality (with literals) of Q
   holds in the type algebra, read through the full view with
   gr = sat_gen, sn = Some. *)
Definition sbc2_talg_sound : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (Cq : collage V Ty En Sym Fk Att Gen Sk Obj),
    sbc2_saturated java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q T A Cq ->
    forall t u t' u',
      sbc_tr (sbc2_full_view En_eq_dec Fk_eq_dec T A)
        (sat_gen Fk_eq_dec Gen_eq_dec T) (@Some Sk) t = Some t' ->
      sbc_tr (sbc2_full_view En_eq_dec Fk_eq_dec T A)
        (sat_gen Fk_eq_dec Gen_eq_dec T) (@Some Sk) u = Some u' ->
      sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q t u ->
      sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
        Sk_eq_dec Att_eq_dec (inst_sch Q) A t' u'.

(* sbc2_talg_complete
   The converse: an equality of readings in the type algebra is a
   provable value equality of Q (with literals). *)
Definition sbc2_talg_complete : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (Cq : collage V Ty En Sym Fk Att Gen Sk Obj),
    sbc2_saturated java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q T A Cq ->
    forall t u t' u',
      sbc_tr (sbc2_full_view En_eq_dec Fk_eq_dec T A)
        (sat_gen Fk_eq_dec Gen_eq_dec T) (@Some Sk) t = Some t' ->
      sbc_tr (sbc2_full_view En_eq_dec Fk_eq_dec T A)
        (sat_gen Fk_eq_dec Gen_eq_dec T) (@Some Sk) u = Some u' ->
      sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
        Sk_eq_dec Att_eq_dec (inst_sch Q) A t' u' ->
      sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q t u.

(* sbc2_sat_typed (leaf, used inside sbc2_sig_saturated and
   sbc2_input_stage / sbc2_round_stage)
   A guarded saturation of a checked instance over its own or Sigma's
   collage gives typed rows. *)
Definition sbc2_sat_typed : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (Cq : collage V Ty En Sym Fk Att Gen Sk Obj),
    Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec (inst_sch Q)
      = Spec.base_schema_check.sch_ok ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Q
      = Spec.base_instance_check.inst_ok ->
    (Cq = inst_collage Q \/ Cq = sigma_collage Q) ->
    saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel (inst_sch Q) Cq
      = gr_run (run_ok T) ->
    sbc2_typed Fk_eq_dec Gen_eq_dec Q T.

(* sbc2_guarded_presents (leaf, used inside sbc2_input_stage /
   sbc2_round_stage)
   A guarded saturation of a checked instance with a right decider
   presents it. *)
Definition sbc2_guarded_presents : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
         (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En)
         (o : diverge_opts)
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj),
    Spec.base_schema_check.sch_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec (inst_sch Q)
      = Spec.base_schema_check.sch_ok ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Q
      = Spec.base_instance_check.inst_ok ->
    sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d ->
    saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel Q
      = gr_run (run_ok T) ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec Q T.

(* ------------------------------------------------------------------ *)
(* Sub-steps: Sigma side.                                              *)
(* ------------------------------------------------------------------ *)

(* sbc2_sig_inst_check (leaf, used inside sbc2_sig_saturated)
   Sigma's presentation passes the instance check. *)
Definition sbc2_sig_inst_check : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    Spec.base_instance_check.inst_check java_tys obj_test V_eq_dec Ty_eq_dec
      En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      (sgt_out_pres out) = Spec.base_instance_check.inst_ok.

(* sbc2_sig_saturated
   Sigma's tables and type algebra are saturated for P, over Sigma's
   instance collage. *)
Definition sbc2_sig_saturated : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc2_saturated java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out)
      (sgt_out_tables out) (sgt_out_talg out) (sigma_collage (sgt_out_pres out)).

(* ------------------------------------------------------------------ *)
(* Sub-steps: chase side.                                              *)
(* ------------------------------------------------------------------ *)

(* sbc2_input_stage (leaf, used inside sbc2_stage_in / sbc2_stage_done)
   The placed, declared instance's tables give a stage with t the
   identity. *)
Definition sbc2_input_stage : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (I0 : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                 Gen Sk Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    sbc_schema En1_eq_dec M = inl C ->
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    sbc_input V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o d_in fuel
      (sbc_declare (sbc_place C I)
         (sbc_rule_lits (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0)))
      = inl I0 ->
    exists igb isb,
      sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec x o_s d_in d_co d_po d_s fuel_s
        M I out C eds0 igb isb I0
        (Spec.base_transform_id_comp.tf_id (chi_pres I0)).

(* sbc2_round_stage (leaf, used inside sbc2_loop_stage and
   sbc2_stage_done)
   One chase round from a stage, composed with t, is a stage. inj_g and
   inj_s are one-to-one (chg_in / chk_in in the first round, ch_g_up /
   ch_s_up after). *)
Definition sbc2_round_stage : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    let cs := Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) in
    (forall a b, inj_g a = inj_g b -> a = b) ->
    (forall a b, inj_s a = inj_s b -> a = b) ->
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec Obj_eq_dec None rfuel cs J = inl ts ->
    ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co d_po
      fuel cs J ts = inl (J', u) ->
    ch_compose Gen_eq_dec Sk_eq_dec G_eq_dec S_eq_dec t u = inl t' ->
    exists igb' isb',
      sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) x o_s d_in d_co d_po d_s fuel_s
        M I out C eds0 igb' isb' J' t'.

(* sbc2_loop_stage (leaf, used inside sbc2_stage_done)
   The loop keeps the stage invariant to its end, with no triggers. *)
Definition sbc2_loop_stage : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : ch_g Gen V -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : ch_s Sk V -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (r r' : nat) J t J' t',
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    let cs := Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) in
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (ch_s_eq_dec Sk_eq_dec V_eq_dec) x o_s d_in d_co d_po d_s fuel_s
      M I out C eds0 igb isb J t ->
    ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel o d_co d_po fuel cs n r J t
      = cho_done r' J' t' ->
    exists igb' isb',
      sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
        (ch_s_eq_dec Sk_eq_dec V_eq_dec) x o_s d_in d_co d_po d_s fuel_s
        M I out C eds0 igb' isb' J' t' /\
      ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
        Obj_eq_dec None rfuel cs J' = inl [].

(* sbc2_stage_in
   Input satisfied: (J, t) is a stage with no triggers.
   Uses: sbc2_input_stage, ch_chase_input_satisfied_iff (proved). *)
Definition sbc2_stage_in : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall J t,
      sbc_in_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I J t ->
      exists C eds0 igb isb,
        sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec Gen_eq_dec Sk_eq_dec x o_s d_in d_co d_po d_s fuel_s
          M I out C eds0 igb isb J t /\
        ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel
          (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))
          J = inl [].

(* sbc2_stage_done
   Done after r rounds: (J, t) is a stage with no triggers.
   Uses: sbc2_input_stage, sbc2_round_stage (first round, chg_in /
   chk_in), sbc2_loop_stage. *)
Definition sbc2_stage_done : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out ->
    forall r J t,
      sbc_done_run V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
        Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I r J t ->
      exists C eds0 igb isb,
        sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
          Sk_eq_dec Obj_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
          (ch_s_eq_dec Sk_eq_dec V_eq_dec) x o_s d_in d_co d_po d_s fuel_s
          M I out C eds0 igb isb J t /\
        ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
          (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
          Obj_eq_dec None rfuel
          (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))
          J = inl [].

(* sbc2_rules_of_no_triggers
   No trigger at a stage means every rule holds in it. *)
Definition sbc2_rules_of_no_triggers : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_pre java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec Obj_eq_dec None rfuel
      (Build_constraints C (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0))
      J = inl [] ->
    sbc2_rules_hold java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec
      Obj_eq_dec x M eds0 (chi_pres J).

(* The four reading clauses for a stage, theta and beta fixed. *)
Definition sbc2_reads {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj) : Prop :=
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  sbc2_r1 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
    (sbc2_theta Gen_eq_dec Sk_eq_dec I t) /\
  sbc2_r2 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
    (sbc2_theta Gen_eq_dec Sk_eq_dec I t)
    (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb) /\
  sbc2_r3 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
    (sbc2_theta Gen_eq_dec Sk_eq_dec I t) /\
  sbc2_r4 java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
    G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
    (sbc2_theta Gen_eq_dec Sk_eq_dec I t).

(* sbc2_read_r1.. sbc2_read_r4
   At a finished stage, J read over T through theta / beta has exactly
   P's entity terms and P's provable equalities. *)
Definition sbc2_read_r1 : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_r1 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
      (sbc2_theta Gen_eq_dec Sk_eq_dec I t).

Definition sbc2_read_r2 : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_r2 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
      (sbc2_theta Gen_eq_dec Sk_eq_dec I t)
      (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb).

Definition sbc2_read_r3 : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_r3 V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
      (sbc2_theta Gen_eq_dec Sk_eq_dec I t).

Definition sbc2_read_r4 : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_r4 java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec (sgt_out_pres out) (chi_pres J)
      (sbc2_theta Gen_eq_dec Sk_eq_dec I t).

(* sbc2_stage_rows
   A finished stage read over T presents P's rows, gr = sbc_ch_gr.
   Uses: sat_presents / sbc2_typed of J's tables, R1..R3,
   rep y:= sat_repr of y read back by beta. *)
Definition sbc2_stage_rows : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_reads java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec M I out igb isb J t ->
    sbc_vrows V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out)
      (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
      (sbc_ch_gr Fk_eq_dec G_eq_dec Gen_eq_dec I J t).

(* sbc2_stage_vals
   A finished stage read over T presents P's values.
   Uses: sbc2_talg_sound / sbc2_talg_complete on J (Cq = J's collage),
   R4, sch_ts C = sch_ts (map_dst M) and T's literals the same over C
   and over T. *)
Definition sbc2_stage_vals : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    sbc2_reads java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec M I out igb isb J t ->
    sbc_vvals java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec S_eq_dec Att_eq_dec (sgt_out_pres out)
      (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec J)
      (sbc_ch_gr Fk_eq_dec G_eq_dec Gen_eq_dec I J t)
      (sbc_ch_sn Sk_eq_dec t).
