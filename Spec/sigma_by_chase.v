(* Piece sigma-by-chase: Sigma computed by the rule chase (a labelled
   stand-in).

   THE RECIPE IN THIS FILE IS OURS. NO SOURCE GIVES IT. The way a
   mapping M: S -> T is turned into one schema and a list of rules
   (EDs) for the chase is written here from the definition of Sigma
   alone (Sigma_M(I) as the left Kan extension of I along M, read
   through the presentation of Remark `SigmaIpresent`). It is not taken
   from CQL, from the paper's algorithms, or from any other program, and
   nothing here says that CQL computes Sigma this way. What the sources
   do fix is the other side of the comparison: Sigma's tables,
   Spec.sigma_tables.sigma_tables.

   The recipe.
     1. One schema, sbc_schema M, that holds S, T and M's
        correspondence:
          entities      inl e for each entity e of S, then inr e for
                        each entity e of T;
          foreign keys  sbcf_src k: inl s -> inl s'  for k: s -> s' of S,
                        sbcf_dst k: inr t -> inr t'  for k: t -> t' of T,
                        sbcf_link e: inl e -> inr (M e) for each entity
                        e of S (M's entity part, read as a foreign key);
          attributes    inl a on inl s for a of S, inr a on inr t for a
                        of T;
          equations     S's equations lifted with sbcf_src and inl,
                        then T's lifted with sbcf_dst and inr (I is an
                        instance of S, so S's equations hold in it);
          typeside      T's.
        The answer is read over T only: the entities inr e, the foreign
        keys sbcf_dst k, the labelled nulls, and the values of the
        attributes inr a in the type algebra.
     2. The rules. sbc_eds gives one equation for each foreign key and
        each attribute of S, each as a rule with one forall variable x
        on an entity inl s, no exists variables, no forall-where
        equations and one equation in the conclusion:
          for k: s -> s' with image (_, p):
            sbcf_link s' (sbcf_src k x) = p (sbcf_link s x)
          for a: s -> ty with image (lambda v. t):
            inl a x = t[v:= sbcf_link s x]
        sbc_rules joins them by entity: for each entity s of S that has
        any, one rule  forall x: inl s. (all those equations). These
        are the rules the chase runs. Every variable is entity-sorted;
        the attribute agreement is an equation on the entity variable x.
     3. I placed on that schema, sbc_place: each generator g: e
        becomes g: inl e, the labelled nulls stay, each equation is
        lifted with sbcf_src and inl. Then each external value that
        occurs in the rules' conclusions is declared, as pi_declare
        does: one equation o = o (no variables) for each, added to the
        placed presentation (sbc_rule_lits, sbc_declare). Its tables
        come from the same
        guarded saturation and type algebra sigma_tables uses
        (saturate_inst_guarded, talg_of), its question function from
        the decider given (sbc_input).
     4. Spec.rel_chase.ch_chase run with sbc_rules on that instance,
        with its round bound n and colimit fuel as inputs and its
        default redundancy option (rr = None); sbc_chase.

   What is stated (sigma_by_chase_iso): when S and T pass the schema check (Spec.base_schema_check.sch_check, which runs the typeside check ts_check on their typeside first), I is over S
   (inst_sch I = map_src M) and passes the instance check
   (Spec.base_instance_check.inst_check), M passes the mapping
   check (Spec.base_mapping_check.map_check), both with the one
   external-type table java_tys of the typeside S and T share (S and T
   have the same typeside record, sch_ts (map_src M) = sch_ts (map_dst
   M): a mapping is "constant on type sides", MapExpRaw.md), M respects S's equations
   (Spec.map_respects_lits.map_respects_lits: each one translates to an
   equation provable from T's, with the accepted literals of its two
   sides declared), the recipe, the input and the chase all finish
   (sbc_ok_input or sbc_ok_done), sigma_tables finishes (sgt_ok), and
   every decider used answers rightly, the chase's instance read over T
   and Sigma's tables are the same up to a one-to-one renaming of row
   ids and a one-to-one correspondence between the labelled nulls that
   occur on each side (asked only on those; no null name that does not
   occur is needed): the same rows for each entity of T, the
   same foreign keys of T, the same labelled nulls with their types, and
   the same attribute values: for any two terms over T's typeside built
   from T's attribute values at rows and from labelled nulls, the two
   are provably equal in the chase's type algebra exactly when their
   renamings are provably equal in Sigma's (sbc_talg_eq: provable in the
   empty context, from T's typeside equations and the type algebra's
   equations, with all external values T accepts, on both sides: the
   project's wide reading of literals, Spec.sigma_pointwise.lit_provable
   with Spec.sigma_pointwise.lit_ok on T).
   Nothing is said about runs that stop. Every saturation in the run is
   over the one schema, where the links and S's foreign keys are free
   until the chase adds the rules' equations: when a cycle of T (or of
   S) is cut only by a rule's equation, the placed instance or a colimit
   of the chase is infinite and the run stops out of steps, while Sigma
   itself is finite. Such inputs are not covered.

   Not assumed: the Sigma check (Spec.sigma_check.sigma_check). It
   compares schema expressions, which the records here do not hold; its
   counterpart on records is inst_sch I = map_src M, which is assumed.
   Not assumed either, though CQL runs them on this path by default:
   the consistency check of I (Spec.base_consistency) and of Sigma's
   result (Spec.sigma_consistency), the triviality checks and the
   choice of decider (Spec.base_trivial_check, Spec.base_decide_auto),
   the divergence pre-check on I over S (Spec.base_diverge_guard), and
   the option check (Spec.base_options_allowed). Each only refuses; none
   changes a table, a row or an equation that either side computes.
   CQL's checks with no spec (zzz.validate, validateMore, the
   java parts, the reading of schema equations) are not assumed.
   The list, with the reason for each: statement.md, "Input checks".

   Built against Spec/rel_chase.v of 1468 lines (ch_chase, ch_inst
   with mk_ch_inst, ch_outcome with cho_input_satisfied and cho_done).*)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.sigma_tables.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_decide_sound Spec.base_translate
  Spec.rel_colimit Spec.map_respects_lits Spec.base_typeside
  Spec.base_instance_check Spec.base_mapping_check Spec.pi_inst
  Spec.sigma_pointwise Spec.base_saturate_correct Spec.base_schema_check.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Names of the one schema.                                            *)
(* ------------------------------------------------------------------ *)

(* Its foreign keys: those of S, those of T, and one link for each
   entity of S. Its entities are En1 + En2, its attributes Att1 + Att2. *)
Inductive sbc_fk (En1 Fk1 Fk2 : Type) : Type :=
| sbcf_src (k : Fk1)
| sbcf_dst (k : Fk2)
| sbcf_link (e : En1).

Arguments sbcf_src {En1 Fk1 Fk2} k.
Arguments sbcf_dst {En1 Fk1 Fk2} k.
Arguments sbcf_link {En1 Fk1 Fk2} e.

Definition sbc_fk_eq_dec {En1 Fk1 Fk2 : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    : forall x y : sbc_fk En1 Fk1 Fk2, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition sbc_sum_eq_dec {A B : Type}
    (A_eq_dec : forall x y : A, {x = y} + {x <> y})
    (B_eq_dec : forall x y : B, {x = y} + {x <> y})
    : forall x y : (A + B)%type, {x = y} + {x <> y}.
Proof. decide equality. Defined.

(* ------------------------------------------------------------------ *)
(* Renaming the foreign keys and attributes of a term.                 *)
(* ------------------------------------------------------------------ *)

(* The same term with each foreign key k read as fk k and each
   attribute a as att a; variables, symbols, generators, labelled nulls
   and external values are kept. *)
Fixpoint sbc_term_map {V Ty Sym FkA AttA FkB AttB Gen Sk Obj : Type}
    (fk : FkA -> FkB) (att : AttA -> AttB)
    (t : term V Ty Sym FkA AttA Gen Sk Obj) {struct t}
    : term V Ty Sym FkB AttB Gen Sk Obj :=
  match t with
  | t_var y => t_var y
  | t_sym f args => t_sym f (map (sbc_term_map fk att) args)
  | t_att a arg => t_att (att a) (sbc_term_map fk att arg)
  | t_fk k arg => t_fk (fk k) (sbc_term_map fk att arg)
  | t_gen g => t_gen g
  | t_sk s => t_sk s
  | t_obj o ty => t_obj o ty
  end.

(* ------------------------------------------------------------------ *)
(* What can stop the recipe.                                           *)
(* ------------------------------------------------------------------ *)

(* An entity, foreign key or attribute of S that M gives no image. *)
Inductive sbc_error (En1 Fk1 Att1 : Type) : Type :=
| sbce_no_en_image (e : En1)
| sbce_no_fk_image (k : Fk1)
| sbce_no_att_image (a : Att1).

Arguments sbce_no_en_image {En1 Fk1 Att1} e.
Arguments sbce_no_fk_image {En1 Fk1 Att1} k.
Arguments sbce_no_att_image {En1 Fk1 Att1} a.

(* f on every element in order: all the answers, or the first error. *)
Fixpoint sbc_all {A B E : Type} (f : A -> (B + E)%type) (l : list A)
    : (list B + E)%type :=
  match l with
  | [] => inl []
  | a :: l' =>
      match f a with
      | inr e => inr e
      | inl b =>
          match sbc_all f l' with
          | inr e => inr e
          | inl bs => inl (b :: bs)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* 1. The one schema.                                                  *)
(* ------------------------------------------------------------------ *)

(* A term of T as a term of the one schema. *)
Definition sbc_lift_dst {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj : Type}
    (t : term V Ty Sym Fk2 Att2 Gen Sk Obj)
    : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Gen Sk Obj :=
  sbc_term_map (@sbcf_dst En1 Fk1 Fk2) (@inr Att1 Att2) t.

(* A term of S as a term of the one schema. *)
Definition sbc_lift_src {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Gen Sk Obj : Type}
    (t : term V Ty Sym Fk1 Att1 Gen Sk Obj)
    : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Gen Sk Obj :=
  sbc_term_map (@sbcf_src En1 Fk1 Fk2) (@inl Att1 Att2) t.

(* The link of an entity e of S: sbcf_link e: inl e -> inr (M e). *)
Definition sbc_link_entry {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (e : En1)
    : ((sbc_fk En1 Fk1 Fk2 * ((En1 + En2) * (En1 + En2)))
       + sbc_error En1 Fk1 Att1)%type :=
  match map_en_img En1_eq_dec M e with
  | Some e2 => inl (sbcf_link e, (inl e, inr e2))
  | None => inr (sbce_no_en_image e)
  end.

Definition sbc_schema {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : (schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj
       + sbc_error En1 Fk1 Att1)%type :=
  let S := map_src M in
  let T := map_dst M in
  match sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens S) with
  | inr e => inr e
  | inl links =>
      inl (Build_schema (sch_ts T)
        (map (@inl En1 En2) (sch_ens S) ++ map (@inr En1 En2) (sch_ens T))
        (map (fun p => (@sbcf_src En1 Fk1 Fk2 (fst p),
                        (@inl En1 En2 (fst (snd p)), @inl En1 En2 (snd (snd p)))))
             (sch_fks S)
         ++ map (fun p => (@sbcf_dst En1 Fk1 Fk2 (fst p),
                        (@inr En1 En2 (fst (snd p)), @inr En1 En2 (snd (snd p)))))
             (sch_fks T)
         ++ links)
        (map (fun p => (@inl Att1 Att2 (fst p), (@inl En1 En2 (fst (snd p)), snd (snd p))))
             (sch_atts S)
         ++ map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
             (sch_atts T))
        (map (fun q => Build_sch_eq (sch_eq_var q) (@inl En1 En2 (sch_eq_en q))
                         (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_lhs q))
                         (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_rhs q)))
             (sch_eqs S)
         ++ map (fun q => Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
                         (sbc_lift_dst (sch_eq_lhs q)) (sbc_lift_dst (sch_eq_rhs q)))
             (sch_eqs T)))
  end.

(* ------------------------------------------------------------------ *)
(* 2. The rules.                                                       *)
(* ------------------------------------------------------------------ *)

Definition sbc_ed {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (x : V) (s : En1)
    (l r : sch_term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    : ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj :=
  Build_ed [(x, s_en (inl s))] [] [] [(l, r)] false.

(* For k: s -> s' of S with image (_, p):
     forall x: inl s. sbcf_link s' (sbcf_src k x) = p (sbcf_link s x). *)
Definition sbc_fk_ed {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (p : Fk1 * (En1 * En1))
    : (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj
       + sbc_error En1 Fk1 Att1)%type :=
  let k := fst p in
  let s := fst (snd p) in
  let s' := snd (snd p) in
  match map_fk_img Fk1_eq_dec M k with
  | None => inr (sbce_no_fk_image k)
  | Some (_, path) =>
      inl (sbc_ed x s
        (t_fk (sbcf_link s') (t_fk (sbcf_src k) (t_var x)))
        (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
           (t_fk (sbcf_link s) (t_var x))))
  end.

(* For a: s -> ty of S with image lambda v. t:
     forall x: inl s. inl a x = t[v:= sbcf_link s x]. *)
Definition sbc_att_ed {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (p : Att1 * (En1 * Ty))
    : (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj
       + sbc_error En1 Fk1 Att1)%type :=
  let a := fst p in
  let s := fst (snd p) in
  match map_att_img Att1_eq_dec M a with
  | None => inr (sbce_no_att_image a)
  | Some i =>
      inl (sbc_ed x s
        (t_att (@inl Att1 Att2 a) (t_var x))
        (Spec.base_translate.term_subst1 V_eq_dec (ai_var i)
           (t_fk (sbcf_link s) (t_var x))
           (sbc_lift_dst (ai_term i))))
  end.

(* The rules: one per foreign key of S (first entry of each key), then
   one per attribute of S (first entry of each key). *)
Definition sbc_eds {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : (list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
       + sbc_error En1 Fk1 Att1)%type :=
  match sbc_all (sbc_fk_ed Fk1_eq_dec x M)
          (dedup_keys Fk1_eq_dec (sch_fks (map_src M))) with
  | inr e => inr e
  | inl e1 =>
      match sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
              (dedup_keys Att1_eq_dec (sch_atts (map_src M))) with
      | inr e => inr e
      | inl e2 => inl (e1 ++ e2)
      end
  end.

(* The entity s of a rule whose one forall variable is on inl s. *)
Definition sbc_ed_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (e : ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    : option En1 :=
  match ed_as e with
  | [(_, s_en (inl s))] => Some s
  | _ => None
  end.

(* The rules the chase runs: sbc_eds joined by entity. For each entity
   s of S (once each), one rule
     forall x: inl s. (the conclusions of all rules of sbc_eds on inl s)
   and no rule for an entity with none. *)
Definition sbc_rules {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (x : V) (ens : list En1)
    (eds : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj) :=
  flat_map (fun s =>
    match flat_map (@ed_ewh _ _ _ _ _ _ _)
            (filter (fun e => match sbc_ed_en e with
                              | Some s' => if En1_eq_dec s s' then true else false
                              | None => false
                              end) eds) with
    | [] => []
    | c => [Build_ed [(x, s_en (inl s))] [] [] c false]
    end) (nodup En1_eq_dec ens).

(* ------------------------------------------------------------------ *)
(* 3. I placed on the one schema, and its tables.                      *)
(* ------------------------------------------------------------------ *)

Definition sbc_place {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
        Gen Sk Obj :=
  Build_inst_pres C
    (map (fun p => (fst p, @inl En1 En2 (snd p))) (inst_gens I))
    (inst_sks I)
    (map (fun q => Build_inst_eq (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (ieq_lhs q))
                                 (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (ieq_rhs q)))
         (inst_eqs I)).

(* The external values (literals) the rules' conclusions hold, each
   with its type, left to right (Spec.base_collage.term_objs). *)
Definition sbc_rule_lits {V Ty Sym En Fk Att Obj : Type}
    (eds : list (ed V Ty En Sym Fk Att Obj)) : list (Obj * Ty) :=
  flat_map (fun e => flat_map (fun p => Spec.base_collage.term_objs (fst p)
                                        ++ Spec.base_collage.term_objs (snd p))
                              (ed_ewh e)) eds.

(* P with each external value o: ty of ls declared: the equation o = o
   added after P's equations, as Spec.pi_inst.pi_declare does for a
   collage. A decider built from P knows an external value only through
   the equations it occurs in; o = o holds in every model. *)
Definition sbc_declare {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (ls : list (Obj * Ty))
    : inst_pres V Ty En Sym Fk Att Gen Sk Obj :=
  Build_inst_pres (inst_sch P) (inst_gens P) (inst_sks P)
    (inst_eqs P
     ++ map (fun p : Obj * Ty =>
               Build_inst_eq (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))) ls).

(* What can stop the tables of the placed instance. *)
Inductive sbc_in_error (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| sbci_diverge (fk : Fk)
| sbci_sat (w : sat_stop V Ty En Sym Fk Att Gen Sk Obj)
| sbci_talg (w : talg_stop V Ty En Sym Fk Att Gen Sk Obj).

Arguments sbci_diverge {V Ty En Sym Fk Att Gen Sk Obj} fk.
Arguments sbci_sat {V Ty En Sym Fk Att Gen Sk Obj} w.
Arguments sbci_talg {V Ty En Sym Fk Att Gen Sk Obj} w.

(* An instance presentation as the chase reads it: guarded saturation,
   type algebra, and the decider's question function. *)
Definition sbc_input {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (o : diverge_opts)
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : (ch_inst V Ty En Sym Fk Att Gen Sk Obj
       + sbc_in_error V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match saturate_inst_guarded En_eq_dec Fk_eq_dec Gen_eq_dec o d fuel P with
  | gr_may_diverge fk => inr (sbci_diverge fk)
  | gr_run (run_stop w) => inr (sbci_sat w)
  | gr_run (run_ok T) =>
      match talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              (inst_sch P) (inst_collage P) T with
      | ta_stop w => inr (sbci_talg w)
      | ta_ok A => inl (mk_ch_inst P T A (ask (d fuel (inst_collage P))))
      end
  end.

(* ------------------------------------------------------------------ *)
(* Reading an answer over T.                                           *)
(* ------------------------------------------------------------------ *)

(* What is compared: the rows of each entity of T, the foreign keys of
   T on row ids, the labelled nulls (the generators inl s of the type
   algebra) with their types, and the type algebra itself, with the
   name sv_att a under which the value of T's attribute a at row x is
   the generator inr (x, sv_att a). N is the type of labelled nulls, A
   that of the attribute names of the type algebra. *)
Record sbc_view (V Ty Sym En Fk Att Obj N A : Type) : Type := mk_sbc_view {
  sv_rows  : En -> list nat;
  sv_fk    : Fk -> nat -> option nat;
  sv_nulls : list (N * Ty);
  sv_att   : Att -> A;
  sv_talg  : talg V Ty Sym N A Obj
}.

Arguments mk_sbc_view {V Ty Sym En Fk Att Obj N A} _ _ _ _ _.
Arguments sv_rows {V Ty Sym En Fk Att Obj N A} _ _.
Arguments sv_fk {V Ty Sym En Fk Att Obj N A} _ _ _.
Arguments sv_nulls {V Ty Sym En Fk Att Obj N A} _.
Arguments sv_att {V Ty Sym En Fk Att Obj N A} _ _.
Arguments sv_talg {V Ty Sym En Fk Att Obj N A} _.

(* The labelled-null generators of a type algebra, with their types. *)
Definition sbc_talg_nulls {V Ty Sym Sk Att Obj : Type}
    (A : talg V Ty Sym Sk Att Obj) : list (Sk * Ty) :=
  flat_map (fun p => match fst p with
                     | inl s => [(s, snd p)]
                     | inr _ => []
                     end) (talg_sks A).

(* An instance on the one schema, read over T. The value of T's
   attribute a at row x is the generator x.(inr a) of its type algebra. *)
Definition sbc_chase_view {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk Obj)
    : sbc_view V Ty Sym En2 Fk2 Att2 Obj Sk (Att1 + Att2) :=
  mk_sbc_view
    (fun e => sat_en (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_tables J)
                     (inr e))
    (fun k x => sat_fk (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                       (chi_tables J) (sbcf_dst k) x)
    (sbc_talg_nulls (chi_talg J))
    (@inr Att1 Att2)
    (chi_talg J).

(* Sigma's tables, read the same way. The value of attribute a at row x
   is the generator x.a. *)
Definition sbc_sigma_view {V Ty Sym En2 Fk2 Att2 Gen Sk Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    : sbc_view V Ty Sym En2 Fk2 Att2 Obj Sk Att2 :=
  mk_sbc_view
    (fun e => sat_en En2_eq_dec (sgt_out_tables out) e)
    (fun k x => sat_fk Fk2_eq_dec (sgt_out_tables out) k x)
    (sbc_talg_nulls (sgt_out_talg out))
    (fun a => a)
    (sgt_out_talg out).

(* ------------------------------------------------------------------ *)
(* 4. The whole run.                                                   *)
(* ------------------------------------------------------------------ *)

(* sbc_ok_input v: the placed instance already satisfies the rules;
   sbc_ok_done r v: the chase finished after round r; otherwise the
   reason it did not finish, passed on unchanged. *)
Inductive sbc_result (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    : Type :=
| sbc_ok_input (v : sbc_view V Ty Sym En2 Fk2 Att2 Obj Sk (Att1 + Att2))
| sbc_ok_done (r : nat)
    (v : sbc_view V Ty Sym En2 Fk2 Att2 Obj (ch_s Sk V) (Att1 + Att2))
| sbc_no_recipe (e : sbc_error En1 Fk1 Att1)
| sbc_no_input (w : sbc_in_error V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
                      (Att1 + Att2) Gen Sk Obj)
| sbc_not_finished (c : ch_outcome V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
                          (Att1 + Att2) Gen Sk Obj).

Arguments sbc_ok_input {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} v.
Arguments sbc_ok_done {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} r v.
Arguments sbc_no_recipe {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments sbc_no_input {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sbc_not_finished {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} c.

(* The decider types the run takes, all on the one schema. *)
Definition sbc_dec (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj : Type) : Type :=
  decider V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj
    (collage V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj).

(* x: the name of the rules' one variable. o: the divergence options.
   d_in: the decider for the placed instance; d_co, d_po: the
   chase's two deciders. fuel: saturation and colimit fuel. rfuel:
   the chase's redundancy-removal bound. n: the chase's round bound. *)
Definition sbc_chase {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (x : V) (o : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              (ch_g Gen V) (ch_s Sk V) Obj)
    (fuel rfuel n : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    : sbc_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj :=
  let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
  let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
  let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
  match sbc_schema En1_eq_dec M with
  | inr e => sbc_no_recipe e
  | inl C =>
  match sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
          V_eq_dec Fk1_eq_dec Att1_eq_dec x M with
  | inr e => sbc_no_recipe e
  | inl eds0 =>
  let eds := sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0 in
  match sbc_input V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o d_in fuel
          (sbc_declare (sbc_place C I) (sbc_rule_lits eds)) with
  | inr w => sbc_no_input w
  | inl I0 =>
  match ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec None rfuel o d_co d_po
          fuel (Build_constraints C eds) n I0 with
  | cho_input_satisfied J _ =>
      sbc_ok_input (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec
                      Fk2_eq_dec J)
  | cho_done r J _ =>
      sbc_ok_done r (sbc_chase_view En1_eq_dec Fk1_eq_dec En2_eq_dec
                       Fk2_eq_dec J)
  | c => sbc_not_finished c
  end
  end
  end
  end.

(* ------------------------------------------------------------------ *)
(* Equality of values in a type algebra.                               *)
(* ------------------------------------------------------------------ *)

(* The same term with each labelled null s read as h s. *)
Fixpoint sbc_sk_map {V Ty Sym Fk Att Gen SkA SkB Obj : Type}
    (h : SkA -> SkB) (t : term V Ty Sym Fk Att Gen SkA Obj) {struct t}
    : term V Ty Sym Fk Att Gen SkB Obj :=
  match t with
  | t_var y => t_var y
  | t_sym f args => t_sym f (map (sbc_sk_map h) args)
  | t_att a arg => t_att a (sbc_sk_map h arg)
  | t_fk k arg => t_fk k (sbc_sk_map h arg)
  | t_gen g => t_gen g
  | t_sk s => t_sk (h s)
  | t_obj o ty => t_obj o ty
  end.

(* The same term with each labelled null s read as h s, when h answers
   for every labelled null the term holds; None as soon as h answers
   None for one of them. *)
Fixpoint sbc_sk_omap {V Ty Sym Fk Att Gen SkA SkB Obj : Type}
    (h : SkA -> option SkB) (t : term V Ty Sym Fk Att Gen SkA Obj) {struct t}
    : option (term V Ty Sym Fk Att Gen SkB Obj) :=
  match t with
  | t_var y => Some (t_var y)
  | t_sym f args =>
      option_map (t_sym f)
        ((fix go (l : list (term V Ty Sym Fk Att Gen SkA Obj))
             : option (list (term V Ty Sym Fk Att Gen SkB Obj)) :=
            match l with
            | [] => Some []
            | a :: l' =>
                match sbc_sk_omap h a, go l' with
                | Some a', Some r => Some (a' :: r)
                | _, _ => None
                end
            end) args)
  | t_att a arg => option_map (t_att a) (sbc_sk_omap h arg)
  | t_fk k arg => option_map (t_fk k) (sbc_sk_omap h arg)
  | t_gen g => Some (t_gen g)
  | t_sk s => option_map t_sk (h s)
  | t_obj o ty => Some (t_obj o ty)
  end.

(* The labelled nulls a term holds, left to right. *)
Fixpoint sbc_term_sks {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : list Sk :=
  match t with
  | t_var _ => []
  | t_sym _ args => flat_map sbc_term_sks args
  | t_att _ arg => sbc_term_sks arg
  | t_fk _ arg => sbc_term_sks arg
  | t_gen _ => []
  | t_sk s => [s]
  | t_obj _ _ => []
  end.

Definition sbc_empty_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

Definition sbc_tgen_eq_dec {N A : Type}
    (N_eq_dec : forall x y : N, {x = y} + {x <> y})
    (A_eq_dec : forall x y : A, {x = y} + {x <> y})
    : forall x y : talg_gen N A, {x = y} + {x <> y}.
Proof.
  unfold talg_gen. decide equality. decide equality. apply Nat.eq_dec.
Defined.

(* The type algebra A over the typeside ts as a collage: ts's types
   and symbols; no entities, attributes, foreign keys or generators;
   A's generators as its labelled nulls; ts's equations (context on the
   type side, sides read with no labelled nulls), then A's equations,
   each with the empty context. *)
Definition sbc_talg_col {V Ty Sym N A Obj : Type}
    (ts : Spec.base_typeside.typeside V Ty Sym Obj) (TA : talg V Ty Sym N A Obj)
    : collage V Ty Empty_set Sym Empty_set Empty_set Empty_set
        (talg_gen N A) Obj :=
  Build_collage (Spec.base_typeside.ts_sig ts) [] [] [] [] (talg_sks TA)
    (map (fun e => Build_col_eq
            (map (fun p => (fst p, @inl Ty Empty_set (snd p))) (Spec.base_typeside.ts_eq_ctx e))
            (sbc_sk_map (fun z : Empty_set => match z with end) (Spec.base_typeside.ts_eq_lhs e))
            (sbc_sk_map (fun z : Empty_set => match z with end) (Spec.base_typeside.ts_eq_rhs e)))
         (Spec.base_typeside.ts_eqs ts)
     ++ map (fun p => Build_col_eq [] (fst p) (snd p)) (talg_eqs TA)).

(* u = w is provable, in the empty context, in the theory of the type
   algebra TA over the typeside of T (sbc_talg_col, its theory
   Spec.base_saturate_correct.col_theory), with all accepted external
   values: the project's wide reading of literals,
   Spec.sigma_pointwise.lit_provable, with some finite list of external
   values added that T accepts (Spec.sigma_pointwise.lit_ok java_tys
   obj_test T). An accepted external value is a constant of the
   typeside, so a type that accepts one has a value in every type
   algebra, whether or not TA's equations mention it. *)
Definition sbc_talg_eq {V Ty En Sym Fk Att Obj Cls N A : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
    (A_eq_dec   : forall x y : A,   {x = y} + {x <> y})
    (T : schema V Ty En Sym Fk Att Obj) (TA : talg V Ty Sym N A Obj)
    (u w : talg_term V Ty Sym N A Obj) : Prop :=
  Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    sbc_empty_eq_dec sbc_empty_eq_dec sbc_empty_eq_dec
    (sbc_tgen_eq_dec N_eq_dec A_eq_dec) Obj_eq_dec sbc_empty_eq_dec
    (Spec.base_saturate_correct.col_theory (sbc_talg_col (sch_ts T) TA))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test T) [] u w.

(* ------------------------------------------------------------------ *)
(* The same up to renaming.                                            *)
(* ------------------------------------------------------------------ *)

(* A value term over T: a type-algebra term whose generators are
   labelled nulls (inl n) and cells (inr (x, a)) for attributes a of T.
   sbc_cell_in v reads such a generator in v's own type algebra. *)
Definition sbc_cell_in {V Ty Sym En Fk Att Obj N A : Type}
    (v : sbc_view V Ty Sym En Fk Att Obj N A)
    (z : talg_gen N Att) : talg_gen N A :=
  match z with
  | inl n => inl n
  | inr (x, a) => inr (x, sv_att v a)
  end.

(* A generator of a value term that is in v: a labelled null of v, or
   a cell (x, a) with a: e -> ty an attribute of T (first entry of a)
   and x a row of the entity e of T in v. *)
Definition sbc_cell_of {V Ty Sym En Fk Att Obj N A : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (T : schema V Ty En Sym Fk Att Obj)
    (v : sbc_view V Ty Sym En Fk Att Obj N A)
    (z : talg_gen N Att) : Prop :=
  match z with
  | inl n => In n (map fst (sv_nulls v))
  | inr (x, a) =>
      exists e ty,
        Spec.base_saturate.key_lookup Att_eq_dec a (sch_atts T) = Some (e, ty)
        /\ In e (sch_ens T) /\ In x (sv_rows v e)
  end.

(* A generator renamed by f (rows, entity by entity: the entity of a
   cell is the source of its attribute in T) and g (labelled nulls, a
   partial correspondence: g n = None means n has no partner). None
   when g has no partner for the null, or when a is not an attribute
   of T. *)
Definition sbc_cell_ren {V Ty Sym En Fk Att Obj N1 N2 : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (T : schema V Ty En Sym Fk Att Obj)
    (f : En -> nat -> nat) (g : N1 -> option N2)
    (z : talg_gen N1 Att) : option (talg_gen N2 Att) :=
  match z with
  | inl n => option_map inl (g n)
  | inr (x, a) =>
      match Spec.base_saturate.key_lookup Att_eq_dec a (sch_atts T) with
      | Some (e, _) => Some (inr (f e x, a))
      | None => None
      end
  end.

(* v1 and v2 are the same over T up to a one-to-one renaming f e of the
   row ids of each entity e and a one-to-one correspondence g between
   the labelled nulls that occur in v1 (sv_nulls v1) and those that
   occur in v2 (sv_nulls v2). g is partial (N1 -> option N2) and only
   its answers on v1's occurring nulls are asked; no null name that
   does not occur is needed on either side.
     - rows: f e is one-to-one on v1's rows of e and maps them onto
       v2's rows of e (as lists, up to order);
     - foreign keys: each foreign key k: s -> t of T (first entry of k)
       commutes with the renaming on the rows of s;
     - labelled nulls: g answers Some on every null of v1 (forced by
       the list equation: every entry on the right is Some), is
       one-to-one on v1's nulls, and maps them, with their types, onto
       v2's nulls (as lists, up to order);
     - attribute values: for any two value terms u, w over T whose
       generators are all in v1, the renaming (rows by f, nulls by g)
       succeeds on both, giving u2 and w2, and u = w is provable in
       v1's type algebra exactly when u2 = w2 is provable in v2's, both
       over T's typeside and both with all external values T accepts
       (sbc_talg_eq: the wide reading of literals,
       Spec.sigma_pointwise.lit_provable with lit_ok on T). *)
Definition sbc_iso {V Ty Sym En Fk Att Obj Cls N1 N2 A1 A2 : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (N1_eq_dec  : forall x y : N1,  {x = y} + {x <> y})
    (A1_eq_dec  : forall x y : A1,  {x = y} + {x <> y})
    (N2_eq_dec  : forall x y : N2,  {x = y} + {x <> y})
    (A2_eq_dec  : forall x y : A2,  {x = y} + {x <> y})
    (T : schema V Ty En Sym Fk Att Obj)
    (v1 : sbc_view V Ty Sym En Fk Att Obj N1 A1)
    (v2 : sbc_view V Ty Sym En Fk Att Obj N2 A2) : Prop :=
  exists (f : En -> nat -> nat) (g : N1 -> option N2),
    (forall e, In e (sch_ens T) ->
       (forall a b, In a (sv_rows v1 e) -> In b (sv_rows v1 e) ->
                    f e a = f e b -> a = b)
       /\ Permutation (map (f e) (sv_rows v1 e)) (sv_rows v2 e))
    /\ (forall k s t, Spec.base_saturate.key_lookup Fk_eq_dec k (sch_fks T) = Some (s, t) ->
          In s (sch_ens T) ->
          forall a, In a (sv_rows v1 s) ->
            option_map (f t) (sv_fk v1 k a) = sv_fk v2 k (f s a))
    /\ (forall a b, In a (map fst (sv_nulls v1)) ->
                    In b (map fst (sv_nulls v1)) -> g a = g b -> a = b)
    /\ Permutation (map (fun p => (g (fst p), snd p)) (sv_nulls v1))
                   (map (fun p => (Some (fst p), snd p)) (sv_nulls v2))
    /\ (forall u w : talg_term V Ty Sym N1 Att Obj,
          (forall z, In z (sbc_term_sks u ++ sbc_term_sks w) ->
                     sbc_cell_of Att_eq_dec T v1 z) ->
          exists u2 w2 : talg_term V Ty Sym N2 Att Obj,
            sbc_sk_omap (sbc_cell_ren Att_eq_dec T f g) u = Some u2
            /\ sbc_sk_omap (sbc_cell_ren Att_eq_dec T f g) w = Some w2
            /\ (sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                  Obj_eq_dec N1_eq_dec A1_eq_dec T (sv_talg v1)
                  (sbc_sk_map (sbc_cell_in v1) u) (sbc_sk_map (sbc_cell_in v1) w)
                <->
                sbc_talg_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                  Obj_eq_dec N2_eq_dec A2_eq_dec T (sv_talg v2)
                  (sbc_sk_map (sbc_cell_in v2) u2) (sbc_sk_map (sbc_cell_in v2) w2))).

(* ------------------------------------------------------------------ *)
(* Deciders that answer rightly.                                       *)
(* ------------------------------------------------------------------ *)

(* Whenever d builds a question function for a collage Z, its answers
   are right for Z's equations (Spec.base_decide_sound.answers_right). *)
Definition sbc_decider_right {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
           (collage V Ty En Sym Fk Att Gen Sk Obj)) : Prop :=
  forall fuel Z q, d fuel Z = built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (col_to_kb Z) q.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_by_chase.v). Statement only.         *)
(* ------------------------------------------------------------------ *)

(* When I is over S and passes the instance check, M passes the
   mapping check (both checks with the one external-type table java_tys
   of the typeside S and T share, sch_ts (map_src M) = sch_ts (map_dst M)), M respects S's equations (Spec.map_respects_lits:
   each one translates to an equation provable in T's collage, with the
   accepted literals of the two sides declared), the chase finishes and
   sigma_tables finishes, with deciders that answer rightly, the chase's
   instance read over T and Sigma's tables are the same up to renaming,
   attribute values included (sbc_iso: each side's equalities of values
   are asked with all external values T accepts, the wide reading of
   literals). Runs that stop are not covered. *)
Definition sigma_by_chase_iso : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d_in ->
    sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec (Spec.rel_colimit.colim_pair_eq_dec Nat.eq_dec V_eq_dec)
      (Spec.rel_colimit.colim_pair_eq_dec Nat.eq_dec V_eq_dec) Obj_eq_dec d_co ->
    sbc_decider_right V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec (Spec.rel_chase.ch_g_eq_dec Gen_eq_dec V_eq_dec)
      (Spec.rel_chase.ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec d_po ->
    sbc_decider_right V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d_s ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    inst_sch I = map_src M ->
    sch_ts (map_src M) = sch_ts (map_dst M) ->
    Spec.base_schema_check.sch_check java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (map_src M) = Spec.base_schema_check.sch_ok ->
    Spec.base_schema_check.sch_check java_tys obj_test
      V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (map_dst M) = Spec.base_schema_check.sch_ok ->
    Spec.base_instance_check.inst_check java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec I = Spec.base_instance_check.inst_ok ->
    Spec.base_mapping_check.map_check java_tys obj_test x
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M
      = Spec.base_mapping_check.map_ok ->
    sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o_s d_s fuel_s M I = sgt_ok out ->
    (forall v,
       sbc_chase V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
         Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I = sbc_ok_input v ->
       sbc_iso java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
         Fk2_eq_dec Att2_eq_dec Sk_eq_dec Att_eq_dec Sk_eq_dec Att2_eq_dec
         (map_dst M) v (sbc_sigma_view En2_eq_dec Fk2_eq_dec out))
    /\
    (forall r v,
       sbc_chase V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
         Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I = sbc_ok_done r v ->
       sbc_iso java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
         Fk2_eq_dec Att2_eq_dec (Spec.rel_chase.ch_s_eq_dec Sk_eq_dec V_eq_dec)
         Att_eq_dec Sk_eq_dec Att2_eq_dec
         (map_dst M) v (sbc_sigma_view En2_eq_dec Fk2_eq_dec out)).
