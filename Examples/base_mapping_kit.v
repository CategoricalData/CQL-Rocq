(* Shared helpers for the examples of piece base-mapping. Not an example
   by itself; the other base_mapping_*.v files import it.
   Nothing here is used by the spec; nothing here is trusted by it.

   Contents
   1. The mapping record of Spec/base_mapping.v with CQL's encoding:
      variables, types, entities, typeside symbols and external values are
      strings; a foreign key and an attribute are (source entity, name),
      as CQL's Fk.Fk(en, name) and Att.Att(en, name). Source and target
      use the same encoding.
   2. Builders: lam (lambda v:en. t), dotted (CQL's short form a -> f.g.b, read here as RawTerm.fold + infer1x).
   3. The three reading functions of the spec, instantiated.
   4. An informal reading of what CQL's Mapping.validate looks
      at (NOT the shape check, which is piece base-mapping-check; this
      only shows that the data of each example can be fed to the term
      check of base_term_type.v and to a walk along the target's foreign
      keys, and what comes out):
        walk       end entity of a path from a start entity, CQL eval0's
                   loop over p.second;
        att_sort   the sort of an attribute image's term in the context
                   (ai_var: ai_en) over the target schema, CQL's
                   dst.type(new Pair<>(v, en2), term);
        report     one line per source entity / foreign key / attribute
                   saying whether its image lines up.
   5. trans_path: CQL Mapping.trans(List<Fk1>), concatenating images. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema.
From CqlCoq Require Export Examples.base_schema_check_kit.
From CqlCoq Require Import Spec.base_mapping.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The record, instantiated.                                        *)
(* ------------------------------------------------------------------ *)

(* mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj *)
Abbreviation MAP := (mapping string string string string K K string K K string).
Abbreviation AI := (att_image string string string string K K string).
Abbreviation TRES :=
  (type_result string string string string K K Empty_set Empty_set string string).

Definition mk_map (S T : SCH) (ens : list (string * string))
  (fks : list (K * (string * list K))) (atts : list (K * AI)) : MAP :=
  Build_mapping S T ens fks atts.

(* ------------------------------------------------------------------ *)
(* 2. Builders.                                                        *)
(* ------------------------------------------------------------------ *)

(* lambda v:en. t *)
Definition lam (v en : string) (t : STM) : AI := Build_att_image v en t.

(* CQL's short form "a -> n1.n2...nk" under "entity A -> en": the names
   are folded onto the variable _x, first name innermost
   (RawTerm.fold(x, "_x")); each name is then read, here, as a
   foreign key of the target starting at the current entity if there is
   one, otherwise as an attribute of the current entity. *)
Fixpoint dotted_go (T : SCH) (cur : string) (t : STM) (ns : list string) : STM :=
  match ns with
  | [] => t
  | n :: ns' =>
      match assoc_lookup pair_dec (cur, n) (sch_fks T) with
      | Some (_, tgt) => dotted_go T tgt (sfk (cur, n) t) ns'
      | None => dotted_go T cur (satt (cur, n) t) ns'
      end
  end.

Definition dotted (T : SCH) (en : string) (ns : list string) : AI :=
  Build_att_image "_x" en (dotted_go T en (sv "_x") ns).

(* ------------------------------------------------------------------ *)
(* 3. The reading functions of the spec.                               *)
(* ------------------------------------------------------------------ *)

Definition en_img (M : MAP) (e : string) : option string :=
  map_en_img string_dec M e.
Definition fk_img (M : MAP) (k : K) : option (string * list K) :=
  map_fk_img pair_dec M k.
Definition att_img (M : MAP) (a : K) : option AI :=
  map_att_img pair_dec M a.

(* ------------------------------------------------------------------ *)
(* 4. The informal reading (not the shape check).                     *)
(* ------------------------------------------------------------------ *)

(* End entity of a path walked from `cur` along the target's foreign
   keys: None if a key is not a target foreign key or starts elsewhere. *)
Fixpoint walk (T : SCH) (cur : string) (p : list K) : option string :=
  match p with
  | [] => Some cur
  | k :: p' =>
      match assoc_lookup pair_dec k (sch_fks T) with
      | Some (s, t) => if string_dec s cur then walk T t p' else None
      | None => None
      end
  end.

Definition tdecls (T : SCH)
  : term_decls string string string K K Empty_set Empty_set string :=
  Build_term_decls (ts_sig (sch_ts T)) [] (sch_ens T) (sch_atts T)
                   (sch_fks T) [] [].

Definition att_sort (T : SCH) (ai : AI) : TRES :=
  term_type jtest (tdecls T) [] [(ai_var ai, ai_en ai)]
            string_dec string_dec string_dec string_dec pair_dec pair_dec
            empty_dec empty_dec (ai_term ai).

Definition opt_eqb (x : option string) (y : string) : bool :=
  match x with Some a => if string_dec a y then true else false | None => false end.

Definition is_ty (r : TRES) (ty : string) : bool :=
  match r with
  | type_ok (s_ty t) => if string_dec t ty then true else false
  | _ => false
  end.

(* One line per source item: its name and whether its image lines up:
   entity: has an image that is a target entity;
   fk k: s -> t: has an image (start, path), start = image of s, the
     walk from start ends at the image of t;
   att a: e -> ty: has an image, its entity = image of e, its term has
     type ty over the target.
   Then: is any key of the mapping not a source key? *)
Definition report (M : MAP) : list (string * bool) :=
  let S := map_src M in
  let T := map_dst M in
  map (fun e => ("entity " ++ e,
         match en_img M e with
         | Some e2 => mem_dec string_dec e2 (sch_ens T)
         | None => false
         end)) (sch_ens S)
  ++ map (fun '(k, (s, t)) => ("fk " ++ fst k ++ "." ++ snd k,
         match fk_img M k, en_img M s, en_img M t with
         | Some (st, p), Some s2, Some t2 =>
             (if string_dec st s2 then true else false)
             && opt_eqb (walk T st p) t2
         | _, _, _ => false
         end)) (sch_fks S)
  ++ map (fun '(a, (e, ty)) => ("att " ++ fst a ++ "." ++ snd a,
         match att_img M a, en_img M e with
         | Some ai, Some e2 =>
             (if string_dec (ai_en ai) e2 then true else false)
             && is_ty (att_sort T ai) ty
         | _, _ => false
         end)) (sch_atts S)
  ++ [("no extra entity keys",
       forallb (fun '(e, _) => mem_dec string_dec e (sch_ens S)) (map_ens M));
      ("no extra fk keys",
       forallb (fun '(k, _) => match assoc_lookup pair_dec k (sch_fks S) with
                               | Some _ => true | None => false end) (map_fks M));
      ("no extra att keys",
       forallb (fun '(a, _) => match assoc_lookup pair_dec a (sch_atts S) with
                               | Some _ => true | None => false end) (map_atts M))].

Definition all_ok (M : MAP) : bool := forallb snd (report M).

(* The items whose line is false. *)
Definition bad_lines (M : MAP) : list string :=
  map fst (filter (fun p => negb (snd p)) (report M)).

(* ------------------------------------------------------------------ *)
(* 5. Translating a source path.  CQL: Mapping.trans(List<Fk1>).       *)
(* ------------------------------------------------------------------ *)

Fixpoint trans_path (M : MAP) (p : list K) : option (list K) :=
  match p with
  | [] => Some []
  | k :: p' =>
      match fk_img M k, trans_path M p' with
      | Some (_, q), Some r => Some (app q r)
      | _, _ => None
      end
  end.

(* Sizes: (entity entries, fk entries, att entries). *)
Definition msize (M : MAP) : nat * nat * nat :=
  (List.length (map_ens M), List.length (map_fks M), List.length (map_atts M)).
