(* The identity transform and composition of transforms
   (Spec/base_transform_id_comp.v), on instances of S = A --f--> B.
   I: a : A.   J: a1, a2 : A and b : B with a1.f = b.   K: k : A.
   t : I -> J sends a to a1; u : J -> K sends a1, a2 to k and b to k.f;
   w : K -> J sends k to a2.
   Known facts: id_J sends each generator to itself; t;u sends a to k;
   id;t = t = t;id; (t;u);w = t;(u;w); composing needs the target of the
   first to be the source of the second, and every generator to have an
   image. These checks are about the two definitions only: that t, u, w
   respect the equations is a separate check (Spec/base_transform_check.v),
   not made here. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_transform_id_comp
  Examples.base_schema_check_kit Examples.base_translate_kit
  Examples.sigma_pres_kit Examples.sigma_functor_kit.
Import ListNotations.
Open Scope string_scope.

(* A transform as its list of images, "generator -> term". *)
Definition tf_lines (T : TF) : list string :=
  map (fun p => fst p ++ " -> " ++ st (snd p)) (tf_gens T)
  ++ map (fun p => "null " ++ fst p ++ " -> " ++ st (snd p)) (tf_sks T).
Definition comp_lines (r : TF + CE) : list string :=
  match r with inl T => tf_lines T | inr e => [show_ce e] end.

Definition E : TS := mk_ts [] [] [].
Definition S : SCH := mk_sch E ["A"; "B"] [fkd "f" "A" "B"] [] [].
Definition I : IP := mk_inst S [("a", "A")] [] [].
Definition J : IP := mk_inst S [("a1", "A"); ("a2", "A"); ("b", "B")] []
  [(fk ("A", "f") (gn "a1"), gn "b")].
Definition K : IP := mk_inst S [("k", "A")] [] [].
Definition t : TF := mk_tf I J [("a", gn "a1")] [].
Definition u : TF := mk_tf J K [("a1", gn "k"); ("a2", gn "k"); ("b", fk ("A", "f") (gn "k"))] [].
Definition w : TF := mk_tf K J [("k", gn "a2")] [].

Example id_images : tf_lines (tid J) = ["a1 -> gen:a1"; "a2 -> gen:a2"; "b -> gen:b"].
Proof. vm_compute. reflexivity. Qed.

Example comp_images : comp_lines (comp t u) = ["a -> gen:k"].
Proof. vm_compute. reflexivity. Qed.

(* same_b: same source, same target, same image of every generator and
   labelled null of the source. *)
Example unit_laws :
  (match comp (tid I) t with inl T => same_b T t | inr _ => false end,
   match comp t (tid J) with inl T => same_b T t | inr _ => false end) = (true, true).
Proof. vm_compute. reflexivity. Qed.

Example assoc :
  match comp t u, comp u w with
  | inl tu, inl uw =>
      match comp tu w, comp t uw with
      | inl l, inl r => (same_b l r, tf_lines l)
      | _, _ => (false, [])
      end
  | _, _ => (false, [])
  end = (true, ["a -> gen:a2"]).
Proof. vm_compute. reflexivity. Qed.

(* u;t: u ends at K, t starts at I. *)
Example comp_mismatch : comp u t = inr tce_mismatch.
Proof. vm_compute. reflexivity. Qed.

(* A first transform with no image for a. *)
Example comp_no_image : comp (mk_tf I J [] []) u = inr (tce_no_image (tfm_gen "a")).
Proof. vm_compute. reflexivity. Qed.

(* a goes to a2.f, and the second transform has no image for a2. *)
Example comp_bad_image :
  comp (mk_tf I J [("a", fk ("A", "f") (gn "a2"))] []) (mk_tf J K [("a1", gn "k")] [])
  = inr (tce_bad_image (tfm_gen "a") (tfm_gen "a2")).
Proof. vm_compute. reflexivity. Qed.
