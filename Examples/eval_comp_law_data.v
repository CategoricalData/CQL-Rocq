(* Named inputs for the examples of piece eval-comp-law. Values only; no answers.

   cb_*  compose_builtin: CQL's Compose.cql lines 1-128 cut to the empty
         typeside:
         schemas S, T, U, queries qUT: U -> T, qTS: T -> S, instance
         I on U (one generator per entity).
   cb_I2 a larger instance on the same U (own): three u11 rows, one of
         them (m3) with u11.l = m1, so the path equation u11.l.l = u11.l
         is used; several u12, u21, u22 rows, two u3 and two u3x rows.
   e0_*  the empty schema three times, empty queries, empty instance.
   one_* one table a, the identity-shaped queries a -> a, three rows.
   pr_*  a product then a diagonal: Q1: A -> P with from x:a y:a, Q2:
         P -> R with from z:p w:p where z = w.
   no_*  a foreign key that is not onto: S has f: a -> b; I has b rows
         that no a row reaches. Q1 copies S; Q2 keeps a with its key.
   *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_schema Spec.rel_query
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit.
Import ListNotations.
Open Scope string_scope.

(* ------------------------------------------------------------------ *)
(* compose_builtin                                                     *)
(* ------------------------------------------------------------------ *)

Definition cb_S : SCH := sch0 ["s"; "s0"] [("ss", ("s0", "s"))] [].
Definition cb_T : SCH :=
  sch0 ["t1"; "t2"; "t3"]
    [("f", ("t1", "t3")); ("g", ("t2", "t3")); ("l", ("t1", "t1")); ("h", ("t2", "t1"))]
    [seq "x" "t1" (svar "x") (spath "x" ["l"])].
Definition cb_U : SCH :=
  sch0 ["u11"; "u12"; "u21"; "u22"; "u3"; "u3x"]
    [("f1", ("u11", "u3")); ("f2", ("u12", "u3")); ("f1x", ("u11", "u3x"));
     ("f2x", ("u12", "u3x")); ("h", ("u21", "u11")); ("l", ("u11", "u11"));
     ("g1", ("u21", "u3")); ("g2", ("u22", "u3")); ("h2", ("u21", "u11"));
     ("h3", ("u22", "u12"))]
    [seq "x" "u11" (spath "x" ["l"; "l"]) (spath "x" ["l"])].

Definition cb_qUT : QRY := Build_query cb_U cb_T
  [("t1", blk [ent "u11" "u11"; ent "u12" "u12"]
            [(path "u11" ["l"; "l"; "f1"], path "u12" ["f2"])]);
   ("t2", blk [ent "u21" "u21"; ent "u22" "u22"]
            [(path "u21" ["g1"], path "u22" ["g2"]);
             (path "u21" ["h2"; "l"; "l"; "f1"], path "u22" ["h3"; "f2"])]);
   ("t3", blk [ent "u3" "u3"; ent "u3x" "u3x"] [])]
  []
  [("f", clause [("u3", path "u11" ["f1"]); ("u3x", path "u12" ["f2x"])] []);
   ("l", clause [("u11", gen "u11"); ("u12", gen "u12")] []);
   ("g", clause [("u3", path "u21" ["g1"]); ("u3x", path "u21" ["h"; "f1x"])] []);
   ("h", clause [("u11", path "u21" ["h2"]); ("u12", path "u22" ["h3"])] [])].

Definition cb_qTS : QRY := Build_query cb_T cb_S
  [("s", blk [ent "t1" "t1"; ent "t2" "t2"] [(path "t1" ["f"], path "t2" ["g"])]);
   ("s0", blk [ent "x" "t2"] [(path "x" ["h"; "f"], path "x" ["g"])])]
  []
  [("ss", clause [("t1", path "x" ["h"]); ("t2", gen "x")] [])].

Definition cb_I : IP := mk_inst cb_U
  [("u11", "u11"); ("u12", "u12"); ("u21", "u21"); ("u22", "u22"); ("u3", "u3"); ("u3x", "u3x")] []
  [ieq (path "u11" ["f1"]) (gen "u3"); ieq (path "u12" ["f2"]) (gen "u3");
   ieq (path "u11" ["f1x"]) (gen "u3x"); ieq (path "u12" ["f2x"]) (gen "u3x");
   ieq (path "u21" ["h"]) (gen "u11"); ieq (path "u11" ["l"]) (gen "u11");
   ieq (path "u21" ["g1"]) (gen "u3"); ieq (path "u22" ["g2"]) (gen "u3");
   ieq (path "u21" ["h2"]) (gen "u11"); ieq (path "u22" ["h3"]) (gen "u12")].

Definition cb_I2 : IP := mk_inst cb_U
  [("m1", "u11"); ("m2", "u11"); ("m3", "u11");
   ("n1", "u12"); ("n2", "u12"); ("n3", "u12");
   ("r1", "u21"); ("r2", "u21");
   ("w1", "u22"); ("w2", "u22"); ("w3", "u22");
   ("a", "u3"); ("b", "u3"); ("p", "u3x"); ("q", "u3x")] []
  [ieq (path "m1" ["f1"]) (gen "a"); ieq (path "m1" ["f1x"]) (gen "p"); ieq (path "m1" ["l"]) (gen "m1");
   ieq (path "m2" ["f1"]) (gen "b"); ieq (path "m2" ["f1x"]) (gen "q"); ieq (path "m2" ["l"]) (gen "m2");
   ieq (path "m3" ["f1"]) (gen "b"); ieq (path "m3" ["f1x"]) (gen "p"); ieq (path "m3" ["l"]) (gen "m1");
   ieq (path "n1" ["f2"]) (gen "a"); ieq (path "n1" ["f2x"]) (gen "p");
   ieq (path "n2" ["f2"]) (gen "a"); ieq (path "n2" ["f2x"]) (gen "q");
   ieq (path "n3" ["f2"]) (gen "b"); ieq (path "n3" ["f2x"]) (gen "p");
   ieq (path "r1" ["h"]) (gen "m1"); ieq (path "r1" ["g1"]) (gen "a"); ieq (path "r1" ["h2"]) (gen "m1");
   ieq (path "r2" ["h"]) (gen "m2"); ieq (path "r2" ["g1"]) (gen "b"); ieq (path "r2" ["h2"]) (gen "m2");
   ieq (path "w1" ["g2"]) (gen "a"); ieq (path "w1" ["h3"]) (gen "n1");
   ieq (path "w2" ["g2"]) (gen "b"); ieq (path "w2" ["h3"]) (gen "n3");
   ieq (path "w3" ["g2"]) (gen "a"); ieq (path "w3" ["h3"]) (gen "n2")].

(* the empty instance on U *)
Definition cb_I0 : IP := mk_inst cb_U [] [] [].

(* ------------------------------------------------------------------ *)
(* Empty schema                                                        *)
(* ------------------------------------------------------------------ *)

Definition e0_S : SCH := sch0 [] [] [].
Definition e0_Q : QRY := Build_query e0_S e0_S [] [] [].
Definition e0_I : IP := mk_inst e0_S [] [] [].

(* ------------------------------------------------------------------ *)
(* One table                                                           *)
(* ------------------------------------------------------------------ *)

Definition one_S : SCH := sch0 ["a"] [] [].
Definition one_Q : QRY := Build_query one_S one_S [("a", blk [ent "x" "a"] [])] [] [].
Definition one_I : IP := mk_inst one_S [("a1", "a"); ("a2", "a"); ("a3", "a")] [] [].

(* ------------------------------------------------------------------ *)
(* Product, then diagonal                                              *)
(* ------------------------------------------------------------------ *)

Definition pr_A : SCH := sch0 ["a"] [] [].
Definition pr_P : SCH := sch0 ["p"] [] [].
Definition pr_R : SCH := sch0 ["r"] [] [].
Definition pr_Q1 : QRY := Build_query pr_A pr_P [("p", blk [ent "x" "a"; ent "y" "a"] [])] [] [].
Definition pr_Q2 : QRY :=
  Build_query pr_P pr_R [("r", blk [ent "z" "p"; ent "w" "p"] [(gen "z", gen "w")])] [] [].
Definition pr_I : IP := mk_inst pr_A [("a1", "a"); ("a2", "a")] [] [].

(* ------------------------------------------------------------------ *)
(* A foreign key that is not onto                                      *)
(* ------------------------------------------------------------------ *)

Definition no_S : SCH := sch0 ["a"; "b"] [("f", ("a", "b"))] [].
Definition no_T : SCH := sch0 ["a"; "b"] [("f", ("a", "b"))] [].
Definition no_U : SCH := sch0 ["c"; "d"] [("k", ("c", "d"))] [].
(* Q1: S -> T copies S *)
Definition no_Q1 : QRY := Build_query no_S no_T
  [("a", blk [ent "x" "a"] []); ("b", blk [ent "y" "b"] [])] []
  [("f", clause [("y", fk "f" (gen "x"))] [])].
(* Q2: T -> U: c = pairs (a row, b row) with x.f = y; d = b *)
Definition no_Q2 : QRY := Build_query no_T no_U
  [("c", blk [ent "x" "a"; ent "y" "b"] [(fk "f" (gen "x"), gen "y")]);
   ("d", blk [ent "z" "b"] [])] []
  [("k", clause [("z", gen "y")] [])].
Definition no_I : IP := mk_inst no_S
  [("a1", "a"); ("a2", "a"); ("b1", "b"); ("b2", "b"); ("b3", "b")] []
  [ieq (fk "f" (gen "a1")) (gen "b1"); ieq (fk "f" (gen "a2")) (gen "b1")].
