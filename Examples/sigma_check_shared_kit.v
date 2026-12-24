(* Shared helpers split out of sigma_check_kit.v so that kits which only
   need printing and the shared schemas do not depend on Spec.sigma_check. *)
From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.sigma_pres.
From CqlCoq Require Export Examples.sigma_pres_kit.
From CqlCoq Require Export Show.cql_input.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 2. Printing.                                                        *)
(* ------------------------------------------------------------------ *)

Fixpoint joinsp (l : list string) : string :=
  match l with [] => "" | [a] => a | a :: l' => a ++ " " ++ joinsp l' end.

(* A schema, briefly: its entities, foreign keys and attributes. *)
Definition show_sch (S : SCH) : string :=
  "{ entities " ++ joinsp (sch_ens S)
  ++ " fks " ++ joinsp (map (fun e => snd (fst e)) (sch_fks S))
  ++ " atts " ++ joinsp (map (fun e => snd (fst e)) (sch_atts S))
  ++ " eqs " ++ joinsp (map show_seq (sch_eqs S)) ++ " }".


(* 3. The shared typeside, schemas and mapping.                        *)
(* ------------------------------------------------------------------ *)

Definition Ty_ts : TS := mk_ts ["String"] (consts "String" ["gecko"; "frog"]) [].

(* S's foreign keys and attributes, written once. *)
Definition S_fks : list (K * (string * string)) := [fkd "f" "A" "B"].
Definition S_atts : list (K * (string * string)) :=
  [attd "a" "A" "String"; attd "b" "B" "String"].

Definition S0 : SCH := mk_sch Ty_ts ["A"; "B"] S_fks S_atts [].
Definition T0 : SCH := mk_sch Ty_ts ["X"] [] [attd "x" "X" "String"] [].

(* F: S -> T for any S with A, B, f, a, b (the target is T0). *)
Definition F_on (S : SCH) : MAP :=
  mk_map S T0 [("A", "X"); ("B", "X")]
    [(("A", "f"), ("X", []))]
    [(("A", "a"), lam "v" "X" (satt ("X", "x") (sv "v")));
     (("B", "b"), lam "v" "X" (satt ("X", "x") (sv "v")))].

(* Input printing: the kshows printer of base_mapping_check_kit. *)
Definition ts_blk (T : TS) : list string := typeside_block kshows "Ty" [] T.
Definition sch_blk (name : string) (S : SCH) : list string :=
  schema_block kshows name "Ty" [] S.
Definition map_blk (name src dst : string) (M : MAP) : list string :=
  mapping_block kshows kshows name src dst "Ty" [] M.
Definition inst_blk (name sch : string) (I : IP) : list string :=
  instance_block kshows name sch "Ty" [] I.
