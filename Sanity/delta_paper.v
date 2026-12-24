(* Delta on instances (Spec/delta_inst.v), on the paper's example of Delta.
   Target schema T:  QR --e--> Emp (last : str),  QR --d--> Dept (name : str),
                     and diff0 : QR -> int.
   Source schema R:  one entity A with emp_last, dept_name : str, diff : int.
   F : R -> T sends A to QR, emp_last to v.e.last, dept_name to v.d.name and
   diff to v.diff0.
   K: employees Noether, Euclid; departments HR, Admin; three QR rows
   (Noether, HR, 100), (Euclid, HR, 150), (Euclid, Admin, 0).
   Known fact: Delta_F(K) has one A row per QR row of K, its columns read
   through F, giving the table (Noether, HR, 100), (Euclid, HR, 150),
   (Euclid, Admin, 0). *)

From Stdlib Require Import List String.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.base_talg_simplify Spec.delta_inst
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.base_talg_simplify_kit.
Import ListNotations.
Open Scope string_scope.

Definition Ty : TS := mk_ts ["str"; "int"]
  [("Noether", ([], "str")); ("Euclid", ([], "str"));
   ("HR", ([], "str")); ("Admin", ([], "str"));
   ("100", ([], "int")); ("150", ([], "int")); ("0", ([], "int"))] [].
Definition R : SCH := mk_sch Ty ["A"] []
  [("emp_last", ("A", "str")); ("dept_name", ("A", "str")); ("diff", ("A", "int"))] [].
Definition T : SCH := mk_sch Ty ["Emp"; "Dept"; "QR"]
  [("e", ("QR", "Emp")); ("d", ("QR", "Dept"))]
  [("last", ("Emp", "str")); ("name", ("Dept", "str")); ("diff0", ("QR", "int"))] [].
Definition F : MP := mk_map R T [("A", "QR")] []
  [("emp_last", ai "v" "QR" (satt "last" (spath "v" ["e"])));
   ("dept_name", ai "v" "QR" (satt "name" (spath "v" ["d"])));
   ("diff", ai "v" "QR" (satt "diff0" (svar "v")))].
Definition K : IP := mk_inst T
  [("noether", "Emp"); ("euclid", "Emp"); ("hr", "Dept"); ("admin", "Dept");
   ("qr1", "QR"); ("qr2", "QR"); ("qr3", "QR")] []
  [ieq (att "last" (gen "noether")) (con "Noether");
   ieq (att "last" (gen "euclid")) (con "Euclid");
   ieq (att "name" (gen "hr")) (con "HR");
   ieq (att "name" (gen "admin")) (con "Admin");
   ieq (fk "e" (gen "qr1")) (gen "noether"); ieq (fk "d" (gen "qr1")) (gen "hr");
   ieq (att "diff0" (gen "qr1")) (con "100");
   ieq (fk "e" (gen "qr2")) (gen "euclid"); ieq (fk "d" (gen "qr2")) (gen "hr");
   ieq (att "diff0" (gen "qr2")) (con "150");
   ieq (fk "e" (gen "qr3")) (gen "euclid"); ieq (fk "d" (gen "qr3")) (gen "admin");
   ieq (att "diff0" (gen "qr3")) (con "0")].

(* K's own tables. Rows are numbered across entities: 0, 1 are Emp,
   2, 3 are Dept, 4, 5, 6 are QR. ?x.a is the cell a of row x. *)
Example K_tables : cmp_ta "K" dcong 50 K =
  ["instance K"; "entity Emp"; "att last"; "row 0 | ?0.last";
   "row 1 | ?1.last"; "entity Dept"; "att name"; "row 2 | ?2.name";
   "row 3 | ?3.name"; "entity QR"; "fk e -> Emp"; "fk d -> Dept";
   "att diff0"; "row 4 | 0 | 2 | ?4.diff0"; "row 5 | 1 | 2 | ?5.diff0";
   "row 6 | 1 | 3 | ?6.diff0"].
Proof. vm_compute. reflexivity. Qed.

(* Delta_F(K) as computed: one A row for each QR row of K (A.4 is QR row 4),
   each cell the cell of K reached by F's attribute image: emp_last of A.4
   is last of e(4) = 0, so ?0.last. *)
Example delta_tables :
  match delta_of dcong 50 F K with
  | da_ok _ _ o => out_lines string sd (fun s => s) "D" R o
  | _ => []
  end =
  ["instance D"; "entity A"; "att emp_last"; "att dept_name"; "att diff";
   "row A.4 | ?0.last | ?2.name | ?4.diff0";
   "row A.5 | ?1.last | ?2.name | ?5.diff0";
   "row A.6 | ?1.last | ?3.name | ?6.diff0"].
Proof. vm_compute. reflexivity. Qed.

(* The type algebra carried along: simplified (Spec/base_talg_simplify.v),
   each cell gets the constant K gave it. *)
Example delta_talg_values :
  match delta_of dcong 50 F K with
  | da_ok _ _ o => show_run (simp (dlo_talg o) ts_reduction_default)
  | _ => []
  end =
  ["def ?0.last := Noether"; "def ?1.last := Euclid";
   "def ?2.name := HR"; "def ?3.name := Admin";
   "def ?4.diff0 := 100"; "def ?5.diff0 := 150"; "def ?6.diff0 := 0"].
Proof. vm_compute. reflexivity. Qed.

(* The two together: each row with its cells replaced by their values. *)
Definition cell_value (Rs : TSR) (t : TTM) : string :=
  match t with
  | t_sk _ _ _ _ _ _ _ _ y =>
      match ts_value sd sd Rs y with Some u => cshow gen_null u | None => "none" end
  | _ => vshow t
  end.

Definition readable_rows (o : DOUTg string) : list string :=
  match simp (dlo_talg o) ts_reduction_default with
  | ts_ok Rs =>
      map (fun p => row_str (fst p) ++
             String.concat "" (map (fun c => " | " ++ cell_value Rs (snd c)) (snd p)))
          (dlo_atts o)
  | ts_fail _ => ["simplification stopped"]
  end.

Example delta_paper_table :
  match delta_of dcong 50 F K with
  | da_ok _ _ o => readable_rows o
  | _ => []
  end =
  ["A.4 | Noether | HR | 100";
   "A.5 | Euclid | HR | 150";
   "A.6 | Euclid | Admin | 0"].
Proof. vm_compute. reflexivity. Qed.
