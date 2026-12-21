(* Tests for the binder refresh of a term refreshed before: every binder is
   renamed afresh and consistently, a binder [refresh_varname] made keeps the
   shape [var_<name>_<id>] instead of nesting it, and free variables stay. *)

open Coqterms

let refreshed_from name binder =
  Str.string_match (Str.regexp ("var_" ^ Str.quote name ^ "_[0-9]+$")) binder 0

let () =
  let tm =
    Prod ("var_x_7", SortType,
          Lam ("y", Var "var_x_7",
               App (App (Var "y", Var "var_x_7"), Var "var_z_3")))
  in
  match refresh_bvars_again tm with
  | Prod (x, SortType, Lam (y, Var x2, App (App (Var y2, Var x3), Var "var_z_3")))
       when x = x2 && x = x3 && y = y2 && x <> "var_x_7" &&
            refreshed_from "x" x && refreshed_from "y" y ->
      print_endline "coqterms binder refresh checks passed"
  | tm2 ->
      Printf.eprintf "FAIL refresh_bvars_again: got %s\n" (string_of_coqterm tm2);
      exit 1
