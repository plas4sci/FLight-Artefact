(* Namecheck pass
 *
 * After this pass, every declaration is unique within the whole program
 * This pass reports
 *    - unknown symbol errors
 *    - illegal redefinition of symbols
 *)

open Ptree
open Error
open Reserr

module EnvTup = struct
  type t = string * int option

  let compare (n1, i1) (n2, i2) =
    let n1' = n1 ^ Option.fold ~none:"" ~some:(Format.sprintf "_%d") i1 in
    let n2' = n2 ^ Option.fold ~none:"" ~some:(Format.sprintf "_%d") i2 in
    String.compare n1' n2'
end

module EnvMap = Map.Make (EnvTup)

type env = {
  decls : ([ `Variable | `Function | `Subroutine ] * Location.t) EnvMap.t;
  renaming : int EnvMap.t;
}

let empty_env = { decls = EnvMap.empty; renaming = EnvMap.empty }

let rename env name =
  let (Name (loc, n, i)) = name in
  match EnvMap.find_opt (n, i) env.renaming with
  | None -> name
  | Some _ as i' -> Name (loc, n, i')

let check_name env name kind =
  let name' = rename env name in
  let (Name (loc, n, i)) = name' in
  match EnvMap.find_opt (n, i) env.decls with
  | Some (kind', _) when kind' = kind -> name' |> ok
  | _ -> error (UnknownSymbol (n, kind), loc)

let rec check_lv env = function
  | LVVar (loc, name) ->
      let* name' = check_name env name `Variable in
      LVVar (loc, name') |> ok
  | LVArrayAccess (loc, name, idx) ->
      let* idx' = Reserr.map (check_subscript env) idx in
      let* name' = check_name env name `Variable in
      LVArrayAccess (loc, name', idx') |> ok

and check_expr env = function
  | ExprVal _ as e -> ok e
  | ExprLv (loc, lv) ->
      let* lv' = check_lv env lv in
      ExprLv (loc, lv') |> ok
  | ExprUnOp (loc, op, e) ->
      let* e' = check_expr env e in
      ExprUnOp (loc, op, e') |> ok
  | ExprBinOp (loc, op, e1, e2) ->
      let* e1' = check_expr env e1 in
      let* e2' = check_expr env e2 in
      ExprBinOp (loc, op, e1', e2') |> ok
  | ExprArray (loc, es) ->
      let* es' = Reserr.map (check_expr env) es in
      ExprArray (loc, es') |> ok
  | ExprFuncApp (loc, f, args) ->
      let* f' = check_name env f `Function in
      let* args' = Reserr.map (check_expr env) args in
      ExprFuncApp (loc, f', args') |> ok
  | ExprCast (loc, c, e) ->
      let* e' = check_expr env e in
      ExprCast (loc, c, e') |> ok

and check_subscript env = function
  | SubscriptColon _ as s -> ok s
  | SubscriptExplicit (loc, e) ->
      let* e' = check_expr env e in
      SubscriptExplicit (loc, e') |> ok

let rec check_stmt env = function
  | StmtAssign (loc, lv, e) ->
      let* lv' = check_lv env lv in
      let* e' = check_expr env e in
      StmtAssign (loc, lv', e') |> ok
  | StmtPointerAssign (loc, lv1, lv2) ->
      let* lv1' = check_lv env lv1 in
      let* lv2' = check_lv env lv2 in
      StmtPointerAssign (loc, lv1', lv2') |> ok
  | StmtIf (loc, c, t, e) ->
      let* c' = check_expr env c in
      let* t' = check_block env t in
      let* e' = check_block env e in
      StmtIf (loc, c', t', e') |> ok
  | StmtDo (loc, lspec, b) ->
      let* lspec', env' = check_loop_spec env lspec in
      let* b' = check_block env' b in
      StmtDo (loc, lspec', b') |> ok
  | StmtAllocate (loc, name, dims) ->
      let* name' = check_name env name `Variable in
      let* dims' = Reserr.map (check_array_dims env) dims in
      StmtAllocate (loc, name', dims') |> ok
  | StmtDealloc (loc, name) ->
      let* name' = check_name env name `Variable in
      StmtDealloc (loc, name') |> ok
  | StmtSubCall (loc, p, args) ->
      let* p' = check_name env p `Subroutine in
      let* args' = Reserr.map (check_expr env) args in
      StmtSubCall (loc, p', args') |> ok
  | StmtExit _ as s -> ok s
  | StmtCycle _ as s -> ok s
  | StmtWrite (loc, x) ->
      let* x' = check_lv env x in
      StmtWrite (loc, x') |> ok

and check_loop_spec env (name, e1, e2, e3) =
  let* e1' = check_expr env e1 in
  let* e2' = check_expr env e2 in
  let* e3' =
    match e3 with
    | None -> ok None
    | Some e ->
        let* e' = check_expr env e in
        ok (Some e')
  in
  let* name' = check_name env name `Variable in
  ((name', e1', e2', e3'), env) |> ok

and check_array_dims env (e1, e2) =
  let* e1' = check_expr env e1 in
  let* e2' = check_expr env e2 in
  (e1', e2') |> ok

and check_block env block = Reserr.map (check_stmt env) block

(** Creates the initial name environment from the list of sub-unit definitions
    Function and subroutine names must be unique within a program, so this will
    report an error in case a name is used more than once. *)
let init_defs =
  Reserr.fold_left
    (fun env -> function
      | DefFunc (_, Name (loc, n, _), _, _, _) -> (
          match EnvMap.find_opt (n, None) env with
          | Some (_, prev_loc) -> error (NameRedef (n, prev_loc), loc)
          | None -> EnvMap.add (n, None) (`Function, loc) env |> ok)
      | DefSub (_, Name (loc, n, _), _, _) -> (
          match EnvMap.find_opt (n, None) env with
          | Some (_, prev_loc) -> error (NameRedef (n, prev_loc), loc)
          | None -> EnvMap.add (n, None) (`Subroutine, loc) env |> ok))
    EnvMap.empty

let init_decls env decls =
  (* First create the environment of all local variable declarations 
     This reports an error in case a variable name is declared multiple times
  *)
  let* local_decls =
    Reserr.fold_left
      (fun env (_, _, vdef) ->
        let Name (loc, n, i), _, _ = vdef in
        match EnvMap.find_opt (n, i) env with
        | Some (_, prev_loc) -> error (NameRedef (n, prev_loc), loc)
        | None -> EnvMap.add (n, i) (`Variable, loc) env |> ok)
      EnvMap.empty decls
  in
  (* Now we must combine the global environment with the local variable environment.
     This reports an error in case one of the local declarations shadows a
     function or a subroutine, and adds a rewrite directive, in case it shadows
     a global variable
  *)
  Reserr.fold_left
    (fun env (((n, _) as key), (_, loc)) ->
      match EnvMap.find_opt key env.decls with
      | None ->
          let decls' = EnvMap.add key (`Variable, loc) env.decls in
          { env with decls = decls' } |> ok
      | Some (`Variable, _) ->
          let rec aux i =
            if EnvMap.mem (n, Some i) env.decls then aux (i + 1) else i
          in
          let unique_idx = aux 0 in
          let decls' =
            EnvMap.add (n, Some unique_idx) (`Variable, loc) env.decls
          in
          let renaming' = EnvMap.add (n, None) unique_idx env.renaming in
          { decls = decls'; renaming = renaming' } |> ok
      | Some (_, prev_loc) -> error (NameRedef (n, prev_loc), loc))
    env
    (EnvMap.bindings local_decls)

let rename_decl env decl =
  let ty, attr, vdef = decl in
  let name, sh, init = vdef in
  let name' = rename env name in
  (ty, attr, (name', sh, init))

(** Inside a function body, the function's own name is also the result variable.
    Bind it as a fresh variable and rename uses of it *)
let add_result_var env (Name (loc, n, _)) =
  let rec aux i = if EnvMap.mem (n, Some i) env.decls then aux (i + 1) else i in
  let idx = aux 0 in
  {
    decls = EnvMap.add (n, Some idx) (`Variable, loc) env.decls;
    renaming = EnvMap.add (n, None) idx env.renaming;
  }

let check_fbody ?result env (args, locals, body) =
  let env, res_decl, locals =
    match result with
    | None -> (env, None, locals)
    | Some (Name (_, fn, _) as f) ->
        let is_res (_, _, (Name (_, n, _), _, _)) = String.equal n fn in
        let res, others = List.partition is_res locals in
        (add_result_var env f, List.nth_opt res 0, others)
  in
  let modes, arg_decls = List.split args in
  let* env' = init_decls env (arg_decls @ locals) in
  let arg_decls' = List.map (rename_decl env') arg_decls in
  let locals' = List.map (rename_decl env') locals in
  let res' = Option.map (rename_decl env') res_decl in
  let* body' = check_block env' body in
  let args' = List.combine modes arg_decls' in
  ((args', Option.to_list res' @ locals', body'), env') |> ok

let check_def env = function
  | DefFunc (loc, f, args, ty, body) ->
      let* body', env' = check_fbody ~result:f env body in
      let args' = List.map (rename env') args in
      DefFunc (loc, f, args', ty, body') |> ok
  | DefSub (loc, p, args, body) ->
      let* body', env' = check_fbody env body in
      let args' = List.map (rename env') args in
      DefSub (loc, p, args', body') |> ok

let check_pbody (decls, body, defs) =
  let* init_env = init_defs defs in
  let* env = init_decls { empty_env with decls = init_env } decls in
  let* defs' = Reserr.map (check_def env) defs in
  let* body' = check_block env body in
  (decls, body', defs') |> ok

let check_program (n, body) =
  let* body' = check_pbody body in
  (n, body') |> ok

let f = check_program
