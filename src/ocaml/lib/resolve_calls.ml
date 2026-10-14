(* Resolves the ambiguity between array accesses and function calls.
 *
 * The parser turns every `name(args)` in an expression into an
 * `ExprLv (LVArrayAccess ...)`. This pass rewrites those whose name is not a
 * declared variable into `ExprFuncApp`.
 *)

open Ptree
open Reserr
open Error
module S = Set.Make (String)

let name_str (Name (_, n, _)) = n

let declared decls =
  List.fold_left (fun s (_, _, (n, _, _)) -> S.add (name_str n) s) S.empty decls

let fix_opt f = function
  | None -> ok None
  | Some x ->
      let* x' = f x in
      ok (Some x')

let map_all f xs = promote (List.map f xs)

let rec fix_expr vars e =
  match e with
  | ExprVal _ -> ok e
  (* name(args) where name is not a declared variable: a function call *)
  | ExprLv (a, LVArrayAccess (_, f, subs)) when not (S.mem (name_str f) vars) ->
      let* args = map_all (call_arg vars) subs in
      ok (ExprFuncApp (a, f, args))
  | ExprLv (a, l) ->
      let* l' = fix_lv vars l in
      ok (ExprLv (a, l'))
  | ExprArray (a, es) ->
      let* es' = map_all (fix_expr vars) es in
      ok (ExprArray (a, es'))
  | ExprFuncApp (a, f, args) ->
      let* args' = map_all (fix_expr vars) args in
      ok (ExprFuncApp (a, f, args'))
  | ExprUnOp (a, op, e1) ->
      let* e1' = fix_expr vars e1 in
      ok (ExprUnOp (a, op, e1'))
  | ExprBinOp (a, op, e1, e2) ->
      let* e1' = fix_expr vars e1 in
      let* e2' = fix_expr vars e2 in
      ok (ExprBinOp (a, op, e1', e2'))
  | ExprCast (a, c, e1) ->
      let* e1' = fix_expr vars e1 in
      ok (ExprCast (a, c, e1'))

and call_arg vars = function
  | SubscriptExplicit (_, e) -> fix_expr vars e
  | SubscriptColon loc -> error (ParserError `SyntaxError, loc)

and fix_lv vars = function
  | LVVar _ as l -> ok l
  | LVArrayAccess (a, n, subs) ->
      let* subs' = map_all (fix_subscript vars) subs in
      ok (LVArrayAccess (a, n, subs'))

and fix_subscript vars = function
  | SubscriptColon _ as s -> ok s
  | SubscriptExplicit (a, e) ->
      let* e' = fix_expr vars e in
      ok (SubscriptExplicit (a, e'))

let rec fix_stmt vars = function
  | StmtAssign (a, l, e) ->
      let* l' = fix_lv vars l in
      let* e' = fix_expr vars e in
      ok (StmtAssign (a, l', e'))
  | StmtPointerAssign (a, l1, l2) ->
      let* l1' = fix_lv vars l1 in
      let* l2' = fix_lv vars l2 in
      ok (StmtPointerAssign (a, l1', l2'))
  | StmtIf (a, c, t, e) ->
      let* c' = fix_expr vars c in
      let* t' = fix_block vars t in
      let* e' = fix_block vars e in
      ok (StmtIf (a, c', t', e'))
  | StmtDo (a, (x, e1, e2, e3), b) ->
      let* e1' = fix_expr vars e1 in
      let* e2' = fix_expr vars e2 in
      let* e3' = fix_opt (fix_expr vars) e3 in
      let* b' = fix_block vars b in
      ok (StmtDo (a, (x, e1', e2', e3'), b'))
  | StmtAllocate (a, n, dims) ->
      let dim (lo, hi) =
        let* lo' = fix_expr vars lo in
        let* hi' = fix_expr vars hi in
        ok (lo', hi')
      in
      let* dims' = map_all dim dims in
      ok (StmtAllocate (a, n, dims'))
  | StmtSubCall (a, p, args) ->
      let* args' = map_all (fix_expr vars) args in
      ok (StmtSubCall (a, p, args'))
  | StmtWrite (a, l) ->
      let* l' = fix_lv vars l in
      ok (StmtWrite (a, l'))
  | (StmtDealloc _ | StmtExit _ | StmtCycle _) as s -> ok s

and fix_block vars b = map_all (fix_stmt vars) b

let fix_decl vars (ty, attrs, (n, sh, init)) =
  let* init' = fix_opt (fix_expr vars) init in
  ok (ty, attrs, (n, sh, init'))

(* [globals] are the variables declared in the enclosing program *)
let fix_fbody globals (params, locals, body) =
  let vars = S.union globals (declared (List.map snd params @ locals)) in
  let* params' =
    map_all
      (fun (m, d) ->
        let* d' = fix_decl vars d in
        ok (m, d'))
      params
  in
  let* locals' = map_all (fix_decl vars) locals in
  let* body' = fix_block vars body in
  ok (params', locals', body')

let fix_def globals = function
  | DefFunc (a, f, args, ret, body) ->
      let* body' = fix_fbody globals body in
      ok (DefFunc (a, f, args, ret, body'))
  | DefSub (a, p, args, body) ->
      let* body' = fix_fbody globals body in
      ok (DefSub (a, p, args, body'))

let f (name, (decls, stmts, defs)) =
  let globals = declared decls in
  let* decls' = map_all (fix_decl globals) decls in
  let* stmts' = fix_block globals stmts in
  let* defs' = map_all (fix_def globals) defs in
  ok (name, (decls', stmts', defs'))
