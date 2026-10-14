(* This pass adds intrinsic function support by wiring in `abs` and `mod` 
 * definitions to the contains block.
 * It also rewrites call sites to `abs` and `mod` to `abs_int` and `mod_int`
 * respectively, but only for those names that are actually used in the program.
 *)

open Ptree

let intrinsic_names = [ "mod"; "abs" ]
let renamed_to = [ ("abs", "abs_int"); ("mod", "mod_int") ]

(* find out which intrinsics are actually called *)

let rec expr acc = function
  | ExprVal _ -> acc
  | ExprLv (_, lv') -> lv acc lv'
  | ExprUnOp (_, _, e) -> expr acc e
  | ExprBinOp (_, _, e1, e2) -> expr (expr acc e1) e2
  | ExprArray (_, es) -> List.fold_left expr acc es
  | ExprFuncApp (_, Name (_, n, _), args) ->
      let acc = if List.mem n intrinsic_names then n :: acc else acc in
      List.fold_left expr acc args
  | ExprCast (_, _, e) -> expr acc e

and lv acc = function
  | LVVar _ -> acc
  | LVArrayAccess (_, _, idxs) -> List.fold_left subscript acc idxs

and subscript acc = function
  | SubscriptColon _ -> acc
  | SubscriptExplicit (_, e) -> expr acc e

let vardef acc (_, _, init) =
  match init with None -> acc | Some e -> expr acc e

let decl acc (_, _, vd) = vardef acc vd

let rec stmt acc = function
  | StmtAssign (_, lv', e) -> expr (lv acc lv') e
  | StmtPointerAssign (_, lv1, lv2) -> lv (lv acc lv1) lv2
  | StmtIf (_, c, t, e) -> block (block (expr acc c) t) e
  | StmtDo (_, (_, e1, e2, e3), b) ->
      let acc = expr acc e1 in
      let acc = expr acc e2 in
      let acc = Option.fold ~none:acc ~some:(expr acc) e3 in
      block acc b
  | StmtAllocate (_, _, dims) ->
      List.fold_left (fun acc (e1, e2) -> expr (expr acc e1) e2) acc dims
  | StmtDealloc _ -> acc
  | StmtSubCall (_, _, args) -> List.fold_left expr acc args
  | StmtExit _ | StmtCycle _ -> acc
  | StmtWrite (_, lv') -> lv acc lv'

and block acc b = List.fold_left stmt acc b

let fbody acc (args, locals, body) =
  let acc = List.fold_left (fun acc (_, d) -> decl acc d) acc args in
  let acc = List.fold_left decl acc locals in
  block acc body

let def_used acc = function
  | DefFunc (_, _, _, _, b) -> fbody acc b
  | DefSub (_, _, _, b) -> fbody acc b

let used_in_pbody (decls, body, defs) =
  let acc = List.fold_left decl [] decls in
  let acc = block acc body in
  let acc = List.fold_left def_used acc defs in
  List.sort_uniq String.compare acc

let def_name = function
  | DefFunc (_, Name (_, n, _), _, _, _) -> n
  | DefSub (_, Name (_, n, _), _, _) -> n

let shadowed defs n = List.exists (fun d -> String.equal (def_name d) n) defs
let apply_rename active n = Option.value (List.assoc_opt n active) ~default:n

let rec rewrite_expr active = function
  | ExprVal _ as e -> e
  | ExprLv (loc, lv') -> ExprLv (loc, rewrite_lv active lv')
  | ExprUnOp (loc, op, e) -> ExprUnOp (loc, op, rewrite_expr active e)
  | ExprBinOp (loc, op, e1, e2) ->
      ExprBinOp (loc, op, rewrite_expr active e1, rewrite_expr active e2)
  | ExprArray (loc, es) -> ExprArray (loc, List.map (rewrite_expr active) es)
  | ExprFuncApp (loc, Name (nloc, n, i), args) ->
      ExprFuncApp
        ( loc,
          Name (nloc, apply_rename active n, i),
          List.map (rewrite_expr active) args )
  | ExprCast (loc, c, e) -> ExprCast (loc, c, rewrite_expr active e)

and rewrite_lv active = function
  | LVVar _ as l -> l
  | LVArrayAccess (loc, name, idxs) ->
      LVArrayAccess (loc, name, List.map (rewrite_subscript active) idxs)

and rewrite_subscript active = function
  | SubscriptColon _ as s -> s
  | SubscriptExplicit (loc, e) -> SubscriptExplicit (loc, rewrite_expr active e)

let rewrite_vardef active (name, sh, init) =
  (name, sh, Option.map (rewrite_expr active) init)

let rewrite_decl active (ty, attrs, vd) = (ty, attrs, rewrite_vardef active vd)

let rec rewrite_stmt active = function
  | StmtAssign (loc, lv', e) ->
      StmtAssign (loc, rewrite_lv active lv', rewrite_expr active e)
  | StmtPointerAssign (loc, lv1, lv2) ->
      StmtPointerAssign (loc, rewrite_lv active lv1, rewrite_lv active lv2)
  | StmtIf (loc, c, t, e) ->
      StmtIf
        ( loc,
          rewrite_expr active c,
          rewrite_block active t,
          rewrite_block active e )
  | StmtDo (loc, (name, e1, e2, e3), b) ->
      let e1 = rewrite_expr active e1 in
      let e2 = rewrite_expr active e2 in
      let e3 = Option.map (rewrite_expr active) e3 in
      StmtDo (loc, (name, e1, e2, e3), rewrite_block active b)
  | StmtAllocate (loc, name, dims) ->
      let dims =
        List.map
          (fun (e1, e2) -> (rewrite_expr active e1, rewrite_expr active e2))
          dims
      in
      StmtAllocate (loc, name, dims)
  | StmtDealloc _ as s -> s
  | StmtSubCall (loc, p, args) ->
      StmtSubCall (loc, p, List.map (rewrite_expr active) args)
  | (StmtExit _ | StmtCycle _) as s -> s
  | StmtWrite (loc, lv') -> StmtWrite (loc, rewrite_lv active lv')

and rewrite_block active b = List.map (rewrite_stmt active) b

let rewrite_fbody active (args, locals, body) =
  let args = List.map (fun (m, d) -> (m, rewrite_decl active d)) args in
  let locals = List.map (rewrite_decl active) locals in
  (args, locals, rewrite_block active body)

let rewrite_def active = function
  | DefFunc (loc, f, params, ty, b) ->
      DefFunc (loc, f, params, ty, rewrite_fbody active b)
  | DefSub (loc, p, params, b) -> DefSub (loc, p, params, rewrite_fbody active b)

let mk_abs_int =
  let d = Location.none in
  let x = Name (d, "x", None) in
  let result = Name (d, "abs_int", None) in
  let x_e = ExprLv (d, LVVar (d, x)) in
  let neg_x = ExprUnOp (d, UnOpNeg d, x_e) in
  let cond = ExprBinOp (d, BinOpLt d, x_e, neg_x) in
  let body =
    [
      StmtIf
        ( d,
          cond,
          [ StmtAssign (d, LVVar (d, result), neg_x) ],
          [ StmtAssign (d, LVVar (d, result), x_e) ] );
    ]
  in
  let arg_decl = (TypeInteger d, [], (x, None, None)) in
  let result_decl = (TypeInteger d, [], (result, None, None)) in
  DefFunc
    ( d,
      result,
      [ x ],
      TypeInteger d,
      ([ (ModeIn d, arg_decl) ], [ result_decl ], body) )

let mk_mod_int =
  let d = Location.none in
  let a = Name (d, "a", None) and p = Name (d, "p", None) in
  let result = Name (d, "mod_int", None) in
  let a_e = ExprLv (d, LVVar (d, a)) and p_e = ExprLv (d, LVVar (d, p)) in
  let quot = ExprBinOp (d, BinOpDiv d, a_e, p_e) in
  let rem =
    ExprBinOp (d, BinOpSub d, a_e, ExprBinOp (d, BinOpMul d, quot, p_e))
  in
  let body = [ StmtAssign (d, LVVar (d, result), rem) ] in
  let arg_decl n = (TypeInteger d, [], (n, None, None)) in
  let result_decl = (TypeInteger d, [], (result, None, None)) in
  DefFunc
    ( d,
      result,
      [ a; p ],
      TypeInteger d,
      ([ (ModeIn d, arg_decl a); (ModeIn d, arg_decl p) ], [ result_decl ], body)
    )

let synth = [ ("abs", mk_abs_int); ("mod", mk_mod_int) ]

let run (decls, body, defs) =
  let used = used_in_pbody (decls, body, defs) in
  let needed =
    List.filter
      (fun n -> List.mem n used && not (shadowed defs n))
      (List.map fst synth)
  in
  let active = List.filter (fun (n, _) -> List.mem n needed) renamed_to in
  let decls = List.map (rewrite_decl active) decls in
  let body = rewrite_block active body in
  let defs = List.map (rewrite_def active) defs in
  let new_defs = List.map (fun n -> List.assoc n synth) needed in
  (decls, body, new_defs @ defs)

let f (prog : Location.t Ptree.t) : Location.t Ptree.t Reserr.t =
  let open Reserr in
  let n, pbody = prog in
  ok (n, run pbody)
