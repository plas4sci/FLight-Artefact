open Ptree
open Reserr
open Error
open FlightInterpreter
module NameTup = Namecheck.EnvTup
module NameMap = Namecheck.EnvMap

(* At this point we have already run namecheck, so we know
   that all names work out. If a name is not found in the environment,
   this means we are using a global variable inside a function or
   subroutine, which is currently not allowed in flight. *)
module NameEnv = struct
  type t = {
    names : nat NameMap.t; (* variables, reset per procedure scope *)
    procs : nat NameMap.t; (* functions and subroutines, always visible *)
    next : int; (* one counter shared by both *)
  }

  let empty = { names = NameMap.empty; procs = NameMap.empty; next = 0 }
  let key (Name (_, n, i)) = (n, i)
  let fresh env = (Z.to_nat env.next, { env with next = env.next + 1 })

  let add name env =
    let idx, env = fresh env in
    (idx, { env with names = NameMap.add (key name) idx env.names })

  let add_proc name env =
    let idx, env = fresh env in
    (idx, { env with procs = NameMap.add (key name) idx env.procs })

  (* bind a variable to a specific index, without touching the counter *)
  let bind_at name idx env =
    { env with names = NameMap.add (key name) idx env.names }

  (* reuse an existing binding, otherwise allocate a fresh index *)
  let declare name env =
    match NameMap.find_opt (key name) env.names with
    | Some idx -> (idx, env)
    | None -> add name env

  (* procedure body scope: variables are hidden, procs stay visible *)
  let scope env = { env with names = NameMap.empty }

  let lookup (Name (loc, n, i)) env =
    match NameMap.find_opt (n, i) env.names with
    | None -> error (FlightRestriction (`GlobalVar n), loc)
    | Some i -> ok i

  let lookup_proc (Name (_, n, i)) env =
    match NameMap.find_opt (n, i) env.procs with
    | None -> failwith ("namecheck should have rejected unknown procedure " ^ n)
    | Some i -> ok i
end

let translate_value = function
  | ValueInt (_, i) -> ok (V_VInt i)
  | ValueReal (loc, _) -> error (FlightRestriction `RealLiteral, loc)
  | ValueLogical (_, b) -> ok (V_VLogical b)
  | ValueChar (_, s) -> ok (V_VChar s)

let translate_binop = function
  | BinOpAdd _ -> ok Op2_Add
  | BinOpSub _ -> ok Op2_Sub
  | BinOpMul _ -> ok Op2_Mul
  | BinOpDiv _ -> ok Op2_Div
  | BinOpAnd _ -> ok Op2_And
  | BinOpOr _ -> ok Op2_Or
  | BinOpEqv _ -> ok Op2_Eq
  | BinOpNeqv _ -> ok Op2_Neq
  | BinOpEq _ -> ok Op2_Eq
  | BinOpNeq _ -> ok Op2_Neq
  | BinOpLt _ -> ok Op2_Lt
  | BinOpGt _ -> ok Op2_Gt
  | BinOpLteq _ -> ok Op2_Le
  | BinOpGteq _ -> ok Op2_Ge

let translate_unop = function
  | UnOpNeg _ -> ok Op1_Neg
  | UnOpNot _ -> ok Op1_Not

let rec translate_lv env = function
  | LVVar (_, name) ->
      let* name' = NameEnv.lookup name env in
      ok (Lv_Var name')
  | LVArrayAccess (_, name, subs) ->
      let* name' = NameEnv.lookup name env in
      let* subs = translate_subscript env subs in
      ok (Lv_ArrAcc (name', subs))

and translate_subscript env subs =
  let rec aux = function
    | [] -> ok Elist_Nil
    | SubscriptColon loc :: _ -> error (FlightRestriction `SubscriptColon, loc)
    | SubscriptExplicit (_, e) :: rest ->
        let* e' = translate_expr env e in
        let* rest' = aux rest in
        ok (Elist_Cons (e', rest'))
  in
  aux subs

and translate_expr_list env es =
  let rec aux = function
    | [] -> ok Elist_Nil
    | e :: rest ->
        let* e' = translate_expr env e in
        let* rest' = aux rest in
        ok (Elist_Cons (e', rest'))
  in
  aux es

and translate_expr env = function
  | ExprVal (_, v) ->
      let* v' = translate_value v in
      ok (Expr_Val v')
  | ExprLv (_, lv) ->
      let* lv' = translate_lv env lv in
      ok (Expr_LVal lv')
  | ExprUnOp (_, op, e) ->
      let* op' = translate_unop op in
      let* e' = translate_expr env e in
      ok (Expr_UnOp (op', e'))
  | ExprBinOp (_, op, e1, e2) ->
      let* op' = translate_binop op in
      let* e1' = translate_expr env e1 in
      let* e2' = translate_expr env e2 in
      ok (Expr_BinOp (e1', op', e2'))
  | ExprArray (loc, _) -> error (FlightRestriction `NestedArrayExpr, loc)
  | ExprFuncApp (loc, _, _) -> error (FlightRestriction `NestedFunctionCall, loc)
  | ExprCast (_, c, e) -> (
      let* e' = translate_expr env e in
      match c with
      | CastInt _ -> ok (Expr_UnOp (Op1_ToInt, e'))
      | CastReal _ -> ok (Expr_UnOp (Op1_ToReal, e')))

let rec translate_stmt env = function
  | StmtAssign (_, lv, ExprFuncApp (_, f, args)) ->
      let* lv' = translate_lv env lv in
      let* f' = NameEnv.lookup_proc f env in
      let* args' = translate_expr_list env args in
      ok (S_FunCall (lv', f', args'))
  | StmtAssign (_, LVVar (_, name), ExprArray (_, es)) ->
      let* name' = NameEnv.lookup name env in
      let* es' = translate_expr_list env es in
      ok (S_ArrAssign (name', es'))
  | StmtAssign (_, lv, e) ->
      let* lv' = translate_lv env lv in
      let* e' = translate_expr env e in
      ok (S_Assign (lv', e'))
  | StmtPointerAssign (_, lv1, lv2) ->
      let* lv1' = translate_lv env lv1 in
      let* lv2' = translate_lv env lv2 in
      ok (S_PtrAssign (lv1', lv2'))
  | StmtIf (_, e, b1, b2) ->
      let* e' = translate_expr env e in
      let* b1' = translate_block env b1 in
      let* b2' = translate_block env b2 in
      ok (S_If (e', b1', b2'))
  | StmtDo (_, spec, bl) ->
      let* x, start, stop, stride = translate_loop_spec env spec in
      let* bl' = translate_block env bl in
      ok (S_Do (x, start, stop, stride, bl'))
  | StmtAllocate (_, name, []) ->
      let* name' = NameEnv.lookup name env in
      ok (S_AllocateScalar name')
  | StmtAllocate (_, name, dims) ->
      let* name' = NameEnv.lookup name env in
      let* dims' = translate_array_dims env dims in
      ok (S_AllocateArray (name', dims'))
  | StmtDealloc (_, name) ->
      let* name' = NameEnv.lookup name env in
      ok (S_Deallocate name')
  | StmtSubCall (_, p, args) ->
      let* p' = NameEnv.lookup_proc p env in
      let* args' = translate_expr_list env args in
      ok (S_Call (p', args'))
  | StmtExit _ -> failwith "should not happen: exit"
  | StmtCycle _ -> failwith "should not happen: cycle"
  | StmtWrite (_, lv) ->
      let* lv' = translate_lv env lv in
      ok (S_Write lv')

and translate_block env = function
  | [] -> ok Bl_Eps
  | StmtExit _ :: rest ->
      let* rest' = translate_block env rest in
      ok (Bl_Exit rest')
  | StmtCycle _ :: rest ->
      let* rest' = translate_block env rest in
      ok (Bl_Cycle rest')
  | stmt :: rest ->
      let* stmt' = translate_stmt env stmt in
      let* rest' = translate_block env rest in
      ok (Bl_Stmt (stmt', rest'))

and translate_loop_spec env (name, e1, e2, e3) =
  let* name' = NameEnv.lookup name env in
  let* e1' = translate_expr env e1 in
  let* e2' = translate_expr env e2 in
  let* e3' =
    match e3 with
    | None -> ok (Expr_Val (V_VInt 1)) (* default stride is 1 *)
    | Some e ->
        let* e' = translate_expr env e in
        ok e'
  in
  ok (name', e1', e2', e3')

and translate_array_dims env dims =
  let translate_bexpr (e1, e2) =
    let* e1' = translate_expr env e1 in
    let* e2' = translate_expr env e2 in
    ok (Bexpr_Pair (e1', e2'))
  in
  let rec translate_bexpr_list = function
    | [] -> ok Bexprlist_Nil
    | pair :: rest ->
        let* pair' = translate_bexpr pair in
        let* rest' = translate_bexpr_list rest in
        ok (Bexprlist_Cons (pair', rest'))
  in
  translate_bexpr_list dims

let translate_type = function
  | TypeInteger _ -> ok B_Int
  | TypeReal _ -> ok B_Real
  | TypeLogical _ -> ok B_Logical
  | TypeCharacter _ -> ok (B_Char (Z.to_nat 1))
(* default length is 1 *)

let translate_mode = function
  | ModeIn _ -> ok M_In
  | ModeOut _ -> ok M_Out
  | ModeInout _ -> ok M_InOut

let translate_attr = function
  | AttributePointer _ -> ok Attr_Pointer
  | AttributeAlloctable _ -> ok Attr_Allocatable
  | AttributeTarget _ -> ok Attr_Target
  | AttributeParameter _ -> ok Attr_Parameter
  | AttributeIntent _ -> failwith "should not happen: attribute intent"
  | AttributeDimension _ -> failwith "should not happen: attribute dimension"

let rec translate_attrs = function
  | [] -> ok Attrset_Nil
  | attr :: rest ->
      let* attr' = translate_attr attr in
      let* rest' = translate_attrs rest in
      ok (Attrset_Cons (attr', rest'))

let rec translate_shape = function
  | Some (ShapeExplicit (_, dims)) ->
      let* dims' = translate_dims dims in
      ok (Osh_Explicit dims')
  | Some (ShapeDeferred (_, i)) -> ok (Osh_Deferred (Z.to_nat i))
  | None -> ok Osh_None

and translate_dims = function
  | [] -> ok Bexprlist_Nil
  | i :: rest ->
      let i' = Bexpr_Pair (Expr_Val (V_VInt 1), Expr_Val (V_VInt i)) in
      let* rest' = translate_dims rest in
      ok (Bexprlist_Cons (i', rest'))

let translate_decl env (ty, attrs, (name, shape, init)) =
  let* ty' = translate_type ty in
  let* attrs' = translate_attrs attrs in
  let name', env' = NameEnv.declare name env in
  let* shape' = translate_shape shape in
  let tau =
    let open Ptree_checks in
    if List.exists is_pointer attrs then Tau_Ptr ty'
    else if List.exists is_allocatable attrs then Tau_Alloc ty'
    else if shape' = Osh_None then Tau_Base ty'
    else Tau_Arr ty'
  in
  let* init' =
    match init with
    | None -> ok None
    | Some e ->
        (* env, not env': a declaration can't refer to itself *)
        let* e' = translate_expr env e in
        ok (Some e')
  in
  ok ((tau, attrs', name', shape', init'), env')

let rec translate_fbody ?result outer_env (args, locals, body) =
  let env0 = NameEnv.scope outer_env in
  let env0 =
    match result with
    | None -> env0
    | Some (fname, fidx) -> (
        (* the declaration namecheck added for the result variable *)
        let is_result (_, _, (Name (_, n, _), _, _)) = n = fname in
        match List.find_opt is_result locals with
        | Some (_, _, (rname, _, _)) -> NameEnv.bind_at rname fidx env0
        | None -> env0)
  in
  let* plist, env' = translate_args env0 args in
  let* decls, env'' = translate_decls env' locals in
  let* body' = translate_block env'' body in
  ok (Fbody_FBody (plist, decls, body'))

and translate_args env args =
  let rec aux env = function
    | [] -> ok (Paramlist_Nil, env)
    | param :: rest ->
        let* param', env' = translate_param env param in
        let* rest', env'' = aux env' rest in
        ok (Paramlist_Cons (param', rest'), env'')
  and translate_param env (mode, decl) =
    let* m = translate_mode mode in
    let* (tau, attrs, x, osh, _), env' = translate_decl env decl in
    ok (Param_Param (m, tau, attrs, osh, x), env')
  in
  aux env args

and translate_decls env = function
  | [] -> ok (Decllist_Nil, env)
  | decl :: rest ->
      let translate_decl' env decl =
        let* (tau, attrs, name, osh, init), env' = translate_decl env decl in
        match init with
        | None -> ok (Decl_Var (tau, attrs, osh, name), env')
        | Some e -> ok (Decl_WithParam (tau, attrs, osh, name, e), env')
      in
      let* decl', env' = translate_decl' env decl in
      let* rest', env'' = translate_decls env' rest in
      ok (Decllist_Cons (decl', rest'), env'')

let rec xlist_of_params = function
  | Paramlist_Nil -> Xlist_Nil
  | Paramlist_Cons (Param_Param (_, _, _, _, x), rest) ->
      Xlist_Cons (x, xlist_of_params rest)

let def_name = function DefFunc (_, n, _, _, _) | DefSub (_, n, _, _) -> n

let register_defs env defs =
  List.fold_left (fun env d -> snd (NameEnv.add_proc (def_name d) env)) env defs

let translate_def env def =
  let* idx = NameEnv.lookup_proc (def_name def) env in
  match def with
  | DefFunc (_, Name (_, fname, _), _, ret, body) ->
      let* ret' = translate_type ret in
      let* body' = translate_fbody ~result:(fname, idx) env body in
      let (Fbody_FBody (pl, _, _)) = body' in
      ok (D_FunDef (idx, xlist_of_params pl, Tau_Base ret', body'))
  | DefSub (_, _, _, body) ->
      let* body' = translate_fbody env body in
      let (Fbody_FBody (pl, _, _)) = body' in
      ok (D_SubDef (idx, xlist_of_params pl, body'))

let rec translate_defs env = function
  | [] -> ok Defnlist_Nil
  | def :: rest ->
      let* def' = translate_def env def in
      let* rest' = translate_defs env rest in
      ok (Defnlist_Cons (def', rest'))

let translate_pbody env (decls, body, contains) =
  let env = register_defs env contains in
  let* defns' = translate_defs env contains in
  let* decls', env' = translate_decls env decls in
  let* body' = translate_block env' body in
  match defns' with
  | Defnlist_Nil -> ok (Pbody_NoContains (decls', body'))
  | _ -> ok (Pbody_WithContains (decls', body', defns'))

let translate_program (name, body) =
  let name', env = NameEnv.add name NameEnv.empty in
  let* pbody' = translate_pbody env body in
  ok (Mainprog_Main (name', pbody'))

let f = translate_program
