(* This module defines smart constructors for the different node types of the
 * Flight parsetree. It performs various checks during parsing, and slightly
 * canonicalises the parsetree.
 *
 * Things checked during parsetree construction:
 * - A Flight program must include `implicit none`
 * - Within each variable declaration, each possible attribute is only given once
 *   i.e., it flags declarations like `integer, pointer, pointer :: x`
 * - The given set of attributes in a declaration are compatible, i.e. it
 *   flags declarations like `integer, pointer, target :: x`
 * - The shape of a variable is only defined at most once, i.e. declarations like
 *   `integer, dimension(10) :: x(10)` are not allowed
 * - All shape definitions are moved to be part of the variable declaration part,
 *   i.e., `integer, dimension(10) :: x` is turned into `integer :: x(10)`. This means, 
 *   that the dimension attribute does not exist after parsetree construction anymore
 * - Declarations that include the `parameter` attribute must have an initializer, they
 *   are also the only declarations that are allowed to have an initializer
 * - Named program units use the same name twice, e.g. the following is rejected:
 *   ```
 *   program hello
 *   end program world
 *   ```
 *)

open Ptree
open Reserr
open Ptree_checks

let name a n = Name (a, n, None)
let lv_var a v = LVVar (a, v)
let lv_array_access a v subs = LVArrayAccess (a, v, subs)
let subscript_colon a = SubscriptColon a
let subscript_explicit a e = SubscriptExplicit (a, e)
let expr_val a v = ExprVal (a, v)
let expr_lv a lv = ExprLv (a, lv)
let expr_unop a op e = ExprUnOp (a, op, e)
let expr_binop a op e1 e2 = ExprBinOp (a, op, e1, e2)
let expr_array a el = ExprArray (a, el)
let expr_func_app a name args = ExprFuncApp (a, name, args)
let expr_cast a c e = ExprCast (a, c, e)
let cast_int a = CastInt a
let cast_real a = CastReal a
let unop_neg a = UnOpNeg a
let unop_not a = UnOpNot a
let binop_add a = BinOpAdd a
let binop_sub a = BinOpSub a
let binop_mul a = BinOpMul a
let binop_div a = BinOpDiv a
let binop_and a = BinOpAnd a
let binop_or a = BinOpOr a
let binop_eqv a = BinOpEqv a
let binop_neqv a = BinOpNeqv a
let binop_eq a = BinOpEq a
let binop_neq a = BinOpNeq a
let binop_lt a = BinOpLt a
let binop_lteq a = BinOpLteq a
let binop_gt a = BinOpGt a
let binop_gteq a = BinOpGteq a
let val_integer a i = ValueInt (a, i)
let val_real a r = ValueReal (a, r)
let val_logical a l = ValueLogical (a, l)
let val_character a c = ValueChar (a, c)
let mode_in a = ModeIn a
let mode_out a = ModeOut a
let mode_inout a = ModeInout a
let attr_pointer a = AttributePointer a |> ok
let attr_allocatable a = AttributeAlloctable a |> ok
let attr_target a = AttributeTarget a |> ok
let attr_parameter a = AttributeParameter a |> ok
let attr_intent a m = AttributeIntent (a, m) |> ok

let attr_dimension a shapes =
  let* shape = create_shape shapes in
  AttributeDimension (a, shape) |> ok

let stmt_assign a lv e = StmtAssign (a, lv, e)
let stmt_pointer_assign a lv1 lv2 = StmtPointerAssign (a, lv1, lv2)
let stmt_if a c t e = StmtIf (a, c, t, e)
let stmt_do a l b = StmtDo (a, l, b)
let stmt_alloc a v dims = StmtAllocate (a, v, dims)
let stmt_dealloc a v = StmtDealloc (a, v)
let stmt_sub_call a p args = StmtSubCall (a, p, args)
let stmt_exit a = StmtExit a
let stmt_cycle a = StmtCycle a
let stmt_write a lv = StmtWrite (a, lv)
let loop_spec _ x e1 e2 e3 = (x, e1, e2, e3)
let array_dims _ e1 e2 = (e1, e2)
let type_integer a = TypeInteger a
let type_real a = TypeReal a
let type_logical a = TypeLogical a
let type_character a = TypeCharacter a

let decl _ ty attr vdefs =
  let* attr = promote attr in
  let* vdefs = promote vdefs in
  let* () = check_attrs_unique attr in
  let* () = check_attrs_compatible attr in
  let* attr', (vdefs' : 'a vardef list) = rewrite_dim_to_shape attr vdefs in
  ok (ty, attr', vdefs')

let var_def _ name shape e =
  match shape with
  | None -> ok (name, None, e)
  | Some shapes ->
      let* shape = create_shape shapes in
      ok (name, Some shape, e)

let shape_explicit a i = (a, Some i)
let shape_deferred a = (a, None)

let fbody _ decls body =
  let* decls = distribute_decls decls in
  ok (fun kind name arg_names ->
      let* () =
        match kind with
        | `Subroutine -> ok ()
        | `Function _ -> check_result_not_arg name arg_names
      in
      let args, vars = partition_decls arg_names decls in
      let* vars =
        match kind with
        | `Subroutine -> ok vars
        | `Function (Some ty) ->
            let* () = check_no_result_decl name vars in
            ok ((ty, [], (name, None, None)) :: vars)
        | `Function None -> ok vars
      in
      let* () =
        match kind with
        | `Subroutine -> ok ()
        | `Function _ ->
            let* r = find_result name vars in
            wf_result r
      in
      let* _ = List.map wf_args args |> promote in
      let* _ = List.map wf vars |> promote in
      let* _ = List.map check_param_initialized vars |> promote in
      let* args' = check_args arg_names args in
      ok (args', vars, body))

let pbody _ decls body contains =
  let* decls = distribute_decls decls in
  let* _ = List.map wf decls |> promote in
  let* _ = List.map check_param_initialized decls |> promote in
  let* contains = promote contains in
  (decls, body, contains) |> ok

let def_func a name arg_names ret_ty b name_end =
  let* () = check_same_name name name_end `Function in
  let* body_f = b in
  let* ((_, vars, _) as body) = body_f (`Function ret_ty) name arg_names in
  let* ty, _, _ = find_result name vars in
  DefFunc (a, name, arg_names, ty, body) |> ok

let def_sub a name args b name_end =
  let* () = check_same_name name name_end `Subroutine in
  let* body_f = b in
  let* body = body_f `Subroutine name args in
  DefSub (a, name, args, body) |> ok

let program _ name implicit body name_end =
  let* () = check_implicit implicit in
  let* () = check_same_name name name_end `Program in
  let* body = body in
  Resolve_calls.f (name, body)
