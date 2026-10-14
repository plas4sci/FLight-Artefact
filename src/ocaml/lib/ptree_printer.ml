open Ptree
open Fmt
open Fmt

let blank ppf = any "@ @," ppf
let colon ppf = any ":" ppf

let name ppf (Name (_, s, e)) =
  match e with None -> string ppf s | Some i -> pf ppf "%a_%a" string s int i

let binop_info = function
  | BinOpEqv _ -> (1, `Left, ".eqv.")
  | BinOpNeqv _ -> (1, `Left, ".neqv.")
  | BinOpOr _ -> (2, `Left, ".or.")
  | BinOpAnd _ -> (3, `Left, ".and.")
  | BinOpEq _ -> (4, `Nonassoc, "==")
  | BinOpNeq _ -> (4, `Nonassoc, "/=")
  | BinOpLt _ -> (4, `Nonassoc, "<")
  | BinOpLteq _ -> (4, `Nonassoc, "<=")
  | BinOpGt _ -> (4, `Nonassoc, ">")
  | BinOpGteq _ -> (4, `Nonassoc, ">=")
  | BinOpAdd _ -> (5, `Left, "+")
  | BinOpSub _ -> (5, `Left, "-")
  | BinOpMul _ -> (6, `Left, "*")
  | BinOpDiv _ -> (6, `Left, "/")

let unop_string = function UnOpNeg _ -> "-" | UnOpNot _ -> ".not."

let value ppf = function
  | ValueInt (_, i) -> int ppf i
  | ValueReal (_, r) -> pf ppf "%g" r
  | ValueLogical (_, true) -> string ppf ".true."
  | ValueLogical (_, false) -> string ppf ".false."
  | ValueChar (_, s) -> pf ppf "'%c'" s

let rec expr_prec ctx ppf = function
  | ExprVal (_, v) -> value ppf v
  | ExprLv (_, l) -> lv ppf l
  | ExprArray (_, es) -> pf ppf "[%a]" (list ~sep:comma (expr_prec 0)) es
  | ExprFuncApp (_, f, args) ->
      pf ppf "%a(%a)" name f (list ~sep:comma (expr_prec 0)) args
  | ExprUnOp (_, op, e) ->
      let prec = 7 in
      let need = prec < ctx in
      if need then pf ppf "(";
      pf ppf "%s%a" (unop_string op) (expr_prec prec) e;
      if need then pf ppf ")"
  | ExprBinOp (_, op, lhs, rhs) ->
      let prec, assoc, sym = binop_info op in
      let need = prec < ctx in
      if need then pf ppf "(";
      let lctx, rctx =
        match assoc with
        | `Left -> (prec, prec + 1)
        | `Right -> (prec + 1, prec)
        | `Nonassoc -> (prec + 1, prec + 1)
      in
      pf ppf "%a %s %a" (expr_prec lctx) lhs sym (expr_prec rctx) rhs;
      if need then pf ppf ")"
  | ExprCast (_, c, e) ->
      let cast_str = match c with CastInt _ -> "int" | CastReal _ -> "real" in
      pf ppf "%s(%a)" cast_str (expr_prec 0) e

and expr ppf = expr_prec 0 ppf

and lv ppf = function
  | LVVar (_, n) -> name ppf n
  | LVArrayAccess (_, n, subs) ->
      pf ppf "%a(%a)" name n (list ~sep:comma subscript) subs

and subscript ppf = function
  | SubscriptColon _ -> string ppf ":"
  | SubscriptExplicit (_, e) -> expr ppf e

let ty ppf = function
  | TypeInteger _ -> string ppf "integer"
  | TypeReal _ -> string ppf "real"
  | TypeLogical _ -> string ppf "logical"
  | TypeCharacter _ -> string ppf "character"

let mode ppf = function
  | ModeIn _ -> string ppf "in"
  | ModeOut _ -> string ppf "out"
  | ModeInout _ -> string ppf "inout"

let shape ppf = function
  | ShapeExplicit (_, n) -> (list ~sep:comma int) ppf n
  | ShapeDeferred (_, n) ->
      (list ~sep:comma string) ppf (List.init n (fun _ -> ":"))

let attr ppf = function
  | AttributePointer _ -> string ppf "pointer"
  | AttributeAlloctable _ -> string ppf "allocatable"
  | AttributeTarget _ -> string ppf "target"
  | AttributeParameter _ -> string ppf "parameter"
  | AttributeIntent (_, m) -> pf ppf "intent(%a)" mode m
  | AttributeDimension (_, dims) -> pf ppf "dimension(%a)" shape dims

let vardef ppf (n, sh, init) =
  name ppf n;

  begin match sh with None -> () | Some s -> pf ppf "(%a)" shape s
  end;

  begin match init with None -> () | Some e -> pf ppf " = %a" expr e
  end

let decl ppf (ty', attrs, vars) =
  ty ppf ty';

  begin match attrs with
  | [] -> ()
  | _ -> pf ppf ", %a" (list ~sep:comma attr) attrs
  end;

  pf ppf " :: %a" vardef vars

let decls ppf = function
  | [] -> ()
  | ds -> pf ppf "@[<v>%a@]" (list ~sep:cut decl) ds

(* ========================================================================= *)
(* Array dimensions *)

let array_dim ppf (lo, hi) = pf ppf "%a:%a" expr lo expr hi

(* ========================================================================= *)
(* Loop specifications *)

let rec loop_spec ppf (var, lo, hi, step) =
  pf ppf "%a = %a, %a" name var expr lo expr hi;

  match step with None -> () | Some s -> pf ppf ", %a" expr s

and block ppf stmts = pf ppf "@[<v>%a@]" (list ~sep:cut stmt) stmts

and stmt ppf = function
  | StmtAssign (_, lhs, rhs) -> pf ppf "%a = %a" lv lhs expr rhs
  | StmtPointerAssign (_, lhs, rhs) -> pf ppf "%a => %a" lv lhs lv rhs
  | StmtAllocate (_, n, dims) ->
      pf ppf "allocate(%a(%a))" name n (list ~sep:comma array_dim) dims
  | StmtDealloc (_, n) -> pf ppf "deallocate(%a)" name n
  | StmtSubCall (_, n, args) ->
      pf ppf "call %a(%a)" name n (list ~sep:comma expr) args
  | StmtExit _ -> string ppf "exit"
  | StmtCycle _ -> string ppf "cycle"
  | StmtIf (_, cond, then_blk, else_blk) ->
      begin match else_blk with
      | [] ->
          pf ppf "@[<v 2>if (%a) then@,%a@,end if@]" expr cond block then_blk
      | _ ->
          pf ppf "@[<v 2>if (%a) then@,%a@,else@,%a@,end if@]" expr cond block
            then_blk block else_blk
      end
  | StmtDo (_, spec, body) ->
      pf ppf "@[<v 2>do %a@,%a@,end do@]" loop_spec spec block body
  | StmtWrite (_, x) -> pf ppf "write %a" lv x

(* ========================================================================= *)
(* Function/subroutine bodies *)

let fbody ppf (args, decls', stmts) =
  begin match decls' with [] -> () | _ -> pf ppf "%a@,@," decls decls'
  end;

  block ppf stmts

(* ========================================================================= *)
(* Definitions *)

let def ppf = function
  | DefFunc (_, fname, args, ret_ty, body) ->
      pf ppf "@[<v>%a function %a(%a)@,%a@,end function %a@]" ty ret_ty name
        fname (list ~sep:comma name) args fbody body name fname
  | DefSub (_, sname, args, body) ->
      pf ppf "@[<v>subroutine %a(%a)@,%a@,end subroutine %a@]" name sname
        (list ~sep:comma name) args fbody body name sname

(* ========================================================================= *)
(* Helpers *)

let defs ppf = function
  | [] -> ()
  | ds -> pf ppf "@[<v>%a@]" (list ~sep:(any "@,@,") def) ds

(* ========================================================================= *)
(* Program body *)

let pbody ppf (decls', stmts, defs') =
  begin match decls' with [] -> () | _ -> pf ppf "%a@,@," decls decls'
  end;

  begin match stmts with [] -> () | _ -> pf ppf "%a" block stmts
  end;

  begin match defs' with
  | [] -> ()
  | _ -> begin
      if stmts <> [] then pf ppf "@,@," else if decls' <> [] then pf ppf "@,@,";

      pf ppf "contains@,@,%a" defs defs'
    end
  end

let program ppf (prog_name, body) =
  pf ppf "@[<v>program %a@,implicit none@,%a@,end program %a@]@." name prog_name
    pbody body name prog_name

let to_string p = str "%a@." program p
let pp = program
