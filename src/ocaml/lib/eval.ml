open FlightInterpreter
open Fmt

let f fuel (prog : mainprog) = Reserr.ok (run_program (Pos.to_nat fuel) prog)

let rec pp_v ppf = function
  | V_VInt i -> pf ppf "%d" i
  | V_VReal r -> failwith "todo: pp_v real"
  | V_VLogical true -> pf ppf "T"
  | V_VLogical false -> pf ppf "F"
  | V_VChar s -> pf ppf "%c" s
  | _ -> failwith "todo: pp_v"

let rec pp_o ppf = function
  | O_Nil -> ()
  | O_Cons (v, o) ->
      pf ppf "%a@\n" pp_v v;
      pp_o ppf o

let pp_err ppf = function
  | ErrUninitialised -> pf ppf "Uninitialised variable"
  | ErrNullDeref -> pf ppf "Null pointer dereference"
  | ErrUseAfterFree -> pf ppf "Use after free"
  | ErrBounds -> pf ppf "Array bounds violation"
  | ErrDivZero -> pf ppf "Division by zero"
  | ErrIntOverflow -> pf ppf "Integer overflow"
  | ErrWriteConstant -> pf ppf "Write to constant"
  | ErrAllocState -> pf ppf "Invalid allocation state"
  | ErrTypeMismatch -> pf ppf "Type mismatch"
  | ErrArity -> pf ppf "Arity mismatch"
  | ErrStrayControl -> pf ppf "Stray control statement"
  | ErrZeroStride -> pf ppf "Zero stride"
  | ErrUnbound -> pf ppf "Unbound variable"
  | ErrNoRule -> pf ppf "No rule"
  | ErrFuel -> pf ppf "Out of fuel"

let pp_res ppf res =
  match res with
  | Ok (_, o) -> pp_o ppf o
  | Err (e, o) ->
      pp_o ppf o;
      pf ppf "Error: %a@." pp_err e
