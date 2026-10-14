open Ptree
open Error
open Reserr
open Annot

let is_pointer = function AttributePointer _ -> true | _ -> false
let is_allocatable = function AttributeAlloctable _ -> true | _ -> false
let is_target = function AttributeTarget _ -> true | _ -> false
let is_intent = function AttributeIntent _ -> true | _ -> false
let is_parameter = function AttributeParameter _ -> true | _ -> false
let same_name (Name (_, n1, _)) (Name (_, n2, _)) = String.equal n1 n2

let is_explicit ?(none = true) =
  Option.fold ~none ~some:(function
    | ShapeExplicit _ -> true
    | ShapeDeferred _ -> false)

let is_deferred ?(none = true) =
  Option.fold ~none ~some:(function
    | ShapeExplicit _ -> false
    | ShapeDeferred _ -> true)

let wf_common attrs shape =
  (* cannot be both pointer and allocatable *)
  if List.exists is_pointer attrs && List.exists is_allocatable attrs then
    let loc = List.find is_pointer attrs |> attr_annot in
    error (AttributeConflict ("pointer", "allocatable"), loc)
    (* cannot be both pointer and target *)
  else if List.exists is_pointer attrs && List.exists is_target attrs then
    let loc = List.find is_pointer attrs |> attr_annot in
    error (AttributeConflict ("pointer", "target"), loc)
  else if
    (* if allocatable, shape must be deferred *)
    (List.exists is_allocatable attrs && Bool.not (is_deferred shape))
    ||
    (* if pointer, shape must be deferred *)
    (List.exists is_pointer attrs && Bool.not (is_deferred shape))
  then
    let loc = Option.get shape |> shape_annot in
    error (ShapeExpected `Deferred, loc)
  else ok ()

(* check well-formedness of variable declaration *)
let wf decl =
  let _, attrs, (_, shape, _) = decl in
  let* _ = wf_common attrs shape in
  if
    (* if not pointer or allocatable, shape must be explicit *)
    Bool.not (List.exists is_allocatable attrs || List.exists is_pointer attrs)
    && Bool.not (is_explicit shape)
    ||
    (* if target, shape must be explicit *)
    (List.exists is_target attrs && Bool.not (is_explicit shape))
  then
    let loc = Option.get shape |> shape_annot in
    error (ShapeExpected `Explicit, loc)
  else if List.exists is_intent attrs then
    let loc = List.find is_intent attrs |> attr_annot in
    error (IntentVariable, loc)
  else ok ()

(* check well-formedness of dummy argument declaration *)
let wf_args decl =
  let _, attrs, (_, shape, _) = decl in
  let* _ = wf_common attrs shape in
  (* dummy arguments cannot be parameters *)
  if List.exists is_parameter attrs then
    let loc = List.find is_parameter attrs |> attr_annot in
    error (ParamterDummyArgument, loc)
  else ok ()

let rec check_attrs_unique attrs =
  let same_attr a1 a2 =
    match (a1, a2) with
    | AttributePointer _, AttributePointer _ -> true
    | AttributeAlloctable _, AttributeAlloctable _ -> true
    | AttributeTarget _, AttributeTarget _ -> true
    | AttributeParameter _, AttributeParameter _ -> true
    | AttributeIntent _, AttributeIntent _ -> true
    | AttributeDimension _, AttributeDimension _ -> true
    | _ -> false
  in
  match attrs with
  | [] -> ok ()
  | a :: rest ->
      if List.exists (same_attr a) rest then
        error
          (DuplicateAttribute (Fmt.str "%a" Ptree_printer.attr a), attr_annot a)
      else check_attrs_unique rest

let create_shape shapes =
  let loc = Location.range (List.map fst shapes) in
  if List.for_all (fun (_, s) -> Option.is_none s) shapes then
    ShapeDeferred (loc, List.length shapes) |> ok
  else if List.for_all (fun (_, s) -> Option.is_some s) shapes then
    ShapeExplicit (loc, List.map (fun (_, i) -> Option.get i) shapes) |> ok
  else error (MixedShapeDef, loc)

let check_attrs_compatible attrs =
  let check_compat f1 f2 n1 n2 =
    if List.exists f1 attrs && List.exists f2 attrs then
      let loc = List.find f1 attrs |> attr_annot in
      error (AttributeConflict (n1, n2), loc)
    else ok ()
  in
  let* () = check_compat is_pointer is_allocatable "pointer" "allocatable" in
  let* () = check_compat is_pointer is_target "pointer" "target" in
  ok ()

let check_param_initialized decl =
  let _, attrs, (n, _, e) = decl in
  let is_param = List.exists is_parameter attrs in
  match e with
  | None when is_param ->
      let loc = name_annot n in
      error (ParameterMissingInitializer, loc)
  | _ -> ok ()

let rewrite_dim_to_shape attr vdefs =
  let dims =
    List.find_map
      (function AttributeDimension (_, d) -> Some d | _ -> None)
      attr
  in
  match dims with
  | None -> (attr, vdefs) |> ok
  | Some dims ->
      let* vdefs' =
        List.map
          (function
            | n, None, e -> ok (n, Some dims, e)
            | n, Some sh, e ->
                let loc = shape_annot sh in
                error (DimensionDoubleDefinition, loc))
          vdefs
        |> promote
      in
      let attr' =
        List.filter (function AttributeDimension _ -> false | _ -> true) attr
      in
      (attr', vdefs') |> ok

let rec check_args_unique = function
  | [] -> ok ()
  | (Name (prev, name, _) as n) :: ns when List.exists (same_name n) ns ->
      let loc = List.find (same_name n) ns |> name_annot in
      error (NameRedef (name, prev), loc)
  | _ :: ns -> check_args_unique ns

let check_same_name n1 n2 u =
  match n2 with
  | None -> ok ()
  | Some (Name (loc2, n2, _)) ->
      let (Name (loc1, n1, _)) = n1 in
      if String.equal n1 n2 then ok ()
      else error (DifferentUnitName (n2, loc1, u), loc2)

let check_implicit implicit =
  if implicit then ok () else error (ImplicitNoneMissing, Location.none)

let distribute_decls decls : 'a decl list Reserr.t =
  let* decls = promote decls in
  List.concat_map
    (fun (ty, attr, vdefs) -> List.map (fun vdef -> (ty, attr, vdef)) vdefs)
    decls
  |> ok

let partition_decls (args : 'a name list) (decls : 'a decl list) :
    'a decl list * 'a decl list =
  List.partition
    (fun (_, _, (name, _, _)) -> List.exists (same_name name) args)
    decls

let check_each_argument_declared arg_names args =
  match
    List.filter
      (fun n1 ->
        List.exists (fun (_, _, (n2, _, _)) -> same_name n1 n2) args |> Bool.not)
      arg_names
  with
  | [] -> ok ()
  | missing ->
      let* _ =
        List.map
          (fun (Name (loc, n, _)) -> error (ArgumentDeclMissing n, loc))
          missing
        |> promote
      in
      ok ()

let extract_modes (args : 'a decl list) : ('a mode * 'a decl) list Reserr.t =
  List.map
    (fun (ty, attrs, vdef) ->
      match List.find_opt is_intent attrs with
      | Some (AttributeIntent (_, mode)) ->
          let attrs' = List.filter (fun a -> is_intent a |> Bool.not) attrs in
          (mode, (ty, attrs', vdef)) |> ok
      | _ ->
          let Name (loc, n, _), _, _ = vdef in
          error (MissingIntent n, loc))
    args
  |> promote

let check_args arg_names args =
  let* () = check_args_unique arg_names in
  let* _ = check_each_argument_declared arg_names args in
  extract_modes args

let check_result_not_arg (Name (loc, n, _) as name) arg_names =
  if List.exists (same_name name) arg_names then error (ResultIsArgument n, loc)
  else ok ()

let find_result (Name (loc, n, _) as name) vars =
  match List.find_opt (fun (_, _, (n', _, _)) -> same_name name n') vars with
  | Some d -> ok d
  | None -> error (ResultDeclMissing n, loc)

let check_no_result_decl (Name (_, n, _) as name) vars =
  match List.find_opt (fun (_, _, (n', _, _)) -> same_name name n') vars with
  | Some (_, _, (dup, _, _)) -> error (ResultRedeclared n, name_annot dup)
  | None -> ok ()

let wf_result decl =
  let _, attrs, _ = decl in
  let forbidden a =
    is_pointer a || is_allocatable a || is_target a || is_parameter a
  in
  match List.find_opt forbidden attrs with
  | Some a ->
      error
        ( InvalidResultAttribute (Fmt.str "%a" Ptree_printer.attr a),
          attr_annot a )
  | None -> wf decl
