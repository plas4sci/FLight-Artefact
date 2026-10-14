type t =
  | AttributeConflict of string * string
  | ArgumentDeclMissing of string
  | DifferentUnitName of
      string * Location.t * [ `Program | `Function | `Subroutine ]
  | DimensionDoubleDefinition
  | DuplicateAttribute of string
  | ImplicitNoneMissing
  | IntentVariable
  | InvalidResultAttribute of string
  | NameRedef of string * Location.t
  | MissingIntent of string
  | MixedShapeDef
  | ParamterDummyArgument
  | ParameterMissingInitializer
  | ParserError of [ `UnexpectedChar of char | `EofInComment | `SyntaxError ]
  | ResultDeclMissing of string
  | ResultIsArgument of string
  | ResultRedeclared of string
  | ShapeExpected of [ `Explicit | `Deferred ]
  | UnknownSymbol of string * [ `Variable | `Function | `Subroutine ]
  | FlightRestriction of
      [ `NestedFunctionCall
      | `SubscriptColon
      | `NestedArrayExpr
      | `GlobalVar of string
      | `RealLiteral ]

open Fmt

let pp ppf = function
  | AttributeConflict (attr1, attr2) ->
      pf ppf "Attributes '%s' and '%s' are incompatible." attr1 attr2
  | ArgumentDeclMissing name ->
      pf ppf "Declaration missing for dummy argument \"%s\"" name
  | DifferentUnitName (name, loc, kind) ->
      pf ppf
        "Different name \"%s\" for end of %s unit.\n\
         Previous name was here:\n\n\
        \         %a"
        name
        (match kind with
        | `Program -> "program"
        | `Function -> "function"
        | `Subroutine -> "subroutine")
        Location.pp loc
  | DimensionDoubleDefinition ->
      pf ppf "Double definition of shape\n%a" text
        "The shape of a variable can only be defined once per declaration."
  | DuplicateAttribute attr ->
      pf ppf "Attribute '%s' is specified more than once." attr
  | ImplicitNoneMissing ->
      pf ppf "%a" text
        "Flight programs do not allow for implicit typing.\n\
         Every flight program needs to include 'implicit none'."
  | IntentVariable ->
      text ppf "Only dummy arguments can have attribute 'intent'."
  | InvalidResultAttribute name ->
      pf ppf "Invalid attribute for result: %s" name
  | NameRedef (name, prev) ->
      pf ppf
        "Illegal redefinition of symbol \"%s\".\n\
         Previous definition was here:\n\
         %a%a"
        name flush () Location.pp prev
  | MissingIntent name -> pf ppf "Missing intent for dummy argument \"%s\"" name
  | MixedShapeDef ->
      text ppf "Cannot mix explicit and deferred shape in declaration."
  | ParamterDummyArgument ->
      text ppf "Dummy argument cannot have 'parameter' attribute."
  | ParameterMissingInitializer ->
      pf ppf "Undefined 'parameter'\n%a" text
        "The variable above has attribute 'parameter' but is missing an \
         initializer."
  | ParserError kind ->
      pf ppf "Error during parsing:@\n%a" text
        (match kind with
        | `UnexpectedChar c -> str "Unexpected character '%c'." c
        | `EofInComment -> "EOF reached inside comment."
        | `SyntaxError -> "Syntax error.")
  | ResultDeclMissing name ->
      pf ppf "Declaration missing for result of function '%s'" name
  | ResultIsArgument n ->
      Fmt.pf ppf
        "The function name '%s' cannot also be a dummy argument,@ because it \
         is the function's result variable."
        n
  | ResultRedeclared n ->
      Fmt.pf ppf
        "The result '%s' is already typed in the function header.@ Remove this \
         declaration, or remove the type from the header@ to declare the \
         result explicitly."
        n
  | ShapeExpected expected ->
      pf ppf "This variable declaration must have %s shape."
        (match expected with
        | `Explicit -> "explicit"
        | `Deferred -> "deferred")
  | UnknownSymbol (name, kind) ->
      pf ppf "Unknown %s \"%s\""
        (match kind with
        | `Variable -> "variable"
        | `Function -> "function"
        | `Subroutine -> "subroutine")
        name
  | FlightRestriction kind -> (
      match kind with
      | `NestedFunctionCall ->
          pf ppf "Flight restriction: nested function calls are not allowed."
      | `SubscriptColon ->
          pf ppf "Flight restriction: subscript colon is not allowed."
      | `NestedArrayExpr ->
          pf ppf "Flight restriction: nested array expressions are not allowed."
      | `GlobalVar name ->
          pf ppf
            "Flight restriction: using global variable \"%s\" in local scope."
            name
      | `RealLiteral ->
          pf ppf "Flight restriction: real literals are not allowed.")
