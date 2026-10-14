(* The last part is an optional post-fix to make the name unique *)
type 'a name = Name of 'a * string * int option

type 'a lv =
  | LVVar of 'a * 'a name
  | LVArrayAccess of 'a * 'a name * 'a subscript list

and 'a subscript = SubscriptColon of 'a | SubscriptExplicit of 'a * 'a expr

and 'a expr =
  | ExprVal of 'a * 'a value
  | ExprLv of 'a * 'a lv
  | ExprUnOp of 'a * 'a unop * 'a expr
  | ExprBinOp of 'a * 'a binop * 'a expr * 'a expr
  | ExprArray of 'a * 'a expr list
  | ExprFuncApp of 'a * 'a name * 'a expr list
  | ExprCast of 'a * 'a cast * 'a expr

and 'a cast = CastInt of 'a | CastReal of 'a
and 'a unop = UnOpNeg of 'a | UnOpNot of 'a

and 'a binop =
  (* Arithmetic *)
  | BinOpAdd of 'a
  | BinOpSub of 'a
  | BinOpMul of 'a
  | BinOpDiv of 'a
  (* Logical *)
  | BinOpAnd of 'a
  | BinOpOr of 'a
  | BinOpEqv of 'a
  | BinOpNeqv of 'a
  (* Comparison *)
  | BinOpEq of 'a
  | BinOpNeq of 'a
  | BinOpLt of 'a
  | BinOpLteq of 'a
  | BinOpGt of 'a
  | BinOpGteq of 'a

and 'a value =
  | ValueInt of 'a * int
  | ValueReal of 'a * float
  | ValueLogical of 'a * bool
  | ValueChar of 'a * char

type 'a mode = ModeIn of 'a | ModeOut of 'a | ModeInout of 'a
type 'a shape = ShapeExplicit of 'a * int list | ShapeDeferred of 'a * int

type 'a attr =
  | AttributePointer of 'a
  | AttributeAlloctable of 'a
  | AttributeTarget of 'a
  | AttributeParameter of 'a
  | AttributeIntent of 'a * 'a mode
  | AttributeDimension of 'a * 'a shape

type 'a stmt =
  | StmtAssign of 'a * 'a lv * 'a expr
  | StmtPointerAssign of 'a * 'a lv * 'a lv
  | StmtIf of 'a * 'a expr * 'a block * 'a block
  | StmtDo of 'a * 'a loop_spec * 'a block
  | StmtAllocate of 'a * 'a name * 'a array_dims list
  | StmtDealloc of 'a * 'a name
  | StmtSubCall of 'a * 'a name * 'a expr list
  | StmtExit of 'a
  | StmtCycle of 'a
  | StmtWrite of 'a * 'a lv

and 'a block = 'a stmt list
and 'a loop_spec = 'a name * 'a expr * 'a expr * 'a expr option
and 'a array_dims = 'a expr * 'a expr

type 'a ty =
  | TypeInteger of 'a
  | TypeReal of 'a
  | TypeLogical of 'a
  | TypeCharacter of 'a

type 'a def =
  | DefFunc of 'a * 'a name * 'a name list * 'a ty * 'a fbody
  | DefSub of 'a * 'a name * 'a name list * 'a fbody

and 'a fbody = ('a mode * 'a decl) list * 'a decl list * 'a block
and 'a decl = 'a ty * 'a attr list * 'a vardef
and 'a vardef = 'a name * 'a shape option * 'a expr option

type 'a pbody = 'a decl list * 'a block * 'a def list
type 'a program = 'a name * 'a pbody
type 'a t = 'a program
