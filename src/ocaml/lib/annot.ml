open Ptree

let name_annot (Name (a, _, _)) = a
let lv_annot = function LVVar (a, _) -> a | LVArrayAccess (a, _, _) -> a

let subscript_annot = function
  | SubscriptColon a -> a
  | SubscriptExplicit (a, _) -> a

let expr_annot = function
  | ExprVal (a, _) -> a
  | ExprLv (a, _) -> a
  | ExprUnOp (a, _, _) -> a
  | ExprBinOp (a, _, _, _) -> a
  | ExprArray (a, _) -> a
  | ExprFuncApp (a, _, _) -> a
  | ExprCast (a, _, _) -> a

let unop_annot = function UnOpNeg a -> a | UnOpNot a -> a

let binop_annot = function
  | BinOpAdd a -> a
  | BinOpSub a -> a
  | BinOpMul a -> a
  | BinOpDiv a -> a
  | BinOpAnd a -> a
  | BinOpOr a -> a
  | BinOpEqv a -> a
  | BinOpNeqv a -> a
  | BinOpEq a -> a
  | BinOpNeq a -> a
  | BinOpLt a -> a
  | BinOpLteq a -> a
  | BinOpGt a -> a
  | BinOpGteq a -> a

let value_annot = function
  | ValueInt (a, _) -> a
  | ValueReal (a, _) -> a
  | ValueLogical (a, _) -> a
  | ValueChar (a, _) -> a

let mode_annot = function ModeIn a -> a | ModeOut a -> a | ModeInout a -> a

let shape_annot = function
  | ShapeExplicit (a, _) -> a
  | ShapeDeferred (a, _) -> a

let attr_annot = function
  | AttributePointer a -> a
  | AttributeAlloctable a -> a
  | AttributeTarget a -> a
  | AttributeParameter a -> a
  | AttributeIntent (a, _) -> a
  | AttributeDimension (a, _) -> a

let stmt_annot = function
  | StmtAssign (a, _, _) -> a
  | StmtPointerAssign (a, _, _) -> a
  | StmtIf (a, _, _, _) -> a
  | StmtDo (a, _, _) -> a
  | StmtAllocate (a, _, _) -> a
  | StmtDealloc (a, _) -> a
  | StmtSubCall (a, _, _) -> a
  | StmtExit a -> a
  | StmtCycle a -> a
  | StmtWrite (a, _) -> a

let ty_annot = function
  | TypeInteger a -> a
  | TypeReal a -> a
  | TypeLogical a -> a
  | TypeCharacter a -> a

let def_annot = function
  | DefFunc (a, _, _, _, _) -> a
  | DefSub (a, _, _, _) -> a
