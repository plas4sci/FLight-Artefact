%{
    open Ptree_builder
%}

(* Keywords *)
%token TK_ALLOCATABLE "allocatable"
%token TK_ALLOCATE "allocate"
%token TK_CALL "call"
%token TK_CHARACTER "character"
%token TK_CONTAINS "contains"
%token TK_CYCLE "cycle"
%token TK_DEALLOCATE "deallocate"
%token TK_DIMENSION "dimension"
%token TK_DO "do"
%token TK_ELSE "else"
%token TK_END "end"
%token TK_EXIT "exit"
%token TK_FUNCTION "function"
%token TK_IF "if"
%token TK_IMPLICIT "implicit"
%token TK_IN "in"
%token TK_INOUT "inout"
%token TK_INTEGER "integer"
%token TK_INTENT "intent"
%token TK_LOGICAL "logical"
%token TK_NONE "none"
%token TK_OUT "out"
%token TK_PARAMETER "parameter"
%token TK_PROGRAM "program"
%token TK_POINTER "pointer"
%token TK_REAL "real"
%token TK_SUBROUTINE "subroutine"
%token TK_TARGET "target"
%token TK_THEN "then"
%token TK_WRITE "write"

(* Operators *)
%token TK_ADD "+"
%token TK_SUB "-"
%token TK_MUL "*"
%token TK_DIV "/"
%token TK_EQV ".eqv."
%token TK_NEQV ".neqv."
%token TK_NOT ".not."
%token TK_AND ".and."
%token TK_OR ".or."
%token TK_EQ "=="
%token TK_NEQ "/="
%token TK_LT "<"
%token TK_LEQ "<="
%token TK_GT ">"
%token TK_GEQ ">="
%token TK_ARROW "=>"

(* Identifiers *)

%token <string> TK_NAME

(* Literals *)
%token <float> TK_CONST_REAL
%token <int> TK_CONST_INT
%token <bool> TK_CONST_LOGICAL
%token <char> TK_CONST_CHAR

(* Misc *)
%token TK_LPAREN "("
%token TK_RPAREN ")"
%token TK_LBRACK "["
%token TK_RBRACK "]"
%token TK_COMMA ","
%token TK_ASSIGN "="
%token TK_COLON ":"
%token TK_DOUBLECOLON "::"
%token TK_NEWLINE "nl"
%token TK_EOF "eof"

%left ".eqv." ".neqv."
%left ".or."
%left ".and."
%nonassoc "<" ">" "<=" ">=" "==" "/="
%left "+" "-"
%left "*" "/"
%right PREC_UNARY_MINUS PREC_UNARY_PLUS ".not."

%start <Location.t Ptree.t Reserr.t> parse
%%

parse:
    | "nl"? p = program "nl"? "eof" { p }

program:
    | "program" n = name "nl" i = implicit_none b = pbody 
        n2 = opt_named_end("program") 
        { program $loc n i b n2 }

%public opt_named_end(e):
    | "end" { None }
    | "end" e { None }
    | "end" e n = name { Some n }

implicit_none:
    | "implicit" "none" "nl" { true }
    | { false }

name:
    | n = TK_NAME { name $loc n }

pbody:
    | d = declarations b = statements c = contains { pbody $loc d b c }

statements:
    | s = stmt "nl" ss = statements { s :: ss }
    | { [] }

contains:
    | { [] }
    | "contains" "nl" defs = definitions { defs }

declarations:
    | d = declaration "nl" ds = declarations { d :: ds }
    | { [] }

declaration:
    | t = ty a = attributes "::" vs = vardefs { decl $loc t a vs }

vardefs:
    | v = vardef "," vs = vardefs { v :: vs }
    | v = vardef { [v] }

vardef:
    | n = name sh = shape? { var_def $loc n sh None }
    | n = name sh = shape? "=" e = expr { var_def $loc n sh (Some e) }

shape:
    | "(" s = separated_list(",", shape_spec) ")" { s }

shape_spec:
    | ":" { shape_deferred $loc }
    | i = TK_CONST_INT { shape_explicit $loc i }

attributes:
    | "," a = attr as_ = attributes { a :: as_ }
    | { [] }

attr:
    | "allocatable" { attr_allocatable $loc }
    | "parameter" { attr_parameter $loc }
    | "pointer" { attr_pointer $loc }
    | "target" { attr_target $loc }
    | "intent" "(" i = intent ")" { attr_intent $loc i }
    | "dimension" s = shape { attr_dimension $loc s }

intent:
    | "in" { mode_in $loc }
    | "out" { mode_out $loc }
    | "inout" { mode_inout $loc }

ty:
    | "integer" { type_integer $loc }
    | "real" { type_real $loc }
    | "logical" { type_logical $loc }
    | "character" { type_character $loc }

lv:
    | n = name { lv_var $loc n }
    | n = name "(" s = separated_list(",", subscript) ")" 
        { lv_array_access $loc n s }

subscript:
    | e = expr { subscript_explicit $loc e }
    | ":" { subscript_colon $loc }

simple_expr:
    | v = value { expr_val $loc v }
    | l = lv { expr_lv $loc l }
    | "(" e = expr ")" { e }

expr:
    | e = simple_expr { e }
    | op = ".not." e = expr { expr_unop $loc (unop_not $loc(op)) e }
    | op = "+" e = expr %prec PREC_UNARY_PLUS { e }
    | op = "-" e = expr %prec PREC_UNARY_MINUS 
        { expr_unop $loc (unop_neg $loc(op)) e }
    | e1 = expr op = binop e2 = expr { expr_binop $loc op e1 e2 }
    | "[" e = separated_list(",", expr) "]" { expr_array $loc e }
    | "integer" "(" e = expr ")" { expr_cast $loc (cast_int $loc) e }
    | "real" "(" e = expr ")" { expr_cast $loc (cast_real $loc) e }

%inline binop:
    | "+" { binop_add $loc }
    | "-" { binop_sub $loc }
    | "*" { binop_mul $loc }
    | "/" { binop_div $loc }
    | ".eqv." { binop_eqv $loc }
    | ".neqv." { binop_neqv $loc }
    | ".and." { binop_and $loc }
    | ".or." { binop_or $loc }
    | "==" { binop_eq $loc }
    | "/=" { binop_neq $loc }
    | "<" { binop_lt $loc }
    | "<=" { binop_lteq $loc }
    | ">" { binop_gt $loc }
    | ">=" { binop_gteq $loc }

value:
    | i = TK_CONST_INT { val_integer $loc i }
    | r = TK_CONST_REAL { val_real $loc r }
    | l = TK_CONST_LOGICAL { val_logical $loc l }
    | c = TK_CONST_CHAR { val_character $loc c }

stmt:
    | l = lv "=" e = expr { stmt_assign $loc l e }
    | l1 = lv "=>" l2 = lv { stmt_pointer_assign $loc l1 l2 }
    | "if" c = expr "then" "nl" t = statements "else" "nl" 
        e = statements "end" "if" 
        { stmt_if $loc c t e }
    | "if" c = expr "then" "nl" t = statements "end" "if" 
        { stmt_if $loc c t [] }
    | "do" l = loop_spec "nl" b = statements "end" "do" { stmt_do $loc l b }
    | "allocate" "(" n = name ")" { stmt_alloc $loc n [] }
    | "allocate"  "(" n = name "(" dims = separated_list(",", array_dims) ")" ")"
        { stmt_alloc $loc n dims }
    | "deallocate" "(" n = name ")"{ stmt_dealloc $loc n }
    | "cycle" { stmt_cycle $loc }
    | "exit" { stmt_exit $loc }
    | "call" f = name "(" e = separated_list(",", expr) ")"
        { stmt_sub_call $loc f e }
    | "write" "(" "*" "," "*" ")" l = lv { stmt_write $loc l }

array_dims:
    | e1 = expr ":" e2 = expr { array_dims $loc e1 e2 }

loop_spec:
    | n = name "=" e1 = expr "," e2 = expr e3 = preceded(",", expr)?
        { loop_spec $loc n e1 e2 e3 }

definitions:
    | d = definition "nl" ds = definitions { d :: ds }
    | { [] }

subroutine_args:
    | { [] }
    | "(" args = separated_list(",", name) ")" { args }

definition:
    | "subroutine" n = name args = subroutine_args "nl"
        b = fbody n2 = opt_named_end("subroutine")
        { def_sub $loc n args b n2 }
    | t = ty? "function" n = name "(" args = separated_list(",", name) ")" "nl" 
        b = fbody n2 = opt_named_end("function")  
        { def_func $loc n args t b n2 }

fbody:
    | d = declarations b = statements { fbody $loc d b }