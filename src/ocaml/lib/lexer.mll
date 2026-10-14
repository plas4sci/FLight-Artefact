{
    open Parser

    let keywords = [
        "allocatable", TK_ALLOCATABLE;
        "allocate", TK_ALLOCATE;
        "call", TK_CALL;
        "character", TK_CHARACTER;
        "contains", TK_CONTAINS;
        "cycle", TK_CYCLE;
        "deallocate", TK_DEALLOCATE;
        "dimension", TK_DIMENSION;
        "do", TK_DO;
        "else", TK_ELSE;
        "end", TK_END;
        "exit", TK_EXIT;
        "function", TK_FUNCTION;
        "if", TK_IF;
        "implicit", TK_IMPLICIT;
        "in", TK_IN;
        "inout", TK_INOUT;
        "integer", TK_INTEGER;
        "intent", TK_INTENT;
        "logical", TK_LOGICAL;
        "none", TK_NONE;
        "out", TK_OUT;
        "parameter", TK_PARAMETER;
        "program", TK_PROGRAM;
        "pointer", TK_POINTER;
        "real", TK_REAL;
        "subroutine", TK_SUBROUTINE;
        "target", TK_TARGET;
        "then", TK_THEN;
        "write", TK_WRITE;
    ]

    let dot_kws = [
        ".eqv.", TK_EQV;
        ".neqv.", TK_NEQV;
        ".not.", TK_NOT;
        ".and.", TK_AND;
        ".or.", TK_OR;
        ".false.", TK_CONST_LOGICAL false;
        ".true.", TK_CONST_LOGICAL true;
    ]

    let strip_continuations s =
    let b = Buffer.create (String.length s) in
    let skipping = ref false in
    let seen_nl = ref false in
    let in_comment = ref false in
    String.iter (fun c ->
        if not !skipping then begin
            if c = '&' then begin
                skipping := true; seen_nl := false; in_comment := false
            end else Buffer.add_char b c
        end
        else if c = '\n' then begin seen_nl := true; in_comment := false end
        else if !in_comment then ()
        else if c = '!' then in_comment := true
        else if c = '&' && !seen_nl then skipping := false
    ) s;
    Buffer.contents b

    let update_line_numbers lexbuf s =
        let start = lexbuf.Lexing.lex_start_p.Lexing.pos_cnum in
        String.iteri (fun i c ->
            if c = '\n' then 
            begin
                let p = lexbuf.Lexing.lex_curr_p in
                lexbuf.Lexing.lex_curr_p <-
                    { p with Lexing.pos_lnum = p.Lexing.pos_lnum + 1;
                            Lexing.pos_bol = start + i + 1 }
            end) s

    let strip_str_continuations s =
        let n = String.length s in
        let b = Buffer.create n in
        let i = ref 0 in
        while !i < n do
            let c = s.[!i] in
            if c = '&' then begin
                let j = ref (!i + 1) in
                while !j < n && (s.[!j] = ' ' || s.[!j] = '\t' || s.[!j] = '\r') do
                    incr j
                done;
                if !j < n && s.[!j] = '\n' then begin
                    let in_comment = ref false in
                    let k = ref (!j + 1) in
                    let fin = ref false in
                    while not !fin && !k < n do
                        let d = s.[!k] in
                        if d = '\n' then in_comment := false
                        else if not !in_comment && d = '!' then in_comment := true
                        else if not !in_comment && d = '&' then fin := true;
                        incr k
                    done;
                    i := !k
                end else begin
                    Buffer.add_char b c;
                    incr i
                end
            end else begin
                Buffer.add_char b c;
                incr i
            end
        done;
        Buffer.contents b

    let undouble q s =
        let n = String.length s in
        let b = Buffer.create n in
        let i = ref 0 in
        while !i < n do
            Buffer.add_char b s.[!i];
            if s.[!i] = q && !i + 1 < n && s.[!i + 1] = q then incr i;
            incr i
        done;
        Buffer.contents b

    let char_literal q s =
        let s = undouble q (strip_str_continuations s) in
        if String.length s = 0 then TK_CONST_CHAR ' ' else TK_CONST_CHAR s.[0]
}

let space = [' ' '\t' '\r']
let newline = '\n'
let digit = ['0' - '9']
let lower = ['a' - 'z']
let upper = ['A' - 'Z']
let alpha = (lower | upper)
let identifier = ('_' | alpha ) (alpha | digit | '_')*
let lower_ident = ('_' | lower ) (alpha | digit | '_')*
let upper_ident = upper (alpha | digit | '_')*
let integer = digit+
let float = digit+ '.' digit+
let comment = '!' [^ '\n']*
let cont = '&' space* ('!' [^ '\n']*)? '\n' (space | comment | newline)* '&'
let identifier = ('_' | alpha) (alpha | digit | '_' | cont)*
let str_cont = '&' space* '\n' (space | comment | newline)* '&'
let sq_body = ([^ '\'' '\n'] | "''" | str_cont)*
let dq_body = ([^ '"' '\n'] | "\"\"" | str_cont)*

rule tokenize = parse
    | space { tokenize lexbuf }
    | comment { tokenize lexbuf }
    | ('&' space* ('!' [^ '\n']*)? '\n'
       (space | comment | newline)*
       '&'?) as cont {
        update_line_numbers lexbuf cont;
        tokenize lexbuf
    }
    | (newline (space | comment | newline)*) as nl {
        update_line_numbers lexbuf nl;
        TK_NEWLINE
    }
    | identifier as id {
        update_line_numbers lexbuf id;
        let id = String.lowercase_ascii (strip_continuations id) in
        match List.assoc_opt id keywords with
        | Some kw -> kw
        | None -> TK_NAME id
    }
    | "+" { TK_ADD }
    | "-" { TK_SUB }
    | "*" { TK_MUL }
    | "/" { TK_DIV }
    | ('.' (alpha | cont)+ '.') as op {
        update_line_numbers lexbuf op;
        let op = String.lowercase_ascii (strip_continuations op) in
        match List.assoc_opt op dot_kws with
        | Some op -> op
        | None ->
            let open Error in
            let loc = Location.create
                (Lexing.lexeme_start_p lexbuf)
                (Lexing.lexeme_end_p lexbuf)
            in
            raise (Reserr.ReserrException (ParserError (`UnexpectedChar '.'), loc))
    }
    | "==" { TK_EQ }
    | ('=' cont '=') as op { update_line_numbers lexbuf op; TK_EQ }
    | "/=" { TK_NEQ }
    | ('/' cont '=') as op { update_line_numbers lexbuf op; TK_NEQ }
    | "<" { TK_LT }
    | "<=" { TK_LEQ }
    | ('<' cont '=') as op { update_line_numbers lexbuf op; TK_LEQ }
    | ">" { TK_GT }
    | ">=" { TK_GEQ }
    | ('>' cont '=') as op { update_line_numbers lexbuf op; TK_GEQ }
    | integer as i { TK_CONST_INT (int_of_string i) }
    | float as f { TK_CONST_REAL (float_of_string f) }
    | "(" { TK_LPAREN } 
    | ")" { TK_RPAREN }
    | "[" { TK_LBRACK }
    | "]" { TK_RBRACK }
    | "," { TK_COMMA }
    | "=" { TK_ASSIGN }
    | ":" { TK_COLON }
    | "::" { TK_DOUBLECOLON }
    | (':' cont ':') as op { update_line_numbers lexbuf op; TK_DOUBLECOLON }
    | "=>" { TK_ARROW }
    | ('=' cont '>') as op { update_line_numbers lexbuf op; TK_ARROW }
    | ('\'' (sq_body as s) '\'') as lit {
        update_line_numbers lexbuf lit;
        char_literal '\'' s
    }
    | ('"' (dq_body as s) '"') as lit {
        update_line_numbers lexbuf lit;
        char_literal '"' s
    }
    | eof { TK_EOF }
    | _ as c {
        let open Error in
        let loc = Location.create 
            (Lexing.lexeme_start_p lexbuf)
            (Lexing.lexeme_end_p lexbuf)
        in
        let kind = ParserError (`UnexpectedChar c) in
        raise (Reserr.ReserrException (kind, loc))
    }