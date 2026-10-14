let f file =
  let ic = open_in file in
  let lbuf = Lexing.from_channel ic in
  Lexing.set_filename lbuf file;
  try Parser.parse Lexer.tokenize lbuf with
  | Reserr.ReserrException e -> Reserr.error e
  | Parser.Error ->
      let err = Error.(ParserError `SyntaxError) in
      let loc = Location.create lbuf.lex_start_p lbuf.lex_curr_p in
      Reserr.error (err, loc)
