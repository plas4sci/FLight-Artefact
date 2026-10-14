open Cmdliner
open Flight

let main file =
  let open Reserr in
  pp Ptree_printer.pp Fmt.stdout (Parse.f file >>= Intrinsics.f >>= Namecheck.f)

let term = Term.(const main $ Args.file)

let info =
  Cmd.info "print"
    ~doc:
      "Print parsertree after adding intrinsics and performing name checking."

let cmd = Cmd.v info term
