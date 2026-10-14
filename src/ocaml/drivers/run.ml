open Cmdliner
open Flight

let fuel =
  let doc = "Maximum number of evaluation steps." in
  Arg.(value & opt int 1000 & info [ "fuel" ] ~docv:"N" ~doc)

let main file fuel =
  let open Reserr in
  pp Eval.pp_res Fmt.stdout
    (Parse.f file >>= Intrinsics.f >>= Namecheck.f >>= Translate.f
   >>= Eval.f fuel)

let term = Term.(const main $ Args.file $ fuel)
let info = Cmd.info "run" ~doc:"Run a given program."
let cmd = Cmd.v info term
