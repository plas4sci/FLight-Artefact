open Cmdliner
open Drivers

let () =
  let doc = "The flight tool" in
  let info = Cmd.info "flight" ~doc in
  let cmds = [ Check.cmd; Run.cmd; Print.cmd ] in
  let group = Cmd.group info cmds in
  Cmd.eval group |> exit
