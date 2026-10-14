let tests =
  Sys.readdir "cases" |> Array.to_list
  |> List.filter (fun name -> Filename.check_suffix name ".f90")

let () =
  List.iter
    (fun f ->
      let base = Filename.remove_extension f in
      Printf.printf
        {|(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/%s.expected %s.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to %s.output
     (with-stderr-to %s.output
      (run flight check cases/%s))))))

|}
        base base base base f)
    tests
