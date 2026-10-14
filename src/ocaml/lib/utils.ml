let loc_range annot_extractor l : Location.t =
  let first = List.hd l in
  let last = List.rev l |> List.hd in
  let loc_start = Location.loc_start (annot_extractor first) in
  let loc_end = Location.loc_end (annot_extractor last) in
  Location.create loc_start loc_end
