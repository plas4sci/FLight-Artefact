open Lexing

type t = position * position

let create loc_start loc_end = (loc_start, loc_end)
let none = (dummy_pos, dummy_pos)
let is_none loc = fst loc == dummy_pos
let loc_start = fst
let loc_end = snd

let range (locs : t list) : t =
  let first = List.hd locs |> loc_start in
  let last = List.rev locs |> List.hd |> loc_end in
  create first last

let pp ppf loc =
  let loc_start, loc_end = loc in
  let open Pp_loc in
  let input = Input.file loc_start.pos_fname in
  let loc' = (Position.of_lexing loc_start, Position.of_lexing loc_end) in
  Pp_loc.pp ~input ppf [ loc' ]
