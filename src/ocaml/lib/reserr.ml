type err = Error.t * Location.t
type 'a t = ('a, err list) result

exception ReserrException of err

let ok = Result.ok
let error x = Result.error [ x ]
let ( let* ) = Result.bind
let ( >>= ) = ( let* )

let ( and* ) x y =
  match (x, y) with
  | Error e1, Error e2 -> Error (e1 @ e2)
  | Error e, _ | _, Error e -> Error e
  | Ok x, Ok y -> Ok (x, y)

let fmap f r =
  let* r = r in
  f r |> ok

let ( <$> ) = fmap

let amap f r =
  let* f = f and* r = r in
  f r |> ok

let ( <*> ) = amap

let sequence (r : 'a t list) : 'a list t =
  let rec aux = function
    | [] -> ok []
    | (Ok _ as x) :: xs ->
        let* y = x and* ys = aux xs in
        ok (y :: ys)
    | (Error _ as x) :: _ -> x
  in
  aux r

let rec promote (r : 'a t list) : 'a list t =
  if List.for_all Result.is_ok r then sequence r
  else
    let errs =
      List.filter_map (function Error e -> Some e | Ok _ -> None) r
      |> List.concat
    in
    Result.error errs

let of_option ~default = Option.fold ~none:(error default) ~some:ok
let to_option = Result.to_option
let map f l = List.map f l |> promote
let concat_map f l = fmap List.concat (map f l)

let rec fold_left f acc = function
  | [] -> ok acc
  | x :: xs ->
      let* acc = f acc x in
      fold_left f acc xs

let fold_right f l acc = fold_left (Fun.flip f) acc (List.rev l)

let fold_left_map f acc l =
  let* acc, b =
    fold_left
      (fun (acc, items) item ->
        let* acc, b = f acc item in
        (acc, b :: items) |> ok)
      (acc, []) l
  in
  (acc, List.rev b) |> ok

let fold_right_map f l acc =
  let* b, acc =
    fold_right
      (fun item (items, acc) ->
        let* b, acc = f item acc in
        (b :: items, acc) |> ok)
      l ([], acc)
  in
  (List.rev b, acc) |> ok

let pp_err_loc ppf loc =
  let open Fmt in
  if Location.is_none loc then ()
  else
    let file = (Location.loc_start loc).pos_fname in
    let pos = Location.loc_start loc in
    let line = pos.pos_lnum in
    let col = pos.pos_cnum - pos.pos_bol + 1 in
    pf ppf "%s:%d:%d: error: @\n" file line col;
    let input = Pp_loc.Input.file file in
    pf ppf "%a"
      (Pp_loc.pp ~max_lines:10 ~input)
      [
        ( Pp_loc.Position.of_lexing (Location.loc_start loc),
          Pp_loc.Position.of_lexing (Location.loc_end loc) );
      ]

let pp_err ppf (err, loc) =
  let open Fmt in
  pf ppf "%a@[%a@]\n" pp_err_loc loc Error.pp err

let pp pp_ok ppf =
  let open Fmt in
  function Ok x -> pp_ok ppf x | Error es -> (list pp_err) stderr es

let unpack = function
  | Ok x -> x
  | err ->
      pp (fun _ _ -> ()) stderr err;
      exit 1
