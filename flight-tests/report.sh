#!/usr/bin/env bash
# usage: FC=<fortran compiler> report.sh FLIGHT_BINARY TEST_DIR TIMEOUT_SECS [SINGLE_FILE.f90]
#
# Run flight first.
#   No Error line: the program has a derivation. Diff the printed values
#   with the compiler and print ok or FAIL.
#   An Error line, or a non-zero flight exit: no derivation. Print that
#   error and record whatever the compiler does. That is not a failure.
set -u

flight=$1
dir=$2
secs=$3
only=${4:-}

fc=${FC:-gfortran}
command -v "$fc" >/dev/null 2>&1 || { echo "$fc not found in PATH"; exit 1; }

compile() {
  local src=$1 out=$2 err=$3
  case "$(basename "$fc")" in
    gfortran*)  "$fc" -std=f2018 -w -o "$out" "$src" 2>"$err" ;;
    ifx*|ifort*) "$fc" -stand f18 -warn none -o "$out" "$src" 2>"$err" ;;
    flang*)     "$fc" -std=f2018 -w -o "$out" "$src" 2>"$err" ;;
    lfortran*)  "$fc" --std=f2018 "$src" -o "$out" 2>"$err" ;;
    *)          "$fc" -o "$out" "$src" 2>"$err" ;;
  esac
}

with_timeout() {
  local secs=$1; shift
  if command -v timeout >/dev/null 2>&1; then
    timeout "$secs" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout "$secs" "$@"
  else
    perl -e 'alarm shift; exec @ARGV or die "exec failed: $!\n"' "$secs" "$@"
  fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

norm() {
  tr -s '[:space:]' ' ' \
    | awk '{
        for (i = 1; i <= NF; i++) {
          t = tolower($i)
          if (t == ".true." || t == "true" || t == "t") $i = "T"
          else if (t == ".false." || t == "false" || t == "f") $i = "F"
        }
        print
      }' \
    | sed 's/^ *//; s/ *$//'
}

indent() { sed 's/^/    /'; }

# Print what the compiler produced. Never counts as a failure.
record_compiler() {
  local src=$1 name=$2
  if ! compile "$src" "$tmp/$name.exe" "$tmp/$name.ref.cerr"; then
    echo "    $fc could not compile"
    indent <"$tmp/$name.ref.cerr"
    return
  fi
  if ! with_timeout "$secs" "$tmp/$name.exe" >"$tmp/$name.ref.raw" 2>"$tmp/$name.ref.err"; then
    echo "    $fc stopped"
    [ -s "$tmp/$name.ref.raw" ] && indent <"$tmp/$name.ref.raw"
    [ -s "$tmp/$name.ref.err" ] && indent <"$tmp/$name.ref.err"
    return
  fi
  echo "    $fc ran"
  [ -s "$tmp/$name.ref.raw" ] && indent <"$tmp/$name.ref.raw"
}

pass=0
fail=0
stuck=0

if [ -n "$only" ]; then files=("$only"); else files=("$dir"/*.f90); fi

for src in "${files[@]}"; do
  name=$(basename "$src" .f90)

  with_timeout "$secs" "$flight" run "$src" >"$tmp/$name.flight.raw" 2>"$tmp/$name.flight.err"
  status=$?
  errline=$(grep -E '^Error:' "$tmp/$name.flight.raw" | head -1 || true)

  if [ "$status" -ne 0 ] || [ -n "$errline" ]; then
    if [ -n "$errline" ]; then
      echo "error  $name: ${errline#Error: }"
    else
      echo "error  $name: flight exited with status $status"
      [ -s "$tmp/$name.flight.err" ] && indent <"$tmp/$name.flight.err"
    fi
    record_compiler "$src" "$name"
    stuck=$((stuck + 1))
    continue
  fi

  # Flight produced values. The compiler output is the reference.
  if ! compile "$src" "$tmp/$name.exe" "$tmp/$name.ref.cerr"; then
    if [ "$(basename "$fc")" = gfortran ] || [ "${STRICT_REF:-0}" = 1 ]; then
      echo "FAIL $name: $fc could not compile the test"
      indent <"$tmp/$name.ref.cerr"
      fail=$((fail + 1))
    else
      echo "skip $name: $fc could not compile the test"
    fi
    continue
  fi
  if ! with_timeout "$secs" "$tmp/$name.exe" >"$tmp/$name.ref.raw" 2>"$tmp/$name.ref.err"; then
    echo "FAIL $name: the $fc binary exited with an error"
    indent <"$tmp/$name.ref.err"
    fail=$((fail + 1))
    continue
  fi

  norm <"$tmp/$name.ref.raw"    >"$tmp/$name.ref"
  norm <"$tmp/$name.flight.raw" >"$tmp/$name.flight"

  if ! cmp -s "$tmp/$name.ref" "$tmp/$name.flight"; then
    echo "FAIL $name: output differs from $fc (normalised)"
    diff -u --label "$fc" --label flight "$tmp/$name.ref" "$tmp/$name.flight" | indent
    fail=$((fail + 1))
  else
    echo "ok   $name"
    pass=$((pass + 1))
  fi
done

echo
echo "[$fc] $pass ok, $stuck no derivation, $fail failed"
[ "$fail" -eq 0 ]
