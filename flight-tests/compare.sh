#!/usr/bin/env bash
# usage: FC=<fortran compiler> compare.sh FLIGHT_BINARY TEST_DIR TIMEOUT_SECS [SINGLE_FILE.f90]
set -u

flight=$1
dir=$2
secs=$3
only=${4:-}

fc=${FC:-gfortran}
command -v "$fc" >/dev/null 2>&1 || { echo "$fc not found in PATH"; exit 1; }

# compile SRC OUT ERRFILE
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

# portable timeout: GNU timeout, Homebrew's gtimeout, or a perl alarm fallback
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

pass=0
fail=0
skip=0

if [ -n "$only" ]; then files=("$only"); else files=("$dir"/*.f90); fi

for src in "${files[@]}"; do
  name=$(basename "$src" .f90)

  # --- reference: $fc ---
  if ! compile "$src" "$tmp/$name.exe" "$tmp/$name.ref.cerr"; then
    # Reference compilers other than gfortran may reject valid tests
    # (lfortran/flang are still maturing): skip instead of failing.
    if [ "$(basename "$fc")" = gfortran ] || [ "${STRICT_REF:-0}" = 1 ]; then
      echo "FAIL $name: $fc could not compile the test"
      indent <"$tmp/$name.ref.cerr"
      fail=$((fail + 1))
    else
      echo "skip $name: $fc could not compile the test"
      skip=$((skip + 1))
    fi
    continue
  fi
  if ! with_timeout "$secs" "$tmp/$name.exe" >"$tmp/$name.ref.raw" 2>"$tmp/$name.ref.err"; then
    echo "FAIL $name: the $fc binary exited with an error"
    indent <"$tmp/$name.ref.err"
    fail=$((fail + 1)); continue
  fi

  # --- flight ---
  with_timeout "$secs" "$flight" run "$src" >"$tmp/$name.flight.raw" 2>"$tmp/$name.flight.err"
  status=$?

  norm <"$tmp/$name.ref.raw"    >"$tmp/$name.ref"
  norm <"$tmp/$name.flight.raw" >"$tmp/$name.flight"

  if [ "$status" -ne 0 ]; then
    echo "FAIL $name: flight exited with status $status"
    indent <"$tmp/$name.flight.err"
    fail=$((fail + 1))
  elif ! cmp -s "$tmp/$name.ref" "$tmp/$name.flight"; then
    echo "FAIL $name: output differs from $fc (normalised)"
    diff -u --label "$fc" --label flight "$tmp/$name.ref" "$tmp/$name.flight" | indent
    [ -s "$tmp/$name.flight.err" ] && indent <"$tmp/$name.flight.err"
    fail=$((fail + 1))
  else
    echo "ok   $name"
    pass=$((pass + 1))
  fi
done

echo
echo "[$fc] $pass passed, $fail failed, $skip skipped"
[ "$fail" -eq 0 ]