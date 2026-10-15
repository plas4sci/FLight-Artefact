# FLight: A Mechanised Semantics for a Subset of Fortran

This repository contains the source code for the FLight tool.

## Prerequisites

- OCaml package manager [opam](https://opam.ocaml.org)
- GNU Fortran compiler [gfortran](https://gcc.gnu.org/wiki/GFortran) (to run tests)

## Build and Install

Run `make` in the root of this repository. This will

1. Create a local opam switch, if it does not already exist
2. Install all required dependencies
3. Install ott-lib
4. Extract the reference interpreter from Rocq to OCaml
5. Build the extracted reference interpreter
6. Install the interpreter in the local switch

## Running the tool

After building and installing, the `flight` tool can be run in the following way:

```bash
flight [COMMAND] [FILE]
```

where `COMMAND` is one of the following:

- `check`: runs the type checker + name analysis on the file
- `print`: same as check, but pretty-prints the parse-tree to stdout
- `run`: run the interpreter on the given file. Takes an optional parameter `--fuel=....` (default 1000)

If the `flight` executable is not found, it might be that the local opam switch is not activated:

```bash
eval $(opam env)
```

## Running the validation suite

`make compare-tests` runs both `gfortran` and `flight` on the tests in `/flight-tests/ok/` and `/flight-tests/generated/` and reports any discrepancies between their outputs.

## Uninstall

`make clean` remove the local switch.

## Repository layout

| Path | Contents |
|------|----------|
| `src/ott/syntax.ott` | Grammar, runtime syntax, formulas |
| `src/ott/reduction.ott` | Operational semantics rules |
| `src/rocq/` | Reference interpreter, correctness proof |
| `src/ocaml/` | OCaml frontend for extracted reference interpreter |
| `/flight-tests/` | test suites for semantics validation |

## References

- [Fortran 90 specification](https://wg5-fortran.org/N001-N1100/N692.pdf)
- [Fortran 2023 draft specification](https://j3-fortran.org/doc/year/24/24-007.pdf)


## Related Work 

- [C formalised in HOL](https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-453.pdf)
