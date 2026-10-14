# Ott Rocq support library (local copy)

This directory is **not** tracked in git. It holds Ott's bundled Rocq
library, which generated files such as `rocq/flightnew.v` require
(`Require Import Ott.ott_list_core`).

## One-time setup

With `ott` installed via opam:

```bash
# from src/
make ott-lib
```

Or copy manually (adjust the path to match your Ott version):

```bash
OTT_COQ=$(ls -d "$(opam var prefix)/.opam-switch/sources/ott."*/coq | head -1)
cp "$OTT_COQ"/*.v "$OTT_COQ/_CoqProject" "$OTT_COQ/Makefile" .
```

Then `make check` will compile this library and type-check the FLight Rocq sources.
