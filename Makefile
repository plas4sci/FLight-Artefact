## Configuration

OTT = ott
ROCQ = rocq
DUNE = dune
OCAML = ocaml

OCAML_VERSION ?= 5.2.1

ott_input = src/ott/syntax.ott

rocq_inputs = src/ott/syntax.ott src/ott/reduction.ott
rocq_output = src/rocq/flightnew.v
rocq_dir = src/rocq
ott_lib_dir = src/lib/Ott

# extraction Rocq -> OCaml
extraction_dir = src/extraction
extraction_output = $(extraction_dir)/flightInterpreter.ml

# Ott's bundled Rocq library (not tracked in git; run `make ott-lib` once)
OPAM_PREFIX := $(shell opam var prefix 2>/dev/null)
OTT_COQ_SRC ?= $(firstword $(wildcard \
  $(OPAM_PREFIX)/.opam-switch/sources/ott.*/coq \
  $(OPAM_PREFIX)/share/ott/coq))

.DEFAULT_GOAL := all

# Full setup: create the opam switch, then build and install flight inside it.
all: opam-switch ott-lib
	opam exec -- $(MAKE) install

# Create a local opam switch in ./_opam and install Flight's dependencies.
# Idempotent: reuses the switch if it already exists.
opam-switch:
	@test -d _opam || opam switch create . --no-install --packages=ocaml-base-compiler.$(OCAML_VERSION) -y
	opam install . --deps-only --with-test -y

# Rocq/Coq extraction from Ott
rocq: $(rocq_output)

$(rocq_output): $(rocq_inputs)
	$(OTT) $(addprefix -i ,$(rocq_inputs)) -o $(rocq_output)

# Type-check Ott-generated definitions only.
flightnew: $(rocq_output) $(ott_lib_dir)/.built
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_output)

# Type-check the reference interpreter only (depends on flightnew).
interpreter: flightnew
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_dir)/flightInterpreter.v

# Type-check Examples in flightTests.v only (depends on interpreter).
tests: interpreter
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_dir)/flightTests.v

# Type-check all Rocq sources (same as before).
check: $(rocq_output) $(ott_lib_dir)/.built
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_output)
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_dir)/flightInterpreter.v
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_dir)/flightTests.v
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott $(rocq_dir)/flightEquiv.v

# Copy Ott's Rocq support library from your opam install.
# Idempotent: skipped if $(ott_lib_dir)/_CoqProject already exists.
ott-lib: $(ott_lib_dir)/_CoqProject

$(ott_lib_dir)/_CoqProject:
	@test -n "$(OTT_COQ_SRC)" || (echo "Could not find Ott coq/ sources. Install ott via opam first." && exit 1)
	mkdir -p $(ott_lib_dir)
	cp $(OTT_COQ_SRC)/*.v $(OTT_COQ_SRC)/_CoqProject $(OTT_COQ_SRC)/Makefile $(ott_lib_dir)/

# One-time build of the Ott Rocq support library (lib/Ott).
$(ott_lib_dir)/.built: $(ott_lib_dir)/_CoqProject
	cd $(ott_lib_dir) && $(ROCQ) makefile -f _CoqProject -o Makefile.coq && $(MAKE) -f Makefile.coq
	@touch $@

# Cleaning
clean:
	rm -f $(ott_output)
	rm -f $(rocq_output)
	rm -f $(rocq_dir)/*.vo $(rocq_dir)/*.vok $(rocq_dir)/*.vos $(rocq_dir)/*.glob $(rocq_dir)/.*.aux
	rm -f Makefile.coq Makefile.coq.conf
	rm -rf $(ott_lib_dir)/*.vo $(ott_lib_dir)/*.vok $(ott_lib_dir)/*.vos $(ott_lib_dir)/*.glob \
	       $(ott_lib_dir)/Makefile.coq $(ott_lib_dir)/Makefile.coq.conf $(ott_lib_dir)/.built $(ott_lib_dir)/.lia.cache
	rm -rf $(extraction_dir)
	rm -rf _build
	rm -rf _opam

# extraction Rocq -> OCaml
extract: interpreter src/rocq/extract.v
	@mkdir -p $(extraction_dir)
	$(ROCQ) compile -Q $(rocq_dir) "" -Q $(ott_lib_dir) Ott src/rocq/extract.v

# Run every flight-tests/ok program through flight and gfortran and compare.
# Depends on extract so flight is built against a fresh extraction.
compare-tests: extract
	$(DUNE) test --force

# Build flight (depends on extract so it uses a fresh extraction).
build: extract
	$(DUNE) build

# Install flight into the current opam switch (binary goes to $(opam var bin)).
install: build
	$(DUNE) install

# Remove the installed flight.
uninstall:
	$(DUNE) uninstall


.PHONY: all clean ottdoc rocq check flightnew interpreter tests ott-lib extract compare-tests opam-switch build install uninstall
