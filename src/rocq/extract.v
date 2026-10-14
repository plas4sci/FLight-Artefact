From Stdlib Require Extraction.
Set Extraction Output Directory "src/extraction".
Extraction Language OCaml.

Set Warnings "-extraction-logical-axiom".

From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlZInt.  
From Stdlib Require Import ExtrOcamlString.

Require Import flightInterpreter.

Extraction "flightInterpreter.ml" run_program.