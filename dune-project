(lang dune 3.22)
(using menhir 3.0)

(name flight)

(generate_opam_files true)

(source
 (github username/reponame))

(authors "Author Name <author@example.com>")

(maintainers "Maintainer Name <maintainer@example.com>")

(license LICENSE)

(documentation https://url/to/documentation)

(package
 (name flight)
 (synopsis "A short synopsis")
 (description "A longer description")
 (depends
  (ocaml (>= 5.2))
  dune
  (fmt (>= 0.11.0))
  (menhir (>= 20240715))
  (ott (>= 0.34))
  (pp_loc (>= 2.1.0))
  (cmdliner (>= 1.3.0))
  (rocq-core (and (>= 9.1.0) (< 9.2.0)))
  (rocq-stdlib (and (>= 9.1.0) (< 9.2.0))))
 (tags
  ("add topics" "to describe" your project)))

; See the complete stanza docs at https://dune.readthedocs.io/en/stable/reference/dune-project/index.html
