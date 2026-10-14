# Flight parser

## Testing

If you run

```bash
dune runtest
```

`flight check` is automatically run on all Fortran files in `test/cases`, and the
out is recorded in the respective `.expected` files.

To add a new test, create a `.f90` and `.expected` file in `test/cases`, then run

```bash
dune runtest --auto-promote
dune runtest --auto-promote
```

The first `dune runtest` will update the build file `dune.inc` to include the new
test. Running it a second time will actually execute the test and record the rsult
in the `.expected` file. 

If you only want to see the potential changes, you can run `dune runtest` without
the `--auto-promote` flag, and run `dune promote` afterwards manually.