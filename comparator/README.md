# Comparing the Lean statements

`ProofComplexity/Paper/Challenge.lean` states every theorem of `lean/ProofComplexity/Paper/Statements.lean`
with its proof left open (`sorry`). It imports definitions and Mathlib only, no proof file.
`comparator.json` lists all 38 theorems to compare and the three permitted axioms.

To run the comparison on Linux (Git, elan, and bubblewrap), from the root of the checked-out
repository:

```sh
set -eu
work=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$work"
cp comparator/ProofComplexity/Paper/Challenge.lean "$work/ProofComplexity/Paper/Challenge.lean"
cp comparator/comparator.json "$work/comparator.json"
cd "$work"
lake exe cache get
lake comparator --config=comparator.json --paranoid
```

A successful run ends with `Your solution is okay!`.

To compare with the independent checker `nanoda 0.4.32` as well
([nanoda_lib](https://github.com/ammkrn/nanoda_lib), built with `cargo build --release`), add this
entry to `$work/comparator.json` and run `lake comparator --config=comparator.json` (standard mode):

```json
"external_kernels": { "nanoda": ["/absolute/path/to/nanoda_bin"] }
```

That run also prints `nanoda kernel accepts the solution`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
