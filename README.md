# Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems

Author: Dave Goel

## Papers (v3.10)

- **Focused paper (v3.10):**
  - Hexagon: https://hexagonmath.org/2611.01492
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685419 (version 3.10: https://doi.org/10.5281/zenodo.24731618)
- **Expanded companion (v3.10):**
  - Hexagon: https://hexagonmath.org/2611.01491
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685413 (version 3.10: https://doi.org/10.5281/zenodo.24731617)

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`proof_complexity_bounds_focused_v3.10.pdf`) and expanded companion (`proof_complexity_bounds_expanded_v3.10.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded companion.
- [lean/](lean/) — the Lean 4 formalization of *Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems* (pinned at tag [`v3.10`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.10/lean); 38/38 focused results proved from Lean's three standard axioms alone; the expanded companion's ten further theorem and lemma environments are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the statements alone, with their proofs left open, for `lake comparator`.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
