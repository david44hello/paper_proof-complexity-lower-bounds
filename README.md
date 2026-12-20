# Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v4, December 20, 2026):**
  - PDF: [paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v4.pdf](paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v4.pdf) (`23 pages`)
  - LaTeX source: [tex/short/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v4.tex](tex/short/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v4.tex)
  - Hexagon: https://hexagonmath.org/2611.01492
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685419
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25457784
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/main/timestamps)
  - Palomar Registry (`PALOMAR-2026-12-03-000017` v1): https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000017&version=1 (anchored at tag [`v3.11`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean))
- **Expanded companion (v3.10):**
  - Hexagon: https://hexagonmath.org/2611.01491
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685413 (version 3.10: https://doi.org/10.5281/zenodo.24731617)

Version v4 standardizes the front-page Lean verification wording and public chronology of the focused paper; the mathematics and Lean 4 formalization are unchanged. All 38 focused results are preserved at immutable tag [`v3.10`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.10/lean), and the Palomar registration is anchored at immutable tag [`v3.11`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v4.pdf`, v4, 23 pages) and expanded companion (`proof_complexity_bounds_expanded_v3.10.pdf`, v3.10).
- `tex/short/` — public LaTeX source for the focused paper (v4).
- `tex/expanded/` — public LaTeX source for the expanded companion (v3.10).
- [lean/](lean/) — the Lean 4 formalization of *Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems* (pinned at tag [`v3.10`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.10/lean); 38/38 focused results proved from Lean's three standard axioms alone; the expanded companion's ten further theorem and lemma environments are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the statements alone, with their proofs left open, for `lake comparator`.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
