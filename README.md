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
- **Self-contained companion paper (v2, 14 pages — Dynamic Non-Commutative Proofs & Rich-Gate Frege Space):**
  - Permanent record: https://mathpreprints.org/IFERB.RJPVP
  - Hexagon: https://hexagonmath.org/2612.00453
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24840247
  - Zenodo (v2): https://doi.org/10.5281/zenodo.25551585
- **Expanded companion (v3.10):**
  - Hexagon: https://hexagonmath.org/2611.01491
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685413 (version 3.10: https://doi.org/10.5281/zenodo.24731617)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000017` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000017&version=1 registers 21 selected statements, covering the broader focused suite including 12 targets for Theorems 1.1 and 1.2 of this paper, on tag https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean ). All 22 checked statements (the 22 Lean statements mapped to this paper among 38 total declarations in the repository: Theorems 1.1 and 1.2, Lemmas 3.1 and 3.2, Remark 2.1, and the in-text matrix-solution and vertex-parity claims of Sections 2–3) are proved unconditionally using only Lean's three standard axioms (the open conjectures in Section 4 and the broader archive article lie outside this 22-statement map).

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (53 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:28:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`p3c-v2`** — [`timestamps/p3c-v2/TIMESTAMP_PROOF.md`](timestamps/p3c-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/p3c-v2/SHA256SUMS.txt`](timestamps/p3c-v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:22:09 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-23 04:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
