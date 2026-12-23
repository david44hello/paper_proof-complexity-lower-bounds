# Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v5):**
  - PDF: [paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.pdf](paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.pdf) (`23 pages`)
  - LaTeX source: [tex/short/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.tex](tex/short/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.tex)
  - Permanent record: https://mathpreprints.org/GDWIE.UFFBN
  - Hexagon: https://hexagonmath.org/2611.01492
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685419
  - Zenodo (v5): https://doi.org/10.5281/zenodo.25551812
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/main/timestamps)
- **Self-contained companion paper (v2, 14 pages — Dynamic Non-Commutative Proofs & Rich-Gate Frege Space):**
  - PDF: [paper/Goel_dynamic_nc_proofs_rich_gate_frege_space_v2.pdf](paper/Goel_dynamic_nc_proofs_rich_gate_frege_space_v2.pdf)
  - LaTeX source: [tex/p3c/Goel_dynamic_nc_proofs_rich_gate_frege_space_v2.tex](tex/p3c/Goel_dynamic_nc_proofs_rich_gate_frege_space_v2.tex)
  - Permanent record: https://mathpreprints.org/IFERB.RJPVP
  - Hexagon: https://hexagonmath.org/2612.00453
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24840247
  - Zenodo (v2): https://doi.org/10.5281/zenodo.25551585
- **Self-contained companion paper (v2, 10 pages — Quantum Correlations Split Sum-of-Squares Proofs into Exact Degree Regimes):**
  - PDF: [paper/Goel_quantum_correlations_sos_degree_regimes_v2.pdf](paper/Goel_quantum_correlations_sos_degree_regimes_v2.pdf)
  - LaTeX source: [tex/p3b/Goel_quantum_correlations_sos_degree_regimes_v2.tex](tex/p3b/Goel_quantum_correlations_sos_degree_regimes_v2.tex)
  - Permanent record: https://mathpreprints.org/JRTBN.QHWUE
  - Hexagon: https://hexagonmath.org/2612.00420
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24825475
  - Zenodo (v2): https://doi.org/10.5281/zenodo.25572544
- **Self-contained companion paper (v2, 16 pages — Where Schmüdgen Needs Degree 2, Putinar Can Need Unbounded Degree):**
  - PDF: [paper/Goel_schmudgen_degree2_putinar_unbounded_v2.pdf](paper/Goel_schmudgen_degree2_putinar_unbounded_v2.pdf)
  - LaTeX source: [tex/p3a/Goel_schmudgen_degree2_putinar_unbounded_v2.tex](tex/p3a/Goel_schmudgen_degree2_putinar_unbounded_v2.tex)
  - Permanent record: https://mathpreprints.org/SZSIZ.JCBRT
  - Hexagon: https://hexagonmath.org/2612.00320
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24785147
  - Zenodo (v2): https://doi.org/10.5281/zenodo.25572558
- **Expanded companion (v4, 35 pages):**
  - PDF: [paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.pdf](paper/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.pdf)
  - LaTeX source: [tex/expanded/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.tex](tex/expanded/Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.tex)
  - Permanent record: https://mathpreprints.org/GLOFU.FXZVE
  - Hexagon: https://hexagonmath.org/2611.01491
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24685413
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25577638

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.10/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000017` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000017&version=1 registers 21 selected statements, covering Theorems 1.1–1.4, on tag https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean ). All 38 checked statements (Theorems 1.1–1.4, Lemmas 3.1, 3.2, 4.1, and 5.1, Remark 2.1, and the in-text supporting claims of Sections 2–5) are proved unconditionally using only Lean's three standard axioms. All additional expanded-edition sections (Sections 6–9 on extended scalar and matrix Positivstellensatz separations, graph-test and semiring Frege space, Ideal Proof System lower bounds, and polar-graph contextuality, plus Section 10 open problems) are not formalized in Lean.

- **Companion paper `046-P3B` (`v2`, Quantum Correlations Split Sum-of-Squares Proofs into Exact Degree Regimes):** Lean 4 source at https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean (`PALOMAR-2026-12-03-000017` v1 registers 2 selected statements, covering Theorem 1.1 among 21 registered for the suite). All 7 checked statements mapped to this paper (Theorem 1.1, Lemma 2.1, and Section 2 claims) are proved unconditionally using only Lean's three standard axioms; Theorem 1.2, Section 3, Section 4 open conjectures, and the broader archive article are not formalized as stated.
- **Companion paper `046-P3A` (`v2`, Where Schmüdgen Needs Degree 2, Putinar Can Need Unbounded Degree):** Lean 4 source at https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.11/lean (`PALOMAR-2026-12-03-000017` v1 registers 7 selected statements, covering Theorems 1.1 and 1.3 part a among 21 registered for the suite). All 9 checked statements mapped to this paper (Theorem 1.1, Lemma 4.1, and Theorem 1.3 part a) are proved unconditionally using only Lean's three standard axioms; Theorem 1.2, Theorem 1.3(b), Remark 2.1, Section 5 open conjectures, and the broader archive article are not formalized as stated.

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_v5.pdf`, v5, 23 pages), self-contained companion papers (`v2`), and expanded companion (`Goel_lower_bounds_algebraic_space_bounded_semidefinite_proof_systems_expanded_v4.pdf`, v4).
- `tex/short/` — public LaTeX source for the focused paper (v5).
- `tex/expanded/` — public LaTeX source for the expanded companion (v4).
- `tex/p3c/`, `tex/p3b/`, `tex/p3a/` — public LaTeX sources for the self-contained companion papers (`v2`).
- [lean/](lean/) — the Lean 4 formalization of *Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems* (pinned at tag [`v3.10`](https://github.com/david44hello/paper_proof-complexity-lower-bounds/tree/v3.10/lean); 38/38 focused results proved from Lean's three standard axioms alone; the expanded companion's additional sections are outside Lean scope). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the statements alone, with their proofs left open, for `lake comparator`.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (53 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:28:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981278** (`2026-12-23 05:17:26 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](timestamps/expanded-v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 18:52:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981347** (`2026-12-23 21:18:57 UTC`)
- **`p3a-v2`** — [`timestamps/p3a-v2/TIMESTAMP_PROOF.md`](timestamps/p3a-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/p3a-v2/SHA256SUMS.txt`](timestamps/p3a-v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:41:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981326** (`2026-12-23 16:18:15 UTC`)
- **`p3b-v2`** — [`timestamps/p3b-v2/TIMESTAMP_PROOF.md`](timestamps/p3b-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/p3b-v2/SHA256SUMS.txt`](timestamps/p3b-v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:40:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981326** (`2026-12-23 16:18:15 UTC`)
- **`p3c-v2`** — [`timestamps/p3c-v2/TIMESTAMP_PROOF.md`](timestamps/p3c-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/p3c-v2/SHA256SUMS.txt`](timestamps/p3c-v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:22:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981275** (`2026-12-23 04:34:38 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
