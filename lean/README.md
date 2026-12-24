<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-03-000017](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000017&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 3, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_proof-complexity-lower-bounds/
<!-- LIVE-LINKS-END -->

# Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems: Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_proof-complexity-lower-bounds).

This folder formalizes, in Lean 4 with Mathlib, every numbered theorem, lemma, and remark of the
focused paper — Theorems 1.1, 1.2, 1.3, and 1.4, Lemmas 3.1, 3.2, 4.1, and 5.1, and Remark 2.1 —
together with the supporting in-text sentences listed in `CLAIM_MAP.tsv` (38 theorems in total).
Counts and explicit choices made inside the printed proofs, such as the numbers of squares in
Section 5, are not stated. Further theorems unique to the expanded edition are not formalized here.

All 38 theorems are proved from Lean's three standard axioms alone, with no external axioms, no
unproved literature hypotheses, and no computer check taken as given.

[WHAT_TO_READ.md](WHAT_TO_READ.md) says where to start and how each section is organized.

## How to verify

Install [elan](https://github.com/leanprover/elan) (the Lean version is pinned in `lean-toolchain`),
then run, in this folder:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
AUDIT: {"PROVED": 38}
PASS: project builds; source policy passes; no forbidden assumptions in the paper audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
