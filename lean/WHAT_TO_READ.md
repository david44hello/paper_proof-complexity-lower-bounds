# What to read

## Where things are

- `ProofComplexity/Paper/Statements.lean`: one theorem per mapped claim of the focused paper, named
  by the paper's numbering (38 theorems, covering every numbered theorem, lemma, and remark plus
  the supporting in-text sentences in `CLAIM_MAP.tsv`). This is the file to read.
- `ProofComplexity/Defs/`: every definition the statements use.
  - `NonCommAlgebra`: free associative rings `R⟨X⟩`, non-commutative Polynomial Calculus (`NCPC`),
    non-commutative Nullstellensatz (`NCNS`), commutative `PC`, and the concrete systems `F_proj`,
    `ℱ_d^(n)`, and `ℱ_{exp,k}^(n)`.
  - `FormulaSize`: algebraic formula AST and formula-size measure for Remark 2.1.
  - `XORBell`: graph Cartesian products `G □ H`, odd cycles `C_{2m+1}`, hypercubes `Q_d`, odd
    cliques `K_{2s+1}`, bipartite XOR Bell operators, classical and quantum values `β_C` and `β_Q`,
    and commutative/non-commutative sum-of-squares degrees `d_SoS` and `d_NCSoS`.
  - `Positivstellensatz`: the standard simplex `Δ_n`, LICQ, Putinar, Schmüdgen, Krivine, and
    Stengle certificates, spectrahedra, Matrix-Putinar and Full Matrix-Schmüdgen certificates,
    expander Tseitin matrix polynomials, and the KYP, Riccati, and Fiedler domains.
  - `FregeSpace`: base CNFs, Atserias–Dalmau families, `GIP` and `IP` gadgets, full-erasure
    non-monotone semantic Frege space refutations, arbitrary-size decision DAGs, complex cylinder
    norms `ν_{r_0}^ℂ`, finite and virtually-abelian group-product gates, real halfspace and
    mixed-modulus congruence gates, public-coin protocols, and space-tracked syntactic `PC / 𝔽_2`.
- `ProofComplexity/Proofs/`: the proofs, organized by topic (`NonComm/`, `XORBell/`,
  `Positivstellensatz/`, `FregeSpace/`, and `Supplement.lean`). No definition a statement depends
  on lives here.
- `CLAIM_MAP.tsv`: claim-by-claim map from the focused paper to `Statements.lean` with statuses.
- `AUDIT.md`: the machine-generated audit table produced by `scripts/audit.py`.
- `AUDIT_NOTES.md`: text checksum, self-contained proof notes, proof paths, and scope notes.

## What is proved

All 38 mapped claims of the focused paper (every numbered theorem, lemma, and remark, plus the
supporting in-text sentences in `CLAIM_MAP.tsv`) are stated and proved. Counts and explicit choices
made inside the printed proofs — such as the numbers of squares in Section 5 — are not stated. The
expanded edition has ten further theorem and lemma environments; they are not formalized here.

- **Section 2 (Theorem 1.1, Remark 2.1, and in-text matrix witness; 11 theorems):** all-field
  matrix-projector soundness and explicit `2 × 2` matrix solution over `AlgebraicClosure F`,
  exact-degree and monomial-sum commutator simulation, left/right/two-sided and dynamic/static
  dichotomies, arbitrary-ring exponential separation between dynamic `NCPC^left/R` and static
  `NCNS^{2-sided}/R`, the `O(kn)` input monomial count and algebraic formula size, and the
  commutative monomial bound of Remark 2.1.
- **Section 3 (Theorem 1.2, Lemmas 3.1–3.2, and in-text encoding/subsumption bounds; 11 theorems):**
  cylinder-norm properties and the `GIP` discrepancy bound, finite-group and virtually-abelian
  cylinder-norm bounds, Boolean-combination and sign-cell bounds, the group-product Frege
  space-download, decision-DAG, and expander Tseitin `PC / 𝔽_2` separation (Theorem 1.2(a)),
  subsumption of degree-`≤ d` abelian polynomial-equality gates at `D = 1`, the `≤ 3 K N`
  vertex-parity encoding size, the real-halfspace Greater-Than protocol and mixed-modulus
  discrepancy bounds (Lemma 3.2), the unbounded-weight halfspace plus mixed-modulus congruence
  Frege space-download and expander Tseitin separation (Theorem 1.2(b)), and its explicit-constant
  asymptotic specialization for `Q = N^b` and `K = ⌈C N (log_2 N)^2⌉`.
- **Section 4 (Theorem 1.3 and Lemma 4.1; 9 theorems):** simplex LICQ and explicit degree-3
  Archimedean witness, exact degree-2 Krivine/Schmüdgen/Stengle certificates, infinite Putinar
  degree at `ε = 0`, quantitative Putinar degree lower bound `D > 1 / (8 ε^{1/4})`, the general
  spectrahedral degree-1 PSD pullback lemma (Lemma 4.1), the two-point compact spectrahedron
  readout construction yielding Lemma 4.1 for every compact spectrahedron with two distinct points,
  and the three instantiations on the KYP, discrete-time LQR Riccati, and Fiedler spectrahedra
  (Theorem 1.3(b)).
- **Section 5 (Theorem 1.4, Lemma 5.1, and in-text identities; 7 theorems):** the classical value
  identity `β_C = 4 MaxCut(H)`, the `SoS_2 → NCSoS_2` lift (Lemma 5.1(1)), the odd-cycle `SoS_4`
  triangulation identity (Lemma 5.1(2)), the explicit 5-variable degree-6 SoS identity,
  connectedness and the three-regime phase diagram on `C_{2m+1} □ Q_d` (Theorem 1.4(a)), the
  `Θ(1 / (d m))` relative gap bounds and `0` limit, and connectedness plus the four-regime
  growing-degree phase diagram on `C_{2m+1} □ K_{2s+1}` (Theorem 1.4(b)).

## What is taken as given

Nothing. Every theorem in `ProofComplexity/Paper/Statements.lean` depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There are no cited axioms, no
unproved literature hypotheses, and no computer check taken as given.

## Where a Lean proof takes another path

See `AUDIT_NOTES.md` for full details. The main places where the Lean proof differs from the printed
proof:

- **Lemma 3.1(2) (`ProofComplexity/Proofs/FregeSpace/CylinderNorm.lean`):** does not use a singular
  value decomposition; decomposes the left regular representation directly into irreducible pieces.
- **Lemma 3.1(3) (`ProofComplexity/Proofs/FregeSpace/CylinderNorm.lean`):** reduces virtually-abelian
  groups to a finite quotient with bounded irreducible-representation dimension rather than summing
  over cosets.
- **Theorem 1.2 expander `Tseitin_2` (`ProofComplexity/Proofs/FregeSpace/AdDensity.lean`):** does
  not prove a resolution-width theorem; builds the Atserias–Dalmau extendable family directly from
  the giant component of the expander after the assigned edges are deleted.
- **Theorem 1.3(a) univariate polynomial inequalities
  (`ProofComplexity/Proofs/Positivstellensatz/ClassicalPolyIneq.lean`):** proves Bernstein's and
  Markov's inequalities from a trigonometric polynomial inequality (van der Corput–Schaake / Szegő)
  by zero counting, and Chebyshev extrapolation from Mathlib's Chebyshev bound.
- **Theorem 1.4(b) odd-clique Regime 2 (`ProofComplexity/Proofs/XORBell/OddCliqueSoS.lean`):**
  proves the odd-clique knapsack pseudo-expectation (Grigoriev 2001; Laurent 2003, in the form used
  in the paper) and the odd-clique case `(∑ x_a)^2 - 1` of Fawzi–Saunderson–Parrilo (2016) directly
  via hypercube `sl_2` harmonic decomposition.

## How the release was checked

- A build from an empty build folder of the pinned Lean 4.35.0 and Mathlib.
- `./scripts/check.sh`: `#print axioms` of all 38 theorems, compared with `CLAIM_MAP.tsv`, and a
  source-policy scan for `sorry`, `admit`, non-standard axioms, and unchecked shortcuts.
- `scripts/kernel_replay.sh`: Lean's kernel replays every compiled module, and the independent
  checkers `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`
  check an export of every safe declaration.
- `lake comparator`, standard and `--paranoid`, on the 38 statements in `comparator/`.
- `lake comparator`, standard, with `nanoda 0.4.32` as external checker (instructions in
  [comparator/README.md](../comparator/README.md)).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
