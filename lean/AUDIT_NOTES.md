# Audit notes

Author: Dave Goel
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

Text checked: "Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems",
focused version 3.10 (TeX MD5 `e44380080afdfd609e548be376645753`). The claim-by-claim map is
[CLAIM_MAP.tsv](CLAIM_MAP.tsv). The expanded version 3.10 (TeX MD5
`362fb659d7f8645761118ebe6da37e32`) has ten further theorem and lemma environments; they are not
formalized here.

## What is taken as given

Nothing. All 38 theorems in `ProofComplexity/Paper/Statements.lean` are proved unconditionally from
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero cited axioms, zero
unproved literature hypotheses, and no computer check taken as given remain.

## Self-contained Lean proofs and proof-path differences

Several classical or published facts invoked in the printed proofs are formalized directly in Lean
rather than taken as hypotheses, and the main places that take a different path are listed below:

- **Markov's inequality, Bernstein's inequality, and Chebyshev extrapolation**
  (`ProofComplexity/Proofs/Positivstellensatz/ClassicalPolyIneq.lean`): Bernstein's and Markov's
  inequalities are proved from a trigonometric polynomial inequality (van der Corput–Schaake /
  Szegő) via zero counting, and Chebyshev extrapolation is proved from Mathlib's Chebyshev bound.
- **Odd-clique knapsack pseudo-expectation and odd-clique degree-`(2s + 2)` SoS case**
  (`ProofComplexity/Proofs/XORBell/OddCliqueSoS.lean`): both the odd-clique knapsack
  pseudo-expectation of Grigoriev (2001) and Laurent (2003) in the form used in the paper
  (`E((∑ x_a)^2) = 0`, positive to degree `s`), and the odd-clique case `(∑_{a=0}^{2s} x_a)^2 - 1`
  of Fawzi–Saunderson–Parrilo (2016) used in Regime 2 of `thm_1_4_b_cycle_clique` (not the full
  general theorem on arbitrary nonnegative quadratic forms), are proved unconditionally via explicit
  hypercube `sl_2` harmonic decomposition.
- **Grigoriev's Tseitin coboundary pseudo-expectation**
  (`ProofComplexity/Proofs/Positivstellensatz/SpectrahedralPullback.lean`): constructs Grigoriev's
  coboundary pseudo-expectation, as in the paper, at degree `D = max(2R, 4)` (Matrix-Putinar) or
  `D = max(4R, 4)` (Full Matrix-Schmüdgen).
- **Group cylinder-norm bounds** (`ProofComplexity/Proofs/FregeSpace/CylinderNorm.lean`):
  Lemma 3.1(2) does not use a singular value decomposition, decomposing the left regular
  representation directly into irreducible pieces; Lemma 3.1(3) passes to a finite quotient with a
  bound on irreducible-representation dimension rather than summing over cosets.
- **Expander `Tseitin_2` extendable family and communication-complexity bounds**
  (`ProofComplexity/Proofs/FregeSpace/{AdDensity,HalfspaceDiscrepancy,LTFFrege}.lean`): no
  resolution-width theorem is proved; the Atserias–Dalmau extendable family is constructed directly
  from the giant component of the expander after the assigned edges are deleted. BNS `GIP`
  discrepancy, Nisan's randomized binary-search Greater-Than protocol, Lindsey's lemma for `IP_K`,
  and space-tracked syntactic `PC / 𝔽_2` refutations are all proved directly in Lean.

## Non-vacuity and scope notes

- Explicit witnesses are constructed inside the proofs for `NCPCRefutation`,
  `NCNSTwoSidedRefutation`, `QuantumStrategy`, `IsOneQubitPhiPlus`, `Spectrahedron`, and
  `PCMod2SpaceRefutation`.
- `FregeSpaceRefutation`, `TwoClassFregeSpaceRefutation`, and `DecisionDAGRefutation` appear only
  under universal quantification (`for every refutation`) in the lower-bound statements; no proof
  constructs an instance of these three structures from scratch (they are only converted: two-class
  to single-class, and along a relabelling of the inputs).
- `IsVirtuallyAbelianLe G D` explicitly requires `0 < A.index ∧ A.index ≤ D` so infinite-index
  subgroups (whose Mathlib `Subgroup.index` is `0`) are excluded.
- Theorems 1.2, 1.3(b), and Lemma 4.1 quantify over any connected 3-regular `η`-edge-expander
  graph as an explicit parameter; Lean does not construct an explicit family of expanders.
- This folder covers every numbered theorem, lemma, and remark of the focused version (`v3.10`)
  and the further sentences listed in `CLAIM_MAP.tsv` (38 theorems, 0 open). Counts, explicit
  witness formulas, and intermediate proof steps where Lean takes another route inside the printed
  proofs are not stated as separate Lean theorems; the complete inventory (focused `v3.10` TeX line
  numbers) is:
  1. **Lifted variable counts** (Section 1 L103; Section 3 L225, L284): `\Theta(N^2)` in the group
     case (`N r_0 K`) and `\Theta(N^2 (\log N)^2)` with halfspaces (`2 N K`), read directly from
     the definitions.
  2. **Section 5, Proof of Theorem 1.4(a), Regime 3** (L418): explicit square count
     `(n - 1) + 2(n - 2) = 3n - 5` (`+1` for `\gamma > \beta_Q`).
  3. **Section 5, Proof of Theorem 1.4(a), Regime 2** (L432): explicit square counts
     `2^{d-1}((2d+4)m + d - 2)` for `P(A)` and `2^d((2d+6)m + d - 1) - 1` for
     `\beta_C - \mathcal{B}_L` (`+1` for `\gamma > \beta_C`).
  4. **Section 5, Proof of Theorem 1.4(b), Regime 4** (L438): explicit square count
     `(n - 1) + 2(n - 4s) = 12sm + 6m - 2s + 2`.
  5. **Section 5, Proof of Theorem 1.4(b), Regime 3** (L443): explicit square counts
     `(4s+4)m - 2s` for `P_+(A)` and `(12s+10)m - 2s` for the Regime 3 `SoS_4` certificate.
  6. **Section 2, Proof of Theorem 1.1(1)** (L182): specific `2 × 2` matrix entries `X, Y`
     (`a = b = c = 1/2` for `\operatorname{char} F \neq 2`; `a = \omega \in \F_4 \setminus \F_2`
     for `\operatorname{char} F = 2`); `sec_2_proj_2x2_solution` proves existence and constructs
     these matrices inside the proof.
  7. **Section 4, Proof of Theorem 1.3(b)** (L382–L384): intermediate KYP Frobenius bounds
     (`\|P\|_F \le 1`, `\|D\|_F \le \sqrt{r}`, `\|PB - C^\top\|_F^2 \le 4r\|A\|_F`) and explicit
     endpoints `X^\pm` (L382); Riccati series bound `P_{\max}` and endpoints `P_*, 0` (L383);
     Fiedler endpoints `1, 1 - e_{1,2}` and `\lambda_2` values `d, d - 2` (L384);
     `thm_1_3_b_{kyp,riccati,fiedler}` prove compactness, readout range, and existence of feasible
     `\pm 1` endpoints using these constructions inside `Domains.lean`.
  8. **Section 5, Proofs of Theorem 1.4(a)–(b)** (L416, L422, L424, L436, L438, L440): full
     Laplacian eigenvalue multiplicities (L416, L436), specific 1-qubit `|\Phi^+\rangle`
     observables `A_{(k,y)}, A_{(k,a)}` (L422, L438), and specific classical maximizers
     `x_{(k,y)}, x_{(k,a)}` (L424, L440); `thm_1_4_a_cycle_hypercube` and
     `thm_1_4_b_cycle_clique` prove exact `\beta_C`, `\beta_Q`, and existence of a 1-qubit
     `|\Phi^+\rangle` witness attaining `\beta_Q` using these constructions inside the proofs.
  9. **Section 3, Proof of Lemma 3.1(2)** (L253–L264): Peter–Weyl SVD
     `\widehat{S}(\rho) = U_\rho \Sigma_\rho V_\rho^*` and Plancherel identity
     (`CylinderNorm.lean` proves `lem_3_1_2_finite_group_svd` directly by decomposing the left
     regular representation into irreducible pieces without SVD).
  10. **Section 3, Proof of Lemma 3.1(3)** (L266–L271): `2`-cocycle coset decomposition
      `g_a = \alpha_a s_{\tau_a}` and finite abelian quotient `\overline{\Gamma} = (\Z/M\Z)^s \oplus T`
      (`CylinderNorm.lean` proves `lem_3_1_3_virtually_abelian` directly via a finite quotient with
      bounded irreducible-representation dimension).
  11. **Section 3, Proof of Theorem 1.2(a)** (L279): Ben-Sasson–Wigderson resolution width lower
      bound `\ge \eta|V|/3 = 2\eta N/9` (`AdDensity.lean` builds the Atserias–Dalmau extendable
      family with exact `D_{\mathrm{AD}} = \lceil 2\eta N/9 \rceil - 1` directly from the giant
      component of the expander after deleting the assigned edges, without formalizing resolution
      width).
  12. **Section 3, Proof of Lemma 3.2(2)** (L300): operator-norm form of Lindsey's lemma
      `\|(-1)^{\IP_K}\|_{2\to 2} = 2^{K/2}` (`HalfspaceDiscrepancy.lean` proves directly the
      uniform rectangle bound `2^{3K/2}` used by the proof).
  13. **Section 5, Proof of Theorem 1.4(b)** (L442): general Fawzi–Saunderson–Parrilo / Laurent
      Conjecture 4 statement for arbitrary nonnegative quadratic forms on `\{\pm 1\}^n`
      (`OddCliqueSoS.lean` proves unconditionally the odd-clique case
      `(\sum_{a=0}^{2s} x_a)^2 - 1 \in \SoS_{2s+2}` used in Regime 2 of Theorem 1.4(b) via
      hypercube `sl_2` harmonic decomposition).
  14. **Section 4, Proof of Theorem 1.3(b)(3)** (L384): general Fiedler spectral equivalence
      "since `G_{\mathrm{Fied}}(w)\mathbf{1} = 0` and `J_d = 0` on `\mathbf{1}^\perp`, feasibility
      is equivalent to `\lambda_2(L(w)) \ge \mu`" (`Domains.lean` verifies PSD of
      `G_{\mathrm{Fied}}(w^+)` and `G_{\mathrm{Fied}}(w^-)` directly via quadratic forms without
      defining `\lambda_2` or proving that general equivalence).
