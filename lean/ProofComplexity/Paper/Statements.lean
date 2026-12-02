/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import ProofComplexity.Defs.FormulaSize
public import ProofComplexity.Defs.XORBell
public import ProofComplexity.Defs.Positivstellensatz
public import ProofComplexity.Defs.FregeSpace
public import ProofComplexity.Proofs.NonComm.ProjSoundness
public import ProofComplexity.Proofs.NonComm.CommutatorSim
public import ProofComplexity.Proofs.NonComm.ExpSeparation
public import ProofComplexity.Proofs.NonComm.Dichotomies
public import ProofComplexity.Proofs.XORBell.BasicIdentities
public import ProofComplexity.Proofs.XORBell.SoSLift
public import ProofComplexity.Proofs.XORBell.CycleHypercube
public import ProofComplexity.Proofs.XORBell.CycleClique
public import ProofComplexity.Proofs.XORBell.OddCliqueSoS
public import ProofComplexity.Proofs.Positivstellensatz.Simplex
public import ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq
public import ProofComplexity.Proofs.Positivstellensatz.SpectrahedralPullback
public import ProofComplexity.Proofs.Positivstellensatz.Domains
public import ProofComplexity.Proofs.FregeSpace.AdDensity
public import ProofComplexity.Proofs.FregeSpace.CylinderNorm
public import ProofComplexity.Proofs.FregeSpace.GroupFrege
public import ProofComplexity.Proofs.FregeSpace.HalfspaceDiscrepancy
public import ProofComplexity.Proofs.FregeSpace.LTFFrege
public import ProofComplexity.Proofs.Supplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Formal Statements of the Paper's Results

Formal statement ledger matching the focused paper claim-by-claim.
-/

open scoped Classical

namespace ProofComplexity.Paper

open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

universe u

/-! ### Theorem 1.1 (Section 2): Non-Commutative Polynomial-Calculus and Nullstellensatz Separations -/

/-- **Theorem 1.1(1), part 1 (All-field matrix-projector soundness):**
    Over every field `F` (including `char F = 2`), the system
    `F_proj := {x^2 - x, y^2 - y, (xy - yx)z - 1} ⊂ F⟨x, y, z⟩` obeys
    `deg_{PC/F}((F_proj)_comm) = 0` and `deg_{NCPC^{2-sided}/F}(F_proj) = ∞`. -/
theorem thm_1_1_1_proj_soundness (F : Type u) [Field F] :
    pcRefutationDeg (abelianizeSet F (F_proj F)) = 0 ∧
    ncpcDeg .twoSided (F_proj F) = ⊤ :=
  ProofComplexity.Proofs.NonComm.thm_1_1_1_proj_soundness_proved F

/-- **Section 2 in-text (`2 × 2` matrix solution of `F_proj` over the algebraic closure):**
    Over every field `F` (including `char F = 2`), the projector system
    `F_proj = {x^2 - x, y^2 - y, (xy - yx)z - 1}` admits a solution in `2 × 2` matrices
    over the algebraic closure `AlgebraicClosure F`. -/
theorem sec_2_proj_2x2_solution (F : Type u) [Field F] :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) (AlgebraicClosure F),
      X * X = X ∧ Y * Y = Y ∧ (X * Y - Y * X) * Z = 1 :=
  ProofComplexity.Proofs.Supplement.sec_2_proj_2x2_solution_proved F

/-- **Theorem 1.1(1), part 2a (Exact commutator simulation degree):**
    For any field `F`, `n : ℕ`, finite input polynomial set `ℱ ⊂ F⟨x_1, ..., x_n⟩`, and `D ≥ 2`
    with `max_{A ∈ ℱ} deg(A) ≤ D` and `deg_{PC/F}(ℱ_comm) = D`, we have
    `deg_{NCPC^{2-sided}/F}(ℱ ∪ 𝒞_n) = D`. -/
theorem thm_1_1_1_commutator_sim_deg (F : Type u) [Field F] (n : ℕ)
    (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ) (hD : 2 ≤ D)
    (hmax : ∀ A ∈ ℱ, ncDeg A ≤ D)
    (hpc : pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D) :
    ncpcDeg .twoSided ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n) = D :=
  ProofComplexity.Proofs.NonComm.thm_1_1_1_commutator_sim_deg_proved F n ℱ D hD hmax hpc

/-- **Theorem 1.1(1), part 2b (Exact commutator simulation monomial-sum size):**
    There exists an absolute constant `C` such that for any field `F`, `n : ℕ`,
    finite input polynomial set `ℱ ⊂ F⟨x_1, ..., x_n⟩`, `D ≥ 2` with `max_{A ∈ ℱ} deg(A) ≤ D`,
    any degree-`≤ D` `PC/F` refutation `pf` of `ℱ_comm` (with `L_pc` lines and `S_occ`
    total monomial occurrences), and any subset `ℱ_used ⊆ ℱ` whose abelianization covers
    the axioms used by `pf` (with `S_ax := ∑_{A ∈ ℱ_used} |A|_mon`), there is an
    `NCPC^{2-sided}/F` refutation `pf'` of `ℱ ∪ 𝒞_n` of exact degree `D` and total
    monomial-sum size
    `≤ C * (D^3 (S_occ + S_ax) + (S_occ + S_ax) log(S_occ + S_ax + 2) + L_pc)`. -/
theorem thm_1_1_1_commutator_sim_size :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (n : ℕ)
      (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ),
      2 ≤ D →
      (∀ A ∈ ℱ, ncDeg A ≤ D) →
      pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D →
      ∀ (pf : PCRefutation (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n))))),
        pf.deg ≤ D →
        ∀ (ℱ_used : Finset (FreeAssocRing F (Fin n))),
          ℱ_used ⊆ ℱ →
          pf.usedAxioms ⊆ abelianizeSet F (↑ℱ_used : Set (FreeAssocRing F (Fin n))) →
          let S_occ := pf.monomialSize
          let S_ax := ℱ_used.sum ncMonomialCount
          let L_pc := pf.numLines
          ∃ pf' : NCPCRefutation .twoSided
              ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n),
            pf'.deg = D ∧
            (pf'.monomialSize : ℝ) ≤ (C : ℝ) *
              ((D : ℝ) ^ 3 * ((S_occ + S_ax : ℕ) : ℝ) +
               ((S_occ + S_ax : ℕ) : ℝ) * Real.log ((S_occ + S_ax + 2 : ℕ) : ℝ) +
               (L_pc : ℝ)) :=
  ProofComplexity.Proofs.NonComm.thm_1_1_1_commutator_sim_size_proved

/-- **Theorem 1.1(2), part 1 (Left vs. right dichotomy on `{xy - 1, y}`):**
    Over every field `F`, on `{xy - 1, y}`,
    `deg_{NCNS^left} = deg_{NCPC^left} = 2` and `deg_{NCPC^right} = ∞`. -/
theorem thm_1_1_2_xy_dichotomy (F : Type u) [Field F] :
    ncnsLeftDeg (F_xy F) = 2 ∧
    ncpcDeg .left (F_xy F) = 2 ∧
    ncpcDeg .right (F_xy F) = ⊤ :=
  ProofComplexity.Proofs.NonComm.Parts23.thm_1_1_2_xy_dichotomy_proved F

/-- **Theorem 1.1(2), part 2 (Two-sided vs. one-sided dichotomy on `{xyz - 1, y}`):**
    Over every field `F`, on `{xyz - 1, y}`,
    `deg_{NCNS^{2-sided}} = deg_{NCPC^{2-sided}} = 3` and
    `deg_{NCPC^left} = deg_{NCPC^right} = ∞`. -/
theorem thm_1_1_2_xyz_dichotomy (F : Type u) [Field F] :
    ncnsTwoSidedDeg (F_xyz F) = 3 ∧
    ncpcDeg .twoSided (F_xyz F) = 3 ∧
    ncpcDeg .left (F_xyz F) = ⊤ ∧
    ncpcDeg .right (F_xyz F) = ⊤ :=
  ProofComplexity.Proofs.NonComm.Parts23.thm_1_1_2_xyz_dichotomy_proved F

/-- **Theorem 1.1(2), part 3 (Dynamic vs. static degree dichotomy on `ℱ_d^(n)`):**
    Over every field `F`, for all `d ≥ 2` and `n ≥ 1`, on `ℱ_d^(n)`,
    `deg_{NCPC^left} = deg_{NCPC^{2-sided}} = d` and
    `deg_{NCNS^left} = deg_{NCNS^{2-sided}} = (d - 1) * n + 1`. -/
theorem thm_1_1_2_chain_dichotomy (F : Type u) [Field F] (d n : ℕ)
    (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ncpcDeg .left (F_chain F d n) = d ∧
    ncpcDeg .twoSided (F_chain F d n) = d ∧
    ncnsLeftDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) ∧
    ncnsTwoSidedDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) :=
  ProofComplexity.Proofs.NonComm.Parts23.thm_1_1_2_chain_dichotomy_proved F d n hd hn

/-- **Theorem 1.1(3), upper bound (Dynamic `NCPC^left/R` on `ℱ_{exp,k}^(n)`):**
    There is an absolute constant `C` such that for every nonzero unital associative
    ring `R`, every `k ≥ 2`, and every `n ≥ 1`, dynamic `NCPC^left/R` refutes
    `ℱ_{exp,k}^(n)` in exact degree `2` (matching `ncpcDeg .left = 2`),
    `(2k + 1)n + 3` lines, and `≤ C * k^2 * n` total monomials. -/
theorem thm_1_1_3_dynamic_upper :
    ∃ C : ℕ, ∀ (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ),
      2 ≤ k → 1 ≤ n →
      ncpcDeg .left (F_exp R k n) = 2 ∧
      ∃ pf : NCPCRefutation .left (F_exp R k n),
        pf.deg = 2 ∧
        pf.numLines = (2 * k + 1) * n + 3 ∧
        pf.monomialSize ≤ C * k ^ 2 * n :=
  ProofComplexity.Proofs.NonComm.Parts23.thm_1_1_3_dynamic_upper_proved

/-- **Theorem 1.1(3), lower bound and tightness (Static `NCNS^{2-sided}/R` on `ℱ_{exp,k}^(n)`):**
    For every nonzero unital associative ring `R`, every `k ≥ 2`, and every `n ≥ 1`:
    (i) every full two-sided `NCNS^{2-sided}/R` refutation `pf` of `ℱ_{exp,k}^(n)` has
        collected degree `≥ n + 1` and satisfies
        `∑_{r=1}^{M_0} |L_{0,r}|_mon ≥ |⋃_{r=1}^{M_0} supp(L_{0,r})| ≥ k^n`;
    (ii) both bounds are simultaneously attained by a refutation `pf₀` with
        `pf₀.deg = n + 1` and `∑ |L_{0,r}|_mon = k^n` (so `ncnsTwoSidedDeg = n + 1`). -/
theorem thm_1_1_3_static_lower (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ pf : NCNSTwoSidedRefutation (F_exp R k n),
      n + 1 ≤ pf.deg ∧
      k ^ n ≤ (x0LeftSupportUnion pf).card ∧
      (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf) ∧
    (∃ pf₀ : NCNSTwoSidedRefutation (F_exp R k n),
      pf₀.deg = n + 1 ∧ x0LeftMonomialSum pf₀ = k ^ n) ∧
    ncnsTwoSidedDeg (F_exp R k n) = (n + 1 : ℕ) :=
  ProofComplexity.Proofs.NonComm.Parts23.thm_1_1_3_static_lower_proved R k n hk hn

/-- **Remark 2.1 (Commutative monomial count of `(a_1 + ... + a_k)^n`):**
    Over any commutative semiring `R`, in commuting variables `a_1, ..., a_k`, the expanded
    polynomial `(∑_{j=1}^k a_j)^n ∈ R[a_1, ..., a_k]` has at most
    `Nat.choose (n + k - 1) (k - 1)` monomials. -/
theorem rem_2_1_commutative_monomial_bound (R : Type u) [CommSemiring R] (k n : ℕ) (hk : 1 ≤ k) :
    pcMonomialCount ((∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) R)) ^ n) ≤
      Nat.choose (n + k - 1) (k - 1) :=
  ProofComplexity.Proofs.NonComm.Parts23.rem_2_1_commutative_monomial_bound_proved R k n hk

/-- **Remark 2.1, part 1 (Input monomial count of `ℱ_{exp,k}^(n)` and algebraic formula size `O(kn)`):**
    For every nonzero unital associative ring `R`, `k ≥ 2`, and `n ≥ 1`:
    (1) the `n + 2` input polynomials of `ℱ_{exp,k}^(n)` have exact total monomial count
        `(k + 1) n + 3` (`O(kn)`);
    (2) the static multiplier `(a_1 + ... + a_k)^n ∈ R⟨X⟩` is computed by an algebraic formula
        of size at most `2 k n` (`O(kn)`). -/
theorem rem_2_1_input_and_formula_size (R : Type u) [Ring R] [Nontrivial R]
    (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ncMonomialCount (ncVar R (Sum.inl (0 : Fin (n + 1)) : ExpVar k n)) +
      ncMonomialCount (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1) +
      ∑ t : Fin n,
        ncMonomialCount (ncVar R (Sum.inl t.succ : ExpVar k n) -
          ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc)) =
      (k + 1) * n + 3 ∧
    ∃ F : AlgFormula (ExpVar k n),
      F.eval R = (∑ j : Fin k, ncVar R (Sum.inr j : ExpVar k n)) ^ n ∧
      F.size ≤ 2 * k * n :=
  ProofComplexity.Proofs.Supplement.rem_2_1_input_and_formula_size_proved R k n hk hn

/-! ### Lemma 5.1 & Theorem 1.4 (Section 5): Classical vs. Quantum Sum-of-Squares Phase Diagrams -/

/-- **Section 5 in-text identity (`β_C = 4 MaxCut(H)`):**
    For every finite simple graph `H`, the classical bipartite XOR Bell maximum equals
    `4 * MaxCut(H)`. -/
theorem sec_5_beta_c_eq_4_maxcut {V : Type u} [Fintype V] (H : SimpleGraph V) :
    betaC H = 4 * (maxCut H : ℝ) :=
  ProofComplexity.Proofs.XORBell.sec_5_beta_c_eq_4_maxcut_proved H

/-- **Lemma 5.1(1) (`SoS_2 → NCSoS_2` lift):**
    For any finite simple graph `H` and any `γ : ℝ`, a commutative degree-`2` SoS
    certificate for `γ - ℬ_{L(H)}` modulo `ℐ_{Bell}^{comm}` lifts to a non-commutative
    degree-`2` `NCSoS_2` certificate modulo `ℐ_{Bell}`; hence `γ < β_Q(H) → d_SoS(γ) ≥ 4`. -/
theorem lem_5_1_1_sos2_to_ncsos2 {V : Type u} [Fintype V] (H : SimpleGraph V) (γ : ℝ) :
    (HasCSoS H γ 1 → HasNCSoS H γ 1) ∧
    (γ < betaQ H → (4 : WithTop ℕ) ≤ dCSoS H γ) :=
  ProofComplexity.Proofs.XORBell.lem_5_1_1_sos2_to_ncsos2_proved H γ

/-- **Lemma 5.1(2) (Odd-cycle `SoS_4` triangulation):**
    For every `m ≥ 1` and commuting variables `x_0, ..., x_{2m}` modulo `⟨x_k^2 - 1⟩`
    (indices mod `2m + 1`),
    `∑_{k=0}^{2m} (1 + x_k x_{k+1}) - 2 ≡ (1/4) ∑_{k=1}^{2m-1} ((x_0 + (-1)^{k-1} x_k)(x_k + x_{k+1}))^2`. -/
theorem lem_5_1_2_odd_cycle_sos4 (m : ℕ) (hm : 1 ≤ m) :
    let x : ZMod (2 * m + 1) → MvPolynomial (ZMod (2 * m + 1)) ℝ := MvPolynomial.X
    ((∑ k : ZMod (2 * m + 1), (1 + x k * x (k + 1))) - MvPolynomial.C 2) -
      (MvPolynomial.C (1 / 4 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (2 * m - 1),
          ((x 0 + MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * x (k : ZMod (2 * m + 1))) *
           (x (k : ZMod (2 * m + 1)) + x ((k + 1 : ℕ) : ZMod (2 * m + 1)))) ^ 2) ∈
      boolCubeIdeal (ZMod (2 * m + 1)) :=
  ProofComplexity.Proofs.XORBell.lem_5_1_2_odd_cycle_sos4_proved m hm

/-- **Section 5 explicit `s = 2` degree-6 SoS identity:**
    On 5 binary variables modulo `⟨x_i^2 - 1⟩`,
    `(∑ x_i)^2 - 1 ≡ (11/320) ∑ (2 x_i + x_i e_2^{(-i)} - e_3^{(-i)})^2 + (17/320)(e_3 + 2 e_1)^2`. -/
theorem sec_5_explicit_s2_sos6 :
    let x : Fin 5 → MvPolynomial (Fin 5) ℝ := MvPolynomial.X
    let e1 : MvPolynomial (Fin 5) ℝ := ∑ i : Fin 5, x i
    let e3 : MvPolynomial (Fin 5) ℝ :=
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, x i
    let e2m : Fin 5 → MvPolynomial (Fin 5) ℝ := fun i =>
      ∑ S ∈ (Finset.univ.erase i).powersetCard 2, ∏ j ∈ S, x j
    let e3m : Fin 5 → MvPolynomial (Fin 5) ℝ := fun i =>
      ∑ S ∈ (Finset.univ.erase i).powersetCard 3, ∏ j ∈ S, x j
    (e1 ^ 2 - 1) -
      (MvPolynomial.C (11 / 320 : ℝ) *
          ∑ i : Fin 5, (MvPolynomial.C 2 * x i + x i * e2m i - e3m i) ^ 2 +
        MvPolynomial.C (17 / 320 : ℝ) * (e3 + MvPolynomial.C 2 * e1) ^ 2) ∈
      boolCubeIdeal (Fin 5) :=
  ProofComplexity.Proofs.XORBell.sec_5_explicit_s2_sos6_proved

/-- **Theorem 1.4(a) (Connected three-regime classification on `C_{2m+1} □ Q_d`):**
    For all `m ≥ 1` and `d ≥ 2`, on `H = C_{2m+1} □ Q_d`:
    - `H` is connected,
    - `β_C = 2^d (2d(2m + 1) + 8m)`,
    - `β_Q = 2^d (2m + 1) (2d + 2 + 2 cos(π / (2m + 1)))` (attained by 1-qubit-per-party
      observables on `|Φ^+⟩`),
    - additive gap `β_Q - β_C ≥ 2^d` (and `> 2 · 2^d` for `m ≥ 2`),
    - complete three-regime phase diagram:
      `γ < β_C → d_NCSoS = ∞ ∧ d_SoS = ∞`;
      `β_C ≤ γ < β_Q → d_NCSoS = ∞ ∧ d_SoS = 4`;
      `γ ≥ β_Q → d_NCSoS = 2 ∧ d_SoS = 2`. -/
theorem thm_1_4_a_cycle_hypercube (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
    let bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
    let bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    H.Connected ∧
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 : ℝ) ^ d ≤ bQ - bC ∧
    (2 ≤ m → 2 * (2 : ℝ) ^ d < bQ - bC) ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) :=
  ProofComplexity.Proofs.Supplement.thm_1_4_a_cycle_hypercube_with_conn_proved m d hm hd

/-- **Section 5 in-text (Relative gap `Θ(1 / (d m))` and limit `0` on `C_{2m+1} □ Q_d`):**
    For every `m ≥ 1`:
    (1) for all `d ≥ 2`, `1 / (10 d m) ≤ (β_Q - β_C) / β_C ≤ 1 / (d m)`;
    (2) as `d → ∞`, the relative gap `(β_Q - β_C) / β_C` tends to `0`. -/
theorem sec_5_relative_gap_tendsto_zero (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : ℕ, 2 ≤ d →
      let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
      1 / (10 * (d : ℝ) * (m : ℝ)) ≤ (betaQ H - betaC H) / betaC H ∧
      (betaQ H - betaC H) / betaC H ≤ 1 / ((d : ℝ) * (m : ℝ))) ∧
    Filter.Tendsto
      (fun d : ℕ =>
        let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
        (betaQ H - betaC H) / betaC H)
      Filter.atTop (nhds 0) :=
  ProofComplexity.Proofs.Supplement.sec_5_relative_gap_tendsto_zero_proved m hm

/-- **Theorem 1.4(b) (Four-regime growing-degree classification on `C_{2m+1} □ K_{2s+1}`):**
    For all `m ≥ 1` and `s ≥ 2`, unconditionally from Lean's standard axioms, on
    `H = C_{2m+1} □ K_{2s+1}`:
    - `H` is connected,
    - `β_C = 4s(s+1)(2m+1) + 8(2s+1)m`, `β_* = β_C + 2m + 1`,
      `β_Q = (2s+1)(2m+1)(2s + 3 + 2 cos(π/(2m+1)))` (attained by 1-qubit-per-party
      observables on `|Φ^+⟩`),
    - `β_Q - β_C ≥ 2m + 2s + 2` (so Regime 3 width `β_Q - β_* ≥ 2s + 1`),
    - complete four-regime phase diagram:
      `γ < β_C → d_NCSoS = ∞ ∧ d_SoS = ∞`;
      `β_C ≤ γ < β_* → d_NCSoS = ∞ ∧ d_SoS = 2s + 2`;
      `β_* ≤ γ < β_Q → d_NCSoS = ∞ ∧ d_SoS = 4`;
      `γ ≥ β_Q → d_NCSoS = 2 ∧ d_SoS = 2`. -/
theorem thm_1_4_b_cycle_clique (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s) :
    let H := boxProd (oddCycleGraph m) (oddCliqueGraph s)
    let bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) +
      8 * (2 * (s : ℝ) + 1) * (m : ℝ)
    let bStar : ℝ := bC + (2 * (m : ℝ) + 1)
    let bQ : ℝ := (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
      (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    H.Connected ∧
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 * (m : ℝ) + 2 * (s : ℝ) + 2) ≤ bQ - bC ∧
    (2 * (s : ℝ) + 1) ≤ bQ - bStar ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bStar → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ((2 * s + 2 : ℕ) : WithTop ℕ)) ∧
    (∀ γ : ℝ, bStar ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) :=
  ProofComplexity.Proofs.Supplement.thm_1_4_b_cycle_clique_with_conn_proved m s hm hs

/-! ### Theorem 1.3 & Lemma 4.1 (Section 4): Scalar LICQ Simplex and Matrix Positivstellensatz Lower Bounds -/

/-- **Theorem 1.3(a), part 1 (Simplex LICQ and explicit degree-3 Archimedean witness):**
    For every `n ≥ 2`, the standard simplex `Δ_n` satisfies LICQ at every point and its
    Putinar quadratic module `M(Δ_n)` is explicitly Archimedean at degree `3`:
    `n - ‖x‖_2^2 ∈ M_3(Δ_n)`. -/
theorem thm_1_3_a_archimedean (n : ℕ) (hn : 2 ≤ n) :
    SimplexLICQ n ∧
    InPutinarModule n 3 (MvPolynomial.C (n : ℝ) - ∑ i : Fin n, (MvPolynomial.X i) ^ 2) :=
  ProofComplexity.Proofs.Positivstellensatz.Simplex.thm_1_3_a_archimedean_proved n hn

/-- **Theorem 1.3(a), part 2 (`D_Kriv = D_Schm = D_Sten = 2`):**
    For every `n ≥ 2` and every `ε ≥ 0`, the polynomial `f_ε(x) = x_1 x_2 + ε` on `Δ_n`
    satisfies `D_Kriv(f_ε; Δ_n) = D_Schm(f_ε; Δ_n) = D_Sten(f_ε; Δ_n) = 2`. -/
theorem thm_1_3_a_upper_deg2 (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) :
    dKrivine n (simplexTestPoly n hn ε) = 2 ∧
    dSchmudgen n (simplexTestPoly n hn ε) = 2 ∧
    dStengle n (simplexTestPoly n hn ε) = 2 :=
  ProofComplexity.Proofs.Positivstellensatz.Simplex.thm_1_3_a_upper_deg2_proved n hn ε hε

/-- **Theorem 1.3(a), part 3 (`D_Put(x_1 x_2; Δ_n) = ∞`):**
    For every `n ≥ 2`, `x_1 x_2` admits no Putinar certificate of any finite degree on `Δ_n`. -/
theorem thm_1_3_a_putinar_eps0 (n : ℕ) (hn : 2 ≤ n) :
    dPutinar n (simplexTestPoly n hn 0) = ⊤ :=
  ProofComplexity.Proofs.Positivstellensatz.Simplex.thm_1_3_a_putinar_eps0_proved n hn

/-- **Theorem 1.3(a), part 4 (`D_Put(x_1 x_2 + ε; Δ_n) > 1 / (8 ε^{1/4})`):**
    For every `n ≥ 2` and every `ε ∈ (0, 1]`, unconditionally from Lean's standard axioms,
    every degree-`D` Putinar certificate for `x_1 x_2 + ε` on `Δ_n` satisfies
    `D > 1 / (8 ε^{1/4})`. -/
theorem thm_1_3_a_putinar_lower
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ D : ℕ, InPutinarModule n D (simplexTestPoly n hn ε) →
      1 / (8 * ε ^ ((1 : ℝ) / 4)) < (D : ℝ) :=
  ProofComplexity.Proofs.Positivstellensatz.Simplex.thm_1_3_a_putinar_lower_proved
    ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq.markovPolyIneq_proved
    ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq.bernsteinPolyIneq_proved
    ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq.chebyshevExtrap_proved
    n hn ε hε0 hε1

/-- **Lemma 4.1 (General Spectrahedral Degree-1 PSD Pullback):**
    Let `S` be a compact spectrahedron admitting an affine-linear readout `t : 𝒳 → [-1, 1]`
    with feasible endpoints `X^+, X^- ∈ 𝒳` attaining `t(X^±) = ±1`. Let `G` be a connected
    simple 3-regular `η`-edge-expander on even `n = |V| ≥ 4` vertices with `(η/3) n > 4`,
    `σ` an odd charge on `V`, `m ≥ 1`, `A_v ≻ 0` with `A_v ⪰ λ_0 I_m` (`λ_0 > 0`), and `ε > 0`.
    Then `F_A(X) := ∑_{v ∈ V} (1 - (-1)^{σ(v)} ∏_{e ∋ v} t(X_e)) A_v` satisfies:
    (1) `F_A(X) ⪰ 2 λ_0 I_m` for all `X ∈ 𝒳^E`;
    (2) no degree-`2R` `m × m` Matrix-Putinar certificate of `F_A ⪰ ε I_m` exists for
        `1 ≤ R < (η/6) n`;
    (3) no degree-`2R` `m × m` Full Matrix-Schmüdgen certificate of `F_A ⪰ ε I_m` exists for
        `1 ≤ R < (η/12) n`. -/
theorem lem_4_1_spectrahedral_pullback
    {I Q V : Type u} [Fintype I] [Fintype Q] [Fintype V]
    (S : Spectrahedron I Q) (hcomp : IsCompact S.feasible)
    (t : AffineReadout I)
    (ht : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1)
    (Xpos Xneg : I → ℝ) (hXpos : Xpos ∈ S.feasible) (hXneg : Xneg ∈ S.feasible)
    (htpos : t.eval Xpos = 1) (htneg : t.eval Xneg = -1)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (heven : Even (Fintype.card V)) (hn4 : 4 ≤ Fintype.card V)
    (η : ℝ) (hexp : IsEdgeExpander G η)
    (hηn : 4 < (η / 3) * (Fintype.card V : ℝ))
    (σ : V → Bool) (hσ : IsOddCharge σ)
    (m : ℕ) (hm : 1 ≤ m)
    (A : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0)
    (hA : ∀ v : V, (A v).PosDef ∧ (A v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    let F := tseitinMatrixPoly G t σ A
    (∀ X : EdgeType G → (I → ℝ), (∀ e, X e ∈ S.feasible) →
      (tseitinMatrixEval G t σ A X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
    (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
      ¬ HasMatrixPutinarCert S m R F ε) ∧
    (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
      ¬ HasFullMatrixSchmudgenCert S m R F ε) :=
  ProofComplexity.Proofs.Positivstellensatz.lem_4_1_spectrahedral_pullback_proved
    S hcomp t ht Xpos Xneg hXpos hXneg htpos htneg G hconn hreg heven hn4 η hexp hηn
    σ hσ m hm A lam0 hlam0 hA ε hε

/-- **Lemma 4.1 (Any compact spectrahedron with two distinct points admits a readout and linear bounds):**
    Every compact spectrahedron `S` containing two distinct feasible points `X₁ ≠ X₂ ∈ S.feasible`
    admits an affine-linear readout `t : 𝒳 → [-1, 1]` attaining `±1` at feasible endpoints
    `X⁺, X⁻ ∈ S.feasible`, and therefore inherits the full linear-degree Matrix-Putinar and
    Full Matrix-Schmüdgen lower bounds of Lemma 4.1 on `S^M`. -/
theorem lem_4_1_compact_two_points_readout
    {I Q : Type u} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (hcomp : IsCompact S.feasible)
    (X₁ X₂ : I → ℝ) (hX₁ : X₁ ∈ S.feasible) (hX₂ : X₂ ∈ S.feasible) (hne : X₁ ≠ X₂) :
    ∃ (t : AffineReadout I) (Xpos Xneg : I → ℝ),
      (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
      Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧
      t.eval Xpos = 1 ∧ t.eval Xneg = -1 ∧
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
        Even (Fintype.card V) → 4 ≤ Fintype.card V →
        ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
        ∀ (σ : V → Bool), IsOddCharge σ →
        ∀ (m : ℕ), 1 ≤ m →
        ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
        (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
        ∀ (ε : ℝ), 0 < ε →
          let F := tseitinMatrixPoly G t σ Av
          (∀ X : EdgeType G → (I → ℝ), (∀ e, X e ∈ S.feasible) →
            (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
            ¬ HasMatrixPutinarCert S m R F ε) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) :=
  ProofComplexity.Proofs.Supplement.lem_4_1_compact_two_points_readout_proved S hcomp X₁ X₂ hX₁ hX₂ hne

/-- **Theorem 1.3(b) — KYP passive-control spectrahedron instantiation:**
    For `d ≥ 2`, `r ≥ 1`, `α > 0`, and `A + A^⊤ ⪯ -2α I_d`, the KYP spectrahedron
    `𝒦_KYP(A, B)` is compact, its readout `t_KYP(P, C, D) = 2 D_{1,1} - 1` maps into `[-1, 1]`
    and attains `±1` at feasible endpoints, and the linear-degree Matrix-Putinar and Full
    Matrix-Schmüdgen lower bounds of Lemma 4.1 hold on `(𝒦_KYP(A, B))^M`. -/
theorem thm_1_3_b_kyp
    (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (α : ℝ) (hα : 0 < α)
    (hA : (-(A.transpose + A) - (2 * α) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    let S := kypSpectrahedron A B
    let t := kypReadout d r hr
    IsCompact S.feasible ∧
    (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
    (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      Even (Fintype.card V) → 4 ≤ Fintype.card V →
      ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
      (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
      ∀ (ε : ℝ), 0 < ε →
        let F := tseitinMatrixPoly G t σ Av
        (∀ X : EdgeType G → (KYPIdx d r → ℝ), (∀ e, X e ∈ S.feasible) →
          (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
          ¬ HasMatrixPutinarCert S m R F ε) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) :=
  ProofComplexity.Proofs.Positivstellensatz.thm_1_3_b_kyp_proved d r hd hr A B α hα hA

/-- **Theorem 1.3(b) — Discrete-time LQR algebraic Riccati spectrahedron instantiation:**
    For `d ≥ 2`, `r ≥ 1`, `‖A‖_2 < 1`, and `Q, R_0 ≻ 0`, the naturally compact Riccati
    spectrahedron `ℛ_Ric(A, B, Q, R_0)` admits an SPD Riccati fixed point `P_* ≻ 0` such that
    `t_Ric(P) = (2 / Tr(P_*)) Tr(P) - 1` maps into `[-1, 1]` and attains `±1` at feasible
    endpoints, and the linear-degree Matrix-Putinar and Full Matrix-Schmüdgen lower bounds of
    Lemma 4.1 hold on `(ℛ_Ric(A, B, Q, R_0))^M`. -/
theorem thm_1_3_b_riccati
    (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hA : HasOpTwoNormLtOne A) (hQ : Q.PosDef) (hR0 : R0.PosDef) :
    let S := riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian
    IsCompact S.feasible ∧
    ∃ Pstar : Matrix (Fin d) (Fin d) ℝ,
      IsRiccatiFixedPoint A B Q R0 Pstar ∧
      0 < Pstar.trace ∧
      let t := riccatiReadout Pstar
      (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
      (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
        Even (Fintype.card V) → 4 ≤ Fintype.card V →
        ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
        ∀ (σ : V → Bool), IsOddCharge σ →
        ∀ (m : ℕ), 1 ≤ m →
        ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
        (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
        ∀ (ε : ℝ), 0 < ε →
          let F := tseitinMatrixPoly G t σ Av
          (∀ X : EdgeType G → (SymIdx d → ℝ), (∀ e, X e ∈ S.feasible) →
            (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
            ¬ HasMatrixPutinarCert S m R F ε) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) :=
  ProofComplexity.Proofs.Positivstellensatz.thm_1_3_b_riccati_proved d r hd hr A B Q R0 hA hQ hR0

/-- **Theorem 1.3(b) — Fiedler algebraic-connectivity spectrahedron instantiation:**
    For `d ≥ 3` and `μ ∈ (0, d - 2]`, the Fiedler spectrahedron `ℱ_Fied,d(μ)` is compact,
    its readout `t_Fied(w) = 2 w_{1,2} - 1` maps into `[-1, 1]` and attains `±1` at feasible
    endpoints, and the linear-degree Matrix-Putinar and Full Matrix-Schmüdgen lower bounds of
    Lemma 4.1 hold on `(ℱ_Fied,d(μ))^M`. -/
theorem thm_1_3_b_fiedler
    (d : ℕ) (hd : 3 ≤ d) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ (d : ℝ) - 2) :
    let S := fiedlerSpectrahedron d μ
    let t := fiedlerReadout d hd
    IsCompact S.feasible ∧
    (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
    (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      Even (Fintype.card V) → 4 ≤ Fintype.card V →
      ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
      (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
      ∀ (ε : ℝ), 0 < ε →
        let F := tseitinMatrixPoly G t σ Av
        (∀ X : EdgeType G → (StrictUpperIdx d → ℝ), (∀ e, X e ∈ S.feasible) →
          (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
          ¬ HasMatrixPutinarCert S m R F ε) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) :=
  ProofComplexity.Proofs.Positivstellensatz.thm_1_3_b_fiedler_proved d hd μ hμ0 hμ1

/-! ### Theorem 1.2 & Lemmas 3.1–3.2 (Section 3): Memory Lower Bounds for Proofs with Strong Lines -/

/-- **Lemma 3.1(1) (Cylinder-norm properties and BNS `GIP_{r_0, K}` discrepancy bound):**
    For `r_0 = d + 1 ≥ 2` (`d ≥ 1`) and `K ≥ 1`, `ν_{r_0}^ℂ` is subadditive and
    submultiplicative, `E[(-1)^{GIP_{r_0, K}}] = (1 - 2^{-d})^K`, and for every
    `f : ({0, 1}^K)^{r_0} → ℂ`,
    `|E[f(y)(-1)^{GIP_{r_0, K}(y)}]| ≤ ν_{r_0}^ℂ(f) (1 - 2^{-d})^{K / 2^d} ≤ ν_{r_0}^ℂ(f) exp(-K / 4^d)`. -/
theorem lem_3_1_1_cylinder_gip (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) :
    (∀ f g : GIPInput (d + 1) K → ℂ, nuC (fun y => f y + g y) ≤ nuC f + nuC g) ∧
    (∀ f g : GIPInput (d + 1) K → ℂ, nuC (fun y => f y * g y) ≤ nuC f * nuC g) ∧
    unifExpGIP (fun y : GIPInput (d + 1) K => bitSignC (gip y)) =
      (((1 - (2 : ℝ)⁻¹ ^ d) ^ K : ℝ) : ℂ) ∧
    (∀ f : GIPInput (d + 1) K → ℂ,
      ‖unifExpGIP (fun y => f y * bitSignC (gip y))‖ ≤
        nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ∧
      nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ≤
        nuC f * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) :=
  ProofComplexity.Proofs.FregeSpace.lem_3_1_1_cylinder_gip_proved d K hd hK

/-- **Lemma 3.1(2) (Finite-group Peter–Weyl SVD cylinder-norm bound):**
    For `r_0 ≥ 2`, `K ≥ 1`, every finite group `G` with `d_max(G) ≤ D`, every tuple of
    functions `g_a : ({0, 1}^K)^{r_0 - 1} → G`, and every `S ⊆ G`,
    `ν_{r_0}^ℂ(1[g_1(y^{(-1)}) ⋯ g_{r_0}(y^{(-r_0)}) ∈ S]) ≤ √|S| · D^{r_0 - 1}`. -/
theorem lem_3_1_2_finite_group_svd
    (r0 K D : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K)
    (G : Type u) [Group G] [Fintype G] (hG : HasMaxIrrepDimLe G D)
    (g : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G)
    (S : Finset G) :
    nuC (fun y : GIPInput r0 K =>
      if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) ≤
      Real.sqrt (S.card : ℝ) * (D : ℝ) ^ (r0 - 1) :=
  ProofComplexity.Proofs.FregeSpace.lem_3_1_2_finite_group_svd_proved r0 K D hr0 hK G hG g S

/-- **Lemma 3.1(3) (Virtually-abelian cylinder-norm bound):**
    For `r_0 ≥ 2`, `K ≥ 1`, `D ≥ 1`, `τ ≥ 1`, every (finite or infinite) group `G` with a
    normal abelian subgroup `A ◁ G` of finite index `≤ D`, every `g_a`, and every finite
    `S ⊆ G` with `|S| ≤ τ`,
    `ν_{r_0}^ℂ(1[g_1 ⋯ g_{r_0} ∈ S]) ≤ min(τ, √(D τ)) D^{r_0 - 1} = Λ(D, τ, r_0)`. -/
theorem lem_3_1_3_virtually_abelian
    (r0 K D τ : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K) (hD : 1 ≤ D) (hτ : 1 ≤ τ)
    (G : Type u) [Group G] (hG : IsVirtuallyAbelianLe G D)
    (g : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G)
    (S : Finset G) (hS : S.card ≤ τ) :
    nuC (fun y : GIPInput r0 K =>
      if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) ≤
      lambdaParam D τ r0 :=
  ProofComplexity.Proofs.FregeSpace.lem_3_1_3_virtually_abelian_proved r0 K D τ hr0 hK hD hτ G hG g S hS

/-- **Lemma 3.1(4) (Boolean combinations and sign-cells of `𝒢_D` gates):**
    With `Λ := Λ(D, τ, r_0)`, every Boolean combination `E` of `S_grp` single-block gates
    from `𝒢_D` obeys `ν_{r_0}^ℂ(E) ≤ (2Λ + 1)^{S_grp}`, and every sign-cell of `d_grp`
    such gates obeys `ν_{r_0}^ℂ(1_ℛ) ≤ (Λ + 1)^{d_grp}`. -/
theorem lem_3_1_4_boolean_comb
    (r0 K D τ : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K) (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
    let Λ := lambdaParam D τ r0
    (∀ (gates : Finset (GIPInput r0 K → Bool)),
      (∀ g ∈ gates, InSingleBlockGrpClassD.{u} r0 K D τ g) →
      ∀ (E : GIPInput r0 K → Bool), FactorsThrough gates E →
        nuC (fun y => if E y then (1 : ℂ) else 0) ≤ (2 * Λ + 1) ^ gates.card) ∧
    (∀ (cells : List ((GIPInput r0 K → Bool) × Bool)),
      (∀ p ∈ cells, InSingleBlockGrpClassD.{u} r0 K D τ p.1) →
        nuC (signCellIndicator cells) ≤ (Λ + 1) ^ cells.length) :=
  ProofComplexity.Proofs.FregeSpace.lem_3_1_4_boolean_comb_proved.{u} r0 K D τ hr0 hK hD hτ

/-- **Theorem 1.2(a) (Non-abelian finite & infinite virtually-abelian group-product Frege):**
    For `r_0 = d + 1 ≥ 2`, `D ≥ 1`, `τ ≥ 1`, `Λ = min(τ, √(Dτ)) D^d`, and `K ≥ 2^d`:
    (1) Every full-erasure non-monotone semantic Frege refutation of `F ∘ GIP_{d+1, K}` over
        `⋃_{G ∈ 𝒢_D} GrpProd_{d+1}^{(τ)} / G` satisfies either `s_ax w_0 > D_AD` or
        `12 w_0 T_dl (2Λ + 1)^{S_grp} (1 - 2^{-d})^{K / 2^d} ≥ 1`.
    (2) Every arbitrary-size mixed-group decision-DAG refutation of `F ∘ GIP_{d+1, K}` has
        depth `d_grp ≥ K / (4^d ln(2(Λ + 1)))`.
    (3) On any connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ GIP_{d+1, K}` with
        `N = |E| ≥ 6` and `K = 4^{d+1} N`, setting `D_AD = ⌈2 η N / 9⌉ - 1`:
        (i) every `T_dl ≤ 2^N` refutation obeys `s_ax · 3 > D_AD` or
            `S_grp > 3N / log_2(2Λ + 1)`;
        (ii) every decision-DAG refutation has depth `≥ K / (4^d ln(2(Λ + 1)))`;
        (iii) syntactic `PC / 𝔽_2` refutes the lifted vertex-parity polynomials in degree
            `≤ d + 1`, line space `≤ 3`, and `≤ 4 K N^2 + 2 N` (`O_d(N^3)`) monomial occurrences. -/
theorem thm_1_2_a_group_frege
    (d D τ : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
    let Λ := lambdaParam D τ (d + 1)
    (∀ (N w0 D_AD K : ℕ), 1 ≤ w0 → w0 ≤ D_AD → 2 ^ d ≤ K →
      ∀ (F : CNF N), IsW0CNF w0 F → IsUnsatCNF F → HasAtseriasDalmauFamily F D_AD →
        (∀ pf : FregeSpaceRefutation (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (liftedCNFAxioms F) (GlobalGrpClassD.{u} N (d + 1) K D τ),
          D_AD < pf.peakAxSpace * w0 ∨
          (1 : ℝ) ≤ 12 * (w0 : ℝ) * (pf.downloadCount : ℝ) *
            (2 * Λ + 1) ^ pf.peakGateSpace *
            (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d)) ∧
        (∀ (depth : ℕ),
          DecisionDAGRefutation.{u} (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (liftedCNFAxioms F) (GlobalGrpClassD.{u} N (d + 1) K D τ) depth →
          (K : ℝ) / ((4 : ℝ) ^ d * Real.log (2 * (Λ + 1))) ≤ (depth : ℝ))) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      ∀ (η : ℝ), IsEdgeExpander G η →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (N : ℕ), 6 ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
        let K := 4 ^ (d + 1) * N
        let D_AD := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
        (∀ pf : FregeSpaceRefutation (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalGrpClassD.{u} N (d + 1) K D τ),
          pf.downloadCount ≤ 2 ^ N →
          D_AD < pf.peakAxSpace * 3 ∨
          (3 * (N : ℝ)) / Real.logb 2 (2 * Λ + 1) < (pf.peakGateSpace : ℝ)) ∧
        (∀ (depth : ℕ),
          DecisionDAGRefutation.{u} (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalGrpClassD.{u} N (d + 1) K D τ) depth →
          (K : ℝ) / ((4 : ℝ) ^ d * Real.log (2 * (Λ + 1))) ≤ (depth : ℝ)) ∧
        (∃ pf_pc : PCMod2SpaceRefutation (Set.range (tseitinGIPPoly G σ (d + 1) K)),
          pf_pc.deg ≤ d + 1 ∧ pf_pc.lineSpace ≤ 3 ∧
          pf_pc.monomialOccs ≤ 4 * K * N ^ 2 + 2 * N)) :=
  ProofComplexity.Proofs.FregeSpace.thm_1_2_a_group_frege_proved.{u} d D τ hd hD hτ

/-- **Theorem 1.2(a) (`D = 1` covers all degree-`≤ d` abelian polynomial-equality gates):**
    For `r_0 = d + 1 ≥ 2`, `N`, `K`, every finite or infinite abelian group `(A, +)`, every
    degree-`≤ d` multilinear polynomial `P` over `A`, and every target `c : A`, the equality
    gate `1[P(y) = c]` belongs to `GlobalGrpClassD N (d + 1) K 1 1`. -/
theorem thm_1_2_a_abelian_poly_gate (d N K : ℕ) (hd : 1 ≤ d)
    (A : Type u) [AddCommGroup A]
    (coeff : Finset (Fin N × Fin (d + 1) × Fin K) → A) (c : A) :
    let monomials := (Finset.univ : Finset (Fin N × Fin (d + 1) × Fin K)).powerset.filter
      (fun T => T.card ≤ d)
    let P : GlobalGIPInput N (d + 1) K → Bool := fun y =>
      decide ((∑ T ∈ monomials, if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) = c)
    P ∈ GlobalGrpClassD.{u} N (d + 1) K 1 1 :=
  ProofComplexity.Proofs.Supplement.thm_1_2_a_abelian_poly_gate_proved.{u} d N K hd A coeff c

/-- **Section 3 in-text (Vertex-parity lifted encoding total size):**
    On any 3-regular graph `G` with `N = |E|` edges, `3 |V| = 2 N` and the `|V|` algebraic
    lifted vertex-parity polynomials `tseitinGIPPoly G σ r0 K` have total monomial count
    at most `(3 K + 1) |V| ≤ 3 K N` (`O_d(N^2)` for `K = 4^{d+1} N`, and `O(N^2 (log N)^2)`
    for `K = ⌈C N (log_2 N)^2⌉`). -/
theorem sec_3_tseitin_vertex_parity_size
    {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (σ : V → Bool) (r0 K N : ℕ) (hK : 1 ≤ K) (eEquiv : EdgeType G ≃ Fin N) :
    3 * Fintype.card V = 2 * N ∧
    ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ (3 * K + 1) * Fintype.card V ∧
    ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ 3 * K * N :=
  ProofComplexity.Proofs.Supplement.sec_3_tseitin_vertex_parity_size_proved G hreg σ r0 K N hK eEquiv

/-- **Lemma 3.2(1) (Real halfspace reduction to Greater-Than and public-coin protocol):**
    For every `K ≥ 1`, every unbounded-real-weight halfspace `G(u, v) = 1[a^⊤ u + b^⊤ v ≥ θ]`,
    and every `δ' ∈ (0, 1)`, there is a public-coin two-party protocol exchanging at most
    `B_GT(K + 1, δ')` bits with error `≤ δ'` on every input `(u, v) ∈ {0, 1}^K × {0, 1}^K`. -/
theorem lem_3_2_1_ltf_gt_protocol (K : ℕ) (hK : 1 ≤ K)
    (G : (Fin K → Bool) → (Fin K → Bool) → Bool) (hG : IsSingleBlockHalfspace G)
    (δ' : ℝ) (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    HasPublicCoinProtocol G (bGT (K + 1) δ') δ' :=
  ProofComplexity.Proofs.FregeSpace.lem_3_2_1_ltf_gt_protocol_proved K hK G hG δ' hδ0 hδ1

/-- **Lemma 3.2(2) (Single-block discrepancy of `S_LTF` halfspaces and `S_lin` mod-`q` congruences):**
    For any `K ≥ 1`, `Q ≥ 2`, `ε_0 ∈ (0, 1)`, and any Boolean function `E` of `S_LTF` real
    halfspaces and `S_lin` linear congruences mod `q ≤ Q`, putting
    `B := B'_LTF + S_lin ⌈log_2 Q⌉`, we have
    `|E_{u,v}[E(u, v)(-1)^{IP_K(u, v)}]| ≤ (ε_0 / 2) 1[S_LTF ≥ 1] + 2^{B - K/2}`. -/
theorem lem_3_2_2_ltf_lin_discrepancy (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q)
    (G_LTF G_lin : Finset ((Fin K → Bool) → (Fin K → Bool) → Bool))
    (hLTF : ∀ g ∈ G_LTF, IsSingleBlockHalfspace g)
    (hlin : ∀ g ∈ G_lin, IsSingleBlockModCongruence Q g)
    (E : (Fin K → Bool) → (Fin K → Bool) → Bool)
    (hE : ∀ u₁ v₁ u₂ v₂,
      (∀ g ∈ G_LTF, g u₁ v₁ = g u₂ v₂) →
      (∀ g ∈ G_lin, g u₁ v₁ = g u₂ v₂) →
      E u₁ v₁ = E u₂ v₂)
    (ε₀ : ℝ) (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) :
    let S_LTF := G_LTF.card
    let S_lin := G_lin.card
    let B'_LTF : ℕ := if S_LTF = 0 then 0 else S_LTF * bGT (K + 1) (ε₀ / (2 * (S_LTF : ℝ)))
    let B : ℕ := B'_LTF + S_lin * Nat.clog 2 Q
    |unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v))| ≤
      (if 1 ≤ S_LTF then ε₀ / 2 else 0) + (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) :=
  ProofComplexity.Proofs.FregeSpace.lem_3_2_2_ltf_lin_discrepancy_proved
    K Q hK hQ G_LTF G_lin hLTF hlin E hE ε₀ hε0 hε1

/-- **Theorem 1.2(b) (Unbounded-real-weight halfspaces plus mixed-modulus congruences):**
    For every `K ≥ 1` and `Q ≥ 2`:
    (1) Every full-erasure non-monotone semantic Frege refutation of `F ∘ IP_K` over
        `LTF_{W=∞} ∪ ⋃_{q ≤ Q} lin_{ℤ_q}` satisfies either `s_ax w_0 > D_AD` or
        `2 B_LTF + 2 S_lin ⌈log_2 Q⌉ + 2 log_2(8 w_0 T_dl) > K`.
    (2) On any connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ IP_K` (`N = |E| ≥ 6`),
        the exact same closed-form trade-off holds with `w_0 = 3` and
        `D_AD = ⌈2 η N / 9⌉ - 1`, whereas syntactic `PC / 𝔽_2` refutes the lifted
        vertex-parity polynomials in degree `≤ 2` and line space `≤ 3`. -/
theorem thm_1_2_b_ltf_frege (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q) :
    (∀ (N w0 D_AD : ℕ), 1 ≤ w0 → w0 ≤ D_AD →
      ∀ (F : CNF N), IsW0CNF w0 F → IsUnsatCNF F → HasAtseriasDalmauFamily F D_AD →
      ∀ pf : TwoClassFregeSpaceRefutation
          (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
          (liftedCNFAxioms F) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
        let S_LTF := pf.peakGateSpace₁
        let S_lin := pf.peakGateSpace₂
        let T_dl := pf.downloadCount
        let B_LTF : ℕ := if S_LTF = 0 then 0 else
          S_LTF * bGT (K + 1) (1 / (8 * (w0 : ℝ) * (S_LTF : ℝ) * (T_dl : ℝ)))
        D_AD < pf.peakAxSpace * w0 ∨
        (K : ℝ) < 2 * (B_LTF : ℝ) + 2 * (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) +
          2 * Real.logb 2 (8 * (w0 : ℝ) * (T_dl : ℝ))) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      ∀ (η : ℝ), IsEdgeExpander G η →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (N : ℕ), 6 ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
        let D_AD := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
        (∀ pf : TwoClassFregeSpaceRefutation
            (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
          let S_LTF := pf.peakGateSpace₁
          let S_lin := pf.peakGateSpace₂
          let T_dl := pf.downloadCount
          let B_LTF : ℕ := if S_LTF = 0 then 0 else
            S_LTF * bGT (K + 1) (1 / (24 * (S_LTF : ℝ) * (T_dl : ℝ)))
          D_AD < pf.peakAxSpace * 3 ∨
          (K : ℝ) < 2 * (B_LTF : ℝ) + 2 * (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) +
            2 * Real.logb 2 (24 * (T_dl : ℝ))) ∧
        (∃ pf_pc : PCMod2SpaceRefutation (Set.range (tseitinGIPPoly G σ 2 K)),
          pf_pc.deg ≤ 2 ∧ pf_pc.lineSpace ≤ 3)) :=
  ProofComplexity.Proofs.FregeSpace.thm_1_2_b_ltf_frege_proved K Q hK hQ

/-- **Theorem 1.2(b), asymptotic specialization (`Q = N^b`, `K = ⌈C N (log_2 N)^2⌉`, `T_dl ≤ N^a`):**
    For all `a : ℕ`, `b ≥ 1`, `η > 0`, and `C > 0`, there exist `c > 0` and `N₀ ≥ 6` such that
    for every connected `3`-regular `η`-edge-expander `G` with `N ≥ N₀` edges, odd charge `σ`,
    `Q = N^b`, and `K = ⌈C N (log_2 N)^2⌉`, every polynomial-download (`T_dl ≤ N^a`) refutation
    of `Tseitin_2 ∘ IP_K` satisfies either `s_ax ≥ c N` or
    `S_LTF (log_2 N)^2 + S_lin log_2 N ≥ c N (log_2 N)^2` (in particular, `S_LTF ≥ (c/2) N`
    whenever `S_lin ≤ (c/2) N log_2 N`). -/
theorem thm_1_2_b_ltf_asymptotic
    (a b : ℕ) (hb : 1 ≤ b) (η C : ℝ) (hη : 0 < η) (hC : 0 < C) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 6 ≤ N₀ ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
        IsEdgeExpander G η →
        ∀ (σ : V → Bool), IsOddCharge σ →
        ∀ (N : ℕ), N₀ ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
          let Q := N ^ b
          let K := Nat.ceil (C * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2)
          ∀ pf : TwoClassFregeSpaceRefutation
              (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
              (tseitinParityAxiomSet G eEquiv σ) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
            (pf.downloadCount : ℝ) ≤ (N : ℝ) ^ a →
            c * (N : ℝ) ≤ (pf.peakAxSpace : ℝ) ∨
            (c * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤
                (pf.peakGateSpace₁ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 +
                (pf.peakGateSpace₂ : ℝ) * Real.logb 2 (N : ℝ) ∧
              ((pf.peakGateSpace₂ : ℝ) ≤ (c / 2) * (N : ℝ) * Real.logb 2 (N : ℝ) →
                (c / 2) * (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ))) :=
  ProofComplexity.Proofs.Supplement.thm_1_2_b_ltf_asymptotic_proved a b hb η C hη hC

/-!
## NOT stated
-/

end ProofComplexity.Paper
