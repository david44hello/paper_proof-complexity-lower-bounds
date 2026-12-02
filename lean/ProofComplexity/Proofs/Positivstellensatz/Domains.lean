/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Proofs.Positivstellensatz.SpectrahedralPullback
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Canonical Control and Spectral Spectrahedra (Theorem 1.3(b))

Proves the three canonical domain instantiations of Theorem 1.3(b) from Lean's standard
axioms (zero cited hypotheses):
1. `thm_1_3_b_kyp_proved`: Kalman–Yakubovich–Popov passive-control spectrahedron `𝒦_KYP(A, B)`.
2. `thm_1_3_b_riccati_proved`: Discrete-time LQR algebraic Riccati spectrahedron
   `ℛ_Ric(A, B, Q, R_0)` (natural compactness, monotone Riccati iteration to SPD fixed point `P_*`,
   maximality `0 ⪯ P ⪯ P_*`, and pullback).
3. `thm_1_3_b_fiedler_proved`: Fiedler algebraic-connectivity spectrahedron `ℱ_Fied,d(μ)`.
-/

open scoped Classical Matrix Topology

namespace ProofComplexity.Proofs.Positivstellensatz

open ProofComplexity.Positivstellensatz

/-! ### 1. General Spectrahedral Compactness, Matrix Basis, and Block Quadratic Form Helpers -/

lemma posSemidef_zero_real {n : ℕ} : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_zero fun _ => by simp

lemma posSemidef_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x => by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma posSemidef_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_real hM.1 c) fun x => by
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.dotProduct_mulVec_nonneg x)

lemma posSemidef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  have hH : (Matrix.diagonal d).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_nonneg fun i _ => by nlinarith [hd i, sq_nonneg (x i)]

/-- Quadratic form identity `x^⊤ (M^⊤ P M) x = (M x)^⊤ P (M x)` for real matrices. -/
lemma quad_conj_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ ((M.transpose * P * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set z := P *ᵥ (M *ᵥ x)
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Quadratic form identity `x^⊤ (M^⊤ M) x = (M x)^⊤ (M x)` for real matrices. -/
lemma quad_transpose_mul_self_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ ((M.transpose * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  have h := quad_conj_eq M 1 x
  simpa [Matrix.mul_one, Matrix.one_mulVec] using h

lemma posSemidef_conj_real {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) :
    (M.transpose * P * M).PosSemidef := by
  have hHerm : (M.transpose * P * M).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_mul M hP.1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  rw [quad_conj_eq]
  exact hP.dotProduct_mulVec_nonneg (M *ᵥ x)

lemma posSemidef_transpose_mul_self_real {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (M.transpose * M).PosSemidef := by
  have h := posSemidef_conj_real M (posSemidef_one_real (n := m))
  simpa [Matrix.mul_one] using h

lemma evalLMI_isHermitian {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (a : Q) (X : I → ℝ) :
    (S.evalLMI a X).IsHermitian := by
  unfold Spectrahedron.evalLMI
  refine (S.G0_symm a).add (isHermitian_finset_sum Finset.univ _ fun j _ => ?_)
  exact isHermitian_smul_real (S.Glin_symm a j) (X j)

/-- Every spectrahedron's feasible set is closed in `I → ℝ`. -/
lemma isClosed_feasible {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) : IsClosed S.feasible := by
  have heq : S.feasible =
      ⋂ a : Q, ⋂ x : Fin (S.k a) → ℝ,
        { X : I → ℝ | 0 ≤ star x ⬝ᵥ ((S.evalLMI a X) *ᵥ x) } := by
    ext X
    simp only [Spectrahedron.feasible, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h a x
      exact (h a).dotProduct_mulVec_nonneg x
    · intro h a
      exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (evalLMI_isHermitian S a X) (h a)
  rw [heq]
  refine isClosed_iInter fun a => isClosed_iInter fun x => ?_
  have hcont : Continuous (fun X : I → ℝ => star x ⬝ᵥ ((S.evalLMI a X) *ᵥ x)) := by
    have hform : (fun X : I → ℝ => star x ⬝ᵥ ((S.evalLMI a X) *ᵥ x)) =
        fun X => star x ⬝ᵥ ((S.G0 a) *ᵥ x) +
          ∑ j : I, X j * (star x ⬝ᵥ ((S.Glin a j) *ᵥ x)) := by
      funext X
      simp only [Spectrahedron.evalLMI, Matrix.add_mulVec, Matrix.sum_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [hform]
    refine continuous_const.add (continuous_finset_sum _ fun j _ => ?_)
    exact (continuous_apply j).mul continuous_const
  exact isClosed_le continuous_const hcont

/-- A coordinate-bounded spectrahedron in `I → ℝ` is compact. -/
lemma isCompact_feasible_of_bound {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (C : ℝ) (hC : ∀ X ∈ S.feasible, ∀ j : I, |X j| ≤ C) :
    IsCompact S.feasible := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_feasible S, ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : I → ℝ)]
  refine ⟨max C 0, fun X hX => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg (le_max_right C 0)]
  intro j
  exact le_trans (hC X hX j) (le_max_left C 0)

/-- Diagonal entries of a real PSD matrix are nonnegative. -/
lemma posSemidef_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ M i i := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- Off-diagonal entries of a real PSD matrix are bounded by the average of the two diagonals. -/
lemma posSemidef_abs_entry_le_avg_diag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i j : Fin n) : |M i j| ≤ (M i i + M j j) / 2 := by
  have hsym : M j i = M i j := by
    have := congr_fun (congr_fun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have h1 := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have eval_add :
      star (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
        (M *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
      M i i + M j j + 2 * M i j := by
    simp only [Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply,
      Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have eval_sub :
      star (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
        (M *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
      M i i + M j j - 2 * M i j := by
    simp only [Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec, Pi.sub_apply,
      Pi.single_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  rw [eval_add] at h1
  rw [eval_sub] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Quadratic form of a real PSD matrix is bounded by `Tr(M) * ‖x‖_2^2`. -/
lemma posSemidef_quad_le_trace_mul_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : Fin n → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) ≤ M.trace * (star x ⬝ᵥ x) := by
  rcases exists_symm_sqrt hM with ⟨S, hSsym, hSsq⟩
  have hlhs : star x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin n, (∑ j : Fin n, S i j * x j) ^ 2 := by
    have h1 : M = S.transpose * S := by rw [hSsym, hSsq]
    rw [h1, quad_transpose_mul_self_eq]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, sq]
  have htr_eq : M.trace = ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2 := by
    rw [← hSsq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji := congr_fun (congr_fun hSsym j) i
    rw [Matrix.transpose_apply] at hji
    rw [hji]
  have hxsq : star x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by
    simp only [dotProduct, Pi.star_apply, star_trivial, sq]
  rw [hlhs, htr_eq, hxsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => S i j) x

/-- Every real positive definite `n × n` matrix (`n ≥ 1`) has a strictly positive lower
    quadratic-form constant `c > 0`: `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)`. -/
lemma posDef_exists_lower_bound {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ (M *ᵥ x) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.inf' hne (fun i => hM.1.eigenvalues i)
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hM.eigenvalues_pos i
  have hc_le : ∀ i : Fin n, c ≤ hM.1.eigenvalues i := fun i =>
    Finset.inf'_le (fun j => hM.1.eigenvalues j) (Finset.mem_univ i)
  have hpsd : (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    let U := hM.1.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => hM.1.eigenvalues i - c)
    have hspec : M - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
        ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ).transpose * D * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
      have h1 : Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (fun _ : Fin n => c)) =
          c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        have hd : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hd, map_smul, map_one]
      have h2 : D = Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) -
            Matrix.diagonal (fun _ : Fin n => c) := by
        ext i j; simp [D, Matrix.diagonal_apply]; split_ifs <;> simp
      have h3 : M - c • (1 : Matrix (Fin n) (Fin n) ℝ) = Unitary.conjStarAlgAut ℝ _ U D := by
        rw [h2, map_sub, h1, ← hM.1.spectral_theorem]
      rw [h3]
      change (U : Matrix (Fin n) (Fin n) ℝ) * D * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ = _
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hspec]
    exact posSemidef_conj_real (U : Matrix (Fin n) (Fin n) ℝ)ᴴ
      (posSemidef_diagonal_real fun i => by linarith [hc_le i])
  refine ⟨c, hc_pos, fun x => ?_⟩
  have h := hpsd.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- Symmetric matrices with equal quadratic forms are equal. -/
lemma eq_of_isHermitian_quad_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x : Fin n → ℝ, star x ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ (B *ᵥ x)) :
    A = B := by
  have hsub : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ x : Fin n → ℝ, star x ⬝ᵥ ((A - B) *ᵥ x) = 0 := by
    intro x
    simp only [Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hpsd1 : (A - B).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsub (fun x => le_of_eq (h0 x).symm)
  have hpsd2 : (B - A).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) (fun x => by
      have := h0 x
      simp only [Matrix.sub_mulVec, dotProduct_sub] at this ⊢
      linarith)
  ext i j
  have hdi : (A - B) i i = 0 := by
    have h1 := posSemidef_diag_nonneg hpsd1 i
    have h2 := posSemidef_diag_nonneg hpsd2 i
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linarith
  have hdj : (A - B) j j = 0 := by
    have h1 := posSemidef_diag_nonneg hpsd1 j
    have h2 := posSemidef_diag_nonneg hpsd2 j
    simp only [Matrix.sub_apply] at h1 h2 ⊢
    linarith
  have habs := posSemidef_abs_entry_le_avg_diag hpsd1 i j
  rw [hdi, hdj] at habs
  have : |(A - B) i j| ≤ 0 := by linarith
  have hij : (A - B) i j = 0 := abs_nonpos_iff.mp this
  simp only [Matrix.sub_apply] at hij
  linarith

/-- Reconstruct a symmetric `d × d` matrix from upper-triangular coordinates `SymIdx d → ℝ`. -/
def symMatOfCoords {d : ℕ} (c : SymIdx d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ p : SymIdx d, c p • symBasisMat p

lemma symMatOfCoords_isHermitian {d : ℕ} (c : SymIdx d → ℝ) :
    (symMatOfCoords c).IsHermitian := by
  unfold symMatOfCoords
  exact isHermitian_finset_sum Finset.univ _ fun p _ =>
    isHermitian_smul_real (symBasisMat_isHermitian p) (c p)

lemma symMatOfCoords_apply_of_le {d : ℕ} (c : SymIdx d → ℝ) {i j : Fin d} (hij : i ≤ j) :
    symMatOfCoords c i j = c ⟨(i, j), hij⟩ := by
  unfold symMatOfCoords
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i, j), hij⟩]
  · simp [symBasisMat]
  · intro p _ hp
    simp only [Matrix.smul_apply, smul_eq_mul, symBasisMat, Matrix.of_apply]
    have hfalse : ¬ ((i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp (Subtype.ext rfl)
      · have heq : p.1.1 = p.1.2 := le_antisymm p.2 hij
        exact hp (Subtype.ext (Prod.ext heq heq.symm))
    simp [hfalse]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma symMatOfCoords_apply_of_gt {d : ℕ} (c : SymIdx d → ℝ) {i j : Fin d} (hji : j ≤ i) :
    symMatOfCoords c i j = c ⟨(j, i), hji⟩ := by
  have hsym := congr_fun (congr_fun (symMatOfCoords_isHermitian c) j) i
  rw [Matrix.conjTranspose_apply, star_trivial] at hsym
  rw [hsym, symMatOfCoords_apply_of_le c hji]

lemma symMatOfCoords_trace {d : ℕ} (c : SymIdx d → ℝ) :
    (symMatOfCoords c).trace = ∑ p : SymIdx d, if p.1.1 = p.1.2 then c p else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsum : (∑ p : SymIdx d, if p.1.1 = p.1.2 then c p else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : SymIdx d => p.1.1 = p.1.2), c p := by
    rw [Finset.sum_filter]
  rw [hsum]
  symm
  refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1.1 = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1.1 = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
    exact Subtype.ext (Prod.ext heq (by rw [← h1, ← h2, heq]))
  · intro i _
    refine ⟨⟨(i, i), le_rfl⟩, ?_, rfl⟩
    simp
  · intro p hp
    have h1 : p.1.1 = p.1.2 := (Finset.mem_filter.mp hp).2
    rw [symMatOfCoords_apply_of_le c le_rfl]
    congr 1
    exact Subtype.ext (Prod.ext rfl h1.symm)

/-- Extract `SymIdx d → ℝ` coordinates from a symmetric matrix `P`. -/
def symCoordsOfMat {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) : SymIdx d → ℝ :=
  fun p => P p.1.1 p.1.2

lemma symMatOfCoords_symCoordsOfMat {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) :
    symMatOfCoords (symCoordsOfMat P) = P := by
  ext i j
  by_cases hij : i ≤ j
  · rw [symMatOfCoords_apply_of_le _ hij, symCoordsOfMat]
  · have hji : j ≤ i := le_of_not_ge hij
    rw [symMatOfCoords_apply_of_gt _ hji, symCoordsOfMat]
    have hsym := congr_fun (congr_fun hP i) j
    simpa [Matrix.conjTranspose_apply] using hsym

/-- Reconstruct an `r × d` matrix from coordinates `Fin r × Fin d → ℝ`. -/
def rectMatOfCoords {r d : ℕ} (c : Fin r × Fin d → ℝ) : Matrix (Fin r) (Fin d) ℝ :=
  ∑ p : Fin r × Fin d, c p • rectBasisMat p

lemma rectMatOfCoords_apply {r d : ℕ} (c : Fin r × Fin d → ℝ) (i : Fin r) (j : Fin d) :
    rectMatOfCoords c i j = c (i, j) := by
  unfold rectMatOfCoords
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp [rectBasisMat]
  · intro p _ hp
    simp only [Matrix.smul_apply, smul_eq_mul, rectBasisMat, Matrix.of_apply]
    have hfalse : ¬ (i = p.1 ∧ j = p.2) := by
      rintro ⟨rfl, rfl⟩; exact hp rfl
    simp [hfalse]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Split a vector on `Fin (d + r)` into its top `Fin d` and bottom `Fin r` parts. -/
def splitTop {d r : ℕ} (x : Fin (d + r) → ℝ) : Fin d → ℝ :=
  fun i => x ⟨i.val, by omega⟩

def splitBot {d r : ℕ} (x : Fin (d + r) → ℝ) : Fin r → ℝ :=
  fun j => x ⟨d + j.val, by omega⟩

/-- Combine `u : Fin d → ℝ` and `v : Fin r → ℝ` into `Fin (d + r) → ℝ`. -/
def joinVec {d r : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) : Fin (d + r) → ℝ :=
  fun k => if h : k.val < d then u ⟨k.val, h⟩ else v ⟨k.val - d, by omega⟩

lemma splitTop_joinVec {d r : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) :
    splitTop (joinVec u v) = u := by
  funext i; simp [splitTop, joinVec, i.isLt]

lemma splitBot_joinVec {d r : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) :
    splitBot (joinVec u v) = v := by
  funext j
  have hnot : ¬ (d + j.val < d) := by omega
  simp [splitBot, joinVec, hnot]

/-- Exact quadratic form formula for `symBlockMat M11 M12 M22`. -/
lemma symBlockMat_quad {d r : ℕ}
    (M11 : Matrix (Fin d) (Fin d) ℝ)
    (M12 : Matrix (Fin d) (Fin r) ℝ)
    (M22 : Matrix (Fin r) (Fin r) ℝ)
    (x : Fin (d + r) → ℝ) :
    star x ⬝ᵥ ((symBlockMat M11 M12 M22) *ᵥ x) =
      star (splitTop x) ⬝ᵥ (M11 *ᵥ splitTop x) +
      2 * (star (splitTop x) ⬝ᵥ (M12 *ᵥ splitBot x)) +
      star (splitBot x) ⬝ᵥ (M22 *ᵥ splitBot x) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_add]
  have h1 : ∀ i : Fin d,
      (∑ j : Fin d, symBlockMat M11 M12 M22 (Fin.castAdd r i) (Fin.castAdd r j) *
          x (Fin.castAdd r j)) =
      ∑ j : Fin d, M11 i j * splitTop x j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [symBlockMat, splitTop, Fin.castAdd, Fin.castLE, i.isLt, j.isLt]
  have h2 : ∀ i : Fin d,
      (∑ j : Fin r, symBlockMat M11 M12 M22 (Fin.castAdd r i) (Fin.natAdd d j) *
          x (Fin.natAdd d j)) =
      ∑ j : Fin r, M12 i j * splitBot x j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ¬ (d + j.val < d) := by omega
    simp [symBlockMat, splitBot, Fin.castAdd, Fin.castLE, Fin.natAdd, i.isLt, hj]
  have h3 : ∀ i : Fin r,
      (∑ j : Fin d, symBlockMat M11 M12 M22 (Fin.natAdd d i) (Fin.castAdd r j) *
          x (Fin.castAdd r j)) =
      ∑ j : Fin d, M12 j i * splitTop x j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : ¬ (d + i.val < d) := by omega
    simp [symBlockMat, splitTop, Fin.castAdd, Fin.castLE, Fin.natAdd, hi, j.isLt]
  have h4 : ∀ i : Fin r,
      (∑ j : Fin r, symBlockMat M11 M12 M22 (Fin.natAdd d i) (Fin.natAdd d j) *
          x (Fin.natAdd d j)) =
      ∑ j : Fin r, M22 i j * splitBot x j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : ¬ (d + i.val < d) := by omega
    have hj : ¬ (d + j.val < d) := by omega
    simp [symBlockMat, splitBot, Fin.natAdd, hi, hj]
  simp_rw [h1, h2, h3, h4, mul_add, Finset.sum_add_distrib]
  have hcross :
      (∑ i : Fin r, x (Fin.natAdd d i) * ∑ j : Fin d, M12 j i * splitTop x j) =
      ∑ j : Fin d, splitTop x j * ∑ i : Fin r, M12 j i * splitBot x i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [splitBot, Fin.natAdd]
    ring
  have htop : ∀ i : Fin d, x (Fin.castAdd r i) = splitTop x i := fun _ => rfl
  have hbot : ∀ j : Fin r, x (Fin.natAdd d j) = splitBot x j := fun _ => rfl
  simp_rw [htop]
  rw [hcross]
  simp_rw [hbot]
  ring

lemma symBlockMat_posSemidef_iff {d r : ℕ}
    {M11 : Matrix (Fin d) (Fin d) ℝ} {M12 : Matrix (Fin d) (Fin r) ℝ}
    {M22 : Matrix (Fin r) (Fin r) ℝ}
    (h11 : M11.IsHermitian) (h22 : M22.IsHermitian) :
    (symBlockMat M11 M12 M22).PosSemidef ↔
      ∀ (u : Fin d → ℝ) (v : Fin r → ℝ),
        0 ≤ star u ⬝ᵥ (M11 *ᵥ u) + 2 * (star u ⬝ᵥ (M12 *ᵥ v)) + star v ⬝ᵥ (M22 *ᵥ v) := by
  constructor
  · intro h u v
    have hq := h.dotProduct_mulVec_nonneg (joinVec u v)
    rw [symBlockMat_quad, splitTop_joinVec, splitBot_joinVec] at hq
    exact hq
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symBlockMat_isHermitian h11 h22) fun x => ?_
    rw [symBlockMat_quad]
    exact h (splitTop x) (splitBot x)

/-! ### 2. Domain 1: KYP Passive-Control Spectrahedron (`thm_1_3_b_kyp_proved`) -/

private lemma kyp_evalLMI_eq {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (X : KYPIdx d r → ℝ) :
    let P := symMatOfCoords (fun p => X (Sum.inl p))
    let C := rectMatOfCoords (fun p => X (Sum.inr (Sum.inl p)))
    let D := symMatOfCoords (fun p => X (Sum.inr (Sum.inr p)))
    @Eq (Matrix (Fin d) (Fin d) ℝ) ((kypSpectrahedron A B).evalLMI (0 : Fin 4) X) P ∧
    @Eq (Matrix (Fin 1) (Fin 1) ℝ) ((kypSpectrahedron A B).evalLMI (1 : Fin 4) X)
      ((1 - P.trace) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    @Eq (Matrix (Fin r) (Fin r) ℝ) ((kypSpectrahedron A B).evalLMI (2 : Fin 4) X)
      ((1 : Matrix (Fin r) (Fin r) ℝ) - D) ∧
    @Eq (Matrix (Fin (d + r)) (Fin (d + r)) ℝ) ((kypSpectrahedron A B).evalLMI (3 : Fin 4) X)
      (symBlockMat (-(A.transpose * P + P * A)) (P * B - C.transpose) ((2 : ℝ) • D)) := by
  intro P C D
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ idx : KYPIdx d r, X idx • (match idx with
        | Sum.inl p => symBasisMat p
        | Sum.inr _ => 0) = P
    simp [Fintype.sum_sum_type, P, symMatOfCoords]
  · change (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      ∑ idx : KYPIdx d r, X idx • (match idx with
        | Sum.inl p => if p.1.1 = p.1.2 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
        | Sum.inr _ => 0) = (1 - P.trace) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp only [Fintype.sum_sum_type, smul_zero, Finset.sum_const_zero, add_zero,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one, P, symMatOfCoords_trace]
    have hneg :
        (∑ x : SymIdx d,
          X (Sum.inl x) * (if x.1.1 = x.1.2 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) 0 0) =
        -(∑ x : SymIdx d, if x.1.1 = x.1.2 then X (Sum.inl x) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hneg]
    ring
  · change (1 : Matrix (Fin r) (Fin r) ℝ) +
      ∑ idx : KYPIdx d r, X idx • (match idx with
        | Sum.inr (Sum.inr p) => -symBasisMat p
        | _ => 0) = (1 : Matrix (Fin r) (Fin r) ℝ) - D
    simp [Fintype.sum_sum_type, D, symMatOfCoords, sub_eq_add_neg, Finset.sum_neg_distrib]
  · change (0 : Matrix (Fin (d + r)) (Fin (d + r)) ℝ) +
      ∑ idx : KYPIdx d r, X idx • (match idx with
        | Sum.inl p => symBlockMat (-(A.transpose * symBasisMat p + symBasisMat p * A)) (symBasisMat p * B) 0
        | Sum.inr (Sum.inl p) => symBlockMat 0 (-(rectBasisMat p).transpose) 0
        | Sum.inr (Sum.inr p) => symBlockMat 0 0 ((2 : ℝ) • symBasisMat p)) =
      symBlockMat (-(A.transpose * P + P * A)) (P * B - C.transpose) ((2 : ℝ) • D)
    ext i j
    simp only [zero_add, Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    have hsymBlock_sum : ∀ {α : Type} [Fintype α]
        (M11 : α → Matrix (Fin d) (Fin d) ℝ)
        (M12 : α → Matrix (Fin d) (Fin r) ℝ)
        (M22 : α → Matrix (Fin r) (Fin r) ℝ)
        (w : α → ℝ),
        (∑ a : α, w a * symBlockMat (M11 a) (M12 a) (M22 a) i j) =
        symBlockMat (∑ a : α, w a • M11 a) (∑ a : α, w a • M12 a) (∑ a : α, w a • M22 a) i j := by
      intro α _ M11 M12 M22 w
      simp only [symBlockMat, Matrix.of_apply]
      split_ifs <;> simp [Matrix.sum_apply, smul_eq_mul]
    rw [hsymBlock_sum, hsymBlock_sum, hsymBlock_sum]
    have h11 : (∑ x : SymIdx d, X (Sum.inl x) • (-(A.transpose * symBasisMat x + symBasisMat x * A))) =
        -(A.transpose * P + P * A) := by
      simp only [P, symMatOfCoords, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_neg, smul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have h12a : (∑ x : SymIdx d, X (Sum.inl x) • (symBasisMat x * B)) = P * B := by
      simp only [P, symMatOfCoords, Matrix.sum_mul, Matrix.smul_mul]
    have h12b : (∑ x : Fin r × Fin d, X (Sum.inr (Sum.inl x)) • (-(rectBasisMat x).transpose)) =
        -C.transpose := by
      ext a b
      simp only [C, rectMatOfCoords, Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.transpose_apply, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h22 : (∑ x : SymIdx r, X (Sum.inr (Sum.inr x)) • ((2 : ℝ) • symBasisMat x)) = (2 : ℝ) • D := by
      dsimp only [D, symMatOfCoords]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
    rw [h11, h12a, h12b, h22]
    simp only [symBlockMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_zero,
      Finset.sum_const_zero, Matrix.zero_apply, Matrix.sub_apply, Matrix.neg_apply]
    split_ifs <;> ring

theorem thm_1_3_b_kyp_proved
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
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  intro S t
  have ht_eval : ∀ X : KYPIdx d r → ℝ,
      t.eval X = 2 * X (Sum.inr (Sum.inr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)) - 1 := by
    intro X
    unfold AffineReadout.eval t kypReadout
    simp only [Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single (⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩ : SymIdx r)]
    · simp; ring
    · intro p _ hp
      have hne : p.1 ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h => hp (Subtype.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfeas_bounds : ∀ X ∈ S.feasible,
      (∀ p : SymIdx d, |X (Sum.inl p)| ≤ 1) ∧
      (∀ p : SymIdx r, |X (Sum.inr (Sum.inr p))| ≤ 1) ∧
      (0 ≤ X (Sum.inr (Sum.inr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)) ∧
       X (Sum.inr (Sum.inr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)) ≤ 1) ∧
      (∀ p : Fin r × Fin d, |X (Sum.inr (Sum.inl p))| ≤
        (∑ k : Fin d, |B k p.1|) + (∑ k : Fin d, |A k p.2|) + 1) := by
    intro X hX
    let P := symMatOfCoords (fun p => X (Sum.inl p))
    let C := rectMatOfCoords (fun p => X (Sum.inr (Sum.inl p)))
    let D := symMatOfCoords (fun p => X (Sum.inr (Sum.inr p)))
    have hlmi := kyp_evalLMI_eq A B X
    have hP : P.PosSemidef := by
      have h0 : ((kypSpectrahedron A B).evalLMI (0 : Fin 4) X : Matrix (Fin d) (Fin d) ℝ).PosSemidef :=
        hX (0 : Fin 4)
      rwa [hlmi.1] at h0
    have htr_psd : ((1 - P.trace) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
      have h1 : ((kypSpectrahedron A B).evalLMI (1 : Fin 4) X : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
        hX (1 : Fin 4)
      rwa [hlmi.2.1] at h1
    have htr : P.trace ≤ 1 := by
      have h0 := posSemidef_diag_nonneg htr_psd 0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
      linarith
    have hID : ((1 : Matrix (Fin r) (Fin r) ℝ) - D).PosSemidef := by
      have h2 : ((kypSpectrahedron A B).evalLMI (2 : Fin 4) X : Matrix (Fin r) (Fin r) ℝ).PosSemidef :=
        hX (2 : Fin 4)
      rwa [hlmi.2.2.1] at h2
    have hG : (symBlockMat (-(A.transpose * P + P * A)) (P * B - C.transpose) ((2 : ℝ) • D)).PosSemidef := by
      have h3 : ((kypSpectrahedron A B).evalLMI (3 : Fin 4) X :
          Matrix (Fin (d + r)) (Fin (d + r)) ℝ).PosSemidef := hX (3 : Fin 4)
      rwa [hlmi.2.2.2] at h3
    have h11 : (-(A.transpose * P + P * A)).IsHermitian := by
      have hPsym : P.transpose = P := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, Matrix.add_apply]
      have h1 := congr_fun (congr_fun (Matrix.transpose_mul A.transpose P) i) j
      have h2 := congr_fun (congr_fun (Matrix.transpose_mul P A) i) j
      simp only [Matrix.transpose_apply, Matrix.transpose_transpose, hPsym] at h1 h2
      linarith
    have h22 : ((2 : ℝ) • D).IsHermitian := isHermitian_smul_real (symMatOfCoords_isHermitian _) 2
    have hG_quad := (symBlockMat_posSemidef_iff h11 h22).mp hG
    have hP_diag : ∀ i : Fin d, 0 ≤ P i i ∧ P i i ≤ 1 := by
      intro i
      refine ⟨posSemidef_diag_nonneg hP i, ?_⟩
      have hle : P i i ≤ P.trace :=
        Finset.single_le_sum (f := fun k : Fin d => P k k)
          (fun k _ => posSemidef_diag_nonneg hP k) (Finset.mem_univ i)
      linarith
    have hP_entry : ∀ i j : Fin d, |P i j| ≤ 1 := by
      intro i j
      have habs := posSemidef_abs_entry_le_avg_diag hP i j
      linarith [(hP_diag i).2, (hP_diag j).2]
    have hP_coord : ∀ p : SymIdx d, |X (Sum.inl p)| ≤ 1 := by
      intro p
      have hpeq : P p.1.1 p.1.2 = X (Sum.inl p) := symMatOfCoords_apply_of_le _ p.2
      rw [← hpeq]
      exact hP_entry p.1.1 p.1.2
    have hD : D.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symMatOfCoords_isHermitian _) fun v => ?_
      have hv := hG_quad 0 v
      simp only [Pi.star_apply, star_zero, Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct,
        mul_zero, add_zero, zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hv
      linarith
    have hD_diag : ∀ j : Fin r, 0 ≤ D j j ∧ D j j ≤ 1 := by
      intro j
      have h1 := posSemidef_diag_nonneg hD j
      have h2 := posSemidef_diag_nonneg hID j
      simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte] at h2
      exact ⟨h1, by linarith⟩
    have hD_coord : ∀ p : SymIdx r, |X (Sum.inr (Sum.inr p))| ≤ 1 := by
      intro p
      have hdeq : D p.1.1 p.1.2 = X (Sum.inr (Sum.inr p)) := symMatOfCoords_apply_of_le _ p.2
      rw [← hdeq]
      have habs := posSemidef_abs_entry_le_avg_diag hD p.1.1 p.1.2
      linarith [(hD_diag p.1.1).2, (hD_diag p.1.2).2]
    have hC_coord : ∀ p : Fin r × Fin d, |X (Sum.inr (Sum.inl p))| ≤
        (∑ k : Fin d, |B k p.1|) + (∑ k : Fin d, |A k p.2|) + 1 := by
      intro ⟨j, i⟩
      have hqp := hG_quad (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
      have hqm := hG_quad (Pi.single i (1 : ℝ)) (-(Pi.single j (1 : ℝ)))
      have heval_11 :
          star (Pi.single i (1 : ℝ)) ⬝ᵥ ((-(A.transpose * P + P * A)) *ᵥ Pi.single i (1 : ℝ)) =
          (-(A.transpose * P + P * A)) i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have heval_12 :
          star (Pi.single i (1 : ℝ)) ⬝ᵥ ((P * B - C.transpose) *ᵥ Pi.single j (1 : ℝ)) =
          (P * B - C.transpose) i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have heval_22 :
          star (Pi.single j (1 : ℝ)) ⬝ᵥ (((2 : ℝ) • D) *ᵥ Pi.single j (1 : ℝ)) = 2 * D j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [heval_11, heval_12, heval_22] at hqp
      have hqm' :
          0 ≤ (-(A.transpose * P + P * A)) i i - 2 * (P * B - C.transpose) i j + 2 * D j j := by
        have h1 : star (-(Pi.single j (1 : ℝ))) ⬝ᵥ (((2 : ℝ) • D) *ᵥ (-(Pi.single j (1 : ℝ)))) =
            2 * D j j := by
          simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, heval_22]
        have h2 : star (Pi.single i (1 : ℝ)) ⬝ᵥ ((P * B - C.transpose) *ᵥ (-(Pi.single j (1 : ℝ)))) =
            -(P * B - C.transpose) i j := by
          simp [Matrix.mulVec_neg, dotProduct_neg, heval_12]
        rw [heval_11, h2, h1] at hqm
        linarith
      have habs_diff : |(P * B - C.transpose) i j| ≤
          (-(A.transpose * P + P * A)) i i / 2 + D j j := by
        rw [abs_le]
        constructor <;> linarith
      have hdiag_bnd : (-(A.transpose * P + P * A)) i i / 2 ≤ ∑ k : Fin d, |A k i| := by
        have hPsym : ∀ k : Fin d, P i k = P k i := fun k => by
          have := congr_fun (congr_fun hP.1 k) i
          simpa [Matrix.conjTranspose_apply] using this
        have heq : (-(A.transpose * P + P * A)) i i / 2 = -∑ k : Fin d, A k i * P k i := by
          simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
          have hsame : (∑ k : Fin d, P i k * A k i) = ∑ k : Fin d, A k i * P k i := by
            refine Finset.sum_congr rfl fun k _ => by rw [hPsym k, mul_comm]
          rw [hsame]
          ring
        rw [heq]
        calc -∑ k : Fin d, A k i * P k i
            ≤ |∑ k : Fin d, A k i * P k i| := neg_le_abs _
          _ ≤ ∑ k : Fin d, |A k i * P k i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin d, |A k i| := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              calc |A k i| * |P k i| ≤ |A k i| * 1 :=
                    mul_le_mul_of_nonneg_left (hP_entry k i) (abs_nonneg _)
                _ = |A k i| := mul_one _
      have hPB_bnd : |(P * B) i j| ≤ ∑ k : Fin d, |B k j| := by
        rw [Matrix.mul_apply]
        calc |∑ k : Fin d, P i k * B k j|
            ≤ ∑ k : Fin d, |P i k * B k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin d, |B k j| := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              calc |P i k| * |B k j| ≤ 1 * |B k j| :=
                    mul_le_mul_of_nonneg_right (hP_entry i k) (abs_nonneg _)
                _ = |B k j| := one_mul _
      have hCeq : X (Sum.inr (Sum.inl (j, i))) = C j i :=
        (rectMatOfCoords_apply (fun p => X (Sum.inr (Sum.inl p))) j i).symm
      rw [hCeq]
      have htri : |C j i| ≤ |(P * B) i j| + |(P * B - C.transpose) i j| := by
        have h1 : C j i = (P * B) i j - (P * B - C.transpose) i j := by
          simp [Matrix.sub_apply, Matrix.transpose_apply]
        rw [h1]
        exact abs_sub _ _
      linarith [(hD_diag j).2]
    refine ⟨hP_coord, hD_coord, ?_, hC_coord⟩
    have hD00 : D ⟨0, by omega⟩ ⟨0, by omega⟩ =
        X (Sum.inr (Sum.inr ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)) :=
      symMatOfCoords_apply_of_le (fun p => X (Sum.inr (Sum.inr p))) le_rfl
    rw [← hD00]
    exact hD_diag ⟨0, by omega⟩
  have hcomp : IsCompact S.feasible := by
    let C0 : ℝ := 1 + (∑ j : Fin r, ∑ k : Fin d, |B k j|) + (∑ i : Fin d, ∑ k : Fin d, |A k i|)
    refine isCompact_feasible_of_bound S C0 fun X hX idx => ?_
    rcases hfeas_bounds X hX with ⟨hP, hD, _, hC⟩
    have hnnB : 0 ≤ ∑ j : Fin r, ∑ k : Fin d, |B k j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnA : 0 ≤ ∑ i : Fin d, ∑ k : Fin d, |A k i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases idx with p | p | p
    · exact le_trans (hP p) (by linarith)
    · have hB1 : (∑ k : Fin d, |B k p.1|) ≤ ∑ j : Fin r, ∑ k : Fin d, |B k j| :=
        Finset.single_le_sum (f := fun j => ∑ k : Fin d, |B k j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p.1)
      have hA1 : (∑ k : Fin d, |A k p.2|) ≤ ∑ i : Fin d, ∑ k : Fin d, |A k i| :=
        Finset.single_le_sum (f := fun i => ∑ k : Fin d, |A k i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p.2)
      linarith [hC p]
    · exact le_trans (hD p) (by linarith)
  have ht_range : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1 := by
    intro X hX
    have hD00 := (hfeas_bounds X hX).2.2.1
    rw [ht_eval]
    constructor <;> linarith
  let Xpos : KYPIdx d r → ℝ := fun idx => match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr p) => symCoordsOfMat (1 : Matrix (Fin r) (Fin r) ℝ) p
  let Xneg : KYPIdx d r → ℝ := fun idx => match idx with
    | Sum.inl p => symCoordsOfMat (((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) p
    | Sum.inr (Sum.inl p) => (1 / (d : ℝ)) * B p.2 p.1
    | Sum.inr (Sum.inr _) => 0
  have hXpos_feas : Xpos ∈ S.feasible := by
    have hP0 : symMatOfCoords (fun p => Xpos (Sum.inl p)) = 0 := by
      simp [Xpos, symMatOfCoords]
    have hC0 : rectMatOfCoords (fun p => Xpos (Sum.inr (Sum.inl p))) = 0 := by
      simp [Xpos, rectMatOfCoords]
    have hD1 : symMatOfCoords (fun p => Xpos (Sum.inr (Sum.inr p))) = 1 :=
      symMatOfCoords_symCoordsOfMat Matrix.isHermitian_one
    have hlmi := kyp_evalLMI_eq A B Xpos
    intro a
    fin_cases a
    · change ((kypSpectrahedron A B).evalLMI (0 : Fin 4) Xpos : Matrix (Fin d) (Fin d) ℝ).PosSemidef
      rw [hlmi.1, hP0]; exact posSemidef_zero_real
    · change ((kypSpectrahedron A B).evalLMI (1 : Fin 4) Xpos : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef
      rw [hlmi.2.1, hP0]; simp; exact posSemidef_one_real
    · change ((kypSpectrahedron A B).evalLMI (2 : Fin 4) Xpos : Matrix (Fin r) (Fin r) ℝ).PosSemidef
      rw [hlmi.2.2.1, hD1, sub_self]; exact posSemidef_zero_real
    · change @Matrix.PosSemidef (Fin (d + r)) ℝ _ _ _
          ((kypSpectrahedron A B).evalLMI (3 : Fin 4) Xpos)
      rw [hlmi.2.2.2, hP0, hC0, hD1]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, neg_zero, Matrix.transpose_zero,
        sub_zero]
      rw [symBlockMat_posSemidef_iff Matrix.isHermitian_zero
        (isHermitian_smul_real Matrix.isHermitian_one 2)]
      intro u v
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      refine mul_nonneg (by norm_num) ?_
      simp only [dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hXneg_feas : Xneg ∈ S.feasible := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hP1 : symMatOfCoords (fun p => Xneg (Sum.inl p)) =
        (1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      symMatOfCoords_symCoordsOfMat (isHermitian_smul_real Matrix.isHermitian_one _)
    have hC1 : rectMatOfCoords (fun p => Xneg (Sum.inr (Sum.inl p))) =
        (1 / (d : ℝ)) • B.transpose := by
      ext j i
      simp [rectMatOfCoords_apply, Xneg, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hD0 : symMatOfCoords (fun p => Xneg (Sum.inr (Sum.inr p))) = 0 := by
      simp [Xneg, symMatOfCoords]
    have hlmi := kyp_evalLMI_eq A B Xneg
    intro a
    fin_cases a
    · change ((kypSpectrahedron A B).evalLMI (0 : Fin 4) Xneg : Matrix (Fin d) (Fin d) ℝ).PosSemidef
      rw [hlmi.1, hP1]
      exact posSemidef_smul_real posSemidef_one_real (by positivity)
    · change ((kypSpectrahedron A B).evalLMI (1 : Fin 4) Xneg : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef
      rw [hlmi.2.1, hP1]
      have htr : ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace = 1 := by
        simp [Matrix.trace, Matrix.one_apply, div_eq_mul_inv, ne_of_gt hd_pos]
      rw [htr, sub_self, zero_smul]
      exact posSemidef_zero_real
    · change ((kypSpectrahedron A B).evalLMI (2 : Fin 4) Xneg : Matrix (Fin r) (Fin r) ℝ).PosSemidef
      rw [hlmi.2.2.1, hD0, sub_zero]
      exact posSemidef_one_real
    · change @Matrix.PosSemidef (Fin (d + r)) ℝ _ _ _
          ((kypSpectrahedron A B).evalLMI (3 : Fin 4) Xneg)
      rw [hlmi.2.2.2, hP1, hC1, hD0]
      have h12 : ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) * B -
          ((1 / (d : ℝ)) • B.transpose).transpose = 0 := by
        simp [Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul]
      have h11 : -(A.transpose * ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) * A) =
          (1 / (d : ℝ)) • (-(A.transpose + A)) := by
        simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_neg, smul_add]
      have hA_psd : (-(A.transpose + A)).PosSemidef := by
        have h2a : ((2 * α) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
          posSemidef_smul_real posSemidef_one_real (by linarith)
        have hsum := hA.add h2a
        simpa [sub_add_cancel] using hsum
      rw [h12, h11, smul_zero]
      rw [symBlockMat_posSemidef_iff (isHermitian_smul_real hA_psd.1 _) Matrix.isHermitian_zero]
      intro u v
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      exact (posSemidef_smul_real hA_psd (by positivity)).dotProduct_mulVec_nonneg u
  have htpos : t.eval Xpos = 1 := by
    rw [ht_eval]
    simp [Xpos, symCoordsOfMat, Matrix.one_apply]
    ring
  have htneg : t.eval Xneg = -1 := by
    rw [ht_eval]
    simp [Xneg]
  refine ⟨hcomp, ht_range, ⟨Xpos, Xneg, hXpos_feas, hXneg_feas, htpos, htneg⟩, ?_⟩
  intro V _ G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε
  exact lem_4_1_spectrahedral_pullback_proved S hcomp t ht_range Xpos Xneg hXpos_feas hXneg_feas
    htpos htneg G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε

/-! ### 3. Domain 3: Fiedler Algebraic-Connectivity Spectrahedron (`thm_1_3_b_fiedler_proved`) -/

private lemma fiedler_evalLMI_eq (d : ℕ) (μ : ℝ) (w : StrictUpperIdx d → ℝ) :
    (∀ e : StrictUpperIdx d,
      @Eq (Matrix (Fin 1) (Fin 1) ℝ) ((fiedlerSpectrahedron d μ).evalLMI (Sum.inl e) w)
        (w e • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
    (∀ e : StrictUpperIdx d,
      @Eq (Matrix (Fin 1) (Fin 1) ℝ) ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inl e)) w)
        ((1 - w e) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
    @Eq (Matrix (Fin d) (Fin d) ℝ) ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inr ())) w)
      (Matrix.of (fun _ _ => μ / (d : ℝ)) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ∑ e : StrictUpperIdx d, w e • edgeLaplacianMat e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    change (0 : Matrix (Fin 1) (Fin 1) ℝ) +
      ∑ e' : StrictUpperIdx d, w e' • (if e' = e then (1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) =
      w e • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [zero_add, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro e
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      ∑ e' : StrictUpperIdx d, w e' • (if e' = e then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0) =
      (1 - w e) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [Finset.sum_eq_single e]
    · rw [if_pos rfl, sub_smul, one_smul, smul_neg, sub_eq_add_neg]
    · intro e' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rfl

private lemma edgeLaplacianMat_quad {d : ℕ} (e : StrictUpperIdx d) (x : Fin d → ℝ) :
    star x ⬝ᵥ (edgeLaplacianMat e *ᵥ x) = (x e.1.1 - x e.1.2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, edgeLaplacianMat,
    Matrix.of_apply]
  have hinner : ∀ a : Fin d,
      (∑ b : Fin d,
        ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0)) *
        ((if b = e.1.1 then (1 : ℝ) else 0) - (if b = e.1.2 then 1 else 0)) * x b) =
      ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0)) *
        (x e.1.1 - x e.1.2) := by
    intro a
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  have houter :
      (∑ a : Fin d, x a *
        (((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0)) *
          (x e.1.1 - x e.1.2))) =
      (∑ a : Fin d, x a *
        ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0))) *
        (x e.1.1 - x e.1.2) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [houter]
  have h1 : (∑ a : Fin d, x a *
      ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0))) =
      x e.1.1 - x e.1.2 := by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, sq]

private lemma sum_edgeLaplacian_all_ones {d : ℕ} (x : Fin d → ℝ) :
    (∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2) =
      (d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2 := by
  have hdouble :
      2 * (∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (x i - x j) ^ 2 := by
    have hsplit :
        (∑ i : Fin d, ∑ j : Fin d, (x i - x j) ^ 2) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (x p.1 - x p.2) ^ 2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1), (x p.1 - x p.2) ^ 2) := by
      rw [← Fintype.sum_prod_type']
      have hpart :
          (∑ p : Fin d × Fin d, (x p.1 - x p.2) ^ 2) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (x p.1 - x p.2) ^ 2) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => ¬ p.1 < p.2), (x p.1 - x p.2) ^ 2) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hpart]
      congr 1
      symm
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact not_lt.mpr (le_of_lt hp)
      · intro p hp hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp hnot
        have heq : p.1 = p.2 := le_antisymm hnot hp
        simp [heq]
    have hbij1 :
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (x p.1 - x p.2) ^ 2) =
        ∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2 := by
      refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
      · intro e _; exact ⟨e.1, by simp [e.2], Subtype.ext rfl⟩
      · intro _ _; rfl
    have hbij2 :
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1), (x p.1 - x p.2) ^ 2) =
        ∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2 := by
      refine Finset.sum_bij (fun p hp => ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        have h' := congrArg Subtype.val h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro e _
        exact ⟨(e.1.2, e.1.1), by simp [e.2], Subtype.ext rfl⟩
      · intro p _; ring
    rw [hsplit, hbij1, hbij2]
    ring
  have hexpand :
      (∑ i : Fin d, ∑ j : Fin d, (x i - x j) ^ 2) =
      2 * ((d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2) := by
    have h1 : ∀ i : Fin d,
        (∑ j : Fin d, (x i - x j) ^ 2) =
        (d : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin d, x j) + ∑ j : Fin d, (x j) ^ 2 := by
      intro i
      have : (∑ j : Fin d, (x i - x j) ^ 2) =
          ∑ j : Fin d, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcross : (∑ i : Fin d, 2 * x i * ∑ j : Fin d, x j) = 2 * (∑ i : Fin d, x i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring
    rw [hcross]
    ring
  linarith

theorem thm_1_3_b_fiedler_proved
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
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  intro S t
  let e01 : StrictUpperIdx d := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  have ht_eval : ∀ w : StrictUpperIdx d → ℝ, t.eval w = 2 * w e01 - 1 := by
    intro w
    unfold AffineReadout.eval t fiedlerReadout
    rw [Finset.sum_eq_single e01]
    · simp [e01]; ring
    · intro e _ hne
      have hne' : e.1 ≠ (⟨0, by omega⟩, ⟨1, by omega⟩) := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hfeas_unit : ∀ w ∈ S.feasible, ∀ e : StrictUpperIdx d, 0 ≤ w e ∧ w e ≤ 1 := by
    intro w hw e
    have h1 := posSemidef_diag_nonneg ((fiedler_evalLMI_eq d μ w).1 e ▸ hw (Sum.inl e)) 0
    have h2 := posSemidef_diag_nonneg ((fiedler_evalLMI_eq d μ w).2.1 e ▸ hw (Sum.inr (Sum.inl e))) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h1 h2
    exact ⟨h1, by linarith⟩
  have hcomp : IsCompact S.feasible := by
    refine isCompact_feasible_of_bound S 1 fun w hw e => ?_
    rcases hfeas_unit w hw e with ⟨h0, h1⟩
    rw [abs_le]
    exact ⟨by linarith, h1⟩
  have ht_range : ∀ w ∈ S.feasible, -1 ≤ t.eval w ∧ t.eval w ≤ 1 := by
    intro w hw
    rcases hfeas_unit w hw e01 with ⟨h0, h1⟩
    rw [ht_eval]
    constructor <;> linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let wpos : StrictUpperIdx d → ℝ := fun _ => 1
  let wneg : StrictUpperIdx d → ℝ := fun e => if e = e01 then 0 else 1
  have hquad_base : ∀ (w : StrictUpperIdx d → ℝ) (x : Fin d → ℝ),
      star x ⬝ᵥ
        ((Matrix.of (fun _ _ => μ / (d : ℝ)) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ∑ e : StrictUpperIdx d, w e • edgeLaplacianMat e) *ᵥ x) =
        (μ / (d : ℝ)) * (∑ i : Fin d, x i) ^ 2 - μ * (∑ i : Fin d, (x i) ^ 2) +
          ∑ e : StrictUpperIdx d, w e * (x e.1.1 - x e.1.2) ^ 2 := by
    intro w x
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_sum,
      smul_eq_mul, edgeLaplacianMat_quad]
    have hJ : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin d => μ / (d : ℝ)) *ᵥ x) =
        (μ / (d : ℝ)) * (∑ i : Fin d, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
        ← Finset.mul_sum]
      have h1 : (∑ i : Fin d, x i * (μ / (d : ℝ) * ∑ j : Fin d, x j)) =
          (∑ i : Fin d, x i) * (μ / (d : ℝ) * ∑ j : Fin d, x j) := (Finset.sum_mul _ _ _).symm
      rw [h1, sq]
      ring
    have hI : star x ⬝ᵥ x = ∑ i : Fin d, (x i) ^ 2 := by
      simp only [dotProduct, Pi.star_apply, star_trivial, sq]
    rw [hJ, hI]
  have hwpos_feas : wpos ∈ S.feasible := by
    intro a
    rcases a with e | e | u
    · change @Matrix.PosSemidef (Fin 1) ℝ _ _ _ ((fiedlerSpectrahedron d μ).evalLMI (Sum.inl e) wpos)
      rw [(fiedler_evalLMI_eq d μ wpos).1 e]; simp [wpos]; exact posSemidef_one_real
    · change @Matrix.PosSemidef (Fin 1) ℝ _ _ _
          ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inl e)) wpos)
      rw [(fiedler_evalLMI_eq d μ wpos).2.1 e]; simp [wpos]; exact posSemidef_zero_real
    · cases u
      change @Matrix.PosSemidef (Fin d) ℝ _ _ _
          ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inr ())) wpos)
      have hHerm : (Matrix.of (fun _ _ => μ / (d : ℝ)) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ∑ e : StrictUpperIdx d, wpos e • edgeLaplacianMat e).IsHermitian :=
        (fiedler_evalLMI_eq d μ wpos).2.2 ▸ evalLMI_isHermitian S (Sum.inr (Sum.inr ())) wpos
      rw [(fiedler_evalLMI_eq d μ wpos).2.2]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
      rw [hquad_base]
      simp only [wpos, one_mul, sum_edgeLaplacian_all_ones]
      have hcs : (∑ i : Fin d, x i) ^ 2 ≤ (d : ℝ) * (∑ i : Fin d, (x i) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) x
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h
        exact h
      have hfact :
          (μ / (d : ℝ)) * (∑ i : Fin d, x i) ^ 2 - μ * (∑ i : Fin d, (x i) ^ 2) +
            ((d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2) =
          (1 - μ / (d : ℝ)) * ((d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2) := by
        field_simp [ne_of_gt hd_pos]; ring
      rw [hfact]
      refine mul_nonneg ?_ (by linarith)
      have hμlt : μ / (d : ℝ) ≤ 1 := by
        rw [div_le_one hd_pos]; linarith
      linarith
  have hwneg_feas : wneg ∈ S.feasible := by
    intro a
    rcases a with e | e | u
    · change @Matrix.PosSemidef (Fin 1) ℝ _ _ _ ((fiedlerSpectrahedron d μ).evalLMI (Sum.inl e) wneg)
      rw [(fiedler_evalLMI_eq d μ wneg).1 e]
      by_cases h : e = e01
      · simp [wneg, h]; exact posSemidef_zero_real
      · simp [wneg, h]; exact posSemidef_one_real
    · change @Matrix.PosSemidef (Fin 1) ℝ _ _ _
          ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inl e)) wneg)
      rw [(fiedler_evalLMI_eq d μ wneg).2.1 e]
      by_cases h : e = e01
      · simp [wneg, h]; exact posSemidef_one_real
      · simp [wneg, h]; exact posSemidef_zero_real
    · cases u
      change @Matrix.PosSemidef (Fin d) ℝ _ _ _
          ((fiedlerSpectrahedron d μ).evalLMI (Sum.inr (Sum.inr ())) wneg)
      have hHerm : (Matrix.of (fun _ _ => μ / (d : ℝ)) - μ • (1 : Matrix (Fin d) (Fin d) ℝ) +
            ∑ e : StrictUpperIdx d, wneg e • edgeLaplacianMat e).IsHermitian :=
        (fiedler_evalLMI_eq d μ wneg).2.2 ▸ evalLMI_isHermitian S (Sum.inr (Sum.inr ())) wneg
      rw [(fiedler_evalLMI_eq d μ wneg).2.2]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
      rw [hquad_base]
      have hsum_wneg :
          (∑ e : StrictUpperIdx d, wneg e * (x e.1.1 - x e.1.2) ^ 2) =
          (∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2) -
            (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 := by
        have h1 : (∑ e : StrictUpperIdx d, (x e.1.1 - x e.1.2) ^ 2) =
            (x e01.1.1 - x e01.1.2) ^ 2 +
              ∑ e ∈ Finset.univ.erase e01, (x e.1.1 - x e.1.2) ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ e01)).symm
        have h2 : (∑ e : StrictUpperIdx d, wneg e * (x e.1.1 - x e.1.2) ^ 2) =
            0 + ∑ e ∈ Finset.univ.erase e01, (x e.1.1 - x e.1.2) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e01)]
          congr 1
          · simp [wneg]
          · refine Finset.sum_congr rfl fun e he => ?_
            simp [wneg, Finset.ne_of_mem_erase he]
        linarith
      rw [hsum_wneg, sum_edgeLaplacian_all_ones]
      let c : ℝ := (∑ i : Fin d, x i) / (d : ℝ)
      let y : Fin d → ℝ := fun i => x i - c
      have hysq : (d : ℝ) * (∑ i : Fin d, (y i) ^ 2) =
          (d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2 := by
        have h1 : (∑ i : Fin d, (y i) ^ 2) =
            (∑ i : Fin d, (x i) ^ 2) - 2 * c * (∑ i : Fin d, x i) + (d : ℝ) * c ^ 2 := by
          have : (∑ i : Fin d, (y i) ^ 2) = ∑ i : Fin d, ((x i) ^ 2 - 2 * c * x i + c ^ 2) :=
            Finset.sum_congr rfl fun i _ => by simp only [y]; ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1]
        dsimp only [c]
        field_simp [ne_of_gt hd_pos]
        ring
      have hquad_y :
          (μ / (d : ℝ)) * (∑ i : Fin d, x i) ^ 2 - μ * (∑ i : Fin d, (x i) ^ 2) +
            ((d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2) -
            (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 =
          ((d : ℝ) - μ) * (∑ i : Fin d, (y i) ^ 2) -
            (y ⟨0, by omega⟩ - y ⟨1, by omega⟩) ^ 2 := by
        have hdiff : x ⟨0, by omega⟩ - x ⟨1, by omega⟩ = y ⟨0, by omega⟩ - y ⟨1, by omega⟩ := by
          simp only [y]; ring
        rw [hdiff]
        have hmul : (d : ℝ) * ((μ / (d : ℝ)) * (∑ i : Fin d, x i) ^ 2 -
              μ * (∑ i : Fin d, (x i) ^ 2) +
              ((d : ℝ) * (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, x i) ^ 2)) =
            (d : ℝ) * (((d : ℝ) - μ) * (∑ i : Fin d, (y i) ^ 2)) := by
          have hmul2 : (d : ℝ) * (((d : ℝ) - μ) * (∑ i : Fin d, (y i) ^ 2)) =
              ((d : ℝ) - μ) * ((d : ℝ) * (∑ i : Fin d, (y i) ^ 2)) := by ring
          rw [hmul2, hysq]
          field_simp [ne_of_gt hd_pos]
          ring
        have hcancel := mul_left_cancel₀ (ne_of_gt hd_pos) hmul
        linarith
      rw [← add_sub_assoc, hquad_y]
      have h01_le : (y ⟨0, by omega⟩) ^ 2 + (y ⟨1, by omega⟩) ^ 2 ≤ ∑ i : Fin d, (y i) ^ 2 := by
        have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (y i))
        rw [Finset.sum_pair hne] at hsum
        exact hsum
      have h2_le : 2 ≤ (d : ℝ) - μ := by linarith
      have hsum_nn : 0 ≤ ∑ i : Fin d, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
      nlinarith [sq_nonneg (y ⟨0, by omega⟩ + y ⟨1, by omega⟩)]
  have htpos : t.eval wpos = 1 := by rw [ht_eval]; simp [wpos]; ring
  have htneg : t.eval wneg = -1 := by rw [ht_eval]; simp [wneg]
  refine ⟨hcomp, ht_range, ⟨wpos, wneg, hwpos_feas, hwneg_feas, htpos, htneg⟩, ?_⟩
  intro V _ G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε
  exact lem_4_1_spectrahedral_pullback_proved S hcomp t ht_range wpos wneg hwpos_feas hwneg_feas
    htpos htneg G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε

/-! ### 4. Domain 2: Discrete-Time LQR Algebraic Riccati Spectrahedron (`thm_1_3_b_riccati_proved`) -/

private lemma riccati_evalLMI_eq {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Q.IsHermitian) (hR0 : R0.IsHermitian)
    (X : SymIdx d → ℝ) :
    let P := symMatOfCoords X
    @Eq (Matrix (Fin d) (Fin d) ℝ)
      ((riccatiSpectrahedron A B Q R0 hQ hR0).evalLMI (0 : Fin 2) X) P ∧
    @Eq (Matrix (Fin (d + r)) (Fin (d + r)) ℝ)
      ((riccatiSpectrahedron A B Q R0 hQ hR0).evalLMI (1 : Fin 2) X)
      (symBlockMat (A.transpose * P * A - P + Q) (A.transpose * P * B) (R0 + B.transpose * P * B)) := by
  intro P
  refine ⟨?_, ?_⟩
  · change (0 : Matrix (Fin d) (Fin d) ℝ) + ∑ p : SymIdx d, X p • symBasisMat p = P
    simp [P, symMatOfCoords]
  · change symBlockMat Q 0 R0 +
      ∑ p : SymIdx d, X p • symBlockMat (A.transpose * symBasisMat p * A - symBasisMat p)
        (A.transpose * symBasisMat p * B) (B.transpose * symBasisMat p * B) =
      symBlockMat (A.transpose * P * A - P + Q) (A.transpose * P * B) (R0 + B.transpose * P * B)
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsymBlock_sum : ∀
        (M11 : SymIdx d → Matrix (Fin d) (Fin d) ℝ)
        (M12 : SymIdx d → Matrix (Fin d) (Fin r) ℝ)
        (M22 : SymIdx d → Matrix (Fin r) (Fin r) ℝ),
        (∑ p : SymIdx d, X p * symBlockMat (M11 p) (M12 p) (M22 p) i j) =
        symBlockMat (∑ p : SymIdx d, X p • M11 p) (∑ p : SymIdx d, X p • M12 p)
          (∑ p : SymIdx d, X p • M22 p) i j := by
      intro M11 M12 M22
      simp only [symBlockMat, Matrix.of_apply]
      split_ifs <;> simp [Matrix.sum_apply, smul_eq_mul]
    rw [hsymBlock_sum]
    have h11 : (∑ p : SymIdx d, X p • (A.transpose * symBasisMat p * A - symBasisMat p)) =
        A.transpose * P * A - P := by
      simp only [P, symMatOfCoords, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib]
    have h12 : (∑ p : SymIdx d, X p • (A.transpose * symBasisMat p * B)) =
        A.transpose * P * B := by
      simp only [P, symMatOfCoords, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h22 : (∑ p : SymIdx d, X p • (B.transpose * symBasisMat p * B)) =
        B.transpose * P * B := by
      simp only [P, symMatOfCoords, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h11, h12, h22]
    simp only [symBlockMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
    split_ifs <;> ring

/-- Discrete-time algebraic Riccati operator
    `ℛ(P) = Q + A^⊤ P A - A^⊤ P B (R_0 + B^⊤ P B)^{-1} B^⊤ P A`. -/
private noncomputable def ricOp {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Q + A.transpose * P * A -
    A.transpose * P * B * (R0 + B.transpose * P * B)⁻¹ * B.transpose * P * A

/-- Riccati iterate sequence `P_0 = 0`, `P_{k+1} = ℛ(P_k)`. -/
private noncomputable def ricSeq {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | k + 1 => ricOp A B Q R0 (ricSeq A B Q R0 k)

/-- Optimal feedback gain `K_P = -(R_0 + B^⊤ P B)^{-1} B^⊤ P A`. -/
private noncomputable def ricGain {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (R0 : Matrix (Fin r) (Fin r) ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin r) (Fin d) ℝ :=
  -((R0 + B.transpose * P * B)⁻¹ * B.transpose * P * A)

/-- For `P ⪰ 0` and `R0 ≻ 0`, `M = R0 + B^⊤ P B` is positive definite, hence invertible with
    symmetric inverse. -/
private lemma ricM_posDef_inv {d r : ℕ}
    (B : Matrix (Fin d) (Fin r) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (hR0 : R0.PosDef)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) :
    let M := R0 + B.transpose * P * B
    M.PosDef ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (M⁻¹).transpose = M⁻¹ := by
  intro M
  have hBtPB : (B.transpose * P * B).PosSemidef := posSemidef_conj_real B hP
  have hM_pd : M.PosDef := hR0.add_posSemidef hBtPB
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hmul1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hmul2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hMsym : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_pd.1
  have hinv_sym : (M⁻¹).transpose = M⁻¹ := by
    calc (M⁻¹).transpose
        = (M⁻¹).transpose * 1 := (Matrix.mul_one _).symm
      _ = (M⁻¹).transpose * (M * M⁻¹) := by rw [hmul1]
      _ = ((M⁻¹).transpose * M.transpose) * M⁻¹ := by rw [hMsym, Matrix.mul_assoc]
      _ = (M * M⁻¹).transpose * M⁻¹ := by rw [Matrix.transpose_mul]
      _ = 1 * M⁻¹ := by rw [hmul1, Matrix.transpose_one]
      _ = M⁻¹ := Matrix.one_mul _
  exact ⟨hM_pd, hmul1, hmul2, hinv_sym⟩

/-- Exact variational completing-the-square identity for the Riccati operator:
    `Q + K^⊤ R0 K + (A + B K)^⊤ P (A + B K) - ℛ(P) = (K - K_P)^⊤ (R0 + B^⊤ P B) (K - K_P)`. -/
private lemma ricOp_variational_identity {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (hR0 : R0.PosDef)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (K : Matrix (Fin r) (Fin d) ℝ) :
    Q + K.transpose * R0 * K + (A + B * K).transpose * P * (A + B * K) -
      ricOp A B Q R0 P =
    (K - ricGain A B R0 P).transpose * (R0 + B.transpose * P * B) *
      (K - ricGain A B R0 P) := by
  let M := R0 + B.transpose * P * B
  let Kp := ricGain A B R0 P
  have ⟨hM_pd, hMinv, _, _⟩ := ricM_posDef_inv B R0 hR0 hP
  have hPsym : P.transpose = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP.1
  have hMsym : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM_pd.1
  have hMKp : M * Kp = -(B.transpose * P * A) := by
    dsimp only [Kp, ricGain]
    rw [Matrix.mul_neg]
    congr 1
    calc M * (M⁻¹ * B.transpose * P * A)
        = (M * M⁻¹) * (B.transpose * P * A) := by simp [Matrix.mul_assoc]
      _ = B.transpose * P * A := by rw [hMinv, Matrix.one_mul]
  have hKpTM : Kp.transpose * M = -(A.transpose * P * B) := by
    calc Kp.transpose * M
        = Kp.transpose * M.transpose := by rw [hMsym]
      _ = (M * Kp).transpose := (Matrix.transpose_mul M Kp).symm
      _ = (-(B.transpose * P * A)).transpose := by rw [hMKp]
      _ = -(A.transpose * P * B) := by
          simp [Matrix.transpose_neg, Matrix.transpose_mul, hPsym, Matrix.mul_assoc]
  have hKpTMKp : Kp.transpose * M * Kp = A.transpose * P * B * M⁻¹ * B.transpose * P * A := by
    rw [hKpTM]
    dsimp only [Kp, ricGain, M]
    simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hLHS :
      Q + K.transpose * R0 * K + (A + B * K).transpose * P * (A + B * K) - ricOp A B Q R0 P =
      K.transpose * M * K + K.transpose * (B.transpose * P * A) +
        (A.transpose * P * B) * K + A.transpose * P * B * M⁻¹ * B.transpose * P * A := by
    dsimp only [ricOp, M]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  have hRHS :
      (K - Kp).transpose * M * (K - Kp) =
      K.transpose * M * K - K.transpose * (M * Kp) - (Kp.transpose * M) * K +
        (Kp.transpose * M) * Kp := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  change _ = (K - Kp).transpose * M * (K - Kp)
  rw [hLHS, hRHS, hKpTMKp, hMKp, hKpTM]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]

/-- Consequence 1: `ℛ(P)` is symmetric and `ℛ(P) ⪰ Q ≻ 0` whenever `P ⪰ 0`. -/
private lemma ricOp_isHermitian_and_ge_Q {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Q.PosDef) (hR0 : R0.PosDef)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef) :
    (ricOp A B Q R0 P).IsHermitian ∧ (ricOp A B Q R0 P - Q).PosSemidef ∧
      (ricOp A B Q R0 P).PosSemidef := by
  let Kp := ricGain A B R0 P
  have hid := ricOp_variational_identity A B Q R0 hR0 hP Kp
  rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_eq_zero] at hid
  have hK1 : (Kp.transpose * R0 * Kp).PosSemidef := posSemidef_conj_real Kp hR0.posSemidef
  have hK2 : ((A + B * Kp).transpose * P * (A + B * Kp)).PosSemidef :=
    posSemidef_conj_real (A + B * Kp) hP
  have hdiff : ricOp A B Q R0 P - Q =
      Kp.transpose * R0 * Kp + (A + B * Kp).transpose * P * (A + B * Kp) := by
    rw [← hid]; abel
  have hdiff_psd : (ricOp A B Q R0 P - Q).PosSemidef := hdiff ▸ hK1.add hK2
  have hric_psd : (ricOp A B Q R0 P).PosSemidef := by
    have := hdiff_psd.add hQ.posSemidef
    simpa [sub_add_cancel] using this
  exact ⟨hric_psd.1, hdiff_psd, hric_psd⟩

/-- Consequence 2: variational upper bound for any gain `K`. -/
private lemma ricOp_le_gain {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (hR0 : R0.PosDef)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (K : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (ricOp A B Q R0 P *ᵥ x) ≤
      star x ⬝ᵥ ((Q + K.transpose * R0 * K + (A + B * K).transpose * P * (A + B * K)) *ᵥ x) := by
  have hid := ricOp_variational_identity A B Q R0 hR0 hP K
  have hM := (ricM_posDef_inv B R0 hR0 hP).1.posSemidef
  have hnn := hM.dotProduct_mulVec_nonneg ((K - ricGain A B R0 P) *ᵥ x)
  have heq := quad_conj_eq (K - ricGain A B R0 P) (R0 + B.transpose * P * B) x
  rw [← hid] at heq
  simp only [Matrix.sub_mulVec, dotProduct_sub] at heq hnn
  linarith

/-- Consequence 3: monotonicity of `ℛ` on the PSD cone. -/
private lemma ricOp_mono {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (hR0 : R0.PosDef)
    {P₁ P₂ : Matrix (Fin d) (Fin d) ℝ} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    (hle : ∀ x : Fin d → ℝ, star x ⬝ᵥ (P₁ *ᵥ x) ≤ star x ⬝ᵥ (P₂ *ᵥ x))
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (ricOp A B Q R0 P₁ *ᵥ x) ≤ star x ⬝ᵥ (ricOp A B Q R0 P₂ *ᵥ x) := by
  let K2 := ricGain A B R0 P₂
  have h2eq := ricOp_variational_identity A B Q R0 hR0 hP₂ K2
  rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_eq_zero] at h2eq
  have h1 := ricOp_le_gain A B Q R0 hR0 hP₁ K2 x
  have hle' := hle ((A + B * K2) *ᵥ x)
  rw [← h2eq]
  simp only [Matrix.add_mulVec, dotProduct_add, quad_conj_eq] at h1 hle' ⊢
  linarith

/-- Iterated contraction bound: if `‖A x‖_2^2 ≤ σ^2 ‖x‖_2^2`, then
    `‖(A^k) x‖_2^2 ≤ σ^(2k) ‖x‖_2^2`. -/
private lemma opTwoNorm_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    (hA : ∀ x : Fin d → ℝ, ∑ i : Fin d, (A.mulVec x i) ^ 2 ≤ σ ^ 2 * ∑ i : Fin d, (x i) ^ 2)
    (k : ℕ) (x : Fin d → ℝ) :
    star ((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x) ≤ (σ ^ 2) ^ k * (star x ⬝ᵥ x) := by
  have hsq : ∀ y : Fin d → ℝ, star y ⬝ᵥ y = ∑ i : Fin d, (y i) ^ 2 := fun y => by
    simp [dotProduct, Pi.star_apply, star_trivial, sq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    have h1 : star (A *ᵥ ((A ^ k) *ᵥ x)) ⬝ᵥ (A *ᵥ ((A ^ k) *ᵥ x)) ≤
        σ ^ 2 * (star ((A ^ k) *ᵥ x) ⬝ᵥ ((A ^ k) *ᵥ x)) := by
      rw [hsq, hsq]
      exact hA ((A ^ k) *ᵥ x)
    exact le_trans h1 (mul_le_mul_of_nonneg_left ih (sq_nonneg σ))

/-- Upper bound for any `P ⪰ 0` obeying `x^⊤ P x ≤ x^⊤ Q x + (A x)^⊤ P (A x)`. -/
private lemma lyapunov_upper_bound {d : ℕ} {A Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hA : ∀ x : Fin d → ℝ, ∑ i : Fin d, (A.mulVec x i) ^ 2 ≤ σ ^ 2 * ∑ i : Fin d, (x i) ^ 2)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosSemidef)
    (hstep : ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (P *ᵥ x) ≤ star x ⬝ᵥ (Q *ᵥ x) + star (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)))
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (P *ᵥ x) ≤ (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) := by
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - σ ^ 2 := by linarith
  have htele : ∀ n : ℕ,
      star x ⬝ᵥ (P *ᵥ x) ≤
        (∑ j ∈ Finset.range n, star ((A ^ j) *ᵥ x) ⬝ᵥ (Q *ᵥ ((A ^ j) *ᵥ x))) +
        star ((A ^ n) *ᵥ x) ⬝ᵥ (P *ᵥ ((A ^ n) *ᵥ x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, pow_succ', ← Matrix.mulVec_mulVec]
      have hs := hstep ((A ^ n) *ᵥ x)
      linarith
  have hQtr_nn : 0 ≤ Q.trace := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hQ i
  have hPtr_nn : 0 ≤ P.trace := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hP i
  have hiter : ∀ k : ℕ,
      star x ⬝ᵥ (P *ᵥ x) ≤
        (∑ j ∈ Finset.range k, Q.trace * (σ ^ 2) ^ j * (star x ⬝ᵥ x)) +
        P.trace * (σ ^ 2) ^ k * (star x ⬝ᵥ x) := by
    intro k
    have ht := htele k
    have hsum_le :
        (∑ j ∈ Finset.range k, star ((A ^ j) *ᵥ x) ⬝ᵥ (Q *ᵥ ((A ^ j) *ᵥ x))) ≤
        ∑ j ∈ Finset.range k, Q.trace * (σ ^ 2) ^ j * (star x ⬝ᵥ x) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 := posSemidef_quad_le_trace_mul_sq hQ ((A ^ j) *ᵥ x)
      have h2 := opTwoNorm_pow hA j x
      have h3 := mul_le_mul_of_nonneg_left h2 hQtr_nn
      rw [← mul_assoc] at h3
      exact le_trans h1 h3
    have hrem_le :
        star ((A ^ k) *ᵥ x) ⬝ᵥ (P *ᵥ ((A ^ k) *ᵥ x)) ≤
        P.trace * (σ ^ 2) ^ k * (star x ⬝ᵥ x) := by
      have h1 := posSemidef_quad_le_trace_mul_sq hP ((A ^ k) *ᵥ x)
      have h2 := opTwoNorm_pow hA k x
      have h3 := mul_le_mul_of_nonneg_left h2 hPtr_nn
      rw [← mul_assoc] at h3
      exact le_trans h1 h3
    linarith
  have hbound : ∀ k : ℕ,
      star x ⬝ᵥ (P *ᵥ x) ≤
        (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) +
        P.trace * (σ ^ 2) ^ k * (star x ⬝ᵥ x) := by
    intro k
    have hk := hiter k
    have hgeom : (∑ j ∈ Finset.range k, (σ ^ 2) ^ j) ≤ 1 / (1 - σ ^ 2) := by
      rw [geom_sum_eq (ne_of_lt hσ2)]
      have hnn : 0 ≤ (σ ^ 2) ^ k := pow_nonneg (sq_nonneg σ) k
      have : ((σ ^ 2) ^ k - 1) / (σ ^ 2 - 1) = (1 - (σ ^ 2) ^ k) / (1 - σ ^ 2) := by
        field_simp [ne_of_gt h1m, (by linarith : σ ^ 2 - 1 ≠ 0)]; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1m)
    have hx_nn : 0 ≤ star x ⬝ᵥ x := by
      simp only [dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hsum_rew :
        (∑ j ∈ Finset.range k, Q.trace * (σ ^ 2) ^ j * (star x ⬝ᵥ x)) =
        Q.trace * (star x ⬝ᵥ x) * (∑ j ∈ Finset.range k, (σ ^ 2) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_rew] at hk
    have hle1 : Q.trace * (star x ⬝ᵥ x) * (∑ j ∈ Finset.range k, (σ ^ 2) ^ j) ≤
        Q.trace * (star x ⬝ᵥ x) * (1 / (1 - σ ^ 2)) :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg hQtr_nn hx_nn)
    have hrew : Q.trace * (star x ⬝ᵥ x) * (1 / (1 - σ ^ 2)) =
        (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) := by ring
    linarith
  have htend : Filter.Tendsto
      (fun k : ℕ => (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) +
        P.trace * (σ ^ 2) ^ k * (star x ⬝ᵥ x))
      Filter.atTop
      (𝓝 ((Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) + 0)) := by
    refine Filter.Tendsto.const_add _ ?_
    have hpow : Filter.Tendsto (fun k : ℕ => (σ ^ 2) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg σ) hσ2
    have h1 := (hpow.const_mul P.trace).mul_const (star x ⬝ᵥ x)
    simpa using h1
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hbound)

/-- Helper 1 for Theorem 1.3(b) Riccati: natural compactness of `ℛ_Ric(A, B, Q, R_0)`. -/
private lemma riccati_compact {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hA : HasOpTwoNormLtOne A) (hQ : Q.PosDef) (hR0 : R0.PosDef) :
    IsCompact (riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).feasible := by
  rcases hA with ⟨σ, hσ0, hσ1, hA_norm⟩
  let S := riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian
  let C := Q.trace / (1 - σ ^ 2)
  refine isCompact_feasible_of_bound S C fun X hX p => ?_
  let P := symMatOfCoords X
  have hlmi := riccati_evalLMI_eq A B Q R0 hQ.isHermitian hR0.isHermitian X
  have hP : P.PosSemidef := by
    have h0 : ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (0 : Fin 2) X :
        Matrix (Fin d) (Fin d) ℝ).PosSemidef := hX (0 : Fin 2)
    rwa [hlmi.1] at h0
  have hG : (symBlockMat (A.transpose * P * A - P + Q) (A.transpose * P * B)
      (R0 + B.transpose * P * B)).PosSemidef := by
    have h1 : ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (1 : Fin 2) X :
        Matrix (Fin (d + r)) (Fin (d + r)) ℝ).PosSemidef := hX (1 : Fin 2)
    rwa [hlmi.2] at h1
  have hstep : ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (P *ᵥ x) ≤ star x ⬝ᵥ (Q *ᵥ x) + star (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
    intro x
    have hq := hG.dotProduct_mulVec_nonneg (joinVec x 0)
    rw [symBlockMat_quad, splitTop_joinVec, splitBot_joinVec] at hq
    simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, Matrix.add_mulVec,
      Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, quad_conj_eq] at hq
    linarith
  have hdiag : ∀ i : Fin d, P i i ≤ C := by
    intro i
    have hb := lyapunov_upper_bound hQ.posSemidef hσ0 hσ1 hA_norm hP hstep (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, C] using hb
  have hpeq : P p.1.1 p.1.2 = X p := symMatOfCoords_apply_of_le X p.2
  rw [← hpeq]
  have habs := posSemidef_abs_entry_le_avg_diag hP p.1.1 p.1.2
  linarith [hdiag p.1.1, hdiag p.1.2]

/-- Helper 2 for Theorem 1.3(b) Riccati: existence of SPD fixed point `P_* = ℛ(P_*)`. -/
private lemma riccati_exists_fixed_point {d r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hA : HasOpTwoNormLtOne A) (hQ : Q.PosDef) (hR0 : R0.PosDef) :
    ∃ Pstar : Matrix (Fin d) (Fin d) ℝ, IsRiccatiFixedPoint A B Q R0 Pstar := by
  rcases hA with ⟨σ, hσ0, hσ1, hA_norm⟩
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - σ ^ 2 := by linarith
  have hPseq_psd : ∀ k : ℕ, (ricSeq A B Q R0 k).PosSemidef := by
    intro k
    induction k with
    | zero => exact posSemidef_zero_real
    | succ k ih => exact (ricOp_isHermitian_and_ge_Q A B Q R0 hQ hR0 ih).2.2
  have hPseq_mono_step : ∀ k : ℕ, ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x) ≤ star x ⬝ᵥ (ricSeq A B Q R0 (k + 1) *ᵥ x) := by
    intro k
    induction k with
    | zero =>
      intro x
      change star x ⬝ᵥ ((0 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ≤ star x ⬝ᵥ (ricSeq A B Q R0 1 *ᵥ x)
      rw [Matrix.zero_mulVec, dotProduct_zero]
      exact (hPseq_psd 1).dotProduct_mulVec_nonneg x
    | succ k ih =>
      intro x
      exact ricOp_mono A B Q R0 hR0 (hPseq_psd k) (hPseq_psd (k + 1)) ih x
  have hPseq_mono : ∀ x : Fin d → ℝ, Monotone (fun k => star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x)) :=
    fun x => monotone_nat_of_le_succ fun k => hPseq_mono_step k x
  have hPseq_bdd : ∀ k : ℕ, ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x) ≤ (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) := by
    intro k
    induction k with
    | zero =>
      intro x
      change star x ⬝ᵥ ((0 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ≤ _
      rw [Matrix.zero_mulVec, dotProduct_zero]
      have hQtr : 0 ≤ Q.trace := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hQ.posSemidef i
      have hx : 0 ≤ star x ⬝ᵥ x := by
        simp only [dotProduct, Pi.star_apply, star_trivial]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      exact mul_nonneg (div_nonneg hQtr (le_of_lt h1m)) hx
    | succ k ih =>
      intro x
      have h0 := ricOp_le_gain A B Q R0 hR0 (hPseq_psd k) 0 x
      simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        Matrix.add_mulVec, dotProduct_add, quad_conj_eq] at h0
      have h1 := posSemidef_quad_le_trace_mul_sq hQ.posSemidef x
      have h2 := ih (A *ᵥ x)
      have h3 : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ σ ^ 2 * (star x ⬝ᵥ x) := by
        have hsq : ∀ y : Fin d → ℝ, star y ⬝ᵥ y = ∑ i : Fin d, (y i) ^ 2 := fun y => by
          simp [dotProduct, Pi.star_apply, star_trivial, sq]
        rw [hsq, hsq]
        exact hA_norm x
      have hQtr : 0 ≤ Q.trace := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hQ.posSemidef i
      have h4 : (Q.trace / (1 - σ ^ 2)) * (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤
          (Q.trace / (1 - σ ^ 2)) * (σ ^ 2 * (star x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg hQtr (le_of_lt h1m))
      have hcomb : Q.trace * (star x ⬝ᵥ x) +
          (Q.trace / (1 - σ ^ 2)) * (σ ^ 2 * (star x ⬝ᵥ x)) =
          (Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x) := by
        field_simp [ne_of_gt h1m]; ring
      change star x ⬝ᵥ (ricOp A B Q R0 (ricSeq A B Q R0 k) *ᵥ x) ≤ _
      linarith
  have hquad_tendsto : ∀ x : Fin d → ℝ,
      ∃ L : ℝ, Filter.Tendsto (fun k => star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x)) Filter.atTop (𝓝 L) := by
    intro x
    exact ⟨⨆ k, star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x),
      tendsto_atTop_ciSup (hPseq_mono x) ⟨(Q.trace / (1 - σ ^ 2)) * (star x ⬝ᵥ x), by
        rintro _ ⟨k, rfl⟩; exact hPseq_bdd k x⟩⟩
  let qLim : (Fin d → ℝ) → ℝ := fun x => Classical.choose (hquad_tendsto x)
  have hqLim : ∀ x : Fin d → ℝ,
      Filter.Tendsto (fun k => star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x)) Filter.atTop (𝓝 (qLim x)) :=
    fun x => Classical.choose_spec (hquad_tendsto x)
  let Pstar : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j =>
      (qLim (Pi.single i 1 + Pi.single j 1) - qLim (Pi.single i 1) - qLim (Pi.single j 1)) / 2
  have hPseq_entry_tendsto : ∀ i j : Fin d,
      Filter.Tendsto (fun k => ricSeq A B Q R0 k i j) Filter.atTop (𝓝 (Pstar i j)) := by
    intro i j
    have hpol : ∀ k : ℕ,
        ricSeq A B Q R0 k i j =
          (star (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
              (ricSeq A B Q R0 k *ᵥ (Pi.single i 1 + Pi.single j 1)) -
            star (Pi.single i (1 : ℝ)) ⬝ᵥ (ricSeq A B Q R0 k *ᵥ Pi.single i 1) -
            star (Pi.single j (1 : ℝ)) ⬝ᵥ (ricSeq A B Q R0 k *ᵥ Pi.single j 1)) / 2 := by
      intro k
      have hsym : ricSeq A B Q R0 k j i = ricSeq A B Q R0 k i j := by
        have := congr_fun (congr_fun (hPseq_psd k).1 i) j
        simpa [Matrix.conjTranspose_apply] using this
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Pi.add_apply,
        Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    simp_rw [hpol]
    exact (((hqLim _).sub (hqLim _)).sub (hqLim _)).div_const 2
  have hPstar_quad_tendsto : ∀ x : Fin d → ℝ,
      Filter.Tendsto (fun k => star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x)) Filter.atTop
        (𝓝 (star x ⬝ᵥ (Pstar *ᵥ x))) := by
    intro x
    have hexp : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        star x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin d, ∑ j : Fin d, x i * M i j * x j := by
      intro M
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    exact ((hPseq_entry_tendsto i j).const_mul (x i)).mul_const (x j)
  have hPstar_herm : Pstar.IsHermitian := by
    ext i j
    simp only [Pstar, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, add_comm]
    ring
  have hPseq_le_Pstar : ∀ k : ℕ, ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (ricSeq A B Q R0 k *ᵥ x) ≤ star x ⬝ᵥ (Pstar *ᵥ x) := by
    intro k x
    exact ge_of_tendsto (hPstar_quad_tendsto x)
      (Filter.eventually_atTop.mpr ⟨k, fun m hm => hPseq_mono x hm⟩)
  have hP1_eq_Q : ricSeq A B Q R0 1 = Q := by
    change ricOp A B Q R0 0 = Q
    simp [ricOp]
  have hPstar_pd : Pstar.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hPstar_herm fun x hx => ?_
    exact lt_of_lt_of_le (hQ.dotProduct_mulVec_pos hx)
      (by simpa [hP1_eq_Q] using hPseq_le_Pstar 1 x)
  have hPstar_psd : Pstar.PosSemidef := hPstar_pd.posSemidef
  have hPstar_le_ric : ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (Pstar *ᵥ x) ≤ star x ⬝ᵥ (ricOp A B Q R0 Pstar *ᵥ x) := by
    intro x
    have hstep : ∀ k : ℕ,
        star x ⬝ᵥ (ricSeq A B Q R0 (k + 1) *ᵥ x) ≤ star x ⬝ᵥ (ricOp A B Q R0 Pstar *ᵥ x) := fun k =>
      ricOp_mono A B Q R0 hR0 (hPseq_psd k) hPstar_psd (hPseq_le_Pstar k) x
    have htend : Filter.Tendsto (fun k => star x ⬝ᵥ (ricSeq A B Q R0 (k + 1) *ᵥ x)) Filter.atTop
        (𝓝 (star x ⬝ᵥ (Pstar *ᵥ x))) :=
      (hPstar_quad_tendsto x).comp (Filter.tendsto_add_atTop_nat 1)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hstep)
  have hric_le_Pstar : ∀ x : Fin d → ℝ,
      star x ⬝ᵥ (ricOp A B Q R0 Pstar *ᵥ x) ≤ star x ⬝ᵥ (Pstar *ᵥ x) := by
    intro x
    rcases posDef_exists_lower_bound hr hR0 with ⟨cR, hcR_pos, hcR_le⟩
    have htr_tendsto : Filter.Tendsto (fun k => (Pstar - ricSeq A B Q R0 k).trace) Filter.atTop (𝓝 0) := by
      have htr : ∀ k : ℕ, (Pstar - ricSeq A B Q R0 k).trace =
          ∑ i : Fin d, (Pstar i i - ricSeq A B Q R0 k i i) := by
        intro k; simp [Matrix.trace, Matrix.sub_apply]
      simp_rw [htr]
      have h0 : (0 : ℝ) = ∑ _i : Fin d, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum _ fun i _ => ?_
      have h1 := (tendsto_const_nhds (x := Pstar i i)).sub (hPseq_entry_tendsto i i)
      simpa using h1
    let Btr : ℝ := (B.transpose * B).trace
    have hBtB : (B.transpose * B).PosSemidef := posSemidef_transpose_mul_self_real B
    have hBtr_nn : 0 ≤ Btr := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hBtB i
    let Cx : ℝ := 2 * (star (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) + 2 * Btr * ((star x ⬝ᵥ (Pstar *ᵥ x)) / cR)
    have hstep_k : ∀ k : ℕ,
        star x ⬝ᵥ (ricOp A B Q R0 Pstar *ᵥ x) ≤
          star x ⬝ᵥ (Pstar *ᵥ x) + (Pstar - ricSeq A B Q R0 k).trace * Cx := by
      intro k
      let Kk := ricGain A B R0 (ricSeq A B Q R0 k)
      have hup := ricOp_le_gain A B Q R0 hR0 hPstar_psd Kk x
      have hk_eq := ricOp_variational_identity A B Q R0 hR0 (hPseq_psd k) Kk
      rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_eq_zero] at hk_eq
      have hdiff_psd : (Pstar - ricSeq A B Q R0 k).PosSemidef :=
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hPstar_herm.sub (hPseq_psd k).1) fun y => by
          simp only [Matrix.sub_mulVec, dotProduct_sub]
          linarith [hPseq_le_Pstar k y]
      have hquad_split :
          star x ⬝ᵥ ((Q + Kk.transpose * R0 * Kk + (A + B * Kk).transpose * Pstar * (A + B * Kk)) *ᵥ x) =
          star x ⬝ᵥ (ricSeq A B Q R0 (k + 1) *ᵥ x) +
            star ((A + B * Kk) *ᵥ x) ⬝ᵥ ((Pstar - ricSeq A B Q R0 k) *ᵥ ((A + B * Kk) *ᵥ x)) := by
        change _ = star x ⬝ᵥ (ricOp A B Q R0 (ricSeq A B Q R0 k) *ᵥ x) + _
        rw [← hk_eq]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
          quad_conj_eq]
        ring
      rw [hquad_split] at hup
      have hKk_quad : star (Kk *ᵥ x) ⬝ᵥ (R0 *ᵥ (Kk *ᵥ x)) ≤ star x ⬝ᵥ (Pstar *ᵥ x) := by
        have h1 : star x ⬝ᵥ (ricSeq A B Q R0 (k + 1) *ᵥ x) ≤ star x ⬝ᵥ (Pstar *ᵥ x) :=
          hPseq_le_Pstar (k + 1) x
        change star x ⬝ᵥ (ricOp A B Q R0 (ricSeq A B Q R0 k) *ᵥ x) ≤ _ at h1
        rw [← hk_eq] at h1
        have hQnn := hQ.posSemidef.dotProduct_mulVec_nonneg x
        have hPnn : 0 ≤ star ((A + B * Kk) *ᵥ x) ⬝ᵥ (ricSeq A B Q R0 k *ᵥ ((A + B * Kk) *ᵥ x)) :=
          (hPseq_psd k).dotProduct_mulVec_nonneg _
        simp only [Matrix.add_mulVec, dotProduct_add, quad_conj_eq] at h1 hPnn
        linarith
      have hKk_norm : star (Kk *ᵥ x) ⬝ᵥ (Kk *ᵥ x) ≤ (star x ⬝ᵥ (Pstar *ᵥ x)) / cR := by
        rw [le_div_iff₀ hcR_pos, mul_comm]
        exact le_trans (hcR_le (Kk *ᵥ x)) hKk_quad
      have hBKk_norm : star (B *ᵥ (Kk *ᵥ x)) ⬝ᵥ (B *ᵥ (Kk *ᵥ x)) ≤
          Btr * (star (Kk *ᵥ x) ⬝ᵥ (Kk *ᵥ x)) := by
        have h1 := posSemidef_quad_le_trace_mul_sq hBtB (Kk *ᵥ x)
        rwa [quad_transpose_mul_self_eq] at h1
      have hABKk_norm : star ((A + B * Kk) *ᵥ x) ⬝ᵥ ((A + B * Kk) *ᵥ x) ≤ Cx := by
        have htri : ∀ u v : Fin d → ℝ,
            star (u + v) ⬝ᵥ (u + v) ≤ 2 * (star u ⬝ᵥ u) + 2 * (star v ⬝ᵥ v) := by
          intro u v
          simp only [dotProduct, Pi.star_apply, star_trivial, Pi.add_apply, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]
        have h1 := htri (A *ᵥ x) (B *ᵥ (Kk *ᵥ x))
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        have h2 : Btr * (star (Kk *ᵥ x) ⬝ᵥ (Kk *ᵥ x)) ≤
            Btr * ((star x ⬝ᵥ (Pstar *ᵥ x)) / cR) :=
          mul_le_mul_of_nonneg_left hKk_norm hBtr_nn
        dsimp only [Cx]
        linarith
      have hrem := posSemidef_quad_le_trace_mul_sq hdiff_psd ((A + B * Kk) *ᵥ x)
      have htr_nn : 0 ≤ (Pstar - ricSeq A B Q R0 k).trace :=
        Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hdiff_psd i
      have hrem2 : (Pstar - ricSeq A B Q R0 k).trace *
          (star ((A + B * Kk) *ᵥ x) ⬝ᵥ ((A + B * Kk) *ᵥ x)) ≤
          (Pstar - ricSeq A B Q R0 k).trace * Cx :=
        mul_le_mul_of_nonneg_left hABKk_norm htr_nn
      linarith [hPseq_le_Pstar (k + 1) x]
    have htend : Filter.Tendsto
        (fun k => star x ⬝ᵥ (Pstar *ᵥ x) + (Pstar - ricSeq A B Q R0 k).trace * Cx)
        Filter.atTop (𝓝 (star x ⬝ᵥ (Pstar *ᵥ x) + 0)) := by
      refine Filter.Tendsto.const_add _ ?_
      simpa using htr_tendsto.mul_const Cx
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep_k)
  have hPstar_fp : Pstar = ricOp A B Q R0 Pstar :=
    eq_of_isHermitian_quad_eq hPstar_herm
      (ricOp_isHermitian_and_ge_Q A B Q R0 hQ hR0 hPstar_psd).1
      fun x => le_antisymm (hPstar_le_ric x) (hric_le_Pstar x)
  exact ⟨Pstar, hPstar_pd, hPstar_fp⟩

/-- Helper 3 for Theorem 1.3(b) Riccati: maximality `P ⪯ P_*` for every feasible `P`. -/
private lemma riccati_le_fixed_point {d r : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Q.PosDef) (hR0 : R0.PosDef)
    {Pstar : Matrix (Fin d) (Fin d) ℝ} (hFP : IsRiccatiFixedPoint A B Q R0 Pstar)
    {X : SymIdx d → ℝ}
    (hX : X ∈ (riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).feasible)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (symMatOfCoords X *ᵥ x) ≤ star x ⬝ᵥ (Pstar *ᵥ x) := by
  have hPstar_pd : Pstar.PosDef := hFP.1
  have hPstar_fp : Pstar = ricOp A B Q R0 Pstar := hFP.2
  have hPstar_psd : Pstar.PosSemidef := hPstar_pd.posSemidef
  let Kstar := ricGain A B R0 Pstar
  let Astar := A + B * Kstar
  have hPstar_tr_nn : 0 ≤ Pstar.trace :=
    Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hPstar_psd i
  rcases posDef_exists_lower_bound hd hQ with ⟨cQ, hcQ_pos, hcQ_le⟩
  rcases posDef_exists_lower_bound hd hPstar_pd with ⟨cP, hcP_pos, hcP_le⟩
  let δ : ℝ := min (1 / 2) (cQ / (Pstar.trace + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hcQ_pos (by linarith))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcontr : ∀ y : Fin d → ℝ,
      star (Astar *ᵥ y) ⬝ᵥ (Pstar *ᵥ (Astar *ᵥ y)) ≤ (1 - δ) * (star y ⬝ᵥ (Pstar *ᵥ y)) := by
    intro y
    have hid := ricOp_variational_identity A B Q R0 hR0 hPstar_psd Kstar
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_eq_zero,
      ← hPstar_fp] at hid
    have h1 : star y ⬝ᵥ (Q *ᵥ y) + star (Astar *ᵥ y) ⬝ᵥ (Pstar *ᵥ (Astar *ᵥ y)) ≤
        star y ⬝ᵥ (Pstar *ᵥ y) := by
      have hRnn := hR0.posSemidef.dotProduct_mulVec_nonneg (Kstar *ᵥ y)
      have heq := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => star y ⬝ᵥ (M *ᵥ y)) hid
      simp only [Matrix.add_mulVec, dotProduct_add, quad_conj_eq] at heq
      have hAstar_eq : A *ᵥ y + (B * Kstar) *ᵥ y = Astar *ᵥ y := (Matrix.add_mulVec A (B * Kstar) y).symm
      rw [hAstar_eq] at heq
      linarith
    have hQge : δ * (star y ⬝ᵥ (Pstar *ᵥ y)) ≤ star y ⬝ᵥ (Q *ᵥ y) := by
      have h2 := posSemidef_quad_le_trace_mul_sq hPstar_psd y
      have hy_nn : 0 ≤ star y ⬝ᵥ y := by
        simp only [dotProduct, Pi.star_apply, star_trivial]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
      have hδle : δ ≤ cQ / (Pstar.trace + 1) := min_le_right _ _
      have h3 : δ * (star y ⬝ᵥ (Pstar *ᵥ y)) ≤ δ * ((Pstar.trace + 1) * (star y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
      have h4 : δ * (Pstar.trace + 1) ≤ cQ := (le_div_iff₀ (by linarith)).mp hδle
      have h5 : δ * ((Pstar.trace + 1) * (star y ⬝ᵥ y)) ≤ cQ * (star y ⬝ᵥ y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 hy_nn
      exact le_trans (le_trans h3 h5) (hcQ_le y)
    linarith
  let P := symMatOfCoords X
  have hlmi := riccati_evalLMI_eq A B Q R0 hQ.isHermitian hR0.isHermitian X
  have hP : P.PosSemidef := by
    have h0 : ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (0 : Fin 2) X :
        Matrix (Fin d) (Fin d) ℝ).PosSemidef := hX (0 : Fin 2)
    rwa [hlmi.1] at h0
  have hG : (symBlockMat (A.transpose * P * A - P + Q) (A.transpose * P * B)
      (R0 + B.transpose * P * B)).PosSemidef := by
    have h1 : ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (1 : Fin 2) X :
        Matrix (Fin (d + r)) (Fin (d + r)) ℝ).PosSemidef := hX (1 : Fin 2)
    rwa [hlmi.2] at h1
  have hP_le_ric : ∀ y : Fin d → ℝ, star y ⬝ᵥ (P *ᵥ y) ≤ star y ⬝ᵥ (ricOp A B Q R0 P *ᵥ y) := by
    intro y
    let M := R0 + B.transpose * P * B
    have ⟨_, hMinv, _, hinvSym⟩ := ricM_posDef_inv B R0 hR0 hP
    let v : Fin r → ℝ := -((M⁻¹ * B.transpose * P * A) *ᵥ y)
    have hq := hG.dotProduct_mulVec_nonneg (joinVec y v)
    rw [symBlockMat_quad, splitTop_joinVec, splitBot_joinVec] at hq
    have hcross : star y ⬝ᵥ ((A.transpose * P * B) *ᵥ v) =
        -(star y ⬝ᵥ ((A.transpose * P * B * M⁻¹ * B.transpose * P * A) *ᵥ y)) := by
      dsimp only [v]
      rw [Matrix.mulVec_neg, dotProduct_neg, Matrix.mulVec_mulVec]
      simp [Matrix.mul_assoc]
    have hbot : star v ⬝ᵥ (M *ᵥ v) =
        star y ⬝ᵥ ((A.transpose * P * B * M⁻¹ * B.transpose * P * A) *ᵥ y) := by
      have hPsym : P.transpose = P := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.1
      dsimp only [v]
      simp only [star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      rw [← quad_conj_eq (M⁻¹ * B.transpose * P * A) M y]
      congr 2
      have hMsimp : M * (M⁻¹ * B.transpose * P * A) = B.transpose * P * A := by
        calc M * (M⁻¹ * B.transpose * P * A)
            = (M * M⁻¹) * (B.transpose * P * A) := by simp [Matrix.mul_assoc]
          _ = B.transpose * P * A := by rw [hMinv, Matrix.one_mul]
      calc (M⁻¹ * B.transpose * P * A).transpose * M * (M⁻¹ * B.transpose * P * A)
          = (M⁻¹ * B.transpose * P * A).transpose * (M * (M⁻¹ * B.transpose * P * A)) :=
            Matrix.mul_assoc _ _ _
        _ = (M⁻¹ * B.transpose * P * A).transpose * (B.transpose * P * A) := by rw [hMsimp]
        _ = A.transpose * P * B * M⁻¹ * B.transpose * P * A := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPsym, Matrix.mul_assoc]
            rw [hinvSym]
    rw [hcross, hbot] at hq
    dsimp only [ricOp]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub] at hq ⊢
    linarith
  have hdiff_step : ∀ y : Fin d → ℝ,
      star y ⬝ᵥ ((P - Pstar) *ᵥ y) ≤ star (Astar *ᵥ y) ⬝ᵥ ((P - Pstar) *ᵥ (Astar *ᵥ y)) := by
    intro y
    have h1 := le_trans (hP_le_ric y) (ricOp_le_gain A B Q R0 hR0 hP Kstar y)
    have hid := ricOp_variational_identity A B Q R0 hR0 hPstar_psd Kstar
    rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_eq_zero,
      ← hPstar_fp] at hid
    have h2 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => star y ⬝ᵥ (M *ᵥ y)) hid
    have hAstar_eq : A *ᵥ y + (B * Kstar) *ᵥ y = Astar *ᵥ y := (Matrix.add_mulVec A (B * Kstar) y).symm
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      quad_conj_eq, hAstar_eq] at h1 h2 ⊢
    linarith
  have hiter : ∀ k : ℕ,
      star x ⬝ᵥ ((P - Pstar) *ᵥ x) ≤
        star ((Astar ^ k) *ᵥ x) ⬝ᵥ ((P - Pstar) *ᵥ ((Astar ^ k) *ᵥ x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact le_trans ih (hdiff_step ((Astar ^ k) *ᵥ x))
  have hPstar_decay : ∀ k : ℕ,
      star ((Astar ^ k) *ᵥ x) ⬝ᵥ (Pstar *ᵥ ((Astar ^ k) *ᵥ x)) ≤
        (1 - δ) ^ k * (star x ⬝ᵥ (Pstar *ᵥ x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
      exact le_trans (hcontr ((Astar ^ k) *ᵥ x)) (mul_le_mul_of_nonneg_left ih (by linarith))
  have hPtr_nn : 0 ≤ P.trace := Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hP i
  have hbound : ∀ k : ℕ,
      star x ⬝ᵥ ((P - Pstar) *ᵥ x) ≤
        (P.trace / cP) * (1 - δ) ^ k * (star x ⬝ᵥ (Pstar *ᵥ x)) := by
    intro k
    have h1 := hiter k
    have h2 : star ((Astar ^ k) *ᵥ x) ⬝ᵥ ((P - Pstar) *ᵥ ((Astar ^ k) *ᵥ x)) ≤
        star ((Astar ^ k) *ᵥ x) ⬝ᵥ (P *ᵥ ((Astar ^ k) *ᵥ x)) := by
      have hnn := hPstar_psd.dotProduct_mulVec_nonneg ((Astar ^ k) *ᵥ x)
      rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    have h3 := posSemidef_quad_le_trace_mul_sq hP ((Astar ^ k) *ᵥ x)
    have h4 : star ((Astar ^ k) *ᵥ x) ⬝ᵥ ((Astar ^ k) *ᵥ x) ≤
        (star ((Astar ^ k) *ᵥ x) ⬝ᵥ (Pstar *ᵥ ((Astar ^ k) *ᵥ x))) / cP := by
      rw [le_div_iff₀ hcP_pos, mul_comm]
      exact hcP_le ((Astar ^ k) *ᵥ x)
    have h5 : P.trace * (star ((Astar ^ k) *ᵥ x) ⬝ᵥ ((Astar ^ k) *ᵥ x)) ≤
        (P.trace / cP) * (star ((Astar ^ k) *ᵥ x) ⬝ᵥ (Pstar *ᵥ ((Astar ^ k) *ᵥ x))) := by
      have := mul_le_mul_of_nonneg_left h4 hPtr_nn
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    have h6 : (P.trace / cP) * (star ((Astar ^ k) *ᵥ x) ⬝ᵥ (Pstar *ᵥ ((Astar ^ k) *ᵥ x))) ≤
        (P.trace / cP) * ((1 - δ) ^ k * (star x ⬝ᵥ (Pstar *ᵥ x))) :=
      mul_le_mul_of_nonneg_left (hPstar_decay k) (div_nonneg hPtr_nn (le_of_lt hcP_pos))
    linarith
  have htend : Filter.Tendsto
      (fun k : ℕ => (P.trace / cP) * (1 - δ) ^ k * (star x ⬝ᵥ (Pstar *ᵥ x)))
      Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (1 - δ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa using (hpow.const_mul (P.trace / cP)).mul_const (star x ⬝ᵥ (Pstar *ᵥ x))
  have hle0 := ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hle0
  linarith

theorem thm_1_3_b_riccati_proved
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
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  intro S
  have hcomp : IsCompact S.feasible := riccati_compact A B Q R0 hA hQ hR0
  rcases riccati_exists_fixed_point hr A B Q R0 hA hQ hR0 with ⟨Pstar, hPstar_isFP⟩
  have hPstar_pd : Pstar.PosDef := hPstar_isFP.1
  have hPstar_fp : Pstar = ricOp A B Q R0 Pstar := hPstar_isFP.2
  have hPstar_herm : Pstar.IsHermitian := hPstar_pd.1
  have hPstar_psd : Pstar.PosSemidef := hPstar_pd.posSemidef
  have hPstar_tr_pos : 0 < Pstar.trace := by
    have hd0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have h0pos : 0 < Pstar ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      let e0 : Fin d → ℝ := Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
      have hne : e0 ≠ 0 := by
        intro h
        have := congr_fun h ⟨0, by omega⟩
        simp [e0] at this
      have h := hPstar_pd.dotProduct_mulVec_pos hne
      simpa [e0, dotProduct, Matrix.mulVec, Pi.single_apply] using h
    exact lt_of_lt_of_le h0pos
      (Finset.single_le_sum (f := fun i : Fin d => Pstar i i)
        (fun i _ => posSemidef_diag_nonneg hPstar_psd i) hd0)
  let t := riccatiReadout Pstar
  have ht_eval : ∀ X : SymIdx d → ℝ,
      t.eval X = (2 / Pstar.trace) * (symMatOfCoords X).trace - 1 := by
    intro X
    unfold AffineReadout.eval t riccatiReadout
    rw [symMatOfCoords_trace, Finset.mul_sum]
    have hsum : (∑ j : SymIdx d, (if j.1.1 = j.1.2 then 2 / Pstar.trace else 0) * X j) =
        ∑ j : SymIdx d, (2 / Pstar.trace) * (if j.1.1 = j.1.2 then X j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum]
    ring
  have ht_range : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1 := by
    intro X hX
    have hlmi := riccati_evalLMI_eq A B Q R0 hQ.isHermitian hR0.isHermitian X
    have hP : (symMatOfCoords X).PosSemidef := by
      have h0 : ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (0 : Fin 2) X :
          Matrix (Fin d) (Fin d) ℝ).PosSemidef := hX (0 : Fin 2)
      rwa [hlmi.1] at h0
    have htr0 : 0 ≤ (symMatOfCoords X).trace :=
      Finset.sum_nonneg fun i _ => posSemidef_diag_nonneg hP i
    have htr_le : (symMatOfCoords X).trace ≤ Pstar.trace := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := riccati_le_fixed_point (by omega) A B Q R0 hQ hR0 hPstar_isFP hX (Pi.single i 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hi
    rw [ht_eval]
    have hdiv_nn : 0 ≤ (2 / Pstar.trace) * (symMatOfCoords X).trace :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hPstar_tr_pos)) htr0
    have hdiv_le : (2 / Pstar.trace) * (symMatOfCoords X).trace ≤ 2 := by
      calc (2 / Pstar.trace) * (symMatOfCoords X).trace
          ≤ (2 / Pstar.trace) * Pstar.trace :=
            mul_le_mul_of_nonneg_left htr_le (div_nonneg (by norm_num) (le_of_lt hPstar_tr_pos))
        _ = 2 := by field_simp [ne_of_gt hPstar_tr_pos]
    constructor <;> linarith
  let Xpos : SymIdx d → ℝ := symCoordsOfMat Pstar
  let Xneg : SymIdx d → ℝ := fun _ => 0
  have hXpos_feas : Xpos ∈ S.feasible := by
    have hP : symMatOfCoords Xpos = Pstar := symMatOfCoords_symCoordsOfMat hPstar_herm
    have hlmi := riccati_evalLMI_eq A B Q R0 hQ.isHermitian hR0.isHermitian Xpos
    intro a
    fin_cases a
    · change ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (0 : Fin 2) Xpos :
          Matrix (Fin d) (Fin d) ℝ).PosSemidef
      rw [hlmi.1, hP]; exact hPstar_psd
    · change @Matrix.PosSemidef (Fin (d + r)) ℝ _ _ _
          ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (1 : Fin 2) Xpos)
      rw [hlmi.2, hP]
      let M := R0 + B.transpose * Pstar * B
      have ⟨hM_pd, hMinv, _, hinvSym⟩ := ricM_posDef_inv B R0 hR0 hPstar_psd
      have h11 : (A.transpose * Pstar * A - Pstar + Q).IsHermitian := by
        have h1 : (A.transpose * Pstar * A).IsHermitian := (posSemidef_conj_real A hPstar_psd).1
        exact (h1.sub hPstar_herm).add hQ.1
      rw [symBlockMat_posSemidef_iff h11 hM_pd.1]
      intro u v
      let w : Fin r → ℝ := v + (M⁻¹ * B.transpose * Pstar * A) *ᵥ u
      have hnn := hM_pd.posSemidef.dotProduct_mulVec_nonneg w
      have hPsym : Pstar.transpose = Pstar := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hPstar_herm
      have hMsym : M.transpose = M := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hM_pd.1
      have h11_eq : A.transpose * Pstar * A - Pstar + Q =
          A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A := by
        have hfp : Pstar = Q + A.transpose * Pstar * A -
            A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A := hPstar_fp
        calc A.transpose * Pstar * A - Pstar + Q
            = (Q + A.transpose * Pstar * A) - Pstar := by abel
          _ = (Q + A.transpose * Pstar * A) -
                (Q + A.transpose * Pstar * A -
                  A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A) := by
              conv_lhs => rhs; rw [hfp]
          _ = A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A := by abel
      have heq :
          star u ⬝ᵥ ((A.transpose * Pstar * A - Pstar + Q) *ᵥ u) +
            2 * (star u ⬝ᵥ ((A.transpose * Pstar * B) *ᵥ v)) +
            star v ⬝ᵥ (M *ᵥ v) =
          star w ⬝ᵥ (M *ᵥ w) := by
        rw [h11_eq]
        dsimp only [w]
        simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
        have hM1 : M * (M⁻¹ * B.transpose * Pstar * A) = B.transpose * Pstar * A := by
          calc M * (M⁻¹ * B.transpose * Pstar * A)
              = (M * M⁻¹) * (B.transpose * Pstar * A) := by simp [Matrix.mul_assoc]
            _ = B.transpose * Pstar * A := by rw [hMinv, Matrix.one_mul]
        have hterm1 : star v ⬝ᵥ (M *ᵥ ((M⁻¹ * B.transpose * Pstar * A) *ᵥ u)) =
            star u ⬝ᵥ ((A.transpose * Pstar * B) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, hM1]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have htp : (B.transpose * Pstar * A).transpose = A.transpose * Pstar * B := by
            simp [Matrix.transpose_mul, hPsym, Matrix.mul_assoc]
          have := congr_fun (congr_fun htp j) i
          rw [Matrix.transpose_apply] at this
          rw [this]; ring
        have hterm2 : star ((M⁻¹ * B.transpose * Pstar * A) *ᵥ u) ⬝ᵥ (M *ᵥ v) =
            star u ⬝ᵥ ((A.transpose * Pstar * B) *ᵥ v) := by
          have hsym_q : ∀ a b : Fin r → ℝ, star a ⬝ᵥ (M *ᵥ b) = star b ⬝ᵥ (M *ᵥ a) := by
            intro a b
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hij := congr_fun (congr_fun hMsym i) j
            rw [Matrix.transpose_apply] at hij
            rw [hij]; ring
          rw [hsym_q, hterm1]
        have hterm3 :
            star ((M⁻¹ * B.transpose * Pstar * A) *ᵥ u) ⬝ᵥ
              (M *ᵥ ((M⁻¹ * B.transpose * Pstar * A) *ᵥ u)) =
            star u ⬝ᵥ ((A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A) *ᵥ u) := by
          rw [← quad_conj_eq (M⁻¹ * B.transpose * Pstar * A) M u]
          congr 2
          calc (M⁻¹ * B.transpose * Pstar * A).transpose * M * (M⁻¹ * B.transpose * Pstar * A)
              = (M⁻¹ * B.transpose * Pstar * A).transpose * (M * (M⁻¹ * B.transpose * Pstar * A)) :=
                Matrix.mul_assoc _ _ _
            _ = (M⁻¹ * B.transpose * Pstar * A).transpose * (B.transpose * Pstar * A) := by rw [hM1]
            _ = A.transpose * Pstar * B * M⁻¹ * B.transpose * Pstar * A := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPsym, Matrix.mul_assoc]
                rw [hinvSym]
        rw [hterm1, hterm2, hterm3]
        ring
      rw [heq]
      exact hnn
  have hXneg_feas : Xneg ∈ S.feasible := by
    have hP : symMatOfCoords Xneg = 0 := by simp [Xneg, symMatOfCoords]
    have hlmi := riccati_evalLMI_eq A B Q R0 hQ.isHermitian hR0.isHermitian Xneg
    intro a
    fin_cases a
    · change ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (0 : Fin 2) Xneg :
          Matrix (Fin d) (Fin d) ℝ).PosSemidef
      rw [hlmi.1, hP]; exact posSemidef_zero_real
    · change @Matrix.PosSemidef (Fin (d + r)) ℝ _ _ _
          ((riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian).evalLMI (1 : Fin 2) Xneg)
      rw [hlmi.2, hP]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add, add_zero]
      rw [symBlockMat_posSemidef_iff hQ.1 hR0.1]
      intro u v
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      exact add_nonneg (hQ.posSemidef.dotProduct_mulVec_nonneg u)
        (hR0.posSemidef.dotProduct_mulVec_nonneg v)
  have htpos : t.eval Xpos = 1 := by
    rw [ht_eval, symMatOfCoords_symCoordsOfMat hPstar_herm]
    field_simp [ne_of_gt hPstar_tr_pos]
    ring
  have htneg : t.eval Xneg = -1 := by
    rw [ht_eval]
    have h0 : symMatOfCoords Xneg = 0 := by simp [Xneg, symMatOfCoords]
    rw [h0, Matrix.trace_zero]
    ring
  refine ⟨hcomp, Pstar, hPstar_isFP, hPstar_tr_pos, ht_range,
    ⟨Xpos, Xneg, hXpos_feas, hXneg_feas, htpos, htneg⟩, ?_⟩
  intro V _ G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε
  exact lem_4_1_spectrahedral_pullback_proved S hcomp t ht_range Xpos Xneg hXpos_feas hXneg_feas
    htpos htneg G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hAv ε hε

end ProofComplexity.Proofs.Positivstellensatz
