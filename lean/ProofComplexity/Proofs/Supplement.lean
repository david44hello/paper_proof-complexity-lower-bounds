/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import ProofComplexity.Defs.FormulaSize
public import ProofComplexity.Defs.XORBell
public import ProofComplexity.Defs.Positivstellensatz
public import ProofComplexity.Defs.FregeSpace
public import ProofComplexity.Proofs.Positivstellensatz.SpectrahedralPullback
public import ProofComplexity.Proofs.XORBell.CycleHypercube
public import ProofComplexity.Proofs.XORBell.CycleClique
public import ProofComplexity.Proofs.XORBell.OddCliqueSoS
public import ProofComplexity.Proofs.FregeSpace.LTFFrege
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Supplemental Proofs for Complete Claim Coverage

Proves the remaining fine-grained statements of the focused paper:
1. `sec_2_proj_2x2_solution_proved`: explicit `2 × 2` matrix solution of `F_proj` over
   `AlgebraicClosure F` for every field `F` (including `char F = 2`).
2. `rem_2_1_input_and_formula_size_proved`: exact `(k + 1)n + 3` input monomial count of
   `ℱ_{exp,k}^(n)` and `≤ 2kn` algebraic formula size for `(a_1 + ... + a_k)^n`.
3. `thm_1_2_a_abelian_poly_gate_proved`: at `D = 1`, `GlobalGrpClassD` subsumes all degree-`≤ d`
   multilinear polynomial-equality gates over arbitrary finite and infinite abelian groups.
4. `sec_3_tseitin_vertex_parity_size_proved`: total monomial count `≤ 3 K N` of the `|V|`
   lifted vertex-parity polynomials of a 3-regular graph with `N` edges.
5. `thm_1_2_b_ltf_asymptotic_proved`: explicit-constant asymptotic specialization of Theorem 1.2(b)
   for `Q = N^b`, `K = ⌈C N (log_2 N)^2⌉`, and `T_dl ≤ N^a`.
6. `lem_4_1_compact_two_points_readout_proved`: every compact spectrahedron containing at least
   two distinct feasible points admits an affine readout `t : 𝒳 → [-1, 1]` attaining `±1` and
   inherits the full Lemma 4.1 Matrix-Putinar and Full Matrix-Schmüdgen lower bounds.
7. `boxProd_oddCycle_hypercube_connected` and `boxProd_oddCycle_oddClique_connected`: connectivity
   of `C_{2m+1} □ Q_d` and `C_{2m+1} □ K_{2s+1}`.
8. `sec_5_relative_gap_tendsto_zero_proved`: `(β_Q - β_C) / β_C → 0` as `d → ∞` on
   `C_{2m+1} □ Q_d`.
-/

open scoped Classical BigOperators

namespace ProofComplexity.Proofs.Supplement

open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

universe u

/-! ### 1. Explicit `2 × 2` Matrix Solution of `F_proj` over `AlgebraicClosure F` -/

theorem sec_2_proj_2x2_solution_proved (F : Type u) [Field F] :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) (AlgebraicClosure F),
      X * X = X ∧ Y * Y = Y ∧ (X * Y - Y * X) * Z = 1 := by
  let K := AlgebraicClosure F
  by_cases h2 : (2 : K) = 0
  · have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree ≠ 0 := by
      have h1 : (Polynomial.X + 1 : Polynomial K).degree < (Polynomial.X ^ 2 : Polynomial K).degree := by
        calc (Polynomial.X + 1 : Polynomial K).degree
            ≤ max (Polynomial.X : Polynomial K).degree (1 : Polynomial K).degree :=
              Polynomial.degree_add_le _ _
          _ ≤ 1 := by simp
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
      have hEq : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [hEq, Polynomial.degree_add_eq_left_of_degree_lt h1]
      simp
    obtain ⟨ω, hωroot⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K) hdeg
    have hω : ω ^ 2 + ω + 1 = 0 := by simpa [Polynomial.IsRoot] using hωroot
    have hchar2 : ∀ a : K, a + a = 0 := fun a => by
      calc a + a = (2 : K) * a := by ring
        _ = 0 := by rw [h2, zero_mul]
    have hneg : ∀ a : K, -a = a := fun a => neg_eq_iff_add_eq_zero.mpr (hchar2 a)
    refine ⟨!![1, 0; 0, 0], !![ω, 1; 1, 1 + ω], !![0, 1; 1, 0], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      · linear_combination hω - ω * h2
      · linear_combination ω * h2
      · linear_combination ω * h2
      · linear_combination hω
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hneg]
  · have hhalf : (2 : K)⁻¹ * (2 : K)⁻¹ + (2 : K)⁻¹ * (2 : K)⁻¹ = (2 : K)⁻¹ := by
      calc (2 : K)⁻¹ * (2 : K)⁻¹ + (2 : K)⁻¹ * (2 : K)⁻¹
          = ((2 : K) * (2 : K)⁻¹) * (2 : K)⁻¹ := by ring
        _ = 1 * (2 : K)⁻¹ := by rw [mul_inv_cancel₀ h2]
        _ = (2 : K)⁻¹ := one_mul _
    refine ⟨!![1, 0; 0, 0], !![(2 : K)⁻¹, (2 : K)⁻¹; (2 : K)⁻¹, (2 : K)⁻¹], !![0, -(2 : K); (2 : K), 0],
      ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hhalf]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h2]

/-! ### 2. Remark 2.1: Input Monomial Count of `ℱ_{exp,k}^(n)` and Formula Size `O(kn)` -/

private def sumVarsFormula {k n : ℕ} : (m : ℕ) → m ≤ k → 1 ≤ m → AlgFormula (ExpVar k n)
  | 0, _, hm => absurd hm (by omega)
  | 1, hle, _ => AlgFormula.var (Sum.inr ⟨0, by omega⟩)
  | m + 2, hle, _ =>
    AlgFormula.add (sumVarsFormula (m + 1) (Nat.le_of_succ_le hle) (Nat.succ_pos m))
      (AlgFormula.var (Sum.inr ⟨m + 1, by omega⟩))

private lemma sumVarsFormula_size {k n : ℕ} :
    ∀ (m : ℕ) (hle : m ≤ k) (hm : 1 ≤ m),
      (sumVarsFormula (k := k) (n := n) m hle hm).size = 2 * m - 1
  | 0, _, hm => absurd hm (by omega)
  | 1, _, _ => rfl
  | m + 2, hle, _ => by
    simp only [sumVarsFormula, AlgFormula.size,
      sumVarsFormula_size (m + 1) (Nat.le_of_succ_le hle) (Nat.succ_pos m)]
    omega

private lemma sumVarsFormula_eval (R : Type u) [Semiring R] {k n : ℕ} :
    ∀ (m : ℕ) (hle : m ≤ k) (hm : 1 ≤ m),
      (sumVarsFormula (k := k) (n := n) m hle hm).eval R =
        ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.1 < m),
          ncVar R (Sum.inr j : ExpVar k n)
  | 0, _, hm => absurd hm (by omega)
  | 1, hle, _ => by
    simp only [sumVarsFormula, AlgFormula.eval]
    have hset : (Finset.univ : Finset (Fin k)).filter (fun j => j.1 < 1) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]
  | m + 2, hle, _ => by
    simp only [sumVarsFormula, AlgFormula.eval,
      sumVarsFormula_eval R (m + 1) (Nat.le_of_succ_le hle) (Nat.succ_pos m)]
    have hset : (Finset.univ : Finset (Fin k)).filter (fun j => j.1 < m + 2) =
        insert ⟨m + 1, by omega⟩ ((Finset.univ : Finset (Fin k)).filter (fun j => j.1 < m + 1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_insert (by simp), add_comm]

private def powFormula {X : Type*} (f : AlgFormula X) : (m : ℕ) → 1 ≤ m → AlgFormula X
  | 0, hm => absurd hm (by omega)
  | 1, _ => f
  | m + 2, _ => AlgFormula.mul (powFormula f (m + 1) (Nat.succ_pos m)) f

private lemma powFormula_size {X : Type*} (f : AlgFormula X) :
    ∀ (m : ℕ) (hm : 1 ≤ m), (powFormula f m hm).size = m * f.size + (m - 1)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp [powFormula]
  | m + 2, _ => by
    simp only [powFormula, AlgFormula.size, powFormula_size f (m + 1) (Nat.succ_pos m)]
    have h1 : (m + 2) * f.size = (m + 1) * f.size + f.size := by ring
    omega

private lemma powFormula_eval (R : Type u) [Semiring R] {X : Type*} (f : AlgFormula X) :
    ∀ (m : ℕ) (hm : 1 ≤ m), (powFormula f m hm).eval R = (f.eval R) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp [powFormula]
  | m + 2, _ => by
    simp only [powFormula, AlgFormula.eval, powFormula_eval R f (m + 1) (Nat.succ_pos m), pow_succ]

theorem rem_2_1_input_and_formula_size_proved (R : Type u) [Ring R] [Nontrivial R]
    (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ncMonomialCount (ncVar R (Sum.inl (0 : Fin (n + 1)) : ExpVar k n)) +
      ncMonomialCount (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1) +
      ∑ t : Fin n,
        ncMonomialCount (ncVar R (Sum.inl t.succ : ExpVar k n) -
          ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc)) =
      (k + 1) * n + 3 ∧
    ∃ F : AlgFormula (ExpVar k n),
      F.eval R = (∑ j : Fin k, ncVar R (Sum.inr j : ExpVar k n)) ^ n ∧
      F.size ≤ 2 * k * n := by
  constructor
  · have h1 : ncMonomialCount (ncVar R (Sum.inl (0 : Fin (n + 1)) : ExpVar k n)) = 1 := by
      simp [ncMonomialCount, ncSupport, ncVar]
    have h2 : ncMonomialCount (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1) = 2 := by
      let w1 : FreeMonoid (ExpVar k n) := FreeMonoid.of (Sum.inl (Fin.last n))
      let w0 : FreeMonoid (ExpVar k n) := 1
      have hne : w1 ≠ w0 := by
        intro h
        have hlen := congr_arg FreeMonoid.length h
        simp [w1, w0] at hlen
      have hsupp : ncSupport (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1) = {w1, w0} := by
        ext w
        simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
        change (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1).coeff w ≠ 0 ↔ w = w1 ∨ w = w0
        have hsub : (ncVar R (Sum.inl (Fin.last n) : ExpVar k n) - 1).coeff w =
            (ncVar R (Sum.inl (Fin.last n) : ExpVar k n)).coeff w -
              (1 : FreeAssocRing R (ExpVar k n)).coeff w := by
          simp
        have hnc : (ncVar R (Sum.inl (Fin.last n) : ExpVar k n)).coeff w = if w1 = w then 1 else 0 := by
          rw [ncVar, MonoidAlgebra.coeff_single]; exact Finsupp.single_apply
        have hone : (1 : FreeAssocRing R (ExpVar k n)).coeff w = if w0 = w then 1 else 0 := by
          rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]; exact Finsupp.single_apply
        rw [hsub, hnc, hone]
        by_cases hw1 : w = w1
        · subst hw1; simp [hne.symm]
        · by_cases hw0 : w = w0
          · subst hw0; simp [hne]
          · simp [Ne.symm hw1, Ne.symm hw0, hw1, hw0]
      rw [ncMonomialCount, hsupp, Finset.card_pair hne]
    have h3 : ∀ t : Fin n,
        ncMonomialCount (ncVar R (Sum.inl t.succ : ExpVar k n) -
          ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc)) = k + 1 := by
      intro t
      let wx : FreeMonoid (ExpVar k n) := FreeMonoid.of (Sum.inl t.succ)
      let wa : Fin k → FreeMonoid (ExpVar k n) :=
        fun j => FreeMonoid.of (Sum.inr j) * FreeMonoid.of (Sum.inl t.castSucc)
      have hwa_inj : Function.Injective wa := by
        intro j₁ j₂ h
        have h' : ([Sum.inr j₁, Sum.inl t.castSucc] : List (ExpVar k n)) =
            [Sum.inr j₂, Sum.inl t.castSucc] := h
        injection h' with h1 _
        exact Sum.inr.inj h1
      have hwx_ne : ∀ j : Fin k, wx ≠ wa j := by
        intro j h
        have hlen := congr_arg FreeMonoid.length h
        simp [wx, wa] at hlen
      have hmul_single : ∀ j : Fin k,
          ncVar R (Sum.inr j : ExpVar k n) * ncVar R (Sum.inl t.castSucc) =
            MonoidAlgebra.single (wa j) (1 : R) := by
        intro j
        simp [ncVar, wa, MonoidAlgebra.single_mul_single]
      have hsupp : ncSupport (ncVar R (Sum.inl t.succ : ExpVar k n) -
          ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc)) =
          insert wx (Finset.univ.image wa) := by
        ext w
        simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and]
        change (ncVar R (Sum.inl t.succ : ExpVar k n) -
          ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc)).coeff w ≠ 0 ↔
            w = wx ∨ ∃ j : Fin k, wa j = w
        simp_rw [hmul_single]
        have hsub : (ncVar R (Sum.inl t.succ : ExpVar k n) -
            ∑ j : Fin k, MonoidAlgebra.single (wa j) (1 : R)).coeff w =
            (ncVar R (Sum.inl t.succ : ExpVar k n)).coeff w -
              ∑ j : Fin k, (MonoidAlgebra.single (wa j) (1 : R)).coeff w := by
          simp
        have hnc : (ncVar R (Sum.inl t.succ : ExpVar k n)).coeff w = if wx = w then 1 else 0 := by
          rw [ncVar, MonoidAlgebra.coeff_single]; exact Finsupp.single_apply
        have hsum : (∑ j : Fin k, (MonoidAlgebra.single (wa j) (1 : R)).coeff w) =
            if ∃ j : Fin k, wa j = w then 1 else 0 := by
          by_cases hex : ∃ j : Fin k, wa j = w
          · rcases hex with ⟨j₀, rfl⟩
            have hex' : ∃ j : Fin k, wa j = wa j₀ := ⟨j₀, rfl⟩
            simp only [hex', ↓reduceIte]
            rw [Finset.sum_eq_single j₀]
            · rw [MonoidAlgebra.coeff_single]; simp
            · intro j _ hj
              have hne : wa j ≠ wa j₀ := fun h => hj (hwa_inj h)
              rw [MonoidAlgebra.coeff_single]; simp [hne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · simp only [hex, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro j _
            have hne : wa j ≠ w := fun h => hex ⟨j, h⟩
            rw [MonoidAlgebra.coeff_single]; simp [hne]
        rw [hsub, hnc, hsum]
        by_cases hwx : w = wx
        · subst hwx
          have hno : ¬ ∃ j : Fin k, wa j = wx := by
            rintro ⟨j, hj⟩; exact hwx_ne j hj.symm
          simp [hno]
        · by_cases hex : ∃ j : Fin k, wa j = w
          · simp [Ne.symm hwx, hex]
          · simp [Ne.symm hwx, hex, hwx]
      have hnotmem : wx ∉ Finset.univ.image wa := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; exact hwx_ne j h.symm
      rw [ncMonomialCount, hsupp, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ hwa_inj, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
    simp_rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · let baseF := sumVarsFormula (k := k) (n := n) k le_rfl (by omega)
    refine ⟨powFormula baseF n hn, ?_, ?_⟩
    · rw [powFormula_eval, sumVarsFormula_eval]
      congr 1
      have hfilt : (Finset.univ : Finset (Fin k)).filter (fun j => j.1 < k) = Finset.univ := by
        ext j; simp
      rw [hfilt]
    · rw [powFormula_size, sumVarsFormula_size]
      have hle : n * (2 * k - 1) + (n - 1) ≤ 2 * k * n := by
        have h1 : 1 ≤ 2 * k := by omega
        have h2 : 1 ≤ 2 * k * n := by nlinarith
        zify [h1, hn, h2]
        linarith
      exact hle

/-! ### 3. Theorem 1.2(a): `D = 1` Covers All Degree-`≤ d` Abelian Polynomial-Equality Gates -/

theorem thm_1_2_a_abelian_poly_gate_proved (d N K : ℕ) (hd : 1 ≤ d)
    (A : Type u) [AddCommGroup A]
    (coeff : Finset (Fin N × Fin (d + 1) × Fin K) → A) (c : A) :
    let monomials := (Finset.univ : Finset (Fin N × Fin (d + 1) × Fin K)).powerset.filter
      (fun T => T.card ≤ d)
    let P : GlobalGIPInput N (d + 1) K → Bool := fun y =>
      decide ((∑ T ∈ monomials, if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) = c)
    P ∈ GlobalGrpClassD.{u} N (d + 1) K 1 1 := by
  intro monomials P
  refine Or.inr ⟨Multiplicative A, inferInstance, ?_, ?_⟩
  · refine ⟨⊤, inferInstance, fun a b => mul_comm a b, ?_, ?_⟩
    · simp [Subgroup.index_top]
    · simp [Subgroup.index_top]
  · have hmiss : ∀ T ∈ monomials, ∃ a : Fin (d + 1), ∀ v ∈ T, v.2.1 ≠ a := by
      intro T hT
      have hcard : (T.image (fun v => v.2.1)).card < (Finset.univ : Finset (Fin (d + 1))).card := by
        have hle : (T.image (fun v => v.2.1)).card ≤ T.card := Finset.card_image_le
        have hTd : T.card ≤ d := (Finset.mem_filter.mp hT).2
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨a, fun v hv heq => ha ?_⟩
      exact Finset.mem_image.mpr ⟨v, hv, heq⟩
    let owner : Finset (Fin N × Fin (d + 1) × Fin K) → Fin (d + 1) :=
      fun T => if hT : T ∈ monomials then Classical.choose (hmiss T hT) else ⟨0, by omega⟩
    have howner : ∀ T ∈ monomials, ∀ v ∈ T, v.2.1 ≠ owner T := by
      intro T hT
      simp only [owner, hT, ↓reduceDIte]
      exact Classical.choose_spec (hmiss T hT)
    let g : ∀ a : Fin (d + 1),
        (Fin N → { b : Fin (d + 1) // b ≠ a } → Fin K → Bool) → Multiplicative A :=
      fun a z => Multiplicative.ofAdd (
        ∑ T ∈ monomials.filter (fun T => owner T = a),
          if (∀ v ∈ T, ∀ h : v.2.1 ≠ a, z v.1 ⟨v.2.1, h⟩ v.2.2 = true) then coeff T else 0)
    refine ⟨g, {Multiplicative.ofAdd c}, by simp, ?_⟩
    intro y
    have hlist_prod :
        (List.ofFn fun a : Fin (d + 1) => g a (omitGlobalPlayer a y)).prod =
          Multiplicative.ofAdd (∑ a : Fin (d + 1),
            ∑ T ∈ monomials.filter (fun T => owner T = a),
              if (∀ v ∈ T, ∀ h : v.2.1 ≠ a,
                omitGlobalPlayer a y v.1 ⟨v.2.1, h⟩ v.2.2 = true) then coeff T else 0) := by
      rw [Fin.prod_ofFn, ofAdd_sum]
    have hinner : ∀ a : Fin (d + 1),
        (∑ T ∈ monomials.filter (fun T => owner T = a),
          if (∀ v ∈ T, ∀ h : v.2.1 ≠ a,
            omitGlobalPlayer a y v.1 ⟨v.2.1, h⟩ v.2.2 = true) then coeff T else 0) =
        (∑ T ∈ monomials.filter (fun T => owner T = a),
          if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) := by
      intro a
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTm : T ∈ monomials := (Finset.mem_filter.mp hT).1
      have hTa : owner T = a := (Finset.mem_filter.mp hT).2
      have hcond : (∀ v ∈ T, ∀ h : v.2.1 ≠ a, omitGlobalPlayer a y v.1 ⟨v.2.1, h⟩ v.2.2 = true) ↔
          (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) := by
        constructor
        · intro h v hv
          have hne : v.2.1 ≠ a := hTa ▸ howner T hTm v hv
          exact h v hv hne
        · intro h v hv _
          exact h v hv
      exact if_congr hcond rfl rfl
    have hsum_eq :
        (∑ a : Fin (d + 1),
          ∑ T ∈ monomials.filter (fun T => owner T = a),
            if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) =
        ∑ T ∈ monomials, if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0 := by
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hlist_prod]
    simp_rw [hinner]
    rw [hsum_eq]
    simp only [P, Finset.mem_singleton, Equiv.apply_eq_iff_eq]

/-! ### 4. Section 3: Total Monomial Count of Lifted Vertex-Parity Polynomials -/

private lemma mvPoly_support_sub_card_le {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  calc (p - q).support.card
      ≤ (p.support ∪ q.support).card := Finset.card_le_card (by
        intro m hm
        simp only [MvPolynomial.mem_support_iff, Finset.mem_union] at hm ⊢
        by_contra h
        push Not at h
        rw [MvPolynomial.coeff_sub, h.1, h.2, sub_self] at hm
        exact hm rfl)
    _ ≤ p.support.card + q.support.card := Finset.card_union_le _ _

private lemma mvPoly_support_sum_card_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc (f a + ∑ x ∈ s, f x).support.card
        ≤ (f a).support.card + (∑ x ∈ s, f x).support.card :=
          (Finset.card_le_card MvPolynomial.support_add).trans (Finset.card_union_le _ _)
      _ ≤ (f a).support.card + ∑ x ∈ s, (f x).support.card := Nat.add_le_add_left ih _

private lemma mvPoly_prod_X_support_card_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ R)).support.card ≤ 1 := by
  have hprod : (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ R)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hprod]
  exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)

theorem sec_3_tseitin_vertex_parity_size_proved
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (σ : V → Bool) (r0 K N : ℕ) (hK : 1 ≤ K) (eEquiv : EdgeType G ≃ Fin N) :
    3 * Fintype.card V = 2 * N ∧
    ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ (3 * K + 1) * Fintype.card V ∧
    ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ 3 * K * N := by
  have hdeg : ∀ v : V, G.degree v = 3 := by
    intro v
    have h1 : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, hreg v]
  have hhandshake : 3 * Fintype.card V = 2 * N := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hcardE : G.edgeFinset.card = N := by
      have h1 : Fintype.card (EdgeType G) = N := by simpa using Fintype.card_congr eEquiv
      have h2 : Fintype.card (EdgeType G) = G.edgeFinset.card := by
        simp [EdgeType, SimpleGraph.edgeFinset]
      omega
    simp_rw [hdeg] at hsum
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardE] at hsum
    linarith
  have hinc_card : ∀ v : V, (incidentEdges G v).card = 3 := by
    intro v
    have hbij : (incidentEdges G v).card = (Finset.univ.filter (G.Adj v)).card := by
      refine Finset.card_bij (fun (e : EdgeType G) _ =>
          if h : v ∈ (e.1 : Sym2 V) then Sym2.Mem.other h else v) ?_ ?_ ?_
      · intro e he
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [he, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : s(v, Sym2.Mem.other he) ∈ G.edgeSet := by
          rw [Sym2.other_spec he]; exact SimpleGraph.mem_edgeFinset.mp e.2
        exact G.mem_edgeSet.mp hmem
      · intro e₁ he₁ e₂ he₂ heq
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        simp only [he₁, he₂, ↓reduceDIte] at heq
        apply Subtype.ext
        rw [← Sym2.other_spec he₁, ← Sym2.other_spec he₂, heq]
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hw⟩, ?_, ?_⟩
        · simp [incidentEdges]
        · have hv : v ∈ s(v, w) := by simp
          simp only [hv, ↓reduceDIte]
          have hspec : s(v, Sym2.Mem.other hv) = s(v, w) := Sym2.other_spec hv
          exact (Sym2.eq_iff.mp hspec).elim (fun h => h.2) (fun h => h.2.trans h.1)
    rw [hbij, hreg v]
  have hv_card : ∀ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ 3 * K + 1 := by
    intro v
    unfold tseitinGIPPoly
    have hC_le : (MvPolynomial.C (if σ v then (1 : ZMod 2) else 0) :
        MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)).support.card ≤ 1 := by
      rw [MvPolynomial.C_apply]
      exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    have hstep1 := (mvPoly_support_sub_card_le
      (∑ e ∈ incidentEdges G v, ∑ j : Fin K,
        ∏ a : Fin r0, (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)))
      (MvPolynomial.C (if σ v then (1 : ZMod 2) else 0))).trans (Nat.add_le_add_left hC_le _)
    have hstep2 := mvPoly_support_sum_card_le (incidentEdges G v)
      (fun e => ∑ j : Fin K, ∏ a : Fin r0,
        (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)))
    have hstep3 : ∀ e ∈ incidentEdges G v,
        (∑ j : Fin K, ∏ a : Fin r0,
          (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2))).support.card ≤ K := by
      intro e _
      have h1 := mvPoly_support_sum_card_le (Finset.univ : Finset (Fin K))
        (fun j => ∏ a : Fin r0,
          (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)))
      have h2 : (∑ j : Fin K, (∏ a : Fin r0,
          (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2))).support.card) ≤
          ∑ _j : Fin K, 1 :=
        Finset.sum_le_sum fun j _ => mvPoly_prod_X_support_card_le Finset.univ (fun a : Fin r0 => (e, a, j))
      have h3 : (∑ _j : Fin K, 1) = K := by simp
      omega
    have hstep4 : (∑ e ∈ incidentEdges G v, (∑ j : Fin K, ∏ a : Fin r0,
        (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2))).support.card) ≤
        3 * K := by
      calc _ ≤ ∑ _e ∈ incidentEdges G v, K := Finset.sum_le_sum hstep3
        _ = 3 * K := by rw [Finset.sum_const, smul_eq_mul, hinc_card v]
    omega
  have htot : ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card ≤ (3 * K + 1) * Fintype.card V := by
    calc ∑ v : V, (tseitinGIPPoly G σ r0 K v).support.card
        ≤ ∑ _v : V, (3 * K + 1) := Finset.sum_le_sum fun v _ => hv_card v
      _ = (3 * K + 1) * Fintype.card V := by simp [mul_comm]
  refine ⟨hhandshake, htot, ?_⟩
  nlinarith

/-! ### 5. Theorem 1.2(b): Explicit-Constant Asymptotic Specialization -/

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx4 : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hx4
  rw [Real.log_rpow hx] at h1
  linarith

private lemma logb_two_sq_le_40_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.logb 2 x) ^ 2 ≤ 40 * x ^ ((1 : ℝ) / 2) := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := log_le_four_rpow_quarter hx0
  have hlb_le : Real.logb 2 x ≤ (4 / 0.69) * x ^ ((1 : ℝ) / 4) := by
    rw [Real.logb]
    calc Real.log x / Real.log 2
        ≤ (4 * x ^ ((1 : ℝ) / 4)) / 0.69 :=
          div_le_div₀ (by positivity) hlog_le (by norm_num) hlog2
      _ = (4 / 0.69) * x ^ ((1 : ℝ) / 4) := by ring
  have hlb_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hsq : (Real.logb 2 x) ^ 2 ≤ ((4 / 0.69) * x ^ ((1 : ℝ) / 4)) ^ 2 :=
    sq_le_sq' (by linarith) hlb_le
  have hrpow : (x ^ ((1 : ℝ) / 4)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hconst : (4 / 0.69 : ℝ) ^ 2 ≤ 40 := by norm_num
  have hsq_eq : ((4 / 0.69) * x ^ ((1 : ℝ) / 4)) ^ 2 =
      (4 / 0.69) ^ 2 * (x ^ ((1 : ℝ) / 4)) ^ 2 := by ring
  calc (Real.logb 2 x) ^ 2
      ≤ (4 / 0.69) ^ 2 * (x ^ ((1 : ℝ) / 4)) ^ 2 := by linarith
    _ = (4 / 0.69) ^ 2 * x ^ ((1 : ℝ) / 2) := by rw [hrpow]
    _ ≤ 40 * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hconst (by positivity)

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases h1 : m = 1
  · subst h1; simp
  · have hge2 : 2 ≤ m := by omega
    have hpos : 0 < Nat.clog 2 m := by
      have : Nat.clog 2 2 ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hge2
      norm_num at this; omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (Nat.sub_lt hpos Nat.one_pos)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlb : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
      have heq : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 m - 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [heq]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hltR
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private lemma bGT_asymp_bound {a K S_LTF T_dl N : ℕ} {L : ℝ}
    (hL6 : (6 : ℝ) ≤ L) (hN64 : (64 : ℝ) ≤ (N : ℝ)) (hL_def : L = Real.logb 2 (N : ℝ))
    (hK_le_N2 : ((K + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2)
    (hS0 : S_LTF ≠ 0) (hSLTF_le : S_LTF ≤ N)
    (hTdl_pos : 1 ≤ T_dl) (hTdl : (T_dl : ℝ) ≤ (N : ℝ) ^ a) :
    (bGT (K + 1) (1 / (24 * (S_LTF : ℝ) * (T_dl : ℝ))) : ℝ) ≤
      (3 * (a : ℝ) + 24) * L ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLpos : 0 < L := by linarith
  have hSpos : (0 : ℝ) < (S_LTF : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
  have hTpos : (0 : ℝ) < (T_dl : ℝ) := by exact_mod_cast hTdl_pos
  set R : ℕ := Nat.clog 2 (K + 1 + 1)
  set arg : ℝ := (R : ℝ) / (1 / (24 * (S_LTF : ℝ) * (T_dl : ℝ)))
  set r : ℕ := Nat.ceil (Real.logb 2 arg)
  have hR_le : (R : ℝ) ≤ 3 * L := by
    have h1 := nat_clog_two_le_logb_add_one (show 1 ≤ K + 1 + 1 by omega)
    have hlogK : Real.logb 2 ((K + 1 + 1 : ℕ) : ℝ) ≤ 2 * L := by
      calc Real.logb 2 ((K + 1 + 1 : ℕ) : ℝ)
          ≤ Real.logb 2 ((N : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (by simpa [add_assoc] using hK_le_N2)
        _ = 2 * L := by rw [Real.logb_pow, hL_def]; push_cast; ring
    linarith
  have hR_le_N : (R : ℝ) ≤ (N : ℝ) := by
    have hlog24 : Real.log 24 ≤ 4 := by
      have h24 : (24 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have hl := Real.log_le_log (by norm_num) h24
      rw [Real.log_pow] at hl
      push_cast at hl
      have hlt2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) / 6 := by
      have h5 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 24 by linarith)
      have h6 : Real.log (N : ℝ) = Real.log ((N : ℝ) / 24) + Real.log 24 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]; ring_nf
      linarith
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hLle : L ≤ (N : ℝ) / 3 := by
      rw [hL_def, Real.logb]
      calc Real.log (N : ℝ) / Real.log 2
          ≤ ((N : ℝ) / 6) / 0.69 :=
            div_le_div₀ (by positivity) hlogN (by norm_num) hlog2
        _ = (50 / 207 : ℝ) * (N : ℝ) := by ring
        _ ≤ (1 / 3 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hNpos.le
        _ = (N : ℝ) / 3 := by ring
    linarith
  have harg_eq : arg = (R : ℝ) * (24 * (S_LTF : ℝ) * (T_dl : ℝ)) := by
    dsimp only [arg]
    rw [div_div_eq_mul_div, div_one]
  have harg_le : arg ≤ (32 : ℝ) * (N : ℝ) ^ (a + 2) := by
    rw [harg_eq]
    have hSLTF_R : (S_LTF : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSLTF_le
    have hpow : (N : ℝ) ^ (a + 2) = (N : ℝ) * (N : ℝ) * (N : ℝ) ^ a := by
      rw [pow_add, pow_two]; ring
    rw [hpow]
    have hprod1 : (R : ℝ) * (S_LTF : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul hR_le_N hSLTF_R (Nat.cast_nonneg _) hNpos.le
    have hprod2 : (R : ℝ) * (S_LTF : ℝ) * (T_dl : ℝ) ≤ ((N : ℝ) * (N : ℝ)) * (N : ℝ) ^ a :=
      mul_le_mul hprod1 hTdl (Nat.cast_nonneg _) (by positivity)
    have hnn : 0 ≤ ((N : ℝ) * (N : ℝ)) * (N : ℝ) ^ a := by positivity
    linarith
  have hlog_arg : Real.logb 2 arg ≤ ((a : ℝ) + 2) * L + 5 := by
    by_cases hR0 : R = 0
    · have : arg = 0 := by rw [harg_eq, hR0]; simp
      rw [this, Real.logb_zero]
      positivity
    · have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
      have harg_pos : 0 < arg := by rw [harg_eq]; positivity
      calc Real.logb 2 arg
          ≤ Real.logb 2 ((32 : ℝ) * (N : ℝ) ^ (a + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le
        _ = Real.logb 2 (32 : ℝ) + Real.logb 2 ((N : ℝ) ^ (a + 2)) :=
            Real.logb_mul (by norm_num) (by positivity)
        _ = 5 + ((a + 2 : ℕ) : ℝ) * L := by
            have h32 : Real.logb 2 (32 : ℝ) = 5 := by
              have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
              rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
              norm_num
            rw [h32, Real.logb_pow, hL_def]
        _ = ((a : ℝ) + 2) * L + 5 := by push_cast; ring
  have hr_le : (r : ℝ) ≤ ((a : ℝ) + 2) * L + 6 := by
    by_cases hnn : 0 ≤ Real.logb 2 arg
    · have := Nat.ceil_lt_add_one hnn
      linarith
    · push Not at hnn
      have hr0 : r = 0 := Nat.ceil_eq_zero.mpr hnn.le
      rw [hr0]; simp only [Nat.cast_zero]; positivity
  have hbgt_eq : (bGT (K + 1) (1 / (24 * (S_LTF : ℝ) * (T_dl : ℝ))) : ℝ) =
      (R : ℝ) * ((r : ℝ) + 1) + 1 := by
    unfold bGT
    push_cast
    rfl
  rw [hbgt_eq]
  have hprod : (R : ℝ) * ((r : ℝ) + 1) ≤ (3 * L) * (((a : ℝ) + 2) * L + 7) :=
    mul_le_mul hR_le (by linarith) (by positivity) (by positivity)
  nlinarith

theorem thm_1_2_b_ltf_asymptotic_proved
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
                (c / 2) * (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ))) := by
  let M : ℝ := max (6 * (a : ℝ) + 48) (4 * (b : ℝ))
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c : ℝ := min (η / 27) (min 1 (C / (2 * M)))
  have hcpos : 0 < c := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let N₀ : ℕ := max 64 (max (Nat.ceil (9 / η))
    (max (Nat.ceil ((40 * C + 4) ^ 2)) (Nat.ceil ((4 * (a : ℝ) + 24) / C))))
  refine ⟨c, N₀, hcpos, by omega, ?_⟩
  intro V _ G hconn hreg hexp σ hσ N hN eEquiv Q K pf hTdl
  have hN64_nat : 64 ≤ N := le_trans (le_max_left _ _) hN
  have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64_nat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set L : ℝ := Real.logb 2 (N : ℝ) with hL_def
  have hL6 : (6 : ℝ) ≤ L := by
    have h64 : Real.logb 2 (64 : ℝ) = 6 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    rw [hL_def, ← h64]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hN64
  have hLpos : 0 < L := by linarith
  have hQ : 2 ≤ Q := by
    have hN2 : 2 ≤ N := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ N ^ 1 := Nat.pow_le_pow_left hN2 1
      _ ≤ N ^ b := Nat.pow_le_pow_right (by omega) hb
  have hK_real : C * (N : ℝ) * L ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK : 1 ≤ K := by
    have hpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_real
    by_contra h
    have h0 : K = 0 := by omega
    rw [h0] at hpos; simp at hpos
  have hmain := (ProofComplexity.Proofs.FregeSpace.thm_1_2_b_ltf_frege_proved K Q hK hQ).2
    G hconn hreg η hexp σ hσ N (by omega) eEquiv
  rcases hmain.1 pf with hax | hgate
  · left
    have hNη : 9 / η ≤ (N : ℝ) := by
      have hle : Nat.ceil (9 / η) ≤ N :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have hηN : 9 ≤ η * (N : ℝ) := by
      have := (div_le_iff₀ hη).mp hNη; linarith
    have hDAD : (η / 9) * (N : ℝ) ≤ ((Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1 : ℕ) : ℝ) := by
      have hge1 : 1 ≤ Nat.ceil ((2 * η * (N : ℝ)) / 9) := by
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have := Nat.le_ceil ((2 * η * (N : ℝ)) / 9)
          rw [h0] at this; simp at this; linarith)
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have := Nat.le_ceil ((2 * η * (N : ℝ)) / 9)
      linarith
    have haxR : ((Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1 : ℕ) : ℝ) < 3 * (pf.peakAxSpace : ℝ) := by
      have : Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1 < 3 * pf.peakAxSpace := by omega
      exact_mod_cast this
    have hc_le : c ≤ η / 27 := min_le_left _ _
    nlinarith
  · right
    suffices hcomb : c * (N : ℝ) * L ^ 2 ≤
        (pf.peakGateSpace₁ : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L by
      refine ⟨hcomb, ?_⟩
      intro hSlin
      have hsub : (c / 2) * (N : ℝ) * L ^ 2 ≤ (pf.peakGateSpace₁ : ℝ) * L ^ 2 := by
        have hmul : (pf.peakGateSpace₂ : ℝ) * L ≤ (c / 2) * (N : ℝ) * L ^ 2 := by
          have := mul_le_mul_of_nonneg_right hSlin hLpos.le
          linarith
        linarith
      have hL2pos : 0 < L ^ 2 := by positivity
      exact (mul_le_mul_iff_left₀ hL2pos).mp hsub
    by_cases hSLTF_big : N ≤ pf.peakGateSpace₁
    · have hSLTF_R : (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ) := by exact_mod_cast hSLTF_big
      have hc1 : c ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hSlin_nn : 0 ≤ (pf.peakGateSpace₂ : ℝ) * L := by positivity
      have h1 : c * (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ) := by nlinarith
      have h2 : c * (N : ℝ) * L ^ 2 ≤ (pf.peakGateSpace₁ : ℝ) * L ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      linarith
    · push Not at hSLTF_big
      have hNsqrt : 40 * C + 4 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
        have hle : Nat.ceil ((40 * C + 4) ^ 2) ≤ N :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
        have hsq : (40 * C + 4) ^ 2 ≤ (N : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        calc 40 * C + 4 = ((40 * C + 4) ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hsq (by norm_num)
      have hK_le_N2 : ((K + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hceil : (K : ℝ) < C * (N : ℝ) * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
        have hL2 : L ^ 2 ≤ 40 * (N : ℝ) ^ ((1 : ℝ) / 2) := logb_two_sq_le_40_sqrt hN1
        have hprod : (40 * C + 4) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right hNsqrt (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2))
          have hr : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          linarith
        have h3 : (3 : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hN1 (by norm_num)
          nlinarith
        have h1 : C * (N : ℝ) * L ^ 2 ≤ 40 * C * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hL2 (by positivity : 0 ≤ C * (N : ℝ))
          linarith
        have h2 : (40 * C + 4) * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hprod hNpos.le
          linarith
        push_cast
        linarith
      have hTdl_one : 1 ≤ pf.downloadCount := by
        have : Nonempty (GlobalIPInput N K) := ⟨(fun _ _ => false, fun _ _ => false)⟩
        exact (ProofComplexity.Proofs.FregeSpace.refutation_downloadCount_and_peakAxSpace_pos
          (ProofComplexity.Proofs.FregeSpace.twoClassToSingle pf)).1
      have hTdl_pos : (0 : ℝ) < (pf.downloadCount : ℝ) := by exact_mod_cast hTdl_one
      have hlogT : Real.logb 2 (24 * (pf.downloadCount : ℝ)) ≤ (a : ℝ) * L + 5 := by
        have h24 : (24 : ℝ) * (pf.downloadCount : ℝ) ≤ (32 : ℝ) * (N : ℝ) ^ a := by nlinarith
        calc Real.logb 2 (24 * (pf.downloadCount : ℝ))
            ≤ Real.logb 2 ((32 : ℝ) * (N : ℝ) ^ a) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) h24
          _ = Real.logb 2 (32 : ℝ) + Real.logb 2 ((N : ℝ) ^ a) :=
              Real.logb_mul (by norm_num) (by positivity)
          _ = 5 + (a : ℝ) * L := by
              have h32 : Real.logb 2 (32 : ℝ) = 5 := by
                have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
                rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
                norm_num
              rw [h32, Real.logb_pow, hL_def]
          _ = (a : ℝ) * L + 5 := by ring
      have hlogT_small : 2 * Real.logb 2 (24 * (pf.downloadCount : ℝ)) ≤ (C / 2) * (N : ℝ) * L ^ 2 := by
        have hNa : (4 * (a : ℝ) + 24) / C ≤ (N : ℝ) := by
          have hle : Nat.ceil ((4 * (a : ℝ) + 24) / C) ≤ N :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        have hCN : 4 * (a : ℝ) + 24 ≤ C * (N : ℝ) := by
          have := (div_le_iff₀ hC).mp hNa; linarith
        have hCNL2 : (4 * (a : ℝ) + 24) * L ^ 2 ≤ C * (N : ℝ) * L ^ 2 :=
          mul_le_mul_of_nonneg_right hCN (sq_nonneg L)
        have haL : (a : ℝ) * L ≤ (a : ℝ) * L ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hL6]) (Nat.cast_nonneg a)
        nlinarith [hL6, hCNL2, haL, hlogT]
      have hclogQ : (Nat.clog 2 Q : ℝ) ≤ 2 * (b : ℝ) * L := by
        have h1 := nat_clog_two_le_logb_add_one (show 1 ≤ Q by omega)
        have hlogQ : Real.logb 2 (Q : ℝ) = (b : ℝ) * L := by
          simp only [Q, Nat.cast_pow, Real.logb_pow, hL_def]
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        rw [hlogQ] at h1
        nlinarith [hL6]
      set S_LTF := pf.peakGateSpace₁
      set B_LTF : ℕ := if S_LTF = 0 then 0 else
        S_LTF * bGT (K + 1) (1 / (24 * (S_LTF : ℝ) * (pf.downloadCount : ℝ)))
      have hBLTF : (B_LTF : ℝ) ≤ (S_LTF : ℝ) * ((3 * (a : ℝ) + 24) * L ^ 2) := by
        by_cases hS0 : S_LTF = 0
        · simp [B_LTF, hS0]
        · simp only [B_LTF, hS0, ↓reduceIte, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left
            (bGT_asymp_bound hL6 hN64 hL_def hK_le_N2 hS0 hSLTF_big.le hTdl_one hTdl)
            (Nat.cast_nonneg _)
      have hgate' : (C / 2) * (N : ℝ) * L ^ 2 ≤
          2 * (B_LTF : ℝ) + 2 * (pf.peakGateSpace₂ : ℝ) * (Nat.clog 2 Q : ℝ) := by
        linarith [hK_real, hgate, hlogT_small]
      have hM1 : 2 * (3 * (a : ℝ) + 24) ≤ M := by
        have : 6 * (a : ℝ) + 48 ≤ M := le_max_left _ _
        linarith
      have hM2 : 4 * (b : ℝ) ≤ M := le_max_right _ _
      have hupper : 2 * (B_LTF : ℝ) + 2 * (pf.peakGateSpace₂ : ℝ) * (Nat.clog 2 Q : ℝ) ≤
          M * ((S_LTF : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L) := by
        have h1 : 2 * (B_LTF : ℝ) ≤ M * ((S_LTF : ℝ) * L ^ 2) := by
          have := mul_le_mul_of_nonneg_right hM1 (show 0 ≤ (S_LTF : ℝ) * L ^ 2 by positivity)
          linarith [hBLTF]
        have h2 : 2 * (pf.peakGateSpace₂ : ℝ) * (Nat.clog 2 Q : ℝ) ≤
            M * ((pf.peakGateSpace₂ : ℝ) * L) := by
          have h2a := mul_le_mul_of_nonneg_left hclogQ (show 0 ≤ 2 * (pf.peakGateSpace₂ : ℝ) by positivity)
          have h2b := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ (pf.peakGateSpace₂ : ℝ) * L by positivity)
          linarith
        linarith
      have hdiv : (C / (2 * M)) * (N : ℝ) * L ^ 2 ≤
          (S_LTF : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L := by
        have hle : (C / 2) * (N : ℝ) * L ^ 2 ≤
            M * ((S_LTF : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L) :=
          le_trans hgate' hupper
        have hdiv' := (div_le_iff₀ hMpos).mpr (by linarith : (C / 2) * (N : ℝ) * L ^ 2 ≤
          ((S_LTF : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L) * M)
        calc (C / (2 * M)) * (N : ℝ) * L ^ 2
            = ((C / 2) * (N : ℝ) * L ^ 2) / M := by ring
          _ ≤ (S_LTF : ℝ) * L ^ 2 + (pf.peakGateSpace₂ : ℝ) * L := hdiv'
      have hc_le : c ≤ C / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hc_le (show 0 ≤ (N : ℝ) * L ^ 2 by positivity)
      linarith

/-! ### 6. Lemma 4.1: Any Compact Spectrahedron with Two Distinct Points Admits a Readout -/

theorem lem_4_1_compact_two_points_readout_proved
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
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, X₁ i₀ ≠ X₂ i₀ := Function.ne_iff.mp hne
  have hcont : ContinuousOn (fun X : I → ℝ => X i₀) S.feasible :=
    (continuous_apply i₀).continuousOn
  have hne_set : S.feasible.Nonempty := ⟨X₁, hX₁⟩
  obtain ⟨Xneg, hXneg, hmin⟩ := hcomp.exists_isMinOn hne_set hcont
  obtain ⟨Xpos, hXpos, hmax⟩ := hcomp.exists_isMaxOn hne_set hcont
  have hle1 : Xneg i₀ ≤ X₁ i₀ := hmin hX₁
  have hle2 : X₁ i₀ ≤ Xpos i₀ := hmax hX₁
  have hle3 : Xneg i₀ ≤ X₂ i₀ := hmin hX₂
  have hle4 : X₂ i₀ ≤ Xpos i₀ := hmax hX₂
  have hlt : Xneg i₀ < Xpos i₀ := by
    apply lt_of_le_of_ne (le_trans hle1 hle2)
    intro heq
    have h1 : X₁ i₀ = Xneg i₀ := le_antisymm (heq ▸ hle2) hle1
    have h2 : X₂ i₀ = Xneg i₀ := le_antisymm (heq ▸ hle4) hle3
    exact hi₀ (h1.trans h2.symm)
  have hdiff_pos : 0 < Xpos i₀ - Xneg i₀ := sub_pos.mpr hlt
  let t : AffineReadout I :=
    ⟨-(Xpos i₀ + Xneg i₀) / (Xpos i₀ - Xneg i₀),
     fun j => if j = i₀ then 2 / (Xpos i₀ - Xneg i₀) else 0⟩
  have heval : ∀ X : I → ℝ, t.eval X = (2 * X i₀ - (Xpos i₀ + Xneg i₀)) / (Xpos i₀ - Xneg i₀) := by
    intro X
    simp only [AffineReadout.eval, t]
    rw [Finset.sum_eq_single i₀]
    · simp only [ite_true]; ring
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have ht_bounds : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1 := by
    intro X hX
    rw [heval X]
    have hlo : Xneg i₀ ≤ X i₀ := hmin hX
    have hhi : X i₀ ≤ Xpos i₀ := hmax hX
    constructor
    · rw [le_div_iff₀ hdiff_pos]; linarith
    · rw [div_le_iff₀ hdiff_pos]; linarith
  have htpos : t.eval Xpos = 1 := by
    rw [heval Xpos]; field_simp [hdiff_pos.ne']; ring
  have htneg : t.eval Xneg = -1 := by
    rw [heval Xneg]; field_simp [hdiff_pos.ne']; ring
  refine ⟨t, Xpos, Xneg, ht_bounds, hXpos, hXneg, htpos, htneg, ?_⟩
  intro V _ G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hA ε hε
  exact ProofComplexity.Proofs.Positivstellensatz.lem_4_1_spectrahedral_pullback_proved
    S hcomp t ht_bounds Xpos Xneg hXpos hXneg htpos htneg
    G hconn hreg heven hn4 η hexp hηn σ hσ m hm Av lam0 hlam0 hA ε hε

/-! ### 7. Section 5: Connectivity of `C_{2m+1} □ Q_d` and `C_{2m+1} □ K_{2s+1}` -/

theorem boxProd_connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) : (boxProd G H).Connected := by
  haveI : Nonempty (V × W) := ⟨⟨hG.nonempty.some, hH.nonempty.some⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  let hhomG : G →g boxProd G H :=
    { toFun := fun u => (u, w₁)
      map_rel' := fun h => Or.inr ⟨rfl, h⟩ }
  let hhomH : H →g boxProd G H :=
    { toFun := fun w => (u₂, w)
      map_rel' := fun h => Or.inl ⟨rfl, h⟩ }
  have h1 : (boxProd G H).Reachable (u₁, w₁) (u₂, w₁) := by
    obtain ⟨p⟩ := hG.preconnected u₁ u₂
    exact ⟨p.map hhomG⟩
  have h2 : (boxProd G H).Reachable (u₂, w₁) (u₂, w₂) := by
    obtain ⟨q⟩ := hH.preconnected w₁ w₂
    exact ⟨q.map hhomH⟩
  exact h1.trans h2

theorem oddCycleGraph_connected (m : ℕ) (hm : 1 ≤ m) : (oddCycleGraph m).Connected := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have : Fact (1 < 2 * m + 1) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have hval := congr_arg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hval
    omega
  have h0 : ∀ a : ZMod (2 * m + 1), (oddCycleGraph m).Reachable 0 a := by
    intro a
    have hnat : ∀ k : ℕ, (oddCycleGraph m).Reachable 0 (k : ZMod (2 * m + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hadj : (oddCycleGraph m).Adj (k : ZMod (2 * m + 1)) ((k + 1 : ℕ) : ZMod (2 * m + 1)) := by
          refine ⟨?_, Or.inl (by push_cast; rfl)⟩
          intro h
          have : (0 : ZMod (2 * m + 1)) = 1 := by
            have h' : (k : ZMod (2 * m + 1)) + 0 = (k : ZMod (2 * m + 1)) + 1 := by
              simpa [Nat.cast_add, Nat.cast_one] using h
            exact add_left_cancel h'
          exact h1ne0 this.symm
        exact ih.trans hadj.reachable
    simpa [ZMod.natCast_zmod_val] using hnat a.val
  haveI : Nonempty (ZMod (2 * m + 1)) := ⟨0⟩
  exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)

theorem hypercubeGraph_connected (d : ℕ) : (hypercubeGraph d).Connected := by
  haveI : Nonempty (Fin d → Bool) := ⟨fun _ => false⟩
  refine SimpleGraph.Connected.mk ?_
  suffices ∀ (k : ℕ) (x y : Fin d → Bool),
      (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card = k →
      (hypercubeGraph d).Reachable x y by
    intro x y
    exact this _ x y rfl
  intro k
  induction k with
  | zero =>
    intro x y hk
    have hxy : x = y := by
      ext i
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j : Fin d => x j ≠ y j) := by simp [hne]
      have hpos : 0 < (Finset.univ.filter (fun j : Fin d => x j ≠ y j)).card :=
        Finset.card_pos.mpr ⟨i, hi⟩
      omega
    subst hxy; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro x y hk
    have hne : (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_ne : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀).2
    let x' : Fin d → Bool := Function.update x i₀ (y i₀)
    have hadj : (hypercubeGraph d).Adj x x' := by
      show (Finset.univ.filter (fun i : Fin d => x i ≠ x' i)).card = 1
      have hset : Finset.univ.filter (fun i : Fin d => x i ≠ x' i) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x']
        by_cases hi : i = i₀
        · subst hi; simp [hi₀_ne]
        · simp [Function.update_of_ne hi, hi]
      rw [hset, Finset.card_singleton]
    have hcard' : (Finset.univ.filter (fun i : Fin d => x' i ≠ y i)).card = k := by
      have hset : Finset.univ.filter (fun i : Fin d => x' i ≠ y i) =
          (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).erase i₀ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi, hi]
      rw [hset, Finset.card_erase_of_mem hi₀, hk]
      omega
    exact hadj.reachable.trans (ih x' y hcard')

theorem oddCliqueGraph_connected (s : ℕ) : (oddCliqueGraph s).Connected := by
  haveI : Nonempty (Fin (2 * s + 1)) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_cases h : u = v
  · subst h; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable h

theorem boxProd_oddCycle_hypercube_connected (m d : ℕ) (hm : 1 ≤ m) :
    (boxProd (oddCycleGraph m) (hypercubeGraph d)).Connected :=
  boxProd_connected (oddCycleGraph_connected m hm) (hypercubeGraph_connected d)

theorem boxProd_oddCycle_oddClique_connected (m s : ℕ) (hm : 1 ≤ m) :
    (boxProd (oddCycleGraph m) (oddCliqueGraph s)).Connected :=
  boxProd_connected (oddCycleGraph_connected m hm) (oddCliqueGraph_connected s)

theorem thm_1_4_a_cycle_hypercube_with_conn_proved (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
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
  ⟨boxProd_oddCycle_hypercube_connected m d hm,
   ProofComplexity.Proofs.XORBell.CycleHypercube.thm_1_4_a_cycle_hypercube_proved m d hm hd⟩

theorem thm_1_4_b_cycle_clique_with_conn_proved (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s) :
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
  ⟨boxProd_oddCycle_oddClique_connected m s hm,
   ProofComplexity.Proofs.XORBell.CycleClique.thm_1_4_b_cycle_clique_proved m s hm hs
     (ProofComplexity.Proofs.XORBell.OddCliqueSoS.grigorievLaurentKnapsack_proved s hs)
     (ProofComplexity.Proofs.XORBell.OddCliqueSoS.fsp16OddCliqueSoS_proved s hs)⟩

/-! ### 8. Section 5: Relative Gap `(β_Q - β_C) / β_C → 0` on `C_{2m+1} □ Q_d` -/

theorem sec_5_relative_gap_tendsto_zero_proved (m : ℕ) (hm : 1 ≤ m) :
    (∀ d : ℕ, 2 ≤ d →
      let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
      1 / (10 * (d : ℝ) * (m : ℝ)) ≤ (betaQ H - betaC H) / betaC H ∧
      (betaQ H - betaC H) / betaC H ≤ 1 / ((d : ℝ) * (m : ℝ))) ∧
    Filter.Tendsto
      (fun d : ℕ =>
        let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
        (betaQ H - betaC H) / betaC H)
      Filter.atTop (nhds 0) := by
  have hbounds : ∀ d : ℕ, 2 ≤ d →
      let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
      1 / (10 * (d : ℝ) * (m : ℝ)) ≤ (betaQ H - betaC H) / betaC H ∧
      (betaQ H - betaC H) / betaC H ≤ 1 / ((d : ℝ) * (m : ℝ)) := by
    intro d hd
    have hthm := ProofComplexity.Proofs.XORBell.CycleHypercube.thm_1_4_a_cycle_hypercube_proved m d hm hd
    rcases hthm with ⟨hbC, hbQ, _, hgap, _⟩
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdm_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) := by positivity
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h2dm : (0 : ℝ) < (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) := by positivity
    have hbC_pos : 0 < betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) := by
      rw [hbC]; positivity
    have hcos : Real.cos (Real.pi / (2 * (m : ℝ) + 1)) ≤ 1 := Real.cos_le_one _
    have hbC_hi : betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) ≤
        (2 : ℝ) ^ d * (10 * (d : ℝ) * (m : ℝ)) := by
      rw [hbC]
      have hlin : 2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ) ≤ 10 * (d : ℝ) * (m : ℝ) := by
        nlinarith [hmR, hdR]
      exact mul_le_mul_of_nonneg_left hlin h2d.le
    have hbC_lo : (2 : ℝ) ^ d * (4 * (d : ℝ) * (m : ℝ)) ≤
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) := by
      rw [hbC]
      have hlin : 4 * (d : ℝ) * (m : ℝ) ≤ 2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ) := by
        nlinarith [hmR, hdR]
      exact mul_le_mul_of_nonneg_left hlin h2d.le
    have hgap_hi : betaQ (boxProd (oddCycleGraph m) (hypercubeGraph d)) -
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) ≤ 4 * (2 : ℝ) ^ d := by
      rw [hbQ, hbC]
      have h1 : (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) * (2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) ≤
          (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) h2dm.le
      linarith
    constructor
    · rw [div_le_div_iff₀ (by positivity) hbC_pos, one_mul]
      have h1 : (2 : ℝ) ^ d * (10 * (d : ℝ) * (m : ℝ)) ≤
          (betaQ (boxProd (oddCycleGraph m) (hypercubeGraph d)) -
            betaC (boxProd (oddCycleGraph m) (hypercubeGraph d))) * (10 * (d : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans hbC_hi h1
    · rw [div_le_div_iff₀ hbC_pos hdm_pos, one_mul]
      have h1 : (betaQ (boxProd (oddCycleGraph m) (hypercubeGraph d)) -
          betaC (boxProd (oddCycleGraph m) (hypercubeGraph d))) * ((d : ℝ) * (m : ℝ)) ≤
          4 * (2 : ℝ) ^ d * ((d : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hgap_hi hdm_pos.le
      linarith
  refine ⟨hbounds, ?_⟩
  have hzero : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds
  have hhi : Filter.Tendsto (fun d : ℕ => 1 / ((d : ℝ) * (m : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℕ => ((m : ℝ)⁻¹) * ((d : ℝ)⁻¹)) Filter.atTop
        (nhds (((m : ℝ)⁻¹) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [one_div, mul_inv_rev] using h1
  have hev : ∀ᶠ d : ℕ in Filter.atTop,
      (0 : ℝ) ≤ (betaQ (boxProd (oddCycleGraph m) (hypercubeGraph d)) -
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d))) /
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) ∧
      (betaQ (boxProd (oddCycleGraph m) (hypercubeGraph d)) -
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d))) /
        betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) ≤ 1 / ((d : ℝ) * (m : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun d hd => ?_⟩
    have hb := hbounds d hd
    have hpos : (0 : ℝ) ≤ 1 / (10 * (d : ℝ) * (m : ℝ)) := by positivity
    exact ⟨le_trans hpos hb.1, hb.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hhi
    (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

end ProofComplexity.Proofs.Supplement
