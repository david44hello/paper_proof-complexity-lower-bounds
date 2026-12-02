/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.XORBell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# 1D Odd-Cycle Discrete Fourier `SoS_2` and Trigonometric Bounds (`XORBell/OddCycleFourier.lean`)

Proves:
1. Root-of-unity sum `∑_{k=0}^{N-1} exp(2π i r k / N) = 0` for `N ∤ r` (and `= N` for `N ∣ r`).
2. 1D odd-cycle Laplacian `SoS_2` certificate:
   `(2 + 2 cos(π / (2m + 1))) * ∑_{k : ZMod (2m + 1)} X_k^2 - ∑_k (X_k - X_{k+1})^2`
   is a sum of squares of degree-`≤ 1` polynomials in `MvPolynomial (ZMod (2m + 1)) ℝ`.
3. Odd-cycle spectral gap inequalities:
   `1 ≤ 4 - 2 (2m + 1) (1 - cos(π / (2m + 1)))` for all `m ≥ 1`, and `> 2` for `m ≥ 2`.
-/

open scoped Classical

namespace ProofComplexity.Proofs.XORBell

/-! ### 1. Complex Root-of-Unity Orthogonality -/

/-- `exp(2π i r / N) = 1` iff `N ∣ r` (for `N > 0`, `r : ℤ`). -/
lemma cexp_two_pi_I_div_eq_one_iff (N : ℕ) (hN : 0 < N) (r : ℤ) :
    Complex.exp ((2 * Real.pi * Complex.I) * ((r : ℂ) / (N : ℂ))) = 1 ↔ (N : ℤ) ∣ r := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have h1 : (r : ℂ) / (N : ℂ) = (k : ℂ) := by
      have hk' : (2 * Real.pi * Complex.I : ℂ) * ((r : ℂ) / (N : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I : ℂ) * ((r : ℂ) / (N : ℂ))
            = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
      exact mul_left_cancel₀ hpi hk'
    have h2 : (r : ℂ) = (N : ℂ) * (k : ℂ) := by
      rw [div_eq_iff hN0] at h1
      rw [h1, mul_comm]
    have h3 : (r : ℤ) = (N : ℤ) * k := by exact_mod_cast h2
    exact ⟨k, h3⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    push_cast
    field_simp [hN0]

/-- Geometric sum of roots of unity over `Finset.range N`. -/
lemma sum_cexp_roots_of_unity (N : ℕ) (hN : 0 < N) (r : ℤ) :
    (∑ k ∈ Finset.range N, Complex.exp ((2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ r then (N : ℂ) else 0 := by
  set ω : ℂ := Complex.exp ((2 * Real.pi * Complex.I) * ((r : ℂ) / (N : ℂ)))
  have hterm : ∀ k : ℕ,
      Complex.exp ((2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ)) = ω ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · have hω : ω = 1 := (cexp_two_pi_I_div_eq_one_iff N hN r).mpr hdvd
    simp [hω]
  · have hω : ω ≠ 1 := fun h => hdvd ((cexp_two_pi_I_div_eq_one_iff N hN r).mp h)
    have hgeom : ∀ (n : ℕ) (z : ℂ), (z - 1) * ∑ k ∈ Finset.range n, z ^ k = z ^ n - 1 := by
      intro n z
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hg := hgeom N ω
    have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have harg : (N : ℂ) * ((2 * Real.pi * Complex.I) * ((r : ℂ) / (N : ℂ))) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I r
    rw [hωN, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hω)

/-- Real cosine sum over `Finset.range N`. -/
lemma sum_cos_roots_of_unity (N : ℕ) (hN : 0 < N) (r : ℤ) :
    (∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ))) =
      if (N : ℤ) ∣ r then (N : ℝ) else 0 := by
  have h := congr_arg Complex.re (sum_cexp_roots_of_unity N hN r)
  have hlhs : Complex.re (∑ k ∈ Finset.range N,
      Complex.exp ((2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ)) := by
    have hre_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ), Complex.re (∑ k ∈ s, f k) = ∑ k ∈ s, Complex.re (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]
    rw [hre_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at h
  rw [h]
  split_ifs <;> simp

/-- Real sine sum over `Finset.range N` is always `0`. -/
lemma sum_sin_roots_of_unity (N : ℕ) (hN : 0 < N) (r : ℤ) :
    (∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ))) = 0 := by
  have h := congr_arg Complex.im (sum_cexp_roots_of_unity N hN r)
  have hlhs : Complex.im (∑ k ∈ Finset.range N,
      Complex.exp ((2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ))) =
      ∑ k ∈ Finset.range N, Real.sin (2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ)) := by
    have him_sum : ∀ (s : Finset ℕ) (f : ℕ → ℂ), Complex.im (∑ k ∈ s, f k) = ∑ k ∈ s, Complex.im (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]
    rw [him_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (2 * Real.pi * Complex.I) * ((r * (k : ℤ) : ℤ) : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (r : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hlhs] at h
  rw [h]
  split_ifs <;> simp

/-- Angle helper for `ZMod (2 * m + 1)`: `2π * j * (k.val) / (2m + 1)`. -/
noncomputable def cycleAngle (m j : ℕ) (k : ZMod (2 * m + 1)) : ℝ :=
  2 * Real.pi * (j : ℝ) * (k.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ)

lemma cycleAngle_cos_add_one (m j : ℕ) (k : ZMod (2 * m + 1)) :
    Real.cos (cycleAngle m j (k + 1)) =
      Real.cos (cycleAngle m j k + 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hval : ((k + 1).val : ℤ) ≡ (k.val : ℤ) + 1 [ZMOD ((2 * m + 1 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
  have hq' : ((k + 1).val : ℝ) = (k.val : ℝ) + 1 + ((2 * m + 1 : ℕ) : ℝ) * (q : ℝ) := by
    have : ((k + 1).val : ℤ) = (k.val : ℤ) + 1 + ((2 * m + 1 : ℕ) : ℤ) * q := by linarith
    exact_mod_cast this
  have hN0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hangle : cycleAngle m j (k + 1) =
      (cycleAngle m j k + 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) +
        ((j : ℤ) * q : ℤ) * (2 * Real.pi) := by
    unfold cycleAngle
    rw [hq']
    push_cast
    field_simp [hN0]
  rw [hangle, Real.cos_add_int_mul_two_pi]

lemma cycleAngle_sin_add_one (m j : ℕ) (k : ZMod (2 * m + 1)) :
    Real.sin (cycleAngle m j (k + 1)) =
      Real.sin (cycleAngle m j k + 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hval : ((k + 1).val : ℤ) ≡ (k.val : ℤ) + 1 [ZMOD ((2 * m + 1 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hval.symm
  have hq' : ((k + 1).val : ℝ) = (k.val : ℝ) + 1 + ((2 * m + 1 : ℕ) : ℝ) * (q : ℝ) := by
    have : ((k + 1).val : ℤ) = (k.val : ℤ) + 1 + ((2 * m + 1 : ℕ) : ℤ) * q := by linarith
    exact_mod_cast this
  have hN0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hangle : cycleAngle m j (k + 1) =
      (cycleAngle m j k + 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) +
        ((j : ℤ) * q : ℤ) * (2 * Real.pi) := by
    unfold cycleAngle
    rw [hq']
    push_cast
    field_simp [hN0]
  rw [hangle, Real.sin_add_int_mul_two_pi]

/-! ### 2. 1D Real Fourier Identity for Odd Cycles `C_{2m+1}` -/

/-- Exact real Parseval identity on `ZMod (2 * m + 1)` for any real vector `x`. -/
lemma oddCycle_parseval (m : ℕ) (x : ZMod (2 * m + 1) → ℝ) :
    let N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    ∑ k : ZMod (2 * m + 1), x k ^ 2 =
      (1 / N) * (∑ k : ZMod (2 * m + 1), x k) ^ 2 +
      ∑ j ∈ Finset.Icc 1 m,
        (2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                   (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2) := by
  intro N
  have hNpos : 0 < 2 * m + 1 := by omega
  have hN0 : N ≠ 0 := by positivity
  -- Expand RHS as `∑ a, ∑ b, K(a, b) * x a * x b` and show `K(a, b) = if a = b then 1 else 0`!
  have hpair : ∀ a b : ZMod (2 * m + 1),
      (1 / N) + ∑ j ∈ Finset.Icc 1 m, (2 / N) *
        (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
         Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b)) =
      if a = b then 1 else 0 := by
    intro a b
    have hcos_sub : ∀ j : ℕ,
        Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
        Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b) =
        Real.cos (2 * Real.pi * (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℝ) * (j : ℝ) / N) := by
      intro j
      rw [← Real.cos_sub]
      congr 1
      unfold cycleAngle
      dsimp only [N]
      push_cast
      ring
    simp_rw [hcos_sub, ← Finset.mul_sum]
    -- Show `1 + 2 ∑_{j=1}^m cos(2π r j / N) = ∑_{j=0}^{2m} cos(2π r j / N)`!
    set r : ℤ := (a.val : ℤ) - (b.val : ℤ)
    have hsymm : ∑ j ∈ Finset.range (2 * m + 1),
        Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N) =
        1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N) := by
      have hsplit : Finset.range (2 * m + 1) =
          insert 0 (Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union (by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2; omega)]
      have h0 : Real.cos (2 * Real.pi * (r : ℝ) * (0 : ℕ) / N) = 1 := by simp
      have hmirror : ∑ j ∈ Finset.Icc (m + 1) (2 * m),
          Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N) =
          ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N) := by
        refine Finset.sum_bij (fun j _ => (2 * m + 1) - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨(2 * m + 1) - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hcast : (((2 * m + 1) - j : ℕ) : ℝ) = N - (j : ℝ) := by
            have hle : j ≤ 2 * m + 1 := by omega
            simp [N, Nat.cast_sub hle]
          rw [hcast]
          have harg : 2 * Real.pi * (r : ℝ) * (N - (j : ℝ)) / N =
              -(2 * Real.pi * (r : ℝ) * (j : ℝ) / N) + (r : ℤ) * (2 * Real.pi) := by
            field_simp [hN0]; ring
          rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [h0, hmirror]
      ring
    have hsum := sum_cos_roots_of_unity (2 * m + 1) hNpos r
    rw [hsymm] at hsum
    have hdvd_iff : ((2 * m + 1 : ℕ) : ℤ) ∣ r ↔ a = b := by
      have : NeZero (2 * m + 1) := ⟨by omega⟩
      dsimp only [r]
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
      simp [ZMod.natCast_zmod_val, eq_comm]
    simp only [hdvd_iff] at hsum
    have hcalc : (1 / N) + (2 / N) * ∑ j ∈ Finset.Icc 1 m,
        Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N) =
        (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos (2 * Real.pi * (r : ℝ) * (j : ℝ) / N)) / N := by
      ring
    rw [hcalc, hsum]
    split_ifs
    · dsimp only [N]; field_simp [hN0]
    · simp
  -- Now expand RHS quadratic forms and apply `hpair`!
  have hrhs :
      (1 / N) * (∑ k : ZMod (2 * m + 1), x k) ^ 2 +
      ∑ j ∈ Finset.Icc 1 m,
        (2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                   (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2) =
      ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1),
        ((1 / N) + ∑ j ∈ Finset.Icc 1 m, (2 / N) *
          (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
           Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b))) * (x a * x b) := by
    have hsq1 : (1 / N) * (∑ k : ZMod (2 * m + 1), x k) ^ 2 =
        ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1), (1 / N) * (x a * x b) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hsq2 : ∀ j : ℕ,
        (2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                   (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2) =
        ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1),
          ((2 / N) * (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
                      Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b))) * (x a * x b) := by
      intro j
      have hc : (∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 =
          ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1),
            (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b)) * (x a * x b) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hs : (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2 =
          ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1),
            (Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b)) * (x a * x b) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hc, hs, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsq1]
    simp_rw [hsq2]
    rw [Finset.sum_comm (s := Finset.Icc 1 m) (t := Finset.univ)]
    have hcomm : ∑ a : ZMod (2 * m + 1), ∑ j ∈ Finset.Icc 1 m, ∑ b : ZMod (2 * m + 1),
        ((2 / N) * (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
                    Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b))) * (x a * x b) =
        ∑ a : ZMod (2 * m + 1), ∑ b : ZMod (2 * m + 1), ∑ j ∈ Finset.Icc 1 m,
        ((2 / N) * (Real.cos (cycleAngle m j a) * Real.cos (cycleAngle m j b) +
                    Real.sin (cycleAngle m j a) * Real.sin (cycleAngle m j b))) * (x a * x b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, add_mul]
  rw [hrhs]
  simp_rw [hpair]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp [sq]
  · intro b _ hb; simp [Ne.symm hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Spectral diagonalization of the odd-cycle Laplacian quadratic form `∑_k (x_k - x_{k+1})^2`. -/
lemma oddCycle_laplacian_spectral (m : ℕ) (x : ZMod (2 * m + 1) → ℝ) :
    let N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    ∑ k : ZMod (2 * m + 1), (x k - x (k + 1)) ^ 2 =
      ∑ j ∈ Finset.Icc 1 m,
        (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N)) *
        ((2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                    (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2)) := by
  intro N
  have hshift := oddCycle_parseval m (fun k => x k - x (k + 1))
  dsimp only at hshift
  rw [hshift]
  have hzero : ∑ k : ZMod (2 * m + 1), (x k - x (k + 1)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ k : ZMod (2 * m + 1), x (k + 1) = ∑ k : ZMod (2 * m + 1), x k := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m + 1))) x
    rw [hbij, sub_self]
  rw [hzero, zero_pow (by norm_num), mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  set φ : ℝ := 2 * Real.pi * (j : ℝ) / N
  set C := ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k
  set S := ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k
  have hC : ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * (x k - x (k + 1)) =
      (1 - Real.cos φ) * C - Real.sin φ * S := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x (k + 1) =
        ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j (k - 1)) * x k := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m + 1)))
        (fun k => Real.cos (cycleAngle m j (k - 1)) * x k)]
      refine Finset.sum_congr rfl fun k _ => by simp [add_sub_cancel_right]
    have h2 : ∀ k : ZMod (2 * m + 1),
        Real.cos (cycleAngle m j (k - 1)) =
          Real.cos (cycleAngle m j k) * Real.cos φ + Real.sin (cycleAngle m j k) * Real.sin φ := by
      intro k
      have hk := cycleAngle_cos_add_one m j (k - 1)
      have hkm : (k - 1) + 1 = k := sub_add_cancel k 1
      rw [hkm] at hk
      have hsin := cycleAngle_sin_add_one m j (k - 1)
      rw [hkm] at hsin
      have hsub : cycleAngle m j (k - 1) = (cycleAngle m j (k - 1) + φ) - φ := by ring
      conv_lhs => rw [hsub]
      rw [Real.cos_sub, ← hk, ← hsin]
    rw [h1]
    simp_rw [h2, add_mul, Finset.sum_add_distrib, mul_assoc]
    have hA : ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * (Real.cos φ * x k) =
        Real.cos φ * C := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hB : ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * (Real.sin φ * x k) =
        Real.sin φ * S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hA, hB]
    ring
  have hS : ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * (x k - x (k + 1)) =
      (1 - Real.cos φ) * S + Real.sin φ * C := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x (k + 1) =
        ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j (k - 1)) * x k := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m + 1)))
        (fun k => Real.sin (cycleAngle m j (k - 1)) * x k)]
      refine Finset.sum_congr rfl fun k _ => by simp [add_sub_cancel_right]
    have h2 : ∀ k : ZMod (2 * m + 1),
        Real.sin (cycleAngle m j (k - 1)) =
          Real.sin (cycleAngle m j k) * Real.cos φ - Real.cos (cycleAngle m j k) * Real.sin φ := by
      intro k
      have hk := cycleAngle_cos_add_one m j (k - 1)
      have hkm : (k - 1) + 1 = k := sub_add_cancel k 1
      rw [hkm] at hk
      have hsin := cycleAngle_sin_add_one m j (k - 1)
      rw [hkm] at hsin
      have hsub : cycleAngle m j (k - 1) = (cycleAngle m j (k - 1) + φ) - φ := by ring
      conv_lhs => rw [hsub]
      rw [Real.sin_sub, ← hk, ← hsin]
    rw [h1]
    simp_rw [h2, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    have hA : ∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * (Real.cos φ * x k) =
        Real.cos φ * S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hB : ∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * (Real.sin φ * x k) =
        Real.sin φ * C := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hA, hB]
    ring
  rw [hC, hS]
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hfac : ((1 - Real.cos φ) * C - Real.sin φ * S) ^ 2 + ((1 - Real.cos φ) * S + Real.sin φ * C) ^ 2 =
      ((1 - Real.cos φ) ^ 2 + Real.sin φ ^ 2) * (C ^ 2 + S ^ 2) := by ring
  have h2c : (1 - Real.cos φ) ^ 2 + Real.sin φ ^ 2 = 2 - 2 * Real.cos φ := by nlinarith [htrig]
  rw [hfac, h2c]
  ring

/-! ### 3. Odd-Cycle Eigenvalue Bound and Spectral Gap Inequalities -/

/-- `cos(2π m / (2m + 1)) = -cos(π / (2m + 1))`. -/
lemma cos_two_pi_m_div (m : ℕ) :
    Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) =
      -Real.cos (Real.pi / ((2 * m + 1 : ℕ) : ℝ)) := by
  have hN0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
      Real.pi - Real.pi / ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hN0]; ring
  rw [harg, Real.cos_pi_sub]

/-- Every odd-cycle Laplacian eigenvalue `2 - 2 cos(2π j / (2m + 1))` (`1 ≤ j ≤ m`) is
    at most `2 + 2 cos(π / (2m + 1))`. -/
lemma oddCycle_eig_le_max (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
      2 + 2 * Real.cos (Real.pi / ((2 * m + 1 : ℕ) : ℝ)) := by
  rw [← neg_neg (Real.cos (Real.pi / ((2 * m + 1 : ℕ) : ℝ))), ← cos_two_pi_m_div m]
  have hle : Real.cos (2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ≤
      Real.cos (2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) := by
    have hNpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have h1 : 0 ≤ 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have h2 : 2 * Real.pi * (j : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤
        2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
      gcongr
    have h3 : 2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      push_cast
      nlinarith [Real.pi_pos]
    exact Real.antitoneOn_cos ⟨h1, le_trans h2 h3⟩ ⟨le_trans h1 h2, h3⟩ h2
  linarith

/-- Odd-cycle gap constant: `4 - 2(2m + 1)(1 - cos(π / (2m + 1))) ≥ 1` for all `m ≥ 1`,
    and `> 2` for all `m ≥ 2`. -/
lemma oddCycle_gap_ge_one (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ 4 - 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
  by_cases hm1 : m = 1
  · subst hm1
    norm_num [Real.cos_pi_div_three]
  · have hm2 : 2 ≤ m := by omega
    -- `1 - cos θ = 2 sin^2(θ/2) ≤ θ^2 / 2`
    set θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
    have hθ_pos : 0 < θ := by positivity
    have hcos_lb : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have hsq := Real.cos_sq_add_sin_sq (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        linarith
      have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      linarith
    have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have h2m1 : (5 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hprod : 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos θ) ≤ Real.pi ^ 2 / (2 * (m : ℝ) + 1) := by
      have hpos : 0 < 2 * (m : ℝ) + 1 := by linarith
      calc 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos θ)
          ≤ 2 * (2 * (m : ℝ) + 1) * (θ ^ 2 / 2) := by gcongr
        _ = Real.pi ^ 2 / (2 * (m : ℝ) + 1) := by
            dsimp only [θ]; field_simp [ne_of_gt hpos]
    have hpi2 : Real.pi ^ 2 / (2 * (m : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (m : ℝ) + 1)]
      nlinarith [Real.pi_pos, hpi, h2m1]
    linarith

lemma oddCycle_gap_gt_two (m : ℕ) (hm : 2 ≤ m) :
    2 < 4 - 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
  set θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
  have hcos_lb : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hsq := Real.cos_sq_add_sin_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      linarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have h2m1 : (5 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hprod : 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos θ) ≤ Real.pi ^ 2 / (2 * (m : ℝ) + 1) := by
    calc 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos θ)
        ≤ 2 * (2 * (m : ℝ) + 1) * (θ ^ 2 / 2) := by gcongr
      _ = Real.pi ^ 2 / (2 * (m : ℝ) + 1) := by
          dsimp only [θ]; field_simp [ne_of_gt hpos]
  have hpi2 : Real.pi ^ 2 / (2 * (m : ℝ) + 1) < 2 := by
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos, hpi, h2m1]
  linarith

/-! ### 4. Polynomial `SoS_2` Certificate for `λ_max ∑ X_k^2 - ∑ (X_k - X_{k+1})^2` -/

/-- Explicit degree-`≤ 1` `SoS_2` certificate on `ZMod (2 * m + 1)` for
    `(2 + 2 cos(π / (2m + 1))) ∑ X_k^2 - ∑ (X_k - X_{k+1})^2` evaluated on `{±1}^{2m+1}`. -/
noncomputable def oddCycleFourierSquares (m : ℕ) : List (MvPolynomial (ZMod (2 * m + 1)) ℝ) :=
  let N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  let lamMax : ℝ := 2 + 2 * Real.cos (Real.pi / N)
  let f0 : MvPolynomial (ZMod (2 * m + 1)) ℝ :=
    MvPolynomial.C (Real.sqrt (lamMax / N)) * ∑ k : ZMod (2 * m + 1), MvPolynomial.X k
  let pairs : List (MvPolynomial (ZMod (2 * m + 1)) ℝ) :=
    (List.range m).flatMap fun i =>
      let j : ℕ := i + 1
      let w : ℝ := Real.sqrt ((lamMax - (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N))) * (2 / N))
      [ MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.cos (cycleAngle m j k)) * MvPolynomial.X k,
        MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.sin (cycleAngle m j k)) * MvPolynomial.X k ]
  f0 :: pairs

lemma totalDegree_linear_sum_le_one {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (∑ i : ι, MvPolynomial.C (c i) * MvPolynomial.X i).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) i)

lemma totalDegree_C_mul_le {ι : Type*} (a : ℝ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.C a * p).totalDegree ≤ p.totalDegree := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

lemma oddCycleFourierSquares_deg_le_one (m : ℕ) :
    ∀ p ∈ oddCycleFourierSquares m, p.totalDegree ≤ 1 := by
  intro p hp
  unfold oddCycleFourierSquares at hp
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_singleton,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | ⟨i, _, rfl | rfl⟩
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    have h1 : (∑ k : ZMod (2 * m + 1), (MvPolynomial.X k : MvPolynomial (ZMod (2 * m + 1)) ℝ)) =
        ∑ k : ZMod (2 * m + 1), MvPolynomial.C (1 : ℝ) * MvPolynomial.X k := by simp
    rw [h1]
    exact totalDegree_linear_sum_le_one _
  · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_linear_sum_le_one _)
  · exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_linear_sum_le_one _)

lemma oddCycleFourierSquares_eval (m : ℕ) (x : ZMod (2 * m + 1) → ℝ) :
    let N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    let lamMax : ℝ := 2 + 2 * Real.cos (Real.pi / N)
    MvPolynomial.eval x (((oddCycleFourierSquares m).map (fun p => p ^ 2)).sum) =
      lamMax * (∑ k : ZMod (2 * m + 1), x k ^ 2) -
        ∑ k : ZMod (2 * m + 1), (x k - x (k + 1)) ^ 2 := by
  intro N lamMax
  have hNpos : 0 < N := by positivity
  have hlam_nonneg : 0 ≤ lamMax := by
    dsimp only [lamMax]
    linarith [Real.neg_one_le_cos (Real.pi / N)]
  have hP := oddCycle_parseval m x
  have hL := oddCycle_laplacian_spectral m x
  dsimp only at hP hL
  rw [hP, hL]
  unfold oddCycleFourierSquares
  simp only [List.map_cons, List.sum_cons, map_add, map_pow, map_mul, MvPolynomial.eval_C,
    map_sum, MvPolynomial.eval_X]
  have hf0 : (Real.sqrt (lamMax / N) * ∑ k : ZMod (2 * m + 1), x k) ^ 2 =
      lamMax * ((1 / N) * (∑ k : ZMod (2 * m + 1), x k) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlam_nonneg (le_of_lt hNpos))]
    ring
  have hpairs : MvPolynomial.eval x
      ((((List.range m).flatMap fun i =>
        let j : ℕ := i + 1
        let w : ℝ := Real.sqrt ((lamMax - (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N))) * (2 / N))
        [ MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.cos (cycleAngle m j k)) * MvPolynomial.X k,
          MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.sin (cycleAngle m j k)) * MvPolynomial.X k ]).map
        (fun p => p ^ 2)).sum) =
      ∑ j ∈ Finset.Icc 1 m,
        (lamMax - (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N))) *
          ((2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                      (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2)) := by
    let term : ℕ → ℝ := fun j =>
      (lamMax - (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N))) *
        ((2 / N) * ((∑ k : ZMod (2 * m + 1), Real.cos (cycleAngle m j k) * x k) ^ 2 +
                    (∑ k : ZMod (2 * m + 1), Real.sin (cycleAngle m j k) * x k) ^ 2))
    have hflat : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
        MvPolynomial.eval x (((l.flatMap fun i =>
          let j : ℕ := i + 1
          let w : ℝ := Real.sqrt ((lamMax - (2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N))) * (2 / N))
          [ MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.cos (cycleAngle m j k)) * MvPolynomial.X k,
            MvPolynomial.C w * ∑ k : ZMod (2 * m + 1), MvPolynomial.C (Real.sin (cycleAngle m j k)) * MvPolynomial.X k ]).map
          (fun p => p ^ 2)).sum) =
        (l.map (fun i => term (i + 1))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a < m := hl a (List.mem_cons_self ..)
        have ht : ∀ i ∈ t, i < m := fun i hi => hl i (List.mem_cons_of_mem a hi)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
          List.sum_cons, map_add, map_pow, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X]
        rw [← add_assoc, ih ht]
        congr 1
        have hnn : 0 ≤ (lamMax - (2 - 2 * Real.cos (2 * Real.pi * ((a + 1 : ℕ) : ℝ) / N))) * (2 / N) := by
          have h1 := oddCycle_eig_le_max m (a + 1) (by omega) (by omega)
          have h2 : 0 ≤ lamMax - (2 - 2 * Real.cos (2 * Real.pi * ((a + 1 : ℕ) : ℝ) / N)) := by
            dsimp only [lamMax, N] at *; linarith
          exact mul_nonneg h2 (by positivity)
        have hsq := Real.sq_sqrt hnn
        dsimp only [term]
        rw [mul_pow, mul_pow, hsq]
        ring
    rw [hflat (List.range m) (fun i hi => List.mem_range.mp hi)]
    have hlist_sum : ∀ (n : ℕ) (f : ℕ → ℝ),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Finset.sum_range_succ, ih]
    rw [hlist_sum m (fun i => term (i + 1))]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  rw [hf0, hpairs, mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

end ProofComplexity.Proofs.XORBell
