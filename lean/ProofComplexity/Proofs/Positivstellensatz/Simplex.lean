/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.Positivstellensatz
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Theorem 1.3(a): Archimedean LICQ Separation on the Standard Simplex `Δ_n`

Proves all four parts of Theorem 1.3(a) on `Δ_n` (`n ≥ 2`):
1. `thm_1_3_a_archimedean_proved`: `SimplexLICQ n` and `n - ‖x‖_2^2 ∈ M_3(Δ_n)` (zero cited hyps).
2. `thm_1_3_a_upper_deg2_proved`: `D_Kriv = D_Schm = D_Sten = 2` for `x_1 x_2 + ε`, `ε ≥ 0` (zero cited hyps).
3. `thm_1_3_a_putinar_eps0_proved`: `D_Put(x_1 x_2; Δ_n) = ⊤` (zero cited hyps).
4. `thm_1_3_a_putinar_lower_proved`: `D_Put(x_1 x_2 + ε; Δ_n) > 1 / (8 ε^{1/4})` for `ε ∈ (0, 1]`,
   given the three named classical univariate polynomial inequalities (`MarkovPolyIneqHyp`,
   `BernsteinPolyIneqHyp`, `ChebyshevExtrapHyp`).
-/

open scoped Classical

namespace ProofComplexity.Proofs.Positivstellensatz.Simplex

open ProofComplexity.Positivstellensatz

/-! ### 1. Basic `MvPolynomial` Degree, SoS, and Simplex Generator Helpers -/

lemma totalDegree_C_mul_le {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)

lemma totalDegree_X_le {ι : Type*} (x : ι) :
    (MvPolynomial.X x : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
  simp [MvPolynomial.totalDegree_X]

lemma totalDegree_sub_le {ι : Type*} (p q : MvPolynomial ι ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [show (-q) = MvPolynomial.C (-1 : ℝ) * q by simp]
    exact totalDegree_C_mul_le (-1) q
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _)))

lemma totalDegree_sum_le {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) (D : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ D) :
    (∑ a ∈ s, f a).totalDegree ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma totalDegree_list_sum_le {ι : Type*} (l : List (MvPolynomial ι ℝ)) (D : ℕ)
    (hl : ∀ p ∈ l, p.totalDegree ≤ D) :
    l.sum.totalDegree ≤ D := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hl a (List.mem_cons_self ..)) (ih fun p hp => hl p (List.mem_cons_of_mem a hp)))

lemma totalDegree_pow_le {ι : Type*} (p : MvPolynomial ι ℝ) (k : ℕ) :
    (p ^ k).totalDegree ≤ k * p.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_right ih _)

lemma totalDegree_prod_le {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma simplexGen_totalDegree_le (n : ℕ) (i : Fin (n + 1)) :
    (simplexGen n i).totalDegree ≤ 1 := by
  unfold simplexGen
  split_ifs with h
  · exact totalDegree_X_le _
  · refine le_trans (totalDegree_sub_le _ _) (max_le (by simp) ?_)
    exact totalDegree_sum_le _ _ 1 fun j _ => totalDegree_X_le j

lemma isScalarSoS_zero {ι : Type*} : IsScalarSoS (0 : MvPolynomial ι ℝ) :=
  ⟨[], by simp⟩

lemma isScalarSoS_sq {ι : Type*} (p : MvPolynomial ι ℝ) : IsScalarSoS (p ^ 2) :=
  ⟨[p], by simp⟩

lemma isScalarSoS_add {ι : Type*} {a b : MvPolynomial ι ℝ}
    (ha : IsScalarSoS a) (hb : IsScalarSoS b) : IsScalarSoS (a + b) := by
  rcases ha with ⟨la, rfl⟩
  rcases hb with ⟨lb, rfl⟩
  exact ⟨la ++ lb, by simp⟩

lemma isScalarSoS_sum {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ)
    (hf : ∀ a ∈ s, IsScalarSoS (f a)) : IsScalarSoS (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using isScalarSoS_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isScalarSoS_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isScalarSoS_eval_nonneg {ι : Type*} {σ : MvPolynomial ι ℝ}
    (hσ : IsScalarSoS σ) (x : ι → ℝ) : 0 ≤ MvPolynomial.eval x σ := by
  rcases hσ with ⟨ps, rfl⟩
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_pow]
    exact add_nonneg (sq_nonneg _) ih

lemma simplexTestPoly_totalDegree (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) :
    (simplexTestPoly n hn ε).totalDegree = 2 := by
  apply le_antisymm
  · unfold simplexTestPoly
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (by have h0 := totalDegree_X_le (⟨0, by omega⟩ : Fin n)
          have h1 := totalDegree_X_le (⟨1, by omega⟩ : Fin n)
          omega)
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
    let m : Fin n →₀ ℕ := Finsupp.single i0 1 + Finsupp.single i1 1
    have hcoeff : (simplexTestPoly n hn ε).coeff m = 1 := by
      unfold simplexTestPoly
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C]
      have hm0 : m ≠ 0 := by
        intro h
        have := congr_fun (congr_arg DFunLike.coe h) i0
        simp [m, h01] at this
      have hX : (MvPolynomial.X i0 * MvPolynomial.X i1 : MvPolynomial (Fin n) ℝ) =
          MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hX, MvPolynomial.coeff_monomial, if_pos rfl, if_neg hm0.symm, add_zero]
    have hmem : m ∈ (simplexTestPoly n hn ε).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    have hmsum : m.sum (fun _ k => k) = 2 := by
      dsimp only [m]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rw [← hmsum]
    exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hmem

/-! ### 2. Row 1: `thm_1_3_a_archimedean_proved` -/

lemma simplexLICQ_all (n : ℕ) : SimplexLICQ n := by
  intro x _
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum_gen : ∑ i : Fin (n + 1), MvPolynomial.eval x (simplexGen n i) = 1 := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ j : Fin n, MvPolynomial.eval x (simplexGen n j.castSucc) = x j := by
      intro j
      unfold simplexGen
      simp [j.isLt]
    have h2 : MvPolynomial.eval x (simplexGen n (Fin.last n)) = 1 - ∑ j : Fin n, x j := by
      unfold simplexGen
      simp [Fin.last]
    simp_rw [h1, h2]
    ring
  have hnotall : ∃ i0 : Fin (n + 1), MvPolynomial.eval x (simplexGen n i0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin (n + 1), MvPolynomial.eval x (simplexGen n i) = 0 :=
      Finset.sum_eq_zero fun i _ => hall i
    linarith
  have hcoord : ∀ j : Fin n,
      (∑ a : { i : Fin (n + 1) // MvPolynomial.eval x (simplexGen n i) = 0 },
        c a * simplexGrad n a.1 j) = 0 := by
    intro j
    have hj := congr_fun hc j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  by_cases hlast : MvPolynomial.eval x (simplexGen n (Fin.last n)) = 0
  · let aLast : { i : Fin (n + 1) // MvPolynomial.eval x (simplexGen n i) = 0 } :=
      ⟨Fin.last n, hlast⟩
    obtain ⟨i0, hi0⟩ := hnotall
    have hi0_lt : i0.val < n := by
      have := i0.isLt
      by_contra hge
      have heq : i0 = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      exact hi0 (heq ▸ hlast)
    let j0 : Fin n := ⟨i0.val, hi0_lt⟩
    have hcLast : c aLast = 0 := by
      have h0 := hcoord j0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aLast)] at h0
      have hrest : ∑ a ∈ Finset.univ.erase aLast, c a * simplexGrad n a.1 j0 = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hne : a.1 ≠ Fin.last n := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
        have halt : a.1.val < n := by
          have := a.1.isLt
          by_contra hge
          exact hne (Fin.ext (by simp [Fin.last]; omega))
        have hnej0 : (⟨a.1.val, halt⟩ : Fin n) ≠ j0 := by
          intro heq
          have hval : a.1.val = i0.val := congr_arg (fun z : Fin n => z.val) heq
          have haeq : a.1 = i0 := Fin.ext hval
          exact hi0 (haeq ▸ a.2)
        unfold simplexGrad
        simp [halt, Ne.symm hnej0]
      have hlast_grad : simplexGrad n aLast.1 j0 = -1 := by
        unfold simplexGrad
        simp [aLast, Fin.last]
      rw [hrest, add_zero, hlast_grad] at h0
      linarith
    intro a
    by_cases ha : a = aLast
    · exact ha ▸ hcLast
    · have halt : a.1.val < n := by
        have := a.1.isLt
        by_contra hge
        exact ha (Subtype.ext (Fin.ext (by simp only [aLast, Fin.val_last]; omega)))
      let j : Fin n := ⟨a.1.val, halt⟩
      have h0 := hcoord j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
      have hrest : ∑ b ∈ Finset.univ.erase a, c b * simplexGrad n b.1 j = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        by_cases hbl : b = aLast
        · rw [hbl, hcLast, zero_mul]
        · have hblt : b.1.val < n := by
            have := b.1.isLt
            by_contra hge
            exact hbl (Subtype.ext (Fin.ext (by simp only [aLast, Fin.val_last]; omega)))
          have hnej : (⟨b.1.val, hblt⟩ : Fin n) ≠ j := by
            intro heq
            have hval : b.1.val = a.1.val := congr_arg (fun z : Fin n => z.val) heq
            exact (Finset.mem_erase.mp hb).1 (Subtype.ext (Fin.ext hval))
          unfold simplexGrad
          simp [hblt, Ne.symm hnej]
      have hself : simplexGrad n a.1 j = 1 := by
        unfold simplexGrad
        simp [halt, j]
      rw [hrest, add_zero, hself, mul_one] at h0
      exact h0
  · intro a
    have halt : a.1.val < n := by
      have := a.1.isLt
      by_contra hge
      have heq : a.1 = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      exact hlast (heq ▸ a.2)
    let j : Fin n := ⟨a.1.val, halt⟩
    have h0 := hcoord j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
    have hrest : ∑ b ∈ Finset.univ.erase a, c b * simplexGrad n b.1 j = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hblt : b.1.val < n := by
        have := b.1.isLt
        by_contra hge
        have heq : b.1 = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        exact hlast (heq ▸ b.2)
      have hnej : (⟨b.1.val, hblt⟩ : Fin n) ≠ j := by
        intro heq
        have hval : b.1.val = a.1.val := congr_arg (fun z : Fin n => z.val) heq
        exact (Finset.mem_erase.mp hb).1 (Subtype.ext (Fin.ext hval))
      unfold simplexGrad
      simp [hblt, Ne.symm hnej]
    have hself : simplexGrad n a.1 j = 1 := by
      unfold simplexGrad
      simp [halt, j]
    rw [hrest, add_zero, hself, mul_one] at h0
    exact h0

/-- **Theorem 1.3(a), part 1 proved (zero cited hypotheses):**
    `Δ_n` satisfies LICQ at every point and `n - ‖x‖_2^2 ∈ M_3(Δ_n)`. -/
theorem thm_1_3_a_archimedean_proved (n : ℕ) (_hn : 2 ≤ n) :
    SimplexLICQ n ∧
    InPutinarModule n 3 (MvPolynomial.C (n : ℝ) - ∑ i : Fin n, (MvPolynomial.X i) ^ 2) := by
  refine ⟨simplexLICQ_all n, ?_⟩
  let s : ℝ := 1 / Real.sqrt 2
  have hs2 : s ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [s]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hsC : (MvPolynomial.C s : MvPolynomial (Fin n) ℝ) ^ 2 = MvPolynomial.C (1 / 2 : ℝ) := by
    rw [← map_pow, hs2]
  let pMinus : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    (MvPolynomial.C s * (1 - MvPolynomial.X i)) ^ 2
  let pPlus : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    (MvPolynomial.C s * (1 + MvPolynomial.X i)) ^ 2
  have hpMinus_deg : ∀ i : Fin n, (pMinus i).totalDegree ≤ 2 := fun i => by
    dsimp only [pMinus]
    refine le_trans (totalDegree_pow_le _ 2) ?_
    have h1 : (MvPolynomial.C s * (1 - MvPolynomial.X i)).totalDegree ≤ 1 :=
      le_trans (totalDegree_C_mul_le _ _)
        (le_trans (totalDegree_sub_le _ _) (max_le (by simp) (totalDegree_X_le i)))
    omega
  have hpPlus_deg : ∀ i : Fin n, (pPlus i).totalDegree ≤ 2 := fun i => by
    dsimp only [pPlus]
    refine le_trans (totalDegree_pow_le _ 2) ?_
    have h1 : (MvPolynomial.C s * (1 + MvPolynomial.X i)).totalDegree ≤ 1 :=
      le_trans (totalDegree_C_mul_le _ _)
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (totalDegree_X_le i)))
    omega
  let σ0 : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, pMinus i
  let σ : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun k =>
    if h : k.val < n then
      pMinus ⟨k.val, h⟩ + ∑ i ∈ Finset.univ.erase ⟨k.val, h⟩, pPlus i
    else
      ∑ i : Fin n, pPlus i
  refine ⟨σ0, σ, ?_, ?_, ?_, ?_, ?_⟩
  · exact isScalarSoS_sum _ _ fun i _ => isScalarSoS_sq _
  · intro k
    dsimp only [σ]
    split_ifs with h
    · exact isScalarSoS_add (isScalarSoS_sq _) (isScalarSoS_sum _ _ fun i _ => isScalarSoS_sq _)
    · exact isScalarSoS_sum _ _ fun i _ => isScalarSoS_sq _
  · refine le_trans (totalDegree_sum_le _ _ 2 fun i _ => hpMinus_deg i) (by omega)
  · intro k
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hσk : (σ k).totalDegree ≤ 2 := by
      dsimp only [σ]
      split_ifs with h
      · exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (hpMinus_deg _) (totalDegree_sum_le _ _ 2 fun i _ => hpPlus_deg i))
      · exact totalDegree_sum_le _ _ 2 fun i _ => hpPlus_deg i
    have hgk := simplexGen_totalDegree_le n k
    omega
  · rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin n,
        σ j.castSucc * simplexGen n j.castSucc =
          pMinus j * MvPolynomial.X j +
          (∑ i ∈ Finset.univ.erase j, pPlus i * MvPolynomial.X j) := by
      intro j
      dsimp only [σ, simplexGen]
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
      rw [add_mul, Finset.sum_mul]
    have hlast :
        σ (Fin.last n) * simplexGen n (Fin.last n) =
          ∑ i : Fin n, pPlus i * (1 - ∑ j : Fin n, MvPolynomial.X j) := by
      dsimp only [σ, simplexGen]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Finset.sum_mul]
    simp_rw [hcast, hlast, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, pPlus i * MvPolynomial.X j =
        ∑ i : Fin n, pPlus i * ∑ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
      have h1 : ∀ j : Fin n,
          ∑ i ∈ Finset.univ.erase j, pPlus i * MvPolynomial.X j =
          ∑ i : Fin n, if i ≠ j then pPlus i * MvPolynomial.X j else 0 := by
        intro j
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : Fin n => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [← hfilt, Finset.sum_filter]
    rw [hswap]
    have hcomb :
        σ0 + ((∑ j : Fin n, pMinus j * MvPolynomial.X j) +
              (∑ i : Fin n, pPlus i * ∑ j ∈ Finset.univ.erase i, MvPolynomial.X j) +
              (∑ i : Fin n, pPlus i * (1 - ∑ j : Fin n, MvPolynomial.X j))) =
        ∑ i : Fin n, (pMinus i * (1 + MvPolynomial.X i) + pPlus i * (1 - MvPolynomial.X i)) := by
      dsimp only [σ0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum_er : (∑ j ∈ Finset.univ.erase i, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)) +
          (1 - ∑ j : Fin n, MvPolynomial.X j) = 1 - MvPolynomial.X i := by
        rw [← Finset.add_sum_erase Finset.univ (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) ℝ))
          (Finset.mem_univ i)]
        ring
      calc pMinus i + (pMinus i * MvPolynomial.X i +
              pPlus i * ∑ j ∈ Finset.univ.erase i, MvPolynomial.X j +
              pPlus i * (1 - ∑ j : Fin n, MvPolynomial.X j))
          = pMinus i * (1 + MvPolynomial.X i) +
            pPlus i * ((∑ j ∈ Finset.univ.erase i, MvPolynomial.X j) +
              (1 - ∑ j : Fin n, MvPolynomial.X j)) := by ring
        _ = pMinus i * (1 + MvPolynomial.X i) + pPlus i * (1 - MvPolynomial.X i) := by
            rw [hsum_er]
    rw [hcomb]
    have hterm : ∀ i : Fin n,
        pMinus i * (1 + MvPolynomial.X i) + pPlus i * (1 - MvPolynomial.X i) =
          1 - (MvPolynomial.X i) ^ 2 := by
      intro i
      dsimp only [pMinus, pPlus]
      rw [mul_pow, mul_pow, hsC]
      have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) +
          MvPolynomial.C (1 / 2 : ℝ) = 1 := by
        rw [← map_add]; norm_num
      have hfactor :
          MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X i) ^ 2 * (1 + MvPolynomial.X i) +
          MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X i) ^ 2 * (1 - MvPolynomial.X i) =
          (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) * (1 - (MvPolynomial.X i) ^ 2) := by
        ring
      rw [hfactor, hhalf, one_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1

/-! ### 3. Row 2: `thm_1_3_a_upper_deg2_proved` -/

/-- **Theorem 1.3(a), part 2 proved (zero cited hypotheses):**
    `D_Kriv(f_ε; Δ_n) = D_Schm(f_ε; Δ_n) = D_Sten(f_ε; Δ_n) = 2` for all `n ≥ 2` and `ε ≥ 0`. -/
theorem thm_1_3_a_upper_deg2_proved (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) :
    dKrivine n (simplexTestPoly n hn ε) = 2 ∧
    dSchmudgen n (simplexTestPoly n hn ε) = 2 ∧
    dStengle n (simplexTestPoly n hn ε) = 2 := by
  set f := simplexTestPoly n hn ε
  have hfdeg : f.totalDegree = 2 := simplexTestPoly_totalDegree n hn ε
  let g0 : Fin (n + 1) := ⟨0, by omega⟩
  let g1 : Fin (n + 1) := ⟨1, by omega⟩
  have hg01 : g0 ≠ g1 := by intro h; have := congr_arg Fin.val h; simp [g0, g1] at this
  have hgen0 : simplexGen n g0 = MvPolynomial.X ⟨0, by omega⟩ := by
    unfold simplexGen; simp [g0, show 0 < n by omega]
  have hgen1 : simplexGen n g1 = MvPolynomial.X ⟨1, by omega⟩ := by
    unfold simplexGen; simp [g1, show 1 < n by omega]
  have hkriv2 : InKrivineCone n 2 f := by
    let α0 : Fin (n + 1) → ℕ := fun _ => 0
    let α1 : Fin (n + 1) → ℕ := fun i => if i = g0 ∨ i = g1 then 1 else 0
    refine ⟨[(ε, α0), (1, α1)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨hε, by simp [α0]⟩
      · refine ⟨by norm_num, ?_⟩
        dsimp only [α1]
        have hsum : ∑ i : Fin (n + 1), (if i = g0 ∨ i = g1 then (1 : ℕ) else 0) = 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => i = g0 ∨ i = g1) = {g0, g1} := by
            ext i; simp
          rw [hfilt, Finset.card_pair hg01]
        omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, α0, α1,
        pow_zero, Finset.prod_const_one, mul_one, map_one, one_mul]
      have hprod : ∏ i : Fin (n + 1), simplexGen n i ^ (if i = g0 ∨ i = g1 then 1 else 0) =
          MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ := by
        rw [← Finset.prod_subset (Finset.subset_univ ({g0, g1} : Finset (Fin (n + 1))))]
        · rw [Finset.prod_pair hg01]
          simp [hgen0, hgen1]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
      rw [hprod]
      dsimp only [f, simplexTestPoly]
      ring
  have hschm2 : InSchmudgenPreordering n 2 f := by
    let S01 : Finset (Fin (n + 1)) := {g0, g1}
    have hS01_ne : S01 ≠ ∅ := by simp [S01]
    let σ : Finset (Fin (n + 1)) → MvPolynomial (Fin n) ℝ := fun S =>
      if S = ∅ then (MvPolynomial.C (Real.sqrt ε)) ^ 2
      else if S = S01 then (1 : MvPolynomial (Fin n) ℝ) ^ 2
      else 0
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro S
      dsimp only [σ]
      split_ifs
      · exact isScalarSoS_sq _
      · exact isScalarSoS_sq _
      · exact isScalarSoS_zero
    · intro S
      dsimp only [σ]
      split_ifs with h1 h2
      · subst h1
        rw [Finset.prod_empty, mul_one, ← map_pow, MvPolynomial.totalDegree_C]
        omega
      · subst h2
        rw [one_pow, one_mul, Finset.prod_pair hg01, hgen0, hgen1]
        exact le_trans (MvPolynomial.totalDegree_mul _ _)
          (by have := totalDegree_X_le (⟨0, by omega⟩ : Fin n)
              have := totalDegree_X_le (⟨1, by omega⟩ : Fin n)
              omega)
      · simp
    · rw [← Finset.sum_subset (Finset.subset_univ ({∅, S01} : Finset (Finset (Fin (n + 1)))))]
      · rw [Finset.sum_pair hS01_ne.symm]
        simp only [σ, ↓reduceIte, hS01_ne, Finset.prod_empty, mul_one, one_pow, one_mul,
          ← map_pow, Real.sq_sqrt hε, S01, Finset.prod_pair hg01, hgen0, hgen1]
        dsimp only [f, simplexTestPoly]
        ring
      · intro S _ hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        simp [σ, hS.1, hS.2]
  have hsten2 : HasStengleCert n 2 f := by
    refine ⟨by omega, 0, f, ?_, hschm2, by ring⟩
    exact ⟨fun _ => 0, fun _ => isScalarSoS_zero, fun _ => by simp, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · exact sInf_le ⟨2, rfl, hkriv2⟩
    · refine le_sInf ?_
      rintro d ⟨D, rfl, terms, hterms, hf_eq⟩
      have hle : f.totalDegree ≤ D := by
        rw [hf_eq]
        refine totalDegree_list_sum_le _ D fun p hp => ?_
        rcases List.mem_map.mp hp with ⟨t, ht, rfl⟩
        refine le_trans (totalDegree_C_mul_le _ _) (le_trans (totalDegree_prod_le _ _) ?_)
        calc ∑ i : Fin (n + 1), (simplexGen n i ^ t.2 i).totalDegree
            ≤ ∑ i : Fin (n + 1), t.2 i * (simplexGen n i).totalDegree :=
              Finset.sum_le_sum fun i _ => totalDegree_pow_le _ _
          _ ≤ ∑ i : Fin (n + 1), t.2 i :=
              Finset.sum_le_sum fun i _ => by
                have := simplexGen_totalDegree_le n i
                nlinarith
          _ ≤ D := (hterms t ht).2
      exact_mod_cast (show 2 ≤ D by omega)
  · apply le_antisymm
    · exact sInf_le ⟨2, rfl, hschm2⟩
    · refine le_sInf ?_
      rintro d ⟨D, rfl, σ, _, hdeg, hf_eq⟩
      have hle : f.totalDegree ≤ D := by
        rw [hf_eq]
        exact totalDegree_sum_le _ _ D fun S _ => hdeg S
      exact_mod_cast (show 2 ≤ D by omega)
  · apply le_antisymm
    · exact sInf_le ⟨2, rfl, hsten2⟩
    · refine le_sInf ?_
      rintro d ⟨D, rfl, hD, _⟩
      exact_mod_cast (show 2 ≤ D by omega)

/-! ### 4. Two-Variable Specialization and Degree Bounds on Real SoS Roots -/

/-- Specialize `x_0 ↦ X 0`, `x_1 ↦ X 1`, and `x_j ↦ 0` for `j ≥ 2`. -/
noncomputable def spec2 (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval fun j : Fin n =>
    if j.val = 0 then MvPolynomial.X (0 : Fin 2)
    else if j.val = 1 then MvPolynomial.X (1 : Fin 2)
    else 0

lemma spec2_X_zero (n : ℕ) (hn : 2 ≤ n) :
    spec2 n (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.X (0 : Fin 2) := by
  simp [spec2]

lemma spec2_X_one (n : ℕ) (hn : 2 ≤ n) :
    spec2 n (MvPolynomial.X ⟨1, by omega⟩) = MvPolynomial.X (1 : Fin 2) := by
  simp [spec2]

lemma spec2_X_ge_two (n : ℕ) (j : Fin n) (hj : 2 ≤ j.val) :
    spec2 n (MvPolynomial.X j) = 0 := by
  have h0 : j.val ≠ 0 := by omega
  have h1 : j.val ≠ 1 := by omega
  simp [spec2, h0, h1]

lemma spec2_simplexGen_last (n : ℕ) (hn : 2 ≤ n) :
    spec2 n (simplexGen n (Fin.last n)) =
      1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) := by
  unfold simplexGen
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, map_sub, map_one, map_sum]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
  have hsum : ∑ j : Fin n, spec2 n (MvPolynomial.X j) =
      MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))]
    · rw [Finset.sum_pair h01, spec2_X_zero n hn, spec2_X_one n hn]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      exact spec2_X_ge_two n j (by omega)
  rw [hsum]
  ring

lemma spec2_totalDegree_le (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (spec2 n p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_sum_le _ _ p.totalDegree fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : spec2 n (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by
    simp [spec2]
  rw [hC]
  refine le_trans (totalDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod, map_prod]
  refine le_trans (totalDegree_prod_le _ _) ?_
  have hterm : ∀ i ∈ m.support, (spec2 n (MvPolynomial.X i ^ m i)).totalDegree ≤ m i := by
    intro i _
    rw [map_pow]
    refine le_trans (totalDegree_pow_le _ _) ?_
    have h1 : (spec2 n (MvPolynomial.X i)).totalDegree ≤ 1 := by
      simp only [spec2, MvPolynomial.aeval_X]
      split_ifs
      · exact totalDegree_X_le 0
      · exact totalDegree_X_le 1
      · simp
    nlinarith
  calc ∑ i ∈ m.support, (spec2 n (MvPolynomial.X i ^ m i)).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum hterm
    _ = m.sum (fun _ k => k) := rfl
    _ ≤ p.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hm

/-- Scale all variables by `Polynomial.X`: `p(t * v_0, ..., t * v_{k-1}) ∈ Polynomial ℝ`. -/
noncomputable def rayPoly {ι : Type*} (v : ι → ℝ) :
    MvPolynomial ι ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i => Polynomial.C (v i) * Polynomial.X

lemma rayPoly_coeff {ι : Type*} (v : ι → ℝ) (p : MvPolynomial ι ℝ) (k : ℕ) :
    (rayPoly v p).coeff k =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent k p) := by
  have h1 : rayPoly v p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p)) * Polynomial.X ^ d := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hhom := MvPolynomial.homogeneousComponent_isHomogeneous d p
    set q := MvPolynomial.homogeneousComponent d p
    conv_lhs => rw [q.as_sum, map_sum]
    conv_rhs => rw [q.as_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ i ∈ m.support, m i = d := by
      have hw := hhom (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval_C, map_mul]
    have hC : rayPoly v (MvPolynomial.C (q.coeff m)) = Polynomial.C (q.coeff m) := by simp [rayPoly]
    rw [hC, Finsupp.prod, map_prod, map_prod, map_prod]
    have hprod : ∏ i ∈ m.support, (Polynomial.C (v i) * Polynomial.X) ^ m i =
        Polynomial.C (∏ i ∈ m.support, v i ^ m i) * Polynomial.X ^ d := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
    have hprod2 : ∏ i ∈ m.support, (rayPoly v (MvPolynomial.X i)) ^ m i =
        Polynomial.C (∏ i ∈ m.support, v i ^ m i) * Polynomial.X ^ d := by
      simpa [rayPoly] using hprod
    have hprod3 : ∏ i ∈ m.support, Polynomial.C (MvPolynomial.eval v (MvPolynomial.X i)) ^ m i =
        Polynomial.C (∏ i ∈ m.support, v i ^ m i) := by
      simp_rw [MvPolynomial.eval_X, ← map_pow, ← map_prod]
    simp_rw [map_pow]
    rw [hprod2, hprod3]
    ring
  rw [h1, Polynomial.finsetSum_coeff]
  by_cases hk : k < p.totalDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro d _ hdk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hdk.symm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have hzero : MvPolynomial.homogeneousComponent k p = 0 := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with hm
      · by_contra hne
        have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e => e) ≤ p.totalDegree :=
          Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ e => e) hmem
        have : k ≤ p.totalDegree := hm ▸ hle
        omega
      · rfl
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdk : d ≠ k := by
      have := Finset.mem_range.mp hd; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hdk.symm), mul_zero]

lemma rayPoly_natDegree_le {ι : Type*} (v : ι → ℝ) (p : MvPolynomial ι ℝ) :
    (rayPoly v p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [rayPoly_coeff]
  have hzero : MvPolynomial.homogeneousComponent k p = 0 := by
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hm
    · by_contra hne
      have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : m.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ e => e) hmem
      have : k ≤ p.totalDegree := hm ▸ hle
      omega
    · rfl
  rw [hzero, map_zero]

lemma exists_eval_ne_zero_of_ne_zero {ι : Type*} [Finite ι] {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    ∃ v : ι → ℝ, MvPolynomial.eval v p ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hp (MvPolynomial.funext fun v => by rw [hall v, map_zero])

lemma homogeneousComponent_totalDegree_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hne
    (fun s : ι →₀ ℕ => s.sum fun _ e => e)
  have hdeg : Finsupp.degree m = p.totalDegree := by
    rw [Finsupp.degree_apply]
    exact hmax.symm
  intro hzero
  have hc := congr_arg (fun q : MvPolynomial ι ℝ => q.coeff m) hzero
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    ite_eq_left_iff.mpr (fun h => absurd hdeg h)] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) hc

/-- Every root polynomial `p` in a real sum of squares `∑ p^2` of total degree `≤ D`
    satisfies `2 * p.totalDegree ≤ D`. -/
lemma sos_root_totalDegree_le {ι : Type*} [Finite ι] (ps : List (MvPolynomial ι ℝ)) (D : ℕ)
    (hdeg : ((ps.map (fun p => p ^ 2)).sum).totalDegree ≤ D) :
    ∀ p ∈ ps, 2 * p.totalDegree ≤ D := by
  let M : ℕ := (ps.map MvPolynomial.totalDegree).foldl max 0
  have hleM : ∀ p ∈ ps, p.totalDegree ≤ M := by
    have hgen : ∀ (l : List (MvPolynomial ι ℝ)) (init : ℕ),
        ∀ p ∈ l, p.totalDegree ≤ (l.map MvPolynomial.totalDegree).foldl max init := by
      intro l
      induction l with
      | nil => intro _ _ h; exact absurd h List.not_mem_nil
      | cons a t ih =>
        intro init p hp
        simp only [List.map_cons, List.foldl_cons]
        rcases List.mem_cons.mp hp with rfl | ht
        · have hmono : ∀ (ks : List ℕ) (x : ℕ), x ≤ ks.foldl max x := by
            intro ks
            induction ks with
            | nil => intro x; exact le_rfl
            | cons b r ihr =>
              intro x
              simp only [List.foldl_cons]
              exact le_trans (le_max_left x b) (ihr (max x b))
          exact le_trans (le_max_right init p.totalDegree) (hmono _ _)
        · exact ih (max init a.totalDegree) p ht
    exact hgen ps 0
  suffices h2M : 2 * M ≤ D by
    intro p hp
    have := hleM p hp
    omega
  by_cases hM0 : M = 0
  · omega
  · have hexM : ∃ p0 ∈ ps, p0.totalDegree = M := by
      have hgen : ∀ (l : List (MvPolynomial ι ℝ)) (init : ℕ),
          (l.map MvPolynomial.totalDegree).foldl max init = init ∨
          ∃ p0 ∈ l, p0.totalDegree = (l.map MvPolynomial.totalDegree).foldl max init := by
        intro l
        induction l with
        | nil => intro init; exact Or.inl rfl
        | cons a t ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons]
          rcases ih (max init a.totalDegree) with h1 | ⟨p0, hp0, hEq⟩
          · rw [h1]
            rcases max_choice init a.totalDegree with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨a, List.mem_cons_self .., hm.symm⟩
          · exact Or.inr ⟨p0, List.mem_cons_of_mem a hp0, hEq⟩
      rcases hgen ps 0 with h0 | h
      · exact absurd h0 hM0
      · exact h
    obtain ⟨p0, hp0_mem, hp0_deg⟩ := hexM
    have hp0_ne : p0 ≠ 0 := by intro h; subst h; simp at hp0_deg; omega
    have hhom_ne : MvPolynomial.homogeneousComponent M p0 ≠ 0 := by
      rw [← hp0_deg]; exact homogeneousComponent_totalDegree_ne_zero hp0_ne
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_ne_zero hhom_ne
    by_contra hlt
    have hgt : D < 2 * M := by omega
    have hcoeff0 : (rayPoly v ((ps.map (fun p => p ^ 2)).sum)).coeff (2 * M) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (le_trans (rayPoly_natDegree_le v _) hdeg) hgt)
    have hcoeff_sum : (rayPoly v ((ps.map (fun p => p ^ 2)).sum)).coeff (2 * M) =
        (ps.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
      have hgen : ∀ l : List (MvPolynomial ι ℝ), (∀ p ∈ l, p.totalDegree ≤ M) →
          (rayPoly v ((l.map (fun p => p ^ 2)).sum)).coeff (2 * M) =
          (l.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.sum_cons, map_add, Polynomial.coeff_add,
            ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
          congr 1
          rw [map_pow, sq, Polynomial.coeff_mul]
          have hpn : (rayPoly v p).natDegree ≤ M :=
            le_trans (rayPoly_natDegree_le v p) (hl p (List.mem_cons_self ..))
          rw [Finset.sum_eq_single (M, M)]
          · rw [rayPoly_coeff, sq]
          · rintro ⟨a, b⟩ hab hne
            have hsum : a + b = 2 * M := Finset.mem_antidiagonal.mp hab
            by_cases ha : M < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpn ha), zero_mul]
            · have hb : M < b := by
                by_contra hble
                have haM : a = M := by omega
                have hbM : b = M := by omega
                exact hne (Prod.ext haM hbM)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpn hb), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      exact hgen ps hleM
    rw [hcoeff_sum] at hcoeff0
    have hge : (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 ≤
        (ps.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
      have hgen : ∀ l : List (MvPolynomial ι ℝ), p0 ∈ l →
          (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 ≤
          (l.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
        intro l
        induction l with
        | nil => intro h; exact absurd h List.not_mem_nil
        | cons a t ih =>
          intro h
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp h with rfl | ht
          · have hnn : 0 ≤ (t.map (fun p =>
                (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum :=
              List.sum_nonneg (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact sq_nonneg _)
            linarith
          · linarith [sq_nonneg (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M a)), ih ht]
      exact hgen ps hp0_mem
    have hpos : 0 < (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 :=
      sq_pos_of_ne_zero hv
    linarith

/-- If `(σ * g).totalDegree ≤ D` for a real SoS `σ = ∑ p^2` and a polynomial `g` whose
    degree-1 homogeneous part is nonzero, then `2 * p.totalDegree + 1 ≤ D` for all `p ∈ ps`. -/
lemma sos_mul_linear_root_totalDegree_le {ι : Type*} [Finite ι]
    (ps : List (MvPolynomial ι ℝ)) (g : MvPolynomial ι ℝ) (D : ℕ)
    (hg1 : MvPolynomial.homogeneousComponent 1 g ≠ 0) (hgdeg : g.totalDegree ≤ 1)
    (hdeg : (((ps.map (fun p => p ^ 2)).sum) * g).totalDegree ≤ D) :
    ∀ p ∈ ps, 2 * p.totalDegree ≤ D := by
  let M : ℕ := (ps.map MvPolynomial.totalDegree).foldl max 0
  have hleM : ∀ p ∈ ps, p.totalDegree ≤ M := by
    have hgen : ∀ (l : List (MvPolynomial ι ℝ)) (init : ℕ),
        ∀ p ∈ l, p.totalDegree ≤ (l.map MvPolynomial.totalDegree).foldl max init := by
      intro l
      induction l with
      | nil => intro _ _ h; exact absurd h List.not_mem_nil
      | cons a t ih =>
        intro init p hp
        simp only [List.map_cons, List.foldl_cons]
        rcases List.mem_cons.mp hp with rfl | ht
        · have hmono : ∀ (ks : List ℕ) (x : ℕ), x ≤ ks.foldl max x := by
            intro ks
            induction ks with
            | nil => intro x; exact le_rfl
            | cons b r ihr =>
              intro x; simp only [List.foldl_cons]
              exact le_trans (le_max_left x b) (ihr (max x b))
          exact le_trans (le_max_right init p.totalDegree) (hmono _ _)
        · exact ih (max init a.totalDegree) p ht
    exact hgen ps 0
  suffices h2M : 2 * M ≤ D by
    intro p hp; have := hleM p hp; omega
  by_cases hM0 : M = 0
  · omega
  · have hexM : ∃ p0 ∈ ps, p0.totalDegree = M := by
      have hgen : ∀ (l : List (MvPolynomial ι ℝ)) (init : ℕ),
          (l.map MvPolynomial.totalDegree).foldl max init = init ∨
          ∃ p0 ∈ l, p0.totalDegree = (l.map MvPolynomial.totalDegree).foldl max init := by
        intro l
        induction l with
        | nil => intro init; exact Or.inl rfl
        | cons a t ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons]
          rcases ih (max init a.totalDegree) with h1 | ⟨p0, hp0, hEq⟩
          · rw [h1]
            rcases max_choice init a.totalDegree with hm | hm
            · exact Or.inl hm
            · exact Or.inr ⟨a, List.mem_cons_self .., hm.symm⟩
          · exact Or.inr ⟨p0, List.mem_cons_of_mem a hp0, hEq⟩
      rcases hgen ps 0 with h0 | h
      · exact absurd h0 hM0
      · exact h
    obtain ⟨p0, hp0_mem, hp0_deg⟩ := hexM
    have hp0_ne : p0 ≠ 0 := by intro h; subst h; simp at hp0_deg; omega
    have hhom_ne : MvPolynomial.homogeneousComponent M p0 ≠ 0 := by
      rw [← hp0_deg]; exact homogeneousComponent_totalDegree_ne_zero hp0_ne
    have hprod_ne : MvPolynomial.homogeneousComponent M p0 * MvPolynomial.homogeneousComponent 1 g ≠ 0 :=
      mul_ne_zero hhom_ne hg1
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_ne_zero hprod_ne
    rw [map_mul] at hv
    have hvp0 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0) ≠ 0 := left_ne_zero_of_mul hv
    have hvg : MvPolynomial.eval v (MvPolynomial.homogeneousComponent 1 g) ≠ 0 := right_ne_zero_of_mul hv
    have h2M1 : 2 * M + 1 ≤ D := by
      by_contra hlt
      have hgt : D < 2 * M + 1 := by omega
      have hcoeff0 : (rayPoly v (((ps.map (fun p => p ^ 2)).sum) * g)).coeff (2 * M + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (le_trans (rayPoly_natDegree_le v _) hdeg) hgt)
      rw [map_mul, Polynomial.coeff_mul] at hcoeff0
      have hσ_deg : (rayPoly v ((ps.map (fun p => p ^ 2)).sum)).natDegree ≤ 2 * M := by
        refine le_trans (rayPoly_natDegree_le v _) (totalDegree_list_sum_le _ (2 * M) fun q hq => ?_)
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        exact le_trans (totalDegree_pow_le p 2) (by have := hleM p hp; omega)
      have hg_deg : (rayPoly v g).natDegree ≤ 1 := le_trans (rayPoly_natDegree_le v g) hgdeg
      rw [Finset.sum_eq_single (2 * M, 1)] at hcoeff0
      · have hσc : (rayPoly v ((ps.map (fun p => p ^ 2)).sum)).coeff (2 * M) =
            (ps.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
          have hgen : ∀ l : List (MvPolynomial ι ℝ), (∀ p ∈ l, p.totalDegree ≤ M) →
              (rayPoly v ((l.map (fun p => p ^ 2)).sum)).coeff (2 * M) =
              (l.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, map_add, Polynomial.coeff_add,
                ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
              congr 1
              rw [map_pow, sq, Polynomial.coeff_mul]
              have hpn : (rayPoly v p).natDegree ≤ M :=
                le_trans (rayPoly_natDegree_le v p) (hl p (List.mem_cons_self ..))
              rw [Finset.sum_eq_single (M, M)]
              · rw [rayPoly_coeff, sq]
              · rintro ⟨a, b⟩ hab hne
                have hsum : a + b = 2 * M := Finset.mem_antidiagonal.mp hab
                by_cases ha : M < a
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpn ha), zero_mul]
                · have hb : M < b := by
                    by_contra hble; exact hne (Prod.ext (by omega) (by omega))
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpn hb), mul_zero]
              · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
          exact hgen ps hleM
        rw [hσc, rayPoly_coeff] at hcoeff0
        have hsum_zero : (ps.map (fun p =>
            (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum = 0 :=
          (mul_eq_zero.mp hcoeff0).resolve_right hvg
        have hge : (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 ≤
            (ps.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
          have hgen : ∀ l : List (MvPolynomial ι ℝ), p0 ∈ l →
              (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 ≤
              (l.map (fun p => (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum := by
            intro l
            induction l with
            | nil => intro h; exact absurd h List.not_mem_nil
            | cons a t ih =>
              intro h; simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp h with rfl | ht
              · have hnn : 0 ≤ (t.map (fun p =>
                    (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p)) ^ 2)).sum :=
                  List.sum_nonneg (fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact sq_nonneg _)
                linarith
              · linarith [sq_nonneg (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M a)), ih ht]
          exact hgen ps hp0_mem
        have hpos : 0 < (MvPolynomial.eval v (MvPolynomial.homogeneousComponent M p0)) ^ 2 :=
          sq_pos_of_ne_zero hvp0
        linarith
      · rintro ⟨a, b⟩ hab hne
        have hsum : a + b = 2 * M + 1 := Finset.mem_antidiagonal.mp hab
        by_cases ha : 2 * M < a
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hσ_deg ha), zero_mul]
        · have hb : 1 < b := by
            by_contra hble; exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    omega

/-- Specialize any `InPutinarModule n D (simplexTestPoly n hn ε)` to a 2-variable
    Putinar identity `X 0 * X 1 + C ε = s0 + s1 * X 0 + s2 * X 1 + s3 * (1 - X 0 - X 1)`
    with explicit root lists of degree `≤ D / 2`. -/
lemma putinar_reduce_to_2var (n D : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hput : InPutinarModule n D (simplexTestPoly n hn ε)) :
    2 ≤ D ∧
    ∃ (qs s1s s2s q3s : List (MvPolynomial (Fin 2) ℝ)),
      (∀ p ∈ qs, p.totalDegree ≤ D / 2) ∧
      (∀ p ∈ s1s, p.totalDegree ≤ D / 2) ∧
      (∀ p ∈ s2s, p.totalDegree ≤ D / 2) ∧
      (∀ p ∈ q3s, p.totalDegree ≤ D / 2) ∧
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε =
        (qs.map (fun p => p ^ 2)).sum +
        (s1s.map (fun p => p ^ 2)).sum * MvPolynomial.X (0 : Fin 2) +
        (s2s.map (fun p => p ^ 2)).sum * MvPolynomial.X (1 : Fin 2) +
        (q3s.map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) := by
  rcases hput with ⟨σ0, σ, ⟨ps0, rfl⟩, hσ_sos, hdeg0, hdegi, hfeq⟩
  have hD2 : 2 ≤ D := by
    have hfd := simplexTestPoly_totalDegree n hn ε
    have hle : (simplexTestPoly n hn ε).totalDegree ≤ D := by
      rw [hfeq]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le hdeg0 (totalDegree_sum_le _ _ D fun i _ => hdegi i))
    omega
  choose ps_i hps_i using hσ_sos
  have hhom_gen : ∀ i : Fin (n + 1), MvPolynomial.homogeneousComponent 1 (simplexGen n i) ≠ 0 := by
    intro i
    unfold simplexGen
    split_ifs with hi
    · intro h0
      have hc := congr_arg (fun q : MvPolynomial (Fin n) ℝ => q.coeff (Finsupp.single ⟨i.val, hi⟩ 1)) h0
      have hdeg1 : Finsupp.degree (Finsupp.single (⟨i.val, hi⟩ : Fin n) 1) = 1 := by
        simp [Finsupp.degree_apply]
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left_iff.mpr (fun h => absurd hdeg1 h), MvPolynomial.coeff_X] at hc
      norm_num at hc
    · intro h0
      let j0 : Fin n := ⟨0, by omega⟩
      have hc := congr_arg (fun q : MvPolynomial (Fin n) ℝ => q.coeff (Finsupp.single j0 1)) h0
      have hdeg1 : Finsupp.degree (Finsupp.single j0 1) = 1 := by
        simp [Finsupp.degree_apply]
      rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left_iff.mpr (fun h => absurd hdeg1 h),
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_one, MvPolynomial.coeff_sum] at hc
      have hne0 : Finsupp.single j0 1 ≠ 0 := by
        intro h; have := congr_fun (congr_arg DFunLike.coe h) j0; simp at this
      have hsum : ∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single j0 1) = 1 := by
        rw [Finset.sum_eq_single j0]
        · simp [MvPolynomial.coeff_X]
        · intro j _ hne
          rw [MvPolynomial.coeff_X', ite_eq_right_iff.mpr]
          intro h
          have := congr_fun (congr_arg DFunLike.coe h) j
          simp [hne] at this
        · intro hnot; exact absurd (Finset.mem_univ j0) hnot
      rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hne0), hsum] at hc
      norm_num at hc
  have hdeg_ps0 : ∀ p ∈ ps0, p.totalDegree ≤ D / 2 := fun p hp => by
    have := sos_root_totalDegree_le ps0 D hdeg0 p hp; omega
  have hdeg_psi : ∀ i : Fin (n + 1), ∀ p ∈ ps_i i, p.totalDegree ≤ D / 2 := fun i p hp => by
    have hi := hdegi i
    rw [hps_i i] at hi
    have := sos_mul_linear_root_totalDegree_le (ps_i i) (simplexGen n i) D
      (hhom_gen i) (simplexGen_totalDegree_le n i) hi p hp
    omega
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let iL : Fin (n + 1) := Fin.last n
  refine ⟨hD2, ps0.map (spec2 n), (ps_i i0).map (spec2 n), (ps_i i1).map (spec2 n),
    (ps_i iL).map (spec2 n), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact le_trans (spec2_totalDegree_le n q) (hdeg_ps0 q hq)
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact le_trans (spec2_totalDegree_le n q) (hdeg_psi i0 q hq)
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact le_trans (spec2_totalDegree_le n q) (hdeg_psi i1 q hq)
  · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact le_trans (spec2_totalDegree_le n q) (hdeg_psi iL q hq)
  · have hmap := congr_arg (spec2 n) hfeq
    have hlhs : spec2 n (simplexTestPoly n hn ε) =
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε := by
      unfold simplexTestPoly
      rw [map_add, map_mul, spec2_X_zero n hn, spec2_X_one n hn]
      simp [spec2]
    rw [hlhs, map_add, map_sum] at hmap
    have hmap_sq : ∀ l : List (MvPolynomial (Fin n) ℝ),
        spec2 n ((l.map (fun p => p ^ 2)).sum) = ((l.map (spec2 n)).map (fun p => p ^ 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    have hsum3 : ∑ i : Fin (n + 1), spec2 n (σ i * simplexGen n i) =
        spec2 n (σ i0) * MvPolynomial.X (0 : Fin 2) +
        spec2 n (σ i1) * MvPolynomial.X (1 : Fin 2) +
        spec2 n (σ iL) * (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) := by
      have hi01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
      have hi0L : i0 ≠ iL := by intro h; have := congr_arg Fin.val h; simp [i0, iL, Fin.last] at this; omega
      have hi1L : i1 ≠ iL := by intro h; have := congr_arg Fin.val h; simp [i1, iL, Fin.last] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, iL} : Finset (Fin (n + 1))))]
      · rw [Finset.sum_insert (by simp [hi01, hi0L]), Finset.sum_insert (by simp [hi1L]),
          Finset.sum_singleton]
        simp_rw [map_mul]
        have hg0 : spec2 n (simplexGen n i0) = MvPolynomial.X (0 : Fin 2) := by
          unfold simplexGen; simp [i0, show 0 < n by omega, spec2]
        have hg1 : spec2 n (simplexGen n i1) = MvPolynomial.X (1 : Fin 2) := by
          unfold simplexGen; simp [i1, show 1 < n by omega, spec2]
        have hgL : spec2 n (simplexGen n iL) =
            1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2) :=
          spec2_simplexGen_last n hn
        rw [hg0, hg1, hgL]
        ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hlt : i.val < n := by
          have := i.isLt
          by_contra hge; exact hi.2.2 (Fin.ext (by simp [iL, Fin.last]; omega))
        have hge2 : 2 ≤ i.val := by
          have hne0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
          have hne1 : i.val ≠ 1 := fun h => hi.2.1 (Fin.ext h)
          omega
        rw [map_mul]
        have hgen0 : spec2 n (simplexGen n i) = 0 := by
          unfold simplexGen; simp only [hlt, ↓reduceDIte]
          exact spec2_X_ge_two n ⟨i.val, hlt⟩ hge2
        rw [hgen0, mul_zero]
    rw [hsum3, hps_i i0, hps_i i1, hps_i iL, hmap_sq, hmap_sq, hmap_sq, hmap_sq] at hmap
    rw [hmap]
    ring

/-! ### 5. Row 3: `thm_1_3_a_putinar_eps0_proved` -/

lemma eval_list_sq_nonneg (ps : List (MvPolynomial (Fin 2) ℝ)) (v : Fin 2 → ℝ) :
    0 ≤ MvPolynomial.eval v ((ps.map (fun p => p ^ 2)).sum) := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_pow]
    exact add_nonneg (sq_nonneg _) ih

lemma coeff_m00_list_sq (ps : List (MvPolynomial (Fin 2) ℝ)) :
    ((ps.map (fun p => p ^ 2)).sum).coeff 0 = (ps.map (fun p => (p.coeff 0) ^ 2)).sum := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, ih]
    congr 1
    rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
    · ring
    · rintro ⟨a, b⟩ hab hne
      have h0 : a + b = 0 := Finset.mem_antidiagonal.mp hab
      exact absurd (Prod.ext (add_eq_zero.mp h0).1 (add_eq_zero.mp h0).2) hne
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero 0)) hnot

lemma coeff_single_list_sq (ps : List (MvPolynomial (Fin 2) ℝ)) (i : Fin 2) :
    ((ps.map (fun p => p ^ 2)).sum).coeff (Finsupp.single i 1) =
      2 * (ps.map (fun p => p.coeff 0 * p.coeff (Finsupp.single i 1))).sum := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, ih, mul_add]
    congr 1
    rw [sq, MvPolynomial.coeff_mul]
    let s1 : Fin 2 →₀ ℕ := Finsupp.single i 1
    have hne : (0, s1) ≠ (s1, 0) := by
      intro h
      have := congr_fun (congr_arg DFunLike.coe (congr_arg Prod.fst h)) i
      simp [s1] at this
    have hant : Finset.antidiagonal s1 = {(0, s1), (s1, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have hi : a i + b i = 1 := by
          have := congr_fun (congr_arg DFunLike.coe h) i
          simpa [s1] using this
        have hother : ∀ j : Fin 2, j ≠ i → a j = 0 ∧ b j = 0 := by
          intro j hj
          have := congr_fun (congr_arg DFunLike.coe h) j
          simp [s1, Ne.symm hj] at this
          exact this
        by_cases hai : a i = 0
        · left
          refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩
          · by_cases hj : j = i
            · subst hj; simpa using hai
            · simp [(hother j hj).1]
          · by_cases hj : j = i
            · subst hj; simp [s1]; omega
            · simp [s1, Ne.symm hj, (hother j hj).2]
        · right
          refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_⟩
          · by_cases hj : j = i
            · subst hj; simp [s1]; omega
            · simp [s1, Ne.symm hj, (hother j hj).1]
          · by_cases hj : j = i
            · subst hj; simp; omega
            · simp [(hother j hj).2]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    rw [hant, Finset.sum_pair hne]
    ring

lemma coeff_m11_list_sq (ps : List (MvPolynomial (Fin 2) ℝ)) :
    ((ps.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) =
      2 * (ps.map (fun p =>
        p.coeff 0 * p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) +
        p.coeff (Finsupp.single (0 : Fin 2) 1) * p.coeff (Finsupp.single (1 : Fin 2) 1))).sum := by
  let e0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 1
  let m11 : Fin 2 →₀ ℕ := e0 + e1
  induction ps with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, ih, mul_add]
    congr 1
    rw [sq, MvPolynomial.coeff_mul]
    have hant : Finset.antidiagonal m11 = {(0, m11), (m11, 0), (e0, e1), (e1, e0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have h0 : a 0 + b 0 = 1 := by
          have := congr_fun (congr_arg DFunLike.coe h) 0
          simp [m11, e0, e1] at this; exact this
        have h1 : a 1 + b 1 = 1 := by
          have := congr_fun (congr_arg DFunLike.coe h) 1
          simp [m11, e0, e1] at this; exact this
        have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
        have ha1 : a 1 = 0 ∨ a 1 = 1 := by omega
        rcases ha0 with ha0 | ha0 <;> rcases ha1 with ha1 | ha1
        · left
          refine ⟨Finsupp.ext fun j => by fin_cases j <;> simp [ha0, ha1],
                  Finsupp.ext fun j => by fin_cases j <;> simp [m11, e0, e1] <;> omega⟩
        · right; right; right
          refine ⟨Finsupp.ext fun j => by fin_cases j <;> simp [e1, ha0, ha1],
                  Finsupp.ext fun j => by fin_cases j <;> simp [e0] <;> omega⟩
        · right; right; left
          refine ⟨Finsupp.ext fun j => by fin_cases j <;> simp [e0, ha0, ha1],
                  Finsupp.ext fun j => by fin_cases j <;> simp [e1] <;> omega⟩
        · right; left
          refine ⟨Finsupp.ext fun j => by fin_cases j <;> simp [m11, e0, e1, ha0, ha1],
                  Finsupp.ext fun j => by fin_cases j <;> simp <;> omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [m11, add_comm]
    have hne1 : (0, m11) ∉ ({(m11, 0), (e0, e1), (e1, e0)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := congr_fun (congr_arg DFunLike.coe h.1) 0; simp [m11, e0, e1] at this
      · have := congr_fun (congr_arg DFunLike.coe h.1) 0; simp [e0] at this
      · have := congr_fun (congr_arg DFunLike.coe h.1) 1; simp [e1] at this
    have hne2 : (m11, 0) ∉ ({(e0, e1), (e1, e0)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congr_fun (congr_arg DFunLike.coe h.2) 1; simp [e1] at this
      · have := congr_fun (congr_arg DFunLike.coe h.2) 0; simp [e0] at this
    have hne3 : (e0, e1) ≠ (e1, e0) := by
      intro h; have := congr_fun (congr_arg DFunLike.coe (congr_arg Prod.fst h)) 0; simp [e0, e1] at this
    rw [hant, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    ring

lemma eval_aeval_poly {ι : Type*} (f : ι → Polynomial ℝ) (t : ℝ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.aeval f p).eval t = MvPolynomial.eval (fun i => (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

lemma eval_aeval_mv {ι κ : Type*} (f : ι → MvPolynomial κ ℝ) (v : κ → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval f p) = MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

lemma aeval_aeval_poly {ι κ : Type*} (f : ι → MvPolynomial κ ℝ) (g : κ → Polynomial ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.aeval g (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun i => MvPolynomial.aeval g (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih => simp [ih]

/-- Restrict a 2-variable polynomial to `p(T, 0) ∈ Polynomial ℝ`. -/
noncomputable def restrictX : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, 0]

/-- Restrict a 2-variable polynomial to `p(0, T) ∈ Polynomial ℝ`. -/
noncomputable def restrictY : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![0, Polynomial.X]

/-- Restrict a 2-variable polynomial to the diagonal `p(T, T) ∈ Polynomial ℝ`. -/
noncomputable def restrictDiag : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.X]

lemma restrictX_eval (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictX p).eval t = MvPolynomial.eval ![t, 0] p := by
  unfold restrictX
  rw [eval_aeval_poly]
  exact congr_arg (fun g => MvPolynomial.eval g p) (funext fun i => by fin_cases i <;> simp)

lemma restrictY_eval (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictY p).eval t = MvPolynomial.eval ![0, t] p := by
  unfold restrictY
  rw [eval_aeval_poly]
  exact congr_arg (fun g => MvPolynomial.eval g p) (funext fun i => by fin_cases i <;> simp)

lemma restrictDiag_eval (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (restrictDiag p).eval t = MvPolynomial.eval ![t, t] p := by
  unfold restrictDiag
  rw [eval_aeval_poly]
  exact congr_arg (fun g => MvPolynomial.eval g p) (funext fun i => by fin_cases i <;> simp)

lemma restrictX_coeff (p : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (restrictX p).coeff k = p.coeff (Finsupp.single (0 : Fin 2) k) := by
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ p.support,
      (restrictX (MvPolynomial.monomial m (p.coeff m))).coeff k =
      if m = Finsupp.single (0 : Fin 2) k then p.coeff m else 0 := by
    intro m _
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : restrictX (MvPolynomial.C (p.coeff m)) = Polynomial.C (p.coeff m) := by simp [restrictX]
    rw [hC]
    have hprod : restrictX (m.prod fun i e => MvPolynomial.X i ^ e) =
        if m 1 = 0 then Polynomial.X ^ (m 0) else 0 := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp only [restrictX, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hm1 : m 1 = 0
      · simp [hm1]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm1), zero_pow hm1, mul_zero]
    rw [hprod]
    by_cases hm1 : m 1 = 0
    · simp only [hm1, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm0 : k = m 0
      · have hmeq : m = Finsupp.single (0 : Fin 2) k := by
          ext j; fin_cases j <;> simp [hm0, hm1]
        rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h), ite_eq_left_iff.mpr (fun h => absurd hmeq h), mul_one]
      · have hne : m ≠ Finsupp.single (0 : Fin 2) k := by
          intro h; apply hm0
          have := congr_fun (congr_arg DFunLike.coe h) 0; simp at this; exact this.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm0), ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · have hne : m ≠ Finsupp.single (0 : Fin 2) k := by
        intro h; apply hm1
        have := congr_fun (congr_arg DFunLike.coe h) 1; simp at this; exact this
      simp [hm1, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single (0 : Fin 2) k ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 2) k)]
    · simp
    · intro m _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero fun m hm => by split_ifs with h; exact absurd (h ▸ hm) hmem; rfl]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

lemma restrictY_coeff (p : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    (restrictY p).coeff k = p.coeff (Finsupp.single (1 : Fin 2) k) := by
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ p.support,
      (restrictY (MvPolynomial.monomial m (p.coeff m))).coeff k =
      if m = Finsupp.single (1 : Fin 2) k then p.coeff m else 0 := by
    intro m _
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : restrictY (MvPolynomial.C (p.coeff m)) = Polynomial.C (p.coeff m) := by simp [restrictY]
    rw [hC]
    have hprod : restrictY (m.prod fun i e => MvPolynomial.X i ^ e) =
        if m 0 = 0 then Polynomial.X ^ (m 1) else 0 := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp only [restrictY, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hm0 : m 0 = 0
      · simp [hm0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm0), zero_pow hm0, zero_mul]
    rw [hprod]
    by_cases hm0 : m 0 = 0
    · simp only [hm0, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm1 : k = m 1
      · have hmeq : m = Finsupp.single (1 : Fin 2) k := by
          ext j; fin_cases j <;> simp [hm0, hm1]
        rw [ite_eq_left_iff.mpr (fun h => absurd hm1 h), ite_eq_left_iff.mpr (fun h => absurd hmeq h), mul_one]
      · have hne : m ≠ Finsupp.single (1 : Fin 2) k := by
          intro h; apply hm1
          have := congr_fun (congr_arg DFunLike.coe h) 1; simp at this; exact this.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hm1), ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · have hne : m ≠ Finsupp.single (1 : Fin 2) k := by
        intro h; apply hm0
        have := congr_fun (congr_arg DFunLike.coe h) 0; simp at this; exact this
      simp [hm0, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single (1 : Fin 2) k ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) k)]
    · simp
    · intro m _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero fun m hm => by split_ifs with h; exact absurd (h ▸ hm) hmem; rfl]
    exact (MvPolynomial.notMem_support_iff.mp hmem).symm

lemma restrictDiag_coeff_two (p : MvPolynomial (Fin 2) ℝ) :
    (restrictDiag p).coeff 2 =
      p.coeff (Finsupp.single (0 : Fin 2) 2) +
      p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) +
      p.coeff (Finsupp.single (1 : Fin 2) 2) := by
  let m20 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 2
  have hdeg2 : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 = 2 ↔ m ∈ ({m20, m11, m02} : Finset _) := by
    intro m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
      rcases h0 with h0 | h0 | h0
      · right; right; ext j; fin_cases j <;> simp [m02] <;> omega
      · right; left; ext j; fin_cases j <;> simp [m11] <;> omega
      · left; ext j; fin_cases j <;> simp [m20] <;> omega
    · rintro (rfl | rfl | rfl) <;> simp [m20, m11, m02]
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ p.support,
      (restrictDiag (MvPolynomial.monomial m (p.coeff m))).coeff 2 =
      if m ∈ ({m20, m11, m02} : Finset _) then p.coeff m else 0 := by
    intro m _
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : restrictDiag (MvPolynomial.C (p.coeff m)) = Polynomial.C (p.coeff m) := by simp [restrictDiag]
    rw [hC]
    have hprod : restrictDiag (m.prod fun i e => MvPolynomial.X i ^ e) = Polynomial.X ^ (m 0 + m 1) := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp [restrictDiag, pow_add]
    rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h2 : m 0 + m 1 = 2
    · rw [if_pos h2.symm, if_pos ((hdeg2 m).mp h2), mul_one]
    · rw [if_neg (Ne.symm h2), if_neg (fun hm => h2 ((hdeg2 m).mpr hm)), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hsub : p.support.filter (fun m => m ∈ ({m20, m11, m02} : Finset _)) ⊆ {m20, m11, m02} :=
    fun m hm => (Finset.mem_filter.mp hm).2
  rw [Finset.sum_subset hsub]
  · have hne1 : m20 ∉ ({m11, m02} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congr_fun (congr_arg DFunLike.coe h) 0; simp [m20, m11] at this
      · have := congr_fun (congr_arg DFunLike.coe h) 0; simp [m20, m02] at this
    have hne2 : m11 ≠ m02 := by
      intro h; have := congr_fun (congr_arg DFunLike.coe h) 0; simp [m11, m02] at this
    rw [Finset.sum_insert hne1, Finset.sum_pair hne2]
    ring
  · intro m hm hnot
    have hnot_supp : m ∉ p.support := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hm⟩)
    exact MvPolynomial.notMem_support_iff.mp hnot_supp

lemma restrictX_natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (restrictX p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [restrictX_coeff]
  by_contra hne
  have hmem : Finsupp.single (0 : Fin 2) k ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.single (0 : Fin 2) k).sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  simp at hle
  omega

lemma restrictY_natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (restrictY p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [restrictY_coeff]
  by_contra hne
  have hmem : Finsupp.single (1 : Fin 2) k ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.single (1 : Fin 2) k).sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  simp at hle
  omega

lemma restrictDiag_natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (restrictDiag p).natDegree ≤ p.totalDegree := by
  have heq : restrictDiag p = rayPoly (fun _ => (1 : ℝ)) p := by
    unfold restrictDiag rayPoly
    congr 1; ext i; fin_cases i <;> simp
  rw [heq]
  exact rayPoly_natDegree_le _ p

lemma poly_eq_zero_of_eval_Ioo (p : Polynomial ℝ) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p.eval t = 0) :
    p = 0 := by
  by_contra hp
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (p.roots.toFinset : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h t ht
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

lemma mv_coeff_sub {ι : Type*} (p q : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

lemma coeff_mul_X_m11_0 (p : MvPolynomial (Fin 2) ℝ) :
    (p * MvPolynomial.X (0 : Fin 2)).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) =
      p.coeff (Finsupp.single (1 : Fin 2) 1) := by
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 :=
    fun j => by fin_cases j <;> simp
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
    ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul]
  congr 1; ext j; fin_cases j <;> simp

lemma coeff_mul_X_m11_1 (p : MvPolynomial (Fin 2) ℝ) :
    (p * MvPolynomial.X (1 : Fin 2)).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) =
      p.coeff (Finsupp.single (0 : Fin 2) 1) := by
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 :=
    fun j => by fin_cases j <;> simp
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
    ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul]
  congr 1; ext j; fin_cases j <;> simp

lemma coeff_mul_X_e0_0 (p : MvPolynomial (Fin 2) ℝ) :
    (p * MvPolynomial.X (0 : Fin 2)).coeff (Finsupp.single (0 : Fin 2) 1) = p.coeff 0 := by
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_monomial_mul',
    ite_eq_left_iff.mpr (fun h => absurd le_rfl h), one_mul]
  simp

lemma coeff_mul_X_e0_1 (p : MvPolynomial (Fin 2) ℝ) :
    (p * MvPolynomial.X (1 : Fin 2)).coeff (Finsupp.single (0 : Fin 2) 1) = 0 := by
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_monomial_mul', ite_eq_right_iff.mpr]
  intro h; have := h 1; simp at this

/-- **Theorem 1.3(a), part 3 proved (zero cited hypotheses):**
    `D_Put(x_1 x_2; Δ_n) = ⊤` for every `n ≥ 2`. -/
theorem thm_1_3_a_putinar_eps0_proved (n : ℕ) (hn : 2 ≤ n) :
    dPutinar n (simplexTestPoly n hn 0) = ⊤ := by
  unfold dPutinar
  suffices hempty : { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧
      InPutinarModule n D (simplexTestPoly n hn 0) } = ∅ by
    rw [hempty, sInf_empty]
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro D _ hput
  obtain ⟨_, qs, s1s, s2s, q3s, _, _, _, _, heq⟩ := putinar_reduce_to_2var n D hn 0 hput
  have hvanX : ∀ l : List (MvPolynomial (Fin 2) ℝ),
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval ![t, 0] ((l.map (fun p => p ^ 2)).sum) = 0) →
      ∀ p ∈ l, p.coeff 0 = 0 ∧ p.coeff (Finsupp.single (0 : Fin 2) 1) = 0 := by
    intro l hl p hp
    have hp0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (restrictX p).eval t = 0 := by
      intro t ht
      rw [restrictX_eval]
      have hsum0 := hl t ht
      have hge : (MvPolynomial.eval ![t, 0] p) ^ 2 ≤
          MvPolynomial.eval ![t, 0] ((l.map (fun q => q ^ 2)).sum) := by
        clear hl hsum0
        induction l with
        | nil => exact absurd hp List.not_mem_nil
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, map_add, map_pow]
          rcases List.mem_cons.mp hp with rfl | hr
          · linarith [eval_list_sq_nonneg r ![t, 0]]
          · linarith [sq_nonneg (MvPolynomial.eval ![t, 0] a), ih hr]
      have hsq0 : (MvPolynomial.eval ![t, 0] p) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hrz : restrictX p = 0 := poly_eq_zero_of_eval_Ioo _ hp0
    have hc0 := congr_arg (fun q => Polynomial.coeff q 0) hrz
    have hc1 := congr_arg (fun q => Polynomial.coeff q 1) hrz
    rw [restrictX_coeff, Finsupp.single_zero, Polynomial.coeff_zero] at hc0
    rw [restrictX_coeff, Polynomial.coeff_zero] at hc1
    exact ⟨hc0, hc1⟩
  have hvanY : ∀ l : List (MvPolynomial (Fin 2) ℝ),
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval ![0, t] ((l.map (fun p => p ^ 2)).sum) = 0) →
      ∀ p ∈ l, p.coeff 0 = 0 ∧ p.coeff (Finsupp.single (1 : Fin 2) 1) = 0 := by
    intro l hl p hp
    have hp0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (restrictY p).eval t = 0 := by
      intro t ht
      rw [restrictY_eval]
      have hsum0 := hl t ht
      have hge : (MvPolynomial.eval ![0, t] p) ^ 2 ≤
          MvPolynomial.eval ![0, t] ((l.map (fun q => q ^ 2)).sum) := by
        clear hl hsum0
        induction l with
        | nil => exact absurd hp List.not_mem_nil
        | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, map_add, map_pow]
          rcases List.mem_cons.mp hp with rfl | hr
          · linarith [eval_list_sq_nonneg r ![0, t]]
          · linarith [sq_nonneg (MvPolynomial.eval ![0, t] a), ih hr]
      have hsq0 : (MvPolynomial.eval ![0, t] p) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hrz : restrictY p = 0 := poly_eq_zero_of_eval_Ioo _ hp0
    have hc0 := congr_arg (fun q => Polynomial.coeff q 0) hrz
    have hc1 := congr_arg (fun q => Polynomial.coeff q 1) hrz
    rw [restrictY_coeff, Finsupp.single_zero, Polynomial.coeff_zero] at hc0
    rw [restrictY_coeff, Polynomial.coeff_zero] at hc1
    exact ⟨hc0, hc1⟩
  have hx_axis : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval ![t, 0] ((qs.map (fun p => p ^ 2)).sum) = 0 ∧
      MvPolynomial.eval ![t, 0] ((s1s.map (fun p => p ^ 2)).sum) = 0 ∧
      MvPolynomial.eval ![t, 0] ((q3s.map (fun p => p ^ 2)).sum) = 0 := by
    intro t ⟨ht0, ht1⟩
    have hev := congr_arg (MvPolynomial.eval ![t, 0]) heq
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero, sub_zero] at hev
    have h0 := eval_list_sq_nonneg qs ![t, 0]
    have h1 := eval_list_sq_nonneg s1s ![t, 0]
    have h3 := eval_list_sq_nonneg q3s ![t, 0]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hy_axis : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval ![0, t] ((qs.map (fun p => p ^ 2)).sum) = 0 ∧
      MvPolynomial.eval ![0, t] ((s2s.map (fun p => p ^ 2)).sum) = 0 ∧
      MvPolynomial.eval ![0, t] ((q3s.map (fun p => p ^ 2)).sum) = 0 := by
    intro t ⟨ht0, ht1⟩
    have hev := congr_arg (MvPolynomial.eval ![0, t]) heq
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, add_zero, sub_zero] at hev
    have h0 := eval_list_sq_nonneg qs ![0, t]
    have h2 := eval_list_sq_nonneg s2s ![0, t]
    have h3 := eval_list_sq_nonneg q3s ![0, t]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hqX := hvanX qs (fun t ht => (hx_axis t ht).1)
  have hqY := hvanY qs (fun t ht => (hy_axis t ht).1)
  have hs1X := hvanX s1s (fun t ht => (hx_axis t ht).2.1)
  have hs2Y := hvanY s2s (fun t ht => (hy_axis t ht).2.1)
  have hq3X := hvanX q3s (fun t ht => (hx_axis t ht).2.2)
  have hq3Y := hvanY q3s (fun t ht => (hy_axis t ht).2.2)
  let m11 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  have hm11 := congr_arg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff m11) heq
  have hlhs : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C (0 : ℝ)).coeff m11 = 1 := by
    rw [map_zero, add_zero, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
      MvPolynomial.coeff_monomial, if_pos rfl]
  rw [hlhs, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hm11
  have h3sub : ((q3s.map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X 0 - MvPolynomial.X 1)).coeff m11 =
      ((q3s.map (fun p => p ^ 2)).sum).coeff m11 -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 1 1) -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 0 1) := by
    rw [mul_sub, mul_sub, mul_one, mv_coeff_sub, mv_coeff_sub,
      coeff_mul_X_m11_0, coeff_mul_X_m11_1]
  rw [coeff_mul_X_m11_0, coeff_mul_X_m11_1, h3sub,
    coeff_m11_list_sq, coeff_single_list_sq, coeff_single_list_sq,
    coeff_m11_list_sq, coeff_single_list_sq, coeff_single_list_sq] at hm11
  have hz1 : (qs.map (fun p => p.coeff 0 * p.coeff m11 +
      p.coeff (Finsupp.single 0 1) * p.coeff (Finsupp.single 1 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hqX p hp).1, (hqX p hp).2, zero_mul, zero_mul, add_zero]
  have hz2 : (s1s.map (fun p => p.coeff 0 * p.coeff (Finsupp.single 1 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hs1X p hp).1, zero_mul]
  have hz3 : (s2s.map (fun p => p.coeff 0 * p.coeff (Finsupp.single 0 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hs2Y p hp).1, zero_mul]
  have hz4 : (q3s.map (fun p => p.coeff 0 * p.coeff m11 +
      p.coeff (Finsupp.single 0 1) * p.coeff (Finsupp.single 1 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hq3X p hp).1, (hq3X p hp).2, zero_mul, zero_mul, add_zero]
  have hz5 : (q3s.map (fun p => p.coeff 0 * p.coeff (Finsupp.single 1 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hq3X p hp).1, zero_mul]
  have hz6 : (q3s.map (fun p => p.coeff 0 * p.coeff (Finsupp.single 0 1))).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [(hq3X p hp).1, zero_mul]
  rw [hz1, hz2, hz3, hz4, hz5, hz6] at hm11
  norm_num at hm11

/-! ### 6. Chebyshev Bound, Euclidean Norm Helpers, and Row 4 (`thm_1_3_a_putinar_lower_proved`) -/

lemma chebyshev_T_cosh (m : ℕ) (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cosh u) = Real.cosh ((m : ℝ) * u) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
        simpa [Nat.cast_add, add_assoc] using h
      rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      have hadd := Real.cosh_add (((k : ℝ) + 1) * u) u
      have hsub := Real.cosh_sub (((k : ℝ) + 1) * u) u
      have h1 : ((k : ℝ) + 1) * u + u = ((k + 2 : ℕ) : ℝ) * u := by push_cast; ring
      have h2 : ((k : ℝ) + 1) * u - u = (k : ℝ) * u := by ring
      have h3 : ((k + 1 : ℕ) : ℝ) * u = ((k : ℝ) + 1) * u := by push_cast; ring
      rw [h1] at hadd
      rw [h2] at hsub
      rw [h3]
      linarith

lemma chebyshev_T_ge_one_and_mono (m : ℕ) :
    (∀ x : ℝ, 1 ≤ x → 1 ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x) ∧
    (∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y ∧
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y - (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x ≤
        (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval y -
          (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x) := by
  induction m with
  | zero =>
    refine ⟨fun x _ => by simp, fun x y _ hxy => ⟨by simp, ?_⟩⟩
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, sub_self,
      zero_add, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    linarith
  | succ k ih =>
    have hrec : ∀ z : ℝ,
        (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval z =
          2 * z * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval z -
            (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval z := by
      intro z
      have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
      have h' : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        simpa [Nat.cast_add, add_assoc] using h
      rw [h', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
    have hge : ∀ x : ℝ, 1 ≤ x → 1 ≤ (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x := by
      intro x hx
      have h1 := (ih.2 1 x le_rfl hx).2
      have hk1 : (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval 1 = 1 := by
        simpa using chebyshev_T_cosh k 0
      have hk2 : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval 1 = 1 := by
        simpa using chebyshev_T_cosh (k + 1) 0
      have hge_k := ih.1 x hx
      rw [hk1, hk2] at h1
      linarith
    refine ⟨hge, fun x y hx hxy => ?_⟩
    have hprev := ih.2 x y hx hxy
    have hmono : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval x ≤
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval y := by linarith
    refine ⟨hmono, ?_⟩
    rw [hrec y, hrec x]
    have hy1 : 1 ≤ (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval y := hge y (le_trans hx hxy)
    nlinarith

lemma chebyshev_T_abs_neg (m : ℕ) (z : ℝ) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-z)| =
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval z| := by
  have heq : (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-z) =
      (-1 : ℝ) ^ m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval z := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
            2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
              Polynomial.Chebyshev.T ℝ (k : ℤ) := by
          have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
          simpa [Nat.cast_add, add_assoc] using h
        rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
          ih (k + 1) (by omega), ih k (by omega)]
        rw [pow_succ, pow_succ]
        ring
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Bound `|T_m(z)| ≤ 2` for `0 ≤ m ≤ r` (`r ≥ 1`) and `1 ≤ |z| ≤ 1 + 2 / (7 r^2)`. -/
lemma chebyshev_T_le_two (r m : ℕ) (hr : 1 ≤ r) (hm : m ≤ r) (z : ℝ)
    (hz1 : 1 ≤ |z|) (hz2 : |z| ≤ 1 + 2 / (7 * (r : ℝ) ^ 2)) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval z| ≤ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have habs : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval z| =
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval |z| := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, abs_of_nonneg (le_trans (by norm_num) ((chebyshev_T_ge_one_and_mono m).1 z (by rwa [abs_of_nonneg hz] at hz1)))]
    · rw [abs_of_nonpos hz, ← chebyshev_T_abs_neg m z,
        abs_of_nonneg (le_trans (by norm_num) ((chebyshev_T_ge_one_and_mono m).1 (-z) (by rwa [abs_of_nonpos hz] at hz1)))]
  rw [habs]
  set u : ℝ := 6 / (5 * (r : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hcosh_lb : 1 + 2 / (7 * (r : ℝ) ^ 2) ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    have hexp1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu0 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp2 : 1 - u ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      linarith
    have hquad : 2 / (7 * (r : ℝ) ^ 2) ≤ u ^ 2 / 4 := by
      dsimp only [u]
      have h1 : (6 / (5 * (r : ℝ))) ^ 2 / 4 = 9 / (25 * (r : ℝ) ^ 2) := by
        field_simp [ne_of_gt hrpos]; ring
      rw [h1]
      have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hle_cosh : (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval |z| ≤ Real.cosh ((m : ℝ) * u) := by
    rw [← chebyshev_T_cosh m u]
    exact ((chebyshev_T_ge_one_and_mono m).2 |z| (Real.cosh u) hz1 (le_trans hz2 hcosh_lb)).1
  have hmu : (m : ℝ) * u ≤ 6 / 5 := by
    dsimp only [u]
    have hm' : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hm
    have : (m : ℝ) * (6 / (5 * (r : ℝ))) ≤ (r : ℝ) * (6 / (5 * (r : ℝ))) := by
      gcongr
    have hr_cancel : (r : ℝ) * (6 / (5 * (r : ℝ))) = 6 / 5 := by
      field_simp [ne_of_gt hrpos]
    linarith
  have hcosh_mono : Real.cosh ((m : ℝ) * u) ≤ Real.cosh (6 / 5 : ℝ) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have he1 : Real.exp ((m : ℝ) * u) ≤ Real.exp (6 / 5 : ℝ) := Real.exp_le_exp.mpr hmu
    have he2 : Real.exp (-((m : ℝ) * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (m : ℝ) * u := by positivity
      linarith
    have hprod : (Real.exp ((m : ℝ) * u) - 1) * (Real.exp (6 / 5 : ℝ) - Real.exp ((m : ℝ) * u)) ≥ 0 := by
      have : 1 ≤ Real.exp ((m : ℝ) * u) := Real.one_le_exp (by positivity)
      nlinarith
    have hpos1 : 0 < Real.exp ((m : ℝ) * u) := Real.exp_pos _
    have hpos2 : 0 < Real.exp (6 / 5 : ℝ) := Real.exp_pos _
    have hexp_inv : ∀ t : ℝ, Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg
    rw [hexp_inv, hexp_inv]
    have hdiff : (Real.exp (6 / 5 : ℝ) + (Real.exp (6 / 5 : ℝ))⁻¹) -
        (Real.exp ((m : ℝ) * u) + (Real.exp ((m : ℝ) * u))⁻¹) =
        (Real.exp (6 / 5 : ℝ) - Real.exp ((m : ℝ) * u)) *
          (1 - 1 / (Real.exp ((m : ℝ) * u) * Real.exp (6 / 5 : ℝ))) := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
      ring
    have hgt1 : 1 ≤ Real.exp ((m : ℝ) * u) * Real.exp (6 / 5 : ℝ) := by
      have h1 : 1 ≤ Real.exp ((m : ℝ) * u) := Real.one_le_exp (by positivity)
      have h2 : 1 ≤ Real.exp (6 / 5 : ℝ) := Real.one_le_exp (by norm_num)
      nlinarith
    have hfrac : 0 ≤ 1 - 1 / (Real.exp ((m : ℝ) * u) * Real.exp (6 / 5 : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hgt1
    nlinarith
  have hcosh_65 : Real.cosh (6 / 5 : ℝ) ≤ 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hpow5 : (Real.exp (6 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have h65_lt : Real.exp (6 / 5 : ℝ) < 3.4 := by
      by_contra hge
      push Not at hge
      have h1 : (3.4 : ℝ) ^ 5 ≤ (Real.exp (6 / 5 : ℝ)) ^ 5 := by gcongr
      have h2 : (Real.exp 1) ^ 6 < (2.72 : ℝ) ^ 6 := by gcongr
      rw [hpow5] at h1
      norm_num at h1 h2
      linarith
    have h65_gt : (2 : ℝ) < Real.exp (6 / 5 : ℝ) := by
      have h := Real.add_one_le_exp (6 / 5 : ℝ)
      linarith
    have hinv_lt : (Real.exp (6 / 5 : ℝ))⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  linarith

/-- Extrapolation on `[0, b]` from `[δ, b]` where `δ = b / (8 r^2)` (`b > 0, r ≥ 1`):
    if `|p(t)| ≤ M` on `[δ, b]` and `deg(p) ≤ r`, then `|p(t)| ≤ 2 M` on `[0, b]`. -/
lemma chebyshev_extrap_zero_to_b (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (b M : ℝ) (hb : 0 < b) (hM : 0 ≤ M)
    (p : Polynomial ℝ) (hpdeg : p.natDegree ≤ r)
    (hbound : ∀ t ∈ Set.Icc (b / (8 * (r : ℝ) ^ 2)) b, |p.eval t| ≤ M) :
    ∀ t ∈ Set.Icc 0 b, |p.eval t| ≤ 2 * M := by
  set δ : ℝ := b / (8 * (r : ℝ) ^ 2)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hδlt : δ < b := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    nlinarith
  intro t ⟨ht0, htb⟩
  by_cases htd : δ ≤ t
  · linarith [hbound t ⟨htd, htb⟩]
  · push Not at htd
    have htnot : t ∉ Set.Ioo δ b := fun h => by linarith [h.1]
    have hex := hCheb r p hpdeg δ b M hδlt hbound t htnot
    set z : ℝ := (2 * t - (δ + b)) / (b - δ)
    have hneg : z ≤ -1 := by
      dsimp only [z]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hz1 : 1 ≤ |z| := by rw [abs_of_nonpos (by linarith)]; linarith
    have hz2 : |z| ≤ 1 + 2 / (7 * (r : ℝ) ^ 2) := by
      rw [abs_of_nonpos (by linarith)]
      have hle : -z ≤ (b + δ) / (b - δ) := by
        dsimp only [z]
        rw [← neg_div, div_le_div_iff_of_pos_right (by linarith)]
        linarith
      have hrat : (b + δ) / (b - δ) = (8 * (r : ℝ) ^ 2 + 1) / (8 * (r : ℝ) ^ 2 - 1) := by
        dsimp only [δ]
        have hr2ne : (8 * (r : ℝ) ^ 2) ≠ 0 := by positivity
        have hsubne : (8 * (r : ℝ) ^ 2 - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          nlinarith
        have hbdne : b - b / (8 * (r : ℝ) ^ 2) ≠ 0 := by linarith
        field_simp [hr2ne, hsubne, hbdne]
      have hbound2 : (8 * (r : ℝ) ^ 2 + 1) / (8 * (r : ℝ) ^ 2 - 1) ≤ 1 + 2 / (7 * (r : ℝ) ^ 2) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hd1 : (0 : ℝ) < 8 * (r : ℝ) ^ 2 - 1 := by nlinarith
        have hd2 : (0 : ℝ) < 7 * (r : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ hd1]
        have : (1 + 2 / (7 * (r : ℝ) ^ 2)) * (8 * (r : ℝ) ^ 2 - 1) =
            8 * (r : ℝ) ^ 2 - 1 + (16 * (r : ℝ) ^ 2 - 2) / (7 * (r : ℝ) ^ 2) := by
          field_simp [ne_of_gt hd2]; ring
        rw [this]
        have hfrac : (2 : ℝ) ≤ (16 * (r : ℝ) ^ 2 - 2) / (7 * (r : ℝ) ^ 2) := by
          rw [le_div_iff₀ hd2]; nlinarith
        linarith
      linarith
    have hT := chebyshev_T_le_two r r hr le_rfl z hz1 hz2
    have hmul : |(Polynomial.Chebyshev.T ℝ (r : ℤ)).eval z| * M ≤ 2 * M :=
      mul_le_mul_of_nonneg_right hT hM
    exact le_trans hex hmul

/-- Linear combination `∑ i, u i • ps[i]` of a list of 2-variable polynomials. -/
noncomputable def listLinComb (ps : List (MvPolynomial (Fin 2) ℝ)) (u : Fin ps.length → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i : Fin ps.length, MvPolynomial.C (u i) * ps[i]

lemma listLinComb_totalDegree_le (ps : List (MvPolynomial (Fin 2) ℝ)) (r : ℕ)
    (hdeg : ∀ p ∈ ps, p.totalDegree ≤ r) (u : Fin ps.length → ℝ) :
    (listLinComb ps u).totalDegree ≤ r :=
  totalDegree_sum_le _ _ r fun i _ =>
    le_trans (totalDegree_C_mul_le _ _) (hdeg _ (List.getElem_mem i.isLt))

lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

lemma eval_list_sq_eq_list_sum (ps : List (MvPolynomial (Fin 2) ℝ)) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x ((ps.map (fun p => p ^ 2)).sum) =
      (ps.map (fun p => (MvPolynomial.eval x p) ^ 2)).sum := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih]

lemma abs_eval_listLinComb_le (ps : List (MvPolynomial (Fin 2) ℝ)) (u : Fin ps.length → ℝ)
    (hu : ∑ i : Fin ps.length, (u i) ^ 2 = 1) (x : Fin 2 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hle : MvPolynomial.eval x ((ps.map (fun p => p ^ 2)).sum) ≤ B ^ 2) :
    |MvPolynomial.eval x (listLinComb ps u)| ≤ B := by
  have heval_sum : MvPolynomial.eval x ((ps.map (fun p => p ^ 2)).sum) =
      ∑ i : Fin ps.length, (MvPolynomial.eval x ps[i]) ^ 2 := by
    rw [eval_list_sq_eq_list_sum, list_sum_map_eq_fin_sum]
  rw [heval_sum] at hle
  unfold listLinComb
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => MvPolynomial.eval x ps[i])
  rw [hu, one_mul] at hcs
  have hsq : (∑ i : Fin ps.length, u i * MvPolynomial.eval x ps[i]) ^ 2 ≤ B ^ 2 := le_trans hcs hle
  exact abs_le_of_sq_le_sq hsq hB

/-- Euclidean norm of a `Fin k → ℝ` vector. -/
noncomputable def vecNorm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin k, (v i) ^ 2)

lemma vecNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_le_of_unit_bounds {k : ℕ} (v : Fin k → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ u : Fin k → ℝ, (∑ i : Fin k, (u i) ^ 2 = 1) → |∑ i : Fin k, u i * v i| ≤ B) :
    vecNorm v ≤ B := by
  by_cases h0 : ∑ i : Fin k, (v i) ^ 2 = 0
  · unfold vecNorm; rw [h0, Real.sqrt_zero]; exact hB
  · have hpos : 0 < ∑ i : Fin k, (v i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm h0)
    have hnpos : 0 < vecNorm v := Real.sqrt_pos.mpr hpos
    let u : Fin k → ℝ := fun i => v i / vecNorm v
    have hu : ∑ i : Fin k, (u i) ^ 2 = 1 := by
      dsimp only [u]
      have hterm : ∀ i : Fin k, (v i / vecNorm v) ^ 2 = (v i) ^ 2 * ((vecNorm v) ^ 2)⁻¹ := fun i => by
        rw [div_pow, div_eq_mul_inv]
      simp_rw [hterm, ← Finset.sum_mul]
      unfold vecNorm
      rw [Real.sq_sqrt (le_of_lt hpos), mul_inv_cancel₀ (ne_of_gt hpos)]
    have hdot : ∑ i : Fin k, u i * v i = vecNorm v := by
      dsimp only [u]
      have hterm : ∀ i : Fin k, v i / vecNorm v * v i = (v i) ^ 2 * (vecNorm v)⁻¹ := fun i => by
        rw [div_eq_mul_inv]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← div_eq_mul_inv, div_eq_iff (ne_of_gt hnpos), ← sq]
      unfold vecNorm
      rw [Real.sq_sqrt (le_of_lt hpos)]
    have hb := h u hu
    rw [hdot, abs_of_pos hnpos] at hb
    exact hb

lemma abs_dot_le_vecNorm_mul {k : ℕ} (a b : Fin k → ℝ) :
    |∑ i : Fin k, a i * b i| ≤ vecNorm a * vecNorm b := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hnn_a : 0 ≤ ∑ i : Fin k, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn_b : 0 ≤ ∑ i : Fin k, (b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : (∑ i : Fin k, a i * b i) ^ 2 ≤ (vecNorm a * vecNorm b) ^ 2 := by
    unfold vecNorm
    rw [mul_pow, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]
    exact hcs
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg a) (vecNorm_nonneg b))

lemma vecNorm_add_le {k : ℕ} (a b : Fin k → ℝ) :
    vecNorm (fun i => a i + b i) ≤ vecNorm a + vecNorm b := by
  refine vecNorm_le_of_unit_bounds _ _ (add_nonneg (vecNorm_nonneg a) (vecNorm_nonneg b)) ?_
  intro u hu
  have hu1 : vecNorm u = 1 := by unfold vecNorm; rw [hu, Real.sqrt_one]
  have hsplit : ∑ i : Fin k, u i * (a i + b i) = (∑ i, u i * a i) + (∑ i, u i * b i) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  have ha := abs_dot_le_vecNorm_mul u a
  have hb := abs_dot_le_vecNorm_mul u b
  rw [hu1, one_mul] at ha hb
  exact le_trans (abs_add_le _ _) (add_le_add ha hb)

lemma vecNorm_neg {k : ℕ} (a : Fin k → ℝ) : vecNorm (fun i => -a i) = vecNorm a := by
  unfold vecNorm; simp

lemma listLinComb_coeff (ps : List (MvPolynomial (Fin 2) ℝ)) (u : Fin ps.length → ℝ)
    (m : Fin 2 →₀ ℕ) :
    (listLinComb ps u).coeff m = ∑ i : Fin ps.length, u i * ps[i].coeff m := by
  unfold listLinComb
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.coeff_C_mul]

/-- Bound on `|s.coeff m11|` and first derivatives for a symmetric-axis SoS `s` (`Term 1` & `Term 2`). -/
lemma term_diag_bounds (hMar : MarkovPolyIneqHyp) (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (ps : List (MvPolynomial (Fin 2) ℝ))
    (hdeg : ∀ p ∈ ps, p.totalDegree ≤ r)
    (b L0 Lx Ldiag Cdiag : ℝ)
    (hb : 0 < b) (hL0 : 0 ≤ L0) (hLx : 0 ≤ Lx) (hLdiag : 0 ≤ Ldiag) (hCdiag : 0 ≤ Cdiag)
    (h0 : MvPolynomial.eval ![0, 0] ((ps.map (fun p => p ^ 2)).sum) ≤ L0 ^ 2)
    (hx : ∀ t ∈ Set.Icc 0 (2 * b), MvPolynomial.eval ![t, 0] ((ps.map (fun p => p ^ 2)).sum) ≤ Lx ^ 2)
    (hy : ∀ t ∈ Set.Icc 0 (2 * b), MvPolynomial.eval ![0, t] ((ps.map (fun p => p ^ 2)).sum) ≤ Lx ^ 2)
    (hdiag : ∀ t ∈ Set.Icc 0 b,
      MvPolynomial.eval ![t, t] ((ps.map (fun p => p ^ 2)).sum) ≤ (Ldiag * t + Cdiag) ^ 2) :
    let e0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1
    let e1 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 1
    let m11 : Fin 2 →₀ ℕ := e0 + e1
    vecNorm (fun i : Fin ps.length => ps[i].coeff 0) ≤ L0 ∧
    vecNorm (fun i : Fin ps.length => ps[i].coeff e0) ≤ ((r : ℝ) ^ 2 / b) * Lx ∧
    vecNorm (fun i : Fin ps.length => ps[i].coeff e1) ≤ ((r : ℝ) ^ 2 / b) * Lx ∧
    vecNorm (fun i : Fin ps.length => ps[i].coeff m11) ≤
      (4 * (r : ℝ) ^ 2 / b) * (Ldiag + 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b) +
      ((r : ℝ) ^ 4 / b ^ 2) * Lx := by
  intro e0 e1 m11
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hnorm0 : vecNorm (fun i : Fin ps.length => ps[i].coeff 0) ≤ L0 := by
    refine vecNorm_le_of_unit_bounds _ L0 hL0 fun u hu => ?_
    have hev := abs_eval_listLinComb_le ps u hu ![0, 0] L0 hL0 h0
    have hcoeff0 : MvPolynomial.eval ![0, 0] (listLinComb ps u) =
        ∑ i : Fin ps.length, u i * ps[i].coeff 0 := by
      rw [← restrictX_eval, ← Polynomial.coeff_zero_eq_eval_zero, restrictX_coeff,
        Finsupp.single_zero, listLinComb_coeff]
    rwa [hcoeff0] at hev
  have hnormX : vecNorm (fun i : Fin ps.length => ps[i].coeff e0) ≤ ((r : ℝ) ^ 2 / b) * Lx := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let q := restrictX (listLinComb ps u)
    have hqdeg : q.natDegree ≤ r := le_trans (restrictX_natDegree_le _) (listLinComb_totalDegree_le ps r hdeg u)
    have hqb : ∀ t ∈ Set.Icc 0 (2 * b), |q.eval t| ≤ Lx := fun t ht => by
      rw [restrictX_eval]
      exact abs_eval_listLinComb_le ps u hu ![t, 0] Lx hLx (hx t ht)
    have hm1 := hMar r q hqdeg 0 (2 * b) Lx (by linarith) hqb 0 ⟨le_rfl, by linarith⟩
    have hder : q.derivative.eval 0 = ∑ i : Fin ps.length, u i * ps[i].coeff e0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one, q, restrictX_coeff, listLinComb_coeff]
      rfl
    rw [hder] at hm1
    have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * Lx = (r : ℝ) ^ 2 / b * Lx := by
      field_simp [ne_of_gt hb]; ring
    rwa [hsimp] at hm1
  have hnormY : vecNorm (fun i : Fin ps.length => ps[i].coeff e1) ≤ ((r : ℝ) ^ 2 / b) * Lx := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let q := restrictY (listLinComb ps u)
    have hqdeg : q.natDegree ≤ r := le_trans (restrictY_natDegree_le _) (listLinComb_totalDegree_le ps r hdeg u)
    have hqb : ∀ t ∈ Set.Icc 0 (2 * b), |q.eval t| ≤ Lx := fun t ht => by
      rw [restrictY_eval]
      exact abs_eval_listLinComb_le ps u hu ![0, t] Lx hLx (hy t ht)
    have hm1 := hMar r q hqdeg 0 (2 * b) Lx (by linarith) hqb 0 ⟨le_rfl, by linarith⟩
    have hder : q.derivative.eval 0 = ∑ i : Fin ps.length, u i * ps[i].coeff e1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one, q, restrictY_coeff, listLinComb_coeff]
      rfl
    rw [hder] at hm1
    have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * Lx = (r : ℝ) ^ 2 / b * Lx := by
      field_simp [ne_of_gt hb]; ring
    rwa [hsimp] at hm1
  have hnormXX : vecNorm (fun i : Fin ps.length => ps[i].coeff (Finsupp.single (0 : Fin 2) 2)) ≤
      ((r : ℝ) ^ 4 / (2 * b ^ 2)) * Lx := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let q := restrictX (listLinComb ps u)
    have hqdeg : q.natDegree ≤ r := le_trans (restrictX_natDegree_le _) (listLinComb_totalDegree_le ps r hdeg u)
    have hqb : ∀ t ∈ Set.Icc 0 (2 * b), |q.eval t| ≤ Lx := fun t ht => by
      rw [restrictX_eval]
      exact abs_eval_listLinComb_le ps u hu ![t, 0] Lx hLx (hx t ht)
    have hm1 : ∀ t ∈ Set.Icc 0 (2 * b), |q.derivative.eval t| ≤ ((r : ℝ) ^ 2 / b) * Lx := fun t ht => by
      have h := hMar r q hqdeg 0 (2 * b) Lx (by linarith) hqb t ht
      have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * Lx = (r : ℝ) ^ 2 / b * Lx := by
        field_simp [ne_of_gt hb]; ring
      rwa [hsimp] at h
    have hq'deg : q.derivative.natDegree ≤ r :=
      le_trans (Polynomial.natDegree_derivative_le q) (le_trans (Nat.sub_le _ 1) hqdeg)
    have hm2 := hMar r q.derivative hq'deg 0 (2 * b) (((r : ℝ) ^ 2 / b) * Lx) (by linarith) hm1
      0 ⟨le_rfl, by linarith⟩
    have hder2 : q.derivative.derivative.eval 0 =
        2 * ∑ i : Fin ps.length, u i * ps[i].coeff (Finsupp.single (0 : Fin 2) 2) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one, q, restrictX_coeff, listLinComb_coeff]
      push_cast; ring
    rw [hder2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm2
    have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * ((r : ℝ) ^ 2 / b * Lx) =
        2 * ((r : ℝ) ^ 4 / (2 * b ^ 2) * Lx) := by
      field_simp [ne_of_gt hb]; ring
    linarith
  have hnormYY : vecNorm (fun i : Fin ps.length => ps[i].coeff (Finsupp.single (1 : Fin 2) 2)) ≤
      ((r : ℝ) ^ 4 / (2 * b ^ 2)) * Lx := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let q := restrictY (listLinComb ps u)
    have hqdeg : q.natDegree ≤ r := le_trans (restrictY_natDegree_le _) (listLinComb_totalDegree_le ps r hdeg u)
    have hqb : ∀ t ∈ Set.Icc 0 (2 * b), |q.eval t| ≤ Lx := fun t ht => by
      rw [restrictY_eval]
      exact abs_eval_listLinComb_le ps u hu ![0, t] Lx hLx (hy t ht)
    have hm1 : ∀ t ∈ Set.Icc 0 (2 * b), |q.derivative.eval t| ≤ ((r : ℝ) ^ 2 / b) * Lx := fun t ht => by
      have h := hMar r q hqdeg 0 (2 * b) Lx (by linarith) hqb t ht
      have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * Lx = (r : ℝ) ^ 2 / b * Lx := by
        field_simp [ne_of_gt hb]; ring
      rwa [hsimp] at h
    have hq'deg : q.derivative.natDegree ≤ r :=
      le_trans (Polynomial.natDegree_derivative_le q) (le_trans (Nat.sub_le _ 1) hqdeg)
    have hm2 := hMar r q.derivative hq'deg 0 (2 * b) (((r : ℝ) ^ 2 / b) * Lx) (by linarith) hm1
      0 ⟨le_rfl, by linarith⟩
    have hder2 : q.derivative.derivative.eval 0 =
        2 * ∑ i : Fin ps.length, u i * ps[i].coeff (Finsupp.single (1 : Fin 2) 2) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one, q, restrictY_coeff, listLinComb_coeff]
      push_cast; ring
    rw [hder2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hm2
    have hsimp : 2 * (r : ℝ) ^ 2 / (2 * b - 0) * ((r : ℝ) ^ 2 / b * Lx) =
        2 * ((r : ℝ) ^ 4 / (2 * b ^ 2) * Lx) := by
      field_simp [ne_of_gt hb]; ring
    linarith
  have hnormDiag2 :
      vecNorm (fun i : Fin ps.length =>
        ps[i].coeff (Finsupp.single (0 : Fin 2) 2) + ps[i].coeff m11 +
        ps[i].coeff (Finsupp.single (1 : Fin 2) 2)) ≤
      (4 * (r : ℝ) ^ 2 / b) * (Ldiag + 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b) := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let h := restrictDiag (listLinComb ps u)
    have hhdeg : h.natDegree ≤ r :=
      le_trans (restrictDiag_natDegree_le _) (listLinComb_totalDegree_le ps r hdeg u)
    let w := Polynomial.divX h
    have hwdeg : w.natDegree ≤ r := le_trans (Polynomial.natDegree_divX_le) hhdeg
    set M := Ldiag + 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b
    have hMnn : 0 ≤ M := by dsimp only [M]; positivity
    have hw_sub : ∀ t ∈ Set.Icc (b / (8 * (r : ℝ) ^ 2)) b, |w.eval t| ≤ M := by
      intro t ⟨htd, htb⟩
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) htd
      have hdiv_eq : t * w.eval t = h.eval t - h.eval 0 := by
        have h1 := congr_arg (Polynomial.eval t) (Polynomial.X_mul_divX_add h)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.coeff_zero_eq_eval_zero] at h1
        linarith
      have hht : |h.eval t| ≤ Ldiag * t + Cdiag := by
        rw [restrictDiag_eval]
        exact abs_eval_listLinComb_le ps u hu ![t, t] (Ldiag * t + Cdiag) (by positivity)
          (hdiag t ⟨le_of_lt htpos, htb⟩)
      have hh0 : |h.eval 0| ≤ L0 := by
        rw [restrictDiag_eval]
        exact abs_eval_listLinComb_le ps u hu ![0, 0] L0 hL0 h0
      have hnum : |t * w.eval t| ≤ Ldiag * t + (Cdiag + L0) := by
        rw [hdiv_eq]
        have := abs_sub_le (h.eval t) 0 (h.eval 0)
        simp only [sub_zero, zero_sub, abs_neg] at this
        linarith
      rw [abs_mul, abs_of_pos htpos] at hnum
      have hdiv1 : |w.eval t| ≤ Ldiag + (Cdiag + L0) / t := by
        have : t * |w.eval t| ≤ t * (Ldiag + (Cdiag + L0) / t) := by
          have : t * (Ldiag + (Cdiag + L0) / t) = Ldiag * t + (Cdiag + L0) := by
            field_simp [ne_of_gt htpos]
          linarith
        exact le_of_mul_le_mul_left this htpos
      have hinv : (Cdiag + L0) / t ≤ 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b := by
        have h1 : (Cdiag + L0) / t ≤ (Cdiag + L0) / (b / (8 * (r : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) htd
        have h2 : (Cdiag + L0) / (b / (8 * (r : ℝ) ^ 2)) = 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b := by
          field_simp [ne_of_gt hb]
        linarith
      dsimp only [M]; linarith
    have hw_all := chebyshev_extrap_zero_to_b hCheb r hr b M hb hMnn w hwdeg hw_sub
    have hmar := hMar r w hwdeg 0 b (2 * M) hb hw_all 0 ⟨le_rfl, le_of_lt hb⟩
    have hw'0 : w.derivative.eval 0 =
        ∑ i : Fin ps.length, u i *
          (ps[i].coeff (Finsupp.single (0 : Fin 2) 2) + ps[i].coeff m11 +
           ps[i].coeff (Finsupp.single (1 : Fin 2) 2)) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one]
      dsimp only [w, h]
      rw [Polynomial.coeff_divX, restrictDiag_coeff_two, listLinComb_coeff,
        listLinComb_coeff, listLinComb_coeff, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hw'0] at hmar
    have hsimp : 2 * (r : ℝ) ^ 2 / (b - 0) * (2 * M) = 4 * (r : ℝ) ^ 2 / b * M := by
      field_simp [ne_of_gt hb]; ring
    rwa [hsimp] at hmar
  have hnorm11 : vecNorm (fun i : Fin ps.length => ps[i].coeff m11) ≤
      (4 * (r : ℝ) ^ 2 / b) * (Ldiag + 8 * (r : ℝ) ^ 2 * (Cdiag + L0) / b) +
      ((r : ℝ) ^ 4 / b ^ 2) * Lx := by
    let vD : Fin ps.length → ℝ := fun i =>
      ps[i].coeff (Finsupp.single (0 : Fin 2) 2) + ps[i].coeff m11 +
      ps[i].coeff (Finsupp.single (1 : Fin 2) 2)
    let vX : Fin ps.length → ℝ := fun i => -(ps[i].coeff (Finsupp.single (0 : Fin 2) 2))
    let vY : Fin ps.length → ℝ := fun i => -(ps[i].coeff (Finsupp.single (1 : Fin 2) 2))
    have heq : (fun i : Fin ps.length => ps[i].coeff m11) = fun i => (vD i + vX i) + vY i := by
      ext i; dsimp only [vD, vX, vY]; ring
    rw [heq]
    have h1 := vecNorm_add_le (fun i => vD i + vX i) vY
    have h2 := vecNorm_add_le vD vX
    have hvX : vecNorm vX = vecNorm (fun i : Fin ps.length => ps[i].coeff (Finsupp.single (0 : Fin 2) 2)) :=
      vecNorm_neg _
    have hvY : vecNorm vY = vecNorm (fun i : Fin ps.length => ps[i].coeff (Finsupp.single (1 : Fin 2) 2)) :=
      vecNorm_neg _
    rw [hvY] at h1
    rw [hvX] at h2
    have hsum : ((r : ℝ) ^ 4 / (2 * b ^ 2)) * Lx + ((r : ℝ) ^ 4 / (2 * b ^ 2)) * Lx =
        ((r : ℝ) ^ 4 / b ^ 2) * Lx := by ring
    linarith
  exact ⟨hnorm0, hnormX, hnormY, hnorm11⟩

/-- Bound on `|s1.coeff (single 1 1)|` (Terms 3 & 4, by symmetry) using Chebyshev + Bernstein. -/
lemma term_linear_bound (hBer : BernsteinPolyIneqHyp) (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε0 : 0 < ε)
    (s1s : List (MvPolynomial (Fin 2) ℝ)) (hdeg : ∀ p ∈ s1s, p.totalDegree ≤ r)
    (hs1_0 : MvPolynomial.eval ![0, 0] ((s1s.map (fun p => p ^ 2)).sum) ≤ (5 * (r : ℝ) * Real.sqrt ε) ^ 2)
    (hs1_rect : ∀ x y : ℝ, x ∈ Set.Icc (1 / (16 * (r : ℝ) ^ 2)) (1 / 2) → y ∈ Set.Icc 0 (1 / 2) →
      MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) ≤
        (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε) ^ 2) :
    |((s1s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)| ≤
      60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * ε := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hnorm0 : vecNorm (fun i : Fin s1s.length => s1s[i].coeff 0) ≤ 5 * (r : ℝ) * Real.sqrt ε := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    have hev := abs_eval_listLinComb_le s1s u hu ![0, 0] (5 * (r : ℝ) * Real.sqrt ε) (by positivity) hs1_0
    have hc : MvPolynomial.eval ![0, 0] (listLinComb s1s u) =
        ∑ i : Fin s1s.length, u i * s1s[i].coeff 0 := by
      rw [← restrictY_eval, ← Polynomial.coeff_zero_eq_eval_zero, restrictY_coeff,
        Finsupp.single_zero, listLinComb_coeff]
    rwa [hc] at hev
  have hnormY : vecNorm (fun i : Fin s1s.length => s1s[i].coeff (Finsupp.single (1 : Fin 2) 1)) ≤
      3 * (r : ℝ) * (2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε) := by
    refine vecNorm_le_of_unit_bounds _ _ (by positivity) fun u hu => ?_
    let g := restrictY (listLinComb s1s u)
    have hgdeg : g.natDegree ≤ r :=
      le_trans (restrictY_natDegree_le _) (listLinComb_totalDegree_le s1s r hdeg u)
    have hg0 : |g.eval 0| ≤ 5 * (r : ℝ) * Real.sqrt ε := by
      rw [restrictY_eval]
      exact abs_eval_listLinComb_le s1s u hu ![0, 0] (5 * (r : ℝ) * Real.sqrt ε) (by positivity) hs1_0
    have hg_bound : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
        |g.eval y| ≤ 2 * (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε) := by
      intro y hy
      -- Fix `y` and extrapolate in `x` from `[1/(16r^2), 1/2]` to `x = 0`
      let px : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C y] (listLinComb s1s u)
      have hpx_eval : ∀ x : ℝ, px.eval x = MvPolynomial.eval ![x, y] (listLinComb s1s u) := by
        intro x
        dsimp only [px]
        rw [eval_aeval_poly]
        exact congr_arg (fun g => MvPolynomial.eval g (listLinComb s1s u))
          (funext fun i => by fin_cases i <;> simp)
      have hpx_deg : px.natDegree ≤ r := by
        have hlin_deg := listLinComb_totalDegree_le s1s r hdeg u
        dsimp only [px]
        set q := listLinComb s1s u
        conv_lhs => rw [q.as_sum, map_sum]
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le r, fun m hm => ?_⟩
        simp only [Function.comp_apply]
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← map_pow, mul_comm]
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_X_pow_le (m 0)) ?_)
        have hmle : m.sum (fun _ e => e) ≤ r :=
          le_trans (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm) hlin_deg
        have h0le : m 0 ≤ m.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; omega
        omega
      have hpx_sub : ∀ x ∈ Set.Icc ((1 / 2 : ℝ) / (8 * (r : ℝ) ^ 2)) (1 / 2),
          |px.eval x| ≤ Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε := by
        intro x hx
        rw [hpx_eval]
        have hx' : x ∈ Set.Icc (1 / (16 * (r : ℝ) ^ 2)) (1 / 2) := by
          have heq : (1 / 2 : ℝ) / (8 * (r : ℝ) ^ 2) = 1 / (16 * (r : ℝ) ^ 2) := by ring
          rwa [heq] at hx
        exact abs_eval_listLinComb_le s1s u hu ![x, y] _ (by positivity) (hs1_rect x y hx' hy)
      have h0 := chebyshev_extrap_zero_to_b hCheb r hr (1 / 2) (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε)
        (by norm_num) (by positivity) px hpx_deg hpx_sub 0 ⟨le_rfl, by norm_num⟩
      rw [hpx_eval] at h0
      rwa [restrictY_eval]
    -- Form odd polynomial `H(t) = (g(t^2) - g(0)) / t` via `divX`
    let gsq : Polynomial ℝ := g.comp (Polynomial.X ^ 2)
    let H : Polynomial ℝ := Polynomial.divX gsq
    have hH_deg : H.natDegree ≤ 2 * r := by
      have h1 : gsq.natDegree ≤ 2 * r := by
        dsimp only [gsq]
        refine le_trans Polynomial.natDegree_comp_le ?_
        have hx2 : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by simp
        rw [hx2]; omega
      exact le_trans Polynomial.natDegree_divX_le h1
    have hgsq_eval : ∀ t : ℝ, gsq.eval t = g.eval (t ^ 2) := fun t => by
      simp [gsq, Polynomial.eval_comp]
    have hgsq_coeff1 : gsq.coeff 1 = 0 := by
      dsimp only [gsq]
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      have hne : 1 ≠ 2 * k := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    have hgsq_coeff2 : gsq.coeff 2 = g.coeff 1 := by
      dsimp only [gsq]
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases h1 : 1 ∈ g.support
      · rw [Finset.sum_eq_single 1]
        · simp [Polynomial.coeff_C_mul]
        · intro k _ hk
          rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
          have hne : 2 ≠ 2 * k := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
        · intro h; exact absurd h1 h
      · have hg1 : g.coeff 1 = 0 := Polynomial.notMem_support_iff.mp h1
        rw [hg1]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
        have hne : 2 ≠ 2 * k := fun heq => h1 ((show k = 1 by omega) ▸ hk)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    have hH0 : H.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [H]
      rw [Polynomial.coeff_divX, hgsq_coeff1]
    have hH'0 : H.derivative.eval 0 = g.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp only [zero_add, Nat.cast_zero, mul_one]
      dsimp only [H]
      rw [Polynomial.coeff_divX, hgsq_coeff2]
    have htH : ∀ t : ℝ, t * H.eval t = g.eval (t ^ 2) - g.eval 0 := by
      intro t
      have h1 := congr_arg (Polynomial.eval t) (Polynomial.X_mul_divX_add gsq)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.coeff_zero_eq_eval_zero, hgsq_eval] at h1
      have h00 : g.eval ((0 : ℝ) ^ 2) = g.eval 0 := by simp
      rw [h00] at h1
      linarith
    set a : ℝ := 1 / Real.sqrt 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have ha_sq : a ^ 2 = 1 / 2 := by
      dsimp only [a]; rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hne_Icc : (Set.Icc (-a) a).Nonempty := ⟨0, by linarith, by linarith⟩
    have hcont : ContinuousOn (fun t => |H.eval t|) (Set.Icc (-a) a) :=
      (continuous_abs.comp H.continuous).continuousOn
    obtain ⟨tstar, htstar_mem, htstar_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont
    set M : ℝ := |H.eval tstar|
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hH_le_M : ∀ t ∈ Set.Icc (-a) a, |H.eval t| ≤ M := fun t ht => htstar_max ht
    have hM_bound : M ≤ 2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε := by
      by_cases hM0 : M = 0
      · rw [hM0]; positivity
      · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hH'_half : ∀ s : ℝ, |s| ≤ 1 / 2 → |H.derivative.eval s| ≤ 4 * (r : ℝ) * M := by
          intro s hs
          have hsa : |s| < a := by
            have h12 : (1 / 2 : ℝ) < a := by
              have hsq : (1 / 2 : ℝ) ^ 2 < a ^ 2 := by rw [ha_sq]; norm_num
              nlinarith
            linarith
          have hb := hBer (2 * r) H hH_deg a M ha_pos hH_le_M s hsa
          have hden : 1 / 2 ≤ Real.sqrt (a ^ 2 - s ^ 2) := by
            rw [ha_sq]
            have hs2 : s ^ 2 ≤ 1 / 4 := by
              have : |s| ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_nonneg s]
              rw [sq_abs] at this; linarith
            have hsub : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 - s ^ 2 := by linarith
            exact (Real.le_sqrt (by norm_num) (by linarith)).mpr hsub
          have hdiv : ((2 * r : ℕ) : ℝ) / Real.sqrt (a ^ 2 - s ^ 2) ≤ 4 * (r : ℝ) := by
            push_cast
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          exact le_trans hb (mul_le_mul_of_nonneg_right hdiv hM_nn)
        have htstar_gt : 1 / (8 * (r : ℝ)) < |tstar| := by
          by_contra hle
          push Not at hle
          have hstep : |H.eval tstar| ≤ 4 * (r : ℝ) * M * |tstar| := by
            by_cases hts0 : tstar = 0
            · rw [hts0, hH0]; simp
            · rcases lt_or_gt_of_ne hts0 with hlt | hgt
              · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => H.eval s)
                  (fun s => H.derivative.eval s) hlt H.continuous.continuousOn
                  (fun s _ => H.hasDerivAt s)
                have hcs : |c| ≤ 1 / 2 := by
                  have hc1 : -tstar ≤ 1 / (8 * (r : ℝ)) := by rwa [abs_of_neg hlt] at hle
                  have h18 : 1 / (8 * (r : ℝ)) ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
                have hval : H.eval tstar = H.derivative.eval c * tstar := by
                  have h1 : H.derivative.eval c * (0 - tstar) = H.eval 0 - H.eval tstar := by
                    rw [hslope]; field_simp [show (0 : ℝ) - tstar ≠ 0 by linarith]
                  rw [hH0] at h1
                  linarith
                rw [hval, abs_mul]
                exact mul_le_mul_of_nonneg_right (hH'_half c hcs) (abs_nonneg _)
              · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => H.eval s)
                  (fun s => H.derivative.eval s) hgt H.continuous.continuousOn
                  (fun s _ => H.hasDerivAt s)
                have hcs : |c| ≤ 1 / 2 := by
                  have hc1 : tstar ≤ 1 / (8 * (r : ℝ)) := by rwa [abs_of_pos hgt] at hle
                  have h18 : 1 / (8 * (r : ℝ)) ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
                have hval : H.eval tstar = H.derivative.eval c * tstar := by
                  have h1 : H.derivative.eval c * (tstar - 0) = H.eval tstar - H.eval 0 := by
                    rw [hslope]; field_simp [show tstar - (0 : ℝ) ≠ 0 by linarith]
                  rw [hH0] at h1
                  linarith
                rw [hval, abs_mul]
                exact mul_le_mul_of_nonneg_right (hH'_half c hcs) (abs_nonneg _)
          have hhalf : 4 * (r : ℝ) * M * |tstar| ≤ M / 2 := by
            calc 4 * (r : ℝ) * M * |tstar|
                ≤ 4 * (r : ℝ) * M * (1 / (8 * (r : ℝ))) := by gcongr
              _ = M / 2 := by field_simp [ne_of_gt hrpos]; ring
          change M ≤ 4 * (r : ℝ) * M * |tstar| at hstep
          linarith
        have hts_pos : 0 < |tstar| := lt_trans (by positivity) htstar_gt
        have hts_sq : tstar ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
          refine ⟨sq_nonneg _, ?_⟩
          have habs : |tstar| ≤ a := abs_le.mpr htstar_mem
          have : |tstar| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg tstar]
          rwa [sq_abs, ha_sq] at this
        have hgt2 := hg_bound (tstar ^ 2) hts_sq
        rw [Real.sqrt_sq_eq_abs] at hgt2
        have hmul_eq : |tstar| * M = |g.eval (tstar ^ 2) - g.eval 0| := by
          dsimp only [M]
          rw [← abs_mul, htH tstar]
        have hnum : |g.eval (tstar ^ 2) - g.eval 0| ≤
            2 * |tstar| + 13 * (r : ℝ) * Real.sqrt ε := by
          have := abs_sub_le (g.eval (tstar ^ 2)) 0 (g.eval 0)
          simp only [sub_zero, zero_sub, abs_neg] at this
          linarith
        have hdiv : M ≤ 2 + 13 * (r : ℝ) * Real.sqrt ε / |tstar| := by
          have : |tstar| * M ≤ |tstar| * (2 + 13 * (r : ℝ) * Real.sqrt ε / |tstar|) := by
            have : |tstar| * (2 + 13 * (r : ℝ) * Real.sqrt ε / |tstar|) =
                2 * |tstar| + 13 * (r : ℝ) * Real.sqrt ε := by
              field_simp [ne_of_gt hts_pos]
            linarith
          exact le_of_mul_le_mul_left this hts_pos
        have hinv : 13 * (r : ℝ) * Real.sqrt ε / |tstar| ≤ 104 * (r : ℝ) ^ 2 * Real.sqrt ε := by
          have h1 : 13 * (r : ℝ) * Real.sqrt ε / |tstar| ≤
              13 * (r : ℝ) * Real.sqrt ε / (1 / (8 * (r : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt htstar_gt)
          have h2 : 13 * (r : ℝ) * Real.sqrt ε / (1 / (8 * (r : ℝ))) =
              104 * (r : ℝ) ^ 2 * Real.sqrt ε := by
            field_simp [ne_of_gt hrpos]; ring
          linarith
        linarith
    have hb0 := hBer (2 * r) H hH_deg a M ha_pos hH_le_M 0 (by simpa using ha_pos)
    rw [hH'0, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (le_of_lt ha_pos)] at hb0
    have hcoeff_eq : g.coeff 1 = ∑ i : Fin s1s.length, u i * s1s[i].coeff (Finsupp.single (1 : Fin 2) 1) := by
      dsimp only [g]; rw [restrictY_coeff, listLinComb_coeff]
    rw [hcoeff_eq] at hb0
    have h2r_a : ((2 * r : ℕ) : ℝ) / a ≤ 3 * (r : ℝ) := by
      push_cast
      dsimp only [a]
      rw [div_div_eq_mul_div, div_one]
      have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
        have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith
    calc |∑ i : Fin s1s.length, u i * s1s[i].coeff (Finsupp.single (1 : Fin 2) 1)|
        ≤ ((2 * r : ℕ) : ℝ) / a * M := hb0
      _ ≤ 3 * (r : ℝ) * M := mul_le_mul_of_nonneg_right h2r_a hM_nn
      _ ≤ 3 * (r : ℝ) * (2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε) := by gcongr
  rw [coeff_single_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcs := abs_dot_le_vecNorm_mul
    (fun i : Fin s1s.length => s1s[i].coeff 0)
    (fun i : Fin s1s.length => s1s[i].coeff (Finsupp.single (1 : Fin 2) 1))
  have hprod : vecNorm (fun i : Fin s1s.length => s1s[i].coeff 0) *
      vecNorm (fun i : Fin s1s.length => s1s[i].coeff (Finsupp.single (1 : Fin 2) 1)) ≤
      (5 * (r : ℝ) * Real.sqrt ε) * (3 * (r : ℝ) * (2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε)) :=
    mul_le_mul hnorm0 hnormY (vecNorm_nonneg _) (by positivity)
  have hexp : 2 * ((5 * (r : ℝ) * Real.sqrt ε) * (3 * (r : ℝ) * (2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε))) =
      60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * ε := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε0)
    calc 2 * ((5 * (r : ℝ) * Real.sqrt ε) * (3 * (r : ℝ) * (2 + 104 * (r : ℝ) ^ 2 * Real.sqrt ε)))
        = 60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * (Real.sqrt ε * Real.sqrt ε) := by ring
      _ = 60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * ε := by rw [hsq]
  linarith

/-- Swap variables `X 0 ↔ X 1` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable def swapXY : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X (1 : Fin 2), MvPolynomial.X (0 : Fin 2)]

lemma swapXY_eval (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] (swapXY p) = MvPolynomial.eval ![y, x] p := by
  unfold swapXY
  rw [eval_aeval_mv]
  exact congr_arg (fun g => MvPolynomial.eval g p) (funext fun i => by fin_cases i <;> simp)

lemma swapXY_totalDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (swapXY p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_sum_le _ _ p.totalDegree fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : swapXY (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by simp [swapXY]
  rw [hC]
  refine le_trans (totalDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]
  simp only [swapXY, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h0 := totalDegree_pow_le (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) (m 0)
  have h1 := totalDegree_pow_le (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (m 1)
  have hx0 := totalDegree_X_le (0 : Fin 2)
  have hx1 := totalDegree_X_le (1 : Fin 2)
  have hmle : m 0 + m 1 ≤ p.totalDegree := by
    have := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    exact this
  nlinarith

lemma swapXY_coeff_e1 (p : MvPolynomial (Fin 2) ℝ) :
    (swapXY p).coeff (Finsupp.single (1 : Fin 2) 1) = p.coeff (Finsupp.single (0 : Fin 2) 1) := by
  have h1 : restrictY (swapXY p) = restrictX p := by
    unfold restrictY restrictX swapXY
    rw [aeval_aeval_poly]
    congr 1; ext i; fin_cases i <;> simp
  have hc := congr_arg (fun q => Polynomial.coeff q 1) h1
  rwa [restrictY_coeff, restrictX_coeff] at hc

lemma list_map_swapXY_sq_sum (l : List (MvPolynomial (Fin 2) ℝ)) :
    ((l.map swapXY).map (fun p => p ^ 2)).sum = swapXY ((l.map (fun p => p ^ 2)).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_pow, ih]

lemma putinar_lower_term1
    (hMar : MarkovPolyIneqHyp) (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε0 : 0 < ε)
    (qs s1s s2s q3s : List (MvPolynomial (Fin 2) ℝ))
    (hdeg_q : ∀ p ∈ qs, p.totalDegree ≤ r)
    (heval_eq : ∀ x y : ℝ,
      x * y + ε =
        MvPolynomial.eval ![x, y] ((qs.map (fun p => p ^ 2)).sum) +
        MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x +
        MvPolynomial.eval ![x, y] ((s2s.map (fun p => p ^ 2)).sum) * y +
        MvPolynomial.eval ![x, y] ((q3s.map (fun p => p ^ 2)).sum) * (1 - x - y)) :
    |((qs.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤ 4 * (r : ℝ) ^ 2 * ε ∧
    |((qs.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)| ≤ 4 * (r : ℝ) ^ 2 * ε ∧
    |((qs.map (fun p => p ^ 2)).sum).coeff
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)| ≤
      16 * (r : ℝ) ^ 2 * Real.sqrt ε + 528 * (r : ℝ) ^ 4 * ε := by
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have ht1 := term_diag_bounds hMar hCheb r hr qs hdeg_q (1 / 2) (Real.sqrt ε) (Real.sqrt ε) 1 (Real.sqrt ε)
    (by norm_num) hsqε hsqε (by norm_num) hsqε
    (by
      have h := heval_eq 0 0
      have h1 := eval_list_sq_nonneg q3s ![0, 0]
      rw [hsqε_sq]; linarith [h, h1])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq t 0
      have h1 := eval_list_sq_nonneg s1s ![t, 0]
      have h3 := eval_list_sq_nonneg q3s ![t, 0]
      rw [hsqε_sq]; nlinarith [h, h1, h3, ht0, ht1])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq 0 t
      have h2 := eval_list_sq_nonneg s2s ![0, t]
      have h3 := eval_list_sq_nonneg q3s ![0, t]
      rw [hsqε_sq]; nlinarith [h, h2, h3, ht0, ht1])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq t t
      have h1 := eval_list_sq_nonneg s1s ![t, t]
      have h2 := eval_list_sq_nonneg s2s ![t, t]
      have h3 := eval_list_sq_nonneg q3s ![t, t]
      have hsq : (1 * t + Real.sqrt ε) ^ 2 = t ^ 2 + 2 * t * Real.sqrt ε + ε := by
        calc (1 * t + Real.sqrt ε) ^ 2 = t ^ 2 + 2 * t * Real.sqrt ε + (Real.sqrt ε) ^ 2 := by ring
          _ = t ^ 2 + 2 * t * Real.sqrt ε + ε := by rw [hsqε_sq]
      rw [hsq]; nlinarith [h, h1, h2, h3, ht0, ht1, hsqε])
  obtain ⟨ht1_0, ht1_x, ht1_y, ht1_xy⟩ := ht1
  have hnorm_q_x : vecNorm (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (0 : Fin 2) 1)) ≤
      2 * (r : ℝ) ^ 2 * Real.sqrt ε := by
    have hsimp : ((r : ℝ) ^ 2 / (1 / 2 : ℝ)) * Real.sqrt ε = 2 * (r : ℝ) ^ 2 * Real.sqrt ε := by ring
    exact hsimp ▸ ht1_x
  have hnorm_q_y : vecNorm (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (1 : Fin 2) 1)) ≤
      2 * (r : ℝ) ^ 2 * Real.sqrt ε := by
    have hsimp : ((r : ℝ) ^ 2 / (1 / 2 : ℝ)) * Real.sqrt ε = 2 * (r : ℝ) ^ 2 * Real.sqrt ε := by ring
    exact hsimp ▸ ht1_y
  have hnorm_q_xy : vecNorm (fun i : Fin qs.length =>
      qs[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)) ≤
      8 * (r : ℝ) ^ 2 + 260 * (r : ℝ) ^ 4 * Real.sqrt ε := by
    have hsimp : (4 * (r : ℝ) ^ 2 / (1 / 2 : ℝ)) * (1 + 8 * (r : ℝ) ^ 2 * (Real.sqrt ε + Real.sqrt ε) / (1 / 2 : ℝ)) +
        ((r : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * Real.sqrt ε = 8 * (r : ℝ) ^ 2 + 260 * (r : ℝ) ^ 4 * Real.sqrt ε := by ring
    exact hsimp ▸ ht1_xy
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_single_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_dot_le_vecNorm_mul
      (fun i : Fin qs.length => qs[i].coeff 0)
      (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (0 : Fin 2) 1))
    have hmul := mul_le_mul ht1_0 hnorm_q_x (vecNorm_nonneg _) hsqε
    have heq2 : 2 * (Real.sqrt ε * (2 * (r : ℝ) ^ 2 * Real.sqrt ε)) = 4 * (r : ℝ) ^ 2 * ε := by
      calc 2 * (Real.sqrt ε * (2 * (r : ℝ) ^ 2 * Real.sqrt ε))
          = 4 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = 4 * (r : ℝ) ^ 2 * ε := by rw [hsqε_sq]
    linarith [hcs, hmul, heq2]
  · rw [coeff_single_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_dot_le_vecNorm_mul
      (fun i : Fin qs.length => qs[i].coeff 0)
      (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have hmul := mul_le_mul ht1_0 hnorm_q_y (vecNorm_nonneg _) hsqε
    have heq2 : 2 * (Real.sqrt ε * (2 * (r : ℝ) ^ 2 * Real.sqrt ε)) = 4 * (r : ℝ) ^ 2 * ε := by
      calc 2 * (Real.sqrt ε * (2 * (r : ℝ) ^ 2 * Real.sqrt ε))
          = 4 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = 4 * (r : ℝ) ^ 2 * ε := by rw [hsqε_sq]
    linarith [hcs, hmul, heq2]
  · rw [coeff_m11_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Finset.sum_add_distrib]
    have hcs1 := abs_dot_le_vecNorm_mul
      (fun i : Fin qs.length => qs[i].coeff 0)
      (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1))
    have hcs2 := abs_dot_le_vecNorm_mul
      (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (0 : Fin 2) 1))
      (fun i : Fin qs.length => qs[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have hm1 := mul_le_mul ht1_0 hnorm_q_xy (vecNorm_nonneg _) hsqε
    have hm2 := mul_le_mul hnorm_q_x hnorm_q_y (vecNorm_nonneg _) (by positivity)
    have habs := abs_add_le
      (∑ i : Fin qs.length, qs[i].coeff 0 * qs[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1))
      (∑ i : Fin qs.length, qs[i].coeff (Finsupp.single (0 : Fin 2) 1) * qs[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have heq2 : 2 * (Real.sqrt ε * (8 * (r : ℝ) ^ 2 + 260 * (r : ℝ) ^ 4 * Real.sqrt ε) +
        (2 * (r : ℝ) ^ 2 * Real.sqrt ε) * (2 * (r : ℝ) ^ 2 * Real.sqrt ε)) =
        16 * (r : ℝ) ^ 2 * Real.sqrt ε + 528 * (r : ℝ) ^ 4 * ε := by
      calc 2 * (Real.sqrt ε * (8 * (r : ℝ) ^ 2 + 260 * (r : ℝ) ^ 4 * Real.sqrt ε) +
              (2 * (r : ℝ) ^ 2 * Real.sqrt ε) * (2 * (r : ℝ) ^ 2 * Real.sqrt ε))
          = 16 * (r : ℝ) ^ 2 * Real.sqrt ε + 528 * (r : ℝ) ^ 4 * (Real.sqrt ε) ^ 2 := by ring
        _ = 16 * (r : ℝ) ^ 2 * Real.sqrt ε + 528 * (r : ℝ) ^ 4 * ε := by rw [hsqε_sq]
    linarith [hcs1, hcs2, hm1, hm2, habs, heq2]

lemma putinar_lower_term2
    (hMar : MarkovPolyIneqHyp) (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε0 : 0 < ε)
    (qs s1s s2s q3s : List (MvPolynomial (Fin 2) ℝ))
    (hdeg_q3 : ∀ p ∈ q3s, p.totalDegree ≤ r)
    (heval_eq : ∀ x y : ℝ,
      x * y + ε =
        MvPolynomial.eval ![x, y] ((qs.map (fun p => p ^ 2)).sum) +
        MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x +
        MvPolynomial.eval ![x, y] ((s2s.map (fun p => p ^ 2)).sum) * y +
        MvPolynomial.eval ![x, y] ((q3s.map (fun p => p ^ 2)).sum) * (1 - x - y)) :
    |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε ∧
    |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε ∧
    |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) -
     ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1) -
     ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      46 * (r : ℝ) ^ 2 * Real.sqrt ε + 2611 * (r : ℝ) ^ 4 * ε := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lt : Real.sqrt 2 < (1.42 : ℝ) := by
    have hsq : (Real.sqrt 2) ^ 2 < (1.42 : ℝ) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have ht2 := term_diag_bounds hMar hCheb r hr q3s hdeg_q3 (1 / 4) (Real.sqrt ε)
    (Real.sqrt 2 * Real.sqrt ε) (Real.sqrt 2) (Real.sqrt 2 * Real.sqrt ε)
    (by norm_num) hsqε (by positivity) (Real.sqrt_nonneg 2) (by positivity)
    (by
      have h := heval_eq 0 0
      have h0 := eval_list_sq_nonneg qs ![0, 0]
      rw [hsqε_sq]; linarith [h, h0])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq t 0
      have h0 := eval_list_sq_nonneg qs ![t, 0]
      have h1 := eval_list_sq_nonneg s1s ![t, 0]
      have hsq : (Real.sqrt 2 * Real.sqrt ε) ^ 2 = 2 * ε := by rw [mul_pow, hsq2, hsqε_sq]
      rw [hsq]; nlinarith [h, h0, h1, ht0, ht1])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq 0 t
      have h0 := eval_list_sq_nonneg qs ![0, t]
      have h2 := eval_list_sq_nonneg s2s ![0, t]
      have hsq : (Real.sqrt 2 * Real.sqrt ε) ^ 2 = 2 * ε := by rw [mul_pow, hsq2, hsqε_sq]
      rw [hsq]; nlinarith [h, h0, h2, ht0, ht1])
    (by
      intro t ⟨ht0, ht1⟩
      have h := heval_eq t t
      have h0 := eval_list_sq_nonneg qs ![t, t]
      have h1 := eval_list_sq_nonneg s1s ![t, t]
      have h2 := eval_list_sq_nonneg s2s ![t, t]
      have hsq : (Real.sqrt 2 * t + Real.sqrt 2 * Real.sqrt ε) ^ 2 =
          2 * (t ^ 2 + 2 * t * Real.sqrt ε + ε) := by
        calc (Real.sqrt 2 * t + Real.sqrt 2 * Real.sqrt ε) ^ 2
            = (Real.sqrt 2) ^ 2 * (t ^ 2 + 2 * t * Real.sqrt ε + (Real.sqrt ε) ^ 2) := by ring
          _ = 2 * (t ^ 2 + 2 * t * Real.sqrt ε + ε) := by rw [hsq2, hsqε_sq]
      rw [hsq]; nlinarith [h, h0, h1, h2, ht0, ht1, hsqε])
  obtain ⟨ht2_0, ht2_x, ht2_y, ht2_xy⟩ := ht2
  have hnorm_q3_x : vecNorm (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (0 : Fin 2) 1)) ≤
      4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε) := by
    have hsimp : ((r : ℝ) ^ 2 / (1 / 4 : ℝ)) * (Real.sqrt 2 * Real.sqrt ε) =
        4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε) := by ring
    exact hsimp ▸ ht2_x
  have hnorm_q3_y : vecNorm (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (1 : Fin 2) 1)) ≤
      4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε) := by
    have hsimp : ((r : ℝ) ^ 2 / (1 / 4 : ℝ)) * (Real.sqrt 2 * Real.sqrt ε) =
        4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε) := by ring
    exact hsimp ▸ ht2_y
  have hnorm_q3_xy : vecNorm (fun i : Fin q3s.length =>
      q3s[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)) ≤
      16 * Real.sqrt 2 * (r : ℝ) ^ 2 + (512 * (Real.sqrt 2 + 1) + 16 * Real.sqrt 2) * (r : ℝ) ^ 4 * Real.sqrt ε := by
    have hsimp : (4 * (r : ℝ) ^ 2 / (1 / 4 : ℝ)) *
          (Real.sqrt 2 + 8 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε + Real.sqrt ε) / (1 / 4 : ℝ)) +
        ((r : ℝ) ^ 4 / (1 / 4 : ℝ) ^ 2) * (Real.sqrt 2 * Real.sqrt ε) =
        16 * Real.sqrt 2 * (r : ℝ) ^ 2 +
        (512 * (Real.sqrt 2 + 1) + 16 * Real.sqrt 2) * (r : ℝ) ^ 4 * Real.sqrt ε := by ring
    exact hsimp ▸ ht2_xy
  have h_s3_x : |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by
    rw [coeff_single_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_dot_le_vecNorm_mul
      (fun i : Fin q3s.length => q3s[i].coeff 0)
      (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (0 : Fin 2) 1))
    have hmul := mul_le_mul ht2_0 hnorm_q3_x (vecNorm_nonneg _) hsqε
    have heq2 : 2 * (Real.sqrt ε * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε))) =
        8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by
      calc 2 * (Real.sqrt ε * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε)))
          = 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by rw [hsqε_sq]
    linarith only [hcs, hmul, heq2]
  have h_s3_y : |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by
    rw [coeff_single_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs := abs_dot_le_vecNorm_mul
      (fun i : Fin q3s.length => q3s[i].coeff 0)
      (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have hmul := mul_le_mul ht2_0 hnorm_q3_y (vecNorm_nonneg _) hsqε
    have heq2 : 2 * (Real.sqrt ε * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε))) =
        8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by
      calc 2 * (Real.sqrt ε * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε)))
          = 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by rw [hsqε_sq]
    linarith only [hcs, hmul, heq2]
  have h_s3_xy : |((q3s.map (fun p => p ^ 2)).sum).coeff
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)| ≤
      32 * Real.sqrt 2 * (r : ℝ) ^ 2 * Real.sqrt ε +
      (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 64) * (r : ℝ) ^ 4 * ε := by
    rw [coeff_m11_list_sq, list_sum_map_eq_fin_sum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Finset.sum_add_distrib]
    have hcs1 := abs_dot_le_vecNorm_mul
      (fun i : Fin q3s.length => q3s[i].coeff 0)
      (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1))
    have hcs2 := abs_dot_le_vecNorm_mul
      (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (0 : Fin 2) 1))
      (fun i : Fin q3s.length => q3s[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have hm1 := mul_le_mul ht2_0 hnorm_q3_xy (vecNorm_nonneg _) hsqε
    have hm2 := mul_le_mul hnorm_q3_x hnorm_q3_y (vecNorm_nonneg _) (by positivity)
    have habs := abs_add_le
      (∑ i : Fin q3s.length, q3s[i].coeff 0 * q3s[i].coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1))
      (∑ i : Fin q3s.length, q3s[i].coeff (Finsupp.single (0 : Fin 2) 1) * q3s[i].coeff (Finsupp.single (1 : Fin 2) 1))
    have heq2 : 2 * (Real.sqrt ε * (16 * Real.sqrt 2 * (r : ℝ) ^ 2 +
            (512 * (Real.sqrt 2 + 1) + 16 * Real.sqrt 2) * (r : ℝ) ^ 4 * Real.sqrt ε) +
          (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε)) * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε))) =
        32 * Real.sqrt 2 * (r : ℝ) ^ 2 * Real.sqrt ε +
        (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 64) * (r : ℝ) ^ 4 * ε := by
      calc 2 * (Real.sqrt ε * (16 * Real.sqrt 2 * (r : ℝ) ^ 2 +
              (512 * (Real.sqrt 2 + 1) + 16 * Real.sqrt 2) * (r : ℝ) ^ 4 * Real.sqrt ε) +
            (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε)) * (4 * (r : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt ε)))
          = 32 * Real.sqrt 2 * (r : ℝ) ^ 2 * Real.sqrt ε +
            (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 32 * (Real.sqrt 2) ^ 2) * (r : ℝ) ^ 4 * (Real.sqrt ε) ^ 2 := by ring
        _ = 32 * Real.sqrt 2 * (r : ℝ) ^ 2 * Real.sqrt ε +
            (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 64) * (r : ℝ) ^ 4 * ε := by rw [hsq2, hsqε_sq]; ring
    linarith only [hcs1, hcs2, hm1, hm2, habs, heq2]
  refine ⟨h_s3_x, h_s3_y, ?_⟩
  have habs1 := abs_sub_le
    (((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) -
     ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)) 0
    (((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1))
  have habs2 := abs_sub_le
    (((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)) 0
    (((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1))
  simp only [sub_zero, zero_sub, abs_neg] at habs1 habs2
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr1]
  have hr24 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by nlinarith only [hr2]
  have hc1 : 32 * Real.sqrt 2 * (r : ℝ) ^ 2 * Real.sqrt ε ≤ 46 * (r : ℝ) ^ 2 * Real.sqrt ε := by
    have hnn : (0 : ℝ) ≤ (r : ℝ) ^ 2 * Real.sqrt ε := by positivity
    nlinarith only [hsq2_lt, hnn]
  have hc2 : (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 64) * (r : ℝ) ^ 4 * ε +
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε + 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε ≤
      2611 * (r : ℝ) ^ 4 * ε := by
    have h1 : 8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε ≤ 8 * Real.sqrt 2 * (r : ℝ) ^ 4 * ε := by
      have hnn : 0 ≤ 8 * Real.sqrt 2 * ε := by positivity
      nlinarith only [hr24, hnn]
    have h2 : (1024 * (Real.sqrt 2 + 1) + 32 * Real.sqrt 2 + 64 + 16 * Real.sqrt 2) ≤ 2611 := by
      linarith only [hsq2_lt]
    have h3 : 0 ≤ (r : ℝ) ^ 4 * ε := by positivity
    nlinarith only [h1, h2, h3]
  linarith only [habs1, habs2, h_s3_xy, h_s3_x, h_s3_y, hc1, hc2]

lemma putinar_lower_term3
    (hBer : BernsteinPolyIneqHyp) (hCheb : ChebyshevExtrapHyp)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε0 : 0 < ε)
    (qs s1s s2s q3s : List (MvPolynomial (Fin 2) ℝ))
    (hdeg_s1 : ∀ p ∈ s1s, p.totalDegree ≤ r)
    (heq : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε =
        (qs.map (fun p => p ^ 2)).sum +
        (s1s.map (fun p => p ^ 2)).sum * MvPolynomial.X (0 : Fin 2) +
        (s2s.map (fun p => p ^ 2)).sum * MvPolynomial.X (1 : Fin 2) +
        (q3s.map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)))
    (h_s0_x : |((qs.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤ 4 * (r : ℝ) ^ 2 * ε)
    (h_s3_x : |((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε) :
    |((s1s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (1 : Fin 2) 1)| ≤
      60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * ε := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have hsq2_lt : Real.sqrt 2 < (1.42 : ℝ) := by
    have hsq : (Real.sqrt 2) ^ 2 < (1.42 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have heval_eq : ∀ x y : ℝ,
      x * y + ε =
        MvPolynomial.eval ![x, y] ((qs.map (fun p => p ^ 2)).sum) +
        MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x +
        MvPolynomial.eval ![x, y] ((s2s.map (fun p => p ^ 2)).sum) * y +
        MvPolynomial.eval ![x, y] ((q3s.map (fun p => p ^ 2)).sum) * (1 - x - y) := fun x y => by
    have h := congr_arg (MvPolynomial.eval ![x, y]) heq
    simpa [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C] using h
  have hs1_0_bound : MvPolynomial.eval ![0, 0] ((s1s.map (fun p => p ^ 2)).sum) ≤
      (5 * (r : ℝ) * Real.sqrt ε) ^ 2 := by
    have he0 := congr_arg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff (Finsupp.single (0 : Fin 2) 1)) heq
    have hlhs0 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε).coeff
        (Finsupp.single (0 : Fin 2) 1) = 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hne1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := congr_fun (congr_arg DFunLike.coe h) 1; simp at this
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro h; have := congr_fun (congr_arg DFunLike.coe h) 0; simp at this
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
          ite_eq_right_iff.mpr (fun h => absurd h hne0), add_zero]
    rw [hlhs0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_mul_X_e0_0, coeff_mul_X_e0_1, add_zero] at he0
    have h3e0 : ((q3s.map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X 0 - MvPolynomial.X 1)).coeff
        (Finsupp.single (0 : Fin 2) 1) =
        ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1) -
        ((q3s.map (fun p => p ^ 2)).sum).coeff 0 := by
      rw [mul_sub, mul_sub, mul_one, mv_coeff_sub, mv_coeff_sub,
        coeff_mul_X_e0_0, coeff_mul_X_e0_1, sub_zero]
    rw [h3e0] at he0
    have hev_c0 : ∀ l : List (MvPolynomial (Fin 2) ℝ),
        MvPolynomial.eval ![0, 0] ((l.map (fun p => p ^ 2)).sum) =
        ((l.map (fun p => p ^ 2)).sum).coeff 0 := fun l => by
      rw [← restrictX_eval, ← Polynomial.coeff_zero_eq_eval_zero, restrictX_coeff, Finsupp.single_zero]
    rw [hev_c0 s1s]
    have hq3_0 : ((q3s.map (fun p => p ^ 2)).sum).coeff 0 ≤ ε := by
      rw [← hev_c0 q3s]
      have h := heval_eq 0 0
      have h0 := eval_list_sq_nonneg qs ![0, 0]
      linarith [h, h0]
    have h1 := neg_le_of_abs_le h_s0_x
    have h2 := neg_le_of_abs_le h_s3_x
    have hr12 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith [hr1]
    have hsq : (5 * (r : ℝ) * Real.sqrt ε) ^ 2 = 25 * (r : ℝ) ^ 2 * ε := by
      calc (5 * (r : ℝ) * Real.sqrt ε) ^ 2 = 25 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = 25 * (r : ℝ) ^ 2 * ε := by rw [hsqε_sq]
    rw [hsq]
    have h17 : (1 + 4 + 8 * Real.sqrt 2) ≤ (25 : ℝ) := by linarith [hsq2_lt]
    have hr2ε : 0 ≤ (r : ℝ) ^ 2 * ε := by positivity
    nlinarith [he0, hq3_0, h1, h2, hr12, h17, hr2ε, hε0]
  have hs1_rect : ∀ x y : ℝ, x ∈ Set.Icc (1 / (16 * (r : ℝ) ^ 2)) (1 / 2) → y ∈ Set.Icc 0 (1 / 2) →
      MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) ≤
        (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε) ^ 2 := by
    intro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
    have h := heval_eq x y
    have h0 := eval_list_sq_nonneg qs ![x, y]
    have h2 := eval_list_sq_nonneg s2s ![x, y]
    have h3 := eval_list_sq_nonneg q3s ![x, y]
    have hxs1 : MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x ≤ x * y + ε := by
      nlinarith [h, h0, h2, h3, hx2, hy1, hy2]
    have hdiv : MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) ≤ y + ε / x := by
      have hmul : MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x ≤ (y + ε / x) * x := by
        have hEq : (y + ε / x) * x = x * y + ε := by field_simp [ne_of_gt hxpos]
        linarith [hxs1, hEq]
      exact le_of_mul_le_mul_right hmul hxpos
    have hinv : ε / x ≤ 16 * (r : ℝ) ^ 2 * ε := by
      have h1 : ε / x ≤ ε / (1 / (16 * (r : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (le_of_lt hε0) (by positivity) hx1
      have h2 : ε / (1 / (16 * (r : ℝ) ^ 2)) = 16 * (r : ℝ) ^ 2 * ε := by
        field_simp [ne_of_gt hrpos]
      linarith [h1, h2]
    have hsq : (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε) ^ 2 =
        y + 8 * (r : ℝ) * Real.sqrt y * Real.sqrt ε + 16 * (r : ℝ) ^ 2 * ε := by
      calc (Real.sqrt y + 4 * (r : ℝ) * Real.sqrt ε) ^ 2
          = (Real.sqrt y) ^ 2 + 8 * (r : ℝ) * Real.sqrt y * Real.sqrt ε +
            16 * (r : ℝ) ^ 2 * (Real.sqrt ε) ^ 2 := by ring
        _ = y + 8 * (r : ℝ) * Real.sqrt y * Real.sqrt ε + 16 * (r : ℝ) ^ 2 * ε := by
            rw [Real.sq_sqrt hy1, hsqε_sq]
    have hcross : 0 ≤ 8 * (r : ℝ) * Real.sqrt y * Real.sqrt ε := by positivity
    linarith [hdiv, hinv, hsq, hcross]
  exact term_linear_bound hBer hCheb r hr ε hε0 s1s hdeg_s1 hs1_0_bound hs1_rect

/-- **Theorem 1.3(a), part 4 proved:**
    For every `n ≥ 2` and `ε ∈ (0, 1]`, given the three classical univariate polynomial
    inequalities (`hMar`, `hBer`, `hCheb`), every degree-`D` Putinar certificate for
    `x_1 x_2 + ε` on `Δ_n` satisfies `1 / (8 * ε^{1/4}) < D`. -/
theorem thm_1_3_a_putinar_lower_proved
    (hMar : MarkovPolyIneqHyp)
    (hBer : BernsteinPolyIneqHyp)
    (hCheb : ChebyshevExtrapHyp)
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε ≤ 1) :
    ∀ D : ℕ, InPutinarModule n D (simplexTestPoly n hn ε) →
      1 / (8 * ε ^ ((1 : ℝ) / 4)) < (D : ℝ) := by
  intro D hput
  obtain ⟨hD2, qs, s1s, s2s, q3s, hdeg_q, hdeg_s1, hdeg_s2, hdeg_q3, heq⟩ :=
    putinar_reduce_to_2var n D hn ε hput
  set r : ℕ := D / 2
  have hr : 1 ≤ r := by dsimp only [r]; omega
  have hsqε_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
  have heval_eq : ∀ x y : ℝ,
      x * y + ε =
        MvPolynomial.eval ![x, y] ((qs.map (fun p => p ^ 2)).sum) +
        MvPolynomial.eval ![x, y] ((s1s.map (fun p => p ^ 2)).sum) * x +
        MvPolynomial.eval ![x, y] ((s2s.map (fun p => p ^ 2)).sum) * y +
        MvPolynomial.eval ![x, y] ((q3s.map (fun p => p ^ 2)).sum) * (1 - x - y) := fun x y => by
    have h := congr_arg (MvPolynomial.eval ![x, y]) heq
    simpa [map_add, map_mul, map_sub, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C] using h
  obtain ⟨h_s0_x, h_s0_y, h_term1⟩ :=
    putinar_lower_term1 hMar hCheb r hr ε hε0 qs s1s s2s q3s hdeg_q heval_eq
  obtain ⟨h_s3_x, h_s3_y, h_term2⟩ :=
    putinar_lower_term2 hMar hCheb r hr ε hε0 qs s1s s2s q3s hdeg_q3 heval_eq
  have h_term3 := putinar_lower_term3 hBer hCheb r hr ε hε0 qs s1s s2s q3s hdeg_s1 heq h_s0_x h_s3_x
  -- Term 4 by applying `swapXY` to `heq` and calling `putinar_lower_term3`!
  have heq_swap :
      MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε =
        ((qs.map swapXY).map (fun p => p ^ 2)).sum +
        ((s2s.map swapXY).map (fun p => p ^ 2)).sum * MvPolynomial.X (0 : Fin 2) +
        ((s1s.map swapXY).map (fun p => p ^ 2)).sum * MvPolynomial.X (1 : Fin 2) +
        ((q3s.map swapXY).map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)) := by
    have hs := congr_arg swapXY heq
    have hX0 : swapXY (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X (1 : Fin 2) := by simp [swapXY]
    have hX1 : swapXY (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X (0 : Fin 2) := by simp [swapXY]
    have hCε : swapXY (MvPolynomial.C ε) = MvPolynomial.C ε := by simp [swapXY]
    simp only [map_add, map_mul, map_sub, map_one, hX0, hX1, hCε, ← list_map_swapXY_sq_sum] at hs
    have hsub : (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 1 - MvPolynomial.X 0 =
        1 - MvPolynomial.X 0 - MvPolynomial.X 1 := by abel
    rw [mul_comm (MvPolynomial.X (1 : Fin 2)), hsub] at hs
    rw [hs]
    abel
  have hdeg_s2' : ∀ p ∈ s2s.map swapXY, p.totalDegree ≤ r := fun p hp => by
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact le_trans (swapXY_totalDegree_le q) (hdeg_s2 q hq)
  have h_s0_x' : |(((qs.map swapXY).map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      4 * (r : ℝ) ^ 2 * ε := by
    have hswap_e0 : ∀ p : MvPolynomial (Fin 2) ℝ,
        (swapXY p).coeff (Finsupp.single (0 : Fin 2) 1) = p.coeff (Finsupp.single (1 : Fin 2) 1) := fun p => by
      have h1 : restrictX (swapXY p) = restrictY p := by
        unfold restrictX restrictY swapXY
        rw [aeval_aeval_poly]
        exact congr_arg (fun g => MvPolynomial.aeval g p) (funext fun i => by fin_cases i <;> simp)
      have hc := congr_arg (fun q => Polynomial.coeff q 1) h1
      rwa [restrictX_coeff, restrictY_coeff] at hc
    rw [list_map_swapXY_sq_sum, hswap_e0]
    exact h_s0_y
  have h_s3_x' : |(((q3s.map swapXY).map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      8 * Real.sqrt 2 * (r : ℝ) ^ 2 * ε := by
    have hswap_e0 : ∀ p : MvPolynomial (Fin 2) ℝ,
        (swapXY p).coeff (Finsupp.single (0 : Fin 2) 1) = p.coeff (Finsupp.single (1 : Fin 2) 1) := fun p => by
      have h1 : restrictX (swapXY p) = restrictY p := by
        unfold restrictX restrictY swapXY
        rw [aeval_aeval_poly]
        exact congr_arg (fun g => MvPolynomial.aeval g p) (funext fun i => by fin_cases i <;> simp)
      have hc := congr_arg (fun q => Polynomial.coeff q 1) h1
      rwa [restrictX_coeff, restrictY_coeff] at hc
    rw [list_map_swapXY_sq_sum, hswap_e0]
    exact h_s3_y
  have h_term4' := putinar_lower_term3 hBer hCheb r hr ε hε0
    (qs.map swapXY) (s2s.map swapXY) (s1s.map swapXY) (q3s.map swapXY) hdeg_s2' heq_swap h_s0_x' h_s3_x'
  have h_term4 : |((s2s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single (0 : Fin 2) 1)| ≤
      60 * (r : ℝ) ^ 2 * Real.sqrt ε + 3120 * (r : ℝ) ^ 4 * ε := by
    rw [list_map_swapXY_sq_sum, swapXY_coeff_e1] at h_term4'
    exact h_term4'
  -- Combine all four terms in `1 = coeff_{1,1}(X 0 * X 1 + C ε)`
  let m11 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
  have hm11 := congr_arg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff m11) heq
  have hlhs11 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ε).coeff m11 = 1 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ m11 := by
      intro h; have := congr_fun (congr_arg DFunLike.coe h) 0; simp [m11] at this
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne0), add_zero]
  rw [hlhs11, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_mul_X_m11_0, coeff_mul_X_m11_1] at hm11
  have h3m11 : ((q3s.map (fun p => p ^ 2)).sum * (1 - MvPolynomial.X 0 - MvPolynomial.X 1)).coeff m11 =
      ((q3s.map (fun p => p ^ 2)).sum).coeff m11 -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 1 1) -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 0 1) := by
    rw [mul_sub, mul_sub, mul_one, mv_coeff_sub, mv_coeff_sub,
      coeff_mul_X_m11_0, coeff_mul_X_m11_1]
  rw [h3m11] at hm11
  have hsum_le : (1 : ℝ) ≤ 182 * (r : ℝ) ^ 2 * Real.sqrt ε + 9379 * (r : ℝ) ^ 4 * ε := by
    have h1 := le_abs_self (((qs.map (fun p => p ^ 2)).sum).coeff m11)
    have h2 := le_abs_self (((q3s.map (fun p => p ^ 2)).sum).coeff m11 -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 1 1) -
      ((q3s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 0 1))
    have h3 := le_abs_self (((s1s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 1 1))
    have h4 := le_abs_self (((s2s.map (fun p => p ^ 2)).sum).coeff (Finsupp.single 0 1))
    linarith only [hm11, h1, h2, h3, h4, h_term1, h_term2, h_term3, h_term4]
  set u : ℝ := (r : ℝ) ^ 2 * Real.sqrt ε
  have hu_sq : u ^ 2 = (r : ℝ) ^ 4 * ε := by
    dsimp only [u]
    calc ((r : ℝ) ^ 2 * Real.sqrt ε) ^ 2 = (r : ℝ) ^ 4 * (Real.sqrt ε) ^ 2 := by ring
      _ = (r : ℝ) ^ 4 * ε := by rw [hsqε_sq]
  have hsum_u : (1 : ℝ) ≤ 182 * u + 9379 * u ^ 2 := by
    have h1 : 182 * u = 182 * (r : ℝ) ^ 2 * Real.sqrt ε := by dsimp only [u]; ring
    have h2 : 9379 * u ^ 2 = 9379 * (r : ℝ) ^ 4 * ε := by rw [hu_sq]; ring
    linarith only [hsum_le, h1, h2]
  have hu_gt : (1 / 250 : ℝ) < u := by
    by_contra hle
    push Not at hle
    have hunn : 0 ≤ u := by dsimp only [u]; positivity
    have hu2 : u ^ 2 ≤ (1 / 250 : ℝ) ^ 2 := by nlinarith only [hle, hunn]
    linarith only [hsum_u, hle, hu2]
  have h2r_le_D : (2 : ℝ) * (r : ℝ) ≤ (D : ℝ) := by
    have : 2 * r ≤ D := by dsimp only [r]; omega
    exact_mod_cast this
  have hpow4_pos : 0 < ε ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hε0 _
  have hpow4_sq : (ε ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]
    congr 1; norm_num
  rw [div_lt_iff₀ (by positivity)]
  have hprod_sq : (1 : ℝ) < ((D : ℝ) * (8 * ε ^ ((1 : ℝ) / 4))) ^ 2 := by
    have hge : (2 * (r : ℝ) * (8 * ε ^ ((1 : ℝ) / 4))) ^ 2 ≤ ((D : ℝ) * (8 * ε ^ ((1 : ℝ) / 4))) ^ 2 := by
      have h0 : 0 ≤ 2 * (r : ℝ) * (8 * ε ^ ((1 : ℝ) / 4)) := by positivity
      have hle : 2 * (r : ℝ) * (8 * ε ^ ((1 : ℝ) / 4)) ≤ (D : ℝ) * (8 * ε ^ ((1 : ℝ) / 4)) := by
        nlinarith only [h2r_le_D, hpow4_pos]
      nlinarith only [h0, hle]
    have heq_u : (2 * (r : ℝ) * (8 * ε ^ ((1 : ℝ) / 4))) ^ 2 = 256 * u := by
      calc (2 * (r : ℝ) * (8 * ε ^ ((1 : ℝ) / 4))) ^ 2
          = 256 * (r : ℝ) ^ 2 * (ε ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 256 * ((r : ℝ) ^ 2 * Real.sqrt ε) := by rw [hpow4_sq]; ring
    linarith only [hge, heq_u, hu_gt]
  have hprod_nn : 0 ≤ (D : ℝ) * (8 * ε ^ ((1 : ℝ) / 4)) := by positivity
  nlinarith only [hprod_sq, hprod_nn]

end ProofComplexity.Proofs.Positivstellensatz.Simplex
