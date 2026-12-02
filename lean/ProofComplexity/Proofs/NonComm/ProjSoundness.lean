/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Proof of Theorem 1.1(1), Part 1: All-Field Matrix-Projector Soundness

Proves over every field `F` (including `char F = 2`) that
`F_proj := {x^2 - x, y^2 - y, (xy - yx)z - 1} ⊂ F⟨x, y, z⟩` satisfies:
- `pcRefutationDeg (abelianizeSet F (F_proj F)) = 0`, and
- `ncpcDeg .twoSided (F_proj F) = ⊤`.
-/

open scoped Classical

namespace ProofComplexity.Proofs.NonComm

open ProofComplexity.NonComm

universe u

/-! ### General NCPC Soundness Under Unital Ring Homomorphisms -/

private lemma evalNCPCSteps_append_singleton {R X : Type*} [Semiring R]
    (steps : List (NCPCStep R X)) (s : NCPCStep R X) :
    evalNCPCSteps (steps ++ [s]) =
      evalNCPCSteps steps ++ [match s with
        | .ax f => f
        | .linComb c₁ c₂ i j =>
            c₁ • ((evalNCPCSteps steps).getD i 0) + c₂ • ((evalNCPCSteps steps).getD j 0)
        | .mulLeft x i => ncVar R x * ((evalNCPCSteps steps).getD i 0)
        | .mulRight i x => ((evalNCPCSteps steps).getD i 0) * ncVar R x] := by
  simp only [evalNCPCSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma ringHom_kills_evalNCPCSteps {R X A : Type*} [Ring R] [Ring A]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (φ : FreeAssocRing R X →+* A) (hℱ : ∀ f ∈ ℱ, φ f = 0)
    (steps : List (NCPCStep R X))
    (hvalid : ∀ (k : ℕ) (hk : k < steps.length), NCPCStepValid mode ℱ k (steps[k]'hk)) :
    ∀ p ∈ evalNCPCSteps steps, φ p = 0 := by
  induction steps using List.reverseRecOn with
  | nil =>
    intro p hp
    simp [evalNCPCSteps] at hp
  | append_singleton init s ih =>
    have hvalid_init : ∀ (k : ℕ) (hk : k < init.length),
        NCPCStepValid mode ℱ k (init[k]'hk) := by
      intro k hk
      have hk' : k < (init ++ [s]).length := by simp; omega
      have h := hvalid k hk'
      simp [List.getElem_append_left hk] at h
      exact h
    have ih' := ih hvalid_init
    have hkill_getD : ∀ i, φ ((evalNCPCSteps init).getD i 0) = 0 := by
      intro i
      by_cases hi : i < (evalNCPCSteps init).length
      · simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact ih' _ (List.getElem_mem hi)
      · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
    have hlast_valid : NCPCStepValid mode ℱ init.length s := by
      have hk' : init.length < (init ++ [s]).length := by simp
      have h := hvalid init.length hk'
      simpa using h
    rw [evalNCPCSteps_append_singleton]
    intro p hp
    rcases List.mem_append.mp hp with hp_init | hp_last
    · exact ih' p hp_init
    · simp only [List.mem_singleton] at hp_last
      subst hp_last
      cases s with
      | ax f =>
        exact hℱ f hlast_valid
      | linComb c₁ c₂ i j =>
        dsimp only
        have hsmul : ∀ (c : R) (q : FreeAssocRing R X),
            c • q = MonoidAlgebra.single (1 : FreeMonoid X) c * q := by
          intro c q
          ext w
          simp [MonoidAlgebra.coeff_mul, Finsupp.sum_single_index]
          intro h; rw [h, mul_zero]
        rw [hsmul c₁, hsmul c₂, map_add, map_mul, map_mul, hkill_getD i, hkill_getD j,
            mul_zero, mul_zero, add_zero]
      | mulLeft x i =>
        dsimp only
        rw [map_mul, hkill_getD i, mul_zero]
      | mulRight i x =>
        dsimp only
        rw [map_mul, hkill_getD i, zero_mul]

/-- Any unital ring homomorphism into a nontrivial ring annihilating `ℱ` rules out
    every `NCPCRefutation mode ℱ`, forcing `ncpcDeg mode ℱ = ⊤`. -/
theorem ncpcDeg_eq_top_of_ringHom {R X A : Type*} [Ring R] [Ring A] [Nontrivial A]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (φ : FreeAssocRing R X →+* A) (hℱ : ∀ f ∈ ℱ, φ f = 0) :
    ncpcDeg mode ℱ = ⊤ := by
  have hempty : { d : WithTop ℕ | ∃ pf : NCPCRefutation mode ℱ, (pf.deg : WithTop ℕ) ≤ d } = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro pf _
    have hmem : (evalNCPCSteps pf.steps).getLast (evalNCPCSteps_ne_nil pf.nonempty) ∈
        evalNCPCSteps pf.steps := List.getLast_mem _
    have h0 := ringHom_kills_evalNCPCSteps φ hℱ pf.steps pf.valid _ hmem
    rw [pf.refutes, map_one] at h0
    exact one_ne_zero h0
  rw [ncpcDeg, hempty, sInf_empty]

/-! ### Part A: `pcRefutationDeg (abelianizeSet F (F_proj F)) = 0` -/

private lemma abelianize_ncVar (F : Type u) [CommSemiring F] {X : Type*} (x : X) :
    abelianize F (ncVar F x) = MvPolynomial.X x := by
  simp [abelianize, ncVar]

private lemma neg_one_mem_abelianize_F_proj (F : Type u) [Field F] :
    (-1 : MvPolynomial (Fin 3) F) ∈ abelianizeSet F (F_proj F) := by
  refine ⟨(ncVar F (0 : Fin 3) * ncVar F 1 - ncVar F 1 * ncVar F 0) * ncVar F 2 - 1, ?_, ?_⟩
  · simp [F_proj]
  · simp [map_sub, map_mul, map_one, abelianize_ncVar, mul_comm]

theorem pcRefutationDeg_F_proj_eq_zero (F : Type u) [Field F] :
    pcRefutationDeg (abelianizeSet F (F_proj F)) = 0 := by
  let pf : PCRefutation (abelianizeSet F (F_proj F)) := {
    steps := [.ax (-1), .linComb (-1) 0 0 0]
    nonempty := by simp
    valid := by
      intro k hk
      match k with
      | 0 => exact neg_one_mem_abelianize_F_proj F
      | 1 => exact ⟨by omega, by omega⟩
      | k + 2 => simp at hk
    refutes := by
      simp [evalPCSteps, List.getD]
  }
  have hdeg : pf.deg = 0 := by
    have hlines : pf.lines = [-1, 1] := by
      simp [PCRefutation.lines, pf, evalPCSteps, List.getD]
    have hneg1 : (-1 : MvPolynomial (Fin 3) F).totalDegree = 0 := by
      rw [show (-1 : MvPolynomial (Fin 3) F) = MvPolynomial.C (-1) by simp]
      exact MvPolynomial.totalDegree_C (-1)
    have hone : (1 : MvPolynomial (Fin 3) F).totalDegree = 0 := MvPolynomial.totalDegree_one
    simp [PCRefutation.deg, hlines, hneg1, hone]
  apply le_antisymm _ bot_le
  have hle : pcRefutationDeg (abelianizeSet F (F_proj F)) ≤ (pf.deg : WithTop ℕ) :=
    sInf_le ⟨pf, le_rfl⟩
  simpa [hdeg] using hle

/-! ### Part B: `ncpcDeg .twoSided (F_proj F) = ⊤` via `M_2(K)` -/

private lemma matrix_nontrivial_of_nontrivial {K : Type*} [Ring K] [Nontrivial K] :
    Nontrivial (Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

private lemma ncpcDeg_F_proj_char_ne_two (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    ncpcDeg .twoSided (F_proj F) = ⊤ := by
  let Xm : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]
  let Ym : Matrix (Fin 2) (Fin 2) F := !![(2 : F)⁻¹, (2 : F)⁻¹; (2 : F)⁻¹, (2 : F)⁻¹]
  let Zm : Matrix (Fin 2) (Fin 2) F := !![0, -(2 : F); (2 : F), 0]
  let gen : Fin 3 → Matrix (Fin 2) (Fin 2) F := ![Xm, Ym, Zm]
  let φ : FreeAssocRing F (Fin 3) →ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    MonoidAlgebra.lift F (Matrix (Fin 2) (Fin 2) F) (FreeMonoid (Fin 3)) (FreeMonoid.lift gen)
  have : Nontrivial (Matrix (Fin 2) (Fin 2) F) := matrix_nontrivial_of_nontrivial
  apply ncpcDeg_eq_top_of_ringHom φ.toRingHom
  have hφvar : ∀ i : Fin 3, φ (ncVar F i) = gen i := by
    intro i; simp [φ, ncVar]
  have hhalf : (2 : F)⁻¹ * (2 : F)⁻¹ + (2 : F)⁻¹ * (2 : F)⁻¹ = (2 : F)⁻¹ := by
    field_simp [h2]; ring
  have hX : Xm * Xm = Xm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply]
  have hY : Ym * Ym = Ym := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ym, Matrix.mul_apply, hhalf]
  have hZ : (Xm * Ym - Ym * Xm) * Zm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Ym, Zm, Matrix.mul_apply, h2]
  intro f hf
  simp only [F_proj, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · simp [RingHom.coe_coe, map_sub, map_mul, hφvar, gen, hX]
  · simp [RingHom.coe_coe, map_sub, map_mul, hφvar, gen, hY]
  · simp [RingHom.coe_coe, map_sub, map_mul, map_one, hφvar, gen, hZ]

private lemma ncpcDeg_F_proj_char_eq_two (F : Type u) [Field F] (h2 : (2 : F) = 0) :
    ncpcDeg .twoSided (F_proj F) = ⊤ := by
  let poly : Polynomial F := Polynomial.X ^ 2 + Polynomial.X + 1
  let K := AdjoinRoot poly
  have hdeg : poly.natDegree = 2 := by
    have hmon : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).Monic := by
      have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F) =
          Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [this]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      calc (Polynomial.X + 1 : Polynomial F).degree
          ≤ max (Polynomial.X : Polynomial F).degree (1 : Polynomial F).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := by simp
        _ < (Polynomial.X ^ 2 : Polynomial F).degree := by simp
    have h1 : (Polynomial.X + 1 : Polynomial F).natDegree < (Polynomial.X ^ 2 : Polynomial F).natDegree := by
      calc (Polynomial.X + 1 : Polynomial F).natDegree
          ≤ max (Polynomial.X : Polynomial F).natDegree (1 : Polynomial F).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by simp
        _ < 2 := by omega
        _ = (Polynomial.X ^ 2 : Polynomial F).natDegree := by simp
    have : poly = Polynomial.X ^ 2 + (Polynomial.X + 1) := by simp [poly, add_assoc]
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]
    simp
  have hK_nontriv : Nontrivial K := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h10
    have hdvd : poly ∣ (1 : Polynomial F) := by
      have h0 : AdjoinRoot.mk poly (1 : Polynomial F) = 0 := by simpa using h10
      exact (AdjoinRoot.mk_eq_zero).mp h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp [hdeg] at hle
  let ω : K := AdjoinRoot.root poly
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root poly
    simpa [poly, ω] using h
  have h2K : (2 : K) = 0 := by
    have h := congr_arg (algebraMap F K) h2
    rw [map_ofNat, map_zero] at h
    exact h
  have hchar2 : ∀ a : K, a + a = 0 := by
    intro a; calc a + a = (2 : K) * a := by ring
      _ = 0 := by rw [h2K, zero_mul]
  have hneg : ∀ a : K, -a = a := by
    intro a
    exact neg_eq_iff_add_eq_zero.mpr (hchar2 a)
  let Xm : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
  let Ym : Matrix (Fin 2) (Fin 2) K := !![ω, 1; 1, 1 + ω]
  let Zm : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
  let gen : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![Xm, Ym, Zm]
  let φ : FreeAssocRing F (Fin 3) →ₐ[F] Matrix (Fin 2) (Fin 2) K :=
    MonoidAlgebra.lift F (Matrix (Fin 2) (Fin 2) K) (FreeMonoid (Fin 3)) (FreeMonoid.lift gen)
  have : Nontrivial K := hK_nontriv
  have : Nontrivial (Matrix (Fin 2) (Fin 2) K) := matrix_nontrivial_of_nontrivial
  apply ncpcDeg_eq_top_of_ringHom φ.toRingHom
  have hφvar : ∀ i : Fin 3, φ (ncVar F i) = gen i := by
    intro i; simp [φ, ncVar]
  have hω_sq : ω * ω + 1 = ω := by
    linear_combination hω - ω * h2K
  have hX : Xm * Xm = Xm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Matrix.mul_apply]
  have hY : Ym * Ym = Ym := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ym, Matrix.mul_apply]
    · exact hω_sq
    · linear_combination ω * h2K
    · linear_combination ω * h2K
    · linear_combination hω
  have hZ : (Xm * Ym - Ym * Xm) * Zm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Xm, Ym, Zm, Matrix.mul_apply, hneg]
  intro f hf
  simp only [F_proj, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · simp [RingHom.coe_coe, map_sub, map_mul, hφvar, gen, hX]
  · simp [RingHom.coe_coe, map_sub, map_mul, hφvar, gen, hY]
  · simp [RingHom.coe_coe, map_sub, map_mul, map_one, hφvar, gen, hZ]

/-- Full proof of Theorem 1.1(1), part 1 (`thm_1_1_1_proj_soundness`). -/
theorem thm_1_1_1_proj_soundness_proved (F : Type u) [Field F] :
    pcRefutationDeg (abelianizeSet F (F_proj F)) = 0 ∧
    ncpcDeg .twoSided (F_proj F) = ⊤ := by
  refine ⟨pcRefutationDeg_F_proj_eq_zero F, ?_⟩
  by_cases h2 : (2 : F) = 0
  · exact ncpcDeg_F_proj_char_eq_two F h2
  · exact ncpcDeg_F_proj_char_ne_two F h2

end ProofComplexity.Proofs.NonComm
