/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import ProofComplexity.Proofs.NonComm.CommutatorSimBase
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Proof of Theorem 1.1(1), Part 2: Exact Commutator Simulation

Proves both `thm_1_1_1_commutator_sim_deg` and `thm_1_1_1_commutator_sim_size`
from Lean's three standard axioms alone (with universal constant `C = 8`).
-/

open scoped Classical

namespace ProofComplexity.Proofs.NonComm

open ProofComplexity.NonComm

universe u

private lemma list_map_toList_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = s.sum f := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma clog_two_step (m : ℕ) (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m := by
  have h1 : 1 < 2 := by norm_num
  apply le_antisymm
  · have hpos : 1 ≤ Nat.clog 2 m := by
      have : 0 < Nat.clog 2 m := Nat.clog_pos h1 (by omega)
      omega
    have hle : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 m - 1 := by
      rw [Nat.clog_le_iff_le_pow h1]
      have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog h1 m
      have hsplit : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        have : Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      omega
    omega
  · rw [Nat.clog_le_iff_le_pow h1, pow_succ, mul_comm]
    have hpow : (m + 1) / 2 ≤ 2 ^ Nat.clog 2 ((m + 1) / 2) := Nat.le_pow_clog h1 _
    omega

/-! ### 1. Degree-Bounded `NCPC^{2-sided}` Derivation Builder -/

/-- A partial degree-`≤ D` `NCPC^{2-sided}` derivation from `ℱ ∪ 𝒞_n`. -/
structure NCPCDeriv (F : Type u) [Field F] (n D : ℕ)
    (ℱ : Set (FreeAssocRing F (Fin n))) where
  steps : List (NCPCStep F (Fin n))
  valid : ∀ (k : ℕ) (hk : k < steps.length),
    NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) k (steps[k]'hk)
  deg_le : ∀ p ∈ evalNCPCSteps steps, ncDeg p ≤ D

namespace NCPCDeriv

variable {F : Type u} [Field F] {n D : ℕ} {ℱ : Set (FreeAssocRing F (Fin n))}

noncomputable def line (drv : NCPCDeriv F n D ℱ) (i : ℕ) : FreeAssocRing F (Fin n) :=
  (evalNCPCSteps drv.steps).getD i 0

noncomputable def monSize (drv : NCPCDeriv F n D ℱ) : ℕ :=
  ((evalNCPCSteps drv.steps).map ncMonomialCount).sum

noncomputable def stepVal (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) :
    FreeAssocRing F (Fin n) :=
  match s with
  | .ax f => f
  | .linComb c₁ c₂ i j => c₁ • drv.line i + c₂ • drv.line j
  | .mulLeft x i => ncVar F x * drv.line i
  | .mulRight i x => drv.line i * ncVar F x

lemma line_deg_le (drv : NCPCDeriv F n D ℱ) (i : ℕ) : ncDeg (drv.line i) ≤ D := by
  unfold line
  by_cases hi : i < (evalNCPCSteps drv.steps).length
  · simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact drv.deg_le _ (List.getElem_mem hi)
  · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, ncDeg_zero]
    exact Nat.zero_le D

/-- Append one valid step of degree `≤ D` to a derivation. -/
noncomputable def push (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n))
    (hval : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv.steps.length s)
    (hdeg : ncDeg (drv.stepVal s) ≤ D) :
    NCPCDeriv F n D ℱ where
  steps := drv.steps ++ [s]
  valid := by
    intro k hk
    by_cases hlt : k < drv.steps.length
    · rw [List.getElem_append_left hlt]
      exact drv.valid k hlt
    · have heq : k = drv.steps.length := by simp at hk; omega
      subst heq
      simpa using hval
  deg_le := by
    intro p hp
    rw [evalNCPCSteps_append_one] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact drv.deg_le p hp1
    · simp only [List.mem_singleton] at hp2
      subst hp2
      cases s <;> exact hdeg

lemma push_length (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) (hval) (hdeg) :
    (drv.push s hval hdeg).steps.length = drv.steps.length + 1 := by
  simp [push]

lemma push_line_old (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) (hval) (hdeg)
    {i : ℕ} (hi : i < drv.steps.length) :
    (drv.push s hval hdeg).line i = drv.line i := by
  have hi' : i < (evalNCPCSteps drv.steps).length := by rw [evalNCPCSteps_length]; exact hi
  simp only [line, push, evalNCPCSteps_append_one, List.getD,
      List.getElem?_append_left hi']

lemma push_line_new (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) (hval) (hdeg) :
    (drv.push s hval hdeg).line drv.steps.length = drv.stepVal s := by
  simp only [line, push, evalNCPCSteps_append_one, List.getD]
  rw [List.getElem?_append_right (by rw [evalNCPCSteps_length]), evalNCPCSteps_length, Nat.sub_self]
  cases s <;> rfl

lemma push_monSize (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) (hval) (hdeg) :
    (drv.push s hval hdeg).monSize =
      drv.monSize + ncMonomialCount (drv.stepVal s) := by
  simp only [monSize, push, evalNCPCSteps_append_one, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
  cases s <;> rfl

/-- Extension predicate: `drv'` preserves all line indices and contents of `drv`. -/
def Extends (drv drv' : NCPCDeriv F n D ℱ) : Prop :=
  drv.steps.length ≤ drv'.steps.length ∧
  ∀ i, i < drv.steps.length → drv'.line i = drv.line i

lemma Extends.refl (drv : NCPCDeriv F n D ℱ) : drv.Extends drv :=
  ⟨le_rfl, fun _ _ => rfl⟩

lemma Extends.trans {d₁ d₂ d₃ : NCPCDeriv F n D ℱ}
    (h₁₂ : d₁.Extends d₂) (h₂₃ : d₂.Extends d₃) : d₁.Extends d₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i hi => (h₂₃.2 i (lt_of_lt_of_le hi h₁₂.1)).trans (h₁₂.2 i hi)⟩

lemma extends_push (drv : NCPCDeriv F n D ℱ) (s : NCPCStep F (Fin n)) (hval) (hdeg) :
    drv.Extends (drv.push s hval hdeg) :=
  ⟨by simp [NCPCDeriv.push], fun _ hi => drv.push_line_old s hval hdeg hi⟩

end NCPCDeriv

/-! ### 2. Inversion Count and Adjacent-Swap Word Sorting -/

/-- Number of inversions `(i < j ∧ l[i] > l[j])` in a list of `Fin n`. -/
def invCount {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: rest => (rest.filter (fun b => decide (b < a))).length + invCount rest

lemma invCount_le_sq {n : ℕ} (l : List (Fin n)) : invCount l ≤ l.length * l.length := by
  induction l with
  | nil => simp [invCount]
  | cons a rest ih =>
    simp only [invCount, List.length_cons]
    have hfilt : (rest.filter (fun b => decide (b < a))).length ≤ rest.length :=
      List.length_filter_le _ _
    nlinarith

lemma exists_adj_inversion {n : ℕ} (l : List (Fin n)) (h : ¬ l.Pairwise (· ≤ ·)) :
    ∃ (u v : List (Fin n)) (a b : Fin n), b < a ∧ l = u ++ [a, b] ++ v := by
  induction l with
  | nil => exact absurd List.Pairwise.nil h
  | cons x rest ih =>
    cases rest with
    | nil => exact absurd (List.pairwise_singleton _ x) h
    | cons y tl =>
      by_cases hyx : y < x
      · exact ⟨[], tl, x, y, hyx, rfl⟩
      · have hxy : x ≤ y := le_of_not_gt hyx
        by_cases hp : (y :: tl).Pairwise (· ≤ ·)
        · exfalso
          apply h
          rw [List.pairwise_cons]
          refine ⟨?_, hp⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hztl
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hp).1 z hztl)
        · rcases ih hp with ⟨u, v, a, b, hba, heq⟩
          exact ⟨x :: u, v, a, b, hba, by simp [heq]⟩

lemma invCount_swap_succ {n : ℕ} (u v : List (Fin n)) (a b : Fin n) (hba : b < a) :
    invCount (u ++ [b, a] ++ v) + 1 = invCount (u ++ [a, b] ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.cons_append, invCount, List.filter_cons]
    have hab : ¬ (a < b) := not_lt.mpr (le_of_lt hba)
    simp [hba, hab]
    omega
  | cons c rest ih =>
    simp only [List.cons_append, invCount]
    have hperm : (rest ++ [b, a] ++ v).Perm (rest ++ [a, b] ++ v) := by
      apply List.Perm.append_right v
      apply List.Perm.append_left rest
      exact List.Perm.swap a b []
    have hfilt : ((rest ++ [b, a] ++ v).filter (fun x => decide (x < c))).length =
        ((rest ++ [a, b] ++ v).filter (fun x => decide (x < c))).length :=
      (hperm.filter _).length_eq
    omega

/-! ### 3. Deriving Single Adjacent Swaps and `w - sortWord w` -/

private lemma single_ofList_cons {R X : Type*} [Semiring R] (x : X) (l : List X) :
    ncVar R x * MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R) =
      MonoidAlgebra.single (FreeMonoid.ofList (x :: l)) (1 : R) := by
  unfold ncVar
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

private lemma single_ofList_append_singleton {R X : Type*} [Semiring R] (l : List X) (x : X) :
    MonoidAlgebra.single (FreeMonoid.ofList l) (1 : R) * ncVar R x =
      MonoidAlgebra.single (FreeMonoid.ofList (l ++ [x])) (1 : R) := by
  unfold ncVar
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

private lemma ncDeg_diff_two_words {F : Type u} [Field F] {n D : ℕ}
    (w₁ w₂ : FreeMonoid (Fin n)) (h1 : wordDeg w₁ ≤ D) (h2 : wordDeg w₂ ≤ D) :
    ncDeg (MonoidAlgebra.single w₁ (1 : F) - MonoidAlgebra.single w₂ 1) ≤ D :=
  (ncDeg_sub_le _ _).trans (max_le ((ncDeg_single_le _ _).trans h1) ((ncDeg_single_le _ _).trans h2))

private lemma ncMonomialCount_diff_two_words {F : Type u} [Field F] {n : ℕ}
    (w₁ w₂ : FreeMonoid (Fin n)) :
    ncMonomialCount (MonoidAlgebra.single w₁ (1 : F) - MonoidAlgebra.single w₂ 1) ≤ 2 :=
  (ncMonomialCount_sub_le _ _).trans (Nat.add_le_add (ncMonomialCount_single_le _ _)
    (ncMonomialCount_single_le _ _))

/-- Multiply a line holding `single (ofList l₁) 1 - single (ofList l₂) 1` on the left by
    every letter in `u`. -/
private lemma deriveLeftMulList {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (idx : ℕ) (hidx : idx < drv.steps.length)
    (u l₁ l₂ : List (Fin n))
    (hline : drv.line idx =
      MonoidAlgebra.single (FreeMonoid.ofList l₁) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList l₂) 1)
    (h1 : u.length + l₁.length ≤ D) (h2 : u.length + l₂.length ≤ D) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx =
        MonoidAlgebra.single (FreeMonoid.ofList (u ++ l₁)) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (u ++ l₂)) 1 ∧
      drv'.monSize ≤ drv.monSize + 2 * u.length := by
  induction u generalizing drv idx with
  | nil =>
    exact ⟨drv, idx, NCPCDeriv.Extends.refl drv, hidx, by simpa using hline, by simp⟩
  | cons x rest ih =>
    simp only [List.length_cons] at h1 h2
    rcases ih drv idx hidx hline (by omega) (by omega) with
      ⟨drv₁, idx₁, hext₁, hidx₁, hline₁, hmon₁⟩
    have hval : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv₁.steps.length
        (.mulLeft x idx₁) := ⟨Or.inr rfl, hidx₁⟩
    have hprod : drv₁.stepVal (.mulLeft x idx₁) =
        MonoidAlgebra.single (FreeMonoid.ofList (x :: (rest ++ l₁))) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (x :: (rest ++ l₂))) 1 := by
      dsimp only [NCPCDeriv.stepVal]
      rw [hline₁, mul_sub, single_ofList_cons, single_ofList_cons]
    have hdeg : ncDeg (drv₁.stepVal (.mulLeft x idx₁)) ≤ D := by
      rw [hprod]
      apply ncDeg_diff_two_words
      · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_append]; omega
      · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_append]; omega
    let drv₂ := drv₁.push (.mulLeft x idx₁) hval hdeg
    refine ⟨drv₂, drv₁.steps.length, hext₁.trans (drv₁.extends_push _ hval hdeg),
      by simp [drv₂, NCPCDeriv.push], ?_, ?_⟩
    · rw [drv₁.push_line_new]
      simpa using hprod
    · rw [drv₁.push_monSize, hprod]
      have h2m := ncMonomialCount_diff_two_words
        (F := F) (FreeMonoid.ofList (x :: (rest ++ l₁))) (FreeMonoid.ofList (x :: (rest ++ l₂)))
      simp only [List.length_cons]
      omega

/-- Multiply a line holding `single (ofList l₁) 1 - single (ofList l₂) 1` on the right by
    every letter in `v`. -/
private lemma deriveRightMulList {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (idx : ℕ) (hidx : idx < drv.steps.length)
    (l₁ l₂ v : List (Fin n))
    (hline : drv.line idx =
      MonoidAlgebra.single (FreeMonoid.ofList l₁) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList l₂) 1)
    (h1 : l₁.length + v.length ≤ D) (h2 : l₂.length + v.length ≤ D) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx =
        MonoidAlgebra.single (FreeMonoid.ofList (l₁ ++ v)) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (l₂ ++ v)) 1 ∧
      drv'.monSize ≤ drv.monSize + 2 * v.length := by
  induction v generalizing drv idx l₁ l₂ with
  | nil =>
    exact ⟨drv, idx, NCPCDeriv.Extends.refl drv, hidx, by simpa using hline, by simp⟩
  | cons x rest ih =>
    simp only [List.length_cons] at h1 h2
    have hval : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv.steps.length
        (.mulRight idx x) := ⟨Or.inr rfl, hidx⟩
    have hprod : drv.stepVal (.mulRight idx x) =
        MonoidAlgebra.single (FreeMonoid.ofList (l₁ ++ [x])) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (l₂ ++ [x])) 1 := by
      dsimp only [NCPCDeriv.stepVal]
      rw [hline, sub_mul, single_ofList_append_singleton, single_ofList_append_singleton]
    have hdeg : ncDeg (drv.stepVal (.mulRight idx x)) ≤ D := by
      rw [hprod]
      apply ncDeg_diff_two_words
      · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_append, List.length_singleton]; omega
      · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_append, List.length_singleton]; omega
    let drv₁ := drv.push (.mulRight idx x) hval hdeg
    have hline₁ : drv₁.line drv.steps.length =
        MonoidAlgebra.single (FreeMonoid.ofList (l₁ ++ [x])) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (l₂ ++ [x])) 1 := by
      rw [drv.push_line_new]; exact hprod
    have hmon₁ : drv₁.monSize ≤ drv.monSize + 2 := by
      rw [drv.push_monSize, hprod]
      have h2m := ncMonomialCount_diff_two_words
        (F := F) (FreeMonoid.ofList (l₁ ++ [x])) (FreeMonoid.ofList (l₂ ++ [x]))
      omega
    rcases ih drv₁ drv.steps.length (by simp [drv₁, NCPCDeriv.push])
        (l₁ ++ [x]) (l₂ ++ [x]) hline₁
        (by simp; omega) (by simp; omega) with
      ⟨drv₂, outIdx, hext₂, hout, hline₂, hmon₂⟩
    refine ⟨drv₂, outIdx, (drv.extends_push _ hval hdeg).trans hext₂, hout, ?_, ?_⟩
    · simpa [List.append_assoc] using hline₂
    · simp only [List.length_cons]; omega

/-- Derive one adjacent transposition `u ++ [a, b] ++ v - u ++ [b, a] ++ v` (`b < a`). -/
private lemma deriveSwap {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (u v : List (Fin n)) (a b : Fin n) (hba : b < a)
    (hlen : u.length + v.length + 2 ≤ D) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx =
        MonoidAlgebra.single (FreeMonoid.ofList (u ++ [a, b] ++ v)) (1 : F) -
        MonoidAlgebra.single (FreeMonoid.ofList (u ++ [b, a] ++ v)) 1 ∧
      drv'.monSize ≤ drv.monSize + 2 * D := by
  have hcomm_eq : ncVar F b * ncVar F a - ncVar F a * ncVar F b =
      MonoidAlgebra.single (FreeMonoid.ofList [b, a]) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList [a, b]) 1 := by
    simp only [ncVar, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  have hval0 : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv.steps.length
      (.ax (ncVar F b * ncVar F a - ncVar F a * ncVar F b)) :=
    Or.inr ⟨b, a, hba, rfl⟩
  have hdeg0 : ncDeg (drv.stepVal (.ax (ncVar F b * ncVar F a - ncVar F a * ncVar F b))) ≤ D := by
    dsimp only [NCPCDeriv.stepVal]
    rw [hcomm_eq]
    apply ncDeg_diff_two_words
    · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_nil]; omega
    · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_nil]; omega
  let drv₁ := drv.push (.ax (ncVar F b * ncVar F a - ncVar F a * ncVar F b)) hval0 hdeg0
  let i₀ := drv.steps.length
  have hi₀ : i₀ < drv₁.steps.length := by simp [drv₁, i₀, NCPCDeriv.push]
  have hline₀ : drv₁.line i₀ =
      MonoidAlgebra.single (FreeMonoid.ofList [b, a]) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList [a, b]) 1 := by
    rw [drv.push_line_new]; exact hcomm_eq
  have hmon₁ : drv₁.monSize ≤ drv.monSize + 2 := by
    rw [drv.push_monSize]; dsimp only [NCPCDeriv.stepVal]; rw [hcomm_eq]
    have := ncMonomialCount_diff_two_words (F := F)
      (FreeMonoid.ofList [b, a]) (FreeMonoid.ofList [a, b])
    omega
  have hval1 : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv₁.steps.length
      (.linComb (-1 : F) 0 i₀ i₀) := ⟨hi₀, hi₀⟩
  have hneg_eq : drv₁.stepVal (.linComb (-1 : F) 0 i₀ i₀) =
      MonoidAlgebra.single (FreeMonoid.ofList [a, b]) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList [b, a]) 1 := by
    dsimp only [NCPCDeriv.stepVal]
    rw [hline₀]; simp [neg_sub]
  have hdeg1 : ncDeg (drv₁.stepVal (.linComb (-1 : F) 0 i₀ i₀)) ≤ D := by
    rw [hneg_eq]
    apply ncDeg_diff_two_words
    · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_nil]; omega
    · simp only [wordDeg, FreeMonoid.toList_ofList, List.length_cons, List.length_nil]; omega
  let drv₂ := drv₁.push (.linComb (-1 : F) 0 i₀ i₀) hval1 hdeg1
  let i₁ := drv₁.steps.length
  have hi₁ : i₁ < drv₂.steps.length := by simp [drv₂, i₁, NCPCDeriv.push]
  have hline₁ : drv₂.line i₁ =
      MonoidAlgebra.single (FreeMonoid.ofList [a, b]) (1 : F) -
      MonoidAlgebra.single (FreeMonoid.ofList [b, a]) 1 := by
    rw [drv₁.push_line_new]; exact hneg_eq
  have hmon₂ : drv₂.monSize ≤ drv₁.monSize + 2 := by
    rw [drv₁.push_monSize, hneg_eq]
    have := ncMonomialCount_diff_two_words (F := F)
      (FreeMonoid.ofList [a, b]) (FreeMonoid.ofList [b, a])
    omega
  rcases deriveLeftMulList drv₂ i₁ hi₁ u [a, b] [b, a] hline₁ (by simp; omega) (by simp; omega) with
    ⟨drv₃, i₂, hext₃, hi₂, hline₂, hmon₃⟩
  rcases deriveRightMulList drv₃ i₂ hi₂ (u ++ [a, b]) (u ++ [b, a]) v hline₂
      (by simp; omega) (by simp; omega) with
    ⟨drv₄, i₃, hext₄, hi₃, hline₃, hmon₄⟩
  refine ⟨drv₄, i₃,
    ((drv.extends_push _ hval0 hdeg0).trans (drv₁.extends_push _ hval1 hdeg1)).trans
      (hext₃.trans hext₄),
    hi₃, hline₃, ?_⟩
  omega

/-- Derive `single w 1 - single (sortWord w) 1` for any word `w` with `wordDeg w ≤ D`. -/
private lemma deriveSortWord {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (zIdx : ℕ) (hzIdx : zIdx < drv.steps.length)
    (hz : drv.line zIdx = 0)
    (w : FreeMonoid (Fin n)) (hw : wordDeg w ≤ D) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx =
        MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1 ∧
      drv'.monSize ≤ drv.monSize + (2 * D + 2) * invCount (FreeMonoid.toList w) := by
  suffices ∀ (k : ℕ) (w : FreeMonoid (Fin n)) (drv : NCPCDeriv F n D ℱ)
      (zIdx : ℕ) (hzIdx : zIdx < drv.steps.length) (hz : drv.line zIdx = 0),
      wordDeg w ≤ D → invCount (FreeMonoid.toList w) = k →
      ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
        drv.Extends drv' ∧
        outIdx < drv'.steps.length ∧
        drv'.line outIdx =
          MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1 ∧
        drv'.monSize ≤ drv.monSize + (2 * D + 2) * k by
    exact this (invCount (FreeMonoid.toList w)) w drv zIdx hzIdx hz hw rfl
  intro k
  induction k with
  | zero =>
    intro w drv zIdx hzIdx hz hw hinv0
    have hp : (FreeMonoid.toList w).Pairwise (· ≤ ·) := by
      by_contra hnot
      rcases exists_adj_inversion (FreeMonoid.toList w) hnot with ⟨u, v, a, b, hba, heq⟩
      have hsucc := invCount_swap_succ u v a b hba
      rw [← heq, hinv0] at hsucc
      omega
    have hweq := eq_sortWord_of_pairwise w hp
    refine ⟨drv, zIdx, NCPCDeriv.Extends.refl drv, hzIdx, ?_, by simp⟩
    rw [hz, ← hweq, sub_self]
  | succ k ih =>
    intro w drv zIdx hzIdx hz hw hinv
    have hnotp : ¬ (FreeMonoid.toList w).Pairwise (· ≤ ·) := by
      intro hp
      have : invCount (FreeMonoid.toList w) = 0 := by
        have hzero : ∀ l : List (Fin n), l.Pairwise (· ≤ ·) → invCount l = 0 := by
          intro l
          induction l with
          | nil => intro _; simp [invCount]
          | cons x tl iht =>
            intro hpt
            rw [List.pairwise_cons] at hpt
            simp only [invCount, iht hpt.2, add_zero]
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro y hy
            simp only [decide_eq_true_eq, not_lt]
            exact hpt.1 y hy
        exact hzero _ hp
      omega
    rcases exists_adj_inversion (FreeMonoid.toList w) hnotp with ⟨u, v, a, b, hba, heq⟩
    have hw_eq : w = FreeMonoid.ofList (u ++ [a, b] ++ v) := by
      apply FreeMonoid.toList.injective; simpa using heq
    let w' : FreeMonoid (Fin n) := FreeMonoid.ofList (u ++ [b, a] ++ v)
    have hlen : u.length + v.length + 2 ≤ D := by
      have : wordDeg w = u.length + v.length + 2 := by
        simp [wordDeg, heq]; omega
      omega
    have hw'_deg : wordDeg w' ≤ D := by
      simp [w', wordDeg]; omega
    have hinv' : invCount (FreeMonoid.toList w') = k := by
      have hsucc := invCount_swap_succ u v a b hba
      simp only [w', FreeMonoid.toList_ofList] at hsucc ⊢
      rw [← heq, hinv] at hsucc
      omega
    have hsort_eq : sortWord w' = sortWord w := by
      unfold sortWord
      congr 1
      ext j
      rw [← count_toList_eq_wordExp, ← count_toList_eq_wordExp]
      have hperm : (FreeMonoid.toList w').Perm (FreeMonoid.toList w) := by
        rw [heq]
        simp only [w', FreeMonoid.toList_ofList]
        apply List.Perm.append_right v
        apply List.Perm.append_left u
        exact List.Perm.swap a b []
      exact hperm.count_eq j
    rcases deriveSwap drv u v a b hba hlen with ⟨drv₁, idx₁, hext₁, hidx₁, hline₁, hmon₁⟩
    have hzIdx₁ : zIdx < drv₁.steps.length := lt_of_lt_of_le hzIdx hext₁.1
    have hz₁ : drv₁.line zIdx = 0 := (hext₁.2 zIdx hzIdx).trans hz
    rcases ih w' drv₁ zIdx hzIdx₁ hz₁ hw'_deg hinv' with
      ⟨drv₂, idx₂, hext₂, hidx₂, hline₂, hmon₂⟩
    have hidx₁' : idx₁ < drv₂.steps.length := lt_of_lt_of_le hidx₁ hext₂.1
    have hline₁' : drv₂.line idx₁ =
        MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single w' 1 := by
      rw [hext₂.2 idx₁ hidx₁, hline₁, ← hw_eq]
    have hsum_eq : drv₂.stepVal (.linComb 1 1 idx₁ idx₂) =
        MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1 := by
      dsimp only [NCPCDeriv.stepVal]
      rw [hline₁', hline₂, hsort_eq, one_smul, one_smul]
      abel
    have hval : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv₂.steps.length
        (.linComb 1 1 idx₁ idx₂) := ⟨hidx₁', hidx₂⟩
    have hdeg : ncDeg (drv₂.stepVal (.linComb 1 1 idx₁ idx₂)) ≤ D := by
      rw [hsum_eq]
      exact ncDeg_diff_two_words w (sortWord w) hw (by rw [wordDeg_sortWord]; exact hw)
    let drv₃ := drv₂.push (.linComb 1 1 idx₁ idx₂) hval hdeg
    refine ⟨drv₃, drv₂.steps.length,
      (hext₁.trans hext₂).trans (drv₂.extends_push _ hval hdeg),
      by simp [drv₃, NCPCDeriv.push], ?_, ?_⟩
    · rw [drv₂.push_line_new]; exact hsum_eq
    · rw [drv₂.push_monSize, hsum_eq]
      have h2m := ncMonomialCount_diff_two_words (F := F) w (sortWord w)
      have hmul : (2 * D + 2) * (k + 1) = (2 * D + 2) * k + (2 * D + 2) := by ring
      omega

/-! ### 4. Balanced Binary Addition Tree (`deriveBalancedSum`) -/

/-- One round of pairwise addition on a list of line indices. -/
private lemma pairRound {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (idxs : List ℕ)
    (hidxs : ∀ i ∈ idxs, i < drv.steps.length) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (idxs' : List ℕ),
      drv.Extends drv' ∧
      (∀ i ∈ idxs', i < drv'.steps.length) ∧
      idxs'.length = (idxs.length + 1) / 2 ∧
      (idxs'.map drv'.line).sum = (idxs.map drv.line).sum ∧
      (idxs'.map (fun i => ncMonomialCount (drv'.line i))).sum ≤
        (idxs.map (fun i => ncMonomialCount (drv.line i))).sum ∧
      drv'.monSize ≤ drv.monSize + (idxs.map (fun i => ncMonomialCount (drv.line i))).sum := by
  suffices ∀ (k : ℕ) (idxs : List ℕ) (drv : NCPCDeriv F n D ℱ),
      idxs.length ≤ k →
      (∀ i ∈ idxs, i < drv.steps.length) →
      ∃ (drv' : NCPCDeriv F n D ℱ) (idxs' : List ℕ),
        drv.Extends drv' ∧
        (∀ i ∈ idxs', i < drv'.steps.length) ∧
        idxs'.length = (idxs.length + 1) / 2 ∧
        (idxs'.map drv'.line).sum = (idxs.map drv.line).sum ∧
        (idxs'.map (fun i => ncMonomialCount (drv'.line i))).sum ≤
          (idxs.map (fun i => ncMonomialCount (drv.line i))).sum ∧
        drv'.monSize ≤ drv.monSize + (idxs.map (fun i => ncMonomialCount (drv.line i))).sum by
    exact this idxs.length idxs drv le_rfl hidxs
  intro k
  induction k with
  | zero =>
    intro idxs drv hlen _
    have hnil : idxs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨drv, [], NCPCDeriv.Extends.refl drv, by simp, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro idxs drv hlen hidxs
    match idxs with
    | [] =>
      exact ⟨drv, [], NCPCDeriv.Extends.refl drv, by simp, by simp, by simp, by simp, by simp⟩
    | [i] =>
      exact ⟨drv, [i], NCPCDeriv.Extends.refl drv, hidxs, by simp, by simp, by simp, by simp⟩
    | i :: j :: rest =>
      have hi : i < drv.steps.length := hidxs i (by simp)
      have hj : j < drv.steps.length := hidxs j (by simp)
      have hval : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) drv.steps.length
          (.linComb 1 1 i j) := ⟨hi, hj⟩
      have hsum_eq : drv.stepVal (.linComb 1 1 i j) = drv.line i + drv.line j := by
        simp [NCPCDeriv.stepVal]
      have hdeg : ncDeg (drv.stepVal (.linComb 1 1 i j)) ≤ D := by
        rw [hsum_eq]
        exact (ncDeg_add_le _ _).trans (max_le (drv.line_deg_le i) (drv.line_deg_le j))
      let drv₁ := drv.push (.linComb 1 1 i j) hval hdeg
      let mIdx := drv.steps.length
      have hmIdx : mIdx < drv₁.steps.length := by simp [drv₁, mIdx, NCPCDeriv.push]
      have hext₁ : drv.Extends drv₁ := drv.extends_push _ hval hdeg
      have hline_m : drv₁.line mIdx = drv.line i + drv.line j := by
        rw [drv.push_line_new]; exact hsum_eq
      have hmon_m : ncMonomialCount (drv₁.line mIdx) ≤
          ncMonomialCount (drv.line i) + ncMonomialCount (drv.line j) := by
        rw [hline_m]; exact ncMonomialCount_add_le _ _
      have hmon₁ : drv₁.monSize = drv.monSize + ncMonomialCount (drv₁.line mIdx) := by
        rw [drv.push_monSize, ← drv.push_line_new (.linComb 1 1 i j) hval hdeg]
      have hrest_v : ∀ r ∈ rest, r < drv₁.steps.length := fun r hr =>
        lt_of_lt_of_le (hidxs r (by simp [hr])) hext₁.1
      have hrest_len : rest.length ≤ k := by simp at hlen; omega
      rcases ih rest drv₁ hrest_len hrest_v with
        ⟨drv₂, rest', hext₂, hrest'v, hlen₂, hsum₂, hwt₂, hmon₂⟩
      have hrest_same : rest.map drv₁.line = rest.map drv.line := by
        apply List.map_congr_left
        intro r hr
        exact hext₁.2 r (hidxs r (by simp [hr]))
      have hrest_wt_same : rest.map (fun r => ncMonomialCount (drv₁.line r)) =
          rest.map (fun r => ncMonomialCount (drv.line r)) := by
        apply List.map_congr_left
        intro r hr
        rw [hext₁.2 r (hidxs r (by simp [hr]))]
      refine ⟨drv₂, mIdx :: rest', hext₁.trans hext₂, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact lt_of_lt_of_le hmIdx hext₂.1
        · exact hrest'v r hr
      · simp only [List.length_cons, hlen₂]; omega
      · simp only [List.map_cons, List.sum_cons, hext₂.2 mIdx hmIdx, hline_m, hsum₂, hrest_same,
            add_assoc]
      · simp only [List.map_cons, List.sum_cons, hext₂.2 mIdx hmIdx]
        rw [hrest_wt_same] at hwt₂
        omega
      · rw [hrest_wt_same] at hmon₂
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Sum an arbitrary list of lines in `drv` using a balanced binary addition tree. -/
private lemma deriveBalancedSum {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (drv : NCPCDeriv F n D ℱ) (zIdx : ℕ) (hzIdx : zIdx < drv.steps.length)
    (hz : drv.line zIdx = 0)
    (idxs : List ℕ) (hidxs : ∀ i ∈ idxs, i < drv.steps.length) :
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx = (idxs.map drv.line).sum ∧
      drv'.monSize ≤ drv.monSize +
        (idxs.map (fun i => ncMonomialCount (drv.line i))).sum * Nat.clog 2 idxs.length := by
  suffices ∀ (k : ℕ) (idxs : List ℕ) (drv : NCPCDeriv F n D ℱ)
      (zIdx : ℕ) (hzIdx : zIdx < drv.steps.length) (hz : drv.line zIdx = 0),
      idxs.length ≤ k →
      (∀ i ∈ idxs, i < drv.steps.length) →
      ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
        drv.Extends drv' ∧
        outIdx < drv'.steps.length ∧
        drv'.line outIdx = (idxs.map drv.line).sum ∧
        drv'.monSize ≤ drv.monSize +
          (idxs.map (fun i => ncMonomialCount (drv.line i))).sum * Nat.clog 2 idxs.length by
    exact this idxs.length idxs drv zIdx hzIdx hz le_rfl hidxs
  intro k
  induction k with
  | zero =>
    intro idxs drv zIdx hzIdx hz hlen _
    have hnil : idxs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨drv, zIdx, NCPCDeriv.Extends.refl drv, hzIdx, by simp [hz], by simp⟩
  | succ k ih =>
    intro idxs drv zIdx hzIdx hz hlen hidxs
    by_cases h1 : idxs.length ≤ 1
    · match idxs with
      | [] =>
        exact ⟨drv, zIdx, NCPCDeriv.Extends.refl drv, hzIdx, by simp [hz], by simp⟩
      | [i] =>
        exact ⟨drv, i, NCPCDeriv.Extends.refl drv, hidxs i (by simp), by simp, by simp⟩
      | _ :: _ :: _ => simp at h1
    · have hge2 : 2 ≤ idxs.length := by omega
      rcases pairRound drv idxs hidxs with
        ⟨drv₁, idxs₁, hext₁, hidxs₁, hlen₁, hsum₁, hwt₁, hmon₁⟩
      have hlen₁_le : idxs₁.length ≤ k := by omega
      have hclog : Nat.clog 2 idxs₁.length + 1 = Nat.clog 2 idxs.length := by
        rw [hlen₁]
        exact clog_two_step idxs.length hge2
      have hzIdx₁ : zIdx < drv₁.steps.length := lt_of_lt_of_le hzIdx hext₁.1
      have hz₁ : drv₁.line zIdx = 0 := (hext₁.2 zIdx hzIdx).trans hz
      rcases ih idxs₁ drv₁ zIdx hzIdx₁ hz₁ hlen₁_le hidxs₁ with
        ⟨drv₂, outIdx, hext₂, hout, hline₂, hmon₂⟩
      refine ⟨drv₂, outIdx, hext₁.trans hext₂, hout, hline₂.trans hsum₁, ?_⟩
      set W := (idxs.map (fun i => ncMonomialCount (drv.line i))).sum
      set W₁ := (idxs₁.map (fun i => ncMonomialCount (drv₁.line i))).sum
      have hmul : W₁ * Nat.clog 2 idxs₁.length ≤ W * Nat.clog 2 idxs₁.length :=
        Nat.mul_le_mul_right _ hwt₁
      have hmul2 : W + W * Nat.clog 2 idxs₁.length = W * Nat.clog 2 idxs.length := by
        rw [← hclog]; ring
      omega

/-! ### 5. Sorting a Whole Polynomial (`deriveSortPoly`) -/

/-- Given a line `pIdx` holding `p` (`ncDeg p ≤ D`, `M := ncMonomialCount p`), derive
    `liftSorted F (abelianize F p)` in degree `≤ D` with added monomial cost
    `≤ 6 * D^3 * M + 2 * M * Nat.clog 2 M`. -/
private lemma deriveSortPoly {F : Type u} [Field F] {n D : ℕ}
    {ℱ : Set (FreeAssocRing F (Fin n))}
    (hD : 2 ≤ D)
    (drv : NCPCDeriv F n D ℱ) (zIdx : ℕ) (hzIdx : zIdx < drv.steps.length)
    (hz : drv.line zIdx = 0)
    (pIdx : ℕ) (hpIdx : pIdx < drv.steps.length) :
    let p := drv.line pIdx
    let M := ncMonomialCount p
    ∃ (drv' : NCPCDeriv F n D ℱ) (outIdx : ℕ),
      drv.Extends drv' ∧
      outIdx < drv'.steps.length ∧
      drv'.line outIdx = liftSorted F (abelianize F p) ∧
      drv'.monSize ≤ drv.monSize + 6 * D ^ 3 * M + 2 * M * Nat.clog 2 M := by
  intro p M
  have hp_deg : ncDeg p ≤ D := drv.line_deg_le pIdx
  have hbuild_terms : ∀ (ws : List (FreeMonoid (Fin n))) (d : NCPCDeriv F n D ℱ)
      (zi : ℕ) (hzi : zi < d.steps.length) (hz0 : d.line zi = 0),
      (∀ w ∈ ws, w ∈ ncSupport p) →
      ∃ (d' : NCPCDeriv F n D ℱ) (tIdxs : List ℕ),
        d.Extends d' ∧
        (∀ i ∈ tIdxs, i < d'.steps.length) ∧
        tIdxs.length = ws.length ∧
        tIdxs.map d'.line =
          ws.map (fun w => p.coeff w • (MonoidAlgebra.single w (1 : F) -
            MonoidAlgebra.single (sortWord w) 1)) ∧
        (tIdxs.map (fun i => ncMonomialCount (d'.line i))).sum ≤ 2 * ws.length ∧
        d'.monSize ≤ d.monSize + (4 * D ^ 3 + 2) * ws.length := by
    intro ws
    induction ws with
    | nil =>
      intro d zi _ _ _
      exact ⟨d, [], NCPCDeriv.Extends.refl d, by simp, by simp, by simp, by simp, by simp⟩
    | cons w rest ih =>
      intro d zi hzi hz0 hws
      have hw_mem : w ∈ ncSupport p := hws w (by simp)
      have hw_deg : wordDeg w ≤ D := (Finset.le_sup (f := wordDeg) hw_mem).trans hp_deg
      rcases deriveSortWord d zi hzi hz0 w hw_deg with
        ⟨d₁, idx_w, hext₁, hidx_w, hline_w, hmon₁⟩
      have hzi₁ : zi < d₁.steps.length := lt_of_lt_of_le hzi hext₁.1
      have hz₁ : d₁.line zi = 0 := (hext₁.2 zi hzi).trans hz0
      have hinv_bound : (2 * D + 2) * invCount (FreeMonoid.toList w) ≤ 4 * D ^ 3 := by
        have h1 : invCount (FreeMonoid.toList w) ≤ D * D :=
          (invCount_le_sq _).trans (Nat.mul_le_mul hw_deg hw_deg)
        have h2 : 2 * D + 2 ≤ 4 * D := by omega
        calc (2 * D + 2) * invCount (FreeMonoid.toList w)
            ≤ (4 * D) * (D * D) := Nat.mul_le_mul h2 h1
          _ = 4 * D ^ 3 := by ring
      have hval_s : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) d₁.steps.length
          (.linComb (p.coeff w) 0 idx_w zi) := ⟨hidx_w, hzi₁⟩
      have hsc_eq : d₁.stepVal (.linComb (p.coeff w) 0 idx_w zi) =
          p.coeff w • (MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1) := by
        dsimp only [NCPCDeriv.stepVal]
        rw [hline_w, hz₁, zero_smul, add_zero]
      have hdeg_s : ncDeg (d₁.stepVal (.linComb (p.coeff w) 0 idx_w zi)) ≤ D := by
        rw [hsc_eq]
        exact (ncDeg_smul_le _ _).trans
          (ncDeg_diff_two_words w (sortWord w) hw_deg (by rw [wordDeg_sortWord]; exact hw_deg))
      let d₂ := d₁.push (.linComb (p.coeff w) 0 idx_w zi) hval_s hdeg_s
      let sIdx := d₁.steps.length
      have hsIdx : sIdx < d₂.steps.length := by simp [d₂, sIdx, NCPCDeriv.push]
      have hext₂ : d₁.Extends d₂ := d₁.extends_push _ hval_s hdeg_s
      have hline_s : d₂.line sIdx =
          p.coeff w • (MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1) := by
        rw [d₁.push_line_new]; exact hsc_eq
      have hmon_s_le : ncMonomialCount (d₂.line sIdx) ≤ 2 := by
        rw [hline_s]
        exact (ncMonomialCount_smul_le _ _).trans (ncMonomialCount_diff_two_words w (sortWord w))
      have hmon₂ : d₂.monSize ≤ d₁.monSize + 2 := by
        rw [d₁.push_monSize]
        have hstep_eq : d₁.stepVal (.linComb (p.coeff w) 0 idx_w zi) = d₂.line sIdx :=
          (d₁.push_line_new _ hval_s hdeg_s).symm
        rw [hstep_eq]
        omega
      have hzi₂ : zi < d₂.steps.length := lt_of_lt_of_le hzi₁ hext₂.1
      have hz₂ : d₂.line zi = 0 := (hext₂.2 zi hzi₁).trans hz₁
      rcases ih d₂ zi hzi₂ hz₂ (fun u hu => hws u (by simp [hu])) with
        ⟨d₃, rIdxs, hext₃, hrIdxs, hrlen, hrmap, hrwt, hrmon⟩
      refine ⟨d₃, sIdx :: rIdxs, (hext₁.trans hext₂).trans hext₃, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact lt_of_lt_of_le hsIdx hext₃.1
        · exact hrIdxs i hi
      · simp [hrlen]
      · simp only [List.map_cons, hext₃.2 sIdx hsIdx, hline_s, hrmap]
      · simp only [List.map_cons, List.sum_cons, hext₃.2 sIdx hsIdx, List.length_cons]
        omega
      · simp only [List.length_cons]
        have hstep : (4 * D ^ 3 + 2) * (rest.length + 1) =
            (4 * D ^ 3 + 2) * rest.length + (4 * D ^ 3 + 2) := by ring
        omega
  let ws := (ncSupport p).toList
  have hws_len : ws.length = M := Finset.length_toList (ncSupport p)
  have hws_mem : ∀ w ∈ ws, w ∈ ncSupport p := fun w hw => (Finset.mem_toList).mp hw
  rcases hbuild_terms ws drv zIdx hzIdx hz hws_mem with
    ⟨d₁, tIdxs, hext₁, htIdxs, htLen, htMap, htWt, htMon⟩
  have hzIdx₁ : zIdx < d₁.steps.length := lt_of_lt_of_le hzIdx hext₁.1
  have hz₁ : d₁.line zIdx = 0 := (hext₁.2 zIdx hzIdx).trans hz
  rcases deriveBalancedSum d₁ zIdx hzIdx₁ hz₁ tIdxs htIdxs with
    ⟨d₂, sumIdx, hext₂, hsumIdx, hsumLine, hsumMon⟩
  have hsum_val : d₂.line sumIdx = p - liftSorted F (abelianize F p) := by
    rw [hsumLine, htMap, p_sub_liftSorted_abelianize]
    exact list_map_toList_sum (ncSupport p) _
  have hpIdx₂ : pIdx < d₂.steps.length := lt_of_lt_of_le hpIdx (hext₁.trans hext₂).1
  have hpLine₂ : d₂.line pIdx = p := (hext₁.trans hext₂).2 pIdx hpIdx
  have hval_sub : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) d₂.steps.length
      (.linComb 1 (-1) pIdx sumIdx) := ⟨hpIdx₂, hsumIdx⟩
  have hsub_eq : d₂.stepVal (.linComb 1 (-1) pIdx sumIdx) =
      liftSorted F (abelianize F p) := by
    dsimp only [NCPCDeriv.stepVal]
    rw [hpLine₂, hsum_val, one_smul, neg_one_smul]
    abel
  have hdeg_sub : ncDeg (d₂.stepVal (.linComb 1 (-1) pIdx sumIdx)) ≤ D := by
    rw [hsub_eq, ncDeg_liftSorted]
    exact (totalDegree_abelianize_le p).trans hp_deg
  let d₃ := d₂.push (.linComb 1 (-1) pIdx sumIdx) hval_sub hdeg_sub
  have hmon_final : ncMonomialCount (liftSorted F (abelianize F p)) ≤ M := by
    rw [liftSorted_abelianize_eq_sum_sortWord]
    unfold ncMonomialCount
    have hsub : ncSupport ((ncSupport p).sum fun w => MonoidAlgebra.single (sortWord w) (p.coeff w)) ⊆
        (ncSupport p).image sortWord := by
      intro u hu
      simp only [ncSupport, Finsupp.mem_support_iff] at hu
      rw [coeff_sum_apply] at hu
      by_contra hnot
      apply hu
      apply Finset.sum_eq_zero
      intro w hw
      have hne : sortWord w ≠ u := fun heq => hnot (Finset.mem_image.mpr ⟨w, hw, heq⟩)
      rw [coeff_single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne)]
    calc (ncSupport ((ncSupport p).sum fun w => MonoidAlgebra.single (sortWord w) (p.coeff w))).card
        ≤ ((ncSupport p).image sortWord).card := Finset.card_le_card hsub
      _ ≤ (ncSupport p).card := Finset.card_image_le
  refine ⟨d₃, d₂.steps.length,
    (hext₁.trans hext₂).trans (d₂.extends_push _ hval_sub hdeg_sub),
    by simp [d₃, NCPCDeriv.push], ?_, ?_⟩
  · rw [d₂.push_line_new]; exact hsub_eq
  · rw [d₂.push_monSize, hsub_eq]
    rw [htLen, hws_len] at hsumMon
    rw [hws_len] at htWt htMon
    have hbal : (tIdxs.map (fun i => ncMonomialCount (d₁.line i))).sum * Nat.clog 2 M ≤
        2 * M * Nat.clog 2 M := Nat.mul_le_mul_right _ htWt
    have hD3 : 8 ≤ D ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ D ^ 3 := Nat.pow_le_pow_left hD 3
    have hmul3 : (4 * D ^ 3 + 2) * M + M ≤ 6 * D ^ 3 * M := by nlinarith
    omega

/-! ### 6. Commutative `X x * q` Degree/Count Helpers and `Nat.clog` to `Real.log` Bound -/

private lemma pcMonomialCount_X_mul {F : Type u} [Field F] {n : ℕ}
    (x : Fin n) (q : MvPolynomial (Fin n) F) :
    pcMonomialCount (MvPolynomial.X x * q) = pcMonomialCount q := by
  unfold pcMonomialCount
  have hsupp : (MvPolynomial.X x * q).support =
      q.support.image (fun m => m + Finsupp.single x 1) := by
    ext m
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    rw [MvPolynomial.X]
    constructor
    · intro hne
      have hle : Finsupp.single x 1 ≤ m := by
        by_contra hnot
        have h0 : (MvPolynomial.monomial (Finsupp.single x 1) (1 : F) * q).coeff m = 0 := by
          rw [MvPolynomial.coeff_monomial_mul']
          exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
        exact hne h0
      refine ⟨m - Finsupp.single x 1, ?_, tsub_add_cancel_of_le hle⟩
      rw [MvPolynomial.coeff_monomial_mul', ite_eq_left_iff.mpr (fun h => absurd hle h),
          one_mul] at hne
      exact hne
    · rintro ⟨m', hm', rfl⟩
      rw [MvPolynomial.coeff_monomial_mul']
      have hle : Finsupp.single x 1 ≤ m' + Finsupp.single x 1 := le_add_left le_rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul, add_tsub_cancel_right]
      exact hm'
  rw [hsupp, Finset.card_image_of_injective]
  intro m₁ m₂ h
  exact add_right_cancel h

private lemma ncDeg_ncVar_mul_liftSorted {F : Type u} [Field F] {n : ℕ}
    (x : Fin n) (q : MvPolynomial (Fin n) F) :
    ncDeg (ncVar F x * liftSorted F q) ≤ (MvPolynomial.X x * q).totalDegree := by
  by_cases hq : q = 0
  · subst hq; simp [liftSorted_zero, ncDeg_zero]
  · have htd : q.totalDegree + 1 ≤ (MvPolynomial.X x * q).totalDegree := by
      obtain ⟨m, hm, hdeg⟩ : ∃ m ∈ q.support, q.totalDegree = m.sum (fun _ k => k) := by
        have hne_s : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
        exact Finset.exists_mem_eq_sup q.support hne_s (fun m => m.sum (fun _ k => k))
      have hm' : m + Finsupp.single x 1 ∈ (MvPolynomial.X x * q).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
        have hle : Finsupp.single x 1 ≤ m + Finsupp.single x 1 := le_add_left le_rfl
        rw [ite_eq_left_iff.mpr (fun h => absurd hle h), one_mul, add_tsub_cancel_right]
        exact MvPolynomial.mem_support_iff.mp hm
      have hsum : q.totalDegree + 1 = (m + Finsupp.single x 1).sum (fun _ k => k) := by
        rw [hdeg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
      rw [hsum]
      exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m.sum (fun _ k => k)) hm'
    refine (ncDeg_ncVar_mul_le x _).trans ?_
    rw [ncDeg_liftSorted]
    exact htd

private lemma clog_two_le_three_log (M : ℕ) :
    (Nat.clog 2 M : ℝ) ≤ 3 * Real.log ((M + 2 : ℕ) : ℝ) := by
  by_cases hM : M ≤ 1
  · have hc : Nat.clog 2 M = 0 := by interval_cases M <;> simp
    rw [hc, Nat.cast_zero]
    have hpos : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 2)
    have hlog : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) := Real.log_nonneg hpos
    linarith
  · have hge2 : 2 ≤ M := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 M := by
      have : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) (by omega)
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 M - 1) < M := by
      by_contra hnot
      push Not at hnot
      have hle : Nat.clog 2 M ≤ Nat.clog 2 M - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnot
      omega
    have hpow_lt_r : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < ((M + 2 : ℕ) : ℝ) := by
      have h1 : (2 ^ (Nat.clog 2 M - 1) : ℕ) < M + 2 := by omega
      exact_mod_cast h1
    have hlog_pow : ((Nat.clog 2 M - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((M + 2 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 M - 1) := by positivity
      have := Real.log_lt_log hpos1 hpow_lt_r
      rwa [Real.log_pow] at this
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog_ge : 1 < Real.log ((M + 2 : ℕ) : ℝ) := by
      have h4 : (4 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ M + 2)
      have hle : Real.log 4 ≤ Real.log ((M + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) h4
      have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hcast : ((Nat.clog 2 M : ℕ) : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have h1 : ((Nat.clog 2 M - 1 : ℕ) : ℝ) ≤ 2 * Real.log ((M + 2 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((Nat.clog 2 M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith

/-! ### 7. Main Simulation Theorem (`thm_1_1_1_commutator_sim_size` & `_deg`) -/

private lemma evalPCSteps_getD_step {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ)
    (m : ℕ) (hm : m < pf.steps.length) :
    (evalPCSteps pf.steps).getD m 0 =
      match pf.steps[m]'hm with
      | .ax f => f
      | .linComb c₁ c₂ i j =>
          c₁ • ((evalPCSteps pf.steps).getD i 0) + c₂ • ((evalPCSteps pf.steps).getD j 0)
      | .mulVar x i => MvPolynomial.X x * ((evalPCSteps pf.steps).getD i 0) := by
  have hlen_pc : (evalPCSteps pf.steps).length = pf.steps.length := evalPCSteps_length pf.steps
  have hpref : ∀ (l : List (PCStep F X)) (k : ℕ) (hk : k ≤ l.length),
      evalPCSteps (l.take k) = (evalPCSteps l).take k := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro k _; simp [evalPCSteps]
    | append_singleton init s ihl =>
      intro k hk
      rw [evalPCSteps_append_one]
      by_cases hlt : k ≤ init.length
      · rw [List.take_append_of_le_length hlt,
            List.take_append_of_le_length (by rw [evalPCSteps_length]; exact hlt)]
        exact ihl k hlt
      · have heq : k = init.length + 1 := by simp at hk; omega
        subst heq
        have hlen1 : (init ++ [s]).length = init.length + 1 := by simp
        have hlen2 : (evalPCSteps (init ++ [s])).length = init.length + 1 := by
          rw [evalPCSteps_length]; exact hlen1
        rw [← evalPCSteps_append_one, ← hlen1, List.take_length, hlen1, ← hlen2, List.take_length]
  have htake_s : pf.steps.take (m + 1) = pf.steps.take m ++ [pf.steps[m]'hm] :=
    List.take_succ_eq_append_getElem hm
  have h1 : (evalPCSteps pf.steps).take (m + 1) =
      (evalPCSteps pf.steps).take m ++
      [match pf.steps[m]'hm with
        | .ax f => f
        | .linComb c₁ c₂ i j =>
            c₁ • (((evalPCSteps pf.steps).take m).getD i 0) +
            c₂ • (((evalPCSteps pf.steps).take m).getD j 0)
        | .mulVar x i => MvPolynomial.X x * (((evalPCSteps pf.steps).take m).getD i 0)] := by
    rw [← hpref pf.steps (m + 1) (by omega), htake_s, evalPCSteps_append_one,
        hpref pf.steps m (by omega)]
    rfl
  have hqm_eq : (evalPCSteps pf.steps).getD m 0 =
      (evalPCSteps pf.steps)[m]'(by rw [hlen_pc]; exact hm) := by
    simp [List.getD, hlen_pc, hm]
  have h2 : (evalPCSteps pf.steps).take (m + 1) =
      (evalPCSteps pf.steps).take m ++ [(evalPCSteps pf.steps).getD m 0] := by
    rw [List.take_succ_eq_append_getElem (by rw [hlen_pc]; exact hm), hqm_eq]
  have h4 : (evalPCSteps pf.steps).getD m 0 = match pf.steps[m]'hm with
      | .ax f => f
      | .linComb c₁ c₂ i j =>
          c₁ • (((evalPCSteps pf.steps).take m).getD i 0) +
          c₂ • (((evalPCSteps pf.steps).take m).getD j 0)
      | .mulVar x i => MvPolynomial.X x * (((evalPCSteps pf.steps).take m).getD i 0) :=
    List.singleton_inj.mp (List.append_cancel_left (h2.symm.trans h1))
  have hv_m := pf.valid m hm
  have hgetD_take : ∀ i, i < m →
      ((evalPCSteps pf.steps).take m).getD i 0 = (evalPCSteps pf.steps).getD i 0 := by
    intro i hi
    simp [List.getD, List.getElem?_take_of_lt hi]
  cases hs : pf.steps[m]'hm with
  | ax f => rw [hs] at h4; exact h4
  | linComb c₁ c₂ i j =>
    rw [hs] at h4 hv_m
    dsimp only at h4 ⊢
    simp only [PCStepValid] at hv_m
    rw [h4, hgetD_take i hv_m.1, hgetD_take j hv_m.2]
  | mulVar x i =>
    rw [hs] at h4 hv_m
    dsimp only at h4 ⊢
    simp only [PCStepValid] at hv_m
    rw [h4, hgetD_take i hv_m]

/-- Main constructive commutator simulation: simulates any degree-`≤ D` `PC/F` refutation `pf`
    using axioms covered by `ℱ_used ⊆ ℱ` in `NCPC^{2-sided}/F` of degree `≤ D` and monomial-sum
    size `≤ 8 * (D^3 (S_occ + S_ax) + (S_occ + S_ax) log(S_occ + S_ax + 2) + L_pc)`. -/
theorem commutator_sim_construct (F : Type u) [Field F] (n : ℕ)
    (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ) (hD : 2 ≤ D)
    (hmax : ∀ A ∈ ℱ, ncDeg A ≤ D)
    (pf : PCRefutation (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))))
    (hpf_deg : pf.deg ≤ D)
    (ℱ_used : Finset (FreeAssocRing F (Fin n)))
    (hsub : ℱ_used ⊆ ℱ)
    (hcov : pf.usedAxioms ⊆ abelianizeSet F (↑ℱ_used : Set (FreeAssocRing F (Fin n)))) :
    let S_occ := pf.monomialSize
    let S_ax := ℱ_used.sum ncMonomialCount
    let L_pc := pf.numLines
    ∃ pf' : NCPCRefutation .twoSided
        ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n),
      pf'.deg ≤ D ∧
      (pf'.monomialSize : ℝ) ≤ (8 : ℝ) *
        ((D : ℝ) ^ 3 * ((S_occ + S_ax : ℕ) : ℝ) +
         ((S_occ + S_ax : ℕ) : ℝ) * Real.log ((S_occ + S_ax + 2 : ℕ) : ℝ) +
         (L_pc : ℝ)) := by
  intro S_occ S_ax L_pc
  let ℱs : Set (FreeAssocRing F (Fin n)) := (↑ℱ : Set (FreeAssocRing F (Fin n)))
  have hpos : 0 < pf.steps.length := List.length_pos_of_ne_nil pf.nonempty
  have hstep0_ax : ∃ f₀, pf.steps[0]'hpos = .ax f₀ := by
    have hv0 := pf.valid 0 hpos
    cases hs0 : pf.steps[0]'hpos with
    | ax f₀ => exact ⟨f₀, rfl⟩
    | linComb _ _ i _ => rw [hs0] at hv0; simp [PCStepValid] at hv0
    | mulVar _ i => rw [hs0] at hv0; simp [PCStepValid] at hv0
  rcases hstep0_ax with ⟨f₀, hf₀⟩
  have hf₀_used : f₀ ∈ pf.usedAxioms := by
    change PCStep.ax f₀ ∈ pf.steps
    rw [← hf₀]
    exact List.getElem_mem hpos
  rcases hcov hf₀_used with ⟨A₀, hA₀_mem, _⟩
  have hA₀_F : A₀ ∈ ℱ := hsub hA₀_mem
  have hA₀_deg : ncDeg A₀ ≤ D := hmax A₀ hA₀_F
  let drv0 : NCPCDeriv F n D ℱs := {
    steps := [.ax A₀, .linComb 0 0 0 0]
    valid := by
      intro k hk
      match k with
      | 0 => exact Or.inl hA₀_F
      | 1 => exact ⟨by omega, by omega⟩
      | k + 2 => simp at hk
    deg_le := by
      intro p hp
      simp only [evalNCPCSteps, List.foldl_cons, List.foldl_nil, List.nil_append,
        List.getD, zero_smul, add_zero, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact hA₀_deg
      · simp [ncDeg_zero]
  }
  have hzIdx0 : 1 < drv0.steps.length := by simp [drv0]
  have hz0 : drv0.line 1 = 0 := by
    simp [NCPCDeriv.line, drv0, evalNCPCSteps, List.getD]
  have hmon0 : drv0.monSize = ncMonomialCount A₀ := by
    simp [NCPCDeriv.monSize, drv0, evalNCPCSteps, List.getD, ncMonomialCount_zero]
  have hA₀_le_Sax : ncMonomialCount A₀ ≤ S_ax :=
    Finset.single_le_sum (f := ncMonomialCount) (fun _ _ => Nat.zero_le _) hA₀_mem
  -- Pre-pass: download and sort every `A ∈ ℱ_used`
  have hpre : ∀ (axs : List (FreeAssocRing F (Fin n))) (d : NCPCDeriv F n D ℱs),
      drv0.Extends d →
      (∀ A ∈ axs, A ∈ ℱ_used) →
      ∃ (d' : NCPCDeriv F n D ℱs) (axIdx : FreeAssocRing F (Fin n) → ℕ),
        d.Extends d' ∧
        (∀ A ∈ axs, axIdx A < d'.steps.length ∧ d'.line (axIdx A) = liftSorted F (abelianize F A)) ∧
        d'.monSize ≤ d.monSize +
          (6 * D ^ 3 + 1) * (axs.map ncMonomialCount).sum +
          2 * (axs.map ncMonomialCount).sum * Nat.clog 2 (S_occ + S_ax) := by
    intro axs
    induction axs with
    | nil =>
      intro d _ _
      exact ⟨d, fun _ => 0, NCPCDeriv.Extends.refl d, by simp, by simp⟩
    | cons A rest ih =>
      intro d hext0 haxs
      have hA_u : A ∈ ℱ_used := haxs A (by simp)
      have hA_F : A ∈ ℱ := hsub hA_u
      have hA_deg : ncDeg (d.stepVal (.ax A)) ≤ D := hmax A hA_F
      have hvalA : NCPCStepValid .twoSided (ℱs ∪ commutatorAxioms F n) d.steps.length (.ax A) :=
        Or.inl hA_F
      let d₁ := d.push (.ax A) hvalA hA_deg
      let aIdx := d.steps.length
      have haIdx : aIdx < d₁.steps.length := by simp [d₁, aIdx, NCPCDeriv.push]
      have hext₁ : d.Extends d₁ := d.extends_push _ hvalA hA_deg
      have hlineA : d₁.line aIdx = A := d.push_line_new _ hvalA hA_deg
      have hmon₁ : d₁.monSize = d.monSize + ncMonomialCount A := d.push_monSize _ hvalA hA_deg
      have hzIdx₁ : 1 < d₁.steps.length := lt_of_lt_of_le hzIdx0 (hext0.trans hext₁).1
      have hz₁ : d₁.line 1 = 0 := ((hext0.trans hext₁).2 1 hzIdx0).trans hz0
      rcases deriveSortPoly hD d₁ 1 hzIdx₁ hz₁ aIdx haIdx with
        ⟨d₂, sIdx, hext₂, hsIdx, hlineS, hmon₂⟩
      rw [hlineA] at hlineS hmon₂
      rcases ih d₂ ((hext0.trans hext₁).trans hext₂) (fun B hB => haxs B (by simp [hB])) with
        ⟨d₃, rIdx, hext₃, hrIdx, hmon₃⟩
      refine ⟨d₃, fun B => if B = A then sIdx else rIdx B,
        (hext₁.trans hext₂).trans hext₃, ?_, ?_⟩
      · intro B hB
        simp only [List.mem_cons] at hB
        by_cases hBA : B = A
        · subst hBA
          simp only [ite_true]
          exact ⟨lt_of_lt_of_le hsIdx hext₃.1, (hext₃.2 sIdx hsIdx).trans hlineS⟩
        · simp only [hBA, ite_false]
          exact hrIdx B (hB.resolve_left hBA)
      · have hA_le_S : ncMonomialCount A ≤ S_occ + S_ax := by
          have : ncMonomialCount A ≤ S_ax :=
            Finset.single_le_sum (f := ncMonomialCount) (fun _ _ => Nat.zero_le _) hA_u
          omega
        have hclog_le : Nat.clog 2 (ncMonomialCount A) ≤ Nat.clog 2 (S_occ + S_ax) :=
          Nat.clog_mono_right 2 hA_le_S
        set mA := ncMonomialCount A
        set mR := (rest.map ncMonomialCount).sum
        set K := 6 * D ^ 3
        set L := Nat.clog 2 (S_occ + S_ax)
        have hmul_le : 2 * mA * Nat.clog 2 mA ≤ 2 * mA * L := Nat.mul_le_mul_left _ hclog_le
        simp only [List.map_cons, List.sum_cons]
        calc d₃.monSize
            ≤ d₂.monSize + (K + 1) * mR + 2 * mR * L := hmon₃
          _ ≤ (d₁.monSize + K * mA + 2 * mA * Nat.clog 2 mA) + (K + 1) * mR + 2 * mR * L := by omega
          _ ≤ (d.monSize + mA + K * mA + 2 * mA * L) + (K + 1) * mR + 2 * mR * L := by omega
          _ = d.monSize + (K + 1) * (mA + mR) + 2 * (mA + mR) * L := by ring
  rcases hpre ℱ_used.toList drv0 (NCPCDeriv.Extends.refl drv0)
      (fun A hA => (Finset.mem_toList).mp hA) with
    ⟨drvPre, axIdx, hextPre, haxIdx, hmonPre⟩
  have hsum_used : (ℱ_used.toList.map ncMonomialCount).sum = S_ax :=
    list_map_toList_sum ℱ_used ncMonomialCount
  rw [hsum_used] at hmonPre
  -- Main pass: simulate prefix `pf.steps.take m`
  have hmain : ∀ (m : ℕ), m ≤ pf.steps.length →
      ∃ (d : NCPCDeriv F n D ℱs) (simIdx : ℕ → ℕ),
        drvPre.Extends d ∧
        (∀ t, t < m → simIdx t < d.steps.length ∧
          d.line (simIdx t) = liftSorted F ((evalPCSteps pf.steps).getD t 0)) ∧
        d.monSize ≤ drvPre.monSize +
          (6 * D ^ 3 + 1) * (((evalPCSteps pf.steps).take m).map pcMonomialCount).sum +
          2 * (((evalPCSteps pf.steps).take m).map pcMonomialCount).sum *
            Nat.clog 2 (S_occ + S_ax) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨drvPre, fun _ => 0, NCPCDeriv.Extends.refl drvPre, by intro t ht; omega, by simp⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨d, simIdx, hext_d, hsim, hmon_d⟩
      have hm_lt : m < pf.steps.length := by omega
      have hlen_pc : (evalPCSteps pf.steps).length = pf.steps.length := evalPCSteps_length pf.steps
      have hline_m_mem : (evalPCSteps pf.steps)[m]'(by rw [hlen_pc]; exact hm_lt) ∈ pf.lines :=
        List.getElem_mem _
      set q_m := (evalPCSteps pf.steps).getD m 0
      have hqm_eq : q_m = (evalPCSteps pf.steps)[m]'(by rw [hlen_pc]; exact hm_lt) := by
        simp [q_m, hlen_pc, hm_lt]
      have hqm_deg : q_m.totalDegree ≤ D := by
        rw [hqm_eq]
        exact (le_foldl_max MvPolynomial.totalDegree pf.lines 0 _ hline_m_mem).trans hpf_deg
      set W_m := (((evalPCSteps pf.steps).take m).map pcMonomialCount).sum
      set c_m := pcMonomialCount q_m
      set K := 6 * D ^ 3
      set L := Nat.clog 2 (S_occ + S_ax)
      have hsum_take : (((evalPCSteps pf.steps).take (m + 1)).map pcMonomialCount).sum =
          W_m + c_m := by
        rw [List.take_succ_eq_append_getElem (by rw [hlen_pc]; exact hm_lt), List.map_append,
            List.map_singleton, List.sum_append, List.sum_singleton, ← hqm_eq]
      have hqm_le_S : c_m ≤ S_occ + S_ax := by
        have h1 : c_m ≤ S_occ := by
          unfold S_occ PCRefutation.monomialSize
          have hmem_map : c_m ∈ pf.lines.map pcMonomialCount :=
            List.mem_map.mpr ⟨q_m, hqm_eq ▸ hline_m_mem, rfl⟩
          exact List.le_sum_of_mem hmem_map
        omega
      have hqm_step := evalPCSteps_getD_step pf m hm_lt
      have hv_m := pf.valid m hm_lt
      cases hs : pf.steps[m]'hm_lt with
      | ax f =>
        rw [hs] at hqm_step
        dsimp only at hqm_step
        have hf_used : f ∈ pf.usedAxioms := by
          change PCStep.ax f ∈ pf.steps; rw [← hs]; exact List.getElem_mem hm_lt
        rcases hcov hf_used with ⟨A, hA_u, hA_ab⟩
        have hA_list : A ∈ ℱ_used.toList := (Finset.mem_toList).mpr hA_u
        rcases haxIdx A hA_list with ⟨hax_lt, hax_line⟩
        refine ⟨d, fun t => if t = m then axIdx A else simIdx t, hext_d, ?_, ?_⟩
        · intro t ht
          by_cases htm : t = m
          · subst htm
            simp only [ite_true]
            refine ⟨lt_of_lt_of_le hax_lt hext_d.1, ?_⟩
            rw [hext_d.2 (axIdx A) hax_lt, hax_line, hA_ab, ← hqm_step]
          · simp only [htm, ite_false]
            exact hsim t (by omega)
        · rw [hsum_take]
          have h1 : (K + 1) * W_m ≤ (K + 1) * (W_m + c_m) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          have h2 : 2 * W_m * L ≤ 2 * (W_m + c_m) * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          omega
      | linComb c₁ c₂ i j =>
        rw [hs] at hqm_step hv_m
        dsimp only at hqm_step
        simp only [PCStepValid] at hv_m
        rcases hsim i hv_m.1 with ⟨hi_lt, hi_line⟩
        rcases hsim j hv_m.2 with ⟨hj_lt, hj_line⟩
        have hval_lc : NCPCStepValid .twoSided (ℱs ∪ commutatorAxioms F n) d.steps.length
            (.linComb c₁ c₂ (simIdx i) (simIdx j)) := ⟨hi_lt, hj_lt⟩
        have hlc_eq : d.stepVal (.linComb c₁ c₂ (simIdx i) (simIdx j)) = liftSorted F q_m := by
          dsimp only [NCPCDeriv.stepVal]
          rw [hi_line, hj_line, ← liftSorted_smul, ← liftSorted_smul, ← liftSorted_add, ← hqm_step]
        have hdeg_lc : ncDeg (d.stepVal (.linComb c₁ c₂ (simIdx i) (simIdx j))) ≤ D := by
          rw [hlc_eq, ncDeg_liftSorted]; exact hqm_deg
        let d₁ := d.push (.linComb c₁ c₂ (simIdx i) (simIdx j)) hval_lc hdeg_lc
        let newIdx := d.steps.length
        have hnewIdx : newIdx < d₁.steps.length := by simp [d₁, newIdx, NCPCDeriv.push]
        have hext₁ : d.Extends d₁ := d.extends_push _ hval_lc hdeg_lc
        have hline_new : d₁.line newIdx = liftSorted F q_m := by
          rw [d.push_line_new]; exact hlc_eq
        have hmon_new : d₁.monSize = d.monSize + c_m := by
          rw [d.push_monSize, hlc_eq, ncMonomialCount_liftSorted]
        refine ⟨d₁, fun t => if t = m then newIdx else simIdx t, hext_d.trans hext₁, ?_, ?_⟩
        · intro t ht
          by_cases htm : t = m
          · subst htm; simp only [ite_true]; exact ⟨hnewIdx, hline_new⟩
          · simp only [htm, ite_false]
            rcases hsim t (by omega) with ⟨ht_lt, ht_line⟩
            exact ⟨lt_of_lt_of_le ht_lt hext₁.1, (hext₁.2 (simIdx t) ht_lt).trans ht_line⟩
        · rw [hmon_new, hsum_take]
          have h1 : (K + 1) * (W_m + c_m) = (K + 1) * W_m + K * c_m + c_m := by ring
          have h2 : 2 * W_m * L ≤ 2 * (W_m + c_m) * L :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
          omega
      | mulVar x i =>
        rw [hs] at hqm_step hv_m
        dsimp only at hqm_step
        simp only [PCStepValid] at hv_m
        rcases hsim i hv_m with ⟨hi_lt, hi_line⟩
        set q_i := (evalPCSteps pf.steps).getD i 0
        have hqm_mul : q_m = MvPolynomial.X x * q_i := hqm_step
        have hval_mul : NCPCStepValid .twoSided (ℱs ∪ commutatorAxioms F n) d.steps.length
            (.mulLeft x (simIdx i)) := ⟨Or.inr rfl, hi_lt⟩
        have hdeg_mul : ncDeg (d.stepVal (.mulLeft x (simIdx i))) ≤ D := by
          dsimp only [NCPCDeriv.stepVal]
          rw [hi_line]
          exact (ncDeg_ncVar_mul_liftSorted x q_i).trans (hqm_mul ▸ hqm_deg)
        let d₁ := d.push (.mulLeft x (simIdx i)) hval_mul hdeg_mul
        let mulIdx := d.steps.length
        have hmulIdx : mulIdx < d₁.steps.length := by simp [d₁, mulIdx, NCPCDeriv.push]
        have hext₁ : d.Extends d₁ := d.extends_push _ hval_mul hdeg_mul
        have hline_mul : d₁.line mulIdx = ncVar F x * liftSorted F q_i := by
          rw [d.push_line_new]; dsimp only [NCPCDeriv.stepVal]; rw [hi_line]
        have hcnt_mul : ncMonomialCount (d₁.line mulIdx) = c_m := by
          rw [hline_mul, ncMonomialCount_ncVar_mul, ncMonomialCount_liftSorted]
          change pcMonomialCount q_i = pcMonomialCount q_m
          rw [hqm_mul, pcMonomialCount_X_mul]
        have hmon₁ : d₁.monSize = d.monSize + c_m := by
          rw [d.push_monSize, ← d.push_line_new (.mulLeft x (simIdx i)) hval_mul hdeg_mul, hcnt_mul]
        have hzIdx₁ : 1 < d₁.steps.length :=
          lt_of_lt_of_le hzIdx0 ((hextPre.trans hext_d).trans hext₁).1
        have hz₁ : d₁.line 1 = 0 := (((hextPre.trans hext_d).trans hext₁).2 1 hzIdx0).trans hz0
        rcases deriveSortPoly hD d₁ 1 hzIdx₁ hz₁ mulIdx hmulIdx with
          ⟨d₂, sIdx, hext₂, hsIdx, hlineS, hmon₂⟩
        have hlineS_eq : d₂.line sIdx = liftSorted F q_m := by
          rw [hlineS, hline_mul, map_mul, abelianize_liftSorted]
          have hxv : abelianize F (ncVar F x) = MvPolynomial.X x := by simp [abelianize, ncVar]
          rw [hxv, ← hqm_mul]
        rw [hcnt_mul] at hmon₂
        refine ⟨d₂, fun t => if t = m then sIdx else simIdx t,
          (hext_d.trans hext₁).trans hext₂, ?_, ?_⟩
        · intro t ht
          by_cases htm : t = m
          · subst htm; simp only [ite_true]; exact ⟨hsIdx, hlineS_eq⟩
          · simp only [htm, ite_false]
            rcases hsim t (by omega) with ⟨ht_lt, ht_line⟩
            exact ⟨lt_of_lt_of_le ht_lt (hext₁.trans hext₂).1,
              ((hext₁.trans hext₂).2 (simIdx t) ht_lt).trans ht_line⟩
        · have hclog_le : Nat.clog 2 c_m ≤ L := Nat.clog_mono_right 2 hqm_le_S
          have hmul_le : 2 * c_m * Nat.clog 2 c_m ≤ 2 * c_m * L := Nat.mul_le_mul_left _ hclog_le
          rw [hsum_take]
          calc d₂.monSize
              ≤ d₁.monSize + K * c_m + 2 * c_m * Nat.clog 2 c_m := hmon₂
            _ ≤ (d.monSize + c_m) + K * c_m + 2 * c_m * L := by omega
            _ ≤ (drvPre.monSize + (K + 1) * W_m + 2 * W_m * L) + c_m + K * c_m + 2 * c_m * L := by
                omega
            _ = drvPre.monSize + (K + 1) * (W_m + c_m) + 2 * (W_m + c_m) * L := by ring
  -- Finish: push final line = 1
  rcases hmain pf.steps.length le_rfl with ⟨dFinal, simIdx, hextF, hsimF, hmonF⟩
  have htake_all : (evalPCSteps pf.steps).take pf.steps.length = pf.lines := by
    rw [← evalPCSteps_length pf.steps, List.take_length]; rfl
  rw [htake_all] at hmonF
  have hlast_idx : pf.steps.length - 1 < pf.steps.length := by omega
  rcases hsimF (pf.steps.length - 1) hlast_idx with ⟨hfin_lt, hfin_line⟩
  have hlast_eq_one : (evalPCSteps pf.steps).getD (pf.steps.length - 1) 0 = 1 := by
    have hlen_pc := evalPCSteps_length pf.steps
    have hlt_pc : pf.steps.length - 1 < (evalPCSteps pf.steps).length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hlt_pc, Option.getD_some]
    have hgl := pf.refutes
    rw [List.getLast_eq_getElem] at hgl
    simpa [hlen_pc] using hgl
  rw [hlast_eq_one, liftSorted_one] at hfin_line
  have hval_end : NCPCStepValid .twoSided (ℱs ∪ commutatorAxioms F n) dFinal.steps.length
      (.linComb 1 0 (simIdx (pf.steps.length - 1)) (simIdx (pf.steps.length - 1))) :=
    ⟨hfin_lt, hfin_lt⟩
  have hend_eq : dFinal.stepVal
      (.linComb 1 0 (simIdx (pf.steps.length - 1)) (simIdx (pf.steps.length - 1))) = 1 := by
    dsimp only [NCPCDeriv.stepVal]
    rw [hfin_line, one_smul, zero_smul, add_zero]
  have hdeg_end : ncDeg (dFinal.stepVal
      (.linComb 1 0 (simIdx (pf.steps.length - 1)) (simIdx (pf.steps.length - 1)))) ≤ D := by
    rw [hend_eq, MonoidAlgebra.one_def]
    exact (ncDeg_single_le _ _).trans (by simp [wordDeg_one])
  let dOut := dFinal.push
    (.linComb 1 0 (simIdx (pf.steps.length - 1)) (simIdx (pf.steps.length - 1))) hval_end hdeg_end
  have hne_out : dOut.steps ≠ [] := by simp [dOut, NCPCDeriv.push]
  have href_out : (evalNCPCSteps dOut.steps).getLast (evalNCPCSteps_ne_nil hne_out) = 1 := by
    simp only [dOut, NCPCDeriv.push, evalNCPCSteps_append_one, List.getLast_append_singleton]
    exact hend_eq
  let pf' : NCPCRefutation .twoSided (ℱs ∪ commutatorAxioms F n) :=
    ⟨dOut.steps, hne_out, dOut.valid, href_out⟩
  have hpf'_deg : pf'.deg ≤ D :=
    foldl_max_le ncDeg pf'.lines 0 D (Nat.zero_le D) dOut.deg_le
  have hmon_one : ncMonomialCount (1 : FreeAssocRing F (Fin n)) ≤ 1 := by
    rw [MonoidAlgebra.one_def]; exact ncMonomialCount_single_le _ _
  have hmon_out : pf'.monomialSize ≤
      (6 * D ^ 3 + 2) * (S_occ + S_ax) +
      2 * (S_occ + S_ax) * Nat.clog 2 (S_occ + S_ax) + 1 := by
    change dOut.monSize ≤ _
    rw [dFinal.push_monSize, hend_eq]
    have hL_occ : (pf.lines.map pcMonomialCount).sum = S_occ := rfl
    rw [hL_occ] at hmonF
    set K := 6 * D ^ 3
    set L := Nat.clog 2 (S_occ + S_ax)
    have h1 : (K + 2) * (S_occ + S_ax) = S_ax + (K + 1) * S_ax + (K + 1) * S_occ + S_occ := by ring
    have h2 : 2 * (S_occ + S_ax) * L = 2 * S_ax * L + 2 * S_occ * L := by ring
    omega
  refine ⟨pf', hpf'_deg, ?_⟩
  have hLpc_ge1 : 1 ≤ L_pc := List.length_pos_of_ne_nil pf.nonempty
  have hD3_ge2 : 2 ≤ 2 * D ^ 3 := by
    have : 8 ≤ D ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ D ^ 3 := Nat.pow_le_pow_left hD 3
    omega
  have hnat_bound : pf'.monomialSize ≤
      8 * D ^ 3 * (S_occ + S_ax) +
      2 * (S_occ + S_ax) * Nat.clog 2 (S_occ + S_ax) + L_pc := by
    have h1 : (6 * D ^ 3 + 2) * (S_occ + S_ax) ≤ 8 * D ^ 3 * (S_occ + S_ax) := by
      have : 6 * D ^ 3 + 2 ≤ 8 * D ^ 3 := by omega
      exact Nat.mul_le_mul_right _ this
    omega
  have hreal_bound : (pf'.monomialSize : ℝ) ≤
      (8 : ℝ) * (D : ℝ) ^ 3 * ((S_occ + S_ax : ℕ) : ℝ) +
      (2 : ℝ) * ((S_occ + S_ax : ℕ) : ℝ) * (Nat.clog 2 (S_occ + S_ax) : ℝ) +
      (L_pc : ℝ) := by
    exact_mod_cast hnat_bound
  have hclog := clog_two_le_three_log (S_occ + S_ax)
  have hS_nn : (0 : ℝ) ≤ ((S_occ + S_ax : ℕ) : ℝ) := Nat.cast_nonneg _
  have hL_nn : (0 : ℝ) ≤ (L_pc : ℝ) := Nat.cast_nonneg _
  have hlog_nn : (0 : ℝ) ≤ Real.log ((S_occ + S_ax + 2 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ S_occ + S_ax + 2)
  nlinarith

/-- Full proof of Theorem 1.1(1), part 2a (`thm_1_1_1_commutator_sim_deg`). -/
theorem thm_1_1_1_commutator_sim_deg_proved (F : Type u) [Field F] (n : ℕ)
    (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ) (hD : 2 ≤ D)
    (hmax : ∀ A ∈ ℱ, ncDeg A ≤ D)
    (hpc : pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D) :
    ncpcDeg .twoSided ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n) = D := by
  apply le_antisymm
  · have hex_pc : ∃ pf : PCRefutation (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))),
        pf.deg ≤ D := by
      by_contra hno
      push Not at hno
      have hge : ((D + 1 : ℕ) : WithTop ℕ) ≤
          pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) := by
        apply le_sInf
        rintro d ⟨pf, hle⟩
        have hgt : D < pf.deg := hno pf
        have h1 : ((D + 1 : ℕ) : WithTop ℕ) ≤ (pf.deg : WithTop ℕ) :=
          WithTop.coe_le_coe.mpr hgt
        exact h1.trans hle
      rw [hpc] at hge
      have hnat : D + 1 ≤ D := WithTop.coe_le_coe.mp hge
      omega
    rcases hex_pc with ⟨pf, hpf_deg⟩
    have hcov : pf.usedAxioms ⊆ abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n))) := by
      intro f hf
      rcases List.mem_iff_getElem.mp hf with ⟨k, hk, hget⟩
      have hv := pf.valid k hk
      rw [hget] at hv
      exact hv
    rcases commutator_sim_construct F n ℱ D hD hmax pf hpf_deg ℱ (Finset.Subset.refl ℱ) hcov with
      ⟨pf', hpf'_deg, _⟩
    exact sInf_le ⟨pf', WithTop.coe_le_coe.mpr hpf'_deg⟩
  · apply le_sInf
    rintro d ⟨pf', hle⟩
    have hlb := pcRefutationDeg_le_ncpc_commutator F n (↑ℱ : Set (FreeAssocRing F (Fin n))) pf'
    rw [hpc] at hlb
    exact hlb.trans hle

/-- Full proof of Theorem 1.1(1), part 2b (`thm_1_1_1_commutator_sim_size`). -/
theorem thm_1_1_1_commutator_sim_size_proved :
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
               (L_pc : ℝ)) := by
  refine ⟨8, ?_⟩
  intro F _ n ℱ D hD hmax hpc pf hpf_deg ℱ_used hsub hcov
  rcases commutator_sim_construct F n ℱ D hD hmax pf hpf_deg ℱ_used hsub hcov with
    ⟨pf', hpf'_deg, hpf'_size⟩
  have hlb := pcRefutationDeg_le_ncpc_commutator F n (↑ℱ : Set (FreeAssocRing F (Fin n))) pf'
  rw [hpc] at hlb
  have hge : D ≤ pf'.deg := WithTop.coe_le_coe.mp hlb
  exact ⟨pf', le_antisymm hpf'_deg hge, hpf'_size⟩

end ProofComplexity.Proofs.NonComm
