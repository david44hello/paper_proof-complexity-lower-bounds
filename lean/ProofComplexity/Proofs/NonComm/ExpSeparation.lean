/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Exponential Monomial-Size Separation in Non-Commutative Proof Systems

Proofs of Theorem 1.1(3) (`thm_1_1_3_dynamic_upper`, `thm_1_1_3_static_lower`) and
Remark 2.1 (`rem_2_1_commutative_monomial_bound`) over arbitrary nonzero unital
associative rings `R` (not necessarily commutative).
-/

open scoped Classical
open ProofComplexity.NonComm

namespace ProofComplexity.Proofs.NonComm.Parts23

universe u

/-! ### Basic helper lemmas for `FreeAssocRing` (`MonoidAlgebra R (FreeMonoid X)`) -/

section FreeAssocHelpers

variable {R X : Type*} [Semiring R]

lemma wordDeg_one : wordDeg (1 : FreeMonoid X) = 0 := rfl

lemma wordDeg_of (x : X) : wordDeg (FreeMonoid.of x) = 1 := rfl

lemma wordDeg_mul (w₁ w₂ : FreeMonoid X) : wordDeg (w₁ * w₂) = wordDeg w₁ + wordDeg w₂ := by
  simp [wordDeg, FreeMonoid.toList_mul]

lemma mem_ncSupport_iff {p : FreeAssocRing R X} {w : FreeMonoid X} :
    w ∈ ncSupport p ↔ p.coeff w ≠ 0 := by
  simp [ncSupport]

lemma ncDeg_le_iff {p : FreeAssocRing R X} {d : ℕ} :
    ncDeg p ≤ d ↔ ∀ w ∈ ncSupport p, wordDeg w ≤ d := by
  simp [ncDeg]

lemma ncDeg_zero : ncDeg (0 : FreeAssocRing R X) = 0 := by
  simp [ncDeg, ncSupport]

lemma ncCoeff_single (w u : FreeMonoid X) (c : R) :
    (MonoidAlgebra.single w c).coeff u = if w = u then c else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma ncCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → FreeAssocRing R X) (w : FreeMonoid X) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

lemma ncDeg_single_le (w : FreeMonoid X) (c : R) :
    ncDeg (MonoidAlgebra.single w c) ≤ wordDeg w := by
  rw [ncDeg_le_iff]
  intro u hu
  rw [mem_ncSupport_iff, ncCoeff_single] at hu
  split_ifs at hu with h
  · subst h; exact le_rfl
  · exact absurd rfl hu

lemma ncDeg_one_le : ncDeg (1 : FreeAssocRing R X) ≤ 0 := by
  change ncDeg (MonoidAlgebra.single (1 : FreeMonoid X) (1 : R)) ≤ 0
  exact ncDeg_single_le 1 1

lemma ncDeg_ncVar_le (x : X) : ncDeg (ncVar R x) ≤ 1 :=
  ncDeg_single_le (FreeMonoid.of x) 1

lemma ncSupport_add_subset (p q : FreeAssocRing R X) :
    ncSupport (p + q) ⊆ ncSupport p ∪ ncSupport q := by
  intro w hw
  rw [mem_ncSupport_iff, MonoidAlgebra.coeff_add] at hw
  simp only [Finset.mem_union, mem_ncSupport_iff]
  by_contra h
  push_neg at h
  simp [h.1, h.2] at hw

lemma ncDeg_add_le (p q : FreeAssocRing R X) :
    ncDeg (p + q) ≤ max (ncDeg p) (ncDeg q) := by
  rw [ncDeg_le_iff]
  intro w hw
  rcases Finset.mem_union.mp (ncSupport_add_subset p q hw) with hp | hq
  · exact le_trans (Finset.le_sup (f := wordDeg) hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := wordDeg) hq) (le_max_right _ _)

lemma ncDeg_smul_le (c : R) (p : FreeAssocRing R X) :
    ncDeg (c • p) ≤ ncDeg p := by
  rw [ncDeg_le_iff]
  intro w hw
  rw [mem_ncSupport_iff, MonoidAlgebra.coeff_smul_apply] at hw
  have hp : w ∈ ncSupport p := by
    rw [mem_ncSupport_iff]
    intro h0
    simp [h0] at hw
  exact Finset.le_sup (f := wordDeg) hp

lemma ncSupport_sum_subset {ι : Type*} (s : Finset ι) (f : ι → FreeAssocRing R X) :
    ncSupport (∑ i ∈ s, f i) ⊆ s.biUnion (fun i => ncSupport (f i)) := by
  intro w hw
  rw [mem_ncSupport_iff, MonoidAlgebra.coeff_sum] at hw
  simp only [Finset.mem_biUnion, mem_ncSupport_iff]
  by_contra h
  push_neg at h
  have : (∑ i ∈ s, (f i).coeff w) = 0 := Finset.sum_eq_zero (fun i hi => h i hi)
  exact hw (by simpa using this)

lemma ncDeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → FreeAssocRing R X) (d : ℕ)
    (h : ∀ i ∈ s, ncDeg (f i) ≤ d) :
    ncDeg (∑ i ∈ s, f i) ≤ d := by
  rw [ncDeg_le_iff]
  intro w hw
  rcases Finset.mem_biUnion.mp (ncSupport_sum_subset s f hw) with ⟨i, hi, hwi⟩
  exact le_trans (Finset.le_sup (f := wordDeg) hwi) (h i hi)

lemma ncSupport_mul_mem {p q : FreeAssocRing R X} {w : FreeMonoid X}
    (hw : w ∈ ncSupport (p * q)) :
    ∃ u ∈ ncSupport p, ∃ v ∈ ncSupport q, u * v = w := by
  rw [mem_ncSupport_iff, MonoidAlgebra.coeff_mul] at hw
  by_contra h
  push_neg at h
  have hzero : (p.coeff.sum fun a₁ b₁ => q.coeff.sum fun a₂ b₂ =>
      if a₁ * a₂ = w then b₁ * b₂ else 0) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v hv
    have hne : u * v ≠ w := h u hu v hv
    simp [hne]
  exact hw hzero

lemma ncDeg_mul_le (p q : FreeAssocRing R X) :
    ncDeg (p * q) ≤ ncDeg p + ncDeg q := by
  rw [ncDeg_le_iff]
  intro w hw
  rcases ncSupport_mul_mem hw with ⟨u, hu, v, hv, rfl⟩
  rw [wordDeg_mul]
  exact add_le_add (Finset.le_sup (f := wordDeg) hu) (Finset.le_sup (f := wordDeg) hv)

lemma ncDeg_pow_le (p : FreeAssocRing R X) : ∀ m : ℕ, ncDeg (p ^ m) ≤ m * ncDeg p
  | 0 => by simpa using ncDeg_one_le
  | m + 1 => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add_right (ncDeg_pow_le p m) _)

lemma ncMonomialCount_add_le (p q : FreeAssocRing R X) :
    ncMonomialCount (p + q) ≤ ncMonomialCount p + ncMonomialCount q := by
  unfold ncMonomialCount
  exact le_trans (Finset.card_le_card (ncSupport_add_subset p q)) (Finset.card_union_le _ _)

lemma ncMonomialCount_single_le (w : FreeMonoid X) (c : R) :
    ncMonomialCount (MonoidAlgebra.single w c) ≤ 1 := by
  unfold ncMonomialCount ncSupport
  rw [MonoidAlgebra.coeff_single]
  exact le_trans (Finset.card_le_card Finsupp.support_single_subset) (by simp)

lemma ncMonomialCount_ncVar_le (x : X) : ncMonomialCount (ncVar R x) ≤ 1 :=
  ncMonomialCount_single_le (FreeMonoid.of x) 1

lemma ncMonomialCount_one_le : ncMonomialCount (1 : FreeAssocRing R X) ≤ 1 :=
  ncMonomialCount_single_le 1 1

lemma ncMonomialCount_sum_le {ι : Type*} (s : Finset ι) (f : ι → FreeAssocRing R X) :
    ncMonomialCount (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ncMonomialCount (f i) := by
  unfold ncMonomialCount
  exact le_trans (Finset.card_le_card (ncSupport_sum_subset s f)) Finset.card_biUnion_le

end FreeAssocHelpers

section FreeAssocRingHelpers

variable {R X : Type*} [Ring R]

lemma ncCoeff_sub (p q : FreeAssocRing R X) (w : FreeMonoid X) :
    (p - q).coeff w = p.coeff w - q.coeff w := rfl

lemma ncDeg_neg (p : FreeAssocRing R X) : ncDeg (-p) = ncDeg p := by
  simp only [ncDeg, ncSupport, MonoidAlgebra.coeff_neg, Finsupp.support_neg]

lemma ncDeg_sub_le (p q : FreeAssocRing R X) :
    ncDeg (p - q) ≤ max (ncDeg p) (ncDeg q) := by
  rw [sub_eq_add_neg]
  simpa [ncDeg_neg] using ncDeg_add_le p (-q)

lemma ncMonomialCount_neg (p : FreeAssocRing R X) : ncMonomialCount (-p) = ncMonomialCount p := by
  simp only [ncMonomialCount, ncSupport, MonoidAlgebra.coeff_neg, Finsupp.support_neg]

lemma ncMonomialCount_sub_le (p q : FreeAssocRing R X) :
    ncMonomialCount (p - q) ≤ ncMonomialCount p + ncMonomialCount q := by
  rw [sub_eq_add_neg]
  simpa [ncMonomialCount_neg] using ncMonomialCount_add_le p (-q)

end FreeAssocRingHelpers

/-! ### General `foldl` max & NCPC evaluation helpers -/

lemma foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (init d : ℕ)
    (hinit : init ≤ d) (hl : ∀ a ∈ l, f a ≤ d) :
    l.foldl (fun acc a => max acc (f a)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hinit (hl a (by simp))
    · intro b hb; exact hl b (by simp [hb])

lemma le_foldl_max_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left init (f a)) (ih _)

lemma le_foldl_max_of_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact le_trans (le_max_right init (f a)) (le_foldl_max_init f rest _)
    · exact ih _ hrest

lemma foldl_max_ge_iff {α : Type*} (f : α → ℕ) (l : List α) (d : ℕ) :
    l.foldl (fun acc a => max acc (f a)) 0 ≤ d ↔ ∀ a ∈ l, f a ≤ d := by
  constructor
  · intro h a ha
    exact le_trans (le_foldl_max_of_mem f l 0 ha) h
  · intro h
    exact foldl_max_le f l 0 d (Nat.zero_le d) h

/-! ### Helper for evaluating `evalNCPCSteps` cleanly -/

section EvalNCPCHelpers

variable {R X : Type*} [Semiring R]

noncomputable def stepEval (acc : List (FreeAssocRing R X)) (s : NCPCStep R X) : FreeAssocRing R X :=
  match s with
  | .ax f => f
  | .linComb c₁ c₂ i j => c₁ • (acc.getD i 0) + c₂ • (acc.getD j 0)
  | .mulLeft x i => ncVar R x * (acc.getD i 0)
  | .mulRight i x => (acc.getD i 0) * ncVar R x

lemma evalNCPCSteps_eq_foldl (steps : List (NCPCStep R X)) :
    evalNCPCSteps steps = steps.foldl (fun acc s => acc ++ [stepEval acc s]) [] := rfl

lemma foldl_append_step_eq (l : List (NCPCStep R X)) (init : List (FreeAssocRing R X)) :
    ∃ ext : List (FreeAssocRing R X),
      l.foldl (fun acc s => acc ++ [stepEval acc s]) init = init ++ ext ∧
      ext.length = l.length := by
  induction l generalizing init with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    rcases ih (init ++ [stepEval init s]) with ⟨ext, heq, hlen⟩
    refine ⟨stepEval init s :: ext, ?_, by simp [hlen]⟩
    rw [heq]
    simp [List.append_assoc]

lemma evalNCPCSteps_append (l₁ l₂ : List (NCPCStep R X)) :
    evalNCPCSteps (l₁ ++ l₂) =
      l₂.foldl (fun acc s => acc ++ [stepEval acc s]) (evalNCPCSteps l₁) := by
  simp [evalNCPCSteps_eq_foldl, List.foldl_append]

lemma evalNCPCSteps_snoc (l : List (NCPCStep R X)) (s : NCPCStep R X) :
    evalNCPCSteps (l ++ [s]) =
      evalNCPCSteps l ++ [stepEval (evalNCPCSteps l) s] := by
  simp [evalNCPCSteps_append]

lemma evalNCPCSteps_prefix_getD (l₁ l₂ : List (NCPCStep R X)) (i : ℕ) (hi : i < l₁.length) :
    (evalNCPCSteps (l₁ ++ l₂)).getD i 0 = (evalNCPCSteps l₁).getD i 0 := by
  rw [evalNCPCSteps_append]
  rcases foldl_append_step_eq l₂ (evalNCPCSteps l₁) with ⟨ext, heq, _⟩
  rw [heq]
  have hi' : i < (evalNCPCSteps l₁).length := by rwa [evalNCPCSteps_length]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

lemma evalNCPCSteps_getElem (steps : List (NCPCStep R X)) (k : ℕ) (hk : k < steps.length) :
    (evalNCPCSteps steps)[k]'(by rwa [evalNCPCSteps_length]) =
      stepEval (evalNCPCSteps (steps.take k)) (steps[k]'hk) := by
  have hsplit : steps = (steps.take k ++ [steps[k]'hk]) ++ steps.drop (k + 1) := by
    have := List.take_append_drop (k + 1) steps
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some] at this
    exact this.symm
  have hlen_take : (steps.take k).length = k := by simp [Nat.le_of_lt hk]
  have h1 : (evalNCPCSteps steps).getD k 0 =
      (evalNCPCSteps (steps.take k ++ [steps[k]'hk])).getD k 0 := by
    conv_lhs => rw [hsplit]
    apply evalNCPCSteps_prefix_getD
    simp [hk]
  rw [evalNCPCSteps_snoc] at h1
  have hlen_ev : (evalNCPCSteps (steps.take k)).length = k := by
    rw [evalNCPCSteps_length, hlen_take]
  have h1' : (evalNCPCSteps steps).getD k 0 = stepEval (evalNCPCSteps (steps.take k)) (steps[k]'hk) := by
    rw [h1]
    simp [List.getD_eq_getElem?_getD, hlen_ev]
  have hk_ev : k < (evalNCPCSteps steps).length := by rwa [evalNCPCSteps_length]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_ev] using h1'

/-- Ring-homomorphism soundness for NCPC: any ring homomorphism `φ : R⟨X⟩ →+* S`
    respecting `R`-scalar action (`φ (c • p) = c • φ p` via a left action or ring hom on `R`)
    that annihilates every input polynomial used in `pf` annihilates every line of `pf`.
    Here we specialize to `φ : FreeAssocRing R X →+* R` with `φ (c • p) = c * φ p`. -/
lemma evalNCPCSteps_map_eq_zero {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ)
    (φ : FreeAssocRing R X →+* R)
    (hsmul : ∀ (c : R) (p : FreeAssocRing R X), φ (c • p) = c * φ p)
    (hax : ∀ (k : ℕ) (hk : k < pf.steps.length),
      ∀ f, pf.steps[k]'hk = .ax f → φ f = 0) :
    ∀ (k : ℕ) (hk : k < pf.steps.length),
      φ ((evalNCPCSteps pf.steps)[k]'(by rwa [evalNCPCSteps_length])) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [evalNCPCSteps_getElem pf.steps k hk]
    have hval := pf.valid k hk
    cases hs : pf.steps[k]'hk with
    | ax f =>
      exact hax k hk f hs
    | linComb c₁ c₂ i j =>
      rw [hs] at hval
      rcases hval with ⟨hi, hj⟩
      have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
      have hj_len : j < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hj]
      have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
          (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
        have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k := (List.take_append_drop k pf.steps).symm
        have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
        rw [← hsp] at hpref
        have hi_ev : i < (evalNCPCSteps pf.steps).length := by
          rw [evalNCPCSteps_length]; exact lt_trans hi hk
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
      have hget_j : (evalNCPCSteps (pf.steps.take k)).getD j 0 =
          (evalNCPCSteps pf.steps)[j]'(by rw [evalNCPCSteps_length]; exact lt_trans hj hk) := by
        have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k := (List.take_append_drop k pf.steps).symm
        have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) j hj_len
        rw [← hsp] at hpref
        have hj_ev : j < (evalNCPCSteps pf.steps).length := by
          rw [evalNCPCSteps_length]; exact lt_trans hj hk
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_ev] using hpref.symm
      simp only [stepEval, map_add, hsmul, hget_i, hget_j]
      rw [ih i hi (lt_trans hi hk), ih j hj (lt_trans hj hk)]
      simp
    | mulLeft x i =>
      rw [hs] at hval
      rcases hval with ⟨_, hi⟩
      have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
      have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
          (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
        have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k := (List.take_append_drop k pf.steps).symm
        have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
        rw [← hsp] at hpref
        have hi_ev : i < (evalNCPCSteps pf.steps).length := by
          rw [evalNCPCSteps_length]; exact lt_trans hi hk
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
      simp only [stepEval, map_mul, hget_i]
      rw [ih i hi (lt_trans hi hk)]
      simp
    | mulRight i x =>
      rw [hs] at hval
      rcases hval with ⟨_, hi⟩
      have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
      have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
          (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
        have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k := (List.take_append_drop k pf.steps).symm
        have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
        rw [← hsp] at hpref
        have hi_ev : i < (evalNCPCSteps pf.steps).length := by
          rw [evalNCPCSteps_length]; exact lt_trans hi hk
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
      simp only [stepEval, map_mul, hget_i]
      rw [ih i hi (lt_trans hi hk)]
      simp

end EvalNCPCHelpers

/-! ### Part 1: Remark 2.1 (`rem_2_1_commutative_monomial_bound`) -/

section Remark21

private lemma support_sum_X_pow_subset (R : Type u) [CommSemiring R] (k : ℕ) :
    ∀ n : ℕ, ∀ m ∈ ((∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) R)) ^ n).support,
      ∑ j : Fin k, m j = n := by
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    split_ifs at hm with h
    · subst h; simp
    · exact absurd rfl hm
  | succ n ih =>
    intro m hm
    rw [pow_succ] at hm
    have hmul := MvPolynomial.support_mul _ _ hm
    rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hsum := MvPolynomial.support_sum hm₂
    rcases Finset.mem_biUnion.mp hsum with ⟨j, _, hj⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X'] at hj
    split_ifs at hj with hX
    · subst hX
      have h1 := ih m₁ hm₁
      have h2 : ∑ i : Fin k, (Finsupp.single j (1 : ℕ)) i = 1 := by
        simp [Finsupp.single_apply]
      simp [Finsupp.add_apply, Finset.sum_add_distrib, h1, h2]
    · exact absurd rfl hj

private def weakCompFinset (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (n + 1))).filter (fun f => ∑ i : Fin k, f i = n)

private def finConsEmb (k : ℕ) (r : ℕ) : (Fin k → ℕ) ↪ (Fin (k + 1) → ℕ) where
  toFun g := Fin.cons (α := fun _ => ℕ) r g
  inj' g₁ g₂ h := by
    ext i
    have := congr_fun h i.succ
    simpa using this

@[simp] private lemma finConsEmb_apply (k r : ℕ) (g : Fin k → ℕ) :
    finConsEmb k r g = Fin.cons (α := fun _ => ℕ) r g := rfl

private lemma card_weakCompFinset :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, (weakCompFinset k n).card = Nat.choose (n + k - 1) (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro n
      have huniq : weakCompFinset 1 n = {fun _ => n} := by
        ext f
        simp only [weakCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_one, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          ext i
          rw [Fin.eq_zero i]
          exact hsum
        · rintro rfl
          exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
      rw [huniq]
      simp
    | succ k' =>
      intro n
      have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      have hcard_eq : (weakCompFinset (k' + 2) n).card =
          ∑ r ∈ Finset.range (n + 1), (weakCompFinset (k' + 1) (n - r)).card := by
        have hbi : weakCompFinset (k' + 2) n =
            (Finset.range (n + 1)).biUnion (fun r =>
              (weakCompFinset (k' + 1) (n - r)).map (finConsEmb (k' + 1) r)) := by
          ext f
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
            weakCompFinset, Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hbound, hsum⟩
            have hsplit : f 0 + ∑ j : Fin (k' + 1), f j.succ = n := by
              simpa [Fin.sum_univ_succ] using hsum
            refine ⟨f 0, hbound 0, fun i => f i.succ, ⟨?_, ?_⟩, ?_⟩
            · intro i
              have hle : f i.succ ≤ ∑ j : Fin (k' + 1), f j.succ :=
                Finset.single_le_sum (f := fun j : Fin (k' + 1) => f j.succ)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              dsimp only
              omega
            · dsimp only; omega
            · ext i
              rw [finConsEmb_apply]
              refine Fin.cases ?_ ?_ i
              · simp
              · intro j; simp
          · rintro ⟨r, hr, g, ⟨hg_bound, hg_sum⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · intro i
              rw [finConsEmb_apply]
              refine Fin.cases ?_ ?_ i
              · simpa using hr
              · intro j
                have hj := hg_bound j
                simp only [Fin.cons_succ]
                omega
            · simp only [finConsEmb_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hg_sum]
              omega
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro r _
          rw [Finset.card_map]
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          simp only [Finset.mem_map] at hf₁ hf₂
          rcases hf₁ with ⟨g₁, _, rfl⟩
          rcases hf₂ with ⟨g₂, _, hcons⟩
          have := congr_fun hcons 0
          simp only [finConsEmb_apply, Fin.cons_zero] at this
          exact hne this.symm
      rw [hcard_eq]
      have hrew : ∑ r ∈ Finset.range (n + 1), (weakCompFinset (k' + 1) (n - r)).card =
          ∑ r ∈ Finset.range (n + 1), Nat.choose ((n - r) + k') k' := by
        apply Finset.sum_congr rfl
        intro r _
        have := ih hk1 (n - r)
        simpa [Nat.add_sub_cancel] using this
      rw [hrew]
      have hrev : ∑ r ∈ Finset.range (n + 1), Nat.choose ((n - r) + k') k' =
          ∑ t ∈ Finset.range (n + 1), Nat.choose (t + k') k' := by
        rw [← Finset.sum_range_reflect (fun t => Nat.choose (t + k') k') (n + 1)]
        apply Finset.sum_congr rfl
        intro r hr
        have hlt : r < n + 1 := Finset.mem_range.mp hr
        have : n + 1 - 1 - r = n - r := by omega
        rw [this]
      rw [hrev]
      have hhockey : ∀ m : ℕ,
          ∑ t ∈ Finset.range (m + 1), Nat.choose (t + k') k' = Nat.choose (m + k' + 1) (k' + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : m + 1 + k' = m + k' + 1 := by omega
          rw [h1, add_comm]
          exact (Nat.choose_succ_succ (m + k' + 1) k').symm
      have hres := hhockey n
      have hgoal : n + (k' + 2) - 1 = n + k' + 1 := by omega
      have hgoal2 : k' + 2 - 1 = k' + 1 := by omega
      rw [hgoal, hgoal2]
      exact hres

theorem rem_2_1_commutative_monomial_bound_proved (R : Type u) [CommSemiring R] (k n : ℕ)
    (hk : 1 ≤ k) :
    pcMonomialCount ((∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) R)) ^ n) ≤
      Nat.choose (n + k - 1) (k - 1) := by
  unfold pcMonomialCount
  rw [← card_weakCompFinset k hk n]
  let φ : (Fin k →₀ ℕ) ↪ (Fin k → ℕ) := ⟨fun m => (m : Fin k → ℕ), fun _ _ h => DFunLike.coe_injective h⟩
  have hsub : ((∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) R)) ^ n).support.map φ ⊆
      weakCompFinset k n := by
    intro f hf
    rcases Finset.mem_map.mp hf with ⟨m, hm, rfl⟩
    have hsum := support_sum_X_pow_subset R k n m hm
    simp only [weakCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, φ,
      Function.Embedding.coeFn_mk]
    refine ⟨fun i => ?_, hsum⟩
    have hi : m i ≤ ∑ j : Fin k, m j :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change m i < n + 1
    omega
  simpa [Finset.card_map] using Finset.card_le_card hsub

end Remark21

/-! ### Part 2: Theorem 1.1(3) Dynamic Upper Bound (`thm_1_1_3_dynamic_upper`) -/

section DynamicUpper

variable {R : Type u} [Ring R]

private noncomputable def expX (R : Type u) [Ring R] (k n : ℕ) (t : Fin (n + 1)) :
    FreeAssocRing R (ExpVar k n) :=
  ncVar R (Sum.inl t)

private noncomputable def expA (R : Type u) [Ring R] (k n : ℕ) (j : Fin k) :
    FreeAssocRing R (ExpVar k n) :=
  ncVar R (Sum.inr j)

private noncomputable def expStepAxiom (R : Type u) [Ring R] (k n : ℕ) (t : Fin n) :
    FreeAssocRing R (ExpVar k n) :=
  expX R k n t.succ - ∑ j : Fin k, expA R k n j * expX R k n t.castSucc

/-- Central `{0, 1}`-valued evaluation homomorphism `R⟨ExpVar k n⟩ →+* R` sending
    `x_n ↦ 1` and every other variable (`x_t` for `t < n`, and `a_j`) to `0`.
    Works for ANY unital associative ring `R` (no commutativity required!) because
    `0` and `1` lie in the center of `R`. -/
private noncomputable def centralEvalXn (R : Type u) [Ring R] (k n : ℕ) :
    FreeAssocRing R (ExpVar k n) →+* R :=
  let g : FreeMonoid (ExpVar k n) →* R :=
    FreeMonoid.lift (fun v : ExpVar k n =>
      match v with
      | Sum.inl t => if t = Fin.last n then (1 : R) else 0
      | Sum.inr _ => 0)
  have hg01 : ∀ w : FreeMonoid (ExpVar k n), g w = 0 ∨ g w = 1 := by
    intro w
    induction w using FreeMonoid.inductionOn with
    | one => right; simp [g]
    | of x =>
      cases x with
      | inl t =>
        simp only [g, FreeMonoid.lift_eval_of]
        split_ifs <;> simp
      | inr j => left; simp [g]
    | mul x y ihx ihy =>
      rw [map_mul]
      rcases ihx with h | h <;> rcases ihy with h' | h' <;> simp [h, h']
  MonoidAlgebra.liftNCRingHom (RingHom.id R) g (fun r w => by
    rcases hg01 w with h0 | h1
    · simp [h0, Commute, SemiconjBy]
    · simp [h1, Commute, SemiconjBy])

private lemma centralEvalXn_smul (k n : ℕ) (c : R) (p : FreeAssocRing R (ExpVar k n)) :
    centralEvalXn R k n (c • p) = c * centralEvalXn R k n p := by
  have h : c • p = MonoidAlgebra.single (1 : FreeMonoid (ExpVar k n)) c * p := by
    ext w
    simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single_one_mul]
  rw [h, map_mul]
  simp [centralEvalXn, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]

private lemma centralEvalXn_ncVar_x (k n : ℕ) (t : Fin (n + 1)) :
    centralEvalXn R k n (expX R k n t) = if t = Fin.last n then 1 else 0 := by
  simp [centralEvalXn, expX, ncVar, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]

private lemma ncDeg_expStepAxiom_ge_two [Nontrivial R] (k n : ℕ) (hk : 2 ≤ k) (t : Fin n) :
    2 ≤ ncDeg (expStepAxiom R k n t) := by
  let j0 : Fin k := ⟨0, by omega⟩
  let w0 : FreeMonoid (ExpVar k n) := FreeMonoid.of (Sum.inr j0) * FreeMonoid.of (Sum.inl t.castSucc)
  have hmem : w0 ∈ ncSupport (expStepAxiom R k n t) := by
    rw [mem_ncSupport_iff]
    unfold expStepAxiom expX expA ncVar
    rw [ncCoeff_sub, ncCoeff_sum]
    have h1 : (MonoidAlgebra.single (FreeMonoid.of (Sum.inl t.succ)) (1 : R)).coeff w0 = 0 := by
      rw [ncCoeff_single]
      have hne : FreeMonoid.of (Sum.inl t.succ : ExpVar k n) ≠ w0 := by
        intro h
        have hlen := congr_arg wordDeg h
        simp [w0, wordDeg_of, wordDeg_mul] at hlen
      simp [hne]
    have h2 : (∑ j : Fin k,
        (MonoidAlgebra.single (FreeMonoid.of (Sum.inr j)) (1 : R) *
         MonoidAlgebra.single (FreeMonoid.of (Sum.inl t.castSucc)) (1 : R)).coeff w0) = 1 := by
      rw [Finset.sum_eq_single j0]
      · rw [MonoidAlgebra.single_mul_single, one_mul, ncCoeff_single]
        simp [w0]
      · intro j _ hne
        rw [MonoidAlgebra.single_mul_single, one_mul, ncCoeff_single]
        have hne_w : FreeMonoid.of (Sum.inr j : ExpVar k n) *
            FreeMonoid.of (Sum.inl t.castSucc : ExpVar k n) ≠ w0 := by
          intro h
          have hl := congr_arg FreeMonoid.toList h
          simp [w0, FreeMonoid.toList_mul] at hl
          exact hne hl
        simp [hne_w]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [h1, h2, zero_sub]
    simp
  have hdeg : wordDeg w0 = 2 := by simp [w0, wordDeg_mul, wordDeg_of]
  rw [← hdeg]
  exact Finset.le_sup (f := wordDeg) hmem

/-- Every NCPC refutation (in any mode) of `F_exp R k n` (`k ≥ 2, n ≥ 1, Nontrivial R`)
    has degree at least `2`. -/
private lemma two_le_ncpc_deg_F_exp [Nontrivial R] {mode : NCPCMode} (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (pf : NCPCRefutation mode (F_exp R k n)) :
    2 ≤ pf.deg := by
  by_contra hlt
  have hle1 : pf.deg ≤ 1 := by omega
  have hall_deg : ∀ f ∈ pf.lines, ncDeg f ≤ 1 := (foldl_max_ge_iff ncDeg pf.lines 1).mp hle1
  have hax_zero : ∀ (m : ℕ) (hm : m < pf.steps.length) (f : FreeAssocRing R (ExpVar k n)),
      pf.steps[m]'hm = .ax f → centralEvalXn R k n f = 0 := by
    intro m hm f hsm
    have hval := pf.valid m hm
    rw [hsm] at hval
    have hfm : f ∈ pf.lines := by
      unfold NCPCRefutation.lines
      have hget := evalNCPCSteps_getElem pf.steps m hm
      rw [hsm] at hget
      simp only [stepEval] at hget
      rw [← hget]
      exact List.getElem_mem _
    have hfdeg : ncDeg f ≤ 1 := hall_deg f hfm
    rcases hval with (rfl | rfl) | ⟨t, rfl⟩
    · -- f = x_0
      have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h
        have := congr_arg Fin.val h
        simp at this
        omega
      simpa [expX, h0ne] using centralEvalXn_ncVar_x (R := R) k n 0
    · -- f = x_n - 1
      simp only [map_sub, map_one]
      have hxn := centralEvalXn_ncVar_x (R := R) k n (Fin.last n)
      simp [expX] at hxn
      simp [hxn]
    · -- f = expStepAxiom t, impossible since deg ≥ 2
      have hge2 := ncDeg_expStepAxiom_ge_two (R := R) k n hk t
      exact absurd (le_trans hge2 hfdeg) (by omega)
  have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
    have : 0 < pf.steps.length := List.length_pos_of_ne_nil pf.nonempty
    omega
  have hzero := evalNCPCSteps_map_eq_zero pf (centralEvalXn R k n) (centralEvalXn_smul k n)
    hax_zero (pf.steps.length - 1) hlast_idx
  have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
      rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
    have := pf.refutes
    rw [List.getLast_eq_getElem] at this
    simpa [evalNCPCSteps_length] using this
  rw [hlast_eq, map_one] at hzero
  exact one_ne_zero hzero

/-- Build the `2k + 1` steps for stage `t : Fin n` starting at index `base = (2k + 1) * t + 1`
    assuming index `idxPrev = (2k + 1) * t` holds `x_t`. -/
private noncomputable def stageSteps (R : Type u) [Ring R] (k n : ℕ) (t : Fin n) :
    List (NCPCStep R (ExpVar k n)) :=
  let idxPrev := (2 * k + 1) * t.val
  let base := idxPrev + 1
  -- k left-multiplications: a_j * x_t at base + j
  let mulSteps : List (NCPCStep R (ExpVar k n)) :=
    (List.finRange k).map (fun j => NCPCStep.mulLeft (Sum.inr j) idxPrev)
  -- (k - 1) additions: partial sums ∑_{j ≤ m+1} a_j * x_t at base + k + m (0 ≤ m < k - 1)
  let addSteps : List (NCPCStep R (ExpVar k n)) :=
    (List.range (k - 1)).map (fun m =>
      if m = 0 then NCPCStep.linComb 1 1 base (base + 1)
      else NCPCStep.linComb 1 1 (base + k + m - 1) (base + m + 1))
  -- 1 input step + 1 addition to recover x_{t+1}
  mulSteps ++ addSteps ++
    [NCPCStep.ax (expStepAxiom R k n t),
     NCPCStep.linComb 1 1 (base + 2 * k - 1) (base + 2 * k - 2)]

private lemma stageSteps_length (k n : ℕ) (hk : 2 ≤ k) (t : Fin n) :
    (stageSteps R k n t).length = 2 * k + 1 := by
  simp only [stageSteps, List.length_append, List.length_map, List.length_finRange,
    List.length_range, List.length_cons, List.length_nil]
  omega

/-- Full prefix of steps up to stage `m ≤ n` (producing `x_m` at its last index `(2k+1)*m`). -/
private noncomputable def prefixSteps (R : Type u) [Ring R] (k n : ℕ) :
    ∀ m : ℕ, m ≤ n → List (NCPCStep R (ExpVar k n))
  | 0, _ => [NCPCStep.ax (expX R k n 0)]
  | m + 1, hm =>
    prefixSteps R k n m (Nat.le_of_succ_le hm) ++ stageSteps R k n ⟨m, hm⟩

private lemma prefixSteps_length (k n : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ n), (prefixSteps R k n m hm).length = (2 * k + 1) * m + 1
  | 0, _ => by simp [prefixSteps]
  | m + 1, hm => by
    simp only [prefixSteps, List.length_append, prefixSteps_length k n hk m (Nat.le_of_succ_le hm),
      stageSteps_length k n hk ⟨m, hm⟩]
    ring

/-- The complete dynamic `NCPC^left/R` step list for `F_exp R k n`. -/
private noncomputable def expDynamicSteps (R : Type u) [Ring R] (k n : ℕ) :
    List (NCPCStep R (ExpVar k n)) :=
  prefixSteps R k n n le_rfl ++
    [NCPCStep.ax (expX R k n (Fin.last n) - 1),
     NCPCStep.linComb 1 (-1) ((2 * k + 1) * n) ((2 * k + 1) * n + 1)]

private lemma expDynamicSteps_length (k n : ℕ) (hk : 2 ≤ k) :
    (expDynamicSteps R k n).length = (2 * k + 1) * n + 3 := by
  simp [expDynamicSteps, prefixSteps_length k n hk n le_rfl]

/-- Evaluated lines of a single stage appended to `init` whose last element (at `idxPrev`) is `x_t`. -/
private noncomputable def stageEvalLines (R : Type u) [Ring R] (k n : ℕ) (t : Fin n) :
    List (FreeAssocRing R (ExpVar k n)) :=
  let mulLines := (List.finRange k).map (fun j => expA R k n j * expX R k n t.castSucc)
  let addLines := (List.range (k - 1)).map (fun m =>
    ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
      expA R k n j * expX R k n t.castSucc)
  mulLines ++ addLines ++ [expStepAxiom R k n t, expX R k n t.succ]

private lemma eval_mulSteps (k n : ℕ) (t : Fin n) (init : List (FreeAssocRing R (ExpVar k n)))
    (hprev : init.getD ((2 * k + 1) * t.val) 0 = expX R k n t.castSucc)
    (hlen : (2 * k + 1) * t.val < init.length) :
    ((List.finRange k).map (fun j => NCPCStep.mulLeft (Sum.inr j) ((2 * k + 1) * t.val))).foldl
      (fun acc s => acc ++ [stepEval acc s]) init =
      init ++ (List.finRange k).map (fun j => expA R k n j * expX R k n t.castSucc) := by
  suffices ∀ (js : List (Fin k)) (ext : List (FreeAssocRing R (ExpVar k n))),
      (js.map (fun j => NCPCStep.mulLeft (Sum.inr j) ((2 * k + 1) * t.val))).foldl
        (fun acc s => acc ++ [stepEval acc s]) (init ++ ext) =
        init ++ ext ++ js.map (fun j => expA R k n j * expX R k n t.castSucc) by
    simpa using this (List.finRange k) []
  intro js
  induction js with
  | nil => intro ext; simp
  | cons j rest ih =>
    intro ext
    simp only [List.map_cons, List.foldl_cons]
    have hget : (init ++ ext).getD ((2 * k + 1) * t.val) 0 = expX R k n t.castSucc := by
      rw [← hprev]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
    have hstep : stepEval (init ++ ext) (NCPCStep.mulLeft (Sum.inr j) ((2 * k + 1) * t.val)) =
        expA R k n j * expX R k n t.castSucc := by
      dsimp only [stepEval]
      rw [hget]
      rfl
    rw [hstep, List.append_assoc, ih (ext ++ [expA R k n j * expX R k n t.castSucc])]
    simp [List.append_assoc]

private lemma filter_fin_le_succ (k m : ℕ) (hm : m + 1 < k) :
    (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1) =
      insert ⟨m + 1, hm⟩ ((Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma eval_addSteps (k n : ℕ) (hk : 2 ≤ k) (t : Fin n)
    (init : List (FreeAssocRing R (ExpVar k n)))
    (hlen : init.length = (2 * k + 1) * t.val + 1) :
    let base := (2 * k + 1) * t.val + 1
    let mulLines := (List.finRange k).map (fun j => expA R k n j * expX R k n t.castSucc)
    let addSteps := (List.range (k - 1)).map (fun m =>
      if m = 0 then NCPCStep.linComb 1 1 base (base + 1)
      else NCPCStep.linComb 1 1 (base + k + m - 1) (base + m + 1))
    addSteps.foldl (fun acc s => acc ++ [stepEval acc s]) (init ++ mulLines) =
      init ++ mulLines ++ (List.range (k - 1)).map (fun m =>
        ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
          expA R k n j * expX R k n t.castSucc) := by
  intro base mulLines addSteps
  suffices ∀ (r : ℕ) (hr : r ≤ k - 1),
      ((List.range r).map (fun m =>
        if m = 0 then NCPCStep.linComb 1 1 base (base + 1)
        else NCPCStep.linComb 1 1 (base + k + m - 1) (base + m + 1))).foldl
        (fun acc s => acc ++ [stepEval acc s]) (init ++ mulLines) =
        init ++ mulLines ++ (List.range r).map (fun m =>
          ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
            expA R k n j * expX R k n t.castSucc) by
    exact this (k - 1) le_rfl
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ihr =>
    intro hr
    rw [List.range_succ, List.map_append, List.foldl_append, ihr (Nat.le_of_succ_le hr)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_assoc]
    congr 1; congr 1; congr 1
    rw [List.map_append]
    simp only [List.map_cons, List.map_nil]
    congr 1; congr 1
    -- Compute stepEval on the new step m = r
    let prevAdd := (List.range r).map (fun m =>
      ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
        expA R k n j * expX R k n t.castSucc)
    have hmul_get : ∀ (j : ℕ) (hj : j < k),
        (init ++ (mulLines ++ prevAdd)).getD (base + j) 0 =
          expA R k n ⟨j, hj⟩ * expX R k n t.castSucc := by
      intro j hj
      have hlen_init : init.length = base := hlen
      have hj_mul : j < mulLines.length := by simp [mulLines, hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen_init, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left hj_mul]
      simp [mulLines, hj]
    cases r with
    | zero =>
      simp only [ite_true, stepEval, one_smul]
      have h0 := hmul_get 0 (by omega)
      have h1 := hmul_get 1 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, h1]
      have hset : (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ 1) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_pair]
      intro h; simp [Fin.ext_iff] at h
    | succ r' =>
      simp only [Nat.succ_ne_zero, ite_false, stepEval, one_smul]
      have hidx_prev : (init ++ (mulLines ++ prevAdd)).getD (base + k + (r' + 1) - 1) 0 =
          ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ r' + 1),
            expA R k n j * expX R k n t.castSucc := by
        have hlen_init : init.length = base := hlen
        have hlen_mul : mulLines.length = k := by simp [mulLines]
        have hr'_lt : r' < prevAdd.length := by simp [prevAdd]
        have hsub1 : base + k + (r' + 1) - 1 - init.length = k + r' := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hsub1,
          List.getElem?_append_right (by omega)]
        simp only [hlen_mul, Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem hr'_lt]
        simp [prevAdd]
      have hidx_next := hmul_get (r' + 2) (by omega)
      have hsub2 : base + (r' + 1) + 1 = base + (r' + 2) := by omega
      rw [hsub2, hidx_prev, hidx_next]
      rw [filter_fin_le_succ k (r' + 1) (by omega), Finset.sum_insert]
      · rw [add_comm]
      · simp

private lemma eval_stageSteps (k n : ℕ) (hk : 2 ≤ k) (t : Fin n)
    (init : List (FreeAssocRing R (ExpVar k n)))
    (hlen : init.length = (2 * k + 1) * t.val + 1)
    (hprev : init.getD ((2 * k + 1) * t.val) 0 = expX R k n t.castSucc) :
    (stageSteps R k n t).foldl (fun acc s => acc ++ [stepEval acc s]) init =
      init ++ stageEvalLines R k n t := by
  let base := (2 * k + 1) * t.val + 1
  let mulLines := (List.finRange k).map (fun j => expA R k n j * expX R k n t.castSucc)
  let addLines := (List.range (k - 1)).map (fun m =>
    ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
      expA R k n j * expX R k n t.castSucc)
  unfold stageSteps stageEvalLines
  rw [List.foldl_append, List.foldl_append]
  rw [eval_mulSteps k n t init hprev (by omega)]
  rw [eval_addSteps k n hk t init hlen]
  simp only [List.foldl_cons, List.foldl_nil]
  -- After input step, compute final linComb step
  have hax_step : stepEval (init ++ mulLines ++ addLines) (NCPCStep.ax (expStepAxiom R k n t)) =
      expStepAxiom R k n t := rfl
  rw [hax_step]
  have hlen1 : (init ++ mulLines ++ addLines).length = base + 2 * k - 1 := by
    simp only [List.length_append, hlen, mulLines, addLines, List.length_map,
      List.length_finRange, List.length_range, base]
    omega
  have hget_ax : (init ++ mulLines ++ addLines ++ [expStepAxiom R k n t]).getD (base + 2 * k - 1) 0 =
      expStepAxiom R k n t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
    simp
  have hget_sum : (init ++ mulLines ++ addLines ++ [expStepAxiom R k n t]).getD (base + 2 * k - 2) 0 =
      ∑ j : Fin k, expA R k n j * expX R k n t.castSucc := by
    have hlt_all : base + 2 * k - 2 < (init ++ mulLines ++ addLines).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_all]
    have hlen_im : (init ++ mulLines).length = base + k := by
      simp [hlen, mulLines, base]
    rw [List.getElem?_append_right (by omega)]
    have hidx : base + 2 * k - 2 - (init ++ mulLines).length = k - 2 := by omega
    rw [hidx]
    have hk2 : k - 2 < addLines.length := by simp [addLines]; omega
    rw [List.getElem?_eq_getElem hk2]
    simp only [addLines, List.getElem_map, List.getElem_range, Option.getD_some]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hfin : stepEval (init ++ mulLines ++ addLines ++ [expStepAxiom R k n t])
      (NCPCStep.linComb 1 1 (base + 2 * k - 1) (base + 2 * k - 2)) = expX R k n t.succ := by
    dsimp only [stepEval]
    rw [hget_ax, hget_sum, one_smul, one_smul]
    unfold expStepAxiom
    exact sub_add_cancel _ _
  rw [hfin]
  simp [List.append_assoc]

private lemma eval_prefixSteps_last (k n : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (evalNCPCSteps (prefixSteps R k n m hm)).getD ((2 * k + 1) * m) 0 =
        expX R k n ⟨m, Nat.lt_succ_of_le hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [prefixSteps, evalNCPCSteps, expX]
  | succ m ihm =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    simp only [prefixSteps, evalNCPCSteps_append]
    have hlen : (evalNCPCSteps (prefixSteps R k n m hm')).length = (2 * k + 1) * m + 1 := by
      rw [evalNCPCSteps_length, prefixSteps_length k n hk m hm']
    rw [eval_stageSteps k n hk ⟨m, hm⟩ _ hlen (ihm hm')]
    have hidx : (2 * k + 1) * (m + 1) =
        (evalNCPCSteps (prefixSteps R k n m hm')).length + (2 * k) := by
      rw [hlen]; ring
    rw [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    have hlen_st : (stageEvalLines R k n ⟨m, hm⟩).length = 2 * k + 1 := by
      simp only [stageEvalLines, List.length_append, List.length_map, List.length_finRange,
        List.length_range, List.length_cons, List.length_nil]
      omega
    have hget : (stageEvalLines R k n ⟨m, hm⟩)[2 * k]'(by omega) =
        expX R k n ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by
      simp only [stageEvalLines]
      have hlen_ma : ((List.finRange k).map (fun j => expA R k n j * expX R k n (⟨m, hm⟩ : Fin n).castSucc) ++
          (List.range (k - 1)).map (fun r =>
            ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ r + 1),
              expA R k n j * expX R k n (⟨m, hm⟩ : Fin n).castSucc)).length = 2 * k - 1 := by
        simp; omega
      rw [List.getElem_append_right (by omega)]
      have hsub : 2 * k - (2 * k - 1) = 1 := by omega
      simp only [hlen_ma, hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      rfl
    rw [List.getElem?_eq_getElem (by omega), hget]
    rfl

private lemma stageEvalLines_deg_le_two (k n : ℕ) (t : Fin n) :
    ∀ p ∈ stageEvalLines R k n t, ncDeg p ≤ 2 := by
  intro p hp
  simp only [stageEvalLines, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((⟨j, rfl⟩ | ⟨m, _, rfl⟩) | (rfl | rfl))
  · exact le_trans (ncDeg_mul_le _ _) (by
      exact Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
  · apply ncDeg_sum_le
    intro j _
    exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
  · apply le_trans (ncDeg_sub_le _ _)
    apply max_le
    · exact le_trans (ncDeg_ncVar_le _) (by omega)
    · apply ncDeg_sum_le
      intro j _
      exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
  · exact le_trans (ncDeg_ncVar_le _) (by omega)

private lemma stageEvalLines_monomialSize_le (k n : ℕ) (hk : 2 ≤ k) (t : Fin n) :
    ((stageEvalLines R k n t).map ncMonomialCount).sum ≤ 6 * k ^ 2 := by
  have heach : ∀ p ∈ stageEvalLines R k n t, ncMonomialCount p ≤ k + 1 := by
    intro p hp
    simp only [stageEvalLines, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((⟨j, rfl⟩ | ⟨m, _, rfl⟩) | (rfl | rfl))
    · have h1 : ncMonomialCount (expA R k n j * expX R k n t.castSucc) ≤ 1 := by
        unfold expA expX ncVar
        rw [MonoidAlgebra.single_mul_single, one_mul]
        exact ncMonomialCount_single_le _ _
      omega
    · calc ncMonomialCount _
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1),
              ncMonomialCount (expA R k n j * expX R k n t.castSucc) := ncMonomialCount_sum_le _ _
        _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1), 1 := by
            apply Finset.sum_le_sum
            intro j _
            unfold expA expX ncVar
            rw [MonoidAlgebra.single_mul_single, one_mul]
            exact ncMonomialCount_single_le _ _
        _ = ((Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1)).card := by simp
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := by simp
        _ ≤ k + 1 := Nat.le_succ k
    · calc ncMonomialCount (expStepAxiom R k n t)
          ≤ ncMonomialCount (expX R k n t.succ) +
            ncMonomialCount (∑ j : Fin k, expA R k n j * expX R k n t.castSucc) :=
              ncMonomialCount_sub_le _ _
        _ ≤ 1 + ∑ j : Fin k, ncMonomialCount (expA R k n j * expX R k n t.castSucc) :=
            Nat.add_le_add (ncMonomialCount_ncVar_le _) (ncMonomialCount_sum_le _ _)
        _ ≤ 1 + ∑ _j : Fin k, 1 := by
            apply Nat.add_le_add_left
            apply Finset.sum_le_sum
            intro j _
            unfold expA expX ncVar
            rw [MonoidAlgebra.single_mul_single, one_mul]
            exact ncMonomialCount_single_le _ _
        _ = 1 + k := by simp
        _ = k + 1 := Nat.add_comm 1 k
    · exact le_trans (ncMonomialCount_ncVar_le _) (by omega)
  have hsum_le : ((stageEvalLines R k n t).map ncMonomialCount).sum ≤
      (stageEvalLines R k n t).length * (k + 1) := by
    have hlen_map : ((stageEvalLines R k n t).map ncMonomialCount).length =
        (stageEvalLines R k n t).length := List.length_map _
    have hle := List.sum_le_length_nsmul ((stageEvalLines R k n t).map ncMonomialCount) (k + 1)
      (by
        intro c hc
        rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
        exact heach p hp)
    simpa [hlen_map] using hle
  have hlen_st : (stageEvalLines R k n t).length = 2 * k + 1 := by
    simp only [stageEvalLines, List.length_append, List.length_map, List.length_finRange,
      List.length_range, List.length_cons, List.length_nil]
    omega
  rw [hlen_st] at hsum_le
  nlinarith

private lemma prefixSteps_props (k n : ℕ) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∀ idx (hidx : idx < (prefixSteps R k n m hm).length),
        NCPCStepValid .left (F_exp R k n) idx ((prefixSteps R k n m hm)[idx]'hidx)) ∧
      (∀ p ∈ evalNCPCSteps (prefixSteps R k n m hm), ncDeg p ≤ 2) ∧
      ((evalNCPCSteps (prefixSteps R k n m hm)).map ncMonomialCount).sum ≤ 1 + 6 * k ^ 2 * m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro idx hidx
      have h0 : idx = 0 := by simp [prefixSteps] at hidx; omega
      subst h0
      simp [prefixSteps, NCPCStepValid, F_exp, expX]
    · intro p hp
      simp [prefixSteps, evalNCPCSteps] at hp
      subst hp
      exact le_trans (ncDeg_ncVar_le _) (by omega)
    · simp only [prefixSteps, evalNCPCSteps, List.foldl_cons, List.foldl_nil, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_zero]
      exact ncMonomialCount_ncVar_le _
  | succ m ihm =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    rcases ihm hm' with ⟨hval_prev, hdeg_prev, hmon_prev⟩
    have hlen_prev : (prefixSteps R k n m hm').length = (2 * k + 1) * m + 1 :=
      prefixSteps_length k n hk m hm'
    have hev_len : (evalNCPCSteps (prefixSteps R k n m hm')).length = (2 * k + 1) * m + 1 := by
      rw [evalNCPCSteps_length, hlen_prev]
    have hev_eq : evalNCPCSteps (prefixSteps R k n (m + 1) hm) =
        evalNCPCSteps (prefixSteps R k n m hm') ++ stageEvalLines R k n ⟨m, hm⟩ := by
      simp only [prefixSteps, evalNCPCSteps_append]
      exact eval_stageSteps k n hk ⟨m, hm⟩ _ hev_len (eval_prefixSteps_last k n hk m hm')
    refine ⟨?_, ?_, ?_⟩
    · intro idx hidx
      simp only [prefixSteps] at hidx ⊢
      by_cases hlt : idx < (prefixSteps R k n m hm').length
      · rw [List.getElem_append_left hlt]
        exact hval_prev idx hlt
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        set j := idx - (prefixSteps R k n m hm').length with hj_def
        have hj_lt : j < 2 * k + 1 := by
          rw [List.length_append, stageSteps_length k n hk ⟨m, hm⟩] at hidx
          omega
        have hidx_eq : idx = (2 * k + 1) * m + 1 + j := by omega
        -- Check validity of step j inside stageSteps
        simp only [stageSteps]
        by_cases hj1 : j < k
        · have hlt1 : j < ((List.finRange k).map
              (fun r => (NCPCStep.mulLeft (Sum.inr r) ((2 * k + 1) * m) : NCPCStep R (ExpVar k n)))).length := by
            simp [hj1]
          rw [List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_left hlt1]
          simp only [List.getElem_map, List.getElem_finRange, NCPCStepValid]
          exact ⟨Or.inl trivial, by omega⟩
        · by_cases hj2 : j < 2 * k - 1
          · have hlt_ma : j < ((List.finRange k).map
                (fun r => (NCPCStep.mulLeft (Sum.inr r) ((2 * k + 1) * m) : NCPCStep R (ExpVar k n))) ++
                (List.range (k - 1)).map (fun r =>
                  if r = 0 then (NCPCStep.linComb 1 1 ((2 * k + 1) * m + 1) ((2 * k + 1) * m + 1 + 1) : NCPCStep R (ExpVar k n))
                  else NCPCStep.linComb 1 1 ((2 * k + 1) * m + 1 + k + r - 1) ((2 * k + 1) * m + 1 + r + 1))).length := by
              simp; omega
            rw [List.getElem_append_left hlt_ma, List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_range]
            split_ifs with h0
            · simp only [NCPCStepValid]; omega
            · simp only [NCPCStepValid]; omega
          · rw [List.getElem_append_right (by simp; omega)]
            set L1 : List (NCPCStep R (ExpVar k n)) :=
              (List.finRange k).map (fun r => NCPCStep.mulLeft (Sum.inr r) ((2 * k + 1) * (⟨m, hm⟩ : Fin n).val)) ++
              (List.range (k - 1)).map (fun r =>
                if r = 0 then NCPCStep.linComb 1 1 ((2 * k + 1) * (⟨m, hm⟩ : Fin n).val + 1) ((2 * k + 1) * (⟨m, hm⟩ : Fin n).val + 1 + 1)
                else NCPCStep.linComb 1 1 ((2 * k + 1) * (⟨m, hm⟩ : Fin n).val + 1 + k + r - 1) ((2 * k + 1) * (⟨m, hm⟩ : Fin n).val + 1 + r + 1))
            have hL1 : L1.length = 2 * k - 1 := by simp [L1]; omega
            by_cases hj3 : j = 2 * k - 1
            · have hsub : j - L1.length = 0 := by omega
              change NCPCStepValid .left (F_exp R k n) idx
                ([NCPCStep.ax (expStepAxiom R k n ⟨m, hm⟩),
                  NCPCStep.linComb 1 1 ((2 * k + 1) * m + 1 + 2 * k - 1) ((2 * k + 1) * m + 1 + 2 * k - 2)][j - L1.length]'(by simp [hsub]))
              simp only [hsub, List.getElem_cons_zero, NCPCStepValid]
              exact Or.inr ⟨⟨m, hm⟩, rfl⟩
            · have hj4 : j = 2 * k := by omega
              have hsub : j - L1.length = 1 := by omega
              change NCPCStepValid .left (F_exp R k n) idx
                ([NCPCStep.ax (expStepAxiom R k n ⟨m, hm⟩),
                  NCPCStep.linComb 1 1 ((2 * k + 1) * m + 1 + 2 * k - 1) ((2 * k + 1) * m + 1 + 2 * k - 2)][j - L1.length]'(by simp [hsub]))
              simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, NCPCStepValid]
              omega
    · intro p hp
      rw [hev_eq, List.mem_append] at hp
      rcases hp with hp | hp
      · exact hdeg_prev p hp
      · exact stageEvalLines_deg_le_two k n ⟨m, hm⟩ p hp
    · rw [hev_eq, List.map_append, List.sum_append]
      have hst := stageEvalLines_monomialSize_le (R := R) k n hk ⟨m, hm⟩
      nlinarith

theorem thm_1_1_3_dynamic_upper_proved :
    ∃ C : ℕ, ∀ (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ),
      2 ≤ k → 1 ≤ n →
      ncpcDeg .left (F_exp R k n) = 2 ∧
      ∃ pf : NCPCRefutation .left (F_exp R k n),
        pf.deg = 2 ∧
        pf.numLines = (2 * k + 1) * n + 3 ∧
        pf.monomialSize ≤ C * k ^ 2 * n := by
  refine ⟨10, ?_⟩
  intro R _ _ k n hk hn
  rcases prefixSteps_props (R := R) k n hk n le_rfl with ⟨hval_p, hdeg_p, hmon_p⟩
  have hlen_p : (prefixSteps R k n n le_rfl).length = (2 * k + 1) * n + 1 :=
    prefixSteps_length k n hk n le_rfl
  have hev_p_len : (evalNCPCSteps (prefixSteps R k n n le_rfl)).length = (2 * k + 1) * n + 1 := by
    rw [evalNCPCSteps_length, hlen_p]
  have hev_dyn : evalNCPCSteps (expDynamicSteps R k n) =
      evalNCPCSteps (prefixSteps R k n n le_rfl) ++ [expX R k n (Fin.last n) - 1, 1] := by
    unfold expDynamicSteps
    rw [evalNCPCSteps_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hax : stepEval (evalNCPCSteps (prefixSteps R k n n le_rfl))
        (NCPCStep.ax (expX R k n (Fin.last n) - 1)) = expX R k n (Fin.last n) - 1 := rfl
    rw [hax]
    have hget1 : (evalNCPCSteps (prefixSteps R k n n le_rfl) ++ [expX R k n (Fin.last n) - 1]).getD
        ((2 * k + 1) * n) 0 = expX R k n (Fin.last n) := by
      have hlt : (2 * k + 1) * n < (evalNCPCSteps (prefixSteps R k n n le_rfl)).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hlast_eq : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [← hlast_eq]
      simpa [List.getD_eq_getElem?_getD] using eval_prefixSteps_last (R := R) k n hk n le_rfl
    have hget2 : (evalNCPCSteps (prefixSteps R k n n le_rfl) ++ [expX R k n (Fin.last n) - 1]).getD
        ((2 * k + 1) * n + 1) 0 = expX R k n (Fin.last n) - 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hev_p_len, Nat.sub_self]
      simp
    have hfin : stepEval (evalNCPCSteps (prefixSteps R k n n le_rfl) ++ [expX R k n (Fin.last n) - 1])
        (NCPCStep.linComb 1 (-1) ((2 * k + 1) * n) ((2 * k + 1) * n + 1)) = 1 := by
      simp only [stepEval, hget1, hget2, one_smul, neg_smul]
      abel
    rw [hfin]
    simp [List.append_assoc]
  let pf : NCPCRefutation .left (F_exp R k n) := {
    steps := expDynamicSteps R k n
    nonempty := by
      intro h
      have hlen := expDynamicSteps_length (R := R) k n hk
      rw [h] at hlen
      simp at hlen
    valid := by
      intro idx hidx
      simp only [expDynamicSteps] at hidx ⊢
      by_cases hlt : idx < (prefixSteps R k n n le_rfl).length
      · rw [List.getElem_append_left hlt]
        exact hval_p idx hlt
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        by_cases h0 : idx = (2 * k + 1) * n + 1
        · have hsub : idx - (prefixSteps R k n n le_rfl).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero, NCPCStepValid]
          exact Or.inl (Or.inr rfl)
        · have h1 : idx = (2 * k + 1) * n + 2 := by
            rw [List.length_append, hlen_p] at hidx
            simp at hidx
            omega
          have hsub : idx - (prefixSteps R k n n le_rfl).length = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, NCPCStepValid]
          omega
    refutes := by
      simp only [hev_dyn]
      simp
  }
  have hpf_deg_le : pf.deg ≤ 2 := by
    rw [NCPCRefutation.deg, foldl_max_ge_iff]
    intro p hp
    simp only [NCPCRefutation.lines, pf, hev_dyn, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with hp | (rfl | rfl)
    · exact hdeg_p p hp
    · exact le_trans (ncDeg_sub_le _ _) (max_le (le_trans (ncDeg_ncVar_le _) (by omega))
        (le_trans ncDeg_one_le (by omega)))
    · exact le_trans ncDeg_one_le (by omega)
  have hpf_deg_eq : pf.deg = 2 :=
    le_antisymm hpf_deg_le (two_le_ncpc_deg_F_exp k n hk hn pf)
  have hncpc_eq : ncpcDeg .left (F_exp R k n) = 2 := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun d _ => bot_le⟩ ⟨pf, by simp [hpf_deg_eq]⟩
    · apply le_csInf
      · exact ⟨(2 : ℕ), ⟨pf, by simp [hpf_deg_eq]⟩⟩
      · rintro d ⟨pf', hpf'⟩
        exact le_trans (WithTop.coe_le_coe.mpr (two_le_ncpc_deg_F_exp k n hk hn pf')) hpf'
  have hmon : pf.monomialSize ≤ 10 * k ^ 2 * n := by
    simp only [NCPCRefutation.monomialSize, NCPCRefutation.lines, pf, hev_dyn,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have h1 : ncMonomialCount (expX R k n (Fin.last n) - 1) ≤ 2 :=
      le_trans (ncMonomialCount_sub_le _ _) (Nat.add_le_add (ncMonomialCount_ncVar_le _) ncMonomialCount_one_le)
    have h2 : ncMonomialCount (1 : FreeAssocRing R (ExpVar k n)) ≤ 1 := ncMonomialCount_one_le
    have hk2n : 4 ≤ 4 * k ^ 2 * n := by nlinarith
    nlinarith
  exact ⟨hncpc_eq, pf, hpf_deg_eq, expDynamicSteps_length k n hk, hmon⟩

end DynamicUpper

/-! ### Part 3: Theorem 1.1(3) Static Full Two-Sided Lower Bound & Tightness (`thm_1_1_3_static_lower`) -/

section StaticLower

variable {R : Type u} [Ring R]

/-- Single-step action of a generator `v ∈ ExpVar k n` on a word `w : List (Fin k)`
    for a target word `u₀ : List (Fin k)` of length `n`. -/
private def stepAction {k n : ℕ} (u₀ : List (Fin k)) (v : ExpVar k n) (w : List (Fin k)) :
    Option (List (Fin k)) :=
  match v with
  | Sum.inl t => some (u₀.drop t.val ++ w)
  | Sum.inr j =>
    match w with
    | [] => none
    | a :: rest => if a = j then some rest else none

/-- Action of a word `ls : List (ExpVar k n)` read right-to-left (matching ring multiplication). -/
private def wordAction {k n : ℕ} (u₀ : List (Fin k)) :
    List (ExpVar k n) → List (Fin k) → Option (List (Fin k))
  | [], w => some w
  | v :: rest, w => (wordAction u₀ rest w).bind (stepAction u₀ v)

/-- Action of a list of operators `rs : List (ExpVar k n)` read left-to-right (chronological order). -/
private def runAction {k n : ℕ} (u₀ : List (Fin k)) :
    List (ExpVar k n) → List (Fin k) → Option (List (Fin k))
  | [], w => some w
  | v :: rest, w => (stepAction u₀ v w).bind (runAction u₀ rest)

private lemma wordAction_append {k n : ℕ} (u₀ : List (Fin k))
    (l₁ l₂ : List (ExpVar k n)) (w : List (Fin k)) :
    wordAction u₀ (l₁ ++ l₂) w = (wordAction u₀ l₂ w).bind (wordAction u₀ l₁) := by
  induction l₁ with
  | nil => simp [wordAction]
  | cons v rest ih =>
    simp only [List.cons_append, wordAction, ih]
    cases wordAction u₀ l₂ w <;> simp

private lemma runAction_append {k n : ℕ} (u₀ : List (Fin k))
    (r₁ r₂ : List (ExpVar k n)) (w : List (Fin k)) :
    runAction u₀ (r₁ ++ r₂) w = (runAction u₀ r₁ w).bind (runAction u₀ r₂) := by
  induction r₁ generalizing w with
  | nil => simp [runAction]
  | cons v rest ih =>
    simp only [List.cons_append, runAction]
    cases stepAction u₀ v w with
    | none => simp
    | some w' => simp [ih]

private lemma wordAction_eq_runAction_reverse {k n : ℕ} (u₀ : List (Fin k))
    (ls : List (ExpVar k n)) (w : List (Fin k)) :
    wordAction u₀ ls w = runAction u₀ ls.reverse w := by
  induction ls with
  | nil => rfl
  | cons v rest ih =>
    simp only [wordAction, List.reverse_cons, runAction_append, ih]
    cases runAction u₀ rest.reverse w <;> simp [runAction]

private lemma stepAction_length_le {k n : ℕ} (u₀ : List (Fin k)) (v : ExpVar k n)
    (w w' : List (Fin k)) (h : stepAction u₀ v w = some w') :
    w.length ≤ w'.length + 1 := by
  cases v with
  | inl t =>
    simp only [stepAction, Option.some.injEq] at h
    subst h
    simp; omega
  | inr j =>
    cases w with
    | nil => simp [stepAction] at h
    | cons a rest =>
      simp only [stepAction] at h
      split_ifs at h with ha
      simp only [Option.some.injEq] at h
      subst h; simp

private lemma wordAction_length_le {k n : ℕ} (u₀ : List (Fin k))
    (ls : List (ExpVar k n)) (w w' : List (Fin k)) (h : wordAction u₀ ls w = some w') :
    w.length ≤ w'.length + ls.length := by
  induction ls generalizing w' with
  | nil =>
    simp only [wordAction, Option.some.injEq] at h
    subst h; simp
  | cons v rest ih =>
    simp only [wordAction] at h
    cases h1 : wordAction u₀ rest w with
    | none => rw [h1] at h; simp at h
    | some mid =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      have hle1 := ih mid h1
      have hle2 := stepAction_length_le u₀ v mid w' h
      simp only [List.length_cons]
      omega

/-- Any word `w` containing `x_0` of length `≤ n` cannot map the empty word `[]` to `[]`. -/
private lemma wordAction_ne_nil_of_mem_x0_length_le {k n : ℕ} (u₀ : List (Fin k))
    (hu₀ : u₀.length = n) (w : List (ExpVar k n))
    (hmem : Sum.inl (0 : Fin (n + 1)) ∈ w) (hlen : w.length ≤ n) :
    wordAction u₀ w [] ≠ some [] := by
  intro heq
  rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
  rw [wordAction_append] at heq
  cases hpost : wordAction u₀ post [] with
  | none =>
    simp [wordAction, hpost] at heq
  | some v =>
    simp only [wordAction, hpost, Option.bind_some, stepAction, Fin.val_zero, List.drop_zero] at heq
    have hle := wordAction_length_le u₀ pre (u₀ ++ v) [] heq
    simp only [List.length_append, hu₀, List.length_nil, zero_add] at hle
    simp only [List.length_append, List.length_cons] at hlen
    omega

/-- Deterministic height-sequence / running-minimum target word extractor (depends ONLY on `rs`!). -/
private def reconstruct {k : ℕ} (n : ℕ) : List (ExpVar k n) → ℤ → ℤ → List (Fin k)
  | [], _, _ => []
  | v :: rest, h, m =>
    match v with
    | Sum.inl t => reconstruct n rest (h + (n - t.val : ℤ)) m
    | Sum.inr j =>
      let h' := h - 1
      if h' < m ∧ 0 < m then
        j :: reconstruct n rest h' h'
      else
        reconstruct n rest h' (min m h')

/-- Key invariant for `reconstruct`: whenever `runAction u₀ rs v = some []` and `v` has length
    `h + w.length` with bottom suffix `u₀.drop (n - m) ++ w` (for `0 < m ≤ n`),
    `reconstruct n rs h m` outputs `u₀.drop (n - m)` (or `[]` when `m ≤ 0`). -/
private lemma reconstruct_spec {k n : ℕ} (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    (w : List (Fin k)) :
    ∀ (rs : List (ExpVar k n)) (h m : ℤ) (v : List (Fin k)),
      m ≤ h → m ≤ (n : ℤ) →
      (v.length : ℤ) = h + (w.length : ℤ) →
      (0 < m → ∃ pref : List (Fin k), v = pref ++ (u₀.drop (n - m.toNat) ++ w)) →
      runAction u₀ rs v = some [] →
      reconstruct n rs h m = if 0 < m then u₀.drop (n - m.toNat) else [] := by
  intro rs
  induction rs with
  | nil =>
    intro h m v hmh _ hvlen _ hrun
    simp only [runAction, Option.some.injEq] at hrun
    subst hrun
    simp only [List.length_nil, Nat.cast_zero] at hvlen
    have hm0 : ¬ (0 < m) := by omega
    simp [reconstruct, hm0]
  | cons x rest ih =>
    intro h m v hmh hmn hvlen hsuf hrun
    simp only [runAction] at hrun
    cases hstep : stepAction u₀ x v with
    | none => rw [hstep] at hrun; simp at hrun
    | some v' =>
      rw [hstep] at hrun
      simp only [Option.bind_some] at hrun
      cases x with
      | inl t =>
        simp only [stepAction, Option.some.injEq] at hstep
        subst hstep
        have ht : t.val ≤ n := Nat.le_of_lt_succ t.isLt
        have hv'len : ((u₀.drop t.val ++ v).length : ℤ) =
            (h + (n - t.val : ℤ)) + (w.length : ℤ) := by
          simp only [List.length_append, List.length_drop, hu₀, Nat.cast_add]
          omega
        have hsuf' : 0 < m → ∃ pref : List (Fin k),
            u₀.drop t.val ++ v = pref ++ (u₀.drop (n - m.toNat) ++ w) := by
          intro hmpos
          rcases hsuf hmpos with ⟨pref, hp⟩
          exact ⟨u₀.drop t.val ++ pref, by rw [hp, List.append_assoc]⟩
        simpa [reconstruct] using ih (h + (n - t.val : ℤ)) m (u₀.drop t.val ++ v)
          (by omega) hmn hv'len hsuf' hrun
      | inr j =>
        cases v with
        | nil => simp [stepAction] at hstep
        | cons a vrest =>
          simp only [stepAction] at hstep
          split_ifs at hstep with haj
          · simp only [Option.some.injEq] at hstep
            subst hstep haj
            have hv'len : (vrest.length : ℤ) = (h - 1) + (w.length : ℤ) := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hvlen
              omega
            simp only [reconstruct]
            by_cases hdrop : h - 1 < m ∧ 0 < m
            · -- Running minimum drops from m to m - 1; head letter `a` MUST equal `u₀[n - m]`!
              rw [if_pos hdrop, if_pos hdrop.2]
              have hhm : h = m := by omega
              rcases hsuf hdrop.2 with ⟨pref, hp⟩
              have hdrop_len : (u₀.drop (n - m.toNat)).length = m.toNat := by
                rw [List.length_drop, hu₀]; omega
              have hpref_len : pref.length = 0 := by
                have hlen_p := congr_arg List.length hp
                simp only [List.length_cons, List.length_append, hdrop_len] at hlen_p
                omega
              have hpref_nil : pref = [] := List.eq_nil_of_length_eq_zero hpref_len
              rw [hpref_nil, List.nil_append] at hp
              have hidx_lt : n - m.toNat < u₀.length := by omega
              have hdrop_cons : u₀.drop (n - m.toNat) =
                  u₀[n - m.toNat]'hidx_lt :: u₀.drop (n - m.toNat + 1) :=
                List.drop_eq_getElem_cons hidx_lt
              rw [hdrop_cons, List.cons_append] at hp
              have ha_eq : a = u₀[n - m.toNat]'hidx_lt := (List.cons.inj hp).1
              have hvrest_eq : vrest = u₀.drop (n - m.toNat + 1) ++ w := (List.cons.inj hp).2
              have hih := ih (h - 1) (h - 1) vrest le_rfl (by omega) hv'len
                (by
                  intro hm'pos
                  refine ⟨[], ?_⟩
                  have hidx_eq : n - (h - 1).toNat = n - m.toNat + 1 := by omega
                  rw [List.nil_append, hidx_eq, hvrest_eq])
                hrun
              rw [hih, hdrop_cons, ha_eq]
              by_cases hm1 : 0 < h - 1
              · rw [if_pos hm1]
                have hidx_eq : n - (h - 1).toNat = n - m.toNat + 1 := by omega
                rw [hidx_eq]
              · rw [if_neg hm1]
                have hge : u₀.length ≤ n - m.toNat + 1 := by omega
                rw [List.drop_eq_nil_of_le hge]
            · -- Running minimum does not drop while positive
              rw [if_neg hdrop]
              by_cases hmpos : 0 < m
              · have hmh' : m ≤ h - 1 := by omega
                have hmin : min m (h - 1) = m := min_eq_left hmh'
                rw [hmin, if_pos hmpos]
                have hsuf' : 0 < m → ∃ pref : List (Fin k),
                    vrest = pref ++ (u₀.drop (n - m.toNat) ++ w) := by
                  intro _
                  rcases hsuf hmpos with ⟨pref, hp⟩
                  cases pref with
                  | nil =>
                    have hdrop_len : (u₀.drop (n - m.toNat)).length = m.toNat := by
                      rw [List.length_drop, hu₀]; omega
                    have hlen_p := congr_arg List.length hp
                    simp only [List.nil_append, List.length_cons, List.length_append, hdrop_len] at hlen_p
                    omega
                  | cons b pref' =>
                    rw [List.cons_append] at hp
                    exact ⟨pref', (List.cons.inj hp).2⟩
                simpa [if_pos hmpos] using ih (h - 1) m vrest hmh' hmn hv'len hsuf' hrun
              · have hmin_npos : ¬ (0 < min m (h - 1)) := by omega
                rw [if_neg hmpos]
                have hih := ih (h - 1) (min m (h - 1)) vrest (min_le_right _ _) (by omega) hv'len
                  (fun h => absurd h hmin_npos) hrun
                rw [if_neg hmin_npos] at hih
                exact hih

/-- Every monomial `p` that maps `u₀ ++ w` to `[]` uniquely determines `u₀` via `reconstruct`. -/
private lemma reconstruct_eq_of_wordAction_eq_nil {k n : ℕ} (hn : 1 ≤ n)
    (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    (p : FreeMonoid (ExpVar k n)) (w : List (Fin k))
    (hact : wordAction u₀ p.toList (u₀ ++ w) = some []) :
    reconstruct n p.toList.reverse n n = u₀ := by
  rw [wordAction_eq_runAction_reverse] at hact
  have hspec := reconstruct_spec u₀ hu₀ w p.toList.reverse n n (u₀ ++ w)
    le_rfl le_rfl (by simp [hu₀]) (fun _ => ⟨[], by simp⟩) hact
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  rw [if_pos hn_pos] at hspec
  simpa using hspec

/-! #### The representation `Θ_{u₀} : FreeAssocRing R (ExpVar k n) →+* (W →+ W)` -/

/-- Free left `R`-module `W := ⨁_{w ∈ Σ^*} R · w`. -/
private abbrev WordMod (R : Type u) [Zero R] (k : ℕ) := FreeMonoid (Fin k) →₀ R

/-- Left multiplication by `c ∈ R` on `W`. -/
private noncomputable def leftMulHom (R : Type u) [Ring R] (k : ℕ) :
    R →+* AddMonoid.End (WordMod R k) where
  toFun c := Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c)
  map_one' := by
    ext v w
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (1 : R)) v) w = v w
    simp
  map_mul' c₁ c₂ := by
    ext v w
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (c₁ * c₂)) v) w =
      (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c₁)
        (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c₂) v)) w
    simp [mul_assoc]
  map_zero' := by
    ext v w
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (0 : R)) v) w = 0
    simp
  map_add' c₁ c₂ := by
    ext v w
    change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (c₁ + c₂)) v) w =
      (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c₁) v) w +
      (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c₂) v) w
    simp [add_mul]

/-- Action of a single generator `v ∈ ExpVar k n` on `W` for target `u₀`. -/
private noncomputable def genEnd (R : Type u) [Ring R] {k n : ℕ} (u₀ : List (Fin k))
    (v : ExpVar k n) : AddMonoid.End (WordMod R k) :=
  Finsupp.liftAddHom (fun w : FreeMonoid (Fin k) =>
    match stepAction u₀ v w.toList with
    | none => 0
    | some w' => Finsupp.singleAddHom (FreeMonoid.ofList w'))

private lemma end_finset_sum_apply {M : Type*} [AddCommMonoid M] {ι : Type*}
    (s : Finset ι) (f : ι → AddMonoid.End M) (v : M) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congr_arg (f a v + ·) ih

private lemma end_list_sum_apply {M : Type*} [AddCommMonoid M]
    (l : List (AddMonoid.End M)) (v : M) :
    l.sum v = (l.map (fun e => e v)).sum := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.sum_cons, List.map_cons]
    exact congr_arg (e v + ·) ih

private lemma genEnd_single {k n : ℕ} (u₀ : List (Fin k)) (v : ExpVar k n)
    (w : FreeMonoid (Fin k)) (r : R) :
    genEnd R u₀ v (Finsupp.single w r) =
      match stepAction u₀ v w.toList with
      | none => 0
      | some w' => Finsupp.single (FreeMonoid.ofList w') r := by
  change (Finsupp.liftAddHom (fun w : FreeMonoid (Fin k) =>
    match stepAction u₀ v w.toList with
    | none => (0 : R →+ WordMod R k)
    | some w' => Finsupp.singleAddHom (FreeMonoid.ofList w')) : WordMod R k →+ WordMod R k)
      (Finsupp.single w r) = _
  rw [Finsupp.liftAddHom_apply_single]
  cases stepAction u₀ v w.toList with
  | none => rfl
  | some w' => rfl

private lemma leftMulHom_single (k : ℕ) (c : R) (w : FreeMonoid (Fin k)) (r : R) :
    leftMulHom R k c (Finsupp.single w r) = Finsupp.single w (c * r) := by
  change Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft c) (Finsupp.single w r) = _
  rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  rfl

private lemma commute_leftMul_genEnd {k n : ℕ} (u₀ : List (Fin k)) (c : R) (v : ExpVar k n) :
    Commute (leftMulHom R k c) (genEnd R u₀ v) := by
  change (leftMulHom R k c).comp (genEnd R u₀ v) = (genEnd R u₀ v).comp (leftMulHom R k c)
  apply Finsupp.addHom_ext'
  intro w
  apply AddMonoidHom.ext
  intro r
  change leftMulHom R k c (genEnd R u₀ v (Finsupp.single w r)) =
    genEnd R u₀ v (leftMulHom R k c (Finsupp.single w r))
  rw [genEnd_single, leftMulHom_single, genEnd_single]
  cases h : stepAction u₀ v w.toList with
  | none => simp
  | some w' => exact leftMulHom_single k c (FreeMonoid.ofList w') r

/-- The ring homomorphism `Θ_{u₀} : R⟨ExpVar k n⟩ →+* End_ℤ(W)`. -/
private noncomputable def thetaHom (R : Type u) [Ring R] {k : ℕ} (n : ℕ) (u₀ : List (Fin k)) :
    FreeAssocRing R (ExpVar k n) →+* AddMonoid.End (WordMod R k) :=
  let g : FreeMonoid (ExpVar k n) →* AddMonoid.End (WordMod R k) :=
    FreeMonoid.lift (genEnd R u₀)
  MonoidAlgebra.liftNCRingHom (leftMulHom R k) g (fun c w => by
    induction w using FreeMonoid.inductionOn with
    | one => simp [Commute, SemiconjBy]
    | of x => simpa [g] using commute_leftMul_genEnd u₀ c x
    | mul x y ihx ihy =>
      rw [map_mul]
      exact Commute.mul_right ihx ihy)

private lemma thetaHom_single {k n : ℕ} (u₀ : List (Fin k))
    (p : FreeMonoid (ExpVar k n)) (c : R) (w : FreeMonoid (Fin k)) (r : R) :
    thetaHom R n u₀ (MonoidAlgebra.single p c) (Finsupp.single w r) =
      match wordAction u₀ p.toList w.toList with
      | none => 0
      | some w' => Finsupp.single (FreeMonoid.ofList w') (c * r) := by
  have h1 : thetaHom R n u₀ (MonoidAlgebra.single p c) =
      leftMulHom R k c * FreeMonoid.lift (genEnd R u₀) p := by
    simp [thetaHom, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]
  rw [h1]
  change leftMulHom R k c ((FreeMonoid.lift (genEnd R u₀) p) (Finsupp.single w r)) = _
  suffices hword : ∀ (q : FreeMonoid (ExpVar k n)) (w₀ : FreeMonoid (Fin k)) (r₀ : R),
      (FreeMonoid.lift (genEnd R u₀) q) (Finsupp.single w₀ r₀) =
        match wordAction u₀ q.toList w₀.toList with
        | none => 0
        | some w' => Finsupp.single (FreeMonoid.ofList w') r₀ by
    rw [hword p w r]
    cases wordAction u₀ p.toList w.toList with
    | none => simp
    | some w' => exact leftMulHom_single k c (FreeMonoid.ofList w') r
  intro q
  induction q using FreeMonoid.inductionOn with
  | one =>
    intro w₀ r₀
    simp [wordAction]
  | of x =>
    intro w₀ r₀
    simp only [FreeMonoid.lift_eval_of, FreeMonoid.toList_of, wordAction, Option.bind_some,
      genEnd_single]
  | mul x y ihx ihy =>
    intro w₀ r₀
    rw [map_mul]
    change (FreeMonoid.lift (genEnd R u₀) x) ((FreeMonoid.lift (genEnd R u₀) y) (Finsupp.single w₀ r₀)) = _
    rw [ihy w₀ r₀, FreeMonoid.toList_mul, wordAction_append]
    cases wordAction u₀ y.toList w₀.toList with
    | none => simp
    | some mid =>
      simp only [Option.bind_some]
      exact ihx (FreeMonoid.ofList mid) r₀

private lemma thetaHom_apply_finsupp {k n : ℕ} (u₀ : List (Fin k))
    (P : FreeAssocRing R (ExpVar k n)) (v : WordMod R k) :
    thetaHom R n u₀ P v =
      P.coeff.sum (fun p c => thetaHom R n u₀ (MonoidAlgebra.single p c) v) := by
  have hP : P = P.coeff.sum (fun p c => MonoidAlgebra.single p c) := by
    ext w
    rw [MonoidAlgebra.coeff_finsuppSum]
    simp [Finsupp.sum_apply, ncCoeff_single]
  conv_lhs => rw [hP]
  rw [Finsupp.sum, map_sum, end_finset_sum_apply]
  rfl

private lemma thetaHom_kills_xn_sub_one {k n : ℕ} (u₀ : List (Fin k)) (hu₀ : u₀.length = n) :
    thetaHom R n u₀ (expX R k n (Fin.last n) - 1) = 0 := by
  apply Finsupp.addHom_ext'
  intro w
  apply AddMonoidHom.ext
  intro r
  change (thetaHom R n u₀ (expX R k n (Fin.last n) - 1)) (Finsupp.single w r) = 0
  rw [map_sub, map_one]
  change thetaHom R n u₀ (expX R k n (Fin.last n)) (Finsupp.single w r) - Finsupp.single w r = 0
  unfold expX ncVar
  rw [thetaHom_single]
  simp [wordAction, stepAction, List.drop_eq_nil_of_le (le_of_eq hu₀)]

private lemma thetaHom_kills_stepAxiom {k n : ℕ} (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    (t : Fin n) :
    thetaHom R n u₀ (expStepAxiom R k n t) = 0 := by
  apply Finsupp.addHom_ext'
  intro w
  apply AddMonoidHom.ext
  intro r
  change (thetaHom R n u₀ (expStepAxiom R k n t)) (Finsupp.single w r) = 0
  unfold expStepAxiom
  rw [map_sub, map_sum]
  change thetaHom R n u₀ (expX R k n t.succ) (Finsupp.single w r) -
    (∑ j : Fin k, thetaHom R n u₀ (expA R k n j * expX R k n t.castSucc)) (Finsupp.single w r) = 0
  rw [end_finset_sum_apply]
  have hlt : t.val < u₀.length := by omega
  have hdrop : u₀.drop t.val = u₀[t.val]'hlt :: u₀.drop (t.val + 1) :=
    List.drop_eq_getElem_cons hlt
  have h1 : thetaHom R n u₀ (expX R k n t.succ) (Finsupp.single w r) =
      Finsupp.single (FreeMonoid.ofList (u₀.drop (t.val + 1) ++ w.toList)) r := by
    unfold expX ncVar
    rw [thetaHom_single]
    simp [wordAction, stepAction]
  have h2 : (∑ j : Fin k, thetaHom R n u₀ (expA R k n j * expX R k n t.castSucc)
      (Finsupp.single w r)) =
      Finsupp.single (FreeMonoid.ofList (u₀.drop (t.val + 1) ++ w.toList)) r := by
    rw [Finset.sum_eq_single (u₀[t.val]'hlt)]
    · unfold expA expX ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul, thetaHom_single]
      have htl : (FreeMonoid.of (Sum.inr (u₀[t.val]'hlt) : ExpVar k n) *
          FreeMonoid.of (Sum.inl t.castSucc : ExpVar k n)).toList =
          [Sum.inr (u₀[t.val]'hlt), Sum.inl t.castSucc] := by
        simp [FreeMonoid.toList_mul]
      rw [htl, wordAction, wordAction, wordAction, Option.bind_some, stepAction, Fin.val_castSucc,
        hdrop, List.cons_append, Option.bind_some, stepAction, if_pos rfl, one_mul]
    · intro j _ hne
      unfold expA expX ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul, thetaHom_single]
      have htl : (FreeMonoid.of (Sum.inr j : ExpVar k n) *
          FreeMonoid.of (Sum.inl t.castSucc : ExpVar k n)).toList =
          [Sum.inr j, Sum.inl t.castSucc] := by
        simp [FreeMonoid.toList_mul]
      rw [htl, wordAction, wordAction, wordAction, Option.bind_some, stepAction, Fin.val_castSucc,
        hdrop, List.cons_append, Option.bind_some, stepAction, if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, sub_self]

/-- Every term `(L, f, R')` of a two-sided NCNS refutation of `F_exp R k n` with `f ≠ x_0`
    is annihilated by `Θ_{u₀}`. -/
private lemma thetaHom_kills_non_x0 {k n : ℕ} (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    {f : FreeAssocRing R (ExpVar k n)} (hf : f ∈ F_exp R k n)
    (hne : f ≠ ncVar R (Sum.inl (0 : Fin (n + 1)))) :
    thetaHom R n u₀ f = 0 := by
  rcases hf with (rfl | rfl) | ⟨t, rfl⟩
  · exact absurd rfl hne
  · exact thetaHom_kills_xn_sub_one u₀ hu₀
  · exact thetaHom_kills_stepAxiom u₀ hu₀ t

private lemma thetaHom_apply_single_one_eq_zero_of_all_x0 {k n : ℕ}
    (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    (P : FreeAssocRing R (ExpVar k n))
    (hdeg : ncDeg P ≤ n)
    (hx0 : ∀ w ∈ ncSupport P, Sum.inl (0 : Fin (n + 1)) ∈ w.toList) :
    (thetaHom R n u₀ P (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R))) 1 = 0 := by
  rw [thetaHom_apply_finsupp, Finsupp.sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro w hw
  have hw_len : w.toList.length ≤ n := le_trans (Finset.le_sup (f := wordDeg) hw) hdeg
  have hw_has_x0 : Sum.inl (0 : Fin (n + 1)) ∈ w.toList := hx0 w hw
  rw [thetaHom_single, FreeMonoid.toList_one]
  have hne_nil := wordAction_ne_nil_of_mem_x0_length_le u₀ hu₀ w.toList hw_has_x0 hw_len
  cases hact : wordAction u₀ w.toList ([] : List (Fin k)) with
  | none => simp
  | some res =>
    have hres_ne : res ≠ [] := fun h => hne_nil (by rw [hact, h])
    have hof_ne : FreeMonoid.ofList res ≠ (1 : FreeMonoid (Fin k)) := by
      intro h
      have := congr_arg FreeMonoid.toList h
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_one] at this
      exact hres_ne this
    rw [Finsupp.single_apply, if_neg hof_ne]

private lemma mem_toList_x0_of_mem_ncSupport_mul {k n : ℕ}
    (L R' : FreeAssocRing R (ExpVar k n)) (w : FreeMonoid (ExpVar k n))
    (hw : w ∈ ncSupport (L * ncVar R (Sum.inl (0 : Fin (n + 1))) * R')) :
    Sum.inl (0 : Fin (n + 1)) ∈ w.toList := by
  rcases ncSupport_mul_mem hw with ⟨u₁, hu₁, u₂, _, rfl⟩
  rcases ncSupport_mul_mem hu₁ with ⟨v₁, _, v₂, hv₂, rfl⟩
  rw [mem_ncSupport_iff, ncVar, ncCoeff_single] at hv₂
  have hv2_eq : v₂ = FreeMonoid.of (Sum.inl (0 : Fin (n + 1))) := by
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hv₂
    exact hv₂ rfl
  subst hv2_eq
  simp [FreeMonoid.toList_mul]

private lemma list_sum_eval_one_eq_zero {k : ℕ} (l : List (WordMod R k))
    (hl : ∀ v ∈ l, v 1 = 0) : l.sum 1 = 0 := by
  induction l with
  | nil => simp
  | cons v rest ih =>
    simp [hl v (by simp), ih (fun u hu => hl u (by simp [hu]))]

private lemma static_deg_ge_n_succ_aux [Nontrivial R] (k n : ℕ)
    (u₀ : List (Fin k)) (hu₀ : u₀.length = n)
    (pf : NCNSTwoSidedRefutation (F_exp R k n))
    (hterm_deg : ∀ t ∈ pf.terms, ncDeg (t.1 * t.2.1 * t.2.2) ≤ n) :
    False := by
  have h1 : (thetaHom R n u₀ 1 (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R))) 1 = 1 := by
    simp
  have hsum : thetaHom R n u₀ 1 (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R)) =
      (pf.terms.map (fun t =>
        thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R)))).sum := by
    rw [← pf.sum_eq_one, map_list_sum, end_list_sum_apply]
    simp [List.map_map, Function.comp_def]
  have hall_zero : ∀ t ∈ pf.terms,
      (thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R))) 1 = 0 := by
    intro t ht
    by_cases hx0 : t.2.1 = ncVar R (Sum.inl (0 : Fin (n + 1)))
    · rw [hx0]
      apply thetaHom_apply_single_one_eq_zero_of_all_x0 u₀ hu₀
      · rw [← hx0]; exact hterm_deg t ht
      · exact mem_toList_x0_of_mem_ncSupport_mul t.1 t.2.2
    · have hkill := thetaHom_kills_non_x0 (R := R) u₀ hu₀ (pf.axioms_mem t ht) hx0
      simp [map_mul, hkill]
  have hzero : ((pf.terms.map (fun t =>
      thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R)))).sum) 1 = 0 := by
    apply list_sum_eval_one_eq_zero
    intro v hv
    rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
    exact hall_zero t ht
  rw [hsum, hzero] at h1
  exact zero_ne_one h1

/-- The collected-degree lower bound `n + 1 ≤ pf.deg` for every two-sided NCNS refutation of
    `F_exp R k n`, valid over arbitrary `[Ring R] [Nontrivial R]` (even with zero divisors). -/
private lemma static_deg_ge_n_succ [Nontrivial R] (k n : ℕ) (hk : 2 ≤ k) (_hn : 1 ≤ n)
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) :
    n + 1 ≤ pf.deg := by
  by_contra hlt
  have hle : pf.deg ≤ n := by omega
  rw [NCNSTwoSidedRefutation.deg, foldl_max_ge_iff] at hle
  exact static_deg_ge_n_succ_aux k n (List.replicate n ⟨0, by omega⟩) List.length_replicate pf hle

private lemma foldl_union_mem {α : Type*} (l : List (Finset α)) (init : Finset α) (a : α) :
    a ∈ l.foldl (· ∪ ·) init ↔ a ∈ init ∨ ∃ s ∈ l, a ∈ s := by
  induction l generalizing init with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

private lemma mem_x0LeftSupportUnion {k n : ℕ}
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) (p : FreeMonoid (ExpVar k n)) :
    p ∈ x0LeftSupportUnion pf ↔ ∃ t ∈ x0Terms pf, p ∈ ncSupport t.1 := by
  unfold x0LeftSupportUnion
  have h : ∀ (l : List (FreeAssocRing R (ExpVar k n) × FreeAssocRing R (ExpVar k n) ×
      FreeAssocRing R (ExpVar k n))) (init : Finset (FreeMonoid (ExpVar k n))),
      p ∈ l.foldl (fun s t => s ∪ ncSupport t.1) init ↔
        p ∈ init ∨ ∃ t ∈ l, p ∈ ncSupport t.1 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons t rest ih =>
      intro init
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      tauto
  simpa using h (x0Terms pf) ∅

private lemma card_x0LeftSupportUnion_le_sum {k n : ℕ}
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) :
    (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf := by
  unfold x0LeftSupportUnion x0LeftMonomialSum
  suffices ∀ (l : List (FreeAssocRing R (ExpVar k n) × FreeAssocRing R (ExpVar k n) ×
      FreeAssocRing R (ExpVar k n))) (init : Finset (FreeMonoid (ExpVar k n))),
      (l.foldl (fun s t => s ∪ ncSupport t.1) init).card ≤
        init.card + (l.map (fun t => ncMonomialCount t.1)).sum by
    simpa using this (x0Terms pf) ∅
  intro l
  induction l with
  | nil => intro init; simp
  | cons t rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (init ∪ ncSupport t.1)
    have h2 : (init ∪ ncSupport t.1).card ≤ init.card + ncMonomialCount t.1 :=
      Finset.card_union_le init (ncSupport t.1)
    omega

/-- The exponential lower bound `k^n ≤ |⋃_{r} supp(L_{0,r})|` over arbitrary `[Ring R] [Nontrivial R]`. -/
private lemma static_support_card_ge [Nontrivial R] (k n : ℕ) (hn : 1 ≤ n)
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) :
    k ^ n ≤ (x0LeftSupportUnion pf).card := by
  -- Every target word f : Fin n → Fin k is reconstructed from some p ∈ x0LeftSupportUnion pf
  have hsurj : ∀ f : Fin n → Fin k,
      ∃ p ∈ x0LeftSupportUnion pf, reconstruct n p.toList.reverse n n = List.ofFn f := by
    intro f
    let u₀ : List (Fin k) := List.ofFn f
    have hu₀ : u₀.length = n := List.length_ofFn
    -- Θ_{u₀}(1)(1_R · 1) has coeff 1 ≠ 0 at empty word 1
    have h1 : (thetaHom R n u₀ 1 (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R))) 1 = 1 := by
      simp
    have hsum : thetaHom R n u₀ 1 (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R)) =
        (pf.terms.map (fun t =>
          thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single 1 1))).sum := by
      rw [← pf.sum_eq_one, map_list_sum, end_list_sum_apply]
      simp [List.map_map, Function.comp_def]
    -- Therefore some term t ∈ pf.terms has nonzero empty-word coeff under Θ_{u₀}
    have hex_t : ∃ t ∈ pf.terms,
        (thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R))) 1 ≠ 0 := by
      by_contra h
      push Not at h
      have hzero : ((pf.terms.map (fun t =>
          thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single (1 : FreeMonoid (Fin k)) (1 : R)))).sum) 1 = 0 := by
        have : ∀ (l : List (WordMod R k)), (∀ v ∈ l, v 1 = 0) → l.sum 1 = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons v rest ih =>
            simp [hl v (by simp), ih (fun u hu => hl u (by simp [hu]))]
        apply this
        intro v hv
        rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
        exact h t ht
      rw [hsum, hzero] at h1
      exact zero_ne_one h1
    rcases hex_t with ⟨t, ht, ht_ne⟩
    have hx0 : t.2.1 = ncVar R (Sum.inl (0 : Fin (n + 1))) := by
      by_contra hne
      have hkill := thetaHom_kills_non_x0 (R := R) u₀ hu₀ (pf.axioms_mem t ht) hne
      simp [map_mul, hkill] at ht_ne
    have ht_in_x0 : t ∈ x0Terms pf := by
      simp [x0Terms, ht, hx0]
    -- Expand Θ_{u₀}(t.1) applied to v := Θ_{u₀}(x_0) (Θ_{u₀}(t.2.2)(1_R · 1))
    let v_right : WordMod R k := thetaHom R n u₀ t.2.2 (Finsupp.single 1 1)
    let v_mid : WordMod R k := thetaHom R n u₀ (ncVar R (Sum.inl (0 : Fin (n + 1)))) v_right
    have hcomp : thetaHom R n u₀ (t.1 * t.2.1 * t.2.2) (Finsupp.single 1 1) =
        thetaHom R n u₀ t.1 v_mid := by
      simp [v_mid, v_right, hx0, map_mul]
    rw [hcomp, thetaHom_apply_finsupp, Finsupp.sum, Finsupp.finset_sum_apply] at ht_ne
    -- Some p ∈ ncSupport t.1 contributes nonzero coeff at 1
    have hex_p : ∃ p ∈ ncSupport t.1,
        (thetaHom R n u₀ (MonoidAlgebra.single p (t.1.coeff p)) v_mid) 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact ht_ne (Finset.sum_eq_zero h)
    rcases hex_p with ⟨p, hp, hp_ne⟩
    -- Expand v_right as a sum of singletons; every term of v_mid is a multiple of u₀ ++ w
    have hv_right_sum : v_right = v_right.sum (fun w r => Finsupp.single w r) :=
      (Finsupp.sum_single v_right).symm
    have hv_mid_eq : v_mid = v_right.sum (fun w r =>
        Finsupp.single (FreeMonoid.ofList (u₀ ++ w.toList)) r) := by
      dsimp only [v_mid]
      conv_lhs => rw [hv_right_sum]
      rw [Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro w _
      unfold ncVar
      rw [thetaHom_single]
      simp [wordAction, stepAction]
    rw [hv_mid_eq, Finsupp.sum, map_sum, Finsupp.finset_sum_apply] at hp_ne
    -- Some w ∈ v_right.support yields nonzero coeff at 1
    have hex_w : ∃ w ∈ v_right.support,
        (thetaHom R n u₀ (MonoidAlgebra.single p (t.1.coeff p))
          (Finsupp.single (FreeMonoid.ofList (u₀ ++ w.toList)) (v_right w))) 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hp_ne (Finset.sum_eq_zero h)
    rcases hex_w with ⟨w, _, hw_ne⟩
    rw [thetaHom_single] at hw_ne
    simp only [FreeMonoid.toList_ofList] at hw_ne
    have hact : wordAction u₀ p.toList (u₀ ++ w.toList) = some [] := by
      cases hres : wordAction u₀ p.toList (u₀ ++ w.toList) with
      | none =>
        rw [hres] at hw_ne
        simp at hw_ne
      | some res =>
        rw [hres] at hw_ne
        by_contra hne_nil
        have hres_ne : res ≠ [] := fun h => hne_nil (by simp [h])
        have hof_ne : FreeMonoid.ofList res ≠ (1 : FreeMonoid (Fin k)) := by
          intro h
          have := congr_arg FreeMonoid.toList h
          exact hres_ne this
        simp [Finsupp.single_apply, hof_ne] at hw_ne
    refine ⟨p, (mem_x0LeftSupportUnion pf p).mpr ⟨t, ht_in_x0, hp⟩, ?_⟩
    exact reconstruct_eq_of_wordAction_eq_nil hn u₀ hu₀ p w.toList hact
  -- Count via surjection x0LeftSupportUnion pf → {List.ofFn f | f : Fin n → Fin k}
  have hcard_fn : (Finset.univ : Finset (Fin n → Fin k)).card = k ^ n := by
    simp [Fintype.card_fun]
  rw [← hcard_fn]
  have hcard_img : (Finset.univ.image (fun f : Fin n → Fin k => List.ofFn f)).card =
      (Finset.univ : Finset (Fin n → Fin k)).card := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
  rw [← hcard_img]
  have hsub : Finset.univ.image (fun f : Fin n → Fin k => List.ofFn f) ⊆
      (x0LeftSupportUnion pf).image (fun p => reconstruct n p.toList.reverse n n) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨f, _, rfl⟩
    rcases hsurj f with ⟨p, hp, hrec⟩
    exact Finset.mem_image.mpr ⟨p, hp, hrec⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-! #### Explicit tight static witness `pf₀` attaining `deg = n + 1` and `x0LeftMonomialSum = k^n` -/

private noncomputable def sumA (R : Type u) [Ring R] (k n : ℕ) :
    FreeAssocRing R (ExpVar k n) :=
  ∑ j : Fin k, expA R k n j

private lemma sumA_pow_eq (k n : ℕ) :
    ∀ m : ℕ, (sumA R k n) ^ m =
      ∑ f : Fin m → Fin k,
        MonoidAlgebra.single (FreeMonoid.ofList ((List.ofFn f).map Sum.inr)) (1 : R) := by
  intro m
  induction m with
  | zero =>
    simp [pow_zero, MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, sumA, Finset.sum_mul]
    -- Direct bijection (Fin m → Fin k) × Fin k ≃ (Fin (m + 1) → Fin k) via Fin.snoc
    have hstep : ∑ f : Fin m → Fin k,
        (MonoidAlgebra.single (FreeMonoid.ofList ((List.ofFn f).map Sum.inr)) (1 : R) *
          ∑ j : Fin k, expA R k n j) =
        ∑ p : (Fin m → Fin k) × Fin k,
          MonoidAlgebra.single
            (FreeMonoid.ofList ((List.ofFn p.1 ++ [p.2]).map Sum.inr)) (1 : R) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold expA ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      apply FreeMonoid.toList.injective
      simp [FreeMonoid.toList_mul]
    rw [hstep]
    let e : (Fin m → Fin k) × Fin k ≃ (Fin (m + 1) → Fin k) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun g => (Fin.init g, g (Fin.last m))
        left_inv := fun p => by
          ext i
          · simp [Fin.init, Fin.snoc]
          · simp
        right_inv := fun g => Fin.snoc_init_self g }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    apply FreeMonoid.toList.injective
    simp only [e, Equiv.coe_fn_mk, FreeMonoid.toList_ofList]
    have hsnoc : List.ofFn (Fin.snoc p.1 p.2) = List.ofFn p.1 ++ [p.2] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn]
        by_cases hlt : i < m
        · rw [List.getElem_append_left (by simp [hlt])]
          simp only [List.getElem_ofFn]
          have : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨i, hlt⟩ : Fin m).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        · have hi_eq : i = m := by simp at hi1; omega
          subst i
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
          have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
          rw [this, Fin.snoc_last]
    rw [hsnoc]

private lemma ncMonomialCount_sumA_pow [Nontrivial R] (k n m : ℕ) :
    ncMonomialCount ((sumA R k n) ^ m) = k ^ m := by
  let emb : (Fin m → Fin k) ↪ FreeMonoid (ExpVar k n) :=
    ⟨fun f => FreeMonoid.ofList ((List.ofFn f).map Sum.inr), by
      intro f₁ f₂ h
      have hl := congr_arg FreeMonoid.toList h
      simp only [FreeMonoid.toList_ofList] at hl
      have hof : List.ofFn f₁ = List.ofFn f₂ :=
        List.map_injective_iff.mpr Sum.inr_injective hl
      exact List.ofFn_injective hof⟩
  have hsupp : ncSupport ((sumA R k n) ^ m) = Finset.univ.map emb := by
    ext w
    rw [mem_ncSupport_iff, sumA_pow_eq, ncCoeff_sum]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      have hzero : (∑ f : Fin m → Fin k,
          (MonoidAlgebra.single (FreeMonoid.ofList ((List.ofFn f).map Sum.inr)) (1 : R)).coeff w) = 0 := by
        apply Finset.sum_eq_zero
        intro f _
        have hne_f : FreeMonoid.ofList ((List.ofFn f).map Sum.inr) ≠ w := hnot f
        rw [ncCoeff_single, if_neg hne_f]
      exact hne hzero
    · rintro ⟨f, hw⟩
      rw [← hw]
      change (∑ x : Fin m → Fin k,
        (MonoidAlgebra.single (FreeMonoid.ofList ((List.ofFn x).map Sum.inr)) (1 : R)).coeff
          (FreeMonoid.ofList ((List.ofFn f).map Sum.inr))) ≠ 0
      rw [Finset.sum_eq_single f]
      · simp [ncCoeff_single]
      · intro g _ hne
        have hne_w : FreeMonoid.ofList ((List.ofFn g).map Sum.inr) ≠
            FreeMonoid.ofList ((List.ofFn f).map Sum.inr) := fun h => hne (emb.injective h)
        rw [ncCoeff_single, if_neg hne_w]
      · intro h; exact absurd (Finset.mem_univ f) h
  unfold ncMonomialCount
  rw [hsupp, Finset.card_map]
  simp [Fintype.card_fun]

private lemma telescoping_identity (k n : ℕ) :
    (-1 : FreeAssocRing R (ExpVar k n)) * (expX R k n (Fin.last n) - 1) * 1 +
    (∑ t : Fin n, (sumA R k n) ^ (n - 1 - t.val) * expStepAxiom R k n t * 1) +
    (sumA R k n) ^ n * expX R k n 0 * 1 = 1 := by
  have htele : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ t ∈ (Finset.univ : Finset (Fin n)).filter (fun t => t.val < m),
        (sumA R k n) ^ (n - 1 - t.val) * expStepAxiom R k n t =
      (sumA R k n) ^ (n - m) * expX R k n ⟨m, Nat.lt_succ_of_le hm⟩ -
        (sumA R k n) ^ n * expX R k n 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ihm =>
      intro hm
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun t => t.val < m + 1) =
          insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin n)).filter (fun t => t.val < m)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), ihm (Nat.le_of_succ_le hm)]
      have hstep : (sumA R k n) ^ (n - 1 - m) * expStepAxiom R k n ⟨m, hm⟩ =
          (sumA R k n) ^ (n - (m + 1)) * expX R k n ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
          (sumA R k n) ^ (n - m) * expX R k n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := by
        have hax : expStepAxiom R k n ⟨m, hm⟩ =
            expX R k n ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
            sumA R k n * expX R k n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := by
          unfold expStepAxiom sumA
          rw [Finset.sum_mul]
          rfl
        rw [hax, mul_sub]
        have he1 : n - 1 - m = n - (m + 1) := by omega
        have he2 : n - m = (n - (m + 1)) + 1 := by omega
        rw [he1, ← mul_assoc, ← pow_succ, ← he2]
      rw [hstep]
      abel
  have hfull := htele n le_rfl
  have hfilt_all : (Finset.univ : Finset (Fin n)).filter (fun t => t.val < n) = Finset.univ := by
    ext t; simp
  rw [hfilt_all, Nat.sub_self, pow_zero, one_mul] at hfull
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast] at hfull
  simp only [mul_one]
  rw [hfull, neg_mul, one_mul, neg_sub]
  abel

private noncomputable def tightStaticWitness (R : Type u) [Ring R] (k n : ℕ) :
    NCNSTwoSidedRefutation (F_exp R k n) where
  terms :=
    ((-1 : FreeAssocRing R (ExpVar k n)), expX R k n (Fin.last n) - 1, 1) ::
    ((List.finRange n).map (fun t =>
      ((sumA R k n) ^ (n - 1 - t.val), expStepAxiom R k n t, 1))) ++
    [((sumA R k n) ^ n, expX R k n 0, 1)]
  axioms_mem := by
    intro term hmem
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | ⟨t, rfl⟩ | rfl
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl (Or.inl rfl)
  sum_eq_one := by
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
      List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, Function.comp_def]
    have hfin : ((List.finRange n).map (fun t =>
        (sumA R k n) ^ (n - 1 - t.val) * expStepAxiom R k n t * 1)).sum =
        ∑ t : Fin n, (sumA R k n) ^ (n - 1 - t.val) * expStepAxiom R k n t * 1 := by
      rw [← Fin.sum_univ_def]
    rw [hfin, ← add_assoc]
    exact telescoping_identity k n

private lemma tightStaticWitness_deg_le (k n : ℕ) :
    (tightStaticWitness R k n).deg ≤ n + 1 := by
  rw [NCNSTwoSidedRefutation.deg, foldl_max_ge_iff]
  intro term hmem
  simp only [tightStaticWitness, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hmem
  have hsumA_deg : ncDeg (sumA R k n) ≤ 1 := by
    apply ncDeg_sum_le
    intro j _
    exact ncDeg_ncVar_le _
  rcases hmem with rfl | ⟨t, rfl⟩ | rfl
  · simp only [mul_one, neg_mul, one_mul, ncDeg_neg]
    exact le_trans (ncDeg_sub_le _ _) (max_le (le_trans (ncDeg_ncVar_le _) (by omega))
      (le_trans ncDeg_one_le (by omega)))
  · simp only [mul_one]
    have h1 : ncDeg ((sumA R k n) ^ (n - 1 - t.val)) ≤ n - 1 - t.val := by
      simpa using le_trans (ncDeg_pow_le (sumA R k n) (n - 1 - t.val))
        (Nat.mul_le_mul_left _ hsumA_deg)
    have h2 : ncDeg (expStepAxiom R k n t) ≤ 2 := by
      apply le_trans (ncDeg_sub_le _ _)
      apply max_le (le_trans (ncDeg_ncVar_le _) (by omega))
      apply ncDeg_sum_le
      intro j _
      exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
    exact le_trans (ncDeg_mul_le _ _) (by omega)
  · simp only [mul_one]
    have h1 : ncDeg ((sumA R k n) ^ n) ≤ n := by
      simpa using le_trans (ncDeg_pow_le (sumA R k n) n) (Nat.mul_le_mul_left _ hsumA_deg)
    exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add h1 (ncDeg_ncVar_le _))

private lemma tightStaticWitness_x0LeftMonomialSum [Nontrivial R] (k n : ℕ) (hn : 1 ≤ n) :
    x0LeftMonomialSum (tightStaticWitness R k n) = k ^ n := by
  have hne_xn : expX R k n (Fin.last n) - 1 ≠ ncVar R (Sum.inl (0 : Fin (n + 1))) := by
    intro h
    have hc := congr_arg (fun p : FreeAssocRing R (ExpVar k n) => p.coeff 1) h
    have h1 : (expX R k n (Fin.last n)).coeff 1 = 0 := by
      unfold expX ncVar
      rw [MonoidAlgebra.coeff_single_apply]
      have hne : FreeMonoid.of (Sum.inl (Fin.last n) : ExpVar k n) ≠ 1 := by
        intro he
        have := congr_arg wordDeg he
        simp [wordDeg_of, wordDeg_one] at this
      simp [hne]
    have h0 : (ncVar R (Sum.inl (0 : Fin (n + 1))) : FreeAssocRing R (ExpVar k n)).coeff 1 = 0 := by
      unfold ncVar
      rw [MonoidAlgebra.coeff_single_apply]
      have hne : FreeMonoid.of (Sum.inl (0 : Fin (n + 1)) : ExpVar k n) ≠ 1 := by
        intro he
        have := congr_arg wordDeg he
        simp [wordDeg_of, wordDeg_one] at this
      simp [hne]
    simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_one_one, h1, h0] at hc
  have hne_step : ∀ t : Fin n,
      expStepAxiom R k n t ≠ ncVar R (Sum.inl (0 : Fin (n + 1))) := by
    intro t h
    have hc := congr_arg (fun p : FreeAssocRing R (ExpVar k n) =>
      p.coeff (FreeMonoid.of (Sum.inl t.succ))) h
    have hl : (expStepAxiom R k n t).coeff (FreeMonoid.of (Sum.inl t.succ)) = 1 := by
      unfold expStepAxiom expX expA ncVar
      rw [ncCoeff_sub, ncCoeff_sum, ncCoeff_single, if_pos rfl]
      have hsum0 : (∑ j : Fin k,
          (MonoidAlgebra.single (FreeMonoid.of (Sum.inr j)) (1 : R) *
           MonoidAlgebra.single (FreeMonoid.of (Sum.inl t.castSucc)) (1 : R)).coeff
            (FreeMonoid.of (Sum.inl t.succ))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [MonoidAlgebra.single_mul_single, one_mul, ncCoeff_single]
        have hne : FreeMonoid.of (Sum.inr j : ExpVar k n) *
            FreeMonoid.of (Sum.inl t.castSucc : ExpVar k n) ≠
            FreeMonoid.of (Sum.inl t.succ : ExpVar k n) := by
          intro he
          have := congr_arg wordDeg he
          simp [wordDeg_mul, wordDeg_of] at this
        simp [hne]
      rw [hsum0, sub_zero]
    have hr : (ncVar R (Sum.inl (0 : Fin (n + 1))) : FreeAssocRing R (ExpVar k n)).coeff
        (FreeMonoid.of (Sum.inl t.succ)) = 0 := by
      unfold ncVar
      rw [MonoidAlgebra.coeff_single_apply]
      have hne : FreeMonoid.of (Sum.inl (0 : Fin (n + 1)) : ExpVar k n) ≠
          FreeMonoid.of (Sum.inl t.succ : ExpVar k n) := by
        intro he
        have := congr_arg FreeMonoid.toList he
        simp [Fin.ext_iff] at this
      simp [hne]
    rw [hl, hr] at hc
    exact one_ne_zero hc
  have hx0_filter : x0Terms (tightStaticWitness R k n) = [((sumA R k n) ^ n, expX R k n 0, 1)] := by
    unfold x0Terms tightStaticWitness
    simp only [List.cons_append, List.filter_cons, List.filter_append, decide_eq_true_eq,
      hne_xn, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmid : ((List.finRange n).map (fun t =>
        ((sumA R k n) ^ (n - 1 - t.val), expStepAxiom R k n t, (1 : FreeAssocRing R (ExpVar k n))))).filter
        (fun t => decide (t.2.1 = ncVar R (Sum.inl (0 : Fin (n + 1))))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro term hmem
      rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
      simp [hne_step t]
    rw [hmid]
    simp [expX]
  unfold x0LeftMonomialSum
  rw [hx0_filter]
  simp [ncMonomialCount_sumA_pow]

theorem thm_1_1_3_static_lower_proved (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ pf : NCNSTwoSidedRefutation (F_exp R k n),
      n + 1 ≤ pf.deg ∧
      k ^ n ≤ (x0LeftSupportUnion pf).card ∧
      (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf) ∧
    (∃ pf₀ : NCNSTwoSidedRefutation (F_exp R k n),
      pf₀.deg = n + 1 ∧ x0LeftMonomialSum pf₀ = k ^ n) ∧
    ncnsTwoSidedDeg (F_exp R k n) = (n + 1 : ℕ) := by
  have hall : ∀ pf : NCNSTwoSidedRefutation (F_exp R k n),
      n + 1 ≤ pf.deg ∧
      k ^ n ≤ (x0LeftSupportUnion pf).card ∧
      (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf := fun pf =>
    ⟨static_deg_ge_n_succ k n hk hn pf,
     static_support_card_ge k n hn pf,
     card_x0LeftSupportUnion_le_sum pf⟩
  let pf₀ := tightStaticWitness R k n
  have hdeg₀ : pf₀.deg = n + 1 :=
    le_antisymm (tightStaticWitness_deg_le k n) (static_deg_ge_n_succ k n hk hn pf₀)
  have hmon₀ : x0LeftMonomialSum pf₀ = k ^ n :=
    tightStaticWitness_x0LeftMonomialSum k n hn
  have hinf : ncnsTwoSidedDeg (F_exp R k n) = (n + 1 : ℕ) := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun d _ => bot_le⟩ ⟨pf₀, by simp [hdeg₀]⟩
    · apply le_csInf
      · exact ⟨(n + 1 : ℕ), ⟨pf₀, by simp [hdeg₀]⟩⟩
      · rintro d ⟨pf, hpf⟩
        exact le_trans (WithTop.coe_le_coe.mpr (static_deg_ge_n_succ k n hk hn pf)) hpf
  exact ⟨hall, ⟨pf₀, hdeg₀, hmon₀⟩, hinf⟩

end StaticLower

end ProofComplexity.Proofs.NonComm.Parts23
