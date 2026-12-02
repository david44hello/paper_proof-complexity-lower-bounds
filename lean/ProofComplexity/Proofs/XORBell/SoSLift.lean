/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.XORBell
public import ProofComplexity.Proofs.XORBell.BasicIdentities
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Soundness and `SoS_2 → NCSoS_2` Lift (`XORBell/SoSLift.lean`)

Proves:
1. `HasNCSoS` soundness (`betaQ H ≤ γ` and `γ < betaQ H → dNCSoS H γ = ⊤`).
2. `HasCSoS` soundness (`betaC H ≤ γ` and `γ < betaC H → dCSoS H γ = ⊤`).
3. `lem_5_1_1_sos2_to_ncsos2_proved`:
   `(HasCSoS H γ 1 → HasNCSoS H γ 1) ∧ (γ < betaQ H → 4 ≤ dCSoS H γ)`.
-/

open scoped Classical Matrix

namespace ProofComplexity.Proofs.XORBell

open ProofComplexity.NonComm
open ProofComplexity.XORBell

/-! ### 1. Basic Helpers for `InTwoSidedIdeal` and `bellStar` -/

lemma inTwoSidedIdeal_zero {R X : Type*} [Ring R] (S : Set (FreeAssocRing R X)) :
    InTwoSidedIdeal S 0 :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, by simp⟩

lemma inTwoSidedIdeal_add {R X : Type*} [Ring R] {S : Set (FreeAssocRing R X)}
    {p q : FreeAssocRing R X} (hp : InTwoSidedIdeal S p) (hq : InTwoSidedIdeal S q) :
    InTwoSidedIdeal S (p + q) := by
  rcases hp with ⟨ts1, hts1, rfl⟩
  rcases hq with ⟨ts2, hts2, rfl⟩
  refine ⟨ts1 ++ ts2, ?_, by simp⟩
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hts1 t h
  · exact hts2 t h

lemma inTwoSidedIdeal_neg {R X : Type*} [Ring R] {S : Set (FreeAssocRing R X)}
    {p : FreeAssocRing R X} (hp : InTwoSidedIdeal S p) :
    InTwoSidedIdeal S (-p) := by
  rcases hp with ⟨ts, hts, rfl⟩
  refine ⟨ts.map (fun t => (-t.1, t.2.1, t.2.2)), ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    exact hts u hu
  · clear hts
    induction ts with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, neg_add, ih, neg_mul]

lemma inTwoSidedIdeal_sub {R X : Type*} [Ring R] {S : Set (FreeAssocRing R X)}
    {p q : FreeAssocRing R X} (hp : InTwoSidedIdeal S p) (hq : InTwoSidedIdeal S q) :
    InTwoSidedIdeal S (p - q) := by
  rw [sub_eq_add_neg]
  exact inTwoSidedIdeal_add hp (inTwoSidedIdeal_neg hq)

lemma inTwoSidedIdeal_smul_gen {X : Type*} {S : Set (FreeAssocRing ℝ X)}
    {g : FreeAssocRing ℝ X} (hg : g ∈ S) (c : ℝ) :
    InTwoSidedIdeal S (c • g) := by
  refine ⟨[(c • (1 : FreeAssocRing ℝ X), g, 1)], ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact hg
  · simp

lemma inTwoSidedIdeal_sum {R X ι : Type*} [Ring R] {S : Set (FreeAssocRing R X)}
    (s : Finset ι) (f : ι → FreeAssocRing R X) (hf : ∀ i ∈ s, InTwoSidedIdeal S (f i)) :
    InTwoSidedIdeal S (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using inTwoSidedIdeal_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inTwoSidedIdeal_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma bellStar_add {V : Type*} (p q : BellAlg V) :
    bellStar (p + q) = bellStar p + bellStar q := by
  unfold bellStar
  have hpq : ncSupport (p + q) ⊆ ncSupport p ∪ ncSupport q := Finsupp.support_add
  have hp : ncSupport p ⊆ ncSupport p ∪ ncSupport q := Finset.subset_union_left
  have hq : ncSupport q ⊆ ncSupport p ∪ ncSupport q := Finset.subset_union_right
  have h1 : (ncSupport (p + q)).sum (fun w =>
      MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) ((p + q).coeff w)) =
      (ncSupport p ∪ ncSupport q).sum (fun w =>
        MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) ((p + q).coeff w)) := by
    refine Finset.sum_subset hpq fun w _ hw => ?_
    have h0 : (p + q).coeff w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [h0]; exact MonoidAlgebra.single_zero _
  have h2 : (ncSupport p).sum (fun w =>
      MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (p.coeff w)) =
      (ncSupport p ∪ ncSupport q).sum (fun w =>
        MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (p.coeff w)) := by
    refine Finset.sum_subset hp fun w _ hw => ?_
    have h0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [h0]; exact MonoidAlgebra.single_zero _
  have h3 : (ncSupport q).sum (fun w =>
      MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (q.coeff w)) =
      (ncSupport p ∪ ncSupport q).sum (fun w =>
        MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (q.coeff w)) := by
    refine Finset.sum_subset hq fun w _ hw => ?_
    have h0 : q.coeff w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [h0]; exact MonoidAlgebra.single_zero _
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : (p + q).coeff w = p.coeff w + q.coeff w := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hc]
  exact MonoidAlgebra.single_add _ _ _

lemma bellStar_zero {V : Type*} : bellStar (0 : BellAlg V) = 0 := by
  simp [bellStar, ncSupport]

lemma bellStar_sum {V ι : Type*} (s : Finset ι) (f : ι → BellAlg V) :
    bellStar (∑ i ∈ s, f i) = ∑ i ∈ s, bellStar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [bellStar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bellStar_add, ih]

lemma bellStar_single {V : Type*} (w : FreeMonoid (BellVar V)) (c : ℝ) :
    bellStar (MonoidAlgebra.single w c) =
      MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) c := by
  by_cases hc : c = 0
  · subst hc; simp [bellStar_zero]
  · unfold bellStar ncSupport
    have hsupp : (MonoidAlgebra.single w c : BellAlg V).coeff.support = {w} := by
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.support_single_ne_zero w hc
    rw [hsupp, Finset.sum_singleton]
    have hcoeff : (MonoidAlgebra.single w c : BellAlg V).coeff w = c := by
      simp [MonoidAlgebra.coeff_single]
    rw [hcoeff]

lemma bellStar_smul {V : Type*} (c : ℝ) (p : BellAlg V) :
    bellStar (c • p) = c • bellStar p := by
  unfold bellStar
  have hsub : ncSupport (c • p) ⊆ ncSupport p := Finsupp.support_smul
  rw [Finset.sum_subset hsub]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hc : (c • p).coeff w = c * p.coeff w := by
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hc]
    exact (MonoidAlgebra.smul_single c _ (p.coeff w)).symm
  · intro w _ hw
    have h0 : (c • p).coeff w = 0 := Finsupp.notMem_support_iff.mp hw
    rw [h0]; exact MonoidAlgebra.single_zero _

lemma bellStar_one {V : Type*} : bellStar (1 : BellAlg V) = 1 := by
  change bellStar (MonoidAlgebra.single (1 : FreeMonoid (BellVar V)) (1 : ℝ)) =
    MonoidAlgebra.single (1 : FreeMonoid (BellVar V)) (1 : ℝ)
  rw [bellStar_single]
  rfl

lemma bellStar_bellA {V : Type*} (u : V) : bellStar (bellA u) = bellA u := by
  unfold bellA ncVar
  rw [bellStar_single]
  rfl

lemma bellStar_bellB {V : Type*} (v : V) : bellStar (bellB v) = bellB v := by
  unfold bellB ncVar
  rw [bellStar_single]
  rfl

/-! ### 2. Quantum Strategy Evaluation & `HasNCSoS` Soundness -/

/-- Multiplicative homomorphism from `FreeMonoid (BellVar V)` into the matrix algebra of `S`. -/
noncomputable def evalWordMat {V : Type*} (S : QuantumStrategy V) :
    FreeMonoid (BellVar V) →* Matrix (Fin S.dim) (Fin S.dim) ℂ :=
  FreeMonoid.lift fun x => match x with
    | Sum.inl u => S.A u
    | Sum.inr v => S.B v

/-- Direct matrix evaluation of `BellAlg V` in a quantum strategy `S`. -/
noncomputable def evalStrat {V : Type*} (S : QuantumStrategy V) (p : BellAlg V) :
    Matrix (Fin S.dim) (Fin S.dim) ℂ :=
  (ncSupport p).sum fun w => ((p.coeff w : ℝ) : ℂ) • evalWordMat S w

lemma evalStrat_eq_sum_of_subset {V : Type*} (S : QuantumStrategy V) (p : BellAlg V)
    {s : Finset (FreeMonoid (BellVar V))} (hs : ncSupport p ⊆ s) :
    evalStrat S p = s.sum fun w => ((p.coeff w : ℝ) : ℂ) • evalWordMat S w := by
  unfold evalStrat
  refine Finset.sum_subset hs fun w _ hw => ?_
  have h0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hw
  simp [h0]

lemma evalStrat_zero {V : Type*} (S : QuantumStrategy V) :
    evalStrat S 0 = 0 := by
  simp [evalStrat, ncSupport]

lemma evalStrat_single {V : Type*} (S : QuantumStrategy V)
    (w : FreeMonoid (BellVar V)) (c : ℝ) :
    evalStrat S (MonoidAlgebra.single w c) = (c : ℂ) • evalWordMat S w := by
  by_cases hc : c = 0
  · subst hc; simp [evalStrat_zero]
  · unfold evalStrat ncSupport
    have hsupp : (MonoidAlgebra.single w c : BellAlg V).coeff.support = {w} := by
      rw [MonoidAlgebra.coeff_single]
      exact Finsupp.support_single_ne_zero w hc
    rw [hsupp, Finset.sum_singleton]
    have hcoeff : (MonoidAlgebra.single w c : BellAlg V).coeff w = c := by
      simp [MonoidAlgebra.coeff_single]
    rw [hcoeff]

lemma evalStrat_one {V : Type*} (S : QuantumStrategy V) :
    evalStrat S 1 = 1 := by
  change evalStrat S (MonoidAlgebra.single (1 : FreeMonoid (BellVar V)) (1 : ℝ)) = 1
  rw [evalStrat_single, map_one]
  simp

lemma evalStrat_add {V : Type*} (S : QuantumStrategy V) (p q : BellAlg V) :
    evalStrat S (p + q) = evalStrat S p + evalStrat S q := by
  rw [evalStrat_eq_sum_of_subset S (p + q) (Finsupp.support_add : ncSupport (p + q) ⊆ ncSupport p ∪ ncSupport q),
    evalStrat_eq_sum_of_subset S p Finset.subset_union_left,
    evalStrat_eq_sum_of_subset S q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : (p + q).coeff w = p.coeff w + q.coeff w := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hc, Complex.ofReal_add, add_smul]

lemma evalStrat_smul {V : Type*} (S : QuantumStrategy V) (c : ℝ) (p : BellAlg V) :
    evalStrat S (c • p) = (c : ℂ) • evalStrat S p := by
  rw [evalStrat_eq_sum_of_subset S (c • p) (Finsupp.support_smul : ncSupport (c • p) ⊆ ncSupport p),
    evalStrat, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : (c • p).coeff w = c * p.coeff w := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [hc, Complex.ofReal_mul, mul_smul]

lemma evalStrat_neg {V : Type*} (S : QuantumStrategy V) (p : BellAlg V) :
    evalStrat S (-p) = -evalStrat S p := by
  have h1 : (-p) = (-1 : ℝ) • p := by simp
  rw [h1, evalStrat_smul]
  simp

lemma evalStrat_sub {V : Type*} (S : QuantumStrategy V) (p q : BellAlg V) :
    evalStrat S (p - q) = evalStrat S p - evalStrat S q := by
  rw [sub_eq_add_neg, evalStrat_add, evalStrat_neg, ← sub_eq_add_neg]

lemma evalStrat_sum {V ι : Type*} (S : QuantumStrategy V) (s : Finset ι) (f : ι → BellAlg V) :
    evalStrat S (∑ i ∈ s, f i) = ∑ i ∈ s, evalStrat S (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evalStrat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalStrat_add, ih]

lemma evalStrat_list_sum {V : Type*} (S : QuantumStrategy V) (l : List (BellAlg V)) :
    evalStrat S l.sum = (l.map (evalStrat S)).sum := by
  induction l with
  | nil => simp [evalStrat_zero]
  | cons a t ih => simp [evalStrat_add, ih]

lemma bellAlg_as_sum {V : Type*} (p : BellAlg V) :
    p = (ncSupport p).sum fun w => MonoidAlgebra.single w (p.coeff w) := by
  ext u
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  by_cases hu : u ∈ ncSupport p
  · rw [Finset.sum_eq_single u]
    · simp [MonoidAlgebra.coeff_single]
    · intro w _ hne; simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hne]
    · intro hnot; exact absurd hu hnot
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hu
    · intro w hw
      have hne : w ≠ u := fun h => hu (h ▸ hw)
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hne]

lemma evalStrat_mul {V : Type*} (S : QuantumStrategy V) (p q : BellAlg V) :
    evalStrat S (p * q) = evalStrat S p * evalStrat S q := by
  have hp := bellAlg_as_sum p
  have hq := bellAlg_as_sum q
  conv_lhs => rw [hp, hq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, evalStrat_sum]
  rw [evalStrat, evalStrat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w2 _ => ?_
  rw [MonoidAlgebra.single_mul_single, evalStrat_single, map_mul, Complex.ofReal_mul,
    smul_mul_smul_comm]

lemma evalStrat_bellA {V : Type*} (S : QuantumStrategy V) (u : V) :
    evalStrat S (bellA u) = S.A u := by
  unfold bellA ncVar
  rw [evalStrat_single, evalWordMat, FreeMonoid.lift_eval_of]
  simp

lemma evalStrat_bellB {V : Type*} (S : QuantumStrategy V) (v : V) :
    evalStrat S (bellB v) = S.B v := by
  unfold bellB ncVar
  rw [evalStrat_single, evalWordMat, FreeMonoid.lift_eval_of]
  simp

lemma evalStrat_bellOpNC {V : Type*} [Fintype V] (H : SimpleGraph V) (S : QuantumStrategy V) :
    evalStrat S (bellOpNC H) = S.bellMatrix H := by
  unfold bellOpNC QuantumStrategy.bellMatrix
  rw [evalStrat_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [evalStrat_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [evalStrat_smul, evalStrat_mul, evalStrat_bellA, evalStrat_bellB]

lemma evalStrat_eq_zero_of_mem_bellIdealGens {V : Type*} (S : QuantumStrategy V)
    {g : BellAlg V} (hg : g ∈ bellIdealGens V) :
    evalStrat S g = 0 := by
  rcases hg with (⟨u, rfl⟩ | ⟨v, rfl⟩) | ⟨u, v, rfl⟩
  · rw [evalStrat_sub, evalStrat_mul, evalStrat_bellA, evalStrat_one, S.A_sq u, sub_self]
  · rw [evalStrat_sub, evalStrat_mul, evalStrat_bellB, evalStrat_one, S.B_sq v, sub_self]
  · rw [evalStrat_sub, evalStrat_mul, evalStrat_mul, evalStrat_bellA, evalStrat_bellB,
      S.comm u v, sub_self]

lemma evalStrat_eq_zero_of_inTwoSidedIdeal {V : Type*} (S : QuantumStrategy V)
    {p : BellAlg V} (hp : InTwoSidedIdeal (bellIdealGens V) p) :
    evalStrat S p = 0 := by
  rcases hp with ⟨ts, hts, rfl⟩
  rw [evalStrat_list_sum]
  refine List.sum_eq_zero ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
  rw [evalStrat_mul, evalStrat_mul, evalStrat_eq_zero_of_mem_bellIdealGens S (hts t ht),
    mul_zero, zero_mul]

lemma isHermitianMat_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    IsHermitianMat M ↔ M.conjTranspose = M := by
  constructor
  · intro h; ext i j; exact h i j
  · intro h i j; exact congr_fun (congr_fun h i) j

lemma evalWordMat_reverse {V : Type*} (S : QuantumStrategy V) (l : List (BellVar V)) :
    evalWordMat S (FreeMonoid.ofList l.reverse) =
      (evalWordMat S (FreeMonoid.ofList l)).conjTranspose := by
  induction l with
  | nil =>
    change evalWordMat S 1 = (evalWordMat S 1).conjTranspose
    simp [map_one]
  | cons a t ih =>
    have hcons : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
    have hrev : FreeMonoid.ofList (a :: t).reverse =
        FreeMonoid.ofList t.reverse * FreeMonoid.of a := by
      simp [List.reverse_cons]
    rw [hrev, hcons, map_mul, map_mul, Matrix.conjTranspose_mul, ih]
    congr 1
    rcases a with u | v
    · have := (isHermitianMat_iff (S.A u)).mp (S.A_herm u)
      simpa [evalWordMat] using this.symm
    · have := (isHermitianMat_iff (S.B v)).mp (S.B_herm v)
      simpa [evalWordMat] using this.symm

lemma evalStrat_bellStar {V : Type*} (S : QuantumStrategy V) (p : BellAlg V) :
    evalStrat S (bellStar p) = (evalStrat S p).conjTranspose := by
  unfold bellStar
  rw [evalStrat_sum, evalStrat, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [evalStrat_single, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have hrev := evalWordMat_reverse S (FreeMonoid.toList w)
  have hof : FreeMonoid.ofList (FreeMonoid.toList w) = w := rfl
  rw [hof] at hrev
  rw [hrev]

lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    Complex.re (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.re (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

lemma re_quadForm_conjTranspose_mul_self_nonneg {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) :
    0 ≤ Complex.re (∑ i : Fin d, star (ψ i) * ((M.conjTranspose * M).mulVec ψ i)) := by
  have heq : ∑ i : Fin d, star (ψ i) * ((M.conjTranspose * M).mulVec ψ i) =
      ∑ k : Fin d, (Complex.normSq (M.mulVec ψ k) : ℂ) := by
    have h1 : ∀ i : Fin d,
        (M.conjTranspose * M).mulVec ψ i = ∑ k : Fin d, star (M k i) * M.mulVec ψ k := by
      intro i
      rw [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∑ i : Fin d, star (ψ i) * (star (M k i) * M.mulVec ψ k) =
        star (M.mulVec ψ k) * M.mulVec ψ k := by
      have hpull : ∀ i : Fin d,
          star (ψ i) * (star (M k i) * M.mulVec ψ k) =
            (star (M k i) * star (ψ i)) * M.mulVec ψ k := fun i => by ring
      simp_rw [hpull, ← Finset.sum_mul]
      congr 1
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, mul_comm]
    rw [h2, mul_comm, Complex.star_def, Complex.mul_conj]
  rw [heq, complex_re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  simpa using Complex.normSq_nonneg (M.mulVec ψ k)

/-- **Soundness of `HasNCSoS`:** every degree-`2r` `NCSoS` certificate certifies `S.val H ≤ γ`
    for every finite-dimensional quantum strategy `S`. -/
theorem quantumStrategy_val_le_of_hasNCSoS {V : Type*} [Fintype V]
    {H : SimpleGraph V} {γ : ℝ} {r : ℕ} (h : HasNCSoS H γ r) (S : QuantumStrategy V) :
    S.val H ≤ γ := by
  rcases h with ⟨ps, _, hid⟩
  have hev := evalStrat_eq_zero_of_inTwoSidedIdeal S hid
  rw [evalStrat_sub, evalStrat_sub, evalStrat_smul, evalStrat_one, evalStrat_bellOpNC,
    evalStrat_list_sum, List.map_map] at hev
  have hre0 : Complex.re (∑ i : Fin S.dim, star (S.psi i) *
      ((((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)) - S.bellMatrix H -
        (ps.map (evalStrat S ∘ fun p => bellStar p * p)).sum).mulVec S.psi i)) = 0 := by
    rw [hev]; simp
  have h1 : Complex.re (∑ i : Fin S.dim, star (S.psi i) *
      (((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i)) = γ := by
    have hsm : ∀ i : Fin S.dim,
        ((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i = (γ : ℂ) * S.psi i := by
      intro i
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    simp_rw [hsm]
    have hsum : ∑ i : Fin S.dim, star (S.psi i) * ((γ : ℂ) * S.psi i) =
        (γ : ℂ) * ∑ i : Fin S.dim, (Complex.normSq (S.psi i) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_comm (star (S.psi i)) (γ : ℂ), mul_assoc, mul_comm (star (S.psi i)),
        Complex.star_def, Complex.mul_conj]
    have hcast_sum : (∑ i : Fin S.dim, (Complex.normSq (S.psi i) : ℂ)) =
        ((∑ i : Fin S.dim, Complex.normSq (S.psi i) : ℝ) : ℂ) :=
      (map_sum Complex.ofRealHom (fun i => Complex.normSq (S.psi i)) Finset.univ).symm
    rw [hsum, hcast_sum, S.psi_norm, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  have h2_all : ∀ l : List (BellAlg V), 0 ≤ Complex.re (∑ i : Fin S.dim, star (S.psi i) *
      ((l.map (evalStrat S ∘ fun p => bellStar p * p)).sum.mulVec S.psi i)) := by
    intro l
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, Matrix.add_mulVec,
        Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
      have hp : 0 ≤ Complex.re (∑ i : Fin S.dim, star (S.psi i) *
          ((evalStrat S (bellStar p * p)).mulVec S.psi i)) := by
        rw [evalStrat_mul, evalStrat_bellStar]
        exact re_quadForm_conjTranspose_mul_self_nonneg (evalStrat S p) S.psi
      linarith
  have h2 := h2_all ps
  have hsplit : Complex.re (∑ i : Fin S.dim, star (S.psi i) *
      ((((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)) - S.bellMatrix H -
        (ps.map (evalStrat S ∘ fun p => bellStar p * p)).sum).mulVec S.psi i)) =
      Complex.re (∑ i : Fin S.dim, star (S.psi i) *
        (((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i)) -
      S.val H -
      Complex.re (∑ i : Fin S.dim, star (S.psi i) *
        ((ps.map (evalStrat S ∘ fun p => bellStar p * p)).sum.mulVec S.psi i)) := by
    unfold QuantumStrategy.val
    simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  rw [hsplit, h1] at hre0
  linarith

/-- Trivial 1-dimensional quantum strategy (proves the strategy set is nonempty). -/
def trivialQuantumStrategy (V : Type*) : QuantumStrategy V where
  dim := 1
  dim_pos := Nat.one_pos
  A _ := 1
  B _ := 1
  A_herm _ _ _ := by simp [Matrix.one_apply, eq_comm]
  B_herm _ _ _ := by simp [Matrix.one_apply, eq_comm]
  A_sq _ := by simp
  B_sq _ := by simp
  comm _ _ := by simp
  psi _ := 1
  psi_norm := by simp

theorem betaQ_le_of_hasNCSoS {V : Type*} [Fintype V]
    {H : SimpleGraph V} {γ : ℝ} {r : ℕ} (h : HasNCSoS H γ r) :
    betaQ H ≤ γ := by
  unfold betaQ
  refine csSup_le ⟨(trivialQuantumStrategy V).val H, trivialQuantumStrategy V, rfl⟩ ?_
  rintro _ ⟨S, rfl⟩
  exact quantumStrategy_val_le_of_hasNCSoS h S

theorem dNCSoS_eq_top_of_lt_betaQ {V : Type*} [Fintype V]
    {H : SimpleGraph V} {γ : ℝ} (hγ : γ < betaQ H) :
    dNCSoS H γ = ⊤ := by
  unfold dNCSoS
  have hempty : { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasNCSoS H γ r } = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r _ hnc
    linarith [betaQ_le_of_hasNCSoS hnc]
  rw [hempty, sInf_empty]

/-! ### 3. `HasCSoS` Soundness -/

lemma bellCommIdeal_eq_boolCubeIdeal (V : Type*) :
    bellCommIdeal V = boolCubeIdeal (BellVar V) := by
  unfold bellCommIdeal boolCubeIdeal
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨Sum.inl u, rfl⟩
    · exact ⟨Sum.inr v, rfl⟩
  · rintro ⟨x, rfl⟩
    rcases x with u | v
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨v, rfl⟩

theorem betaC_le_of_hasCSoS {V : Type*} [Fintype V]
    {H : SimpleGraph V} {γ : ℝ} {r : ℕ} (h : HasCSoS H γ r) :
    betaC H ≤ γ := by
  rcases h with ⟨ps, _, hid⟩
  rw [bellCommIdeal_eq_boolCubeIdeal] at hid
  unfold betaC
  refine csSup_le ⟨classicalBellVal H (fun _ => false) (fun _ => false),
      fun _ => false, fun _ => false, rfl⟩ ?_
  rintro _ ⟨x, y, rfl⟩
  have hev := eval_eq_zero_of_mem_boolCubeIdeal hid (Sum.elim x y)
  simp only [map_sub, MvPolynomial.eval_C, map_list_sum, List.map_map] at hev
  have hbell : MvPolynomial.eval (boolSign ∘ Sum.elim x y) (bellOpComm H) = classicalBellVal H x y := by
    unfold bellOpComm classicalBellVal
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hsq : 0 ≤ (ps.map (MvPolynomial.eval (boolSign ∘ Sum.elim x y) ∘ fun p => p ^ 2)).sum := by
    refine List.sum_nonneg ?_
    intro z hz
    rcases List.mem_map.mp hz with ⟨p, _, rfl⟩
    simp only [Function.comp_apply, map_pow]
    exact sq_nonneg _
  rw [hbell] at hev
  linarith

theorem dCSoS_eq_top_of_lt_betaC {V : Type*} [Fintype V]
    {H : SimpleGraph V} {γ : ℝ} (hγ : γ < betaC H) :
    dCSoS H γ = ⊤ := by
  unfold dCSoS
  have hempty : { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasCSoS H γ r } = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro r _ hc
    linarith [betaC_le_of_hasCSoS hc]
  rw [hempty, sInf_empty]

/-! ### 4. `lem_5_1_1_sos2_to_ncsos2`: Commutative `SoS_2` Lifts to `NCSoS_2` -/

lemma mvPoly_eq_linear_of_totalDegree_le_one {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ i : ι, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  ext m
  change p.coeff m = (MvPolynomial.C (p.coeff 0)).coeff m +
    (∑ i : ι, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff m
  rw [MvPolynomial.coeff_C]
  have hsum_coeff : (∑ i : ι, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff m =
      ∑ i : ι, if m = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) else 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    by_cases h : m = Finsupp.single i 1
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [hsum_coeff]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ∀ i : ι, (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := fun i h => by
      have := congr_fun (congr_arg DFunLike.coe h) i
      simp at this
    simp [hne]
  · rw [if_neg (Ne.symm hm0), zero_add]
    by_cases hm_supp : m ∈ p.support
    · have hdeg : m.sum (fun _ k => k) ≤ 1 :=
        le_trans (Finset.le_sup (f := fun s : ι →₀ ℕ => s.sum fun _ k => k) hm_supp) hp
      have hne_supp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
      obtain ⟨i0, hi0⟩ := hne_supp
      have hmi0_pos : 1 ≤ m i0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi0)
      have hmi0_le : m i0 ≤ 1 := by
        have h1 : m i0 ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi0
        omega
      have hmi0 : m i0 = 1 := by omega
      have hother : ∀ j : ι, j ≠ i0 → m j = 0 := by
        intro j hj
        by_contra hmj
        have hj_supp : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
        have hpair : m i0 + m j ≤ m.sum (fun _ k => k) := by
          have hsub : ({i0, j} : Finset ι) ⊆ m.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc m i0 + m j = ∑ x ∈ ({i0, j} : Finset ι), m x := by
                rw [Finset.sum_pair hj.symm]
            _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        omega
      have hm_eq : m = Finsupp.single i0 1 := by
        ext j
        by_cases hj : j = i0
        · subst hj; simp [hmi0]
        · simp [Finsupp.single_apply, Ne.symm hj, hother j hj]
      rw [Finset.sum_eq_single i0]
      · simp [hm_eq]
      · intro j _ hji
        have hne : m ≠ Finsupp.single j 1 := by
          rw [hm_eq]
          intro h
          have := congr_fun (congr_arg DFunLike.coe h) i0
          simp [Ne.symm hji] at this
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    · have hp0 : p.coeff m = 0 := Finsupp.notMem_support_iff.mp hm_supp
      rw [hp0]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · rw [← h, hp0]
      · rfl

lemma ncDeg_smul_le {R X : Type*} [Ring R] (c : R) (p : FreeAssocRing R X) :
    ncDeg (c • p) ≤ ncDeg p := by
  unfold ncDeg
  refine Finset.sup_le fun w hw => ?_
  have hw' : w ∈ ncSupport p := Finsupp.support_smul hw
  exact Finset.le_sup (f := wordDeg) hw'

lemma ncDeg_add_le {R X : Type*} [Ring R] (p q : FreeAssocRing R X) :
    ncDeg (p + q) ≤ max (ncDeg p) (ncDeg q) := by
  unfold ncDeg
  refine Finset.sup_le fun w hw => ?_
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  · exact le_trans (Finset.le_sup (f := wordDeg) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := wordDeg) h) (le_max_right _ _)

lemma ncDeg_sum_le {R X ι : Type*} [Ring R] (s : Finset ι) (f : ι → FreeAssocRing R X) (d : ℕ)
    (hf : ∀ i ∈ s, ncDeg (f i) ≤ d) :
    ncDeg (∑ i ∈ s, f i) ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp [ncDeg, ncSupport]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (ncDeg_add_le _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma ncDeg_one_le {R X : Type*} [Ring R] : ncDeg (1 : FreeAssocRing R X) ≤ 0 := by
  unfold ncDeg ncSupport
  refine Finset.sup_le fun w hw => ?_
  have h1 : (1 : FreeAssocRing R X) = MonoidAlgebra.single (1 : FreeMonoid X) (1 : R) := rfl
  rw [h1] at hw
  have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hw1
  simp [wordDeg]

lemma ncDeg_ncVar_le {R X : Type*} [Ring R] (x : X) : ncDeg (ncVar R x) ≤ 1 := by
  unfold ncDeg ncSupport ncVar
  refine Finset.sup_le fun w hw => ?_
  have hw1 : w = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  subst hw1
  simp [wordDeg]

/-- Lift a degree-`≤ 1` commutative Bell polynomial to a Hermitian degree-`≤ 1` element of `BellAlg V`. -/
noncomputable def liftBellDeg1 {V : Type*} [Fintype V] (p : BellCommAlg V) : BellAlg V :=
  (p.coeff 0) • (1 : BellAlg V) +
    (∑ u : V, (p.coeff (Finsupp.single (Sum.inl u) 1)) • bellA u) +
    (∑ v : V, (p.coeff (Finsupp.single (Sum.inr v) 1)) • bellB v)

lemma ncDeg_liftBellDeg1 {V : Type*} [Fintype V] (p : BellCommAlg V) :
    ncDeg (liftBellDeg1 p) ≤ 1 := by
  unfold liftBellDeg1
  refine le_trans (ncDeg_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (ncDeg_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (ncDeg_smul_le _ _) (le_trans ncDeg_one_le (Nat.zero_le 1))
    · refine ncDeg_sum_le _ _ 1 fun u _ => le_trans (ncDeg_smul_le _ _) (ncDeg_ncVar_le _)
  · refine ncDeg_sum_le _ _ 1 fun v _ => le_trans (ncDeg_smul_le _ _) (ncDeg_ncVar_le _)

lemma bellStar_liftBellDeg1 {V : Type*} [Fintype V] (p : BellCommAlg V) :
    bellStar (liftBellDeg1 p) = liftBellDeg1 p := by
  unfold liftBellDeg1
  rw [bellStar_add, bellStar_add, bellStar_smul, bellStar_one,
    bellStar_sum, bellStar_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [bellStar_smul, bellStar_bellA]
  · refine Finset.sum_congr rfl fun v _ => by rw [bellStar_smul, bellStar_bellB]

/-- Clean Fourier uniqueness: if `∑_{S} c S * χ_S(f) = 0` for all `f : ι → Bool`, then `c T = 0`. -/
lemma fourier_coeff_zero_of_eval_zero {ι : Type*} [Fintype ι] (c : Finset ι → ℝ)
    (h : ∀ f : ι → Bool, ∑ S : Finset ι, c S * (∏ i ∈ S, boolSign (f i)) = 0) (T : Finset ι) :
    c T = 0 := by
  have hsum : ∑ f : ι → Bool, (∑ S : Finset ι, c S * (∏ i ∈ S, boolSign (f i))) *
      (∏ i ∈ T, boolSign (f i)) = 0 := by
    simp [h]
  simp_rw [Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hterm : ∀ S : Finset ι,
      ∑ f : ι → Bool, c S * (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i)) =
      c S * (if S = T then (2 : ℝ) ^ Fintype.card ι else 0) := by
    intro S
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_boolSign_prod_mul]
  simp_rw [hterm] at hsum
  rw [Finset.sum_eq_single T] at hsum
  · simp only [↓reduceIte] at hsum
    have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hsum).resolve_right hpos
  · intro S _ hne; simp [hne]
  · intro hT; exact absurd (Finset.mem_univ T) hT

/-- Expand `(eval (boolSign ∘ f) p)^2` for a degree-`≤ 1` polynomial `p`. -/
lemma eval_deg1_sq_expand {V : Type*} [Fintype V] (p : BellCommAlg V) (hp : p.totalDegree ≤ 1)
    (f : BellVar V → Bool) :
    (MvPolynomial.eval (boolSign ∘ f) p) ^ 2 =
      ((p.coeff 0) ^ 2 +
        (∑ u : V, (p.coeff (Finsupp.single (Sum.inl u) 1)) ^ 2) +
        (∑ v : V, (p.coeff (Finsupp.single (Sum.inr v) 1)) ^ 2)) +
      (∑ u : V, (2 * p.coeff 0 * p.coeff (Finsupp.single (Sum.inl u) 1)) * boolSign (f (Sum.inl u))) +
      (∑ v : V, (2 * p.coeff 0 * p.coeff (Finsupp.single (Sum.inr v) 1)) * boolSign (f (Sum.inr v))) +
      (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
        (p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inl u') 1)) *
          (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u')))) +
      (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
        (p.coeff (Finsupp.single (Sum.inr v) 1) * p.coeff (Finsupp.single (Sum.inr v') 1)) *
          (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v')))) +
      (∑ u : V, ∑ v : V,
        (2 * p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inr v) 1)) *
          (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) := by
  set c := p.coeff 0
  set a : V → ℝ := fun u => p.coeff (Finsupp.single (Sum.inl u) 1)
  set b : V → ℝ := fun v => p.coeff (Finsupp.single (Sum.inr v) 1)
  have hlin : MvPolynomial.eval (boolSign ∘ f) p =
      c + (∑ u : V, a u * boolSign (f (Sum.inl u))) +
        (∑ v : V, b v * boolSign (f (Sum.inr v))) := by
    conv_lhs => rw [mvPoly_eq_linear_of_totalDegree_le_one p hp]
    simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
      Function.comp_apply, Fintype.sum_sum_type, add_assoc]
    rfl
  rw [hlin]
  set SA := ∑ u : V, a u * boolSign (f (Sum.inl u))
  set SB := ∑ v : V, b v * boolSign (f (Sum.inr v))
  have hSA2 : SA ^ 2 = (∑ u : V, a u ^ 2) +
      ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
        (a u * a u') * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u'))) := by
    rw [sq, Finset.sum_mul]
    have hexp : ∀ u : V, a u * boolSign (f (Sum.inl u)) * SA =
        ∑ u' : V, (a u * a u') * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u'))) := by
      intro u
      dsimp only [SA]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => by ring
    simp_rw [hexp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), boolSign_mul_self, mul_one, sq]
  have hSB2 : SB ^ 2 = (∑ v : V, b v ^ 2) +
      ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
        (b v * b v') * (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v'))) := by
    rw [sq, Finset.sum_mul]
    have hexp : ∀ v : V, b v * boolSign (f (Sum.inr v)) * SB =
        ∑ v' : V, (b v * b v') * (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v'))) := by
      intro v
      dsimp only [SB]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' _ => by ring
    simp_rw [hexp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), boolSign_mul_self, mul_one, sq]
  have hSASB : 2 * SA * SB = ∑ u : V, ∑ v : V,
      (2 * a u * b v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v))) := by
    have hmul : SA * SB = ∑ u : V, ∑ v : V,
        (a u * b v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v))) := by
      dsimp only [SA, SB]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [mul_assoc, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have h2cA : 2 * c * SA = ∑ u : V, (2 * c * a u) * boolSign (f (Sum.inl u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have h2cB : 2 * c * SB = ∑ v : V, (2 * c * b v) * boolSign (f (Sum.inr v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  calc (c + SA + SB) ^ 2
      = c ^ 2 + SA ^ 2 + SB ^ 2 + 2 * c * SA + 2 * c * SB + 2 * SA * SB := by ring
    _ = _ := by rw [hSA2, hSB2, h2cA, h2cB, hSASB]; ring

/-- **Lemma 5.1(1) part 1 proved:** `HasCSoS H γ 1 → HasNCSoS H γ 1`. -/
theorem hasNCSoS_one_of_hasCSoS_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (γ : ℝ) (hc : HasCSoS H γ 1) :
    HasNCSoS H γ 1 := by
  rcases hc with ⟨ps, hdeg, hid⟩
  rw [bellCommIdeal_eq_boolCubeIdeal] at hid
  let C0 : ℝ := (ps.map fun p => p.coeff 0 ^ 2).sum
  let CA : V → ℝ := fun u => (ps.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) ^ 2).sum
  let CB : V → ℝ := fun v => (ps.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) ^ 2).sum
  let cA : V → ℝ := fun u => (ps.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inl u) 1)).sum
  let cB : V → ℝ := fun v => (ps.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inr v) 1)).sum
  let AA : V → V → ℝ := fun u u' =>
    (ps.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inl u') 1)).sum
  let BB : V → V → ℝ := fun v v' =>
    (ps.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) * p.coeff (Finsupp.single (Sum.inr v') 1)).sum
  let AB : V → V → ℝ := fun u v =>
    (ps.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inr v) 1)).sum
  have hAA_symm : ∀ u u' : V, AA u u' = AA u' u := fun u u' => by
    dsimp only [AA]; congr 1; exact List.map_congr_left fun p _ => mul_comm _ _
  have hBB_symm : ∀ v v' : V, BB v v' = BB v' v := fun v v' => by
    dsimp only [BB]; congr 1; exact List.map_congr_left fun p _ => mul_comm _ _
  -- Define the Fourier coefficient function `coeffF : Finset (BellVar V) → ℝ` of the residual
  let coeffF : Finset (BellVar V) → ℝ := fun S =>
    (if S = ∅ then γ - (C0 + (∑ u : V, CA u) + (∑ v : V, CB v)) else 0) -
    (∑ u : V, if S = {Sum.inl u} then 2 * cA u else 0) -
    (∑ v : V, if S = {Sum.inr v} then 2 * cB v else 0) -
    (∑ u : V, ∑ u' ∈ Finset.univ.erase u, if S = {Sum.inl u, Sum.inl u'} then AA u u' else 0) -
    (∑ v : V, ∑ v' ∈ Finset.univ.erase v, if S = {Sum.inr v, Sum.inr v'} then BB v v' else 0) -
    (∑ u : V, ∑ v : V, if S = {Sum.inl u, Sum.inr v} then graphLaplacian H u v + 2 * AB u v else 0)
  have hcoeffF_eval : ∀ f : BellVar V → Bool,
      ∑ S : Finset (BellVar V), coeffF S * (∏ x ∈ S, boolSign (f x)) = 0 := by
    intro f
    have h0 := eval_eq_zero_of_mem_boolCubeIdeal hid f
    have hps_eval : MvPolynomial.eval (boolSign ∘ f) ((ps.map (fun p => p ^ 2)).sum) =
        (C0 + (∑ u : V, CA u) + (∑ v : V, CB v)) +
        (∑ u : V, (2 * cA u) * boolSign (f (Sum.inl u))) +
        (∑ v : V, (2 * cB v) * boolSign (f (Sum.inr v))) +
        (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
          (AA u u') * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u')))) +
        (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
          (BB v v') * (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v')))) +
        (∑ u : V, ∑ v : V,
          (2 * AB u v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) := by
      have hgen : ∀ (l : List (BellCommAlg V)), (∀ p ∈ l, p.totalDegree ≤ 1) →
          MvPolynomial.eval (boolSign ∘ f) ((l.map (fun p => p ^ 2)).sum) =
            ((l.map fun p => p.coeff 0 ^ 2).sum +
              (∑ u : V, (l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) ^ 2).sum) +
              (∑ v : V, (l.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) ^ 2).sum)) +
            (∑ u : V, (2 * (l.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inl u) 1)).sum) *
              boolSign (f (Sum.inl u))) +
            (∑ v : V, (2 * (l.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inr v) 1)).sum) *
              boolSign (f (Sum.inr v))) +
            (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
              ((l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) *
                p.coeff (Finsupp.single (Sum.inl u') 1)).sum) *
                (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u')))) +
            (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
              ((l.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) *
                p.coeff (Finsupp.single (Sum.inr v') 1)).sum) *
                (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v')))) +
            (∑ u : V, ∑ v : V,
              (2 * (l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) *
                p.coeff (Finsupp.single (Sum.inr v) 1)).sum) *
                (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          have hp1 : p.totalDegree ≤ 1 := hl p (List.mem_cons_self ..)
          have ht1 : ∀ q ∈ t, q.totalDegree ≤ 1 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
          simp only [List.map_cons, List.sum_cons, map_add, map_pow, ih ht1]
          rw [eval_deg1_sq_expand p hp1 f]
          simp only [mul_add, add_mul, Finset.sum_add_distrib]
          ring
      exact hgen ps hdeg
    have hbell : MvPolynomial.eval (boolSign ∘ f) (bellOpComm H) =
        ∑ u : V, ∑ v : V, graphLaplacian H u v * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v))) := by
      unfold bellOpComm
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    simp only [map_sub, MvPolynomial.eval_C] at h0
    rw [hps_eval, hbell] at h0
    -- Collapse `∑ S, coeffF S * χ_S(f)` to the exact residual!
    have hcollapse : ∑ S : Finset (BellVar V), coeffF S * (∏ x ∈ S, boolSign (f x)) =
        (γ - (C0 + (∑ u : V, CA u) + (∑ v : V, CB v))) -
        (∑ u : V, (2 * cA u) * boolSign (f (Sum.inl u))) -
        (∑ v : V, (2 * cB v) * boolSign (f (Sum.inr v))) -
        (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
          (AA u u') * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u')))) -
        (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
          (BB v v') * (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v')))) -
        (∑ u : V, ∑ v : V,
          (graphLaplacian H u v + 2 * AB u v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) := by
      set c0 : ℝ := γ - (C0 + (∑ u : V, CA u) + (∑ v : V, CB v))
      have hcf : ∀ S, coeffF S =
          (if S = ∅ then c0 else 0) -
          (∑ u : V, if S = {Sum.inl u} then 2 * cA u else 0) -
          (∑ v : V, if S = {Sum.inr v} then 2 * cB v else 0) -
          (∑ u : V, ∑ u' ∈ Finset.univ.erase u, if S = {Sum.inl u, Sum.inl u'} then AA u u' else 0) -
          (∑ v : V, ∑ v' ∈ Finset.univ.erase v, if S = {Sum.inr v, Sum.inr v'} then BB v v' else 0) -
          (∑ u : V, ∑ v : V, if S = {Sum.inl u, Sum.inr v} then graphLaplacian H u v + 2 * AB u v else 0) :=
        fun _ => rfl
      simp_rw [hcf, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, zero_mul]
      have s0 : ∑ S : Finset (BellVar V),
          (if S = ∅ then c0 * (∏ x ∈ S, boolSign (f x)) else 0) = c0 := by
        simp
      have s1 : ∑ S : Finset (BellVar V), ∑ u : V,
          (if S = {Sum.inl u} then (2 * cA u) * (∏ x ∈ S, boolSign (f x)) else 0) =
          ∑ u : V, (2 * cA u) * boolSign (f (Sum.inl u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      have s2 : ∑ S : Finset (BellVar V), ∑ v : V,
          (if S = {Sum.inr v} then (2 * cB v) * (∏ x ∈ S, boolSign (f x)) else 0) =
          ∑ v : V, (2 * cB v) * boolSign (f (Sum.inr v)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by simp
      have s3 : ∑ S : Finset (BellVar V), ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
          (if S = {Sum.inl u, Sum.inl u'} then AA u u' * (∏ x ∈ S, boolSign (f x)) else 0) =
          ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
            AA u u' * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inl u'))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' hu' => ?_
        have hne : (Sum.inl u : BellVar V) ≠ Sum.inl u' := fun h =>
          (Finset.mem_erase.mp hu').1 (Sum.inl.inj h).symm
        simp [Finset.prod_pair hne]
      have s4 : ∑ S : Finset (BellVar V), ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
          (if S = {Sum.inr v, Sum.inr v'} then BB v v' * (∏ x ∈ S, boolSign (f x)) else 0) =
          ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
            BB v v' * (boolSign (f (Sum.inr v)) * boolSign (f (Sum.inr v'))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v' hv' => ?_
        have hne : (Sum.inr v : BellVar V) ≠ Sum.inr v' := fun h =>
          (Finset.mem_erase.mp hv').1 (Sum.inr.inj h).symm
        simp [Finset.prod_pair hne]
      have s5 : ∑ S : Finset (BellVar V), ∑ u : V, ∑ v : V,
          (if S = {Sum.inl u, Sum.inr v} then (graphLaplacian H u v + 2 * AB u v) * (∏ x ∈ S, boolSign (f x)) else 0) =
          ∑ u : V, ∑ v : V,
            (graphLaplacian H u v + 2 * AB u v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [Finset.prod_pair Sum.inl_ne_inr]
      rw [s0, s1, s2, s3, s4, s5]
    rw [hcollapse]
    have hcomb : ∑ u : V, ∑ v : V,
        (graphLaplacian H u v + 2 * AB u v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v))) =
        (∑ u : V, ∑ v : V, graphLaplacian H u v * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) +
        (∑ u : V, ∑ v : V, (2 * AB u v) * (boolSign (f (Sum.inl u)) * boolSign (f (Sum.inr v)))) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hcomb]
    linarith
  have hzero : ∀ T : Finset (BellVar V), coeffF T = 0 :=
    fourier_coeff_zero_of_eval_zero coeffF hcoeffF_eval
  -- Extract the 6 exact algebraic identities by evaluating `hzero T`!
  have h_const : γ = C0 + (∑ u : V, CA u) + (∑ v : V, CB v) := by
    have h := hzero ∅
    dsimp only [coeffF] at h
    have hne1 : ∀ u : V, (∅ : Finset (BellVar V)) ≠ {Sum.inl u} := fun _ => Finset.empty_ne_singleton _
    have hne2 : ∀ v : V, (∅ : Finset (BellVar V)) ≠ {Sum.inr v} := fun _ => Finset.empty_ne_singleton _
    have hne3 : ∀ u u' : V, (∅ : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
      intro u u' heq; have : Sum.inl u ∈ (∅ : Finset (BellVar V)) := by rw [heq]; simp
      exact Finset.notMem_empty _ this
    have hne4 : ∀ v v' : V, (∅ : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
      intro v v' heq; have : Sum.inr v ∈ (∅ : Finset (BellVar V)) := by rw [heq]; simp
      exact Finset.notMem_empty _ this
    have hne5 : ∀ u v : V, (∅ : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
      intro u v heq; have : Sum.inl u ∈ (∅ : Finset (BellVar V)) := by rw [heq]; simp
      exact Finset.notMem_empty _ this
    simp only [↓reduceIte, hne1, hne2, hne3, hne4, hne5, Finset.sum_const_zero, sub_zero] at h
    linarith
  have h_cA : ∀ u0 : V, cA u0 = 0 := by
    intro u0
    have h := hzero {Sum.inl u0}
    dsimp only [coeffF] at h
    have hne0 : ({Sum.inl u0} : Finset (BellVar V)) ≠ ∅ := Finset.singleton_ne_empty _
    have hne2 : ∀ v : V, ({Sum.inl u0} : Finset (BellVar V)) ≠ {Sum.inr v} := fun v heq =>
      Sum.inl_ne_inr (Finset.singleton_injective heq)
    have hne3 : ∀ u : V, ∀ u' ∈ Finset.univ.erase u,
        ({Sum.inl u0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
      intro u u' hu' heq
      have hc := congr_arg Finset.card heq
      have hne : (Sum.inl u : BellVar V) ≠ Sum.inl u' := fun h => (Finset.mem_erase.mp hu').1 (Sum.inl.inj h).symm
      rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
    have hne4 : ∀ v : V, ∀ v' ∈ Finset.univ.erase v,
        ({Sum.inl u0} : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
      intro v v' hv' heq
      have hc := congr_arg Finset.card heq
      have hne : (Sum.inr v : BellVar V) ≠ Sum.inr v' := fun h => (Finset.mem_erase.mp hv').1 (Sum.inr.inj h).symm
      rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
    have hne5 : ∀ u v : V, ({Sum.inl u0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
      intro u v heq
      have hc := congr_arg Finset.card heq
      rw [Finset.card_singleton, Finset.card_pair Sum.inl_ne_inr] at hc; omega
    have hsum1 : ∑ u : V, (if ({Sum.inl u0} : Finset (BellVar V)) = {Sum.inl u} then 2 * cA u else 0) =
        2 * cA u0 := by
      rw [Finset.sum_eq_single u0]
      · simp
      · intro u _ hu
        have : ({Sum.inl u0} : Finset (BellVar V)) ≠ {Sum.inl u} := fun heq =>
          hu (Sum.inl.inj (Finset.singleton_injective heq)).symm
        simp [this]
      · intro hu; exact absurd (Finset.mem_univ u0) hu
    have hsum3 : ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
        (if ({Sum.inl u0} : Finset (BellVar V)) = {Sum.inl u, Sum.inl u'} then AA u u' else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun u' hu' => if_neg (hne3 u u' hu')
    have hsum4 : ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
        (if ({Sum.inl u0} : Finset (BellVar V)) = {Sum.inr v, Sum.inr v'} then BB v v' else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' hv' => if_neg (hne4 v v' hv')
    simp only [hne0, hne2, hne5, ↓reduceIte, Finset.sum_const_zero, sub_zero] at h
    rw [hsum1, hsum3, hsum4] at h
    linarith
  have h_cB : ∀ v0 : V, cB v0 = 0 := by
    intro v0
    have h := hzero {Sum.inr v0}
    dsimp only [coeffF] at h
    have hne0 : ({Sum.inr v0} : Finset (BellVar V)) ≠ ∅ := Finset.singleton_ne_empty _
    have hne1 : ∀ u : V, ({Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u} := fun u heq =>
      Sum.inr_ne_inl (Finset.singleton_injective heq)
    have hne3 : ∀ u : V, ∀ u' ∈ Finset.univ.erase u,
        ({Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
      intro u u' hu' heq
      have hc := congr_arg Finset.card heq
      have hne : (Sum.inl u : BellVar V) ≠ Sum.inl u' := fun h => (Finset.mem_erase.mp hu').1 (Sum.inl.inj h).symm
      rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
    have hne4 : ∀ v : V, ∀ v' ∈ Finset.univ.erase v,
        ({Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
      intro v v' hv' heq
      have hc := congr_arg Finset.card heq
      have hne : (Sum.inr v : BellVar V) ≠ Sum.inr v' := fun h => (Finset.mem_erase.mp hv').1 (Sum.inr.inj h).symm
      rw [Finset.card_singleton, Finset.card_pair hne] at hc; omega
    have hne5 : ∀ u v : V, ({Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
      intro u v heq
      have hc := congr_arg Finset.card heq
      rw [Finset.card_singleton, Finset.card_pair Sum.inl_ne_inr] at hc; omega
    have hsum2 : ∑ v : V, (if ({Sum.inr v0} : Finset (BellVar V)) = {Sum.inr v} then 2 * cB v else 0) =
        2 * cB v0 := by
      rw [Finset.sum_eq_single v0]
      · simp
      · intro v _ hv
        have : ({Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inr v} := fun heq =>
          hv (Sum.inr.inj (Finset.singleton_injective heq)).symm
        simp [this]
      · intro hv; exact absurd (Finset.mem_univ v0) hv
    have hsum3 : ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
        (if ({Sum.inr v0} : Finset (BellVar V)) = {Sum.inl u, Sum.inl u'} then AA u u' else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun u' hu' => if_neg (hne3 u u' hu')
    have hsum4 : ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
        (if ({Sum.inr v0} : Finset (BellVar V)) = {Sum.inr v, Sum.inr v'} then BB v v' else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' hv' => if_neg (hne4 v v' hv')
    simp only [hne0, hne1, hne5, ↓reduceIte, Finset.sum_const_zero, sub_zero] at h
    rw [hsum2, hsum3, hsum4] at h
    linarith
  have h_AA : ∀ u0 u1 : V, u0 ≠ u1 → AA u0 u1 = 0 := by
    intro u0 u1 hne01
    have h := hzero {Sum.inl u0, Sum.inl u1}
    dsimp only [coeffF] at h
    have hne01' : (Sum.inl u0 : BellVar V) ≠ Sum.inl u1 := fun h => hne01 (Sum.inl.inj h)
    have hcardT : ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)).card = 2 := Finset.card_pair hne01'
    have hne0 : ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ ∅ := by
      intro heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_empty] at this; omega
    have hne1 : ∀ u : V, ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inl u} := by
      intro u heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne2 : ∀ v : V, ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inr v} := by
      intro v heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne4 : ∀ v v' : V, ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
      intro v v' heq
      have : (Sum.inr v : BellVar V) ∈ ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) := by rw [heq]; simp
      simp at this
    have hne5 : ∀ u v : V, ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
      intro u v heq
      have : (Sum.inr v : BellVar V) ∈ ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) := by rw [heq]; simp
      simp at this
    simp only [hne0, hne1, hne2, hne4, hne5, ↓reduceIte, Finset.sum_const_zero, sub_zero] at h
    have hsum3 : ∑ u : V, ∑ u' ∈ Finset.univ.erase u,
        (if ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) = {Sum.inl u, Sum.inl u'} then AA u u' else 0) =
        2 * AA u0 u1 := by
      have hinner : ∀ u : V, ∑ u' ∈ Finset.univ.erase u,
          (if ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) = {Sum.inl u, Sum.inl u'} then AA u u' else 0) =
          if u = u0 then AA u0 u1 else if u = u1 then AA u1 u0 else 0 := by
        intro u
        by_cases hu0 : u = u0
        · rw [if_pos hu0, hu0]
          rw [Finset.sum_eq_single u1]
          · simp
          · intro u' hu' hu'1
            have : ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inl u0, Sum.inl u'} := by
              intro heq
              have : (Sum.inl u' : BellVar V) ∈ ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) := by
                rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at this
              rcases this with rfl | rfl
              · exact (Finset.mem_erase.mp hu').1 rfl
              · exact hu'1 rfl
            simp [this]
          · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ u1⟩) hm
        · rw [if_neg hu0]
          by_cases hu1 : u = u1
          · rw [if_pos hu1, hu1]
            rw [Finset.sum_eq_single u0]
            · simp [Finset.pair_comm]
            · intro u' hu' hu'0
              have : ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inl u1, Sum.inl u'} := by
                intro heq
                have : (Sum.inl u' : BellVar V) ∈ ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) := by
                  rw [heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at this
                rcases this with rfl | rfl
                · exact hu'0 rfl
                · exact (Finset.mem_erase.mp hu').1 rfl
              simp [this]
            · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ u0⟩) hm
          · rw [if_neg hu1]
            refine Finset.sum_eq_zero fun u' _ => ?_
            have : ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
              intro heq
              have : (Sum.inl u : BellVar V) ∈ ({Sum.inl u0, Sum.inl u1} : Finset (BellVar V)) := by
                rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at this
              rcases this with rfl | rfl
              · exact hu0 rfl
              · exact hu1 rfl
            simp [this]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0), if_pos rfl]
      rw [Finset.sum_eq_single u1]
      · rw [if_neg hne01.symm, if_pos rfl, hAA_symm u1 u0]; ring
      · intro u hu hu1; rw [if_neg (Finset.mem_erase.mp hu).1, if_neg hu1]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ u1⟩) hm
    rw [hsum3] at h
    linarith
  have h_BB : ∀ v0 v1 : V, v0 ≠ v1 → BB v0 v1 = 0 := by
    intro v0 v1 hne01
    have h := hzero {Sum.inr v0, Sum.inr v1}
    dsimp only [coeffF] at h
    have hne01' : (Sum.inr v0 : BellVar V) ≠ Sum.inr v1 := fun h => hne01 (Sum.inr.inj h)
    have hcardT : ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)).card = 2 := Finset.card_pair hne01'
    have hne0 : ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ ∅ := by
      intro heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_empty] at this; omega
    have hne1 : ∀ u : V, ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inl u} := by
      intro u heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne2 : ∀ v : V, ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inr v} := by
      intro v heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne3 : ∀ u u' : V, ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
      intro u u' heq
      have : (Sum.inl u : BellVar V) ∈ ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) := by rw [heq]; simp
      simp at this
    have hne5 : ∀ u v : V, ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
      intro u v heq
      have : (Sum.inl u : BellVar V) ∈ ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) := by rw [heq]; simp
      simp at this
    simp only [hne0, hne1, hne2, hne3, hne5, ↓reduceIte, Finset.sum_const_zero, sub_zero] at h
    have hsum4 : ∑ v : V, ∑ v' ∈ Finset.univ.erase v,
        (if ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) = {Sum.inr v, Sum.inr v'} then BB v v' else 0) =
        2 * BB v0 v1 := by
      have hinner : ∀ v : V, ∑ v' ∈ Finset.univ.erase v,
          (if ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) = {Sum.inr v, Sum.inr v'} then BB v v' else 0) =
          if v = v0 then BB v0 v1 else if v = v1 then BB v1 v0 else 0 := by
        intro v
        by_cases hv0 : v = v0
        · rw [if_pos hv0, hv0]
          rw [Finset.sum_eq_single v1]
          · simp
          · intro v' hv' hv'1
            have : ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inr v0, Sum.inr v'} := by
              intro heq
              have : (Sum.inr v' : BellVar V) ∈ ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) := by
                rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at this
              rcases this with rfl | rfl
              · exact (Finset.mem_erase.mp hv').1 rfl
              · exact hv'1 rfl
            simp [this]
          · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ v1⟩) hm
        · rw [if_neg hv0]
          by_cases hv1 : v = v1
          · rw [if_pos hv1, hv1]
            rw [Finset.sum_eq_single v0]
            · simp [Finset.pair_comm]
            · intro v' hv' hv'0
              have : ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inr v1, Sum.inr v'} := by
                intro heq
                have : (Sum.inr v' : BellVar V) ∈ ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) := by
                  rw [heq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at this
                rcases this with rfl | rfl
                · exact hv'0 rfl
                · exact (Finset.mem_erase.mp hv').1 rfl
              simp [this]
            · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ v0⟩) hm
          · rw [if_neg hv1]
            refine Finset.sum_eq_zero fun v' _ => ?_
            have : ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
              intro heq
              have : (Sum.inr v : BellVar V) ∈ ({Sum.inr v0, Sum.inr v1} : Finset (BellVar V)) := by
                rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at this
              rcases this with rfl | rfl
              · exact hv0 rfl
              · exact hv1 rfl
            simp [this]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), if_pos rfl]
      rw [Finset.sum_eq_single v1]
      · rw [if_neg hne01.symm, if_pos rfl, hBB_symm v1 v0]; ring
      · intro v hv hv1; rw [if_neg (Finset.mem_erase.mp hv).1, if_neg hv1]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ v1⟩) hm
    rw [hsum4] at h
    linarith
  have h_AB : ∀ u0 v0 : V, graphLaplacian H u0 v0 + 2 * AB u0 v0 = 0 := by
    intro u0 v0
    have h := hzero {Sum.inl u0, Sum.inr v0}
    dsimp only [coeffF] at h
    have hcardT : ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)).card = 2 :=
      Finset.card_pair Sum.inl_ne_inr
    have hne0 : ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ ∅ := by
      intro heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_empty] at this; omega
    have hne1 : ∀ u : V, ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u} := by
      intro u heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne2 : ∀ v : V, ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inr v} := by
      intro v heq; have := congr_arg Finset.card heq; rw [hcardT, Finset.card_singleton] at this; omega
    have hne3 : ∀ u u' : V, ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inl u'} := by
      intro u u' heq
      have : (Sum.inr v0 : BellVar V) ∈ ({Sum.inl u, Sum.inl u'} : Finset (BellVar V)) := by rw [← heq]; simp
      simp at this
    have hne4 : ∀ v v' : V, ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inr v, Sum.inr v'} := by
      intro v v' heq
      have : (Sum.inl u0 : BellVar V) ∈ ({Sum.inr v, Sum.inr v'} : Finset (BellVar V)) := by rw [← heq]; simp
      simp at this
    simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte, Finset.sum_const_zero, sub_zero] at h
    have hsum5 : ∑ u : V, ∑ v : V,
        (if ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) = {Sum.inl u, Sum.inr v}
          then graphLaplacian H u v + 2 * AB u v else 0) =
        graphLaplacian H u0 v0 + 2 * AB u0 v0 := by
      rw [Finset.sum_eq_single u0]
      · rw [Finset.sum_eq_single v0]
        · simp
        · intro v _ hv
          have : ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u0, Sum.inr v} := by
            intro heq
            have : (Sum.inr v : BellVar V) ∈ ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) := by
              rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or] at this
            exact hv this
          simp [this]
        · intro hv; exact absurd (Finset.mem_univ v0) hv
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        have : ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) ≠ {Sum.inl u, Sum.inr v} := by
          intro heq
          have : (Sum.inl u : BellVar V) ∈ ({Sum.inl u0, Sum.inr v0} : Finset (BellVar V)) := by
            rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at this
          exact hu this
        simp [this]
      · intro hu; exact absurd (Finset.mem_univ u0) hu
    rw [hsum5] at h
    linarith
  -- Construct the lifted `NCSoS_2` certificate!
  refine ⟨ps.map liftBellDeg1, ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
    exact ncDeg_liftBellDeg1 p
  · have hnc_expand :
        ((ps.map liftBellDeg1).map (fun q => bellStar q * q)).sum =
        C0 • (1 : BellAlg V) +
        (∑ u : V, (CA u) • (bellA u * bellA u)) +
        (∑ v : V, (CB v) • (bellB v * bellB v)) +
        (∑ u : V, (2 * cA u) • bellA u) +
        (∑ v : V, (2 * cB v) • bellB v) +
        (∑ u : V, ∑ u' ∈ Finset.univ.erase u, (AA u u') • (bellA u * bellA u')) +
        (∑ v : V, ∑ v' ∈ Finset.univ.erase v, (BB v v') • (bellB v * bellB v')) +
        (∑ u : V, ∑ v : V, (AB u v) • (bellA u * bellB v + bellB v * bellA u)) := by
      rw [List.map_map]
      have hgen : ∀ l : List (BellCommAlg V),
          (l.map (fun p => bellStar (liftBellDeg1 p) * liftBellDeg1 p)).sum =
          ((l.map fun p => p.coeff 0 ^ 2).sum) • (1 : BellAlg V) +
          (∑ u : V, ((l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) ^ 2).sum) • (bellA u * bellA u)) +
          (∑ v : V, ((l.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) ^ 2).sum) • (bellB v * bellB v)) +
          (∑ u : V, (2 * (l.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inl u) 1)).sum) • bellA u) +
          (∑ v : V, (2 * (l.map fun p => p.coeff 0 * p.coeff (Finsupp.single (Sum.inr v) 1)).sum) • bellB v) +
          (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
            ((l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) *
              p.coeff (Finsupp.single (Sum.inl u') 1)).sum) • (bellA u * bellA u')) +
          (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
            ((l.map fun p => p.coeff (Finsupp.single (Sum.inr v) 1) *
              p.coeff (Finsupp.single (Sum.inr v') 1)).sum) • (bellB v * bellB v')) +
          (∑ u : V, ∑ v : V,
            ((l.map fun p => p.coeff (Finsupp.single (Sum.inl u) 1) *
              p.coeff (Finsupp.single (Sum.inr v) 1)).sum) • (bellA u * bellB v + bellB v * bellA u)) := by
        intro l
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hsingle : bellStar (liftBellDeg1 p) * liftBellDeg1 p =
              (p.coeff 0 ^ 2) • (1 : BellAlg V) +
              (∑ u : V, (p.coeff (Finsupp.single (Sum.inl u) 1) ^ 2) • (bellA u * bellA u)) +
              (∑ v : V, (p.coeff (Finsupp.single (Sum.inr v) 1) ^ 2) • (bellB v * bellB v)) +
              (∑ u : V, (2 * (p.coeff 0 * p.coeff (Finsupp.single (Sum.inl u) 1))) • bellA u) +
              (∑ v : V, (2 * (p.coeff 0 * p.coeff (Finsupp.single (Sum.inr v) 1))) • bellB v) +
              (∑ u : V, ∑ u' ∈ Finset.univ.erase u,
                (p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inl u') 1)) •
                  (bellA u * bellA u')) +
              (∑ v : V, ∑ v' ∈ Finset.univ.erase v,
                (p.coeff (Finsupp.single (Sum.inr v) 1) * p.coeff (Finsupp.single (Sum.inr v') 1)) •
                  (bellB v * bellB v')) +
              (∑ u : V, ∑ v : V,
                (p.coeff (Finsupp.single (Sum.inl u) 1) * p.coeff (Finsupp.single (Sum.inr v) 1)) •
                  (bellA u * bellB v + bellB v * bellA u)) := by
            rw [bellStar_liftBellDeg1]
            unfold liftBellDeg1
            set c := p.coeff 0
            set a : V → ℝ := fun u => p.coeff (Finsupp.single (Sum.inl u) 1)
            set b : V → ℝ := fun v => p.coeff (Finsupp.single (Sum.inr v) 1)
            set SA : BellAlg V := ∑ u : V, a u • bellA u
            set SB : BellAlg V := ∑ v : V, b v • bellB v
            have h1 : (c • (1 : BellAlg V) + SA + SB) * (c • (1 : BellAlg V) + SA + SB) =
                (c ^ 2) • (1 : BellAlg V) +
                (c • SA + SA * (c • (1 : BellAlg V))) +
                (c • SB + SB * (c • (1 : BellAlg V))) +
                SA * SA + SB * SB + (SA * SB + SB * SA) := by
              simp only [add_mul, mul_add, smul_mul_assoc, one_mul, smul_smul, sq]
              abel
            have h2 : c • SA + SA * (c • (1 : BellAlg V)) = ∑ u : V, (2 * (c * a u)) • bellA u := by
              simp only [mul_smul_comm, mul_one, SA, Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [smul_smul, ← add_smul, two_mul]
            have h3 : c • SB + SB * (c • (1 : BellAlg V)) = ∑ v : V, (2 * (c * b v)) • bellB v := by
              simp only [mul_smul_comm, mul_one, SB, Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [smul_smul, ← add_smul, two_mul]
            have h4 : SA * SA = (∑ u : V, (a u ^ 2) • (bellA u * bellA u)) +
                ∑ u : V, ∑ u' ∈ Finset.univ.erase u, (a u * a u') • (bellA u * bellA u') := by
              have hmul : SA * SA = ∑ u : V, ∑ u' : V, (a u * a u') • (bellA u * bellA u') := by
                dsimp only [SA]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u' _ => ?_
                rw [smul_mul_smul_comm]
              rw [hmul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), sq]
            have h5 : SB * SB = (∑ v : V, (b v ^ 2) • (bellB v * bellB v)) +
                ∑ v : V, ∑ v' ∈ Finset.univ.erase v, (b v * b v') • (bellB v * bellB v') := by
              have hmul : SB * SB = ∑ v : V, ∑ v' : V, (b v * b v') • (bellB v * bellB v') := by
                dsimp only [SB]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v' _ => ?_
                rw [smul_mul_smul_comm]
              rw [hmul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), sq]
            have h6 : SA * SB + SB * SA =
                ∑ u : V, ∑ v : V, (a u * b v) • (bellA u * bellB v + bellB v * bellA u) := by
              have hSA : SA * SB = ∑ u : V, ∑ v : V, (a u * b v) • (bellA u * bellB v) := by
                dsimp only [SA, SB]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => smul_mul_smul_comm ..
              have hSB : SB * SA = ∑ u : V, ∑ v : V, (a u * b v) • (bellB v * bellA u) := by
                dsimp only [SA, SB]
                rw [Finset.sum_mul]
                have htmp : ∑ v : V, b v • bellB v * ∑ u : V, a u • bellA u =
                    ∑ v : V, ∑ u : V, (a u * b v) • (bellB v * bellA u) := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun u _ => by
                    rw [smul_mul_smul_comm, mul_comm (b v) (a u)]
                rw [htmp, Finset.sum_comm]
              rw [hSA, hSB, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by rw [smul_add]
            rw [h1, h2, h3, h4, h5, h6]
            abel
          rw [hsingle]
          simp only [mul_add, add_smul, Finset.sum_add_distrib]
          abel
      exact hgen ps
    rw [hnc_expand]
    have hz1 : ∑ u : V, (2 * cA u) • bellA u = 0 :=
      Finset.sum_eq_zero fun u _ => by simp [h_cA u]
    have hz2 : ∑ v : V, (2 * cB v) • bellB v = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [h_cB v]
    have hz3 : ∑ u : V, ∑ u' ∈ Finset.univ.erase u, (AA u u') • (bellA u * bellA u') = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun u' hu' => by
        simp [h_AA u u' (Finset.mem_erase.mp hu').1.symm]
    have hz4 : ∑ v : V, ∑ v' ∈ Finset.univ.erase v, (BB v v') • (bellB v * bellB v') = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun v' hv' => by
        simp [h_BB v v' (Finset.mem_erase.mp hv').1.symm]
    rw [hz1, hz2, hz3, hz4, add_zero, add_zero, add_zero, add_zero]
    have hresid :
        γ • (1 : BellAlg V) - bellOpNC H -
          (C0 • (1 : BellAlg V) + (∑ u : V, (CA u) • (bellA u * bellA u)) +
            (∑ v : V, (CB v) • (bellB v * bellB v)) +
            (∑ u : V, ∑ v : V, (AB u v) • (bellA u * bellB v + bellB v * bellA u))) =
        (∑ u : V, (-(CA u)) • (bellA u * bellA u - 1)) +
        (∑ v : V, (-(CB v)) • (bellB v * bellB v - 1)) +
        (∑ u : V, ∑ v : V, (AB u v) • (bellA u * bellB v - bellB v * bellA u)) := by
      have hbell_eq : bellOpNC H =
          -(∑ u : V, ∑ v : V, (2 * AB u v) • (bellA u * bellB v)) := by
        unfold bellOpNC
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← neg_smul]
        congr 1
        linarith [h_AB u v]
      have hgamma_eq : γ • (1 : BellAlg V) =
          C0 • (1 : BellAlg V) + (∑ u : V, CA u • (1 : BellAlg V)) +
            (∑ v : V, CB v • (1 : BellAlg V)) := by
        rw [h_const, add_smul, add_smul, Finset.sum_smul, Finset.sum_smul]
      have hsumA : ∑ u : V, (-(CA u)) • (bellA u * bellA u - 1) =
          (∑ u : V, CA u • (1 : BellAlg V)) - ∑ u : V, CA u • (bellA u * bellA u) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => by rw [neg_smul, smul_sub]; abel
      have hsumB : ∑ v : V, (-(CB v)) • (bellB v * bellB v - 1) =
          (∑ v : V, CB v • (1 : BellAlg V)) - ∑ v : V, CB v • (bellB v * bellB v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by rw [neg_smul, smul_sub]; abel
      have hsumAB : ∑ u : V, ∑ v : V, (AB u v) • (bellA u * bellB v - bellB v * bellA u) =
          (∑ u : V, ∑ v : V, (2 * AB u v) • (bellA u * bellB v)) -
          (∑ u : V, ∑ v : V, (AB u v) • (bellA u * bellB v + bellB v * bellA u)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          rw [two_mul, add_smul, smul_add, smul_sub]
          abel
      rw [hbell_eq, hgamma_eq, hsumA, hsumB, hsumAB]
      abel
    rw [hresid]
    refine inTwoSidedIdeal_add (inTwoSidedIdeal_add ?_ ?_) ?_
    · refine inTwoSidedIdeal_sum Finset.univ _ fun u _ =>
        inTwoSidedIdeal_smul_gen (Or.inl (Or.inl ⟨u, rfl⟩)) _
    · refine inTwoSidedIdeal_sum Finset.univ _ fun v _ =>
        inTwoSidedIdeal_smul_gen (Or.inl (Or.inr ⟨v, rfl⟩)) _
    · refine inTwoSidedIdeal_sum Finset.univ _ fun u _ =>
        inTwoSidedIdeal_sum Finset.univ _ fun v _ =>
          inTwoSidedIdeal_smul_gen (Or.inr ⟨u, v, rfl⟩) _

lemma hasCSoS_mono {V : Type*} [Fintype V] {H : SimpleGraph V} {γ : ℝ} {r1 r2 : ℕ}
    (h12 : r1 ≤ r2) (h : HasCSoS H γ r1) : HasCSoS H γ r2 := by
  rcases h with ⟨ps, hdeg, hid⟩
  exact ⟨ps, fun p hp => le_trans (hdeg p hp) h12, hid⟩

/-- **Lemma 5.1(1) proved:**
    `(HasCSoS H γ 1 → HasNCSoS H γ 1) ∧ (γ < betaQ H → 4 ≤ dCSoS H γ)`. -/
theorem lem_5_1_1_sos2_to_ncsos2_proved {V : Type*} [Fintype V]
    (H : SimpleGraph V) (γ : ℝ) :
    (HasCSoS H γ 1 → HasNCSoS H γ 1) ∧
    (γ < betaQ H → (4 : WithTop ℕ) ≤ dCSoS H γ) := by
  refine ⟨hasNCSoS_one_of_hasCSoS_one H γ, fun hγ => ?_⟩
  unfold dCSoS
  refine le_sInf ?_
  rintro d ⟨r, rfl, hcr⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r ≤ 1 := by omega
    have hnc := hasNCSoS_one_of_hasCSoS_one H γ (hasCSoS_mono hr1 hcr)
    linarith [betaQ_le_of_hasNCSoS hnc]
  exact_mod_cast (show 4 ≤ 2 * r by omega)

end ProofComplexity.Proofs.XORBell
