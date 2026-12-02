/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.XORBell
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Basic Section 5 Identities and Reductions (`XORBell/BasicIdentities.lean`)

Proves:
1. `mem_boolCubeIdeal_iff_eval_bool`: discrete Fourier characterization of `boolCubeIdeal ι`.
2. `sec_5_beta_c_eq_4_maxcut_proved`: `β_C(H) = 4 MaxCut(H)` for every finite simple graph `H`.
3. `lem_5_1_2_odd_cycle_sos4_proved`: exact `(2m - 1)`-square `SoS_4` odd-cycle triangulation.
4. `sec_5_explicit_s2_sos6_proved`: explicit 5-variable degree-6 SoS identity (`s = 2`).
-/

open scoped Classical

namespace ProofComplexity.Proofs.XORBell

open ProofComplexity.XORBell

/-! ### 1. Discrete Fourier Characterization of `boolCubeIdeal` -/

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Evaluation at any `{±1}`-point vanishes on `boolCubeIdeal ι`. -/
lemma eval_eq_zero_of_mem_boolCubeIdeal {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p ∈ boolCubeIdeal ι) (f : ι → Bool) :
    MvPolynomial.eval (boolSign ∘ f) p = 0 := by
  refine Submodule.span_induction (s := { q | ∃ i : ι, q = (MvPolynomial.X i) ^ 2 - 1 })
    (p := fun q _ => MvPolynomial.eval (boolSign ∘ f) q = 0) ?_ ?_ ?_ ?_ hp
  · rintro q ⟨i, rfl⟩
    simp [boolSign_sq]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- Reduce a monomial's exponent vector modulo `2` to a `Finset ι`. -/
noncomputable def oddSupport {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) : Finset ι :=
  Finset.univ.filter (fun i => m i % 2 = 1)

/-- Multilinear reduction of a polynomial `p ∈ ℝ[x_i : i ∈ ι]` modulo `⟨x_i^2 - 1⟩`. -/
noncomputable def mlReduce {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  p.support.sum fun m => MvPolynomial.C (p.coeff m) * ∏ i ∈ oddSupport m, MvPolynomial.X i

/-- In the quotient `ℝ[x] / boolCubeIdeal ι`, `X i ^ 2 = 1`. -/
lemma quotient_X_sq {ι : Type*} (i : ι) :
    (Ideal.Quotient.mk (boolCubeIdeal ι) (MvPolynomial.X i)) ^ 2 = 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk (boolCubeIdeal ι)), ← map_sub]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma quotient_X_pow_mod_two {ι : Type*} (i : ι) (k : ℕ) :
    (Ideal.Quotient.mk (boolCubeIdeal ι) (MvPolynomial.X i)) ^ k =
      (Ideal.Quotient.mk (boolCubeIdeal ι) (MvPolynomial.X i)) ^ (k % 2) := by
  have hsq : (Ideal.Quotient.mk (boolCubeIdeal ι) (MvPolynomial.X i)) ^ 2 = 1 := quotient_X_sq i
  conv_lhs => rw [← Nat.div_add_mod k 2]
  rw [pow_add, pow_mul, hsq, one_pow, one_mul]

/-- Every polynomial is congruent to its multilinear reduction modulo `boolCubeIdeal ι`. -/
lemma sub_mlReduce_mem_boolCubeIdeal {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    p - mlReduce p ∈ boolCubeIdeal ι := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  set π := Ideal.Quotient.mk (boolCubeIdeal ι)
  conv_lhs => rw [p.as_sum]
  rw [mlReduce, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul]
  congr 1
  rw [Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _)]
  rw [map_prod, map_prod]
  have h1 : ∀ i : ι, π ((MvPolynomial.X i) ^ (m i)) = π (MvPolynomial.X i) ^ (m i % 2) := by
    intro i
    rw [map_pow, quotient_X_pow_mod_two]
  simp_rw [h1]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => m i % 2 = 1)]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬m i % 2 = 1), π (MvPolynomial.X i) ^ (m i % 2) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hm : m i % 2 = 0 := by
      have hne : m i % 2 ≠ 1 := (Finset.mem_filter.mp hi).2
      omega
    simp [hm]
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hm : m i % 2 = 1 := (Finset.mem_filter.mp hi).2
  simp [hm]

/-- Discrete Fourier orthogonality of parity characters on `{±1}^ι`. -/
lemma sum_boolSign_prod_mul {ι : Type*} [Fintype ι] (S T : Finset ι) :
    ∑ f : ι → Bool, (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i)) =
      if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with hST
  · subst hST
    have h1 : ∀ f : ι → Bool, (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ S, boolSign (f i)) = 1 := by
      intro f
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => boolSign_mul_self (f i)
    simp [h1]
  · have hsymm : ∃ j : ι, (j ∈ S ∧ j ∉ T) ∨ (j ∈ T ∧ j ∉ S) := by
      by_contra h
      push_neg at h
      apply hST
      ext j
      exact ⟨fun hj => (h j).1 hj, fun hj => (h j).2 hj⟩
    obtain ⟨j, hj⟩ := hsymm
    let flip : (ι → Bool) → (ι → Bool) := fun f => Function.update f j (!(f j))
    have hflip_inv : Function.Involutive flip := by
      intro f
      ext i
      by_cases hi : i = j
      · subst hi; simp [flip]
      · simp [flip, hi]
    let e : (ι → Bool) ≃ (ι → Bool) := hflip_inv.toPerm flip
    have hneg : ∀ f : ι → Bool,
        (∏ i ∈ S, boolSign (flip f i)) * (∏ i ∈ T, boolSign (flip f i)) =
        -((∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i))) := by
      intro f
      rcases hj with ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩
      · have hS : ∏ i ∈ S, boolSign (flip f i) = -(∏ i ∈ S, boolSign (f i)) := by
          rw [← Finset.mul_prod_erase S _ hjS, ← Finset.mul_prod_erase S _ hjS]
          have h1 : boolSign (flip f j) = -boolSign (f j) := by simp [flip, boolSign_not]
          have h2 : ∏ i ∈ S.erase j, boolSign (flip f i) = ∏ i ∈ S.erase j, boolSign (f i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [flip, hij]
          rw [h1, h2, neg_mul]
        have hT : ∏ i ∈ T, boolSign (flip f i) = ∏ i ∈ T, boolSign (f i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hjT (h ▸ hi)
          simp [flip, hij]
        rw [hS, hT, neg_mul]
      · have hT : ∏ i ∈ T, boolSign (flip f i) = -(∏ i ∈ T, boolSign (f i)) := by
          rw [← Finset.mul_prod_erase T _ hjT, ← Finset.mul_prod_erase T _ hjT]
          have h1 : boolSign (flip f j) = -boolSign (f j) := by simp [flip, boolSign_not]
          have h2 : ∏ i ∈ T.erase j, boolSign (flip f i) = ∏ i ∈ T.erase j, boolSign (f i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [flip, hij]
          rw [h1, h2, neg_mul]
        have hS : ∏ i ∈ S, boolSign (flip f i) = ∏ i ∈ S, boolSign (f i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hjS (h ▸ hi)
          simp [flip, hij]
        rw [hS, hT, mul_neg]
    have hsum : ∑ f : ι → Bool, (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i)) =
        -(∑ f : ι → Bool, (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i))) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      simp_rw [e, Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib]
    linarith

/-- Multilinear coefficient of `∏_{i ∈ S} X i` in `mlReduce p`. -/
noncomputable def mlCoeff {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) (S : Finset ι) : ℝ :=
  ∑ m ∈ p.support.filter (fun m => oddSupport m = S), p.coeff m

lemma mlReduce_eq_sum_mlCoeff {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    mlReduce p = ∑ S : Finset ι, MvPolynomial.C (mlCoeff p S) * ∏ i ∈ S, MvPolynomial.X i := by
  rw [mlReduce]
  have hpart : p.support = Finset.biUnion (Finset.univ : Finset (Finset ι))
      (fun S => p.support.filter (fun m => oddSupport m = S)) := by
    ext m
    simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [mlCoeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  · intro S1 _ S2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)

/-- Discrete Fourier inversion: `p ∈ boolCubeIdeal ι ↔ p` vanishes on `{±1}^ι`. -/
theorem mem_boolCubeIdeal_iff_eval_bool {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    p ∈ boolCubeIdeal ι ↔ ∀ f : ι → Bool, MvPolynomial.eval (boolSign ∘ f) p = 0 := by
  constructor
  · exact eval_eq_zero_of_mem_boolCubeIdeal
  · intro hzero
    have hsub := sub_mlReduce_mem_boolCubeIdeal p
    have hml_zero : ∀ f : ι → Bool, MvPolynomial.eval (boolSign ∘ f) (mlReduce p) = 0 := by
      intro f
      have h1 := eval_eq_zero_of_mem_boolCubeIdeal hsub f
      rw [map_sub, hzero f, zero_sub, neg_eq_zero] at h1
      exact h1
    have hcoeff : ∀ T : Finset ι, mlCoeff p T = 0 := by
      intro T
      have hsum : ∑ f : ι → Bool,
          MvPolynomial.eval (boolSign ∘ f) (mlReduce p) * (∏ i ∈ T, boolSign (f i)) = 0 := by
        simp [hml_zero]
      rw [mlReduce_eq_sum_mlCoeff] at hsum
      have hexp : ∑ f : ι → Bool,
          (MvPolynomial.eval (boolSign ∘ f)
            (∑ S : Finset ι, MvPolynomial.C (mlCoeff p S) * ∏ i ∈ S, MvPolynomial.X i)) *
            (∏ i ∈ T, boolSign (f i)) =
          (2 : ℝ) ^ Fintype.card ι * mlCoeff p T := by
        simp_rw [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
          Function.comp_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ S : Finset ι,
            ∑ f : ι → Bool,
              mlCoeff p S * (∏ i ∈ S, boolSign (f i)) * (∏ i ∈ T, boolSign (f i)) =
            mlCoeff p S * (if S = T then (2 : ℝ) ^ Fintype.card ι else 0) := by
          intro S
          simp_rw [mul_assoc, ← Finset.mul_sum, sum_boolSign_prod_mul]
        simp_rw [hterm]
        rw [Finset.sum_eq_single T]
        · simp [mul_comm]
        · intro S _ hne; simp [hne]
        · intro hT; exact absurd (Finset.mem_univ T) hT
      rw [hexp] at hsum
      have hpos : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hsum).resolve_left hpos
    have hml0 : mlReduce p = 0 := by
      rw [mlReduce_eq_sum_mlCoeff]
      simp [hcoeff]
    simpa [hml0] using hsub

/-! ### 2. `sec_5_beta_c_eq_4_maxcut`: `β_C(H) = 4 MaxCut(H)` -/

/-- The Laplacian bilinear form equals the sum over undirected edges of `(x_u - x_v)(y_u - y_v)`. -/
lemma classicalBellVal_eq_edge_sum {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x y : V → Bool) :
    classicalBellVal H x y =
      ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v => (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)),
          fun u v => by ring⟩ e := by
  have hdouble :
      2 * (∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v => (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)),
          fun u v => by ring⟩ e) =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u),
        (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)) := by
    have hcard : ∀ u v : V, H.Adj u v →
        (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2 ∧ s(p.1, p.2) = s(u, v))).card = 2 := by
      intro u v huv
      have hne : u ≠ v := H.ne_of_adj huv
      have heq : Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2 ∧ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨H.symm.symm _ _ huv, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair]
      intro h
      exact hne (congr_arg Prod.fst h)
    let f : V × V → ℝ := fun p =>
      (boolSign (x p.1) - boolSign (x p.2)) * (boolSign (y p.1) - boolSign (y p.2))
    let g : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v => (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)),
        fun u v => by ring⟩
    have hpair : ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u), f (u, v) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2), f p := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    rw [hpair]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2))
      (t := H.edgeFinset)
      (g := fun p : V × V => s(p.1, p.2))
      (f := f)
      (fun p hp => by
        rw [SimpleGraph.mem_edgeFinset]
        exact (Finset.mem_filter.mp hp).2)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hconst : ∀ p ∈ (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).filter
          (fun p => s(p.1, p.2) = s(u, v)), f p = g s(u, v) := by
        intro p hp
        have h1 : s(p.1, p.2) = s(u, v) := (Finset.mem_filter.mp hp).2
        have h2 : f p = g s(p.1, p.2) := rfl
        rw [h2, h1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).filter
          (fun p => s(p.1, p.2) = s(u, v)) =
          Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2 ∧ s(p.1, p.2) = s(u, v)) := by
        ext p; simp
      rw [hfilt, hcard u v huv]
      norm_cast
  have hrhs : ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u),
        (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)) =
      2 * classicalBellVal H x y := by
    have hterm : ∀ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u),
        (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)) =
      (Finset.univ.filter (H.Adj u)).card * (boolSign (x u) * boolSign (y u)) +
      (∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x v) * boolSign (y v)) -
      (∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x u) * boolSign (y v)) -
      (∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x v) * boolSign (y u)) := by
      intro u
      have hexp : ∀ v, (boolSign (x u) - boolSign (x v)) * (boolSign (y u) - boolSign (y v)) =
          boolSign (x u) * boolSign (y u) + boolSign (x v) * boolSign (y v) -
          boolSign (x u) * boolSign (y v) - boolSign (x v) * boolSign (y u) := by
        intro v; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsym1 : ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x v) * boolSign (y v) =
        ∑ u : V, ((Finset.univ.filter (H.Adj u)).card : ℝ) * (boolSign (x u) * boolSign (y u)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hadj : ∀ u : V, H.Adj u v ↔ H.Adj v u := fun u => H.adj_comm u v
      simp_rw [hadj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsym2 : ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x v) * boolSign (y u) =
        ∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x u) * boolSign (y v) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp [H.adj_comm]
    rw [hsym1, hsym2]
    have hbell : classicalBellVal H x y =
        (∑ u : V, ((Finset.univ.filter (H.Adj u)).card : ℝ) * (boolSign (x u) * boolSign (y u))) -
        (∑ u : V, ∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x u) * boolSign (y v)) := by
      unfold classicalBellVal graphLaplacian
      simp_rw [Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hdiag : boolSign (x u) * (if u = u then ((Finset.univ.filter (H.Adj u)).card : ℝ)
          else if H.Adj u u then -1 else 0) * boolSign (y u) =
          ((Finset.univ.filter (H.Adj u)).card : ℝ) * (boolSign (x u) * boolSign (y u)) := by
        simp; ring
      rw [hdiag]
      have hoff : ∑ v ∈ Finset.univ.erase u,
          boolSign (x u) * (if u = v then ((Finset.univ.filter (H.Adj u)).card : ℝ)
            else if H.Adj u v then -1 else 0) * boolSign (y v) =
          -(∑ v ∈ Finset.univ.filter (H.Adj u), boolSign (x u) * boolSign (y v)) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        have hu0 : (if H.Adj u u then -(boolSign (x u) * boolSign (y u)) else 0) = 0 := by
          simp [H.loopless.irrefl]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hu0, zero_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        simp only [hne, ↓reduceIte]
        split_ifs <;> ring
      rw [hoff, sub_eq_add_neg]
    rw [hbell]
    ring
  linarith

lemma classicalBellVal_diag {V : Type*} [Fintype V] (H : SimpleGraph V) (x : V → Bool) :
    classicalBellVal H x x = 4 * (cutSize H x : ℝ) := by
  rw [classicalBellVal_eq_edge_sum, cutSize]
  have hterm : ∀ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun u v => (boolSign (x u) - boolSign (x v)) * (boolSign (x u) - boolSign (x v)),
        fun u v => by ring⟩ e =
      if Sym2.lift ⟨fun u v => x u ≠ x v, fun _ _ => by simp [ne_comm]⟩ e then (4 : ℝ) else 0 := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      by_cases hu : x u = true <;> by_cases hv : x v = true <;> simp [hu, hv, boolSign] <;> norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma classicalBellVal_le_diag_avg {V : Type*} [Fintype V] (H : SimpleGraph V) (x y : V → Bool) :
    classicalBellVal H x y ≤ (classicalBellVal H x x + classicalBellVal H y y) / 2 := by
  have h2 : 2 * classicalBellVal H x y ≤ classicalBellVal H x x + classicalBellVal H y y := by
    rw [classicalBellVal_eq_edge_sum, classicalBellVal_eq_edge_sum, classicalBellVal_eq_edge_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      nlinarith [sq_nonneg ((boolSign (x u) - boolSign (x v)) - (boolSign (y u) - boolSign (y v)))]
  linarith

/-- **Section 5 in-text identity proved:** `β_C(H) = 4 MaxCut(H)`. -/
theorem sec_5_beta_c_eq_4_maxcut_proved {V : Type*} [Fintype V] (H : SimpleGraph V) :
    betaC H = 4 * (maxCut H : ℝ) := by
  unfold betaC
  have hne : ({ val : ℝ | ∃ x y : V → Bool, val = classicalBellVal H x y }).Nonempty :=
    ⟨classicalBellVal H (fun _ => false) (fun _ => false), fun _ => false, fun _ => false, rfl⟩
  have hle : ∀ val ∈ { val : ℝ | ∃ x y : V → Bool, val = classicalBellVal H x y },
      val ≤ 4 * (maxCut H : ℝ) := by
    rintro _ ⟨x, y, rfl⟩
    have h1 := classicalBellVal_le_diag_avg H x y
    rw [classicalBellVal_diag, classicalBellVal_diag] at h1
    have hx : (cutSize H x : ℝ) ≤ (maxCut H : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun f : V → Bool => cutSize H f) (Finset.mem_univ x)
    have hy : (cutSize H y : ℝ) ≤ (maxCut H : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun f : V → Bool => cutSize H f) (Finset.mem_univ y)
    linarith
  have hmem : (4 * (maxCut H : ℝ)) ∈ { val : ℝ | ∃ x y : V → Bool, val = classicalBellVal H x y } := by
    obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (V → Bool)))
      ⟨fun _ => false, Finset.mem_univ _⟩ (fun f : V → Bool => cutSize H f)
    refine ⟨x0, x0, ?_⟩
    rw [classicalBellVal_diag]
    congr 1
    unfold maxCut
    exact_mod_cast hx0
  exact le_antisymm (csSup_le hne hle) (le_csSup ⟨4 * (maxCut H : ℝ), hle⟩ hmem)

/-! ### 3. `lem_5_1_2_odd_cycle_sos4`: Exact Odd-Cycle `SoS_4` Triangulation -/

/-- **Lemma 5.1(2) proved:** Exact `(2m - 1)`-square `SoS_4` odd-cycle triangulation identity. -/
theorem lem_5_1_2_odd_cycle_sos4_proved (m : ℕ) (hm : 1 ≤ m) :
    let x : ZMod (2 * m + 1) → MvPolynomial (ZMod (2 * m + 1)) ℝ := MvPolynomial.X
    ((∑ k : ZMod (2 * m + 1), (1 + x k * x (k + 1))) - MvPolynomial.C 2) -
      (MvPolynomial.C (1 / 4 : ℝ) *
        ∑ k ∈ Finset.Icc 1 (2 * m - 1),
          ((x 0 + MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * x (k : ZMod (2 * m + 1))) *
           (x (k : ZMod (2 * m + 1)) + x ((k + 1 : ℕ) : ZMod (2 * m + 1)))) ^ 2) ∈
      boolCubeIdeal (ZMod (2 * m + 1)) := by
  intro x
  rw [mem_boolCubeIdeal_iff_eval_bool]
  intro f
  set y : ZMod (2 * m + 1) → ℝ := fun k => boolSign (f k)
  have hy : ∀ k : ZMod (2 * m + 1), y k ^ 2 = 1 := fun k => boolSign_sq (f k)
  let c : ℕ → ℝ := fun k => (-1 : ℝ) ^ (k - 1) * y 0 * y (k : ZMod (2 * m + 1))
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * m - 1),
      (1 / 4 : ℝ) *
        ((y 0 + (-1 : ℝ) ^ (k - 1) * y (k : ZMod (2 * m + 1))) *
         (y (k : ZMod (2 * m + 1)) + y ((k + 1 : ℕ) : ZMod (2 * m + 1)))) ^ 2 =
      1 + y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1)) + c k - c (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsign_sq : ((-1 : ℝ) ^ (k - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsign_step : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', pow_succ]
      ring
    have hy0 := hy 0
    have hyk := hy (k : ZMod (2 * m + 1))
    have hyk1 := hy ((k + 1 : ℕ) : ZMod (2 * m + 1))
    dsimp only [c]
    simp only [Nat.add_sub_cancel, hsign_step]
    set s0 := y 0
    set sk := y (k : ZMod (2 * m + 1))
    set sk1 := y ((k + 1 : ℕ) : ZMod (2 * m + 1))
    set sg := (-1 : ℝ) ^ (k - 1)
    calc (1 / 4 : ℝ) * ((s0 + sg * sk) * (sk + sk1)) ^ 2
        = (1 / 4 : ℝ) * (s0 ^ 2 + 2 * sg * s0 * sk + sg ^ 2 * sk ^ 2) *
            (sk ^ 2 + 2 * sk * sk1 + sk1 ^ 2) := by ring
      _ = (1 / 4 : ℝ) * (1 + 2 * sg * s0 * sk + 1 * 1) * (1 + 2 * sk * sk1 + 1) := by
          rw [hy0, hyk, hyk1, hsign_sq]
      _ = 1 + sk * sk1 + sg * s0 * sk + sg * s0 * (sk ^ 2) * sk1 := by ring
      _ = 1 + sk * sk1 + sg * s0 * sk - -sg * s0 * sk1 := by rw [hyk]; ring
  have hteles : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (c k - c (k + 1)) = c 1 - c (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      ring
  have hsum_zmod : ∀ g : ZMod (2 * m + 1) → ℝ,
      (∑ k : ZMod (2 * m + 1), g k) =
        g 0 + (∑ k ∈ Finset.Icc 1 (2 * m - 1), g (k : ZMod (2 * m + 1))) +
          g ((2 * m : ℕ) : ZMod (2 * m + 1)) := by
    intro g
    haveI : NeZero (2 * m + 1) := ⟨by omega⟩
    have hrange : (∑ k : ZMod (2 * m + 1), g k) =
        ∑ k ∈ Finset.range (2 * m + 1), g (k : ZMod (2 * m + 1)) := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro a _ b _ hab; exact ZMod.val_injective (2 * m + 1) hab
      · intro k hk
        refine ⟨(k : ZMod (2 * m + 1)), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro k _; simp [ZMod.natCast_zmod_val]
    rw [hrange, Finset.sum_range_succ]
    have hrange2m : Finset.range (2 * m) = Finset.range ((2 * m - 1) + 1) := by congr 1; omega
    rw [hrange2m, Finset.sum_range_succ']
    have hIcc : ∑ k ∈ Finset.range (2 * m - 1), g (((k + 1 : ℕ) : ZMod (2 * m + 1))) =
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), g (k : ZMod (2 * m + 1)) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hIcc]
    simp only [Nat.cast_zero]
    ring
  simp only [x, map_sub, map_add, map_mul, map_pow, map_one, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
  change ((∑ k : ZMod (2 * m + 1), (1 + y k * y (k + 1))) - 2) -
      ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * m - 1),
        ((y 0 + (-1 : ℝ) ^ (k - 1) * y (k : ZMod (2 * m + 1))) *
         (y (k : ZMod (2 * m + 1)) + y ((k + 1 : ℕ) : ZMod (2 * m + 1)))) ^ 2) = 0
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ Finset.Icc 1 (2 * m - 1),
      (1 + y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1)) + c k - c (k + 1)) =
      ((2 * m - 1 : ℕ) : ℝ) +
      (∑ k ∈ Finset.Icc 1 (2 * m - 1), y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1))) +
      (c 1 - c (2 * m)) := by
    have h1 : ∑ k ∈ Finset.Icc 1 (2 * m - 1),
        (1 + y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1)) + c k - c (k + 1)) =
        (∑ _k ∈ Finset.Icc 1 (2 * m - 1), (1 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 (2 * m - 1), y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1))) +
        (∑ k ∈ Finset.Icc 1 (2 * m - 1), (c k - c (k + 1))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hteles (2 * m - 1) (by omega)]
    have h2m : 2 * m - 1 + 1 = 2 * m := by omega
    rw [h2m, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, hsum_zmod (fun k => y k * y (k + 1))]
  have hc1 : c 1 = y 0 * y (0 + 1) := by dsimp only [c]; simp
  have hc2m : -c (2 * m) =
      y ((2 * m : ℕ) : ZMod (2 * m + 1)) * y (((2 * m : ℕ) : ZMod (2 * m + 1)) + 1) := by
    dsimp only [c]
    have hodd : (-1 : ℝ) ^ (2 * m - 1) = -1 := by
      have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
      rw [h1, pow_succ, pow_mul]; norm_num
    have hwrap : ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1 = 0 := by
      have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
      rw [Nat.cast_add, Nat.cast_one] at hself
      exact hself
    rw [hodd, hwrap]
    ring
  have hcast : ((2 * m + 1 : ℕ) : ℝ) - 2 = ((2 * m - 1 : ℕ) : ℝ) := by
    have : (2 * m - 1) + 2 = 2 * m + 1 := by omega
    have h : ((2 * m - 1 : ℕ) : ℝ) + 2 = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hstep : ∀ k ∈ Finset.Icc 1 (2 * m - 1),
      y (k : ZMod (2 * m + 1)) * y ((k : ZMod (2 * m + 1)) + 1) =
      y (k : ZMod (2 * m + 1)) * y ((k + 1 : ℕ) : ZMod (2 * m + 1)) := by
    intro k _; simp [Nat.cast_add]
  rw [Finset.sum_congr rfl hstep]
  linarith [hc1, hc2m, hcast]

/-! ### 4. `sec_5_explicit_s2_sos6`: Explicit 5-Variable Degree-6 SoS Identity -/

/-- **Section 5 explicit `s = 2` degree-6 SoS identity proved** via discrete Fourier
    characterization on `{±1}^5`. -/
theorem sec_5_explicit_s2_sos6_proved :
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
      boolCubeIdeal (Fin 5) := by
  intro x e1 e3 e2m e3m
  rw [mem_boolCubeIdeal_iff_eval_bool]
  intro f
  set s : Fin 5 → ℝ := fun i => boolSign (f i)
  have hsum5 : ∀ g : Fin 5 → ℝ, (∑ i : Fin 5, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
    intro g
    simp [Fin.sum_univ_succ]
    ring
  have hsumList : ∀ (S : Finset (Finset (Fin 5))) (L : List (Finset (Fin 5))) (g : Finset (Fin 5) → ℝ),
      L.Nodup → S = L.toFinset → ∑ T ∈ S, g T = (L.map g).sum := by
    intro S L g hnd hEq
    rw [hEq, List.sum_toFinset _ hnd]
  have hprod2 : ∀ a b : Fin 5, a ≠ b →
      ∏ i ∈ ({a, b} : Finset (Fin 5)), s i = s a * s b := fun a b h => Finset.prod_pair h
  have hprod3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      ∏ i ∈ ({a, b, c} : Finset (Fin 5)), s i = s a * s b * s c := by
    intro a b c hab hac hbc
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
  have he3_eq : ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, s i =
      s 0 * s 1 * s 2 + s 0 * s 1 * s 3 + s 0 * s 1 * s 4 + s 0 * s 2 * s 3 + s 0 * s 2 * s 4 +
      s 0 * s 3 * s 4 + s 1 * s 2 * s 3 + s 1 * s 2 * s 4 + s 1 * s 3 * s 4 + s 2 * s 3 * s 4 := by
    rw [hsumList _ [{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}] _
      (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [hprod3 0 1 2 (by decide) (by decide) (by decide),
      hprod3 0 1 3 (by decide) (by decide) (by decide), hprod3 0 1 4 (by decide) (by decide) (by decide),
      hprod3 0 2 3 (by decide) (by decide) (by decide), hprod3 0 2 4 (by decide) (by decide) (by decide),
      hprod3 0 3 4 (by decide) (by decide) (by decide), hprod3 1 2 3 (by decide) (by decide) (by decide),
      hprod3 1 2 4 (by decide) (by decide) (by decide), hprod3 1 3 4 (by decide) (by decide) (by decide),
      hprod3 2 3 4 (by decide) (by decide) (by decide)]
    ring
  have he2m0 : ∑ S ∈ (Finset.univ.erase (0 : Fin 5)).powersetCard 2, ∏ j ∈ S, s j =
      s 1 * s 2 + s 1 * s 3 + s 1 * s 4 + s 2 * s 3 + s 2 * s 4 + s 3 * s 4 := by
    rw [hsumList _ [{1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod2 1 2 (by decide), hprod2 1 3 (by decide), hprod2 1 4 (by decide),
      hprod2 2 3 (by decide), hprod2 2 4 (by decide), hprod2 3 4 (by decide)]; ring
  have he2m1 : ∑ S ∈ (Finset.univ.erase (1 : Fin 5)).powersetCard 2, ∏ j ∈ S, s j =
      s 0 * s 2 + s 0 * s 3 + s 0 * s 4 + s 2 * s 3 + s 2 * s 4 + s 3 * s 4 := by
    rw [hsumList _ [{0,2}, {0,3}, {0,4}, {2,3}, {2,4}, {3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod2 0 2 (by decide), hprod2 0 3 (by decide), hprod2 0 4 (by decide),
      hprod2 2 3 (by decide), hprod2 2 4 (by decide), hprod2 3 4 (by decide)]; ring
  have he2m2 : ∑ S ∈ (Finset.univ.erase (2 : Fin 5)).powersetCard 2, ∏ j ∈ S, s j =
      s 0 * s 1 + s 0 * s 3 + s 0 * s 4 + s 1 * s 3 + s 1 * s 4 + s 3 * s 4 := by
    rw [hsumList _ [{0,1}, {0,3}, {0,4}, {1,3}, {1,4}, {3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod2 0 1 (by decide), hprod2 0 3 (by decide), hprod2 0 4 (by decide),
      hprod2 1 3 (by decide), hprod2 1 4 (by decide), hprod2 3 4 (by decide)]; ring
  have he2m3 : ∑ S ∈ (Finset.univ.erase (3 : Fin 5)).powersetCard 2, ∏ j ∈ S, s j =
      s 0 * s 1 + s 0 * s 2 + s 0 * s 4 + s 1 * s 2 + s 1 * s 4 + s 2 * s 4 := by
    rw [hsumList _ [{0,1}, {0,2}, {0,4}, {1,2}, {1,4}, {2,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod2 0 1 (by decide), hprod2 0 2 (by decide), hprod2 0 4 (by decide),
      hprod2 1 2 (by decide), hprod2 1 4 (by decide), hprod2 2 4 (by decide)]; ring
  have he2m4 : ∑ S ∈ (Finset.univ.erase (4 : Fin 5)).powersetCard 2, ∏ j ∈ S, s j =
      s 0 * s 1 + s 0 * s 2 + s 0 * s 3 + s 1 * s 2 + s 1 * s 3 + s 2 * s 3 := by
    rw [hsumList _ [{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod2 0 1 (by decide), hprod2 0 2 (by decide), hprod2 0 3 (by decide),
      hprod2 1 2 (by decide), hprod2 1 3 (by decide), hprod2 2 3 (by decide)]; ring
  have he3m0 : ∑ S ∈ (Finset.univ.erase (0 : Fin 5)).powersetCard 3, ∏ j ∈ S, s j =
      s 1 * s 2 * s 3 + s 1 * s 2 * s 4 + s 1 * s 3 * s 4 + s 2 * s 3 * s 4 := by
    rw [hsumList _ [{1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod3 1 2 3 (by decide) (by decide) (by decide), hprod3 1 2 4 (by decide) (by decide) (by decide),
      hprod3 1 3 4 (by decide) (by decide) (by decide), hprod3 2 3 4 (by decide) (by decide) (by decide)]; ring
  have he3m1 : ∑ S ∈ (Finset.univ.erase (1 : Fin 5)).powersetCard 3, ∏ j ∈ S, s j =
      s 0 * s 2 * s 3 + s 0 * s 2 * s 4 + s 0 * s 3 * s 4 + s 2 * s 3 * s 4 := by
    rw [hsumList _ [{0,2,3}, {0,2,4}, {0,3,4}, {2,3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod3 0 2 3 (by decide) (by decide) (by decide), hprod3 0 2 4 (by decide) (by decide) (by decide),
      hprod3 0 3 4 (by decide) (by decide) (by decide), hprod3 2 3 4 (by decide) (by decide) (by decide)]; ring
  have he3m2 : ∑ S ∈ (Finset.univ.erase (2 : Fin 5)).powersetCard 3, ∏ j ∈ S, s j =
      s 0 * s 1 * s 3 + s 0 * s 1 * s 4 + s 0 * s 3 * s 4 + s 1 * s 3 * s 4 := by
    rw [hsumList _ [{0,1,3}, {0,1,4}, {0,3,4}, {1,3,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod3 0 1 3 (by decide) (by decide) (by decide), hprod3 0 1 4 (by decide) (by decide) (by decide),
      hprod3 0 3 4 (by decide) (by decide) (by decide), hprod3 1 3 4 (by decide) (by decide) (by decide)]; ring
  have he3m3 : ∑ S ∈ (Finset.univ.erase (3 : Fin 5)).powersetCard 3, ∏ j ∈ S, s j =
      s 0 * s 1 * s 2 + s 0 * s 1 * s 4 + s 0 * s 2 * s 4 + s 1 * s 2 * s 4 := by
    rw [hsumList _ [{0,1,2}, {0,1,4}, {0,2,4}, {1,2,4}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod3 0 1 2 (by decide) (by decide) (by decide), hprod3 0 1 4 (by decide) (by decide) (by decide),
      hprod3 0 2 4 (by decide) (by decide) (by decide), hprod3 1 2 4 (by decide) (by decide) (by decide)]; ring
  have he3m4 : ∑ S ∈ (Finset.univ.erase (4 : Fin 5)).powersetCard 3, ∏ j ∈ S, s j =
      s 0 * s 1 * s 2 + s 0 * s 1 * s 3 + s 0 * s 2 * s 3 + s 1 * s 2 * s 3 := by
    rw [hsumList _ [{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}] _ (by decide) (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hprod3 0 1 2 (by decide) (by decide) (by decide), hprod3 0 1 3 (by decide) (by decide) (by decide),
      hprod3 0 2 3 (by decide) (by decide) (by decide), hprod3 1 2 3 (by decide) (by decide) (by decide)]; ring
  simp only [e1, e3, e2m, e3m, x, map_sub, map_add, map_mul, map_pow, map_one, map_sum, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
  change ((∑ i : Fin 5, s i) ^ 2 - 1) -
      ((11 / 320 : ℝ) *
          ∑ i : Fin 5, (2 * s i + s i * (∑ S ∈ (Finset.univ.erase i).powersetCard 2, ∏ j ∈ S, s j) -
            (∑ S ∈ (Finset.univ.erase i).powersetCard 3, ∏ j ∈ S, s j)) ^ 2 +
        (17 / 320 : ℝ) * ((∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, ∏ i ∈ S, s i) +
          2 * ∑ i : Fin 5, s i) ^ 2) = 0
  rw [hsum5, hsum5, he3_eq, he2m0, he2m1, he2m2, he2m3, he2m4, he3m0, he3m1, he3m2, he3m3, he3m4]
  have hs : ∀ i : Fin 5, s i = 1 ∨ s i = -1 := fun i => by
    dsimp only [s, boolSign]; split_ifs <;> simp
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
    rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;>
    rcases hs 4 with h4 | h4 <;>
    (simp only [h0, h1, h2, h3, h4]; norm_num)

end ProofComplexity.Proofs.XORBell
