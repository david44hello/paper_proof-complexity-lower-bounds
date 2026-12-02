/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.XORBell
public import ProofComplexity.Proofs.XORBell.BasicIdentities
public import ProofComplexity.Proofs.XORBell.SoSLift
public import ProofComplexity.Proofs.XORBell.OddCycleFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Theorem 1.4(b): Four-Regime Growing-Degree Phase Diagram on `C_{2m+1} □ K_{2s+1}`

Proves `thm_1_4_b_cycle_clique_proved` for all `m ≥ 1` and `s ≥ 2`, given the two refereed
explicit hypotheses `GrigorievLaurentKnapsackHyp s` and `FSP16OddCliqueSoSHyp s` (used only
in Regime 2).
-/

open scoped Classical Matrix

namespace ProofComplexity.Proofs.XORBell.CycleClique

open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Proofs.XORBell

/-! ### 0. List / Finset Sum Helpers -/

lemma list_sum_toList_eq {α : Type*} (s : Finset α) (g : α → ℝ) :
    (s.toList.map g).sum = ∑ x ∈ s, g x := by
  change (s.toList.map g).sum = (s.val.map g).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma list_flatMap_map_sum {α β : Type*} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma list_eval_sq_sum {ι : Type*} (x : ι → ℝ) (l : List (MvPolynomial ι ℝ)) :
    MvPolynomial.eval x ((l.map (fun p => p ^ 2)).sum) =
      (l.map fun p => (MvPolynomial.eval x p) ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [map_add, map_pow, ih]

/-! ### 1. Exact Graph Laplacian Bilinear Form on `C_{2m+1} □ K_{2s+1}` -/

abbrev CCVert (m s : ℕ) := ZMod (2 * m + 1) × Fin (2 * s + 1)
abbrev CCGraph (m s : ℕ) := boxProd (oddCycleGraph m) (oddCliqueGraph s)

lemma zmod_one_ne_zero (m : ℕ) (hm : 1 ≤ m) : (1 : ZMod (2 * m + 1)) ≠ 0 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  intro h
  have h1 := congr_arg ZMod.val h
  have hlt : 1 < 2 * m + 1 := by omega
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hlt] at h1
  omega

lemma zmod_two_ne_zero (m : ℕ) (hm : 1 ≤ m) : (2 : ZMod (2 * m + 1)) ≠ 0 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  intro h
  have h1 := congr_arg ZMod.val h
  have hlt : 2 < 2 * m + 1 := by omega
  have h2 : (2 : ZMod (2 * m + 1)) = ((2 : ℕ) : ZMod (2 * m + 1)) := by norm_num
  rw [h2, ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at h1
  omega

lemma oddCycleGraph_neighbors (m : ℕ) (hm : 1 ≤ m) (k : ZMod (2 * m + 1)) :
    Finset.univ.filter ((oddCycleGraph m).Adj k) = {k + 1, k - 1} := by
  ext j
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, oddCycleGraph]
  constructor
  · rintro ⟨_, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  · rintro (rfl | rfl)
    · refine ⟨fun h => zmod_one_ne_zero m hm (by linear_combination -h), Or.inl rfl⟩
    · refine ⟨fun h => zmod_one_ne_zero m hm (by linear_combination h), Or.inr (by ring)⟩

lemma ccGraph_neighbors (m s : ℕ) (hm : 1 ≤ m) (k : ZMod (2 * m + 1)) (a : Fin (2 * s + 1)) :
    Finset.univ.filter ((CCGraph m s).Adj (k, a)) =
      ((Finset.univ.erase a).map ⟨fun b => (k, b), fun _ _ h => (Prod.mk.inj h).2⟩) ∪
      {(k + 1, a), (k - 1, a)} := by
  ext ⟨k', b⟩
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, CCGraph, boxProd, oddCliqueGraph, SimpleGraph.top_adj]
  constructor
  · rintro (⟨rfl, hne⟩ | ⟨rfl, hadj⟩)
    · exact Or.inl ⟨b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩, rfl⟩
    · have hmem : k' ∈ ({k + 1, k - 1} : Finset (ZMod (2 * m + 1))) := by
        rw [← oddCycleGraph_neighbors m hm k]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (⟨b', hb', hEq⟩ | (hEq | hEq))
    · have h1 := Prod.mk.inj hEq
      have hba : b' ≠ a := (Finset.mem_erase.mp hb').1
      exact Or.inl ⟨h1.1, by rw [← h1.2]; exact hba.symm⟩
    · have h1 := Prod.mk.inj hEq
      refine Or.inr ⟨h1.2.symm, ?_⟩
      rw [h1.1]
      have : k + 1 ∈ Finset.univ.filter ((oddCycleGraph m).Adj k) := by
        rw [oddCycleGraph_neighbors m hm k]; simp
      exact (Finset.mem_filter.mp this).2
    · have h1 := Prod.mk.inj hEq
      refine Or.inr ⟨h1.2.symm, ?_⟩
      rw [h1.1]
      have : k - 1 ∈ Finset.univ.filter ((oddCycleGraph m).Adj k) := by
        rw [oddCycleGraph_neighbors m hm k]; simp
      exact (Finset.mem_filter.mp this).2

lemma ccGraph_deg (m s : ℕ) (hm : 1 ≤ m) (p : CCVert m s) :
    (Finset.univ.filter ((CCGraph m s).Adj p)).card = 2 * s + 2 := by
  rcases p with ⟨k, a⟩
  have hdisj : Disjoint
      ((Finset.univ.erase a).map ⟨fun b => (k, b), fun _ _ h => (Prod.mk.inj h).2⟩)
      ({(k + 1, a), (k - 1, a)} : Finset (CCVert m s)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk] at hx1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx1 with ⟨b, ⟨hba, _⟩, rfl⟩
    rcases hx2 with h | h <;> exact hba (Prod.mk.inj h).2
  have hne_pair : ((k + 1, a) : CCVert m s) ≠ (k - 1, a) := fun h =>
    zmod_two_ne_zero m hm (by linear_combination (Prod.mk.inj h).1)
  rw [ccGraph_neighbors m s hm k a, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne_pair]
  omega

/-- Exact closed-form evaluation of `u^⊤ L(C_{2m+1} □ K_{2s+1}) v` for any `u, v : V → ℝ`. -/
lemma ccGraph_laplacian_form (m s : ℕ) (hm : 1 ≤ m) (u v : CCVert m s → ℝ) :
    ∑ p : CCVert m s, ∑ q : CCVert m s, u p * graphLaplacian (CCGraph m s) p q * v q =
      (∑ a : Fin (2 * s + 1), ∑ k : ZMod (2 * m + 1),
        (u (k, a) - u (k + 1, a)) * (v (k, a) - v (k + 1, a))) +
      (∑ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), u (k, a) * v (k, a)) -
          (∑ a : Fin (2 * s + 1), u (k, a)) * (∑ b : Fin (2 * s + 1), v (k, b)))) := by
  have hcyc : ∀ a : Fin (2 * s + 1),
      ∑ k : ZMod (2 * m + 1), (u (k, a) - u (k + 1, a)) * (v (k, a) - v (k + 1, a)) =
      ∑ k : ZMod (2 * m + 1),
        (2 * u (k, a) * v (k, a) - u (k, a) * v (k + 1, a) - u (k, a) * v (k - 1, a)) := by
    intro a
    have hexp : ∀ k : ZMod (2 * m + 1),
        (u (k, a) - u (k + 1, a)) * (v (k, a) - v (k + 1, a)) =
        u (k, a) * v (k, a) + u (k + 1, a) * v (k + 1, a) -
        u (k, a) * v (k + 1, a) - u (k + 1, a) * v (k, a) := fun k => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hshift1 : ∑ k : ZMod (2 * m + 1), u (k + 1, a) * v (k + 1, a) =
        ∑ k : ZMod (2 * m + 1), u (k, a) * v (k, a) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m + 1))) (fun k => u (k, a) * v (k, a))
    have hshift2 : ∑ k : ZMod (2 * m + 1), u (k + 1, a) * v (k, a) =
        ∑ k : ZMod (2 * m + 1), u (k, a) * v (k - 1, a) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m + 1))) (fun k => u (k, a) * v (k - 1, a))]
      refine Finset.sum_congr rfl fun k _ => by simp [add_sub_cancel_right]
    rw [hshift1, hshift2]
    have hcomb : ∀ f1 f2 f3 : ZMod (2 * m + 1) → ℝ,
        (∑ k, f1 k) + (∑ k, f1 k) - (∑ k, f2 k) - (∑ k, f3 k) =
        ∑ k, (2 * f1 k - f2 k - f3 k) := by
      intro f1 f2 f3
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simpa [mul_assoc] using hcomb (fun k => u (k, a) * v (k, a))
      (fun k => u (k, a) * v (k + 1, a)) (fun k => u (k, a) * v (k - 1, a))
  have hclq : ∀ k : ZMod (2 * m + 1),
      (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), u (k, a) * v (k, a)) -
        (∑ a : Fin (2 * s + 1), u (k, a)) * (∑ b : Fin (2 * s + 1), v (k, b))) =
      ∑ a : Fin (2 * s + 1),
        (((2 * s : ℕ) : ℝ) * u (k, a) * v (k, a) -
          ∑ b ∈ Finset.univ.erase a, u (k, a) * v (k, b)) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    push_cast
    ring
  simp_rw [hcyc, hclq]
  conv_rhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlhs : ∑ q : CCVert m s, u (k, a) * graphLaplacian (CCGraph m s) (k, a) q * v q =
      ((2 * s + 2 : ℕ) : ℝ) * u (k, a) * v (k, a) -
      (∑ b ∈ Finset.univ.erase a, u (k, a) * v (k, b)) -
      u (k, a) * v (k + 1, a) - u (k, a) * v (k - 1, a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k, a))]
    have hdiag : u (k, a) * graphLaplacian (CCGraph m s) (k, a) (k, a) * v (k, a) =
        ((2 * s + 2 : ℕ) : ℝ) * u (k, a) * v (k, a) := by
      unfold graphLaplacian
      simp only [Matrix.of_apply, ↓reduceIte, ccGraph_deg m s hm (k, a)]
      ring
    rw [hdiag]
    have hoff : ∑ q ∈ Finset.univ.erase (k, a),
        u (k, a) * graphLaplacian (CCGraph m s) (k, a) q * v q =
        -(∑ q ∈ Finset.univ.filter ((CCGraph m s).Adj (k, a)), u (k, a) * v q) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      have hself : (if (CCGraph m s).Adj (k, a) (k, a) then -(u (k, a) * v (k, a)) else 0) = 0 := by
        simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k, a)), hself, zero_add]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : (k, a) ≠ q := (Finset.mem_erase.mp hq).1.symm
      unfold graphLaplacian
      simp only [Matrix.of_apply, hne, ↓reduceIte]
      split_ifs <;> ring
    rw [hoff]
    have hdisj : Disjoint
        ((Finset.univ.erase a).map ⟨fun b => (k, b), fun _ _ h => (Prod.mk.inj h).2⟩)
        ({(k + 1, a), (k - 1, a)} : Finset (CCVert m s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx1 with ⟨b, ⟨hba, _⟩, rfl⟩
      rcases hx2 with h | h <;> exact hba (Prod.mk.inj h).2
    have hne_pair : ((k + 1, a) : CCVert m s) ≠ (k - 1, a) := fun h =>
      zmod_two_ne_zero m hm (by linear_combination (Prod.mk.inj h).1)
    rw [ccGraph_neighbors m s hm k a, Finset.sum_union hdisj, Finset.sum_map,
      Finset.sum_pair hne_pair]
    change ((2 * s + 2 : ℕ) : ℝ) * u (k, a) * v (k, a) +
      -((∑ b ∈ Finset.univ.erase a, u (k, a) * v (k, b)) +
        (u (k, a) * v (k + 1, a) + u (k, a) * v (k - 1, a))) = _
    ring
  rw [hlhs]
  push_cast
  ring

/-! ### 2. Exact Classical Maximum `β_C = 4s(s+1)(2m+1) + 8(2s+1)m` -/

lemma oddCycle_bool_quad_le (m : ℕ) (x : ZMod (2 * m + 1) → Bool) :
    ∑ k : ZMod (2 * m + 1), (boolSign (x k) - boolSign (x (k + 1))) ^ 2 ≤ 8 * (m : ℝ) := by
  have hexp : ∀ k : ZMod (2 * m + 1),
      (boolSign (x k) - boolSign (x (k + 1))) ^ 2 = 2 - 2 * (boolSign (x k) * boolSign (x (k + 1))) := by
    intro k
    have h1 := boolSign_sq (x k)
    have h2 := boolSign_sq (x (k + 1))
    linarith [show (boolSign (x k) - boolSign (x (k + 1))) ^ 2 =
      boolSign (x k) ^ 2 + boolSign (x (k + 1)) ^ 2 - 2 * (boolSign (x k) * boolSign (x (k + 1))) by ring]
  simp_rw [hexp]
  have hexists : ∃ k0 : ZMod (2 * m + 1), boolSign (x k0) * boolSign (x (k0 + 1)) = 1 := by
    by_contra hall
    push Not at hall
    have hneg : ∀ k : ZMod (2 * m + 1), boolSign (x k) * boolSign (x (k + 1)) = -1 := by
      intro k
      have hk := hall k
      cases h1 : x k <;> cases h2 : x (k + 1) <;> simp [h1, h2, boolSign] at hk ⊢
    have hprod1 : ∏ k : ZMod (2 * m + 1), (boolSign (x k) * boolSign (x (k + 1))) = (-1 : ℝ) := by
      simp_rw [hneg, Finset.prod_const, Finset.card_univ, ZMod.card]
      rw [pow_succ, pow_mul]; norm_num
    have hprod2 : ∏ k : ZMod (2 * m + 1), (boolSign (x k) * boolSign (x (k + 1))) = 1 := by
      rw [Finset.prod_mul_distrib]
      have hshift : ∏ k : ZMod (2 * m + 1), boolSign (x (k + 1)) =
          ∏ k : ZMod (2 * m + 1), boolSign (x k) :=
        Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m + 1))) (fun k => boolSign (x k))
      rw [hshift, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => boolSign_mul_self (x k)
    linarith
  obtain ⟨k0, hk0⟩ := hexists
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0]
  have hle : ∑ k ∈ Finset.univ.erase k0, (2 - 2 * (boolSign (x k) * boolSign (x (k + 1)))) ≤
      ∑ _k ∈ Finset.univ.erase k0, (4 : ℝ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    cases x k <;> cases x (k + 1) <;> norm_num [boolSign]
  have hcard : (Finset.univ.erase k0 : Finset (ZMod (2 * m + 1))).card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, ZMod.card]; omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

lemma oddClique_bool_sum_sq_ge_one (s : ℕ) (x : Fin (2 * s + 1) → Bool) :
    (1 : ℝ) ≤ (∑ a : Fin (2 * s + 1), boolSign (x a)) ^ 2 := by
  let z : ℤ := ∑ a : Fin (2 * s + 1), (if x a then (1 : ℤ) else -1)
  have hz_cast : (z : ℝ) = ∑ a : Fin (2 * s + 1), boolSign (x a) := by
    dsimp only [z]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ => by cases x a <;> simp [boolSign]
  have hpar : ∀ S : Finset (Fin (2 * s + 1)),
      (∑ a ∈ S, if x a then (1 : ℤ) else -1) % 2 = (S.card : ℤ) % 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      cases x a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hodd : Odd z := by
    have hmod : z % 2 = 1 := by
      dsimp only [z]
      rw [hpar Finset.univ, Finset.card_univ, Fintype.card_fin]
      omega
    exact Int.odd_iff.mpr hmod
  have hne : z ≠ 0 := by
    intro h0; rw [h0] at hodd; exact Int.not_odd_zero hodd
  have hz2 : (1 : ℤ) ≤ z ^ 2 := by
    have hpos : 0 < z ^ 2 := sq_pos_of_ne_zero hne
    omega
  rw [← hz_cast]
  exact_mod_cast hz2

lemma ccGraph_betaC_eq (m s : ℕ) (hm : 1 ≤ m) :
    betaC (CCGraph m s) =
      4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ) := by
  set bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ)
  have hdiag_le : ∀ x : CCVert m s → Bool, classicalBellVal (CCGraph m s) x x ≤ bC := by
    intro x
    unfold classicalBellVal
    rw [ccGraph_laplacian_form m s hm]
    have h1 : ∑ a : Fin (2 * s + 1), ∑ k : ZMod (2 * m + 1),
        (boolSign (x (k, a)) - boolSign (x (k + 1, a))) *
        (boolSign (x (k, a)) - boolSign (x (k + 1, a))) ≤ 8 * (2 * (s : ℝ) + 1) * (m : ℝ) := by
      have hterm : ∀ a : Fin (2 * s + 1),
          ∑ k : ZMod (2 * m + 1),
            (boolSign (x (k, a)) - boolSign (x (k + 1, a))) *
            (boolSign (x (k, a)) - boolSign (x (k + 1, a))) ≤ 8 * (m : ℝ) := by
        intro a
        simpa [sq] using oddCycle_bool_quad_le m (fun k => x (k, a))
      calc ∑ a : Fin (2 * s + 1), _
          ≤ ∑ _a : Fin (2 * s + 1), (8 * (m : ℝ)) := Finset.sum_le_sum fun a _ => hterm a
        _ = 8 * (2 * (s : ℝ) + 1) * (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have h2 : ∑ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), boolSign (x (k, a)) * boolSign (x (k, a))) -
          (∑ a : Fin (2 * s + 1), boolSign (x (k, a))) * (∑ b : Fin (2 * s + 1), boolSign (x (k, b)))) ≤
        4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
      have hterm : ∀ k : ZMod (2 * m + 1),
          (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), boolSign (x (k, a)) * boolSign (x (k, a))) -
            (∑ a : Fin (2 * s + 1), boolSign (x (k, a))) * (∑ b : Fin (2 * s + 1), boolSign (x (k, b)))) ≤
          4 * (s : ℝ) * ((s : ℝ) + 1) := by
        intro k
        have hones : ∑ a : Fin (2 * s + 1), boolSign (x (k, a)) * boolSign (x (k, a)) =
            ((2 * s + 1 : ℕ) : ℝ) := by
          simp_rw [boolSign_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hsq := oddClique_bool_sum_sq_ge_one s (fun a => x (k, a))
        rw [hones, ← sq]
        push_cast
        linarith
      calc ∑ k : ZMod (2 * m + 1), _
          ≤ ∑ _k : ZMod (2 * m + 1), (4 * (s : ℝ) * ((s : ℝ) + 1)) := Finset.sum_le_sum fun k _ => hterm k
        _ = 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; ring
    dsimp only [bC]
    linarith
  let x0 : CCVert m s → Bool := fun p => decide ((p.1.val % 2 = 0) ≠ (p.2.val ≤ s))
  have hx0_val : classicalBellVal (CCGraph m s) x0 x0 = bC := by
    unfold classicalBellVal
    rw [ccGraph_laplacian_form m s hm]
    have : NeZero (2 * m + 1) := ⟨by omega⟩
    have hsign_split : ∀ k : ZMod (2 * m + 1), ∀ a : Fin (2 * s + 1),
        boolSign (x0 (k, a)) = (if k.val % 2 = 0 then (1 : ℝ) else -1) * (if a.val ≤ s then (-1 : ℝ) else 1) := by
      intro k a
      by_cases hk : k.val % 2 = 0 <;> by_cases ha : a.val ≤ s <;> simp [x0, hk, ha, boolSign]
    have hcyc_eq : ∀ a : Fin (2 * s + 1),
        ∑ k : ZMod (2 * m + 1),
          (boolSign (x0 (k, a)) - boolSign (x0 (k + 1, a))) *
          (boolSign (x0 (k, a)) - boolSign (x0 (k + 1, a))) = 8 * (m : ℝ) := by
      intro a
      have hterm : ∀ k : ZMod (2 * m + 1),
          (boolSign (x0 (k, a)) - boolSign (x0 (k + 1, a))) *
          (boolSign (x0 (k, a)) - boolSign (x0 (k + 1, a))) =
          if k.val = 2 * m then (0 : ℝ) else 4 := by
        intro k
        rw [hsign_split k a, hsign_split (k + 1) a]
        have hlt : k.val < 2 * m + 1 := ZMod.val_lt k
        by_cases hlast : k.val = 2 * m
        · have hk1 : (k + 1).val = 0 := by
            have hk_eq : k = ((2 * m : ℕ) : ZMod (2 * m + 1)) := by
              rw [← ZMod.natCast_zmod_val k, hlast]
            rw [hk_eq]
            have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
            rw [Nat.cast_add, Nat.cast_one] at hself
            rw [hself, ZMod.val_zero]
          have hmod0 : k.val % 2 = 0 := by omega
          have hmod1 : (k + 1).val % 2 = 0 := by rw [hk1]
          simp [hlast, hmod0, hmod1]
        · have hlt2m : k.val + 1 < 2 * m + 1 := by omega
          have hk1 : (k + 1).val = k.val + 1 := by
            have : k + 1 = ((k.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
              rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [this, ZMod.val_natCast_of_lt hlt2m]
          have hparity : (k.val % 2 = 0 ∧ (k + 1).val % 2 ≠ 0) ∨ (k.val % 2 ≠ 0 ∧ (k + 1).val % 2 = 0) := by
            omega
          rcases hparity with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> by_cases ha : a.val ≤ s <;>
            simp [hlast, h0, h1, ha] <;> norm_num
      simp_rw [hterm]
      set klast : ZMod (2 * m + 1) := ((2 * m : ℕ) : ZMod (2 * m + 1))
      have hklast : klast.val = 2 * m := ZMod.val_natCast_of_lt (by omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast), if_pos hklast, zero_add]
      have hother : ∀ k ∈ Finset.univ.erase klast, (if k.val = 2 * m then (0 : ℝ) else 4) = 4 := by
        intro k hk
        have hne : k ≠ klast := (Finset.mem_erase.mp hk).1
        have hne_val : k.val ≠ 2 * m := fun hv => hne (ZMod.val_injective (2 * m + 1) (hv.trans hklast.symm))
        simp [hne_val]
      rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ klast),
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]; push_cast; ring
    have hclq_eq : ∀ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), boolSign (x0 (k, a)) * boolSign (x0 (k, a))) -
          (∑ a : Fin (2 * s + 1), boolSign (x0 (k, a))) * (∑ b : Fin (2 * s + 1), boolSign (x0 (k, b)))) =
        4 * (s : ℝ) * ((s : ℝ) + 1) := by
      intro k
      have hones : ∑ a : Fin (2 * s + 1), boolSign (x0 (k, a)) * boolSign (x0 (k, a)) =
          ((2 * s + 1 : ℕ) : ℝ) := by
        simp_rw [boolSign_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_a : ∑ a : Fin (2 * s + 1), (if a.val ≤ s then (-1 : ℝ) else 1) = -1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : (Finset.univ.filter (fun a : Fin (2 * s + 1) => a.val ≤ s)).card = s + 1 := by
          have heq : Finset.univ.filter (fun a : Fin (2 * s + 1) => a.val ≤ s) =
              (Finset.range (s + 1)).attach.map ⟨fun i => ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩,
                fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, Function.Embedding.coeFn_mk]
            constructor
            · intro ha; exact ⟨⟨a.val, Finset.mem_range.mpr (by omega)⟩, rfl⟩
            · rintro ⟨⟨i, hi⟩, hEq⟩
              have hi' : i < s + 1 := Finset.mem_range.mp hi
              have hval : a.val = i := (congr_arg Fin.val hEq).symm
              omega
          rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
        have hc2 : (Finset.univ.filter (fun a : Fin (2 * s + 1) => ¬a.val ≤ s)).card = s := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * s + 1))))
            (p := fun a : Fin (2 * s + 1) => a.val ≤ s)
          rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
          omega
        rw [hc1, hc2]; push_cast; ring
      have hsum_k : ∑ a : Fin (2 * s + 1), boolSign (x0 (k, a)) =
          -(if k.val % 2 = 0 then (1 : ℝ) else -1) := by
        simp_rw [hsign_split k, ← Finset.mul_sum, hsum_a]
        ring
      rw [hones, hsum_k]
      have hsq : (-(if k.val % 2 = 0 then (1 : ℝ) else -1)) *
          (-(if k.val % 2 = 0 then (1 : ℝ) else -1)) = 1 := by
        split_ifs <;> norm_num
      rw [hsq]
      push_cast
      ring
    simp_rw [hcyc_eq, hclq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]
    dsimp only [bC]
    push_cast
    ring
  unfold betaC
  have hne : ({ val : ℝ | ∃ x y : CCVert m s → Bool, val = classicalBellVal (CCGraph m s) x y }).Nonempty :=
    ⟨bC, x0, x0, hx0_val.symm⟩
  have hub : ∀ val ∈ { val : ℝ | ∃ x y : CCVert m s → Bool, val = classicalBellVal (CCGraph m s) x y },
      val ≤ bC := by
    rintro _ ⟨x, y, rfl⟩
    linarith [classicalBellVal_le_diag_avg (CCGraph m s) x y, hdiag_le x, hdiag_le y]
  exact le_antisymm (csSup_le hne hub) (le_csSup ⟨bC, hub⟩ ⟨x0, x0, hx0_val.symm⟩)

/-! ### 3. 1-Qubit `|Φ^+⟩` Quantum Strategy Witness Achieving `β_Q` -/

/-- Local `2 × 2` Hermitian involution `cos(α) σ_X + sin(α) σ_Z = [[sin α, cos α], [cos α, -sin α]]`. -/
noncomputable def localObs (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((Real.sin α : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => ((Real.cos α : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => ((Real.cos α : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => ((-Real.sin α : ℝ) : ℂ)

lemma localObs_herm (α : ℝ) : IsHermitianMat (localObs α) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [localObs, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]

lemma localObs_sq (α : ℝ) : localObs α * localObs α = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localObs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · have h : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hc : ((Real.sin α ^ 2 + Real.cos α ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
    push_cast at hc
    linear_combination hc
  · ring
  · ring
  · have h : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hc : ((Real.sin α ^ 2 + Real.cos α ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
    push_cast at hc
    linear_combination hc

/-- Build a 1-qubit-per-party `|Φ^+⟩` strategy on vertex set `V` from angles `α : V → ℝ`. -/
noncomputable def oneQubitPhiPlusStrat {V : Type*} (α : V → ℝ) : QuantumStrategy V where
  dim := 4
  dim_pos := by omega
  A u := Matrix.of fun p q =>
    localObs (α u) ⟨p.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩ *
      (if p.1 % 2 = q.1 % 2 then 1 else 0)
  B v := Matrix.of fun p q =>
    (if p.1 / 2 = q.1 / 2 then 1 else 0) *
      localObs (α v) ⟨p.1 % 2, by omega⟩ ⟨q.1 % 2, by omega⟩
  A_herm u p q := by
    fin_cases p <;> fin_cases q <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, localObs, Complex.star_def, Complex.conj_ofReal]
  B_herm v p q := by
    fin_cases p <;> fin_cases q <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, localObs, Complex.star_def, Complex.conj_ofReal]
  A_sq u := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, localObs] <;>
      (try ring) <;>
      (have h : Real.sin (α u) ^ 2 + Real.cos (α u) ^ 2 = 1 := Real.sin_sq_add_cos_sq (α u);
       have hc : ((Real.sin (α u) ^ 2 + Real.cos (α u) ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp;
       push_cast at hc; linear_combination hc)
  B_sq v := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, localObs] <;>
      (try ring) <;>
      (have h : Real.sin (α v) ^ 2 + Real.cos (α v) ^ 2 = 1 := Real.sin_sq_add_cos_sq (α v);
       have hc : ((Real.sin (α v) ^ 2 + Real.cos (α v) ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp;
       push_cast at hc; linear_combination hc)
  comm u v := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, localObs] <;> ring
  psi idx := if idx = 0 ∨ idx = 3 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  psi_norm := by
    simp only [Fin.sum_univ_four, Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
      Complex.normSq_ofReal, Complex.normSq_zero, add_zero, zero_add]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith [hsq]

lemma oneQubitPhiPlusStrat_isOneQubit {V : Type*} (α : V → ℝ) :
    IsOneQubitPhiPlus (oneQubitPhiPlusStrat α) := by
  refine ⟨rfl, fun u => localObs (α u), fun v => localObs (α v),
    fun u => ⟨localObs_herm (α u), localObs_sq (α u)⟩,
    fun v => ⟨localObs_herm (α v), localObs_sq (α v)⟩, ?_, ?_, ?_⟩
  · intro u i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [oneQubitPhiPlusStrat]
  · intro v i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [oneQubitPhiPlusStrat]
  · intro idx; rfl

/-- Exact quantum correlation `Re ⟨Φ^+ | A_u B_v | Φ^+⟩ = cos(α u) cos(α v) + sin(α u) sin(α v)`. -/
lemma oneQubitPhiPlusStrat_corr {V : Type*} (α : V → ℝ) (u v : V) :
    Complex.re (∑ i : Fin 4, star ((oneQubitPhiPlusStrat α).psi i) *
      (((oneQubitPhiPlusStrat α).A u * (oneQubitPhiPlusStrat α).B v).mulVec
        (oneQubitPhiPlusStrat α).psi i)) =
      Real.cos (α u) * Real.cos (α v) + Real.sin (α u) * Real.sin (α v) := by
  have hmul : ∀ i : Fin 4,
      (((oneQubitPhiPlusStrat α).A u * (oneQubitPhiPlusStrat α).B v).mulVec
        (oneQubitPhiPlusStrat α).psi i) =
      match i with
      | 0 => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((Real.sin (α u) : ℝ) : ℂ) * ((Real.sin (α v) : ℝ) : ℂ) +
           ((Real.cos (α u) : ℝ) : ℂ) * ((Real.cos (α v) : ℝ) : ℂ))
      | 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((Real.sin (α u) : ℝ) : ℂ) * ((Real.cos (α v) : ℝ) : ℂ) -
           ((Real.cos (α u) : ℝ) : ℂ) * ((Real.sin (α v) : ℝ) : ℂ))
      | 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((Real.cos (α u) : ℝ) : ℂ) * ((Real.sin (α v) : ℝ) : ℂ) -
           ((Real.sin (α u) : ℝ) : ℂ) * ((Real.cos (α v) : ℝ) : ℂ))
      | 3 => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((Real.cos (α u) : ℝ) : ℂ) * ((Real.cos (α v) : ℝ) : ℂ) +
           ((Real.sin (α u) : ℝ) : ℂ) * ((Real.sin (α v) : ℝ) : ℂ)) := by
    let Au : Matrix (Fin 4) (Fin 4) ℂ := (oneQubitPhiPlusStrat α).A u
    let Bv : Matrix (Fin 4) (Fin 4) ℂ := (oneQubitPhiPlusStrat α).B v
    let ψ : Fin 4 → ℂ := (oneQubitPhiPlusStrat α).psi
    intro i
    change ((Au * Bv).mulVec ψ i) = _
    fin_cases i <;>
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, Au, Bv, ψ, oneQubitPhiPlusStrat,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four, localObs] <;>
      ring
  rw [Fin.sum_univ_four, hmul 0, hmul 1, hmul 2, hmul 3]
  have h1 : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) := by decide
  have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  simp only [oneQubitPhiPlusStrat, Fin.isValue, true_or, or_true, h1, h2, ↓reduceIte,
    Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    field_simp; linarith
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul]
  rw [← mul_assoc, ← mul_assoc, hinv]
  ring

lemma oneQubitPhiPlusStrat_val {V : Type*} [Fintype V] (H : SimpleGraph V) (α : V → ℝ) :
    (oneQubitPhiPlusStrat α).val H =
      (∑ u : V, ∑ v : V, Real.cos (α u) * graphLaplacian H u v * Real.cos (α v)) +
      (∑ u : V, ∑ v : V, Real.sin (α u) * graphLaplacian H u v * Real.sin (α v)) := by
  unfold QuantumStrategy.val QuantumStrategy.bellMatrix
  let A : V → Matrix (Fin 4) (Fin 4) ℂ := (oneQubitPhiPlusStrat α).A
  let B : V → Matrix (Fin 4) (Fin 4) ℂ := (oneQubitPhiPlusStrat α).B
  let ψ : Fin 4 → ℂ := (oneQubitPhiPlusStrat α).psi
  change Complex.re (∑ i : Fin 4, star (ψ i) *
      ((∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) • (A u * B v)).mulVec ψ i)) = _
  have hmv : ∀ i : Fin 4,
      ((∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) • (A u * B v)).mulVec ψ i) =
      ∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) * ((A u * B v).mulVec ψ i) := by
    intro i
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ i : Fin 4, star (ψ i) *
      ((∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) • (A u * B v)).mulVec ψ i) =
      ∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) *
        (∑ i : Fin 4, star (ψ i) * ((A u * B v).mulVec ψ i)) := by
    simp_rw [hmv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin, complex_re_sum]
  simp_rw [complex_re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcorr : ∀ u v : V,
      Complex.re (∑ i : Fin 4, star (ψ i) * ((A u * B v).mulVec ψ i)) =
        Real.cos (α u) * Real.cos (α v) + Real.sin (α u) * Real.sin (α v) :=
    oneQubitPhiPlusStrat_corr α
  simp_rw [hcorr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Explicit 1-qubit `|Φ^+⟩` strategy attaining `β_Q(C_{2m+1} □ K_{2s+1})`. -/
lemma ccGraph_oneQubit_attains_bQ (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s) :
    let H := CCGraph m s
    let bQ : ℝ := (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
      (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    ∃ S : QuantumStrategy (CCVert m s), IsOneQubitPhiPlus S ∧ S.val H = bQ := by
  intro H bQ
  let α : CCVert m s → ℝ := fun p =>
    cycleAngle m m p.1 + 2 * Real.pi * (p.2.val : ℝ) / ((2 * s + 1 : ℕ) : ℝ)
  refine ⟨oneQubitPhiPlusStrat α, oneQubitPhiPlusStrat_isOneQubit α, ?_⟩
  rw [oneQubitPhiPlusStrat_val, ccGraph_laplacian_form m s hm, ccGraph_laplacian_form m s hm]
  have hclq_zero : ∀ k : ZMod (2 * m + 1),
      (∑ a : Fin (2 * s + 1), Real.cos (α (k, a))) = 0 ∧
      (∑ a : Fin (2 * s + 1), Real.sin (α (k, a))) = 0 := by
    intro k
    have hcos_sum : ∑ a : Fin (2 * s + 1), Real.cos (2 * Real.pi * (a.val : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) = 0 := by
      have h1 := sum_cos_roots_of_unity (2 * s + 1) (by omega) 1
      have hndvd : ¬(((2 * s + 1 : ℕ) : ℤ) ∣ (1 : ℤ)) := by
        intro hd; have := Int.le_of_dvd (by norm_num) hd; omega
      simp only [hndvd, ↓reduceIte, Int.cast_one, mul_one] at h1
      rw [← h1, Fin.sum_univ_eq_sum_range (fun a : ℕ => Real.cos (2 * Real.pi * (a : ℝ) / ((2 * s + 1 : ℕ) : ℝ))) (2 * s + 1)]
    have hsin_sum : ∑ a : Fin (2 * s + 1), Real.sin (2 * Real.pi * (a.val : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) = 0 := by
      have h1 := sum_sin_roots_of_unity (2 * s + 1) (by omega) 1
      simp only [Int.cast_one, mul_one] at h1
      rw [← h1, Fin.sum_univ_eq_sum_range (fun a : ℕ => Real.sin (2 * Real.pi * (a : ℝ) / ((2 * s + 1 : ℕ) : ℝ))) (2 * s + 1)]
    constructor
    · simp_rw [α, Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum, hcos_sum, hsin_sum]
      ring
    · simp_rw [α, Real.sin_add, Finset.sum_add_distrib, ← Finset.mul_sum, hcos_sum, hsin_sum]
      ring
  have hcyc_edge : ∀ (a : Fin (2 * s + 1)) (k : ZMod (2 * m + 1)),
      (Real.cos (α (k, a)) - Real.cos (α (k + 1, a))) * (Real.cos (α (k, a)) - Real.cos (α (k + 1, a))) +
      (Real.sin (α (k, a)) - Real.sin (α (k + 1, a))) * (Real.sin (α (k, a)) - Real.sin (α (k + 1, a))) =
      2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
    intro a k
    set φ : ℝ := 2 * Real.pi * (a.val : ℝ) / ((2 * s + 1 : ℕ) : ℝ)
    set θ : ℝ := 2 * Real.pi * (m : ℝ) / ((2 * m + 1 : ℕ) : ℝ)
    have hcos1 : Real.cos (α (k + 1, a)) = Real.cos (α (k, a) + θ) := by
      dsimp only [α, θ, φ]
      rw [Real.cos_add, cycleAngle_cos_add_one, cycleAngle_sin_add_one,
        Real.cos_add, Real.sin_add, Real.cos_add, Real.cos_add, Real.sin_add]
      ring
    have hsin1 : Real.sin (α (k + 1, a)) = Real.sin (α (k, a) + θ) := by
      dsimp only [α, θ, φ]
      rw [Real.sin_add, cycleAngle_cos_add_one, cycleAngle_sin_add_one,
        Real.sin_add, Real.cos_add, Real.sin_add, Real.sin_add, Real.cos_add]
      ring
    rw [hcos1, hsin1]
    have hdiff :
        (Real.cos (α (k, a)) - Real.cos (α (k, a) + θ)) ^ 2 +
        (Real.sin (α (k, a)) - Real.sin (α (k, a) + θ)) ^ 2 = 2 - 2 * Real.cos θ := by
      have h1 := Real.cos_sq_add_sin_sq (α (k, a))
      have h2 := Real.cos_sq_add_sin_sq (α (k, a) + θ)
      have h3 : Real.cos (α (k, a)) * Real.cos (α (k, a) + θ) +
          Real.sin (α (k, a)) * Real.sin (α (k, a) + θ) = Real.cos θ := by
        rw [← Real.cos_sub]
        have : α (k, a) - (α (k, a) + θ) = -θ := by ring
        rw [this, Real.cos_neg]
      nlinarith [h1, h2, h3]
    have hcos_m : Real.cos θ = -Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
      have h1 := cos_two_pi_m_div m
      dsimp only [θ]
      rw [h1]
      push_cast; rfl
    nlinarith [hdiff, hcos_m]
  have hcyc_tot :
      (∑ a : Fin (2 * s + 1), ∑ k : ZMod (2 * m + 1),
        (Real.cos (α (k, a)) - Real.cos (α (k + 1, a))) * (Real.cos (α (k, a)) - Real.cos (α (k + 1, a)))) +
      (∑ a : Fin (2 * s + 1), ∑ k : ZMod (2 * m + 1),
        (Real.sin (α (k, a)) - Real.sin (α (k + 1, a))) * (Real.sin (α (k, a)) - Real.sin (α (k + 1, a)))) =
      (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) * (2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ a : Fin (2 * s + 1),
        (∑ k : ZMod (2 * m + 1),
          (Real.cos (α (k, a)) - Real.cos (α (k + 1, a))) * (Real.cos (α (k, a)) - Real.cos (α (k + 1, a)))) +
        (∑ k : ZMod (2 * m + 1),
          (Real.sin (α (k, a)) - Real.sin (α (k + 1, a))) * (Real.sin (α (k, a)) - Real.sin (α (k + 1, a)))) =
        (2 * (m : ℝ) + 1) * (2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
      intro a
      rw [← Finset.sum_add_distrib]
      simp_rw [hcyc_edge a, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hclq_tot :
      (∑ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), Real.cos (α (k, a)) * Real.cos (α (k, a))) -
          (∑ a : Fin (2 * s + 1), Real.cos (α (k, a))) * (∑ b : Fin (2 * s + 1), Real.cos (α (k, b))))) +
      (∑ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), Real.sin (α (k, a)) * Real.sin (α (k, a))) -
          (∑ a : Fin (2 * s + 1), Real.sin (α (k, a))) * (∑ b : Fin (2 * s + 1), Real.sin (α (k, b))))) =
      (2 * (m : ℝ) + 1) * (2 * (s : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), Real.cos (α (k, a)) * Real.cos (α (k, a))) -
          (∑ a : Fin (2 * s + 1), Real.cos (α (k, a))) * (∑ b : Fin (2 * s + 1), Real.cos (α (k, b)))) +
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), Real.sin (α (k, a)) * Real.sin (α (k, a))) -
          (∑ a : Fin (2 * s + 1), Real.sin (α (k, a))) * (∑ b : Fin (2 * s + 1), Real.sin (α (k, b)))) =
        (2 * (s : ℝ) + 1) ^ 2 := by
      intro k
      rw [(hclq_zero k).1, (hclq_zero k).2, mul_zero, sub_zero, sub_zero, ← mul_add, ← Finset.sum_add_distrib]
      have h1 : ∀ a : Fin (2 * s + 1),
          Real.cos (α (k, a)) * Real.cos (α (k, a)) + Real.sin (α (k, a)) * Real.sin (α (k, a)) = 1 := by
        intro a; simpa [sq] using Real.cos_sq_add_sin_sq (α (k, a))
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  dsimp only [bQ]
  linarith [hcyc_tot, hclq_tot]

/-! ### 4. Helper: Degree-`≤ 1` `SoS_2` for `(1/2)(A - B)^⊤ L(H)(A - B)` and Embedding Tools -/

/-- Embed a polynomial on `ι` into `BellCommAlg V` via a variable injection `f : ι → BellVar V`. -/
noncomputable def embedPoly {ι V : Type*} (f : ι → BellVar V) :
    MvPolynomial ι ℝ →ₐ[ℝ] BellCommAlg V :=
  MvPolynomial.rename f

lemma totalDegree_embedPoly_le {ι V : Type*} (f : ι → BellVar V) (p : MvPolynomial ι ℝ) :
    (embedPoly f p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le f p

lemma eval_embedPoly {ι V : Type*} (f : ι → BellVar V) (x : BellVar V → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.eval x (embedPoly f p) = MvPolynomial.eval (x ∘ f) p :=
  MvPolynomial.eval_rename f x p

lemma totalDegree_sub_le {ι : Type*} (p q : MvPolynomial ι ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have : -q = MvPolynomial.C (-1 : ℝ) * q := by simp
    rw [this]
    exact totalDegree_C_mul_le (-1) q
  rw [sub_eq_add_neg]
  exact le_trans (MvPolynomial.totalDegree_add p (-q)) (max_le_max le_rfl hneg)

/-- Exact degree-`≤ 1` `SoS_2` list whose sum of squares equals `(1/2) (A - B)^⊤ L(H) (A - B)`. -/
noncomputable def diffLaplacianSquares (m s : ℕ) : List (BellCommAlg (CCVert m s)) :=
  let c : ℝ := Real.sqrt (1 / 2 : ℝ)
  let cycList : List (BellCommAlg (CCVert m s)) :=
    (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
      (Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
        MvPolynomial.C c *
          ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
           (MvPolynomial.X (Sum.inl (k + 1, a)) - MvPolynomial.X (Sum.inr (k + 1, a))))
  let clqList : List (BellCommAlg (CCVert m s)) :=
    (Finset.univ : Finset (ZMod (2 * m + 1))).toList.flatMap fun k =>
      (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
        (Finset.univ : Finset (Fin (2 * s + 1))).toList.map fun b =>
          MvPolynomial.C (Real.sqrt (1 / 4 : ℝ)) *
            ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
             (MvPolynomial.X (Sum.inl (k, b)) - MvPolynomial.X (Sum.inr (k, b))))
  cycList ++ clqList

lemma diffLaplacianSquares_deg (m s : ℕ) :
    ∀ p ∈ diffLaplacianSquares m s, p.totalDegree ≤ 1 := by
  intro p hp
  unfold diffLaplacianSquares at hp
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨a, _, k, _, rfl⟩ | ⟨k, _, a, _, b, _, rfl⟩
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)
  · refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)

lemma diffLaplacianSquares_eval (m s : ℕ) (hm : 1 ≤ m) (x : BellVar (CCVert m s) → ℝ) :
    let d : CCVert m s → ℝ := fun p => x (Sum.inl p) - x (Sum.inr p)
    MvPolynomial.eval x (((diffLaplacianSquares m s).map (fun p => p ^ 2)).sum) =
      (1 / 2 : ℝ) * ∑ p : CCVert m s, ∑ q : CCVert m s,
        d p * graphLaplacian (CCGraph m s) p q * d q := by
  intro d
  rw [ccGraph_laplacian_form m s hm]
  unfold diffLaplacianSquares
  rw [List.map_append, List.sum_append, map_add, list_eval_sq_sum, list_eval_sq_sum]
  have h1 : (((Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
        (Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
          MvPolynomial.C (Real.sqrt (1 / 2 : ℝ)) *
            ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
             (MvPolynomial.X (Sum.inl (k + 1, a)) - MvPolynomial.X (Sum.inr (k + 1, a))))).map
      (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
      (1 / 2 : ℝ) * ∑ a : Fin (2 * s + 1), ∑ k : ZMod (2 * m + 1),
        (d (k, a) - d (k + 1, a)) * (d (k, a) - d (k + 1, a)) := by
    rw [list_flatMap_map_sum]
    have hinner : ∀ a : Fin (2 * s + 1),
        (((Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
            MvPolynomial.C (Real.sqrt (1 / 2 : ℝ)) *
              ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
               (MvPolynomial.X (Sum.inl (k + 1, a)) - MvPolynomial.X (Sum.inr (k + 1, a))))).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
        ∑ k : ZMod (2 * m + 1), (1 / 2 : ℝ) * ((d (k, a) - d (k + 1, a)) * (d (k, a) - d (k + 1, a))) := by
      intro a
      rw [List.map_map, list_sum_toList_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, map_mul, map_sub, MvPolynomial.eval_C,
        MvPolynomial.eval_X, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [d]; ring
    simp_rw [hinner, list_sum_toList_eq, ← Finset.mul_sum]
  have h2 : (((Finset.univ : Finset (ZMod (2 * m + 1))).toList.flatMap fun k =>
        (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
          (Finset.univ : Finset (Fin (2 * s + 1))).toList.map fun b =>
            MvPolynomial.C (Real.sqrt (1 / 4 : ℝ)) *
              ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
               (MvPolynomial.X (Sum.inl (k, b)) - MvPolynomial.X (Sum.inr (k, b))))).map
      (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
      (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1),
        (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), d (k, a) * d (k, a)) -
          (∑ a : Fin (2 * s + 1), d (k, a)) * (∑ b : Fin (2 * s + 1), d (k, b))) := by
    rw [list_flatMap_map_sum]
    have hinner : ∀ k : ZMod (2 * m + 1),
        (((Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
          (Finset.univ : Finset (Fin (2 * s + 1))).toList.map fun b =>
            MvPolynomial.C (Real.sqrt (1 / 4 : ℝ)) *
              ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
               (MvPolynomial.X (Sum.inl (k, b)) - MvPolynomial.X (Sum.inr (k, b))))).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
        (1 / 2 : ℝ) * (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), d (k, a) * d (k, a)) -
          (∑ a : Fin (2 * s + 1), d (k, a)) * (∑ b : Fin (2 * s + 1), d (k, b))) := by
      intro k
      rw [list_flatMap_map_sum]
      have hinner2 : ∀ a : Fin (2 * s + 1),
          (((Finset.univ : Finset (Fin (2 * s + 1))).toList.map fun b =>
              MvPolynomial.C (Real.sqrt (1 / 4 : ℝ)) *
                ((MvPolynomial.X (Sum.inl (k, a)) - MvPolynomial.X (Sum.inr (k, a))) -
                 (MvPolynomial.X (Sum.inl (k, b)) - MvPolynomial.X (Sum.inr (k, b))))).map
            (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          ∑ b : Fin (2 * s + 1), (1 / 4 : ℝ) * (d (k, a) - d (k, b)) ^ 2 := by
        intro a
        rw [List.map_map, list_sum_toList_eq]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Function.comp_apply, map_mul, map_sub, MvPolynomial.eval_C,
          MvPolynomial.eval_X, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        dsimp only [d]
      simp_rw [hinner2, list_sum_toList_eq]
      have hexp : ∀ a b : Fin (2 * s + 1), (1 / 4 : ℝ) * (d (k, a) - d (k, b)) ^ 2 =
          (1 / 4 : ℝ) * (d (k, a) * d (k, a)) + (1 / 4 : ℝ) * (d (k, b) * d (k, b)) -
          (1 / 2 : ℝ) * (d (k, a) * d (k, b)) := fun a b => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    simp_rw [hinner, list_sum_toList_eq, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-! ### 5. Regime 4 (`γ ≥ β_Q`): `HasCSoS H γ 1` → `HasNCSoS H γ 1`, `β_Q = bQ`, `dNCSoS = dCSoS = 2` -/

lemma ccGraph_hasCSoS_one_of_ge_bQ (m s : ℕ) (hm : 1 ≤ m) (γ : ℝ)
    (hγ : (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
      (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) ≤ γ) :
    HasCSoS (CCGraph m s) γ 1 := by
  set bQ : ℝ := (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
    (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
  let c : ℝ := Real.sqrt (1 / 2 : ℝ)
  let sideSquares : (CCVert m s → BellVar (CCVert m s)) → List (BellCommAlg (CCVert m s)) :=
    fun side =>
      let cyc : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
          (oddCycleFourierSquares m).map fun p => MvPolynomial.C c * embedPoly (fun k => side (k, a)) p
      let clq : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
          MvPolynomial.C c * ∑ a : Fin (2 * s + 1), MvPolynomial.X (side (k, a))
      cyc ++ clq
  let ps : List (BellCommAlg (CCVert m s)) :=
    [MvPolynomial.C (Real.sqrt (γ - bQ))] ++
      diffLaplacianSquares m s ++ sideSquares Sum.inl ++ sideSquares Sum.inr
  refine ⟨ps, ?_, ?_⟩
  · intro p hp
    simp only [ps, List.mem_append, List.mem_singleton] at hp
    rcases hp with ((rfl | hdiff) | hL) | hR
    · simp [MvPolynomial.totalDegree_C]
    · exact diffLaplacianSquares_deg m s p hdiff
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hL
      rcases hL with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, rfl⟩
      · exact le_trans (totalDegree_C_mul_le _ _)
          (le_trans (totalDegree_embedPoly_le _ _) (oddCycleFourierSquares_deg_le_one m q hq))
      · refine le_trans (totalDegree_C_mul_le _ _) ?_
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a _ => ?_)
        exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hR
      rcases hR with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, rfl⟩
      · exact le_trans (totalDegree_C_mul_le _ _)
          (le_trans (totalDegree_embedPoly_le _ _) (oddCycleFourierSquares_deg_le_one m q hq))
      · refine le_trans (totalDegree_C_mul_le _ _) ?_
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a _ => ?_)
        exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)
  · rw [bellCommIdeal_eq_boolCubeIdeal, mem_boolCubeIdeal_iff_eval_bool]
    intro f
    set x : BellVar (CCVert m s) → ℝ := boolSign ∘ f
    have hside : ∀ (side : CCVert m s → BellVar (CCVert m s)),
        MvPolynomial.eval x (((sideSquares side).map (fun p => p ^ 2)).sum) =
        (1 / 2 : ℝ) * (bQ - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (side p) * graphLaplacian (CCGraph m s) p q * x (side q)) := by
      intro side
      rw [ccGraph_laplacian_form m s hm]
      simp only [sideSquares, List.map_append, List.sum_append, map_add, list_eval_sq_sum]
      have hcyc : (((Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
            (oddCycleFourierSquares m).map fun p => MvPolynomial.C c * embedPoly (fun k => side (k, a)) p).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          (1 / 2 : ℝ) * ∑ a : Fin (2 * s + 1),
            ((2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 1) -
              ∑ k : ZMod (2 * m + 1), (x (side (k, a)) - x (side (k + 1, a))) ^ 2) := by
        rw [list_flatMap_map_sum]
        have hinner : ∀ a : Fin (2 * s + 1),
            (((oddCycleFourierSquares m).map fun p => MvPolynomial.C c * embedPoly (fun k => side (k, a)) p).map
              (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
            (1 / 2 : ℝ) * ((2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 1) -
              ∑ k : ZMod (2 * m + 1), (x (side (k, a)) - x (side (k + 1, a))) ^ 2) := by
          intro a
          have hpull : ∀ l : List (MvPolynomial (ZMod (2 * m + 1)) ℝ),
              ((l.map fun p => MvPolynomial.C c * embedPoly (fun k => side (k, a)) p).map
                (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
              (1 / 2 : ℝ) * MvPolynomial.eval (fun k => x (side (k, a))) ((l.map (fun p => p ^ 2)).sum) := by
            intro l
            induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_pow, MvPolynomial.eval_C,
                eval_embedPoly, mul_pow, c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), ih]
              change (1 / 2 : ℝ) * (MvPolynomial.eval (fun k => x (side (k, a))) p) ^ 2 + _ = _
              ring
          rw [hpull, oddCycleFourierSquares_eval]
          have hones : ∑ k : ZMod (2 * m + 1), x (side (k, a)) ^ 2 = (2 * (m : ℝ) + 1) := by
            have h1 : ∀ k : ZMod (2 * m + 1), x (side (k, a)) ^ 2 = 1 := fun k => boolSign_sq (f (side (k, a)))
            simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
            push_cast; ring
          rw [hones]
          push_cast; ring
        simp_rw [hinner, list_sum_toList_eq, ← Finset.mul_sum]
      have hclq : (((Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
            MvPolynomial.C c * ∑ a : Fin (2 * s + 1), MvPolynomial.X (side (k, a))).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1), (∑ a : Fin (2 * s + 1), x (side (k, a))) ^ 2 := by
        rw [List.map_map, list_sum_toList_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X,
          mul_pow, c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hones_clq : ∀ k : ZMod (2 * m + 1),
          ∑ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = ((2 * s + 1 : ℕ) : ℝ) := by
        intro k
        have h1 : ∀ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = 1 :=
          fun a => boolSign_mul_self (f (side (k, a)))
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hcyc, hclq]
      simp_rw [hones_clq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← sq]
      dsimp only [bQ]
      push_cast
      ring
    have hbell : MvPolynomial.eval x (bellOpComm (CCGraph m s)) =
        ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      unfold bellOpComm
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hsymm_L : ∀ p q : CCVert m s, graphLaplacian (CCGraph m s) p q = graphLaplacian (CCGraph m s) q p := by
      intro p q; unfold graphLaplacian; simp only [Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq, Ne.symm hpq, (CCGraph m s).adj_comm]
    have hpolar :
        (1 / 2 : ℝ) * (∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q))) +
        (1 / 2 : ℝ) * (bQ - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
        (1 / 2 : ℝ) * (bQ - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) =
        bQ - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      have hcross : ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) =
          ∑ p : CCVert m s, ∑ q : CCVert m s,
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hsymm_L q p]; ring
      have hexp : ∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) := by
        have ht : ∀ p q : CCVert m s,
            (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) +
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) := fun _ _ => by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hexp, hcross]
      ring
    simp only [ps, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      map_sub, map_add, map_pow, MvPolynomial.eval_C, Real.sq_sqrt (sub_nonneg.mpr hγ)]
    rw [hbell, diffLaplacianSquares_eval m s hm x, hside Sum.inl, hside Sum.inr]
    linarith [hpolar]

/-- Helper: `CCGraph m s` has positive classical Bell value at `x0`. -/
lemma ccGraph_exists_pos_classical (m s : ℕ) (hm : 1 ≤ m) :
    ∃ x0 : CCVert m s → Bool, 0 < classicalBellVal (CCGraph m s) x0 x0 := by
  let x0 : CCVert m s → Bool := fun p => decide ((p.1.val % 2 = 0) ≠ (p.2.val ≤ s))
  refine ⟨x0, ?_⟩
  rw [classicalBellVal_diag]
  have hcut_pos : 0 < cutSize (CCGraph m s) x0 := by
    unfold cutSize
    have : NeZero (2 * m + 1) := ⟨by omega⟩
    let p0 : CCVert m s := (0, 0)
    let p1 : CCVert m s := (1, 0)
    refine Finset.card_pos.mpr ⟨s(p0, p1), ?_⟩
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨Or.inr ⟨rfl, ⟨(zmod_one_ne_zero m hm).symm, Or.inl (by ring)⟩⟩, ?_⟩
    simp only [Sym2.lift_mk]
    have h0 : (0 : ZMod (2 * m + 1)).val = 0 := ZMod.val_zero
    have h1v : (1 : ZMod (2 * m + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [x0, p0, p1]
    rw [h0, h1v]
    simp
  have : (0 : ℝ) < (cutSize (CCGraph m s) x0 : ℝ) := by exact_mod_cast hcut_pos
  linarith

lemma ccGraph_zero_classical_false (m s : ℕ) :
    classicalBellVal (CCGraph m s) (fun _ => false) (fun _ => false) = 0 := by
  rw [classicalBellVal_diag, cutSize]
  have hempty : ((CCGraph m s).edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun _ _ => (false : Bool) ≠ false, fun _ _ => by simp⟩ e)) = ∅ := by
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _
    induction e using Sym2.ind with
    | _ u v => simp
  rw [hempty]; simp

/-- Neither `HasCSoS H γ 0` nor `HasNCSoS H γ 0` can hold for `C_{2m+1} □ K_{2s+1}` (`m ≥ 1`). -/
lemma ccGraph_not_hasCSoS_zero (m s : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    ¬ HasCSoS (CCGraph m s) γ 0 := by
  rintro ⟨ps, hdeg, hid⟩
  rw [bellCommIdeal_eq_boolCubeIdeal] at hid
  obtain ⟨x0, hx0_pos⟩ := ccGraph_exists_pos_classical m s hm
  have h1 := eval_eq_zero_of_mem_boolCubeIdeal hid (fun _ => false)
  have h2 := eval_eq_zero_of_mem_boolCubeIdeal hid (Sum.elim x0 x0)
  have hps_eq : MvPolynomial.eval (boolSign ∘ fun _ => false) ((ps.map (fun p => p ^ 2)).sum) =
      MvPolynomial.eval (boolSign ∘ Sum.elim x0 x0) ((ps.map (fun p => p ^ 2)).sum) := by
    have hgen : ∀ l : List (BellCommAlg (CCVert m s)),
        (∀ p ∈ l, p.totalDegree ≤ 0) →
        MvPolynomial.eval (boolSign ∘ fun _ => false) ((l.map (fun p => p ^ 2)).sum) =
        MvPolynomial.eval (boolSign ∘ Sum.elim x0 x0) ((l.map (fun p => p ^ 2)).sum) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        have hp0 : p = MvPolynomial.C (p.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hl p (List.mem_cons_self ..)))
        simp only [List.map_cons, List.sum_cons, map_add, map_pow, ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
        rw [hp0, MvPolynomial.eval_C, MvPolynomial.eval_C]
    exact hgen ps hdeg
  have hbell0 : MvPolynomial.eval (boolSign ∘ fun _ => false) (bellOpComm (CCGraph m s)) = 0 := by
    have hEq : MvPolynomial.eval (boolSign ∘ fun _ => false) (bellOpComm (CCGraph m s)) =
        classicalBellVal (CCGraph m s) (fun _ => false) (fun _ => false) := by
      unfold bellOpComm classicalBellVal
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hEq, ccGraph_zero_classical_false]
  have hbell_x0 : MvPolynomial.eval (boolSign ∘ Sum.elim x0 x0) (bellOpComm (CCGraph m s)) =
      classicalBellVal (CCGraph m s) x0 x0 := by
    unfold bellOpComm classicalBellVal
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [map_sub, MvPolynomial.eval_C] at h1 h2
  rw [hbell0] at h1
  rw [hbell_x0] at h2
  linarith

lemma ccGraph_not_hasNCSoS_zero (m s : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    ¬ HasNCSoS (CCGraph m s) γ 0 := by
  rintro ⟨ps, hdeg, hid⟩
  let mkStrat : (CCVert m s → Bool) → QuantumStrategy (CCVert m s) := fun x =>
    { dim := 1
      dim_pos := Nat.one_pos
      A u := ((boolSign (x u) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      B v := ((boolSign (x v) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      A_herm u i j := by
        fin_cases i; fin_cases j
        simp [Matrix.smul_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
      B_herm v i j := by
        fin_cases i; fin_cases j
        simp [Matrix.smul_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
      A_sq u := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, ← Complex.ofReal_mul, boolSign_mul_self]
      B_sq v := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, ← Complex.ofReal_mul, boolSign_mul_self]
      comm u v := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_comm]
      psi _ := 1
      psi_norm := by simp }
  have hconst_eval : ∀ (p : BellAlg (CCVert m s)), ncDeg p ≤ 0 →
      ∀ (S : QuantumStrategy (CCVert m s)),
        evalStrat S p = ((p.coeff 1 : ℝ) : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ) := by
    intro p hp S
    have hsub : ncSupport p ⊆ {1} := by
      intro w hw
      have hwd : wordDeg w ≤ 0 := le_trans (Finset.le_sup (f := wordDeg) hw) hp
      have hl : (FreeMonoid.toList w).length = 0 := Nat.eq_zero_of_le_zero hwd
      have hw1 : w = 1 := by
        have hnil : FreeMonoid.toList w = [] := List.eq_nil_of_length_eq_zero hl
        change FreeMonoid.ofList (FreeMonoid.toList w) = FreeMonoid.ofList []
        rw [hnil]
      exact Finset.mem_singleton.mpr hw1
    rw [evalStrat_eq_sum_of_subset S p hsub, Finset.sum_singleton, MonoidHom.map_one]
  have hval_eq : ∀ (x : CCVert m s → Bool),
      (mkStrat x).val (CCGraph m s) = γ - (ps.map fun p => (p.coeff 1) ^ 2).sum := by
    intro x
    have hev := evalStrat_eq_zero_of_inTwoSidedIdeal (mkStrat x) hid
    rw [evalStrat_sub, evalStrat_sub, evalStrat_smul, evalStrat_one, evalStrat_bellOpNC,
      evalStrat_list_sum, List.map_map] at hev
    have hsum_c : (ps.map (evalStrat (mkStrat x) ∘ fun p => bellStar p * p)).sum =
        (((ps.map fun p => (p.coeff 1) ^ 2).sum : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have hgen : ∀ l : List (BellAlg (CCVert m s)), (∀ p ∈ l, ncDeg p ≤ 0) →
          (l.map (evalStrat (mkStrat x) ∘ fun p => bellStar p * p)).sum =
          (((l.map fun p => (p.coeff 1) ^ 2).sum : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          have hp0 := hl p (List.mem_cons_self ..)
          have ht0 : ∀ q ∈ t, ncDeg q ≤ 0 := fun q hq => hl q (List.mem_cons_of_mem p hq)
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih ht0,
            evalStrat_mul, evalStrat_bellStar, hconst_eval p hp0]
          ext i j; fin_cases i; fin_cases j
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal, sq]
      exact hgen ps hdeg
    rw [hsum_c] at hev
    have h00 := congr_arg Complex.re (congr_fun (congr_fun hev 0) 0)
    have hval : (mkStrat x).val (CCGraph m s) = Complex.re (((mkStrat x).bellMatrix (CCGraph m s)) 0 0) := by
      unfold QuantumStrategy.val
      simp [mkStrat, Matrix.mulVec, dotProduct]
    rw [hval]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Matrix.zero_apply, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h00
    linarith
  have hmk_val : ∀ x : CCVert m s → Bool,
      (mkStrat x).val (CCGraph m s) = classicalBellVal (CCGraph m s) x x := by
    intro x
    unfold QuantumStrategy.val QuantumStrategy.bellMatrix classicalBellVal
    simp only [mkStrat, Matrix.mulVec, dotProduct, Fin.sum_univ_one, star_one, one_mul, mul_one,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [complex_re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  obtain ⟨x0, hx0_pos⟩ := ccGraph_exists_pos_classical m s hm
  have h0 := hval_eq (fun _ => false)
  have hx := hval_eq x0
  rw [hmk_val, ccGraph_zero_classical_false] at h0
  rw [hmk_val] at hx
  linarith

/-! ### 6. Regime 3 (`β_* ≤ γ < β_Q`): Exact `dCSoS = 4` -/

/-- Explicit degree-`≤ 2` odd-cycle triangulation squares on `ZMod (2 * m + 1)`. -/
noncomputable def oddCycleSoS4List (m : ℕ) : List (MvPolynomial (ZMod (2 * m + 1)) ℝ) :=
  (Finset.Icc 1 (2 * m - 1)).toList.map fun k : ℕ =>
    MvPolynomial.C (1 / 2 : ℝ) *
      ((MvPolynomial.X (0 : ZMod (2 * m + 1)) +
          MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * MvPolynomial.X (k : ZMod (2 * m + 1))) *
       (MvPolynomial.X (k : ZMod (2 * m + 1)) +
          MvPolynomial.X ((k + 1 : ℕ) : ZMod (2 * m + 1))))

lemma oddCycleSoS4List_deg (m : ℕ) :
    ∀ p ∈ oddCycleSoS4List m, p.totalDegree ≤ 2 := by
  intro p hp
  unfold oddCycleSoS4List at hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  refine le_trans (totalDegree_C_mul_le _ _) ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 : (MvPolynomial.X (0 : ZMod (2 * m + 1)) +
      MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * MvPolynomial.X (k : ZMod (2 * m + 1))).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)
    · exact le_trans (totalDegree_C_mul_le _ _) (le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _))
  have h2 : ((MvPolynomial.X (k : ZMod (2 * m + 1)) : MvPolynomial (ZMod (2 * m + 1)) ℝ) +
      MvPolynomial.X ((k + 1 : ℕ) : ZMod (2 * m + 1))).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_) <;>
      exact le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)
  omega

lemma oddCycleSoS4List_eval_bool (m : ℕ) (hm : 1 ≤ m) (f : ZMod (2 * m + 1) → Bool) :
    MvPolynomial.eval (boolSign ∘ f) (((oddCycleSoS4List m).map (fun p => p ^ 2)).sum) =
      (∑ k : ZMod (2 * m + 1), (1 + boolSign (f k) * boolSign (f (k + 1)))) - 2 := by
  have hid := eval_eq_zero_of_mem_boolCubeIdeal (lem_5_1_2_odd_cycle_sos4_proved m hm) f
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Function.comp_apply] at hid
  rw [list_eval_sq_sum]
  unfold oddCycleSoS4List
  rw [List.map_map, list_sum_toList_eq]
  simp only [Function.comp_apply]
  have hterm : ∑ k ∈ Finset.Icc 1 (2 * m - 1),
      (MvPolynomial.eval (boolSign ∘ f)
        (MvPolynomial.C (1 / 2 : ℝ) *
          ((MvPolynomial.X (0 : ZMod (2 * m + 1)) +
              MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * MvPolynomial.X (k : ZMod (2 * m + 1))) *
           (MvPolynomial.X (k : ZMod (2 * m + 1)) +
              MvPolynomial.X ((k + 1 : ℕ) : ZMod (2 * m + 1)))))) ^ 2 =
      (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * m - 1),
        ((boolSign (f 0) + (-1 : ℝ) ^ (k - 1) * boolSign (f (k : ZMod (2 * m + 1)))) *
         (boolSign (f (k : ZMod (2 * m + 1))) + boolSign (f ((k + 1 : ℕ) : ZMod (2 * m + 1))))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
    ring
  rw [hterm]
  linarith

lemma ccGraph_hasCSoS_two_of_ge_bStar (m s : ℕ) (hm : 1 ≤ m) (γ : ℝ)
    (hγ : 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ) +
      (2 * (m : ℝ) + 1) ≤ γ) :
    HasCSoS (CCGraph m s) γ 2 := by
  set bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ)
  set bStar : ℝ := bC + (2 * (m : ℝ) + 1)
  let sideSquares : (CCVert m s → BellVar (CCVert m s)) → List (BellCommAlg (CCVert m s)) :=
    fun side =>
      let cyc : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
          (oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p
      let clq : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
          MvPolynomial.C (Real.sqrt (1 / 2 : ℝ)) * ∑ a : Fin (2 * s + 1), MvPolynomial.X (side (k, a))
      cyc ++ clq
  let ps : List (BellCommAlg (CCVert m s)) :=
    [MvPolynomial.C (Real.sqrt (γ - bStar))] ++
      diffLaplacianSquares m s ++ sideSquares Sum.inl ++ sideSquares Sum.inr
  refine ⟨ps, ?_, ?_⟩
  · intro p hp
    simp only [ps, List.mem_append, List.mem_singleton] at hp
    rcases hp with ((rfl | hdiff) | hL) | hR
    · simp [MvPolynomial.totalDegree_C]
    · exact le_trans (diffLaplacianSquares_deg m s p hdiff) (by omega)
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hL
      rcases hL with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, rfl⟩
      · exact le_trans (totalDegree_embedPoly_le _ _) (oddCycleSoS4List_deg m q hq)
      · refine le_trans (totalDegree_C_mul_le _ _) ?_
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a _ => ?_)
        exact le_trans (le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)) (by omega)
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hR
      rcases hR with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, rfl⟩
      · exact le_trans (totalDegree_embedPoly_le _ _) (oddCycleSoS4List_deg m q hq)
      · refine le_trans (totalDegree_C_mul_le _ _) ?_
        refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun a _ => ?_)
        exact le_trans (le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _)) (by omega)
  · rw [bellCommIdeal_eq_boolCubeIdeal, mem_boolCubeIdeal_iff_eval_bool]
    intro f
    set x : BellVar (CCVert m s) → ℝ := boolSign ∘ f
    have hside : ∀ (side : CCVert m s → BellVar (CCVert m s)),
        MvPolynomial.eval x (((sideSquares side).map (fun p => p ^ 2)).sum) =
        (1 / 2 : ℝ) * (bStar - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (side p) * graphLaplacian (CCGraph m s) p q * x (side q)) := by
      intro side
      rw [ccGraph_laplacian_form m s hm]
      simp only [sideSquares, List.map_append, List.sum_append, map_add, list_eval_sq_sum]
      have hcyc : (((Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
            (oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          ∑ a : Fin (2 * s + 1),
            ((∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2) := by
        rw [list_flatMap_map_sum]
        have hinner : ∀ a : Fin (2 * s + 1),
            (((oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p).map
              (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
            (∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2 := by
          intro a
          have hpull : ∀ l : List (MvPolynomial (ZMod (2 * m + 1)) ℝ),
              ((l.map fun p => embedPoly (fun k => side (k, a)) p).map
                (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
              MvPolynomial.eval (boolSign ∘ fun k => f (side (k, a))) ((l.map (fun p => p ^ 2)).sum) := by
            intro l; induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, map_add, map_pow, eval_embedPoly, ih]
              rfl
          rw [hpull, oddCycleSoS4List_eval_bool m hm]
          rfl
        simp_rw [hinner, list_sum_toList_eq]
      have hclq : (((Finset.univ : Finset (ZMod (2 * m + 1))).toList.map fun k =>
            MvPolynomial.C (Real.sqrt (1 / 2 : ℝ)) * ∑ a : Fin (2 * s + 1), MvPolynomial.X (side (k, a))).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1), (∑ a : Fin (2 * s + 1), x (side (k, a))) ^ 2 := by
        rw [List.map_map, list_sum_toList_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.eval_C, map_sum, MvPolynomial.eval_X,
          mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hones_clq : ∀ k : ZMod (2 * m + 1),
          ∑ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = ((2 * s + 1 : ℕ) : ℝ) := by
        intro k
        have h1 : ∀ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = 1 :=
          fun a => boolSign_mul_self (f (side (k, a)))
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcyc_sq : ∀ a : Fin (2 * s + 1),
          ∑ k : ZMod (2 * m + 1),
            (x (side (k, a)) - x (side (k + 1, a))) * (x (side (k, a)) - x (side (k + 1, a))) =
          8 * (m : ℝ) - 2 * ((∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2) := by
        intro a
        have ht : ∀ k : ZMod (2 * m + 1),
            (x (side (k, a)) - x (side (k + 1, a))) * (x (side (k, a)) - x (side (k + 1, a))) =
            4 - 2 * (1 + x (side (k, a)) * x (side (k + 1, a))) := by
          intro k
          have h1 : x (side (k, a)) ^ 2 = 1 := boolSign_sq (f (side (k, a)))
          have h2 : x (side (k + 1, a)) ^ 2 = 1 := boolSign_sq (f (side (k + 1, a)))
          nlinarith
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring
      rw [hcyc, hclq]
      simp_rw [hcyc_sq, hones_clq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← sq]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [bStar, bC]
      push_cast
      ring
    have hbell : MvPolynomial.eval x (bellOpComm (CCGraph m s)) =
        ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      unfold bellOpComm
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hsymm_L : ∀ p q : CCVert m s, graphLaplacian (CCGraph m s) p q = graphLaplacian (CCGraph m s) q p := by
      intro p q; unfold graphLaplacian; simp only [Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq, Ne.symm hpq, (CCGraph m s).adj_comm]
    have hpolar :
        (1 / 2 : ℝ) * (∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q))) +
        (1 / 2 : ℝ) * (bStar - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
        (1 / 2 : ℝ) * (bStar - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) =
        bStar - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      have hcross : ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) =
          ∑ p : CCVert m s, ∑ q : CCVert m s,
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hsymm_L q p]; ring
      have hexp : ∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) := by
        have ht : ∀ p q : CCVert m s,
            (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) +
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) := fun _ _ => by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hexp, hcross]
      ring
    simp only [ps, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      map_sub, map_add, map_pow, MvPolynomial.eval_C, Real.sq_sqrt (sub_nonneg.mpr hγ)]
    rw [hbell, diffLaplacianSquares_eval m s hm x, hside Sum.inl, hside Sum.inr]
    linarith [hpolar]

/-! ### 7. Regime 2 (`β_C ≤ γ < β_*`): Exact `dCSoS = 2s + 2` -/

lemma ccGraph_hasCSoS_s_add_one_of_ge_bC (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s)
    (hFSP : FSP16OddCliqueSoSHyp s) (γ : ℝ)
    (hγ : 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ) ≤ γ) :
    HasCSoS (CCGraph m s) γ (s + 1) := by
  rcases hFSP with ⟨qs, hqs_deg, hqs_id⟩
  set bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ)
  let c : ℝ := Real.sqrt (1 / 2 : ℝ)
  let sideSquares : (CCVert m s → BellVar (CCVert m s)) → List (BellCommAlg (CCVert m s)) :=
    fun side =>
      let cyc : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
          (oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p
      let clq : List (BellCommAlg (CCVert m s)) :=
        (Finset.univ : Finset (ZMod (2 * m + 1))).toList.flatMap fun k =>
          qs.map fun q => MvPolynomial.C c * embedPoly (fun a => side (k, a)) q
      cyc ++ clq
  let ps : List (BellCommAlg (CCVert m s)) :=
    [MvPolynomial.C (Real.sqrt (γ - bC))] ++
      diffLaplacianSquares m s ++ sideSquares Sum.inl ++ sideSquares Sum.inr
  refine ⟨ps, ?_, ?_⟩
  · intro p hp
    simp only [ps, List.mem_append, List.mem_singleton] at hp
    rcases hp with ((rfl | hdiff) | hL) | hR
    · simp [MvPolynomial.totalDegree_C]
    · exact le_trans (diffLaplacianSquares_deg m s p hdiff) (by omega)
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hL
      rcases hL with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, q, hq, rfl⟩
      · exact le_trans (totalDegree_embedPoly_le _ _) (le_trans (oddCycleSoS4List_deg m q hq) (by omega))
      · exact le_trans (totalDegree_C_mul_le _ _)
          (le_trans (totalDegree_embedPoly_le _ _) (hqs_deg q hq))
    · simp only [sideSquares, List.mem_append, List.mem_flatMap, List.mem_map] at hR
      rcases hR with ⟨a, _, q, hq, rfl⟩ | ⟨k, _, q, hq, rfl⟩
      · exact le_trans (totalDegree_embedPoly_le _ _) (le_trans (oddCycleSoS4List_deg m q hq) (by omega))
      · exact le_trans (totalDegree_C_mul_le _ _)
          (le_trans (totalDegree_embedPoly_le _ _) (hqs_deg q hq))
  · rw [bellCommIdeal_eq_boolCubeIdeal, mem_boolCubeIdeal_iff_eval_bool]
    intro f
    set x : BellVar (CCVert m s) → ℝ := boolSign ∘ f
    have hside : ∀ (side : CCVert m s → BellVar (CCVert m s)),
        MvPolynomial.eval x (((sideSquares side).map (fun p => p ^ 2)).sum) =
        (1 / 2 : ℝ) * (bC - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (side p) * graphLaplacian (CCGraph m s) p q * x (side q)) := by
      intro side
      rw [ccGraph_laplacian_form m s hm]
      simp only [sideSquares, List.map_append, List.sum_append, map_add, list_eval_sq_sum]
      have hcyc : (((Finset.univ : Finset (Fin (2 * s + 1))).toList.flatMap fun a =>
            (oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          ∑ a : Fin (2 * s + 1),
            ((∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2) := by
        rw [list_flatMap_map_sum]
        have hinner : ∀ a : Fin (2 * s + 1),
            (((oddCycleSoS4List m).map fun p => embedPoly (fun k => side (k, a)) p).map
              (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
            (∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2 := by
          intro a
          have hpull : ∀ l : List (MvPolynomial (ZMod (2 * m + 1)) ℝ),
              ((l.map fun p => embedPoly (fun k => side (k, a)) p).map
                (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
              MvPolynomial.eval (boolSign ∘ fun k => f (side (k, a))) ((l.map (fun p => p ^ 2)).sum) := by
            intro l; induction l with
            | nil => simp
            | cons p t ih =>
              simp only [List.map_cons, List.sum_cons, map_add, map_pow, eval_embedPoly, ih]
              rfl
          rw [hpull, oddCycleSoS4List_eval_bool m hm]
          rfl
        simp_rw [hinner, list_sum_toList_eq]
      have hclq : (((Finset.univ : Finset (ZMod (2 * m + 1))).toList.flatMap fun k =>
            qs.map fun q => MvPolynomial.C c * embedPoly (fun a => side (k, a)) q).map
          (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
          (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1), ((∑ a : Fin (2 * s + 1), x (side (k, a))) ^ 2 - 1) := by
        rw [list_flatMap_map_sum]
        have hinner : ∀ k : ZMod (2 * m + 1),
            ((qs.map fun q => MvPolynomial.C c * embedPoly (fun a => side (k, a)) q).map
              (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
            (1 / 2 : ℝ) * ((∑ a : Fin (2 * s + 1), x (side (k, a))) ^ 2 - 1) := by
          intro k
          have hpull : ∀ l : List (MvPolynomial (Fin (2 * s + 1)) ℝ),
              ((l.map fun q => MvPolynomial.C c * embedPoly (fun a => side (k, a)) q).map
                (fun p => (MvPolynomial.eval x p) ^ 2)).sum =
              (1 / 2 : ℝ) * MvPolynomial.eval (boolSign ∘ fun a => f (side (k, a))) ((l.map (fun q => q ^ 2)).sum) := by
            intro l; induction l with
            | nil => simp
            | cons q t ih =>
              simp only [List.map_cons, List.sum_cons, map_add, map_mul, map_pow, MvPolynomial.eval_C,
                eval_embedPoly, mul_pow, c, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), ih]
              change (1 / 2 : ℝ) * (MvPolynomial.eval (boolSign ∘ fun a => f (side (k, a))) q) ^ 2 + _ = _
              ring
          rw [hpull]
          have hqs_ev := eval_eq_zero_of_mem_boolCubeIdeal hqs_id (fun a => f (side (k, a)))
          simp only [map_sub, map_pow, map_one, map_sum, MvPolynomial.eval_X, Function.comp_apply] at hqs_ev
          have heq : MvPolynomial.eval (boolSign ∘ fun a => f (side (k, a))) ((qs.map (fun q => q ^ 2)).sum) =
              (∑ a : Fin (2 * s + 1), x (side (k, a))) ^ 2 - 1 := by
            dsimp only [x, Function.comp_apply]
            linarith
          rw [heq]
        simp_rw [hinner, list_sum_toList_eq, ← Finset.mul_sum]
      have hones_clq : ∀ k : ZMod (2 * m + 1),
          ∑ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = ((2 * s + 1 : ℕ) : ℝ) := by
        intro k
        have h1 : ∀ a : Fin (2 * s + 1), x (side (k, a)) * x (side (k, a)) = 1 :=
          fun a => boolSign_mul_self (f (side (k, a)))
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcyc_sq : ∀ a : Fin (2 * s + 1),
          ∑ k : ZMod (2 * m + 1),
            (x (side (k, a)) - x (side (k + 1, a))) * (x (side (k, a)) - x (side (k + 1, a))) =
          8 * (m : ℝ) - 2 * ((∑ k : ZMod (2 * m + 1), (1 + x (side (k, a)) * x (side (k + 1, a)))) - 2) := by
        intro a
        have ht : ∀ k : ZMod (2 * m + 1),
            (x (side (k, a)) - x (side (k + 1, a))) * (x (side (k, a)) - x (side (k + 1, a))) =
            4 - 2 * (1 + x (side (k, a)) * x (side (k + 1, a))) := by
          intro k
          have h1 : x (side (k, a)) ^ 2 = 1 := boolSign_sq (f (side (k, a)))
          have h2 : x (side (k + 1, a)) ^ 2 = 1 := boolSign_sq (f (side (k + 1, a)))
          nlinarith
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, ← Finset.mul_sum]
        push_cast; ring
      rw [hcyc, hclq]
      simp_rw [hcyc_sq, hones_clq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← sq]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [bC]
      push_cast
      ring
    have hbell : MvPolynomial.eval x (bellOpComm (CCGraph m s)) =
        ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      unfold bellOpComm
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hsymm_L : ∀ p q : CCVert m s, graphLaplacian (CCGraph m s) p q = graphLaplacian (CCGraph m s) q p := by
      intro p q; unfold graphLaplacian; simp only [Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq, Ne.symm hpq, (CCGraph m s).adj_comm]
    have hpolar :
        (1 / 2 : ℝ) * (∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q))) +
        (1 / 2 : ℝ) * (bC - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
        (1 / 2 : ℝ) * (bC - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) =
        bC - ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
      have hcross : ∑ p : CCVert m s, ∑ q : CCVert m s,
          x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) =
          ∑ p : CCVert m s, ∑ q : CCVert m s,
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [hsymm_L q p]; ring
      have hexp : ∑ p : CCVert m s, ∑ q : CCVert m s,
          (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) +
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q)) -
          (∑ p, ∑ q, x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q)) := by
        have ht : ∀ p q : CCVert m s,
            (x (Sum.inl p) - x (Sum.inr p)) * graphLaplacian (CCGraph m s) p q * (x (Sum.inl q) - x (Sum.inr q)) =
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) +
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inl p) * graphLaplacian (CCGraph m s) p q * x (Sum.inr q) -
            x (Sum.inr p) * graphLaplacian (CCGraph m s) p q * x (Sum.inl q) := fun _ _ => by ring
        simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hexp, hcross]
      ring
    simp only [ps, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      map_sub, map_add, map_pow, MvPolynomial.eval_C, Real.sq_sqrt (sub_nonneg.mpr hγ)]
    rw [hbell, diffLaplacianSquares_eval m s hm x, hside Sum.inl, hside Sum.inr]
    linarith [hpolar]

/-- Regime 2 lower bound: for `γ < β_*`, `¬ HasCSoS (CCGraph m s) γ r` for all `r ≤ s`. -/
lemma ccGraph_not_hasCSoS_of_lt_bStar (m s : ℕ) (hm : 1 ≤ m)
    (hGL : GrigorievLaurentKnapsackHyp s) (γ : ℝ)
    (hγ : γ < 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ) +
      (2 * (m : ℝ) + 1))
    (r : ℕ) (hr : r ≤ s) :
    ¬ HasCSoS (CCGraph m s) γ r := by
  rintro ⟨ps, hdeg, hid⟩
  rcases hGL with ⟨E, hE1, hE_id, hE_sq, hE_psd⟩
  set bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) + 8 * (2 * (s : ℝ) + 1) * (m : ℝ)
  let altSign : ZMod (2 * m + 1) → ℝ := fun k => (-1 : ℝ) ^ k.val
  let φ : BellCommAlg (CCVert m s) →ₐ[ℝ] MvPolynomial (Fin (2 * s + 1)) ℝ :=
    MvPolynomial.aeval fun v => match v with
      | Sum.inl (k, a) => MvPolynomial.C (altSign k) * MvPolynomial.X a
      | Sum.inr (k, a) => MvPolynomial.C (altSign k) * MvPolynomial.X a
  have hφ_ideal : ∀ q ∈ bellCommIdeal (CCVert m s), φ q ∈ boolCubeIdeal (Fin (2 * s + 1)) := by
    intro q hq
    rw [bellCommIdeal_eq_boolCubeIdeal] at hq
    refine Submodule.span_induction
      (s := { g | ∃ v : BellVar (CCVert m s), g = (MvPolynomial.X v) ^ 2 - 1 })
      (p := fun g _ => φ g ∈ boolCubeIdeal (Fin (2 * s + 1))) ?_ ?_ ?_ ?_ hq
    · rintro g ⟨v, rfl⟩
      rcases v with ⟨k, a⟩ | ⟨k, a⟩ <;>
      · have hsq : altSign k ^ 2 = 1 := by
          dsimp only [altSign]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hCsq : (MvPolynomial.C (altSign k) : MvPolynomial (Fin (2 * s + 1)) ℝ) ^ 2 = 1 := by
          rw [← map_pow, hsq, map_one]
        rw [map_sub, map_pow, map_one]
        simp only [φ, MvPolynomial.aeval_X, mul_pow]
        rw [hCsq, one_mul]
        exact Ideal.subset_span ⟨a, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  have hφ_deg : ∀ p : BellCommAlg (CCVert m s), (φ p).totalDegree ≤ p.totalDegree := by
    intro p
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun d hd => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
    have hprod : (φ (d.prod fun v e => MvPolynomial.X v ^ e)).totalDegree ≤ d.sum fun _ e => e := by
      rw [Finsupp.prod, map_prod]
      refine le_trans (MvPolynomial.totalDegree_finset_prod _ _) ?_
      rw [Finsupp.sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [map_pow]
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      rcases v with ⟨k, a⟩ | ⟨k, a⟩ <;>
      · simp only [φ, MvPolynomial.aeval_X]
        have hle1 : (MvPolynomial.C (altSign k) * MvPolynomial.X a).totalDegree ≤ 1 :=
          le_trans (totalDegree_C_mul_le _ _) (le_of_eq (MvPolynomial.totalDegree_X (R := ℝ) _))
        nlinarith
    have hc : (algebraMap ℝ (MvPolynomial (Fin (2 * s + 1)) ℝ) (p.coeff d) *
        φ (d.prod fun v e => MvPolynomial.X v ^ e)).totalDegree ≤
        (φ (d.prod fun v e => MvPolynomial.X v ^ e)).totalDegree :=
      totalDegree_C_mul_le (p.coeff d) _
    have hdp : (d.sum fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : BellVar (CCVert m s) →₀ ℕ => s.sum fun _ e => e) hd
    exact le_trans hc (le_trans hprod hdp)
  have hφ_bell :
      φ (MvPolynomial.C γ - bellOpComm (CCGraph m s)) -
        (MvPolynomial.C (γ - bC) + MvPolynomial.C (2 * (m : ℝ) + 1) *
          ((∑ a : Fin (2 * s + 1), MvPolynomial.X a) ^ 2 - 1)) ∈
        boolCubeIdeal (Fin (2 * s + 1)) := by
    rw [mem_boolCubeIdeal_iff_eval_bool]
    intro f
    let valVec : BellVar (CCVert m s) → ℝ := fun v => match v with
      | Sum.inl (k, a) => altSign k * boolSign (f a)
      | Sum.inr (k, a) => altSign k * boolSign (f a)
    have hφ_eval : ∀ q : BellCommAlg (CCVert m s),
        MvPolynomial.eval (boolSign ∘ f) (φ q) = MvPolynomial.eval valVec q := by
      intro q
      have hhom : (MvPolynomial.aeval (boolSign ∘ f)).comp φ = MvPolynomial.aeval valVec := by
        ext v
        rcases v with ⟨k, a⟩ | ⟨k, a⟩ <;> simp [φ, valVec]
      have h1 := AlgHom.congr_fun hhom q
      simpa using h1
    have hbell : MvPolynomial.eval valVec (bellOpComm (CCGraph m s)) =
        bC - (2 * (m : ℝ) + 1) * ((∑ a : Fin (2 * s + 1), boolSign (f a)) ^ 2 - 1) := by
      have hlhs : MvPolynomial.eval valVec (bellOpComm (CCGraph m s)) =
          ∑ p : CCVert m s, ∑ q : CCVert m s,
            (altSign p.1 * boolSign (f p.2)) * graphLaplacian (CCGraph m s) p q *
            (altSign q.1 * boolSign (f q.2)) := by
        unfold bellOpComm
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, valVec]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hlhs, ccGraph_laplacian_form m s hm]
      have : NeZero (2 * m + 1) := ⟨by omega⟩
      have halt_sq : ∀ k : ZMod (2 * m + 1), altSign k ^ 2 = 1 := fun k => by
        dsimp only [altSign]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcyc_eq : ∀ a : Fin (2 * s + 1),
          ∑ k : ZMod (2 * m + 1),
            (altSign k * boolSign (f a) - altSign (k + 1) * boolSign (f a)) *
            (altSign k * boolSign (f a) - altSign (k + 1) * boolSign (f a)) = 8 * (m : ℝ) := by
        intro a
        have ht : ∀ k : ZMod (2 * m + 1),
            (altSign k * boolSign (f a) - altSign (k + 1) * boolSign (f a)) *
            (altSign k * boolSign (f a) - altSign (k + 1) * boolSign (f a)) =
            if k.val = 2 * m then (0 : ℝ) else 4 := by
          intro k
          have hlt : k.val < 2 * m + 1 := ZMod.val_lt k
          have hba : boolSign (f a) ^ 2 = 1 := boolSign_sq (f a)
          by_cases hlast : k.val = 2 * m
          · have hk1 : (k + 1).val = 0 := by
              have hk_eq : k = ((2 * m : ℕ) : ZMod (2 * m + 1)) := by
                rw [← ZMod.natCast_zmod_val k, hlast]
              rw [hk_eq]
              have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
              rw [Nat.cast_add, Nat.cast_one] at hself
              rw [hself, ZMod.val_zero]
            have ha0 : altSign k = 1 := by dsimp only [altSign]; rw [hlast, pow_mul]; norm_num
            have ha1 : altSign (k + 1) = 1 := by dsimp only [altSign]; rw [hk1]; norm_num
            simp [hlast, ha0, ha1]
          · have hlt2m : k.val + 1 < 2 * m + 1 := by omega
            have hk1 : (k + 1).val = k.val + 1 := by
              have : k + 1 = ((k.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
                rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
              rw [this, ZMod.val_natCast_of_lt hlt2m]
            have hstep : altSign (k + 1) = -altSign k := by
              dsimp only [altSign]; rw [hk1, pow_succ]; ring
            rw [if_neg hlast, hstep]
            nlinarith [halt_sq k, hba]
        simp_rw [ht]
        set klast : ZMod (2 * m + 1) := ((2 * m : ℕ) : ZMod (2 * m + 1))
        have hklast : klast.val = 2 * m := ZMod.val_natCast_of_lt (by omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast), if_pos hklast, zero_add]
        have hother : ∀ k ∈ Finset.univ.erase klast, (if k.val = 2 * m then (0 : ℝ) else 4) = 4 := by
          intro k hk
          have hne : k ≠ klast := (Finset.mem_erase.mp hk).1
          have hne_val : k.val ≠ 2 * m := fun hv => hne (ZMod.val_injective (2 * m + 1) (hv.trans hklast.symm))
          simp [hne_val]
        rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ klast),
          Finset.card_univ, ZMod.card, nsmul_eq_mul]
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]; push_cast; ring
      have hclq_eq : ∀ k : ZMod (2 * m + 1),
          (((2 * s + 1 : ℕ) : ℝ) * (∑ a : Fin (2 * s + 1), (altSign k * boolSign (f a)) * (altSign k * boolSign (f a))) -
            (∑ a : Fin (2 * s + 1), altSign k * boolSign (f a)) * (∑ b : Fin (2 * s + 1), altSign k * boolSign (f b))) =
          4 * (s : ℝ) * ((s : ℝ) + 1) - ((∑ a : Fin (2 * s + 1), boolSign (f a)) ^ 2 - 1) := by
        intro k
        have hones : ∑ a : Fin (2 * s + 1), (altSign k * boolSign (f a)) * (altSign k * boolSign (f a)) =
            ((2 * s + 1 : ℕ) : ℝ) := by
          have ht : ∀ a : Fin (2 * s + 1), (altSign k * boolSign (f a)) * (altSign k * boolSign (f a)) = 1 := by
            intro a; nlinarith [halt_sq k, boolSign_sq (f a)]
          simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hones, ← Finset.mul_sum]
        have hsq : (altSign k * ∑ a : Fin (2 * s + 1), boolSign (f a)) *
            (altSign k * ∑ a : Fin (2 * s + 1), boolSign (f a)) =
            (∑ a : Fin (2 * s + 1), boolSign (f a)) ^ 2 := by
          nlinarith [halt_sq k]
        rw [hsq]; push_cast; ring
      simp_rw [hcyc_eq, hclq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul]
      dsimp only [bC]
      push_cast; ring
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Function.comp_apply]
    rw [hφ_eval (MvPolynomial.C γ), hφ_eval (bellOpComm (CCGraph m s)), MvPolynomial.eval_C, hbell]
    ring
  have hE_zero1 : E (φ (MvPolynomial.C γ - bellOpComm (CCGraph m s) - (ps.map (fun p => p ^ 2)).sum)) = 0 :=
    hE_id _ (hφ_ideal _ hid)
  have hE_zero2 : E (φ (MvPolynomial.C γ - bellOpComm (CCGraph m s)) -
      (MvPolynomial.C (γ - bC) + MvPolynomial.C (2 * (m : ℝ) + 1) *
        ((∑ a : Fin (2 * s + 1), MvPolynomial.X a) ^ 2 - 1))) = 0 :=
    hE_id _ hφ_bell
  have hE_val : E (MvPolynomial.C (γ - bC) + MvPolynomial.C (2 * (m : ℝ) + 1) *
      ((∑ a : Fin (2 * s + 1), MvPolynomial.X a) ^ 2 - 1)) = γ - (bC + (2 * (m : ℝ) + 1)) := by
    have hC : ∀ c : ℝ, E (MvPolynomial.C c) = c := by
      intro c
      have : MvPolynomial.C c = c • (1 : MvPolynomial (Fin (2 * s + 1)) ℝ) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [this, map_smul, hE1, smul_eq_mul, mul_one]
    have hCmul : ∀ (c : ℝ) (q : MvPolynomial (Fin (2 * s + 1)) ℝ),
        E (MvPolynomial.C c * q) = c * E q := by
      intro c q
      have : MvPolynomial.C c * q = c • q := by rw [Algebra.smul_def]; rfl
      rw [this, map_smul, smul_eq_mul]
    rw [map_add, hC, hCmul, map_sub, hE_sq, hE1]
    ring
  have hE_sos : 0 ≤ E (φ ((ps.map (fun p => p ^ 2)).sum)) := by
    have hgen : ∀ l : List (BellCommAlg (CCVert m s)),
        (∀ p ∈ l, p.totalDegree ≤ r) → 0 ≤ E (φ ((l.map (fun p => p ^ 2)).sum)) := by
      intro l hl
      induction l with
      | nil => simp
      | cons p t ih =>
        have hp := hl p (List.mem_cons_self ..)
        have ht := fun q hq => hl q (List.mem_cons_of_mem p hq)
        simp only [List.map_cons, List.sum_cons, map_add, map_pow]
        have hp_nn : 0 ≤ E ((φ p) ^ 2) := hE_psd (φ p) (le_trans (hφ_deg p) (le_trans hp hr))
        linarith [ih ht]
    exact hgen ps hdeg
  rw [map_sub, map_sub] at hE_zero1
  rw [map_sub, hE_val] at hE_zero2
  dsimp only [bC] at hE_zero2
  linarith [hE_zero1, hE_zero2, hE_sos, hγ]

/-! ### 8. Final Assembly: `thm_1_4_b_cycle_clique_proved` -/

theorem thm_1_4_b_cycle_clique_proved (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s)
    (hGL : GrigorievLaurentKnapsackHyp s)
    (hFSP : FSP16OddCliqueSoSHyp s) :
    let H := boxProd (oddCycleGraph m) (oddCliqueGraph s)
    let bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) +
      8 * (2 * (s : ℝ) + 1) * (m : ℝ)
    let bStar : ℝ := bC + (2 * (m : ℝ) + 1)
    let bQ : ℝ := (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
      (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 * (m : ℝ) + 2 * (s : ℝ) + 2) ≤ bQ - bC ∧
    (2 * (s : ℝ) + 1) ≤ bQ - bStar ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bStar → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ((2 * s + 2 : ℕ) : WithTop ℕ)) ∧
    (∀ γ : ℝ, bStar ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by
  intro H bC bStar bQ
  have hbetaC : betaC H = bC := ccGraph_betaC_eq m s hm
  have hwit : ∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ :=
    ccGraph_oneQubit_attains_bQ m s hm hs
  have hnc_bQ : HasNCSoS H bQ 1 :=
    hasNCSoS_one_of_hasCSoS_one H bQ (ccGraph_hasCSoS_one_of_ge_bQ m s hm bQ le_rfl)
  have hbetaQ_le : betaQ H ≤ bQ := betaQ_le_of_hasNCSoS hnc_bQ
  have hbetaQ_ge : bQ ≤ betaQ H := by
    rcases hwit with ⟨S, _, hSval⟩
    unfold betaQ
    refine le_csSup ⟨bQ, ?_⟩ ⟨S, hSval.symm⟩
    rintro _ ⟨S', rfl⟩
    exact quantumStrategy_val_le_of_hasNCSoS hnc_bQ S'
  have hbetaQ : betaQ H = bQ := le_antisymm hbetaQ_le hbetaQ_ge
  have hgap1 : (2 * (m : ℝ) + 2 * (s : ℝ) + 2) ≤ bQ - bC := by
    have h1 := oddCycle_gap_ge_one m hm
    have hs_pos : (0 : ℝ) ≤ 2 * (s : ℝ) + 1 := by positivity
    have hdiff : bQ - bC = (2 * (m : ℝ) + 1) +
        (2 * (s : ℝ) + 1) * (4 - 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1)))) := by
      dsimp only [bQ, bC]; ring
    nlinarith
  have hgap2 : (2 * (s : ℝ) + 1) ≤ bQ - bStar := by
    dsimp only [bStar]; linarith
  refine ⟨hbetaC, hbetaQ, hwit, hgap1, hgap2, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    have hγQ : γ < betaQ H := by rw [hbetaQ]; linarith
    have hγC : γ < betaC H := by rw [hbetaC]; exact hγ
    exact ⟨dNCSoS_eq_top_of_lt_betaQ hγQ, dCSoS_eq_top_of_lt_betaC hγC⟩
  · intro γ hγ1 hγ2
    have hγQ : γ < betaQ H := by rw [hbetaQ]; linarith
    refine ⟨dNCSoS_eq_top_of_lt_betaQ hγQ, ?_⟩
    apply le_antisymm
    · unfold dCSoS
      exact sInf_le ⟨s + 1, by exact_mod_cast (show 2 * s + 2 = 2 * (s + 1) by omega),
        ccGraph_hasCSoS_s_add_one_of_ge_bC m s hm hs hFSP γ hγ1⟩
    · unfold dCSoS
      refine le_sInf ?_
      rintro d ⟨r, rfl, hcr⟩
      have hrs : s + 1 ≤ r := by
        by_contra hlt
        exact ccGraph_not_hasCSoS_of_lt_bStar m s hm hGL γ hγ2 r (by omega) hcr
      exact_mod_cast (show 2 * s + 2 ≤ 2 * r by omega)
  · intro γ hγ1 hγ2
    have hγQ : γ < betaQ H := by rw [hbetaQ]; exact hγ2
    refine ⟨dNCSoS_eq_top_of_lt_betaQ hγQ, ?_⟩
    apply le_antisymm
    · unfold dCSoS
      exact sInf_le ⟨2, rfl, ccGraph_hasCSoS_two_of_ge_bStar m s hm γ hγ1⟩
    · exact (lem_5_1_1_sos2_to_ncsos2_proved H γ).2 hγQ
  · intro γ hγ
    have hc1 : HasCSoS H γ 1 := ccGraph_hasCSoS_one_of_ge_bQ m s hm γ hγ
    have hnc1 : HasNCSoS H γ 1 := hasNCSoS_one_of_hasCSoS_one H γ hc1
    constructor
    · apply le_antisymm
      · unfold dNCSoS; exact sInf_le ⟨1, rfl, hnc1⟩
      · unfold dNCSoS
        refine le_sInf ?_
        rintro d ⟨r, rfl, hnr⟩
        have hr1 : 1 ≤ r := by
          by_contra hlt
          have hr0 : r = 0 := by omega
          subst hr0
          exact ccGraph_not_hasNCSoS_zero m s hm γ hnr
        exact_mod_cast (show 2 ≤ 2 * r by omega)
    · apply le_antisymm
      · unfold dCSoS; exact sInf_le ⟨1, rfl, hc1⟩
      · unfold dCSoS
        refine le_sInf ?_
        rintro d ⟨r, rfl, hcr⟩
        have hr1 : 1 ≤ r := by
          by_contra hlt
          have hr0 : r = 0 := by omega
          subst hr0
          exact ccGraph_not_hasCSoS_zero m s hm γ hcr
        exact_mod_cast (show 2 ≤ 2 * r by omega)

end ProofComplexity.Proofs.XORBell.CycleClique
