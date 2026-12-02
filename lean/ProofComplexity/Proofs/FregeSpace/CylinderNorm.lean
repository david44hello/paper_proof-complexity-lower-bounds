/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.FregeSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Module.PID
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Multiparty Cylinder-Norm & Group-Product Bounds (Lemma 3.1)

Complete, unconditional proofs (zero cited hypotheses) of:
1. `lem_3_1_1_cylinder_gip_proved` — Subadditivity and submultiplicativity of `ν_{r_0}^ℂ`,
   exact uniform bias `E[(-1)^{GIP_{d+1, K}}] = (1 - 2^{-d})^K`, and BNS92 Cauchy–Schwarz
   discrepancy bound `|E[f (-1)^{GIP}]| ≤ ν_{r_0}^ℂ(f) (1 - 2^{-d})^{K / 2^d} ≤ ν_{r_0}^ℂ(f) exp(-K / 4^d)`.
2. `lem_3_1_2_finite_group_svd_proved` — Finite-group cylinder-norm bound
   `ν_{r_0}^ℂ(1[g_1 ⋯ g_{r_0} ∈ S]) ≤ √|S| · D^{r_0 - 1}` via orthogonal decomposition of
   the unitary left-regular representation `EuclideanSpace ℂ G` into irreducible subspaces.
3. `lem_3_1_3_virtually_abelian_proved` — Virtually-abelian (finite or infinite) cylinder-norm
   bound `ν_{r_0}^ℂ(1[g_1 ⋯ g_{r_0} ∈ S]) ≤ min(τ, √(D τ)) D^{r_0 - 1} = Λ(D, τ, r_0)` via
   Schreier + PID characteristic finite quotient and common-eigenvector coset-span irrep bound.
4. `lem_3_1_4_boolean_comb_proved` — Boolean combinations `(2Λ + 1)^{S_grp}` and sign-cells
   `(Λ + 1)^{d_grp}` over `𝒢_D`.
-/

open scoped Classical BigOperators ComplexOrder

namespace ProofComplexity.Proofs.FregeSpace

open ProofComplexity.FregeSpace

universe u

/-! ### 1. Basic Properties of `nuC` and Lemma 3.1(1) (BNS92) -/

/-- The feasible set defining `nuC f`. -/
def nuCSet {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : Set ℝ :=
  { B : ℝ |
    ∃ (M : ℕ) (c : Fin M → ℂ)
      (φ : Fin M → ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ),
      (∀ l a z, ‖φ l a z‖ ≤ 1) ∧
      (∀ y : GIPInput r0 K, f y = ∑ l : Fin M, c l * ∏ a : Fin r0, φ l a (omitPlayer a y)) ∧
      B = ∑ l : Fin M, ‖c l‖ }

lemma nuC_eq_sInf {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : nuC f = sInf (nuCSet f) := rfl

lemma nuCSet_bddBelow {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : BddBelow (nuCSet f) := by
  refine ⟨0, ?_⟩
  rintro B ⟨M, c, φ, _, _, rfl⟩
  exact Finset.sum_nonneg fun l _ => norm_nonneg (c l)

lemma nuCSet_nonempty {r0 K : ℕ} (hr0 : 2 ≤ r0) (f : GIPInput r0 K → ℂ) :
    (nuCSet f).Nonempty := by
  let e : Fin (Fintype.card (GIPInput r0 K)) ≃ GIPInput r0 K := (Fintype.equivFin _).symm
  let c : Fin (Fintype.card (GIPInput r0 K)) → ℂ := fun l => f (e l)
  let φ : Fin (Fintype.card (GIPInput r0 K)) →
      ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ :=
    fun l a z => if z = omitPlayer a (e l) then 1 else 0
  refine ⟨∑ l, ‖c l‖, Fintype.card (GIPInput r0 K), c, φ, ?_, ?_, rfl⟩
  · intro l a z; simp only [φ]; split_ifs <;> simp
  · intro y
    have hprod : ∀ l, (∏ a : Fin r0, φ l a (omitPlayer a y)) = if y = e l then 1 else 0 := by
      intro l
      by_cases hy : y = e l
      · subst hy
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun a _ => by simp [φ]
      · rw [if_neg hy]
        have hex : ∃ b : Fin r0, y b ≠ e l b := by
          by_contra hall
          push Not at hall
          exact hy (funext hall)
        rcases hex with ⟨b, hb⟩
        -- Since `r0 ≥ 2`, pick `a ≠ b` so `b` is visible in `omitPlayer a`!
        have ha_ex : ∃ a : Fin r0, a ≠ b := by
          by_cases hb0 : b.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = b.1 := congrArg Fin.val h; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = b.1 := congrArg Fin.val h; omega⟩
        rcases ha_ex with ⟨a, hab⟩
        have hne : omitPlayer a y ≠ omitPlayer a (e l) := by
          intro heq
          have := congrFun heq ⟨b, hab.symm⟩
          exact hb this
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [φ, hne])
    simp_rw [hprod]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp [c]
    · intro l _ hl
      have hne : y ≠ e l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma nuC_nonneg {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : 0 ≤ nuC f := by
  rw [nuC_eq_sInf]
  refine Real.sInf_nonneg ?_
  rintro B ⟨M, c, φ, _, _, hB⟩
  rw [hB]
  exact Finset.sum_nonneg fun l _ => norm_nonneg (c l)

lemma nuC_le_of_rep {r0 K : ℕ} (f : GIPInput r0 K → ℂ)
    (M : ℕ) (c : Fin M → ℂ)
    (φ : Fin M → ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ)
    (hφ : ∀ l a z, ‖φ l a z‖ ≤ 1)
    (hf : ∀ y : GIPInput r0 K, f y = ∑ l : Fin M, c l * ∏ a : Fin r0, φ l a (omitPlayer a y)) :
    nuC f ≤ ∑ l : Fin M, ‖c l‖ :=
  csInf_le (nuCSet_bddBelow f) ⟨M, c, φ, hφ, hf, rfl⟩

lemma nuC_const_le {r0 K : ℕ} (c₀ : ℂ) : nuC (fun _ : GIPInput r0 K => c₀) ≤ ‖c₀‖ := by
  have h := nuC_le_of_rep (fun _ : GIPInput r0 K => c₀) 1 (fun _ => c₀) (fun _ _ _ => 1)
    (fun _ _ _ => by simp) (fun _ => by simp)
  simpa using h

lemma nuC_add_le {r0 K : ℕ} (hr0 : 2 ≤ r0) (f g : GIPInput r0 K → ℂ) :
    nuC (fun y => f y + g y) ≤ nuC f + nuC g := by
  have hle : ∀ B₁ ∈ nuCSet f, ∀ B₂ ∈ nuCSet g, nuC (fun y => f y + g y) ≤ B₁ + B₂ := by
    rintro B₁ ⟨M₁, c₁, φ₁, hφ₁, hf, rfl⟩ B₂ ⟨M₂, c₂, φ₂, hφ₂, hg, rfl⟩
    let e : Fin (M₁ + M₂) ≃ Fin M₁ ⊕ Fin M₂ := finSumFinEquiv.symm
    let c : Fin (M₁ + M₂) → ℂ := fun l => Sum.elim c₁ c₂ (e l)
    let φ : Fin (M₁ + M₂) → ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ :=
      fun l => Sum.elim φ₁ φ₂ (e l)
    have hrep := nuC_le_of_rep (fun y => f y + g y) (M₁ + M₂) c φ
      (fun l a z => by cases he : e l <;> simp [φ, he, hφ₁, hφ₂])
      (fun y => by
        rw [hf y, hg y]
        have hsum := Equiv.sum_comp e (fun s => Sum.elim
          (fun l₁ => c₁ l₁ * ∏ a, φ₁ l₁ a (omitPlayer a y))
          (fun l₂ => c₂ l₂ * ∏ a, φ₂ l₂ a (omitPlayer a y)) s)
        rw [Fintype.sum_sum_type] at hsum
        simp only [Sum.elim_inl, Sum.elim_inr] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun l _ => ?_
        cases he : e l <;> simp [c, φ, he])
    have hnorm : ∑ l : Fin (M₁ + M₂), ‖c l‖ = ∑ l₁ : Fin M₁, ‖c₁ l₁‖ + ∑ l₂ : Fin M₂, ‖c₂ l₂‖ := by
      have hsum := Equiv.sum_comp e (fun s => Sum.elim (fun l₁ => ‖c₁ l₁‖) (fun l₂ => ‖c₂ l₂‖) s)
      rw [Fintype.sum_sum_type] at hsum
      simp only [Sum.elim_inl, Sum.elim_inr] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases he : e l <;> simp [c, he]
    exact hnorm ▸ hrep
  have h1 : ∀ B₂ ∈ nuCSet g, nuC (fun y => f y + g y) - B₂ ≤ nuC f := by
    intro B₂ hB₂
    exact le_csInf (nuCSet_nonempty hr0 f) fun B₁ hB₁ => by linarith [hle B₁ hB₁ B₂ hB₂]
  have h2 : nuC (fun y => f y + g y) - nuC f ≤ nuC g :=
    le_csInf (nuCSet_nonempty hr0 g) fun B₂ hB₂ => by linarith [h1 B₂ hB₂]
  linarith

lemma nuC_neg {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : nuC (fun y => -f y) = nuC f := by
  have hset : nuCSet (fun y => -f y) = nuCSet f := by
    ext B
    constructor
    · rintro ⟨M, c, φ, hφ, hf, rfl⟩
      refine ⟨M, fun l => -c l, φ, hφ, fun y => ?_, by simp⟩
      have h := hf y
      simp only [neg_mul, Finset.sum_neg_distrib]
      linear_combination -h
    · rintro ⟨M, c, φ, hφ, hf, rfl⟩
      refine ⟨M, fun l => -c l, φ, hφ, fun y => ?_, by simp⟩
      simp only [hf y, neg_mul, Finset.sum_neg_distrib]
  simp only [nuC_eq_sInf, hset]

lemma nuC_mul_le {r0 K : ℕ} (hr0 : 2 ≤ r0) (f g : GIPInput r0 K → ℂ) :
    nuC (fun y => f y * g y) ≤ nuC f * nuC g := by
  have hle : ∀ B₁ ∈ nuCSet f, ∀ B₂ ∈ nuCSet g, nuC (fun y => f y * g y) ≤ B₁ * B₂ := by
    rintro B₁ ⟨M₁, c₁, φ₁, hφ₁, hf, rfl⟩ B₂ ⟨M₂, c₂, φ₂, hφ₂, hg, rfl⟩
    let e : Fin (M₁ * M₂) ≃ Fin M₁ × Fin M₂ := finProdFinEquiv.symm
    let c : Fin (M₁ * M₂) → ℂ := fun l => c₁ (e l).1 * c₂ (e l).2
    let φ : Fin (M₁ * M₂) → ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ :=
      fun l a z => φ₁ (e l).1 a z * φ₂ (e l).2 a z
    have hrep := nuC_le_of_rep (fun y => f y * g y) (M₁ * M₂) c φ
      (fun l a z => by
        simp only [φ, norm_mul]
        calc ‖φ₁ (e l).1 a z‖ * ‖φ₂ (e l).2 a z‖ ≤ 1 * 1 :=
              mul_le_mul (hφ₁ _ _ _) (hφ₂ _ _ _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
      (fun y => by
        rw [hf y, hg y, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [c, φ, Finset.prod_mul_distrib]
        ring)
    have hnorm : ∑ l : Fin (M₁ * M₂), ‖c l‖ = (∑ l₁ : Fin M₁, ‖c₁ l₁‖) * (∑ l₂ : Fin M₂, ‖c₂ l₂‖) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun l _ => by simp [c]
    exact hnorm ▸ hrep
  have h1 : ∀ B₂ ∈ nuCSet g, 0 ≤ B₂ := fun B₂ ⟨_, c₂, _, _, _, h⟩ =>
    h ▸ Finset.sum_nonneg fun l _ => norm_nonneg (c₂ l)
  have h2 : ∀ B₁ ∈ nuCSet f, nuC (fun y => f y * g y) ≤ B₁ * nuC g := by
    intro B₁ hB₁
    by_cases hB10 : B₁ = 0
    · rcases nuCSet_nonempty hr0 g with ⟨B₂, hB₂⟩
      have h0 := hle B₁ hB₁ B₂ hB₂
      rw [hB10, zero_mul] at h0 ⊢
      exact h0
    · have hB1pos : 0 < B₁ := lt_of_le_of_ne
        (by rcases hB₁ with ⟨_, c₁, _, _, _, rfl⟩; exact Finset.sum_nonneg fun l _ => norm_nonneg (c₁ l))
        (Ne.symm hB10)
      have hdiv : nuC (fun y => f y * g y) / B₁ ≤ nuC g :=
        le_csInf (nuCSet_nonempty hr0 g) fun B₂ hB₂ =>
          (div_le_iff₀ hB1pos).mpr (by rw [mul_comm]; exact hle B₁ hB₁ B₂ hB₂)
      exact (div_le_iff₀ hB1pos).mp hdiv |>.trans_eq (mul_comm _ _)
  by_cases hg0 : nuC g = 0
  · rcases nuCSet_nonempty hr0 f with ⟨B₁, hB₁⟩
    have h := h2 B₁ hB₁
    rw [hg0, mul_zero] at h ⊢
    exact h
  · have hgpos : 0 < nuC g := lt_of_le_of_ne (nuC_nonneg g) (Ne.symm hg0)
    have hdiv : nuC (fun y => f y * g y) / nuC g ≤ nuC f :=
      le_csInf (nuCSet_nonempty hr0 f) fun B₁ hB₁ =>
        (div_le_iff₀ hgpos).mpr (h2 B₁ hB₁)
    exact (div_le_iff₀ hgpos).mp hdiv

lemma nuC_sum_le {r0 K : ℕ} (hr0 : 2 ≤ r0) {ι : Type*} (s : Finset ι)
    (f : ι → GIPInput r0 K → ℂ) :
    nuC (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, nuC (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : nuC (fun _ : GIPInput r0 K => (0 : ℂ)) ≤ 0 := by simpa using nuC_const_le (r0 := r0) (K := K) 0
    simpa using h0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (nuC_add_le hr0 (f a) (fun y => ∑ i ∈ s, f i y)).trans (by gcongr)

/-- Subset-restricted `GIP` on coordinates `M ⊆ Fin K`. -/
noncomputable def gipSubset {r0 K : ℕ} (M : Finset (Fin K)) (y : GIPInput r0 K) : Bool :=
  decide ((M.filter fun j => ∀ a : Fin r0, y a j = true).card % 2 = 1)

lemma bitSignC_gipSubset_eq_prod {r0 K : ℕ} (M : Finset (Fin K)) (y : GIPInput r0 K) :
    bitSignC (gipSubset M y) = ∏ j ∈ M, bitSignC (decide (∀ a : Fin r0, y a j = true)) := by
  induction M using Finset.induction_on with
  | empty => simp [gipSubset, bitSignC]
  | @insert j₀ M hj₀ ih =>
    rw [Finset.prod_insert hj₀, ← ih]
    unfold gipSubset
    rw [Finset.filter_insert]
    by_cases hall : ∀ a : Fin r0, y a j₀ = true
    · have hnot : j₀ ∉ M.filter (fun j => ∀ a : Fin r0, y a j = true) :=
        fun hm => hj₀ (Finset.mem_filter.mp hm).1
      rw [if_pos hall, Finset.card_insert_of_notMem hnot, decide_eq_true hall]
      by_cases hodd : (M.filter fun j => ∀ a : Fin r0, y a j = true).card % 2 = 1
      · have heven : ((M.filter fun j => ∀ a : Fin r0, y a j = true).card + 1) % 2 ≠ 1 := by omega
        simp [hodd, heven, bitSignC]
      · have hodd' : ((M.filter fun j => ∀ a : Fin r0, y a j = true).card + 1) % 2 = 1 := by omega
        simp [hodd, hodd', bitSignC]
    · rw [if_neg hall, decide_eq_false hall]
      simp [bitSignC]

lemma gipSubset_univ {r0 K : ℕ} (y : GIPInput r0 K) :
    gipSubset Finset.univ y = gip y := rfl

/-- Exact uniform expectation of `(-1)^{GIP_{m+1, M}}`: `(1 - 2^{-m})^{|M|}`. -/
lemma unifExpGIP_bitSignC_gipSubset (m K : ℕ) (M : Finset (Fin K)) :
    unifExpGIP (fun y : GIPInput (m + 1) K => bitSignC (gipSubset M y)) =
      (((1 - (2 : ℝ)⁻¹ ^ m) ^ M.card : ℝ) : ℂ) := by
  -- Factor `GIPInput (m + 1) K = Fin (m + 1) → Fin K → Bool ≃ (Fin K → Fin (m + 1) → Bool)`
  let e : GIPInput (m + 1) K ≃ (Fin K → Fin (m + 1) → Bool) :=
    { toFun := fun y j a => y a j
      invFun := fun z a j => z j a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ y : GIPInput (m + 1) K, bitSignC (gipSubset M y) =
      ∏ j : Fin K, ∑ col : Fin (m + 1) → Bool,
        if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), col a = true)) else 1 := by
    calc ∑ y : GIPInput (m + 1) K, bitSignC (gipSubset M y)
        = ∑ z : Fin K → Fin (m + 1) → Bool,
            ∏ j : Fin K, (if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), z j a = true)) else 1) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [bitSignC_gipSubset_eq_prod, ← Finset.prod_filter]
          congr 1; ext j; simp
      _ = ∏ j : Fin K, ∑ col : Fin (m + 1) → Bool,
            (if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), col a = true)) else 1) :=
          (Fintype.prod_sum (fun (j : Fin K) (col : Fin (m + 1) → Bool) =>
            if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), col a = true)) else 1)).symm
  have hcol_in : ∑ col : Fin (m + 1) → Bool, bitSignC (decide (∀ a : Fin (m + 1), col a = true)) =
      (2 : ℂ) ^ (m + 1) - 2 := by
    let allT : Fin (m + 1) → Bool := fun _ => true
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ allT)]
    have h1 : bitSignC (decide (∀ a : Fin (m + 1), allT a = true)) = -1 := by
      simp [allT, bitSignC]
    have hrest : ∑ col ∈ Finset.univ.erase allT,
        bitSignC (decide (∀ a : Fin (m + 1), col a = true)) =
        ((Finset.univ.erase allT).card : ℂ) := by
      calc ∑ col ∈ Finset.univ.erase allT, bitSignC (decide (∀ a : Fin (m + 1), col a = true))
          = ∑ _col ∈ Finset.univ.erase allT, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun col hcol => ?_
              have hne : col ≠ allT := (Finset.mem_erase.mp hcol).1
              have hnot : ¬ ∀ a : Fin (m + 1), col a = true := fun h => hne (funext h)
              simp [hnot, bitSignC]
        _ = ((Finset.univ.erase allT).card : ℂ) := by simp
    rw [h1, hrest, Finset.card_erase_of_mem (Finset.mem_univ allT), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  have hcol_out : ∑ _col : Fin (m + 1) → Bool, (1 : ℂ) = (2 : ℂ) ^ (m + 1) := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have hcard : (Fintype.card (GIPInput (m + 1) K) : ℂ) = ((2 : ℂ) ^ (m + 1)) ^ K := by
    simp only [GIPInput, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  unfold unifExpGIP
  rw [hsum, hcard]
  have hprod :
      ∏ j : Fin K, (∑ col : Fin (m + 1) → Bool,
        if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), col a = true)) else 1) =
      ((2 : ℂ) ^ (m + 1) - 2) ^ M.card * ((2 : ℂ) ^ (m + 1)) ^ (K - M.card) := by
    calc ∏ j : Fin K, (∑ col : Fin (m + 1) → Bool,
            if j ∈ M then bitSignC (decide (∀ a : Fin (m + 1), col a = true)) else 1)
        = ∏ j : Fin K, (if j ∈ M then ((2 : ℂ) ^ (m + 1) - 2) else (2 : ℂ) ^ (m + 1)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j ∈ M <;> simp [hj, hcol_in, hcol_out]
      _ = (∏ _j ∈ Finset.univ.filter (· ∈ M), ((2 : ℂ) ^ (m + 1) - 2)) *
          (∏ _j ∈ Finset.univ.filter (· ∉ M), ((2 : ℂ) ^ (m + 1))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ M)]
          congr 1
          · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      _ = ((2 : ℂ) ^ (m + 1) - 2) ^ M.card * ((2 : ℂ) ^ (m + 1)) ^ (K - M.card) := by
          rw [Finset.prod_const, Finset.prod_const]
          have h1 : (Finset.univ.filter (· ∈ M)).card = M.card := by
            congr 1; ext j; simp
          have h2 : (Finset.univ.filter (· ∉ M)).card = K - M.card := by
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K))) (p := (· ∈ M))
            rw [h1, Finset.card_univ, Fintype.card_fin] at htot
            omega
          rw [h1, h2]
  rw [hprod]
  have hMle : M.card ≤ K := by
    calc M.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ M
      _ = K := Fintype.card_fin K
  have h2pow_ne : ((2 : ℂ) ^ (m + 1)) ≠ 0 := by positivity
  have hsplitK : ((2 : ℂ) ^ (m + 1)) ^ K =
      ((2 : ℂ) ^ (m + 1)) ^ M.card * ((2 : ℂ) ^ (m + 1)) ^ (K - M.card) := by
    rw [← pow_add, Nat.add_sub_of_le hMle]
  rw [hsplitK, mul_inv, mul_assoc, ← mul_assoc (((2 : ℂ) ^ (m + 1)) ^ (K - M.card))⁻¹,
    mul_comm (((2 : ℂ) ^ (m + 1)) ^ (K - M.card))⁻¹, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ h2pow_ne), mul_one, ← inv_pow, ← mul_pow]
  push_cast
  congr 1
  rw [pow_succ, mul_inv, mul_sub]
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2mne : (2 : ℂ) ^ m ≠ 0 := by positivity
  field_simp [h2ne, h2mne]
  have hhalf : ((1 / 2 : ℂ) ^ m * (2 : ℂ) ^ m) = 1 := by
    rw [← mul_pow]; norm_num
  rw [mul_sub, mul_one, mul_comm ((2 : ℂ) ^ m), hhalf]

/-- Jensen inequality for `x ↦ x^n` on a finite average of nonnegative reals. -/
lemma avg_pow_le_avg_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, f i) ^ n ≤
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, f i ^ n := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconv := (convexOn_pow n).map_sum_le
    (t := (Finset.univ : Finset ι))
    (w := fun _ => ((Fintype.card ι : ℝ)⁻¹))
    (p := f)
    (fun _ _ => inv_nonneg.mpr hpos.le)
    (by simp [inv_mul_cancel₀ (ne_of_gt hpos)])
    (fun i _ => hf i)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv

/-- Core BNS92 Cauchy–Schwarz induction: for any bounded `(m + 1)`-party cylinder product `Φ`
    and any coordinate subset `M ⊆ Fin K`,
    `‖E[Φ · (-1)^{GIP_{m+1, M}}]‖^{2^m} ≤ (1 - 2^{-m})^{|M|}`. -/
lemma bns92_cylinder_pow_le : ∀ (m K : ℕ) (M : Finset (Fin K))
    (φ : ∀ a : Fin (m + 1), ({ b : Fin (m + 1) // b ≠ a } → Fin K → Bool) → ℂ),
    (∀ a z, ‖φ a z‖ ≤ 1) →
    ‖unifExpGIP (fun y : GIPInput (m + 1) K =>
      (∏ a : Fin (m + 1), φ a (omitPlayer a y)) * bitSignC (gipSubset M y))‖ ^ (2 ^ m) ≤
      (1 - (2 : ℝ)⁻¹ ^ m) ^ M.card := by
  intro m
  induction m with
  | zero =>
    intro K M φ hφ
    let z₀ : { b : Fin 1 // b ≠ 0 } → Fin K → Bool := fun b => (b.2 (Fin.eq_zero b.1)).elim
    have hconst : ∀ y : GIPInput 1 K,
        (∏ a : Fin 1, φ a (omitPlayer a y)) = φ 0 z₀ := by
      intro y
      rw [Fin.prod_univ_one]
      congr 1; funext b; exact (b.2 (Fin.eq_zero b.1)).elim
    have hexp_eq :
        unifExpGIP (fun y : GIPInput 1 K => (∏ a : Fin 1, φ a (omitPlayer a y)) * bitSignC (gipSubset M y)) =
        φ 0 z₀ * unifExpGIP (fun y : GIPInput 1 K => bitSignC (gipSubset M y)) := by
      unfold unifExpGIP
      simp_rw [hconst, ← Finset.mul_sum]
      ring
    rw [hexp_eq, unifExpGIP_bitSignC_gipSubset 0 K M, show (2 : ℕ) ^ 0 = 1 by rfl, pow_one, norm_mul]
    have h0 : (1 - (2 : ℝ)⁻¹ ^ 0) ^ M.card = (0 : ℝ) ^ M.card := by norm_num
    rw [h0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖φ 0 z₀‖ * (0 : ℝ) ^ M.card ≤ 1 * (0 : ℝ) ^ M.card :=
          mul_le_mul_of_nonneg_right (hφ 0 z₀) (by positivity)
      _ = (0 : ℝ) ^ M.card := one_mul _
  | succ m ih =>
    intro K M φ hφ
    let combine : (Fin K → Bool) → GIPInput (m + 1) K → GIPInput (m + 2) K :=
      fun u y' a => Fin.cases u y' a
    let splitE : GIPInput (m + 2) K ≃ (Fin K → Bool) × GIPInput (m + 1) K :=
      { toFun := fun y => (y 0, fun a => y a.succ)
        invFun := fun p => combine p.1 p.2
        left_inv := fun y => by funext a; refine Fin.cases rfl (fun _ => rfl) a
        right_inv := fun ⟨u, y'⟩ => by ext <;> rfl }
    let innerFn : (Fin K → Bool) → GIPInput (m + 1) K → ℂ := fun u y' =>
      (∏ a : Fin (m + 1), φ a.succ (omitPlayer a.succ (combine u y'))) *
        bitSignC (gipSubset M (combine u y'))
    let G : GIPInput (m + 1) K → ℂ := fun y' =>
      ((Fintype.card (Fin K → Bool) : ℂ)⁻¹) * ∑ u : Fin K → Bool, innerFn u y'
    have hnorm_le_avg :
        ‖unifExpGIP (fun y : GIPInput (m + 2) K =>
          (∏ a : Fin (m + 2), φ a (omitPlayer a y)) * bitSignC (gipSubset M y))‖ ≤
        ((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖ := by
      have hrew :
          unifExpGIP (fun y : GIPInput (m + 2) K =>
            (∏ a : Fin (m + 2), φ a (omitPlayer a y)) * bitSignC (gipSubset M y)) =
          ((Fintype.card (GIPInput (m + 1) K) : ℂ)⁻¹) *
            ∑ y' : GIPInput (m + 1) K,
              φ 0 (omitPlayer 0 (combine (fun _ => false) y')) * G y' := by
        unfold unifExpGIP
        rw [← Equiv.sum_comp splitE.symm, Fintype.sum_prod_type_right]
        have hcardC : (Fintype.card (GIPInput (m + 2) K) : ℂ) =
            (Fintype.card (Fin K → Bool) : ℂ) * (Fintype.card (GIPInput (m + 1) K) : ℂ) := by
          exact_mod_cast (Fintype.card_congr splitE).trans (Fintype.card_prod _ _)
        rw [hcardC, mul_inv, mul_comm ((Fintype.card (Fin K → Bool) : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hφ0_indep : ∀ u : Fin K → Bool,
            omitPlayer 0 (combine u y') = omitPlayer 0 (combine (fun _ => false) y') := by
          intro u; funext ⟨b, hb⟩
          refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) b hb
        simp only [G, innerFn, splitE, Equiv.coe_fn_symm_mk]
        rw [← mul_assoc, mul_comm (φ 0 _), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fin.prod_univ_succ, hφ0_indep u]
        ring
      rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      calc ‖∑ y' : GIPInput (m + 1) K, φ 0 (omitPlayer 0 (combine (fun _ => false) y')) * G y'‖
          ≤ ∑ y' : GIPInput (m + 1) K, ‖φ 0 (omitPlayer 0 (combine (fun _ => false) y')) * G y'‖ :=
            norm_sum_le _ _
        _ ≤ ∑ y' : GIPInput (m + 1) K, ‖G y'‖ := by
            refine Finset.sum_le_sum fun y' _ => ?_
            rw [norm_mul]
            calc ‖φ 0 _‖ * ‖G y'‖ ≤ 1 * ‖G y'‖ :=
                  mul_le_mul_of_nonneg_right (hφ 0 _) (norm_nonneg _)
              _ = ‖G y'‖ := one_mul _
    have hcs :
        (((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖) ^ 2 ≤
        ((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖ ^ 2 :=
      avg_pow_le_avg_pow (fun y' => ‖G y'‖) (fun _ => norm_nonneg _) 2
    let crossExp : (Fin K → Bool) → (Fin K → Bool) → ℂ := fun u v =>
      unifExpGIP (fun y' : GIPInput (m + 1) K => innerFn u y' * starRingEnd ℂ (innerFn v y'))
    have hexpand :
        ((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖ ^ 2 ≤
        ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
          ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖ := by
      have hcomplex :
          ((((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖ ^ 2 : ℝ) : ℂ) =
          ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℂ)⁻¹) *
            ∑ p : (Fin K → Bool) × (Fin K → Bool), crossExp p.1 p.2 := by
        have hnorm_sq : ∀ y' : GIPInput (m + 1) K,
            ((‖G y'‖ : ℂ) ^ 2) = G y' * starRingEnd ℂ (G y') := by
          intro y'
          rw [mul_comm, Complex.conj_mul']
        push_cast
        simp_rw [hnorm_sq]
        have hG_expand : ∀ y' : GIPInput (m + 1) K,
            G y' * starRingEnd ℂ (G y') =
            ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℂ)⁻¹) *
              ∑ p : (Fin K → Bool) × (Fin K → Bool), innerFn p.1 y' * starRingEnd ℂ (innerFn p.2 y') := by
          intro y'
          dsimp only [G]
          rw [map_mul, map_inv₀, map_natCast, map_sum, Fintype.card_prod, Nat.cast_mul, mul_inv,
            mul_mul_mul_comm, Finset.sum_mul_sum, Fintype.sum_prod_type]
        simp_rw [hG_expand]
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (GIPInput (m + 1) K) : ℂ)⁻¹),
          mul_assoc, Finset.sum_comm, Finset.mul_sum]
        rfl
      have hle_norm :
          ((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y' : GIPInput (m + 1) K, ‖G y'‖ ^ 2 ≤
          ‖((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℂ)⁻¹) *
            ∑ p : (Fin K → Bool) × (Fin K → Bool), crossExp p.1 p.2‖ := by
        rw [← hcomplex, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine hle_norm.trans ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      exact norm_sum_le _ _
    have hih_uv : ∀ u v : Fin K → Bool,
        ‖crossExp u v‖ ^ (2 ^ m) ≤
        (1 - (2 : ℝ)⁻¹ ^ m) ^ (M.filter fun j => u j ≠ v j).card := by
      intro u v
      let ψ : ∀ a : Fin (m + 1), ({ b : Fin (m + 1) // b ≠ a } → Fin K → Bool) → ℂ :=
        fun a z =>
          let mkOmit : (Fin K → Bool) → ({ b : Fin (m + 2) // b ≠ a.succ } → Fin K → Bool) :=
            fun w ⟨b, hb⟩ => Fin.cases (fun _ => w) (fun b' hb' => z ⟨b', fun h => hb' (congrArg Fin.succ h)⟩) b hb
          φ a.succ (mkOmit u) * starRingEnd ℂ (φ a.succ (mkOmit v))
      have hψ_le : ∀ a z, ‖ψ a z‖ ≤ 1 := by
        intro a z
        simp only [ψ, norm_mul, Complex.norm_conj]
        calc ‖φ a.succ _‖ * ‖φ a.succ _‖ ≤ 1 * 1 :=
              mul_le_mul (hφ _ _) (hφ _ _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hcross_eq : crossExp u v =
          unifExpGIP (fun y' : GIPInput (m + 1) K =>
            (∏ a : Fin (m + 1), ψ a (omitPlayer a y')) *
              bitSignC (gipSubset (M.filter fun j => u j ≠ v j) y')) := by
        unfold crossExp unifExpGIP
        congr 1
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hprod_ψ :
            (∏ a : Fin (m + 1), φ a.succ (omitPlayer a.succ (combine u y'))) *
              starRingEnd ℂ (∏ a : Fin (m + 1), φ a.succ (omitPlayer a.succ (combine v y'))) =
            ∏ a : Fin (m + 1), ψ a (omitPlayer a y') := by
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ => ?_
          have harg : ∀ w : Fin K → Bool, omitPlayer a.succ (combine w y') =
              fun ⟨b, hb⟩ => Fin.cases (fun _ => w)
                (fun b' hb' => omitPlayer a y' ⟨b', fun h => hb' (congrArg Fin.succ h)⟩) b hb := by
            intro w; funext ⟨b, hb⟩
            refine Fin.cases (fun _ => rfl) (fun _ _ => rfl) b hb
          simp only [ψ]
          rw [harg u, harg v]
        have hsign_eq :
            bitSignC (gipSubset M (combine u y')) *
              starRingEnd ℂ (bitSignC (gipSubset M (combine v y'))) =
            bitSignC (gipSubset (M.filter fun j => u j ≠ v j) y') := by
          rw [bitSignC_gipSubset_eq_prod, bitSignC_gipSubset_eq_prod, bitSignC_gipSubset_eq_prod,
            map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_filter_mul_prod_filter_not M (fun j => u j ≠ v j)]
          have hsame : ∏ j ∈ M.filter (fun j => ¬ u j ≠ v j),
              bitSignC (decide (∀ a : Fin (m + 2), combine u y' a j = true)) *
              starRingEnd ℂ (bitSignC (decide (∀ a : Fin (m + 2), combine v y' a j = true))) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have huv : u j = v j := by
              have := (Finset.mem_filter.mp hj).2; tauto
            have heq : (∀ a : Fin (m + 2), combine u y' a j = true) ↔
                (∀ a : Fin (m + 2), combine v y' a j = true) := by
              constructor <;> (intro h a; refine Fin.cases ?_ (fun a' => h a'.succ) a)
              · change v j = true; rw [← huv]; exact h 0
              · change u j = true; rw [huv]; exact h 0
            simp only [decide_eq_decide.mpr heq]
            cases decide (∀ a : Fin (m + 2), combine v y' a j = true) <;> simp [bitSignC]
          rw [hsame, mul_one]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : u j ≠ v j := (Finset.mem_filter.mp hj).2
          have hu_iff : (∀ a : Fin (m + 2), combine u y' a j = true) ↔
              (u j = true ∧ ∀ a : Fin (m + 1), y' a j = true) :=
            ⟨fun h => ⟨h 0, fun a => h a.succ⟩, fun ⟨h0, h1⟩ a => Fin.cases h0 h1 a⟩
          have hv_iff : (∀ a : Fin (m + 2), combine v y' a j = true) ↔
              (v j = true ∧ ∀ a : Fin (m + 1), y' a j = true) :=
            ⟨fun h => ⟨h 0, fun a => h a.succ⟩, fun ⟨h0, h1⟩ a => Fin.cases h0 h1 a⟩
          by_cases hall : ∀ a : Fin (m + 1), y' a j = true
          · cases hu : u j <;> cases hv : v j
            · exact (hne (hu.trans hv.symm)).elim
            · have h1 : ¬ ∀ a : Fin (m + 2), combine u y' a j = true := by rw [hu_iff]; simp [hu]
              have h2 : ∀ a : Fin (m + 2), combine v y' a j = true := hv_iff.mpr ⟨hv, hall⟩
              simp [h1, h2, hall, bitSignC]
            · have h1 : ∀ a : Fin (m + 2), combine u y' a j = true := hu_iff.mpr ⟨hu, hall⟩
              have h2 : ¬ ∀ a : Fin (m + 2), combine v y' a j = true := by rw [hv_iff]; simp [hv]
              simp [h1, h2, hall, bitSignC]
            · exact (hne (hu.trans hv.symm)).elim
          · have h1 : ¬ ∀ a : Fin (m + 2), combine u y' a j = true := by rw [hu_iff]; simp [hall]
            have h2 : ¬ ∀ a : Fin (m + 2), combine v y' a j = true := by rw [hv_iff]; simp [hall]
            simp [h1, h2, hall, bitSignC]
        dsimp only [innerFn]
        rw [map_mul, mul_mul_mul_comm, hprod_ψ, hsign_eq]
      rw [hcross_eq]
      exact ih K (M.filter fun j => u j ≠ v j) ψ hψ_le
    have hpow_step :
        ‖unifExpGIP (fun y : GIPInput (m + 2) K =>
          (∏ a : Fin (m + 2), φ a (omitPlayer a y)) * bitSignC (gipSubset M y))‖ ^ 2 ≤
        ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
          ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖ := by
      calc _ ≤ (((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y', ‖G y'‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le_avg 2
        _ ≤ ((Fintype.card (GIPInput (m + 1) K) : ℝ)⁻¹) * ∑ y', ‖G y'‖ ^ 2 := hcs
        _ ≤ _ := hexpand
    have hjensen :
        (((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
          ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖) ^ (2 ^ m) ≤
        ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
          ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖ ^ (2 ^ m) := by
      have hgen : ∀ (f : (Fin K → Bool) × (Fin K → Bool) → ℝ), (∀ p, 0 ≤ f p) →
          (((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) * ∑ p, f p) ^ (2 ^ m) ≤
          ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) * ∑ p, f p ^ (2 ^ m) :=
        fun f hf => avg_pow_le_avg_pow f hf (2 ^ m)
      exact hgen (fun p => ‖crossExp p.1 p.2‖) (fun _ => norm_nonneg _)
    have havg_r : ∀ r : ℝ,
        ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
          ∑ p : (Fin K → Bool) × (Fin K → Bool), r ^ (M.filter fun j => p.1 j ≠ p.2 j).card =
        ((1 + r) / 2) ^ M.card := by
      intro r
      let eP : (Fin K → Bool) × (Fin K → Bool) ≃ (Fin K → Bool × Bool) :=
        { toFun := fun p j => (p.1 j, p.2 j)
          invFun := fun z => (fun j => (z j).1, fun j => (z j).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum :
          ∑ p : (Fin K → Bool) × (Fin K → Bool), r ^ (M.filter fun j => p.1 j ≠ p.2 j).card =
          ∏ j : Fin K, ∑ b : Bool × Bool, if j ∈ M then (if b.1 ≠ b.2 then r else 1) else 1 := by
        rw [← Equiv.sum_comp eP.symm]
        have hterm : ∀ z : Fin K → Bool × Bool,
            r ^ (M.filter fun j => (z j).1 ≠ (z j).2).card =
            ∏ j : Fin K, if j ∈ M then (if (z j).1 ≠ (z j).2 then r else 1) else 1 := by
          intro z
          calc r ^ (M.filter fun j => (z j).1 ≠ (z j).2).card
              = ∏ _j ∈ M.filter (fun j => (z j).1 ≠ (z j).2), r := (Finset.prod_const r).symm
            _ = ∏ j ∈ M, if (z j).1 ≠ (z j).2 then r else 1 := by
                rw [← Finset.prod_filter_mul_prod_filter_not M (fun j => (z j).1 ≠ (z j).2)]
                have h1 : ∏ j ∈ M.filter (fun j => (z j).1 ≠ (z j).2),
                    (if (z j).1 ≠ (z j).2 then r else 1) =
                    ∏ _j ∈ M.filter (fun j => (z j).1 ≠ (z j).2), r :=
                  Finset.prod_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
                have h2 : ∏ j ∈ M.filter (fun j => ¬ (z j).1 ≠ (z j).2),
                    (if (z j).1 ≠ (z j).2 then r else 1) = 1 :=
                  Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
                rw [h1, h2, mul_one]
            _ = ∏ j : Fin K, if j ∈ M then (if (z j).1 ≠ (z j).2 then r else 1) else 1 := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ M)]
                have h1 : ∏ j ∈ Finset.univ.filter (· ∈ M),
                    (if j ∈ M then (if (z j).1 ≠ (z j).2 then r else 1) else 1) =
                    ∏ j ∈ M, if (z j).1 ≠ (z j).2 then r else 1 := by
                  have hfilt : Finset.univ.filter (· ∈ M) = M := by ext j; simp
                  rw [hfilt]
                  exact Finset.prod_congr rfl fun j hj => by rw [if_pos hj]
                have h2 : ∏ j ∈ Finset.univ.filter (· ∉ M),
                    (if j ∈ M then (if (z j).1 ≠ (z j).2 then r else 1) else 1) = 1 :=
                  Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]
                rw [h1, h2, mul_one]
        simp_rw [eP, Equiv.coe_fn_symm_mk, hterm]
        exact (Fintype.prod_sum (fun (j : Fin K) (b : Bool × Bool) =>
          if j ∈ M then (if b.1 ≠ b.2 then r else 1) else 1)).symm
      have hcardP : (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) = (4 : ℝ) ^ K := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; rw [← mul_pow]; norm_num
      have hMle : M.card ≤ K := by
        calc M.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ M
          _ = K := Fintype.card_fin K
      rw [hsum, hcardP]
      have hpair_in : ∑ b : Bool × Bool, (if b.1 ≠ b.2 then r else 1) = 2 * (1 + r) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        norm_num; ring
      have hpair_out : ∑ _b : Bool × Bool, (1 : ℝ) = 4 := by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; norm_num
      have hprod :
          ∏ j : Fin K, (∑ b : Bool × Bool, if j ∈ M then (if b.1 ≠ b.2 then r else 1) else 1) =
          (2 * (1 + r)) ^ M.card * (4 : ℝ) ^ (K - M.card) := by
        calc _ = ∏ j : Fin K, if j ∈ M then (2 * (1 + r)) else (4 : ℝ) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hj : j ∈ M
              · simp only [hj, ↓reduceIte, hpair_in]
              · simp only [hj, ↓reduceIte, hpair_out]
          _ = (∏ _j ∈ Finset.univ.filter (· ∈ M), (2 * (1 + r))) *
              (∏ _j ∈ Finset.univ.filter (· ∉ M), (4 : ℝ)) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ M)]
              congr 1
              · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
              · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          _ = (2 * (1 + r)) ^ M.card * (4 : ℝ) ^ (K - M.card) := by
              rw [Finset.prod_const, Finset.prod_const]
              have h1 : (Finset.univ.filter (· ∈ M)).card = M.card := by congr 1; ext j; simp
              have h2 : (Finset.univ.filter (· ∉ M)).card = K - M.card := by
                have htot := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin K))) (p := (· ∈ M))
                rw [h1, Finset.card_univ, Fintype.card_fin] at htot; omega
              rw [h1, h2]
      rw [hprod]
      have h4split : (4 : ℝ) ^ K = (4 : ℝ) ^ M.card * (4 : ℝ) ^ (K - M.card) := by
        rw [← pow_add, Nat.add_sub_of_le hMle]
      rw [h4split, mul_inv, mul_assoc, ← mul_assoc ((4 : ℝ) ^ (K - M.card))⁻¹,
        mul_comm ((4 : ℝ) ^ (K - M.card))⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one, ← inv_pow, ← mul_pow]
      congr 1; ring
    have hpow_exp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow_exp, pow_mul]
    calc (‖unifExpGIP _‖ ^ 2) ^ (2 ^ m)
        ≤ (((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
            ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖) ^ (2 ^ m) :=
          pow_le_pow_left₀ (sq_nonneg _) hpow_step (2 ^ m)
      _ ≤ ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
            ∑ p : (Fin K → Bool) × (Fin K → Bool), ‖crossExp p.1 p.2‖ ^ (2 ^ m) := hjensen
      _ ≤ ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
            ∑ p : (Fin K → Bool) × (Fin K → Bool),
              (1 - (2 : ℝ)⁻¹ ^ m) ^ (M.filter fun j => p.1 j ≠ p.2 j).card := by
          gcongr with p _
          exact hih_uv p.1 p.2
      _ = ((1 + (1 - (2 : ℝ)⁻¹ ^ m)) / 2) ^ M.card := havg_r (1 - (2 : ℝ)⁻¹ ^ m)
      _ = (1 - (2 : ℝ)⁻¹ ^ (m + 1)) ^ M.card := by
          congr 1; rw [pow_succ]; ring

/-- **Lemma 3.1(1) proved (zero cited hypotheses).** -/
theorem lem_3_1_1_cylinder_gip_proved (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) :
    (∀ f g : GIPInput (d + 1) K → ℂ, nuC (fun y => f y + g y) ≤ nuC f + nuC g) ∧
    (∀ f g : GIPInput (d + 1) K → ℂ, nuC (fun y => f y * g y) ≤ nuC f * nuC g) ∧
    unifExpGIP (fun y : GIPInput (d + 1) K => bitSignC (gip y)) =
      (((1 - (2 : ℝ)⁻¹ ^ d) ^ K : ℝ) : ℂ) ∧
    (∀ f : GIPInput (d + 1) K → ℂ,
      ‖unifExpGIP (fun y => f y * bitSignC (gip y))‖ ≤
        nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ∧
      nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ≤
        nuC f * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) := by
  have hr0 : 2 ≤ d + 1 := by omega
  refine ⟨nuC_add_le hr0, nuC_mul_le hr0, ?_, ?_⟩
  · have h := unifExpGIP_bitSignC_gipSubset d K Finset.univ
    simpa [gipSubset_univ] using h
  · intro f
    have hbase_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by
      have h1 : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      linarith [show (2 : ℝ)⁻¹ ^ 1 = (1 : ℝ) / 2 by norm_num]
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    -- First inequality: BNS92 bound on any representation, then `le_csInf`
    have hfirst : ‖unifExpGIP (fun y => f y * bitSignC (gip y))‖ ≤
        nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by
      have hrep_bound : ∀ B ∈ nuCSet f,
          ‖unifExpGIP (fun y => f y * bitSignC (gip y))‖ ≤
          B * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by
        rintro B ⟨M, c, φ, hφ, hf, rfl⟩
        have hcyl : ∀ l : Fin M,
            ‖unifExpGIP (fun y : GIPInput (d + 1) K =>
              (∏ a : Fin (d + 1), φ l a (omitPlayer a y)) * bitSignC (gip y))‖ ≤
            (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by
          intro l
          have hpow := bns92_cylinder_pow_le d K Finset.univ (φ l) (hφ l)
          simp only [gipSubset_univ, Finset.card_univ, Fintype.card_fin] at hpow
          set x := ‖unifExpGIP (fun y : GIPInput (d + 1) K =>
            (∏ a : Fin (d + 1), φ l a (omitPlayer a y)) * bitSignC (gip y))‖
          have hx0 : 0 ≤ x := norm_nonneg _
          have hrpow : x ^ ((2 : ℝ) ^ d) ≤ ((1 - (2 : ℝ)⁻¹ ^ d) ^ (K : ℝ)) := by
            rw [show ((2 : ℝ) ^ d) = ((2 ^ d : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
              Real.rpow_natCast]
            exact hpow
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hrpow (inv_nonneg.mpr h2d_pos.le)
          rw [← Real.rpow_mul hx0, mul_inv_cancel₀ (ne_of_gt h2d_pos), Real.rpow_one,
            ← Real.rpow_mul hbase_pos.le, ← div_eq_mul_inv] at h1
          exact h1
        have hsum_eq :
            unifExpGIP (fun y => f y * bitSignC (gip y)) =
            ∑ l : Fin M, c l * unifExpGIP (fun y =>
              (∏ a : Fin (d + 1), φ l a (omitPlayer a y)) * bitSignC (gip y)) := by
          unfold unifExpGIP
          simp_rw [hf, Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
          ring
        rw [hsum_eq]
        calc ‖∑ l : Fin M, c l * unifExpGIP _‖
            ≤ ∑ l : Fin M, ‖c l * unifExpGIP _‖ := norm_sum_le _ _
          _ = ∑ l : Fin M, ‖c l‖ * ‖unifExpGIP _‖ := by simp [norm_mul]
          _ ≤ ∑ l : Fin M, ‖c l‖ * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) :=
              Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcyl l) (norm_nonneg _)
          _ = (∑ l : Fin M, ‖c l‖) * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) :=
              (Finset.sum_mul _ _ _).symm
      have hrpos : 0 < (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) :=
        Real.rpow_pos_of_pos hbase_pos _
      have hdiv : ‖unifExpGIP (fun y => f y * bitSignC (gip y))‖ /
          (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ≤ nuC f :=
        le_csInf (nuCSet_nonempty hr0 f) fun B hB =>
          (div_le_iff₀ hrpos).mpr (hrep_bound B hB)
      exact (div_le_iff₀ hrpos).mp hdiv
    -- Second inequality: `(1 - 2^{-d})^{K / 2^d} ≤ exp(-K / 4^d)` via `1 - x ≤ exp(-x)`
    have hsecond : nuC f * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ≤
        nuC f * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d) := by
      gcongr
      · exact nuC_nonneg f
      · have h1e : 1 - (2 : ℝ)⁻¹ ^ d ≤ Real.exp (-((2 : ℝ)⁻¹ ^ d)) := by
          linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ d))]
        have hpow_le := Real.rpow_le_rpow hbase_pos.le h1e
          (div_nonneg (Nat.cast_nonneg K) h2d_pos.le)
        rw [← Real.exp_mul] at hpow_le
        refine hpow_le.trans_eq (congrArg Real.exp ?_)
        have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
          rw [← mul_pow]; norm_num
        rw [h4, inv_pow]
        field_simp [ne_of_gt h2d_pos]
    exact ⟨hfirst, hsecond⟩

/-! ### 2. Lemma 3.1(2): Finite-Group Cylinder-Norm Bound via Unitary Regular Decomposition -/

section FiniteGroupBound

/-- Left regular unitary action of a finite group `G` on `EuclideanSpace ℂ G`. -/
noncomputable def leftRegOp (G : Type u) [Group G] [Fintype G] (g : G) :
    EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x => f (g⁻¹ * x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma leftRegOp_apply (G : Type u) [Group G] [Fintype G] (g : G) (f : EuclideanSpace ℂ G) (x : G) :
    leftRegOp G g f x = f (g⁻¹ * x) := rfl

lemma leftRegOp_one (G : Type u) [Group G] [Fintype G] :
    leftRegOp G 1 = LinearMap.id := by
  ext f x; simp [leftRegOp_apply]

lemma leftRegOp_mul (G : Type u) [Group G] [Fintype G] (g₁ g₂ : G) :
    leftRegOp G (g₁ * g₂) = (leftRegOp G g₁).comp (leftRegOp G g₂) := by
  ext f x; simp [leftRegOp_apply, mul_assoc]

lemma leftRegOp_inner (G : Type u) [Group G] [Fintype G] (g : G) (f h : EuclideanSpace ℂ G) :
    @inner ℂ _ _ (leftRegOp G g f) (leftRegOp G g h) = @inner ℂ _ _ f h := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, leftRegOp_apply]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun y => h y * star (f y))

lemma leftRegOp_norm (G : Type u) [Group G] [Fintype G] (g : G) (f : EuclideanSpace ℂ G) :
    ‖leftRegOp G g f‖ = ‖f‖ := by
  have h := leftRegOp_inner G g f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hreal : ‖leftRegOp G g f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (leftRegOp G g f), norm_nonneg f]

/-- `leftRegOp` as a `Representation ℂ G (EuclideanSpace ℂ G)`. -/
noncomputable def leftRegRep (G : Type u) [Group G] [Fintype G] :
    Representation ℂ G (EuclideanSpace ℂ G) where
  toFun := leftRegOp G
  map_one' := leftRegOp_one G
  map_mul' := leftRegOp_mul G

/-- Restrict `leftRegRep G` to a `G`-invariant submodule `W ≤ EuclideanSpace ℂ G`. -/
noncomputable def restrictLeftReg (G : Type u) [Group G] [Fintype G]
    (W : Submodule ℂ (EuclideanSpace ℂ G))
    (hW : ∀ g : G, ∀ x ∈ W, leftRegOp G g x ∈ W) :
    Representation ℂ G W where
  toFun g := LinearMap.restrict (leftRegOp G g) (fun x hx => hW g x hx)
  map_one' := by ext ⟨x, hx⟩; simp [leftRegOp_one]
  map_mul' g₁ g₂ := by ext ⟨x, hx⟩; simp [leftRegOp_mul]

/-- Orthogonal complement of a `G`-invariant subspace is `G`-invariant. -/
lemma orthogonal_invariant (G : Type u) [Group G] [Fintype G]
    (W : Submodule ℂ (EuclideanSpace ℂ G))
    (hW : ∀ g : G, ∀ x ∈ W, leftRegOp G g x ∈ W) :
    ∀ g : G, ∀ x ∈ Wᗮ, leftRegOp G g x ∈ Wᗮ := by
  intro g x hx u hu
  rw [Submodule.mem_orthogonal] at hx
  have h1 : @inner ℂ _ _ u (leftRegOp G g x) =
      @inner ℂ _ _ (leftRegOp G g⁻¹ u) (leftRegOp G g⁻¹ (leftRegOp G g x)) :=
    (leftRegOp_inner G g⁻¹ u (leftRegOp G g x)).symm
  have h2 : leftRegOp G g⁻¹ (leftRegOp G g x) = x := by
    have := congrFun (congrArg DFunLike.coe (leftRegOp_mul G g⁻¹ g)) x
    simp [leftRegOp_one] at this
    exact this.symm
  rw [h1, h2]
  exact hx (leftRegOp G g⁻¹ u) (hW g⁻¹ u hu)

/-- A nonzero `G`-invariant subspace with no proper nonzero `G`-invariant sub-subspace yields an
    irreducible `Representation ℂ G U`. -/
lemma isIrreducible_of_minimal_invariant (G : Type u) [Group G] [Fintype G]
    (U : Submodule ℂ (EuclideanSpace ℂ G))
    (hU_ne : U ≠ ⊥)
    (hU_inv : ∀ g : G, ∀ x ∈ U, leftRegOp G g x ∈ U)
    (hU_min : ∀ V : Submodule ℂ (EuclideanSpace ℂ G), V ≤ U →
      (∀ g : G, ∀ x ∈ V, leftRegOp G g x ∈ V) → V = ⊥ ∨ V = U) :
    (restrictLeftReg G U hU_inv).IsIrreducible := by
  have hNontriv : Nontrivial (Subrepresentation (restrictLeftReg G U hU_inv)) := by
    refine ⟨⊥, ⊤, ?_⟩
    intro h
    have hbot : (⊤ : Submodule ℂ U) = ⊥ := congrArg Subrepresentation.toSubmodule h.symm
    apply hU_ne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx⟩ : U) ∈ (⊥ : Submodule ℂ U) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  refine ⟨fun S => ?_⟩
  let V : Submodule ℂ (EuclideanSpace ℂ G) := S.toSubmodule.map U.subtype
  have hV_le : V ≤ U := by
    rintro x ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  have hV_inv : ∀ g : G, ∀ x ∈ V, leftRegOp G g x ∈ V := by
    rintro g x ⟨u, hu, rfl⟩
    exact ⟨restrictLeftReg G U hU_inv g u, S.apply_mem_toSubmodule g hu, rfl⟩
  rcases hU_min V hV_le hV_inv with hbot | htop
  · left
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊥
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hmem : (u : EuclideanSpace ℂ G) ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ G)) :=
      hbot ▸ ⟨u, hu, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · right
    apply Subrepresentation.toSubmodule_injective
    change S.toSubmodule = ⊤
    rw [Submodule.eq_top_iff']
    intro u
    have hmem : (u : EuclideanSpace ℂ G) ∈ V := htop.symm ▸ u.2
    rcases hmem with ⟨u', hu', heq⟩
    have : u' = u := Subtype.ext heq
    exact this ▸ hu'

/-- Orthogonal decomposition of any `G`-invariant subspace `W ≤ EuclideanSpace ℂ G` into
    pairwise orthogonal `G`-invariant subspaces, each of dimension `≤ D`. -/
lemma exists_orthogonal_decomp_le (G : Type u) [Group G] [Fintype G] {D : ℕ}
    (hG : HasMaxIrrepDimLe G D) :
    ∀ (k : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ G)),
      Module.finrank ℂ W = k →
      (∀ g : G, ∀ x ∈ W, leftRegOp G g x ∈ W) →
      ∃ (m : ℕ) (Ws : Fin m → Submodule ℂ (EuclideanSpace ℂ G)),
        (∀ i, Ws i ≤ W) ∧
        (∀ i, ∀ g : G, ∀ x ∈ Ws i, leftRegOp G g x ∈ Ws i) ∧
        (∀ i, Module.finrank ℂ (Ws i) ≤ D) ∧
        (∀ i j, i ≠ j → ∀ x ∈ Ws i, ∀ y ∈ Ws j, @inner ℂ _ _ x y = 0) ∧
        (∀ x ∈ W, x = ∑ i : Fin m, ((Ws i).orthogonalProjection x : EuclideanSpace ℂ G)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hWdim hWinv
    by_cases hWbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun x hx => ?_⟩
      rw [hWbot, Submodule.mem_bot] at hx
      simp [hx]
    · -- Pick a minimal nonzero `G`-invariant subspace `U ≤ W` by minimizing `finrank ℂ U`!
      let P : ℕ → Prop := fun d => ∃ U : Submodule ℂ (EuclideanSpace ℂ G),
        U ≤ W ∧ U ≠ ⊥ ∧ (∀ g : G, ∀ x ∈ U, leftRegOp G g x ∈ U) ∧ Module.finrank ℂ U = d
      have hPex : ∃ d, P d := ⟨k, W, le_rfl, hWbot, hWinv, hWdim⟩
      let d₀ := Nat.find hPex
      rcases Nat.find_spec hPex with ⟨U, hUW, hUne, hUinv, hUdim⟩
      have hUmin : ∀ V : Submodule ℂ (EuclideanSpace ℂ G), V ≤ U →
          (∀ g : G, ∀ x ∈ V, leftRegOp G g x ∈ V) → V = ⊥ ∨ V = U := by
        intro V hVU hVinv
        by_cases hVbot : V = ⊥
        · exact Or.inl hVbot
        · right
          by_contra hVne
          have hlt : Module.finrank ℂ V < Module.finrank ℂ U :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVU hVne)
          exact Nat.find_min hPex (hUdim ▸ hlt) ⟨V, hVU.trans hUW, hVbot, hVinv, rfl⟩
      haveI hUirred : (restrictLeftReg G U hUinv).IsIrreducible :=
        isIrreducible_of_minimal_invariant G U hUne hUinv hUmin
      have hUleD : Module.finrank ℂ U ≤ D := hG U (restrictLeftReg G U hUinv)
      -- Complement `W' = W ⊓ Uᗮ` is `G`-invariant with strictly smaller dimension!
      let W' : Submodule ℂ (EuclideanSpace ℂ G) := W ⊓ Uᗮ
      have hW'inv : ∀ g : G, ∀ x ∈ W', leftRegOp G g x ∈ W' :=
        fun g x ⟨hxW, hxU⟩ => ⟨hWinv g x hxW, orthogonal_invariant G U hUinv g x hxU⟩
      have hUpos : 0 < Module.finrank ℂ U := by
        haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
        exact Module.finrank_pos
      have hW_eq_sup : U ⊔ W' = W := by
        apply le_antisymm (sup_le hUW inf_le_left)
        intro x hxW
        have hprojU : ((U.orthogonalProjection x : U) : EuclideanSpace ℂ G) ∈ U :=
          (U.orthogonalProjection x).2
        have hdiff : x - (U.orthogonalProjection x : EuclideanSpace ℂ G) ∈ Uᗮ :=
          Submodule.sub_starProjection_mem_orthogonal x
        have hdiffW : x - (U.orthogonalProjection x : EuclideanSpace ℂ G) ∈ W :=
          W.sub_mem hxW (hUW hprojU)
        have hsum : x = (U.orthogonalProjection x : EuclideanSpace ℂ G) +
            (x - (U.orthogonalProjection x : EuclideanSpace ℂ G)) := by abel
        rw [hsum]
        exact Submodule.add_mem_sup hprojU ⟨hdiffW, hdiff⟩
      have hdisjUW' : Disjoint U W' := by
        rw [Submodule.disjoint_def]
        intro x hxU ⟨_, hxUorth⟩
        exact inner_self_eq_zero.mp (hxUorth x hxU)
      have hdim_sum : Module.finrank ℂ U + Module.finrank ℂ W' = k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W'
        rw [hW_eq_sup, hWdim, disjoint_iff.mp hdisjUW', finrank_bot, add_zero] at h1
        exact h1.symm
      have hW'lt : Module.finrank ℂ W' < k := by omega
      rcases ih (Module.finrank ℂ W') hW'lt W' rfl hW'inv
        with ⟨m', Ws', hWs'le, hWs'inv, hWs'D, hWs'orth, hWs'sum⟩
      refine ⟨m' + 1, Fin.cons U Ws', ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hUW (fun j => (hWs'le j).trans inf_le_left) i
      · intro i; refine Fin.cases hUinv hWs'inv i
      · intro i; refine Fin.cases hUleD hWs'D i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ x hx y hy => ?_) j
          exact (hWs'le j' hy).2 x hx
        · refine Fin.cases (fun _ x hx y hy => ?_) (fun j' hne x hx y hy => ?_) j
          · rw [← inner_conj_symm, (hWs'le i' hx).2 y hy, map_zero]
          · exact hWs'orth i' j' (fun h => hne (congrArg Fin.succ h)) x hx y hy
      · intro x hxW
        rw [Fin.sum_univ_succ]
        change x = (U.orthogonalProjection x : EuclideanSpace ℂ G) +
          ∑ j : Fin m', ((Ws' j).orthogonalProjection x : EuclideanSpace ℂ G)
        let y : EuclideanSpace ℂ G := x - (U.orthogonalProjection x : EuclideanSpace ℂ G)
        have hyW' : y ∈ W' :=
          ⟨W.sub_mem hxW (hUW (U.orthogonalProjection x).2),
           Submodule.sub_starProjection_mem_orthogonal x⟩
        have hproj_eq : ∀ j : Fin m',
            ((Ws' j).orthogonalProjection x : EuclideanSpace ℂ G) =
            ((Ws' j).orthogonalProjection y : EuclideanSpace ℂ G) := by
          intro j
          have h0 : (Ws' j).orthogonalProjection ((U.orthogonalProjection x : EuclideanSpace ℂ G)) = 0 := by
            rw [Submodule.orthogonalProjection_eq_zero_iff]
            intro w hw
            rw [← inner_conj_symm, (hWs'le j hw).2 _ (U.orthogonalProjection x).2, map_zero]
          have hsub : (Ws' j).orthogonalProjection y =
              (Ws' j).orthogonalProjection x -
              (Ws' j).orthogonalProjection (U.orthogonalProjection x : EuclideanSpace ℂ G) :=
            map_sub _ _ _
          rw [hsub, h0, sub_zero]
        simp_rw [hproj_eq]
        rw [← hWs'sum y hyW']
        change x = (U.orthogonalProjection x : EuclideanSpace ℂ G) +
          (x - (U.orthogonalProjection x : EuclideanSpace ℂ G))
        abel

/-- Inserting an orthonormal basis `b` between `m + 1` linear operators on a finite-dimensional
    complex inner product space. -/
lemma inner_list_prod_expand {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ W) :
    ∀ (m : ℕ) (M : Fin (m + 1) → (W →ₗ[ℂ] W)) (u v : W),
      @inner ℂ _ _ u ((List.ofFn M).prod v) =
      ∑ idx : Fin m → Fin d,
        ∏ a : Fin (m + 1),
          @inner ℂ _ _
            (if h : a.1 = 0 then u else b (idx ⟨a.1 - 1, by omega⟩))
            (M a (if h : a.1 < m then b (idx ⟨a.1, h⟩) else v)) := by
  intro m
  induction m with
  | zero =>
    intro M u v
    have huniq : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_one]
    simp [List.ofFn_succ]
  | succ m ih =>
    intro M u v
    have hprod_step : (List.ofFn M).prod v = M 0 ((List.ofFn (fun a : Fin (m + 1) => M a.succ)).prod v) := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    rw [hprod_step]
    set w : W := (List.ofFn (fun a : Fin (m + 1) => M a.succ)).prod v
    have hw_exp : w = ∑ i₀ : Fin d, (@inner ℂ _ _ (b i₀) w) • (b i₀) :=
      (b.sum_repr' w).symm
    conv_lhs => rw [hw_exp]
    rw [map_sum, inner_sum]
    have hstep1 :
        ∑ i₀ : Fin d, @inner ℂ _ _ u (M 0 ((@inner ℂ _ _ (b i₀) w) • b i₀)) =
        ∑ i₀ : Fin d, @inner ℂ _ _ u (M 0 (b i₀)) * @inner ℂ _ _ (b i₀) w := by
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [map_smul, inner_smul_right, mul_comm]
    rw [hstep1]
    simp_rw [show ∀ i₀, @inner ℂ _ _ (b i₀) w =
        ∑ idx' : Fin m → Fin d, ∏ a : Fin (m + 1),
          @inner ℂ _ _
            (if h : a.1 = 0 then b i₀ else b (idx' ⟨a.1 - 1, by omega⟩))
            (M a.succ (if h : a.1 < m then b (idx' ⟨a.1, h⟩) else v))
      from fun i₀ => ih (fun a => M a.succ) (b i₀) v, Finset.mul_sum]
    let eIdx : (Fin (m + 1) → Fin d) ≃ Fin d × (Fin m → Fin d) :=
      { toFun := fun idx => (idx 0, fun j => idx j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun idx => by funext j; refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun ⟨i₀, idx'⟩ => by ext <;> rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun idx _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [eIdx, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceDIte, Nat.zero_lt_succ]
    refine congrArg (@inner ℂ _ _ u (M 0 (b (idx 0))) * ·) ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    have hne : a.succ.1 ≠ 0 := Nat.succ_ne_zero a.1
    have hsub : a.succ.1 - 1 = a.1 := Nat.succ_sub_one a.1
    have hlt_iff : a.succ.1 < m + 1 ↔ a.1 < m := Nat.succ_lt_succ_iff
    have hL : (if h : a.1 = 0 then b (idx 0) else b (idx (⟨a.1 - 1, by omega⟩ : Fin m).succ)) =
        (if h : a.succ.1 = 0 then u else b (idx ⟨a.succ.1 - 1, by omega⟩)) := by
      rw [dif_neg hne]
      by_cases ha0 : a.1 = 0
      · rw [dif_pos ha0]
        congr 1; congr 1; apply Fin.ext; change 0 = a.1; omega
      · rw [dif_neg ha0]
        congr 1; congr 1; apply Fin.ext; change (a.1 - 1) + 1 = a.1; omega
    have hR : (if h : a.1 < m then b (idx (⟨a.1, h⟩ : Fin m).succ) else v) =
        (if h : a.succ.1 < m + 1 then b (idx ⟨a.succ.1, h⟩) else v) := by
      by_cases hlt : a.1 < m
      · rw [dif_pos hlt, dif_pos (hlt_iff.mpr hlt)]
        congr 1
      · rw [dif_neg hlt, dif_neg (by omega)]
    rw [hL, hR]

/-- **Lemma 3.1(2) proved (zero cited hypotheses).** -/
theorem lem_3_1_2_finite_group_svd_proved
    (r0 K D : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K)
    (G : Type u) [Group G] [Fintype G] (hG : HasMaxIrrepDimLe G D)
    (g : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G)
    (S : Finset G) :
    nuC (fun y : GIPInput r0 K =>
      if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) ≤
      Real.sqrt (S.card : ℝ) * (D : ℝ) ^ (r0 - 1) := by
  -- Orthogonal decomposition of `⊤ : Submodule ℂ (EuclideanSpace ℂ G)`
  rcases exists_orthogonal_decomp_le G hG (Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ G)))
      ⊤ rfl (fun _ _ _ => Submodule.mem_top)
    with ⟨m, Ws, _, hWsinv, hWsD, hWsorth, hWssum⟩
  -- Define `vS` (indicator of `S`) and `e1` (indicator of `1 : G`) in `EuclideanSpace ℂ G`
  let vS : EuclideanSpace ℂ G := WithLp.toLp 2 (fun x : G => if x ∈ S then (1 : ℂ) else 0)
  let e1 : EuclideanSpace ℂ G := WithLp.toLp 2 (fun x : G => if x = 1 then (1 : ℂ) else 0)
  have hvS_norm_sq : ‖vS‖ ^ 2 = (S.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : G, ‖vS x‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 := by
      intro x; simp only [vS]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have he1_norm_sq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : G, ‖e1 x‖ ^ 2 = if x = 1 then (1 : ℝ) else 0 := by
      intro x; simp only [e1]; split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  have hind_eq_inner : ∀ x : G,
      (if x ∈ S then (1 : ℂ) else 0) = @inner ℂ _ _ vS (leftRegOp G x e1) := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      leftRegOp_apply, vS, e1]
    have hterm : ∀ z : G, (if x⁻¹ * z = 1 then (1 : ℂ) else 0) * star (if z ∈ S then (1 : ℂ) else 0) =
        if z = x then (if z ∈ S then (1 : ℂ) else 0) else 0 := by
      intro z
      have hiff : x⁻¹ * z = 1 ↔ z = x := by
        constructor
        · intro h; calc z = x * (x⁻¹ * z) := by group
            _ = x * 1 := by rw [h]
            _ = x := mul_one x
        · rintro rfl; simp
      by_cases hz : z = x
      · rw [if_pos (hiff.mpr hz), if_pos hz, one_mul]
        split_ifs <;> simp
      · rw [if_neg (fun h => hz (hiff.mp h)), if_neg hz, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  -- Projection commutes with `leftRegOp G x` for every `G`-invariant `W`!
  have hproj_comm : ∀ (i : Fin m) (x : G) (v : EuclideanSpace ℂ G),
      ((Ws i).orthogonalProjection (leftRegOp G x v) : EuclideanSpace ℂ G) =
      leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G) := by
    intro i x v
    have h1 : leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G) ∈ Ws i :=
      hWsinv i x _ ((Ws i).orthogonalProjection v).2
    have h2 : leftRegOp G x v - leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G) ∈ (Ws i)ᗮ := by
      rw [← map_sub]
      exact orthogonal_invariant G (Ws i) (hWsinv i) x _
        (Submodule.sub_starProjection_mem_orthogonal v)
    have huniq : ((Ws i).orthogonalProjection
        (leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G)) : EuclideanSpace ℂ G) =
        leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G) :=
      congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self ⟨_, h1⟩)
    have hproj_sub := Submodule.orthogonalProjection_eq_zero_iff.mpr h2
    have hsub := map_sub ((Ws i).orthogonalProjection) (leftRegOp G x v)
      (leftRegOp G x ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G))
    rw [hproj_sub, eq_comm, sub_eq_zero] at hsub
    exact (congrArg Subtype.val hsub).trans huniq
  have hpyth : ∀ v : EuclideanSpace ℂ G,
      ∑ i : Fin m, ‖((Ws i).orthogonalProjection v : EuclideanSpace ℂ G)‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hv : v = ∑ i : Fin m, ((Ws i).orthogonalProjection v : EuclideanSpace ℂ G) :=
      hWssum v Submodule.mem_top
    have hC : ((‖v‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : Fin m, ‖((Ws i).orthogonalProjection v : EuclideanSpace ℂ G)‖ ^ 2 : ℝ) : ℂ) := by
      have hself : ∀ w : EuclideanSpace ℂ G, ((‖w‖ ^ 2 : ℝ) : ℂ) = @inner ℂ _ _ w w := fun w => by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      rw [hself v]
      conv_lhs => rw [hv]
      rw [sum_inner]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact inner_self_eq_norm_sq_to_K _
      · intro j _ hji
        exact hWsorth i j hji.symm _ ((Ws i).orthogonalProjection v).2 _ ((Ws j).orthogonalProjection v).2
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact_mod_cast hC.symm
  let fPiece : Fin m → GIPInput r0 K → ℂ := fun i y =>
    let x := (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod
    @inner ℂ _ _ ((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)
      (leftRegOp G x ((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G))
  have hf_sum : ∀ y : GIPInput r0 K,
      (if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) =
      ∑ i : Fin m, fPiece i y := by
    intro y
    set x := (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod
    rw [hind_eq_inner x]
    have hvS_sum : vS = ∑ i : Fin m, ((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G) :=
      hWssum vS Submodule.mem_top
    have he1_sum : leftRegOp G x e1 =
        ∑ j : Fin m, leftRegOp G x ((Ws j).orthogonalProjection e1 : EuclideanSpace ℂ G) := by
      conv_lhs => rw [hWssum e1 Submodule.mem_top]
      exact map_sum (leftRegOp G x) _ _
    conv_lhs => rw [hvS_sum, he1_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact hWsorth i j hji.symm _ ((Ws i).orthogonalProjection vS).2 _
        (hWsinv j x _ ((Ws j).orthogonalProjection e1).2)
    · intro h; exact (h (Finset.mem_univ i)).elim
  -- Bound `nuC (fPiece i) ≤ ‖P_i vS‖ * ‖P_i e1‖ * (finrank (Ws i))^{r0 - 1}`
  have hpiece_nuC : ∀ i : Fin m,
      nuC (fPiece i) ≤
        ‖((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)‖ *
        ‖((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G)‖ *
        (Module.finrank ℂ (Ws i) : ℝ) ^ (r0 - 1) := by
    intro i
    let uW : Ws i := (Ws i).orthogonalProjection vS
    let vW : Ws i := (Ws i).orthogonalProjection e1
    by_cases hzero : ‖(uW : EuclideanSpace ℂ G)‖ = 0 ∨ ‖(vW : EuclideanSpace ℂ G)‖ = 0
    · have hf0 : fPiece i = fun _ => 0 := by
        funext y
        rcases hzero with hu0 | hv0
        · rw [norm_eq_zero] at hu0; simp [fPiece, uW] at hu0 ⊢; simp [hu0]
        · rw [norm_eq_zero] at hv0; simp [fPiece, vW] at hv0 ⊢; simp [hv0]
      rw [hf0]
      have h0 : nuC (fun _ : GIPInput r0 K => (0 : ℂ)) ≤ 0 := by
        simpa using nuC_const_le (r0 := r0) (K := K) 0
      exact h0.trans (by positivity)
    · push Not at hzero
      have hu_pos : 0 < ‖(uW : EuclideanSpace ℂ G)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero.1)
      have hv_pos : 0 < ‖(vW : EuclideanSpace ℂ G)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero.2)
      let uHat : Ws i := ((‖(uW : EuclideanSpace ℂ G)‖ : ℂ)⁻¹) • uW
      let vHat : Ws i := ((‖(vW : EuclideanSpace ℂ G)‖ : ℂ)⁻¹) • vW
      have huHat_norm : ‖uHat‖ = 1 := by
        change ‖((‖(uW : EuclideanSpace ℂ G)‖ : ℂ)⁻¹) • (uW : EuclideanSpace ℂ G)‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
          inv_mul_cancel₀ (ne_of_gt hu_pos)]
      have hvHat_norm : ‖vHat‖ = 1 := by
        change ‖((‖(vW : EuclideanSpace ℂ G)‖ : ℂ)⁻¹) • (vW : EuclideanSpace ℂ G)‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          inv_mul_cancel₀ (ne_of_gt hv_pos)]
      -- Orthonormal basis of `Ws i`
      let d_i := Module.finrank ℂ (Ws i)
      let b : OrthonormalBasis (Fin d_i) ℂ (Ws i) := stdOrthonormalBasis ℂ (Ws i)
      -- Rewrite `r0 = (r0 - 1) + 1`
      set m0 := r0 - 1
      have hr0_eq : m0 + 1 = r0 := by omega
      let eFin : Fin (m0 + 1) ≃ Fin r0 := finCongr hr0_eq
      let cardIdx := Fintype.card (Fin m0 → Fin d_i)
      have hcardIdx : cardIdx = d_i ^ m0 := by simp [cardIdx]
      let idxEquiv : Fin cardIdx ≃ (Fin m0 → Fin d_i) := (Fintype.equivFin (Fin m0 → Fin d_i)).symm
      let c₀ : ℂ := ((‖(uW : EuclideanSpace ℂ G)‖ * ‖(vW : EuclideanSpace ℂ G)‖ : ℝ) : ℂ)
      let φ : Fin cardIdx → ∀ a : Fin r0, ({ b' : Fin r0 // b' ≠ a } → Fin K → Bool) → ℂ :=
        fun l a z =>
          let a' : Fin (m0 + 1) := eFin.symm a
          let idx := idxEquiv l
          let uL : Ws i := if h : a'.1 = 0 then uHat else b (idx ⟨a'.1 - 1, by omega⟩)
          let vR : Ws i := if h : a'.1 < m0 then b (idx ⟨a'.1, h⟩) else vHat
          @inner ℂ _ _ uL (restrictLeftReg G (Ws i) (hWsinv i) (g a z) vR)
      have hφ_le : ∀ l a z, ‖φ l a z‖ ≤ 1 := by
        intro l a z
        simp only [φ]
        set a' : Fin (m0 + 1) := eFin.symm a
        set idx := idxEquiv l
        let uL : Ws i := if h : a'.1 = 0 then uHat else b (idx ⟨a'.1 - 1, by omega⟩)
        let vR : Ws i := if h : a'.1 < m0 then b (idx ⟨a'.1, h⟩) else vHat
        have huL : ‖uL‖ = 1 := by
          dsimp only [uL]; split_ifs
          · exact huHat_norm
          · exact b.orthonormal.1 _
        have hvR : ‖vR‖ = 1 := by
          dsimp only [vR]; split_ifs
          · exact b.orthonormal.1 _
          · exact hvHat_norm
        have hMnorm : ‖restrictLeftReg G (Ws i) (hWsinv i) (g a z) vR‖ = ‖vR‖ :=
          leftRegOp_norm G (g a z) (vR : EuclideanSpace ℂ G)
        calc ‖@inner ℂ _ _ uL (restrictLeftReg G (Ws i) (hWsinv i) (g a z) vR)‖
            ≤ ‖uL‖ * ‖restrictLeftReg G (Ws i) (hWsinv i) (g a z) vR‖ := norm_inner_le_norm _ _
          _ = 1 * 1 := by rw [hMnorm, huL, hvR]
          _ = 1 := one_mul 1
      have hrep : ∀ y : GIPInput r0 K,
          fPiece i y = ∑ l : Fin cardIdx, c₀ * ∏ a : Fin r0, φ l a (omitPlayer a y) := by
        intro y
        let M : Fin (m0 + 1) → (Ws i →ₗ[ℂ] Ws i) :=
          fun a' => restrictLeftReg G (Ws i) (hWsinv i) (g (eFin a') (omitPlayer (eFin a') y))
        have hprod_eq : (List.ofFn M).prod vHat =
            restrictLeftReg G (Ws i) (hWsinv i)
              ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod) vHat := by
          have hmap : (List.ofFn M).prod =
              restrictLeftReg G (Ws i) (hWsinv i)
                ((List.ofFn fun a' : Fin (m0 + 1) => g (eFin a') (omitPlayer (eFin a') y)).prod) := by
            rw [map_list_prod]
            congr 1
            rw [List.map_ofFn]
            rfl
          have hlist : (List.ofFn fun a' : Fin (m0 + 1) => g (eFin a') (omitPlayer (eFin a') y)) =
              (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)) := by
            apply List.ext_getElem
            · simp [hr0_eq]
            · intro k h1 h2
              simp only [List.length_ofFn] at h1 h2
              simp only [List.getElem_ofFn]
              have hfin : eFin ⟨k, h1⟩ = ⟨k, h2⟩ := Fin.ext rfl
              rw [hfin]
          rw [hmap, hlist]
        have hf_scale : fPiece i y = c₀ * @inner ℂ _ _ uHat ((List.ofFn M).prod vHat) := by
          rw [hprod_eq]
          have hu_eq : uW = ((‖(uW : EuclideanSpace ℂ G)‖ : ℂ)) • uHat := by
            simp only [uHat, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hu_pos)), one_smul]
          have hv_eq : vW = ((‖(vW : EuclideanSpace ℂ G)‖ : ℂ)) • vHat := by
            simp only [vHat, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos)), one_smul]
          calc fPiece i y
              = @inner ℂ _ _ uW (restrictLeftReg G (Ws i) (hWsinv i)
                  ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod) vW) := rfl
            _ = @inner ℂ _ _ (((‖(uW : EuclideanSpace ℂ G)‖ : ℂ)) • uHat)
                  (restrictLeftReg G (Ws i) (hWsinv i)
                    ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod)
                    (((‖(vW : EuclideanSpace ℂ G)‖ : ℂ)) • vHat)) := by
                  rw [← hu_eq, ← hv_eq]
            _ = c₀ * @inner ℂ _ _ uHat (restrictLeftReg G (Ws i) (hWsinv i)
                  ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod) vHat) := by
                  rw [map_smul]
                  change @inner ℂ (EuclideanSpace ℂ G) _
                    (((‖(uW : EuclideanSpace ℂ G)‖ : ℂ)) • (uHat : EuclideanSpace ℂ G))
                    (((‖(vW : EuclideanSpace ℂ G)‖ : ℂ)) •
                      ((restrictLeftReg G (Ws i) (hWsinv i)
                        ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod) vHat) : EuclideanSpace ℂ G)) = _
                  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
                  simp only [c₀, Complex.ofReal_mul]
                  rw [← mul_assoc]
                  rfl
        rw [hf_scale, inner_list_prod_expand b m0 M uHat vHat, Finset.mul_sum,
          ← Equiv.sum_comp idxEquiv]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rw [← Equiv.prod_comp eFin]
        refine Finset.prod_congr rfl fun a' _ => ?_
        simp only [φ, M, Equiv.symm_apply_apply]
      have hnu := nuC_le_of_rep (fPiece i) cardIdx (fun _ => c₀) φ hφ_le hrep
      refine hnu.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcardIdx]
      have hc0_norm : ‖c₀‖ = ‖(uW : EuclideanSpace ℂ G)‖ * ‖(vW : EuclideanSpace ℂ G)‖ := by
        simp only [c₀, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hc0_norm]
      push_cast
      ring
  -- Sum over `i : Fin m` and apply Cauchy–Schwarz!
  have hnu_tot :
      nuC (fun y : GIPInput r0 K =>
        if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) ≤
      ∑ i : Fin m,
        ‖((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)‖ *
        ‖((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G)‖ *
        (D : ℝ) ^ (r0 - 1) := by
    have hfun : (fun y : GIPInput r0 K =>
        if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) =
        (fun y => ∑ i : Fin m, fPiece i y) := funext hf_sum
    rw [hfun]
    calc nuC (fun y => ∑ i : Fin m, fPiece i y)
        ≤ ∑ i : Fin m, nuC (fPiece i) := nuC_sum_le hr0 Finset.univ fPiece
      _ ≤ ∑ i : Fin m,
            ‖((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)‖ *
            ‖((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G)‖ *
            (Module.finrank ℂ (Ws i) : ℝ) ^ (r0 - 1) :=
          Finset.sum_le_sum fun i _ => hpiece_nuC i
      _ ≤ ∑ i : Fin m,
            ‖((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)‖ *
            ‖((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G)‖ *
            (D : ℝ) ^ (r0 - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          exact Nat.cast_le.mpr (hWsD i)
  refine hnu_tot.trans ?_
  rw [← Finset.sum_mul]
  gcongr
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
    (fun i => ‖((Ws i).orthogonalProjection vS : EuclideanSpace ℂ G)‖)
    (fun i => ‖((Ws i).orthogonalProjection e1 : EuclideanSpace ℂ G)‖)
  refine hcs.trans_eq ?_
  rw [hpyth vS, hpyth e1, hvS_norm_sq, he1_norm_sq, Real.sqrt_one, mul_one]

end FiniteGroupBound

/-! ### 3. Lemma 3.1(3): Virtually-Abelian Cylinder-Norm Bound -/

section VirtuallyAbelianBound

/-- Common eigenvector for a commuting family of linear operators on a nonzero finite-dimensional
    complex vector space. -/
lemma exists_common_eigenvector {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} (T : ι → (V →ₗ[ℂ] V))
    (hcomm : ∀ i j, T i * T j = T j * T i) :
    ∀ (k : ℕ) (W : Submodule ℂ V),
      Module.finrank ℂ W = k →
      W ≠ ⊥ →
      (∀ i, ∀ x ∈ W, T i x ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hWdim hWne hWinv
    by_cases hall_scalar : ∀ i, ∃ c : ℂ, ∀ x ∈ W, T i x = c • x
    · rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨v, hvW, hv0⟩
      refine ⟨v, hvW, hv0, fun i => ?_⟩
      rcases hall_scalar i with ⟨c, hc⟩
      exact ⟨c, hc v hvW⟩
    · push Not at hall_scalar
      rcases hall_scalar with ⟨i₀, hi₀⟩
      let f₀ : Module.End ℂ W := LinearMap.restrict (T i₀) (fun x hx => hWinv i₀ x hx)
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f₀
      let Eμ : Submodule ℂ V := (f₀.eigenspace μ).map W.subtype
      have hE_le : Eμ ≤ W := by rintro x ⟨u, _, rfl⟩; exact u.2
      have hE_ne_bot : Eμ ≠ ⊥ := by
        intro hbot
        have h1 : f₀.eigenspace μ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro u hu
          have hmem0 : (u : V) ∈ (⊥ : Submodule ℂ V) := hbot ▸ ⟨u, hu, rfl⟩
          rw [Submodule.mem_bot] at hmem0
          exact Subtype.ext hmem0
        exact hμ h1
      have hE_lt : Eμ < W := by
        refine lt_of_le_of_ne hE_le ?_
        intro heq
        rcases hi₀ μ with ⟨x, hxW, hxne⟩
        have hxE : x ∈ Eμ := heq.symm ▸ hxW
        rcases hxE with ⟨u, hu, rfl⟩
        have hfu : f₀ u = μ • u := Module.End.mem_eigenspace_iff.mp hu
        exact hxne (congrArg Subtype.val hfu)
      have hE_inv : ∀ i, ∀ x ∈ Eμ, T i x ∈ Eμ := by
        rintro i x ⟨u, hu, rfl⟩
        have hfu : T i₀ (u : V) = μ • (u : V) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)
        refine ⟨⟨T i u, hWinv i u u.2⟩, ?_, rfl⟩
        change (⟨T i u, hWinv i u u.2⟩ : W) ∈ f₀.eigenspace μ
        rw [Module.End.mem_eigenspace_iff]
        apply Subtype.ext
        change T i₀ (T i (u : V)) = μ • T i (u : V)
        have hcm := congrFun (congrArg DFunLike.coe (hcomm i₀ i)) (u : V)
        change T i₀ (T i (u : V)) = T i (T i₀ (u : V)) at hcm
        rw [hcm, hfu, map_smul]
      have hdim_lt : Module.finrank ℂ Eμ < k :=
        hWdim ▸ Submodule.finrank_lt_finrank_of_lt hE_lt
      rcases ih (Module.finrank ℂ Eμ) hdim_lt Eμ rfl hE_ne_bot hE_inv with ⟨v, hvE, hv0, hv_eig⟩
      exact ⟨v, hE_le hvE, hv0, hv_eig⟩

/-- Every finite virtually-abelian group with normal abelian subgroup of index `≤ D`
    has maximum complex irrep dimension `≤ D` (`HasMaxIrrepDimLe`). -/
lemma hasMaxIrrepDimLe_of_virtuallyAbelian (G : Type u) [Group G] [Fintype G] {D : ℕ}
    (hva : IsVirtuallyAbelianLe G D) :
    HasMaxIrrepDimLe G D := by
  rcases hva with ⟨A, hAnorm, hAcomm, _, hAidx⟩
  intro V _ _ _ ρ hIrred
  have hNontriv : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot_eq_top : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      change (⊥ : Submodule ℂ V) = ⊤
      rw [Submodule.eq_top_iff']
      intro x; rw [Submodule.mem_bot]; exact Subsingleton.elim x 0
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) hbot_eq_top
  have htop_ne : (⊤ : Submodule ℂ V) ≠ ⊥ := by
    intro h
    rcases exists_pair_ne V with ⟨x, y, hxy⟩
    have hmem : x - y ∈ (⊥ : Submodule ℂ V) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact sub_ne_zero.mpr hxy hmem
  have hcomm_A : ∀ a b : A, ρ a.1 * ρ b.1 = ρ b.1 * ρ a.1 := by
    intro a b
    rw [← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hAcomm a b)
  rcases exists_common_eigenvector (fun a : A => ρ a.1) hcomm_A (Module.finrank ℂ (⊤ : Submodule ℂ V))
      ⊤ rfl htop_ne (fun _ _ _ => Submodule.mem_top)
    with ⟨v₀, _, hv₀_ne, hv₀_eig⟩
  choose χ hχ using hv₀_eig
  -- Choose left coset representatives `rep : G ⧸ A → G`
  let rep : G ⧸ A → G := Quotient.out
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun q : G ⧸ A => ρ (rep q) v₀)
  have hW_inv : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W := by
    intro g x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩
      let q' : G ⧸ A := QuotientGroup.mk (g * rep q)
      have hrel : (rep q')⁻¹ * (g * rep q) ∈ A := by
        have hmk : QuotientGroup.mk (s := A) (rep q') = QuotientGroup.mk (s := A) (g * rep q) :=
          Quotient.out_eq q'
        exact QuotientGroup.eq.mp hmk
      let a : A := ⟨(rep q')⁻¹ * (g * rep q), hrel⟩
      have hfac : g * rep q = rep q' * a.1 := by
        simp only [a]; group
      have hact : ρ g (ρ (rep q) v₀) = χ a • ρ (rep q') v₀ := by
        calc ρ g (ρ (rep q) v₀) = ρ (g * rep q) v₀ := by rw [map_mul]; rfl
          _ = ρ (rep q' * a.1) v₀ := by rw [hfac]
          _ = ρ (rep q') (ρ a.1 v₀) := by rw [map_mul]; rfl
          _ = ρ (rep q') (χ a • v₀) := by rw [hχ a]
          _ = χ a • ρ (rep q') v₀ := map_smul _ _ _
      rw [hact]
      exact W.smul_mem (χ a) (Submodule.subset_span ⟨q', rfl⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  let SW : Subrepresentation ρ := ⟨W, hW_inv⟩
  have hSW_ne_bot : SW ≠ ⊥ := by
    intro hbot
    have hWbot : W = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    let q1 : G ⧸ A := QuotientGroup.mk (1 : G)
    have h1 : (rep q1)⁻¹ ∈ A := by
      have hmk : QuotientGroup.mk (s := A) (rep q1) = QuotientGroup.mk (s := A) 1 :=
        Quotient.out_eq q1
      simpa using QuotientGroup.eq.mp hmk
    have hmem : ρ (rep q1) v₀ ∈ W := Submodule.subset_span ⟨q1, rfl⟩
    rw [hWbot, Submodule.mem_bot] at hmem
    have hv0_zero : v₀ = 0 := by
      have := congrArg (ρ (rep q1)⁻¹) hmem
      rw [map_zero] at this
      have hmul : ρ (rep q1)⁻¹ (ρ (rep q1) v₀) = v₀ := by
        change (ρ (rep q1)⁻¹ * ρ (rep q1)) v₀ = v₀
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      exact hmul.symm.trans this
    exact hv₀_ne hv0_zero
  have hSW_top : SW = ⊤ := (hIrred.eq_bot_or_eq_top SW).resolve_left hSW_ne_bot
  have hW_top : W = ⊤ := congrArg Subrepresentation.toSubmodule hSW_top
  have hfin_le : Module.finrank ℂ V ≤ Fintype.card (G ⧸ A) := by
    have h1 : Module.finrank ℂ V = Module.finrank ℂ W := by rw [hW_top, finrank_top]
    rw [h1]
    exact (finrank_span_le_card _).trans (by
      calc (Set.range fun q : G ⧸ A => ρ (rep q) v₀).toFinset.card
          = (Finset.univ.image fun q : G ⧸ A => ρ (rep q) v₀).card := by congr 1; ext x; simp
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = Fintype.card (G ⧸ A) := Finset.card_univ)
  have hcard_idx : Fintype.card (G ⧸ A) = A.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  omega

/-- **Lemma 3.1(3) proved (zero cited hypotheses).**
    Reduces any (finite or infinite) virtually-abelian group `G` to a finite virtually-abelian
    characteristic quotient `H ⧸ N` (preserving membership in `S` on the finite set of products)
    and invokes `lem_3_1_2_finite_group_svd_proved`! -/
theorem lem_3_1_3_virtually_abelian_proved
    (r0 K D τ : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K) (hD : 1 ≤ D) (hτ : 1 ≤ τ)
    (G : Type u) [Group G] (hG : IsVirtuallyAbelianLe G D)
    (g : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G)
    (S : Finset G) (hS : S.card ≤ τ) :
    nuC (fun y : GIPInput r0 K =>
      if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) ≤
      lambdaParam D τ r0 := by
  rcases hG with ⟨A, hAnorm, hAcomm, hAidx_pos, hAidx_le⟩
  -- 1. Finitely generated subgroup `H ≤ G` containing `S` and all images of `g a`.
  let X : Finset G := S ∪ Finset.univ.biUnion fun a : Fin r0 => Finset.univ.image (g a)
  let H : Subgroup G := Subgroup.closure (X : Set G)
  have hH_fg : Group.FG H := by
    change IsMulFG H
    rw [Group.isMulFG_iff]
    let XH : Finset H := X.attach.image fun x => ⟨x.1, Subgroup.subset_closure x.2⟩
    refine ⟨XH, ?_⟩
    rw [eq_top_iff]
    rintro ⟨h, hh⟩ _
    have hmem : ∀ y, y ∈ H → ∀ (hy : y ∈ H), (⟨y, hy⟩ : H) ∈ Subgroup.closure (XH : Set H) := by
      intro y hy
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hy
      · intro x hx _
        exact Subgroup.subset_closure (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach X ⟨x, hx⟩, rfl⟩))
      · intro _; exact Subgroup.one_mem _
      · intro a b ha hb iha ihb _
        exact Subgroup.mul_mem _ (iha ha) (ihb hb)
      · intro a ha iha _
        exact Subgroup.inv_mem _ (iha ha)
    exact hmem h hh hh
  -- 2. Normal abelian finite-index subgroup `A_H = A.subgroupOf H` of `H`.
  let A_H : Subgroup H := A.subgroupOf H
  have hAH_norm : A_H.Normal := Subgroup.normal_subgroupOf
  have hAH_comm : ∀ a b : A_H, a * b = b * a := fun a b => by
    apply Subtype.ext; apply Subtype.ext
    have h1 := congrArg Subtype.val (hAcomm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)
    exact h1
  have hAH_idx_le : A_H.index ≤ A.index := by
    have hdvd : A.relIndex H ∣ A.index := Subgroup.relIndex_dvd_index_of_normal A H
    exact Nat.le_of_dvd hAidx_pos hdvd
  have hAH_idx_ne : A_H.index ≠ 0 := by
    have : A.FiniteIndex := ⟨Nat.pos_iff_ne_zero.mp hAidx_pos⟩
    have : A_H.FiniteIndex := inferInstance
    exact Subgroup.FiniteIndex.index_ne_zero
  have hAH_fi : A_H.FiniteIndex := ⟨hAH_idx_ne⟩
  -- By Schreier's lemma, `A_H` is finitely generated!
  have hAH_fg : Group.FG A_H := Subgroup.fg_of_index_ne_zero A_H
  -- Give `A_H` a `CommGroup` instance and pass to `M := Additive A_H` (`AddCommGroup`, `Module.Finite ℤ M`)!
  letI : CommGroup A_H := { (inferInstance : Group A_H) with mul_comm := hAH_comm }
  let M := Additive A_H
  have hM_fg : Module.Finite ℤ M := by
    rw [Module.finite_def]
    rcases (Group.isMulFG_iff (G := A_H)).mp hAH_fg with ⟨gen, hgen⟩
    refine ⟨gen.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (gen : Set A_H) := hgen.symm ▸ Subgroup.mem_top _
    refine Subgroup.closure_induction
      (p := fun y _ => Additive.ofMul y ∈ Submodule.span ℤ (gen.image Additive.ofMul : Set M))
      ?_ ?_ ?_ ?_ hx
    · intro a ha
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Additive.ofMul ha))
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro a _ ha; exact Submodule.neg_mem _ ha
  -- Structure theorem for finitely generated `ℤ`-module `M`:
  obtain ⟨s, ι, hι_fin, p, hp_irr, exp, ⟨eM⟩⟩ := Module.equiv_free_prod_directSum ℤ M
  haveI : Fintype ι := hι_fin
  -- Lift `g` and `S` into `H`
  have hg_memH : ∀ (a : Fin r0) z, g a z ∈ H := fun a z =>
    Subgroup.subset_closure (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem (g a) (Finset.mem_univ z)⟩))
  have hS_memH : ∀ x ∈ S, x ∈ H := fun x hx =>
    Subgroup.subset_closure (Finset.mem_union_left _ hx)
  let gH : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → H :=
    fun a z => ⟨g a z, hg_memH a z⟩
  let S_H : Finset H := S.attach.image fun x => ⟨x.1, hS_memH x.1 x.2⟩
  let P_all : Finset H := Finset.univ.image fun y : GIPInput r0 K =>
    (List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod
  -- Finite set of nonzero differences `x⁻¹ * s ∈ A_H` for `x ∈ P_all, s ∈ S_H`
  let DiffPairs : Finset (H × H) := (P_all ×ˢ S_H).filter fun ps => ps.1⁻¹ * ps.2 ∈ A_H ∧ ps.1 ≠ ps.2
  let coordMax : ℕ := DiffPairs.sup fun ps =>
    if h : ps.1⁻¹ * ps.2 ∈ A_H then
      Finset.univ.sup fun j : Fin s => ((eM (Additive.ofMul ⟨ps.1⁻¹ * ps.2, h⟩)).1 j).natAbs
    else 0
  let T_ord : ℕ := ∏ i : ι, (p i).natAbs ^ (exp i)
  have hT_pos : 0 < T_ord := by
    refine Finset.prod_pos fun i _ => pow_pos (Int.natAbs_pos.mpr (hp_irr i).ne_zero) _
  let M_int : ℕ := T_ord * (coordMax + 1)
  have hM_pos : 0 < M_int := mul_pos hT_pos (Nat.succ_pos _)
  -- Characteristic subgroup `N_A = { c ^ M_int | c ∈ A_H }` of `A_H`, pushed to normal `N ◁ H`!
  let powHom : A_H →* A_H := powMonoidHom M_int
  let N : Subgroup H := powHom.range.map A_H.subtype
  have hN_le_AH : N ≤ A_H := by
    rintro h ⟨a, _, rfl⟩; exact a.2
  haveI hN_norm : N.Normal := by
    constructor
    rintro h ⟨a, ⟨c, rfl⟩, rfl⟩ g_h
    have hconj_mem : g_h * c.1 * g_h⁻¹ ∈ A_H := hAH_norm.conj_mem c.1 c.2 g_h
    refine ⟨⟨g_h * (c.1 ^ M_int) * g_h⁻¹, hAH_norm.conj_mem _ (c ^ M_int).2 g_h⟩, ?_, rfl⟩
    refine ⟨⟨g_h * c.1 * g_h⁻¹, hconj_mem⟩, ?_⟩
    apply Subtype.ext
    change (g_h * c.1 * g_h⁻¹) ^ M_int = g_h * (c.1 ^ M_int) * g_h⁻¹
    exact conj_pow
  -- Show `H ⧸ N` is finite!
  have hAN_finite : Finite (A_H ⧸ powHom.range) := by
    -- Surject `(Fin s → ZMod M_int) × (∀ i : ι, ℤ ⧸ Ideal.span {p i ^ exp i})` onto `A_H ⧸ powHom.range`!
    have hfin_quot : ∀ i : ι, Finite (ℤ ⧸ Ideal.span {p i ^ exp i}) := by
      intro i
      have hne : (p i ^ exp i) ≠ 0 := pow_ne_zero _ (hp_irr i).ne_zero
      have hpos : 0 < (p i ^ exp i).natAbs := Int.natAbs_pos.mpr hne
      letI : NeZero (p i ^ exp i).natAbs := ⟨hpos.ne'⟩
      let surj : ZMod (p i ^ exp i).natAbs → (ℤ ⧸ Ideal.span {p i ^ exp i}) :=
        fun z => Ideal.Quotient.mk _ (z.val : ℤ)
      refine Finite.of_surjective surj ?_
      intro q
      rcases Ideal.Quotient.mk_surjective q with ⟨k, rfl⟩
      let z : ZMod (p i ^ exp i).natAbs := (k : ZMod (p i ^ exp i).natAbs)
      refine ⟨z, ?_⟩
      simp only [surj]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdvd1 : ((p i ^ exp i).natAbs : ℤ) ∣ (z.val : ℤ) - k := by
        have hzero : (((z.val : ℤ) - k : ℤ) : ZMod (p i ^ exp i).natAbs) = 0 := by
          simp [z]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) - k) _).mp hzero
      exact Int.natAbs_dvd.mp hdvd1
    haveI : ∀ i : ι, Finite (ℤ ⧸ Ideal.span {p i ^ exp i}) := hfin_quot
    haveI : NeZero M_int := ⟨hM_pos.ne'⟩
    let QType := (Fin s → ZMod M_int) × (∀ i : ι, ℤ ⧸ Ideal.span {p i ^ exp i})
    haveI : Finite QType := inferInstance
    let liftQ : QType → A_H ⧸ powHom.range := fun q =>
      QuotientGroup.mk (Additive.toMul (eM.symm
        (Finsupp.equivFunOnFinite.symm (fun j => ((q.1 j).val : ℤ)),
         ∑ i : ι, DirectSum.of (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) i (q.2 i))))
    refine Finite.of_surjective liftQ ?_
    intro qa
    induction qa using Quotient.inductionOn with
    | _ a =>
      let pair := eM (Additive.ofMul a)
      let q : QType := (fun j => (pair.1 j : ZMod M_int), fun i => pair.2 i)
      refine ⟨q, ?_⟩
      simp only [liftQ]
      rw [QuotientGroup.eq]
      -- Show `a₀⁻¹ * a ∈ powHom.range` by finding `r : Fin s → ℤ` with `pair.1 j - (q.1 j).val = M_int * r j`!
      have hdvd : ∀ j : Fin s, (M_int : ℤ) ∣ pair.1 j - ((q.1 j).val : ℤ) := by
        intro j
        have hz : ((pair.1 j - ((q.1 j).val : ℤ) : ℤ) : ZMod M_int) = 0 := by
          simp [q]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M_int).mp hz
      choose r hr using hdvd
      let c : A_H := Additive.toMul (eM.symm (Finsupp.equivFunOnFinite.symm r, 0))
      refine ⟨c, ?_⟩
      apply Additive.ofMul.injective
      apply eM.injective
      have hpow_add : Additive.ofMul (powHom c) = (M_int : ℤ) • Additive.ofMul c := by
        simp [powHom, powMonoidHom]
      have hmul_add : ∀ x y : A_H, Additive.ofMul (x⁻¹ * y) = Additive.ofMul y - Additive.ofMul x := by
        intro x y; simp [sub_eq_add_neg, add_comm]
      rw [hpow_add, hmul_add, map_zsmul, map_sub]
      change (M_int : ℤ) • eM (eM.symm _) = eM (Additive.ofMul a) - eM (eM.symm _)
      rw [eM.apply_symm_apply, eM.apply_symm_apply]
      ext j
      · simp only [Prod.smul_fst, Prod.fst_sub, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finsupp.coe_sub, Pi.sub_apply]
        exact (hr j).symm
      · simp only [Prod.smul_snd, Prod.snd_sub, smul_zero, DirectSum.sub_apply, DirectSum.zero_apply]
        have hsum_t : (∑ i : ι, DirectSum.of (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) i (q.2 i)) j = pair.2 j := by
          have happ : (∑ i : ι, DirectSum.of (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) i (q.2 i)) j =
              ∑ i : ι, (DirectSum.of (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) i (q.2 i)) j := by
            simpa using map_sum (DirectSum.component ℤ ι (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) j)
              (fun i => DirectSum.of (fun i => ℤ ⧸ Ideal.span {p i ^ exp i}) i (q.2 i)) Finset.univ
          rw [happ, Finset.sum_eq_single j]
          · simp [q]
          · intro i _ hij; exact DirectSum.of_eq_of_ne _ _ _ hij.symm
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum_t, sub_self]
  have hHN_finite : Finite (H ⧸ N) := by
    have : Finite (H ⧸ A_H) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (A_H ⧸ powHom.range) := hAN_finite
    let sec : H ⧸ A_H → H := Quotient.out
    let mapPair : (H ⧸ A_H) × (A_H ⧸ powHom.range) → H ⧸ N := fun p =>
      Quotient.liftOn p.2 (fun a : A_H => QuotientGroup.mk (s := N) (sec p.1 * a.1))
        (fun a₁ a₂ hrel => by
          have hmem : a₁⁻¹ * a₂ ∈ powHom.range := QuotientGroup.leftRel_apply.mp hrel
          apply QuotientGroup.eq.mpr
          have heq : (sec p.1 * a₁.1)⁻¹ * (sec p.1 * a₂.1) = ((a₁⁻¹ * a₂ : A_H) : H) := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
          rw [heq]
          exact ⟨a₁⁻¹ * a₂, hmem, rfl⟩)
    refine Finite.of_surjective mapPair ?_
    intro qh
    induction qh using Quotient.inductionOn with
    | _ h =>
      let q1 : H ⧸ A_H := QuotientGroup.mk h
      have hrel : (sec q1)⁻¹ * h ∈ A_H := QuotientGroup.eq.mp (Quotient.out_eq q1)
      refine ⟨(q1, QuotientGroup.mk ⟨(sec q1)⁻¹ * h, hrel⟩), ?_⟩
      change QuotientGroup.mk (s := N) (sec q1 * ((sec q1)⁻¹ * h)) = QuotientGroup.mk (s := N) h
      congr 1; group
  letI hHN_fintype : Fintype (H ⧸ N) := Fintype.ofFinite (H ⧸ N)
  -- Show `H ⧸ N` is virtually abelian of index `≤ D`
  have hHN_va : IsVirtuallyAbelianLe (H ⧸ N) D := by
    let π := QuotientGroup.mk' N
    let Ā : Subgroup (H ⧸ N) := A_H.map π
    have hĀ_norm : Ā.Normal := by
      constructor
      rintro _ ⟨a, ha, rfl⟩ qg
      rcases QuotientGroup.mk'_surjective N qg with ⟨h, rfl⟩
      refine ⟨h * a * h⁻¹, hAH_norm.conj_mem a ha h, ?_⟩
      simp [π]
    have hĀ_comm : ∀ a b : Ā, a * b = b * a := by
      rintro ⟨_, ⟨a, ha, rfl⟩⟩ ⟨_, ⟨b, hb, rfl⟩⟩
      apply Subtype.ext
      change π a * π b = π b * π a
      rw [← map_mul, ← map_mul]
      congr 1
      exact congrArg Subtype.val (hAH_comm ⟨a, ha⟩ ⟨b, hb⟩)
    have hĀ_idx_pos : 0 < Ā.index := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    have hĀ_idx_le : Ā.index ≤ D := by
      let surjQ : H ⧸ A_H → (H ⧸ N) ⧸ Ā :=
        Quotient.lift (fun h : H => QuotientGroup.mk (s := Ā) (π h)) (fun h₁ h₂ hrel => by
          have hmem : h₁⁻¹ * h₂ ∈ A_H := QuotientGroup.leftRel_apply.mp hrel
          apply QuotientGroup.eq.mpr
          rw [← map_inv, ← map_mul]
          exact ⟨h₁⁻¹ * h₂, hmem, rfl⟩)
      have hsurj : Function.Surjective surjQ := by
        intro q
        induction q using Quotient.inductionOn with
        | _ x =>
          rcases QuotientGroup.mk'_surjective N x with ⟨h, rfl⟩
          exact ⟨QuotientGroup.mk h, rfl⟩
      have hcard_le : Nat.card ((H ⧸ N) ⧸ Ā) ≤ Nat.card (H ⧸ A_H) :=
        Nat.card_le_card_of_surjective surjQ hsurj
      rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at hcard_le
      exact hcard_le.trans (hAH_idx_le.trans hAidx_le)
    exact ⟨Ā, hĀ_norm, hĀ_comm, hĀ_idx_pos, hĀ_idx_le⟩
  have hHN_max : HasMaxIrrepDimLe (H ⧸ N) D :=
    hasMaxIrrepDimLe_of_virtuallyAbelian (H ⧸ N) hHN_va
  -- Membership preservation: for `x ∈ P_all` and `sElem ∈ S_H`, `π x = π sElem ↔ x = sElem`!
  let π := QuotientGroup.mk' N
  have hsep : ∀ x ∈ P_all, ∀ sElem ∈ S_H, π x = π sElem → x = sElem := by
    intro x hx sElem hs hπeq
    by_contra hne
    have hmemN : x⁻¹ * sElem ∈ N := QuotientGroup.eq.mp hπeq
    have hmemAH : x⁻¹ * sElem ∈ A_H := hN_le_AH hmemN
    have hpair_mem : (x, sElem) ∈ DiffPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hs⟩, hmemAH, hne⟩
    rcases hmemN with ⟨a, ⟨c, hca⟩, haeq⟩
    have ha_eq : (⟨x⁻¹ * sElem, hmemAH⟩ : A_H) = powHom c := by
      apply Subtype.ext; exact haeq.symm.trans (congrArg Subtype.val hca.symm)
    have heM_eq : eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H)) =
        (M_int : ℤ) • eM (Additive.ofMul c) := by
      rw [ha_eq]
      have hpow_add : Additive.ofMul (powHom c) = (M_int : ℤ) • Additive.ofMul c := by
        simp [powHom, powMonoidHom]
      rw [hpow_add, map_zsmul]
    have heM_zero : eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H)) = 0 := by
      ext j
      · have hcoord_eq : (eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H))).1 j =
            (M_int : ℤ) * (eM (Additive.ofMul c)).1 j := by
          have := congrArg (fun p => p.1 j) heM_eq
          simpa [smul_eq_mul] using this
        have hle_max : ((eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H))).1 j).natAbs ≤ coordMax := by
          have h1 := Finset.le_sup (f := fun ps : H × H =>
            if h : ps.1⁻¹ * ps.2 ∈ A_H then
              Finset.univ.sup fun j : Fin s => ((eM (Additive.ofMul ⟨ps.1⁻¹ * ps.2, h⟩)).1 j).natAbs
            else 0) hpair_mem
          simp only [dif_pos hmemAH] at h1
          exact (Finset.le_sup (f := fun j : Fin s =>
            ((eM (Additive.ofMul ⟨x⁻¹ * sElem, hmemAH⟩)).1 j).natAbs) (Finset.mem_univ j)).trans h1
        have hlt_M : ((eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H))).1 j).natAbs < M_int := by
          calc _ ≤ coordMax := hle_max
            _ < coordMax + 1 := Nat.lt_succ_self _
            _ = 1 * (coordMax + 1) := (one_mul _).symm
            _ ≤ T_ord * (coordMax + 1) := Nat.mul_le_mul_right _ hT_pos
        have hmul_abs : M_int * ((eM (Additive.ofMul c)).1 j).natAbs =
            ((eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H))).1 j).natAbs := by
          rw [hcoord_eq, Int.natAbs_mul, Int.natAbs_natCast]
        have hc0 : ((eM (Additive.ofMul c)).1 j).natAbs = 0 := by
          by_contra hnz
          have hge : M_int ≤ M_int * ((eM (Additive.ofMul c)).1 j).natAbs :=
            Nat.le_mul_of_pos_right M_int (Nat.pos_of_ne_zero hnz)
          omega
        have hc0' : (eM (Additive.ofMul c)).1 j = 0 := Int.natAbs_eq_zero.mp hc0
        rw [hcoord_eq, hc0', mul_zero]
        rfl
      · have htors_eq : (eM (Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H))).2 j =
            (M_int : ℤ) • (eM (Additive.ofMul c)).2 j := by
          have := congrArg (fun p => p.2 j) heM_eq
          exact this
        rw [htors_eq]
        have hdvd_nat : (p j).natAbs ^ exp j ∣ M_int :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (p i).natAbs ^ exp i) (Finset.mem_univ j)) _
        have hdvd_int : p j ^ exp j ∣ (M_int : ℤ) := by
          have h1 : (((p j).natAbs ^ exp j : ℕ) : ℤ) ∣ (M_int : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
          have h2 : (p j ^ exp j).natAbs = (p j).natAbs ^ exp j := Int.natAbs_pow (p j) (exp j)
          rw [← h2] at h1
          exact Int.natAbs_dvd.mp h1
        set qj := (eM (Additive.ofMul c)).2 j
        rcases Ideal.Quotient.mk_surjective qj with ⟨k, hk⟩
        rw [← hk]
        let mkI : ℤ →+* (ℤ ⧸ Ideal.span {p j ^ exp j}) := Ideal.Quotient.mk (Ideal.span {p j ^ exp j})
        change (M_int : ℤ) • mkI k = 0
        have hsm : (M_int : ℤ) • mkI k = mkI ((M_int : ℤ) * k) := by
          rw [zsmul_eq_mul, ← map_intCast mkI, ← map_mul, Int.cast_id]
        rw [hsm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left hdvd_int k
    have ha1 : (⟨x⁻¹ * sElem, hmemAH⟩ : A_H) = 1 := by
      have h0 : Additive.ofMul (⟨x⁻¹ * sElem, hmemAH⟩ : A_H) = 0 := eM.injective (heM_zero.trans (map_zero eM).symm)
      exact Additive.ofMul.injective h0
    have hxs1 : x⁻¹ * sElem = 1 := congrArg Subtype.val ha1
    exact hne (inv_mul_eq_one.mp hxs1)
  -- Apply `lem_3_1_2_finite_group_svd_proved` on the finite group `H ⧸ N`!
  let gQ : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → (H ⧸ N) :=
    fun a z => π (gH a z)
  let SQ : Finset (H ⧸ N) := S_H.image π
  have hfun_eq :
      (fun y : GIPInput r0 K =>
        if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) =
      (fun y : GIPInput r0 K =>
        if (List.ofFn fun a : Fin r0 => gQ a (omitPlayer a y)).prod ∈ SQ then (1 : ℂ) else 0) := by
    funext y
    have hprod_H : ((List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod : G) =
        (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod := by
      rw [← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
      rfl
    have hprod_Q : (List.ofFn fun a : Fin r0 => gQ a (omitPlayer a y)).prod =
        π (List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod := by
      rw [map_list_prod, List.map_ofFn]; rfl
    have hiff : (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S ↔
        (List.ofFn fun a : Fin r0 => gQ a (omitPlayer a y)).prod ∈ SQ := by
      rw [hprod_Q]
      constructor
      · intro hmem
        have hSH : (List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod ∈ S_H := by
          simp only [S_H, Finset.mem_image]
          refine ⟨⟨_, hmem⟩, Finset.mem_attach S _, Subtype.ext hprod_H.symm⟩
        exact Finset.mem_image_of_mem π hSH
      · intro hmemQ
        rcases Finset.mem_image.mp hmemQ with ⟨sElem, hs, hπeq⟩
        have hxP : (List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod ∈ P_all :=
          Finset.mem_image_of_mem _ (Finset.mem_univ y)
        have hxs : (List.ofFn fun a : Fin r0 => gH a (omitPlayer a y)).prod = sElem :=
          hsep _ hxP sElem hs hπeq.symm
        rcases Finset.mem_image.mp hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
        have : (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod = s₀ :=
          hprod_H.symm.trans (congrArg Subtype.val hxs)
        exact this ▸ hs₀
    by_cases h : (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S
    · simp [h, hiff.mp h]
    · simp [h, show (List.ofFn fun a : Fin r0 => gQ a (omitPlayer a y)).prod ∉ SQ from fun hq => h (hiff.mpr hq)]
  rw [hfun_eq]
  have hsvd := lem_3_1_2_finite_group_svd_proved r0 K D hr0 hK (H ⧸ N) hHN_max gQ SQ
  have hSQ_le : SQ.card ≤ τ := by
    calc SQ.card ≤ S_H.card := Finset.card_image_le
      _ ≤ S.attach.card := Finset.card_image_le
      _ = S.card := Finset.card_attach
      _ ≤ τ := hS
  have hbound : Real.sqrt (SQ.card : ℝ) * (D : ℝ) ^ (r0 - 1) ≤ lambdaParam D τ r0 := by
    unfold lambdaParam
    gcongr
    refine le_min ?_ ?_
    · calc Real.sqrt (SQ.card : ℝ) ≤ Real.sqrt (τ : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hSQ_le)
        _ ≤ (τ : ℝ) := by
            have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
    · exact Real.sqrt_le_sqrt (by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
        have hSτ : (SQ.card : ℝ) ≤ (τ : ℝ) := Nat.cast_le.mpr hSQ_le
        nlinarith)
  convert hsvd.trans hbound using 2
  funext y
  congr 1

end VirtuallyAbelianBound

/-! ### 4. Lemma 3.1(4): Boolean Combinations and Sign-Cells of `𝒢_D` Gates -/

/-- Single-block gate bound over `InSingleBlockGrpClassD`: `nuC (1_P) ≤ Λ(D, τ, r0)`. -/
lemma nuC_inSingleBlockGrpClassD_le (r0 K D τ : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K)
    (hD : 1 ≤ D) (hτ : 1 ≤ τ) {P : GIPInput r0 K → Bool}
    (hP : InSingleBlockGrpClassD.{u} r0 K D τ P) :
    nuC (fun y => if P y then (1 : ℂ) else 0) ≤ lambdaParam D τ r0 := by
  rcases hP with ⟨G, hGrp, hFin, hmax, g, S, hScard, hPeq⟩ | ⟨G, hGrp, hva, g, S, hScard, hPeq⟩
  · have hfun : (fun y : GIPInput r0 K => if P y then (1 : ℂ) else 0) =
        (fun y => if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) := by
      funext y; simp [hPeq y]
    rw [hfun]
    have h1 := lem_3_1_2_finite_group_svd_proved r0 K D hr0 hK G hmax g S
    refine h1.trans ?_
    unfold lambdaParam
    gcongr
    refine le_min ?_ ?_
    · calc Real.sqrt (S.card : ℝ) ≤ Real.sqrt (τ : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hScard)
        _ ≤ (τ : ℝ) := by
            have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
    · exact Real.sqrt_le_sqrt (by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
        have hSτ : (S.card : ℝ) ≤ (τ : ℝ) := Nat.cast_le.mpr hScard
        nlinarith)
  · have hfun : (fun y : GIPInput r0 K => if P y then (1 : ℂ) else 0) =
        (fun y => if (List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S then (1 : ℂ) else 0) := by
      funext y; simp [hPeq y]
    rw [hfun]
    exact lem_3_1_3_virtually_abelian_proved r0 K D τ hr0 hK hD hτ G hva g S hScard

/-- **Lemma 3.1(4) proved (zero cited hypotheses).** -/
theorem lem_3_1_4_boolean_comb_proved
    (r0 K D τ : ℕ) (hr0 : 2 ≤ r0) (hK : 1 ≤ K) (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
    let Λ := lambdaParam D τ r0
    (∀ (gates : Finset (GIPInput r0 K → Bool)),
      (∀ g ∈ gates, InSingleBlockGrpClassD.{u} r0 K D τ g) →
      ∀ (E : GIPInput r0 K → Bool), FactorsThrough gates E →
        nuC (fun y => if E y then (1 : ℂ) else 0) ≤ (2 * Λ + 1) ^ gates.card) ∧
    (∀ (cells : List ((GIPInput r0 K → Bool) × Bool)),
      (∀ p ∈ cells, InSingleBlockGrpClassD.{u} r0 K D τ p.1) →
        nuC (signCellIndicator cells) ≤ (Λ + 1) ^ cells.length) := by
  set Λ := lambdaParam D τ r0
  have hΛ0 : 0 ≤ Λ := by
    unfold Λ lambdaParam
    apply mul_nonneg
    · exact le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    · positivity
  have hgate_lit : ∀ (g : GIPInput r0 K → Bool) (b : Bool),
      InSingleBlockGrpClassD.{u} r0 K D τ g →
      nuC (fun y => if g y = b then (1 : ℂ) else 0) ≤ if b then Λ else Λ + 1 := by
    intro g b hg
    cases b
    · have heq : (fun y : GIPInput r0 K => if g y = false then (1 : ℂ) else 0) =
          (fun y => (1 : ℂ) + -(if g y then (1 : ℂ) else 0)) := by
        funext y; cases g y <;> simp
      rw [heq]
      calc nuC (fun y => (1 : ℂ) + -(if g y then (1 : ℂ) else 0))
          ≤ nuC (fun _ => (1 : ℂ)) + nuC (fun y => -(if g y then (1 : ℂ) else 0)) :=
            nuC_add_le hr0 _ _
        _ = nuC (fun _ => (1 : ℂ)) + nuC (fun y => if g y then (1 : ℂ) else 0) := by
            rw [nuC_neg]
        _ ≤ ‖(1 : ℂ)‖ + Λ := add_le_add (nuC_const_le 1) (nuC_inSingleBlockGrpClassD_le r0 K D τ hr0 hK hD hτ hg)
        _ = Λ + 1 := by simp [add_comm]
    · simpa using nuC_inSingleBlockGrpClassD_le r0 K D τ hr0 hK hD hτ hg
  -- Part 2 (sign cells): induction on `cells : List`
  have hcells : ∀ (cells : List ((GIPInput r0 K → Bool) × Bool)),
      (∀ p ∈ cells, InSingleBlockGrpClassD.{u} r0 K D τ p.1) →
      nuC (signCellIndicator cells) ≤ (Λ + 1) ^ cells.length := by
    intro cells
    induction cells with
    | nil =>
      intro _
      have heq : signCellIndicator ([] : List ((GIPInput r0 K → Bool) × Bool)) = fun _ => (1 : ℂ) := by
        funext y; simp [signCellIndicator]
      rw [heq]; simpa using nuC_const_le (r0 := r0) (K := K) 1
    | cons p ps ih =>
      intro hall
      have hprod : signCellIndicator (p :: ps) =
          fun y => (if p.1 y = p.2 then (1 : ℂ) else 0) * signCellIndicator ps y := by
        funext y
        simp only [signCellIndicator, List.mem_cons, forall_eq_or_imp]
        by_cases h1 : p.1 y = p.2 <;> by_cases h2 : ∀ q ∈ ps, q.1 y = q.2 <;> simp [h1, h2]
      rw [hprod, List.length_cons, pow_succ']
      have hp1 : nuC (fun y => if p.1 y = p.2 then (1 : ℂ) else 0) ≤ Λ + 1 := by
        have h := hgate_lit p.1 p.2 (hall p List.mem_cons_self)
        cases hb : p.2 <;> simp [hb] at h ⊢ <;> linarith
      have hps : nuC (signCellIndicator ps) ≤ (Λ + 1) ^ ps.length :=
        ih fun q hq => hall q (List.mem_cons_of_mem p hq)
      calc nuC (fun y => (if p.1 y = p.2 then (1 : ℂ) else 0) * signCellIndicator ps y)
          ≤ nuC (fun y => if p.1 y = p.2 then (1 : ℂ) else 0) * nuC (signCellIndicator ps) :=
            nuC_mul_le hr0 _ _
        _ ≤ (Λ + 1) * (Λ + 1) ^ ps.length :=
            mul_le_mul hp1 hps (nuC_nonneg _) (by linarith)
  -- Part 1 (Boolean combinations): induction on `gates : Finset`
  have hbool : ∀ (gates : Finset (GIPInput r0 K → Bool)),
      (∀ g ∈ gates, InSingleBlockGrpClassD.{u} r0 K D τ g) →
      ∀ (E : GIPInput r0 K → Bool), FactorsThrough gates E →
        nuC (fun y => if E y then (1 : ℂ) else 0) ≤ (2 * Λ + 1) ^ gates.card := by
    intro gates
    induction gates using Finset.induction_on with
    | empty =>
      intro _ E hE
      by_cases hex : ∃ y₀ : GIPInput r0 K, E y₀ = true
      · rcases hex with ⟨y₀, hy₀⟩
        have hconst : (fun y : GIPInput r0 K => if E y then (1 : ℂ) else 0) = fun _ => 1 := by
          funext y; rw [hE y y₀ (fun _ hg => (Finset.notMem_empty _ hg).elim), hy₀]; simp
        rw [hconst]; simpa using nuC_const_le (r0 := r0) (K := K) 1
      · push Not at hex
        have hconst : (fun y : GIPInput r0 K => if E y then (1 : ℂ) else 0) = fun _ => 0 := by
          funext y; simp [hex y]
        rw [hconst]
        have h0 : nuC (fun _ : GIPInput r0 K => (0 : ℂ)) ≤ 0 := by
          simpa using nuC_const_le (r0 := r0) (K := K) 0
        simpa using h0.trans zero_le_one
    | @insert g₀ gs hg₀ ih =>
      intro hall E hE
      -- Split `E` into `E₀` (on `g₀ y = false`) and `E₁` (on `g₀ y = true`), each factoring through `gs`!
      let E₀ : GIPInput r0 K → Bool := fun y =>
        decide (∃ y', (∀ g ∈ gs, g y' = g y) ∧ g₀ y' = false ∧ E y' = true)
      let E₁ : GIPInput r0 K → Bool := fun y =>
        decide (∃ y', (∀ g ∈ gs, g y' = g y) ∧ g₀ y' = true ∧ E y' = true)
      have hE₀_fac : FactorsThrough gs E₀ := by
        intro y₁ y₂ hagree
        simp only [E₀, decide_eq_decide]
        constructor <;> rintro ⟨y', hy', hg0', hEy'⟩
        · exact ⟨y', fun g hg => (hy' g hg).trans (hagree g hg), hg0', hEy'⟩
        · exact ⟨y', fun g hg => (hy' g hg).trans (hagree g hg).symm, hg0', hEy'⟩
      have hE₁_fac : FactorsThrough gs E₁ := by
        intro y₁ y₂ hagree
        simp only [E₁, decide_eq_decide]
        constructor <;> rintro ⟨y', hy', hg0', hEy'⟩
        · exact ⟨y', fun g hg => (hy' g hg).trans (hagree g hg), hg0', hEy'⟩
        · exact ⟨y', fun g hg => (hy' g hg).trans (hagree g hg).symm, hg0', hEy'⟩
      have hdecomp : (fun y : GIPInput r0 K => if E y then (1 : ℂ) else 0) =
          fun y => (if g₀ y = false then (1 : ℂ) else 0) * (if E₀ y then (1 : ℂ) else 0) +
                   (if g₀ y = true then (1 : ℂ) else 0) * (if E₁ y then (1 : ℂ) else 0) := by
        funext y
        cases hg0y : g₀ y
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
          have hiff : E y = true ↔ E₀ y = true := by
            simp only [E₀, decide_eq_true_eq]
            constructor
            · intro h; exact ⟨y, fun _ _ => rfl, hg0y, h⟩
            · rintro ⟨y', hy', hg0', hEy'⟩
              have hEq := hE y y' (fun g hg => by
                rcases Finset.mem_insert.mp hg with rfl | hgs
                · exact hg0y.trans hg0'.symm
                · exact (hy' g hgs).symm)
              exact hEq.trans hEy'
          by_cases h : E y = true
          · simp [h, hiff.mp h]
          · simp [h, show ¬ E₀ y = true from fun h0 => h (hiff.mpr h0)]
        · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, zero_add]
          have hiff : E y = true ↔ E₁ y = true := by
            simp only [E₁, decide_eq_true_eq]
            constructor
            · intro h; exact ⟨y, fun _ _ => rfl, hg0y, h⟩
            · rintro ⟨y', hy', hg0', hEy'⟩
              have hEq := hE y y' (fun g hg => by
                rcases Finset.mem_insert.mp hg with rfl | hgs
                · exact hg0y.trans hg0'.symm
                · exact (hy' g hgs).symm)
              exact hEq.trans hEy'
          by_cases h : E y = true
          · simp [h, hiff.mp h]
          · simp [h, show ¬ E₁ y = true from fun h1 => h (hiff.mpr h1)]
      have hg₀_mem : InSingleBlockGrpClassD.{u} r0 K D τ g₀ :=
        hall g₀ (Finset.mem_insert_self g₀ gs)
      have hgs_mem : ∀ g ∈ gs, InSingleBlockGrpClassD.{u} r0 K D τ g :=
        fun g hg => hall g (Finset.mem_insert_of_mem hg)
      have h0_le : nuC (fun y => if g₀ y = false then (1 : ℂ) else 0) ≤ Λ + 1 :=
        by simpa using hgate_lit g₀ false hg₀_mem
      have h1_le : nuC (fun y => if g₀ y = true then (1 : ℂ) else 0) ≤ Λ :=
        by simpa using hgate_lit g₀ true hg₀_mem
      have hE₀_le := ih hgs_mem E₀ hE₀_fac
      have hE₁_le := ih hgs_mem E₁ hE₁_fac
      rw [hdecomp, Finset.card_insert_of_notMem hg₀, pow_succ']
      calc nuC (fun y => (if g₀ y = false then (1 : ℂ) else 0) * (if E₀ y then (1 : ℂ) else 0) +
              (if g₀ y = true then (1 : ℂ) else 0) * (if E₁ y then (1 : ℂ) else 0))
          ≤ nuC (fun y => (if g₀ y = false then (1 : ℂ) else 0) * (if E₀ y then (1 : ℂ) else 0)) +
            nuC (fun y => (if g₀ y = true then (1 : ℂ) else 0) * (if E₁ y then (1 : ℂ) else 0)) :=
            nuC_add_le hr0 _ _
        _ ≤ nuC (fun y => if g₀ y = false then (1 : ℂ) else 0) * nuC (fun y => if E₀ y then (1 : ℂ) else 0) +
            nuC (fun y => if g₀ y = true then (1 : ℂ) else 0) * nuC (fun y => if E₁ y then (1 : ℂ) else 0) :=
            add_le_add (nuC_mul_le hr0 _ _) (nuC_mul_le hr0 _ _)
        _ ≤ (Λ + 1) * (2 * Λ + 1) ^ gs.card + Λ * (2 * Λ + 1) ^ gs.card :=
            add_le_add
              (mul_le_mul h0_le hE₀_le (nuC_nonneg _) (by linarith))
              (mul_le_mul h1_le hE₁_le (nuC_nonneg _) hΛ0)
        _ = (2 * Λ + 1) * (2 * Λ + 1) ^ gs.card := by ring
  exact ⟨hbool, hcells⟩

end ProofComplexity.Proofs.FregeSpace
