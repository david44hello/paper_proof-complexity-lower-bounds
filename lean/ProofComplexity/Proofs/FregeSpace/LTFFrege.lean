/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.FregeSpace
public import ProofComplexity.Proofs.FregeSpace.AdDensity
public import ProofComplexity.Proofs.FregeSpace.HalfspaceDiscrepancy
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Theorem 1.2(b): Unbounded-Weight Halfspace + Mixed-Modulus Congruence Frege Space

Proves `thm_1_2_b_ltf_frege_proved`:
1. General base `w0`-CNF lifted by `IP_K`: every full-erasure non-monotone semantic Frege
   refutation over `LTF_{W=∞} ∪ ⋃_{q ≤ Q} lin_{ℤ_q}` obeys either `s_ax w_0 > D_AD` or
   `2 B_LTF + 2 S_lin ⌈log_2 Q⌉ + 2 log_2(8 w_0 T_dl) > K`.
2. Connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ IP_K` (`N ≥ 6`): the same trade-off
   holds with `w_0 = 3` and `D_AD = ⌈2 η N / 9⌉ - 1`, whereas syntactic `PC / 𝔽_2` refutes
   the lifted vertex-parity polynomials in degree `≤ 2` and line space `≤ 3`.
-/

open scoped Classical BigOperators

namespace ProofComplexity.Proofs.FregeSpace

open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

/-! ### 1. Equivalence Between `GlobalIPInput N K` and `Fin N → IPBlock K` -/

/-- Single block of `IP_K`: a pair `(u, v) ∈ {0, 1}^K × {0, 1}^K`. -/
abbrev IPBlock (K : ℕ) : Type := (Fin K → Bool) × (Fin K → Bool)

/-- Single-block `IP_K` gadget on `IPBlock K`. -/
noncomputable def ipGadget (K : ℕ) (z : IPBlock K) : Bool :=
  ip z.1 z.2

/-- Equivalence between `Fin N → IPBlock K` and `GlobalIPInput N K`. -/
def blockToGlobalIPEquiv (N K : ℕ) : (Fin N → IPBlock K) ≃ GlobalIPInput N K where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun y i := (y.1 i, y.2 i)
  left_inv z := by funext i; exact Prod.ext rfl rfl
  right_inv y := by cases y; rfl

/-- Polymorphic transport of a `FregeSpaceRefutation` along an equivalence `e : Input' ≃ Input`.
    Kept polymorphic in `Input, Input'` so `Finset` operations use `Classical.propDecidable`
    identically to `FregeSpaceStep`. -/
noncomputable def transportFregeRefutation {N : ℕ} {Input Input' : Type*}
    (e : Input' ≃ Input)
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)}
    (pf : FregeSpaceRefutation lift Φ 𝒞) :
    FregeSpaceRefutation (fun z => lift (e z)) Φ ((fun g z => g (e z)) '' 𝒞) where
  T := pf.T
  axMem := pf.axMem
  derMem := fun t => (pf.derMem t).image (fun D z => D (e z))
  gatePool := fun t => (pf.gatePool t).image (fun g z => g (e z))
  hinit_ax := pf.hinit_ax
  hinit_der := by simp [pf.hinit_der]
  hfinal := Finset.mem_image.mpr ⟨fun _ => false, pf.hfinal, rfl⟩
  hax_sub := pf.hax_sub
  hgates_mem := fun t g' hg' => by
    rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
    exact ⟨g, pf.hgates_mem t g hg, rfl⟩
  hder_factors := fun t L' hL' => by
    rcases Finset.mem_image.mp hL' with ⟨L, hL, rfl⟩
    intro z₁ z₂ hagree
    apply pf.hder_factors t L hL (e z₁) (e z₂)
    intro g hg
    exact hagree (fun z => g (e z)) (Finset.mem_image_of_mem _ hg)
  isDownload := pf.isDownload
  hstep := fun t => by
    refine ⟨?_, (pf.hstep t).2⟩
    have hstep := (pf.hstep t).1
    generalize hst0 : (pf.axMem ⟨t.1, by omega⟩, pf.derMem ⟨t.1, by omega⟩) = st0 at hstep
    generalize hst1 : (pf.axMem ⟨t.1 + 1, by omega⟩, pf.derMem ⟨t.1 + 1, by omega⟩) = st1 at hstep
    cases hstep with
    | download A hA 𝒜 𝒟 =>
      have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
      have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
      rw [hax0, hder0, hax1, hder1]
      exact FregeSpaceStep.download A hA 𝒜 (𝒟.image fun D z => D (e z))
    | eraseAxiom 𝒜 𝒜' 𝒟 hsub =>
      have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
      have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
      rw [hax0, hder0, hax1, hder1]
      exact FregeSpaceStep.eraseAxiom 𝒜 𝒜' (𝒟.image fun D z => D (e z)) hsub
    | eraseDerived 𝒜 𝒟 𝒟' hsub =>
      have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
      have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
      rw [hax0, hder0, hax1, hder1]
      exact FregeSpaceStep.eraseDerived 𝒜 _ _ (Finset.image_subset_image hsub)
    | infer 𝒜 𝒟 L hsound =>
      have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
      have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
      rw [hax0, hder0, hax1, hder1, Finset.image_insert]
      refine FregeSpaceStep.infer 𝒜 (𝒟.image fun D z => D (e z)) (fun z => L (e z)) ?_
      intro z hAx hDer
      refine hsound (e z) hAx ?_
      intro D hD
      exact hDer (fun z' => D (e z')) (Finset.mem_image_of_mem _ hD)

lemma mem_transportFregeRefutation_derMem {N : ℕ} {Input Input' : Type*}
    (e : Input' ≃ Input)
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)}
    (pf : FregeSpaceRefutation lift Φ 𝒞)
    (t : Fin (pf.T + 1)) {D : Input' → Bool}
    (hD : D ∈ (transportFregeRefutation e pf).derMem t) :
    ∃ D₀ ∈ pf.derMem t, D = fun z => D₀ (e z) := by
  rcases Finset.mem_image.mp hD with ⟨D₀, hD₀, hEq⟩
  exact ⟨D₀, hD₀, hEq.symm⟩

lemma mem_transportFregeRefutation_derMem_of_mem {N : ℕ} {Input Input' : Type*}
    (e : Input' ≃ Input)
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)}
    (pf : FregeSpaceRefutation lift Φ 𝒞)
    (t : Fin (pf.T + 1)) {D₀ : Input → Bool} (hD₀ : D₀ ∈ pf.derMem t) :
    (fun z => D₀ (e z)) ∈ (transportFregeRefutation e pf).derMem t :=
  Finset.mem_image_of_mem _ hD₀

/-- Transport a `TwoClassFregeSpaceRefutation` on `GlobalIPInput N K` directly to a single-class
    `FregeSpaceRefutation` on `Fin N → IPBlock K` with gadget `ipGadget K`. -/
noncomputable def transportIPRefutation {N K Q : ℕ} {Φ : Set (SemanticBlockAxiom N)}
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q)) :
    FregeSpaceRefutation (fun (z : Fin N → IPBlock K) i => ipGadget K (z i)) Φ
      ((fun g z => g (blockToGlobalIPEquiv N K z)) ''
        (GlobalLTFClass N K ∪ GlobalModLinClass N K Q)) :=
  transportFregeRefutation (blockToGlobalIPEquiv N K) (twoClassToSingle pf)

lemma transportIPRefutation_downloadCount {N K Q : ℕ} {Φ : Set (SemanticBlockAxiom N)}
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q)) :
    (transportIPRefutation pf).downloadCount = pf.downloadCount := rfl

lemma transportIPRefutation_peakAxSpace {N K Q : ℕ} {Φ : Set (SemanticBlockAxiom N)}
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q)) :
    (transportIPRefutation pf).peakAxSpace = pf.peakAxSpace := rfl

lemma mem_transportIPRefutation_derMem {N K Q : ℕ} {Φ : Set (SemanticBlockAxiom N)}
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q))
    (t : Fin (pf.T + 1)) {D : (Fin N → IPBlock K) → Bool}
    (hD : D ∈ (transportIPRefutation pf).derMem t) :
    ∃ D₀ ∈ pf.derMem t, D = fun z => D₀ (blockToGlobalIPEquiv N K z) :=
  mem_transportFregeRefutation_derMem (blockToGlobalIPEquiv N K) (twoClassToSingle pf) t hD

/-! ### 2. Restriction of Global Gates to a Single Free Block and `bGT` Monotonicity -/

lemma restrict_globalLTF_isSingleBlockHalfspace {N K : ℕ}
    {g : GlobalIPInput N K → Bool} (hg : g ∈ GlobalLTFClass N K)
    (y₀ : Fin N → IPBlock K) (i₀ : Fin N) :
    IsSingleBlockHalfspace
      (fun u v => g (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v)))) := by
  rcases hg with ⟨a, b, θ, hgeq⟩
  let restU : ℝ := ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin K, a i j * (if (y₀ i).1 j then 1 else 0)
  let restV : ℝ := ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin K, b i j * (if (y₀ i).2 j then 1 else 0)
  refine ⟨a i₀, b i₀, θ - (restU + restV), fun u v => ?_⟩
  dsimp only
  rw [hgeq]
  have hsumU : (∑ i : Fin N, ∑ j : Fin K,
      a i j * (if (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v))).1 i j then 1 else 0)) =
      (∑ j : Fin K, a i₀ j * (if u j then 1 else 0)) + restU := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [blockToGlobalIPEquiv]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [blockToGlobalIPEquiv, Function.update_of_ne hne]
  have hsumV : (∑ i : Fin N, ∑ j : Fin K,
      b i j * (if (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v))).2 i j then 1 else 0)) =
      (∑ j : Fin K, b i₀ j * (if v j then 1 else 0)) + restV := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [blockToGlobalIPEquiv]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [blockToGlobalIPEquiv, Function.update_of_ne hne]
  rw [hsumU, hsumV]
  congr 1
  exact propext (by constructor <;> intro h <;> linarith)

lemma restrict_globalModLin_isSingleBlockModCongruence {N K Q : ℕ}
    {g : GlobalIPInput N K → Bool} (hg : g ∈ GlobalModLinClass N K Q)
    (y₀ : Fin N → IPBlock K) (i₀ : Fin N) :
    IsSingleBlockModCongruence Q
      (fun u v => g (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v)))) := by
  rcases hg with ⟨q, hq1, hqQ, a, b, c, hgeq⟩
  let restU : ZMod q :=
    ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin K, a i j * (if (y₀ i).1 j then 1 else 0)
  let restV : ZMod q :=
    ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin K, b i j * (if (y₀ i).2 j then 1 else 0)
  refine ⟨q, hq1, hqQ, a i₀, b i₀, c - (restU + restV), fun u v => ?_⟩
  dsimp only
  rw [hgeq]
  have hsumU : (∑ i : Fin N, ∑ j : Fin K,
      a i j * (if (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v))).1 i j then 1 else 0)) =
      (∑ j : Fin K, a i₀ j * (if u j then 1 else 0)) + restU := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [blockToGlobalIPEquiv]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [blockToGlobalIPEquiv, Function.update_of_ne hne]
  have hsumV : (∑ i : Fin N, ∑ j : Fin K,
      b i j * (if (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v))).2 i j then 1 else 0)) =
      (∑ j : Fin K, b i₀ j * (if v j then 1 else 0)) + restV := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [blockToGlobalIPEquiv]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [blockToGlobalIPEquiv, Function.update_of_ne hne]
  rw [hsumU, hsumV]
  congr 1
  exact propext (by
    constructor
    · intro h
      have h1 : (∑ j : Fin K, a i₀ j * (if u j then 1 else 0)) +
          (∑ j : Fin K, b i₀ j * (if v j then 1 else 0)) + (restU + restV) = c := by
        linear_combination h
      exact eq_sub_of_add_eq h1
    · intro h
      linear_combination h)

lemma bGT_antitone {m : ℕ} (hm : 1 ≤ m) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    bGT m δ₂ ≤ bGT m δ₁ := by
  unfold bGT
  set R : ℕ := Nat.clog 2 (m + 1)
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have hpow : 1 < 2 ^ R := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1))
    have hR1 : 1 ≤ R := by
      by_contra h0
      have hR0 : R = 0 := by omega
      simp [hR0] at hpow
    exact_mod_cast (by omega : 0 < R)
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hle
  have hdiv : (R : ℝ) / δ₂ ≤ (R : ℝ) / δ₁ :=
    div_le_div_of_nonneg_left (le_of_lt hRpos) hδ₁ hle
  have hlog : Real.logb 2 ((R : ℝ) / δ₂) ≤ Real.logb 2 ((R : ℝ) / δ₁) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos hRpos hδ₂) hdiv
  have hceil : Nat.ceil (Real.logb 2 ((R : ℝ) / δ₂)) ≤ Nat.ceil (Real.logb 2 ((R : ℝ) / δ₁)) :=
    Nat.ceil_mono hlog
  exact Nat.add_le_add_right (Nat.mul_le_mul_left R (Nat.add_le_add_right hceil 1)) 1

lemma gadgetBias_ipGadget (K : ℕ) :
    gadgetBias (ipGadget K) = (2 : ℝ) ^ (-(K : ℝ)) := by
  have h := unifExpIP_bitSign_ip K
  unfold gadgetBias
  unfold unifExpIP at h
  rw [← h]
  congr 1
  exact Fintype.sum_prod_type (fun z : IPBlock K => bitSign (ip z.1 z.2))

/-! ### 3. Single-Fiber Discrepancy Bound and Unified Core Lower Bound -/

/-- Single-block fiber discrepancy bound at step `t` for a fixed assignment `y₀` outside block `i₀`. -/
lemma ltf_fiber_discrepancy_le {N K Q : ℕ} (hK : 1 ≤ K) (hQ : 2 ≤ Q)
    {Φ : Set (SemanticBlockAxiom N)}
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q))
    (t : Fin (pf.T + 1)) (y₀ : Fin N → IPBlock K) (i₀ : Fin N)
    (S_t : (Fin N → IPBlock K) → Bool)
    (hS_eq : ∀ z, S_t z = true ↔ ∀ D₀ ∈ pf.derMem t, D₀ (blockToGlobalIPEquiv N K z) = true)
    {ε₀ : ℝ} (hε0_pos : 0 < ε₀) (hε0_lt1 : ε₀ < 1)
    {B : ℕ}
    (hB_ge : (if pf.peakGateSpace₁ = 0 then 0 else
        pf.peakGateSpace₁ * bGT (K + 1) (ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)))) +
        pf.peakGateSpace₂ * Nat.clog 2 Q ≤ B)
    (hpow_BK : (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) ≤ ε₀ / 2) :
    |((Fintype.card (IPBlock K) : ℝ)⁻¹) *
      ∑ z : IPBlock K, (if S_t (Function.update y₀ i₀ z) then (1 : ℝ) else 0) *
        bitSign (ipGadget K z)| ≤ ε₀ := by
  let restrict : (GlobalIPInput N K → Bool) → (Fin K → Bool) → (Fin K → Bool) → Bool :=
    fun g u v => g (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u, v)))
  let G₁' : Finset ((Fin K → Bool) → (Fin K → Bool) → Bool) := (pf.gatePool₁ t).image restrict
  let G₂' : Finset ((Fin K → Bool) → (Fin K → Bool) → Bool) := (pf.gatePool₂ t).image restrict
  let E : (Fin K → Bool) → (Fin K → Bool) → Bool := fun u v => S_t (Function.update y₀ i₀ (u, v))
  have hG₁'_LTF : ∀ g' ∈ G₁', IsSingleBlockHalfspace g' := by
    intro g' hg'
    rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
    exact restrict_globalLTF_isSingleBlockHalfspace (pf.hgates₁_mem t g hg) y₀ i₀
  have hG₂'_lin : ∀ g' ∈ G₂', IsSingleBlockModCongruence Q g' := by
    intro g' hg'
    rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
    exact restrict_globalModLin_isSingleBlockModCongruence (pf.hgates₂_mem t g hg) y₀ i₀
  have hE_fac : ∀ u₁ v₁ u₂ v₂,
      (∀ g' ∈ G₁', g' u₁ v₁ = g' u₂ v₂) →
      (∀ g' ∈ G₂', g' u₁ v₁ = g' u₂ v₂) →
      E u₁ v₁ = E u₂ v₂ := by
    intro u₁ v₁ u₂ v₂ h1 h2
    rw [Bool.eq_iff_iff]
    dsimp only [E]
    rw [hS_eq, hS_eq]
    refine forall₂_congr fun D₀ hD₀ => ?_
    have hEqD : D₀ (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u₁, v₁))) =
        D₀ (blockToGlobalIPEquiv N K (Function.update y₀ i₀ (u₂, v₂))) := by
      apply pf.hder_factors t D₀ hD₀
      intro g hg
      simp only [Finset.mem_union] at hg
      rcases hg with hg₁ | hg₂
      · exact h1 (restrict g) (Finset.mem_image_of_mem restrict hg₁)
      · exact h2 (restrict g) (Finset.mem_image_of_mem restrict hg₂)
    rw [hEqD]
  have hdisc := lem_3_2_2_ltf_lin_discrepancy_proved K Q hK hQ G₁' G₂'
    hG₁'_LTF hG₂'_lin E hE_fac ε₀ hε0_pos hε0_lt1
  have hcard₁ : G₁'.card ≤ pf.peakGateSpace₁ :=
    Finset.card_image_le.trans
      (Finset.le_sup (f := fun s => (pf.gatePool₁ s).card) (Finset.mem_univ t))
  have hcard₂ : G₂'.card ≤ pf.peakGateSpace₂ :=
    Finset.card_image_le.trans
      (Finset.le_sup (f := fun s => (pf.gatePool₂ s).card) (Finset.mem_univ t))
  have hB'_le : (if G₁'.card = 0 then 0 else
      G₁'.card * bGT (K + 1) (ε₀ / (2 * (G₁'.card : ℝ)))) ≤
      (if pf.peakGateSpace₁ = 0 then 0 else
      pf.peakGateSpace₁ * bGT (K + 1) (ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)))) := by
    by_cases h0 : G₁'.card = 0
    · simp [h0]
    · have hS0 : pf.peakGateSpace₁ ≠ 0 := by omega
      simp only [h0, hS0, ↓reduceIte]
      have hSposR : (0 : ℝ) < (pf.peakGateSpace₁ : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hδ1_pos : 0 < ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)) :=
        div_pos hε0_pos (mul_pos (by norm_num) hSposR)
      have hδ_le : ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)) ≤ ε₀ / (2 * (G₁'.card : ℝ)) := by
        have hc0 : (0 : ℝ) < (G₁'.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hcpos : (0 : ℝ) < 2 * (G₁'.card : ℝ) := mul_pos (by norm_num) hc0
        exact div_le_div_of_nonneg_left (le_of_lt hε0_pos) hcpos
          (by exact_mod_cast Nat.mul_le_mul_left 2 hcard₁)
      exact Nat.mul_le_mul hcard₁ (bGT_antitone (by omega) hδ1_pos hδ_le)
  have hBtot_le : (if G₁'.card = 0 then 0 else
        G₁'.card * bGT (K + 1) (ε₀ / (2 * (G₁'.card : ℝ)))) + G₂'.card * Nat.clog 2 Q ≤ B :=
    (Nat.add_le_add hB'_le (Nat.mul_le_mul_right _ hcard₂)).trans hB_ge
  have hfirst_le : (if 1 ≤ G₁'.card then ε₀ / 2 else 0) ≤ ε₀ / 2 := by
    split_ifs <;> linarith only [hε0_pos]
  have hsecond_le : (2 : ℝ) ^ (((if G₁'.card = 0 then 0 else
        G₁'.card * bGT (K + 1) (ε₀ / (2 * (G₁'.card : ℝ)))) +
        G₂'.card * Nat.clog 2 Q : ℕ) - (K : ℝ) / 2) ≤ (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcast : (((if G₁'.card = 0 then 0 else
          G₁'.card * bGT (K + 1) (ε₀ / (2 * (G₁'.card : ℝ)))) +
          G₂'.card * Nat.clog 2 Q : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBtot_le
    linarith only [hcast]
  have hEqExp : ((Fintype.card (IPBlock K) : ℝ)⁻¹) *
        ∑ z : IPBlock K, (if S_t (Function.update y₀ i₀ z) then (1 : ℝ) else 0) *
          bitSign (ipGadget K z) =
      unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v)) := by
    unfold unifExpIP E ipGadget
    congr 1
    exact Fintype.sum_prod_type _
  rw [hEqExp]
  calc |unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v))|
      ≤ (if 1 ≤ G₁'.card then ε₀ / 2 else 0) +
        (2 : ℝ) ^ (((if G₁'.card = 0 then 0 else
          G₁'.card * bGT (K + 1) (ε₀ / (2 * (G₁'.card : ℝ)))) +
          G₂'.card * Nat.clog 2 Q : ℕ) - (K : ℝ) / 2) := hdisc
    _ ≤ ε₀ / 2 + (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := add_le_add hfirst_le hsecond_le
    _ ≤ ε₀ / 2 + ε₀ / 2 := add_le_add le_rfl hpow_BK
    _ = ε₀ := by ring

/-- Pure real-arithmetic contradiction helper for `ltf_frege_core`. -/
lemma ltf_bayes_step_bound {K : ℕ} {ε₀ corr : ℝ} (hε0_pos : 0 < ε₀) (hε0_le : ε₀ ≤ 1 / 4)
    (hcorr : |corr| ≤ ε₀) (hη_le : gadgetBias (ipGadget K) ≤ ε₀ / 16) :
    (|corr| + |gadgetBias (ipGadget K)|) / (1 - |gadgetBias (ipGadget K)|) ≤ (68 / 63 : ℝ) * ε₀ := by
  have hη_nonneg : 0 ≤ gadgetBias (ipGadget K) := by rw [gadgetBias_ipGadget K]; positivity
  have hη_le_64 : gadgetBias (ipGadget K) ≤ 1 / 64 := by linarith only [hη_le, hε0_le]
  rw [abs_of_nonneg hη_nonneg]
  have hnum : |corr| + gadgetBias (ipGadget K) ≤ (17 / 16 : ℝ) * ε₀ := by
    linarith only [hcorr, hη_le]
  have hdenom : (63 / 64 : ℝ) ≤ 1 - gadgetBias (ipGadget K) := by linarith only [hη_le_64]
  have h1 : (|corr| + gadgetBias (ipGadget K)) / (1 - gadgetBias (ipGadget K)) ≤
      ((17 / 16 : ℝ) * ε₀) / (1 - gadgetBias (ipGadget K)) :=
    div_le_div_of_nonneg_right hnum (by linarith only [hη_le_64])
  have h2 : ((17 / 16 : ℝ) * ε₀) / (1 - gadgetBias (ipGadget K)) ≤
      ((17 / 16 : ℝ) * ε₀) / (63 / 64 : ℝ) :=
    div_le_div_of_nonneg_left (by linarith only [hε0_pos]) (by norm_num) hdenom
  have h3 : ((17 / 16 : ℝ) * ε₀) / (63 / 64 : ℝ) = (68 / 63 : ℝ) * ε₀ := by ring
  linarith only [h1, h2, h3]

lemma decide_eq_true_any {p : Prop} {inst : Decidable p} : @decide p inst = true ↔ p :=
  @decide_eq_true_iff p inst

/-- Unified core trade-off for any block-constraint family `Φ` with a `D_AD`-extendable Atserias–Dalmau
    family of width `w0 ≥ 1`. Instantiated below for both `liftedCNFAxioms F` and
    `tseitinParityAxiomSet G eEquiv σ` (`w0 = 3`). -/
theorem ltf_frege_core {N w0 D_AD K Q : ℕ} (hK : 1 ≤ K) (hQ : 2 ≤ Q) (hw0 : 1 ≤ w0)
    {Φ : Set (SemanticBlockAxiom N)} (hAD : HasBlockAxiomADFamily Φ w0 D_AD)
    (pf : TwoClassFregeSpaceRefutation
      (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
      Φ (GlobalLTFClass N K) (GlobalModLinClass N K Q)) :
    let S_LTF := pf.peakGateSpace₁
    let S_lin := pf.peakGateSpace₂
    let T_dl := pf.downloadCount
    let B_LTF : ℕ := if S_LTF = 0 then 0 else
      S_LTF * bGT (K + 1) (1 / (8 * (w0 : ℝ) * (S_LTF : ℝ) * (T_dl : ℝ)))
    D_AD < pf.peakAxSpace * w0 ∨
    (K : ℝ) < 2 * (B_LTF : ℝ) + 2 * (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) +
      2 * Real.logb 2 (8 * (w0 : ℝ) * (T_dl : ℝ)) := by
  intro S_LTF S_lin T_dl B_LTF
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hax, hK_ge⟩
  have hpos := refutation_downloadCount_and_peakAxSpace_pos (transportIPRefutation pf)
  rw [transportIPRefutation_downloadCount pf] at hpos
  have hTdl_ge1 : 1 ≤ T_dl := hpos.1
  have hw0_pos : (0 : ℝ) < (w0 : ℝ) := Nat.cast_pos.mpr hw0
  have hTdl_pos : (0 : ℝ) < (T_dl : ℝ) := Nat.cast_pos.mpr hTdl_ge1
  have hw0_ge1 : (1 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hw0
  have hTdl_ge1R : (1 : ℝ) ≤ (T_dl : ℝ) := by exact_mod_cast hTdl_ge1
  set ε₀ : ℝ := 1 / (4 * (w0 : ℝ) * (T_dl : ℝ))
  have hε0_pos : 0 < ε₀ := div_pos one_pos (mul_pos (mul_pos (by norm_num) hw0_pos) hTdl_pos)
  have hε0_le_quarter : ε₀ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ 4 * (w0 : ℝ) * (T_dl : ℝ) := by nlinarith only [hw0_ge1, hTdl_ge1R]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have hε0_lt1 : ε₀ < 1 := by linarith only [hε0_le_quarter]
  set B : ℕ := B_LTF + S_lin * Nat.clog 2 Q
  have hB_cast : (B : ℝ) = (B_LTF : ℝ) + (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) := by
    dsimp only [B]; push_cast; rfl
  have h2_div_ε₀ : 2 / ε₀ = 8 * (w0 : ℝ) * (T_dl : ℝ) := by
    dsimp only [ε₀]
    field_simp [ne_of_gt hw0_pos, ne_of_gt hTdl_pos]
    ring
  have hK_ge' : 2 * (B : ℝ) + 2 * Real.logb 2 (2 / ε₀) ≤ (K : ℝ) := by
    rw [hB_cast, h2_div_ε₀]
    linarith only [hK_ge]
  have hpow_BK : (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) ≤ ε₀ / 2 := by
    have hlog_eq : -Real.logb 2 (2 / ε₀) = Real.logb 2 (ε₀ / 2) := by
      have hinv : (2 / ε₀)⁻¹ = ε₀ / 2 := by field_simp [ne_of_gt hε0_pos]
      rw [← Real.logb_inv, hinv]
    have hexp_le : (B : ℝ) - (K : ℝ) / 2 ≤ Real.logb 2 (ε₀ / 2) := by
      linarith only [hK_ge', hlog_eq]
    calc (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2)
        ≤ (2 : ℝ) ^ (Real.logb 2 (ε₀ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ε₀ / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith only [hε0_pos])
  have hB_eq : (if pf.peakGateSpace₁ = 0 then 0 else
      pf.peakGateSpace₁ * bGT (K + 1) (ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)))) +
      pf.peakGateSpace₂ * Nat.clog 2 Q = B := by
    change (if S_LTF = 0 then 0 else S_LTF * bGT (K + 1) (ε₀ / (2 * (S_LTF : ℝ)))) +
        S_lin * Nat.clog 2 Q = B_LTF + S_lin * Nat.clog 2 Q
    congr 1
    dsimp only [B_LTF]
    by_cases hS0 : S_LTF = 0
    · simp [hS0]
    · simp only [hS0, ↓reduceIte]
      congr 2
      dsimp only [ε₀]
      have hSpos : (S_LTF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0
      field_simp [ne_of_gt hw0_pos, ne_of_gt hTdl_pos, hSpos]
      ring
  have hB_ge : (if pf.peakGateSpace₁ = 0 then 0 else
      pf.peakGateSpace₁ * bGT (K + 1) (ε₀ / (2 * (pf.peakGateSpace₁ : ℝ)))) +
      pf.peakGateSpace₂ * Nat.clog 2 Q ≤ B := le_of_eq hB_eq
  have hη_le : gadgetBias (ipGadget K) ≤ ε₀ / 16 := by
    have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hlog_eq : -(2 * Real.logb 2 (2 / ε₀)) = Real.logb 2 ((ε₀ / 2) ^ 2) := by
      have hinv : (2 / ε₀)⁻¹ = ε₀ / 2 := by field_simp [ne_of_gt hε0_pos]
      rw [Real.logb_pow, Nat.cast_ofNat, ← hinv, Real.logb_inv]
      ring
    have hexp_le : -(K : ℝ) ≤ Real.logb 2 ((ε₀ / 2) ^ 2) := by
      linarith only [hK_ge', hB_nonneg, hlog_eq]
    have hsq_le : (ε₀ / 2) ^ 2 ≤ ε₀ / 16 := by
      nlinarith only [hε0_pos, hε0_le_quarter]
    rw [gadgetBias_ipGadget K]
    calc (2 : ℝ) ^ (-(K : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 ((ε₀ / 2) ^ 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (ε₀ / 2) ^ 2 := Real.rpow_logb (by norm_num) (by norm_num) (by nlinarith only [hε0_pos])
      _ ≤ ε₀ / 16 := hsq_le
  have hη_abs_lt1 : |gadgetBias (ipGadget K)| < 1 := by
    have hη_nonneg : 0 ≤ gadgetBias (ipGadget K) := by rw [gadgetBias_ipGadget K]; positivity
    rw [abs_of_nonneg hη_nonneg]
    linarith only [hη_le, hε0_le_quarter]
  have hΔ_nonneg : (0 : ℝ) ≤ (68 / 63 : ℝ) * ε₀ := by linarith only [hε0_pos]
  have hax' : (transportIPRefutation pf).peakAxSpace * w0 ≤ D_AD := by
    rw [transportIPRefutation_peakAxSpace pf]; exact hax
  have hlb := ad_density_lower_bound (ipGadget K) (ip_surjective hK) hAD
    (transportIPRefutation pf) hax' hΔ_nonneg (fun t α i₀ hi₀ b => by
      intro S_t
      have hS_eq : ∀ z, S_t z = true ↔
          ∀ D₀ ∈ pf.derMem t, D₀ (blockToGlobalIPEquiv N K z) = true := by
        intro z
        dsimp only [S_t]
        rw [decide_eq_true_any]
        constructor
        · intro h D₀ hD₀
          exact h (fun z' => D₀ (blockToGlobalIPEquiv N K z'))
            (mem_transportFregeRefutation_derMem_of_mem (blockToGlobalIPEquiv N K)
              (twoClassToSingle pf) t hD₀)
        · intro h D hD
          rcases mem_transportIPRefutation_derMem pf t hD with ⟨D₀, hD₀, rfl⟩
          exact h D₀ hD₀
      have hcorr_le : |condCorr (ipGadget K) α S_t i₀| ≤ ε₀ :=
        abs_condCorr_le_of_fiber_bound (ipGadget K) (ip_surjective hK) α hi₀ S_t fun y₀ _ =>
          ltf_fiber_discrepancy_le hK hQ pf t y₀ i₀ S_t hS_eq hε0_pos hε0_lt1 hB_ge hpow_BK
      exact (condProb_update_sub_le (ipGadget K) (ip_surjective hK) α hi₀ S_t b hη_abs_lt1).trans
        (ltf_bayes_step_bound hε0_pos hε0_le_quarter hcorr_le hη_le))
  rw [transportIPRefutation_downloadCount pf] at hlb
  have hval : (2 * (w0 : ℝ) * (T_dl : ℝ)) * ((68 / 63 : ℝ) * ε₀) = 34 / 63 := by
    dsimp only [ε₀]
    field_simp [ne_of_gt hw0_pos, ne_of_gt hTdl_pos]
    ring
  change (1 : ℝ) ≤ (2 * (w0 : ℝ) * (T_dl : ℝ)) * ((68 / 63 : ℝ) * ε₀) at hlb
  linarith only [hlb, hval]

/-! ### 4. Proof of Theorem 1.2(b) -/

/-- **Theorem 1.2(b) (Unbounded-real-weight halfspaces plus mixed-modulus congruences):**
    For every `K ≥ 1` and `Q ≥ 2`:
    (1) Every full-erasure non-monotone semantic Frege refutation of `F ∘ IP_K` over
        `LTF_{W=∞} ∪ ⋃_{q ≤ Q} lin_{ℤ_q}` satisfies either `s_ax w_0 > D_AD` or
        `2 B_LTF + 2 S_lin ⌈log_2 Q⌉ + 2 log_2(8 w_0 T_dl) > K`.
    (2) On any connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ IP_K` (`N = |E| ≥ 6`),
        the exact same closed-form trade-off holds with `w_0 = 3` and
        `D_AD = ⌈2 η N / 9⌉ - 1`, whereas syntactic `PC / 𝔽_2` refutes the lifted
        vertex-parity polynomials in degree `≤ 2` and line space `≤ 3`. -/
theorem thm_1_2_b_ltf_frege_proved (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q) :
    (∀ (N w0 D_AD : ℕ), 1 ≤ w0 → w0 ≤ D_AD →
      ∀ (F : CNF N), IsW0CNF w0 F → IsUnsatCNF F → HasAtseriasDalmauFamily F D_AD →
      ∀ pf : TwoClassFregeSpaceRefutation
          (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
          (liftedCNFAxioms F) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
        let S_LTF := pf.peakGateSpace₁
        let S_lin := pf.peakGateSpace₂
        let T_dl := pf.downloadCount
        let B_LTF : ℕ := if S_LTF = 0 then 0 else
          S_LTF * bGT (K + 1) (1 / (8 * (w0 : ℝ) * (S_LTF : ℝ) * (T_dl : ℝ)))
        D_AD < pf.peakAxSpace * w0 ∨
        (K : ℝ) < 2 * (B_LTF : ℝ) + 2 * (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) +
          2 * Real.logb 2 (8 * (w0 : ℝ) * (T_dl : ℝ))) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      ∀ (η : ℝ), IsEdgeExpander G η →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (N : ℕ), 6 ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
        let D_AD := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
        (∀ pf : TwoClassFregeSpaceRefutation
            (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
          let S_LTF := pf.peakGateSpace₁
          let S_lin := pf.peakGateSpace₂
          let T_dl := pf.downloadCount
          let B_LTF : ℕ := if S_LTF = 0 then 0 else
            S_LTF * bGT (K + 1) (1 / (24 * (S_LTF : ℝ) * (T_dl : ℝ)))
          D_AD < pf.peakAxSpace * 3 ∨
          (K : ℝ) < 2 * (B_LTF : ℝ) + 2 * (S_lin : ℝ) * (Nat.clog 2 Q : ℝ) +
            2 * Real.logb 2 (24 * (T_dl : ℝ))) ∧
        (∃ pf_pc : PCMod2SpaceRefutation (Set.range (tseitinGIPPoly G σ 2 K)),
          pf_pc.deg ≤ 2 ∧ pf_pc.lineSpace ≤ 3)) := by
  constructor
  · intro N w0 D_AD hw0 _ F hF _ hAD pf
    exact ltf_frege_core hK hQ hw0 (hasBlockAxiomADFamily_of_cnf hF hAD) pf
  · intro V _ G hconn hreg η hexp σ hσ N hN eEquiv
    refine ⟨?_, ?_⟩
    · intro pf
      have hAD := hasBlockAxiomADFamily_tseitin G hconn hreg hexp σ hN eEquiv
      have hcore := ltf_frege_core hK hQ (by norm_num : 1 ≤ 3) hAD pf
      have h24a : ∀ (S T : ℝ), 8 * ((3 : ℕ) : ℝ) * S * T = 24 * S * T := by
        intro S T; push_cast; ring
      have h24b : ∀ (T : ℝ), 8 * ((3 : ℕ) : ℝ) * T = 24 * T := by
        intro T; push_cast; ring
      simpa only [h24a, h24b] using hcore
    · obtain ⟨pf_pc, hdeg, hspace, _⟩ := tseitinGIPPoly_pc_refutation G hreg σ hσ eEquiv 2 K
      exact ⟨pf_pc, hdeg, hspace⟩

end ProofComplexity.Proofs.FregeSpace
