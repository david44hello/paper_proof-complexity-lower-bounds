/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.FregeSpace
public import ProofComplexity.Proofs.FregeSpace.AdDensity
public import ProofComplexity.Proofs.FregeSpace.CylinderNorm
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Theorem 1.2(a): Non-Abelian Finite & Infinite Virtually-Abelian Group-Product Frege Bounds

Complete, unconditional proof (zero cited hypotheses) of `thm_1_2_a_group_frege_proved`:
1. Full-erasure non-monotone semantic Frege space–download trade-off over `𝒢_D` on `F ∘ GIP_{d+1, K}`.
2. Arbitrary-size mixed-group decision-DAG depth lower bound `d_grp ≥ K / (4^d ln(2(Λ + 1)))`
   (both for `liftedCNFAxioms F` and bundled `tseitinParityAxiomSet G eEquiv σ`).
3. Connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ GIP_{d+1, K}` separation against
   degree-`(d+1)`, line-space-`3`, `O_d(N^3)`-monomial-occurrence syntactic `PC / 𝔽_2`.
-/

open scoped Classical BigOperators

namespace ProofComplexity.Proofs.FregeSpace

open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

universe u

/-! ### 1. Basic Gadget Surjectivity, Bias, and Global-to-Single-Block Restriction -/

lemma gip_surjective_succ {d K : ℕ} (hK : 1 ≤ K) :
    ∀ b : Bool, ∃ z : GIPInput (d + 1) K, gip z = b := by
  intro b
  cases b
  · refine ⟨fun _ _ => false, ?_⟩
    unfold gip
    have hempty : (Finset.univ.filter fun j : Fin K => ∀ _a : Fin (d + 1), false = true) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact Bool.false_ne_true (h 0)
    simp [hempty]
  · refine ⟨fun _ j => decide (j.1 = 0), ?_⟩
    unfold gip
    have hsing : (Finset.univ.filter fun j : Fin K => ∀ _a : Fin (d + 1), decide (j.1 = 0) = true) =
        {⟨0, hK⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        decide_eq_true_eq]
      exact ⟨fun h => Fin.ext (h 0), fun h _ => congrArg Fin.val h⟩
    rw [hsing]
    simp

lemma gadgetBias_gip (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) :
    gadgetBias (gip (r0 := d + 1) (K := K)) = (1 - (2 : ℝ)⁻¹ ^ d) ^ K := by
  have hC := (lem_3_1_1_cylinder_gip_proved d K hd hK).2.2.1
  have hcast : ((gadgetBias (gip (r0 := d + 1) (K := K)) : ℝ) : ℂ) =
      unifExpGIP (fun y : GIPInput (d + 1) K => bitSignC (gip y)) := by
    unfold gadgetBias unifExpGIP
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    cases gip y <;> simp [bitSign, bitSignC]
  rw [hC] at hcast
  exact_mod_cast hcast

lemma lambdaParam_ge_one {d D τ : ℕ} (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
    (1 : ℝ) ≤ lambdaParam D τ (d + 1) := by
  unfold lambdaParam
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hmin : (1 : ℝ) ≤ min (τ : ℝ) (Real.sqrt ((D : ℝ) * (τ : ℝ))) := by
    refine le_min hτ1 ?_
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hpow : (1 : ℝ) ≤ (D : ℝ) ^ d := one_le_pow₀ hD1
  simpa using mul_le_mul hmin hpow (by norm_num) (by linarith)

/-- Restricting a global `GlobalGrpClassD` gate to a single block `i₀` (fixing all `i ≠ i₀`
    to `y₀ i`) produces a single-block gate in `InSingleBlockGrpClassD`. -/
lemma restrict_globalGrpClassD {N r0 K D τ : ℕ}
    {P : GlobalGIPInput N r0 K → Bool}
    (hP : P ∈ GlobalGrpClassD.{u} N r0 K D τ)
    (y₀ : GlobalGIPInput N r0 K) (i₀ : Fin N) :
    InSingleBlockGrpClassD.{u} r0 K D τ (fun z : GIPInput r0 K => P (Function.update y₀ i₀ z)) := by
  have hrestrict_gate : ∀ (G : Type u) [Group G],
      IsGlobalGrpProdGate G τ P →
      IsSingleBlockGrpProdGate G τ (fun z => P (Function.update y₀ i₀ z)) := by
    intro G _ ⟨g, S, hS, hPeq⟩
    let g' : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G :=
      fun a z_omit =>
        g a (fun i => if i = i₀ then z_omit else fun b => y₀ i b.1)
    refine ⟨g', S, hS, fun z => ?_⟩
    dsimp only
    rw [hPeq (Function.update y₀ i₀ z)]
    congr 3
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_ofFn, g']
      congr 1
      funext i b
      by_cases hi : i = i₀
      · subst hi; simp [omitGlobalPlayer, omitPlayer]
      · simp [hi, omitGlobalPlayer, Function.update_of_ne hi]
  rcases hP with ⟨G, hGrp, hFin, hmax, hgate⟩ | ⟨G, hGrp, hva, hgate⟩
  · exact Or.inl ⟨G, hGrp, hFin, hmax, hrestrict_gate G hgate⟩
  · exact Or.inr ⟨G, hGrp, hva, hrestrict_gate G hgate⟩

/-! ### 2. Shared Frege Space–Download Trade-Off Over `𝒢_D` -/

lemma group_frege_space_tradeoff {d D τ N w0 D_AD K : ℕ}
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hτ : 1 ≤ τ) (hw0 : 1 ≤ w0) (hK : 2 ^ d ≤ K)
    {Φ : Set (SemanticBlockAxiom N)}
    (hAD : HasBlockAxiomADFamily Φ w0 D_AD)
    (pf : FregeSpaceRefutation (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
      Φ (GlobalGrpClassD.{u} N (d + 1) K D τ)) :
    let Λ := lambdaParam D τ (d + 1)
    D_AD < pf.peakAxSpace * w0 ∨
    (1 : ℝ) ≤ 12 * (w0 : ℝ) * (pf.downloadCount : ℝ) *
      (2 * Λ + 1) ^ pf.peakGateSpace *
      (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by
  set Λ := lambdaParam D τ (d + 1)
  by_cases hax : D_AD < pf.peakAxSpace * w0
  · exact Or.inl hax
  · right
    push Not at hax
    have hK1 : 1 ≤ K := le_trans Nat.one_le_two_pow hK
    have hΛ1 : 1 ≤ Λ := lambdaParam_ge_one hD hτ
    have hbase_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by
      have h1 : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      linarith [show (2 : ℝ)⁻¹ ^ 1 = (1 : ℝ) / 2 by norm_num]
    have hbase_le_one : 1 - (2 : ℝ)⁻¹ ^ d ≤ 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d := by positivity
      linarith
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    set ε₀ : ℝ := (2 * Λ + 1) ^ pf.peakGateSpace *
      (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d)
    have hε₀_nonneg : 0 ≤ ε₀ := by positivity
    -- Bound the bias `η = (1 - 2^{-d})^K`: `0 ≤ η < 1/2` and `η ≤ ε₀`!
    set η : ℝ := gadgetBias (gip (r0 := d + 1) (K := K))
    have hη_eq : η = (1 - (2 : ℝ)⁻¹ ^ d) ^ K := gadgetBias_gip d K hd hK1
    have hη_nonneg : 0 ≤ η := by rw [hη_eq]; positivity
    have hη_lt_half : η < 1 / 2 := by
      rw [hη_eq]
      have h1e : 1 - (2 : ℝ)⁻¹ ^ d ≤ Real.exp (-((2 : ℝ)⁻¹ ^ d)) := by
        linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ d))]
      have hpow : (1 - (2 : ℝ)⁻¹ ^ d) ^ K ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ d))) ^ K :=
        pow_le_pow_left₀ hbase_pos.le h1e K
      rw [← Real.exp_nat_mul] at hpow
      have hexp_le : (K : ℝ) * -((2 : ℝ)⁻¹ ^ d) ≤ -1 := by
        have hK_r : (2 : ℝ) ^ d ≤ (K : ℝ) := by exact_mod_cast hK
        rw [inv_pow]
        have hmul : (K : ℝ) * ((2 : ℝ) ^ d)⁻¹ ≥ 1 := by
          rw [ge_iff_le, le_mul_inv_iff₀ h2d_pos, one_mul]; exact hK_r
        linarith
      have h2 : Real.exp ((K : ℝ) * -((2 : ℝ)⁻¹ ^ d)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr hexp_le
      have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_strictAnti₀ (by norm_num) he_gt
      linarith
    have hη_le_ε₀ : η ≤ ε₀ := by
      rw [hη_eq]
      have hexp_ge : (K : ℝ) / (2 : ℝ) ^ d ≤ (K : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ d)
        exact div_le_self (Nat.cast_nonneg K) h1
      have hrpow : (1 - (2 : ℝ)⁻¹ ^ d) ^ K ≤ (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one hexp_ge
      have hfac_ge : (1 : ℝ) ≤ (2 * Λ + 1) ^ pf.peakGateSpace :=
        one_le_pow₀ (by linarith)
      calc (1 - (2 : ℝ)⁻¹ ^ d) ^ K
          = 1 * (1 - (2 : ℝ)⁻¹ ^ d) ^ K := (one_mul _).symm
        _ ≤ (2 * Λ + 1) ^ pf.peakGateSpace * (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) :=
            mul_le_mul hfac_ge hrpow (by positivity) (by positivity)
    -- Apply `ad_density_lower_bound` with `Δ_step = 6 * ε₀`!
    have hcond : ∀ (t : Fin (pf.T + 1)) (α : PartialAssign N) (i : Fin N),
        i ∉ partialDom α → ∀ b : Bool,
        let S_t : GlobalGIPInput N (d + 1) K → Bool := fun y => decide (∀ D ∈ pf.derMem t, D y = true)
        |condProb (gip (r0 := d + 1) (K := K)) (Function.update α i (some b)) S_t -
         condProb (gip (r0 := d + 1) (K := K)) α S_t| ≤ 6 * ε₀ := by
      intro t α i₀ hi₀ b S_t
      -- Fiber correlation bound via `lem_3_1_4_boolean_comb_proved` + `lem_3_1_1_cylinder_gip_proved`
      have hcorr : |condCorr (gip (r0 := d + 1) (K := K)) α S_t i₀| ≤ ε₀ := by
        refine abs_condCorr_le_of_fiber_bound (gip (r0 := d + 1) (K := K))
          (gip_surjective_succ hK1) α hi₀ S_t fun y₀ _ => ?_
        let restGates : Finset (GIPInput (d + 1) K → Bool) :=
          (pf.gatePool t).image fun P z => P (Function.update y₀ i₀ z)
        have hrest_mem : ∀ g ∈ restGates, InSingleBlockGrpClassD.{u} (d + 1) K D τ g := by
          intro g hg
          rcases Finset.mem_image.mp hg with ⟨P, hP, rfl⟩
          exact restrict_globalGrpClassD (pf.hgates_mem t P hP) y₀ i₀
        let E : GIPInput (d + 1) K → Bool := fun z => S_t (Function.update y₀ i₀ z)
        have hE_fac : FactorsThrough restGates E := by
          intro z₁ z₂ hagree
          simp only [E, S_t, decide_eq_decide]
          refine forall₂_congr fun D hD => ?_
          have hEq := pf.hder_factors t D hD (Function.update y₀ i₀ z₁) (Function.update y₀ i₀ z₂)
            (fun P hP => hagree (fun z => P (Function.update y₀ i₀ z)) (Finset.mem_image_of_mem _ hP))
          rw [hEq]
        have hnu_le : nuC (fun z => if E z then (1 : ℂ) else 0) ≤ (2 * Λ + 1) ^ restGates.card :=
          (lem_3_1_4_boolean_comb_proved (d + 1) K D τ (by omega) hK1 hD hτ).1 restGates hrest_mem E hE_fac
        have hcard_le : restGates.card ≤ pf.peakGateSpace :=
          Finset.card_image_le.trans
            (Finset.le_sup (f := fun s => (pf.gatePool s).card) (Finset.mem_univ t))
        have hnu_peak : nuC (fun z => if E z then (1 : ℂ) else 0) ≤ (2 * Λ + 1) ^ pf.peakGateSpace :=
          hnu_le.trans (pow_le_pow_right₀ (by linarith) hcard_le)
        have hbns := ((lem_3_1_1_cylinder_gip_proved d K hd hK1).2.2.2
          (fun z => if E z then (1 : ℂ) else 0)).1
        have hcast_eq :
            ((((Fintype.card (GIPInput (d + 1) K) : ℝ)⁻¹) *
              ∑ z : GIPInput (d + 1) K, (if E z then (1 : ℝ) else 0) * bitSign (gip z) : ℝ) : ℂ) =
            unifExpGIP (fun z : GIPInput (d + 1) K => (if E z then (1 : ℂ) else 0) * bitSignC (gip z)) := by
          unfold unifExpGIP
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          cases E z <;> cases gip z <;> simp [bitSign, bitSignC]
        have habs_eq :
            |((Fintype.card (GIPInput (d + 1) K) : ℝ)⁻¹) *
              ∑ z : GIPInput (d + 1) K, (if E z then (1 : ℝ) else 0) * bitSign (gip z)| =
            ‖unifExpGIP (fun z : GIPInput (d + 1) K => (if E z then (1 : ℂ) else 0) * bitSignC (gip z))‖ := by
          rw [← hcast_eq, Complex.norm_real, Real.norm_eq_abs]
        rw [habs_eq]
        exact hbns.trans (mul_le_mul_of_nonneg_right hnu_peak (Real.rpow_nonneg hbase_pos.le _))
      have hη_abs : |η| < 1 := by rw [abs_of_nonneg hη_nonneg]; linarith
      have hbayes := condProb_update_sub_le (gip (r0 := d + 1) (K := K))
        (gip_surjective_succ hK1) α hi₀ S_t b hη_abs
      refine hbayes.trans ?_
      rw [abs_of_nonneg hη_nonneg]
      have hdenom : (1 : ℝ) / 2 < 1 - η := by linarith
      calc (|condCorr (gip (r0 := d + 1) (K := K)) α S_t i₀| + η) / (1 - η)
          ≤ (ε₀ + ε₀) / (1 - η) := by gcongr
        _ ≤ (ε₀ + ε₀) / (1 / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hdenom.le
        _ = 4 * ε₀ := by ring
        _ ≤ 6 * ε₀ := by linarith
    have h6ε₀ : 0 ≤ 6 * ε₀ := by linarith
    have had := ad_density_lower_bound (Block := GIPInput (d + 1) K)
      (gip (r0 := d + 1) (K := K)) (gip_surjective_succ hK1)
      hAD pf hax (Δ_step := 6 * ε₀) h6ε₀ (fun t α i hi b => by
        have hc := hcond t α i hi b
        dsimp only at hc ⊢
        convert hc using 3 <;> (congr 1; funext y; simp [decide_eq_decide]))
    calc (1 : ℝ) ≤ (2 * (w0 : ℝ) * (pf.downloadCount : ℝ)) * (6 * ε₀) := had
      _ = 12 * (w0 : ℝ) * (pf.downloadCount : ℝ) *
            (2 * Λ + 1) ^ pf.peakGateSpace *
            (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := by ring

/-! ### 3. Shared Arbitrary-Size Decision-DAG Depth Lower Bound -/

/-- Follow the heavier branch from any node `v` of a `DecisionDAGRefutation` to a leaf,
    accumulating at most `dag.rank v` gates while losing at most a factor `2^{dag.rank v}` in mass. -/
lemma decision_dag_heavy_leaf {N : ℕ} {Input : Type*} [Fintype Input]
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞 : Set (Input → Bool)} {depth : ℕ}
    (dag : DecisionDAGRefutation.{u} lift Φ 𝒞 depth) :
    ∀ (r : ℕ) (v : dag.Node),
      dag.rank v ≤ r →
      ∀ (cells : List ((Input → Bool) × Bool)),
        (∀ p ∈ cells, p.1 ∈ 𝒞) →
        (∀ y : Input, (∀ p ∈ cells, p.1 y = p.2) →
          ∃ path : List dag.Node,
            path.head? = some dag.root ∧ path.getLast? = some v ∧
            ∀ idx (h : idx + 1 < path.length),
              ∃ g c0 c1, dag.kind (path[idx]) = Sum.inr (g, c0, c1) ∧
                path[idx + 1] = if g y then c1 else c0) →
        ∃ (A : SemanticBlockAxiom N) (cells' : List ((Input → Bool) × Bool)),
          A ∈ Φ ∧
          (∀ p ∈ cells', p.1 ∈ 𝒞) ∧
          cells'.length ≤ cells.length + r ∧
          (∀ y : Input, (∀ p ∈ cells', p.1 y = p.2) → A.evalLifted lift y = false) ∧
          ((Finset.univ.filter fun y : Input => ∀ p ∈ cells, p.1 y = p.2).card : ℝ) ≤
            (2 : ℝ) ^ r *
            ((Finset.univ.filter fun y : Input => ∀ p ∈ cells', p.1 y = p.2).card : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro v hrank cells hcells hreach
    cases hkv : dag.kind v with
    | inl A =>
      refine ⟨A, cells, dag.hleaf_mem v A hkv, hcells, by omega, ?_, by simp⟩
      intro y hy
      exact dag.hsound y v (hreach y hy) A hkv
    | inr data =>
      rcases data with ⟨g, c0, c1⟩
      have hq := dag.hquery_mem v g c0 c1 hkv
      omega
  | succ r ih =>
    intro v hrank cells hcells hreach
    cases hkv : dag.kind v with
    | inl A =>
      refine ⟨A, cells, dag.hleaf_mem v A hkv, hcells, by omega, ?_, ?_⟩
      · intro y hy; exact dag.hsound y v (hreach y hy) A hkv
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
        nlinarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun y : Input => ∀ p ∈ cells, p.1 y = p.2).card]
    | inr data =>
      rcases data with ⟨g, c0, c1⟩
      rcases dag.hquery_mem v g c0 c1 hkv with ⟨hgC, hrc0, hrc1⟩
      let S := Finset.univ.filter fun y : Input => ∀ p ∈ cells, p.1 y = p.2
      let S0 := Finset.univ.filter fun y : Input => ∀ p ∈ (g, false) :: cells, p.1 y = p.2
      let S1 := Finset.univ.filter fun y : Input => ∀ p ∈ (g, true) :: cells, p.1 y = p.2
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun y _ h0 h1 => by
        have hf : g y = false := h0 (g, false) List.mem_cons_self
        have ht : g y = true := h1 (g, true) List.mem_cons_self
        rw [hf] at ht; cases ht
      have hunion : S0 ∪ S1 = S := by
        ext y
        simp only [Finset.mem_union, S0, S1, S, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_cons, forall_eq_or_imp]
        cases hgy : g y <;> simp [hgy]
      have hsum_card : S0.card + S1.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      -- Helper to extend reachability path by one step along `g y = b`
      have hreach_child : ∀ (b : Bool),
          ∀ y : Input, (∀ p ∈ (g, b) :: cells, p.1 y = p.2) →
            ∃ path : List dag.Node,
              path.head? = some dag.root ∧ path.getLast? = some (if b then c1 else c0) ∧
              ∀ idx (h : idx + 1 < path.length),
                ∃ g' c0' c1', dag.kind (path[idx]) = Sum.inr (g', c0', c1') ∧
                  path[idx + 1] = if g' y then c1' else c0' := by
        intro b y hy
        have hgb : g y = b := hy (g, b) List.mem_cons_self
        have hy_old : ∀ p ∈ cells, p.1 y = p.2 := fun p hp => hy p (List.mem_cons_of_mem _ hp)
        rcases hreach y hy_old with ⟨path, hhead, hlast, hsteps⟩
        have hne : path ≠ [] := fun h => by simp [h] at hhead
        let nextNode := if b then c1 else c0
        refine ⟨path ++ [nextNode], ?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
        · simp [nextNode]
        · intro idx hidx
          rw [List.length_append, List.length_singleton] at hidx
          by_cases hlt : idx + 1 < path.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hsteps idx hlt
          · have hidx_eq : idx = path.length - 1 := by omega
            have hlast_val : path[idx]'(by omega) = v := by
              have hgl := List.getLast?_eq_some_getLast hne
              rw [hlast] at hgl
              have hgv : path.getLast hne = v := Option.some.inj hgl.symm
              rw [← hgv, List.getLast_eq_getElem]
              congr 1
            rw [List.getElem_append_left (by omega), hlast_val,
              List.getElem_append_right (by omega)]
            refine ⟨g, c0, c1, hkv, ?_⟩
            have hsub0 : idx + 1 - path.length = 0 := by omega
            simp [hsub0, nextNode, hgb]
      -- Pick the heavier branch!
      by_cases h0ge : S1.card ≤ S0.card
      · have hS_le : (S.card : ℝ) ≤ 2 * (S0.card : ℝ) := by exact_mod_cast (by omega : S.card ≤ 2 * S0.card)
        have hcells0 : ∀ p ∈ (g, false) :: cells, p.1 ∈ 𝒞 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hgC
          · exact hcells p hp'
        rcases ih c0 (by omega) ((g, false) :: cells) hcells0 (hreach_child false)
          with ⟨A, cells', hA, hcells', hlen, hfals, hmass⟩
        refine ⟨A, cells', hA, hcells', by simp at hlen; omega, hfals, ?_⟩
        calc (S.card : ℝ) ≤ 2 * (S0.card : ℝ) := hS_le
          _ ≤ 2 * ((2 : ℝ) ^ r * ((Finset.univ.filter fun y => ∀ p ∈ cells', p.1 y = p.2).card : ℝ)) := by
              gcongr
          _ = (2 : ℝ) ^ (r + 1) * ((Finset.univ.filter fun y => ∀ p ∈ cells', p.1 y = p.2).card : ℝ) := by
              rw [pow_succ']; ring
      · have hS_le : (S.card : ℝ) ≤ 2 * (S1.card : ℝ) := by exact_mod_cast (by omega : S.card ≤ 2 * S1.card)
        have hcells1 : ∀ p ∈ (g, true) :: cells, p.1 ∈ 𝒞 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hgC
          · exact hcells p hp'
        rcases ih c1 (by omega) ((g, true) :: cells) hcells1 (hreach_child true)
          with ⟨A, cells', hA, hcells', hlen, hfals, hmass⟩
        refine ⟨A, cells', hA, hcells', by simp at hlen; omega, hfals, ?_⟩
        calc (S.card : ℝ) ≤ 2 * (S1.card : ℝ) := hS_le
          _ ≤ 2 * ((2 : ℝ) ^ r * ((Finset.univ.filter fun y => ∀ p ∈ cells', p.1 y = p.2).card : ℝ)) := by
              gcongr
          _ = (2 : ℝ) ^ (r + 1) * ((Finset.univ.filter fun y => ∀ p ∈ cells', p.1 y = p.2).card : ℝ) := by
              rw [pow_succ']; ring

/-- General decision-DAG depth lower bound over `GlobalGrpClassD` whenever every input constraint `A ∈ Φ`
    has a distinguished block `i₀` whose value `gip(y i₀)` is uniquely determined by `y_{-i₀}`
    whenever `A` is falsified! Works uniformly for BOTH `liftedCNFAxioms F` and `tseitinParityAxiomSet`. -/
lemma group_decision_dag_depth_bound {d D τ N K depth : ℕ}
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hτ : 1 ≤ τ) (hK : 1 ≤ K)
    {Φ : Set (SemanticBlockAxiom N)}
    (hdet : ∀ A ∈ Φ, ∃ i₀ : Fin N, ∀ (y₀ : GlobalGIPInput N (d + 1) K) (z₁ z₂ : GIPInput (d + 1) K),
      A.evalLifted (fun y i => gip (y i)) (Function.update y₀ i₀ z₁) = false →
      A.evalLifted (fun y i => gip (y i)) (Function.update y₀ i₀ z₂) = false →
      gip z₁ = gip z₂)
    (dag : DecisionDAGRefutation.{u} (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
      Φ (GlobalGrpClassD.{u} N (d + 1) K D τ) depth) :
    let Λ := lambdaParam D τ (d + 1)
    (K : ℝ) / ((4 : ℝ) ^ d * Real.log (2 * (Λ + 1))) ≤ (depth : ℝ) := by
  set Λ := lambdaParam D τ (d + 1)
  have hΛ1 : 1 ≤ Λ := lambdaParam_ge_one hD hτ
  have hreach_root : ∀ y : GlobalGIPInput N (d + 1) K,
      (∀ p ∈ ([] : List ((GlobalGIPInput N (d + 1) K → Bool) × Bool)), p.1 y = p.2) →
      ∃ path : List dag.Node,
        path.head? = some dag.root ∧ path.getLast? = some dag.root ∧
        ∀ idx (h : idx + 1 < path.length),
          ∃ g c0 c1, dag.kind (path[idx]) = Sum.inr (g, c0, c1) ∧
            path[idx + 1] = if g y then c1 else c0 :=
    fun _ _ => ⟨[dag.root], rfl, rfl, fun idx h => by simp at h⟩
  rcases decision_dag_heavy_leaf dag depth dag.root dag.hroot [] (by simp) hreach_root
    with ⟨A, cells, hA, hcells_mem, hlen, hfals, hmass⟩
  simp only [List.length_nil, zero_add] at hlen
  simp only [List.not_mem_nil, false_implies, implies_true, Finset.filter_true, Finset.card_univ] at hmass
  rcases hdet A hA with ⟨i₀, hi₀⟩
  -- Average over `y_{-i₀}` using `splitEquiv`
  let splitE : GlobalGIPInput N (d + 1) K ≃
      GIPInput (d + 1) K × ({ i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K) :=
    { toFun := fun y => (y i₀, fun i => y i.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun y => by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨z, r⟩ => Prod.ext (by simp) (by funext i; simp [i.2]) }
  let mkY : GIPInput (d + 1) K → ({ i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K) →
      GlobalGIPInput N (d + 1) K := fun z r => splitE.symm (z, r)
  have hcell_count :
      ((Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card : ℝ) ≤
      (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) * ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) := by
    -- On each fiber `r`, `gip z` is constant on the cell `cells`, so fiber count ≤ `|Block| * (Λ+1)^depth * exp(-K/4^d)`.
    have hfiber : ∀ r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
        ((Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card : ℝ) ≤
        (Fintype.card (GIPInput (d + 1) K) : ℝ) * ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) := by
      intro r
      let y₀ : GlobalGIPInput N (d + 1) K := mkY (fun _ _ => false) r
      have hupd : ∀ z : GIPInput (d + 1) K, Function.update y₀ i₀ z = mkY z r := by
        intro z; funext i
        by_cases h : i = i₀
        · subst h; simp [mkY, splitE]
        · simp [y₀, mkY, splitE, Function.update_of_ne h, h]
      let cells_r : List ((GIPInput (d + 1) K → Bool) × Bool) :=
        cells.map fun p => (fun z => p.1 (Function.update y₀ i₀ z), p.2)
      have hcells_r_mem : ∀ p ∈ cells_r, InSingleBlockGrpClassD.{u} (d + 1) K D τ p.1 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact restrict_globalGrpClassD (hcells_mem q hq) y₀ i₀
      have hnu : nuC (signCellIndicator cells_r) ≤ (Λ + 1) ^ depth := by
        have h1 := (lem_3_1_4_boolean_comb_proved (d + 1) K D τ (by omega) hK hD hτ).2 cells_r hcells_r_mem
        rw [List.length_map] at h1
        exact h1.trans (pow_le_pow_right₀ (by linarith) hlen)
      have hbns := (lem_3_1_1_cylinder_gip_proved d K hd hK).2.2.2 (signCellIndicator cells_r)
      have hcorr_le : ‖unifExpGIP (fun z => signCellIndicator cells_r z * bitSignC (gip z))‖ ≤
          (Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d) := by
        calc _ ≤ nuC (signCellIndicator cells_r) * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d) :=
              hbns.1.trans hbns.2
          _ ≤ (Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_right hnu (Real.exp_pos _).le
      by_cases hne : (Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).Nonempty
      · rcases hne with ⟨z₀, hz₀⟩
        have hz₀_in : ∀ p ∈ cells, p.1 (mkY z₀ r) = p.2 := (Finset.mem_filter.mp hz₀).2
        have hsign_const : ∀ z : GIPInput (d + 1) K,
            signCellIndicator cells_r z * bitSignC (gip z) =
            bitSignC (gip z₀) * (if ∀ p ∈ cells, p.1 (mkY z r) = p.2 then (1 : ℂ) else 0) := by
          intro z
          have hiff : (∀ p ∈ cells_r, p.1 z = p.2) ↔ (∀ p ∈ cells, p.1 (mkY z r) = p.2) := by
            simp only [cells_r, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hupd]
          unfold signCellIndicator
          by_cases h : ∀ p ∈ cells, p.1 (mkY z r) = p.2
          · rw [if_pos (hiff.mpr h), if_pos h, one_mul, mul_one]
            have hgip_eq : gip z = gip z₀ := hi₀ y₀ z z₀
              (by rw [hupd z]; exact hfals (mkY z r) h)
              (by rw [hupd z₀]; exact hfals (mkY z₀ r) hz₀_in)
            rw [hgip_eq]
          · rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h, zero_mul, mul_zero]
        have hexp_eq :
            ‖unifExpGIP (fun z => signCellIndicator cells_r z * bitSignC (gip z))‖ =
            ((Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card : ℝ) /
              (Fintype.card (GIPInput (d + 1) K) : ℝ) := by
          unfold unifExpGIP
          simp_rw [hsign_const, ← Finset.mul_sum, Finset.sum_boole]
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
          have hbs : ‖bitSignC (gip z₀)‖ = 1 := by cases gip z₀ <;> simp [bitSignC]
          rw [hbs, one_mul, inv_mul_eq_div]
        rw [hexp_eq, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hcorr_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hsum_card :
        ((Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card : ℝ) =
        ∑ r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
          ((Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card : ℝ) := by
      have hnat :
          (Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card =
          ∑ r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
            (Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card := by
        calc (Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card
            = ∑ y : GlobalGIPInput N (d + 1) K, if ∀ p ∈ cells, p.1 y = p.2 then 1 else 0 :=
                Finset.card_filter _ _
          _ = ∑ p : GIPInput (d + 1) K × ({ i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K),
                if ∀ q ∈ cells, q.1 (splitE.symm p) = q.2 then 1 else 0 :=
                (Equiv.sum_comp splitE.symm _).symm
          _ = ∑ r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
                ∑ z : GIPInput (d + 1) K, if ∀ q ∈ cells, q.1 (mkY z r) = q.2 then 1 else 0 :=
                Fintype.sum_prod_type_right _
          _ = ∑ r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
                (Finset.univ.filter fun z : GIPInput (d + 1) K => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card := by
                refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
      exact_mod_cast hnat
    rw [hsum_card]
    calc ∑ r, ((Finset.univ.filter fun z => ∀ p ∈ cells, p.1 (mkY z r) = p.2).card : ℝ)
        ≤ ∑ _r : { i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K,
            (Fintype.card (GIPInput (d + 1) K) : ℝ) * ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) :=
          Finset.sum_le_sum fun r _ => hfiber r
      _ = (Fintype.card ({ i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K) : ℝ) *
            ((Fintype.card (GIPInput (d + 1) K) : ℝ) * ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d))) := by
          simp
      _ = (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) *
            ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) := by
          have hcard : (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) =
              (Fintype.card (GIPInput (d + 1) K) : ℝ) *
              (Fintype.card ({ i : Fin N // i ≠ i₀ } → GIPInput (d + 1) K) : ℝ) := by
            exact_mod_cast (Fintype.card_congr splitE).trans (Fintype.card_prod _ _)
          rw [hcard]; ring
  -- Combine `hmass` and `hcell_count`: `1 ≤ (2 * (Λ + 1))^depth * exp(-K / 4^d)`!
  have hcard_pos : (0 : ℝ) < (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcomb : (1 : ℝ) ≤ (2 * (Λ + 1)) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d) := by
    have h2 : (2 : ℝ) ^ depth *
        ((Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card : ℝ) ≤
        (2 : ℝ) ^ depth *
        ((Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) *
          ((Λ + 1) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d))) :=
      mul_le_mul_of_nonneg_left hcell_count (by positivity)
    have h1 : (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) ≤
        (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) *
          ((2 * (Λ + 1)) ^ depth * Real.exp (-(K : ℝ) / (4 : ℝ) ^ d)) := by
      have hm' : (Fintype.card (GlobalGIPInput N (d + 1) K) : ℝ) ≤
          (2 : ℝ) ^ depth *
          ((Finset.univ.filter fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2).card : ℝ) := by
        have hcard_eq : ∀ (f₁ f₂ : Fintype (GlobalGIPInput N (d + 1) K))
            (d₁ d₂ : DecidablePred (fun y : GlobalGIPInput N (d + 1) K => ∀ p ∈ cells, p.1 y = p.2)),
            (@Finset.filter _ _ d₁ (@Finset.univ _ f₁)).card =
            (@Finset.filter _ _ d₂ (@Finset.univ _ f₂)).card := fun f₁ f₂ d₁ d₂ => by
          cases Subsingleton.elim f₁ f₂
          cases Subsingleton.elim d₁ d₂
          rfl
        have hfc : ∀ (f₁ f₂ : Fintype (GlobalGIPInput N (d + 1) K)),
            @Fintype.card _ f₁ = @Fintype.card _ f₂ := fun f₁ f₂ => by
          cases Subsingleton.elim f₁ f₂; rfl
        refine le_trans (le_of_eq (congrArg Nat.cast (hfc _ _))) (le_trans hmass (le_of_eq ?_))
        exact congrArg ((2 : ℝ) ^ depth * ·) (congrArg Nat.cast (hcard_eq _ _ _ _))
      exact (hm'.trans h2).trans_eq (by rw [mul_pow]; ring)
    nlinarith
  have hlog_pos : 0 < Real.log (2 * (Λ + 1)) := Real.log_pos (by linarith)
  have h4d_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hexp_le : Real.exp ((K : ℝ) / (4 : ℝ) ^ d) ≤ (2 * (Λ + 1)) ^ depth := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos ((K : ℝ) / (4 : ℝ) ^ d)).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    have h0 : -(K : ℝ) / (4 : ℝ) ^ d + (K : ℝ) / (4 : ℝ) ^ d = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hlog_ineq : (K : ℝ) / (4 : ℝ) ^ d ≤ (depth : ℝ) * Real.log (2 * (Λ + 1)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, Real.log_pow] at h1
    exact h1
  rw [div_le_iff₀ (mul_pos h4d_pos hlog_pos)]
  have := (div_le_iff₀ h4d_pos).mp hlog_ineq
  linarith

/-! ### 4. Theorem 1.2(a) Proved -/

/-- **Theorem 1.2(a) proved (zero cited hypotheses).** -/
theorem thm_1_2_a_group_frege_proved
    (d D τ : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
    let Λ := lambdaParam D τ (d + 1)
    (∀ (N w0 D_AD K : ℕ), 1 ≤ w0 → w0 ≤ D_AD → 2 ^ d ≤ K →
      ∀ (F : CNF N), IsW0CNF w0 F → IsUnsatCNF F → HasAtseriasDalmauFamily F D_AD →
        (∀ pf : FregeSpaceRefutation (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (liftedCNFAxioms F) (GlobalGrpClassD.{u} N (d + 1) K D τ),
          D_AD < pf.peakAxSpace * w0 ∨
          (1 : ℝ) ≤ 12 * (w0 : ℝ) * (pf.downloadCount : ℝ) *
            (2 * Λ + 1) ^ pf.peakGateSpace *
            (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d)) ∧
        (∀ (depth : ℕ),
          DecisionDAGRefutation.{u} (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (liftedCNFAxioms F) (GlobalGrpClassD.{u} N (d + 1) K D τ) depth →
          (K : ℝ) / ((4 : ℝ) ^ d * Real.log (2 * (Λ + 1))) ≤ (depth : ℝ))) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      ∀ (η : ℝ), IsEdgeExpander G η →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (N : ℕ), 6 ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
        let K := 4 ^ (d + 1) * N
        let D_AD := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
        (∀ pf : FregeSpaceRefutation (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalGrpClassD.{u} N (d + 1) K D τ),
          pf.downloadCount ≤ 2 ^ N →
          D_AD < pf.peakAxSpace * 3 ∨
          (3 * (N : ℝ)) / Real.logb 2 (2 * Λ + 1) < (pf.peakGateSpace : ℝ)) ∧
        (∀ (depth : ℕ),
          DecisionDAGRefutation.{u} (fun (y : GlobalGIPInput N (d + 1) K) i => gip (y i))
            (tseitinParityAxiomSet G eEquiv σ) (GlobalGrpClassD.{u} N (d + 1) K D τ) depth →
          (K : ℝ) / ((4 : ℝ) ^ d * Real.log (2 * (Λ + 1))) ≤ (depth : ℝ)) ∧
        (∃ pf_pc : PCMod2SpaceRefutation (Set.range (tseitinGIPPoly G σ (d + 1) K)),
          pf_pc.deg ≤ d + 1 ∧ pf_pc.lineSpace ≤ 3 ∧
          pf_pc.monomialOccs ≤ 4 * K * N ^ 2 + 2 * N)) := by
  set Λ := lambdaParam D τ (d + 1)
  have hΛ1 : 1 ≤ Λ := lambdaParam_ge_one hD hτ
  refine ⟨?_, ?_⟩
  · -- Part (1): general `w0`-CNF `F ∘ GIP_{d+1, K}`
    intro N w0 D_AD K hw0 _ hK F hF_w0 _ hF_AD
    have hK1 : 1 ≤ K := le_trans Nat.one_le_two_pow hK
    refine ⟨?_, ?_⟩
    · intro pf
      exact group_frege_space_tradeoff hd hD hτ hw0 hK (hasBlockAxiomADFamily_of_cnf hF_w0 hF_AD) pf
    · intro depth dag
      refine group_decision_dag_depth_bound hd hD hτ hK1 ?_ dag
      rintro A ⟨C, hC, rfl⟩
      rcases (hF_w0 C hC).1 with ⟨l, hlC⟩
      refine ⟨l.1, fun y₀ z₁ z₂ hf₁ hf₂ => ?_⟩
      have hne_val : ∀ z, (clauseBlockAxiom C).evalLifted (fun y i => gip (y i))
          (Function.update y₀ l.1 z) = false → gip z ≠ l.2 := by
        intro z hfz heq
        simp only [SemanticBlockAxiom.evalLifted, clauseBlockAxiom, evalClause,
          decide_eq_false_iff_not, not_exists] at hfz
        exact hfz l ⟨hlC, by simp [heq]⟩
      have h1 := hne_val z₁ hf₁
      have h2 := hne_val z₂ hf₂
      cases hz1 : gip z₁ <;> cases hz2 : gip z₂ <;> cases hl : l.2 <;> simp_all
  · -- Part (2): connected 3-regular `η`-edge-expander `Tseitin_2 ∘ GIP_{d+1, K}`
    intro V _ G hconn hreg η hexp σ hσ N hN eEquiv
    set K := 4 ^ (d + 1) * N
    set D_AD := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
    have hK_ge : 2 ^ d ≤ K := by
      have h1 : 2 ^ d ≤ 4 ^ (d + 1) := by
        calc 2 ^ d ≤ 2 ^ (2 * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ 2) ^ (d + 1) := by rw [pow_mul]
          _ = 4 ^ (d + 1) := by norm_num
      calc 2 ^ d ≤ 4 ^ (d + 1) := h1
        _ = 4 ^ (d + 1) * 1 := (mul_one _).symm
        _ ≤ 4 ^ (d + 1) * N := Nat.mul_le_mul_left _ (by omega)
    have hK1 : 1 ≤ K := le_trans Nat.one_le_two_pow hK_ge
    refine ⟨?_, ?_, ?_⟩
    · -- (i) Space–download trade-off for `T_dl ≤ 2^N`
      intro pf hTdl
      have htrade := group_frege_space_tradeoff hd hD hτ (by omega : 1 ≤ 3) hK_ge
        (hasBlockAxiomADFamily_tseitin G hconn hreg hexp σ hN eEquiv) pf
      rcases htrade with hax | hbound
      · exact Or.inl hax
      · right
        -- `1 ≤ 36 * T_dl * (2Λ + 1)^{S_grp} * (1 - 2^{-d})^{K / 2^d} ≤ 36 * 2^N * (2Λ + 1)^{S_grp} * exp(-4 N)`
        have hbase_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by
          have h1 : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
          linarith [show (2 : ℝ)⁻¹ ^ 1 = (1 : ℝ) / 2 by norm_num]
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hexp_le : (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) ≤ Real.exp (-(4 : ℝ) * (N : ℝ)) := by
          have h1e : 1 - (2 : ℝ)⁻¹ ^ d ≤ Real.exp (-((2 : ℝ)⁻¹ ^ d)) := by
            linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ d))]
          have hp := Real.rpow_le_rpow hbase_pos.le h1e (div_nonneg (Nat.cast_nonneg K) h2d_pos.le)
          rw [← Real.exp_mul] at hp
          refine hp.trans_eq (congrArg Real.exp ?_)
          have hK_r : (K : ℝ) = (4 : ℝ) ^ (d + 1) * (N : ℝ) := by simp [K]
          have h4d : (4 : ℝ) ^ (d + 1) = 4 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) := by
            rw [pow_succ', show (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d by rw [← mul_pow]; norm_num]
          rw [hK_r, h4d, inv_pow]
          field_simp [ne_of_gt h2d_pos]
        have hTdl_r : (pf.downloadCount : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hTdl
        have h1_le : (1 : ℝ) ≤ (36 * (2 : ℝ) ^ N * Real.exp (-(4 : ℝ) * (N : ℝ))) *
            (2 * Λ + 1) ^ pf.peakGateSpace := by
          calc (1 : ℝ) ≤ 12 * (3 : ℝ) * (pf.downloadCount : ℝ) *
                  (2 * Λ + 1) ^ pf.peakGateSpace *
                  (1 - (2 : ℝ)⁻¹ ^ d) ^ ((K : ℝ) / (2 : ℝ) ^ d) := hbound
            _ ≤ 12 * (3 : ℝ) * (2 : ℝ) ^ N *
                  (2 * Λ + 1) ^ pf.peakGateSpace *
                  Real.exp (-(4 : ℝ) * (N : ℝ)) := by gcongr
            _ = (36 * (2 : ℝ) ^ N * Real.exp (-(4 : ℝ) * (N : ℝ))) *
                  (2 * Λ + 1) ^ pf.peakGateSpace := by ring
        -- Numerical margin for `N ≥ 6`: `36 * 2^N * exp(-4 N) < 2^(-3 N)`!
        have hmargin : 36 * (2 : ℝ) ^ N * Real.exp (-(4 : ℝ) * (N : ℝ)) < ((2 : ℝ) ^ (3 * N))⁻¹ := by
          have hgt : (36 : ℝ) < (Real.exp 1 / 2) ^ (4 * N) := by
            have he25 : (5 : ℝ) / 4 < Real.exp 1 / 2 := by linarith [Real.exp_one_gt_d9]
            have hstep1 : ((5 : ℝ) / 4) ^ (4 * N) < (Real.exp 1 / 2) ^ (4 * N) :=
              pow_lt_pow_left₀ he25 (by norm_num) (by omega)
            have hstep2 : (2 : ℝ) ^ N ≤ ((5 : ℝ) / 4) ^ (4 * N) := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ ((5 : ℝ) / 4) ^ 4) N
            have hstep3 : (36 : ℝ) < (2 : ℝ) ^ N := by
              have h6 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
              linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
            linarith
          have hexp4N : Real.exp ((4 : ℝ) * (N : ℝ)) = (Real.exp 1) ^ (4 * N) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
          have h36 : 36 * (2 : ℝ) ^ (4 * N) < Real.exp ((4 : ℝ) * (N : ℝ)) := by
            rw [hexp4N]
            have hdiv := hgt
            rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 * N))] at hdiv
            exact hdiv
          rw [show (-(4 : ℝ) * (N : ℝ)) = -((4 : ℝ) * (N : ℝ)) by ring, Real.exp_neg]
          have hpos23 : (0 : ℝ) < (2 : ℝ) ^ (3 * N) := by positivity
          have hposexp : (0 : ℝ) < Real.exp ((4 : ℝ) * (N : ℝ)) := Real.exp_pos _
          rw [mul_inv_lt_iff₀ hposexp, ← mul_lt_mul_iff_right₀ hpos23,
            mul_inv_cancel_left₀ hpos23.ne']
          calc (2 : ℝ) ^ (3 * N) * (36 * (2 : ℝ) ^ N)
              = 36 * ((2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ N) := by ring
            _ = 36 * (2 : ℝ) ^ (4 * N) := by rw [← pow_add]; congr 2; omega
            _ < Real.exp ((4 : ℝ) * (N : ℝ)) := h36
        have hpow_gt : (2 : ℝ) ^ (3 * N) < (2 * Λ + 1) ^ pf.peakGateSpace := by
          have hprod_lt : (1 : ℝ) < ((2 : ℝ) ^ (3 * N))⁻¹ * (2 * Λ + 1) ^ pf.peakGateSpace := by
            have hpos_rhs : 0 < (2 * Λ + 1) ^ pf.peakGateSpace := by positivity
            calc (1 : ℝ) ≤ (36 * (2 : ℝ) ^ N * Real.exp (-(4 : ℝ) * (N : ℝ))) *
                    (2 * Λ + 1) ^ pf.peakGateSpace := h1_le
              _ < ((2 : ℝ) ^ (3 * N))⁻¹ * (2 * Λ + 1) ^ pf.peakGateSpace :=
                  mul_lt_mul_of_pos_right hmargin hpos_rhs
          rwa [inv_mul_eq_div, one_lt_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * N))] at hprod_lt
        have hlogb_pos : 0 < Real.logb 2 (2 * Λ + 1) :=
          Real.logb_pos (by norm_num) (by linarith)
        rw [div_lt_iff₀ hlogb_pos]
        have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_gt
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
        push_cast at hlog_lt
        exact hlog_lt
    · -- (ii) Decision-DAG depth bound on bundled `tseitinParityAxiomSet G eEquiv σ`
      intro depth dag
      refine group_decision_dag_depth_bound hd hD hτ hK1 ?_ dag
      rintro A ⟨v, rfl⟩
      -- Pick any incident edge `e₀ ∈ incidentEdges G v` (exists since `deg(v) = 3`)!
      have hne_adj : (Finset.univ.filter (G.Adj v)).Nonempty :=
        Finset.card_pos.mp (by rw [hreg v]; norm_num)
      rcases hne_adj with ⟨w, hw⟩
      let e₀ : EdgeType G := ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hw).2⟩
      have he₀_inc : e₀ ∈ incidentEdges G v := by simp [incidentEdges, e₀]
      refine ⟨eEquiv e₀, fun y₀ z₁ z₂ hf₁ hf₂ => ?_⟩
      -- Fixing all `i ≠ eEquiv e₀` fixes all other edges in `incidentEdges G v`, so `gip z₁ = gip z₂`!
      have hcard_split : ∀ z : GIPInput (d + 1) K,
          ((incidentEdges G v).filter fun e => gip (Function.update y₀ (eEquiv e₀) z (eEquiv e)) = true).card =
          ((incidentEdges G v |>.erase e₀).filter fun e => gip (y₀ (eEquiv e)) = true).card +
            if gip z = true then 1 else 0 := by
        intro z
        have hfilt : ((incidentEdges G v).filter fun e => gip (Function.update y₀ (eEquiv e₀) z (eEquiv e)) = true) =
            (if gip z = true then insert e₀ else id)
              ((incidentEdges G v |>.erase e₀).filter fun e => gip (y₀ (eEquiv e)) = true) := by
          by_cases hgz : gip z = true
          · rw [if_pos hgz]
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            by_cases he : e = e₀
            · subst he; simp [he₀_inc, hgz]
            · have hne : eEquiv e ≠ eEquiv e₀ := fun h => he (eEquiv.injective h)
              simp [he, Function.update_of_ne hne]
          · rw [if_neg hgz]
            ext e
            simp only [id_eq, Finset.mem_filter, Finset.mem_erase]
            by_cases he : e = e₀
            · subst he; simp [hgz]
            · have hne : eEquiv e ≠ eEquiv e₀ := fun h => he (eEquiv.injective h)
              simp [he, Function.update_of_ne hne]
        rw [hfilt]
        by_cases hgz : gip z = true
        · rw [if_pos hgz, if_pos hgz, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg hgz, if_neg hgz]; simp
      simp only [SemanticBlockAxiom.evalLifted, tseitinVertexAxiom, decide_eq_false_iff_not] at hf₁ hf₂
      rw [hcard_split z₁] at hf₁
      rw [hcard_split z₂] at hf₂
      cases hσv : σ v <;> cases h1 : gip z₁ <;> cases h2 : gip z₂ <;> simp [hσv, h1, h2] at hf₁ hf₂ ⊢ <;> omega
    · -- (iii) Syntactic `PC / 𝔽_2` running-accumulator refutation
      exact tseitinGIPPoly_pc_refutation G hreg σ hσ eEquiv (d + 1) K

end ProofComplexity.Proofs.FregeSpace
