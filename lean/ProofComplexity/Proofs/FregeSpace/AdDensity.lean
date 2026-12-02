/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.FregeSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Shared Section 3 Helpers: Atserias–Dalmau Density Maintenance, Expander Tseitin, and PC/𝔽₂

Shared infrastructure for both Theorem 1.2(a) (`GroupFrege.lean`) and Theorem 1.2(b)
(`LTFFrege.lean`):
1. `HasBlockAxiomADFamily` unifying `liftedCNFAxioms F` and `tseitinParityAxiomSet G eEquiv σ`.
2. Basic refutation positivity (`1 ≤ peakAxSpace`, `1 ≤ downloadCount`) and lifting
   `TwoClassFregeSpaceRefutation` to `FregeSpaceRefutation`.
3. Exact Bayes single-block conditioning identity and averaging bound (`condProb_update_sub_le`).
4. Amortized Atserias–Dalmau density maintenance lemma (`ad_density_lower_bound`):
   `1 ≤ 2 * w0 * T_dl * Δ_step`.
5. Giant-component Atserias–Dalmau `D_AD = ⌈2 η N / 9⌉ - 1` extendable family for connected
   `3`-regular `η`-edge-expander `Tseitin_2` (`hasBlockAxiomADFamily_tseitin`).
6. Space-tracked syntactic `PC / 𝔽_2` running-accumulator refutation of `tseitinGIPPoly`
   in degree `≤ r0`, line space `≤ 3`, and `≤ 4 * K * N^2 + 2 * N` monomial occurrences
   (`tseitinGIPPoly_pc_refutation`).
-/

open scoped Classical BigOperators

namespace ProofComplexity.Proofs.FregeSpace

open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

/-! ### 1. General Block-Axiom Atserias–Dalmau Family -/

/-- A partial assignment `α` is consistent with a semantic block-constraint `A` if every total
    extension of `α` satisfies `A` whenever `A.vars ⊆ partialDom α`. -/
def SatisfiesBlockAxiom {N : ℕ} (α : PartialAssign N) (A : SemanticBlockAxiom N) : Prop :=
  A.vars ⊆ partialDom α →
  ∀ x : Fin N → Bool, (∀ i b, α i = some b → x i = b) → A.pred x = true

/-- General Atserias–Dalmau `D_AD`-extendable family for a set of semantic block-axioms `Φ`
    of width `≤ w0`. -/
def HasBlockAxiomADFamily {N : ℕ} (Φ : Set (SemanticBlockAxiom N)) (w0 D_AD : ℕ) : Prop :=
  (∀ A ∈ Φ, A.vars.card ≤ w0) ∧
  ∃ ℋ : Set (PartialAssign N),
    ℋ.Nonempty ∧
    (∀ α ∈ ℋ, (partialDom α).card ≤ D_AD) ∧
    (∀ α ∈ ℋ, ∀ β : PartialAssign N, IsRestriction β α → β ∈ ℋ) ∧
    (∀ α ∈ ℋ, ∀ A ∈ Φ, SatisfiesBlockAxiom α A) ∧
    (∀ α ∈ ℋ, (partialDom α).card < D_AD → ∀ i : Fin N, i ∉ partialDom α →
      ∃ β ∈ ℋ, partialDom β = insert i (partialDom α) ∧ ∀ j ∈ partialDom α, β j = α j)

/-- A base `w0`-CNF with an Atserias–Dalmau `D_AD`-extendable family yields a
    `HasBlockAxiomADFamily` on `liftedCNFAxioms F`. -/
theorem hasBlockAxiomADFamily_of_cnf {N w0 D_AD : ℕ} {F : CNF N}
    (hw0 : IsW0CNF w0 F) (hAD : HasAtseriasDalmauFamily F D_AD) :
    HasBlockAxiomADFamily (liftedCNFAxioms F) w0 D_AD := by
  refine ⟨?_, ?_⟩
  · rintro A ⟨C, hC, rfl⟩
    exact (hw0 C hC).2
  · rcases hAD with ⟨ℋ, hne, hcard, hdown, hnofals, hext⟩
    refine ⟨ℋ, hne, hcard, hdown, ?_, hext⟩
    rintro α hα A ⟨C, hC, rfl⟩ hsub x hx
    have hnf := hnofals α hα C hC
    unfold FalsifiesClause at hnf
    push Not at hnf
    rcases hnf with ⟨l, hlC, hlne⟩
    have hmem : l.1 ∈ partialDom α := hsub (Finset.mem_image_of_mem Prod.fst hlC)
    simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hmem
    rcases hmem with ⟨b, hb⟩
    have hbl : b = l.2 := by
      cases b <;> cases h : l.2 <;> simp_all
    have hxl : x l.1 = l.2 := hx l.1 l.2 (hbl ▸ hb)
    simp only [clauseBlockAxiom, evalClause, decide_eq_true_eq]
    exact ⟨l, hlC, hxl⟩

/-! ### 2. Basic Refutation Lemmas -/

/-- Convert a `TwoClassFregeSpaceRefutation` into a single-class `FregeSpaceRefutation`
    preserving `axMem`, `derMem`, `downloadCount`, and `peakAxSpace`. -/
noncomputable def twoClassToSingle {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)}
    (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) :
    FregeSpaceRefutation lift Φ (𝒞₁ ∪ 𝒞₂) where
  T := pf.T
  axMem := pf.axMem
  derMem := pf.derMem
  gatePool := fun t => pf.gatePool₁ t ∪ pf.gatePool₂ t
  hinit_ax := pf.hinit_ax
  hinit_der := pf.hinit_der
  hfinal := pf.hfinal
  hax_sub := pf.hax_sub
  hgates_mem := fun t g hg => by
    rcases Finset.mem_union.mp hg with h1 | h2
    · exact Or.inl (pf.hgates₁_mem t g h1)
    · exact Or.inr (pf.hgates₂_mem t g h2)
  hder_factors := pf.hder_factors
  isDownload := pf.isDownload
  hstep := pf.hstep

lemma twoClassToSingle_downloadCount {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)}
    (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) :
    (twoClassToSingle pf).downloadCount = pf.downloadCount := rfl

lemma twoClassToSingle_peakAxSpace {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)}
    (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) :
    (twoClassToSingle pf).peakAxSpace = pf.peakAxSpace := rfl

/-- Any sound Frege space refutation on a nonempty input domain must download at least one input
    (`1 ≤ pf.downloadCount`) and have peak input-constraint space `≥ 1` (`1 ≤ pf.peakAxSpace`). -/
lemma refutation_downloadCount_and_peakAxSpace_pos {N : ℕ} {Input : Type*} [Nonempty Input]
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)}
    (pf : FregeSpaceRefutation lift Φ 𝒞) :
    1 ≤ pf.downloadCount ∧ 1 ≤ pf.peakAxSpace := by
  have hnot_all_empty : ¬ ∀ t : Fin (pf.T + 1), pf.axMem t = ∅ := by
    intro hall
    have hsat : ∀ k (hk : k ≤ pf.T), ∀ D ∈ pf.derMem ⟨k, by omega⟩, ∀ y : Input, D y = true := by
      intro k
      induction k with
      | zero =>
        intro _ D hD
        change D ∈ pf.derMem 0 at hD
        rw [pf.hinit_der] at hD
        exact (Finset.notMem_empty D hD).elim
      | succ k ih =>
        intro hk D hD y
        have hstep := (pf.hstep ⟨k, by omega⟩).1
        generalize hst0 : (pf.axMem ⟨k, by omega⟩, pf.derMem ⟨k, by omega⟩) = st0 at hstep
        generalize hst1 : (pf.axMem ⟨k + 1, by omega⟩, pf.derMem ⟨k + 1, by omega⟩) = st1 at hstep
        cases hstep with
        | download A hA 𝒜 𝒟 =>
          have ⟨_, hder0⟩ := Prod.mk.inj hst0
          have ⟨_, hder1⟩ := Prod.mk.inj hst1
          exact ih (by omega) D (hder0.symm ▸ hder1 ▸ hD) y
        | eraseAxiom 𝒜 𝒜' 𝒟 hsub =>
          have ⟨_, hder0⟩ := Prod.mk.inj hst0
          have ⟨_, hder1⟩ := Prod.mk.inj hst1
          exact ih (by omega) D (hder0.symm ▸ hder1 ▸ hD) y
        | eraseDerived 𝒜 𝒟 𝒟' hsub =>
          have ⟨_, hder0⟩ := Prod.mk.inj hst0
          have ⟨_, hder1⟩ := Prod.mk.inj hst1
          exact ih (by omega) D (hder0.symm ▸ hsub (hder1 ▸ hD)) y
        | infer 𝒜 𝒟 L hsound =>
          have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
          have ⟨_, hder1⟩ := Prod.mk.inj hst1
          rw [hder1] at hD
          simp only [Finset.mem_insert] at hD
          rcases hD with rfl | hD'
          · refine hsound y ?_ ?_
            · intro A hA
              have hE := hall ⟨k, by omega⟩
              rw [hax0] at hE
              rw [hE] at hA
              exact (Finset.notMem_empty A hA).elim
            · intro D' hD'
              exact ih (by omega) D' (hder0.symm ▸ hD') y
          · exact ih (by omega) D (hder0.symm ▸ hD') y
    obtain ⟨y₀⟩ := ‹Nonempty Input›
    have hfalse := hsat pf.T le_rfl (fun _ => false) pf.hfinal y₀
    simp at hfalse
  push Not at hnot_all_empty
  rcases hnot_all_empty with ⟨t₀, ht₀⟩
  have hpeak : 1 ≤ pf.peakAxSpace := by
    have hpos : 1 ≤ (pf.axMem t₀).card := Finset.one_le_card.mpr ht₀
    exact hpos.trans (Finset.le_sup (f := fun t => (pf.axMem t).card) (Finset.mem_univ t₀))
  have hdl : 1 ≤ pf.downloadCount := by
    by_contra h0
    have hnone : ∀ t : Fin pf.T, pf.isDownload t = false := by
      intro t
      by_contra ht
      have ht' : pf.isDownload t = true := by cases h : pf.isDownload t <;> simp_all
      have hpos : 1 ≤ pf.downloadCount := Finset.one_le_card.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht'⟩⟩
      omega
    have hempty : ∀ k (hk : k ≤ pf.T), pf.axMem ⟨k, by omega⟩ = ∅ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact pf.hinit_ax
      | succ k ih =>
        intro hk
        have hsub := (pf.hstep ⟨k, by omega⟩).2 (hnone ⟨k, by omega⟩)
        rw [ih (by omega)] at hsub
        exact Finset.subset_empty.mp hsub
    exact Finset.nonempty_iff_ne_empty.mp ht₀ (hempty t₀.1 (by omega))
  exact ⟨hdl, hpeak⟩

/-! ### 3. Conditional Probability Under `μ_α` and Exact Bayes Conditioning -/

/-- Set of global lifted inputs `y : Fin N → Block` compatible with partial assignment `α`. -/
noncomputable def compatSet {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) : Finset (Fin N → Block) :=
  Finset.univ.filter fun y => ∀ i b, α i = some b → gadget (y i) = b

/-- Conditional probability `Pr_{μ_α}[S(y) = true]` over `compatSet gadget α`. -/
noncomputable def condProb {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) (S : (Fin N → Block) → Bool) : ℝ :=
  (((compatSet gadget α).filter fun y => S y = true).card : ℝ) / ((compatSet gadget α).card : ℝ)

/-- Conditional correlation `E_{μ_α}[1_S(y) (-1)^{gadget(y i₀)}]`. -/
noncomputable def condCorr {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) (S : (Fin N → Block) → Bool)
    (i₀ : Fin N) : ℝ :=
  (((compatSet gadget α).card : ℝ)⁻¹) *
    ∑ y ∈ compatSet gadget α, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀))

/-- Single-block gadget bias `η = E_z[(-1)^{gadget z}]`. -/
noncomputable def gadgetBias {Block : Type*} [Fintype Block] (gadget : Block → Bool) : ℝ :=
  ((Fintype.card Block : ℝ)⁻¹) * ∑ z : Block, bitSign (gadget z)

lemma compatSet_nonempty {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool)
    (hsurj : ∀ b : Bool, ∃ z : Block, gadget z = b)
    (α : PartialAssign N) :
    (compatSet gadget α).Nonempty := by
  have hchoose : ∀ i : Fin N, ∃ z : Block, ∀ b, α i = some b → gadget z = b := by
    intro i
    cases h : α i with
    | none =>
      rcases hsurj false with ⟨z, _⟩
      exact ⟨z, fun _ hb => by cases hb⟩
    | some b =>
      rcases hsurj b with ⟨z, hz⟩
      exact ⟨z, fun b' hb' => by cases hb'; exact hz⟩
  choose y hy using hchoose
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

lemma condProb_nonneg {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) (S : (Fin N → Block) → Bool) :
    0 ≤ condProb gadget α S := by
  unfold condProb
  positivity

lemma condProb_le_one {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) (S : (Fin N → Block) → Bool) :
    condProb gadget α S ≤ 1 := by
  unfold condProb
  by_cases h0 : (compatSet gadget α).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

lemma compatSet_update_eq_filter {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) {i₀ : Fin N}
    (hi₀ : i₀ ∉ partialDom α) (b : Bool) :
    compatSet gadget (Function.update α i₀ (some b)) =
      (compatSet gadget α).filter fun y => gadget (y i₀) = b := by
  have hnone : α i₀ = none := by
    simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
      not_not] at hi₀
    exact hi₀
  ext y
  simp only [compatSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i b' hi
      have hne : i ≠ i₀ := fun heq => by subst heq; simp [hnone] at hi
      exact h i b' (by simpa [Function.update_of_ne hne] using hi)
    · exact h i₀ b (by simp)
  · rintro ⟨h1, h2⟩ i b' hi
    by_cases hEq : i = i₀
    · subst hEq
      simp only [Function.update_self, Option.some.injEq] at hi
      subst hi
      exact h2
    · rw [Function.update_of_ne hEq] at hi
      exact h1 i b' hi

/-- Product decomposition of `compatSet gadget α` at a free coordinate `i₀ ∉ partialDom α`. -/
lemma compatSet_card_update {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (α : PartialAssign N) {i₀ : Fin N}
    (hi₀ : i₀ ∉ partialDom α) (b : Bool) :
    (compatSet gadget (Function.update α i₀ (some b))).card * Fintype.card Block =
      (compatSet gadget α).card * (Finset.univ.filter fun z : Block => gadget z = b).card := by
  have hnone : α i₀ = none := by
    simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
      not_not] at hi₀
    exact hi₀
  let restSet : Finset ({ i : Fin N // i ≠ i₀ } → Block) :=
    Finset.univ.filter fun r => ∀ i : { i : Fin N // i ≠ i₀ }, ∀ c, α i.1 = some c → gadget (r i) = c
  let splitEquiv : (Fin N → Block) ≃ Block × ({ i : Fin N // i ≠ i₀ } → Block) :=
    { toFun := fun y => (y i₀, fun i => y i.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun y => by
        funext i
        by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨z, r⟩ => by
        ext
        · simp
        · rename_i i
          simp [i.2] }
  have hcard_α : (compatSet gadget α).card = Fintype.card Block * restSet.card := by
    rw [← Finset.card_map splitEquiv.toEmbedding]
    have heq' : (compatSet gadget α).map splitEquiv.toEmbedding =
        (Finset.univ : Finset Block) ×ˢ restSet := by
      ext ⟨z, r⟩
      simp only [Finset.mem_map, compatSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, Finset.mem_product, restSet]
      constructor
      · rintro ⟨y, hy, hpair⟩
        have h2 : (fun i : { i : Fin N // i ≠ i₀ } => y i.1) = r := congrArg Prod.snd hpair
        intro i c hc; rw [← h2]; exact hy i.1 c hc
      · intro hr
        refine ⟨splitEquiv.symm (z, r), ?_, splitEquiv.apply_symm_apply (z, r)⟩
        intro i c hc
        by_cases hEq : i = i₀
        · subst hEq; simp [hnone] at hc
        · have hval : splitEquiv.symm (z, r) i = r ⟨i, hEq⟩ := by
            show (if h : i = i₀ then z else r ⟨i, h⟩) = r ⟨i, hEq⟩
            exact dif_neg hEq
          rw [hval]
          exact hr ⟨i, hEq⟩ c hc
    rw [heq', Finset.card_product, Finset.card_univ]
  have hcard_b : (compatSet gadget (Function.update α i₀ (some b))).card =
      (Finset.univ.filter fun z : Block => gadget z = b).card * restSet.card := by
    have heq : (compatSet gadget (Function.update α i₀ (some b))).map splitEquiv.toEmbedding =
        (Finset.univ.filter fun z : Block => gadget z = b) ×ˢ restSet := by
      rw [compatSet_update_eq_filter gadget α hi₀ b]
      ext ⟨z, r⟩
      simp only [Finset.mem_map, compatSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, Finset.mem_product, restSet]
      constructor
      · rintro ⟨y, ⟨hy, hgb⟩, hpair⟩
        have h1 : y i₀ = z := congrArg Prod.fst hpair
        have h2 : (fun i : { i : Fin N // i ≠ i₀ } => y i.1) = r := congrArg Prod.snd hpair
        refine ⟨h1 ▸ hgb, fun i c hc => ?_⟩
        rw [← h2]
        exact hy i.1 c hc
      · rintro ⟨hzb, hr⟩
        refine ⟨splitEquiv.symm (z, r), ⟨?_, ?_⟩, splitEquiv.apply_symm_apply (z, r)⟩
        · intro i c hc
          by_cases hEq : i = i₀
          · subst hEq; simp [hnone] at hc
          · have hval : splitEquiv.symm (z, r) i = r ⟨i, hEq⟩ := by
              show (if h : i = i₀ then z else r ⟨i, h⟩) = r ⟨i, hEq⟩
              exact dif_neg hEq
            rw [hval]
            exact hr ⟨i, hEq⟩ c hc
        · have hval : splitEquiv.symm (z, r) i₀ = z := by
            show (if h : i₀ = i₀ then z else r ⟨i₀, h⟩) = z
            exact dif_pos rfl
          rw [hval]; exact hzb
    rw [← Finset.card_map splitEquiv.toEmbedding, heq, Finset.card_product]
  rw [hcard_α, hcard_b]
  ring

/-- Helper: card of `gadget z = b` in terms of `gadgetBias`. -/
lemma card_gadget_eq_mul_bias {Block : Type*} [Fintype Block] [Nonempty Block]
    (gadget : Block → Bool) (b : Bool) :
    ((Finset.univ.filter fun z : Block => gadget z = b).card : ℝ) / (Fintype.card Block : ℝ) =
      (1 + bitSign b * gadgetBias gadget) / 2 := by
  have hpos : (0 : ℝ) < (Fintype.card Block : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_card :
      ((Finset.univ.filter fun z : Block => gadget z = false).card : ℝ) +
      ((Finset.univ.filter fun z : Block => gadget z = true).card : ℝ) =
      (Fintype.card Block : ℝ) := by
    norm_cast
    have hdisj : Disjoint
        (Finset.univ.filter fun z : Block => gadget z = false)
        (Finset.univ.filter fun z : Block => gadget z = true) :=
      Finset.disjoint_filter.mpr fun z _ hf ht => by rw [hf] at ht; cases ht
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun z : Block => gadget z = false) ∪
        (Finset.univ.filter fun z : Block => gadget z = true) = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases gadget z <;> simp
    rw [hunion, Finset.card_univ]
  have hbias :
      ((Finset.univ.filter fun z : Block => gadget z = false).card : ℝ) -
      ((Finset.univ.filter fun z : Block => gadget z = true).card : ℝ) =
      (Fintype.card Block : ℝ) * gadgetBias gadget := by
    unfold gadgetBias
    rw [mul_inv_cancel_left₀ (ne_of_gt hpos)]
    have hsplit : ∑ z : Block, bitSign (gadget z) =
        ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = false), bitSign (gadget z) +
        ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = true), bitSign (gadget z) := by
      have hdisj : Disjoint
          (Finset.univ.filter fun z : Block => gadget z = false)
          (Finset.univ.filter fun z : Block => gadget z = true) :=
        Finset.disjoint_filter.mpr fun z _ hf ht => by rw [hf] at ht; cases ht
      rw [← Finset.sum_union hdisj]
      congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases gadget z <;> simp
    rw [hsplit]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = false), bitSign (gadget z) =
        ((Finset.univ.filter fun z : Block => gadget z = false).card : ℝ) := by
      calc ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = false), bitSign (gadget z)
          = ∑ _z ∈ Finset.univ.filter (fun z : Block => gadget z = false), (1 : ℝ) :=
              Finset.sum_congr rfl fun z hz => by
                simp only [Finset.mem_filter] at hz; simp [hz.2, bitSign]
        _ = _ := by simp
    have h1 : ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = true), bitSign (gadget z) =
        -((Finset.univ.filter fun z : Block => gadget z = true).card : ℝ) := by
      calc ∑ z ∈ Finset.univ.filter (fun z : Block => gadget z = true), bitSign (gadget z)
          = ∑ _z ∈ Finset.univ.filter (fun z : Block => gadget z = true), (-1 : ℝ) :=
              Finset.sum_congr rfl fun z hz => by
                simp only [Finset.mem_filter] at hz; simp [hz.2, bitSign]
        _ = _ := by simp
    rw [h0, h1]; ring
  cases b <;> simp only [bitSign, Bool.false_eq_true, ↓reduceIte]
  · rw [div_eq_div_iff (ne_of_gt hpos) (by norm_num)]
    linarith
  · rw [div_eq_div_iff (ne_of_gt hpos) (by norm_num)]
    linarith

/-- Exact Bayes conditioning bound:
    `|Pr_{μ_{α[i₀↦b]}}[S] - Pr_{μ_α}[S]| ≤ (|condCorr| + |η|) / (1 - |η|)`. -/
theorem condProb_update_sub_le {N : ℕ} {Block : Type*} [Fintype Block] [Nonempty Block]
    (gadget : Block → Bool)
    (hsurj : ∀ b : Bool, ∃ z : Block, gadget z = b)
    (α : PartialAssign N) {i₀ : Fin N} (hi₀ : i₀ ∉ partialDom α)
    (S : (Fin N → Block) → Bool) (b : Bool)
    (hη_lt : |gadgetBias gadget| < 1) :
    |condProb gadget (Function.update α i₀ (some b)) S - condProb gadget α S| ≤
      (|condCorr gadget α S i₀| + |gadgetBias gadget|) / (1 - |gadgetBias gadget|) := by
  set η := gadgetBias gadget
  set p := condProb gadget α S
  set δ := condCorr gadget α S i₀
  set α₀ := Function.update α i₀ (some false)
  set α₁ := Function.update α i₀ (some true)
  set q₀ := condProb gadget α₀ S
  set q₁ := condProb gadget α₁ S
  have hBpos : (0 : ℝ) < (Fintype.card Block : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < ((compatSet gadget α).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatSet_nonempty gadget hsurj α))
  have hA0pos : (0 : ℝ) < ((compatSet gadget α₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatSet_nonempty gadget hsurj α₀))
  have hA1pos : (0 : ℝ) < ((compatSet gadget α₁).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatSet_nonempty gadget hsurj α₁))
  have hratio : ∀ c : Bool,
      ((compatSet gadget (Function.update α i₀ (some c))).card : ℝ) / ((compatSet gadget α).card : ℝ) =
      (1 + bitSign c * η) / 2 := by
    intro c
    have hmul : ((compatSet gadget (Function.update α i₀ (some c))).card : ℝ) * (Fintype.card Block : ℝ) =
        ((compatSet gadget α).card : ℝ) * ((Finset.univ.filter fun z : Block => gadget z = c).card : ℝ) := by
      exact_mod_cast compatSet_card_update gadget α hi₀ c
    have hdiv : ((compatSet gadget (Function.update α i₀ (some c))).card : ℝ) / ((compatSet gadget α).card : ℝ) =
        ((Finset.univ.filter fun z : Block => gadget z = c).card : ℝ) / (Fintype.card Block : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hApos) (ne_of_gt hBpos)]
      linarith
    rw [hdiv, card_gadget_eq_mul_bias gadget c]
  have hdisj : Disjoint (compatSet gadget α₀) (compatSet gadget α₁) := by
    rw [compatSet_update_eq_filter gadget α hi₀ false, compatSet_update_eq_filter gadget α hi₀ true]
    exact Finset.disjoint_filter.mpr fun y _ hf ht => by rw [hf] at ht; cases ht
  have hunion : compatSet gadget α₀ ∪ compatSet gadget α₁ = compatSet gadget α := by
    rw [compatSet_update_eq_filter gadget α hi₀ false, compatSet_update_eq_filter gadget α hi₀ true]
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hg : gadget (y i₀) <;> simp [h, hg]
  have hfilt_disj : Disjoint ((compatSet gadget α₀).filter fun y => S y = true)
      ((compatSet gadget α₁).filter fun y => S y = true) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
  have hfilt_union : ((compatSet gadget α₀).filter fun y => S y = true) ∪
      ((compatSet gadget α₁).filter fun y => S y = true) =
      (compatSet gadget α).filter fun y => S y = true := by
    rw [← Finset.filter_union, hunion]
  have hq0_mul : ((1 + η) / 2) * q₀ =
      (((compatSet gadget α₀).filter fun y => S y = true).card : ℝ) / ((compatSet gadget α).card : ℝ) := by
    have hr0 : ((compatSet gadget α₀).card : ℝ) / ((compatSet gadget α).card : ℝ) = (1 + η) / 2 := by
      simpa [α₀, bitSign] using hratio false
    rw [← hr0]
    unfold q₀ condProb
    field_simp [ne_of_gt hApos, ne_of_gt hA0pos]
  have hq1_mul : ((1 - η) / 2) * q₁ =
      (((compatSet gadget α₁).filter fun y => S y = true).card : ℝ) / ((compatSet gadget α).card : ℝ) := by
    have hr1 : ((compatSet gadget α₁).card : ℝ) / ((compatSet gadget α).card : ℝ) = (1 - η) / 2 := by
      have h := hratio true
      simp only [bitSign, ↓reduceIte, neg_one_mul] at h
      change ((compatSet gadget α₁).card : ℝ) / ((compatSet gadget α).card : ℝ) = (1 + -η) / 2 at h
      linarith
    rw [← hr1]
    unfold q₁ condProb
    field_simp [ne_of_gt hApos, ne_of_gt hA1pos]
  have hp_eq : p = ((1 + η) / 2) * q₀ + ((1 - η) / 2) * q₁ := by
    have hcard : (((compatSet gadget α).filter fun y => S y = true).card : ℝ) =
        (((compatSet gadget α₀).filter fun y => S y = true).card : ℝ) +
        (((compatSet gadget α₁).filter fun y => S y = true).card : ℝ) := by
      rw [← hfilt_union, Finset.card_union_of_disjoint hfilt_disj]; push_cast; rfl
    rw [hq0_mul, hq1_mul, ← add_div, ← hcard]
    rfl
  have hδ_eq : δ = ((1 + η) / 2) * q₀ - ((1 - η) / 2) * q₁ := by
    have hsum : ∑ y ∈ compatSet gadget α, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀)) =
        (((compatSet gadget α₀).filter fun y => S y = true).card : ℝ) -
        (((compatSet gadget α₁).filter fun y => S y = true).card : ℝ) := by
      rw [← hunion, Finset.sum_union hdisj]
      have h0 : ∑ y ∈ compatSet gadget α₀, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀)) =
          (((compatSet gadget α₀).filter fun y => S y = true).card : ℝ) := by
        calc ∑ y ∈ compatSet gadget α₀, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀))
            = ∑ y ∈ compatSet gadget α₀, if S y = true then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun y hy => ?_
                rw [compatSet_update_eq_filter gadget α hi₀ false, Finset.mem_filter] at hy
                simp [hy.2, bitSign]
          _ = (((compatSet gadget α₀).filter fun y => S y = true).card : ℝ) := by
                simp [Finset.sum_boole]
      have h1 : ∑ y ∈ compatSet gadget α₁, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀)) =
          -(((compatSet gadget α₁).filter fun y => S y = true).card : ℝ) := by
        calc ∑ y ∈ compatSet gadget α₁, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀))
            = ∑ y ∈ compatSet gadget α₁, -(if S y = true then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun y hy => ?_
                rw [compatSet_update_eq_filter gadget α hi₀ true, Finset.mem_filter] at hy
                simp [hy.2, bitSign]
          _ = -(((compatSet gadget α₁).filter fun y => S y = true).card : ℝ) := by
                rw [Finset.sum_neg_distrib]; simp [Finset.sum_boole]
      rw [h0, h1]; ring
    rw [hq0_mul, hq1_mul, ← sub_div, ← hsum]
    unfold δ condCorr
    rw [inv_mul_eq_div]
  have h1_pos : 0 < 1 - |η| := sub_pos.mpr hη_lt
  have hp0 : 0 ≤ p := condProb_nonneg gadget α S
  have hp1 : p ≤ 1 := condProb_le_one gadget α S
  have hnum : |δ - η * p| ≤ |δ| + |η| := by
    calc |δ - η * p| ≤ |δ| + |η * p| := abs_sub δ (η * p)
      _ = |δ| + |η| * p := by rw [abs_mul, abs_of_nonneg hp0]
      _ ≤ |δ| + |η| * 1 := by gcongr
      _ = |δ| + |η| := by ring
  cases b
  · have hdenom_ge : 1 - |η| ≤ 1 + η := by linarith [neg_abs_le η]
    have hdenom_pos : 0 < 1 + η := lt_of_lt_of_le h1_pos hdenom_ge
    have hdiff : (1 + η) * (q₀ - p) = δ - η * p := by linarith [hp_eq, hδ_eq]
    have habs : |q₀ - p| = |δ - η * p| / (1 + η) := by
      rw [eq_div_iff (ne_of_gt hdenom_pos), ← abs_of_pos hdenom_pos, ← abs_mul, mul_comm, hdiff]
    change |q₀ - p| ≤ (|δ| + |η|) / (1 - |η|)
    rw [habs]
    calc |δ - η * p| / (1 + η) ≤ (|δ| + |η|) / (1 + η) := by gcongr
      _ ≤ (|δ| + |η|) / (1 - |η|) :=
          div_le_div_of_nonneg_left (by positivity) h1_pos hdenom_ge
  · have hdenom_ge : 1 - |η| ≤ 1 - η := by linarith [le_abs_self η]
    have hdenom_pos : 0 < 1 - η := lt_of_lt_of_le h1_pos hdenom_ge
    have hdiff : (1 - η) * (q₁ - p) = -(δ - η * p) := by linarith [hp_eq, hδ_eq]
    have habs : |q₁ - p| = |δ - η * p| / (1 - η) := by
      rw [eq_div_iff (ne_of_gt hdenom_pos), ← abs_of_pos hdenom_pos, ← abs_mul, mul_comm, hdiff,
        abs_neg]
    change |q₁ - p| ≤ (|δ| + |η|) / (1 - |η|)
    rw [habs]
    calc |δ - η * p| / (1 - η) ≤ (|δ| + |η|) / (1 - η) := by gcongr
      _ ≤ (|δ| + |η|) / (1 - |η|) :=
          div_le_div_of_nonneg_left (by positivity) h1_pos hdenom_ge

/-- Averaging bound for `condCorr`: if every fiber at fixed `y_{-i₀}` has single-block correlation
    bounded by `B`, then `|condCorr gadget α S i₀| ≤ B`. -/
theorem abs_condCorr_le_of_fiber_bound {N : ℕ} {Block : Type*} [Fintype Block] [Nonempty Block]
    (gadget : Block → Bool)
    (hsurj : ∀ b : Bool, ∃ z : Block, gadget z = b)
    (α : PartialAssign N) {i₀ : Fin N} (hi₀ : i₀ ∉ partialDom α)
    (S : (Fin N → Block) → Bool) {B : ℝ}
    (hfiber : ∀ y₀ ∈ compatSet gadget α,
      |((Fintype.card Block : ℝ)⁻¹) *
        ∑ z : Block, (if S (Function.update y₀ i₀ z) then (1 : ℝ) else 0) * bitSign (gadget z)| ≤ B) :
    |condCorr gadget α S i₀| ≤ B := by
  have hnone : α i₀ = none := by
    simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
      not_not] at hi₀
    exact hi₀
  have hBpos : (0 : ℝ) < (Fintype.card Block : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < ((compatSet gadget α).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatSet_nonempty gadget hsurj α))
  let restSet : Finset ({ i : Fin N // i ≠ i₀ } → Block) :=
    Finset.univ.filter fun r => ∀ i : { i : Fin N // i ≠ i₀ }, ∀ c, α i.1 = some c → gadget (r i) = c
  let mkY : Block → ({ i : Fin N // i ≠ i₀ } → Block) → (Fin N → Block) :=
    fun z r i => if h : i = i₀ then z else r ⟨i, h⟩
  let splitEquiv : (Fin N → Block) ≃ Block × ({ i : Fin N // i ≠ i₀ } → Block) :=
    { toFun := fun y => (y i₀, fun i => y i.1)
      invFun := fun p => mkY p.1 p.2
      left_inv := fun y => by funext i; by_cases h : i = i₀ <;> simp [mkY, h]
      right_inv := fun ⟨z, r⟩ => by
        ext
        · simp [mkY]
        · rename_i i; simp [mkY, i.2] }
  have hmap_eq : (compatSet gadget α).map splitEquiv.toEmbedding =
      (Finset.univ : Finset Block) ×ˢ restSet := by
    ext ⟨z, r⟩
    simp only [Finset.mem_map, compatSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_product, restSet]
    constructor
    · rintro ⟨y, hy, hpair⟩
      have h2 : (fun i : { i : Fin N // i ≠ i₀ } => y i.1) = r := congrArg Prod.snd hpair
      intro i c hc; rw [← h2]; exact hy i.1 c hc
    · intro hr
      refine ⟨mkY z r, ?_, splitEquiv.apply_symm_apply (z, r)⟩
      intro i c hc
      by_cases hEq : i = i₀
      · subst hEq; simp [hnone] at hc
      · have hval : mkY z r i = r ⟨i, hEq⟩ := dif_neg hEq
        rw [hval]; exact hr ⟨i, hEq⟩ c hc
  have hcard_eq : ((compatSet gadget α).card : ℝ) = (Fintype.card Block : ℝ) * (restSet.card : ℝ) := by
    have hc : (compatSet gadget α).card = Fintype.card Block * restSet.card := by
      rw [← Finset.card_map splitEquiv.toEmbedding, hmap_eq, Finset.card_product, Finset.card_univ]
    exact_mod_cast hc
  have hRpos : (0 : ℝ) < (restSet.card : ℝ) := by
    have : 0 < (Fintype.card Block : ℝ) * (restSet.card : ℝ) := hcard_eq ▸ hApos
    exact pos_of_mul_pos_right this hBpos.le
  have hsum_split :
      ∑ y ∈ compatSet gadget α, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀)) =
      ∑ r ∈ restSet, ∑ z : Block, (if S (mkY z r) then (1 : ℝ) else 0) * bitSign (gadget z) := by
    have h1 :
        ∑ y ∈ compatSet gadget α, (if S y then (1 : ℝ) else 0) * bitSign (gadget (y i₀)) =
        ∑ p ∈ (compatSet gadget α).map splitEquiv.toEmbedding,
          (if S (splitEquiv.symm p) then (1 : ℝ) else 0) * bitSign (gadget p.1) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsym : splitEquiv.symm (splitEquiv y) = y := splitEquiv.symm_apply_apply y
      simp only [Equiv.toEmbedding_apply, hsym]
      rfl
    rw [h1, hmap_eq, Finset.sum_product_right]
    rfl
  obtain ⟨z₀⟩ := ‹Nonempty Block›
  unfold condCorr
  rw [hsum_split, hcard_eq, mul_inv, mul_comm ((Fintype.card Block : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
  calc |(restSet.card : ℝ)⁻¹ * ∑ r ∈ restSet, ((Fintype.card Block : ℝ)⁻¹ *
          ∑ z : Block, (if S (mkY z r) then (1 : ℝ) else 0) * bitSign (gadget z))|
      = (restSet.card : ℝ)⁻¹ * |∑ r ∈ restSet, ((Fintype.card Block : ℝ)⁻¹ *
          ∑ z : Block, (if S (mkY z r) then (1 : ℝ) else 0) * bitSign (gadget z))| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
    _ ≤ (restSet.card : ℝ)⁻¹ * ∑ r ∈ restSet, |((Fintype.card Block : ℝ)⁻¹ *
          ∑ z : Block, (if S (mkY z r) then (1 : ℝ) else 0) * bitSign (gadget z))| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (restSet.card : ℝ)⁻¹ * ∑ _r ∈ restSet, B := by
          gcongr with r hr
          have hy0 : mkY z₀ r ∈ compatSet gadget α := by
            simp only [compatSet, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i c hc
            by_cases hEq : i = i₀
            · subst hEq; simp [hnone] at hc
            · have hval : mkY z₀ r i = r ⟨i, hEq⟩ := dif_neg hEq
              rw [hval]
              exact (Finset.mem_filter.mp hr).2 ⟨i, hEq⟩ c hc
          have hupd : ∀ z : Block, Function.update (mkY z₀ r) i₀ z = mkY z r := by
            intro z; funext i; by_cases hEq : i = i₀ <;> simp [mkY, hEq]
          simpa [hupd] using hfiber (mkY z₀ r) hy0
    _ = B := by
          simp [inv_mul_cancel_left₀ (ne_of_gt hRpos)]

/-! ### 4. Amortized Atserias–Dalmau Density Maintenance -/

/-- Restrict a partial assignment `α` to a subset `D ⊆ Fin N`. -/
def restrictTo {N : ℕ} (α : PartialAssign N) (D : Finset (Fin N)) : PartialAssign N :=
  fun i => if i ∈ D then α i else none

lemma partialDom_restrictTo {N : ℕ} (α : PartialAssign N) (D : Finset (Fin N)) :
    partialDom (restrictTo α D) = partialDom α ∩ D := by
  ext i
  rw [Finset.mem_inter, partialDom, partialDom, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, restrictTo]
  by_cases h : i ∈ D <;> simp [h]

lemma isRestriction_restrictTo {N : ℕ} (α : PartialAssign N) (D : Finset (Fin N)) :
    IsRestriction (restrictTo α D) α := by
  intro i hi
  simp only [restrictTo] at hi ⊢
  split_ifs at hi ⊢ with h
  · rfl
  · exact (hi rfl).elim

lemma condProb_restrict_drop_le {N : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (S : (Fin N → Block) → Bool) {Δ : ℝ}
    (hstep : ∀ (α : PartialAssign N) (i : Fin N), i ∉ partialDom α → ∀ b : Bool,
      |condProb gadget (Function.update α i (some b)) S - condProb gadget α S| ≤ Δ) :
    ∀ (k : ℕ) (α β : PartialAssign N),
      IsRestriction β α →
      (partialDom α \ partialDom β).card = k →
      condProb gadget α S - (k : ℝ) * Δ ≤ condProb gadget β S := by
  intro k
  induction k with
  | zero =>
    intro α β hres hcard
    have hdom : partialDom α ⊆ partialDom β := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hcard)
    have heq : β = α := by
      funext i
      by_cases h : β i = none
      · have hni : i ∉ partialDom β := by simp [partialDom, h]
        have hni' : i ∉ partialDom α := fun ha => hni (hdom ha)
        simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isSome_iff_ne_none, not_not] at hni'
        rw [h, hni']
      · exact hres i h
    subst heq
    simp
  | succ k ih =>
    intro α β hres hcard
    have hne : (partialDom α \ partialDom β).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i₀, hi₀⟩
    have hi₀_α : i₀ ∈ partialDom α := (Finset.mem_sdiff.mp hi₀).1
    have hi₀_β : i₀ ∉ partialDom β := (Finset.mem_sdiff.mp hi₀).2
    have hsome : ∃ b, α i₀ = some b := by
      simpa [partialDom, Option.isSome_iff_exists] using hi₀_α
    rcases hsome with ⟨b, hb⟩
    let α' : PartialAssign N := Function.update α i₀ none
    have hdom_α' : partialDom α' = (partialDom α).erase i₀ := by
      ext i
      simp only [partialDom, α', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases h : i = i₀
      · subst h; simp
      · simp [Function.update_of_ne h, h]
    have hni₀_α' : i₀ ∉ partialDom α' := by rw [hdom_α']; exact Finset.notMem_erase i₀ _
    have hupd : Function.update α' i₀ (some b) = α := by
      funext i
      by_cases h : i = i₀
      · subst h; simp [hb]
      · simp [α', Function.update_of_ne h]
    have h1 : |condProb gadget α S - condProb gadget α' S| ≤ Δ := by
      simpa [hupd] using hstep α' i₀ hni₀_α' b
    have hres' : IsRestriction β α' := by
      intro i hi
      have hne : i ≠ i₀ := fun heq => by
        subst heq
        apply hi₀_β
        simp [partialDom, Option.isSome_iff_ne_none, hi]
      rw [hres i hi]
      simp [α', Function.update_of_ne hne]
    have hsdiff : partialDom α' \ partialDom β = (partialDom α \ partialDom β).erase i₀ := by
      rw [hdom_α']
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hcard' : (partialDom α' \ partialDom β).card = k := by
      rw [hsdiff, Finset.card_erase_of_mem hi₀, hcard]
      omega
    have h2 := ih α' β hres' hcard'
    have h1' : condProb gadget α S - Δ ≤ condProb gadget α' S := by
      linarith [(abs_le.mp h1).2]
    push_cast
    linarith

lemma extend_ad_step_by_step {N D_AD : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool) (S : (Fin N → Block) → Bool) {Δ : ℝ}
    (ℋ : Set (PartialAssign N))
    (hext : ∀ α ∈ ℋ, (partialDom α).card < D_AD → ∀ i : Fin N, i ∉ partialDom α →
      ∃ β ∈ ℋ, partialDom β = insert i (partialDom α) ∧ ∀ j ∈ partialDom α, β j = α j)
    (hstep : ∀ (α : PartialAssign N) (i : Fin N), i ∉ partialDom α → ∀ b : Bool,
      |condProb gadget (Function.update α i (some b)) S - condProb gadget α S| ≤ Δ) :
    ∀ (k : ℕ) (α : PartialAssign N) (T : Finset (Fin N)),
      α ∈ ℋ →
      partialDom α ⊆ T →
      T.card ≤ D_AD →
      (T \ partialDom α).card = k →
      ∃ β ∈ ℋ, partialDom β = T ∧
        condProb gadget α S - (k : ℝ) * Δ ≤ condProb gadget β S := by
  intro k
  induction k with
  | zero =>
    intro α T hα hsub _ hcard
    have hTsub : T ⊆ partialDom α := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hcard)
    exact ⟨α, hα, Finset.Subset.antisymm hsub hTsub, by simp⟩
  | succ k ih =>
    intro α T hα hsub hTcard hcard
    have hne : (T \ partialDom α).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i₀, hi₀⟩
    have hi₀_T : i₀ ∈ T := (Finset.mem_sdiff.mp hi₀).1
    have hi₀_α : i₀ ∉ partialDom α := (Finset.mem_sdiff.mp hi₀).2
    have hlt : (partialDom α).card < D_AD := by
      have hss : partialDom α ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => hi₀_α (heq ▸ hi₀_T)⟩
      exact lt_of_lt_of_le (Finset.card_lt_card hss) hTcard
    rcases hext α hα hlt i₀ hi₀_α with ⟨α₁, hα₁, hdom₁, hagree⟩
    have hsome : ∃ b, α₁ i₀ = some b := by
      have hmem : i₀ ∈ partialDom α₁ := by rw [hdom₁]; exact Finset.mem_insert_self i₀ _
      simpa [partialDom, Option.isSome_iff_exists] using hmem
    rcases hsome with ⟨b, hb⟩
    have hα₁_eq : α₁ = Function.update α i₀ (some b) := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [hb]
      · rw [Function.update_of_ne hj]
        by_cases hjα : j ∈ partialDom α
        · exact hagree j hjα
        · have hj1 : j ∉ partialDom α₁ := by
            rw [hdom₁, Finset.mem_insert]; push Not; exact ⟨hj, hjα⟩
          simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.isSome_iff_ne_none, not_not] at hjα hj1
          rw [hj1, hjα]
    have h1 : |condProb gadget α₁ S - condProb gadget α S| ≤ Δ := by
      rw [hα₁_eq]; exact hstep α i₀ hi₀_α b
    have hsub₁ : partialDom α₁ ⊆ T := by
      rw [hdom₁]
      exact Finset.insert_subset_iff.mpr ⟨hi₀_T, hsub⟩
    have hsdiff₁ : T \ partialDom α₁ = (T \ partialDom α).erase i₀ := by
      rw [hdom₁]
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hcard₁ : (T \ partialDom α₁).card = k := by
      rw [hsdiff₁, Finset.card_erase_of_mem hi₀, hcard]; omega
    rcases ih α₁ T hα₁ hsub₁ hTcard hcard₁ with ⟨β, hβ, hdomβ, hprobβ⟩
    refine ⟨β, hβ, hdomβ, ?_⟩
    have h1' : condProb gadget α S - Δ ≤ condProb gadget α₁ S := by
      linarith [(abs_le.mp h1).1]
    push_cast
    linarith

/-- **Amortized Atserias–Dalmau Density Maintenance Theorem.**
    Shared by both Theorem 1.2(a) (`GroupFrege.lean`) and Theorem 1.2(b) (`LTFFrege.lean`). -/
theorem ad_density_lower_bound {N w0 D_AD : ℕ} {Block : Type*} [Fintype Block]
    (gadget : Block → Bool)
    (hsurj : ∀ b : Bool, ∃ z : Block, gadget z = b)
    {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set ((Fin N → Block) → Bool)}
    (hAD : HasBlockAxiomADFamily Φ w0 D_AD)
    (pf : FregeSpaceRefutation (fun (y : Fin N → Block) i => gadget (y i)) Φ 𝒞)
    (hax : pf.peakAxSpace * w0 ≤ D_AD)
    {Δ_step : ℝ} (hΔ : 0 ≤ Δ_step)
    (hcond : ∀ (t : Fin (pf.T + 1)) (α : PartialAssign N) (i : Fin N),
      i ∉ partialDom α → ∀ b : Bool,
      let S_t : (Fin N → Block) → Bool := fun y => decide (∀ D ∈ pf.derMem t, D y = true)
      |condProb gadget (Function.update α i (some b)) S_t - condProb gadget α S_t| ≤ Δ_step) :
    (1 : ℝ) ≤ (2 * (w0 : ℝ) * (pf.downloadCount : ℝ)) * Δ_step := by
  rcases hAD with ⟨hwidth, ℋ, hne, hcard, hdown, hsatAx, hext⟩
  let B : Fin (pf.T + 1) → Finset (Fin N) := fun t => (pf.axMem t).biUnion SemanticBlockAxiom.vars
  let S : Fin (pf.T + 1) → (Fin N → Block) → Bool :=
    fun t y => decide (∀ D ∈ pf.derMem t, D y = true)
  have hBcard : ∀ t, (B t).card ≤ D_AD := by
    intro t
    have h1 : (B t).card ≤ ∑ A ∈ pf.axMem t, A.vars.card := Finset.card_biUnion_le
    have h2 : ∑ A ∈ pf.axMem t, A.vars.card ≤ ∑ _A ∈ pf.axMem t, w0 :=
      Finset.sum_le_sum fun A hA => hwidth A (pf.hax_sub t A hA)
    have h3 : (pf.axMem t).card ≤ pf.peakAxSpace :=
      Finset.le_sup (f := fun s => (pf.axMem s).card) (Finset.mem_univ t)
    simp only [Finset.sum_const, smul_eq_mul] at h2
    calc (B t).card ≤ (pf.axMem t).card * w0 := h1.trans h2
      _ ≤ pf.peakAxSpace * w0 := Nat.mul_le_mul_right w0 h3
      _ ≤ D_AD := hax
  let dlBefore : ℕ → ℕ := fun k =>
    (Finset.univ.filter fun t : Fin pf.T => t.1 < k ∧ pf.isDownload t = true).card
  have hinv : ∀ (k : ℕ) (hk : k ≤ pf.T),
      ∃ α ∈ ℋ, partialDom α = B ⟨k, by omega⟩ ∧
        1 - (2 * (w0 : ℝ) * (dlBefore k : ℝ) - ((B ⟨k, by omega⟩).card : ℝ)) * Δ_step ≤
          condProb gadget α (S ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rcases hne with ⟨α_any, hα_any⟩
      let α₀ : PartialAssign N := fun _ => none
      have hα₀ : α₀ ∈ ℋ := hdown α_any hα_any α₀ (fun i hi => (hi rfl).elim)
      have hdom₀ : partialDom α₀ = ∅ := by ext i; simp [partialDom, α₀]
      have hB₀ : B 0 = ∅ := by simp [B, pf.hinit_ax]
      have hdl₀ : dlBefore 0 = 0 := by simp [dlBefore]
      have hprob₀ : condProb gadget α₀ (S 0) = 1 := by
        have hS0 : ∀ y, S 0 y = true := by intro y; simp [S, pf.hinit_der]
        unfold condProb
        rw [Finset.filter_true_of_mem (fun y _ => hS0 y)]
        have hpos : ((compatSet gadget α₀).card : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr (compatSet_nonempty gadget hsurj α₀)))
        exact div_self hpos
      refine ⟨α₀, hα₀, hdom₀.trans hB₀.symm, ?_⟩
      change 1 - (2 * (w0 : ℝ) * (dlBefore 0 : ℝ) - ((B 0).card : ℝ)) * Δ_step ≤
        condProb gadget α₀ (S 0)
      rw [hdl₀, hB₀, hprob₀]
      simp
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨α, hα, hdomα, hprobα⟩
      let t0 : Fin (pf.T + 1) := ⟨k, by omega⟩
      let t1 : Fin (pf.T + 1) := ⟨k + 1, by omega⟩
      have hstep := (pf.hstep ⟨k, by omega⟩).1
      have hdl_mono : dlBefore k ≤ dlBefore (k + 1) := by
        refine Finset.card_le_card fun t ht => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨by omega, ht.2⟩
      have hdl_step_eq : pf.isDownload ⟨k, by omega⟩ = true →
          dlBefore (k + 1) = dlBefore k + 1 := by
        intro hdl
        have heq : (Finset.univ.filter fun t : Fin pf.T => t.1 < k + 1 ∧ pf.isDownload t = true) =
            insert ⟨k, by omega⟩
              (Finset.univ.filter fun t : Fin pf.T => t.1 < k ∧ pf.isDownload t = true) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact Or.inr ⟨h1, hd⟩
            · exact Or.inl h2
          · rintro (heq | ⟨hlt, hd⟩)
            · have ht_eq : t = ⟨k, by omega⟩ := Fin.ext heq
              rw [ht_eq]
              exact ⟨Nat.lt_succ_self k, hdl⟩
            · exact ⟨by omega, hd⟩
        have hnotmem : (⟨k, by omega⟩ : Fin pf.T) ∉
            (Finset.univ.filter fun t : Fin pf.T => t.1 < k ∧ pf.isDownload t = true) := by
          simp
        simp only [dlBefore, heq, Finset.card_insert_of_notMem hnotmem]
      generalize hst0 : (pf.axMem t0, pf.derMem t0) = st0 at hstep
      generalize hst1 : (pf.axMem t1, pf.derMem t1) = st1 at hstep
      cases hstep with
      | eraseDerived 𝒜 𝒟 𝒟' hsub =>
        have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
        have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
        have hax_eq : pf.axMem t1 = pf.axMem t0 := hax1.trans hax0.symm
        have hder_sub : pf.derMem t1 ⊆ pf.derMem t0 := by rw [hder0, hder1]; exact hsub
        have hB_eq : B t1 = B t0 := by simp [B, hax_eq]
        have hprob_le : condProb gadget α (S t0) ≤ condProb gadget α (S t1) := by
          unfold condProb
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Nat.cast_le.mpr (Finset.card_le_card fun y hy => by
            simp only [Finset.mem_filter, S, decide_eq_true_eq] at hy ⊢
            exact ⟨hy.1, fun D hD => hy.2 D (hder_sub hD)⟩)
        refine ⟨α, hα, hdomα.trans hB_eq.symm, ?_⟩
        change 1 - (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t1).card : ℝ)) * Δ_step ≤
          condProb gadget α (S t1)
        rw [hB_eq]
        have hdl_r : (dlBefore k : ℝ) ≤ (dlBefore (k + 1) : ℝ) := Nat.cast_le.mpr hdl_mono
        have hmul : (2 * (w0 : ℝ) * (dlBefore k : ℝ) - ((B t0).card : ℝ)) * Δ_step ≤
            (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t0).card : ℝ)) * Δ_step := by
          apply mul_le_mul_of_nonneg_right _ hΔ
          have : (0 : ℝ) ≤ 2 * (w0 : ℝ) := by positivity
          nlinarith
        linarith
      | infer 𝒜 𝒟 L hsound =>
        have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
        have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
        have hax_eq : pf.axMem t1 = pf.axMem t0 := hax1.trans hax0.symm
        have hB_eq : B t1 = B t0 := by simp [B, hax_eq]
        have hprob_le : condProb gadget α (S t0) ≤ condProb gadget α (S t1) := by
          unfold condProb
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          refine Nat.cast_le.mpr (Finset.card_le_card fun y hy => ?_)
          simp only [Finset.mem_filter, S, decide_eq_true_eq] at hy ⊢
          refine ⟨hy.1, fun D hD => ?_⟩
          rw [hder1] at hD
          simp only [Finset.mem_insert] at hD
          rcases hD with rfl | hD'
          · refine hsound y ?_ ?_
            · intro A hA
              have hA' : A ∈ pf.axMem t0 := hax0.symm ▸ hA
              have hsubA : A.vars ⊆ partialDom α := by
                rw [hdomα]
                exact Finset.subset_biUnion_of_mem SemanticBlockAxiom.vars hA'
              have hy_compat : ∀ i b, α i = some b → gadget (y i) = b :=
                (Finset.mem_filter.mp hy.1).2
              exact hsatAx α hα A (pf.hax_sub t0 A hA') hsubA (fun i => gadget (y i)) hy_compat
            · intro D' hD'
              exact hy.2 D' (hder0.symm ▸ hD')
          · exact hy.2 D (hder0.symm ▸ hD')
        refine ⟨α, hα, hdomα.trans hB_eq.symm, ?_⟩
        change 1 - (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t1).card : ℝ)) * Δ_step ≤
          condProb gadget α (S t1)
        rw [hB_eq]
        have hdl_r : (dlBefore k : ℝ) ≤ (dlBefore (k + 1) : ℝ) := Nat.cast_le.mpr hdl_mono
        have hmul : (2 * (w0 : ℝ) * (dlBefore k : ℝ) - ((B t0).card : ℝ)) * Δ_step ≤
            (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t0).card : ℝ)) * Δ_step := by
          apply mul_le_mul_of_nonneg_right _ hΔ
          have : (0 : ℝ) ≤ 2 * (w0 : ℝ) := by positivity
          nlinarith
        linarith
      | eraseAxiom 𝒜 𝒜' 𝒟 hsub =>
        have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
        have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
        have hder_eq : pf.derMem t1 = pf.derMem t0 := hder1.trans hder0.symm
        have hS_eq : S t1 = S t0 := by funext y; simp [S, hder_eq]
        have hax_sub : pf.axMem t1 ⊆ pf.axMem t0 := by rw [hax0, hax1]; exact hsub
        have hB_sub : B t1 ⊆ B t0 := Finset.biUnion_subset_biUnion_of_subset_left _ hax_sub
        let β := restrictTo α (B t1)
        have hres : IsRestriction β α := isRestriction_restrictTo α (B t1)
        have hβ : β ∈ ℋ := hdown α hα β hres
        have hdomβ : partialDom β = B t1 := by
          rw [partialDom_restrictTo, hdomα, Finset.inter_eq_right.mpr hB_sub]
        have hdiff_card : (partialDom α \ partialDom β).card = (B t0).card - (B t1).card := by
          rw [hdomα, hdomβ, Finset.card_sdiff_of_subset hB_sub]
        have hdrop := condProb_restrict_drop_le gadget (S t0) (hcond t0)
          ((B t0).card - (B t1).card) α β hres hdiff_card
        have hcard_le : (B t1).card ≤ (B t0).card := Finset.card_le_card hB_sub
        have hsub_cast : (((B t0).card - (B t1).card : ℕ) : ℝ) = ((B t0).card : ℝ) - ((B t1).card : ℝ) :=
          Nat.cast_sub hcard_le
        rw [hsub_cast] at hdrop
        refine ⟨β, hβ, hdomβ, ?_⟩
        change 1 - (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t1).card : ℝ)) * Δ_step ≤
          condProb gadget β (S t1)
        rw [hS_eq]
        have hdl_r : (dlBefore k : ℝ) ≤ (dlBefore (k + 1) : ℝ) := Nat.cast_le.mpr hdl_mono
        have hmul : (2 * (w0 : ℝ) * (dlBefore k : ℝ)) * Δ_step ≤
            (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ)) * Δ_step := by
          apply mul_le_mul_of_nonneg_right _ hΔ
          have : (0 : ℝ) ≤ 2 * (w0 : ℝ) := by positivity
          nlinarith
        linarith
      | download A hA 𝒜 𝒟 =>
        have ⟨hax0, hder0⟩ := Prod.mk.inj hst0
        have ⟨hax1, hder1⟩ := Prod.mk.inj hst1
        have hder_eq : pf.derMem t1 = pf.derMem t0 := hder1.trans hder0.symm
        have hS_eq : S t1 = S t0 := by funext y; simp [S, hder_eq]
        have hax_ins : pf.axMem t1 = insert A (pf.axMem t0) := by rw [hax1, hax0]
        by_cases hAmem : A ∈ pf.axMem t0
        · have hax_eq : pf.axMem t1 = pf.axMem t0 := by
            rw [hax_ins, Finset.insert_eq_of_mem hAmem]
          have hB_eq : B t1 = B t0 := by simp [B, hax_eq]
          refine ⟨α, hα, hdomα.trans hB_eq.symm, ?_⟩
          change 1 - (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t1).card : ℝ)) * Δ_step ≤
            condProb gadget α (S t1)
          rw [hS_eq, hB_eq]
          have hdl_r : (dlBefore k : ℝ) ≤ (dlBefore (k + 1) : ℝ) := Nat.cast_le.mpr hdl_mono
          have hmul : (2 * (w0 : ℝ) * (dlBefore k : ℝ) - ((B t0).card : ℝ)) * Δ_step ≤
              (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t0).card : ℝ)) * Δ_step := by
            apply mul_le_mul_of_nonneg_right _ hΔ
            have : (0 : ℝ) ≤ 2 * (w0 : ℝ) := by positivity
            nlinarith
          linarith
        · have hdl_true : pf.isDownload ⟨k, by omega⟩ = true := by
            by_contra hf
            have hf' : pf.isDownload ⟨k, by omega⟩ = false := by
              cases h : pf.isDownload ⟨k, by omega⟩ <;> simp_all
            have hsub := (pf.hstep ⟨k, by omega⟩).2 hf'
            have : A ∈ pf.axMem t0 := hsub (hax_ins.symm ▸ Finset.mem_insert_self A _)
            exact hAmem this
          have hdl_inc : dlBefore (k + 1) = dlBefore k + 1 := hdl_step_eq hdl_true
          have hB_eq : B t1 = A.vars ∪ B t0 := by
            simp [B, hax_ins, Finset.biUnion_insert]
          have hB_sub : B t0 ⊆ B t1 := by rw [hB_eq]; exact Finset.subset_union_right
          have hsdiff_sub : B t1 \ B t0 ⊆ A.vars := by
            rw [hB_eq]
            intro i hi
            simp only [Finset.mem_sdiff, Finset.mem_union] at hi
            rcases hi.1 with h1 | h2
            · exact h1
            · exact (hi.2 h2).elim
          have hsdiff_le_w0 : (B t1 \ B t0).card ≤ w0 :=
            (Finset.card_le_card hsdiff_sub).trans (hwidth A hA)
          have hsdiff_card : (B t1 \ partialDom α).card = (B t1).card - (B t0).card := by
            rw [hdomα, Finset.card_sdiff_of_subset hB_sub]
          rcases extend_ad_step_by_step gadget (S t0) ℋ hext (hcond t0)
              ((B t1).card - (B t0).card) α (B t1) hα (hdomα.symm ▸ hB_sub) (hBcard t1) hsdiff_card
            with ⟨β, hβ, hdomβ, hprobβ⟩
          have hcard_le : (B t0).card ≤ (B t1).card := Finset.card_le_card hB_sub
          have hsub_cast : (((B t1).card - (B t0).card : ℕ) : ℝ) = ((B t1).card : ℝ) - ((B t0).card : ℝ) :=
            Nat.cast_sub hcard_le
          have hsdiff_r : ((B t1).card : ℝ) - ((B t0).card : ℝ) ≤ (w0 : ℝ) := by
            rw [← hsub_cast, ← Finset.card_sdiff_of_subset hB_sub]
            exact Nat.cast_le.mpr hsdiff_le_w0
          rw [hsub_cast] at hprobβ
          refine ⟨β, hβ, hdomβ, ?_⟩
          change 1 - (2 * (w0 : ℝ) * (dlBefore (k + 1) : ℝ) - ((B t1).card : ℝ)) * Δ_step ≤
            condProb gadget β (S t1)
          rw [hS_eq, hdl_inc]
          push_cast
          have hineq : 2 * (((B t1).card : ℝ) - ((B t0).card : ℝ)) * Δ_step ≤
              2 * (w0 : ℝ) * Δ_step := by
            apply mul_le_mul_of_nonneg_right _ hΔ
            linarith
          linarith
  rcases hinv pf.T le_rfl with ⟨α_T, _, _, hprob_T⟩
  have hS_T : ∀ y, S ⟨pf.T, Nat.lt_succ_self pf.T⟩ y = false := by
    intro y
    simp only [S, decide_eq_false_iff_not, not_forall]
    exact ⟨fun _ => false, pf.hfinal, by simp⟩
  have hprob0 : condProb gadget α_T (S ⟨pf.T, Nat.lt_succ_self pf.T⟩) = 0 := by
    unfold condProb
    have hempty : (compatSet gadget α_T).filter (fun y => S ⟨pf.T, Nat.lt_succ_self pf.T⟩ y = true) = ∅ := by
      ext y; simp [hS_T y]
    rw [hempty]; simp
  have hdl_T : dlBefore pf.T = pf.downloadCount := by
    unfold dlBefore FregeSpaceRefutation.downloadCount
    congr 1
    ext t
    simp [t.2]
  rw [hprob0, hdl_T] at hprob_T
  have hBT_nonneg : (0 : ℝ) ≤ ((B ⟨pf.T, Nat.lt_succ_self pf.T⟩).card : ℝ) * Δ_step := by positivity
  linarith

/-! ### 5. Giant-Component Atserias–Dalmau Family for Expander `Tseitin_2` -/

section ExpanderTseitinAD

variable {V : Type*} [Fintype V]

lemma sym2_exists_eq {α : Type*} (s : Sym2 α) : ∃ u w : α, s = s(u, w) :=
  Sym2.ind (fun u w => ⟨u, w, rfl⟩) s

/-- Edge boundary of `C` as a `Finset (EdgeType G)` (typed wrapper around `edgeBoundary G C`). -/
noncomputable def edgeBoundaryEdges (G : SimpleGraph V) (C : Finset V) : Finset (EdgeType G) :=
  Finset.univ.filter fun e => e.1 ∈ edgeBoundary G C

lemma card_edgeBoundaryEdges (G : SimpleGraph V) (C : Finset V) :
    (edgeBoundaryEdges G C).card = (edgeBoundary G C).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e1 _ e2 _ h
    exact Subtype.ext h
  · intro s hs
    have hs_edge : s ∈ G.edgeFinset := (Finset.mem_filter.mp hs).1
    exact ⟨⟨s, hs_edge⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

lemma mem_edgeBoundaryEdges_iff (G : SimpleGraph V) (C : Finset V) (e : EdgeType G) :
    e ∈ edgeBoundaryEdges G C ↔ ∃ u ∈ C, ∃ w ∉ C, e.1 = s(u, w) := by
  simp only [edgeBoundaryEdges, edgeBoundary, Finset.mem_filter, Finset.mem_univ, true_and, e.2]
  rcases sym2_exists_eq e.1 with ⟨a, b, hab⟩
  rw [hab]
  simp only [Sym2.lift_mk]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩
  · rintro ⟨u, hu, w, hw, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hw⟩
    · exact Or.inr ⟨hu, hw⟩

/-- Reachability component of vertex `v` in `G'`. -/
noncomputable def reachFinset (G' : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (G'.Reachable v)

/-- Set of all connected components of `G'` as a `Finset (Finset V)`. -/
noncomputable def compSet (G' : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (reachFinset G')

lemma mem_reachFinset {G' : SimpleGraph V} {u v : V} :
    u ∈ reachFinset G' v ↔ G'.Reachable v u := by
  simp [reachFinset]

lemma reachFinset_eq_of_mem {G' : SimpleGraph V} {u v : V} (h : u ∈ reachFinset G' v) :
    reachFinset G' u = reachFinset G' v := by
  rw [mem_reachFinset] at h
  ext w
  simp only [mem_reachFinset]
  exact ⟨fun hwu => h.trans hwu, fun hvw => h.symm.trans hvw⟩

lemma reachFinset_disjoint_or_eq (G' : SimpleGraph V) (u v : V) :
    reachFinset G' u = reachFinset G' v ∨ Disjoint (reachFinset G' u) (reachFinset G' v) := by
  by_cases h : G'.Reachable u v
  · exact Or.inl (reachFinset_eq_of_mem (mem_reachFinset.mpr h.symm))
  · refine Or.inr (Finset.disjoint_left.mpr fun w hwu hwv => ?_)
    rw [mem_reachFinset] at hwu hwv
    exact h (hwu.trans hwv.symm)

lemma compSet_pairwiseDisjoint (G' : SimpleGraph V) :
    (compSet G' : Set (Finset V)).PairwiseDisjoint id := by
  rintro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v, _, rfl⟩
  rcases reachFinset_disjoint_or_eq G' u v with heq | hdisj
  · exact (hne heq).elim
  · exact hdisj

lemma compSet_biUnion (G' : SimpleGraph V) :
    (compSet G').biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨reachFinset G' v, Finset.mem_image_of_mem _ (Finset.mem_univ v),
    mem_reachFinset.mpr (SimpleGraph.Reachable.refl v)⟩

lemma sum_card_compSet (G' : SimpleGraph V) :
    ∑ C ∈ compSet G', C.card = Fintype.card V := by
  change ∑ C ∈ compSet G', (id C).card = Fintype.card V
  rw [← Finset.card_biUnion (compSet_pairwiseDisjoint G'), compSet_biUnion, Finset.card_univ]

/-- Graph obtained from `G` by deleting all edges in `dom(α)` (via `eEquiv`). -/
def deleteAssigned {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N)
    (α : PartialAssign N) : SimpleGraph V :=
  G.deleteEdges { s : Sym2 V | ∃ e : EdgeType G, e.1 = s ∧ eEquiv e ∈ partialDom α }

/-- Every edge in `edgeBoundaryEdges G C` for a component `C ∈ compSet (deleteAssigned G eEquiv α)`
    must belong to `dom(α)`. -/
lemma edgeBoundaryEdges_subset_dom {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N)
    (α : PartialAssign N) {C : Finset V} (hC : C ∈ compSet (deleteAssigned G eEquiv α))
    {e : EdgeType G} (he : e ∈ edgeBoundaryEdges G C) :
    eEquiv e ∈ partialDom α := by
  rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
  rw [mem_edgeBoundaryEdges_iff] at he
  rcases he with ⟨u, huC, w, hwC, heuw⟩
  by_contra hnot
  have hadjG : G.Adj u w := SimpleGraph.mem_edgeFinset.mp (heuw ▸ e.2)
  have hadj' : (deleteAssigned G eEquiv α).Adj u w := by
    rw [deleteAssigned, SimpleGraph.deleteEdges_adj]
    refine ⟨hadjG, ?_⟩
    rintro ⟨e', he's, he'dom⟩
    have heq : e' = e := Subtype.ext (he's.trans heuw.symm)
    subst heq
    exact hnot he'dom
  rw [mem_reachFinset] at huC
  have hw_in : w ∈ reachFinset (deleteAssigned G eEquiv α) v₀ :=
    mem_reachFinset.mpr (huC.trans hadj'.reachable)
  exact hwC hw_in

/-- Giant-component existence: if `G` is an `η`-edge-expander and `|dom(α)| < η |V| / 2`,
    then `deleteAssigned G eEquiv α` has a connected component `C` with `2 * C.card > |V|`. -/
lemma exists_giant_component {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N)
    {η : ℝ} (hexp : IsEdgeExpander G η) (α : PartialAssign N)
    (hdom : ((partialDom α).card : ℝ) < (η * (Fintype.card V : ℝ)) / 2) :
    ∃ C ∈ compSet (deleteAssigned G eEquiv α), Fintype.card V < 2 * C.card := by
  by_contra hall
  push Not at hall
  have hsum_exp : η * (Fintype.card V : ℝ) ≤
      ∑ C ∈ compSet (deleteAssigned G eEquiv α), ((edgeBoundaryEdges G C).card : ℝ) := by
    calc η * (Fintype.card V : ℝ)
        = ∑ C ∈ compSet (deleteAssigned G eEquiv α), η * (C.card : ℝ) := by
            rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_compSet]
      _ ≤ ∑ C ∈ compSet (deleteAssigned G eEquiv α), ((edgeBoundary G C).card : ℝ) :=
            Finset.sum_le_sum fun C hC => hexp.2 C (hall C hC)
      _ = ∑ C ∈ compSet (deleteAssigned G eEquiv α), ((edgeBoundaryEdges G C).card : ℝ) := by
            refine Finset.sum_congr rfl fun C _ => by rw [card_edgeBoundaryEdges]
  have hdouble :
      ∑ C ∈ compSet (deleteAssigned G eEquiv α), (edgeBoundaryEdges G C).card ≤
      2 * (partialDom α).card := by
    let Edom : Finset (EdgeType G) := Finset.univ.filter fun e => eEquiv e ∈ partialDom α
    have hEdom_card : Edom.card = (partialDom α).card := by
      have hbi : Edom = (partialDom α).map eEquiv.symm.toEmbedding := by
        ext e
        simp [Edom]
      rw [hbi, Finset.card_map]
    rw [← hEdom_card]
    have hsub : ∀ C ∈ compSet (deleteAssigned G eEquiv α), edgeBoundaryEdges G C ⊆ Edom := by
      intro C hC e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, edgeBoundaryEdges_subset_dom G eEquiv α hC he⟩
    calc ∑ C ∈ compSet (deleteAssigned G eEquiv α), (edgeBoundaryEdges G C).card
        = ∑ C ∈ compSet (deleteAssigned G eEquiv α),
            ∑ e ∈ Edom, if e ∈ edgeBoundaryEdges G C then 1 else 0 := by
              refine Finset.sum_congr rfl fun C hC => ?_
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub C hC)]
              simp
      _ = ∑ e ∈ Edom, ∑ C ∈ compSet (deleteAssigned G eEquiv α),
            if e ∈ edgeBoundaryEdges G C then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ Edom, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            rcases sym2_exists_eq e.1 with ⟨u, w, heuw⟩
            have hsub2 : (compSet (deleteAssigned G eEquiv α)).filter (fun C => e ∈ edgeBoundaryEdges G C) ⊆
                {reachFinset (deleteAssigned G eEquiv α) u,
                 reachFinset (deleteAssigned G eEquiv α) w} := by
              intro C hC
              simp only [Finset.mem_filter] at hC
              rcases hC with ⟨hCmem, heC⟩
              rw [mem_edgeBoundaryEdges_iff] at heC
              rcases heC with ⟨a, haC, b, _, hab⟩
              have hpair : s(a, b) = s(u, w) := hab.symm.trans heuw
              rw [Sym2.eq_iff] at hpair
              rcases Finset.mem_image.mp hCmem with ⟨v₀, _, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (reachFinset_eq_of_mem haC).symm
              · exact Or.inr (reachFinset_eq_of_mem haC).symm
            rw [Finset.sum_boole]
            calc ((compSet (deleteAssigned G eEquiv α)).filter (fun C => e ∈ edgeBoundaryEdges G C)).card
                ≤ ({reachFinset (deleteAssigned G eEquiv α) u,
                    reachFinset (deleteAssigned G eEquiv α) w} : Finset (Finset V)).card :=
                  Finset.card_le_card hsub2
              _ ≤ 2 := Finset.card_le_two
      _ = 2 * Edom.card := by simp [mul_comm]
  have hdouble_r :
      ∑ C ∈ compSet (deleteAssigned G eEquiv α), ((edgeBoundaryEdges G C).card : ℝ) ≤
      2 * ((partialDom α).card : ℝ) := by
    exact_mod_cast hdouble
  linarith

/-- Residual charge parity (mod 2) of a vertex subset `C ⊆ V` under `α`. -/
noncomputable def residualCharge {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N)
    (σ : V → Bool) (α : PartialAssign N) (C : Finset V) : ℕ :=
  (C.filter fun v => σ v = true).card +
  ((edgeBoundaryEdges G C).filter fun e => α (eEquiv e) = some true).card

/-- For a partition of `C` into pairwise disjoint pieces `P : Finset (Finset V)` with
    `P.biUnion id = C`, if `α` agrees with `β` on `edgeBoundaryEdges G C`, then
    `residualCharge G eEquiv σ β C ≡ ∑ D ∈ P, residualCharge G eEquiv σ α D [MOD 2]`. -/
lemma residualCharge_partition_modEq {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N)
    (σ : V → Bool) (α β : PartialAssign N) (C : Finset V) (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hunion : P.biUnion id = C)
    (hagree : ∀ e ∈ edgeBoundaryEdges G C, β (eEquiv e) = α (eEquiv e)) :
    (residualCharge G eEquiv σ β C) % 2 =
    (∑ D ∈ P, residualCharge G eEquiv σ α D) % 2 := by
  have hσ : (C.filter fun v => σ v = true).card =
      ∑ D ∈ P, (D.filter fun v => σ v = true).card := by
    rw [← hunion, Finset.filter_biUnion, Finset.card_biUnion]
    · rfl
    · intro D₁ hD₁ D₂ hD₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj hD₁ hD₂ hne)
  let Etrue : Finset (EdgeType G) := Finset.univ.filter fun e => α (eEquiv e) = some true
  have hβ_edges : ((edgeBoundaryEdges G C).filter fun e => β (eEquiv e) = some true) =
      (edgeBoundaryEdges G C) ∩ Etrue := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, Etrue, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hβe⟩; exact ⟨he, (hagree e he).symm.trans hβe⟩
    · rintro ⟨he, hαe⟩; exact ⟨he, (hagree e he).trans hαe⟩
  have hα_edges : ∀ D ∈ P, ((edgeBoundaryEdges G D).filter fun e => α (eEquiv e) = some true) =
      (edgeBoundaryEdges G D) ∩ Etrue := by
    intro D _
    ext e
    simp [Etrue]
  have hcount : ∀ e : EdgeType G,
      ((P.filter fun D => e ∈ edgeBoundaryEdges G D).card) % 2 =
      if e ∈ edgeBoundaryEdges G C then 1 else 0 := by
    intro e
    rcases sym2_exists_eq e.1 with ⟨u, w, heuw⟩
    have hmem_bd : ∀ S : Finset V, e ∈ edgeBoundaryEdges G S ↔ (u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S) := by
      intro S
      rw [mem_edgeBoundaryEdges_iff]
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        have hpair : s(a, b) = s(u, w) := hab.symm.trans heuw
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
      · rintro (⟨hu, hw⟩ | ⟨hw, hu⟩)
        · exact ⟨u, hu, w, hw, heuw⟩
        · exact ⟨w, hw, u, hu, heuw.trans Sym2.eq_swap⟩
    by_cases huC : u ∈ C <;> by_cases hwC : w ∈ C
    · have hneC : e ∉ edgeBoundaryEdges G C := by rw [hmem_bd]; tauto
      rw [if_neg hneC]
      rw [← hunion, Finset.mem_biUnion] at huC hwC
      rcases huC with ⟨Du, hDuP, huDu⟩
      rcases hwC with ⟨Dw, hDwP, hwDw⟩
      by_cases hEqD : Du = Dw
      · subst hEqD
        have hempty : P.filter (fun D => e ∈ edgeBoundaryEdges G D) = ∅ := by
          ext D
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hDP hbd
          rw [hmem_bd] at hbd
          rcases hbd with ⟨huD, hwD⟩ | ⟨hwD, huD⟩
          · have : D = Du := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj hDP hDuP hne) huD huDu
            subst this; exact hwD hwDw
          · have : D = Du := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj hDP hDuP hne) hwD hwDw
            subst this; exact huD huDu
        rw [hempty]; simp
      · have hpairD : P.filter (fun D => e ∈ edgeBoundaryEdges G D) = {Du, Dw} := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hDP, hbd⟩
            rw [hmem_bd] at hbd
            rcases hbd with ⟨huD, _⟩ | ⟨hwD, _⟩
            · left; by_contra hne
              exact Finset.disjoint_left.mp (hdisj hDP hDuP hne) huD huDu
            · right; by_contra hne
              exact Finset.disjoint_left.mp (hdisj hDP hDwP hne) hwD hwDw
          · rintro (hEq | hEq)
            · subst hEq
              refine ⟨hDuP, (hmem_bd _).mpr (Or.inl ⟨huDu, ?_⟩)⟩
              exact fun hw => Finset.disjoint_left.mp (hdisj hDuP hDwP hEqD) hw hwDw
            · subst hEq
              refine ⟨hDwP, (hmem_bd _).mpr (Or.inr ⟨hwDw, ?_⟩)⟩
              exact fun hu => Finset.disjoint_left.mp (hdisj hDuP hDwP hEqD) huDu hu
        rw [hpairD, Finset.card_pair hEqD]
    · have heC : e ∈ edgeBoundaryEdges G C := (hmem_bd C).mpr (Or.inl ⟨huC, hwC⟩)
      rw [if_pos heC]
      rw [← hunion, Finset.mem_biUnion] at huC
      rcases huC with ⟨Du, hDuP, huDu⟩
      have hsing : P.filter (fun D => e ∈ edgeBoundaryEdges G D) = {Du} := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hDP, hbd⟩
          rw [hmem_bd] at hbd
          rcases hbd with ⟨huD, _⟩ | ⟨hwD, _⟩
          · by_contra hne
            exact Finset.disjoint_left.mp (hdisj hDP hDuP hne) huD huDu
          · exact (hwC (hunion ▸ Finset.mem_biUnion.mpr ⟨D, hDP, hwD⟩)).elim
        · intro hEq
          subst hEq
          refine ⟨hDuP, (hmem_bd _).mpr (Or.inl ⟨huDu, fun hw => ?_⟩)⟩
          exact hwC (hunion ▸ Finset.mem_biUnion.mpr ⟨_, hDuP, hw⟩)
      rw [hsing]; simp
    · have heC : e ∈ edgeBoundaryEdges G C := (hmem_bd C).mpr (Or.inr ⟨hwC, huC⟩)
      rw [if_pos heC]
      rw [← hunion, Finset.mem_biUnion] at hwC
      rcases hwC with ⟨Dw, hDwP, hwDw⟩
      have hsing : P.filter (fun D => e ∈ edgeBoundaryEdges G D) = {Dw} := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hDP, hbd⟩
          rw [hmem_bd] at hbd
          rcases hbd with ⟨huD, _⟩ | ⟨hwD, _⟩
          · exact (huC (hunion ▸ Finset.mem_biUnion.mpr ⟨D, hDP, huD⟩)).elim
          · by_contra hne
            exact Finset.disjoint_left.mp (hdisj hDP hDwP hne) hwD hwDw
        · intro hEq
          subst hEq
          refine ⟨hDwP, (hmem_bd _).mpr (Or.inr ⟨hwDw, fun hu => ?_⟩)⟩
          exact huC (hunion ▸ Finset.mem_biUnion.mpr ⟨_, hDwP, hu⟩)
      rw [hsing]; simp
    · have hneC : e ∉ edgeBoundaryEdges G C := by rw [hmem_bd]; tauto
      rw [if_neg hneC]
      have hempty : P.filter (fun D => e ∈ edgeBoundaryEdges G D) = ∅ := by
        ext D
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hDP hbd
        rw [hmem_bd] at hbd
        rcases hbd with ⟨huD, _⟩ | ⟨hwD, _⟩
        · exact huC (hunion ▸ Finset.mem_biUnion.mpr ⟨D, hDP, huD⟩)
        · exact hwC (hunion ▸ Finset.mem_biUnion.mpr ⟨D, hDP, hwD⟩)
      rw [hempty]; simp
  have hedge_mod :
      ((edgeBoundaryEdges G C).filter fun e => β (eEquiv e) = some true).card % 2 =
      (∑ D ∈ P, ((edgeBoundaryEdges G D).filter fun e => α (eEquiv e) = some true).card) % 2 := by
    rw [hβ_edges]
    have hsum_eq :
        ∑ D ∈ P, ((edgeBoundaryEdges G D).filter fun e => α (eEquiv e) = some true).card =
        ∑ e ∈ Etrue, (P.filter fun D => e ∈ edgeBoundaryEdges G D).card := by
      calc ∑ D ∈ P, ((edgeBoundaryEdges G D).filter fun e => α (eEquiv e) = some true).card
          = ∑ D ∈ P, ∑ e ∈ Etrue, if e ∈ edgeBoundaryEdges G D then 1 else 0 := by
              refine Finset.sum_congr rfl fun D hD => ?_
              rw [hα_edges D hD, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
              simp
        _ = ∑ e ∈ Etrue, ∑ D ∈ P, if e ∈ edgeBoundaryEdges G D then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ Etrue, (P.filter fun D => e ∈ edgeBoundaryEdges G D).card := by
              refine Finset.sum_congr rfl fun e _ => by simp [Finset.sum_boole]
    rw [hsum_eq]
    have hC_sum : ((edgeBoundaryEdges G C) ∩ Etrue).card =
        ∑ e ∈ Etrue, if e ∈ edgeBoundaryEdges G C then 1 else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]; simp
    rw [hC_sum, Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hcount e]
    split_ifs <;> simp
  unfold residualCharge
  rw [Finset.sum_add_distrib]
  omega

/-- Deleting one edge `s(u, w)` from `G'`: any walk from `a` to `b` in `G'` either stays in
    `G'' = G'.deleteEdges {s(u, w)}`, or hits `{u, w}` on both sides. -/
lemma walk_delete_one_edge {G' : SimpleGraph V} {u w : V} {a b : V}
    (p : G'.Walk a b) :
    (G'.deleteEdges {s(u, w)}).Reachable a b ∨
    (((G'.deleteEdges {s(u, w)}).Reachable a u ∨ (G'.deleteEdges {s(u, w)}).Reachable a w) ∧
     ((G'.deleteEdges {s(u, w)}).Reachable u b ∨ (G'.deleteEdges {s(u, w)}).Reachable w b)) := by
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x y z hxy q ih =>
    by_cases he : s(x, y) = s(u, w)
    · rw [Sym2.eq_iff] at he
      have hxu : (G'.deleteEdges {s(u, w)}).Reachable x u ∨ (G'.deleteEdges {s(u, w)}).Reachable x w := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (SimpleGraph.Reachable.refl _)
        · exact Or.inr (SimpleGraph.Reachable.refl _)
      have hyu : (G'.deleteEdges {s(u, w)}).Reachable u y ∨ (G'.deleteEdges {s(u, w)}).Reachable w y := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (SimpleGraph.Reachable.refl _)
        · exact Or.inl (SimpleGraph.Reachable.refl _)
      rcases ih with hyz | ⟨_, hzb⟩
      · refine Or.inr ⟨hxu, ?_⟩
        rcases hyu with h1 | h2
        · exact Or.inl (h1.trans hyz)
        · exact Or.inr (h2.trans hyz)
      · exact Or.inr ⟨hxu, hzb⟩
    · have hadj'' : (G'.deleteEdges {s(u, w)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, by simpa using he⟩
      rcases ih with hyz | ⟨hyuw, hzb⟩
      · exact Or.inl (hadj''.reachable.trans hyz)
      · refine Or.inr ⟨?_, hzb⟩
        rcases hyuw with h1 | h2
        · exact Or.inl (hadj''.reachable.trans h1)
        · exact Or.inr (hadj''.reachable.trans h2)

/-- **Giant-Component Atserias–Dalmau Family for Connected 3-Regular Expander `Tseitin_2`.**
    Zero cited hypotheses! Works for `D_AD = ⌈2 η N / 9⌉ - 1` on any connected `3`-regular
    `η`-edge-expander with `N = |EdgeType G| ≥ 6`. -/
theorem hasBlockAxiomADFamily_tseitin {N : ℕ}
    (G : SimpleGraph V) (hconn : G.Connected)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    {η : ℝ} (hexp : IsEdgeExpander G η)
    (σ : V → Bool) (hN : 6 ≤ N) (eEquiv : EdgeType G ≃ Fin N) :
    HasBlockAxiomADFamily (tseitinParityAxiomSet G eEquiv σ) 3
      (Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1) := by
  set D_AD : ℕ := Nat.ceil ((2 * η * (N : ℝ)) / 9) - 1
  have hhand : 3 * Fintype.card V = 2 * N := by
    have hdeg : ∀ v : V, G.degree v = 3 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hreg v using 2
      ext w; simp [SimpleGraph.mem_neighborFinset]
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h1 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      simp [hdeg, mul_comm]
    have h2 : G.edgeFinset.card = N := by
      calc G.edgeFinset.card = Fintype.card (EdgeType G) := (Fintype.card_coe G.edgeFinset).symm
        _ = Fintype.card (Fin N) := Fintype.card_congr eEquiv
        _ = N := Fintype.card_fin N
    omega
  have hVge4 : 4 ≤ Fintype.card V := by omega
  have hD_lt : (D_AD : ℝ) < (η * (Fintype.card V : ℝ)) / 2 := by
    have hpos : 0 < (2 * η * (N : ℝ)) / 9 := by
      have hη0 : 0 < η := hexp.1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    have hceil_pos : 1 ≤ Nat.ceil ((2 * η * (N : ℝ)) / 9) := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr hpos).ne'
    have hlt1 : (D_AD : ℝ) < (2 * η * (N : ℝ)) / 9 := by
      have hsub : (D_AD : ℝ) = (Nat.ceil ((2 * η * (N : ℝ)) / 9) : ℝ) - 1 := by
        simp only [D_AD, Nat.cast_sub hceil_pos, Nat.cast_one]
      rw [hsub]
      linarith [Nat.ceil_lt_add_one hpos.le]
    have hN_eq : (2 : ℝ) * (N : ℝ) = 3 * (Fintype.card V : ℝ) := by
      exact_mod_cast hhand.symm
    have hηVpos : 0 < η * (Fintype.card V : ℝ) := by
      have hη0 : 0 < η := hexp.1
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
      positivity
    have h29 : (2 * η * (N : ℝ)) / 9 = (η * (Fintype.card V : ℝ)) / 3 := by
      have : 2 * η * (N : ℝ) = η * (2 * (N : ℝ)) := by ring
      rw [this, hN_eq]; ring
    linarith
  have hwidth : ∀ A ∈ tseitinParityAxiomSet G eEquiv σ, A.vars.card ≤ 3 := by
    rintro A ⟨v, rfl⟩
    simp only [tseitinVertexAxiom]
    rw [Finset.card_image_of_injective _ eEquiv.injective]
    have hinc_card : (Finset.univ.filter (G.Adj v)).card = (incidentEdges G v).card := by
      refine Finset.card_bij (fun w hw => ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr
          (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
      · intro w _; simp [incidentEdges]
      · intro w1 hw1 w2 hw2 h
        have h1 : s(v, w1) = s(v, w2) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨_, rfl⟩ | ⟨_, hvw1⟩
        · rfl
        · exact ((Finset.mem_filter.mp hw1).2.ne hvw1.symm).elim
      · intro e he
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases sym2_exists_eq e.1 with ⟨a, b, hab⟩
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hab ▸ e.2)
        rw [hab, Sym2.mem_iff] at he
        rcases he with rfl | rfl
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩, Subtype.ext hab.symm⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hadj.symm⟩,
            Subtype.ext (hab.trans Sym2.eq_swap).symm⟩
    rw [← hinc_card, hreg v]
  let ℋ : Set (PartialAssign N) :=
    { α | (partialDom α).card ≤ D_AD ∧
          ∀ C ∈ compSet (deleteAssigned G eEquiv α),
            2 * C.card ≤ Fintype.card V →
            residualCharge G eEquiv σ α C % 2 = 0 }
  refine ⟨hwidth, ℋ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => none, by simp [partialDom], ?_⟩
    intro C hC hsmall
    have hG_eq : deleteAssigned G eEquiv (fun _ => none) = G := by
      ext u w; simp [deleteAssigned, partialDom]
    rw [hG_eq] at hC
    rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
    have hCuniv : reachFinset G v₀ = Finset.univ := by
      ext u; simp [mem_reachFinset, hconn v₀ u]
    rw [hCuniv, Finset.card_univ] at hsmall
    omega
  · exact fun α hα => hα.1
  · intro α hα β hres
    have hdom_sub : partialDom β ⊆ partialDom α := by
      intro i hi
      simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_ne_none] at hi ⊢
      rw [← hres i hi]; exact hi
    refine ⟨(Finset.card_le_card hdom_sub).trans hα.1, ?_⟩
    intro C hC hsmall
    let P : Finset (Finset V) :=
      (compSet (deleteAssigned G eEquiv α)).filter fun D => D ⊆ C
    have hle : deleteAssigned G eEquiv α ≤ deleteAssigned G eEquiv β := by
      intro u w hadj
      rw [deleteAssigned, SimpleGraph.deleteEdges_adj] at hadj ⊢
      refine ⟨hadj.1, fun ⟨e, hes, hdomβ⟩ => hadj.2 ⟨e, hes, hdom_sub hdomβ⟩⟩
    have hPdisj : (P : Set (Finset V)).PairwiseDisjoint id :=
      (compSet_pairwiseDisjoint _).subset (Finset.filter_subset _ _)
    have hPunion : P.biUnion id = C := by
      rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
      ext u
      simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_filter]
      constructor
      · rintro ⟨D, ⟨_, hDsub⟩, huD⟩; exact hDsub huD
      · intro huC
        refine ⟨reachFinset (deleteAssigned G eEquiv α) u,
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩,
          mem_reachFinset.mpr (SimpleGraph.Reachable.refl u)⟩
        intro w hw
        rw [mem_reachFinset] at huC hw ⊢
        exact huC.trans (hw.mono hle)
    have hagree : ∀ e ∈ edgeBoundaryEdges G C, β (eEquiv e) = α (eEquiv e) := by
      intro e he
      have hmemβ : eEquiv e ∈ partialDom β := edgeBoundaryEdges_subset_dom G eEquiv β hC he
      simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_ne_none] at hmemβ
      exact hres (eEquiv e) hmemβ
    rw [residualCharge_partition_modEq G eEquiv σ α β C P hPdisj hPunion hagree]
    rw [Finset.sum_nat_mod]
    have hzero : ∀ D ∈ P, residualCharge G eEquiv σ α D % 2 = 0 := by
      intro D hD
      simp only [P, Finset.mem_filter] at hD
      exact hα.2 D hD.1 (le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hD.2)) hsmall)
    rw [Finset.sum_eq_zero hzero]
    simp
  · rintro α hα A ⟨v, rfl⟩ hsub x hx
    have hviso : reachFinset (deleteAssigned G eEquiv α) v = {v} := by
      ext u
      simp only [mem_reachFinset, Finset.mem_singleton]
      constructor
      · intro hreach
        rcases hreach with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ w _ hvw _ =>
          exfalso
          rw [deleteAssigned, SimpleGraph.deleteEdges_adj] at hvw
          let e : EdgeType G := ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr hvw.1⟩
          have he_inc : e ∈ incidentEdges G v := by simp [incidentEdges, e]
          have he_dom : eEquiv e ∈ partialDom α :=
            hsub (Finset.mem_image_of_mem eEquiv he_inc)
          exact hvw.2 ⟨e, rfl, he_dom⟩
      · rintro rfl; exact SimpleGraph.Reachable.refl _
    have hsmall : 2 * ({v} : Finset V).card ≤ Fintype.card V := by simp; omega
    have hmemC : ({v} : Finset V) ∈ compSet (deleteAssigned G eEquiv α) :=
      hviso ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hres0 := hα.2 {v} hmemC hsmall
    have hbd_sing : edgeBoundaryEdges G {v} = incidentEdges G v := by
      ext e
      rw [mem_edgeBoundaryEdges_iff]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, b, _, hab⟩
        simp only [Finset.mem_singleton] at ha; subst ha
        rw [hab]; exact Sym2.mem_mk_left _ b
      · intro hv
        rcases sym2_exists_eq e.1 with ⟨a, b, hab⟩
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hab ▸ e.2)
        have hne : a ≠ b := hadj.ne
        rw [hab, Sym2.mem_iff] at hv
        rcases hv with h | h
        · subst h; exact ⟨_, Finset.mem_singleton_self _, b, by simp [hne.symm], hab⟩
        · subst h; exact ⟨_, Finset.mem_singleton_self _, a, by simp [hne], hab.trans Sym2.eq_swap⟩
    have hfilt_eq : ((edgeBoundaryEdges G {v}).filter fun e => α (eEquiv e) = some true) =
        ((incidentEdges G v).filter fun e => x (eEquiv e) = true) := by
      rw [hbd_sing]
      refine Finset.filter_congr fun e he => ?_
      have hdom : eEquiv e ∈ partialDom α := hsub (Finset.mem_image_of_mem eEquiv he)
      simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hdom
      rcases hdom with ⟨b, hb⟩
      have hxb := hx (eEquiv e) b hb
      rw [hb, hxb]
      simp
    simp only [residualCharge, hfilt_eq] at hres0
    simp only [tseitinVertexAxiom, decide_eq_true_eq]
    cases hσ : σ v
    · have hsing0 : ({v} : Finset V).filter (fun u => σ u = true) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp [hσ]
      rw [hsing0, Finset.card_empty, zero_add] at hres0
      simpa [hσ] using hres0
    · have hsing1 : ({v} : Finset V).filter (fun u => σ u = true) = {v} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact hσ
      rw [hsing1, Finset.card_singleton] at hres0
      simp only [hσ, ↓reduceIte]
      omega
  · intro α hα hlt i₀ hi₀
    let e₀ : EdgeType G := eEquiv.symm i₀
    have he₀_eq : eEquiv e₀ = i₀ := eEquiv.apply_symm_apply i₀
    rcases sym2_exists_eq e₀.1 with ⟨u, w, he₀uw⟩
    have hG'_adj : (deleteAssigned G eEquiv α).Adj u w := by
      rw [deleteAssigned, SimpleGraph.deleteEdges_adj]
      refine ⟨SimpleGraph.mem_edgeFinset.mp (he₀uw ▸ e₀.2), ?_⟩
      rintro ⟨e', he's, he'dom⟩
      have heq : e' = e₀ := Subtype.ext (he's.trans he₀uw.symm)
      subst heq
      rw [he₀_eq] at he'dom
      exact hi₀ he'dom
    let G' := deleteAssigned G eEquiv α
    let G'' := G'.deleteEdges {s(u, w)}
    have hG''_eq : ∀ b : Bool, deleteAssigned G eEquiv (Function.update α i₀ (some b)) = G'' := by
      intro b
      ext x y
      simp only [deleteAssigned, G'', G', SimpleGraph.deleteEdges_adj, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxy, hnot⟩
        refine ⟨⟨hxy, ?_⟩, ?_⟩
        · rintro ⟨e, hes, hdom⟩
          refine hnot ⟨e, hes, ?_⟩
          by_cases hEq : eEquiv e = i₀
          · simp [partialDom, hEq]
          · simp [partialDom, Function.update_of_ne hEq] at hdom ⊢
            exact hdom
        · intro heq
          refine hnot ⟨e₀, he₀uw.trans heq.symm, ?_⟩
          simp [partialDom, he₀_eq]
      · rintro ⟨⟨hxy, hnot1⟩, hneuw⟩
        refine ⟨hxy, ?_⟩
        rintro ⟨e, hes, hdom⟩
        by_cases hEq : eEquiv e = i₀
        · have he_eq : e = e₀ := eEquiv.injective (hEq.trans he₀_eq.symm)
          subst he_eq
          exact hneuw (hes.symm.trans he₀uw)
        · simp [partialDom, Function.update_of_ne hEq] at hdom
          exact hnot1 ⟨e, hes, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom⟩⟩
    have hdom_upd : ∀ b : Bool, partialDom (Function.update α i₀ (some b)) = insert i₀ (partialDom α) := by
      intro b
      ext j
      simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : j = i₀
      · subst h; simp
      · simp [Function.update_of_ne h, h]
    have hcard_upd : ∀ b : Bool, (partialDom (Function.update α i₀ (some b))).card ≤ D_AD := by
      intro b
      rw [hdom_upd b, Finset.card_insert_of_notMem hi₀]
      omega
    have hcomp_other : ∀ C ∈ compSet G'', u ∉ C → w ∉ C →
        C ∈ compSet G' ∧ e₀ ∉ edgeBoundaryEdges G C := by
      intro C hC huC hwC
      rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
      have heqC : reachFinset G'' v₀ = reachFinset G' v₀ := by
        ext x
        simp only [mem_reachFinset]
        constructor
        · exact fun h => h.mono (SimpleGraph.deleteEdges_le _)
        · rintro ⟨p⟩
          rcases walk_delete_one_edge p with h1 | ⟨h2, _⟩
          · exact h1
          · rcases h2 with hv0u | hv0w
            · exact (huC (mem_reachFinset.mpr hv0u)).elim
            · exact (hwC (mem_reachFinset.mpr hv0w)).elim
      refine ⟨heqC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀), ?_⟩
      rw [mem_edgeBoundaryEdges_iff]
      rintro ⟨a, ha, b, _, hab⟩
      have hpair : s(a, b) = s(u, w) := hab.symm.trans he₀uw
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huC ha
      · exact hwC ha
    have hres_unchanged : ∀ (b : Bool) (C : Finset V), e₀ ∉ edgeBoundaryEdges G C →
        residualCharge G eEquiv σ (Function.update α i₀ (some b)) C =
        residualCharge G eEquiv σ α C := by
      intro b C he₀C
      unfold residualCharge
      congr 1
      refine congrArg Finset.card (Finset.filter_congr fun e he => ?_)
      have hne : eEquiv e ≠ i₀ := fun heq => he₀C (eEquiv.injective (heq.trans he₀_eq.symm) ▸ he)
      simp [Function.update_of_ne hne]
    have hres_flip : ∀ (C : Finset V), e₀ ∈ edgeBoundaryEdges G C →
        residualCharge G eEquiv σ (Function.update α i₀ (some true)) C =
        residualCharge G eEquiv σ (Function.update α i₀ (some false)) C + 1 := by
      intro C he₀C
      unfold residualCharge
      have h1 : ((edgeBoundaryEdges G C).filter fun e =>
          Function.update α i₀ (some true) (eEquiv e) = some true) =
        insert e₀ ((edgeBoundaryEdges G C).filter fun e =>
          Function.update α i₀ (some false) (eEquiv e) = some true) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hEq : e = e₀
        · subst hEq; simp [he₀C, he₀_eq]
        · have hne : eEquiv e ≠ i₀ := fun h => hEq (eEquiv.injective (h.trans he₀_eq.symm))
          simp [hEq, Function.update_of_ne hne]
      have hnot : e₀ ∉ ((edgeBoundaryEdges G C).filter fun e =>
          Function.update α i₀ (some false) (eEquiv e) = some true) := by
        simp [he₀_eq]
      rw [h1, Finset.card_insert_of_notMem hnot]
      omega
    by_cases hconn_uw : G''.Reachable u w
    · refine ⟨Function.update α i₀ (some false), ⟨hcard_upd false, ?_⟩, hdom_upd false,
        fun j hj => Function.update_of_ne (fun heq => hi₀ (by rw [← heq]; exact hj)) _ _⟩
      rw [hG''_eq false]
      intro C hC hsmall
      have hC_G' : C ∈ compSet G' ∧ e₀ ∉ edgeBoundaryEdges G C := by
        rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
        have heqC : reachFinset G'' v₀ = reachFinset G' v₀ := by
          ext x
          simp only [mem_reachFinset]
          constructor
          · exact fun h => h.mono (SimpleGraph.deleteEdges_le _)
          · rintro ⟨p⟩
            rcases walk_delete_one_edge p with h1 | ⟨h2, h3⟩
            · exact h1
            · rcases h2 with hv0u | hv0w <;> rcases h3 with hux | hwx
              · exact hv0u.trans hux
              · exact (hv0u.trans hconn_uw).trans hwx
              · exact (hv0w.trans hconn_uw.symm).trans hux
              · exact hv0w.trans hwx
        refine ⟨heqC ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀), ?_⟩
        rw [mem_edgeBoundaryEdges_iff]
        rintro ⟨a, ha, b, hb, hab⟩
        have hpair : s(a, b) = s(u, w) := hab.symm.trans he₀uw
        rw [Sym2.eq_iff] at hpair
        rw [mem_reachFinset] at ha
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hb (mem_reachFinset.mpr (ha.trans hconn_uw))
        · exact hb (mem_reachFinset.mpr (ha.trans hconn_uw.symm))
      rw [hres_unchanged false C hC_G'.2]
      exact hα.2 C hC_G'.1 hsmall
    · let A := reachFinset G'' u
      let B := reachFinset G'' w
      have hdisjAB : Disjoint A B := by
        rcases reachFinset_disjoint_or_eq G'' u w with heq | hdisj
        · exfalso
          have : w ∈ reachFinset G'' u := heq ▸ mem_reachFinset.mpr (SimpleGraph.Reachable.refl w)
          exact hconn_uw (mem_reachFinset.mp this)
        · exact hdisj
      have hAB_union : A ∪ B = reachFinset G' u := by
        ext x
        simp only [Finset.mem_union, A, B, mem_reachFinset]
        constructor
        · rintro (hux | hwx)
          · exact hux.mono (SimpleGraph.deleteEdges_le _)
          · exact hG'_adj.reachable.trans (hwx.mono (SimpleGraph.deleteEdges_le _))
        · rintro ⟨p⟩
          rcases walk_delete_one_edge p with h1 | ⟨_, h3⟩
          · exact Or.inl h1
          · exact h3
      have he₀_A : e₀ ∈ edgeBoundaryEdges G A := by
        rw [mem_edgeBoundaryEdges_iff]
        refine ⟨u, mem_reachFinset.mpr (SimpleGraph.Reachable.refl u), w, ?_, he₀uw⟩
        intro hwA; exact hconn_uw (mem_reachFinset.mp hwA)
      have he₀_B : e₀ ∈ edgeBoundaryEdges G B := by
        rw [mem_edgeBoundaryEdges_iff]
        refine ⟨w, mem_reachFinset.mpr (SimpleGraph.Reachable.refl w), u, ?_, he₀uw.trans Sym2.eq_swap⟩
        intro huB; exact hconn_uw (mem_reachFinset.mp huB).symm
      have hnot_both_small_when_big :
          Fintype.card V < 2 * (reachFinset G' u).card →
          Fintype.card V < 2 * A.card ∨ Fintype.card V < 2 * B.card := by
        intro hbig
        have hdom_lt : ((partialDom (Function.update α i₀ (some false))).card : ℝ) <
            (η * (Fintype.card V : ℝ)) / 2 :=
          lt_of_le_of_lt (Nat.cast_le.mpr (hcard_upd false)) hD_lt
        rcases exists_giant_component G eEquiv hexp (Function.update α i₀ (some false)) hdom_lt
          with ⟨Cbig, hCbig, hCbig_card⟩
        rw [hG''_eq false] at hCbig
        by_cases huC : u ∈ Cbig
        · rcases Finset.mem_image.mp hCbig with ⟨v₀, _, rfl⟩
          have : reachFinset G'' v₀ = A := (reachFinset_eq_of_mem huC).symm
          rw [this] at hCbig_card
          exact Or.inl hCbig_card
        · by_cases hwC : w ∈ Cbig
          · rcases Finset.mem_image.mp hCbig with ⟨v₀, _, rfl⟩
            have : reachFinset G'' v₀ = B := (reachFinset_eq_of_mem hwC).symm
            rw [this] at hCbig_card
            exact Or.inr hCbig_card
          · exfalso
            have hCbig_G' := (hcomp_other Cbig hCbig huC hwC).1
            have hdisj_big : Disjoint Cbig (reachFinset G' u) := by
              rcases Finset.mem_image.mp hCbig_G' with ⟨v₀, _, hCbig_eq⟩
              rcases reachFinset_disjoint_or_eq G' v₀ u with heq | hdisj
              · exfalso
                have hu_in : u ∈ reachFinset G' v₀ :=
                  heq ▸ mem_reachFinset.mpr (SimpleGraph.Reachable.refl u)
                exact huC (hCbig_eq ▸ hu_in)
              · exact hCbig_eq ▸ hdisj
            have hsum_le : Cbig.card + (reachFinset G' u).card ≤ Fintype.card V := by
              rw [← Finset.card_union_of_disjoint hdisj_big]
              exact Finset.card_le_univ _
            omega
      have hchoose_b : ∀ (T : Finset V), e₀ ∈ edgeBoundaryEdges G T →
          ∃ b : Bool, residualCharge G eEquiv σ (Function.update α i₀ (some b)) T % 2 = 0 := by
        intro T he₀T
        by_cases h0 : residualCharge G eEquiv σ (Function.update α i₀ (some false)) T % 2 = 0
        · exact ⟨false, h0⟩
        · refine ⟨true, ?_⟩
          rw [hres_flip T he₀T]
          omega
      have hex_b : ∃ b : Bool,
          (2 * A.card ≤ Fintype.card V →
            residualCharge G eEquiv σ (Function.update α i₀ (some b)) A % 2 = 0) ∧
          (2 * B.card ≤ Fintype.card V →
            residualCharge G eEquiv σ (Function.update α i₀ (some b)) B % 2 = 0) := by
        by_cases hA_sm : 2 * A.card ≤ Fintype.card V
        · rcases hchoose_b A he₀_A with ⟨b, hbA⟩
          refine ⟨b, fun _ => hbA, fun hB_sm => ?_⟩
          have hAB_sm : 2 * (reachFinset G' u).card ≤ Fintype.card V := by
            by_contra hbig
            push Not at hbig
            rcases hnot_both_small_when_big hbig with h1 | h2 <;> omega
          have hAB_even : residualCharge G eEquiv σ α (reachFinset G' u) % 2 = 0 :=
            hα.2 (reachFinset G' u) (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hAB_sm
          have hneAB : A ≠ B := fun heq => by
            have hwA : w ∈ A := by
              rw [heq]; exact mem_reachFinset.mpr (SimpleGraph.Reachable.refl w)
            exact hconn_uw (mem_reachFinset.mp hwA)
          have hPdisj : (({A, B} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
            intro X hX Y hY hne
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hX hY
            rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
            · exact (hne rfl).elim
            · exact hdisjAB
            · exact hdisjAB.symm
            · exact (hne rfl).elim
          have hPunion : ({A, B} : Finset (Finset V)).biUnion id = reachFinset G' u := by
            simp [hAB_union]
          have hagree : ∀ e ∈ edgeBoundaryEdges G (reachFinset G' u),
              α (eEquiv e) = Function.update α i₀ (some b) (eEquiv e) := by
            intro e he
            have hne : eEquiv e ≠ i₀ := by
              intro hEq
              have he_eq : e = e₀ := eEquiv.injective (hEq.trans he₀_eq.symm)
              subst he_eq
              rw [mem_edgeBoundaryEdges_iff] at he
              rcases he with ⟨a, _, c, hc, hac⟩
              have hpair : s(a, c) = s(u, w) := hac.symm.trans he₀uw
              rw [Sym2.eq_iff] at hpair
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hc (mem_reachFinset.mpr hG'_adj.reachable)
              · exact hc (mem_reachFinset.mpr (SimpleGraph.Reachable.refl _))
            rw [Function.update_of_ne hne]
          have hmod := residualCharge_partition_modEq G eEquiv σ
            (Function.update α i₀ (some b)) α (reachFinset G' u) {A, B} hPdisj hPunion hagree
          rw [Finset.sum_pair hneAB] at hmod
          omega
        · rcases hchoose_b B he₀_B with ⟨b, hbB⟩
          exact ⟨b, fun h => (hA_sm h).elim, fun _ => hbB⟩
      rcases hex_b with ⟨b, hbA, hbB⟩
      refine ⟨Function.update α i₀ (some b), ⟨hcard_upd b, ?_⟩, hdom_upd b,
        fun j hj => Function.update_of_ne (fun heq => hi₀ (by rw [← heq]; exact hj)) _ _⟩
      rw [hG''_eq b]
      intro C hC hsmall
      by_cases huC : u ∈ C
      · rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
        have hCA : reachFinset G'' v₀ = A := (reachFinset_eq_of_mem huC).symm
        rw [hCA] at hsmall ⊢
        exact hbA hsmall
      · by_cases hwC : w ∈ C
        · rcases Finset.mem_image.mp hC with ⟨v₀, _, rfl⟩
          have hCB : reachFinset G'' v₀ = B := (reachFinset_eq_of_mem hwC).symm
          rw [hCB] at hsmall ⊢
          exact hbB hsmall
        · have hoth := hcomp_other C hC huC hwC
          rw [hres_unchanged b C hoth.2]
          exact hα.2 C hoth.1 hsmall

end ExpanderTseitinAD

/-! ### 6. Space-Tracked Syntactic `PC / 𝔽_2` Running-Accumulator Refutation -/

/-- Sum of `tseitinGIPPoly G σ r0 K v` over all vertices `v : V` equals `1` in `𝔽_2[y]`
    whenever `IsOddCharge σ`. -/
lemma sum_tseitinGIPPoly_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (hσ : IsOddCharge σ) (r0 K : ℕ) :
    ∑ v : V, tseitinGIPPoly G σ r0 K v = 1 := by
  unfold tseitinGIPPoly
  rw [Finset.sum_sub_distrib]
  have hedge_zero :
      ∑ v : V, ∑ e ∈ incidentEdges G v, ∑ j : Fin K, ∏ a : Fin r0,
        (MvPolynomial.X (e, a, j) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)) = 0 := by
    let term : EdgeType G → MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2) :=
      fun e => ∑ j : Fin K, ∏ a : Fin r0, MvPolynomial.X (e, a, j)
    calc ∑ v : V, ∑ e ∈ incidentEdges G v, term e
        = ∑ v : V, ∑ e : EdgeType G, if v ∈ e.1 then term e else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]; rfl
      _ = ∑ e : EdgeType G, ∑ v : V, if v ∈ e.1 then term e else 0 := Finset.sum_comm
      _ = ∑ e : EdgeType G, (2 : ℕ) • term e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rcases sym2_exists_eq e.1 with ⟨u, w, heuw⟩
            have hadj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp (heuw ▸ e.2)
            have hne : u ≠ w := hadj.ne
            have hfilt : (Finset.univ.filter fun v : V => v ∈ e.1) = {u, w} := by
              ext v; simp [heuw, Sym2.mem_iff]
            rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne, two_nsmul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            have h2 : ((2 : ℕ) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)) = 0 := by
              rw [← map_natCast MvPolynomial.C 2]
              have hz : ((2 : ℕ) : ZMod 2) = 0 := rfl
              rw [hz, map_zero]
            rw [nsmul_eq_mul, h2, zero_mul]
  have hconst_one :
      ∑ v : V, MvPolynomial.C (if σ v then (1 : ZMod 2) else 0) =
      (1 : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2)) := by
    rw [← map_sum]
    have hsum_z2 : (∑ v : V, if σ v then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_boole]
      rcases hσ with ⟨k, hk⟩
      rw [hk]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    rw [hsum_z2, map_one]
  rw [hedge_zero, hconst_one, zero_sub]
  rw [← map_one MvPolynomial.C, ← map_neg]
  congr 1

/-- Generic running-accumulator syntactic `PC / 𝔽_2` refutation for any sequence `f : Fin n → MvPolynomial X (ZMod 2)`
    summing to `1`, with degree `≤ r0` and all supports inside a finite set `allMons`. -/
lemma running_accumulator_pc_refutation {X : Type*} {n r0 : ℕ} (hn : 1 ≤ n)
    (f : Fin n → MvPolynomial X (ZMod 2))
    (hsum : ∑ j : Fin n, f j = 1)
    (hdeg : ∀ j : Fin n, (f j).totalDegree ≤ r0)
    (allMons : Finset (X →₀ ℕ))
    (hsupp : ∀ j : Fin n, (f j).support ⊆ allMons) :
    ∃ pf_pc : PCMod2SpaceRefutation (Set.range f),
      pf_pc.deg ≤ r0 ∧ pf_pc.lineSpace ≤ 3 ∧
      pf_pc.monomialOccs ≤ (3 * (n - 1) + 1) * allMons.card := by
  let acc : ℕ → MvPolynomial X (ZMod 2) := fun m =>
    ∑ j : Fin n, if j.1 < m then f j else 0
  have hacc_1 : acc 1 = f ⟨0, hn⟩ := by
    unfold acc
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ j.1 < 1 := by
        intro h; apply hj; apply Fin.ext; change j.1 = 0; omega
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hacc_succ : ∀ m (hm : m < n), acc (m + 1) = acc m + f ⟨m, hm⟩ := by
    intro m hm
    unfold acc
    have hsplit : ∀ j : Fin n,
        (if j.1 < m + 1 then f j else 0) =
        (if j.1 < m then f j else 0) + (if j = ⟨m, hm⟩ then f j else 0) := by
      intro j
      by_cases h1 : j.1 < m
      · have hne : j ≠ ⟨m, hm⟩ := fun h => by
          have hv : j.1 = m := congrArg Fin.val h
          omega
        simp [h1, hne, show j.1 < m + 1 by omega]
      · by_cases h2 : j = ⟨m, hm⟩
        · subst h2; simp
        · have hnot : ¬ j.1 < m + 1 := by
            intro h; apply h2; apply Fin.ext; change j.1 = m; omega
          simp [h1, h2, hnot]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hacc_n : acc n = 1 := by
    have h1 : acc n = ∑ j : Fin n, f j :=
      Finset.sum_congr rfl fun j _ => by simp [j.2]
    rw [h1, hsum]
  have hdeg_acc : ∀ m, (acc m).totalDegree ≤ r0 := by
    intro m
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    split_ifs
    · exact hdeg j
    · simp
  have hsupp_acc : ∀ m, (acc m).support ⊆ allMons := by
    intro m d hd
    have h1 := MvPolynomial.support_sum hd
    rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
    split_ifs at hj
    · exact hsupp j hj
    · simp at hj
  let T := 3 * (n - 1) + 1
  let memFn : ℕ → Finset (MvPolynomial X (ZMod 2)) := fun k =>
    if k = 0 then ∅
    else
      let q := (k - 1) / 3
      let r := (k - 1) % 3
      if r = 0 then {acc (q + 1)}
      else if r = 1 then
        if h : q + 1 < n then insert (f ⟨q + 1, h⟩) {acc (q + 1)} else {acc (q + 1)}
      else
        if h : q + 1 < n then
          insert (acc (q + 2)) (insert (f ⟨q + 1, h⟩) {acc (q + 1)})
        else {acc (q + 1)}
  let occsFn : ℕ → ℕ := fun k =>
    if k = 0 then (f ⟨0, hn⟩).support.card
    else
      let q := (k - 1) / 3
      let r := (k - 1) % 3
      if r = 0 then
        if h : q + 1 < n then (f ⟨q + 1, h⟩).support.card else 0
      else if r = 1 then (acc (q + 2)).support.card
      else 0
  have hmem_0 : memFn 0 = ∅ := by simp [memFn]
  have hmem_3q1 : ∀ q, memFn (3 * q + 1) = {acc (q + 1)} := by
    intro q
    have hne : 3 * q + 1 ≠ 0 := by omega
    have hdiv : (3 * q + 1 - 1) / 3 = q := by omega
    have hmod : (3 * q + 1 - 1) % 3 = 0 := by omega
    simp only [memFn, hne, ↓reduceIte, hdiv, hmod]
  have hmem_3q2 : ∀ q (hq : q + 1 < n),
      memFn (3 * q + 2) = insert (f ⟨q + 1, hq⟩) {acc (q + 1)} := by
    intro q hq
    have hne : 3 * q + 2 ≠ 0 := by omega
    have hdiv : (3 * q + 2 - 1) / 3 = q := by omega
    have hmod : (3 * q + 2 - 1) % 3 = 1 := by omega
    simp only [memFn, hne, ↓reduceIte, hdiv, hmod, one_ne_zero, hq, dite_true]
  have hmem_3q3 : ∀ q (hq : q + 1 < n),
      memFn (3 * q + 3) = insert (acc (q + 2)) (insert (f ⟨q + 1, hq⟩) {acc (q + 1)}) := by
    intro q hq
    have hne : 3 * q + 3 ≠ 0 := by omega
    have hdiv : (3 * q + 3 - 1) / 3 = q := by omega
    have hmod : (3 * q + 3 - 1) % 3 = 2 := by omega
    simp only [memFn, hne, ↓reduceIte, hdiv, hmod, hq, dite_true, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff]
  have hstep : ∀ t : Fin T, PCMod2SpaceStep (Set.range f) (memFn t.1) (memFn (t.1 + 1)) (occsFn t.1) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rw [ht0, hmem_0]
      change PCMod2SpaceStep (Set.range f) ∅ (memFn (3 * 0 + 1)) (occsFn 0)
      rw [hmem_3q1 0]
      have hoc : occsFn 0 = (f ⟨0, hn⟩).support.card := by simp [occsFn]
      have hins : insert (f ⟨0, hn⟩) (∅ : Finset (MvPolynomial X (ZMod 2))) = {f ⟨0, hn⟩} := by
        ext x; simp
      rw [hoc, zero_add, hacc_1, ← hins]
      exact PCMod2SpaceStep.download ∅ (f ⟨0, hn⟩) ⟨⟨0, hn⟩, rfl⟩
    · set q := (t.1 - 1) / 3
      set r := (t.1 - 1) % 3
      have hq_lt : q + 1 < n := by have := t.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr | hr | hr
      · have htk : t.1 = 3 * q + 1 := by omega
        have hoc : occsFn (3 * q + 1) = (f ⟨q + 1, hq_lt⟩).support.card := by
          have hne : 3 * q + 1 ≠ 0 := by omega
          have hdiv : (3 * q + 1 - 1) / 3 = q := by omega
          have hmod : (3 * q + 1 - 1) % 3 = 0 := by omega
          simp only [occsFn, hne, ↓reduceIte, hdiv, hmod, hq_lt, dite_true]
        rw [htk, hmem_3q1 q, show 3 * q + 1 + 1 = 3 * q + 2 by omega, hmem_3q2 q hq_lt, hoc]
        exact PCMod2SpaceStep.download _ _ ⟨⟨q + 1, hq_lt⟩, rfl⟩
      · have htk : t.1 = 3 * q + 2 := by omega
        have hoc : occsFn (3 * q + 2) = (acc (q + 2)).support.card := by
          have hne : 3 * q + 2 ≠ 0 := by omega
          have hdiv : (3 * q + 2 - 1) / 3 = q := by omega
          have hmod : (3 * q + 2 - 1) % 3 = 1 := by omega
          simp only [occsFn, hne, ↓reduceIte, hdiv, hmod, one_ne_zero]
        rw [htk, hmem_3q2 q hq_lt, show 3 * q + 2 + 1 = 3 * q + 3 by omega, hmem_3q3 q hq_lt, hoc]
        have hsum_step : acc (q + 2) = acc (q + 1) + f ⟨q + 1, hq_lt⟩ := hacc_succ (q + 1) hq_lt
        rw [hsum_step]
        exact PCMod2SpaceStep.addLine _ (acc (q + 1)) (f ⟨q + 1, hq_lt⟩)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.mem_insert_self _ _)
      · have htk : t.1 = 3 * q + 3 := by omega
        have hoc : occsFn (3 * q + 3) = 0 := by
          have hne : 3 * q + 3 ≠ 0 := by omega
          have hdiv : (3 * q + 3 - 1) / 3 = q := by omega
          have hmod : (3 * q + 3 - 1) % 3 = 2 := by omega
          simp only [occsFn, hne, ↓reduceIte, hdiv, hmod, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        rw [htk, hmem_3q3 q hq_lt, show 3 * q + 3 + 1 = 3 * (q + 1) + 1 by omega,
          hmem_3q1 (q + 1), hoc]
        exact PCMod2SpaceStep.erase _ _ (fun x hx => by
          rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_insert_self _ _)
  let pf_pc : PCMod2SpaceRefutation (Set.range f) :=
    { T := T
      mem := fun t => memFn t.1
      stepOccs := fun t => occsFn t.1
      hinit := hmem_0
      hfinal := by
        change (1 : MvPolynomial X (ZMod 2)) ∈ memFn (3 * (n - 1) + 1)
        rw [hmem_3q1 (n - 1), show n - 1 + 1 = n by omega, hacc_n]
        exact Finset.mem_singleton_self _
      hstep := hstep }
  refine ⟨pf_pc, ?_, ?_, ?_⟩
  · unfold PCMod2SpaceRefutation.deg
    refine Finset.sup_le fun t _ => Finset.sup_le fun p hp => ?_
    change p ∈ memFn t.1 at hp
    simp only [memFn] at hp
    split_ifs at hp
    · exact (Finset.notMem_empty p hp).elim
    · rw [Finset.mem_singleton.mp hp]; exact hdeg_acc _
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hdeg _
      · rw [Finset.mem_singleton.mp hp']; exact hdeg_acc _
    · rw [Finset.mem_singleton.mp hp]; exact hdeg_acc _
    · rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact hdeg_acc _
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · exact hdeg _
        · rw [Finset.mem_singleton.mp hp'']; exact hdeg_acc _
    · rw [Finset.mem_singleton.mp hp]; exact hdeg_acc _
  · unfold PCMod2SpaceRefutation.lineSpace
    refine Finset.sup_le fun t _ => ?_
    change (memFn t.1).card ≤ 3
    simp only [memFn]
    split_ifs
    · simp
    · simp
    · exact le_trans Finset.card_le_two (by omega)
    · simp
    · exact Finset.card_le_three
    · simp
  · unfold PCMod2SpaceRefutation.monomialOccs
    have hle_each : ∀ t : Fin T, occsFn t.1 ≤ allMons.card := by
      intro t
      simp only [occsFn]
      split_ifs
      · exact Finset.card_le_card (hsupp _)
      · exact Finset.card_le_card (hsupp _)
      · exact Nat.zero_le _
      · exact Finset.card_le_card (hsupp_acc _)
      · exact Nat.zero_le _
    calc ∑ t : Fin T, occsFn t.1
        ≤ ∑ _t : Fin T, allMons.card := Finset.sum_le_sum fun t _ => hle_each t
      _ = T * allMons.card := by simp

/-- Running-accumulator syntactic `PC / 𝔽_2` refutation of `tseitinGIPPoly G σ r0 K` in
    degree `≤ r0`, line space `≤ 3`, and `≤ 4 * K * N^2 + 2 * N` monomial occurrences. -/
theorem tseitinGIPPoly_pc_refutation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (σ : V → Bool) (hσ : IsOddCharge σ)
    {N : ℕ} (eEquiv : EdgeType G ≃ Fin N) (r0 K : ℕ) :
    ∃ pf_pc : PCMod2SpaceRefutation (Set.range (tseitinGIPPoly G σ r0 K)),
      pf_pc.deg ≤ r0 ∧ pf_pc.lineSpace ≤ 3 ∧
      pf_pc.monomialOccs ≤ 4 * K * N ^ 2 + 2 * N := by
  let X := EdgeType G × Fin r0 × Fin K
  let P : V → MvPolynomial X (ZMod 2) := tseitinGIPPoly G σ r0 K
  have hVpos : 0 < Fintype.card V := by
    rcases hσ with ⟨k, hk⟩
    have h1 : 0 < (Finset.univ.filter fun v : V => σ v = true).card := by omega
    exact lt_of_lt_of_le h1 (Finset.card_filter_le _ _)
  have hhand : 3 * Fintype.card V = 2 * N := by
    have hdeg : ∀ v : V, G.degree v = 3 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hreg v using 2
      ext w; simp [SimpleGraph.mem_neighborFinset]
    have hsum := G.sum_degrees_eq_twice_card_edges
    have h1 : ∑ v : V, G.degree v = 3 * Fintype.card V := by simp [hdeg, mul_comm]
    have h2 : G.edgeFinset.card = N := by
      calc G.edgeFinset.card = Fintype.card (EdgeType G) := (Fintype.card_coe G.edgeFinset).symm
        _ = Fintype.card (Fin N) := Fintype.card_congr eEquiv
        _ = N := Fintype.card_fin N
    omega
  set n := Fintype.card V
  let vEquiv : Fin n ≃ V := (Fintype.equivFin V).symm
  let f : Fin n → MvPolynomial X (ZMod 2) := fun j => P (vEquiv j)
  have hrange : Set.range f = Set.range P := by
    ext p
    simp only [Set.mem_range, f]
    exact ⟨fun ⟨j, hj⟩ => ⟨vEquiv j, hj⟩, fun ⟨v, hv⟩ => ⟨vEquiv.symm v, by simpa using hv⟩⟩
  have hsum_f : ∑ j : Fin n, f j = 1 := by
    rw [Equiv.sum_comp vEquiv P]
    exact sum_tseitinGIPPoly_eq_one G σ hσ r0 K
  have hdeg_mon : ∀ (e : EdgeType G) (j : Fin K),
      (∏ a : Fin r0, (MvPolynomial.X (e, a, j) : MvPolynomial X (ZMod 2))).totalDegree ≤ r0 := by
    intro e j
    calc (∏ a : Fin r0, (MvPolynomial.X (e, a, j) : MvPolynomial X (ZMod 2))).totalDegree
        ≤ ∑ a : Fin r0, (MvPolynomial.X (e, a, j) : MvPolynomial X (ZMod 2)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _a : Fin r0, 1 := Finset.sum_le_sum fun a _ => by simp [MvPolynomial.totalDegree_X]
      _ = r0 := by simp
  have hdeg_f : ∀ j : Fin n, (f j).totalDegree ≤ r0 := by
    intro j
    unfold f P tseitinGIPPoly
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun e _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
      exact hdeg_mon e k
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  let mon : EdgeType G × Fin K → (X →₀ ℕ) :=
    fun p => ∑ a : Fin r0, Finsupp.single (p.1, a, p.2) 1
  have hprod_eq_mon : ∀ (e : EdgeType G) (j : Fin K),
      (∏ a : Fin r0, (MvPolynomial.X (e, a, j) : MvPolynomial X (ZMod 2))) =
      MvPolynomial.monomial (mon (e, j)) 1 := by
    intro e j
    suffices ∀ S : Finset (Fin r0),
        (∏ a ∈ S, (MvPolynomial.X (e, a, j) : MvPolynomial X (ZMod 2))) =
        MvPolynomial.monomial (∑ a ∈ S, Finsupp.single (e, a, j) 1) (1 : ZMod 2) from
      this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      change MvPolynomial.monomial (Finsupp.single (e, a, j) 1) (1 : ZMod 2) *
        MvPolynomial.monomial (∑ x ∈ S, Finsupp.single (e, x, j) 1) 1 = _
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
  let allMons : Finset (X →₀ ℕ) :=
    insert 0 ((Finset.univ : Finset (EdgeType G × Fin K)).image mon)
  have hsupp_f : ∀ j : Fin n, (f j).support ⊆ allMons := by
    intro j d hd
    unfold f P tseitinGIPPoly at hd
    rw [sub_eq_add_neg] at hd
    have h1 := MvPolynomial.support_add hd
    rw [MvPolynomial.support_neg] at h1
    rcases Finset.mem_union.mp h1 with hsum | hC
    · have h2 := MvPolynomial.support_sum hsum
      rcases Finset.mem_biUnion.mp h2 with ⟨e, _, he⟩
      have h3 := MvPolynomial.support_sum he
      rcases Finset.mem_biUnion.mp h3 with ⟨k, _, hk⟩
      rw [hprod_eq_mon e k] at hk
      have hd_eq : d = mon (e, k) := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
      rw [hd_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem mon (Finset.mem_univ (e, k)))
    · rw [← MvPolynomial.monomial_zero'] at hC
      have hd0 : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
      rw [hd0]; exact Finset.mem_insert_self 0 _
  have hallMons_card : allMons.card ≤ N * K + 1 := by
    calc allMons.card
        ≤ ((Finset.univ : Finset (EdgeType G × Fin K)).image mon).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (EdgeType G × Fin K)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = N * K + 1 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_congr eEquiv, Fintype.card_fin,
            Fintype.card_fin]
  rcases running_accumulator_pc_refutation hVpos f hsum_f hdeg_f allMons hsupp_f
    with ⟨pf_pc, hpf_deg, hpf_sp, hpf_occs⟩
  change ∃ pf_pc : PCMod2SpaceRefutation (Set.range P),
    pf_pc.deg ≤ r0 ∧ pf_pc.lineSpace ≤ 3 ∧ pf_pc.monomialOccs ≤ 4 * K * N ^ 2 + 2 * N
  rw [← hrange]
  refine ⟨pf_pc, hpf_deg, hpf_sp, ?_⟩
  calc pf_pc.monomialOccs
      ≤ (3 * (n - 1) + 1) * allMons.card := hpf_occs
    _ ≤ (2 * N) * (N * K + 1) := Nat.mul_le_mul (by omega) hallMons_card
    _ = 2 * K * N ^ 2 + 2 * N := by ring
    _ ≤ 4 * K * N ^ 2 + 2 * N := by
        have : 2 * K * N ^ 2 ≤ 4 * K * N ^ 2 := by nlinarith
        omega

end ProofComplexity.Proofs.FregeSpace
