/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.Positivstellensatz
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
set_option backward.proofsInPublic true

/-!
# General Spectrahedral Degree-1 PSD Pullback (Lemma 4.1)

Proves `lem_4_1_spectrahedral_pullback_proved` from Lean's standard axioms (zero cited hypotheses):
1. Pointwise lower bound `F_A(X) ⪰ 2 λ_0 I_m` on `𝒳^E` via multilinear corner extremality
   and odd charge parity.
2. Coboundary pseudo-expectation `Ẽ` on `ℝ[z_e : e ∈ E]` (Grigoriev 2001): vanishes on
   `⟨z_e^2 - 1⟩` and on every vertex Tseitin constraint `1 - (-1)^{σ(v)} ∏_{e ∋ v} z_e`,
   and is positive semidefinite on squares of degree-`≤ D/2` polynomials whenever
   `4 ≤ D < (η / 3) |V|`.
3. Degree-1 segment pullback `Φ(X_e) = ((1+z_e)/2) X^+ + ((1-z_e)/2) X^-` with PSD matrix
   square roots `S_{a,±} = G_a(X^±)^{1/2}`, collapsing Matrix-Putinar (`2R < (η/3)|V|`) and
   Full Matrix-Schmüdgen (`4R < (η/3)|V|`) certificates modulo `⟨z_e^2 - 1⟩` to scalar sums
   of squares of degree `≤ D`, contradicting `Ẽ[-ε m] = -ε m < 0`.
-/

open scoped Classical Matrix

namespace ProofComplexity.Proofs.Positivstellensatz

open ProofComplexity.Positivstellensatz

universe u

/-! ### 1. Elementary Helpers for `IsHermitian`, `chargeSign`, and Multilinear Extremality -/

lemma isHermitian_smul_real {n : Type*} {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hM i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul] at h ⊢
  rw [h]

lemma isHermitian_finset_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := congr_fun (congr_fun (hf i hi) a) b
  simpa [Matrix.conjTranspose_apply] using h

lemma chargeSign_sq (b : Bool) : chargeSign b ^ 2 = 1 := by
  cases b <;> norm_num [chargeSign]

lemma chargeSign_mul_self (b : Bool) : chargeSign b * chargeSign b = 1 := by
  cases b <;> norm_num [chargeSign]

lemma chargeSign_eq_one_or_neg_one (b : Bool) : chargeSign b = 1 ∨ chargeSign b = -1 := by
  cases b <;> simp [chargeSign]

lemma prod_chargeSign_univ {V : Type u} [Fintype V] (σ : V → Bool) (hσ : IsOddCharge σ) :
    ∏ v : V, chargeSign (σ v) = -1 := by
  have hsplit : ∏ v : V, chargeSign (σ v) =
      (∏ v ∈ Finset.univ.filter (fun v => σ v = true), chargeSign (σ v)) *
      (∏ v ∈ Finset.univ.filter (fun v => ¬ (σ v = true)), chargeSign (σ v)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have h1 : ∏ v ∈ Finset.univ.filter (fun v => σ v = true), chargeSign (σ v) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun v => σ v = true)).card := by
    calc ∏ v ∈ Finset.univ.filter (fun v => σ v = true), chargeSign (σ v)
        = ∏ _v ∈ Finset.univ.filter (fun v => σ v = true), (-1 : ℝ) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp [chargeSign, hv]
      _ = (-1 : ℝ) ^ (Finset.univ.filter (fun v => σ v = true)).card := by
          rw [Finset.prod_const]
  have h2 : ∏ v ∈ Finset.univ.filter (fun v => ¬ (σ v = true)), chargeSign (σ v) = 1 := by
    refine Finset.prod_eq_one fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hbf : σ v = false := Bool.eq_false_iff.mpr hv
    simp [chargeSign, hbf]
  rw [h1, h2, mul_one]
  exact hσ.neg_one_pow

/-- Every edge in a simple graph has exactly two incident vertices. -/
lemma card_vertices_in_edge {V : Type u} [Fintype V] (G : SimpleGraph V) (e : EdgeType G) :
    (Finset.univ.filter (fun v : V => v ∈ e.1)).card = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := by
      simpa [SimpleGraph.mem_edgeFinset] using he
    have hne : u ≠ w := G.ne_of_adj hadj
    have hset : Finset.univ.filter (fun v : V => v ∈ s(u, w)) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hne]

/-- Product over all vertices of incident edge products equals `∏ e, (z e)^2`. -/
lemma prod_incidentEdges_eq_prod_sq {V : Type u} [Fintype V]
    (G : SimpleGraph V) (z : EdgeType G → ℝ) :
    (∏ v : V, ∏ e ∈ incidentEdges G v, z e) = ∏ e : EdgeType G, (z e) ^ 2 := by
  calc ∏ v : V, ∏ e ∈ incidentEdges G v, z e
      = ∏ v : V, ∏ e : EdgeType G, if v ∈ e.1 then z e else 1 := by
        refine Finset.prod_congr rfl fun v _ => ?_
        simp [incidentEdges, Finset.prod_filter]
    _ = ∏ e : EdgeType G, ∏ v : V, if v ∈ e.1 then z e else 1 := by
        rw [Finset.prod_comm]
    _ = ∏ e : EdgeType G, ∏ _v ∈ Finset.univ.filter (fun v : V => v ∈ e.1), z e := by
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Finset.prod_filter]
    _ = ∏ e : EdgeType G, (z e) ^ 2 := by
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Finset.prod_const, card_vertices_in_edge G e]

/-- Multilinear corner extremality on `[-1, 1]^ι` for any function affine in each coordinate. -/
lemma exists_corner_le_of_coord_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ)
    (haff : ∀ (y : ι → ℝ) (i : ι), ∃ a b : ℝ, ∀ s : ℝ, g (Function.update y i s) = a + b * s)
    (y : ι → ℝ) (hy : ∀ i : ι, -1 ≤ y i ∧ y i ≤ 1) :
    ∃ z : ι → ℝ, (∀ i : ι, z i = 1 ∨ z i = -1) ∧ g z ≤ g y := by
  suffices h : ∀ (S : Finset ι) (y : ι → ℝ), (∀ i ∈ S, -1 ≤ y i ∧ y i ≤ 1) →
      ∃ z : ι → ℝ, (∀ i ∉ S, z i = y i) ∧ (∀ i ∈ S, z i = 1 ∨ z i = -1) ∧ g z ≤ g y by
    rcases h Finset.univ y (fun i _ => hy i) with ⟨z, _, hz, hle⟩
    exact ⟨z, fun i => hz i (Finset.mem_univ i), hle⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    exact ⟨y, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, le_rfl⟩
  | @insert i₀ S hi₀ ih =>
    intro y hyS
    rcases haff y i₀ with ⟨a, b, hab⟩
    have hi₀_bnd : -1 ≤ y i₀ ∧ y i₀ ≤ 1 := hyS i₀ (Finset.mem_insert_self i₀ S)
    have h1 : g (Function.update y i₀ 1) = a + b := by simpa using hab 1
    have h2 : g (Function.update y i₀ (-1)) = a - b := by
      have := hab (-1); linarith
    have hy0 : g y = a + b * y i₀ := by
      have := hab (y i₀)
      rwa [Function.update_eq_self] at this
    have hstep : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ g (Function.update y i₀ s) ≤ g y := by
      by_cases hb : 0 ≤ b
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [h2, hy0]
        nlinarith [hi₀_bnd.1]
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [h1, hy0]
        nlinarith [hi₀_bnd.2]
    rcases hstep with ⟨s, hs, hle1⟩
    let y' := Function.update y i₀ s
    have hy'S : ∀ i ∈ S, -1 ≤ y' i ∧ y' i ≤ 1 := by
      intro i hi
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      simpa [y', Function.update_of_ne hne] using hyS i (Finset.mem_insert_of_mem hi)
    rcases ih y' hy'S with ⟨z, hz_out, hz_in, hle2⟩
    refine ⟨z, ?_, ?_, le_trans hle2 hle1⟩
    · intro i hi
      have hne1 : i ≠ i₀ := fun h => hi (h ▸ Finset.mem_insert_self i₀ S)
      have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      rw [hz_out i hiS]
      simp [y', Function.update_of_ne hne1]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [hz_out i hi₀]
        simpa [y'] using hs
      · exact hz_in i hiS

/-- Part (1) of Lemma 4.1: pointwise PSD lower bound `F_A(X) ⪰ 2 λ_0 I_m` on `𝒳^E`. -/
theorem part1_pointwise_lower_bound
    {I Q V : Type u} [Fintype I] [Fintype Q] [Fintype V]
    (S : Spectrahedron I Q)
    (t : AffineReadout I)
    (ht : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1)
    (G : SimpleGraph V)
    (σ : V → Bool) (hσ : IsOddCharge σ)
    (m : ℕ)
    (A : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0)
    (hA : ∀ v : V, (A v).PosDef ∧ (A v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (X : EdgeType G → (I → ℝ)) (hX : ∀ e, X e ∈ S.feasible) :
    (tseitinMatrixEval G t σ A X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
  have hHerm : (tseitinMatrixEval G t σ A X -
      (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).IsHermitian := by
    have hsum : (tseitinMatrixEval G t σ A X).IsHermitian := by
      unfold tseitinMatrixEval
      exact isHermitian_finset_sum Finset.univ _ fun v _ =>
        isHermitian_smul_real (hA v).1.isHermitian _
    exact hsum.sub (isHermitian_smul_real Matrix.isHermitian_one _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u => ?_
  have hquad : ∀ y : EdgeType G → ℝ,
      star u ⬝ᵥ
        ((∑ v : V, (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, y e) • A v -
            (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u) =
      (∑ v : V, (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, y e) * (star u ⬝ᵥ (A v *ᵥ u))) -
        (2 * lam0) * (star u ⬝ᵥ u) := by
    intro y
    simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  change 0 ≤ star u ⬝ᵥ
    ((∑ v : V, (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, t.eval (X e)) • A v -
        (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u)
  rw [hquad (fun e => t.eval (X e))]
  let c : V → ℝ := fun v => star u ⬝ᵥ (A v *ᵥ u)
  have hc_ge : ∀ v : V, lam0 * (star u ⬝ᵥ u) ≤ c v := by
    intro v
    have hv := (hA v).2.dotProduct_mulVec_nonneg u
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hv
    linarith
  have hu_nonneg : 0 ≤ star u ⬝ᵥ u := by
    simp only [dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hc_nonneg : ∀ v : V, 0 ≤ c v := fun v =>
    le_trans (mul_nonneg (le_of_lt hlam0) hu_nonneg) (hc_ge v)
  let g : (EdgeType G → ℝ) → ℝ := fun y =>
    ∑ v : V, (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, y e) * c v
  have haff : ∀ (y : EdgeType G → ℝ) (e₀ : EdgeType G),
      ∃ a b : ℝ, ∀ s : ℝ, g (Function.update y e₀ s) = a + b * s := by
    intro y e₀
    refine ⟨∑ v : V, (if e₀ ∈ incidentEdges G v then c v
              else (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, y e) * c v),
            ∑ v : V, (if e₀ ∈ incidentEdges G v then
              -(chargeSign (σ v) * ∏ e ∈ (incidentEdges G v).erase e₀, y e) * c v else 0),
            fun s => ?_⟩
    simp only [g, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hmem : e₀ ∈ incidentEdges G v
    · simp only [hmem, ↓reduceIte]
      have hprod : ∏ e ∈ incidentEdges G v, Function.update y e₀ s e =
          s * ∏ e ∈ (incidentEdges G v).erase e₀, y e := by
        rw [← Finset.mul_prod_erase _ _ hmem, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun e he => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
      rw [hprod]
      ring
    · simp only [hmem, ↓reduceIte, zero_mul, add_zero]
      have hprod : ∏ e ∈ incidentEdges G v, Function.update y e₀ s e =
          ∏ e ∈ incidentEdges G v, y e := by
        refine Finset.prod_congr rfl fun e he => ?_
        have hne : e ≠ e₀ := fun h => hmem (h ▸ he)
        rw [Function.update_of_ne hne]
      rw [hprod]
  rcases exists_corner_le_of_coord_affine (ι := EdgeType G) g haff
      (fun e => t.eval (X e)) (fun e => ht (X e) (hX e)) with ⟨z, hz_pm, hz_le⟩
  have hterm_pm : ∀ v : V,
      chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e = 1 ∨
      chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e = -1 := by
    intro v
    have hprod_pm : ∀ (S : Finset (EdgeType G)),
        (∏ e ∈ S, z e) = 1 ∨ (∏ e ∈ S, z e) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | @insert e S he ih =>
        rw [Finset.prod_insert he]
        rcases hz_pm e with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    rcases chargeSign_eq_one_or_neg_one (σ v) with h1 | h1 <;>
      rcases hprod_pm (incidentEdges G v) with h2 | h2 <;> simp [h1, h2]
  have hprod_all :
      ∏ v : V, (chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e) = -1 := by
    rw [Finset.prod_mul_distrib, prod_chargeSign_univ σ hσ, prod_incidentEdges_eq_prod_sq]
    have hsq : ∏ e : EdgeType G, (z e) ^ 2 = 1 := by
      refine Finset.prod_eq_one fun e _ => ?_
      rcases hz_pm e with h1 | h1 <;> simp [h1]
    rw [hsq, mul_one]
  have hex_neg : ∃ v₀ : V, chargeSign (σ v₀) * ∏ e ∈ incidentEdges G v₀, z e = -1 := by
    by_contra hall
    push_neg at hall
    have hall1 : ∀ v : V, chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e = 1 := by
      intro v
      rcases hterm_pm v with h1 | h2
      · exact h1
      · exact (hall v h2).elim
    have : ∏ v : V, (chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e) = 1 :=
      Finset.prod_eq_one fun v _ => hall1 v
    linarith
  rcases hex_neg with ⟨v₀, hv₀⟩
  have hgz : 2 * lam0 * (star u ⬝ᵥ u) ≤ g z := by
    have hsingle : (1 - chargeSign (σ v₀) * ∏ e ∈ incidentEdges G v₀, z e) * c v₀ ≤ g z := by
      refine Finset.single_le_sum (f := fun v =>
          (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, z e) * c v) ?_ (Finset.mem_univ v₀)
      intro v _
      refine mul_nonneg ?_ (hc_nonneg v)
      rcases hterm_pm v with h1 | h1 <;> linarith
    rw [hv₀] at hsingle
    have hv₀_ge := hc_ge v₀
    linarith
  linarith

/-! ### 2. Edge Boundaries, Expansion, and Coboundary Pseudo-Expectation -/

/-- Edge boundary of `U ⊆ V` lifted to `Finset (EdgeType G)`. -/
noncomputable def edgeBoundaryE {V : Type u} [Fintype V]
    (G : SimpleGraph V) (U : Finset V) : Finset (EdgeType G) :=
  Finset.univ.filter fun e =>
    Sym2.lift ⟨fun u v => (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U),
      fun _ _ => propext or_comm⟩ e.1

lemma card_edgeBoundaryE {V : Type u} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    (edgeBoundaryE G U).card = (edgeBoundary G U).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [edgeBoundaryE, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [edgeBoundary, Finset.mem_filter]
    exact ⟨e.2, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    simp only [edgeBoundary, Finset.mem_filter] at hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    simp only [edgeBoundaryE, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs.2

lemma edgeBoundaryE_empty {V : Type u} [Fintype V] (G : SimpleGraph V) :
    edgeBoundaryE G ∅ = ∅ := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => simp [edgeBoundaryE]

lemma edgeBoundaryE_compl {V : Type u} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    edgeBoundaryE G Uᶜ = edgeBoundaryE G U := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeBoundaryE, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk,
      Finset.mem_compl]
    tauto

lemma edgeBoundaryE_symmDiff {V : Type u} [Fintype V]
    (G : SimpleGraph V) (U₁ U₂ : Finset V) :
    edgeBoundaryE G (symmDiff U₁ U₂) = symmDiff (edgeBoundaryE G U₁) (edgeBoundaryE G U₂) := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeBoundaryE, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Sym2.lift_mk]
    tauto

lemma edgeBoundaryE_singleton {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) :
    edgeBoundaryE G {v} = incidentEdges G v := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u w =>
    have hne : u ≠ w := G.ne_of_adj (by simpa [SimpleGraph.mem_edgeFinset] using he)
    simp only [edgeBoundaryE, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.lift_mk, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hne.symm⟩
      · exact Or.inr ⟨rfl, hne⟩

/-- In a `3`-regular graph, every vertex has `3` incident edges. -/
lemma card_incidentEdges_of_three_reg {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) (v : V) :
    (incidentEdges G v).card = 3 := by
  rw [← hreg v]
  symm
  refine Finset.card_bij
    (fun w hw => (⟨s(v, w), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simpa [SimpleGraph.mem_edgeFinset] using hw⟩ : EdgeType G))
    ?_ ?_ ?_
  · intro w hw
    simp [incidentEdges]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact (G.ne_of_adj hw₂ h1).elim
  · intro e he
    rcases e with ⟨e, he'⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : G.Adj u w := by simpa [SimpleGraph.mem_edgeFinset] using he'
      have hv : v ∈ s(u, w) := by simpa [incidentEdges] using he
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨w, by simp [hadj], Subtype.ext rfl⟩
      · exact ⟨u, by simp [hadj.symm], Subtype.ext Sym2.eq_swap⟩

/-- In a `3`-regular `η`-edge-expander on `≥ 4` vertices, `η ≤ 3`. -/
lemma eta_le_three {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (hn4 : 4 ≤ Fintype.card V) (η : ℝ) (hexp : IsEdgeExpander G η) :
    η ≤ 3 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v⟩
  have hcard : 2 * ({v} : Finset V).card ≤ Fintype.card V := by simp; omega
  have hle := hexp.2 {v} hcard
  rw [← card_edgeBoundaryE, edgeBoundaryE_singleton, card_incidentEdges_of_three_reg G hreg v] at hle
  simpa using hle

/-- Expansion dichotomy on `edgeBoundaryE`: a small boundary forces `U` or `Uᶜ` to be small. -/
lemma expander_small_or_compl {V : Type u} [Fintype V]
    (G : SimpleGraph V) (η : ℝ) (hexp : IsEdgeExpander G η)
    (D : ℕ) (U : Finset V) (hbnd : ((edgeBoundaryE G U).card : ℝ) ≤ (D : ℝ)) :
    (U.card : ℝ) ≤ (D : ℝ) / η ∨ ((Uᶜ).card : ℝ) ≤ (D : ℝ) / η := by
  have hη : 0 < η := hexp.1
  by_cases hU : 2 * U.card ≤ Fintype.card V
  · left
    have h1 := hexp.2 U hU
    rw [← card_edgeBoundaryE] at h1
    rw [le_div_iff₀ hη, mul_comm]
    exact le_trans h1 hbnd
  · right
    have hUc : 2 * (Uᶜ).card ≤ Fintype.card V := by
      have hadd : U.card + (Uᶜ).card = Fintype.card V := by
        simpa using Finset.card_add_card_compl U
      omega
    have h1 := hexp.2 Uᶜ hUc
    rw [← card_edgeBoundaryE, edgeBoundaryE_compl] at h1
    rw [le_div_iff₀ hη, mul_comm]
    exact le_trans h1 hbnd

/-- Uniqueness of the small coboundary preimage `U` with `|U| ≤ D/η < |V|/3`. -/
lemma unique_small_preimage {V : Type u} [Fintype V]
    (G : SimpleGraph V) (η : ℝ) (hexp : IsEdgeExpander G η)
    (D : ℕ) (hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ))
    {U₁ U₂ : Finset V}
    (h1 : (U₁.card : ℝ) ≤ (D : ℝ) / η)
    (h2 : (U₂.card : ℝ) ≤ (D : ℝ) / η)
    (heq : edgeBoundaryE G U₁ = edgeBoundaryE G U₂) :
    U₁ = U₂ := by
  have hη : 0 < η := hexp.1
  have hDlt : (D : ℝ) / η < (Fintype.card V : ℝ) / 3 := by
    rw [div_lt_iff₀ hη]
    linarith
  let W := symmDiff U₁ U₂
  have hW_bd : edgeBoundaryE G W = ∅ := by
    rw [edgeBoundaryE_symmDiff, heq, symmDiff_self]
    rfl
  have hW_card_le : (W.card : ℝ) ≤ (U₁.card : ℝ) + (U₂.card : ℝ) := by
    have hsub : W ⊆ U₁ ∪ U₂ := by
      intro x hx
      simp only [W, Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      tauto
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le U₁ U₂)
  have hW_lt : (W.card : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hW_empty : W = ∅ := by
    by_cases hW2 : 2 * W.card ≤ Fintype.card V
    · have hexpW := hexp.2 W hW2
      rw [← card_edgeBoundaryE, hW_bd, Finset.card_empty, Nat.cast_zero] at hexpW
      have hW0 : (W.card : ℝ) ≤ 0 := by nlinarith
      have hW0' : W.card = 0 := by exact_mod_cast le_antisymm hW0 (Nat.cast_nonneg _)
      exact Finset.card_eq_zero.mp hW0'
    · have hWc2 : 2 * (Wᶜ).card ≤ Fintype.card V := by
        have hadd : W.card + (Wᶜ).card = Fintype.card V := by
          simpa using Finset.card_add_card_compl W
        omega
      have hexpWc := hexp.2 Wᶜ hWc2
      rw [← card_edgeBoundaryE, edgeBoundaryE_compl, hW_bd, Finset.card_empty,
        Nat.cast_zero] at hexpWc
      have hWc0 : ((Wᶜ).card : ℝ) ≤ 0 := by nlinarith
      have hWc0' : (Wᶜ).card = 0 := by exact_mod_cast le_antisymm hWc0 (Nat.cast_nonneg _)
      have hadd : W.card + (Wᶜ).card = Fintype.card V := by
        simpa using Finset.card_add_card_compl W
      have : (W.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : W.card = Fintype.card V)
      linarith
  exact symmDiff_eq_bot.mp hW_empty

/-- Parity multiplicativity of `∏ v ∈ U, chargeSign (σ v)` under symmetric difference. -/
lemma prod_chargeSign_symmDiff {V : Type u} [Fintype V]
    (σ : V → Bool) (U₁ U₂ : Finset V) :
    (∏ v ∈ symmDiff U₁ U₂, chargeSign (σ v)) =
      (∏ v ∈ U₁, chargeSign (σ v)) * (∏ v ∈ U₂, chargeSign (σ v)) := by
  have h1 : U₁ = (U₁ \ U₂) ∪ (U₁ ∩ U₂) := by
    ext v; simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have h2 : U₂ = (U₂ \ U₁) ∪ (U₁ ∩ U₂) := by
    ext v; simp [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsd : symmDiff U₁ U₂ = (U₁ \ U₂) ∪ (U₂ \ U₁) := by
    ext v; simp [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  have hd1 : Disjoint (U₁ \ U₂) (U₁ ∩ U₂) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).2
  have hd2 : Disjoint (U₂ \ U₁) (U₁ ∩ U₂) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_inter.mp hv2).1
  have hdsd : Disjoint (U₁ \ U₂) (U₂ \ U₁) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv1).2 (Finset.mem_sdiff.mp hv2).1
  have hp1 : (∏ v ∈ U₁, chargeSign (σ v)) =
      (∏ v ∈ U₁ \ U₂, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v)) := by
    conv_lhs => rw [h1]
    exact Finset.prod_union hd1
  have hp2 : (∏ v ∈ U₂, chargeSign (σ v)) =
      (∏ v ∈ U₂ \ U₁, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v)) := by
    conv_lhs => rw [h2]
    exact Finset.prod_union hd2
  have hsq : (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => chargeSign_mul_self (σ v)
  rw [hsd, Finset.prod_union hdsd, hp1, hp2]
  calc (∏ v ∈ U₁ \ U₂, chargeSign (σ v)) * (∏ v ∈ U₂ \ U₁, chargeSign (σ v))
      = (∏ v ∈ U₁ \ U₂, chargeSign (σ v)) * (∏ v ∈ U₂ \ U₁, chargeSign (σ v)) * 1 := by ring
    _ = (∏ v ∈ U₁ \ U₂, chargeSign (σ v)) * (∏ v ∈ U₂ \ U₁, chargeSign (σ v)) *
        ((∏ v ∈ U₁ ∩ U₂, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v))) := by rw [hsq]
    _ = ((∏ v ∈ U₁ \ U₂, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v))) *
        ((∏ v ∈ U₂ \ U₁, chargeSign (σ v)) * (∏ v ∈ U₁ ∩ U₂, chargeSign (σ v))) := by ring

/-- Odd support of a monomial exponent vector (multilinear reduction modulo `z_e^2 - 1`). -/
noncomputable def oddSupp {ι : Type u} [Fintype ι] (α : ι →₀ ℕ) : Finset ι :=
  Finset.univ.filter fun i => Odd (α i)

lemma oddSupp_zero {ι : Type u} [Fintype ι] : oddSupp (0 : ι →₀ ℕ) = ∅ := by
  ext i
  simp [oddSupp]

lemma oddSupp_add {ι : Type u} [Fintype ι] (α β : ι →₀ ℕ) :
    oddSupp (α + β) = symmDiff (oddSupp α) (oddSupp β) := by
  ext i
  simp only [oddSupp, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finsupp.add_apply, Nat.odd_iff]
  omega

lemma oddSupp_add_single_two {ι : Type u} [Fintype ι] (α : ι →₀ ℕ) (i₀ : ι) :
    oddSupp (α + Finsupp.single i₀ 2) = oddSupp α := by
  ext i
  simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.add_apply,
    Finsupp.single_apply, Nat.odd_iff]
  split_ifs <;> omega

lemma card_oddSupp_le_sum {ι : Type u} [Fintype ι] (α : ι →₀ ℕ) :
    (oddSupp α).card ≤ α.sum (fun _ k => k) := by
  have hsub : oddSupp α ⊆ α.support := by
    intro i hi
    simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0] at hi
    exact (by decide : ¬ Odd (0 : ℕ)) hi
  calc (oddSupp α).card
      = ∑ _i ∈ oddSupp α, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ oddSupp α, α i := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨k, hk⟩
        omega
    _ ≤ ∑ i ∈ α.support, α i := Finset.sum_le_sum_of_subset hsub
    _ = α.sum (fun _ k => k) := rfl

lemma oddSupp_sum_single_one {ι : Type u} [Fintype ι] (T : Finset ι) :
    oddSupp (∑ i ∈ T, Finsupp.single i (1 : ℕ)) = T := by
  ext i
  simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.finset_sum_apply,
    Finsupp.single_apply]
  by_cases h : i ∈ T
  · rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj; simp [hj]
    · intro hi; exact (hi h).elim
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j hj
      have hne : j ≠ i := fun hji => h (hji ▸ hj)
      simp [hne]

/-- The coboundary pseudo-expectation weight `ψ(S)` on edge subsets `S ⊆ E`. -/
noncomputable def psiS {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ)
    (S : Finset (EdgeType G)) : ℝ :=
  if h : ∃ U : Finset V, (U.card : ℝ) ≤ (D : ℝ) / η ∧ edgeBoundaryE G U = S then
    ∏ v ∈ Classical.choose h, chargeSign (σ v)
  else 0

lemma psiS_eq_of_witness {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (hexp : IsEdgeExpander G η)
    (D : ℕ) (hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ))
    {S : Finset (EdgeType G)} {U : Finset V}
    (hU : (U.card : ℝ) ≤ (D : ℝ) / η) (hbd : edgeBoundaryE G U = S) :
    psiS G σ η D S = ∏ v ∈ U, chargeSign (σ v) := by
  have hex : ∃ U' : Finset V, (U'.card : ℝ) ≤ (D : ℝ) / η ∧ edgeBoundaryE G U' = S := ⟨U, hU, hbd⟩
  simp only [psiS, dif_pos hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = U :=
    unique_small_preimage G η hexp D hDη hspec.1 hU (hspec.2.trans hbd.symm)
  rw [heq]

/-- Grigoriev's coboundary pseudo-expectation as a total `ℝ`-linear map on `ℝ[z_e : e ∈ E]`. -/
noncomputable def pseudoExp {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ) :
    MvPolynomial (EdgeType G) ℝ →ₗ[ℝ] ℝ where
  toFun p := p.support.sum fun α => p.coeff α * psiS G σ η D (oddSupp α)
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun α _ hα => by
          have hc : (p + q).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_mul]),
        Finset.sum_subset hp (fun α _ hα => by
          have hc : p.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_mul]),
        Finset.sum_subset hq (fun α _ hα => by
          have hc : q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
          rw [hc, zero_mul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_add, add_mul]
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hrp : (r • p).support ⊆ p.support := Finsupp.support_smul
    rw [Finset.sum_subset hrp (fun α _ hα => by
      have hc : (r • p).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [hc, zero_mul])]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

lemma pseudoExp_monomial {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ)
    (α : EdgeType G →₀ ℕ) (c : ℝ) :
    pseudoExp G σ η D (MvPolynomial.monomial α c) = c * psiS G σ η D (oddSupp α) := by
  change (MvPolynomial.monomial α c).support.sum
    (fun β => (MvPolynomial.monomial α c).coeff β * psiS G σ η D (oddSupp β)) = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

lemma pseudoExp_C {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (hexp : IsEdgeExpander G η)
    (D : ℕ) (hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ)) (c : ℝ) :
    pseudoExp G σ η D (MvPolynomial.C c) = c := by
  rw [MvPolynomial.C_apply, pseudoExp_monomial, oddSupp_zero]
  have hpsi : psiS G σ η D ∅ = 1 := by
    rw [psiS_eq_of_witness G σ η hexp D hDη (U := ∅)
      (by simp [div_nonneg (Nat.cast_nonneg D) (le_of_lt hexp.1)]) (edgeBoundaryE_empty G)]
    simp
  rw [hpsi, mul_one]

lemma pseudoExp_mul_X_sq_sub_one {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ)
    (e : EdgeType G) (q : MvPolynomial (EdgeType G) ℝ) :
    pseudoExp G σ η D (q * ((MvPolynomial.X e) ^ 2 - 1)) = 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial α c =>
    have hX2 : (MvPolynomial.X e : MvPolynomial (EdgeType G) ℝ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single e 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    rw [mul_sub, mul_one, hX2, MvPolynomial.monomial_mul, mul_one,
      map_sub, pseudoExp_monomial, pseudoExp_monomial, oddSupp_add_single_two, sub_self]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, map_add, hp₁, hp₂, add_zero]

/-- The Boolean cube ideal `⟨z_e^2 - 1 : e ∈ E⟩` in `ℝ[z_e : e ∈ E]`. -/
noncomputable def boolIdeal {V : Type u} [Fintype V] (G : SimpleGraph V) :
    Ideal (MvPolynomial (EdgeType G) ℝ) :=
  Ideal.span (Set.range fun e : EdgeType G => (MvPolynomial.X e) ^ 2 - 1)

lemma pseudoExp_eq_zero_of_mem_boolIdeal {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ)
    {p : MvPolynomial (EdgeType G) ℝ} (hp : p ∈ boolIdeal G) :
    pseudoExp G σ η D p = 0 := by
  have hgen : ∀ q ∈ boolIdeal G, ∀ r : MvPolynomial (EdgeType G) ℝ,
      pseudoExp G σ η D (r * q) = 0 := by
    intro q hq
    refine Submodule.span_induction
      (p := fun q _ => ∀ r : MvPolynomial (EdgeType G) ℝ, pseudoExp G σ η D (r * q) = 0)
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨e, rfl⟩ r
      exact pseudoExp_mul_X_sq_sub_one G σ η D e r
    · intro r; simp
    · intro x y _ _ hx hy r
      rw [mul_add, map_add, hx r, hy r, add_zero]
    · intro a x _ hx r
      change pseudoExp G σ η D (r * (a * x)) = 0
      rw [← mul_assoc]
      exact hx (r * a)
  simpa using hgen p hp 1

lemma prod_X_eq_monomial {ι : Type u} (T : Finset ι) :
    (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι ℝ)) =
      MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i (1 : ℕ)) 1 := by
  induction T using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul]

/-- `pseudoExp` vanishes on every vertex Tseitin constraint `1 - (-1)^{σ(v)} ∏_{e ∋ v} z_e`. -/
lemma pseudoExp_vertex_tseitin {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (hn4 : 4 ≤ Fintype.card V) (η : ℝ) (hexp : IsEdgeExpander G η)
    (σ : V → Bool) (D : ℕ) (hD4 : 4 ≤ D) (hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ))
    (v : V) :
    pseudoExp G σ η D
      (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, MvPolynomial.X e) = 0 := by
  have hη_le : η ≤ 3 := eta_le_three G hreg hn4 η hexp
  have h1_le : (({v} : Finset V).card : ℝ) ≤ (D : ℝ) / η := by
    rw [Finset.card_singleton, Nat.cast_one, le_div_iff₀ hexp.1, one_mul]
    have hD4r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    linarith
  have h1 : pseudoExp G σ η D (1 : MvPolynomial (EdgeType G) ℝ) = 1 := by
    simpa [map_one] using pseudoExp_C G σ η hexp D hDη 1
  have hprod : MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, MvPolynomial.X e =
      MvPolynomial.monomial (∑ e ∈ incidentEdges G v, Finsupp.single e 1) (chargeSign (σ v)) := by
    rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [map_sub, h1, hprod, pseudoExp_monomial, oddSupp_sum_single_one]
  rw [psiS_eq_of_witness G σ η hexp D hDη h1_le (edgeBoundaryE_singleton G v),
    Finset.prod_singleton, chargeSign_mul_self, sub_self]

/-- Helper: `pseudoExp (p * q)` expressed as a double sum over supports. -/
lemma pseudoExp_mul {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (D : ℕ)
    (p q : MvPolynomial (EdgeType G) ℝ) :
    pseudoExp G σ η D (p * q) =
      ∑ α ∈ p.support, ∑ β ∈ q.support,
        p.coeff α * q.coeff β *
          psiS G σ η D (symmDiff (oddSupp α) (oddSupp β)) := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, MvPolynomial.monomial_mul,
    pseudoExp_monomial, oddSupp_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  congr 2
  ext e
  simp only [Finset.mem_symmDiff]

/-- Positive semidefiniteness of `pseudoExp` on squares `p^2` with `2 * deg(p) ≤ D`. -/
theorem pseudoExp_sq_nonneg {V : Type u} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (η : ℝ) (hexp : IsEdgeExpander G η)
    (D : ℕ) (hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ))
    (p : MvPolynomial (EdgeType G) ℝ) (hdeg : 2 * p.totalDegree ≤ D) :
    0 ≤ pseudoExp G σ η D (p ^ 2) := by
  have hη : 0 < η := hexp.1
  have hDlt : (D : ℝ) / η < (Fintype.card V : ℝ) / 3 := by
    rw [div_lt_iff₀ hη]; linarith
  let SmallEdge := { S : Finset (EdgeType G) // 2 * S.card ≤ D }
  let rel : SmallEdge → SmallEdge → Prop := fun S₁ S₂ =>
    ∃ U : Finset V, (U.card : ℝ) ≤ (D : ℝ) / η ∧ edgeBoundaryE G U = symmDiff S₁.1 S₂.1
  have hrel_refl : ∀ S : SmallEdge, rel S S := fun S =>
    ⟨∅, by simp [div_nonneg (Nat.cast_nonneg D) (le_of_lt hη)],
      by rw [edgeBoundaryE_empty, symmDiff_self]; rfl⟩
  have hrel_symm : ∀ {S₁ S₂ : SmallEdge}, rel S₁ S₂ → rel S₂ S₁ := fun ⟨U, hU, hbd⟩ =>
    ⟨U, hU, by rw [hbd, symmDiff_comm]⟩
  have hrel_trans : ∀ {S₁ S₂ S₃ : SmallEdge}, rel S₁ S₂ → rel S₂ S₃ → rel S₁ S₃ := by
    intro S₁ S₂ S₃ ⟨U₁₂, h12, hbd12⟩ ⟨U₂₃, h23, hbd23⟩
    let U := symmDiff U₁₂ U₂₃
    have hbd : edgeBoundaryE G U = symmDiff S₁.1 S₃.1 := by
      rw [edgeBoundaryE_symmDiff, hbd12, hbd23]
      ext e; simp only [Finset.mem_symmDiff]; tauto
    have hbd_card : ((edgeBoundaryE G U).card : ℝ) ≤ (D : ℝ) := by
      rw [hbd]
      have hsub : symmDiff S₁.1 S₃.1 ⊆ S₁.1 ∪ S₃.1 := by
        intro e he; simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢; tauto
      have hle : (symmDiff S₁.1 S₃.1).card ≤ S₁.1.card + S₃.1.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁.1 S₃.1)
      have := S₁.2; have := S₃.2
      exact_mod_cast (by omega : (symmDiff S₁.1 S₃.1).card ≤ D)
    rcases expander_small_or_compl G η hexp D U hbd_card with hU | hUc
    · exact ⟨U, hU, hbd⟩
    · exfalso
      have hU_le : (U.card : ℝ) ≤ (U₁₂.card : ℝ) + (U₂₃.card : ℝ) := by
        have hsub : U ⊆ U₁₂ ∪ U₂₃ := by
          intro v hv; simp only [U, Finset.mem_symmDiff, Finset.mem_union] at hv ⊢; tauto
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le U₁₂ U₂₃)
      have hadd : (U.card : ℝ) + ((Uᶜ).card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_add_card_compl U :
          U.card + (Uᶜ).card = Fintype.card V)
      linarith
  let setoidSmall : Setoid SmallEdge := ⟨rel, ⟨hrel_refl, hrel_symm, hrel_trans⟩⟩
  let rep : SmallEdge → SmallEdge := fun S => Quotient.out (Quotient.mk setoidSmall S)
  have hrep_rel : ∀ S : SmallEdge, rel S (rep S) := by
    intro S
    have hq : Quotient.mk setoidSmall (rep S) = Quotient.mk setoidSmall S :=
      Quotient.out_eq (Quotient.mk setoidSmall S)
    exact hrel_symm (Quotient.exact hq)
  have hrep_eq_iff : ∀ S₁ S₂ : SmallEdge, rep S₁ = rep S₂ ↔ rel S₁ S₂ := by
    intro S₁ S₂
    constructor
    · intro heq
      exact hrel_trans (hrep_rel S₁) (heq ▸ hrel_symm (hrep_rel S₂))
    · intro hr
      have hq : Quotient.mk setoidSmall S₁ = Quotient.mk setoidSmall S₂ := Quotient.sound hr
      simp only [rep, hq]
  let eps : SmallEdge → ℝ := fun S => ∏ v ∈ Classical.choose (hrep_rel S), chargeSign (σ v)
  have hpsi_factor : ∀ S₁ S₂ : SmallEdge,
      psiS G σ η D (symmDiff S₁.1 S₂.1) =
        if rep S₁ = rep S₂ then eps S₁ * eps S₂ else 0 := by
    intro S₁ S₂
    by_cases hrep : rep S₁ = rep S₂
    · rw [if_pos hrep]
      let U₁ := Classical.choose (hrep_rel S₁)
      let U₂ := Classical.choose (hrep_rel S₂)
      have hU₁ := Classical.choose_spec (hrep_rel S₁)
      have hU₂ := Classical.choose_spec (hrep_rel S₂)
      let U := symmDiff U₁ U₂
      have hbd : edgeBoundaryE G U = symmDiff S₁.1 S₂.1 := by
        rw [edgeBoundaryE_symmDiff, hU₁.2, hU₂.2, hrep]
        ext e; simp only [Finset.mem_symmDiff]; tauto
      have hbd_card : ((edgeBoundaryE G U).card : ℝ) ≤ (D : ℝ) := by
        rw [hbd]
        have hsub : symmDiff S₁.1 S₂.1 ⊆ S₁.1 ∪ S₂.1 := by
          intro e he; simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢; tauto
        have hle : (symmDiff S₁.1 S₂.1).card ≤ S₁.1.card + S₂.1.card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le S₁.1 S₂.1)
        have := S₁.2; have := S₂.2
        exact_mod_cast (by omega : (symmDiff S₁.1 S₂.1).card ≤ D)
      have hU_small : (U.card : ℝ) ≤ (D : ℝ) / η := by
        rcases expander_small_or_compl G η hexp D U hbd_card with hU | hUc
        · exact hU
        · exfalso
          have hU_le : (U.card : ℝ) ≤ (U₁.card : ℝ) + (U₂.card : ℝ) := by
            have hsub : U ⊆ U₁ ∪ U₂ := by
              intro v hv; simp only [U, Finset.mem_symmDiff, Finset.mem_union] at hv ⊢; tauto
            exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le U₁ U₂)
          have hadd : (U.card : ℝ) + ((Uᶜ).card : ℝ) = (Fintype.card V : ℝ) := by
            exact_mod_cast (by simpa using Finset.card_add_card_compl U :
              U.card + (Uᶜ).card = Fintype.card V)
          linarith [hU₁.1, hU₂.1]
      rw [psiS_eq_of_witness G σ η hexp D hDη hU_small hbd, prod_chargeSign_symmDiff]
    · rw [if_neg hrep]
      have hnot : ¬ ∃ U : Finset V, (U.card : ℝ) ≤ (D : ℝ) / η ∧
          edgeBoundaryE G U = symmDiff S₁.1 S₂.1 := fun hex =>
        hrep ((hrep_eq_iff S₁ S₂).mpr hex)
      simp [psiS, hnot]
  have hsupp_small : ∀ α ∈ p.support, 2 * (oddSupp α).card ≤ D := by
    intro α hα
    have hle1 : (oddSupp α).card ≤ α.sum (fun _ k => k) := card_oddSupp_le_sum α
    have hle2 : α.sum (fun _ k => k) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
    omega
  let toSmall : { α // α ∈ p.support } → SmallEdge := fun α => ⟨oddSupp α.1, hsupp_small α.1 α.2⟩
  rw [sq, pseudoExp_mul]
  let f : { α // α ∈ p.support } → ℝ := fun α => p.coeff α.1 * eps (toSmall α)
  let g : { α // α ∈ p.support } → SmallEdge := fun α => rep (toSmall α)
  have h1 :
      (∑ α ∈ p.support, ∑ β ∈ p.support,
        p.coeff α * p.coeff β * psiS G σ η D (symmDiff (oddSupp α) (oddSupp β))) =
      ∑ α ∈ p.support.attach, ∑ β ∈ p.support.attach,
        if g α = g β then f α * f β else 0 := by
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hpsi_factor (toSmall α) (toSmall β)]
    dsimp only [f, g]
    split_ifs <;> ring
  have h2 :
      (∑ α ∈ p.support.attach, ∑ β ∈ p.support.attach,
        if g α = g β then f α * f β else 0) =
      ∑ r ∈ p.support.attach.image g,
        (∑ α ∈ p.support.attach.filter (fun α => g α = r), f α) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := g)
      (fun α hα => Finset.mem_image_of_mem g hα)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hgr : g α = r := (Finset.mem_filter.mp hα).2
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hgr]
    by_cases hgb : g β = r
    · simp [hgb]
    · have : r ≠ g β := fun h => hgb h.symm
      simp [hgb, this]
  rw [h1, h2]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 3. PSD Matrix Square Root, Degree-1 Pullback, and Congruence Modulo `boolIdeal` -/

/-- Every real symmetric PSD matrix admits a real symmetric square root. -/
lemma exists_symm_sqrt {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.transpose = S ∧ S * S = M := by
  let U := hM.1.eigenvectorUnitary
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => Real.sqrt (hM.1.eigenvalues i))
  let S : Matrix (Fin k) (Fin k) ℝ := Unitary.conjStarAlgAut ℝ _ U D
  refine ⟨S, ?_, ?_⟩
  · have hD : D.IsHermitian := by
      ext i j
      simp only [D, Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    have hS : S.IsHermitian := by
      show star S = S
      rw [show star S = Unitary.conjStarAlgAut ℝ _ U (star D) by exact (map_star _ D).symm]
      change Unitary.conjStarAlgAut ℝ _ U Dᴴ = S
      rw [hD.eq]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  · calc S * S
        = Unitary.conjStarAlgAut ℝ _ U (D * D) := (map_mul _ D D).symm
      _ = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues)) := by
          congr 1
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          simpa using Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
      _ = M := hM.1.spectral_theorem.symm

/-- The degree-`1` segment pullback algebra homomorphism
    `Φ(X_{e, j}) = ((X^+_j + X^-_j)/2) + ((X^+_j - X^-_j)/2) z_e`. -/
noncomputable def pullbackHom {V I : Type u} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (Xpos Xneg : I → ℝ) :
    MvPolynomial (EdgeType G × I) ℝ →ₐ[ℝ] MvPolynomial (EdgeType G) ℝ :=
  MvPolynomial.aeval fun p : EdgeType G × I =>
    MvPolynomial.C ((Xpos p.2 + Xneg p.2) / 2) +
      MvPolynomial.C ((Xpos p.2 - Xneg p.2) / 2) * MvPolynomial.X p.1

lemma pullbackHom_C {V I : Type u} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (Xpos Xneg : I → ℝ) (r : ℝ) :
    pullbackHom G Xpos Xneg (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [pullbackHom]

lemma totalDegree_pullbackHom_X_le_one {V I : Type u} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (Xpos Xneg : I → ℝ) (p : EdgeType G × I) :
    (pullbackHom G Xpos Xneg (MvPolynomial.X p)).totalDegree ≤ 1 := by
  simp only [pullbackHom, MvPolynomial.aeval_X]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_X]

/-- The degree-1 segment pullback does not increase `totalDegree`. -/
lemma totalDegree_pullbackHom_le {V I : Type u} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (Xpos Xneg : I → ℝ) (p : MvPolynomial (EdgeType G × I) ℝ) :
    (pullbackHom G Xpos Xneg p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
  rw [Finset.sup_le_iff]
  intro α hα
  have hmon : pullbackHom G Xpos Xneg (MvPolynomial.monomial α (p.coeff α)) =
      MvPolynomial.C (p.coeff α) *
        ∏ q ∈ α.support, (pullbackHom G Xpos Xneg (MvPolynomial.X q)) ^ (α q) := by
    rw [MvPolynomial.monomial_eq, map_mul, pullbackHom_C]
    congr 1
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun q _ => map_pow _ _ _
  rw [hmon]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finset_prod _ _) ?_
  have hsum_le :
      (∑ q ∈ α.support, ((pullbackHom G Xpos Xneg (MvPolynomial.X q)) ^ (α q)).totalDegree) ≤
      ∑ q ∈ α.support, α q := by
    refine Finset.sum_le_sum fun q _ => ?_
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have h1 := totalDegree_pullbackHom_X_le_one G Xpos Xneg q
    nlinarith
  exact le_trans hsum_le (MvPolynomial.le_totalDegree hα)

/-- Pulling back the affine readout `t.poly e` yields `X e`. -/
lemma pullbackHom_readout {V I : Type u} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (t : AffineReadout I)
    (Xpos Xneg : I → ℝ) (htpos : t.eval Xpos = 1) (htneg : t.eval Xneg = -1)
    (e : EdgeType G) :
    pullbackHom G Xpos Xneg (t.poly e) = MvPolynomial.X e := by
  unfold AffineReadout.poly
  simp only [map_add, map_sum, map_mul, pullbackHom_C]
  have hX : ∀ j : I, pullbackHom G Xpos Xneg (MvPolynomial.X (e, j)) =
      MvPolynomial.C ((Xpos j + Xneg j) / 2) +
        MvPolynomial.C ((Xpos j - Xneg j) / 2) * MvPolynomial.X e := fun j => by
    simp [pullbackHom]
  simp_rw [hX]
  have hlin :
      (∑ j : I, MvPolynomial.C (t.tlin j) *
        (MvPolynomial.C ((Xpos j + Xneg j) / 2) +
          MvPolynomial.C ((Xpos j - Xneg j) / 2) * MvPolynomial.X e)) =
      MvPolynomial.C (∑ j : I, t.tlin j * ((Xpos j + Xneg j) / 2)) +
        MvPolynomial.C (∑ j : I, t.tlin j * ((Xpos j - Xneg j) / 2)) * MvPolynomial.X e := by
    simp only [mul_add, ← mul_assoc, ← map_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
  rw [hlin, ← add_assoc, ← map_add]
  have hc0 : t.t0 + ∑ j : I, t.tlin j * ((Xpos j + Xneg j) / 2) = 0 := by
    have hsum : (∑ j : I, t.tlin j * ((Xpos j + Xneg j) / 2)) =
        ((∑ j : I, t.tlin j * Xpos j) + (∑ j : I, t.tlin j * Xneg j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold AffineReadout.eval at htpos htneg
    linarith
  have hc1 : (∑ j : I, t.tlin j * ((Xpos j - Xneg j) / 2)) = 1 := by
    have hsum : (∑ j : I, t.tlin j * ((Xpos j - Xneg j) / 2)) =
        ((∑ j : I, t.tlin j * Xpos j) - (∑ j : I, t.tlin j * Xneg j)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold AffineReadout.eval at htpos htneg
    linarith
  rw [hc0, hc1, map_zero, map_one, zero_add, one_mul]

/-- Entrywise congruence of polynomial matrices modulo `boolIdeal G`. -/
def MatCongr {V : Type u} [Fintype V] {α β : Type*} (G : SimpleGraph V)
    (M N : Matrix α β (MvPolynomial (EdgeType G) ℝ)) : Prop :=
  ∀ i j, M i j - N i j ∈ boolIdeal G

lemma MatCongr.refl {V : Type u} [Fintype V] {α β : Type*} (G : SimpleGraph V)
    (M : Matrix α β (MvPolynomial (EdgeType G) ℝ)) : MatCongr G M M := by
  intro i j; simp

lemma MatCongr.add {V : Type u} [Fintype V] {α β : Type*} {G : SimpleGraph V}
    {M₁ N₁ M₂ N₂ : Matrix α β (MvPolynomial (EdgeType G) ℝ)}
    (h1 : MatCongr G M₁ N₁) (h2 : MatCongr G M₂ N₂) :
    MatCongr G (M₁ + M₂) (N₁ + N₂) := by
  intro i j
  have : (M₁ + M₂) i j - (N₁ + N₂) i j = (M₁ i j - N₁ i j) + (M₂ i j - N₂ i j) := by
    simp; ring
  rw [this]
  exact Ideal.add_mem _ (h1 i j) (h2 i j)

lemma MatCongr.mul {V : Type u} [Fintype V] {α β γ : Type*} [Fintype β] {G : SimpleGraph V}
    {M₁ N₁ : Matrix α β (MvPolynomial (EdgeType G) ℝ)}
    {M₂ N₂ : Matrix β γ (MvPolynomial (EdgeType G) ℝ)}
    (h1 : MatCongr G M₁ N₁) (h2 : MatCongr G M₂ N₂) :
    MatCongr G (M₁ * M₂) (N₁ * N₂) := by
  intro i k
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j _ => ?_
  have : M₁ i j * M₂ j k - N₁ i j * N₂ j k =
      (M₁ i j - N₁ i j) * M₂ j k + N₁ i j * (M₂ j k - N₂ j k) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (h1 i j)) (Ideal.mul_mem_left _ _ (h2 j k))

lemma MatCongr.kronecker {V : Type u} [Fintype V] {α β γ δ : Type*} {G : SimpleGraph V}
    {M₁ N₁ : Matrix α β (MvPolynomial (EdgeType G) ℝ)}
    {M₂ N₂ : Matrix γ δ (MvPolynomial (EdgeType G) ℝ)}
    (h1 : MatCongr G M₁ N₁) (h2 : MatCongr G M₂ N₂) :
    MatCongr G (Matrix.kronecker M₁ M₂) (Matrix.kronecker N₁ N₂) := by
  intro ⟨i, k⟩ ⟨j, l⟩
  change M₁ i j * M₂ k l - N₁ i j * N₂ k l ∈ boolIdeal G
  have : M₁ i j * M₂ k l - N₁ i j * N₂ k l =
      (M₁ i j - N₁ i j) * M₂ k l + N₁ i j * (M₂ k l - N₂ k l) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (h1 i j)) (Ideal.mul_mem_left _ _ (h2 k l))

lemma finset_prod_sub_prod_mem_ideal {R ι : Type*} [CommRing R] (I : Ideal R)
    (s : Finset ι) (f g : ι → R) (h : ∀ i ∈ s, f i - g i ∈ I) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
    rw [hsplit]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (h a (Finset.mem_insert_self a s)))
      (Ideal.mul_mem_left _ _ (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma MatCongr.trace_pseudoExp_eq {V : Type u} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} (σ : V → Bool) (η : ℝ) (D : ℕ)
    {M N : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G) ℝ)}
    (h : MatCongr G M N) :
    pseudoExp G σ η D M.trace = pseudoExp G σ η D N.trace := by
  have hmem : M.trace - N.trace ∈ boolIdeal G := by
    simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun i _ => h i i
  have h0 := pseudoExp_eq_zero_of_mem_boolIdeal G σ η D hmem
  rw [map_sub] at h0
  linarith

/-- Entrywise `totalDegree` bound for a product of two polynomial matrices. -/
lemma totalDegree_matrix_mul_le {ι α β γ : Type*} [Fintype β]
    (A : Matrix α β (MvPolynomial ι ℝ)) (B : Matrix β γ (MvPolynomial ι ℝ))
    {dA dB : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ dA)
    (hB : ∀ j k, (B j k).totalDegree ≤ dB) (i : α) (k : γ) :
    ((A * B) i k).totalDegree ≤ dA + dB := by
  rw [Matrix.mul_apply]
  refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
  rw [Finset.sup_le_iff]
  intro j _
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hA i j) (hB j k))

/-- Trace of `U^⊤ * U` is the sum of squares of all entries of `U`. -/
lemma trace_transpose_mul_self {V : Type u} [Fintype V] {G : SimpleGraph V}
    {α : Type*} [Fintype α] {m : ℕ}
    (U : Matrix α (Fin m) (MvPolynomial (EdgeType G) ℝ)) :
    (U.transpose * U).trace = ∑ j : Fin m, ∑ i : α, (U i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-! ### 4. Main Theorem: Lemma 4.1 (`lem_4_1_spectrahedral_pullback_proved`) -/

theorem lem_4_1_spectrahedral_pullback_proved
    {I Q V : Type u} [Fintype I] [Fintype Q] [Fintype V]
    (S : Spectrahedron I Q) (_hcomp : IsCompact S.feasible)
    (t : AffineReadout I)
    (ht : ∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1)
    (Xpos Xneg : I → ℝ) (hXpos : Xpos ∈ S.feasible) (hXneg : Xneg ∈ S.feasible)
    (htpos : t.eval Xpos = 1) (htneg : t.eval Xneg = -1)
    (G : SimpleGraph V) (_hconn : G.Connected)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3)
    (_heven : Even (Fintype.card V)) (hn4 : 4 ≤ Fintype.card V)
    (η : ℝ) (hexp : IsEdgeExpander G η)
    (hηn : 4 < (η / 3) * (Fintype.card V : ℝ))
    (σ : V → Bool) (hσ : IsOddCharge σ)
    (m : ℕ) (hm : 1 ≤ m)
    (A : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ) (hlam0 : 0 < lam0)
    (hA : ∀ v : V, (A v).PosDef ∧ (A v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    let F := tseitinMatrixPoly G t σ A
    (∀ X : EdgeType G → (I → ℝ), (∀ e, X e ∈ S.feasible) →
      (tseitinMatrixEval G t σ A X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
    (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
      ¬ HasMatrixPutinarCert S m R F ε) ∧
    (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
      ¬ HasFullMatrixSchmudgenCert S m R F ε) := by
  dsimp only
  let Spos : ∀ a : Q, Matrix (Fin (S.k a)) (Fin (S.k a)) ℝ :=
    fun a => Classical.choose (exists_symm_sqrt (hXpos a))
  let Sneg : ∀ a : Q, Matrix (Fin (S.k a)) (Fin (S.k a)) ℝ :=
    fun a => Classical.choose (exists_symm_sqrt (hXneg a))
  have hSpos : ∀ a : Q, (Spos a).transpose = Spos a ∧ Spos a * Spos a = S.evalLMI a Xpos :=
    fun a => Classical.choose_spec (exists_symm_sqrt (hXpos a))
  have hSneg : ∀ a : Q, (Sneg a).transpose = Sneg a ∧ Sneg a * Sneg a = S.evalLMI a Xneg :=
    fun a => Classical.choose_spec (exists_symm_sqrt (hXneg a))
  let phi := pullbackHom G Xpos Xneg
  have hphiC : ∀ r : ℝ, phi (MvPolynomial.C r) = MvPolynomial.C r := pullbackHom_C G Xpos Xneg
  let Mmat : EdgeType G → ∀ a : Q,
      Matrix (Fin (S.k a)) (Fin (S.k a)) (MvPolynomial (EdgeType G) ℝ) :=
    fun e a =>
      (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e)) • (Spos a).map MvPolynomial.C +
      (MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e)) • (Sneg a).map MvPolynomial.C
  have hMmat_symm : ∀ e a, (Mmat e a).transpose = Mmat e a := by
    intro e a
    apply Matrix.ext
    intro i j
    have hp := congr_fun (congr_fun (hSpos a).1 i) j
    have hn := congr_fun (congr_fun (hSneg a).1 i) j
    simp only [Mmat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [Matrix.transpose_apply] at hp hn
    rw [hp, hn]
  have hMmat_deg : ∀ e a i j, (Mmat e a i j).totalDegree ≤ 1 := by
    intro e a i j
    simp only [Mmat, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · simp [MvPolynomial.totalDegree_X]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      rw [show (1 : MvPolynomial (EdgeType G) ℝ) - MvPolynomial.X e =
          1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X e by simp [sub_eq_add_neg]]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  -- Key congruence: Φ(G_a(X_e)) ≡ M_a(z_e)^2 (mod boolIdeal G).
  have hLMI_congr : ∀ e a, MatCongr G ((S.polyLMI e a).map phi) (Mmat e a * Mmat e a) := by
    intro e a i j
    have hlhs : ((S.polyLMI e a).map phi) i j =
        MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) * MvPolynomial.C (S.evalLMI a Xpos i j) +
        MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) * MvPolynomial.C (S.evalLMI a Xneg i j) := by
      simp only [Matrix.map_apply, Spectrahedron.polyLMI, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, hphiC,
        Spectrahedron.evalLMI]
      have hX : ∀ idx : I, phi (MvPolynomial.X (e, idx)) =
          MvPolynomial.C ((Xpos idx + Xneg idx) / 2) +
            MvPolynomial.C ((Xpos idx - Xneg idx) / 2) * MvPolynomial.X e := fun idx => by
        simp [phi, pullbackHom]
      simp_rw [hX]
      have hconst : MvPolynomial.C (S.G0 a i j) =
          MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) * MvPolynomial.C (S.G0 a i j) +
          MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) * MvPolynomial.C (S.G0 a i j) := by
        have hhalf : MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) =
            (1 : MvPolynomial (EdgeType G) ℝ) := by
          rw [← map_add]; norm_num
        calc MvPolynomial.C (S.G0 a i j)
            = (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) *
                MvPolynomial.C (S.G0 a i j) := by rw [hhalf, one_mul]
          _ = _ := by ring
      have hlin :
          (∑ x : I, (MvPolynomial.C ((Xpos x + Xneg x) / 2) +
            MvPolynomial.C ((Xpos x - Xneg x) / 2) * MvPolynomial.X e) * MvPolynomial.C (S.Glin a x i j)) =
          (∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) *
            (MvPolynomial.C (Xpos x) * MvPolynomial.C (S.Glin a x i j))) +
          (∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) *
            (MvPolynomial.C (Xneg x) * MvPolynomial.C (S.Glin a x i j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have h1 : (MvPolynomial.C ((Xpos idx + Xneg idx) / 2) : MvPolynomial (EdgeType G) ℝ) =
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (Xpos idx) +
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (Xneg idx) := by
          rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
        have h2 : (MvPolynomial.C ((Xpos idx - Xneg idx) / 2) : MvPolynomial (EdgeType G) ℝ) =
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (Xpos idx) -
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (Xneg idx) := by
          rw [← map_mul, ← map_mul, ← map_sub]; congr 1; ring
        rw [h1, h2]
        ring
      rw [hlin]
      conv_rhs =>
        lhs
        rw [mul_add, Finset.mul_sum]
      conv_rhs =>
        rhs
        rw [mul_add, Finset.mul_sum]
      calc MvPolynomial.C (S.G0 a i j) +
            ((∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) *
                (MvPolynomial.C (Xpos x) * MvPolynomial.C (S.Glin a x i j))) +
             (∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) *
                (MvPolynomial.C (Xneg x) * MvPolynomial.C (S.Glin a x i j))))
          = (MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) * MvPolynomial.C (S.G0 a i j) +
             MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) * MvPolynomial.C (S.G0 a i j)) +
            ((∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 + MvPolynomial.X e) *
                (MvPolynomial.C (Xpos x) * MvPolynomial.C (S.Glin a x i j))) +
             (∑ x : I, MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X e) *
                (MvPolynomial.C (Xneg x) * MvPolynomial.C (S.Glin a x i j)))) := by rw [← hconst]
        _ = _ := by ring
    have hdiff : ((S.polyLMI e a).map phi) i j - (Mmat e a * Mmat e a) i j =
        -((MvPolynomial.C (1 / 4 : ℝ) *
            MvPolynomial.C (((Spos a - Sneg a) * (Spos a - Sneg a)) i j)) *
          ((MvPolynomial.X e) ^ 2 - 1)) := by
      rw [hlhs, ← (hSpos a).2, ← (hSneg a).2]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Mmat, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, map_sum, map_mul, map_sub,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hhalf : (MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (EdgeType G) ℝ) =
          (2 : MvPolynomial (EdgeType G) ℝ) * MvPolynomial.C (1 / 4 : ℝ) := by
        have h2 : (2 : MvPolynomial (EdgeType G) ℝ) = MvPolynomial.C (2 : ℝ) :=
          (map_ofNat MvPolynomial.C 2).symm
        rw [h2, ← map_mul]; norm_num
      have h4q2 : (4 : MvPolynomial (EdgeType G) ℝ) * (MvPolynomial.C (1 / 4 : ℝ)) ^ 2 =
          MvPolynomial.C (1 / 4 : ℝ) := by
        have h4 : (4 : MvPolynomial (EdgeType G) ℝ) = MvPolynomial.C (4 : ℝ) :=
          (map_ofNat MvPolynomial.C 4).symm
        rw [sq, h4, ← map_mul, ← map_mul]; norm_num
      set q : MvPolynomial (EdgeType G) ℝ := MvPolynomial.C (1 / 4 : ℝ)
      set z : MvPolynomial (EdgeType G) ℝ := MvPolynomial.X e
      set a1 := MvPolynomial.C (Spos a i k)
      set a2 := MvPolynomial.C (Spos a k j)
      set b1 := MvPolynomial.C (Sneg a i k)
      set b2 := MvPolynomial.C (Sneg a k j)
      have hident :
          2 * q * (1 + z) * (a1 * a2) + 2 * q * (1 - z) * (b1 * b2) -
            (2 * q * (1 + z) * a1 + 2 * q * (1 - z) * b1) *
            (2 * q * (1 + z) * a2 + 2 * q * (1 - z) * b2) =
          2 * q * (1 + z) * (a1 * a2) + 2 * q * (1 - z) * (b1 * b2) -
            (4 * q ^ 2) * (((1 + z) * a1 + (1 - z) * b1) * ((1 + z) * a2 + (1 - z) * b2)) := by
        ring
      rw [hhalf, hident, h4q2]
      ring
    rw [hdiff]
    exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨e, rfl⟩))
  have hLHS_val : ∀ (D : ℕ), 4 ≤ D → (D : ℝ) < (η / 3) * (Fintype.card V : ℝ) →
      pseudoExp G σ η D
        (((tseitinMatrixPoly G t σ A -
            (MvPolynomial.C ε : MvPolynomial (EdgeType G × I) ℝ) •
              (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))).map phi).trace) =
      -(ε * (m : ℝ)) := by
    intro D hD4 hDη
    have hmap_sub :
        (tseitinMatrixPoly G t σ A -
            (MvPolynomial.C ε : MvPolynomial (EdgeType G × I) ℝ) •
              (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))).map phi =
        (tseitinMatrixPoly G t σ A).map phi -
          (MvPolynomial.C ε : MvPolynomial (EdgeType G) ℝ) •
            (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G) ℝ)) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, map_sub, map_mul, hphiC]
      split_ifs <;> simp
    rw [hmap_sub, Matrix.trace_sub, map_sub]
    have htrF : ((tseitinMatrixPoly G t σ A).map phi).trace =
        ∑ v : V, MvPolynomial.C (A v).trace *
          (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, MvPolynomial.X e) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, tseitinMatrixPoly,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_sub, map_one, map_mul,
        map_prod, hphiC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hprod : (∏ e ∈ incidentEdges G v, phi (t.poly e)) =
          ∏ e ∈ incidentEdges G v, MvPolynomial.X e :=
        Finset.prod_congr rfl fun e _ => pullbackHom_readout G t Xpos Xneg htpos htneg e
      simp_rw [hprod]
      rw [← Finset.mul_sum, mul_comm]
    have hF0 : pseudoExp G σ η D ((tseitinMatrixPoly G t σ A).map phi).trace = 0 := by
      rw [htrF, map_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [show MvPolynomial.C (A v).trace *
            (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, MvPolynomial.X e) =
          (A v).trace •
            (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, MvPolynomial.X e)
          by rw [MvPolynomial.smul_eq_C_mul],
        map_smul, pseudoExp_vertex_tseitin G hreg hn4 η hexp σ D hD4 hDη v, smul_zero]
    have htrI : ((MvPolynomial.C ε : MvPolynomial (EdgeType G) ℝ) •
        (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G) ℝ))).trace =
        MvPolynomial.C (ε * (m : ℝ)) := by
      simp [Matrix.trace, map_mul, map_natCast, mul_comm]
    rw [hF0, htrI, pseudoExp_C G σ η hexp D hDη (ε * (m : ℝ)), zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    exact part1_pointwise_lower_bound S t ht G σ hσ m A lam0 hlam0 hA X hX
  · -- Part (2): Matrix-Putinar lower bound (1 ≤ R < (η/6)|V|)
    intro R hR1 hRlt ⟨sos, put, hcert⟩
    let D := max (2 * R) 4
    have hD4 : 4 ≤ D := le_max_right _ _
    have h2R_le_D : 2 * R ≤ D := le_max_left _ _
    have hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ) := by
      have h2R : (2 * R : ℝ) < (η / 3) * (Fintype.card V : ℝ) := by linarith
      simp only [D]
      push_cast
      exact max_lt h2R hηn
    have hcert_phi :
        pseudoExp G σ η D
          (((tseitinMatrixPoly G t σ A -
              (MvPolynomial.C ε : MvPolynomial (EdgeType G × I) ℝ) •
                (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))).map phi).trace) =
        (sos.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum +
        (put.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum := by
      rw [hcert]
      have hmap_add : ∀ (X Y : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ)),
          (X + Y).map phi = X.map phi + Y.map phi := fun _ _ => by
        apply Matrix.ext; intro i j; simp
      have hmap_list : ∀ (L : List (Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))),
          (L.sum.map phi).trace = (L.map fun X => (X.map phi).trace).sum := by
        intro L
        induction L with
        | nil => simp [Matrix.trace]
        | cons hd tl ih =>
          rw [List.sum_cons, hmap_add, Matrix.trace_add, ih, List.map_cons, List.sum_cons]
      have hpe_list : ∀ (L : List (MvPolynomial (EdgeType G) ℝ)),
          pseudoExp G σ η D L.sum = (L.map (pseudoExp G σ η D)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih => rw [List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
      rw [hmap_add, Matrix.trace_add, map_add, hmap_list, hmap_list, hpe_list, hpe_list]
      simp [List.map_map, Function.comp_def]
    rw [hLHS_val D hD4 hDη] at hcert_phi
    have hsos_nn : 0 ≤ (sos.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨term, _, rfl⟩
      let U := term.W.map phi
      have heval : term.eval.map phi = U.transpose * U := by
        apply Matrix.ext; intro i j
        simp [MatrixSoSTerm.eval, U, Matrix.mul_apply, map_sum, map_mul]
      rw [heval, trace_transpose_mul_self, map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      refine pseudoExp_sq_nonneg G σ η hexp D hDη (U i j) ?_
      have hdegU : (U i j).totalDegree ≤ R :=
        le_trans (totalDegree_pullbackHom_le G Xpos Xneg _) (term.hdeg i j)
      omega
    have hput_nn : 0 ≤ (put.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨term, _, rfl⟩
      let Wphi := term.W.map phi
      let Mkr : Matrix (Fin (S.k term.a) × Fin term.r) (Fin (S.k term.a) × Fin term.r)
          (MvPolynomial (EdgeType G) ℝ) :=
        Matrix.kronecker (Mmat term.e term.a) 1
      let U := Mkr * Wphi
      have hMkr_symm : Mkr.transpose = Mkr := by
        apply Matrix.ext; intro ⟨i, k⟩ ⟨j, l⟩
        have hsym := congr_fun (congr_fun (hMmat_symm term.e term.a) i) j
        rw [Matrix.transpose_apply] at hsym
        change Mmat term.e term.a j i * (1 : Matrix (Fin term.r) (Fin term.r) _) l k =
          Mmat term.e term.a i j * (1 : Matrix (Fin term.r) (Fin term.r) _) k l
        rw [hsym, Matrix.one_apply, Matrix.one_apply]
        by_cases hkl : k = l
        · subst hkl; simp
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkl, hlk]
      have hmid : MatCongr G
          (Matrix.kronecker ((S.polyLMI term.e term.a).map phi)
            (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)))
          (Mkr.transpose * Mkr) := by
        have hMkr_sq : Mkr.transpose * Mkr =
            Matrix.kronecker (Mmat term.e term.a * Mmat term.e term.a)
              (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) := by
          rw [hMkr_symm]
          simpa [Mkr] using (Matrix.mul_kronecker_mul
            (Mmat term.e term.a) (Mmat term.e term.a)
            (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) 1).symm
        rw [hMkr_sq]
        exact (hLMI_congr term.e term.a).kronecker (MatCongr.refl G _)
      have heval_phi : term.eval.map phi =
          Wphi.transpose *
            Matrix.kronecker ((S.polyLMI term.e term.a).map phi)
              (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) *
            Wphi := by
        apply Matrix.ext; intro i j
        simp only [MatrixPutinarTerm.eval, Matrix.map_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Wphi, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rcases k with ⟨k1, k2⟩
        rcases l with ⟨l1, l2⟩
        change phi (S.polyLMI term.e term.a l1 k1 * (1 : Matrix (Fin term.r) (Fin term.r) _) l2 k2) =
          phi (S.polyLMI term.e term.a l1 k1) * (1 : Matrix (Fin term.r) (Fin term.r) _) l2 k2
        rw [map_mul, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hterm_congr : MatCongr G (term.eval.map phi) (U.transpose * U) := by
        rw [heval_phi]
        have hUU : U.transpose * U = Wphi.transpose * (Mkr.transpose * Mkr) * Wphi := by
          simp [U, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hUU, Matrix.mul_assoc]
        have h1 := ((MatCongr.refl G Wphi.transpose).mul hmid).mul (MatCongr.refl G Wphi)
        simpa [Matrix.mul_assoc] using h1
      rw [hterm_congr.trace_pseudoExp_eq σ η D, trace_transpose_mul_self, map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      refine pseudoExp_sq_nonneg G σ η hexp D hDη (U i j) ?_
      have hMkr_deg : ∀ a b, (Mkr a b).totalDegree ≤ 1 := by
        intro ⟨i1, k1⟩ ⟨j1, l1⟩
        change (Mmat term.e term.a i1 j1 * (1 : Matrix (Fin term.r) (Fin term.r) _) k1 l1).totalDegree ≤ 1
        rw [Matrix.one_apply]
        split_ifs
        · simpa using hMmat_deg term.e term.a i1 j1
        · simp
      have hW_deg : ∀ a b, (Wphi a b).totalDegree ≤ R - 1 := by
        intro a b
        have hd := term.hdeg a b
        have hphi_le : (Wphi a b).totalDegree ≤ (term.W a b).totalDegree :=
          totalDegree_pullbackHom_le G Xpos Xneg (term.W a b)
        omega
      have hU_deg : (U i j).totalDegree ≤ 1 + (R - 1) :=
        totalDegree_matrix_mul_le Mkr Wphi hMkr_deg hW_deg i j
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  · -- Part (3): Full Matrix-Schmüdgen lower bound (1 ≤ R < (η/12)|V|)
    intro R hR1 hRlt ⟨terms, hcert⟩
    let D := max (4 * R) 4
    have hD4 : 4 ≤ D := le_max_right _ _
    have h4R_le_D : 4 * R ≤ D := le_max_left _ _
    have hDη : (D : ℝ) < (η / 3) * (Fintype.card V : ℝ) := by
      have h4R : (4 * R : ℝ) < (η / 3) * (Fintype.card V : ℝ) := by linarith
      simp only [D]
      push_cast
      exact max_lt h4R hηn
    have hcert_phi :
        pseudoExp G σ η D
          (((tseitinMatrixPoly G t σ A -
              (MvPolynomial.C ε : MvPolynomial (EdgeType G × I) ℝ) •
                (1 : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))).map phi).trace) =
        (terms.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum := by
      rw [hcert]
      have hmap_add : ∀ (X Y : Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ)),
          (X + Y).map phi = X.map phi + Y.map phi := fun _ _ => by
        apply Matrix.ext; intro i j; simp
      have hmap_list : ∀ (L : List (Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ))),
          (L.sum.map phi).trace = (L.map fun X => (X.map phi).trace).sum := by
        intro L
        induction L with
        | nil => simp [Matrix.trace]
        | cons hd tl ih =>
          rw [List.sum_cons, hmap_add, Matrix.trace_add, ih, List.map_cons, List.sum_cons]
      have hpe_list : ∀ (L : List (MvPolynomial (EdgeType G) ℝ)),
          pseudoExp G σ η D L.sum = (L.map (pseudoExp G σ η D)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih => rw [List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
      rw [hmap_list, hpe_list]
      simp [List.map_map, Function.comp_def]
    rw [hLHS_val D hD4 hDη] at hcert_phi
    have hterms_nn : 0 ≤
        (terms.map fun term => pseudoExp G σ η D ((term.eval.map phi).trace)).sum := by
      refine List.sum_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨term, _, rfl⟩
      let Wphi := term.W.map phi
      let Mkron : Matrix (KronIdx S term.factors) (KronIdx S term.factors)
          (MvPolynomial (EdgeType G) ℝ) :=
        Matrix.of fun α β =>
          ∏ j : Fin term.factors.length,
            Mmat (term.factors.get j).1 (term.factors.get j).2 (α j) (β j)
      have hMkron_symm : Mkron.transpose = Mkron := by
        apply Matrix.ext; intro α β
        simp only [Mkron, Matrix.transpose_apply, Matrix.of_apply]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hsym := congr_fun (congr_fun
          (hMmat_symm (term.factors.get j).1 (term.factors.get j).2) (α j)) (β j)
        simpa [Matrix.transpose_apply] using hsym
      have hMkron_sq : ∀ α β,
          (Mkron * Mkron) α β =
          ∏ j : Fin term.factors.length,
            (Mmat (term.factors.get j).1 (term.factors.get j).2 *
             Mmat (term.factors.get j).1 (term.factors.get j).2) (α j) (β j) := by
        intro α β
        simp only [Matrix.mul_apply, Mkron, Matrix.of_apply]
        have hstep1 :
            (∑ γ : KronIdx S term.factors,
              (∏ j : Fin term.factors.length,
                Mmat (term.factors.get j).1 (term.factors.get j).2 (α j) (γ j)) *
              (∏ j : Fin term.factors.length,
                Mmat (term.factors.get j).1 (term.factors.get j).2 (γ j) (β j))) =
            ∑ γ : KronIdx S term.factors,
              ∏ j : Fin term.factors.length,
                Mmat (term.factors.get j).1 (term.factors.get j).2 (α j) (γ j) *
                Mmat (term.factors.get j).1 (term.factors.get j).2 (γ j) (β j) :=
          Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
        rw [hstep1]
        exact (Fintype.prod_sum (fun (j : Fin term.factors.length)
          (γj : Fin (S.k (term.factors.get j).2)) =>
            Mmat (term.factors.get j).1 (term.factors.get j).2 (α j) γj *
            Mmat (term.factors.get j).1 (term.factors.get j).2 γj (β j))).symm
      have hkron_congr : MatCongr G ((kronPolyLMI S term.factors).map phi) (Mkron * Mkron) := by
        intro α β
        rw [hMkron_sq]
        simp only [Matrix.map_apply, kronPolyLMI, Matrix.of_apply, map_prod]
        refine finset_prod_sub_prod_mem_ideal (boolIdeal G) Finset.univ _ _ fun j _ => ?_
        exact hLMI_congr (term.factors.get j).1 (term.factors.get j).2 (α j) (β j)
      let Mkr : Matrix (KronIdx S term.factors × Fin term.r)
          (KronIdx S term.factors × Fin term.r) (MvPolynomial (EdgeType G) ℝ) :=
        Matrix.kronecker Mkron 1
      let U := Mkr * Wphi
      have hMkr_symm : Mkr.transpose = Mkr := by
        apply Matrix.ext; intro ⟨α, k⟩ ⟨β, l⟩
        have hsym := congr_fun (congr_fun hMkron_symm α) β
        rw [Matrix.transpose_apply] at hsym
        change Mkron β α * (1 : Matrix (Fin term.r) (Fin term.r) _) l k =
          Mkron α β * (1 : Matrix (Fin term.r) (Fin term.r) _) k l
        rw [hsym, Matrix.one_apply, Matrix.one_apply]
        by_cases hkl : k = l
        · subst hkl; simp
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkl, hlk]
      have hmid : MatCongr G
          (Matrix.kronecker ((kronPolyLMI S term.factors).map phi)
            (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)))
          (Mkr.transpose * Mkr) := by
        have hMkr_sq : Mkr.transpose * Mkr =
            Matrix.kronecker (Mkron * Mkron)
              (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) := by
          rw [hMkr_symm]
          simpa [Mkr] using (Matrix.mul_kronecker_mul Mkron Mkron
            (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) 1).symm
        rw [hMkr_sq]
        exact hkron_congr.kronecker (MatCongr.refl G _)
      have heval_phi : term.eval.map phi =
          Wphi.transpose *
            Matrix.kronecker ((kronPolyLMI S term.factors).map phi)
              (1 : Matrix (Fin term.r) (Fin term.r) (MvPolynomial (EdgeType G) ℝ)) *
            Wphi := by
        apply Matrix.ext; intro i j
        simp only [MatrixSchmudgenTerm.eval, Matrix.map_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Wphi, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        rcases k with ⟨k1, k2⟩
        rcases l with ⟨l1, l2⟩
        change phi (kronPolyLMI S term.factors l1 k1 * (1 : Matrix (Fin term.r) (Fin term.r) _) l2 k2) =
          phi (kronPolyLMI S term.factors l1 k1) * (1 : Matrix (Fin term.r) (Fin term.r) _) l2 k2
        rw [map_mul, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hterm_congr : MatCongr G (term.eval.map phi) (U.transpose * U) := by
        rw [heval_phi]
        have hUU : U.transpose * U = Wphi.transpose * (Mkr.transpose * Mkr) * Wphi := by
          simp [U, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hUU, Matrix.mul_assoc]
        have h1 := ((MatCongr.refl G Wphi.transpose).mul hmid).mul (MatCongr.refl G Wphi)
        simpa [Matrix.mul_assoc] using h1
      rw [hterm_congr.trace_pseudoExp_eq σ η D, trace_transpose_mul_self, map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      refine pseudoExp_sq_nonneg G σ η hexp D hDη (U i j) ?_
      have hMkron_deg : ∀ α β, (Mkron α β).totalDegree ≤ term.factors.length := by
        intro α β
        simp only [Mkron, Matrix.of_apply]
        refine le_trans (MvPolynomial.totalDegree_finset_prod _ _) ?_
        calc (∑ j : Fin term.factors.length,
                (Mmat (term.factors.get j).1 (term.factors.get j).2 (α j) (β j)).totalDegree)
            ≤ ∑ _j : Fin term.factors.length, (1 : ℕ) :=
              Finset.sum_le_sum fun j _ => hMmat_deg _ _ _ _
          _ = term.factors.length := by simp
      have hMkr_deg : ∀ a b, (Mkr a b).totalDegree ≤ term.factors.length := by
        intro ⟨α, k⟩ ⟨β, l⟩
        change (Mkron α β * (1 : Matrix (Fin term.r) (Fin term.r) _) k l).totalDegree ≤
          term.factors.length
        rw [Matrix.one_apply]
        split_ifs
        · simpa using hMkron_deg α β
        · simp
      have hU_deg2 : 2 * (U i j).totalDegree ≤ 4 * R := by
        rw [show U i j = ∑ a : KronIdx S term.factors × Fin term.r, Mkr i a * Wphi a j
          by rfl]
        have hsup : (∑ a : KronIdx S term.factors × Fin term.r, Mkr i a * Wphi a j).totalDegree ≤
            2 * R := by
          refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
          rw [Finset.sup_le_iff]
          intro a _
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          have h1 := hMkr_deg i a
          have h2 : (Wphi a j).totalDegree ≤ (term.W a j).totalDegree :=
            totalDegree_pullbackHom_le G Xpos Xneg (term.W a j)
          have h3 := term.hdeg a j
          omega
        omega
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith

end ProofComplexity.Proofs.Positivstellensatz
