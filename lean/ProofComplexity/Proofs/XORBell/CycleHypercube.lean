/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.XORBell
public import ProofComplexity.Proofs.XORBell.BasicIdentities
public import ProofComplexity.Proofs.XORBell.SoSLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Theorem 1.4(a): Connected Three-Regime Phase Diagram on `C_{2m+1} □ Q_d`

Proves `thm_1_4_a_cycle_hypercube_proved` (with zero cited hypotheses) for all `m ≥ 1`
and `d ≥ 2` on `H = C_{2m+1} □ Q_d`:
- Exact classical maximum `β_C = 2^d (2d(2m + 1) + 8m)`,
- Exact quantum maximum `β_Q = 2^d (2m + 1) (2d + 2 + 2 cos(π / (2m + 1)))`,
  attained by an explicit 1-qubit-per-party `|Φ^+⟩` strategy,
- Additive gap `β_Q - β_C ≥ 2^d` (and `> 2 · 2^d` for `m ≥ 2`),
- Complete three-regime phase diagram:
  `γ < β_C → d_NCSoS = ⊤ ∧ d_SoS = ⊤`,
  `β_C ≤ γ < β_Q → d_NCSoS = ⊤ ∧ d_SoS = 4`,
  `γ ≥ β_Q → d_NCSoS = 2 ∧ d_SoS = 2`.
-/

open scoped Classical Matrix

namespace ProofComplexity.Proofs.XORBell.CycleHypercube

open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Proofs.XORBell

/-! ### 1. Cartesian Product Laplacian Decomposition -/

lemma boxProd_adj_filter_card {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    (Finset.univ.filter ((boxProd G₁ G₂).Adj p)).card =
      (Finset.univ.filter (G₁.Adj p.1)).card + (Finset.univ.filter (G₂.Adj p.2)).card := by
  have hpart :
      Finset.univ.filter ((boxProd G₁ G₂).Adj p) =
        (Finset.univ.filter (G₁.Adj p.1)).image (fun u => (u, p.2)) ∪
        (Finset.univ.filter (G₂.Adj p.2)).image (fun w => (p.1, w)) := by
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    dsimp only [boxProd]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨w, h2, h1, rfl⟩
      · exact Or.inl ⟨u, h2, rfl, h1⟩
    · rintro (⟨u', hu', rfl, rfl⟩ | ⟨w', hw', rfl, rfl⟩)
      · exact Or.inr ⟨rfl, hu'⟩
      · exact Or.inl ⟨rfl, hw'⟩
  have hdisj : Disjoint
      ((Finset.univ.filter (G₁.Adj p.1)).image (fun u => (u, p.2)))
      ((Finset.univ.filter (G₂.Adj p.2)).image (fun w => (p.1, w))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨w, hw, hEq⟩
    have h1 : p.1 = u := congr_arg Prod.fst hEq
    exact G₁.loopless.irrefl p.1 (h1 ▸ (Finset.mem_filter.mp hu).2)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · intro a b h; exact congr_arg Prod.snd h
  · intro a b h; exact congr_arg Prod.fst h

lemma graphLaplacian_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (p q : V₁ × V₂) :
    graphLaplacian (boxProd G₁ G₂) p q =
      (if p.2 = q.2 then graphLaplacian G₁ p.1 q.1 else 0) +
      (if p.1 = q.1 then graphLaplacian G₂ p.2 q.2 else 0) := by
  unfold graphLaplacian
  simp only [Matrix.of_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2
    simp only [hpq, ↓reduceIte]
    rw [← hpq, boxProd_adj_filter_card]
    push_cast
    ring
  · have hpq : p ≠ q := fun h => h2 (congr_arg Prod.snd h)
    have hadj : (boxProd G₁ G₂).Adj p q ↔ G₂.Adj p.2 q.2 := by
      simp only [boxProd, h1, h2, true_and, false_and, or_false]
    simp only [hpq, h1, h2, ↓reduceIte, zero_add, hadj]
  · have hpq : p ≠ q := fun h => h1 (congr_arg Prod.fst h)
    have hadj : (boxProd G₁ G₂).Adj p q ↔ G₁.Adj p.1 q.1 := by
      simp only [boxProd, h1, h2, true_and, false_and, false_or]
    simp only [hpq, h1, h2, ↓reduceIte, add_zero, hadj]
  · have hpq : p ≠ q := fun h => h1 (congr_arg Prod.fst h)
    have hadj : ¬ (boxProd G₁ G₂).Adj p q := by
      simp only [boxProd, h1, h2, false_and, or_self, not_false_eq_true]
    simp only [hpq, h1, h2, ↓reduceIte, hadj, add_zero]

/-- Bilinear form of the graph Laplacian `fᵀ L(H) g`. -/
noncomputable def lapBilin {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, f u * graphLaplacian H u v * g v

lemma lapBilin_boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (f g : V₁ × V₂ → ℝ) :
    lapBilin (boxProd G₁ G₂) f g =
      (∑ y : V₂, lapBilin G₁ (fun u => f (u, y)) (fun u => g (u, y))) +
      (∑ k : V₁, lapBilin G₂ (fun w => f (k, w)) (fun w => g (k, w))) := by
  unfold lapBilin
  simp_rw [graphLaplacian_boxProd, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
    have hinner : ∀ v : V₁,
        (∑ y' : V₂, f (u, y) * (if y = y' then graphLaplacian G₁ u v else 0) * g (v, y')) =
        f (u, y) * graphLaplacian G₁ u v * g (v, y) := by
      intro v
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne; simp [hne.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    exact Finset.sum_congr rfl fun v _ => hinner v
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; simp [hne.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk

lemma graphLaplacian_symm {V : Type*} [Fintype V] (H : SimpleGraph V) (u v : V) :
    graphLaplacian H u v = graphLaplacian H v u := by
  unfold graphLaplacian
  simp only [Matrix.of_apply]
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceIte, H.adj_comm]

lemma lapBilin_symm {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V → ℝ) :
    lapBilin H f g = lapBilin H g f := by
  unfold lapBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [graphLaplacian_symm]
  ring

lemma lapBilin_polarization {V : Type*} [Fintype V] (H : SimpleGraph V) (a b : V → ℝ) :
    lapBilin H a b =
      (1 / 2 : ℝ) * lapBilin H a a + (1 / 2 : ℝ) * lapBilin H b b -
      (1 / 2 : ℝ) * lapBilin H (fun u => a u - b u) (fun u => a u - b u) := by
  have hexp : lapBilin H (fun u => a u - b u) (fun u => a u - b u) =
      lapBilin H a a + lapBilin H b b - 2 * lapBilin H a b := by
    have hsym := lapBilin_symm H b a
    unfold lapBilin at hsym ⊢
    have hterm : ∀ u v : V,
        (a u - b u) * graphLaplacian H u v * (a v - b v) =
          a u * graphLaplacian H u v * a v + b u * graphLaplacian H u v * b v -
          a u * graphLaplacian H u v * b v - b u * graphLaplacian H u v * a v := by
      intro u v; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  linarith

/-! ### 2. Odd Cycle `C_{2m+1}` and Hypercube `Q_d` Laplacian Formulas -/

lemma oddCycleGraph_adj_filter (m : ℕ) (hm : 1 ≤ m) (u : ZMod (2 * m + 1)) :
    Finset.univ.filter ((oddCycleGraph m).Adj u) = {u + 1, u - 1} := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  dsimp only [oddCycleGraph]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr (eq_sub_of_add_eq h.symm)
  · rintro (rfl | rfl)
    · refine ⟨?_, Or.inl rfl⟩
      intro h; apply h1ne0
      have := congr_arg (fun z : ZMod (2 * m + 1) => z - u) h
      simpa using this.symm
    · refine ⟨?_, Or.inr (by ring)⟩
      intro h; apply h1ne0
      have := congr_arg (fun z : ZMod (2 * m + 1) => u - z) h
      simpa using this.symm

lemma oddCycleGraph_deg (m : ℕ) (hm : 1 ≤ m) (u : ZMod (2 * m + 1)) :
    (Finset.univ.filter ((oddCycleGraph m).Adj u)).card = 2 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  rw [oddCycleGraph_adj_filter m hm u, Finset.card_pair]
  intro h
  have h2 : (2 : ZMod (2 * m + 1)) = 0 := by linear_combination h
  have hv : ((2 : ℕ) : ZMod (2 * m + 1)).val = 0 := by simpa using congr_arg ZMod.val h2
  rw [ZMod.val_natCast_of_lt (by omega)] at hv
  omega

lemma lapBilin_oddCycleGraph_diag (m : ℕ) (hm : 1 ≤ m) (f : ZMod (2 * m + 1) → ℝ) :
    lapBilin (oddCycleGraph m) f f =
      ∑ k : ZMod (2 * m + 1), (f k - f (k + 1)) ^ 2 := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  have h2ne0 : (2 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have hv : ((2 : ℕ) : ZMod (2 * m + 1)).val = 0 := by simpa using congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hrow : ∀ u : ZMod (2 * m + 1),
      ∑ v : ZMod (2 * m + 1), f u * graphLaplacian (oddCycleGraph m) u v * f v =
        2 * f u ^ 2 - f u * f (u + 1) - f u * f (u - 1) := by
    intro u
    have hsub : ∀ v : ZMod (2 * m + 1),
        v ∉ ({u, u + 1, u - 1} : Finset (ZMod (2 * m + 1))) →
        f u * graphLaplacian (oddCycleGraph m) u v * f v = 0 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      unfold graphLaplacian
      simp only [Matrix.of_apply]
      have hne : u ≠ v := Ne.symm hv.1
      have hna : ¬ (oddCycleGraph m).Adj u v := by
        intro ha
        have hmem : v ∈ Finset.univ.filter ((oddCycleGraph m).Adj u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, ha⟩
        rw [oddCycleGraph_adj_filter m hm u] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hv.2.1 rfl
        · exact hv.2.2 rfl
      simp [hne, hna]
    rw [← Finset.sum_subset (Finset.subset_univ {u, u + 1, u - 1}) (fun v _ hv => hsub v hv)]
    have hne1 : u ≠ u + 1 := fun h => h1ne0 (by linear_combination -h)
    have hne2 : u ≠ u - 1 := fun h => h1ne0 (by linear_combination h)
    have hne3 : u + 1 ≠ u - 1 := fun h => h2ne0 (by linear_combination h)
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    have hd : graphLaplacian (oddCycleGraph m) u u = 2 := by
      unfold graphLaplacian
      simp [oddCycleGraph_deg m hm u]
    have ha1 : graphLaplacian (oddCycleGraph m) u (u + 1) = -1 := by
      unfold graphLaplacian
      have hadj : (oddCycleGraph m).Adj u (u + 1) := ⟨hne1, Or.inl rfl⟩
      simp [hne1, hadj]
    have ha2 : graphLaplacian (oddCycleGraph m) u (u - 1) = -1 := by
      unfold graphLaplacian
      have hadj : (oddCycleGraph m).Adj u (u - 1) := ⟨hne2, Or.inr (by ring)⟩
      simp [hne2, hadj]
    rw [hd, ha1, ha2]
    ring
  unfold lapBilin
  simp_rw [hrow, Finset.sum_sub_distrib]
  have hshift1 : ∑ k : ZMod (2 * m + 1), f k * f (k - 1) =
      ∑ k : ZMod (2 * m + 1), f k * f (k + 1) := by
    let e : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) := Equiv.addRight 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [e, mul_comm]
  have hshift2 : ∑ k : ZMod (2 * m + 1), f (k + 1) ^ 2 =
      ∑ k : ZMod (2 * m + 1), f k ^ 2 := by
    let e : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) := Equiv.addRight 1
    exact Equiv.sum_comp e (fun k => f k ^ 2)
  have hexp : ∑ k : ZMod (2 * m + 1), (f k - f (k + 1)) ^ 2 =
      (∑ k : ZMod (2 * m + 1), f k ^ 2) + (∑ k : ZMod (2 * m + 1), f (k + 1) ^ 2) -
      2 * ∑ k : ZMod (2 * m + 1), f k * f (k + 1) := by
    have ht : ∀ k : ZMod (2 * m + 1),
        (f k - f (k + 1)) ^ 2 = f k ^ 2 + f (k + 1) ^ 2 - 2 * (f k * f (k + 1)) := by
      intro k; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hshift1, hshift2, ← Finset.mul_sum]
  ring

/-- Flip bit `i` of a Boolean vector `y : Fin d → Bool`. -/
def flipBit {d : ℕ} (y : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update y i (!(y i))

lemma flipBit_involutive {d : ℕ} (i : Fin d) : Function.Involutive (fun y => flipBit y i) := by
  intro y
  ext j
  by_cases hj : j = i
  · subst hj; simp [flipBit]
  · simp [flipBit, hj]

lemma flipBit_injective {d : ℕ} (y : Fin d → Bool) : Function.Injective (flipBit y) := by
  intro i j h
  by_contra hne
  have hi := congr_fun h i
  simp [flipBit, hne] at hi

lemma hypercubeGraph_adj_iff {d : ℕ} (x y : Fin d → Bool) :
    (hypercubeGraph d).Adj x y ↔ ∃ i : Fin d, y = flipBit x i := by
  unfold hypercubeGraph
  dsimp only
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj
      have hmem : j ∈ Finset.univ.filter (fun k : Fin d => x k ≠ y k) := by
        rw [hi]; exact Finset.mem_singleton_self j
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      simp only [flipBit, Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin d => x k ≠ y k) := by
        rw [hi]; simp [hj]
      have heq : x j = y j := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [flipBit, hj, heq]
  · rintro ⟨i, rfl⟩
    have hfilt : Finset.univ.filter (fun j : Fin d => x j ≠ flipBit x i j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j = i
      · subst hj; simp [flipBit]
      · simp [flipBit, hj]
    rw [hfilt, Finset.card_singleton]

lemma hypercubeGraph_adj_filter {d : ℕ} (x : Fin d → Bool) :
    Finset.univ.filter ((hypercubeGraph d).Adj x) = Finset.univ.image (flipBit x) := by
  ext y
  simp [hypercubeGraph_adj_iff, eq_comm]

lemma hypercubeGraph_deg {d : ℕ} (x : Fin d → Bool) :
    (Finset.univ.filter ((hypercubeGraph d).Adj x)).card = d := by
  rw [hypercubeGraph_adj_filter, Finset.card_image_of_injective _ (flipBit_injective x),
    Finset.card_univ, Fintype.card_fin]

lemma lapBilin_hypercubeGraph_diag {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    lapBilin (hypercubeGraph d) f f =
      (1 / 2 : ℝ) * ∑ y : Fin d → Bool, ∑ i : Fin d, (f y - f (flipBit y i)) ^ 2 := by
  have hrow : ∀ x : Fin d → Bool,
      ∑ y : Fin d → Bool, f x * graphLaplacian (hypercubeGraph d) x y * f y =
        (d : ℝ) * f x ^ 2 - ∑ i : Fin d, f x * f (flipBit x i) := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hdiag : f x * graphLaplacian (hypercubeGraph d) x x * f x = (d : ℝ) * f x ^ 2 := by
      unfold graphLaplacian
      simp only [Matrix.of_apply, ↓reduceIte, hypercubeGraph_deg]
      ring
    rw [hdiag]
    have hoff : ∑ y ∈ Finset.univ.erase x, f x * graphLaplacian (hypercubeGraph d) x y * f y =
        -(∑ i : Fin d, f x * f (flipBit x i)) := by
      have h1 : ∑ y ∈ Finset.univ.erase x, f x * graphLaplacian (hypercubeGraph d) x y * f y =
          ∑ y ∈ Finset.univ.filter ((hypercubeGraph d).Adj x), -(f x * f y) := by
        rw [Finset.sum_filter]
        have hx0 : (if (hypercubeGraph d).Adj x x then -(f x * f x) else 0) = 0 := by
          simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx0, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        unfold graphLaplacian
        simp only [Matrix.of_apply, hne, ↓reduceIte]
        split_ifs <;> ring
      rw [h1, hypercubeGraph_adj_filter, Finset.sum_image (fun i _ j _ h => flipBit_injective x h),
        Finset.sum_neg_distrib]
    rw [hoff, sub_eq_add_neg]
  unfold lapBilin
  simp_rw [hrow, Finset.sum_sub_distrib]
  have hflip_sq : ∀ i : Fin d,
      ∑ y : Fin d → Bool, f (flipBit y i) ^ 2 = ∑ y : Fin d → Bool, f y ^ 2 := by
    intro i
    let e : (Fin d → Bool) ≃ (Fin d → Bool) := (flipBit_involutive i).toPerm _
    exact Equiv.sum_comp e (fun y => f y ^ 2)
  have hexp : ∑ y : Fin d → Bool, ∑ i : Fin d, (f y - f (flipBit y i)) ^ 2 =
      2 * (∑ y : Fin d → Bool, (d : ℝ) * f y ^ 2) -
      2 * (∑ y : Fin d → Bool, ∑ i : Fin d, f y * f (flipBit y i)) := by
    have ht : ∀ y : Fin d → Bool, ∀ i : Fin d,
        (f y - f (flipBit y i)) ^ 2 =
          f y ^ 2 + f (flipBit y i) ^ 2 - 2 * (f y * f (flipBit y i)) := by
      intro y i; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ y : Fin d → Bool, ∑ _i : Fin d, f y ^ 2 =
        ∑ y : Fin d → Bool, (d : ℝ) * f y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => by simp [Finset.sum_const]
    have hs2 : ∑ y : Fin d → Bool, ∑ i : Fin d, f (flipBit y i) ^ 2 =
        ∑ y : Fin d → Bool, (d : ℝ) * f y ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [hflip_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
    rw [hs1, hs2, ← Finset.mul_sum]
    ring
  rw [hexp]
  ring

lemma hypercube_sos2_identity {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    2 * (d : ℝ) * (∑ y : Fin d → Bool, f y ^ 2) - lapBilin (hypercubeGraph d) f f =
      (1 / 2 : ℝ) * ∑ y : Fin d → Bool, ∑ i : Fin d, (f y + f (flipBit y i)) ^ 2 := by
  rw [lapBilin_hypercubeGraph_diag]
  have hflip_sq : ∀ i : Fin d,
      ∑ y : Fin d → Bool, f (flipBit y i) ^ 2 = ∑ y : Fin d → Bool, f y ^ 2 := by
    intro i
    let e : (Fin d → Bool) ≃ (Fin d → Bool) := (flipBit_involutive i).toPerm _
    exact Equiv.sum_comp e (fun y => f y ^ 2)
  have hsum : ∑ y : Fin d → Bool, ∑ i : Fin d,
      ((f y - f (flipBit y i)) ^ 2 + (f y + f (flipBit y i)) ^ 2) =
      4 * (d : ℝ) * (∑ y : Fin d → Bool, f y ^ 2) := by
    have ht : ∀ y : Fin d → Bool, ∀ i : Fin d,
        (f y - f (flipBit y i)) ^ 2 + (f y + f (flipBit y i)) ^ 2 =
          2 * f y ^ 2 + 2 * f (flipBit y i) ^ 2 := by
      intro y i; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ y : Fin d → Bool, ∑ _i : Fin d, f y ^ 2 =
        (d : ℝ) * ∑ y : Fin d → Bool, f y ^ 2 := by
      simp [Finset.sum_const, Finset.mul_sum]
    have hs2 : ∑ y : Fin d → Bool, ∑ i : Fin d, f (flipBit y i) ^ 2 =
        (d : ℝ) * ∑ y : Fin d → Bool, f y ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [hflip_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2]
    ring
  simp_rw [Finset.sum_add_distrib] at hsum
  linarith

/-! ### 3. Exact Classical Maximum `β_C` on `C_{2m+1} □ Q_d` -/

/-- Sign parity of a Boolean vector `y : Fin d → Bool`: `true` iff even number of `false`s. -/
def ySignBool {d : ℕ} (y : Fin d → Bool) : Bool :=
  decide (Even (Finset.univ.filter (fun i : Fin d => y i = false)).card)

lemma boolSign_ySignBool {d : ℕ} (y : Fin d → Bool) :
    boolSign (ySignBool y) = ∏ i : Fin d, boolSign (y i) := by
  have hprod : ∏ i : Fin d, boolSign (y i) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin d => y i = false)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => y i = false)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d => y i = false), boolSign (y i) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin d => y i = false)).card := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin d => y i = false), boolSign (y i) = -1 := by
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]; rfl
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ y i = false), boolSign (y i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : y i ≠ false := (Finset.mem_filter.mp hi).2
      cases hy : y i
      · exact absurd hy hne
      · rfl
    rw [h1, h2, mul_one]
  rw [hprod]
  unfold ySignBool boolSign
  by_cases hev : Even (Finset.univ.filter (fun i : Fin d => y i = false)).card
  · simp [hev]
  · have hodd : Odd (Finset.univ.filter (fun i : Fin d => y i = false)).card :=
      Nat.not_even_iff_odd.mp hev
    simp [hev, Odd.neg_one_pow hodd]

lemma prod_boolSign_flipBit {d : ℕ} (y : Fin d → Bool) (i : Fin d) :
    (∏ j : Fin d, boolSign (flipBit y i j)) = -(∏ j : Fin d, boolSign (y j)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : boolSign (flipBit y i i) = -boolSign (y i) := by
    simp [flipBit, boolSign_not]
  have hrest : ∏ j ∈ Finset.univ.erase i, boolSign (flipBit y i j) =
      ∏ j ∈ Finset.univ.erase i, boolSign (y j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [flipBit, hne]
  rw [hi, hrest, neg_mul]

/-- Optimal `{±1}` cut assignment on `C_{2m+1} □ Q_d`. -/
def optCutAssign (m d : ℕ) : ZMod (2 * m + 1) × (Fin d → Bool) → Bool :=
  fun p => (decide (Even p.1.val) == ySignBool p.2)

lemma boolSign_beq (a b : Bool) : boolSign (a == b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

lemma boolSign_optCutAssign (m d : ℕ) (k : ZMod (2 * m + 1)) (y : Fin d → Bool) :
    boolSign (optCutAssign m d (k, y)) = (-1 : ℝ) ^ k.val * (∏ i : Fin d, boolSign (y i)) := by
  unfold optCutAssign
  rw [boolSign_beq, boolSign_ySignBool]
  congr 1
  unfold boolSign
  by_cases hev : Even k.val
  · simp [hev]
  · simp [hev, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]

lemma oddCycle_bool_upper (m : ℕ) (hm : 1 ≤ m) (f : ZMod (2 * m + 1) → Bool) :
    lapBilin (oddCycleGraph m) (boolSign ∘ f) (boolSign ∘ f) ≤ 8 * (m : ℝ) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  rw [lapBilin_oddCycleGraph_diag m hm]
  set z : ZMod (2 * m + 1) → ℝ := fun k => boolSign (f k)
  have hz_pm : ∀ k, z k = 1 ∨ z k = -1 := fun k => by
    dsimp only [z, boolSign]; split_ifs <;> simp
  have hprod_eq : ∏ k : ZMod (2 * m + 1), (z k * z (k + 1)) = 1 := by
    rw [Finset.prod_mul_distrib]
    have hshift : ∏ k : ZMod (2 * m + 1), z (k + 1) = ∏ k : ZMod (2 * m + 1), z k :=
      Equiv.prod_comp (Equiv.addRight 1) z
    rw [hshift, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => boolSign_mul_self (f k)
  have hex : ∃ k0 : ZMod (2 * m + 1), z k0 * z (k0 + 1) = 1 := by
    by_contra hall
    push Not at hall
    have hneg : ∀ k : ZMod (2 * m + 1), z k * z (k + 1) = -1 := by
      intro k
      rcases hz_pm k with hk | hk <;> rcases hz_pm (k + 1) with hk1 | hk1
      · exact absurd (by rw [hk, hk1]; norm_num) (hall k)
      · rw [hk, hk1]; norm_num
      · rw [hk, hk1]; norm_num
      · exact absurd (by rw [hk, hk1]; norm_num) (hall k)
    have hp : ∏ k : ZMod (2 * m + 1), (z k * z (k + 1)) = -1 := by
      rw [Finset.prod_congr rfl (fun k _ => hneg k), Finset.prod_const, Finset.card_univ, ZMod.card]
      exact Odd.neg_one_pow ⟨m, rfl⟩
    linarith
  obtain ⟨k0, hk0⟩ := hex
  have hk0_sq : (z k0 - z (k0 + 1)) ^ 2 = 0 := by
    have h1 := boolSign_sq (f k0)
    have h2 := boolSign_sq (f (k0 + 1))
    dsimp only [z] at hk0 ⊢
    nlinarith
  have hle4 : ∀ k : ZMod (2 * m + 1), (z k - z (k + 1)) ^ 2 ≤ 4 := by
    intro k
    rcases hz_pm k with hk | hk <;> rcases hz_pm (k + 1) with hk1 | hk1 <;>
      (rw [hk, hk1]; norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
  change (z k0 - z (k0 + 1)) ^ 2 + ∑ k ∈ Finset.univ.erase k0, (z k - z (k + 1)) ^ 2 ≤ 8 * (m : ℝ)
  rw [hk0_sq, zero_add]
  calc ∑ k ∈ Finset.univ.erase k0, (z k - z (k + 1)) ^ 2
      ≤ ∑ _k ∈ Finset.univ.erase k0, (4 : ℝ) := Finset.sum_le_sum fun k _ => hle4 k
    _ = ((Finset.univ.erase k0).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 8 * (m : ℝ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, ZMod.card]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring

lemma hypercube_bool_upper {d : ℕ} (f : (Fin d → Bool) → Bool) :
    lapBilin (hypercubeGraph d) (boolSign ∘ f) (boolSign ∘ f) ≤
      (2 : ℝ) ^ d * (2 * (d : ℝ)) := by
  rw [lapBilin_hypercubeGraph_diag]
  have hle4 : ∀ y : Fin d → Bool, ∀ i : Fin d,
      (boolSign (f y) - boolSign (f (flipBit y i))) ^ 2 ≤ 4 := by
    intro y i
    cases f y <;> cases f (flipBit y i) <;> norm_num [boolSign]
  calc (1 / 2 : ℝ) * ∑ y : Fin d → Bool, ∑ i : Fin d,
        (boolSign (f y) - boolSign (f (flipBit y i))) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ _y : Fin d → Bool, ∑ _i : Fin d, (4 : ℝ) := by
        gcongr with y _ i _
        exact hle4 y i
    _ = (2 : ℝ) ^ d * (2 * (d : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

lemma classicalBellVal_optCutAssign (m d : ℕ) (hm : 1 ≤ m) :
    classicalBellVal (boxProd (oddCycleGraph m) (hypercubeGraph d))
      (optCutAssign m d) (optCutAssign m d) =
      (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ)) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  change lapBilin (boxProd (oddCycleGraph m) (hypercubeGraph d))
    (boolSign ∘ optCutAssign m d) (boolSign ∘ optCutAssign m d) = _
  rw [lapBilin_boxProd]
  have hcyc : ∀ y : Fin d → Bool,
      lapBilin (oddCycleGraph m) (fun k => boolSign (optCutAssign m d (k, y)))
        (fun k => boolSign (optCutAssign m d (k, y))) = 8 * (m : ℝ) := by
    intro y
    rw [lapBilin_oddCycleGraph_diag m hm]
    set s : ℝ := ∏ i : Fin d, boolSign (y i)
    have hs2 : s ^ 2 = 1 := by
      dsimp only [s]
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => boolSign_sq (y i)
    set kLast : ZMod (2 * m + 1) := ((2 * m : ℕ) : ZMod (2 * m + 1))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)]
    have hlast : (boolSign (optCutAssign m d (kLast, y)) -
        boolSign (optCutAssign m d (kLast + 1, y))) ^ 2 = 0 := by
      rw [boolSign_optCutAssign, boolSign_optCutAssign]
      have hval1 : kLast.val = 2 * m := ZMod.val_natCast_of_lt (by omega)
      have hwrap : kLast + 1 = 0 := by
        dsimp only [kLast]
        have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
        rw [Nat.cast_add, Nat.cast_one] at hself
        exact hself
      rw [hval1, hwrap, ZMod.val_zero, pow_zero, Even.neg_one_pow ⟨m, by omega⟩]
      ring
    have hother : ∀ k ∈ Finset.univ.erase kLast,
        (boolSign (optCutAssign m d (k, y)) - boolSign (optCutAssign m d (k + 1, y))) ^ 2 = 4 := by
      intro k hk
      have hne : k ≠ kLast := (Finset.mem_erase.mp hk).1
      have hlt : k.val < 2 * m := by
        have hlt1 : k.val < 2 * m + 1 := ZMod.val_lt k
        by_contra hge
        have hval : k.val = 2 * m := by omega
        apply hne
        rw [← ZMod.natCast_zmod_val k, hval]
      have hsucc : (k + 1).val = k.val + 1 := by
        have h1 : k + 1 = ((k.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
          simp [Nat.cast_add]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [boolSign_optCutAssign, boolSign_optCutAssign, hsucc, pow_succ]
      have hp2 : ((-1 : ℝ) ^ k.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc ((-1 : ℝ) ^ k.val * s - (-1 : ℝ) ^ k.val * -1 * s) ^ 2
          = 4 * (((-1 : ℝ) ^ k.val) ^ 2) * (s ^ 2) := by ring
        _ = 4 := by rw [hp2, hs2]; ring
    rw [hlast, zero_add, Finset.sum_congr rfl hother, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ kLast), Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hhyp : ∀ k : ZMod (2 * m + 1),
      lapBilin (hypercubeGraph d) (fun y => boolSign (optCutAssign m d (k, y)))
        (fun y => boolSign (optCutAssign m d (k, y))) = (2 : ℝ) ^ d * (2 * (d : ℝ)) := by
    intro k
    rw [lapBilin_hypercubeGraph_diag]
    have hterm : ∀ y : Fin d → Bool, ∀ i : Fin d,
        (boolSign (optCutAssign m d (k, y)) - boolSign (optCutAssign m d (k, flipBit y i))) ^ 2 = 4 := by
      intro y i
      rw [boolSign_optCutAssign, boolSign_optCutAssign, prod_boolSign_flipBit]
      have hp2 : ((-1 : ℝ) ^ k.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hs2 : (∏ j : Fin d, boolSign (y j)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => boolSign_sq (y j)
      calc ((-1 : ℝ) ^ k.val * (∏ j : Fin d, boolSign (y j)) -
            (-1 : ℝ) ^ k.val * -(∏ j : Fin d, boolSign (y j))) ^ 2
          = 4 * (((-1 : ℝ) ^ k.val) ^ 2) * ((∏ j : Fin d, boolSign (y j)) ^ 2) := by ring
        _ = 4 := by rw [hp2, hs2]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  change (∑ y : Fin d → Bool,
      lapBilin (oddCycleGraph m) (fun k => boolSign (optCutAssign m d (k, y)))
        (fun k => boolSign (optCutAssign m d (k, y)))) +
    (∑ k : ZMod (2 * m + 1),
      lapBilin (hypercubeGraph d) (fun y => boolSign (optCutAssign m d (k, y)))
        (fun y => boolSign (optCutAssign m d (k, y)))) = _
  simp_rw [hcyc, hhyp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem betaC_cycle_hypercube (m d : ℕ) (hm : 1 ≤ m) :
    betaC (boxProd (oddCycleGraph m) (hypercubeGraph d)) =
      (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ)) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  set H := boxProd (oddCycleGraph m) (hypercubeGraph d)
  set bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
  have hdiag_le : ∀ x : ZMod (2 * m + 1) × (Fin d → Bool) → Bool,
      classicalBellVal H x x ≤ bC := by
    intro x
    change lapBilin H (boolSign ∘ x) (boolSign ∘ x) ≤ bC
    rw [lapBilin_boxProd]
    have h1 : ∑ y : Fin d → Bool,
        lapBilin (oddCycleGraph m) (fun k => boolSign (x (k, y))) (fun k => boolSign (x (k, y))) ≤
        (2 : ℝ) ^ d * (8 * (m : ℝ)) := by
      calc ∑ y : Fin d → Bool,
            lapBilin (oddCycleGraph m) (fun k => boolSign (x (k, y))) (fun k => boolSign (x (k, y)))
          ≤ ∑ _y : Fin d → Bool, (8 * (m : ℝ)) :=
            Finset.sum_le_sum fun y _ => oddCycle_bool_upper m hm (fun k => x (k, y))
        _ = (2 : ℝ) ^ d * (8 * (m : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k : ZMod (2 * m + 1),
        lapBilin (hypercubeGraph d) (fun y => boolSign (x (k, y))) (fun y => boolSign (x (k, y))) ≤
        (2 * (m : ℝ) + 1) * ((2 : ℝ) ^ d * (2 * (d : ℝ))) := by
      calc ∑ k : ZMod (2 * m + 1),
            lapBilin (hypercubeGraph d) (fun y => boolSign (x (k, y))) (fun y => boolSign (x (k, y)))
          ≤ ∑ _k : ZMod (2 * m + 1), ((2 : ℝ) ^ d * (2 * (d : ℝ))) :=
            Finset.sum_le_sum fun k _ => hypercube_bool_upper (fun y => x (k, y))
        _ = (2 * (m : ℝ) + 1) * ((2 : ℝ) ^ d * (2 * (d : ℝ))) := by
            simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
    simp only [Function.comp_apply]
    dsimp only [bC]
    linarith
  have hle : ∀ val ∈ { val : ℝ | ∃ x y, val = classicalBellVal H x y }, val ≤ bC := by
    rintro _ ⟨x, y, rfl⟩
    have havg := classicalBellVal_le_diag_avg H x y
    linarith [hdiag_le x, hdiag_le y]
  have hmem : bC ∈ { val : ℝ | ∃ x y, val = classicalBellVal H x y } :=
    ⟨optCutAssign m d, optCutAssign m d, (classicalBellVal_optCutAssign m d hm).symm⟩
  unfold betaC
  exact le_antisymm (csSup_le ⟨bC, hmem⟩ hle) (le_csSup ⟨bC, hle⟩ hmem)

/-! ### 4. Real Discrete Fourier Transform on `C_{2m+1}` and `SoS_2` Certificate -/

lemma sum_cos_two_pi_mul_div (N : ℕ) (hN : 0 < N) (r : ℤ) :
    ∑ j ∈ Finset.range N, Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ r then (N : ℝ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))
  have hpow : ∀ j : ℕ, ζ ^ j = Complex.exp ((2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ) : ℝ) * Complex.I) := by
    intro j
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hre : ∀ j : ℕ, (ζ ^ j).re = Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ)) := by
    intro j
    rw [hpow j, Complex.exp_ofReal_mul_I_re]
  have hsum_re : (∑ j ∈ Finset.range N, ζ ^ j).re =
      ∑ j ∈ Finset.range N, Real.cos (2 * Real.pi * (j : ℝ) * (r : ℝ) / (N : ℝ)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => hre j
  rw [← hsum_re]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have harg : 2 * ↑Real.pi * Complex.I * ↑((N : ℤ) * q) / (N : ℂ) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi') Complex.I_ne_zero
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have hrk : (r : ℂ) = (N : ℂ) * (k : ℂ) := by
        have hmul : (2 * ↑Real.pi * Complex.I) * ((r : ℂ) / (N : ℂ)) =
            (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
          calc (2 * ↑Real.pi * Complex.I) * ((r : ℂ) / (N : ℂ))
              = 2 * ↑Real.pi * Complex.I * (r : ℂ) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
            _ = (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by ring
        have hdiv : (r : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi hmul
        exact ((div_eq_iff hN0).mp hdiv).trans (mul_comm _ _)
      have hrk' : r = (N : ℤ) * k := by
        have : ((r : ℤ) : ℂ) = (((N : ℤ) * k : ℤ) : ℂ) := by push_cast; exact hrk
        exact Int.cast_injective this
      exact hdvd ⟨k, hrk'⟩
    have hζN : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have harg : (N : ℂ) * (2 * ↑Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) =
          (r : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I r
    have hgeom : (ζ - 1) * ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
      rw [mul_comm, geom_sum_mul, hζN, sub_self]
    have hsum0 : ∑ j ∈ Finset.range N, ζ ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)
    rw [hsum0, Complex.zero_re]

lemma cos_pi_div_add_cos_two_pi_nonneg (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j < 2 * m + 1) :
    0 ≤ Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
      Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hneg : Real.cos (Real.pi / (2 * (m : ℝ) + 1)) =
      -Real.cos (2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)) := by
    have harg : Real.pi - 2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1) =
        Real.pi / (2 * (m : ℝ) + 1) := by
      field_simp [ne_of_gt hNpos]; ring
    rw [← harg, Real.cos_pi_sub]
  rw [hneg, neg_add_eq_sub, sub_nonneg]
  by_cases hjm : j ≤ m
  · refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · positivity
    · rw [div_le_iff₀ hNpos]
      have : (2 * (m : ℝ)) ≤ 2 * (m : ℝ) + 1 := by linarith
      nlinarith [Real.pi_pos]
    · gcongr
  · set j' : ℕ := 2 * m + 1 - j
    have hj'le : j' ≤ m := by omega
    have hcos_eq : Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) =
        Real.cos (2 * Real.pi * (j' : ℝ) / (2 * (m : ℝ) + 1)) := by
      have hsum : (j : ℝ) + (j' : ℝ) = 2 * (m : ℝ) + 1 := by
        have : j + j' = 2 * m + 1 := by omega
        exact_mod_cast this
      have harg : 2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1) =
          2 * Real.pi - 2 * Real.pi * (j' : ℝ) / (2 * (m : ℝ) + 1) := by
        field_simp [ne_of_gt hNpos]
        nlinarith [hsum]
      rw [harg, Real.cos_two_pi_sub]
    rw [hcos_eq]
    refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
    · positivity
    · rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    · gcongr

/-- Exact 1D Fourier `SoS_2` identity on `C_{2m+1}`:
    `(2 + 2 cos(π/(2m+1))) ∑ z_k^2 - ∑ (z_k - z_{k+1})^2` equals a sum of `2(2m+1)` squares
    of linear forms in `z`. -/
lemma oddCycle_sos2_identity (m : ℕ) (hm : 1 ≤ m) (z : ZMod (2 * m + 1) → ℝ) :
    (2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) * (∑ k : ZMod (2 * m + 1), z k ^ 2) -
      lapBilin (oddCycleGraph m) z z =
    ∑ j ∈ Finset.range (2 * m + 1),
      let w := (2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
        2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1)
      w * ((∑ k : ZMod (2 * m + 1), Real.cos (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z k) ^ 2 +
           (∑ k : ZMod (2 * m + 1), Real.sin (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z k) ^ 2) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hNpos : 0 < 2 * m + 1 := by omega
  have hNR : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  have hNR0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  let C : ℕ → ℝ := fun j =>
    ∑ k : ZMod (2 * m + 1), Real.cos (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z k
  let S : ℕ → ℝ := fun j =>
    ∑ k : ZMod (2 * m + 1), Real.sin (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z k
  have hCS_expand : ∀ j : ℕ,
      C j ^ 2 + S j ^ 2 =
        ∑ k : ZMod (2 * m + 1), ∑ k' : ZMod (2 * m + 1),
          Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) * (z k * z k') := by
    intro j
    dsimp only [C, S]
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have hdiff : 2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1) =
        2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1) -
        2 * Real.pi * (j : ℝ) * (k'.val : ℝ) / (2 * (m : ℝ) + 1) := by
      push_cast; ring
    rw [hdiff, Real.cos_sub]
    ring
  have hparseval : ∑ j ∈ Finset.range (2 * m + 1), (C j ^ 2 + S j ^ 2) =
      (2 * (m : ℝ) + 1) * ∑ k : ZMod (2 * m + 1), z k ^ 2 := by
    simp_rw [hCS_expand]
    rw [Finset.sum_comm]
    have h1 : ∀ k : ZMod (2 * m + 1),
        ∑ j ∈ Finset.range (2 * m + 1), ∑ k' : ZMod (2 * m + 1),
          Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) * (z k * z k') =
        (2 * (m : ℝ) + 1) * z k ^ 2 := by
      intro k
      rw [Finset.sum_comm]
      have h2 : ∀ k' : ZMod (2 * m + 1),
          ∑ j ∈ Finset.range (2 * m + 1),
            Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) * (z k * z k') =
          (if k = k' then (2 * (m : ℝ) + 1) else 0) * (z k * z k') := by
        intro k'
        rw [← Finset.sum_mul]
        congr 1
        have hsum := sum_cos_two_pi_mul_div (2 * m + 1) hNpos ((k.val : ℤ) - (k'.val : ℤ))
        have hdvd : ((2 * m + 1 : ℕ) : ℤ) ∣ ((k.val : ℤ) - (k'.val : ℤ)) ↔ k = k' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp [sub_eq_zero]
        rw [hNR] at hsum
        rw [hsum, if_congr hdvd rfl rfl]
      simp_rw [h2]
      rw [Finset.sum_eq_single k]
      · simp [sq]
      · intro k' _ hne; simp [hne.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [h1, Finset.mul_sum]
  have hshift_parseval :
      ∑ j ∈ Finset.range (2 * m + 1), Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) * (C j ^ 2 + S j ^ 2) =
        (2 * (m : ℝ) + 1) * ∑ k : ZMod (2 * m + 1), z k * z (k + 1) := by
    simp_rw [hCS_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ k : ZMod (2 * m + 1),
        ∑ j ∈ Finset.range (2 * m + 1), ∑ k' : ZMod (2 * m + 1),
          Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) *
            (Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) * (z k * z k')) =
        (2 * (m : ℝ) + 1) / 2 * (z k * z (k + 1) + z k * z (k - 1)) := by
      intro k
      rw [Finset.sum_comm]
      have h2 : ∀ k' : ZMod (2 * m + 1),
          ∑ j ∈ Finset.range (2 * m + 1),
            Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) *
              (Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) * (z k * z k')) =
          ((if k + 1 = k' then (2 * (m : ℝ) + 1) else 0) + (if k - 1 = k' then (2 * (m : ℝ) + 1) else 0)) / 2 * (z k * z k') := by
        intro k'
        have hcosmul : ∀ j : ℕ,
            Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) *
              Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) =
            (1 / 2 : ℝ) *
              (Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) + 1 : ℤ) : ℝ) / (2 * (m : ℝ) + 1)) +
               Real.cos (2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) - 1 : ℤ) : ℝ) / (2 * (m : ℝ) + 1))) := by
          intro j
          have hA : 2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) + 1 : ℤ) : ℝ) / (2 * (m : ℝ) + 1) =
              2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1) +
              2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1) := by push_cast; ring
          have hB : 2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) - 1 : ℤ) : ℝ) / (2 * (m : ℝ) + 1) =
              2 * Real.pi * (j : ℝ) * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ) + 1) -
              2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1) := by push_cast; ring
          rw [hA, hB, Real.cos_add, Real.cos_sub]
          ring
        simp_rw [← mul_assoc, hcosmul, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hplus := sum_cos_two_pi_mul_div (2 * m + 1) hNpos ((k.val : ℤ) - (k'.val : ℤ) + 1)
        have hminus := sum_cos_two_pi_mul_div (2 * m + 1) hNpos ((k.val : ℤ) - (k'.val : ℤ) - 1)
        rw [hNR] at hplus hminus
        have hdvd1 : ((2 * m + 1 : ℕ) : ℤ) ∣ ((k.val : ℤ) - (k'.val : ℤ) + 1) ↔ k + 1 = k' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
          constructor <;> intro h <;> linear_combination h
        have hdvd2 : ((2 * m + 1 : ℕ) : ℤ) ∣ ((k.val : ℤ) - (k'.val : ℤ) - 1) ↔ k - 1 = k' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
          constructor <;> intro h <;> linear_combination h
        rw [hplus, hminus, if_congr hdvd1 rfl rfl, if_congr hdvd2 rfl rfl]
        ring
      simp_rw [h2, add_div, add_mul, Finset.sum_add_distrib]
      have hs1 : ∑ k' : ZMod (2 * m + 1), (if k + 1 = k' then (2 * (m : ℝ) + 1) else 0) / 2 * (z k * z k') =
          (2 * (m : ℝ) + 1) / 2 * (z k * z (k + 1)) := by
        rw [Finset.sum_eq_single (k + 1)]
        · simp
        · intro k' _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hs2 : ∑ k' : ZMod (2 * m + 1), (if k - 1 = k' then (2 * (m : ℝ) + 1) else 0) / 2 * (z k * z k') =
          (2 * (m : ℝ) + 1) / 2 * (z k * z (k - 1)) := by
        rw [Finset.sum_eq_single (k - 1)]
        · simp
        · intro k' _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs1, hs2]
      ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hshift : ∑ k : ZMod (2 * m + 1), z k * z (k - 1) = ∑ k : ZMod (2 * m + 1), z k * z (k + 1) := by
      let e : ZMod (2 * m + 1) ≃ ZMod (2 * m + 1) := Equiv.addRight 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [e, mul_comm]
    rw [hshift]
    ring
  rw [lapBilin_oddCycleGraph_diag m hm]
  have hcyc_expand : ∑ k : ZMod (2 * m + 1), (z k - z (k + 1)) ^ 2 =
      2 * (∑ k : ZMod (2 * m + 1), z k ^ 2) - 2 * (∑ k : ZMod (2 * m + 1), z k * z (k + 1)) := by
    have hshift : ∑ k : ZMod (2 * m + 1), z (k + 1) ^ 2 = ∑ k : ZMod (2 * m + 1), z k ^ 2 :=
      Equiv.sum_comp (Equiv.addRight 1) (fun k => z k ^ 2)
    have ht : ∀ k : ZMod (2 * m + 1), (z k - z (k + 1)) ^ 2 = z k ^ 2 + z (k + 1) ^ 2 - 2 * (z k * z (k + 1)) := by
      intro k; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hshift]; ring
  have hrhs :
      ∑ j ∈ Finset.range (2 * m + 1),
        ((2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1)) *
          (C j ^ 2 + S j ^ 2) =
      2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) * (∑ k : ZMod (2 * m + 1), z k ^ 2) +
        2 * (∑ k : ZMod (2 * m + 1), z k * z (k + 1)) := by
    have hterm : ∀ j ∈ Finset.range (2 * m + 1),
        ((2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) + 2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1)) *
          (C j ^ 2 + S j ^ 2) =
        (2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) / (2 * (m : ℝ) + 1)) * (C j ^ 2 + S j ^ 2) +
        (2 / (2 * (m : ℝ) + 1)) * (Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) * (C j ^ 2 + S j ^ 2)) := by
      intro j _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hparseval, hshift_parseval]
    field_simp [hNR0]
  have hgoal : (2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) * (∑ k : ZMod (2 * m + 1), z k ^ 2) -
      ∑ k : ZMod (2 * m + 1), (z k - z (k + 1)) ^ 2 =
      2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) * (∑ k : ZMod (2 * m + 1), z k ^ 2) +
        2 * (∑ k : ZMod (2 * m + 1), z k * z (k + 1)) := by
    rw [hcyc_expand]; ring
  dsimp only
  exact hgoal.trans hrhs.symm

/-! ### 5. Explicit 1-Qubit-Per-Party `|Φ^+⟩` Strategy Achieving `β_Q` -/

/-- Real `2 × 2` Hermitian involution `α σ_X + β σ_Z` for `α^2 + β^2 = 1`. -/
def pauliXZ (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(β : ℂ), (α : ℂ)], ![(α : ℂ), -(β : ℂ)]]

lemma pauliXZ_herm (α β : ℝ) : IsHermitianMat (pauliXZ α β) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauliXZ]

lemma pauliXZ_sq (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    pauliXZ α β * pauliXZ α β = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliXZ, Matrix.mul_apply, Fin.sum_univ_two]
  · have hC : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast h
    linear_combination hC
  · ring
  · ring
  · have hC : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast h
    linear_combination hC

/-- Tensor product `M ⊗ I_2` on `Fin 4` indexed by `2*i + k`. -/
def kronLeft2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    M ⟨p.1 / 2, by omega⟩ ⟨q.1 / 2, by omega⟩ * (if p.1 % 2 = q.1 % 2 then 1 else 0)

/-- Tensor product `I_2 ⊗ M` on `Fin 4` indexed by `2*i + k`. -/
def kronRight2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q =>
    (if p.1 / 2 = q.1 / 2 then 1 else 0) * M ⟨p.1 % 2, by omega⟩ ⟨q.1 % 2, by omega⟩

/-- Maximally entangled 1-qubit state `|Φ^+⟩ = (|00⟩ + |11⟩)/√2` on `Fin 4`. -/
noncomputable def phiPlusVec : Fin 4 → ℂ :=
  fun idx => if idx = 0 ∨ idx = 3 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

lemma phiPlusVec_norm : ∑ i : Fin 4, Complex.normSq (phiPlusVec i) = 1 := by
  rw [Fin.sum_univ_four]
  simp only [phiPlusVec, Fin.isValue, true_or, or_true, ↓reduceIte, Complex.normSq_ofReal]
  have h1 : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) := by decide
  have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  simp only [h1, h2, ↓reduceIte, Complex.normSq_zero]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq' : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, hsq]
  linarith

/-- Build a 1-qubit `|Φ^+⟩` quantum strategy from unit vectors `(cx u, cz u) ∈ S^1`. -/
noncomputable def mkPhiPlusStrategy {V : Type*} (cx cz : V → ℝ)
    (hunit : ∀ u, cx u ^ 2 + cz u ^ 2 = 1) : QuantumStrategy V where
  dim := 4
  dim_pos := by omega
  A u := kronLeft2 (pauliXZ (cx u) (cz u))
  B v := kronRight2 (pauliXZ (cx v) (cz v))
  A_herm u := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [kronLeft2, pauliXZ]
  B_herm v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [kronRight2, pauliXZ]
  A_sq u := by
    ext i j
    have hC : ((cx u : ℂ) ^ 2 + (cz u : ℂ) ^ 2) = 1 := by exact_mod_cast hunit u
    fin_cases i <;> fin_cases j <;>
      simp [kronLeft2, pauliXZ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | (ring; done) | linear_combination hC
  B_sq v := by
    ext i j
    have hC : ((cx v : ℂ) ^ 2 + (cz v : ℂ) ^ 2) = 1 := by exact_mod_cast hunit v
    fin_cases i <;> fin_cases j <;>
      simp [kronRight2, pauliXZ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | (ring; done) | linear_combination hC
  comm u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kronLeft2, kronRight2, pauliXZ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  psi := phiPlusVec
  psi_norm := phiPlusVec_norm

lemma mkPhiPlusStrategy_isOneQubit {V : Type*} (cx cz : V → ℝ)
    (hunit : ∀ u, cx u ^ 2 + cz u ^ 2 = 1) :
    IsOneQubitPhiPlus (mkPhiPlusStrategy cx cz hunit) := by
  refine ⟨rfl, fun u => pauliXZ (cx u) (cz u), fun v => pauliXZ (cx v) (cz v),
    fun u => ⟨pauliXZ_herm _ _, pauliXZ_sq _ _ (hunit u)⟩,
    fun v => ⟨pauliXZ_herm _ _, pauliXZ_sq _ _ (hunit v)⟩, ?_, ?_, ?_⟩
  · intro u i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [mkPhiPlusStrategy, kronLeft2]
  · intro v i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [mkPhiPlusStrategy, kronRight2]
  · intro idx
    rfl

lemma mkPhiPlusStrategy_corr {V : Type*} (cx cz : V → ℝ)
    (_hunit : ∀ u, cx u ^ 2 + cz u ^ 2 = 1) (u v : V) :
    Complex.re (∑ i : Fin 4,
      star (phiPlusVec i) *
        ((kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i)) =
      cx u * cx v + cz u * cz v := by
  have hmul : ∀ i : Fin 4,
      (kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i =
        match i with
        | 0 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((cz u : ℂ) * (cz v : ℂ) + (cx u : ℂ) * (cx v : ℂ))
        | 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((cz u : ℂ) * (cx v : ℂ) - (cx u : ℂ) * (cz v : ℂ))
        | 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((cx u : ℂ) * (cz v : ℂ) - (cz u : ℂ) * (cx v : ℂ))
        | 3 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((cx u : ℂ) * (cx v : ℂ) + (cz u : ℂ) * (cz v : ℂ)) := by
    intro i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
        kronLeft2, kronRight2, pauliXZ, phiPlusVec] <;>
      ring
  rw [Fin.sum_univ_four, hmul 0, hmul 1, hmul 2, hmul 3]
  have h1 : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3) := by decide
  have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) := by decide
  simp only [phiPlusVec, Fin.isValue, true_or, or_true, h1, h2, ↓reduceIte,
    Complex.star_def, Complex.conj_ofReal, map_zero, zero_mul, add_zero]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq' : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, hsq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_mul]
  rw [← mul_assoc, ← mul_assoc, hsq']
  ring

lemma mkPhiPlusStrategy_val {V : Type*} [Fintype V] (H : SimpleGraph V)
    (cx cz : V → ℝ) (hunit : ∀ u, cx u ^ 2 + cz u ^ 2 = 1) :
    (mkPhiPlusStrategy cx cz hunit).val H = lapBilin H cx cx + lapBilin H cz cz := by
  change Complex.re (∑ i : Fin 4, star (phiPlusVec i) *
      ((∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) •
        (kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v)))).mulVec phiPlusVec i)) = _
  have hmv : ∀ i : Fin 4,
      (∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) •
        (kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v)))).mulVec phiPlusVec i =
      ∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) *
        ((kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i) := by
    intro i
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hmv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : V,
      ∑ i : Fin 4, ∑ v : V, star (phiPlusVec i) * (((graphLaplacian H u v : ℝ) : ℂ) *
        ((kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i)) =
      ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) *
        (∑ i : Fin 4, star (phiPlusVec i) *
          ((kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i)) := by
    intro u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hinner, Complex.re_sum]
  have hterm : ∀ u v : V,
      Complex.re (((graphLaplacian H u v : ℝ) : ℂ) *
        (∑ i : Fin 4, star (phiPlusVec i) *
          ((kronLeft2 (pauliXZ (cx u) (cz u)) * kronRight2 (pauliXZ (cx v) (cz v))).mulVec phiPlusVec i))) =
      cx u * graphLaplacian H u v * cx v + cz u * graphLaplacian H u v * cz v := by
    intro u v
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mkPhiPlusStrategy_corr cx cz hunit u v]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rfl

/-- Optimal quantum strategy achieving `β_Q` on `C_{2m+1} □ Q_d`. -/
noncomputable def optQuantumCx (m d : ℕ) : ZMod (2 * m + 1) × (Fin d → Bool) → ℝ :=
  fun p => (∏ i : Fin d, boolSign (p.2 i)) *
    Real.cos ((2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)) * (p.1.val : ℝ))

noncomputable def optQuantumCz (m d : ℕ) : ZMod (2 * m + 1) × (Fin d → Bool) → ℝ :=
  fun p => (∏ i : Fin d, boolSign (p.2 i)) *
    Real.sin ((2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)) * (p.1.val : ℝ))

lemma optQuantum_unit (m d : ℕ) (p : ZMod (2 * m + 1) × (Fin d → Bool)) :
    optQuantumCx m d p ^ 2 + optQuantumCz m d p ^ 2 = 1 := by
  unfold optQuantumCx optQuantumCz
  set s := ∏ i : Fin d, boolSign (p.2 i)
  have hs2 : s ^ 2 = 1 := by
    dsimp only [s]; rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => boolSign_sq (p.2 i)
  set α := (2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)) * (p.1.val : ℝ)
  calc (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2
      = s ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = 1 := by rw [hs2, Real.cos_sq_add_sin_sq]; ring

noncomputable def optQuantumStrategy (m d : ℕ) :
    QuantumStrategy (ZMod (2 * m + 1) × (Fin d → Bool)) :=
  mkPhiPlusStrategy (optQuantumCx m d) (optQuantumCz m d) (optQuantum_unit m d)

lemma optQuantumStrategy_val (m d : ℕ) (hm : 1 ≤ m) :
    (optQuantumStrategy m d).val (boxProd (oddCycleGraph m) (hypercubeGraph d)) =
      (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
        (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  unfold optQuantumStrategy
  rw [mkPhiPlusStrategy_val, lapBilin_boxProd, lapBilin_boxProd]
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (2 * (m : ℝ) + 1)
  have hcos_theta : Real.cos θ = -Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
    have hN0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have harg : θ = Real.pi - Real.pi / (2 * (m : ℝ) + 1) := by
      dsimp only [θ]; field_simp [hN0]; ring
    rw [harg, Real.cos_pi_sub]
  have hsucc_angle : ∀ k : ZMod (2 * m + 1),
      Real.cos (θ * ((k + 1).val : ℝ)) = Real.cos (θ * (k.val : ℝ) + θ) ∧
      Real.sin (θ * ((k + 1).val : ℝ)) = Real.sin (θ * (k.val : ℝ) + θ) := by
    intro k
    by_cases hlt : k.val < 2 * m
    · have hval : (k + 1).val = k.val + 1 := by
        have h1 : k + 1 = ((k.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
          simp [Nat.cast_add]
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      push_cast
      constructor <;> congr 1 <;> ring
    · have hval : k.val = 2 * m := by
        have := ZMod.val_lt k
        omega
      have hwrap : k + 1 = 0 := by
        have hk : k = ((2 * m : ℕ) : ZMod (2 * m + 1)) := by
          rw [← ZMod.natCast_zmod_val k, hval]
        rw [hk]
        have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
        rw [Nat.cast_add, Nat.cast_one] at hself
        exact hself
      have hN0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2pm : θ * (k.val : ℝ) + θ = (m : ℝ) * (2 * Real.pi) := by
        rw [hval]; dsimp only [θ]; push_cast; field_simp [hN0]
      rw [hwrap, ZMod.val_zero, Nat.cast_zero, mul_zero, h2pm]
      constructor
      · rw [Real.cos_zero, show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      · rw [Real.sin_zero, show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcyc : ∀ y : Fin d → Bool,
      lapBilin (oddCycleGraph m) (fun k => optQuantumCx m d (k, y)) (fun k => optQuantumCx m d (k, y)) +
      lapBilin (oddCycleGraph m) (fun k => optQuantumCz m d (k, y)) (fun k => optQuantumCz m d (k, y)) =
      (2 * (m : ℝ) + 1) * (2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
    intro y
    rw [lapBilin_oddCycleGraph_diag m hm, lapBilin_oddCycleGraph_diag m hm, ← Finset.sum_add_distrib]
    set s : ℝ := ∏ i : Fin d, boolSign (y i)
    have hs2 : s ^ 2 = 1 := by
      dsimp only [s]; rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => boolSign_sq (y i)
    have hterm : ∀ k : ZMod (2 * m + 1),
        (optQuantumCx m d (k, y) - optQuantumCx m d (k + 1, y)) ^ 2 +
        (optQuantumCz m d (k, y) - optQuantumCz m d (k + 1, y)) ^ 2 =
        2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by
      intro k
      unfold optQuantumCx optQuantumCz
      dsimp only
      obtain ⟨hc, hs⟩ := hsucc_angle k
      change (s * Real.cos (θ * (k.val : ℝ)) - s * Real.cos (θ * ((k + 1).val : ℝ))) ^ 2 +
        (s * Real.sin (θ * (k.val : ℝ)) - s * Real.sin (θ * ((k + 1).val : ℝ))) ^ 2 = _
      rw [hc, hs]
      set α := θ * (k.val : ℝ)
      have hdiff : Real.cos α * Real.cos (α + θ) + Real.sin α * Real.sin (α + θ) = Real.cos θ := by
        rw [← Real.cos_sub]
        have : α - (α + θ) = -θ := by ring
        rw [this, Real.cos_neg]
      calc (s * Real.cos α - s * Real.cos (α + θ)) ^ 2 +
            (s * Real.sin α - s * Real.sin (α + θ)) ^ 2
          = s ^ 2 * ((Real.cos α ^ 2 + Real.sin α ^ 2) +
              (Real.cos (α + θ) ^ 2 + Real.sin (α + θ) ^ 2) -
              2 * (Real.cos α * Real.cos (α + θ) + Real.sin α * Real.sin (α + θ))) := by ring
        _ = 1 * (1 + 1 - 2 * Real.cos θ) := by
            rw [hs2, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, hdiff]
        _ = 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) := by rw [hcos_theta]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hhyp : ∀ k : ZMod (2 * m + 1),
      lapBilin (hypercubeGraph d) (fun y => optQuantumCx m d (k, y)) (fun y => optQuantumCx m d (k, y)) +
      lapBilin (hypercubeGraph d) (fun y => optQuantumCz m d (k, y)) (fun y => optQuantumCz m d (k, y)) =
      (2 : ℝ) ^ d * (2 * (d : ℝ)) := by
    intro k
    rw [lapBilin_hypercubeGraph_diag, lapBilin_hypercubeGraph_diag, ← mul_add,
      ← Finset.sum_add_distrib]
    have hterm : ∀ y : Fin d → Bool,
        (∑ i : Fin d, (optQuantumCx m d (k, y) - optQuantumCx m d (k, flipBit y i)) ^ 2) +
        (∑ i : Fin d, (optQuantumCz m d (k, y) - optQuantumCz m d (k, flipBit y i)) ^ 2) =
        4 * (d : ℝ) := by
      intro y
      rw [← Finset.sum_add_distrib]
      have hti : ∀ i : Fin d,
          (optQuantumCx m d (k, y) - optQuantumCx m d (k, flipBit y i)) ^ 2 +
          (optQuantumCz m d (k, y) - optQuantumCz m d (k, flipBit y i)) ^ 2 = 4 := by
        intro i
        have hxflip : optQuantumCx m d (k, flipBit y i) = -optQuantumCx m d (k, y) := by
          unfold optQuantumCx; dsimp only; rw [prod_boolSign_flipBit, neg_mul]
        have hzflip : optQuantumCz m d (k, flipBit y i) = -optQuantumCz m d (k, y) := by
          unfold optQuantumCz; dsimp only; rw [prod_boolSign_flipBit, neg_mul]
        rw [hxflip, hzflip]
        have hu := optQuantum_unit m d (k, y)
        nlinarith
      simp_rw [hti, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hrearr :
      ((∑ y : Fin d → Bool, lapBilin (oddCycleGraph m) (fun k => optQuantumCx m d (k, y)) (fun k => optQuantumCx m d (k, y))) +
       (∑ k : ZMod (2 * m + 1), lapBilin (hypercubeGraph d) (fun y => optQuantumCx m d (k, y)) (fun y => optQuantumCx m d (k, y)))) +
      ((∑ y : Fin d → Bool, lapBilin (oddCycleGraph m) (fun k => optQuantumCz m d (k, y)) (fun k => optQuantumCz m d (k, y))) +
       (∑ k : ZMod (2 * m + 1), lapBilin (hypercubeGraph d) (fun y => optQuantumCz m d (k, y)) (fun y => optQuantumCz m d (k, y)))) =
      (∑ y : Fin d → Bool,
        (lapBilin (oddCycleGraph m) (fun k => optQuantumCx m d (k, y)) (fun k => optQuantumCx m d (k, y)) +
         lapBilin (oddCycleGraph m) (fun k => optQuantumCz m d (k, y)) (fun k => optQuantumCz m d (k, y)))) +
      (∑ k : ZMod (2 * m + 1),
        (lapBilin (hypercubeGraph d) (fun y => optQuantumCx m d (k, y)) (fun y => optQuantumCx m d (k, y)) +
         lapBilin (hypercubeGraph d) (fun y => optQuantumCz m d (k, y)) (fun y => optQuantumCz m d (k, y)))) := by
    simp_rw [Finset.sum_add_distrib]
    ring
  rw [hrearr]
  simp_rw [hcyc, hhyp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-! ### 6. Commutative SoS Certificates (Degree 2 for `γ ≥ β_Q`, Degree 4 for `γ ≥ β_C`) -/

lemma totalDegree_C_mul_le {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)

lemma totalDegree_X_le {ι : Type*} (x : ι) :
    (MvPolynomial.X x : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
  simp [MvPolynomial.totalDegree_X]

lemma totalDegree_linear_sum_le {ι α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) (r : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ r) :
    (∑ a ∈ s, f a).totalDegree ≤ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma eval_list_map_sq {ι : Type*} (v : ι → ℝ) (ps : List (MvPolynomial ι ℝ)) :
    MvPolynomial.eval v ((ps.map (fun p => p ^ 2)).sum) =
      (ps.map (fun p => (MvPolynomial.eval v p) ^ 2)).sum := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [ih]

/-- Helper turning a `HasCSoS` goal into a pointwise identity on `{±1}^{2V}` via
    `mem_boolCubeIdeal_iff_eval_bool`. -/
lemma hasCSoS_of_eval_eq {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) (r : ℕ)
    (ps : List (BellCommAlg V))
    (hdeg : ∀ p ∈ ps, p.totalDegree ≤ r)
    (heval : ∀ x y : V → Bool,
      γ - classicalBellVal H x y =
        (ps.map (fun p => (MvPolynomial.eval (boolSign ∘ Sum.elim x y) p) ^ 2)).sum) :
    HasCSoS H γ r := by
  refine ⟨ps, hdeg, ?_⟩
  rw [bellCommIdeal_eq_boolCubeIdeal, mem_boolCubeIdeal_iff_eval_bool]
  intro f
  let x : V → Bool := fun u => f (Sum.inl u)
  let y : V → Bool := fun v => f (Sum.inr v)
  have hf : f = Sum.elim x y := by
    funext z; rcases z with u | v <;> rfl
  rw [hf, map_sub, map_sub, MvPolynomial.eval_C, eval_list_map_sq]
  have hbell : MvPolynomial.eval (boolSign ∘ Sum.elim x y) (bellOpComm H) = classicalBellVal H x y := by
    unfold bellOpComm classicalBellVal
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hbell, ← heval x y]
  ring

/-- Degree-1 squares for `(1/2)(A - B)ᵀ L(C_{2m+1} □ Q_d) (A - B)`. -/
noncomputable def diffSquares (m d : ℕ) :
    List (BellCommAlg (ZMod (2 * m + 1) × (Fin d → Bool))) :=
  let cycIdx := (Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool))).toList
  let cycPolys := cycIdx.map fun p =>
    MvPolynomial.C (1 / Real.sqrt 2) *
      ((MvPolynomial.X (Sum.inl p) - MvPolynomial.X (Sum.inr p)) -
       (MvPolynomial.X (Sum.inl (p.1 + 1, p.2)) - MvPolynomial.X (Sum.inr (p.1 + 1, p.2))))
  let hypIdx := (Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList
  let hypPolys := hypIdx.map fun t =>
    MvPolynomial.C (1 / 2 : ℝ) *
      ((MvPolynomial.X (Sum.inl (t.1, t.2.1)) - MvPolynomial.X (Sum.inr (t.1, t.2.1))) -
       (MvPolynomial.X (Sum.inl (t.1, flipBit t.2.1 t.2.2)) -
        MvPolynomial.X (Sum.inr (t.1, flipBit t.2.1 t.2.2))))
  cycPolys ++ hypPolys

lemma list_map_toList_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    (s.toList.map g).sum = ∑ a ∈ s, g a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

lemma totalDegree_sub_le {ι : Type*} (p q : MvPolynomial ι ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    rw [show (-q) = MvPolynomial.C (-1 : ℝ) * q by simp]
    exact totalDegree_C_mul_le (-1) q
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_max_left _ _) (le_trans hneg (le_max_right _ _)))

lemma diffSquares_deg (m d : ℕ) :
    ∀ p ∈ diffSquares m d, p.totalDegree ≤ 1 := by
  intro p hp
  unfold diffSquares at hp
  rcases List.mem_append.mp hp with h | h
  · rcases List.mem_map.mp h with ⟨q, _, rfl⟩
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      exact le_trans (totalDegree_sub_le _ _) (max_le (totalDegree_X_le _) (totalDegree_X_le _))
  · rcases List.mem_map.mp h with ⟨t, _, rfl⟩
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (totalDegree_sub_le _ _) (max_le ?_ ?_) <;>
      exact le_trans (totalDegree_sub_le _ _) (max_le (totalDegree_X_le _) (totalDegree_X_le _))

lemma diffSquares_eval (m d : ℕ) (hm : 1 ≤ m)
    (x y : ZMod (2 * m + 1) × (Fin d → Bool) → Bool) :
    ((diffSquares m d).map (fun p => (MvPolynomial.eval (boolSign ∘ Sum.elim x y) p) ^ 2)).sum =
      (1 / 2 : ℝ) * lapBilin (boxProd (oddCycleGraph m) (hypercubeGraph d))
        (fun p => boolSign (x p) - boolSign (y p))
        (fun p => boolSign (x p) - boolSign (y p)) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  set f : ZMod (2 * m + 1) × (Fin d → Bool) → ℝ := fun p => boolSign (x p) - boolSign (y p)
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  unfold diffSquares
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 :
      (((Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool))).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ Sum.elim x y) p) ^ 2) ∘ fun p =>
          MvPolynomial.C (1 / Real.sqrt 2) *
            ((MvPolynomial.X (Sum.inl p) - MvPolynomial.X (Sum.inr p)) -
             (MvPolynomial.X (Sum.inl (p.1 + 1, p.2)) - MvPolynomial.X (Sum.inr (p.1 + 1, p.2)))))).sum =
      (1 / 2 : ℝ) * ∑ b : Fin d → Bool,
        lapBilin (oddCycleGraph m) (fun k => f (k, b)) (fun k => f (k, b)) := by
    rw [list_map_toList_sum]
    simp only [Function.comp_apply]
    have hterm : ∀ p : ZMod (2 * m + 1) × (Fin d → Bool),
        (MvPolynomial.eval (boolSign ∘ Sum.elim x y)
          (MvPolynomial.C (1 / Real.sqrt 2) *
            ((MvPolynomial.X (Sum.inl p) - MvPolynomial.X (Sum.inr p)) -
             (MvPolynomial.X (Sum.inl (p.1 + 1, p.2)) - MvPolynomial.X (Sum.inr (p.1 + 1, p.2)))))) ^ 2 =
        (1 / 2 : ℝ) * (f p - f (p.1 + 1, p.2)) ^ 2 := by
      intro p
      simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr, mul_pow, hsq2]
      rfl
    change ∑ p : ZMod (2 * m + 1) × (Fin d → Bool), _ = _
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (lapBilin_oddCycleGraph_diag m hm (fun k => f (k, b))).symm
  have h2 :
      (((Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ Sum.elim x y) p) ^ 2) ∘ fun t =>
          MvPolynomial.C (1 / 2 : ℝ) *
            ((MvPolynomial.X (Sum.inl (t.1, t.2.1)) - MvPolynomial.X (Sum.inr (t.1, t.2.1))) -
             (MvPolynomial.X (Sum.inl (t.1, flipBit t.2.1 t.2.2)) -
              MvPolynomial.X (Sum.inr (t.1, flipBit t.2.1 t.2.2)))))).sum =
      (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1),
        lapBilin (hypercubeGraph d) (fun b => f (k, b)) (fun b => f (k, b)) := by
    rw [list_map_toList_sum]
    simp only [Function.comp_apply]
    have hterm : ∀ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d,
        (MvPolynomial.eval (boolSign ∘ Sum.elim x y)
          (MvPolynomial.C (1 / 2 : ℝ) *
            ((MvPolynomial.X (Sum.inl (t.1, t.2.1)) - MvPolynomial.X (Sum.inr (t.1, t.2.1))) -
             (MvPolynomial.X (Sum.inl (t.1, flipBit t.2.1 t.2.2)) -
              MvPolynomial.X (Sum.inr (t.1, flipBit t.2.1 t.2.2)))))) ^ 2 =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (f (t.1, t.2.1) - f (t.1, flipBit t.2.1 t.2.2)) ^ 2) := by
      intro t
      simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
        Sum.elim_inl, Sum.elim_inr]
      dsimp only [f]
      ring
    change ∑ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d, _ = _
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    exact (lapBilin_hypercubeGraph_diag (fun b => f (k, b))).symm
  rw [h1, h2, ← mul_add, lapBilin_boxProd]

/-- Degree-1 squares for `(1/2)(β_Q - Zᵀ L(H) Z)` on one side (`Sum.inl` or `Sum.inr`). -/
noncomputable def fiberSoS2 (m d : ℕ)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool))) :
    List (BellCommAlg (ZMod (2 * m + 1) × (Fin d → Bool))) :=
  let hypIdx := (Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList
  let hypPolys := hypIdx.map fun t =>
    MvPolynomial.C (1 / 2 : ℝ) *
      (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2)))
  let cycIdx := ((Finset.univ : Finset (Fin d → Bool)) ×ˢ Finset.range (2 * m + 1)).toList
  let cosPolys := cycIdx.map fun p =>
    let coeff := Real.sqrt
      ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
        Real.cos (2 * Real.pi * (p.2 : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))
    MvPolynomial.C coeff *
      ∑ k : ZMod (2 * m + 1),
        MvPolynomial.C (Real.cos (2 * Real.pi * (p.2 : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
          MvPolynomial.X (side (k, p.1))
  let sinPolys := cycIdx.map fun p =>
    let coeff := Real.sqrt
      ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
        Real.cos (2 * Real.pi * (p.2 : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))
    MvPolynomial.C coeff *
      ∑ k : ZMod (2 * m + 1),
        MvPolynomial.C (Real.sin (2 * Real.pi * (p.2 : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
          MvPolynomial.X (side (k, p.1))
  hypPolys ++ cosPolys ++ sinPolys

lemma fiberSoS2_deg (m d : ℕ)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool))) :
    ∀ p ∈ fiberSoS2 m d side, p.totalDegree ≤ 1 := by
  intro p hp
  unfold fiberSoS2 at hp
  rcases List.mem_append.mp hp with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩
      exact le_trans (totalDegree_C_mul_le _ _)
        (le_trans (MvPolynomial.totalDegree_add _ _) (max_le (totalDegree_X_le _) (totalDegree_X_le _)))
    · rcases List.mem_map.mp h2 with ⟨q, _, rfl⟩
      refine le_trans (totalDegree_C_mul_le _ _) ?_
      refine totalDegree_linear_sum_le _ _ 1 fun k _ => ?_
      exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le _)
  · rcases List.mem_map.mp h3 with ⟨q, _, rfl⟩
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine totalDegree_linear_sum_le _ _ 1 fun k _ => ?_
    exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le _)

lemma fiberSoS2_eval (m d : ℕ) (hm : 1 ≤ m)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool)))
    (f : BellVar (ZMod (2 * m + 1) × (Fin d → Bool)) → Bool) :
    ((fiberSoS2 m d side).map (fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2)).sum =
      (1 / 2 : ℝ) *
        ((2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
          (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) -
         lapBilin (boxProd (oddCycleGraph m) (hypercubeGraph d))
          (fun p => boolSign (f (side p))) (fun p => boolSign (f (side p)))) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  set z : ZMod (2 * m + 1) × (Fin d → Bool) → ℝ := fun p => boolSign (f (side p))
  have hz2 : ∀ p, z p ^ 2 = 1 := fun p => boolSign_sq (f (side p))
  unfold fiberSoS2
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_map, List.map_map, List.map_map]
  have hhyp :
      (((Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2) ∘ fun t =>
          MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2))))).sum =
      (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1),
        (2 * (d : ℝ) * (2 : ℝ) ^ d - lapBilin (hypercubeGraph d) (fun b => z (k, b)) (fun b => z (k, b))) := by
    rw [list_map_toList_sum]
    simp only [Function.comp_apply]
    have hterm : ∀ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d,
        (MvPolynomial.eval (boolSign ∘ f)
          (MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2))))) ^ 2 =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (z (t.1, t.2.1) + z (t.1, flipBit t.2.1 t.2.2)) ^ 2) := by
      intro t
      simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      dsimp only [z]; ring
    change ∑ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d, _ = _
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hid := hypercube_sos2_identity (fun b => z (k, b))
    have hsum1 : ∑ b : Fin d → Bool, z (k, b) ^ 2 = (2 : ℝ) ^ d := by
      simp [hz2, Finset.sum_const]
    rw [hsum1] at hid
    exact hid.symm
  have hcyc :
      ((((Finset.univ : Finset (Fin d → Bool)) ×ˢ Finset.range (2 * m + 1)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2) ∘ fun p =>
          MvPolynomial.C (Real.sqrt
            ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
              Real.cos (2 * Real.pi * (p.2 : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))) *
            ∑ k : ZMod (2 * m + 1),
              MvPolynomial.C (Real.cos (2 * Real.pi * (p.2 : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
                MvPolynomial.X (side (k, p.1)))).sum +
      ((((Finset.univ : Finset (Fin d → Bool)) ×ˢ Finset.range (2 * m + 1)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2) ∘ fun p =>
          MvPolynomial.C (Real.sqrt
            ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
              Real.cos (2 * Real.pi * (p.2 : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))) *
            ∑ k : ZMod (2 * m + 1),
              MvPolynomial.C (Real.sin (2 * Real.pi * (p.2 : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
                MvPolynomial.X (side (k, p.1)))).sum =
      (1 / 2 : ℝ) * ∑ b : Fin d → Bool,
        ((2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) * (2 * (m : ℝ) + 1) -
          lapBilin (oddCycleGraph m) (fun k => z (k, b)) (fun k => z (k, b))) := by
    rw [list_map_toList_sum, list_map_toList_sum, ← Finset.sum_add_distrib, Finset.sum_product]
    simp only [Function.comp_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hterm : ∀ j ∈ Finset.range (2 * m + 1),
        (MvPolynomial.eval (boolSign ∘ f)
          (MvPolynomial.C (Real.sqrt
            ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
              Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))) *
            ∑ k : ZMod (2 * m + 1),
              MvPolynomial.C (Real.cos (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
                MvPolynomial.X (side (k, b)))) ^ 2 +
        (MvPolynomial.eval (boolSign ∘ f)
          (MvPolynomial.C (Real.sqrt
            ((Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
              Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1))) *
            ∑ k : ZMod (2 * m + 1),
              MvPolynomial.C (Real.sin (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1))) *
                MvPolynomial.X (side (k, b)))) ^ 2 =
        (1 / 2 : ℝ) *
          (((2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
            2 * Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1)) *
          ((∑ k : ZMod (2 * m + 1), Real.cos (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z (k, b)) ^ 2 +
           (∑ k : ZMod (2 * m + 1), Real.sin (2 * Real.pi * (j : ℝ) * (k.val : ℝ) / (2 * (m : ℝ) + 1)) * z (k, b)) ^ 2)) := by
      intro j hj
      have hnn : 0 ≤ (Real.cos (Real.pi / (2 * (m : ℝ) + 1)) +
          Real.cos (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1))) / (2 * (m : ℝ) + 1) :=
        div_nonneg (cos_pi_div_add_cos_two_pi_nonneg m hm j (Finset.mem_range.mp hj)) (by positivity)
      simp only [map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
        mul_pow, Real.sq_sqrt hnn]
      dsimp only [z]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hid := oddCycle_sos2_identity m hm (fun k => z (k, b))
    have hsum1 : ∑ k : ZMod (2 * m + 1), z (k, b) ^ 2 = 2 * (m : ℝ) + 1 := by
      simp [hz2, Finset.sum_const, ZMod.card]
    rw [hsum1] at hid
    exact hid.symm
  rw [add_assoc, hhyp, hcyc, lapBilin_boxProd]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- Commutative `SoS_2` certificate for `γ ≥ β_Q` on `C_{2m+1} □ Q_d`. -/
theorem hasCSoS_one_cycle_hypercube (m d : ℕ) (hm : 1 ≤ m) (γ : ℝ)
    (hγ : (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1))) ≤ γ) :
    HasCSoS (boxProd (oddCycleGraph m) (hypercubeGraph d)) γ 1 := by
  set H := boxProd (oddCycleGraph m) (hypercubeGraph d)
  set bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
    (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
  let ps := [MvPolynomial.C (Real.sqrt (γ - bQ))] ++
    diffSquares m d ++ fiberSoS2 m d Sum.inl ++ fiberSoS2 m d Sum.inr
  refine hasCSoS_of_eval_eq H γ 1 ps ?_ ?_
  · intro p hp
    dsimp only [ps] at hp
    rcases List.mem_append.mp hp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; simp
        · exact diffSquares_deg m d p h2
      · exact fiberSoS2_deg m d Sum.inl p h3
    · exact fiberSoS2_deg m d Sum.inr p h4
  · intro x y
    dsimp only [ps]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, MvPolynomial.eval_C, Real.sq_sqrt (sub_nonneg.mpr hγ)]
    rw [diffSquares_eval m d hm x y,
      fiberSoS2_eval m d hm Sum.inl (Sum.elim x y),
      fiberSoS2_eval m d hm Sum.inr (Sum.elim x y)]
    have hpol := lapBilin_polarization H (boolSign ∘ x) (boolSign ∘ y)
    have hcb : classicalBellVal H x y = lapBilin H (boolSign ∘ x) (boolSign ∘ y) := rfl
    have hlinL : (fun p => boolSign (Sum.elim x y (Sum.inl p))) = boolSign ∘ x := rfl
    have hlinR : (fun p => boolSign (Sum.elim x y (Sum.inr p))) = boolSign ∘ y := rfl
    rw [hcb, hlinL, hlinR, hpol]
    dsimp only [H, bQ, Function.comp_apply]
    ring

/-- Degree-2 squares for `(1/2)(β_C - Zᵀ L(H) Z)` on one side (`Sum.inl` or `Sum.inr`),
    using Lemma 5.1(2) odd-cycle `SoS_4` triangulation on each `C_{2m+1}`-fiber. -/
noncomputable def fiberSoS4 (m d : ℕ)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool))) :
    List (BellCommAlg (ZMod (2 * m + 1) × (Fin d → Bool))) :=
  let hypIdx := (Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList
  let hypPolys := hypIdx.map fun t =>
    MvPolynomial.C (1 / 2 : ℝ) *
      (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2)))
  let cycIdx := ((Finset.univ : Finset (Fin d → Bool)) ×ˢ Finset.Icc 1 (2 * m - 1)).toList
  let cycPolys := cycIdx.map fun p =>
    MvPolynomial.C (1 / 2 : ℝ) *
      ((MvPolynomial.X (side (0, p.1)) +
        MvPolynomial.C ((-1 : ℝ) ^ (p.2 - 1)) * MvPolynomial.X (side ((p.2 : ZMod (2 * m + 1)), p.1))) *
       (MvPolynomial.X (side ((p.2 : ZMod (2 * m + 1)), p.1)) +
        MvPolynomial.X (side (((p.2 + 1 : ℕ) : ZMod (2 * m + 1)), p.1))))
  hypPolys ++ cycPolys

lemma fiberSoS4_deg (m d : ℕ)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool))) :
    ∀ p ∈ fiberSoS4 m d side, p.totalDegree ≤ 2 := by
  intro p hp
  unfold fiberSoS4 at hp
  rcases List.mem_append.mp hp with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (totalDegree_X_le _) (by omega)) (le_trans (totalDegree_X_le _) (by omega)))
  · rcases List.mem_map.mp h2 with ⟨q, _, rfl⟩
    refine le_trans (totalDegree_C_mul_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hL : (MvPolynomial.X (side (0, q.1)) +
        MvPolynomial.C ((-1 : ℝ) ^ (q.2 - 1)) *
          MvPolynomial.X (side ((q.2 : ZMod (2 * m + 1)), q.1))).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (totalDegree_X_le _) ?_)
      exact le_trans (totalDegree_C_mul_le _ _) (totalDegree_X_le _)
    have hR : (MvPolynomial.X (side ((q.2 : ZMod (2 * m + 1)), q.1)) +
        MvPolynomial.X (side (((q.2 + 1 : ℕ) : ZMod (2 * m + 1)), q.1))).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (totalDegree_X_le _) (totalDegree_X_le _))
    omega

lemma fiberSoS4_eval (m d : ℕ) (hm : 1 ≤ m)
    (side : ZMod (2 * m + 1) × (Fin d → Bool) → BellVar (ZMod (2 * m + 1) × (Fin d → Bool)))
    (f : BellVar (ZMod (2 * m + 1) × (Fin d → Bool)) → Bool) :
    ((fiberSoS4 m d side).map (fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2)).sum =
      (1 / 2 : ℝ) *
        ((2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ)) -
         lapBilin (boxProd (oddCycleGraph m) (hypercubeGraph d))
          (fun p => boolSign (f (side p))) (fun p => boolSign (f (side p)))) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  set z : ZMod (2 * m + 1) × (Fin d → Bool) → ℝ := fun p => boolSign (f (side p))
  have hz2 : ∀ p, z p ^ 2 = 1 := fun p => boolSign_sq (f (side p))
  unfold fiberSoS4
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have hhyp :
      (((Finset.univ : Finset (ZMod (2 * m + 1) × (Fin d → Bool) × Fin d)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2) ∘ fun t =>
          MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2))))).sum =
      (1 / 2 : ℝ) * ∑ k : ZMod (2 * m + 1),
        (2 * (d : ℝ) * (2 : ℝ) ^ d - lapBilin (hypercubeGraph d) (fun b => z (k, b)) (fun b => z (k, b))) := by
    rw [list_map_toList_sum]
    simp only [Function.comp_apply]
    have hterm : ∀ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d,
        (MvPolynomial.eval (boolSign ∘ f)
          (MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.X (side (t.1, t.2.1)) + MvPolynomial.X (side (t.1, flipBit t.2.1 t.2.2))))) ^ 2 =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (z (t.1, t.2.1) + z (t.1, flipBit t.2.1 t.2.2)) ^ 2) := by
      intro t
      simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      dsimp only [z]; ring
    change ∑ t : ZMod (2 * m + 1) × (Fin d → Bool) × Fin d, _ = _
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hid := hypercube_sos2_identity (fun b => z (k, b))
    have hsum1 : ∑ b : Fin d → Bool, z (k, b) ^ 2 = (2 : ℝ) ^ d := by
      simp [hz2, Finset.sum_const]
    rw [hsum1] at hid
    exact hid.symm
  have hcyc :
      ((((Finset.univ : Finset (Fin d → Bool)) ×ˢ Finset.Icc 1 (2 * m - 1)).toList).map
        ((fun p => (MvPolynomial.eval (boolSign ∘ f) p) ^ 2) ∘ fun p =>
          MvPolynomial.C (1 / 2 : ℝ) *
            ((MvPolynomial.X (side (0, p.1)) +
              MvPolynomial.C ((-1 : ℝ) ^ (p.2 - 1)) * MvPolynomial.X (side ((p.2 : ZMod (2 * m + 1)), p.1))) *
             (MvPolynomial.X (side ((p.2 : ZMod (2 * m + 1)), p.1)) +
              MvPolynomial.X (side (((p.2 + 1 : ℕ) : ZMod (2 * m + 1)), p.1)))))).sum =
      (1 / 2 : ℝ) * ∑ b : Fin d → Bool,
        (8 * (m : ℝ) - lapBilin (oddCycleGraph m) (fun k => z (k, b)) (fun k => z (k, b))) := by
    rw [list_map_toList_sum, Finset.sum_product, Finset.mul_sum]
    simp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hlem := eval_eq_zero_of_mem_boolCubeIdeal (lem_5_1_2_odd_cycle_sos4_proved m hm)
      (fun k => f (side (k, b)))
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply] at hlem
    have hlhs : ∑ k ∈ Finset.Icc 1 (2 * m - 1),
        (MvPolynomial.eval (boolSign ∘ f)
          (MvPolynomial.C (1 / 2 : ℝ) *
            ((MvPolynomial.X (side (0, b)) +
              MvPolynomial.C ((-1 : ℝ) ^ (k - 1)) * MvPolynomial.X (side ((k : ZMod (2 * m + 1)), b))) *
             (MvPolynomial.X (side ((k : ZMod (2 * m + 1)), b)) +
              MvPolynomial.X (side (((k + 1 : ℕ) : ZMod (2 * m + 1)), b)))))) ^ 2 =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * m - 1),
          ((z (0, b) + (-1 : ℝ) ^ (k - 1) * z ((k : ZMod (2 * m + 1)), b)) *
           (z ((k : ZMod (2 * m + 1)), b) + z (((k + 1 : ℕ) : ZMod (2 * m + 1)), b))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      dsimp only [z]; ring
    rw [hlhs]
    have hcyc_id : (1 / 2 : ℝ) * (8 * (m : ℝ) - lapBilin (oddCycleGraph m) (fun k => z (k, b)) (fun k => z (k, b))) =
        (∑ k : ZMod (2 * m + 1), (1 + z (k, b) * z (k + 1, b))) - 2 := by
      rw [lapBilin_oddCycleGraph_diag m hm]
      have ht : ∀ k : ZMod (2 * m + 1),
          (z (k, b) - z (k + 1, b)) ^ 2 = 2 - 2 * (z (k, b) * z (k + 1, b)) := by
        intro k
        have h1 := hz2 (k, b)
        have h2 := hz2 (k + 1, b)
        nlinarith
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast
      ring
    rw [hcyc_id]
    dsimp only [z] at hlem ⊢
    linarith
  rw [hhyp, hcyc, lapBilin_boxProd]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- Commutative `SoS_4` certificate for `γ ≥ β_C` on `C_{2m+1} □ Q_d`. -/
theorem hasCSoS_two_cycle_hypercube (m d : ℕ) (hm : 1 ≤ m) (γ : ℝ)
    (hγ : (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ)) ≤ γ) :
    HasCSoS (boxProd (oddCycleGraph m) (hypercubeGraph d)) γ 2 := by
  set H := boxProd (oddCycleGraph m) (hypercubeGraph d)
  set bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
  let ps := [MvPolynomial.C (Real.sqrt (γ - bC))] ++
    diffSquares m d ++ fiberSoS4 m d Sum.inl ++ fiberSoS4 m d Sum.inr
  refine hasCSoS_of_eval_eq H γ 2 ps ?_ ?_
  · intro p hp
    dsimp only [ps] at hp
    rcases List.mem_append.mp hp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; simp
        · exact le_trans (diffSquares_deg m d p h2) (by omega)
      · exact fiberSoS4_deg m d Sum.inl p h3
    · exact fiberSoS4_deg m d Sum.inr p h4
  · intro x y
    dsimp only [ps]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, MvPolynomial.eval_C, Real.sq_sqrt (sub_nonneg.mpr hγ)]
    rw [diffSquares_eval m d hm x y,
      fiberSoS4_eval m d hm Sum.inl (Sum.elim x y),
      fiberSoS4_eval m d hm Sum.inr (Sum.elim x y)]
    have hpol := lapBilin_polarization H (boolSign ∘ x) (boolSign ∘ y)
    have hcb : classicalBellVal H x y = lapBilin H (boolSign ∘ x) (boolSign ∘ y) := rfl
    have hlinL : (fun p => boolSign (Sum.elim x y (Sum.inl p))) = boolSign ∘ x := rfl
    have hlinR : (fun p => boolSign (Sum.elim x y (Sum.inr p))) = boolSign ∘ y := rfl
    rw [hcb, hlinL, hlinR, hpol]
    dsimp only [H, bC, Function.comp_apply]
    ring

/-! ### 7. Exclusion of Degree-0 Certificates (`dCSoS ≥ 2` and `dNCSoS ≥ 2`) -/

lemma not_hasCSoS_zero_of_betaC_pos {V : Type*} [Fintype V] {H : SimpleGraph V} {γ : ℝ}
    (hpos : 0 < betaC H) : ¬ HasCSoS H γ 0 := by
  rintro ⟨ps, hdeg, hid⟩
  rw [bellCommIdeal_eq_boolCubeIdeal] at hid
  have hconst : ∀ f : BellVar V → Bool,
      MvPolynomial.eval (boolSign ∘ f) ((ps.map (fun p => p ^ 2)).sum) =
        (ps.map (fun p => (p.coeff 0) ^ 2)).sum := by
    intro f
    rw [eval_list_map_sq]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have h0 : p.totalDegree = 0 := Nat.eq_zero_of_le_zero (hdeg p hp)
    have hpC : p = MvPolynomial.C (p.coeff 0) := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      exact h0
    conv_lhs => rw [hpC]
    simp
  have hex : ∃ x y : V → Bool, 0 < classicalBellVal H x y := by
    by_contra hle
    push Not at hle
    have hbc_le : betaC H ≤ 0 := by
      unfold betaC
      refine csSup_le ⟨classicalBellVal H (fun _ => false) (fun _ => false),
        fun _ => false, fun _ => false, rfl⟩ ?_
      rintro _ ⟨x, y, rfl⟩
      exact hle x y
    linarith
  obtain ⟨x, y, hxy⟩ := hex
  have hev1 := eval_eq_zero_of_mem_boolCubeIdeal hid (Sum.elim x y)
  have hev2 := eval_eq_zero_of_mem_boolCubeIdeal hid (Sum.elim x (fun v => !(y v)))
  simp only [map_sub, MvPolynomial.eval_C, hconst] at hev1 hev2
  have hbell1 : MvPolynomial.eval (boolSign ∘ Sum.elim x y) (bellOpComm H) = classicalBellVal H x y := by
    unfold bellOpComm classicalBellVal
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hbell2 : MvPolynomial.eval (boolSign ∘ Sum.elim x (fun v => !(y v))) (bellOpComm H) =
      -classicalBellVal H x y := by
    unfold bellOpComm classicalBellVal
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, boolSign_not]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hbell1] at hev1
  rw [hbell2] at hev2
  linarith

/-- 1-dimensional classical quantum strategy for sign assignments `x, y : V → Bool`. -/
def classicalOneDimStrategy {V : Type*} (x y : V → Bool) : QuantumStrategy V where
  dim := 1
  dim_pos := Nat.one_pos
  A u := ((boolSign (x u) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  B v := ((boolSign (y v) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  A_herm u i j := by fin_cases i; fin_cases j; simp
  B_herm v i j := by fin_cases i; fin_cases j; simp
  A_sq u := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.one_apply]
    have h := boolSign_mul_self (x u)
    exact_mod_cast h
  B_sq v := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.one_apply]
    have h := boolSign_mul_self (y v)
    exact_mod_cast h
  comm u v := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  psi _ := 1
  psi_norm := by simp

lemma classicalOneDimStrategy_val {V : Type*} [Fintype V] (H : SimpleGraph V) (x y : V → Bool) :
    (classicalOneDimStrategy x y).val H = classicalBellVal H x y := by
  change Complex.re (∑ i : Fin 1, star (1 : ℂ) *
    ((∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) •
      ((((boolSign (x u) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
       (((boolSign (y v) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))).mulVec (fun _ => 1) i)) =
    classicalBellVal H x y
  rw [Fin.sum_univ_one]
  have hmv :
      (∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) •
        ((((boolSign (x u) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
         (((boolSign (y v) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))).mulVec (fun _ => 1) 0 =
      ∑ u : V, ∑ v : V,
        ((boolSign (x u) * graphLaplacian H u v * boolSign (y v) : ℝ) : ℂ) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_mul]
    ring
  rw [hmv, star_one, one_mul, Complex.re_sum]
  unfold classicalBellVal
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => by rw [Complex.ofReal_re]

lemma bellAlg_eq_smul_one_of_ncDeg_zero {V : Type*} {p : BellAlg V} (h : ncDeg p ≤ 0) :
    p = (p.coeff 1) • (1 : BellAlg V) := by
  have hsupp : ncSupport p ⊆ {1} := by
    intro w hw
    have hwdeg : wordDeg w = 0 := Nat.eq_zero_of_le_zero (le_trans (Finset.le_sup (f := wordDeg) hw) h)
    have hw1 : w = 1 := by
      unfold wordDeg at hwdeg
      have hnil : FreeMonoid.toList w = [] := List.eq_nil_of_length_eq_zero hwdeg
      calc w = FreeMonoid.ofList (FreeMonoid.toList w) := rfl
        _ = FreeMonoid.ofList [] := by rw [hnil]
        _ = 1 := rfl
    exact Finset.mem_singleton.mpr hw1
  ext w
  change p.coeff w = ((p.coeff 1) • (1 : BellAlg V)).coeff w
  have hsm : ((p.coeff 1) • (1 : BellAlg V)).coeff w = p.coeff 1 * (1 : BellAlg V).coeff w := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1c : (1 : BellAlg V).coeff w = if 1 = w then 1 else 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hsm, h1c]
  by_cases hw : w = 1
  · subst hw; simp
  · have hnot : w ∉ ncSupport p := fun hm => hw (Finset.mem_singleton.mp (hsupp hm))
    have h0 : p.coeff w = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [Ne.symm hw, h0]

lemma not_hasNCSoS_zero_of_betaC_pos {V : Type*} [Fintype V] {H : SimpleGraph V} {γ : ℝ}
    (hpos : 0 < betaC H) : ¬ HasNCSoS H γ 0 := by
  rintro ⟨ps, hdeg, hid⟩
  have hex : ∃ x y : V → Bool, 0 < classicalBellVal H x y := by
    by_contra hle
    push Not at hle
    have hbc_le : betaC H ≤ 0 := by
      unfold betaC
      refine csSup_le ⟨classicalBellVal H (fun _ => false) (fun _ => false),
        fun _ => false, fun _ => false, rfl⟩ ?_
      rintro _ ⟨x, y, rfl⟩
      exact hle x y
    linarith
  obtain ⟨x, y, hxy⟩ := hex
  have heval_strat : ∀ S : QuantumStrategy V,
      γ - S.val H = (ps.map (fun p => (p.coeff 1) ^ 2)).sum := by
    intro S
    have hev := evalStrat_eq_zero_of_inTwoSidedIdeal S hid
    rw [evalStrat_sub, evalStrat_sub, evalStrat_smul, evalStrat_one, evalStrat_bellOpNC,
      evalStrat_list_sum, List.map_map] at hev
    have hps_mat : (ps.map (evalStrat S ∘ fun p => bellStar p * p)).sum =
        (((ps.map (fun p => (p.coeff 1) ^ 2)).sum : ℝ) : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ) := by
      have hgen : ∀ l : List (BellAlg V), (∀ p ∈ l, ncDeg p ≤ 0) →
          (l.map (evalStrat S ∘ fun p => bellStar p * p)).sum =
          (((l.map (fun p => (p.coeff 1) ^ 2)).sum : ℝ) : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, Complex.ofReal_add, add_smul]
          rw [ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
          congr 1
          have hp := bellAlg_eq_smul_one_of_ncDeg_zero (hl p (List.mem_cons_self ..))
          conv_lhs => rw [hp]
          rw [bellStar_smul, bellStar_one, evalStrat_mul, evalStrat_smul, evalStrat_one,
            smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, ← sq]
      exact hgen ps hdeg
    rw [hps_mat] at hev
    have hre0 : Complex.re (∑ i : Fin S.dim, star (S.psi i) *
        ((((γ : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)) - S.bellMatrix H -
          (((ps.map (fun p => (p.coeff 1) ^ 2)).sum : ℝ) : ℂ) •
            (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i)) = 0 := by
      rw [hev]; simp
    have hsm : ∀ c : ℝ,
        Complex.re (∑ i : Fin S.dim, star (S.psi i) *
          (((c : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i)) = c := by
      intro c
      have h1 : ∀ i : Fin S.dim,
          ((c : ℂ) • (1 : Matrix (Fin S.dim) (Fin S.dim) ℂ)).mulVec S.psi i = (c : ℂ) * S.psi i := by
        intro i; simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
      simp_rw [h1]
      have h2 : ∑ i : Fin S.dim, star (S.psi i) * ((c : ℂ) * S.psi i) =
          (c : ℂ) * ∑ i : Fin S.dim, (Complex.normSq (S.psi i) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm (star (S.psi i)) (c : ℂ), mul_assoc, mul_comm (star (S.psi i)),
          Complex.star_def, Complex.mul_conj]
      rw [h2, ← Complex.ofReal_sum, S.psi_norm, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re] at hre0
    rw [hsm γ, hsm _] at hre0
    change γ - S.val H - (ps.map (fun p => (p.coeff 1) ^ 2)).sum = 0 at hre0
    linarith
  have h1 := heval_strat (classicalOneDimStrategy x y)
  have h2 := heval_strat (classicalOneDimStrategy x (fun v => !(y v)))
  rw [classicalOneDimStrategy_val] at h1 h2
  have hneg : classicalBellVal H x (fun v => !(y v)) = -classicalBellVal H x y := by
    unfold classicalBellVal
    simp_rw [boolSign_not]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hneg] at h2
  linarith

/-! ### 8. Additive Gap Bounds and Main Theorem 1.4(a) -/

lemma gap_cycle_hypercube_gt_two (m d : ℕ) (hm : 2 ≤ m) :
    let bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
    let bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    2 * (2 : ℝ) ^ d < bQ - bC := by
  intro bC bQ
  have hNpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hNge5 : (5 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdiff : bQ - bC =
      (2 : ℝ) ^ d * (4 - 2 * (2 * (m : ℝ) + 1) * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1)))) := by
    dsimp only [bQ, bC]; ring
  rw [hdiff]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  suffices hinner : (2 * (m : ℝ) + 1) * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1))) < 1 by
    nlinarith
  set x : ℝ := Real.pi / (2 * (m : ℝ) + 1)
  have hx0 : 0 ≤ x / 2 := by dsimp only [x]; positivity
  have hcos_id : 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hs := Real.cos_sq_add_sin_sq (x / 2)
    linarith
  have hsin_le : Real.sin (x / 2) ≤ x / 2 := Real.sin_le hx0
  have hsin_nn : 0 ≤ Real.sin (x / 2) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi hx0 ?_
    dsimp only [x]
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsq_le : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
  have hbound : (2 * (m : ℝ) + 1) * (1 - Real.cos x) ≤ Real.pi ^ 2 / (2 * (2 * (m : ℝ) + 1)) := by
    rw [hcos_id]
    have h1 : (2 * (m : ℝ) + 1) * (2 * (Real.sin (x / 2)) ^ 2) ≤
        (2 * (m : ℝ) + 1) * (2 * (x / 2) ^ 2) := by nlinarith
    have h2 : (2 * (m : ℝ) + 1) * (2 * (x / 2) ^ 2) = Real.pi ^ 2 / (2 * (2 * (m : ℝ) + 1)) := by
      dsimp only [x]; field_simp [ne_of_gt hNpos]
    linarith
  have hpi : Real.pi ^ 2 < 10 := by
    have hlt := Real.pi_lt_d2
    have hpos := Real.pi_pos
    nlinarith
  have hdiv : Real.pi ^ 2 / (2 * (2 * (m : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

lemma gap_cycle_hypercube_ge_one (m d : ℕ) (hm : 1 ≤ m) :
    let bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
    let bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    (2 : ℝ) ^ d ≤ bQ - bC := by
  intro bC bQ
  by_cases hm1 : m = 1
  · subst hm1
    have hcos : Real.cos (Real.pi / (2 * (1 : ℝ) + 1)) = 1 / 2 := by
      rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num, Real.cos_pi_div_three]
    dsimp only [bQ, bC]
    simp only [Nat.cast_one]
    rw [hcos]
    linarith
  · have hm2 : 2 ≤ m := by omega
    have hgt := gap_cycle_hypercube_gt_two m d hm2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp only at hgt
    linarith

/-- **Theorem 1.4(a) proved (zero cited hypotheses):**
    Complete connected three-regime classical vs. quantum SoS phase diagram on `C_{2m+1} □ Q_d`
    for all `m ≥ 1` and `d ≥ 2`. -/
theorem thm_1_4_a_cycle_hypercube_proved (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
    let bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
    let bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 : ℝ) ^ d ≤ bQ - bC ∧
    (2 ≤ m → 2 * (2 : ℝ) ^ d < bQ - bC) ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by
  intro H bC bQ
  have hbC : betaC H = bC := betaC_cycle_hypercube m d hm
  have hgap1 : (2 : ℝ) ^ d ≤ bQ - bC := gap_cycle_hypercube_ge_one m d hm
  have hgap2 : 2 ≤ m → 2 * (2 : ℝ) ^ d < bQ - bC := fun hm2 => gap_cycle_hypercube_gt_two m d hm2
  have hbC_pos : 0 < betaC H := by
    rw [hbC]
    dsimp only [bC]
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hnc_bQ : HasNCSoS H bQ 1 :=
    hasNCSoS_one_of_hasCSoS_one H bQ (hasCSoS_one_cycle_hypercube m d hm bQ le_rfl)
  have hstrat_ex : ∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ :=
    ⟨optQuantumStrategy m d,
     mkPhiPlusStrategy_isOneQubit (optQuantumCx m d) (optQuantumCz m d) (optQuantum_unit m d),
     optQuantumStrategy_val m d hm⟩
  have hbQ : betaQ H = bQ := by
    apply le_antisymm
    · exact betaQ_le_of_hasNCSoS hnc_bQ
    · unfold betaQ
      refine le_csSup ?_ ⟨optQuantumStrategy m d, (optQuantumStrategy_val m d hm).symm⟩
      refine ⟨bQ, ?_⟩
      rintro _ ⟨S, rfl⟩
      exact quantumStrategy_val_le_of_hasNCSoS hnc_bQ S
  have hbC_lt_bQ : bC < bQ := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    linarith
  refine ⟨hbC, hbQ, hstrat_ex, hgap1, hgap2, ?_, ?_, ?_⟩
  · -- Regime 1: γ < β_C
    intro γ hγ
    exact ⟨dNCSoS_eq_top_of_lt_betaQ (by rw [hbQ]; linarith),
           dCSoS_eq_top_of_lt_betaC (by rw [hbC]; exact hγ)⟩
  · -- Regime 2: β_C ≤ γ < β_Q
    intro γ hγ1 hγ2
    refine ⟨dNCSoS_eq_top_of_lt_betaQ (by rw [hbQ]; exact hγ2), ?_⟩
    apply le_antisymm
    · unfold dCSoS
      exact sInf_le ⟨2, rfl, hasCSoS_two_cycle_hypercube m d hm γ hγ1⟩
    · exact (lem_5_1_1_sos2_to_ncsos2_proved H γ).2 (by rw [hbQ]; exact hγ2)
  · -- Regime 3: γ ≥ β_Q
    intro γ hγ
    have hcs1 : HasCSoS H γ 1 := hasCSoS_one_cycle_hypercube m d hm γ hγ
    have hnc1 : HasNCSoS H γ 1 := hasNCSoS_one_of_hasCSoS_one H γ hcs1
    constructor
    · apply le_antisymm
      · unfold dNCSoS
        exact sInf_le ⟨1, rfl, hnc1⟩
      · unfold dNCSoS
        refine le_sInf ?_
        rintro a ⟨r, rfl, hncr⟩
        have hr1 : 1 ≤ r := by
          by_contra hlt
          have hr0 : r = 0 := by omega
          subst hr0
          exact not_hasNCSoS_zero_of_betaC_pos hbC_pos hncr
        exact_mod_cast (show 2 ≤ 2 * r by omega)
    · apply le_antisymm
      · unfold dCSoS
        exact sInf_le ⟨1, rfl, hcs1⟩
      · unfold dCSoS
        refine le_sInf ?_
        rintro a ⟨r, rfl, hcsr⟩
        have hr1 : 1 ≤ r := by
          by_contra hlt
          have hr0 : r = 0 := by omega
          subst hr0
          exact not_hasCSoS_zero_of_betaC_pos hbC_pos hcsr
        exact_mod_cast (show 2 ≤ 2 * r by omega)

end ProofComplexity.Proofs.XORBell.CycleHypercube
