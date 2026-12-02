/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.Positivstellensatz
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Classical Univariate Polynomial Inequalities (Chebyshev Extrapolation, Bernstein, Markov)

Self-contained proofs from Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the three classical univariate polynomial inequalities used in
Theorem 1.3(a):
- `chebyshevExtrap_proved : ChebyshevExtrapHyp` (Rivlin / Chebyshev extrapolation),
- `bernsteinPolyIneq_proved : BernsteinPolyIneqHyp` (Bernstein's inequality),
- `markovPolyIneq_proved : MarkovPolyIneqHyp` (Markov brothers' inequality).

## Proof Architecture
1. **Chebyshev extrapolation** reduces via affine rescaling to `[-1, 1]` and `M = 1`, where
   `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` at `k = 0`
   (plus parity of `T_m` for `x ≤ -1`) yields `|P(x)| ≤ |T_m(x)|` directly.
2. **Bernstein and Markov** both follow from a single sharpened trigonometric inequality
   (van der Corput–Schaake / Szegő): for every real trigonometric polynomial `T` of
   degree `≤ m` (`m ≥ 1`) with `|T(θ)| ≤ 1` everywhere,
   `(T'(θ))^2 + m^2 (T(θ))^2 ≤ m^2`.
   This master inequality is proved by elementary zero-counting (lifting `T` to a complex
   polynomial of degree `≤ 2m` on the unit circle and constructing `2m + 2` simple roots in
   an open interval of length `2π` via IVT).
3. Applying the master inequality to `F(θ) = p(cos θ)` gives Bernstein's inequality;
   applying it a second time to `F'(θ) / m` gives `(F''(θ))^2 + m^2 (F'(θ))^2 ≤ m^4`,
   which yields Markov's inequality at both endpoints `±1` and at any interior extremum
   (where `p''(x₀) = 0`, so `F''(θ₀) = -x₀ p'(x₀)`).
-/

open scoped Classical
open Polynomial Real

namespace ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq

open ProofComplexity.Positivstellensatz

/-! ### Section 1: Common Polynomial & Rescaling Helpers -/

/-- A real polynomial vanishing identically on a nondegenerate closed interval `[a, b]`
    (`a < b`) is the zero polynomial. -/
private lemma poly_eq_zero_of_eval_zero_on_Icc {p : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Icc a b, p.eval t = 0) : p = 0 := by
  by_contra hp
  set n := p.natDegree + 1
  let f : Fin n → ℝ := fun k => a + ((k.val : ℝ) / (n : ℝ)) * (b - a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : ((i.val : ℝ) / (n : ℝ)) * (b - a) = ((j.val : ℝ) / (n : ℝ)) * (b - a) := by
      dsimp [f] at hij; linarith
    have h2 : (i.val : ℝ) / (n : ℝ) = (j.val : ℝ) / (n : ℝ) :=
      mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hab)) h1
    have h3 : (i.val : ℝ) = (j.val : ℝ) :=
      (div_left_inj' (ne_of_gt hn_pos)).mp h2
    exact Fin.ext (Nat.cast_injective h3)
  have hf_mem : ∀ k : Fin n, f k ∈ Set.Icc a b := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) / (n : ℝ) := by positivity
    have hk1 : (k.val : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr (le_of_lt k.isLt)
    constructor
    · dsimp [f]; nlinarith
    · dsimp [f]; nlinarith
  have hsub : (Finset.univ.image f) ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact hzero (f k) (hf_mem k)
  have hcard : n ≤ p.natDegree := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- Degree bound for composition with an affine linear polynomial `c * X + d`. -/
private lemma natDegree_comp_affine_le (p : Polynomial ℝ) (c d : ℝ) :
    (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)).natDegree ≤ p.natDegree := by
  have hlin : (Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le c Polynomial.X) ?_
      simp
    · simp
  calc (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)).natDegree
      ≤ p.natDegree * (Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ hlin
    _ = p.natDegree := mul_one _

/-- Derivative evaluation of `C s * p.comp (C c * X + C d)`. -/
private lemma eval_derivative_rescale (p : Polynomial ℝ) (s c d u : ℝ) :
    (Polynomial.C s * p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)).derivative.eval u =
      s * c * p.derivative.eval (c * u + d) := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp,
    Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    Polynomial.derivative_C, mul_one, add_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X]
  ring

/-! ### Section 2: Chebyshev Extrapolation (`ChebyshevExtrapHyp`) -/

private lemma eval_T_neg (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-x) =
      (-1 : ℝ) ^ m * (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [← hcast1, ih (k + 1) (by omega), ih k (by omega)]
      ring

private lemma abs_eval_T_neg (m : ℕ) (x : ℝ) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-x)| =
      |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| := by
  rw [eval_T_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma chebyshev_extrap_unit_ge_one {m : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ m) (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |P.eval x| ≤ |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| := by
  have hPdeg : P.degree ≤ (m : ℕ) :=
    le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hdeg)
  have hpos : P.eval x ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
    simpa using
      Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := m) (k := 0)
        hx hPdeg hbnd
  have hneg : (-P).eval x ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x := by
    have hdeg_neg : (-P).degree ≤ (m : ℕ) := by rw [Polynomial.degree_neg]; exact hPdeg
    have hbnd_neg : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |(-P).eval u| ≤ 1 := by
      intro u hu; rw [Polynomial.eval_neg, abs_neg]; exact hbnd u hu
    simpa using
      Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (n := m) (k := 0)
        hx hdeg_neg hbnd_neg
  rw [Polynomial.eval_neg] at hneg
  exact le_trans (abs_le.mpr ⟨by linarith, hpos⟩) (le_abs_self _)

private lemma chebyshev_extrap_unit {m : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ m) (hbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1)
    {x : ℝ} (hx : 1 ≤ |x|) :
    |P.eval x| ≤ |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    exact chebyshev_extrap_unit_ge_one hdeg hbnd hx
  · rw [abs_of_neg hx0] at hx
    let Q : Polynomial ℝ := P.comp (Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 0)
    have hQeval : ∀ u : ℝ, Q.eval u = P.eval (-u) := by
      intro u; simp [Q]
    have hQdeg : Q.natDegree ≤ m := le_trans (natDegree_comp_affine_le P (-1) 0) hdeg
    have hQbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ 1 := by
      intro u hu
      rw [hQeval]
      exact hbnd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := chebyshev_extrap_unit_ge_one hQdeg hQbnd hx
    rw [hQeval, neg_neg, abs_eval_T_neg] at h1
    exact h1

/-- Proof of `ChebyshevExtrapHyp` from Lean's three standard axioms. -/
theorem chebyshevExtrap_proved : ChebyshevExtrapHyp := by
  intro m p hdeg a b M hab hbnd t ht
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg (p.eval a)) (hbnd a ⟨le_refl a, le_of_lt hab⟩)
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hp0 : p = 0 := poly_eq_zero_of_eval_zero_on_Icc hab (fun u hu =>
      abs_nonpos_iff.mp (hbnd u hu))
    simp [hp0]
  · let c : ℝ := (b - a) / 2
    let d : ℝ := (a + b) / 2
    let q : Polynomial ℝ := Polynomial.C M⁻¹ * p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)
    have hq_deg : q.natDegree ≤ m :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (natDegree_comp_affine_le p c d) hdeg)
    have hq_eval : ∀ u : ℝ, q.eval u = M⁻¹ * p.eval (c * u + d) := by
      intro u; simp [q]
    have hq_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
      intro u hu
      rw [hq_eval, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      have hmem : c * u + d ∈ Set.Icc a b := by
        dsimp [c, d]; constructor <;> nlinarith [hu.1, hu.2]
      calc M⁻¹ * |p.eval (c * u + d)| ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hbnd _ hmem) (le_of_lt (inv_pos.mpr hM_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hM_pos)
    let u : ℝ := (2 * t - (a + b)) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hcu : c * u + d = t := by
      dsimp [c, d, u]
      field_simp [ne_of_gt hba]
      ring
    have hu_abs : 1 ≤ |u| := by
      by_cases hta : t ≤ a
      · have hu_le : u ≤ -1 := by
          dsimp [u]
          rw [div_le_iff₀ hba]
          linarith
        exact le_trans (by linarith) (neg_le_abs u)
      · push Not at hta
        have hbt : b ≤ t := by
          by_contra hlt
          push Not at hlt
          exact ht ⟨hta, hlt⟩
        have hu_ge : 1 ≤ u := by
          dsimp [u]
          rw [le_div_iff₀ hba]
          linarith
        exact le_trans hu_ge (le_abs_self u)
    have hunit := chebyshev_extrap_unit hq_deg hq_bnd hu_abs
    rw [hq_eval, hcu, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)] at hunit
    have hmul := mul_le_mul_of_nonneg_right hunit (le_of_lt hM_pos)
    calc |p.eval t| = M⁻¹ * |p.eval t| * M := by field_simp [ne_of_gt hM_pos]
      _ ≤ |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval u| * M := hmul

/-! ### Section 3: Real Trigonometric Polynomials & Master Inequality (van der Corput–Schaake) -/

/-- A real trigonometric polynomial of degree `≤ m`:
    `∑_{k=0}^m (a k * cos(k θ) + b k * sin(k θ))`. -/
private structure TrigPoly (m : ℕ) where
  a : Fin (m + 1) → ℝ
  b : Fin (m + 1) → ℝ

namespace TrigPoly

noncomputable section

private def eval {m : ℕ} (T : TrigPoly m) (θ : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), (T.a k * Real.cos ((k.val : ℝ) * θ) + T.b k * Real.sin ((k.val : ℝ) * θ))

private def deriv {m : ℕ} (T : TrigPoly m) : TrigPoly m where
  a k := (k.val : ℝ) * T.b k
  b k := -((k.val : ℝ) * T.a k)

private lemma hasDerivAt_eval {m : ℕ} (T : TrigPoly m) (θ : ℝ) :
    HasDerivAt T.eval (T.deriv.eval θ) θ := by
  have hterm : ∀ k : Fin (m + 1),
      HasDerivAt
        (fun x => T.a k * Real.cos ((k.val : ℝ) * x) + T.b k * Real.sin ((k.val : ℝ) * x))
        (T.deriv.a k * Real.cos ((k.val : ℝ) * θ) + T.deriv.b k * Real.sin ((k.val : ℝ) * θ)) θ := by
    intro k
    have hmul : HasDerivAt (fun x : ℝ => (k.val : ℝ) * x) (k.val : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k.val : ℝ)
    have hcos : HasDerivAt (fun x => T.a k * Real.cos ((k.val : ℝ) * x))
        (T.a k * (-Real.sin ((k.val : ℝ) * θ) * (k.val : ℝ))) θ :=
      ((Real.hasDerivAt_cos ((k.val : ℝ) * θ)).comp θ hmul).const_mul (T.a k)
    have hsin : HasDerivAt (fun x => T.b k * Real.sin ((k.val : ℝ) * x))
        (T.b k * (Real.cos ((k.val : ℝ) * θ) * (k.val : ℝ))) θ :=
      ((Real.hasDerivAt_sin ((k.val : ℝ) * θ)).comp θ hmul).const_mul (T.b k)
    convert hcos.add hsin using 1
    dsimp [deriv]
    ring
  exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m + 1)))) (fun k _ => hterm k)

private lemma continuous_eval {m : ℕ} (T : TrigPoly m) : Continuous T.eval :=
  continuous_iff_continuousAt.mpr (fun θ => (T.hasDerivAt_eval θ).continuousAt)

private def zero (m : ℕ) : TrigPoly m := ⟨fun _ => 0, fun _ => 0⟩

private def neg {m : ℕ} (T : TrigPoly m) : TrigPoly m := ⟨fun k => -T.a k, fun k => -T.b k⟩

private def smul {m : ℕ} (c : ℝ) (T : TrigPoly m) : TrigPoly m :=
  ⟨fun k => c * T.a k, fun k => c * T.b k⟩

private def add {m : ℕ} (T S : TrigPoly m) : TrigPoly m :=
  ⟨fun k => T.a k + S.a k, fun k => T.b k + S.b k⟩

private def sub {m : ℕ} (T S : TrigPoly m) : TrigPoly m :=
  ⟨fun k => T.a k - S.a k, fun k => T.b k - S.b k⟩

private def shift {m : ℕ} (T : TrigPoly m) (θ₀ : ℝ) : TrigPoly m where
  a k := T.a k * Real.cos ((k.val : ℝ) * θ₀) + T.b k * Real.sin ((k.val : ℝ) * θ₀)
  b k := -T.a k * Real.sin ((k.val : ℝ) * θ₀) + T.b k * Real.cos ((k.val : ℝ) * θ₀)

private def sinPhase (m : ℕ) (φ : ℝ) : TrigPoly m where
  a k := if k.val = m then Real.sin φ else 0
  b k := if k.val = m then Real.cos φ else 0

private def cosTerm {m : ℕ} (k : ℕ) (_hk : k ≤ m) : TrigPoly m where
  a j := if j.val = k then 1 else 0
  b _ := 0

private def sinTerm {m : ℕ} (k : ℕ) (_hk : k ≤ m) : TrigPoly m where
  a _ := 0
  b j := if j.val = k then 1 else 0

private def castLE {d m : ℕ} (_h : d ≤ m) (T : TrigPoly d) : TrigPoly m where
  a k := if hk : k.val ≤ d then T.a ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0
  b k := if hk : k.val ≤ d then T.b ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0

private def finsum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → TrigPoly m) : TrigPoly m where
  a k := ∑ i ∈ s, (f i).a k
  b k := ∑ i ∈ s, (f i).b k

private lemma eval_zero (m : ℕ) (θ : ℝ) : (zero m).eval θ = 0 := by simp [eval, zero]

private lemma eval_neg {m : ℕ} (T : TrigPoly m) (θ : ℝ) : T.neg.eval θ = -T.eval θ := by
  simp only [eval, neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma eval_smul {m : ℕ} (c : ℝ) (T : TrigPoly m) (θ : ℝ) :
    (T.smul c).eval θ = c * T.eval θ := by
  simp only [eval, smul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma eval_add {m : ℕ} (T S : TrigPoly m) (θ : ℝ) :
    (T.add S).eval θ = T.eval θ + S.eval θ := by
  simp only [eval, add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma eval_sub {m : ℕ} (T S : TrigPoly m) (θ : ℝ) :
    (T.sub S).eval θ = T.eval θ - S.eval θ := by
  simp only [eval, sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma eval_shift {m : ℕ} (T : TrigPoly m) (θ₀ θ : ℝ) :
    (T.shift θ₀).eval θ = T.eval (θ + θ₀) := by
  simp only [eval, shift]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h1 : (k.val : ℝ) * (θ + θ₀) = (k.val : ℝ) * θ + (k.val : ℝ) * θ₀ := by ring
  rw [h1, Real.cos_add, Real.sin_add]
  ring

private lemma eval_deriv_shift {m : ℕ} (T : TrigPoly m) (θ₀ θ : ℝ) :
    (T.shift θ₀).deriv.eval θ = T.deriv.eval (θ + θ₀) := by
  have h1 : HasDerivAt (T.shift θ₀).eval ((T.shift θ₀).deriv.eval θ) θ :=
    (T.shift θ₀).hasDerivAt_eval θ
  have h2 : HasDerivAt (fun x => T.eval (x + θ₀)) (T.deriv.eval (θ + θ₀)) θ := by
    have hcomp := (T.hasDerivAt_eval (θ + θ₀)).comp θ ((hasDerivAt_id' θ).add_const θ₀)
    simpa only [Function.comp_def, mul_one] using hcomp
  have hfun : (T.shift θ₀).eval = fun x => T.eval (x + θ₀) := funext (eval_shift T θ₀)
  rw [hfun] at h1
  exact h1.unique h2

private lemma eval_deriv_neg {m : ℕ} (T : TrigPoly m) (θ : ℝ) :
    T.neg.deriv.eval θ = -T.deriv.eval θ := by
  have h1 := T.neg.hasDerivAt_eval θ
  have h2 := (T.hasDerivAt_eval θ).neg
  have hfun : T.neg.eval = fun x => -T.eval x := funext (eval_neg T)
  rw [hfun] at h1
  exact h1.unique h2

private lemma eval_deriv_smul {m : ℕ} (c : ℝ) (T : TrigPoly m) (θ : ℝ) :
    (T.smul c).deriv.eval θ = c * T.deriv.eval θ := by
  have h1 := (T.smul c).hasDerivAt_eval θ
  have h2 := (T.hasDerivAt_eval θ).const_mul c
  have hfun : (T.smul c).eval = fun x => c * T.eval x := funext (eval_smul c T)
  rw [hfun] at h1
  exact h1.unique h2

private lemma eval_deriv_sub {m : ℕ} (T S : TrigPoly m) (θ : ℝ) :
    (T.sub S).deriv.eval θ = T.deriv.eval θ - S.deriv.eval θ := by
  have h1 := (T.sub S).hasDerivAt_eval θ
  have h2 := (T.hasDerivAt_eval θ).sub (S.hasDerivAt_eval θ)
  have hfun : (T.sub S).eval = fun x => T.eval x - S.eval x := funext (eval_sub T S)
  rw [hfun] at h1
  exact h1.unique h2

private lemma eval_sinPhase (m : ℕ) (φ θ : ℝ) :
    (sinPhase m φ).eval θ = Real.sin ((m : ℝ) * θ + φ) := by
  simp only [eval, sinPhase]
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
  · simp only [↓reduceIte]
    rw [Real.sin_add]
    ring
  · intro k _ hk
    have hne : k.val ≠ m := fun h => hk (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eval_deriv_sinPhase (m : ℕ) (φ θ : ℝ) :
    (sinPhase m φ).deriv.eval θ = (m : ℝ) * Real.cos ((m : ℝ) * θ + φ) := by
  have h1 := (sinPhase m φ).hasDerivAt_eval θ
  have hmul : HasDerivAt (fun x : ℝ => (m : ℝ) * x + φ) (m : ℝ) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (m : ℝ)).add_const φ
  have h2 : HasDerivAt (fun x => Real.sin ((m : ℝ) * x + φ))
      (Real.cos ((m : ℝ) * θ + φ) * (m : ℝ)) θ := by
    have hcomp := (Real.hasDerivAt_sin ((m : ℝ) * θ + φ)).comp θ hmul
    simpa only [Function.comp_def] using hcomp
  have hfun : (sinPhase m φ).eval = fun x => Real.sin ((m : ℝ) * x + φ) :=
    funext (eval_sinPhase m φ)
  rw [hfun] at h1
  linarith [h1.unique h2]

private lemma eval_cosTerm {m k : ℕ} (hk : k ≤ m) (θ : ℝ) :
    (cosTerm k hk : TrigPoly m).eval θ = Real.cos ((k : ℝ) * θ) := by
  simp only [eval, cosTerm]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp
  · intro j _ hj
    have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eval_sinTerm {m k : ℕ} (hk : k ≤ m) (θ : ℝ) :
    (sinTerm k hk : TrigPoly m).eval θ = Real.sin ((k : ℝ) * θ) := by
  simp only [eval, sinTerm]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
  · simp
  · intro j _ hj
    have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eval_castLE {d m : ℕ} (h : d ≤ m) (T : TrigPoly d) (θ : ℝ) :
    (T.castLE h).eval θ = T.eval θ := by
  simp only [eval, castLE]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m + 1) => k.val ≤ d)]
  have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k.val ≤ d),
      ((if hk : k.val ≤ d then T.a ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0) * Real.cos ((k.val : ℝ) * θ) +
       (if hk : k.val ≤ d then T.b ⟨k.val, Nat.lt_succ_of_le hk⟩ else 0) * Real.sin ((k.val : ℝ) * θ)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hnot : ¬ k.val ≤ d := (Finset.mem_filter.mp hk).2
    simp [hnot]
  rw [hrest, add_zero]
  symm
  refine Finset.sum_bij (fun k _ => Fin.castLE (Nat.add_le_add_right h 1) k) ?_ ?_ ?_ ?_
  · intro k _; simp [Nat.le_of_lt_succ k.isLt]
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congr_arg Fin.val heq)
  · intro k hk
    have hkd : k.val ≤ d := (Finset.mem_filter.mp hk).2
    exact ⟨⟨k.val, Nat.lt_succ_of_le hkd⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro k _; simp [Nat.le_of_lt_succ k.isLt]

private lemma eval_finsum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → TrigPoly m) (θ : ℝ) :
    (finsum s f).eval θ = ∑ i ∈ s, (f i).eval θ := by
  simp only [eval, finsum]
  calc ∑ k : Fin (m + 1),
          ((∑ i ∈ s, (f i).a k) * Real.cos ((k.val : ℝ) * θ) +
           (∑ i ∈ s, (f i).b k) * Real.sin ((k.val : ℝ) * θ))
      = ∑ k : Fin (m + 1), ∑ i ∈ s,
          ((f i).a k * Real.cos ((k.val : ℝ) * θ) + (f i).b k * Real.sin ((k.val : ℝ) * θ)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ k : Fin (m + 1),
          ((f i).a k * Real.cos ((k.val : ℝ) * θ) + (f i).b k * Real.sin ((k.val : ℝ) * θ)) :=
        Finset.sum_comm

private def mulCos {d : ℕ} (T : TrigPoly d) : TrigPoly (d + 1) :=
  finsum Finset.univ (fun k : Fin (d + 1) =>
    let tc : TrigPoly (d + 1) :=
      if hk : k.val = 0 then
        (cosTerm 1 (by omega)).smul (T.a k)
      else
        ((cosTerm (k.val + 1) (by omega)).add (cosTerm (k.val - 1) (by omega))).smul (T.a k / 2)
    let ts : TrigPoly (d + 1) :=
      if hk : k.val = 0 then
        zero (d + 1)
      else
        ((sinTerm (k.val + 1) (by omega)).add (sinTerm (k.val - 1) (by omega))).smul (T.b k / 2)
    tc.add ts)

private lemma eval_mulCos {d : ℕ} (T : TrigPoly d) (θ : ℝ) :
    T.mulCos.eval θ = Real.cos θ * T.eval θ := by
  rw [mulCos, eval_finsum]
  rw [eval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k.val = 0
  · simp [hk, eval_add, eval_smul, eval_cosTerm, eval_zero]
    ring
  · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk
    simp only [hk, ↓reduceDIte, eval_add, eval_smul, eval_cosTerm, eval_sinTerm]
    have hadd : (((k.val + 1 : ℕ) : ℝ) * θ) = (k.val : ℝ) * θ + θ := by push_cast; ring
    have hsub : (((k.val - 1 : ℕ) : ℝ) * θ) = (k.val : ℝ) * θ - θ := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring

private def cosPow : (n : ℕ) → TrigPoly n
  | 0 => cosTerm 0 (le_refl 0)
  | n + 1 => (cosPow n).mulCos

private lemma eval_cosPow (n : ℕ) (θ : ℝ) : (cosPow n).eval θ = (Real.cos θ) ^ n := by
  induction n with
  | zero => simp [cosPow, eval_cosTerm]
  | succ n ih =>
    simp only [cosPow, eval_mulCos, ih, pow_succ']

/-- Embed any real polynomial `p` of degree `≤ m` as the even trigonometric polynomial
    `θ ↦ p.eval (cos θ)`. -/
private def ofPolyCos (m : ℕ) (p : Polynomial ℝ) : TrigPoly m :=
  finsum (Finset.range (m + 1)) (fun i =>
    if hi : i ≤ m then
      ((cosPow i).castLE hi).smul (p.coeff i)
    else
      zero m)

private lemma eval_ofPolyCos {m : ℕ} {p : Polynomial ℝ} (hdeg : p.natDegree ≤ m) (θ : ℝ) :
    (ofPolyCos m p).eval θ = p.eval (Real.cos θ) := by
  rw [ofPolyCos, eval_finsum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [him, eval_smul, eval_castLE, eval_cosPow]

/-! #### Complex Polynomial Lift & Root Bound -/

private noncomputable def toComplexPoly {m : ℕ} (T : TrigPoly m) : Polynomial ℂ :=
  ∑ k : Fin (m + 1),
    (Polynomial.C ((T.a k : ℂ) / 2) * (Polynomial.X ^ (m + k.val) + Polynomial.X ^ (m - k.val)) +
     Polynomial.C (-(T.b k : ℂ) * Complex.I / 2) *
       (Polynomial.X ^ (m + k.val) - Polynomial.X ^ (m - k.val)))

private lemma natDegree_toComplexPoly_le {m : ℕ} (T : TrigPoly m) :
    T.toComplexPoly.natDegree ≤ 2 * m := by
  unfold toComplexPoly
  let term : Fin (m + 1) → Polynomial ℂ := fun k =>
    Polynomial.C ((T.a k : ℂ) / 2) * (Polynomial.X ^ (m + k.val) + Polynomial.X ^ (m - k.val)) +
    Polynomial.C (-(T.b k : ℂ) * Complex.I / 2) *
      (Polynomial.X ^ (m + k.val) - Polynomial.X ^ (m - k.val))
  have hterm : ∀ k : Fin (m + 1), (term k).natDegree ≤ 2 * m := by
    intro k
    have hkm : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    have h1 : (Polynomial.X ^ (m + k.val) + Polynomial.X ^ (m - k.val) : Polynomial ℂ).natDegree ≤ 2 * m := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
    have h2 : (Polynomial.X ^ (m + k.val) - Polynomial.X ^ (m - k.val) : Polynomial ℂ).natDegree ≤ 2 * m := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
      · exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) h1
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) h2
  suffices hsum : ∀ s : Finset (Fin (m + 1)), (∑ k ∈ s, term k).natDegree ≤ 2 * m from hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hterm a) ih)

private lemma eval_toComplexPoly_exp {m : ℕ} (T : TrigPoly m) (θ : ℝ) :
    T.toComplexPoly.eval (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (T.eval θ : ℂ) := by
  unfold toComplexPoly eval
  rw [Polynomial.eval_finsetSum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hkm : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hplus : ((m + k.val : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
      Complex.I * (m : ℂ) * (θ : ℂ) + ((k.val : ℂ) * (θ : ℂ)) * Complex.I := by
    push_cast; ring
  have hminus : ((m - k.val : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
      Complex.I * (m : ℂ) * (θ : ℂ) + (-((k.val : ℂ) * (θ : ℂ))) * Complex.I := by
    rw [Nat.cast_sub hkm]; ring
  rw [hplus, hminus, Complex.exp_add, Complex.exp_add, Complex.cos, Complex.sin]
  ring

private lemma exp_I_injOn_Ioo {L : ℝ} :
    Set.InjOn (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) (Set.Ioo L (L + 2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨n, hn⟩
  have hdiff : Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) = Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    linear_combination hn
  have hreal : ((θ₁ - θ₂ : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero hdiff
  have hθ : θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hreal
  have hlt1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [h₁.1, h₂.2]
  have hlt2 : θ₁ - θ₂ < 2 * Real.pi := by linarith [h₁.2, h₂.1]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn1 : (-1 : ℝ) < (n : ℝ) := by nlinarith
  have hn2 : (n : ℝ) < (1 : ℝ) := by nlinarith
  have hn_int1 : (-1 : ℤ) < n := Int.cast_lt.mp (by simpa using hn1)
  have hn_int2 : n < (1 : ℤ) := Int.cast_lt.mp (by simpa using hn2)
  have hn0 : n = 0 := by omega
  subst hn0
  simp at hθ
  linarith

private lemma root_card_le {m : ℕ} (T : TrigPoly m) {θ_nz : ℝ} (hnz : T.eval θ_nz ≠ 0)
    (L : ℝ) (S : Finset ℝ)
    (hS_mem : ∀ θ ∈ S, θ ∈ Set.Ioo L (L + 2 * Real.pi))
    (hS_zero : ∀ θ ∈ S, T.eval θ = 0) :
    S.card ≤ 2 * m := by
  let R := T.toComplexPoly
  have hR_ne : R ≠ 0 := by
    intro h0
    have hev := T.eval_toComplexPoly_exp θ_nz
    rw [show T.toComplexPoly = R from rfl, h0, Polynomial.eval_zero] at hev
    have hmul0 := hev.symm
    rcases mul_eq_zero.mp hmul0 with hexp | htz
    · exact Complex.exp_ne_zero _ hexp
    · exact hnz (Complex.ofReal_eq_zero.mp htz)
  let f : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (θ : ℂ))
  have hinj : Set.InjOn f S :=
    exp_I_injOn_Ioo.mono (fun θ hθ => hS_mem θ hθ)
  have hsub : S.image f ⊆ R.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨θ, hθ, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
    change T.toComplexPoly.eval (Complex.exp (Complex.I * (θ : ℂ))) = 0
    rw [T.eval_toComplexPoly_exp, hS_zero θ hθ]
    simp
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ 2 * m := T.natDegree_toComplexPoly_le

/-! #### Master Sharpened Bernstein Inequality (van der Corput–Schaake / Szegő) -/

private lemma exists_root_Ioo_of_opposite_sign {f : ℝ → ℝ} (hf : Continuous f)
    {u v : ℝ} (huv : u < v) (hsign : (f u < 0 ∧ 0 < f v) ∨ (0 < f u ∧ f v < 0)) :
    ∃ r ∈ Set.Ioo u v, f r = 0 := by
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f u) (f v) := ⟨hu, hv⟩
    exact intermediate_value_Ioo (le_of_lt huv) hf.continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f v) (f u) := ⟨hv, hu⟩
    exact intermediate_value_Ioo' (le_of_lt huv) hf.continuousOn hmem

/-- **Master Trigonometric Inequality (van der Corput–Schaake / Szegő):**
    For any real trigonometric polynomial `T` of degree `≤ m` (`m ≥ 1`) with `|T(θ)| ≤ 1`
    for all `θ ∈ ℝ`, `(T'(θ₀))^2 + m^2 * (T(θ₀))^2 ≤ m^2` for every `θ₀ ∈ ℝ`. -/
private theorem szego_ineq {m : ℕ} (hm : 1 ≤ m) (T : TrigPoly m)
    (hbnd : ∀ θ : ℝ, |T.eval θ| ≤ 1) (θ₀ : ℝ) :
    (T.deriv.eval θ₀) ^ 2 + (m : ℝ) ^ 2 * (T.eval θ₀) ^ 2 ≤ (m : ℝ) ^ 2 := by
  by_contra hgt
  push Not at hgt
  -- Shift to θ₀ = 0
  let U0 : TrigPoly m := T.shift θ₀
  have hU0_bnd : ∀ θ : ℝ, |U0.eval θ| ≤ 1 := fun θ => by
    rw [eval_shift]; exact hbnd (θ + θ₀)
  have hU0_gt : (m : ℝ) ^ 2 < (U0.deriv.eval 0) ^ 2 + (m : ℝ) ^ 2 * (U0.eval 0) ^ 2 := by
    rw [eval_deriv_shift, eval_shift, zero_add]; exact hgt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hU0_deriv_ne : U0.deriv.eval 0 ≠ 0 := by
    intro h0
    rw [h0] at hU0_gt
    have h1 : (U0.eval 0) ^ 2 ≤ 1 := by
      have habs := hU0_bnd 0
      nlinarith [abs_le.mp habs]
    nlinarith
  -- Ensure U'(0) > 0 by possibly negating U0
  obtain ⟨U, hU_bnd, hU_gt, hU_deriv_pos⟩ :
      ∃ U : TrigPoly m,
        (∀ θ : ℝ, |U.eval θ| ≤ 1) ∧
        (m : ℝ) ^ 2 < (U.deriv.eval 0) ^ 2 + (m : ℝ) ^ 2 * (U.eval 0) ^ 2 ∧
        0 < U.deriv.eval 0 := by
    rcases lt_or_gt_of_ne hU0_deriv_ne with hneg | hpos
    · refine ⟨U0.neg, fun θ => by rw [eval_neg, abs_neg]; exact hU0_bnd θ, ?_, ?_⟩
      · rw [eval_deriv_neg, eval_neg, neg_sq, neg_sq]; exact hU0_gt
      · rw [eval_deriv_neg]; linarith only [hneg]
    · exact ⟨U0, hU0_bnd, hU0_gt, hpos⟩
  -- Shrink U by c ∈ (0, 1) keeping c^2 * D > m^2
  set D : ℝ := (U.deriv.eval 0) ^ 2 + (m : ℝ) ^ 2 * (U.eval 0) ^ 2
  have hD_pos : 0 < D := lt_trans (by positivity) hU_gt
  set r : ℝ := (m : ℝ) ^ 2 / D
  have hr_pos : 0 < r := div_pos (by positivity) hD_pos
  have hr_lt : r < 1 := (div_lt_one hD_pos).mpr hU_gt
  set c : ℝ := (1 + r) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < 1 := by dsimp only [c]; linarith
  have hc_sq_D : (m : ℝ) ^ 2 < c ^ 2 * D := by
    have hcr : r < c ^ 2 := by
      have hdiff : c ^ 2 - r = ((1 - r) / 2) ^ 2 := by dsimp [c]; ring
      have hpos_sq : 0 < ((1 - r) / 2) ^ 2 := by positivity
      linarith
    have hmul := mul_lt_mul_of_pos_right hcr hD_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hD_pos)] at hmul
  let G : TrigPoly m := U.smul c
  have hG_bnd : ∀ θ : ℝ, |G.eval θ| ≤ c := by
    intro θ
    rw [eval_smul, abs_mul, abs_of_pos hc_pos]
    calc c * |U.eval θ| ≤ c * 1 := mul_le_mul_of_nonneg_left (hU_bnd θ) (le_of_lt hc_pos)
      _ = c := mul_one c
  have hG0_abs_lt : |G.eval 0| < 1 := lt_of_le_of_lt (hG_bnd 0) hc_lt
  have hG_deriv_pos : 0 < G.deriv.eval 0 := by
    rw [eval_deriv_smul]; exact mul_pos hc_pos hU_deriv_pos
  have hG_gt : (m : ℝ) ^ 2 < (G.deriv.eval 0) ^ 2 + (m : ℝ) ^ 2 * (G.eval 0) ^ 2 := by
    rw [eval_deriv_smul, eval_smul]
    calc (m : ℝ) ^ 2 < c ^ 2 * D := hc_sq_D
      _ = (c * U.deriv.eval 0) ^ 2 + (m : ℝ) ^ 2 * (c * U.eval 0) ^ 2 := by dsimp [D]; ring
  -- Phase shift φ = arcsin (G 0) ∈ (-π/2, π/2)
  set φ : ℝ := Real.arcsin (G.eval 0)
  have hG0_le : -1 < G.eval 0 ∧ G.eval 0 < 1 := abs_lt.mp hG0_abs_lt
  have hsin_φ : Real.sin φ = G.eval 0 :=
    Real.sin_arcsin (le_of_lt hG0_le.1) (le_of_lt hG0_le.2)
  have hφ_gt : -(Real.pi / 2) < φ := by
    rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (le_refl (-1)) hG0_le.1 (le_of_lt hG0_le.2)
  have hφ_lt : φ < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (le_of_lt hG0_le.1) hG0_le.2 (le_refl 1)
  have hcos_φ_nonneg : 0 ≤ Real.cos φ := Real.cos_arcsin_nonneg (G.eval 0)
  have hcos_φ_sq : (Real.cos φ) ^ 2 = 1 - (G.eval 0) ^ 2 := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hG0_le.1, hG0_le.2])]
  -- Compare H(θ) = sin(m θ + φ) - G(θ)
  let H : TrigPoly m := (sinPhase m φ).sub G
  have hH_zero : H.eval 0 = 0 := by
    simp [H, eval_sub, eval_sinPhase, hsin_φ]
  have hH_deriv_neg : H.deriv.eval 0 < 0 := by
    rw [show H = (sinPhase m φ).sub G from rfl, eval_deriv_sub, eval_deriv_sinPhase,
      mul_zero, zero_add]
    have hsq : ((m : ℝ) * Real.cos φ) ^ 2 < (G.deriv.eval 0) ^ 2 := by
      calc ((m : ℝ) * Real.cos φ) ^ 2 = (m : ℝ) ^ 2 * (Real.cos φ) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 * (1 - (G.eval 0) ^ 2) := by rw [hcos_φ_sq]
        _ = (m : ℝ) ^ 2 - (m : ℝ) ^ 2 * (G.eval 0) ^ 2 := by ring
        _ < (G.deriv.eval 0) ^ 2 := by linarith
    have hlt : (m : ℝ) * Real.cos φ < G.deriv.eval 0 := by
      nlinarith [mul_nonneg (le_of_lt hm_pos) hcos_φ_nonneg, hG_deriv_pos]
    linarith
  -- Extremal grid β j = (j π - π/2 - φ) / m for j = 0, ..., 2m
  let β : ℕ → ℝ := fun j => ((j : ℝ) * Real.pi - Real.pi / 2 - φ) / (m : ℝ)
  have hβ0_neg : β 0 < 0 := by
    dsimp [β]
    exact div_neg_of_neg_of_pos (by linarith) hm_pos
  have hβ1_pos : 0 < β 1 := by
    dsimp [β]
    exact div_pos (by linarith) hm_pos
  have hβ_period : β (2 * m) = β 0 + 2 * Real.pi := by
    dsimp [β]
    push_cast
    field_simp [ne_of_gt hm_pos]
    ring
  have hβ_mono : StrictMono β := by
    intro i j hij
    dsimp [β]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right (by nlinarith) hm_pos
  have hsin_β : ∀ j : ℕ, Real.sin ((m : ℝ) * β j + φ) = -((-1 : ℝ) ^ j) := by
    intro j
    have harg : (m : ℝ) * β j + φ = (j : ℝ) * Real.pi - Real.pi / 2 := by
      dsimp [β]
      field_simp [ne_of_gt hm_pos]
      ring
    rw [harg, Real.sin_sub_pi_div_two, Real.cos_nat_mul_pi]
  have hH_β_even : ∀ j : ℕ, Even j → H.eval (β j) < 0 := by
    intro j hj
    rw [show H = (sinPhase m φ).sub G from rfl, eval_sub, eval_sinPhase, hsin_β,
      hj.neg_one_pow]
    have hGb := (abs_le.mp (hG_bnd (β j))).1
    linarith
  have hH_β_odd : ∀ j : ℕ, Odd j → 0 < H.eval (β j) := by
    intro j hj
    rw [show H = (sinPhase m φ).sub G from rfl, eval_sub, eval_sinPhase, hsin_β,
      hj.neg_one_pow]
    have hGb := (abs_le.mp (hG_bnd (β j))).2
    linarith
  -- Extract δ > 0 near 0 with H(-δ) > 0 and H(δ) < 0
  have hslope := (H.hasDerivAt_eval 0).tendsto_slope_zero
  have hev_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) ({0}ᶜ),
      t⁻¹ • (H.eval (0 + t) - H.eval 0) < 0 :=
    hslope.eventually (Iio_mem_nhds hH_deriv_neg)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_neg
  rcases hev_neg with ⟨ε, hε_pos, hε⟩
  set δ : ℝ := min (ε / 2) (min ((-β 0) / 2) (β 1 / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith only [hε_pos]) (lt_min (by linarith only [hβ0_neg]) (by linarith only [hβ1_pos]))
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hε_pos])
  have hβ0_lt_negδ : β 0 < -δ := by
    have h1 : δ ≤ (-β 0) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h1, hβ0_neg]
  have hδ_lt_β1 : δ < β 1 := by
    have h1 : δ ≤ β 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith only [h1, hβ1_pos]
  have hH_pos_δ : H.eval δ < 0 := by
    have hmem : δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_ε
    have hne : δ ∈ ({0}ᶜ : Set ℝ) := ne_of_gt hδ_pos
    have h1 : δ⁻¹ • (H.eval (0 + δ) - H.eval 0) < 0 := hε ⟨hmem, hne⟩
    simp only [zero_add, hH_zero, sub_zero, smul_eq_mul] at h1
    have hinv : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    nlinarith only [h1, hinv]
  have hH_neg_δ : 0 < H.eval (-δ) := by
    have hmem : -δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_ε
    have hne : -δ ∈ ({0}ᶜ : Set ℝ) := neg_ne_zero.mpr (ne_of_gt hδ_pos)
    have h1 : (-δ)⁻¹ • (H.eval (0 + -δ) - H.eval 0) < 0 := hε ⟨hmem, hne⟩
    simp only [zero_add, hH_zero, sub_zero, smul_eq_mul] at h1
    have hinv : (-δ)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hδ_pos)
    nlinarith only [h1, hinv]
  -- Construct 3 roots in (β 0, β 1)
  obtain ⟨r_neg, hr_neg_mem, hr_neg_zero⟩ :=
    exists_root_Ioo_of_opposite_sign H.continuous_eval hβ0_lt_negδ
      (Or.inl ⟨hH_β_even 0 ⟨0, rfl⟩, hH_neg_δ⟩)
  obtain ⟨r_pos, hr_pos_mem, hr_pos_zero⟩ :=
    exists_root_Ioo_of_opposite_sign H.continuous_eval hδ_lt_β1
      (Or.inl ⟨hH_pos_δ, hH_β_odd 1 odd_one⟩)
  -- Construct 2m - 1 roots, one in each (β (k + 1), β (k + 2)) for k = 0, ..., 2m - 2
  have hex_tail : ∀ k : Fin (2 * m - 1),
      ∃ r ∈ Set.Ioo (β (k.val + 1)) (β (k.val + 2)), H.eval r = 0 := by
    intro k
    refine exists_root_Ioo_of_opposite_sign H.continuous_eval
      (hβ_mono (Nat.lt_succ_self (k.val + 1))) ?_
    rcases Nat.even_or_odd (k.val + 1) with hev | hodd
    · exact Or.inl ⟨hH_β_even _ hev, hH_β_odd _ (hev.add_one)⟩
    · exact Or.inr ⟨hH_β_odd _ hodd, hH_β_even _ (hodd.add_one)⟩
  let r_tail : Fin (2 * m - 1) → ℝ := fun k => (hex_tail k).choose
  have hr_tail_mem : ∀ k : Fin (2 * m - 1),
      r_tail k ∈ Set.Ioo (β (k.val + 1)) (β (k.val + 2)) :=
    fun k => (hex_tail k).choose_spec.1
  have hr_tail_zero : ∀ k : Fin (2 * m - 1), H.eval (r_tail k) = 0 :=
    fun k => (hex_tail k).choose_spec.2
  -- Assemble all 2m + 2 roots in strictly increasing order
  let ρ : Fin (2 * m + 2) → ℝ := fun ⟨i, hi⟩ =>
    match i with
    | 0 => r_neg
    | 1 => 0
    | 2 => r_pos
    | k + 3 => r_tail ⟨k, by omega⟩
  have hρ_strictMono : StrictMono ρ := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i < j := hij
    match i, j with
    | 0, 1 => dsimp only [ρ]; linarith only [hr_neg_mem.2, hδ_pos]
    | 0, 2 => dsimp only [ρ]; linarith only [hr_neg_mem.2, hr_pos_mem.1, hδ_pos]
    | 0, j' + 3 =>
      dsimp only [ρ]
      have h2 : β 1 ≤ β (j' + 1) := hβ_mono.monotone (by omega)
      have h3 := (hr_tail_mem ⟨j', by omega⟩).1
      linarith only [hr_neg_mem.2, hδ_pos, hδ_lt_β1, h2, h3]
    | 1, 2 => dsimp only [ρ]; linarith only [hr_pos_mem.1, hδ_pos]
    | 1, j' + 3 =>
      dsimp only [ρ]
      have h2 : β 1 ≤ β (j' + 1) := hβ_mono.monotone (by omega)
      have h3 := (hr_tail_mem ⟨j', by omega⟩).1
      linarith only [hβ1_pos, h2, h3]
    | 2, j' + 3 =>
      dsimp only [ρ]
      have h2 : β 1 ≤ β (j' + 1) := hβ_mono.monotone (by omega)
      have h3 := (hr_tail_mem ⟨j', by omega⟩).1
      linarith only [hr_pos_mem.2, h2, h3]
    | i' + 3, j' + 3 =>
      dsimp only [ρ]
      have h1 := (hr_tail_mem ⟨i', by omega⟩).2
      have h2 : β (i' + 2) ≤ β (j' + 1) := hβ_mono.monotone (by omega)
      have h3 := (hr_tail_mem ⟨j', by omega⟩).1
      linarith only [h1, h2, h3]
    | _, 0 | _ + 1, 1 | _ + 2, 2 => omega
  have hρ_mem : ∀ i : Fin (2 * m + 2), ρ i ∈ Set.Ioo (β 0) (β 0 + 2 * Real.pi) := by
    rintro ⟨i, hi⟩
    rw [← hβ_period]
    match i with
    | 0 =>
      dsimp only [ρ]
      exact ⟨hr_neg_mem.1,
        lt_trans (lt_trans hr_neg_mem.2 (by linarith only [hδ_pos, hδ_lt_β1])) (hβ_mono (by omega))⟩
    | 1 =>
      dsimp only [ρ]
      exact ⟨hβ0_neg, lt_trans hβ1_pos (hβ_mono (by omega))⟩
    | 2 =>
      dsimp only [ρ]
      exact ⟨lt_trans hβ0_neg (lt_trans hδ_pos hr_pos_mem.1),
        lt_trans hr_pos_mem.2 (hβ_mono (by omega))⟩
    | k + 3 =>
      dsimp only [ρ]
      have hm1 := hr_tail_mem ⟨k, by omega⟩
      exact ⟨lt_trans (hβ_mono (by omega)) hm1.1,
        lt_of_lt_of_le hm1.2 (hβ_mono.monotone (by omega))⟩
  have hρ_zero : ∀ i : Fin (2 * m + 2), H.eval (ρ i) = 0 := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => exact hr_neg_zero
    | 1 => exact hH_zero
    | 2 => exact hr_pos_zero
    | k + 3 => exact hr_tail_zero ⟨k, by omega⟩
  have hcard_le : (Finset.univ.image ρ).card ≤ 2 * m := by
    refine H.root_card_le (ne_of_gt (hH_β_odd 1 odd_one)) (β 0) (Finset.univ.image ρ) ?_ ?_
    · intro θ hθ
      rcases Finset.mem_image.mp hθ with ⟨i, _, rfl⟩
      exact hρ_mem i
    · intro θ hθ
      rcases Finset.mem_image.mp hθ with ⟨i, _, rfl⟩
      exact hρ_zero i
  have hcard_eq : (Finset.univ.image ρ).card = 2 * m + 2 := by
    rw [Finset.card_image_of_injective _ hρ_strictMono.injective]
    simp
  omega

end

end TrigPoly

/-! ### Section 4: First and Second Derivatives of `p(cos θ)` -/

private lemma eval_deriv_ofPolyCos {m : ℕ} {p : Polynomial ℝ} (hdeg : p.natDegree ≤ m) (θ : ℝ) :
    (TrigPoly.ofPolyCos m p).deriv.eval θ = -Real.sin θ * p.derivative.eval (Real.cos θ) := by
  have h1 := (TrigPoly.ofPolyCos m p).hasDerivAt_eval θ
  have h2 : HasDerivAt (fun x => p.eval (Real.cos x))
      (p.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ := by
    have hcomp := (p.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    simpa only [Function.comp_def] using hcomp
  have hfun : (TrigPoly.ofPolyCos m p).eval = fun x => p.eval (Real.cos x) :=
    funext (TrigPoly.eval_ofPolyCos hdeg)
  rw [hfun] at h1
  linarith [h1.unique h2]

private lemma eval_deriv2_ofPolyCos {m : ℕ} {p : Polynomial ℝ} (hdeg : p.natDegree ≤ m) (θ : ℝ) :
    (TrigPoly.ofPolyCos m p).deriv.deriv.eval θ =
      -Real.cos θ * p.derivative.eval (Real.cos θ) +
      (Real.sin θ) ^ 2 * p.derivative.derivative.eval (Real.cos θ) := by
  have h1 := (TrigPoly.ofPolyCos m p).deriv.hasDerivAt_eval θ
  have hd_sin : HasDerivAt (fun x => -Real.sin x) (-Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).neg
  have hd_p : HasDerivAt (fun x => p.derivative.eval (Real.cos x))
      (p.derivative.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ := by
    have hcomp := (p.derivative.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    simpa only [Function.comp_def] using hcomp
  have h2 := hd_sin.mul hd_p
  have hfun : (TrigPoly.ofPolyCos m p).deriv.eval =
      fun x => -Real.sin x * p.derivative.eval (Real.cos x) :=
    funext (eval_deriv_ofPolyCos hdeg)
  rw [hfun] at h1
  have heq := h1.unique h2
  linarith [show (-Real.cos θ) * p.derivative.eval (Real.cos θ) +
      (-Real.sin θ) * (p.derivative.derivative.eval (Real.cos θ) * (-Real.sin θ)) =
      -Real.cos θ * p.derivative.eval (Real.cos θ) +
      (Real.sin θ) ^ 2 * p.derivative.derivative.eval (Real.cos θ) by ring]

/-! ### Section 5: Bernstein's Inequality (`BernsteinPolyIneqHyp`) -/

private lemma bernstein_unit {m : ℕ} (hm : 1 ≤ m) {p : Polynomial ℝ}
    (hdeg : p.natDegree ≤ m) (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1)
    {t : ℝ} (ht : |t| < 1) :
    |p.derivative.eval t| ≤ (m : ℝ) / Real.sqrt (1 - t ^ 2) := by
  let F := TrigPoly.ofPolyCos m p
  have hF_bnd : ∀ θ : ℝ, |F.eval θ| ≤ 1 := by
    intro θ
    rw [TrigPoly.eval_ofPolyCos hdeg]
    exact hbnd (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  set θ := Real.arccos t
  have hsz := TrigPoly.szego_ineq hm F hF_bnd θ
  have hF'_sq : (F.deriv.eval θ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ (m : ℝ) ^ 2 * (F.eval θ) ^ 2 := by positivity
    linarith
  have hF'_abs : |F.deriv.eval θ| ≤ (m : ℝ) := by
    have h1 : |F.deriv.eval θ| ^ 2 ≤ (m : ℝ) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (F.deriv.eval θ), show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have ht_le : -1 ≤ t ∧ t ≤ 1 := by
    have h := abs_lt.mp ht; exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  have hcos : Real.cos θ = t := Real.cos_arccos ht_le.1 ht_le.2
  have hsin : Real.sin θ = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    nlinarith [abs_lt.mp ht]
  rw [eval_deriv_ofPolyCos hdeg, hcos, hsin, abs_mul, abs_neg, abs_of_pos hsqrt_pos] at hF'_abs
  rw [le_div_iff₀ hsqrt_pos]
  linarith

/-- Proof of `BernsteinPolyIneqHyp` from Lean's three standard axioms. -/
theorem bernsteinPolyIneq_proved : BernsteinPolyIneqHyp := by
  intro m p hdeg a M ha hbnd t ht
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg (p.eval 0)) (hbnd 0 ⟨by linarith, by linarith⟩)
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hp0 : p = 0 := poly_eq_zero_of_eval_zero_on_Icc (by linarith : -a < a)
      (fun u hu => abs_nonpos_iff.mp (hbnd u hu))
    simp [hp0]
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hp_deg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hp' : p.derivative = 0 := Polynomial.natDegree_eq_zero.mp hp_deg0 |>.elim fun c hc => by
        rw [← hc, Polynomial.derivative_C]
      simp [hp']
    · let q : Polynomial ℝ := Polynomial.C M⁻¹ * p.comp (Polynomial.C a * Polynomial.X + Polynomial.C 0)
      have hq_deg : q.natDegree ≤ m :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (natDegree_comp_affine_le p a 0) hdeg)
      have hq_eval : ∀ u : ℝ, q.eval u = M⁻¹ * p.eval (a * u) := by
        intro u; simp [q]
      have hq_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
        intro u hu
        rw [hq_eval, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        have hmem : a * u ∈ Set.Icc (-a) a := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
        calc M⁻¹ * |p.eval (a * u)| ≤ M⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hbnd _ hmem) (le_of_lt (inv_pos.mpr hM_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hM_pos)
      set u : ℝ := t / a
      have hu_abs : |u| < 1 := by
        dsimp [u]
        rw [abs_div, abs_of_pos ha, div_lt_one ha]
        exact ht
      have hunit := bernstein_unit hm_pos hq_deg hq_bnd hu_abs
      have hq_deriv : q.derivative.eval u = M⁻¹ * a * p.derivative.eval t := by
        rw [eval_derivative_rescale p M⁻¹ a 0 u, add_zero]
        have hau : a * u = t := mul_div_cancel₀ t (ne_of_gt ha)
        rw [hau]
      rw [hq_deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), abs_of_pos ha] at hunit
      have hrad : a * Real.sqrt (1 - u ^ 2) = Real.sqrt (a ^ 2 - t ^ 2) := by
        nth_rw 1 [← Real.sqrt_sq (le_of_lt ha)]
        rw [← Real.sqrt_mul (sq_nonneg a)]
        congr 1
        dsimp [u]
        field_simp [ne_of_gt ha]
      have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hu_abs])
      have hsq2_pos : 0 < Real.sqrt (a ^ 2 - t ^ 2) := by
        rw [← hrad]; exact mul_pos ha hsq_pos
      have h1 : M⁻¹ * (a * Real.sqrt (1 - u ^ 2)) * |p.derivative.eval t| ≤ (m : ℝ) := by
        rw [le_div_iff₀ hsq_pos] at hunit
        linarith
      rw [hrad] at h1
      have h2 : |p.derivative.eval t| ≤ (m : ℝ) / Real.sqrt (a ^ 2 - t ^ 2) * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hsq2_pos]
        have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM_pos)
        calc |p.derivative.eval t| * Real.sqrt (a ^ 2 - t ^ 2)
            = M⁻¹ * Real.sqrt (a ^ 2 - t ^ 2) * |p.derivative.eval t| * M := by
              field_simp [ne_of_gt hM_pos]
          _ ≤ (m : ℝ) * M := h3
      exact h2

/-! ### Section 6: Markov's Inequality (`MarkovPolyIneqHyp`) -/

private lemma markov_unit {m : ℕ} (hm : 1 ≤ m) {p : Polynomial ℝ}
    (hdeg : p.natDegree ≤ m) (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.derivative.eval x| ≤ (m : ℝ) ^ 2 := by
  let F := TrigPoly.ofPolyCos m p
  have hF_bnd : ∀ θ : ℝ, |F.eval θ| ≤ 1 := by
    intro θ
    rw [TrigPoly.eval_ofPolyCos hdeg]
    exact hbnd (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  -- First application of master inequality: |F'(θ)| ≤ m
  have hF'_bnd : ∀ θ : ℝ, |F.deriv.eval θ| ≤ (m : ℝ) := by
    intro θ
    have hsz := TrigPoly.szego_ineq hm F hF_bnd θ
    have h1 : |F.deriv.eval θ| ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (F.eval θ)]
    nlinarith [abs_nonneg (F.deriv.eval θ)]
  -- Second application of master inequality to G = (1/m) F': (F''(θ))^2 + m^2 (F'(θ))^2 ≤ m^4
  let G := F.deriv.smul (m : ℝ)⁻¹
  have hG_bnd : ∀ θ : ℝ, |G.eval θ| ≤ 1 := by
    intro θ
    rw [TrigPoly.eval_smul, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    calc (m : ℝ)⁻¹ * |F.deriv.eval θ| ≤ (m : ℝ)⁻¹ * (m : ℝ) :=
          mul_le_mul_of_nonneg_left (hF'_bnd θ) (le_of_lt (inv_pos.mpr hm_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hm_pos)
  have hF''_sz : ∀ θ : ℝ,
      (F.deriv.deriv.eval θ) ^ 2 + (m : ℝ) ^ 2 * (F.deriv.eval θ) ^ 2 ≤ (m : ℝ) ^ 4 := by
    intro θ
    have hsz2 := TrigPoly.szego_ineq hm G hG_bnd θ
    rw [TrigPoly.eval_deriv_smul, TrigPoly.eval_smul] at hsz2
    have hmul := mul_le_mul_of_nonneg_left hsz2 (sq_nonneg (m : ℝ))
    have hlhs : (m : ℝ) ^ 2 * (((m : ℝ)⁻¹ * F.deriv.deriv.eval θ) ^ 2 +
        (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * F.deriv.eval θ) ^ 2) =
        (F.deriv.deriv.eval θ) ^ 2 + (m : ℝ) ^ 2 * (F.deriv.eval θ) ^ 2 := by
      field_simp [ne_of_gt hm_pos]
    have hrhs : (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = (m : ℝ) ^ 4 := by ring
    linarith
  -- Maximize |p'(y)| over the compact interval [-1, 1]
  have hp'_cont : Continuous (fun y : ℝ => p.derivative.eval y) :=
    continuous_iff_continuousAt.mpr (fun y => (p.derivative.hasDerivAt y).continuousAt)
  have hcont : ContinuousOn (fun y : ℝ => |p.derivative.eval y|) (Set.Icc (-1 : ℝ) 1) :=
    (hp'_cont.abs).continuousOn
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  suffices hmax : |p.derivative.eval x₀| ≤ (m : ℝ) ^ 2 by
    exact le_trans (hx₀_max hx) hmax
  -- Bound |p'(x₀)|^2 ≤ m^4 at endpoints ±1 and at interior extrema
  suffices hsq : (p.derivative.eval x₀) ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 by
    have h1 : |p.derivative.eval x₀| ^ 2 ≤ ((m : ℝ) ^ 2) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (p.derivative.eval x₀), sq_nonneg (m : ℝ)]
  by_cases h1 : x₀ = 1
  · subst h1
    have h0 := hF''_sz 0
    rw [eval_deriv2_ofPolyCos hdeg, eval_deriv_ofPolyCos hdeg, Real.cos_zero, Real.sin_zero] at h0
    nlinarith
  · by_cases hm1 : x₀ = -1
    · subst hm1
      have hpi := hF''_sz Real.pi
      rw [eval_deriv2_ofPolyCos hdeg, eval_deriv_ofPolyCos hdeg, Real.cos_pi, Real.sin_pi] at hpi
      nlinarith
    · -- Interior point x₀ ∈ (-1, 1)
      have hx₀_oo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx₀_mem.1 (Ne.symm hm1), lt_of_le_of_ne hx₀_mem.2 h1⟩
      by_cases hp0 : p.derivative.eval x₀ = 0
      · simp only [hp0, sq, mul_zero]; positivity
      · -- At an interior maximum of |p'| with p'(x₀) ≠ 0, we have p''(x₀) = 0
        have hp''_zero : p.derivative.derivative.eval x₀ = 0 := by
          have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds x₀ := Icc_mem_nhds hx₀_oo.1 hx₀_oo.2
          have hderiv_eq : _root_.deriv (fun y : ℝ => p.derivative.eval y) x₀ =
              p.derivative.derivative.eval x₀ :=
            (p.derivative.hasDerivAt x₀).deriv
          rcases lt_or_gt_of_ne hp0 with hneg | hpos
          · have hmin : IsLocalMin (fun y : ℝ => p.derivative.eval y) x₀ := by
              refine Filter.mem_of_superset hnhds (fun y hy => ?_)
              show p.derivative.eval x₀ ≤ p.derivative.eval y
              have hle : |p.derivative.eval y| ≤ |p.derivative.eval x₀| := hx₀_max hy
              rw [abs_of_neg hneg] at hle
              linarith [(abs_le.mp hle).1]
            rw [← hderiv_eq]; exact hmin.deriv_eq_zero
          · have hmax_loc : IsLocalMax (fun y : ℝ => p.derivative.eval y) x₀ := by
              refine Filter.mem_of_superset hnhds (fun y hy => ?_)
              show p.derivative.eval y ≤ p.derivative.eval x₀
              have hle : |p.derivative.eval y| ≤ |p.derivative.eval x₀| := hx₀_max hy
              rw [abs_of_pos hpos] at hle
              linarith [(abs_le.mp hle).2]
            rw [← hderiv_eq]; exact hmax_loc.deriv_eq_zero
        set θ₀ := Real.arccos x₀
        have hcos : Real.cos θ₀ = x₀ := Real.cos_arccos hx₀_mem.1 hx₀_mem.2
        have hsin_sq : (Real.sin θ₀) ^ 2 = 1 - x₀ ^ 2 := by
          rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [hx₀_mem.1, hx₀_mem.2])]
        have hsz := hF''_sz θ₀
        rw [eval_deriv2_ofPolyCos hdeg, eval_deriv_ofPolyCos hdeg, hcos, hp''_zero] at hsz
        have hident :
            (-x₀ * p.derivative.eval x₀ + (Real.sin θ₀) ^ 2 * 0) ^ 2 +
            (m : ℝ) ^ 2 * (-Real.sin θ₀ * p.derivative.eval x₀) ^ 2 =
            (x₀ ^ 2 + (m : ℝ) ^ 2 * (1 - x₀ ^ 2)) * (p.derivative.eval x₀) ^ 2 := by
          calc (-x₀ * p.derivative.eval x₀ + (Real.sin θ₀) ^ 2 * 0) ^ 2 +
                (m : ℝ) ^ 2 * (-Real.sin θ₀ * p.derivative.eval x₀) ^ 2
              = (x₀ ^ 2 + (m : ℝ) ^ 2 * (Real.sin θ₀) ^ 2) * (p.derivative.eval x₀) ^ 2 := by ring
            _ = (x₀ ^ 2 + (m : ℝ) ^ 2 * (1 - x₀ ^ 2)) * (p.derivative.eval x₀) ^ 2 := by
              rw [hsin_sq]
        rw [hident] at hsz
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have h1x : 0 ≤ 1 - x₀ ^ 2 := by nlinarith [hx₀_mem.1, hx₀_mem.2]
        have hcoeff : 1 ≤ x₀ ^ 2 + (m : ℝ) ^ 2 * (1 - x₀ ^ 2) := by nlinarith
        nlinarith [sq_nonneg (p.derivative.eval x₀)]

/-- Proof of `MarkovPolyIneqHyp` from Lean's three standard axioms. -/
theorem markovPolyIneq_proved : MarkovPolyIneqHyp := by
  intro m p hdeg a b M hab hbnd x hx
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg (p.eval a)) (hbnd a ⟨le_refl a, le_of_lt hab⟩)
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hp0 : p = 0 := poly_eq_zero_of_eval_zero_on_Icc hab (fun u hu =>
      abs_nonpos_iff.mp (hbnd u hu))
    simp [hp0]
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hp_deg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hp' : p.derivative = 0 := Polynomial.natDegree_eq_zero.mp hp_deg0 |>.elim fun c hc => by
        rw [← hc, Polynomial.derivative_C]
      simp [hp']
    · let c : ℝ := (b - a) / 2
      let d : ℝ := (a + b) / 2
      let q : Polynomial ℝ :=
        Polynomial.C M⁻¹ * p.comp (Polynomial.C c * Polynomial.X + Polynomial.C d)
      have hq_deg : q.natDegree ≤ m :=
        le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (natDegree_comp_affine_le p c d) hdeg)
      have hq_eval : ∀ u : ℝ, q.eval u = M⁻¹ * p.eval (c * u + d) := by
        intro u; simp [q]
      have hq_bnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |q.eval u| ≤ 1 := by
        intro u hu
        rw [hq_eval, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        have hmem : c * u + d ∈ Set.Icc a b := by
          dsimp [c, d]; constructor <;> nlinarith [hu.1, hu.2]
        calc M⁻¹ * |p.eval (c * u + d)| ≤ M⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hbnd _ hmem) (le_of_lt (inv_pos.mpr hM_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hM_pos)
      have hba : 0 < b - a := sub_pos.mpr hab
      have hc_pos : 0 < c := by dsimp [c]; linarith
      set u : ℝ := (2 * x - (a + b)) / (b - a)
      have hcu : c * u + d = x := by
        dsimp [c, d, u]
        field_simp [ne_of_gt hba]
        ring
      have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
        dsimp [u]
        constructor
        · rw [le_div_iff₀ hba]; linarith [hx.1]
        · rw [div_le_iff₀ hba]; linarith [hx.2]
      have hunit := markov_unit hm_pos hq_deg hq_bnd hu_mem
      have hq_deriv : q.derivative.eval u = M⁻¹ * c * p.derivative.eval x := by
        rw [eval_derivative_rescale p M⁻¹ c d u, hcu]
      rw [hq_deriv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), abs_of_pos hc_pos] at hunit
      have hmul := mul_le_mul_of_nonneg_right hunit (le_of_lt (div_pos hM_pos hc_pos))
      calc |p.derivative.eval x|
          = M⁻¹ * c * |p.derivative.eval x| * (M / c) := by
            field_simp [ne_of_gt hM_pos, ne_of_gt hc_pos]
        _ ≤ (m : ℝ) ^ 2 * (M / c) := hmul
        _ = 2 * (m : ℝ) ^ 2 / (b - a) * M := by
            dsimp [c]; field_simp [ne_of_gt hba]

end ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq
