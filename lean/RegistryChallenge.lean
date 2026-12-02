/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.WithBot
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Self-Contained Palomar Challenge: Lower Bounds for Algebraic, Space-Bounded, and Semidefinite Proof Systems

Self-contained Mathlib-only definitions and the 21 headline theorem declarations covering
Theorems 1.1–1.4 of the paper.
-/

/-! ### Definitions from `NonCommAlgebra.lean` -/

/-!
# Definitions for Free-Variable Non-Commutative Algebraic Proof Systems

Core algebraic definitions for Section 2 (Theorem 1.1 and Remark 2.1):
- The free associative unital ring `R⟨X⟩ := R ⊗_ℤ ℤ⟨X⟩`, represented as
  `MonoidAlgebra R (FreeMonoid X)` so that `R` may be any nonzero unital
  associative ring (not necessarily commutative).
- Monomial support `supp(p)`, monomial count `|p|_mon`, and polynomial degree `deg(p)`.
- Abelianization `F⟨X⟩ →ₐ[F] F[X]` over a field `F`.
- Dynamic non-commutative polynomial calculus (`NCPC^left`, `NCPC^right`, `NCPC^{2-sided}`),
  static non-commutative Nullstellensatz (`NCNS^left`, `NCNS^{2-sided}`), and
  commutative polynomial calculus (`PC`).
- The concrete polynomial systems `F_proj`, `C_n`, `{xy - 1, y}`, `{xyz - 1, y}`,
  `F_d^(n)`, and `F_{exp,k}^(n)`.
-/

open scoped Classical

namespace ProofComplexity.NonComm

/-- The free associative unital `R`-algebra `R⟨X⟩ = R ⊗_ℤ ℤ⟨X⟩` over an arbitrary
    unital associative ring (or semiring) `R`, where scalars in `R` commute with the
    non-commuting indeterminates `X` (and need not commute with one another). -/
abbrev FreeAssocRing (R X : Type*) [Semiring R] := MonoidAlgebra R (FreeMonoid X)

/-- The indeterminate `x ∈ X` embedded in `R⟨X⟩`. -/
noncomputable def ncVar (R : Type*) [Semiring R] {X : Type*} (x : X) : FreeAssocRing R X :=
  MonoidAlgebra.single (FreeMonoid.of x) (1 : R)

/-- Word length (monomial degree) of a word `w ∈ X*`. -/
def wordDeg {X : Type*} (w : FreeMonoid X) : ℕ :=
  (FreeMonoid.toList w).length

/-- Support `supp(p) := {w ∈ X* : c_w ≠ 0}` of a non-commutative polynomial `p ∈ R⟨X⟩`. -/
noncomputable def ncSupport {R X : Type*} [Semiring R] (p : FreeAssocRing R X) :
    Finset (FreeMonoid X) :=
  p.coeff.support

/-- Expanded monomial count `|p|_mon := |supp(p)|`. -/
noncomputable def ncMonomialCount {R X : Type*} [Semiring R] (p : FreeAssocRing R X) : ℕ :=
  (ncSupport p).card

/-- Degree `deg(p)` of a non-commutative polynomial `p ∈ R⟨X⟩` (maximum word length in `supp(p)`,
    with `deg(0) = 0`). -/
noncomputable def ncDeg {R X : Type*} [Semiring R] (p : FreeAssocRing R X) : ℕ :=
  (ncSupport p).sup wordDeg

/-- Abelianization `F⟨X⟩ →ₐ[F] F[X]` sending each indeterminate `x` to `MvPolynomial.X x`. -/
noncomputable def abelianize (F : Type*) [CommSemiring F] {X : Type*} :
    FreeAssocRing F X →ₐ[F] MvPolynomial X F :=
  MonoidAlgebra.lift F (MvPolynomial X F) (FreeMonoid X)
    (FreeMonoid.lift (fun x => MvPolynomial.X x))

/-- Image `ℱ_comm` of a set `ℱ ⊂ F⟨X⟩` under abelianization. -/
def abelianizeSet (F : Type*) [CommSemiring F] {X : Type*}
    (ℱ : Set (FreeAssocRing F X)) : Set (MvPolynomial X F) :=
  abelianize F '' ℱ

/-! ### Dynamic Non-Commutative Polynomial Calculus (`NCPC`) -/

/-- Variable-multiplication mode for dynamic non-commutative polynomial calculus. -/
inductive NCPCMode
  | left
  | right
  | twoSided
  deriving DecidableEq, Repr

/-- A single step in an NCPC derivation, referencing prior 0-based line indices. -/
inductive NCPCStep (R X : Type*) [Semiring R]
  | ax (f : FreeAssocRing R X)
  | linComb (c₁ c₂ : R) (i j : ℕ)
  | mulLeft (x : X) (i : ℕ)
  | mulRight (i : ℕ) (x : X)

/-- Evaluate a list of NCPC steps into its list of polynomial lines `f_0, ..., f_{L-1}`. -/
noncomputable def evalNCPCSteps {R X : Type*} [Semiring R]
    (steps : List (NCPCStep R X)) : List (FreeAssocRing R X) :=
  steps.foldl (fun acc s =>
    let next : FreeAssocRing R X := match s with
      | .ax f => f
      | .linComb c₁ c₂ i j => c₁ • (acc.getD i 0) + c₂ • (acc.getD j 0)
      | .mulLeft x i => ncVar R x * (acc.getD i 0)
      | .mulRight i x => (acc.getD i 0) * ncVar R x
    acc ++ [next]) []

lemma evalNCPCSteps_length {R X : Type*} [Semiring R] (steps : List (NCPCStep R X)) :
    (evalNCPCSteps steps).length = steps.length := by
  unfold evalNCPCSteps
  suffices ∀ (l : List (NCPCStep R X)) (init : List (FreeAssocRing R X)),
      (l.foldl (fun acc s =>
        let next : FreeAssocRing R X := match s with
          | .ax f => f
          | .linComb c₁ c₂ i j => c₁ • (acc.getD i 0) + c₂ • (acc.getD j 0)
          | .mulLeft x i => ncVar R x * (acc.getD i 0)
          | .mulRight i x => (acc.getD i 0) * ncVar R x
        acc ++ [next]) init).length = init.length + l.length by
    have h := this steps []
    rw [List.length_nil, Nat.zero_add] at h
    exact h
  intro l
  induction l with
  | nil => intro init; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
  | cons s rest ih =>
    intro init
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

lemma evalNCPCSteps_ne_nil {R X : Type*} [Semiring R] {steps : List (NCPCStep R X)}
    (h : steps ≠ []) : evalNCPCSteps steps ≠ [] := by
  intro heq
  have hlen := evalNCPCSteps_length steps
  rw [heq] at hlen
  exact h (List.eq_nil_of_length_eq_zero hlen.symm)

/-- Validity of an NCPC step at 0-based index `idx` under `mode` and input polynomial set `ℱ`. -/
def NCPCStepValid {R X : Type*} [Semiring R] (mode : NCPCMode)
    (ℱ : Set (FreeAssocRing R X)) (idx : ℕ) : NCPCStep R X → Prop
  | .ax f => f ∈ ℱ
  | .linComb _ _ i j => i < idx ∧ j < idx
  | .mulLeft _ i => (mode = .left ∨ mode = .twoSided) ∧ i < idx
  | .mulRight i _ => (mode = .right ∨ mode = .twoSided) ∧ i < idx

/-- A dynamic NCPC refutation `pf = (f_1, ..., f_L)` of `ℱ` ending at `f_L = 1_R`. -/
structure NCPCRefutation {R X : Type*} [Semiring R] (mode : NCPCMode)
    (ℱ : Set (FreeAssocRing R X)) where
  steps : List (NCPCStep R X)
  nonempty : steps ≠ []
  valid : ∀ (k : ℕ) (hk : k < steps.length), NCPCStepValid mode ℱ k (steps[k]'hk)
  refutes : (evalNCPCSteps steps).getLast (evalNCPCSteps_ne_nil nonempty) = 1

/-- Lines produced by an NCPC refutation. -/
noncomputable def NCPCRefutation.lines {R X : Type*} [Semiring R]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ) : List (FreeAssocRing R X) :=
  evalNCPCSteps pf.steps

/-- Line count `L` of an NCPC refutation. -/
def NCPCRefutation.numLines {R X : Type*} [Semiring R]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ) : ℕ :=
  pf.steps.length

/-- Degree `max_ℓ deg(f_ℓ)` of an NCPC refutation. -/
noncomputable def NCPCRefutation.deg {R X : Type*} [Semiring R]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ) : ℕ :=
  pf.lines.foldl (fun acc f => max acc (ncDeg f)) 0

/-- Monomial-sum size `∑_ℓ |f_ℓ|_mon` of an NCPC refutation. -/
noncomputable def NCPCRefutation.monomialSize {R X : Type*} [Semiring R]
    {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ) : ℕ :=
  (pf.lines.map ncMonomialCount).sum

/-- Minimum NCPC refutation degree (`⊤` if no refutation exists). -/
noncomputable def ncpcDeg {R X : Type*} [Semiring R] (mode : NCPCMode)
    (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ pf : NCPCRefutation mode ℱ, (pf.deg : WithTop ℕ) ≤ d }

/-! ### Static Non-Commutative Nullstellensatz (`NCNS`) -/

/-- A static left Nullstellensatz refutation `1_R = ∑_i L_i f_i` with `f_i ∈ ℱ`. -/
structure NCNSLeftRefutation {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) where
  terms : List (FreeAssocRing R X × FreeAssocRing R X)
  axioms_mem : ∀ t ∈ terms, t.2 ∈ ℱ
  sum_eq_one : (terms.map (fun t => t.1 * t.2)).sum = 1

/-- Collected product degree `max_i deg(L_i f_i)` of a left NCNS refutation. -/
noncomputable def NCNSLeftRefutation.deg {R X : Type*} [Semiring R]
    {ℱ : Set (FreeAssocRing R X)} (pf : NCNSLeftRefutation ℱ) : ℕ :=
  pf.terms.foldl (fun acc t => max acc (ncDeg (t.1 * t.2))) 0

/-- Minimum left NCNS refutation degree (`⊤` if no refutation exists). -/
noncomputable def ncnsLeftDeg {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ pf : NCNSLeftRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }

/-- A static full two-sided Nullstellensatz refutation `1_R = ∑_{i,r} L_{i,r} f_i R_{i,r}`
    with `f_i ∈ ℱ`. -/
structure NCNSTwoSidedRefutation {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) where
  terms : List (FreeAssocRing R X × FreeAssocRing R X × FreeAssocRing R X)
  axioms_mem : ∀ t ∈ terms, t.2.1 ∈ ℱ
  sum_eq_one : (terms.map (fun t => t.1 * t.2.1 * t.2.2)).sum = 1

/-- Collected product degree `max_{i,r} deg(L_{i,r} f_i R_{i,r})` of a two-sided NCNS refutation. -/
noncomputable def NCNSTwoSidedRefutation.deg {R X : Type*} [Semiring R]
    {ℱ : Set (FreeAssocRing R X)} (pf : NCNSTwoSidedRefutation ℱ) : ℕ :=
  pf.terms.foldl (fun acc t => max acc (ncDeg (t.1 * t.2.1 * t.2.2))) 0

/-- Minimum two-sided NCNS refutation degree (`⊤` if no refutation exists). -/
noncomputable def ncnsTwoSidedDeg {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ pf : NCNSTwoSidedRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }

/-! ### Commutative Polynomial Calculus (`PC/F`) -/

/-- Monomial count of a commutative polynomial in `F[X]`. -/
noncomputable def pcMonomialCount {F X : Type*} [CommSemiring F] (p : MvPolynomial X F) : ℕ :=
  p.support.card

/-- A single step in a commutative `PC/F` derivation. -/
inductive PCStep (F X : Type*) [CommSemiring F]
  | ax (f : MvPolynomial X F)
  | linComb (c₁ c₂ : F) (i j : ℕ)
  | mulVar (x : X) (i : ℕ)

/-- Evaluate a list of commutative PC steps into its list of lines. -/
noncomputable def evalPCSteps {F X : Type*} [CommSemiring F]
    (steps : List (PCStep F X)) : List (MvPolynomial X F) :=
  steps.foldl (fun acc s =>
    let next : MvPolynomial X F := match s with
      | .ax f => f
      | .linComb c₁ c₂ i j => c₁ • (acc.getD i 0) + c₂ • (acc.getD j 0)
      | .mulVar x i => MvPolynomial.X x * (acc.getD i 0)
    acc ++ [next]) []

lemma evalPCSteps_length {F X : Type*} [CommSemiring F] (steps : List (PCStep F X)) :
    (evalPCSteps steps).length = steps.length := by
  unfold evalPCSteps
  suffices ∀ (l : List (PCStep F X)) (init : List (MvPolynomial X F)),
      (l.foldl (fun acc s =>
        let next : MvPolynomial X F := match s with
          | .ax f => f
          | .linComb c₁ c₂ i j => c₁ • (acc.getD i 0) + c₂ • (acc.getD j 0)
          | .mulVar x i => MvPolynomial.X x * (acc.getD i 0)
        acc ++ [next]) init).length = init.length + l.length by
    have h := this steps []
    rw [List.length_nil, Nat.zero_add] at h
    exact h
  intro l
  induction l with
  | nil => intro init; rw [List.foldl_nil, List.length_nil, Nat.add_zero]
  | cons s rest ih =>
    intro init
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

lemma evalPCSteps_ne_nil {F X : Type*} [CommSemiring F] {steps : List (PCStep F X)}
    (h : steps ≠ []) : evalPCSteps steps ≠ [] := by
  intro heq
  have hlen := evalPCSteps_length steps
  rw [heq] at hlen
  exact h (List.eq_nil_of_length_eq_zero hlen.symm)

/-- Validity of a commutative PC step at 0-based index `idx`. -/
def PCStepValid {F X : Type*} [CommSemiring F] (ℱ : Set (MvPolynomial X F))
    (idx : ℕ) : PCStep F X → Prop
  | .ax f => f ∈ ℱ
  | .linComb _ _ i j => i < idx ∧ j < idx
  | .mulVar _ i => i < idx

/-- A commutative `PC/F` refutation of `ℱ`. -/
structure PCRefutation {F X : Type*} [CommSemiring F]
    (ℱ : Set (MvPolynomial X F)) where
  steps : List (PCStep F X)
  nonempty : steps ≠ []
  valid : ∀ (k : ℕ) (hk : k < steps.length), PCStepValid ℱ k (steps[k]'hk)
  refutes : (evalPCSteps steps).getLast (evalPCSteps_ne_nil nonempty) = 1

/-- Lines produced by a commutative PC refutation. -/
noncomputable def PCRefutation.lines {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : List (MvPolynomial X F) :=
  evalPCSteps pf.steps

/-- Line count `L_pc` of a commutative PC refutation. -/
def PCRefutation.numLines {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ :=
  pf.steps.length

/-- Degree `max_ℓ deg(f_ℓ)` of a commutative PC refutation. -/
noncomputable def PCRefutation.deg {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ :=
  pf.lines.foldl (fun acc f => max acc f.totalDegree) 0

/-- Total monomial occurrences `S_occ` across all lines of a commutative PC refutation. -/
noncomputable def PCRefutation.monomialSize {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ :=
  (pf.lines.map pcMonomialCount).sum

/-- Set of axioms downloaded by a commutative PC refutation. -/
def PCRefutation.usedAxioms {F X : Type*} [CommSemiring F]
    {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : Set (MvPolynomial X F) :=
  { f | PCStep.ax f ∈ pf.steps }

/-- Minimum commutative `PC/F` refutation degree (`⊤` if no refutation exists). -/
noncomputable def pcRefutationDeg {F X : Type*} [CommSemiring F]
    (ℱ : Set (MvPolynomial X F)) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ pf : PCRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }

/-! ### Concrete Polynomial Systems in Theorem 1.1 -/

/-- The projector-commutator system `ℱ_proj := {x^2 - x, y^2 - y, (xy - yx)z - 1}`
    in `F⟨x, y, z⟩` (with `x = 0, y = 1, z = 2`). -/
noncomputable def F_proj (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 3)) :=
  let x := ncVar F (0 : Fin 3)
  let y := ncVar F (1 : Fin 3)
  let z := ncVar F (2 : Fin 3)
  { x * x - x, y * y - y, (x * y - y * x) * z - 1 }

/-- The pairwise commutator axioms `𝒞_n := {x_i x_j - x_j x_i : i < j}` in `F⟨x_0, ..., x_{n-1}⟩`. -/
noncomputable def commutatorAxioms (F : Type*) [Ring F] (n : ℕ) :
    Set (FreeAssocRing F (Fin n)) :=
  { p | ∃ (i j : Fin n), i < j ∧ p = ncVar F i * ncVar F j - ncVar F j * ncVar F i }

/-- The two-variable one-sided system `{xy - 1, y}` in `F⟨x, y⟩`. -/
noncomputable def F_xy (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 2)) :=
  let x := ncVar F (0 : Fin 2)
  let y := ncVar F (1 : Fin 2)
  { x * y - 1, y }

/-- The three-variable two-sided system `{xyz - 1, y}` in `F⟨x, y, z⟩`. -/
noncomputable def F_xyz (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 3)) :=
  let x := ncVar F (0 : Fin 3)
  let y := ncVar F (1 : Fin 3)
  let z := ncVar F (2 : Fin 3)
  { x * y * z - 1, y }

/-- The degree-separation chain `ℱ_d^(n) := {x_0, x_1 - x_0^d, ..., x_n - x_{n-1}^d, x_n - 1}`
    in `F⟨x_0, ..., x_n⟩`. -/
noncomputable def F_chain (F : Type*) [Ring F] (d n : ℕ) :
    Set (FreeAssocRing F (Fin (n + 1))) :=
  { ncVar F (0 : Fin (n + 1)), ncVar F (Fin.last n) - 1 } ∪
  { p | ∃ k : Fin n,
      p = ncVar F k.succ - (ncVar F k.castSucc) ^ d }

/-- Variables of `ℱ_{exp,k}^(n)`: `Sum.inl t` represents `x_t` (`0 ≤ t ≤ n`) and
    `Sum.inr j` represents `a_{j+1}` (`0 ≤ j < k`). -/
abbrev ExpVar (k n : ℕ) := Fin (n + 1) ⊕ Fin k

/-- The exponential-separation chain
    `ℱ_{exp,k}^(n) := {x_0, x_1 - ∑ a_j x_0, ..., x_n - ∑ a_j x_{n-1}, x_n - 1_R}`
    in `R⟨x_0, ..., x_n, a_1, ..., a_k⟩`. -/
noncomputable def F_exp (R : Type*) [Ring R] (k n : ℕ) :
    Set (FreeAssocRing R (ExpVar k n)) :=
  { ncVar R (Sum.inl (0 : Fin (n + 1))), ncVar R (Sum.inl (Fin.last n)) - 1 } ∪
  { p | ∃ t : Fin n,
      p = ncVar R (Sum.inl t.succ) -
        ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc) }

/-- The `x_0`-terms `(L_{0,r}, x_0, R_{0,r})` of a two-sided NCNS refutation of `ℱ_{exp,k}^(n)`. -/
noncomputable def x0Terms {R : Type*} [Ring R] {k n : ℕ}
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) :
    List (FreeAssocRing R (ExpVar k n) × FreeAssocRing R (ExpVar k n) ×
      FreeAssocRing R (ExpVar k n)) :=
  pf.terms.filter (fun t => decide (t.2.1 = ncVar R (Sum.inl (0 : Fin (n + 1)))))

/-- Sum of left-multiplier monomial counts `∑_{r=1}^{M_0} |L_{0,r}|_mon`. -/
noncomputable def x0LeftMonomialSum {R : Type*} [Ring R] {k n : ℕ}
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) : ℕ :=
  ((x0Terms pf).map (fun t => ncMonomialCount t.1)).sum

/-- Union of left-multiplier supports `⋃_{r=1}^{M_0} supp(L_{0,r})`. -/
noncomputable def x0LeftSupportUnion {R : Type*} [Ring R] {k n : ℕ}
    (pf : NCNSTwoSidedRefutation (F_exp R k n)) : Finset (FreeMonoid (ExpVar k n)) :=
  (x0Terms pf).foldl (fun s t => s ∪ ncSupport t.1) ∅

end ProofComplexity.NonComm

/-! ### Definitions from `FormulaSize.lean` -/

/-!
# Algebraic Formula AST for Non-Commutative Polynomials

Lightweight algebraic formula tree and formula-size measure used in Remark 2.1 to contrast
the `O(kn)` algebraic formula size of `(a_1 + ... + a_k)^n` against its `k^n` expanded
monomial count in `R⟨X⟩`.
-/

namespace ProofComplexity.NonComm

/-- An algebraic formula over variables `X` built from variable leaves, additions, and
    multiplications. -/
inductive AlgFormula (X : Type*) where
  | var (x : X)
  | add (f g : AlgFormula X)
  | mul (f g : AlgFormula X)

/-- Formula size (total number of variable leaves and binary arithmetic gates). -/
def AlgFormula.size {X : Type*} : AlgFormula X → ℕ
  | .var _ => 1
  | .add f g => f.size + g.size + 1
  | .mul f g => f.size + g.size + 1

/-- Evaluation of an `AlgFormula X` in the free associative ring `R⟨X⟩`. -/
noncomputable def AlgFormula.eval (R : Type*) [Semiring R] {X : Type*} :
    AlgFormula X → FreeAssocRing R X
  | .var x => ncVar R x
  | .add f g => f.eval R + g.eval R
  | .mul f g => f.eval R * g.eval R

end ProofComplexity.NonComm

/-! ### Definitions from `XORBell.lean` -/

/-!
# Definitions for Classical vs. Quantum Sum-of-Squares XOR Bell Phase Diagrams

Core algebraic and graph-theoretic definitions for Section 5 (Lemma 5.1 and Theorem 1.4):
- Cartesian product of simple graphs `G □ H`, odd cycles `C_{2m+1}`, hypercubes `Q_d`,
  and odd cliques `K_{2s+1}`.
- Graph Laplacian `L(H)`, `MaxCut(H)`, classical maximum `β_C(H)`, and quantum maximum `β_Q(H)`
  (over all finite-dimensional bipartite commuting-operator quantum strategies, plus explicit
  1-qubit-per-party witness predicate on `|Φ^+⟩`).
- Free associative `*-algebra` `𝒜_V := ℝ⟨A_u, B_v⟩` with word-reversal involution `bellStar`,
  bipartite Bell ideal `ℐ_{Bell}`, commutative counterpart `ℐ_{Bell}^{comm}`,
  bipartite XOR Bell operator `ℬ_{L(H)}`, and minimum even SoS degrees `d_NCSoS`, `d_SoS`.
- Odd-clique SoS predicates (`GrigorievLaurentKnapsackHyp`, `FSP16OddCliqueSoSHyp`), both proved
  unconditionally in `ProofComplexity.Proofs.XORBell.OddCliqueSoS` (no statement in
  `ProofComplexity.Paper.Statements` takes either as a hypothesis).
-/

open scoped Classical Matrix

namespace ProofComplexity.XORBell

open ProofComplexity.NonComm

/-! ### Graphs and Cartesian Products -/

/-- Cartesian product `G □ H` of two simple graphs: `(u, w)` is adjacent to `(u', w')`
    iff either `u = u'` and `H.Adj w w'`, or `w = w'` and `G.Adj u u'`. -/
def boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨by
    rintro ⟨u, w⟩ ⟨u', w'⟩ (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, H.symm.symm _ _ h⟩
    · exact Or.inr ⟨rfl, G.symm.symm _ _ h⟩⟩
  loopless := ⟨by
    rintro ⟨u, w⟩ (⟨_, h⟩ | ⟨_, h⟩)
    · exact H.loopless.irrefl w h
    · exact G.loopless.irrefl u h⟩

/-- Odd cycle graph `C_{2m+1}` on `ZMod (2 * m + 1)` for `m ≥ 1`:
    `k` is adjacent to `k + 1` and `k - 1`. -/
def oddCycleGraph (m : ℕ) : SimpleGraph (ZMod (2 * m + 1)) where
  Adj a b := a ≠ b ∧ (b = a + 1 ∨ a = b + 1)
  symm := ⟨by
    rintro a b ⟨hne, h | h⟩
    · exact ⟨hne.symm, Or.inr h⟩
    · exact ⟨hne.symm, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `d`-dimensional hypercube graph `Q_d` on `Fin d → Bool`:
    adjacent iff differing in exactly one coordinate. -/
def hypercubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card = 1
  symm := ⟨by
    intro x y h
    have hEq : (Finset.univ.filter (fun i : Fin d => y i ≠ x i)) =
        (Finset.univ.filter (fun i : Fin d => x i ≠ y i)) := by
      ext i; simp [ne_comm]
    rw [hEq, h]⟩
  loopless := ⟨by
    intro x h
    simp at h⟩

/-- Complete graph `K_{2s+1}` on `Fin (2 * s + 1)`. -/
def oddCliqueGraph (s : ℕ) : SimpleGraph (Fin (2 * s + 1)) :=
  ⊤

/-! ### Graph Laplacian and Classical Maximum `β_C` -/

/-- Graph Laplacian `L(H)` as a real `V × V` matrix:
    `(L H) u u = deg(u)`, `(L H) u v = -1` if `H.Adj u v`, else `0`. -/
noncomputable def graphLaplacian {V : Type*} [Fintype V] (H : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v =>
    if u = v then ((Finset.univ.filter (H.Adj u)).card : ℝ)
    else if H.Adj u v then (-1 : ℝ)
    else 0

/-- Cut value of a `{±1}`-assignment (encoded as `Bool`) on a graph `H`:
    number of undirected edges `{u, v}` with `f u ≠ f v`. -/
noncomputable def cutSize {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V → Bool) : ℕ :=
  (H.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => f u ≠ f v, fun _ _ => by simp [ne_comm]⟩ e)).card

/-- Maximum cut `MaxCut(H)` of a finite simple graph `H`. -/
noncomputable def maxCut {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun f : V → Bool => cutSize H f)

/-- Sign map `{false ↦ -1, true ↦ +1}`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Bilinear evaluation `xᵀ L(H) y` for `x, y ∈ {±1}^V`. -/
noncomputable def classicalBellVal {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x y : V → Bool) : ℝ :=
  ∑ u : V, ∑ v : V, boolSign (x u) * graphLaplacian H u v * boolSign (y v)

/-- Exact classical maximum `β_C(H) := max_{x, y ∈ {±1}^V} xᵀ L(H) y`. -/
noncomputable def betaC {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  sSup { val : ℝ | ∃ x y : V → Bool, val = classicalBellVal H x y }

/-! ### Quantum Strategies and Quantum Maximum `β_Q` -/

/-- A complex `d × d` matrix is Hermitian (`Mᴴ = M`, i.e., `M_{i,j} = conj(M_{j,i})`). -/
def IsHermitianMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, star (M j i) = M i j

/-- A finite-dimensional bipartite commuting-operator quantum strategy on vertex set `V`:
    Hermitian involutions `A_u, B_v ∈ M_d(ℂ)` with `[A_u, B_v] = 0` and unit state `ψ ∈ ℂ^d`. -/
structure QuantumStrategy (V : Type*) where
  dim : ℕ
  dim_pos : 0 < dim
  A : V → Matrix (Fin dim) (Fin dim) ℂ
  B : V → Matrix (Fin dim) (Fin dim) ℂ
  A_herm : ∀ u, IsHermitianMat (A u)
  B_herm : ∀ v, IsHermitianMat (B v)
  A_sq : ∀ u, A u * A u = 1
  B_sq : ∀ v, B v * B v = 1
  comm : ∀ u v, A u * B v = B v * A u
  psi : Fin dim → ℂ
  psi_norm : ∑ i : Fin dim, Complex.normSq (psi i) = 1

/-- The bipartite XOR Bell matrix `∑_{u,v} L(H)_{u,v} A_u B_v` evaluated in a quantum strategy. -/
noncomputable def QuantumStrategy.bellMatrix {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : QuantumStrategy V) : Matrix (Fin S.dim) (Fin S.dim) ℂ :=
  ∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) • (S.A u * S.B v)

/-- Quantum expectation value `Re ⟨ψ | ℬ_{L(H)} | ψ⟩` of a strategy `S` on `H`. -/
noncomputable def QuantumStrategy.val {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : QuantumStrategy V) : ℝ :=
  Complex.re (∑ i : Fin S.dim, star (S.psi i) * (S.bellMatrix H).mulVec S.psi i)

/-- A 1-qubit-per-party strategy on `|Φ^+⟩ = (|00⟩ + |11⟩)/√2 ∈ ℂ^2 ⊗ ℂ^2` (`dim = 4`),
    with local `2 × 2` Hermitian involutions `a_u ⊗ I_2` and `I_2 ⊗ b_v`. -/
def IsOneQubitPhiPlus {V : Type*} (S : QuantumStrategy V) : Prop :=
  ∃ (hdim : S.dim = 4)
    (a b : V → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ u, IsHermitianMat (a u) ∧ a u * a u = 1) ∧
    (∀ v, IsHermitianMat (b v) ∧ b v * b v = 1) ∧
    (∀ u (i j : Fin 2) (k l : Fin 2),
      S.A u (Fin.cast hdim.symm ⟨2 * i.1 + k.1, by omega⟩)
            (Fin.cast hdim.symm ⟨2 * j.1 + l.1, by omega⟩) =
        a u i j * (if k = l then 1 else 0)) ∧
    (∀ v (i j : Fin 2) (k l : Fin 2),
      S.B v (Fin.cast hdim.symm ⟨2 * i.1 + k.1, by omega⟩)
            (Fin.cast hdim.symm ⟨2 * j.1 + l.1, by omega⟩) =
        (if i = j then 1 else 0) * b v k l) ∧
    (∀ idx : Fin 4,
      S.psi (Fin.cast hdim.symm idx) =
        if idx = 0 ∨ idx = 3 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)

/-- Quantum maximum `β_Q(H) := sup_S ⟨ℬ_{L(H)}⟩_S` over all finite-dimensional bipartite
    commuting-operator quantum strategies. -/
noncomputable def betaQ {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  sSup { val : ℝ | ∃ S : QuantumStrategy V, val = S.val H }

/-! ### Non-Commutative `*-Algebra` `𝒜_V`, Bell Ideals, and SoS Degrees -/

/-- Generators of the bipartite Bell algebra: `Sum.inl u = A_u`, `Sum.inr v = B_v`. -/
abbrev BellVar (V : Type*) := V ⊕ V

/-- The free associative real algebra `𝒜_V := ℝ⟨A_u, B_v⟩`. -/
abbrev BellAlg (V : Type*) := FreeAssocRing ℝ (BellVar V)

/-- Word-reversal `*-involution` on `𝒜_V`, fixing all generators (`A_u^* = A_u, B_v^* = B_v`). -/
noncomputable def bellStar {V : Type*} (p : BellAlg V) : BellAlg V :=
  (ncSupport p).sum fun w =>
    MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (p.coeff w)

/-- Generator `A_u ∈ 𝒜_V`. -/
noncomputable def bellA {V : Type*} (u : V) : BellAlg V :=
  ncVar ℝ (Sum.inl u)

/-- Generator `B_v ∈ 𝒜_V`. -/
noncomputable def bellB {V : Type*} (v : V) : BellAlg V :=
  ncVar ℝ (Sum.inr v)

/-- Generators of the bipartite Bell two-sided ideal
    `ℐ_{Bell} := ⟨A_u^2 - 1, B_v^2 - 1, [A_u, B_v]⟩ ⊂ 𝒜_V`. -/
noncomputable def bellIdealGens (V : Type*) : Set (BellAlg V) :=
  { p | ∃ u : V, p = bellA u * bellA u - 1 } ∪
  { p | ∃ v : V, p = bellB v * bellB v - 1 } ∪
  { p | ∃ u v : V, p = bellA u * bellB v - bellB v * bellA u }

/-- Membership in the two-sided ideal generated by `S ⊂ 𝒜_V`:
    `p = ∑_r L_r g_r R_r` with `g_r ∈ S`. -/
def InTwoSidedIdeal {R X : Type*} [Ring R] (S : Set (FreeAssocRing R X))
    (p : FreeAssocRing R X) : Prop :=
  ∃ terms : List (FreeAssocRing R X × FreeAssocRing R X × FreeAssocRing R X),
    (∀ t ∈ terms, t.2.1 ∈ S) ∧
    p = (terms.map (fun t => t.1 * t.2.1 * t.2.2)).sum

/-- Non-commutative bipartite XOR Bell operator `ℬ_{L(H)} := ∑_{u,v} L(H)_{u,v} A_u B_v ∈ 𝒜_V`. -/
noncomputable def bellOpNC {V : Type*} [Fintype V] (H : SimpleGraph V) : BellAlg V :=
  ∑ u : V, ∑ v : V, (graphLaplacian H u v) • (bellA u * bellB v)

/-- Existence of a degree-`2r` non-commutative SoS certificate
    `γ I - ℬ_{L(H)} ≡ ∑_t p_t^* p_t (mod ℐ_{Bell})` with `deg(p_t) ≤ r`. -/
def HasNCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) (r : ℕ) : Prop :=
  ∃ ps : List (BellAlg V),
    (∀ p ∈ ps, ncDeg p ≤ r) ∧
    InTwoSidedIdeal (bellIdealGens V)
      (γ • (1 : BellAlg V) - bellOpNC H - (ps.map (fun p => bellStar p * p)).sum)

/-- Minimum even degree `d_NCSoS(γ)` certifying `γ I - ℬ_{L(H)} ≥ 0` (`⊤` if none exists). -/
noncomputable def dNCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasNCSoS H γ r }

/-- Commutative polynomial ring `ℝ[A, B]` for classical Bell SoS certificates. -/
abbrev BellCommAlg (V : Type*) := MvPolynomial (BellVar V) ℝ

/-- Commutative Bell ideal `ℐ_{Bell}^{comm} := ⟨A_u^2 - 1, B_v^2 - 1⟩ ⊂ ℝ[A, B]`. -/
noncomputable def bellCommIdeal (V : Type*) : Ideal (BellCommAlg V) :=
  Ideal.span
    ({ p | ∃ u : V, p = (MvPolynomial.X (Sum.inl u)) ^ 2 - 1 } ∪
     { p | ∃ v : V, p = (MvPolynomial.X (Sum.inr v)) ^ 2 - 1 })

/-- Commutative bipartite XOR Bell polynomial `ℬ_{L(H)} := ∑_{u,v} L(H)_{u,v} A_u B_v ∈ ℝ[A, B]`. -/
noncomputable def bellOpComm {V : Type*} [Fintype V] (H : SimpleGraph V) : BellCommAlg V :=
  ∑ u : V, ∑ v : V,
    MvPolynomial.C (graphLaplacian H u v) *
      MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr v)

/-- Existence of a degree-`2r` commutative SoS certificate
    `γ - ℬ_{L(H)} ≡ ∑_t p_t^2 (mod ℐ_{Bell}^{comm})` with `deg(p_t) ≤ r`. -/
def HasCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) (r : ℕ) : Prop :=
  ∃ ps : List (BellCommAlg V),
    (∀ p ∈ ps, p.totalDegree ≤ r) ∧
    (MvPolynomial.C γ - bellOpComm H - (ps.map (fun p => p ^ 2)).sum) ∈ bellCommIdeal V

/-- Minimum even degree `d_SoS(γ)` certifying `γ - ℬ_{L(H)} ≥ 0` (`⊤` if none exists). -/
noncomputable def dCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasCSoS H γ r }

/-! ### Boolean Cube Ideal and Odd-Clique SoS Predicates (Proved in `OddCliqueSoS`) -/

/-- Boolean cube ideal `⟨x_i^2 - 1⟩ ⊂ ℝ[x_0, ..., x_{k-1}]`. -/
noncomputable def boolCubeIdeal (ι : Type*) : Ideal (MvPolynomial ι ℝ) :=
  Ideal.span { p | ∃ i : ι, p = (MvPolynomial.X i) ^ 2 - 1 }

/-- **Odd-clique knapsack pseudo-expectation statement (Grigoriev 2001; Laurent 2003, Theorems 5 and 6;
    proved unconditionally in `ProofComplexity.Proofs.XORBell.OddCliqueSoS`):**
    For `n = 2s + 1` Boolean variables (`s ≥ 1`), there exists a degree-`2s` knapsack
    pseudo-expectation `Ẽ : ℝ[x_0, ..., x_{2s}] →ₗ[ℝ] ℝ` vanishing on `⟨x_a^2 - 1⟩` with
    `Ẽ(1) = 1`, `Ẽ((∑ x_a)^2) = 0`, and `Ẽ(p^2) ≥ 0` for every polynomial `p` of degree `≤ s`. -/
def GrigorievLaurentKnapsackHyp (s : ℕ) : Prop :=
  ∃ E : MvPolynomial (Fin (2 * s + 1)) ℝ →ₗ[ℝ] ℝ,
    E 1 = 1 ∧
    (∀ q ∈ boolCubeIdeal (Fin (2 * s + 1)), E q = 0) ∧
    E ((∑ a : Fin (2 * s + 1), MvPolynomial.X a) ^ 2) = 0 ∧
    (∀ p : MvPolynomial (Fin (2 * s + 1)) ℝ, p.totalDegree ≤ s → 0 ≤ E (p ^ 2))

/-- **Odd-clique degree-`(2s + 2)` SoS statement (Fawzi–Saunderson–Parrilo 2016;
    proved unconditionally in `ProofComplexity.Proofs.XORBell.OddCliqueSoS`):**
    For `n = 2s + 1` Boolean variables (`s ≥ 1`), the nonnegative quadratic form
    `(∑_{a=0}^{2s} x_a)^2 - 1` admits a sum-of-squares certificate of degree at most
    `2 * ⌈(2s+1)/2⌉ = 2s + 2` modulo `⟨x_a^2 - 1⟩`. -/
def FSP16OddCliqueSoSHyp (s : ℕ) : Prop :=
  ∃ ps : List (MvPolynomial (Fin (2 * s + 1)) ℝ),
    (∀ p ∈ ps, p.totalDegree ≤ s + 1) ∧
    ((∑ a : Fin (2 * s + 1), MvPolynomial.X a) ^ 2 - 1 - (ps.map (fun p => p ^ 2)).sum) ∈
      boolCubeIdeal (Fin (2 * s + 1))

end ProofComplexity.XORBell

/-! ### Definitions from `Positivstellensatz.lean` -/

/-!
# Definitions for Scalar and Matrix Positivstellensatz Lower Bounds (Section 4)

Core algebraic, polynomial, graph-theoretic, and spectrahedral definitions for Section 4
(Theorem 1.3(a), Lemma 4.1, and Theorem 1.3(b)):
- Standard simplex `Δ_n`, constraint gradients and LICQ, Putinar quadratic module `M_D(Δ_n)`,
  Schmüdgen preordering `T_D(Δ_n)`, Krivine–Handelman cone `K_D(Δ_n)`, restricted
  unit-denominator Stengle Positivstellensatz, and their minimum certificate degrees
  `D_Put`, `D_Schm`, `D_Kriv`, `D_Sten`.
- Classical univariate polynomial inequality predicates (Markov, Bernstein, Chebyshev
  extrapolation), proved unconditionally in `ProofComplexity.Proofs.Positivstellensatz.ClassicalPolyIneq`
  (no statement in `ProofComplexity.Paper.Statements` takes any of them as a hypothesis).
- Compact spectrahedra `𝒳 = {X ∈ ℝ^I : G_a(X) ⪰ 0 (a ∈ Q)}`, affine-linear scalar readouts
  `t_𝒳`, degree-`2R` `m × m` Matrix-Putinar certificates, and degree-`2R` `m × m` Full
  Matrix-Schmüdgen certificates with arbitrary finite Kronecker products.
- Unnormalized `η`-edge-expanders, odd charges `σ`, and the degree-3 matrix Tseitin test
  polynomial `F_A(X)`.
- The three canonical control and spectral domains of Theorem 1.3(b):
  1. Kalman–Yakubovich–Popov passive-control spectrahedron `𝒦_KYP(A, B)`,
  2. Discrete-time LQR algebraic Riccati spectrahedron `ℛ_Ric(A, B, Q, R_0)`,
  3. Fiedler algebraic-connectivity spectrahedron `ℱ_Fied,d(μ)`.
-/

open scoped Classical Matrix

namespace ProofComplexity.Positivstellensatz

/-! ### Part (a): Standard Simplex and Scalar Positivstellensatz Hierarchies -/

/-- The standard `n`-simplex `Δ_n = {x ∈ ℝ^n : x_i ≥ 0, 1 - ∑ x_i ≥ 0}`. -/
def simplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  { x | (∀ i : Fin n, 0 ≤ x i) ∧ 0 ≤ 1 - ∑ i : Fin n, x i }

/-- The `n + 1` defining affine generators of `Δ_n`:
    `g_i(x) = x_i` for `i < n`, and `g_n(x) = 1 - ∑_{j=0}^{n-1} x_j`. -/
noncomputable def simplexGen (n : ℕ) (i : Fin (n + 1)) : MvPolynomial (Fin n) ℝ :=
  if h : i.val < n then
    MvPolynomial.X ⟨i.val, h⟩
  else
    1 - ∑ j : Fin n, MvPolynomial.X j

/-- The constant gradient vector `∇g_i ∈ ℝ^n` of the `i`-th simplex constraint:
    `e_i` for `i < n` and `-𝟏` for `i = n`. -/
def simplexGrad (n : ℕ) (i : Fin (n + 1)) : Fin n → ℝ :=
  if h : i.val < n then
    Pi.single ⟨i.val, h⟩ (1 : ℝ)
  else
    fun _ => (-1 : ℝ)

/-- Linear Independence Constraint Qualification (LICQ) on `Δ_n`: at every point `x ∈ Δ_n`
    (in particular every boundary point), the gradients of the active constraints
    `{i : g_i(x) = 0}` are linearly independent over `ℝ`. -/
def SimplexLICQ (n : ℕ) : Prop :=
  ∀ x ∈ simplexSet n,
    LinearIndependent ℝ
      (fun a : { i : Fin (n + 1) // MvPolynomial.eval x (simplexGen n i) = 0 } =>
        simplexGrad n a.1)

/-- Membership in the scalar sum-of-squares cone `Σ[x] ⊂ ℝ[x_0, ..., x_{n-1}]`. -/
def IsScalarSoS {ι : Type*} (σ : MvPolynomial ι ℝ) : Prop :=
  ∃ ps : List (MvPolynomial ι ℝ), σ = (ps.map (fun p => p ^ 2)).sum

/-- Putinar's degree-`D` quadratic module `M_D(Δ_n)`:
    `σ_0 + ∑_{i=0}^n σ_i g_i` with `σ_j ∈ Σ[x]`, `deg(σ_0) ≤ D`, `deg(σ_i g_i) ≤ D`. -/
def InPutinarModule (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (σ0 : MvPolynomial (Fin n) ℝ) (σ : Fin (n + 1) → MvPolynomial (Fin n) ℝ),
    IsScalarSoS σ0 ∧
    (∀ i, IsScalarSoS (σ i)) ∧
    σ0.totalDegree ≤ D ∧
    (∀ i, (σ i * simplexGen n i).totalDegree ≤ D) ∧
    f = σ0 + ∑ i : Fin (n + 1), σ i * simplexGen n i

/-- Schmüdgen's degree-`D` preordering `T_D(Δ_n)`:
    `∑_{S ⊆ [n+1]} σ_S ∏_{i ∈ S} g_i` with `σ_S ∈ Σ[x]` and `deg(σ_S ∏_{i ∈ S} g_i) ≤ D`. -/
def InSchmudgenPreordering (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ σ : Finset (Fin (n + 1)) → MvPolynomial (Fin n) ℝ,
    (∀ S, IsScalarSoS (σ S)) ∧
    (∀ S, (σ S * ∏ i ∈ S, simplexGen n i).totalDegree ≤ D) ∧
    f = ∑ S : Finset (Fin (n + 1)), σ S * ∏ i ∈ S, simplexGen n i

/-- Krivine–Handelman's degree-`D` cone `K_D(Δ_n)`:
    `∑_{|α| ≤ D} c_α ∏_{i=0}^n g_i^{α_i}` with `c_α ≥ 0`. -/
def InKrivineCone (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ terms : List (ℝ × (Fin (n + 1) → ℕ)),
    (∀ t ∈ terms, 0 ≤ t.1 ∧ (∑ i : Fin (n + 1), t.2 i) ≤ D) ∧
    f = (terms.map (fun t =>
          MvPolynomial.C t.1 * ∏ i : Fin (n + 1), (simplexGen n i) ^ (t.2 i))).sum

/-- Restricted unit-denominator Stengle Positivstellensatz certificate of degree `D` on `Δ_n`:
    `D ≥ deg(f)` and `∃ t_1 ∈ T_{D - deg(f)}(Δ_n), t_2 ∈ T_D(Δ_n)` with `f * (1 + t_1) = t_2`. -/
def HasStengleCert (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.totalDegree ≤ D ∧
  ∃ t1 t2 : MvPolynomial (Fin n) ℝ,
    InSchmudgenPreordering n (D - f.totalDegree) t1 ∧
    InSchmudgenPreordering n D t2 ∧
    f * (1 + t1) = t2

/-- Minimum Putinar certificate degree `D_Put(f; Δ_n)` (`⊤` if none exists). -/
noncomputable def dPutinar (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InPutinarModule n D f }

/-- Minimum Schmüdgen certificate degree `D_Schm(f; Δ_n)` (`⊤` if none exists). -/
noncomputable def dSchmudgen (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InSchmudgenPreordering n D f }

/-- Minimum Krivine–Handelman certificate degree `D_Kriv(f; Δ_n)` (`⊤` if none exists). -/
noncomputable def dKrivine (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InKrivineCone n D f }

/-- Minimum restricted unit-denominator Stengle certificate degree `D_Sten(f; Δ_n)`. -/
noncomputable def dStengle (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ :=
  sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ HasStengleCert n D f }

/-- The simplex test polynomial `f_ε(x) := x_1 x_2 + ε` (using 0-based `X 0 * X 1 + C ε`). -/
noncomputable def simplexTestPoly (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ + MvPolynomial.C ε

/-! ### Classical Univariate Polynomial Inequalities (Proved in `Proofs.Positivstellensatz.ClassicalPolyIneq`) -/

/-- **Markov's inequality (Markov 1889; proved unconditionally in `ClassicalPolyIneq`):**
    For any real univariate polynomial `p` of degree `≤ m`, interval `[a, b]` (`a < b`),
    and sup-norm bound `M` on `[a, b]`, `|p'(x)| ≤ (2 m^2 / (b - a)) * M` on `[a, b]`. -/
def MarkovPolyIneqHyp : Prop :=
  ∀ (m : ℕ) (p : Polynomial ℝ), p.natDegree ≤ m →
    ∀ a b M : ℝ, a < b →
      (∀ t ∈ Set.Icc a b, |p.eval t| ≤ M) →
      ∀ x ∈ Set.Icc a b, |p.derivative.eval x| ≤ (2 * (m : ℝ) ^ 2 / (b - a)) * M

/-- **Bernstein's inequality (Bernstein 1912; proved unconditionally in `ClassicalPolyIneq`):**
    For any real univariate polynomial `p` of degree `≤ m`, `a > 0`, and sup-norm bound `M`
    on `[-a, a]`, `|p'(t)| ≤ (m / √(a^2 - t^2)) * M` for all `|t| < a`. -/
def BernsteinPolyIneqHyp : Prop :=
  ∀ (m : ℕ) (p : Polynomial ℝ), p.natDegree ≤ m →
    ∀ a M : ℝ, 0 < a →
      (∀ t ∈ Set.Icc (-a) a, |p.eval t| ≤ M) →
      ∀ t : ℝ, |t| < a →
        |p.derivative.eval t| ≤ ((m : ℝ) / Real.sqrt (a ^ 2 - t ^ 2)) * M

/-- **Chebyshev extrapolation (Rivlin 1990; proved unconditionally in `ClassicalPolyIneq`):**
    For any real univariate polynomial `p` of degree `≤ m`, interval `[a, b]` (`a < b`),
    and sup-norm bound `M` on `[a, b]`, for every `t ∉ (a, b)`,
    `|p(t)| ≤ |T_m((2t - (a + b)) / (b - a))| * M`. -/
def ChebyshevExtrapHyp : Prop :=
  ∀ (m : ℕ) (p : Polynomial ℝ), p.natDegree ≤ m →
    ∀ a b M : ℝ, a < b →
      (∀ t ∈ Set.Icc a b, |p.eval t| ≤ M) →
      ∀ t : ℝ, t ∉ Set.Ioo a b →
        |p.eval t| ≤ |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval ((2 * t - (a + b)) / (b - a))| * M

/-! ### Part (b): Spectrahedra, Matrix-Putinar, and Full Matrix-Schmüdgen Certificates -/

/-- A spectrahedron `𝒳 = {X ∈ ℝ^I : G_a(X) ⪰ 0 (a ∈ Q)}` defined by finitely many
    affine-linear symmetric matrix inequalities `G_a(X) = G_{a,0} + ∑_j X_j G_{a,j}`. -/
structure Spectrahedron (I Q : Type*) [Fintype I] [Fintype Q] where
  /-- Matrix size `k_a` of the `a`-th LMI constraint (scalar linear inequalities have `k_a = 1`). -/
  k : Q → ℕ
  /-- Constant symmetric matrix `G_{a,0} ∈ Sym_{k_a}(ℝ)`. -/
  G0 : ∀ a : Q, Matrix (Fin (k a)) (Fin (k a)) ℝ
  /-- Linear symmetric matrix coefficients `G_{a,j} ∈ Sym_{k_a}(ℝ)`. -/
  Glin : ∀ a : Q, I → Matrix (Fin (k a)) (Fin (k a)) ℝ
  /-- Symmetry of `G_{a,0}`. -/
  G0_symm : ∀ a : Q, (G0 a).IsHermitian
  /-- Symmetry of `G_{a,j}`. -/
  Glin_symm : ∀ (a : Q) (j : I), (Glin a j).IsHermitian

namespace Spectrahedron

/-- Evaluate the `a`-th LMI `G_a(X)` at a real point `X : I → ℝ`. -/
def evalLMI {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (a : Q) (X : I → ℝ) :
    Matrix (Fin (S.k a)) (Fin (S.k a)) ℝ :=
  S.G0 a + ∑ j : I, X j • S.Glin a j

/-- Feasible set `𝒳 = {X ∈ ℝ^I : ∀ a ∈ Q, G_a(X) ⪰ 0}`. -/
def feasible {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) : Set (I → ℝ) :=
  { X | ∀ a : Q, (S.evalLMI a X).PosSemidef }

/-- The `a`-th LMI `G_a(X_e)` on copy `e ∈ E` as a matrix of degree-`≤ 1` polynomials
    in `ℝ[X_{e, j} : e ∈ E, j ∈ I]`. -/
noncomputable def polyLMI {I Q E : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (e : E) (a : Q) :
    Matrix (Fin (S.k a)) (Fin (S.k a)) (MvPolynomial (E × I) ℝ) :=
  (S.G0 a).map MvPolynomial.C +
    ∑ j : I, (MvPolynomial.X (e, j) : MvPolynomial (E × I) ℝ) • (S.Glin a j).map MvPolynomial.C

end Spectrahedron

/-- An affine-linear scalar readout `t(X) = t_0 + ∑_j t_j X_j` on `ℝ^I`. -/
structure AffineReadout (I : Type*) [Fintype I] where
  t0 : ℝ
  tlin : I → ℝ

namespace AffineReadout

/-- Evaluate the affine-linear readout at `X : I → ℝ`. -/
def eval {I : Type*} [Fintype I] (t : AffineReadout I) (X : I → ℝ) : ℝ :=
  t.t0 + ∑ j : I, t.tlin j * X j

/-- The affine-linear readout on copy `e ∈ E` as a degree-`≤ 1` polynomial in `ℝ[X_{e, j}]`. -/
noncomputable def poly {I E : Type*} [Fintype I] (t : AffineReadout I) (e : E) :
    MvPolynomial (E × I) ℝ :=
  MvPolynomial.C t.t0 + ∑ j : I, MvPolynomial.C (t.tlin j) * MvPolynomial.X (e, j)

end AffineReadout

/-- A pure matrix sum-of-squares term `W(X)^⊤ W(X)` of degree `≤ 2R`,
    where `W ∈ ℝ^{r × m}[X]` (`r ≥ 1`) has entrywise degree `≤ R`. -/
structure MatrixSoSTerm (ι : Type*) (m R : ℕ) where
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (Fin r) (Fin m) (MvPolynomial ι ℝ)
  hdeg : ∀ i j, (W i j).totalDegree ≤ R

/-- Evaluation `W(X)^⊤ W(X)` of a matrix SoS term. -/
noncomputable def MatrixSoSTerm.eval {ι : Type*} {m R : ℕ}
    (t : MatrixSoSTerm ι m R) : Matrix (Fin m) (Fin m) (MvPolynomial ι ℝ) :=
  t.W.transpose * t.W

/-- A single Matrix-Putinar multiplier term
    `W(X)^⊤ (G_a(X_e) ⊗ I_r) W(X)` with `r ≥ 1` and `2 deg(W) + 1 ≤ 2R`. -/
structure MatrixPutinarTerm {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (E : Type*) (m R : ℕ) where
  e : E
  a : Q
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (Fin (S.k a) × Fin r) (Fin m) (MvPolynomial (E × I) ℝ)
  hdeg : ∀ i j, 2 * (W i j).totalDegree + 1 ≤ 2 * R

/-- Evaluation `W(X)^⊤ (G_a(X_e) ⊗ I_r) W(X)` of a Matrix-Putinar multiplier term. -/
noncomputable def MatrixPutinarTerm.eval {I Q E : Type*} [Fintype I] [Fintype Q]
    {S : Spectrahedron I Q} {m R : ℕ} (t : MatrixPutinarTerm S E m R) :
    Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ) :=
  t.W.transpose *
    Matrix.kronecker (S.polyLMI t.e t.a) (1 : Matrix (Fin t.r) (Fin t.r) (MvPolynomial (E × I) ℝ)) *
    t.W

/-- Existence of a degree-`2R` `m × m` Matrix-Putinar certificate of `F(X) ⪰ ε I_m` on `𝒳^E`. -/
def HasMatrixPutinarCert {I Q E : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (m R : ℕ)
    (F : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) (ε : ℝ) : Prop :=
  ∃ (sos : List (MatrixSoSTerm (E × I) m R))
    (put : List (MatrixPutinarTerm S E m R)),
    F - (MvPolynomial.C ε : MvPolynomial (E × I) ℝ) •
        (1 : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) =
      (sos.map MatrixSoSTerm.eval).sum + (put.map MatrixPutinarTerm.eval).sum

/-- Multi-index type for a `k`-fold Kronecker product `⨂_{j=0}^{k-1} G_{a_j}(X_{e_j})`. -/
abbrev KronIdx {I Q E : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (factors : List (E × Q)) : Type :=
  ∀ j : Fin factors.length, Fin (S.k (factors.get j).2)

/-- The `k`-fold Kronecker product matrix `⨂_{j=0}^{k-1} G_{a_j}(X_{e_j})`. -/
noncomputable def kronPolyLMI {I Q E : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (factors : List (E × Q)) :
    Matrix (KronIdx S factors) (KronIdx S factors) (MvPolynomial (E × I) ℝ) :=
  Matrix.of fun α β =>
    ∏ j : Fin factors.length,
      S.polyLMI (factors.get j).1 (factors.get j).2 (α j) (β j)

/-- A Full Matrix-Schmüdgen term
    `W(X)^⊤ ((⨂_{j=1}^k G_{a_j}(X_{e_j})) ⊗ I_r) W(X)` with `r ≥ 1` and `2 deg(W) + k ≤ 2R`
    (note `factors = []` gives `k = 0`, recovering pure SoS terms `W^⊤ W`). -/
structure MatrixSchmudgenTerm {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (E : Type*) (m R : ℕ) where
  factors : List (E × Q)
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (KronIdx S factors × Fin r) (Fin m) (MvPolynomial (E × I) ℝ)
  hdeg : ∀ i j, 2 * (W i j).totalDegree + factors.length ≤ 2 * R

/-- Evaluation of a Full Matrix-Schmüdgen term. -/
noncomputable def MatrixSchmudgenTerm.eval {I Q E : Type*} [Fintype I] [Fintype Q]
    {S : Spectrahedron I Q} {m R : ℕ} (t : MatrixSchmudgenTerm S E m R) :
    Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ) :=
  t.W.transpose *
    Matrix.kronecker (kronPolyLMI S t.factors)
      (1 : Matrix (Fin t.r) (Fin t.r) (MvPolynomial (E × I) ℝ)) *
    t.W

/-- Existence of a degree-`2R` `m × m` Full Matrix-Schmüdgen certificate (with arbitrary
    finite Kronecker products and arbitrary inner multiplicities) of `F(X) ⪰ ε I_m` on `𝒳^E`. -/
def HasFullMatrixSchmudgenCert {I Q E : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (m R : ℕ)
    (F : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) (ε : ℝ) : Prop :=
  ∃ terms : List (MatrixSchmudgenTerm S E m R),
    F - (MvPolynomial.C ε : MvPolynomial (E × I) ℝ) •
        (1 : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) =
      (terms.map MatrixSchmudgenTerm.eval).sum

/-! ### Expander Graphs, Odd Charges, and the Tseitin Matrix Polynomial `F_A` -/

/-- Edge boundary `∂(S)` of a vertex subset `S ⊆ V` in a simple graph `G`:
    the set of edges with exactly one endpoint in `S`. -/
noncomputable def edgeBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S),
      fun _ _ => propext or_comm⟩ e)

/-- Unnormalized `η`-edge-expander: `|∂(S)| ≥ η |S|` for every `S ⊆ V` with `|S| ≤ |V|/2`. -/
def IsEdgeExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) : Prop :=
  0 < η ∧ ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    η * (S.card : ℝ) ≤ ((edgeBoundary G S).card : ℝ)

/-- An odd charge `σ : V → Bool` (representing `{0, 1}` with `∑_{v ∈ V} σ(v) ≡ 1 (mod 2)`). -/
def IsOddCharge {V : Type*} [Fintype V] (σ : V → Bool) : Prop :=
  Odd (Finset.univ.filter (fun v : V => σ v = true)).card

/-- The finite edge index type of a finite simple graph `G`. -/
abbrev EdgeType {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ :=
  { e : Sym2 V // e ∈ G.edgeFinset }

/-- The set of edges incident to vertex `v` in `G`. -/
noncomputable def incidentEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (EdgeType G) :=
  Finset.univ.filter (fun e : EdgeType G => v ∈ e.1)

/-- Sign `(-1)^{σ(v)}` for `σ(v) ∈ Bool`. -/
def chargeSign (b : Bool) : ℝ := if b then (-1 : ℝ) else 1

/-- The degree-3 `m × m` matrix Tseitin polynomial
    `F_A(X) := ∑_{v ∈ V} (1 - (-1)^{σ(v)} ∏_{e ∋ v} t(X_e)) A_v`
    over `MvPolynomial (EdgeType G × I) ℝ`. -/
noncomputable def tseitinMatrixPoly {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (t : AffineReadout I) (σ : V → Bool)
    {m : ℕ} (A : V → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ) :=
  ∑ v : V,
    (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, t.poly e) •
      (A v).map MvPolynomial.C

/-- Pointwise evaluation of `F_A(X)` at `X : EdgeType G → (I → ℝ)`. -/
noncomputable def tseitinMatrixEval {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (t : AffineReadout I) (σ : V → Bool)
    {m : ℕ} (A : V → Matrix (Fin m) (Fin m) ℝ)
    (X : EdgeType G → (I → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ v : V,
    (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, t.eval (X e)) • A v

/-! ### Canonical Control and Spectral Domains of Theorem 1.3(b) -/

/-- Upper-triangular index type parameterizing `Sym_d(ℝ)`. -/
abbrev SymIdx (d : ℕ) : Type := { p : Fin d × Fin d // p.1 ≤ p.2 }

/-- Strictly upper-triangular index type parameterizing undirected edges of `K_d`. -/
abbrev StrictUpperIdx (d : ℕ) : Type := { p : Fin d × Fin d // p.1 < p.2 }

/-- Standard symmetric basis matrix `E_{i,j}` for `p = (i, j)` with `i ≤ j`:
    `e_i e_i^⊤` if `i = j`, and `e_i e_j^⊤ + e_j e_i^⊤` if `i < j`. -/
def symBasisMat {d : ℕ} (p : SymIdx d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then 1 else 0

/-- Symmetry of `symBasisMat p`. -/
lemma symBasisMat_isHermitian {d : ℕ} (p : SymIdx d) : (symBasisMat p).IsHermitian := by
  ext a b
  change (if (b = p.1.1 ∧ a = p.1.2) ∨ (b = p.1.2 ∧ a = p.1.1) then (1 : ℝ) else 0) =
    (if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then (1 : ℝ) else 0)
  exact if_congr
    ⟨fun h => Or.elim h (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩),
     fun h => Or.elim h (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩)⟩
    rfl rfl

/-- Standard `r × d` matrix unit `E_{i, j}` with a `1` at `(i, j)` and `0` elsewhere. -/
def rectBasisMat {r d : ℕ} (p : Fin r × Fin d) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun a b => if a = p.1 ∧ b = p.2 then 1 else 0

/-- Helper: build a symmetric `2 × 2` block matrix `[M11, M12; M12^⊤, M22]` on `Fin (d + r)`. -/
def symBlockMat {d r : ℕ}
    (M11 : Matrix (Fin d) (Fin d) ℝ)
    (M12 : Matrix (Fin d) (Fin r) ℝ)
    (M22 : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (d + r)) (Fin (d + r)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then M11 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else M12 ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩
    else
      if hj : j.val < d then M12 ⟨j.val, hj⟩ ⟨i.val - d, by omega⟩
      else M22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

lemma symBlockMat_isHermitian {d r : ℕ}
    {M11 : Matrix (Fin d) (Fin d) ℝ} {M12 : Matrix (Fin d) (Fin r) ℝ}
    {M22 : Matrix (Fin r) (Fin r) ℝ}
    (h11 : M11.IsHermitian) (h22 : M22.IsHermitian) :
    (symBlockMat M11 M12 M22).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symBlockMat, Matrix.of_apply]
  split_ifs with hj hi hi'
  · have := congr_fun (congr_fun h11 ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [Matrix.conjTranspose_apply] using this
  · rfl
  · rfl
  · have := congr_fun (congr_fun h22 ⟨i.val - d, by omega⟩) ⟨j.val - d, by omega⟩
    simpa [Matrix.conjTranspose_apply] using this

/-! #### 1. Kalman–Yakubovich–Popov Passive-Control Spectrahedron `𝒦_KYP(A, B)` -/

/-- Coordinate space of `𝒦_KYP(A, B)`: `(P, C, D) ∈ Sym_d(ℝ) × ℝ^{r × d} × Sym_r(ℝ)`. -/
abbrev KYPIdx (d r : ℕ) : Type := SymIdx d ⊕ (Fin r × Fin d) ⊕ SymIdx r

/-- The 4 LMI constraints of `𝒦_KYP(A, B)`:
    `0`: `P ⪰ 0`, `1`: `1 - Tr(P) ≥ 0`, `2`: `I_r - D ⪰ 0`, `3`: `G_KYP(P, C, D) ⪰ 0`. -/
def kypSpectrahedron {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
    Spectrahedron (KYPIdx d r) (Fin 4) where
  k := ![d, 1, r, d + r]
  G0 a := match a with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 0
  Glin a idx := match a with
    | ⟨0, _⟩ => match idx with
      | Sum.inl p => symBasisMat p
      | Sum.inr _ => 0
    | ⟨1, _⟩ => match idx with
      | Sum.inl p => if p.1.1 = p.1.2 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
      | Sum.inr _ => 0
    | ⟨2, _⟩ => match idx with
      | Sum.inr (Sum.inr p) => -symBasisMat p
      | _ => 0
    | ⟨3, _⟩ => match idx with
      | Sum.inl p =>
          let E := symBasisMat p
          symBlockMat (-(A.transpose * E + E * A)) (E * B) 0
      | Sum.inr (Sum.inl p) =>
          let E := rectBasisMat p
          symBlockMat 0 (-E.transpose) 0
      | Sum.inr (Sum.inr p) =>
          let E := symBasisMat p
          symBlockMat 0 0 ((2 : ℝ) • E)
  G0_symm a := by
    fin_cases a
    · exact Matrix.isHermitian_zero
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  Glin_symm a idx := by
    fin_cases a
    · rcases idx with p | _
      · exact symBasisMat_isHermitian p
      · exact Matrix.isHermitian_zero
    · rcases idx with p | _
      · ext i j
        have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega)
        rw [hij, Matrix.conjTranspose_apply, star_trivial]
      · exact Matrix.isHermitian_zero
    · rcases idx with _ | _ | p
      · exact Matrix.isHermitian_zero
      · exact Matrix.isHermitian_zero
      · exact (symBasisMat_isHermitian p).neg
    · rcases idx with p | p | p
      · refine symBlockMat_isHermitian ?_ Matrix.isHermitian_zero
        have hE : (symBasisMat p).transpose = symBasisMat p := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            symBasisMat_isHermitian p
        ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.neg_apply, Matrix.add_apply]
        have h1 : (A.transpose * symBasisMat p) j i = (symBasisMat p * A) i j := by
          have := congr_fun (congr_fun (Matrix.transpose_mul A.transpose (symBasisMat p)) i) j
          simpa [hE] using this
        have h2 : (symBasisMat p * A) j i = (A.transpose * symBasisMat p) i j := by
          have := congr_fun (congr_fun (Matrix.transpose_mul (symBasisMat p) A) i) j
          simpa [hE] using this
        linarith
      · exact symBlockMat_isHermitian Matrix.isHermitian_zero Matrix.isHermitian_zero
      · refine symBlockMat_isHermitian Matrix.isHermitian_zero ?_
        ext i j
        simp [symBasisMat, Matrix.conjTranspose_apply, or_comm, and_comm]

/-- Affine-linear readout `t_KYP(P, C, D) := 2 D_{1,1} - 1` (0-based `2 D_{0,0} - 1`). -/
def kypReadout (d r : ℕ) (hr : 1 ≤ r) : AffineReadout (KYPIdx d r) where
  t0 := -1
  tlin idx := match idx with
    | Sum.inr (Sum.inr p) => if p.1 = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0
    | _ => 0

/-! #### 2. Discrete-Time LQR Algebraic Riccati Spectrahedron `ℛ_Ric(A, B, Q, R_0)` -/

/-- The 2 LMI constraints of `ℛ_Ric(A, B, Q, R_0)` on `P ∈ Sym_d(ℝ)`:
    `0`: `P ⪰ 0`, `1`: `G_Ric(P) = [A^⊤ P A - P + Q, A^⊤ P B; B^⊤ P A, R_0 + B^⊤ P B] ⪰ 0`. -/
def riccatiSpectrahedron {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Q.IsHermitian) (hR0 : R0.IsHermitian) :
    Spectrahedron (SymIdx d) (Fin 2) where
  k := ![d, d + r]
  G0 a := match a with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => symBlockMat Q 0 R0
  Glin a p := match a with
    | ⟨0, _⟩ => symBasisMat p
    | ⟨1, _⟩ =>
        let E := symBasisMat p
        symBlockMat (A.transpose * E * A - E) (A.transpose * E * B) (B.transpose * E * B)
  G0_symm a := by
    fin_cases a
    · exact Matrix.isHermitian_zero
    · exact symBlockMat_isHermitian hQ hR0
  Glin_symm a p := by
    fin_cases a
    · exact symBasisMat_isHermitian p
    · have hE : (symBasisMat p).transpose = symBasisMat p := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          symBasisMat_isHermitian p
      refine symBlockMat_isHermitian ?_ ?_
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply]
        have h1 : (A.transpose * symBasisMat p * A) j i =
            (A.transpose * symBasisMat p * A) i j := by
          have := congr_fun (congr_fun
            (Matrix.transpose_mul (A.transpose * symBasisMat p) A) i) j
          simpa [Matrix.transpose_mul, hE, Matrix.mul_assoc] using this
        have h2 : symBasisMat p j i = symBasisMat p i j := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
            congr_fun (congr_fun (symBasisMat_isHermitian p) i) j
        linarith
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial]
        have := congr_fun (congr_fun
          (Matrix.transpose_mul (B.transpose * symBasisMat p) B) i) j
        simpa [Matrix.transpose_mul, hE, Matrix.mul_assoc] using this

/-- The SPD fixed-point condition `P_* = ℛ(P_*) = Q + A^⊤ P_* A - A^⊤ P_* B (R_0 + B^⊤ P_* B)^{-1} B^⊤ P_* A`. -/
noncomputable def IsRiccatiFixedPoint {d r : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (Pstar : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Pstar.PosDef ∧
  Pstar = Q + A.transpose * Pstar * A -
    A.transpose * Pstar * B * (R0 + B.transpose * Pstar * B)⁻¹ * B.transpose * Pstar * A

/-- Affine-linear readout `t_Ric(P) := (2 / Tr(P_*)) Tr(P) - 1`. -/
noncomputable def riccatiReadout {d : ℕ} (Pstar : Matrix (Fin d) (Fin d) ℝ) :
    AffineReadout (SymIdx d) where
  t0 := -1
  tlin p := if p.1.1 = p.1.2 then 2 / Pstar.trace else 0

/-- Operator 2-norm strictly less than `1`: `∃ σ ∈ [0, 1)` with `‖A x‖_2 ≤ σ ‖x‖_2` for all `x`. -/
def HasOpTwoNormLtOne {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
    ∀ x : Fin d → ℝ, ∑ i : Fin d, (A.mulVec x i) ^ 2 ≤ σ ^ 2 * ∑ i : Fin d, (x i) ^ 2

/-! #### 3. Fiedler Algebraic-Connectivity Spectrahedron `ℱ_Fied,d(μ)` -/

/-- Edge Laplacian rank-1 symmetric matrix `(e_i - e_j)(e_i - e_j)^⊤` for `i < j`. -/
def edgeLaplacianMat {d : ℕ} (e : StrictUpperIdx d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0)) *
    ((if b = e.1.1 then (1 : ℝ) else 0) - (if b = e.1.2 then 1 else 0))

lemma edgeLaplacianMat_isHermitian {d : ℕ} (e : StrictUpperIdx d) :
    (edgeLaplacianMat e).IsHermitian := by
  ext a b
  simp [edgeLaplacianMat, mul_comm]

/-- Constraint index for `ℱ_Fied,d(μ)`: `w_e ≥ 0`, `1 - w_e ≥ 0`, and `L(w) + (μ/d) J_d - μ I_d ⪰ 0`. -/
abbrev FiedlerQ (d : ℕ) : Type := StrictUpperIdx d ⊕ StrictUpperIdx d ⊕ Unit

/-- The Fiedler algebraic-connectivity spectrahedron `ℱ_Fied,d(μ)` on `w ∈ [0, 1]^{C(d, 2)}`. -/
noncomputable def fiedlerSpectrahedron (d : ℕ) (μ : ℝ) :
    Spectrahedron (StrictUpperIdx d) (FiedlerQ d) where
  k a := match a with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => d
  G0 a := match a with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) =>
        Matrix.of (fun _ _ => μ / (d : ℝ)) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)
  Glin a e := match a with
    | Sum.inl e' => if e = e' then 1 else 0
    | Sum.inr (Sum.inl e') => if e = e' then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
    | Sum.inr (Sum.inr _) => edgeLaplacianMat e
  G0_symm a := by
    rcases a with _ | _ | _
    · exact Matrix.isHermitian_zero
    · exact Matrix.isHermitian_one
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  Glin_symm a e := by
    rcases a with e' | e' | _
    · dsimp only
      split_ifs
      · exact Matrix.isHermitian_one
      · exact Matrix.isHermitian_zero
    · dsimp only
      split_ifs
      · exact Matrix.isHermitian_one.neg
      · exact Matrix.isHermitian_zero
    · exact edgeLaplacianMat_isHermitian e

/-- Affine-linear readout `t_Fied(w) := 2 w_{1,2} - 1` (0-based `2 w_{(0, 1)} - 1`). -/
def fiedlerReadout (d : ℕ) (hd : 3 ≤ d) : AffineReadout (StrictUpperIdx d) where
  t0 := -1
  tlin e := if e.1 = (⟨0, by omega⟩, ⟨1, by omega⟩) then 2 else 0

end ProofComplexity.Positivstellensatz

/-! ### Definitions from `FregeSpace.lean` -/

/-!
# Definitions for Memory Lower Bounds with Strong Lines (Section 3)

Core definitions for Theorem 1.2, Lemma 3.1, and Lemma 3.2:
- `w_0`-CNFs, partial assignments, and Atserias–Dalmau `D_AD`-extendable families.
- Lifting gadgets `GIP_{r_0, K}` and `IP_K`, semantic block-axioms, full-erasure non-monotone
  semantic Frege refutations over a gate class, and arbitrary-size mixed-group decision-DAG
  refutations.
- Multiparty complex cylinder-norm `ν_{r_0}^ℂ`, group class `𝒢_D = 𝒢_D^{fin} ∪ 𝒢_D^{va}`
  (finite groups with `max_{ρ ∈ Ĝ} dim(ρ) ≤ D` and finite/infinite virtually-abelian groups
  with a normal abelian subgroup of index `≤ D`), and global `r_0`-party `τ`-target
  group-product gates `GrpProd_{r_0}^{(τ)} / G`.
- Unbounded-real-weight halfspaces `LTF_{W=∞}`, mixed-modulus linear congruences `lin_{ℤ_q}`
  (`q ≤ Q`), public-coin two-party communication protocols, and Greater-Than bound
  `B_GT(K + 1, δ')`.
- Lifted `3`-regular expander `Tseitin_2 ∘ GIP_{r_0, K}` / `Tseitin_2 ∘ IP_K` encodings and
  space-tracked syntactic `PC / 𝔽_2` refutations.
-/

open scoped Classical

namespace ProofComplexity.FregeSpace

open ProofComplexity.Positivstellensatz

universe u

/-! ### 1. Base CNFs, Partial Assignments, and Atserias–Dalmau Extendable Families -/

/-- A Boolean literal on `N` base variables `(i, polarity)`. -/
abbrev Literal (N : ℕ) : Type := Fin N × Bool

/-- A clause is a finite set of literals. -/
abbrev Clause (N : ℕ) : Type := Finset (Literal N)

/-- Base variables mentioned by a clause `C`. -/
def clauseVars {N : ℕ} (C : Clause N) : Finset (Fin N) :=
  C.image Prod.fst

/-- Evaluation of a clause `C` under a total Boolean assignment `x : Fin N → Bool`. -/
noncomputable def evalClause {N : ℕ} (x : Fin N → Bool) (C : Clause N) : Bool :=
  decide (∃ l ∈ C, x l.1 = l.2)

/-- A CNF formula on `N` base variables. -/
abbrev CNF (N : ℕ) : Type := Finset (Clause N)

/-- A `w_0`-CNF with `⊥ ∉ F`: every clause is nonempty and mentions at most `w_0` variables. -/
def IsW0CNF {N : ℕ} (w0 : ℕ) (F : CNF N) : Prop :=
  ∀ C ∈ F, C.Nonempty ∧ (clauseVars C).card ≤ w0

/-- Unsatisfiability of a CNF formula `F`. -/
def IsUnsatCNF {N : ℕ} (F : CNF N) : Prop :=
  ∀ x : Fin N → Bool, ∃ C ∈ F, evalClause x C = false

/-- A partial Boolean assignment on `Fin N`. -/
abbrev PartialAssign (N : ℕ) : Type := Fin N → Option Bool

/-- Domain `dom(α) ⊆ Fin N` of a partial assignment `α`. -/
noncomputable def partialDom {N : ℕ} (α : PartialAssign N) : Finset (Fin N) :=
  Finset.univ.filter fun i => (α i).isSome

/-- `β` is a restriction of `α`. -/
def IsRestriction {N : ℕ} (β α : PartialAssign N) : Prop :=
  ∀ i : Fin N, β i ≠ none → β i = α i

/-- Partial assignment `α` falsifies clause `C`. -/
def FalsifiesClause {N : ℕ} (α : PartialAssign N) (C : Clause N) : Prop :=
  ∀ l ∈ C, α l.1 = some (!l.2)

/-- Existence of an Atserias–Dalmau `D_AD`-extendable family `ℋ` for `F`:
    nonempty, `|dom(α)| ≤ D_AD`, downward-closed under restriction, falsifies no clause of `F`,
    and extendable by any variable whenever `|dom(α)| < D_AD`. -/
def HasAtseriasDalmauFamily {N : ℕ} (F : CNF N) (D_AD : ℕ) : Prop :=
  ∃ ℋ : Set (PartialAssign N),
    ℋ.Nonempty ∧
    (∀ α ∈ ℋ, (partialDom α).card ≤ D_AD) ∧
    (∀ α ∈ ℋ, ∀ β : PartialAssign N, IsRestriction β α → β ∈ ℋ) ∧
    (∀ α ∈ ℋ, ∀ C ∈ F, ¬ FalsifiesClause α C) ∧
    (∀ α ∈ ℋ, (partialDom α).card < D_AD → ∀ i : Fin N, i ∉ partialDom α →
      ∃ β ∈ ℋ, partialDom β = insert i (partialDom α) ∧ ∀ j ∈ partialDom α, β j = α j)

/-! ### 2. Lifting Gadgets `GIP_{r_0, K}` and `IP_K` -/

/-- Single-block `r_0`-party input `y ∈ ({0, 1}^K)^{r_0}`. -/
abbrev GIPInput (r0 K : ℕ) : Type := Fin r0 → Fin K → Bool

/-- Generalized inner product `GIP_{r_0, K}(y) = ⨁_{j=1}^K ∏_{a=1}^{r_0} y_j^{(a)}`. -/
noncomputable def gip {r0 K : ℕ} (y : GIPInput r0 K) : Bool :=
  decide (((Finset.univ : Finset (Fin K)).filter fun j => ∀ a : Fin r0, y a j = true).card % 2 = 1)

/-- Sign `(-1)^b ∈ ℝ` for `b : Bool`. -/
def bitSign (b : Bool) : ℝ := if b then (-1 : ℝ) else 1

/-- Sign `(-1)^b ∈ ℂ` for `b : Bool`. -/
def bitSignC (b : Bool) : ℂ := if b then (-1 : ℂ) else 1

/-- Two-party inner product `IP_K(u, v) = ⨁_{j=1}^K u_j v_j`. -/
noncomputable def ip {K : ℕ} (u v : Fin K → Bool) : Bool :=
  decide (((Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ v j = true).card % 2 = 1)

/-- Global `r_0`-party lifted input on `N` blocks: `y_i = (y_i^{(1)}, ..., y_i^{(r_0)})`. -/
abbrev GlobalGIPInput (N r0 K : ℕ) : Type := Fin N → GIPInput r0 K

/-- Global two-party lifted input `(u, v) ∈ ({0, 1}^K)^N × ({0, 1}^K)^N`. -/
abbrev GlobalIPInput (N K : ℕ) : Type := (Fin N → Fin K → Bool) × (Fin N → Fin K → Bool)

/-- Omit player `a` from a single-block input `y : GIPInput r0 K`. -/
def omitPlayer {r0 K : ℕ} (a : Fin r0) (y : GIPInput r0 K) :
    { b : Fin r0 // b ≠ a } → Fin K → Bool :=
  fun b => y b.1

/-- Omit player `a`'s entire global block from `y : GlobalGIPInput N r0 K`. -/
def omitGlobalPlayer {N r0 K : ℕ} (a : Fin r0) (y : GlobalGIPInput N r0 K) :
    Fin N → { b : Fin r0 // b ≠ a } → Fin K → Bool :=
  fun i b => y i b.1

/-! ### 3. Semantic Block-Axioms and Full-Erasure Non-Monotone Semantic Frege Space -/

/-- A semantic block-constraint on `N` base blocks depending only on a finite set `vars ⊆ Fin N`. -/
structure SemanticBlockAxiom (N : ℕ) where
  vars : Finset (Fin N)
  pred : (Fin N → Bool) → Bool
  hdep : ∀ x x' : Fin N → Bool, (∀ i ∈ vars, x i = x' i) → pred x = pred x'

/-- Convert a base CNF clause `C` into its semantic block-constraint. -/
noncomputable def clauseBlockAxiom {N : ℕ} (C : Clause N) : SemanticBlockAxiom N where
  vars := clauseVars C
  pred := fun x => evalClause x C
  hdep x x' h := by
    simp only [evalClause]
    congr 1
    exact propext (exists_congr fun l => and_congr_right fun hl => by
      rw [h l.1 (Finset.mem_image_of_mem Prod.fst hl)])

/-- The lifted semantic block-constraint family `F ∘ g` for a base CNF `F`. -/
noncomputable def liftedCNFAxioms {N : ℕ} (F : CNF N) : Set (SemanticBlockAxiom N) :=
  clauseBlockAxiom '' (F : Set (Clause N))

/-- Evaluate a semantic block-constraint on a lifted input via block projection `lift`. -/
def SemanticBlockAxiom.evalLifted {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (A : SemanticBlockAxiom N) (y : Input) : Bool :=
  A.pred (lift y)

/-- A Boolean predicate `L : Input → Bool` is a Boolean combination of a finite pool of gates `G`. -/
def FactorsThrough {Input : Type*} (G : Finset (Input → Bool)) (L : Input → Bool) : Prop :=
  ∀ y₁ y₂ : Input, (∀ g ∈ G, g y₁ = g y₂) → L y₁ = L y₂

/-- A single legal transition of a full-erasure non-monotone semantic Frege refutation. -/
inductive FregeSpaceStep {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (Φ : Set (SemanticBlockAxiom N)) :
    Finset (SemanticBlockAxiom N) × Finset (Input → Bool) →
    Finset (SemanticBlockAxiom N) × Finset (Input → Bool) → Prop
  | download (A : SemanticBlockAxiom N) (hA : A ∈ Φ)
      (𝒜 : Finset (SemanticBlockAxiom N)) (𝒟 : Finset (Input → Bool)) :
      FregeSpaceStep lift Φ (𝒜, 𝒟) (insert A 𝒜, 𝒟)
  | eraseAxiom (𝒜 𝒜' : Finset (SemanticBlockAxiom N)) (𝒟 : Finset (Input → Bool))
      (hsub : 𝒜' ⊆ 𝒜) :
      FregeSpaceStep lift Φ (𝒜, 𝒟) (𝒜', 𝒟)
  | eraseDerived (𝒜 : Finset (SemanticBlockAxiom N)) (𝒟 𝒟' : Finset (Input → Bool))
      (hsub : 𝒟' ⊆ 𝒟) :
      FregeSpaceStep lift Φ (𝒜, 𝒟) (𝒜, 𝒟')
  | infer (𝒜 : Finset (SemanticBlockAxiom N)) (𝒟 : Finset (Input → Bool))
      (L : Input → Bool)
      (hsound : ∀ y : Input,
        (∀ A ∈ 𝒜, A.evalLifted lift y = true) →
        (∀ D ∈ 𝒟, D y = true) → L y = true) :
      FregeSpaceStep lift Φ (𝒜, 𝒟) (𝒜, insert L 𝒟)

/-- A full-erasure non-monotone semantic Frege refutation of lifted block-constraints `Φ`
    using a gate class `𝒞`, tracking download count `T_dl`, peak input-constraint space `s_ax`,
    and peak live gate pool `S_gate`. -/
structure FregeSpaceRefutation {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (Φ : Set (SemanticBlockAxiom N))
    (𝒞 : Set (Input → Bool)) where
  T : ℕ
  axMem : Fin (T + 1) → Finset (SemanticBlockAxiom N)
  derMem : Fin (T + 1) → Finset (Input → Bool)
  gatePool : Fin (T + 1) → Finset (Input → Bool)
  hinit_ax : axMem 0 = ∅
  hinit_der : derMem 0 = ∅
  hfinal : (fun _ : Input => false) ∈ derMem ⟨T, Nat.lt_succ_self T⟩
  hax_sub : ∀ t, ∀ A ∈ axMem t, A ∈ Φ
  hgates_mem : ∀ t, ∀ g ∈ gatePool t, g ∈ 𝒞
  hder_factors : ∀ t, ∀ L ∈ derMem t, FactorsThrough (gatePool t) L
  isDownload : Fin T → Bool
  hstep : ∀ t : Fin T,
    let st := (axMem ⟨t.1, by omega⟩, derMem ⟨t.1, by omega⟩)
    let st' := (axMem ⟨t.1 + 1, by omega⟩, derMem ⟨t.1 + 1, by omega⟩)
    FregeSpaceStep lift Φ st st' ∧
    (isDownload t = false → axMem ⟨t.1 + 1, by omega⟩ ⊆ axMem ⟨t.1, by omega⟩)

/-- Download count `T_dl` of a Frege space refutation. -/
noncomputable def FregeSpaceRefutation.downloadCount {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  (Finset.univ.filter fun t : Fin pf.T => pf.isDownload t = true).card

/-- Peak input-constraint space `s_ax = max_t |𝒜_t|`. -/
noncomputable def FregeSpaceRefutation.peakAxSpace {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.axMem t).card

/-- Peak live gate count `S_gate = max_t |G_t|`. -/
noncomputable def FregeSpaceRefutation.peakGateSpace {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool t).card

/-- Two-class variant of `FregeSpaceRefutation` for Part (b), tracking peak live `𝒞₁`
    (`LTF`) and `𝒞₂` (`lin_{ℤ_q}`) gate counts separately. -/
structure TwoClassFregeSpaceRefutation {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (Φ : Set (SemanticBlockAxiom N))
    (𝒞₁ 𝒞₂ : Set (Input → Bool)) where
  T : ℕ
  axMem : Fin (T + 1) → Finset (SemanticBlockAxiom N)
  derMem : Fin (T + 1) → Finset (Input → Bool)
  gatePool₁ : Fin (T + 1) → Finset (Input → Bool)
  gatePool₂ : Fin (T + 1) → Finset (Input → Bool)
  hinit_ax : axMem 0 = ∅
  hinit_der : derMem 0 = ∅
  hfinal : (fun _ : Input => false) ∈ derMem ⟨T, Nat.lt_succ_self T⟩
  hax_sub : ∀ t, ∀ A ∈ axMem t, A ∈ Φ
  hgates₁_mem : ∀ t, ∀ g ∈ gatePool₁ t, g ∈ 𝒞₁
  hgates₂_mem : ∀ t, ∀ g ∈ gatePool₂ t, g ∈ 𝒞₂
  hder_factors : ∀ t, ∀ L ∈ derMem t, FactorsThrough (gatePool₁ t ∪ gatePool₂ t) L
  isDownload : Fin T → Bool
  hstep : ∀ t : Fin T,
    let st := (axMem ⟨t.1, by omega⟩, derMem ⟨t.1, by omega⟩)
    let st' := (axMem ⟨t.1 + 1, by omega⟩, derMem ⟨t.1 + 1, by omega⟩)
    FregeSpaceStep lift Φ st st' ∧
    (isDownload t = false → axMem ⟨t.1 + 1, by omega⟩ ⊆ axMem ⟨t.1, by omega⟩)

noncomputable def TwoClassFregeSpaceRefutation.downloadCount {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ :=
  (Finset.univ.filter fun t : Fin pf.T => pf.isDownload t = true).card

noncomputable def TwoClassFregeSpaceRefutation.peakAxSpace {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.axMem t).card

noncomputable def TwoClassFregeSpaceRefutation.peakGateSpace₁ {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool₁ t).card

noncomputable def TwoClassFregeSpaceRefutation.peakGateSpace₂ {N : ℕ} {Input : Type*}
    {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool₂ t).card

/-! ### 4. Arbitrary-Size Mixed-Group Decision-DAG Refutations -/

/-- An arbitrary-size rooted decision-DAG refutation of `Φ` over gate class `𝒞` of depth `≤ depth`:
    nodes live in an arbitrary type `Node` (no size restriction), ranked by `rank : Node → ℕ`
    strictly decreasing along outgoing edges so the graph is acyclic with maximum root-to-leaf
    path length `≤ rank root ≤ depth`. Every leaf is labeled by a block-constraint `A ∈ Φ` falsified
    by every input reaching that leaf. -/
structure DecisionDAGRefutation {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (Φ : Set (SemanticBlockAxiom N))
    (𝒞 : Set (Input → Bool)) (depth : ℕ) where
  Node : Type u
  root : Node
  rank : Node → ℕ
  hroot : rank root ≤ depth
  /-- Each node is either a leaf labeled by a block-constraint `A ∈ Φ` or an internal query node
      with gate `g ∈ 𝒞` and two children `(childFalse, childTrue)`. -/
  kind : Node → SemanticBlockAxiom N ⊕ ((Input → Bool) × Node × Node)
  hleaf_mem : ∀ v A, kind v = Sum.inl A → A ∈ Φ
  hquery_mem : ∀ v g c0 c1, kind v = Sum.inr (g, c0, c1) →
    g ∈ 𝒞 ∧ rank c0 < rank v ∧ rank c1 < rank v
  /-- Soundness: following the DAG from `root` on any input `y` reaches a leaf whose
      block-constraint `A` is falsified by `y`. -/
  hsound : ∀ (y : Input), ∀ (v : Node),
    (∃ path : List Node,
      path.head? = some root ∧ path.getLast? = some v ∧
      ∀ idx (h : idx + 1 < path.length),
        ∃ g c0 c1, kind (path[idx]) = Sum.inr (g, c0, c1) ∧
          path[idx + 1] = if g y then c1 else c0) →
    ∀ A, kind v = Sum.inl A → A.evalLifted lift y = false

/-! ### 5. Multiparty Complex Cylinder-Norm and Group-Product Gate Classes `𝒢_D` -/

/-- Multiparty complex cylinder-norm `ν_{r_0}^ℂ(f)` on `({0, 1}^K)^{r_0}`. -/
noncomputable def nuC {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : ℝ :=
  sInf { B : ℝ |
    ∃ (M : ℕ) (c : Fin M → ℂ)
      (φ : Fin M → ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → ℂ),
      (∀ l a z, ‖φ l a z‖ ≤ 1) ∧
      (∀ y : GIPInput r0 K, f y = ∑ l : Fin M, c l * ∏ a : Fin r0, φ l a (omitPlayer a y)) ∧
      B = ∑ l : Fin M, ‖c l‖ }

/-- Uniform expectation over `GIPInput r0 K = ({0, 1}^K)^{r_0}`. -/
noncomputable def unifExpGIP {r0 K : ℕ} (f : GIPInput r0 K → ℂ) : ℂ :=
  ((Fintype.card (GIPInput r0 K) : ℂ)⁻¹) * ∑ y : GIPInput r0 K, f y

/-- Parameter `Λ(D, τ, r_0) := min(τ, √(D τ)) * D^{r_0 - 1}`. -/
noncomputable def lambdaParam (D τ r0 : ℕ) : ℝ :=
  min (τ : ℝ) (Real.sqrt ((D : ℝ) * (τ : ℝ))) * (D : ℝ) ^ (r0 - 1)

/-- Finite group `G` has maximum complex irreducible representation dimension `≤ D`. -/
def HasMaxIrrepDimLe (G : Type u) [Group G] [Fintype G] (D : ℕ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible],
    Module.finrank ℂ V ≤ D

/-- Group `G` (finite or infinite) is virtually abelian with a normal abelian subgroup `A ◁ G`
    of finite index `[G : A] ≤ D`. -/
def IsVirtuallyAbelianLe (G : Type u) [Group G] (D : ℕ) : Prop :=
  ∃ A : Subgroup G, A.Normal ∧ (∀ a b : A, a * b = b * a) ∧ 0 < A.index ∧ A.index ≤ D

/-- A single-block `r_0`-party `τ`-target group-product predicate over a group `G`:
    `1[g_1(y^{(-1)}) ⋯ g_{r_0}(y^{(-r_0)}) ∈ S]` with `|S| ≤ τ`. -/
def IsSingleBlockGrpProdGate {r0 K : ℕ} (G : Type u) [Group G] (τ : ℕ)
    (P : GIPInput r0 K → Bool) : Prop :=
  ∃ (g : ∀ a : Fin r0, ({ b : Fin r0 // b ≠ a } → Fin K → Bool) → G) (S : Finset G),
    S.card ≤ τ ∧
    ∀ y : GIPInput r0 K,
      P y = decide ((List.ofFn fun a : Fin r0 => g a (omitPlayer a y)).prod ∈ S)

/-- A single-block gate from `⋃_{G ∈ 𝒢_D} GrpProd_{r_0}^{(τ)} / G`. -/
def InSingleBlockGrpClassD (r0 K D τ : ℕ) (P : GIPInput r0 K → Bool) : Prop :=
  (∃ (G : Type u) (_ : Group G) (_ : Fintype G),
    HasMaxIrrepDimLe G D ∧ IsSingleBlockGrpProdGate G τ P) ∨
  (∃ (G : Type u) (_ : Group G),
    IsVirtuallyAbelianLe G D ∧ IsSingleBlockGrpProdGate G τ P)

/-- A global `r_0`-party `τ`-target group-product gate on `N` blocks over a group `G`:
    `1[g_1(y^{(-1)}) ⋯ g_{r_0}(y^{(-r_0)}) ∈ S]` with `|S| ≤ τ`. -/
def IsGlobalGrpProdGate {N r0 K : ℕ} (G : Type u) [Group G] (τ : ℕ)
    (P : GlobalGIPInput N r0 K → Bool) : Prop :=
  ∃ (g : ∀ a : Fin r0, (Fin N → { b : Fin r0 // b ≠ a } → Fin K → Bool) → G) (S : Finset G),
    S.card ≤ τ ∧
    ∀ y : GlobalGIPInput N r0 K,
      P y = decide ((List.ofFn fun a : Fin r0 => g a (omitGlobalPlayer a y)).prod ∈ S)

/-- Global gate class `⋃_{G ∈ 𝒢_D} GrpProd_{r_0}^{(τ)} / G` on `N` blocks. -/
def GlobalGrpClassD (N r0 K D τ : ℕ) : Set (GlobalGIPInput N r0 K → Bool) :=
  { P |
    (∃ (G : Type u) (_ : Group G) (_ : Fintype G),
      HasMaxIrrepDimLe G D ∧ IsGlobalGrpProdGate G τ P) ∨
    (∃ (G : Type u) (_ : Group G),
      IsVirtuallyAbelianLe G D ∧ IsGlobalGrpProdGate G τ P) }

/-- Sign-cell indicator of a list of gates `(g_j, b_j)`: `1[∀ j, g_j(y) = b_j]`. -/
noncomputable def signCellIndicator {Input : Type*}
    (cells : List ((Input → Bool) × Bool)) (y : Input) : ℂ :=
  if ∀ p ∈ cells, p.1 y = p.2 then 1 else 0

/-! ### 6. Unbounded-Weight Halfspaces, Mixed-Modulus Congruences, and Protocols -/

/-- Closed-form Greater-Than randomized communication bound
    `B_GT(m, δ') = ⌈log_2(m + 1)⌉ * (⌈log_2(⌈log_2(m + 1)⌉ / δ')⌉ + 1) + 1`. -/
noncomputable def bGT (m : ℕ) (δ' : ℝ) : ℕ :=
  let R : ℕ := Nat.clog 2 (m + 1)
  let r : ℕ := Nat.ceil (Real.logb 2 ((R : ℝ) / δ'))
  R * (r + 1) + 1

/-- Single-block unbounded-real-weight halfspace `1[a^⊤ u + b^⊤ v ≥ θ]`. -/
def IsSingleBlockHalfspace {K : ℕ} (g : (Fin K → Bool) → (Fin K → Bool) → Bool) : Prop :=
  ∃ (a b : Fin K → ℝ) (θ : ℝ),
    ∀ u v : Fin K → Bool,
      g u v = decide (θ ≤ (∑ j : Fin K, a j * (if u j then 1 else 0)) +
                          (∑ j : Fin K, b j * (if v j then 1 else 0)))

/-- Single-block linear congruence modulo `q ≤ Q`: `1[a^⊤ u + b^⊤ v ≡ c (mod q)]`. -/
def IsSingleBlockModCongruence {K : ℕ} (Q : ℕ)
    (g : (Fin K → Bool) → (Fin K → Bool) → Bool) : Prop :=
  ∃ (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧
    ∃ (a b : Fin K → ZMod q) (c : ZMod q),
      ∀ u v : Fin K → Bool,
        g u v = decide ((∑ j : Fin K, a j * (if u j then 1 else 0)) +
                        (∑ j : Fin K, b j * (if v j then 1 else 0)) = c)

/-- Global unbounded-real-weight halfspace class `LTF_{W=∞}` on `GlobalIPInput N K`. -/
def GlobalLTFClass (N K : ℕ) : Set (GlobalIPInput N K → Bool) :=
  { g | ∃ (a b : Fin N → Fin K → ℝ) (θ : ℝ),
    ∀ y : GlobalIPInput N K,
      g y = decide (θ ≤ (∑ i : Fin N, ∑ j : Fin K, a i j * (if y.1 i j then 1 else 0)) +
                        (∑ i : Fin N, ∑ j : Fin K, b i j * (if y.2 i j then 1 else 0))) }

/-- Global mixed-modulus linear congruence class `⋃_{q ≤ Q} lin_{ℤ_q}` on `GlobalIPInput N K`. -/
def GlobalModLinClass (N K Q : ℕ) : Set (GlobalIPInput N K → Bool) :=
  { g | ∃ (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧
    ∃ (a b : Fin N → Fin K → ZMod q) (c : ZMod q),
      ∀ y : GlobalIPInput N K,
        g y = decide ((∑ i : Fin N, ∑ j : Fin K, a i j * (if y.1 i j then 1 else 0)) +
                      (∑ i : Fin N, ∑ j : Fin K, b i j * (if y.2 i j then 1 else 0)) = c) }

/-- A deterministic two-party binary communication protocol tree on `U × V`. -/
inductive DetProtocol (U V : Type*) : ℕ → Type _
  | leaf (out : Bool) : DetProtocol U V 0
  | alice {d : ℕ} (msg : U → Bool) (c0 c1 : DetProtocol U V d) : DetProtocol U V (d + 1)
  | bob {d : ℕ} (msg : V → Bool) (c0 c1 : DetProtocol U V d) : DetProtocol U V (d + 1)

/-- Evaluate a deterministic two-party protocol on `(u, v)`. -/
def DetProtocol.eval {U V : Type*} : ∀ {d : ℕ}, DetProtocol U V d → U → V → Bool
  | _, .leaf out, _, _ => out
  | _, .alice msg c0 c1, u, v => if msg u then c1.eval u v else c0.eval u v
  | _, .bob msg c0 c1, u, v => if msg v then c1.eval u v else c0.eval u v

/-- Existence of a public-coin two-party protocol exchanging at most `B` bits with
    pointwise error `≤ δ'` for `G : U → V → Bool`. -/
def HasPublicCoinProtocol {U V : Type*} (G : U → V → Bool) (B : ℕ) (δ' : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (d : ℕ), d ≤ B ∧
    ∃ (P : Ω → DetProtocol U V d),
      ∀ (u : U) (v : V),
        (((Finset.univ.filter fun ω : Ω => (P ω).eval u v ≠ G u v).card : ℝ) /
          (Fintype.card Ω : ℝ)) ≤ δ'

/-- Uniform real expectation over `{0, 1}^K × {0, 1}^K`. -/
noncomputable def unifExpIP {K : ℕ} (f : (Fin K → Bool) → (Fin K → Bool) → ℝ) : ℝ :=
  ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹) *
    ∑ u : Fin K → Bool, ∑ v : Fin K → Bool, f u v

/-! ### 7. Expander `Tseitin_2` Encodings and Space-Tracked Syntactic `PC / 𝔽_2` -/

/-- Bundled vertex-parity semantic block-constraint `P_v : ⨁_{e ∋ v} x_e = σ(v)` on `EdgeType G`,
    indexed via an equivalence `eEquiv : EdgeType G ≃ Fin N`. -/
noncomputable def tseitinVertexAxiom {V : Type*} [Fintype V] {N : ℕ}
    (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N) (σ : V → Bool) (v : V) :
    SemanticBlockAxiom N where
  vars := (incidentEdges G v).image eEquiv
  pred := fun x =>
    decide (((incidentEdges G v).filter fun e => x (eEquiv e) = true).card % 2 =
      if σ v then 1 else 0)
  hdep x x' h := by
    have hfilt : (incidentEdges G v).filter (fun e => x (eEquiv e) = true) =
        (incidentEdges G v).filter (fun e => x' (eEquiv e) = true) := by
      refine Finset.filter_congr fun e he => ?_
      rw [h (eEquiv e) (Finset.mem_image_of_mem eEquiv he)]
    simp only [hfilt]

/-- Set of bundled vertex-parity semantic block-axioms for `Tseitin_2(G, σ)`. -/
noncomputable def tseitinParityAxiomSet {V : Type*} [Fintype V] {N : ℕ}
    (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N) (σ : V → Bool) :
    Set (SemanticBlockAxiom N) :=
  Set.range (tseitinVertexAxiom G eEquiv σ)

/-- Algebraic lifted `GIP_{r_0, K}` vertex-parity polynomial over `𝔽_2`:
    `P_v(y) = ∑_{e ∋ v} ∑_{j=1}^K ∏_{a=1}^{r_0} y_{e, a, j} - σ(v) ∈ 𝔽_2[y]`. -/
noncomputable def tseitinGIPPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : V → Bool) (r0 K : ℕ) (v : V) :
    MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2) :=
  (∑ e ∈ incidentEdges G v, ∑ j : Fin K, ∏ a : Fin r0, MvPolynomial.X (e, a, j)) -
    MvPolynomial.C (if σ v then (1 : ZMod 2) else 0)

/-- A single step of a space-tracked syntactic `PC / 𝔽_2` derivation. -/
inductive PCMod2SpaceStep {X : Type*} (ℱ : Set (MvPolynomial X (ZMod 2))) :
    Finset (MvPolynomial X (ZMod 2)) → Finset (MvPolynomial X (ZMod 2)) → ℕ → Prop
  | download (M : Finset (MvPolynomial X (ZMod 2))) (f : MvPolynomial X (ZMod 2)) (hf : f ∈ ℱ) :
      PCMod2SpaceStep ℱ M (insert f M) f.support.card
  | erase (M M' : Finset (MvPolynomial X (ZMod 2))) (hsub : M' ⊆ M) :
      PCMod2SpaceStep ℱ M M' 0
  | addLine (M : Finset (MvPolynomial X (ZMod 2))) (p q : MvPolynomial X (ZMod 2))
      (hp : p ∈ M) (hq : q ∈ M) :
      PCMod2SpaceStep ℱ M (insert (p + q) M) (p + q).support.card
  | mulVar (M : Finset (MvPolynomial X (ZMod 2))) (x : X) (p : MvPolynomial X (ZMod 2))
      (hp : p ∈ M) :
      PCMod2SpaceStep ℱ M (insert (MvPolynomial.X x * p) M) (MvPolynomial.X x * p).support.card

/-- A space-tracked syntactic `PC / 𝔽_2` refutation of `ℱ`, recording degree, line space,
    and total monomial occurrences across all written lines. -/
structure PCMod2SpaceRefutation {X : Type*} (ℱ : Set (MvPolynomial X (ZMod 2))) where
  T : ℕ
  mem : Fin (T + 1) → Finset (MvPolynomial X (ZMod 2))
  stepOccs : Fin T → ℕ
  hinit : mem 0 = ∅
  hfinal : (1 : MvPolynomial X (ZMod 2)) ∈ mem ⟨T, Nat.lt_succ_self T⟩
  hstep : ∀ t : Fin T,
    PCMod2SpaceStep ℱ (mem ⟨t.1, by omega⟩) (mem ⟨t.1 + 1, by omega⟩) (stepOccs t)

/-- Degree of a space-tracked `PC / 𝔽_2` refutation. -/
noncomputable def PCMod2SpaceRefutation.deg {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))}
    (pf : PCMod2SpaceRefutation ℱ) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.mem t).sup MvPolynomial.totalDegree

/-- Peak line space of a space-tracked `PC / 𝔽_2` refutation. -/
noncomputable def PCMod2SpaceRefutation.lineSpace {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))}
    (pf : PCMod2SpaceRefutation ℱ) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.mem t).card

/-- Total monomial occurrences of a space-tracked `PC / 𝔽_2` refutation. -/
def PCMod2SpaceRefutation.monomialOccs {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))}
    (pf : PCMod2SpaceRefutation ℱ) : ℕ :=
  ∑ t : Fin pf.T, pf.stepOccs t

end ProofComplexity.FregeSpace

/-! ### Headline Paper Statements (Theorems 1.1–1.4) -/

open scoped Classical

namespace ProofComplexity.Paper

open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace

universe u

/-- **Theorem 1.1(1), part 1 (All-field matrix-projector soundness):**
    Over every field `F` (including `char F = 2`), the system
    `F_proj := {x^2 - x, y^2 - y, (xy - yx)z - 1} ⊂ F⟨x, y, z⟩` obeys
    `deg_{PC/F}((F_proj)_comm) = 0` and `deg_{NCPC^{2-sided}/F}(F_proj) = ∞`. -/
theorem thm_1_1_1_proj_soundness (F : Type u) [Field F] :
    pcRefutationDeg (abelianizeSet F (F_proj F)) = 0 ∧
    ncpcDeg .twoSided (F_proj F) = ⊤ := by
  sorry

/-- **Theorem 1.1(1), part 2a (Exact commutator simulation degree):**
    For any field `F`, `n : ℕ`, finite input polynomial set `ℱ ⊂ F⟨x_1, ..., x_n⟩`, and `D ≥ 2`
    with `max_{A ∈ ℱ} deg(A) ≤ D` and `deg_{PC/F}(ℱ_comm) = D`, we have
    `deg_{NCPC^{2-sided}/F}(ℱ ∪ 𝒞_n) = D`. -/
theorem thm_1_1_1_commutator_sim_deg (F : Type u) [Field F] (n : ℕ)
    (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ) (hD : 2 ≤ D)
    (hmax : ∀ A ∈ ℱ, ncDeg A ≤ D)
    (hpc : pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D) :
    ncpcDeg .twoSided ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n) = D := by
  sorry

/-- **Theorem 1.1(1), part 2b (Exact commutator simulation monomial-sum size):**
    There exists an absolute constant `C` such that for any field `F`, `n : ℕ`,
    finite input polynomial set `ℱ ⊂ F⟨x_1, ..., x_n⟩`, `D ≥ 2` with `max_{A ∈ ℱ} deg(A) ≤ D`,
    any degree-`≤ D` `PC/F` refutation `pf` of `ℱ_comm` (with `L_pc` lines and `S_occ`
    total monomial occurrences), and any subset `ℱ_used ⊆ ℱ` whose abelianization covers
    the axioms used by `pf` (with `S_ax := ∑_{A ∈ ℱ_used} |A|_mon`), there is an
    `NCPC^{2-sided}/F` refutation `pf'` of `ℱ ∪ 𝒞_n` of exact degree `D` and total
    monomial-sum size
    `≤ C * (D^3 (S_occ + S_ax) + (S_occ + S_ax) log(S_occ + S_ax + 2) + L_pc)`. -/
theorem thm_1_1_1_commutator_sim_size :
    ∃ C : ℕ, ∀ (F : Type u) [Field F] (n : ℕ)
      (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ),
      2 ≤ D →
      (∀ A ∈ ℱ, ncDeg A ≤ D) →
      pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D →
      ∀ (pf : PCRefutation (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n))))),
        pf.deg ≤ D →
        ∀ (ℱ_used : Finset (FreeAssocRing F (Fin n))),
          ℱ_used ⊆ ℱ →
          pf.usedAxioms ⊆ abelianizeSet F (↑ℱ_used : Set (FreeAssocRing F (Fin n))) →
          let S_occ := pf.monomialSize
          let S_ax := ℱ_used.sum ncMonomialCount
          let L_pc := pf.numLines
          ∃ pf' : NCPCRefutation .twoSided
              ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n),
            pf'.deg = D ∧
            (pf'.monomialSize : ℝ) ≤ (C : ℝ) *
              ((D : ℝ) ^ 3 * ((S_occ + S_ax : ℕ) : ℝ) +
               ((S_occ + S_ax : ℕ) : ℝ) * Real.log ((S_occ + S_ax + 2 : ℕ) : ℝ) +
               (L_pc : ℝ)) := by
  sorry

/-- **Theorem 1.1(2), part 1 (Left vs. right dichotomy on `{xy - 1, y}`):**
    Over every field `F`, on `{xy - 1, y}`,
    `deg_{NCNS^left} = deg_{NCPC^left} = 2` and `deg_{NCPC^right} = ∞`. -/
theorem thm_1_1_2_xy_dichotomy (F : Type u) [Field F] :
    ncnsLeftDeg (F_xy F) = 2 ∧
    ncpcDeg .left (F_xy F) = 2 ∧
    ncpcDeg .right (F_xy F) = ⊤ := by
  sorry

/-- **Theorem 1.1(2), part 2 (Two-sided vs. one-sided dichotomy on `{xyz - 1, y}`):**
    Over every field `F`, on `{xyz - 1, y}`,
    `deg_{NCNS^{2-sided}} = deg_{NCPC^{2-sided}} = 3` and
    `deg_{NCPC^left} = deg_{NCPC^right} = ∞`. -/
theorem thm_1_1_2_xyz_dichotomy (F : Type u) [Field F] :
    ncnsTwoSidedDeg (F_xyz F) = 3 ∧
    ncpcDeg .twoSided (F_xyz F) = 3 ∧
    ncpcDeg .left (F_xyz F) = ⊤ ∧
    ncpcDeg .right (F_xyz F) = ⊤ := by
  sorry

/-- **Theorem 1.1(2), part 3 (Dynamic vs. static degree dichotomy on `ℱ_d^(n)`):**
    Over every field `F`, for all `d ≥ 2` and `n ≥ 1`, on `ℱ_d^(n)`,
    `deg_{NCPC^left} = deg_{NCPC^{2-sided}} = d` and
    `deg_{NCNS^left} = deg_{NCNS^{2-sided}} = (d - 1) * n + 1`. -/
theorem thm_1_1_2_chain_dichotomy (F : Type u) [Field F] (d n : ℕ)
    (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ncpcDeg .left (F_chain F d n) = d ∧
    ncpcDeg .twoSided (F_chain F d n) = d ∧
    ncnsLeftDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) ∧
    ncnsTwoSidedDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) := by
  sorry

/-- **Theorem 1.1(3), upper bound (Dynamic `NCPC^left/R` on `ℱ_{exp,k}^(n)`):**
    There is an absolute constant `C` such that for every nonzero unital associative
    ring `R`, every `k ≥ 2`, and every `n ≥ 1`, dynamic `NCPC^left/R` refutes
    `ℱ_{exp,k}^(n)` in exact degree `2` (matching `ncpcDeg .left = 2`),
    `(2k + 1)n + 3` lines, and `≤ C * k^2 * n` total monomials. -/
theorem thm_1_1_3_dynamic_upper :
    ∃ C : ℕ, ∀ (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ),
      2 ≤ k → 1 ≤ n →
      ncpcDeg .left (F_exp R k n) = 2 ∧
      ∃ pf : NCPCRefutation .left (F_exp R k n),
        pf.deg = 2 ∧
        pf.numLines = (2 * k + 1) * n + 3 ∧
        pf.monomialSize ≤ C * k ^ 2 * n := by
  sorry

/-- **Theorem 1.1(3), lower bound and tightness (Static `NCNS^{2-sided}/R` on `ℱ_{exp,k}^(n)`):**
    For every nonzero unital associative ring `R`, every `k ≥ 2`, and every `n ≥ 1`:
    (i) every full two-sided `NCNS^{2-sided}/R` refutation `pf` of `ℱ_{exp,k}^(n)` has
        collected degree `≥ n + 1` and satisfies
        `∑_{r=1}^{M_0} |L_{0,r}|_mon ≥ |⋃_{r=1}^{M_0} supp(L_{0,r})| ≥ k^n`;
    (ii) both bounds are simultaneously attained by a refutation `pf₀` with
        `pf₀.deg = n + 1` and `∑ |L_{0,r}|_mon = k^n` (so `ncnsTwoSidedDeg = n + 1`). -/
theorem thm_1_1_3_static_lower (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ)
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ pf : NCNSTwoSidedRefutation (F_exp R k n),
      n + 1 ≤ pf.deg ∧
      k ^ n ≤ (x0LeftSupportUnion pf).card ∧
      (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf) ∧
    (∃ pf₀ : NCNSTwoSidedRefutation (F_exp R k n),
      pf₀.deg = n + 1 ∧ x0LeftMonomialSum pf₀ = k ^ n) ∧
    ncnsTwoSidedDeg (F_exp R k n) = (n + 1 : ℕ) := by
  sorry

/-- **Theorem 1.4(a) (Connected three-regime classification on `C_{2m+1} □ Q_d`):**
    For all `m ≥ 1` and `d ≥ 2`, on `H = C_{2m+1} □ Q_d`:
    - `H` is connected,
    - `β_C = 2^d (2d(2m + 1) + 8m)`,
    - `β_Q = 2^d (2m + 1) (2d + 2 + 2 cos(π / (2m + 1)))` (attained by 1-qubit-per-party
      observables on `|Φ^+⟩`),
    - additive gap `β_Q - β_C ≥ 2^d` (and `> 2 · 2^d` for `m ≥ 2`),
    - complete three-regime phase diagram:
      `γ < β_C → d_NCSoS = ∞ ∧ d_SoS = ∞`;
      `β_C ≤ γ < β_Q → d_NCSoS = ∞ ∧ d_SoS = 4`;
      `γ ≥ β_Q → d_NCSoS = 2 ∧ d_SoS = 2`. -/
theorem thm_1_4_a_cycle_hypercube (m d : ℕ) (hm : 1 ≤ m) (hd : 2 ≤ d) :
    let H := boxProd (oddCycleGraph m) (hypercubeGraph d)
    let bC : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) * (2 * (m : ℝ) + 1) + 8 * (m : ℝ))
    let bQ : ℝ := (2 : ℝ) ^ d * (2 * (m : ℝ) + 1) *
      (2 * (d : ℝ) + 2 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    H.Connected ∧
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 : ℝ) ^ d ≤ bQ - bC ∧
    (2 ≤ m → 2 * (2 : ℝ) ^ d < bQ - bC) ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by
  sorry

/-- **Theorem 1.4(b) (Four-regime growing-degree classification on `C_{2m+1} □ K_{2s+1}`):**
    For all `m ≥ 1` and `s ≥ 2`, unconditionally from Lean's standard axioms, on
    `H = C_{2m+1} □ K_{2s+1}`:
    - `H` is connected,
    - `β_C = 4s(s+1)(2m+1) + 8(2s+1)m`, `β_* = β_C + 2m + 1`,
      `β_Q = (2s+1)(2m+1)(2s + 3 + 2 cos(π/(2m+1)))` (attained by 1-qubit-per-party
      observables on `|Φ^+⟩`),
    - `β_Q - β_C ≥ 2m + 2s + 2` (so Regime 3 width `β_Q - β_* ≥ 2s + 1`),
    - complete four-regime phase diagram:
      `γ < β_C → d_NCSoS = ∞ ∧ d_SoS = ∞`;
      `β_C ≤ γ < β_* → d_NCSoS = ∞ ∧ d_SoS = 2s + 2`;
      `β_* ≤ γ < β_Q → d_NCSoS = ∞ ∧ d_SoS = 4`;
      `γ ≥ β_Q → d_NCSoS = 2 ∧ d_SoS = 2`. -/
theorem thm_1_4_b_cycle_clique (m s : ℕ) (hm : 1 ≤ m) (hs : 2 ≤ s) :
    let H := boxProd (oddCycleGraph m) (oddCliqueGraph s)
    let bC : ℝ := 4 * (s : ℝ) * ((s : ℝ) + 1) * (2 * (m : ℝ) + 1) +
      8 * (2 * (s : ℝ) + 1) * (m : ℝ)
    let bStar : ℝ := bC + (2 * (m : ℝ) + 1)
    let bQ : ℝ := (2 * (s : ℝ) + 1) * (2 * (m : ℝ) + 1) *
      (2 * (s : ℝ) + 3 + 2 * Real.cos (Real.pi / (2 * (m : ℝ) + 1)))
    H.Connected ∧
    betaC H = bC ∧
    betaQ H = bQ ∧
    (∃ S : QuantumStrategy _, IsOneQubitPhiPlus S ∧ S.val H = bQ) ∧
    (2 * (m : ℝ) + 2 * (s : ℝ) + 2) ≤ bQ - bC ∧
    (2 * (s : ℝ) + 1) ≤ bQ - bStar ∧
    (∀ γ : ℝ, γ < bC → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ⊤) ∧
    (∀ γ : ℝ, bC ≤ γ → γ < bStar → dNCSoS H γ = ⊤ ∧ dCSoS H γ = ((2 * s + 2 : ℕ) : WithTop ℕ)) ∧
    (∀ γ : ℝ, bStar ≤ γ → γ < bQ → dNCSoS H γ = ⊤ ∧ dCSoS H γ = 4) ∧
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by
  sorry

/-- **Theorem 1.3(a), part 1 (Simplex LICQ and explicit degree-3 Archimedean witness):**
    For every `n ≥ 2`, the standard simplex `Δ_n` satisfies LICQ at every point and its
    Putinar quadratic module `M(Δ_n)` is explicitly Archimedean at degree `3`:
    `n - ‖x‖_2^2 ∈ M_3(Δ_n)`. -/
theorem thm_1_3_a_archimedean (n : ℕ) (hn : 2 ≤ n) :
    SimplexLICQ n ∧
    InPutinarModule n 3 (MvPolynomial.C (n : ℝ) - ∑ i : Fin n, (MvPolynomial.X i) ^ 2) := by
  sorry

/-- **Theorem 1.3(a), part 2 (`D_Kriv = D_Schm = D_Sten = 2`):**
    For every `n ≥ 2` and every `ε ≥ 0`, the polynomial `f_ε(x) = x_1 x_2 + ε` on `Δ_n`
    satisfies `D_Kriv(f_ε; Δ_n) = D_Schm(f_ε; Δ_n) = D_Sten(f_ε; Δ_n) = 2`. -/
theorem thm_1_3_a_upper_deg2 (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) :
    dKrivine n (simplexTestPoly n hn ε) = 2 ∧
    dSchmudgen n (simplexTestPoly n hn ε) = 2 ∧
    dStengle n (simplexTestPoly n hn ε) = 2 := by
  sorry

/-- **Theorem 1.3(a), part 3 (`D_Put(x_1 x_2; Δ_n) = ∞`):**
    For every `n ≥ 2`, `x_1 x_2` admits no Putinar certificate of any finite degree on `Δ_n`. -/
theorem thm_1_3_a_putinar_eps0 (n : ℕ) (hn : 2 ≤ n) :
    dPutinar n (simplexTestPoly n hn 0) = ⊤ := by
  sorry

/-- **Theorem 1.3(a), part 4 (`D_Put(x_1 x_2 + ε; Δ_n) > 1 / (8 ε^{1/4})`):**
    For every `n ≥ 2` and every `ε ∈ (0, 1]`, unconditionally from Lean's standard axioms,
    every degree-`D` Putinar certificate for `x_1 x_2 + ε` on `Δ_n` satisfies
    `D > 1 / (8 ε^{1/4})`. -/
theorem thm_1_3_a_putinar_lower
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ D : ℕ, InPutinarModule n D (simplexTestPoly n hn ε) →
      1 / (8 * ε ^ ((1 : ℝ) / 4)) < (D : ℝ) := by
  sorry

/-- **Theorem 1.3(b) — KYP passive-control spectrahedron instantiation:**
    For `d ≥ 2`, `r ≥ 1`, `α > 0`, and `A + A^⊤ ⪯ -2α I_d`, the KYP spectrahedron
    `𝒦_KYP(A, B)` is compact, its readout `t_KYP(P, C, D) = 2 D_{1,1} - 1` maps into `[-1, 1]`
    and attains `±1` at feasible endpoints, and the linear-degree Matrix-Putinar and Full
    Matrix-Schmüdgen lower bounds of Lemma 4.1 hold on `(𝒦_KYP(A, B))^M`. -/
theorem thm_1_3_b_kyp
    (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (α : ℝ) (hα : 0 < α)
    (hA : (-(A.transpose + A) - (2 * α) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    let S := kypSpectrahedron A B
    let t := kypReadout d r hr
    IsCompact S.feasible ∧
    (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
    (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      Even (Fintype.card V) → 4 ≤ Fintype.card V →
      ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
      (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
      ∀ (ε : ℝ), 0 < ε →
        let F := tseitinMatrixPoly G t σ Av
        (∀ X : EdgeType G → (KYPIdx d r → ℝ), (∀ e, X e ∈ S.feasible) →
          (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
          ¬ HasMatrixPutinarCert S m R F ε) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  sorry

/-- **Theorem 1.3(b) — Discrete-time LQR algebraic Riccati spectrahedron instantiation:**
    For `d ≥ 2`, `r ≥ 1`, `‖A‖_2 < 1`, and `Q, R_0 ≻ 0`, the naturally compact Riccati
    spectrahedron `ℛ_Ric(A, B, Q, R_0)` admits an SPD Riccati fixed point `P_* ≻ 0` such that
    `t_Ric(P) = (2 / Tr(P_*)) Tr(P) - 1` maps into `[-1, 1]` and attains `±1` at feasible
    endpoints, and the linear-degree Matrix-Putinar and Full Matrix-Schmüdgen lower bounds of
    Lemma 4.1 hold on `(ℛ_Ric(A, B, Q, R_0))^M`. -/
theorem thm_1_3_b_riccati
    (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
    (hA : HasOpTwoNormLtOne A) (hQ : Q.PosDef) (hR0 : R0.PosDef) :
    let S := riccatiSpectrahedron A B Q R0 hQ.isHermitian hR0.isHermitian
    IsCompact S.feasible ∧
    ∃ Pstar : Matrix (Fin d) (Fin d) ℝ,
      IsRiccatiFixedPoint A B Q R0 Pstar ∧
      0 < Pstar.trace ∧
      let t := riccatiReadout Pstar
      (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
      (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
        Even (Fintype.card V) → 4 ≤ Fintype.card V →
        ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
        ∀ (σ : V → Bool), IsOddCharge σ →
        ∀ (m : ℕ), 1 ≤ m →
        ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
        (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
        ∀ (ε : ℝ), 0 < ε →
          let F := tseitinMatrixPoly G t σ Av
          (∀ X : EdgeType G → (SymIdx d → ℝ), (∀ e, X e ∈ S.feasible) →
            (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
            ¬ HasMatrixPutinarCert S m R F ε) ∧
          (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  sorry

/-- **Theorem 1.3(b) — Fiedler algebraic-connectivity spectrahedron instantiation:**
    For `d ≥ 3` and `μ ∈ (0, d - 2]`, the Fiedler spectrahedron `ℱ_Fied,d(μ)` is compact,
    its readout `t_Fied(w) = 2 w_{1,2} - 1` maps into `[-1, 1]` and attains `±1` at feasible
    endpoints, and the linear-degree Matrix-Putinar and Full Matrix-Schmüdgen lower bounds of
    Lemma 4.1 hold on `(ℱ_Fied,d(μ))^M`. -/
theorem thm_1_3_b_fiedler
    (d : ℕ) (hd : 3 ≤ d) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ (d : ℝ) - 2) :
    let S := fiedlerSpectrahedron d μ
    let t := fiedlerReadout d hd
    IsCompact S.feasible ∧
    (∀ X ∈ S.feasible, -1 ≤ t.eval X ∧ t.eval X ≤ 1) ∧
    (∃ Xpos Xneg, Xpos ∈ S.feasible ∧ Xneg ∈ S.feasible ∧ t.eval Xpos = 1 ∧ t.eval Xneg = -1) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
      Even (Fintype.card V) → 4 ≤ Fintype.card V →
      ∀ (η : ℝ), IsEdgeExpander G η → 4 < (η / 3) * (Fintype.card V : ℝ) →
      ∀ (σ : V → Bool), IsOddCharge σ →
      ∀ (m : ℕ), 1 ≤ m →
      ∀ (Av : V → Matrix (Fin m) (Fin m) ℝ) (lam0 : ℝ), 0 < lam0 →
      (∀ v : V, (Av v).PosDef ∧ (Av v - lam0 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) →
      ∀ (ε : ℝ), 0 < ε →
        let F := tseitinMatrixPoly G t σ Av
        (∀ X : EdgeType G → (StrictUpperIdx d → ℝ), (∀ e, X e ∈ S.feasible) →
          (tseitinMatrixEval G t σ Av X - (2 * lam0) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 6) * (Fintype.card V : ℝ) →
          ¬ HasMatrixPutinarCert S m R F ε) ∧
        (∀ R : ℕ, 1 ≤ R → (R : ℝ) < (η / 12) * (Fintype.card V : ℝ) →
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by
  sorry

/-- **Theorem 1.2(a) (Non-abelian finite & infinite virtually-abelian group-product Frege):**
    For `r_0 = d + 1 ≥ 2`, `D ≥ 1`, `τ ≥ 1`, `Λ = min(τ, √(Dτ)) D^d`, and `K ≥ 2^d`:
    (1) Every full-erasure non-monotone semantic Frege refutation of `F ∘ GIP_{d+1, K}` over
        `⋃_{G ∈ 𝒢_D} GrpProd_{d+1}^{(τ)} / G` satisfies either `s_ax w_0 > D_AD` or
        `12 w_0 T_dl (2Λ + 1)^{S_grp} (1 - 2^{-d})^{K / 2^d} ≥ 1`.
    (2) Every arbitrary-size mixed-group decision-DAG refutation of `F ∘ GIP_{d+1, K}` has
        depth `d_grp ≥ K / (4^d ln(2(Λ + 1)))`.
    (3) On any connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ GIP_{d+1, K}` with
        `N = |E| ≥ 6` and `K = 4^{d+1} N`, setting `D_AD = ⌈2 η N / 9⌉ - 1`:
        (i) every `T_dl ≤ 2^N` refutation obeys `s_ax · 3 > D_AD` or
            `S_grp > 3N / log_2(2Λ + 1)`;
        (ii) every decision-DAG refutation has depth `≥ K / (4^d ln(2(Λ + 1)))`;
        (iii) syntactic `PC / 𝔽_2` refutes the lifted vertex-parity polynomials in degree
            `≤ d + 1`, line space `≤ 3`, and `≤ 4 K N^2 + 2 N` (`O_d(N^3)`) monomial occurrences. -/
theorem thm_1_2_a_group_frege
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
  sorry

/-- **Theorem 1.2(a) (`D = 1` covers all degree-`≤ d` abelian polynomial-equality gates):**
    For `r_0 = d + 1 ≥ 2`, `N`, `K`, every finite or infinite abelian group `(A, +)`, every
    degree-`≤ d` multilinear polynomial `P` over `A`, and every target `c : A`, the equality
    gate `1[P(y) = c]` belongs to `GlobalGrpClassD N (d + 1) K 1 1`. -/
theorem thm_1_2_a_abelian_poly_gate (d N K : ℕ) (hd : 1 ≤ d)
    (A : Type u) [AddCommGroup A]
    (coeff : Finset (Fin N × Fin (d + 1) × Fin K) → A) (c : A) :
    let monomials := (Finset.univ : Finset (Fin N × Fin (d + 1) × Fin K)).powerset.filter
      (fun T => T.card ≤ d)
    let P : GlobalGIPInput N (d + 1) K → Bool := fun y =>
      decide ((∑ T ∈ monomials, if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) = c)
    P ∈ GlobalGrpClassD.{u} N (d + 1) K 1 1 := by
  sorry

/-- **Theorem 1.2(b) (Unbounded-real-weight halfspaces plus mixed-modulus congruences):**
    For every `K ≥ 1` and `Q ≥ 2`:
    (1) Every full-erasure non-monotone semantic Frege refutation of `F ∘ IP_K` over
        `LTF_{W=∞} ∪ ⋃_{q ≤ Q} lin_{ℤ_q}` satisfies either `s_ax w_0 > D_AD` or
        `2 B_LTF + 2 S_lin ⌈log_2 Q⌉ + 2 log_2(8 w_0 T_dl) > K`.
    (2) On any connected `3`-regular `η`-edge-expander `Tseitin_2 ∘ IP_K` (`N = |E| ≥ 6`),
        the exact same closed-form trade-off holds with `w_0 = 3` and
        `D_AD = ⌈2 η N / 9⌉ - 1`, whereas syntactic `PC / 𝔽_2` refutes the lifted
        vertex-parity polynomials in degree `≤ 2` and line space `≤ 3`. -/
theorem thm_1_2_b_ltf_frege (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q) :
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
  sorry

/-- **Theorem 1.2(b), asymptotic specialization (`Q = N^b`, `K = ⌈C N (log_2 N)^2⌉`, `T_dl ≤ N^a`):**
    For all `a : ℕ`, `b ≥ 1`, `η > 0`, and `C > 0`, there exist `c > 0` and `N₀ ≥ 6` such that
    for every connected `3`-regular `η`-edge-expander `G` with `N ≥ N₀` edges, odd charge `σ`,
    `Q = N^b`, and `K = ⌈C N (log_2 N)^2⌉`, every polynomial-download (`T_dl ≤ N^a`) refutation
    of `Tseitin_2 ∘ IP_K` satisfies either `s_ax ≥ c N` or
    `S_LTF (log_2 N)^2 + S_lin log_2 N ≥ c N (log_2 N)^2` (in particular, `S_LTF ≥ (c/2) N`
    whenever `S_lin ≤ (c/2) N log_2 N`). -/
theorem thm_1_2_b_ltf_asymptotic
    (a b : ℕ) (hb : 1 ≤ b) (η C : ℝ) (hη : 0 < η) (hC : 0 < C) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 6 ≤ N₀ ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) →
        IsEdgeExpander G η →
        ∀ (σ : V → Bool), IsOddCharge σ →
        ∀ (N : ℕ), N₀ ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
          let Q := N ^ b
          let K := Nat.ceil (C * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2)
          ∀ pf : TwoClassFregeSpaceRefutation
              (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i))
              (tseitinParityAxiomSet G eEquiv σ) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
            (pf.downloadCount : ℝ) ≤ (N : ℝ) ^ a →
            c * (N : ℝ) ≤ (pf.peakAxSpace : ℝ) ∨
            (c * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 ≤
                (pf.peakGateSpace₁ : ℝ) * (Real.logb 2 (N : ℝ)) ^ 2 +
                (pf.peakGateSpace₂ : ℝ) * Real.logb 2 (N : ℝ) ∧
              ((pf.peakGateSpace₂ : ℝ) ≤ (c / 2) * (N : ℝ) * Real.logb 2 (N : ℝ) →
                (c / 2) * (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ))) := by
  sorry

end ProofComplexity.Paper
