/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.Basic
import Mathlib.Order.WithBot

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
    simpa using this steps []
  intro l
  induction l with
  | nil => intro init; simp
  | cons s rest ih =>
    intro init
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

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
    simpa using this steps []
  intro l
  induction l with
  | nil => intro init; simp
  | cons s rest ih =>
    intro init
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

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
