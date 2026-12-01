/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import ProofComplexity.Defs.NonCommAlgebra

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
