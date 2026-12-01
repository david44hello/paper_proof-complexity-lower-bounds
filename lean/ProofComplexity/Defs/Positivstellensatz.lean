/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.WithBot
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Compactness.Compact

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
  simp [symBasisMat, Matrix.conjTranspose_apply, or_comm, and_comm]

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
