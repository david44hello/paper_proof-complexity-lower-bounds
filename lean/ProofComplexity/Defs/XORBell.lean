/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import ProofComplexity.Defs.NonCommAlgebra
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span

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
