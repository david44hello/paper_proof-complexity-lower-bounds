/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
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
open scoped Classical
namespace ProofComplexity.NonComm
abbrev FreeAssocRing (R X : Type*) [Semiring R] := MonoidAlgebra R (FreeMonoid X)
noncomputable def ncVar (R : Type*) [Semiring R] {X : Type*} (x : X) : FreeAssocRing R X := MonoidAlgebra.single (FreeMonoid.of x) (1 : R)
def wordDeg {X : Type*} (w : FreeMonoid X) : ℕ := (FreeMonoid.toList w).length
noncomputable def ncSupport {R X : Type*} [Semiring R] (p : FreeAssocRing R X) : Finset (FreeMonoid X) := p.coeff.support
noncomputable def ncMonomialCount {R X : Type*} [Semiring R] (p : FreeAssocRing R X) : ℕ := (ncSupport p).card
noncomputable def ncDeg {R X : Type*} [Semiring R] (p : FreeAssocRing R X) : ℕ := (ncSupport p).sup wordDeg
noncomputable def abelianize (F : Type*) [CommSemiring F] {X : Type*} : FreeAssocRing F X →ₐ[F] MvPolynomial X F := MonoidAlgebra.lift F (MvPolynomial X F) (FreeMonoid X) (FreeMonoid.lift (fun x => MvPolynomial.X x))
def abelianizeSet (F : Type*) [CommSemiring F] {X : Type*} (ℱ : Set (FreeAssocRing F X)) : Set (MvPolynomial X F) := abelianize F '' ℱ
inductive NCPCMode
  | left
  | right
  | twoSided
  deriving DecidableEq, Repr
inductive NCPCStep (R X : Type*) [Semiring R]
  | ax (f : FreeAssocRing R X)
  | linComb (c₁ c₂ : R) (i j : ℕ)
  | mulLeft (x : X) (i : ℕ)
  | mulRight (i : ℕ) (x : X)
noncomputable def evalNCPCSteps {R X : Type*} [Semiring R] (steps : List (NCPCStep R X)) : List (FreeAssocRing R X) := steps.foldl (fun acc s =>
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
def NCPCStepValid {R X : Type*} [Semiring R] (mode : NCPCMode) (ℱ : Set (FreeAssocRing R X)) (idx : ℕ) : NCPCStep R X → Prop
  | .ax f => f ∈ ℱ
  | .linComb _ _ i j => i < idx ∧ j < idx
  | .mulLeft _ i => (mode = .left ∨ mode = .twoSided) ∧ i < idx
  | .mulRight i _ => (mode = .right ∨ mode = .twoSided) ∧ i < idx
structure NCPCRefutation {R X : Type*} [Semiring R] (mode : NCPCMode)
    (ℱ : Set (FreeAssocRing R X)) where
  steps : List (NCPCStep R X)
  nonempty : steps ≠ []
  valid : ∀ (k : ℕ) (hk : k < steps.length), NCPCStepValid mode ℱ k (steps[k]'hk)
  refutes : (evalNCPCSteps steps).getLast (evalNCPCSteps_ne_nil nonempty) = 1
noncomputable def NCPCRefutation.lines {R X : Type*} [Semiring R] {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)} (pf : NCPCRefutation mode ℱ) : List (FreeAssocRing R X) := evalNCPCSteps pf.steps
def NCPCRefutation.numLines {R X : Type*} [Semiring R] {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)} (pf : NCPCRefutation mode ℱ) : ℕ := pf.steps.length
noncomputable def NCPCRefutation.deg {R X : Type*} [Semiring R] {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)} (pf : NCPCRefutation mode ℱ) : ℕ := pf.lines.foldl (fun acc f => max acc (ncDeg f)) 0
noncomputable def NCPCRefutation.monomialSize {R X : Type*} [Semiring R] {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)} (pf : NCPCRefutation mode ℱ) : ℕ := (pf.lines.map ncMonomialCount).sum
noncomputable def ncpcDeg {R X : Type*} [Semiring R] (mode : NCPCMode) (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ pf : NCPCRefutation mode ℱ, (pf.deg : WithTop ℕ) ≤ d }
structure NCNSLeftRefutation {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) where
  terms : List (FreeAssocRing R X × FreeAssocRing R X)
  axioms_mem : ∀ t ∈ terms, t.2 ∈ ℱ
  sum_eq_one : (terms.map (fun t => t.1 * t.2)).sum = 1
noncomputable def NCNSLeftRefutation.deg {R X : Type*} [Semiring R] {ℱ : Set (FreeAssocRing R X)} (pf : NCNSLeftRefutation ℱ) : ℕ := pf.terms.foldl (fun acc t => max acc (ncDeg (t.1 * t.2))) 0
noncomputable def ncnsLeftDeg {R X : Type*} [Semiring R] (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ pf : NCNSLeftRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }
structure NCNSTwoSidedRefutation {R X : Type*} [Semiring R]
    (ℱ : Set (FreeAssocRing R X)) where
  terms : List (FreeAssocRing R X × FreeAssocRing R X × FreeAssocRing R X)
  axioms_mem : ∀ t ∈ terms, t.2.1 ∈ ℱ
  sum_eq_one : (terms.map (fun t => t.1 * t.2.1 * t.2.2)).sum = 1
noncomputable def NCNSTwoSidedRefutation.deg {R X : Type*} [Semiring R] {ℱ : Set (FreeAssocRing R X)} (pf : NCNSTwoSidedRefutation ℱ) : ℕ := pf.terms.foldl (fun acc t => max acc (ncDeg (t.1 * t.2.1 * t.2.2))) 0
noncomputable def ncnsTwoSidedDeg {R X : Type*} [Semiring R] (ℱ : Set (FreeAssocRing R X)) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ pf : NCNSTwoSidedRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }
noncomputable def pcMonomialCount {F X : Type*} [CommSemiring F] (p : MvPolynomial X F) : ℕ := p.support.card
inductive PCStep (F X : Type*) [CommSemiring F]
  | ax (f : MvPolynomial X F)
  | linComb (c₁ c₂ : F) (i j : ℕ)
  | mulVar (x : X) (i : ℕ)
noncomputable def evalPCSteps {F X : Type*} [CommSemiring F] (steps : List (PCStep F X)) : List (MvPolynomial X F) := steps.foldl (fun acc s =>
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
def PCStepValid {F X : Type*} [CommSemiring F] (ℱ : Set (MvPolynomial X F)) (idx : ℕ) : PCStep F X → Prop
  | .ax f => f ∈ ℱ
  | .linComb _ _ i j => i < idx ∧ j < idx
  | .mulVar _ i => i < idx
structure PCRefutation {F X : Type*} [CommSemiring F]
    (ℱ : Set (MvPolynomial X F)) where
  steps : List (PCStep F X)
  nonempty : steps ≠ []
  valid : ∀ (k : ℕ) (hk : k < steps.length), PCStepValid ℱ k (steps[k]'hk)
  refutes : (evalPCSteps steps).getLast (evalPCSteps_ne_nil nonempty) = 1
noncomputable def PCRefutation.lines {F X : Type*} [CommSemiring F] {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : List (MvPolynomial X F) := evalPCSteps pf.steps
def PCRefutation.numLines {F X : Type*} [CommSemiring F] {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ := pf.steps.length
noncomputable def PCRefutation.deg {F X : Type*} [CommSemiring F] {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ := pf.lines.foldl (fun acc f => max acc f.totalDegree) 0
noncomputable def PCRefutation.monomialSize {F X : Type*} [CommSemiring F] {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : ℕ := (pf.lines.map pcMonomialCount).sum
def PCRefutation.usedAxioms {F X : Type*} [CommSemiring F] {ℱ : Set (MvPolynomial X F)} (pf : PCRefutation ℱ) : Set (MvPolynomial X F) := { f | PCStep.ax f ∈ pf.steps }
noncomputable def pcRefutationDeg {F X : Type*} [CommSemiring F] (ℱ : Set (MvPolynomial X F)) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ pf : PCRefutation ℱ, (pf.deg : WithTop ℕ) ≤ d }
noncomputable def F_proj (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 3)) :=
  let x := ncVar F (0 : Fin 3)
  let y := ncVar F (1 : Fin 3)
  let z := ncVar F (2 : Fin 3)
  { x * x - x, y * y - y, (x * y - y * x) * z - 1 }
noncomputable def commutatorAxioms (F : Type*) [Ring F] (n : ℕ) : Set (FreeAssocRing F (Fin n)) := { p | ∃ (i j : Fin n), i < j ∧ p = ncVar F i * ncVar F j - ncVar F j * ncVar F i }
noncomputable def F_xy (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 2)) :=
  let x := ncVar F (0 : Fin 2)
  let y := ncVar F (1 : Fin 2)
  { x * y - 1, y }
noncomputable def F_xyz (F : Type*) [Ring F] : Set (FreeAssocRing F (Fin 3)) :=
  let x := ncVar F (0 : Fin 3)
  let y := ncVar F (1 : Fin 3)
  let z := ncVar F (2 : Fin 3)
  { x * y * z - 1, y }
noncomputable def F_chain (F : Type*) [Ring F] (d n : ℕ) : Set (FreeAssocRing F (Fin (n + 1))) := { ncVar F (0 : Fin (n + 1)), ncVar F (Fin.last n) - 1 } ∪ { p | ∃ k : Fin n,
      p = ncVar F k.succ - (ncVar F k.castSucc) ^ d }
abbrev ExpVar (k n : ℕ) := Fin (n + 1) ⊕ Fin k
noncomputable def F_exp (R : Type*) [Ring R] (k n : ℕ) : Set (FreeAssocRing R (ExpVar k n)) := { ncVar R (Sum.inl (0 : Fin (n + 1))), ncVar R (Sum.inl (Fin.last n)) - 1 } ∪ { p | ∃ t : Fin n,
      p = ncVar R (Sum.inl t.succ) - ∑ j : Fin k, ncVar R (Sum.inr j) * ncVar R (Sum.inl t.castSucc) }
noncomputable def x0Terms {R : Type*} [Ring R] {k n : ℕ} (pf : NCNSTwoSidedRefutation (F_exp R k n)) : List (FreeAssocRing R (ExpVar k n) × FreeAssocRing R (ExpVar k n) × FreeAssocRing R (ExpVar k n)) :=
  pf.terms.filter (fun t => decide (t.2.1 = ncVar R (Sum.inl (0 : Fin (n + 1)))))
noncomputable def x0LeftMonomialSum {R : Type*} [Ring R] {k n : ℕ} (pf : NCNSTwoSidedRefutation (F_exp R k n)) : ℕ := ((x0Terms pf).map (fun t => ncMonomialCount t.1)).sum
noncomputable def x0LeftSupportUnion {R : Type*} [Ring R] {k n : ℕ} (pf : NCNSTwoSidedRefutation (F_exp R k n)) : Finset (FreeMonoid (ExpVar k n)) := (x0Terms pf).foldl (fun s t => s ∪ ncSupport t.1) ∅
end ProofComplexity.NonComm
namespace ProofComplexity.NonComm
end ProofComplexity.NonComm
open scoped Classical Matrix
namespace ProofComplexity.XORBell
open ProofComplexity.NonComm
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
def oddCycleGraph (m : ℕ) : SimpleGraph (ZMod (2 * m + 1)) where
  Adj a b := a ≠ b ∧ (b = a + 1 ∨ a = b + 1)
  symm := ⟨by
    rintro a b ⟨hne, h | h⟩
    · exact ⟨hne.symm, Or.inr h⟩
    · exact ⟨hne.symm, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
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
def oddCliqueGraph (s : ℕ) : SimpleGraph (Fin (2 * s + 1)) := ⊤
noncomputable def graphLaplacian {V : Type*} [Fintype V] (H : SimpleGraph V) : Matrix V V ℝ := Matrix.of fun u v => if u = v then ((Finset.univ.filter (H.Adj u)).card : ℝ) else if H.Adj u v then (-1 : ℝ) else 0
def boolSign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def classicalBellVal {V : Type*} [Fintype V] (H : SimpleGraph V) (x y : V → Bool) : ℝ := ∑ u : V, ∑ v : V, boolSign (x u) * graphLaplacian H u v * boolSign (y v)
noncomputable def betaC {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ := sSup { val : ℝ | ∃ x y : V → Bool, val = classicalBellVal H x y }
def IsHermitianMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop := ∀ i j : Fin d, star (M j i) = M i j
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
noncomputable def QuantumStrategy.bellMatrix {V : Type*} [Fintype V] (H : SimpleGraph V) (S : QuantumStrategy V) : Matrix (Fin S.dim) (Fin S.dim) ℂ := ∑ u : V, ∑ v : V, ((graphLaplacian H u v : ℝ) : ℂ) • (S.A u * S.B v)
noncomputable def QuantumStrategy.val {V : Type*} [Fintype V] (H : SimpleGraph V) (S : QuantumStrategy V) : ℝ := Complex.re (∑ i : Fin S.dim, star (S.psi i) * (S.bellMatrix H).mulVec S.psi i)
def IsOneQubitPhiPlus {V : Type*} (S : QuantumStrategy V) : Prop := ∃ (hdim : S.dim = 4) (a b : V → Matrix (Fin 2) (Fin 2) ℂ), (∀ u, IsHermitianMat (a u) ∧ a u * a u = 1) ∧ (∀ v, IsHermitianMat (b v) ∧ b v * b v = 1) ∧
    (∀ u (i j : Fin 2) (k l : Fin 2), S.A u (Fin.cast hdim.symm ⟨2 * i.1 + k.1, by omega⟩) (Fin.cast hdim.symm ⟨2 * j.1 + l.1, by omega⟩) = a u i j * (if k = l then 1 else 0)) ∧ (∀ v (i j : Fin 2) (k l : Fin 2),
      S.B v (Fin.cast hdim.symm ⟨2 * i.1 + k.1, by omega⟩) (Fin.cast hdim.symm ⟨2 * j.1 + l.1, by omega⟩) = (if i = j then 1 else 0) * b v k l) ∧ (∀ idx : Fin 4, S.psi (Fin.cast hdim.symm idx) =
        if idx = 0 ∨ idx = 3 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
noncomputable def betaQ {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ := sSup { val : ℝ | ∃ S : QuantumStrategy V, val = S.val H }
abbrev BellVar (V : Type*) := V ⊕ V
abbrev BellAlg (V : Type*) := FreeAssocRing ℝ (BellVar V)
noncomputable def bellStar {V : Type*} (p : BellAlg V) : BellAlg V := (ncSupport p).sum fun w => MonoidAlgebra.single (FreeMonoid.ofList (FreeMonoid.toList w).reverse) (p.coeff w)
noncomputable def bellA {V : Type*} (u : V) : BellAlg V := ncVar ℝ (Sum.inl u)
noncomputable def bellB {V : Type*} (v : V) : BellAlg V := ncVar ℝ (Sum.inr v)
noncomputable def bellIdealGens (V : Type*) : Set (BellAlg V) := { p | ∃ u : V, p = bellA u * bellA u - 1 } ∪ { p | ∃ v : V, p = bellB v * bellB v - 1 } ∪ { p | ∃ u v : V, p = bellA u * bellB v - bellB v * bellA u }
def InTwoSidedIdeal {R X : Type*} [Ring R] (S : Set (FreeAssocRing R X)) (p : FreeAssocRing R X) : Prop := ∃ terms : List (FreeAssocRing R X × FreeAssocRing R X × FreeAssocRing R X), (∀ t ∈ terms, t.2.1 ∈ S) ∧
    p = (terms.map (fun t => t.1 * t.2.1 * t.2.2)).sum
noncomputable def bellOpNC {V : Type*} [Fintype V] (H : SimpleGraph V) : BellAlg V := ∑ u : V, ∑ v : V, (graphLaplacian H u v) • (bellA u * bellB v)
def HasNCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) (r : ℕ) : Prop := ∃ ps : List (BellAlg V), (∀ p ∈ ps, ncDeg p ≤ r) ∧ InTwoSidedIdeal (bellIdealGens V)
      (γ • (1 : BellAlg V) - bellOpNC H - (ps.map (fun p => bellStar p * p)).sum)
noncomputable def dNCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasNCSoS H γ r }
abbrev BellCommAlg (V : Type*) := MvPolynomial (BellVar V) ℝ
noncomputable def bellCommIdeal (V : Type*) : Ideal (BellCommAlg V) := Ideal.span ({ p | ∃ u : V, p = (MvPolynomial.X (Sum.inl u)) ^ 2 - 1 } ∪ { p | ∃ v : V, p = (MvPolynomial.X (Sum.inr v)) ^ 2 - 1 })
noncomputable def bellOpComm {V : Type*} [Fintype V] (H : SimpleGraph V) : BellCommAlg V := ∑ u : V, ∑ v : V, MvPolynomial.C (graphLaplacian H u v) * MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr v)
def HasCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) (r : ℕ) : Prop := ∃ ps : List (BellCommAlg V), (∀ p ∈ ps, p.totalDegree ≤ r) ∧
    (MvPolynomial.C γ - bellOpComm H - (ps.map (fun p => p ^ 2)).sum) ∈ bellCommIdeal V
noncomputable def dCSoS {V : Type*} [Fintype V] (H : SimpleGraph V) (γ : ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ r : ℕ, d = ((2 * r : ℕ) : WithTop ℕ) ∧ HasCSoS H γ r }
end ProofComplexity.XORBell
open scoped Classical Matrix
namespace ProofComplexity.Positivstellensatz
def simplexSet (n : ℕ) : Set (Fin n → ℝ) := { x | (∀ i : Fin n, 0 ≤ x i) ∧ 0 ≤ 1 - ∑ i : Fin n, x i }
noncomputable def simplexGen (n : ℕ) (i : Fin (n + 1)) : MvPolynomial (Fin n) ℝ := if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 1 - ∑ j : Fin n, MvPolynomial.X j
def simplexGrad (n : ℕ) (i : Fin (n + 1)) : Fin n → ℝ := if h : i.val < n then Pi.single ⟨i.val, h⟩ (1 : ℝ) else fun _ => (-1 : ℝ)
def SimplexLICQ (n : ℕ) : Prop := ∀ x ∈ simplexSet n, LinearIndependent ℝ (fun a : { i : Fin (n + 1) // MvPolynomial.eval x (simplexGen n i) = 0 } => simplexGrad n a.1)
def IsScalarSoS {ι : Type*} (σ : MvPolynomial ι ℝ) : Prop := ∃ ps : List (MvPolynomial ι ℝ), σ = (ps.map (fun p => p ^ 2)).sum
def InPutinarModule (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop := ∃ (σ0 : MvPolynomial (Fin n) ℝ) (σ : Fin (n + 1) → MvPolynomial (Fin n) ℝ), IsScalarSoS σ0 ∧ (∀ i, IsScalarSoS (σ i)) ∧ σ0.totalDegree ≤ D ∧
    (∀ i, (σ i * simplexGen n i).totalDegree ≤ D) ∧ f = σ0 + ∑ i : Fin (n + 1), σ i * simplexGen n i
def InSchmudgenPreordering (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop := ∃ σ : Finset (Fin (n + 1)) → MvPolynomial (Fin n) ℝ, (∀ S, IsScalarSoS (σ S)) ∧ (∀ S, (σ S * ∏ i ∈ S, simplexGen n i).totalDegree ≤ D) ∧
    f = ∑ S : Finset (Fin (n + 1)), σ S * ∏ i ∈ S, simplexGen n i
def InKrivineCone (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop := ∃ terms : List (ℝ × (Fin (n + 1) → ℕ)), (∀ t ∈ terms, 0 ≤ t.1 ∧ (∑ i : Fin (n + 1), t.2 i) ≤ D) ∧ f = (terms.map (fun t =>
          MvPolynomial.C t.1 * ∏ i : Fin (n + 1), (simplexGen n i) ^ (t.2 i))).sum
def HasStengleCert (n D : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop := f.totalDegree ≤ D ∧ ∃ t1 t2 : MvPolynomial (Fin n) ℝ, InSchmudgenPreordering n (D - f.totalDegree) t1 ∧ InSchmudgenPreordering n D t2 ∧
    f * (1 + t1) = t2
noncomputable def dPutinar (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InPutinarModule n D f }
noncomputable def dSchmudgen (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InSchmudgenPreordering n D f }
noncomputable def dKrivine (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ InKrivineCone n D f }
noncomputable def dStengle (n : ℕ) (f : MvPolynomial (Fin n) ℝ) : WithTop ℕ := sInf { d : WithTop ℕ | ∃ D : ℕ, d = (D : WithTop ℕ) ∧ HasStengleCert n D f }
noncomputable def simplexTestPoly (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) : MvPolynomial (Fin n) ℝ := MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ + MvPolynomial.C ε
structure Spectrahedron (I Q : Type*) [Fintype I] [Fintype Q] where
  k : Q → ℕ
  G0 : ∀ a : Q, Matrix (Fin (k a)) (Fin (k a)) ℝ
  Glin : ∀ a : Q, I → Matrix (Fin (k a)) (Fin (k a)) ℝ
  G0_symm : ∀ a : Q, (G0 a).IsHermitian
  Glin_symm : ∀ (a : Q) (j : I), (Glin a j).IsHermitian
namespace Spectrahedron
def evalLMI {I Q : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (a : Q) (X : I → ℝ) : Matrix (Fin (S.k a)) (Fin (S.k a)) ℝ := S.G0 a + ∑ j : I, X j • S.Glin a j
def feasible {I Q : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) : Set (I → ℝ) := { X | ∀ a : Q, (S.evalLMI a X).PosSemidef }
noncomputable def polyLMI {I Q E : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (e : E) (a : Q) : Matrix (Fin (S.k a)) (Fin (S.k a)) (MvPolynomial (E × I) ℝ) := (S.G0 a).map MvPolynomial.C +
    ∑ j : I, (MvPolynomial.X (e, j) : MvPolynomial (E × I) ℝ) • (S.Glin a j).map MvPolynomial.C
end Spectrahedron
structure AffineReadout (I : Type*) [Fintype I] where
  t0 : ℝ
  tlin : I → ℝ
namespace AffineReadout
def eval {I : Type*} [Fintype I] (t : AffineReadout I) (X : I → ℝ) : ℝ := t.t0 + ∑ j : I, t.tlin j * X j
noncomputable def poly {I E : Type*} [Fintype I] (t : AffineReadout I) (e : E) : MvPolynomial (E × I) ℝ := MvPolynomial.C t.t0 + ∑ j : I, MvPolynomial.C (t.tlin j) * MvPolynomial.X (e, j)
end AffineReadout
structure MatrixSoSTerm (ι : Type*) (m R : ℕ) where
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (Fin r) (Fin m) (MvPolynomial ι ℝ)
  hdeg : ∀ i j, (W i j).totalDegree ≤ R
noncomputable def MatrixSoSTerm.eval {ι : Type*} {m R : ℕ} (t : MatrixSoSTerm ι m R) : Matrix (Fin m) (Fin m) (MvPolynomial ι ℝ) := t.W.transpose * t.W
structure MatrixPutinarTerm {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (E : Type*) (m R : ℕ) where
  e : E
  a : Q
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (Fin (S.k a) × Fin r) (Fin m) (MvPolynomial (E × I) ℝ)
  hdeg : ∀ i j, 2 * (W i j).totalDegree + 1 ≤ 2 * R
noncomputable def MatrixPutinarTerm.eval {I Q E : Type*} [Fintype I] [Fintype Q] {S : Spectrahedron I Q} {m R : ℕ} (t : MatrixPutinarTerm S E m R) : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ) := t.W.transpose *
    Matrix.kronecker (S.polyLMI t.e t.a) (1 : Matrix (Fin t.r) (Fin t.r) (MvPolynomial (E × I) ℝ)) * t.W
def HasMatrixPutinarCert {I Q E : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (m R : ℕ) (F : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) (ε : ℝ) : Prop := ∃ (sos : List (MatrixSoSTerm (E × I) m R))
    (put : List (MatrixPutinarTerm S E m R)), F - (MvPolynomial.C ε : MvPolynomial (E × I) ℝ) • (1 : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) =
      (sos.map MatrixSoSTerm.eval).sum + (put.map MatrixPutinarTerm.eval).sum
abbrev KronIdx {I Q E : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (factors : List (E × Q)) : Type := ∀ j : Fin factors.length, Fin (S.k (factors.get j).2)
noncomputable def kronPolyLMI {I Q E : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (factors : List (E × Q)) : Matrix (KronIdx S factors) (KronIdx S factors) (MvPolynomial (E × I) ℝ) := Matrix.of fun α β =>
    ∏ j : Fin factors.length, S.polyLMI (factors.get j).1 (factors.get j).2 (α j) (β j)
structure MatrixSchmudgenTerm {I Q : Type*} [Fintype I] [Fintype Q]
    (S : Spectrahedron I Q) (E : Type*) (m R : ℕ) where
  factors : List (E × Q)
  r : ℕ
  hr : 1 ≤ r
  W : Matrix (KronIdx S factors × Fin r) (Fin m) (MvPolynomial (E × I) ℝ)
  hdeg : ∀ i j, 2 * (W i j).totalDegree + factors.length ≤ 2 * R
noncomputable def MatrixSchmudgenTerm.eval {I Q E : Type*} [Fintype I] [Fintype Q] {S : Spectrahedron I Q} {m R : ℕ} (t : MatrixSchmudgenTerm S E m R) : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ) := t.W.transpose *
    Matrix.kronecker (kronPolyLMI S t.factors) (1 : Matrix (Fin t.r) (Fin t.r) (MvPolynomial (E × I) ℝ)) * t.W
def HasFullMatrixSchmudgenCert {I Q E : Type*} [Fintype I] [Fintype Q] (S : Spectrahedron I Q) (m R : ℕ) (F : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) (ε : ℝ) : Prop :=
  ∃ terms : List (MatrixSchmudgenTerm S E m R), F - (MvPolynomial.C ε : MvPolynomial (E × I) ℝ) • (1 : Matrix (Fin m) (Fin m) (MvPolynomial (E × I) ℝ)) = (terms.map MatrixSchmudgenTerm.eval).sum
noncomputable def edgeBoundary {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter (fun e => Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S),
      fun _ _ => propext or_comm⟩ e)
def IsEdgeExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) : Prop := 0 < η ∧ ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → η * (S.card : ℝ) ≤ ((edgeBoundary G S).card : ℝ)
def IsOddCharge {V : Type*} [Fintype V] (σ : V → Bool) : Prop := Odd (Finset.univ.filter (fun v : V => σ v = true)).card
abbrev EdgeType {V : Type*} [Fintype V] (G : SimpleGraph V) : Type _ := { e : Sym2 V // e ∈ G.edgeFinset }
noncomputable def incidentEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset (EdgeType G) := Finset.univ.filter (fun e : EdgeType G => v ∈ e.1)
def chargeSign (b : Bool) : ℝ := if b then (-1 : ℝ) else 1
noncomputable def tseitinMatrixPoly {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V) (t : AffineReadout I) (σ : V → Bool) {m : ℕ} (A : V → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (EdgeType G × I) ℝ) := ∑ v : V, (1 - MvPolynomial.C (chargeSign (σ v)) * ∏ e ∈ incidentEdges G v, t.poly e) • (A v).map MvPolynomial.C
noncomputable def tseitinMatrixEval {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V) (t : AffineReadout I) (σ : V → Bool) {m : ℕ} (A : V → Matrix (Fin m) (Fin m) ℝ)
    (X : EdgeType G → (I → ℝ)) : Matrix (Fin m) (Fin m) ℝ := ∑ v : V, (1 - chargeSign (σ v) * ∏ e ∈ incidentEdges G v, t.eval (X e)) • A v
abbrev SymIdx (d : ℕ) : Type := { p : Fin d × Fin d // p.1 ≤ p.2 }
abbrev StrictUpperIdx (d : ℕ) : Type := { p : Fin d × Fin d // p.1 < p.2 }
def symBasisMat {d : ℕ} (p : SymIdx d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then 1 else 0
lemma symBasisMat_isHermitian {d : ℕ} (p : SymIdx d) : (symBasisMat p).IsHermitian := by
  ext a b
  change (if (b = p.1.1 ∧ a = p.1.2) ∨ (b = p.1.2 ∧ a = p.1.1) then (1 : ℝ) else 0) =
    (if (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) then (1 : ℝ) else 0)
  exact if_congr
    ⟨fun h => Or.elim h (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩),
     fun h => Or.elim h (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩)⟩
    rfl rfl
def rectBasisMat {r d : ℕ} (p : Fin r × Fin d) : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun a b => if a = p.1 ∧ b = p.2 then 1 else 0
def symBlockMat {d r : ℕ} (M11 : Matrix (Fin d) (Fin d) ℝ) (M12 : Matrix (Fin d) (Fin r) ℝ) (M22 : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin (d + r)) (Fin (d + r)) ℝ := Matrix.of fun i j => if hi : i.val < d then
      if hj : j.val < d then M11 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else M12 ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩ else if hj : j.val < d then M12 ⟨j.val, hj⟩ ⟨i.val - d, by omega⟩ else M22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩
lemma symBlockMat_isHermitian {d r : ℕ} {M11 : Matrix (Fin d) (Fin d) ℝ} {M12 : Matrix (Fin d) (Fin r) ℝ} {M22 : Matrix (Fin r) (Fin r) ℝ} (h11 : M11.IsHermitian) (h22 : M22.IsHermitian) :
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
abbrev KYPIdx (d r : ℕ) : Type := SymIdx d ⊕ (Fin r × Fin d) ⊕ SymIdx r
def kypSpectrahedron {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) :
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
def kypReadout (d r : ℕ) (hr : 1 ≤ r) : AffineReadout (KYPIdx d r) where
  t0 := -1
  tlin idx := match idx with
    | Sum.inr (Sum.inr p) => if p.1 = (⟨0, by omega⟩, ⟨0, by omega⟩) then 2 else 0
    | _ => 0
def riccatiSpectrahedron {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.IsHermitian) (hR0 : R0.IsHermitian) :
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
noncomputable def IsRiccatiFixedPoint {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ) (Pstar : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Pstar.PosDef ∧ Pstar = Q + A.transpose * Pstar * A - A.transpose * Pstar * B * (R0 + B.transpose * Pstar * B)⁻¹ * B.transpose * Pstar * A
noncomputable def riccatiReadout {d : ℕ} (Pstar : Matrix (Fin d) (Fin d) ℝ) :
    AffineReadout (SymIdx d) where
  t0 := -1
  tlin p := if p.1.1 = p.1.2 then 2 / Pstar.trace else 0
def HasOpTwoNormLtOne {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop := ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ x : Fin d → ℝ, ∑ i : Fin d, (A.mulVec x i) ^ 2 ≤ σ ^ 2 * ∑ i : Fin d, (x i) ^ 2
def edgeLaplacianMat {d : ℕ} (e : StrictUpperIdx d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => ((if a = e.1.1 then (1 : ℝ) else 0) - (if a = e.1.2 then 1 else 0)) *
    ((if b = e.1.1 then (1 : ℝ) else 0) - (if b = e.1.2 then 1 else 0))
lemma edgeLaplacianMat_isHermitian {d : ℕ} (e : StrictUpperIdx d) :
    (edgeLaplacianMat e).IsHermitian := by
  ext a b
  simp [edgeLaplacianMat, mul_comm]
abbrev FiedlerQ (d : ℕ) : Type := StrictUpperIdx d ⊕ StrictUpperIdx d ⊕ Unit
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
def fiedlerReadout (d : ℕ) (hd : 3 ≤ d) : AffineReadout (StrictUpperIdx d) where
  t0 := -1
  tlin e := if e.1 = (⟨0, by omega⟩, ⟨1, by omega⟩) then 2 else 0
end ProofComplexity.Positivstellensatz
open scoped Classical
namespace ProofComplexity.FregeSpace
open ProofComplexity.Positivstellensatz
universe u
abbrev Literal (N : ℕ) : Type := Fin N × Bool
abbrev Clause (N : ℕ) : Type := Finset (Literal N)
def clauseVars {N : ℕ} (C : Clause N) : Finset (Fin N) := C.image Prod.fst
noncomputable def evalClause {N : ℕ} (x : Fin N → Bool) (C : Clause N) : Bool := decide (∃ l ∈ C, x l.1 = l.2)
abbrev CNF (N : ℕ) : Type := Finset (Clause N)
def IsW0CNF {N : ℕ} (w0 : ℕ) (F : CNF N) : Prop := ∀ C ∈ F, C.Nonempty ∧ (clauseVars C).card ≤ w0
def IsUnsatCNF {N : ℕ} (F : CNF N) : Prop := ∀ x : Fin N → Bool, ∃ C ∈ F, evalClause x C = false
abbrev PartialAssign (N : ℕ) : Type := Fin N → Option Bool
noncomputable def partialDom {N : ℕ} (α : PartialAssign N) : Finset (Fin N) := Finset.univ.filter fun i => (α i).isSome
def IsRestriction {N : ℕ} (β α : PartialAssign N) : Prop := ∀ i : Fin N, β i ≠ none → β i = α i
def FalsifiesClause {N : ℕ} (α : PartialAssign N) (C : Clause N) : Prop := ∀ l ∈ C, α l.1 = some (!l.2)
def HasAtseriasDalmauFamily {N : ℕ} (F : CNF N) (D_AD : ℕ) : Prop := ∃ ℋ : Set (PartialAssign N), ℋ.Nonempty ∧ (∀ α ∈ ℋ, (partialDom α).card ≤ D_AD) ∧ (∀ α ∈ ℋ, ∀ β : PartialAssign N, IsRestriction β α → β ∈ ℋ) ∧
    (∀ α ∈ ℋ, ∀ C ∈ F, ¬ FalsifiesClause α C) ∧ (∀ α ∈ ℋ, (partialDom α).card < D_AD → ∀ i : Fin N, i ∉ partialDom α → ∃ β ∈ ℋ, partialDom β = insert i (partialDom α) ∧ ∀ j ∈ partialDom α, β j = α j)
abbrev GIPInput (r0 K : ℕ) : Type := Fin r0 → Fin K → Bool
noncomputable def gip {r0 K : ℕ} (y : GIPInput r0 K) : Bool := decide (((Finset.univ : Finset (Fin K)).filter fun j => ∀ a : Fin r0, y a j = true).card % 2 = 1)
noncomputable def ip {K : ℕ} (u v : Fin K → Bool) : Bool := decide (((Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ v j = true).card % 2 = 1)
abbrev GlobalGIPInput (N r0 K : ℕ) : Type := Fin N → GIPInput r0 K
abbrev GlobalIPInput (N K : ℕ) : Type := (Fin N → Fin K → Bool) × (Fin N → Fin K → Bool)
def omitGlobalPlayer {N r0 K : ℕ} (a : Fin r0) (y : GlobalGIPInput N r0 K) : Fin N → { b : Fin r0 // b ≠ a } → Fin K → Bool := fun i b => y i b.1
structure SemanticBlockAxiom (N : ℕ) where
  vars : Finset (Fin N)
  pred : (Fin N → Bool) → Bool
  hdep : ∀ x x' : Fin N → Bool, (∀ i ∈ vars, x i = x' i) → pred x = pred x'
noncomputable def clauseBlockAxiom {N : ℕ} (C : Clause N) : SemanticBlockAxiom N where
  vars := clauseVars C
  pred := fun x => evalClause x C
  hdep x x' h := by
    simp only [evalClause]
    congr 1
    exact propext (exists_congr fun l => and_congr_right fun hl => by
      rw [h l.1 (Finset.mem_image_of_mem Prod.fst hl)])
noncomputable def liftedCNFAxioms {N : ℕ} (F : CNF N) : Set (SemanticBlockAxiom N) := clauseBlockAxiom '' (F : Set (Clause N))
def SemanticBlockAxiom.evalLifted {N : ℕ} {Input : Type*} (lift : Input → Fin N → Bool) (A : SemanticBlockAxiom N) (y : Input) : Bool := A.pred (lift y)
def FactorsThrough {Input : Type*} (G : Finset (Input → Bool)) (L : Input → Bool) : Prop := ∀ y₁ y₂ : Input, (∀ g ∈ G, g y₁ = g y₂) → L y₁ = L y₂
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
noncomputable def FregeSpaceRefutation.downloadCount {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  (Finset.univ.filter fun t : Fin pf.T => pf.isDownload t = true).card
noncomputable def FregeSpaceRefutation.peakAxSpace {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.axMem t).card
noncomputable def FregeSpaceRefutation.peakGateSpace {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)} {𝒞 : Set (Input → Bool)} (pf : FregeSpaceRefutation lift Φ 𝒞) : ℕ :=
  Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool t).card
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
noncomputable def TwoClassFregeSpaceRefutation.downloadCount {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ := (Finset.univ.filter fun t : Fin pf.T => pf.isDownload t = true).card
noncomputable def TwoClassFregeSpaceRefutation.peakAxSpace {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ := Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.axMem t).card
noncomputable def TwoClassFregeSpaceRefutation.peakGateSpace₁ {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ := Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool₁ t).card
noncomputable def TwoClassFregeSpaceRefutation.peakGateSpace₂ {N : ℕ} {Input : Type*} {lift : Input → Fin N → Bool} {Φ : Set (SemanticBlockAxiom N)}
    {𝒞₁ 𝒞₂ : Set (Input → Bool)} (pf : TwoClassFregeSpaceRefutation lift Φ 𝒞₁ 𝒞₂) : ℕ := Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.gatePool₂ t).card
structure DecisionDAGRefutation {N : ℕ} {Input : Type*}
    (lift : Input → Fin N → Bool) (Φ : Set (SemanticBlockAxiom N))
    (𝒞 : Set (Input → Bool)) (depth : ℕ) where
  Node : Type u
  root : Node
  rank : Node → ℕ
  hroot : rank root ≤ depth
  kind : Node → SemanticBlockAxiom N ⊕ ((Input → Bool) × Node × Node)
  hleaf_mem : ∀ v A, kind v = Sum.inl A → A ∈ Φ
  hquery_mem : ∀ v g c0 c1, kind v = Sum.inr (g, c0, c1) →
    g ∈ 𝒞 ∧ rank c0 < rank v ∧ rank c1 < rank v
  hsound : ∀ (y : Input), ∀ (v : Node),
    (∃ path : List Node,
      path.head? = some root ∧ path.getLast? = some v ∧
      ∀ idx (h : idx + 1 < path.length),
        ∃ g c0 c1, kind (path[idx]) = Sum.inr (g, c0, c1) ∧
          path[idx + 1] = if g y then c1 else c0) →
    ∀ A, kind v = Sum.inl A → A.evalLifted lift y = false
noncomputable def lambdaParam (D τ r0 : ℕ) : ℝ := min (τ : ℝ) (Real.sqrt ((D : ℝ) * (τ : ℝ))) * (D : ℝ) ^ (r0 - 1)
def HasMaxIrrepDimLe (G : Type u) [Group G] [Fintype G] (D : ℕ) : Prop := ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible], Module.finrank ℂ V ≤ D
def IsVirtuallyAbelianLe (G : Type u) [Group G] (D : ℕ) : Prop := ∃ A : Subgroup G, A.Normal ∧ (∀ a b : A, a * b = b * a) ∧ 0 < A.index ∧ A.index ≤ D
def IsGlobalGrpProdGate {N r0 K : ℕ} (G : Type u) [Group G] (τ : ℕ) (P : GlobalGIPInput N r0 K → Bool) : Prop := ∃ (g : ∀ a : Fin r0, (Fin N → { b : Fin r0 // b ≠ a } → Fin K → Bool) → G) (S : Finset G), S.card ≤ τ ∧
    ∀ y : GlobalGIPInput N r0 K, P y = decide ((List.ofFn fun a : Fin r0 => g a (omitGlobalPlayer a y)).prod ∈ S)
def GlobalGrpClassD (N r0 K D τ : ℕ) : Set (GlobalGIPInput N r0 K → Bool) := { P | (∃ (G : Type u) (_ : Group G) (_ : Fintype G), HasMaxIrrepDimLe G D ∧ IsGlobalGrpProdGate G τ P) ∨ (∃ (G : Type u) (_ : Group G),
      IsVirtuallyAbelianLe G D ∧ IsGlobalGrpProdGate G τ P) }
noncomputable def bGT (m : ℕ) (δ' : ℝ) : ℕ :=
  let R : ℕ := Nat.clog 2 (m + 1)
  let r : ℕ := Nat.ceil (Real.logb 2 ((R : ℝ) / δ'))
  R * (r + 1) + 1
def GlobalLTFClass (N K : ℕ) : Set (GlobalIPInput N K → Bool) := { g | ∃ (a b : Fin N → Fin K → ℝ) (θ : ℝ), ∀ y : GlobalIPInput N K, g y = decide (θ ≤ (∑ i : Fin N, ∑ j : Fin K, a i j * (if y.1 i j then 1 else 0)) +
                        (∑ i : Fin N, ∑ j : Fin K, b i j * (if y.2 i j then 1 else 0))) }
def GlobalModLinClass (N K Q : ℕ) : Set (GlobalIPInput N K → Bool) := { g | ∃ (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ ∃ (a b : Fin N → Fin K → ZMod q) (c : ZMod q), ∀ y : GlobalIPInput N K,
        g y = decide ((∑ i : Fin N, ∑ j : Fin K, a i j * (if y.1 i j then 1 else 0)) + (∑ i : Fin N, ∑ j : Fin K, b i j * (if y.2 i j then 1 else 0)) = c) }
noncomputable def tseitinVertexAxiom {V : Type*} [Fintype V] {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N) (σ : V → Bool) (v : V) :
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
noncomputable def tseitinParityAxiomSet {V : Type*} [Fintype V] {N : ℕ} (G : SimpleGraph V) (eEquiv : EdgeType G ≃ Fin N) (σ : V → Bool) : Set (SemanticBlockAxiom N) := Set.range (tseitinVertexAxiom G eEquiv σ)
noncomputable def tseitinGIPPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : V → Bool) (r0 K : ℕ) (v : V) : MvPolynomial (EdgeType G × Fin r0 × Fin K) (ZMod 2) :=
  (∑ e ∈ incidentEdges G v, ∑ j : Fin K, ∏ a : Fin r0, MvPolynomial.X (e, a, j)) - MvPolynomial.C (if σ v then (1 : ZMod 2) else 0)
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
structure PCMod2SpaceRefutation {X : Type*} (ℱ : Set (MvPolynomial X (ZMod 2))) where
  T : ℕ
  mem : Fin (T + 1) → Finset (MvPolynomial X (ZMod 2))
  stepOccs : Fin T → ℕ
  hinit : mem 0 = ∅
  hfinal : (1 : MvPolynomial X (ZMod 2)) ∈ mem ⟨T, Nat.lt_succ_self T⟩
  hstep : ∀ t : Fin T,
    PCMod2SpaceStep ℱ (mem ⟨t.1, by omega⟩) (mem ⟨t.1 + 1, by omega⟩) (stepOccs t)
noncomputable def PCMod2SpaceRefutation.deg {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))} (pf : PCMod2SpaceRefutation ℱ) : ℕ := Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.mem t).sup MvPolynomial.totalDegree
noncomputable def PCMod2SpaceRefutation.lineSpace {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))} (pf : PCMod2SpaceRefutation ℱ) : ℕ := Finset.univ.sup fun t : Fin (pf.T + 1) => (pf.mem t).card
def PCMod2SpaceRefutation.monomialOccs {X : Type*} {ℱ : Set (MvPolynomial X (ZMod 2))} (pf : PCMod2SpaceRefutation ℱ) : ℕ := ∑ t : Fin pf.T, pf.stepOccs t
end ProofComplexity.FregeSpace
open scoped Classical
namespace ProofComplexity.Paper
open ProofComplexity.NonComm
open ProofComplexity.XORBell
open ProofComplexity.Positivstellensatz
open ProofComplexity.FregeSpace
universe u
theorem thm_1_1_1_proj_soundness (F : Type u) [Field F] : pcRefutationDeg (abelianizeSet F (F_proj F)) = 0 ∧
    ncpcDeg .twoSided (F_proj F) = ⊤ := by sorry
theorem thm_1_1_1_commutator_sim_deg (F : Type u) [Field F] (n : ℕ) (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ) (hD : 2 ≤ D) (hmax : ∀ A ∈ ℱ, ncDeg A ≤ D)
    (hpc : pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D) :
    ncpcDeg .twoSided ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n) = D := by sorry
theorem thm_1_1_1_commutator_sim_size : ∃ C : ℕ, ∀ (F : Type u) [Field F] (n : ℕ) (ℱ : Finset (FreeAssocRing F (Fin n))) (D : ℕ), 2 ≤ D → (∀ A ∈ ℱ, ncDeg A ≤ D) →
      pcRefutationDeg (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n)))) = D → ∀ (pf : PCRefutation (abelianizeSet F (↑ℱ : Set (FreeAssocRing F (Fin n))))), pf.deg ≤ D → ∀ (ℱ_used : Finset (FreeAssocRing F (Fin n))),
          ℱ_used ⊆ ℱ → pf.usedAxioms ⊆ abelianizeSet F (↑ℱ_used : Set (FreeAssocRing F (Fin n))) →
          let S_occ := pf.monomialSize
          let S_ax := ℱ_used.sum ncMonomialCount
          let L_pc := pf.numLines
          ∃ pf' : NCPCRefutation .twoSided
              ((↑ℱ : Set (FreeAssocRing F (Fin n))) ∪ commutatorAxioms F n),
            pf'.deg = D ∧
            (pf'.monomialSize : ℝ) ≤ (C : ℝ) *
              ((D : ℝ) ^ 3 * ((S_occ + S_ax : ℕ) : ℝ) +
               ((S_occ + S_ax : ℕ) : ℝ) * Real.log ((S_occ + S_ax + 2 : ℕ) : ℝ) +
               (L_pc : ℝ)) := by sorry
theorem thm_1_1_2_xy_dichotomy (F : Type u) [Field F] : ncnsLeftDeg (F_xy F) = 2 ∧ ncpcDeg .left (F_xy F) = 2 ∧
    ncpcDeg .right (F_xy F) = ⊤ := by sorry
theorem thm_1_1_2_xyz_dichotomy (F : Type u) [Field F] : ncnsTwoSidedDeg (F_xyz F) = 3 ∧ ncpcDeg .twoSided (F_xyz F) = 3 ∧ ncpcDeg .left (F_xyz F) = ⊤ ∧
    ncpcDeg .right (F_xyz F) = ⊤ := by sorry
theorem thm_1_1_2_chain_dichotomy (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) : ncpcDeg .left (F_chain F d n) = d ∧ ncpcDeg .twoSided (F_chain F d n) = d ∧
    ncnsLeftDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) ∧
    ncnsTwoSidedDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) := by sorry
theorem thm_1_1_3_dynamic_upper : ∃ C : ℕ, ∀ (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ), 2 ≤ k → 1 ≤ n → ncpcDeg .left (F_exp R k n) = 2 ∧ ∃ pf : NCPCRefutation .left (F_exp R k n), pf.deg = 2 ∧
        pf.numLines = (2 * k + 1) * n + 3 ∧
        pf.monomialSize ≤ C * k ^ 2 * n := by sorry
theorem thm_1_1_3_static_lower (R : Type u) [Ring R] [Nontrivial R] (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) : (∀ pf : NCNSTwoSidedRefutation (F_exp R k n), n + 1 ≤ pf.deg ∧ k ^ n ≤ (x0LeftSupportUnion pf).card ∧
      (x0LeftSupportUnion pf).card ≤ x0LeftMonomialSum pf) ∧ (∃ pf₀ : NCNSTwoSidedRefutation (F_exp R k n), pf₀.deg = n + 1 ∧ x0LeftMonomialSum pf₀ = k ^ n) ∧
    ncnsTwoSidedDeg (F_exp R k n) = (n + 1 : ℕ) := by sorry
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
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by sorry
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
    (∀ γ : ℝ, bQ ≤ γ → dNCSoS H γ = 2 ∧ dCSoS H γ = 2) := by sorry
theorem thm_1_3_a_archimedean (n : ℕ) (hn : 2 ≤ n) : SimplexLICQ n ∧
    InPutinarModule n 3 (MvPolynomial.C (n : ℝ) - ∑ i : Fin n, (MvPolynomial.X i) ^ 2) := by sorry
theorem thm_1_3_a_upper_deg2 (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 ≤ ε) : dKrivine n (simplexTestPoly n hn ε) = 2 ∧ dSchmudgen n (simplexTestPoly n hn ε) = 2 ∧
    dStengle n (simplexTestPoly n hn ε) = 2 := by sorry
theorem thm_1_3_a_putinar_eps0 (n : ℕ) (hn : 2 ≤ n) :
    dPutinar n (simplexTestPoly n hn 0) = ⊤ := by sorry
theorem thm_1_3_a_putinar_lower (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : ∀ D : ℕ, InPutinarModule n D (simplexTestPoly n hn ε) →
      1 / (8 * ε ^ ((1 : ℝ) / 4)) < (D : ℝ) := by sorry
theorem thm_1_3_b_kyp (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) (α : ℝ) (hα : 0 < α)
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
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by sorry
theorem thm_1_3_b_riccati (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin r) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (R0 : Matrix (Fin r) (Fin r) ℝ)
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
            ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by sorry
theorem thm_1_3_b_fiedler (d : ℕ) (hd : 3 ≤ d) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ (d : ℝ) - 2) :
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
          ¬ HasFullMatrixSchmudgenCert S m R F ε)) := by sorry
theorem thm_1_2_a_group_frege (d D τ : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hτ : 1 ≤ τ) :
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
          pf_pc.monomialOccs ≤ 4 * K * N ^ 2 + 2 * N)) := by sorry
theorem thm_1_2_a_abelian_poly_gate (d N K : ℕ) (hd : 1 ≤ d) (A : Type u) [AddCommGroup A] (coeff : Finset (Fin N × Fin (d + 1) × Fin K) → A) (c : A) :
    let monomials := (Finset.univ : Finset (Fin N × Fin (d + 1) × Fin K)).powerset.filter
      (fun T => T.card ≤ d)
    let P : GlobalGIPInput N (d + 1) K → Bool := fun y =>
      decide ((∑ T ∈ monomials, if (∀ v ∈ T, y v.1 v.2.1 v.2.2 = true) then coeff T else 0) = c)
    P ∈ GlobalGrpClassD.{u} N (d + 1) K 1 1 := by sorry
theorem thm_1_2_b_ltf_frege (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q) : (∀ (N w0 D_AD : ℕ), 1 ≤ w0 → w0 ≤ D_AD → ∀ (F : CNF N), IsW0CNF w0 F → IsUnsatCNF F → HasAtseriasDalmauFamily F D_AD → ∀ pf : TwoClassFregeSpaceRefutation
          (fun (y : GlobalIPInput N K) i => ip (y.1 i) (y.2 i)) (liftedCNFAxioms F) (GlobalLTFClass N K) (GlobalModLinClass N K Q),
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
          pf_pc.deg ≤ 2 ∧ pf_pc.lineSpace ≤ 3)) := by sorry
theorem thm_1_2_b_ltf_asymptotic (a b : ℕ) (hb : 1 ≤ b) (η C : ℝ) (hη : 0 < η) (hC : 0 < C) : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 6 ≤ N₀ ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
        (∀ v : V, (Finset.univ.filter (G.Adj v)).card = 3) → IsEdgeExpander G η → ∀ (σ : V → Bool), IsOddCharge σ → ∀ (N : ℕ), N₀ ≤ N → ∀ (eEquiv : EdgeType G ≃ Fin N),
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
                (c / 2) * (N : ℝ) ≤ (pf.peakGateSpace₁ : ℝ))) := by sorry
end ProofComplexity.Paper
