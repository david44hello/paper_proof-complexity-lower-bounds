/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import ProofComplexity.Defs.Positivstellensatz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Irreducible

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
