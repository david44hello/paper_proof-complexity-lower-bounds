/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import ProofComplexity.Proofs.NonComm.ProjSoundness
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Basic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Foundations for Commutator Simulation (Theorem 1.1(1), Part 2)

Provides:
1. Basic degree, monomial-count, and abelianization lemmas for `FreeAssocRing F (Fin n)`.
2. Abelianization degree lower bound: `pcRefutationDeg (abelianizeSet F ℱ) ≤ pf'.deg`
   for any `NCPC^{2-sided}/F` refutation `pf'` of `ℱ ∪ 𝒞_n`.
3. Canonical sorted words `canonWord`, `sortWord`, and the linear section
   `liftSorted : MvPolynomial (Fin n) F →ₗ[F] FreeAssocRing F (Fin n)` satisfying
   `ncMonomialCount (liftSorted q) = pcMonomialCount q`,
   `ncDeg (liftSorted q) = q.totalDegree`, and `abelianize F (liftSorted q) = q`.
-/

open scoped Classical

namespace ProofComplexity.Proofs.NonComm

open ProofComplexity.NonComm

universe u

/-! ### 0. Coefficient Helpers -/

lemma coeff_single_apply {R X : Type*} [Semiring R] (w u : FreeMonoid X) (c : R) :
    (MonoidAlgebra.single w c).coeff u = if w = u then c else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_one_apply {R X : Type*} [Semiring R] (u : FreeMonoid X) :
    (1 : FreeAssocRing R X).coeff u = if (1 : FreeMonoid X) = u then 1 else 0 := by
  rw [MonoidAlgebra.one_def, coeff_single_apply]

lemma coeff_sum_apply {R X ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → FreeAssocRing R X) (u : FreeMonoid X) :
    (s.sum f).coeff u = s.sum (fun i => (f i).coeff u) := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

lemma as_sum_nc {R X : Type*} [Semiring R] (p : FreeAssocRing R X) :
    p = (ncSupport p).sum (fun w => MonoidAlgebra.single w (p.coeff w)) := by
  ext u
  rw [coeff_sum_apply]
  by_cases hu : u ∈ ncSupport p
  · rw [Finset.sum_eq_single u]
    · simp [coeff_single_apply]
    · intro w _ hne; simp [coeff_single_apply, hne]
    · intro hnot; exact absurd hu hnot
  · rw [Finset.sum_eq_zero]
    · simp only [ncSupport, Finsupp.mem_support_iff, not_not] at hu; exact hu
    · intro w hw
      have hne : w ≠ u := fun h => hu (h ▸ hw)
      simp [coeff_single_apply, hne]

/-! ### 1. Basic `ncDeg`, `ncMonomialCount`, and `abelianize` Lemmas -/

lemma wordDeg_one {X : Type*} : wordDeg (1 : FreeMonoid X) = 0 := by
  simp [wordDeg]

lemma wordDeg_of {X : Type*} (x : X) : wordDeg (FreeMonoid.of x) = 1 := by
  simp [wordDeg]

lemma wordDeg_mul {X : Type*} (w₁ w₂ : FreeMonoid X) :
    wordDeg (w₁ * w₂) = wordDeg w₁ + wordDeg w₂ := by
  simp [wordDeg, FreeMonoid.toList_mul]

lemma ncSupport_zero {R X : Type*} [Semiring R] :
    ncSupport (0 : FreeAssocRing R X) = ∅ := by
  simp [ncSupport]

lemma ncDeg_zero {R X : Type*} [Semiring R] :
    ncDeg (0 : FreeAssocRing R X) = 0 := by
  simp [ncDeg, ncSupport]

lemma ncMonomialCount_zero {R X : Type*} [Semiring R] :
    ncMonomialCount (0 : FreeAssocRing R X) = 0 := by
  simp [ncMonomialCount, ncSupport]

lemma ncSupport_single_subset {R X : Type*} [Semiring R] (w : FreeMonoid X) (c : R) :
    ncSupport (MonoidAlgebra.single w c) ⊆ {w} := by
  intro u hu
  simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_singleton] at hu ⊢
  by_contra hne
  exact hu (by rw [coeff_single_apply, if_neg (Ne.symm hne)])

lemma ncDeg_single_le {R X : Type*} [Semiring R] (w : FreeMonoid X) (c : R) :
    ncDeg (MonoidAlgebra.single w c) ≤ wordDeg w := by
  unfold ncDeg
  refine Finset.sup_le ?_
  intro u hu
  have h := Finset.mem_singleton.mp (ncSupport_single_subset w c hu)
  rw [h]

lemma ncMonomialCount_single_le {R X : Type*} [Semiring R] (w : FreeMonoid X) (c : R) :
    ncMonomialCount (MonoidAlgebra.single w c) ≤ 1 := by
  unfold ncMonomialCount
  calc (ncSupport (MonoidAlgebra.single w c)).card
      ≤ ({w} : Finset (FreeMonoid X)).card := Finset.card_le_card (ncSupport_single_subset w c)
    _ = 1 := Finset.card_singleton w

lemma ncSupport_add_subset {R X : Type*} [Semiring R] (p q : FreeAssocRing R X) :
    ncSupport (p + q) ⊆ ncSupport p ∪ ncSupport q := by
  intro w hw
  simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_union] at hw ⊢
  by_contra h
  push Not at h
  have : (p + q).coeff w = p.coeff w + q.coeff w := by simp
  rw [this, h.1, h.2, add_zero] at hw
  exact hw rfl

lemma ncDeg_add_le {R X : Type*} [Semiring R] (p q : FreeAssocRing R X) :
    ncDeg (p + q) ≤ max (ncDeg p) (ncDeg q) := by
  unfold ncDeg
  calc (ncSupport (p + q)).sup wordDeg
      ≤ (ncSupport p ∪ ncSupport q).sup wordDeg :=
        Finset.sup_mono (ncSupport_add_subset p q)
    _ = max ((ncSupport p).sup wordDeg) ((ncSupport q).sup wordDeg) :=
        Finset.sup_union

lemma ncMonomialCount_add_le {R X : Type*} [Semiring R] (p q : FreeAssocRing R X) :
    ncMonomialCount (p + q) ≤ ncMonomialCount p + ncMonomialCount q := by
  unfold ncMonomialCount
  calc (ncSupport (p + q)).card
      ≤ (ncSupport p ∪ ncSupport q).card := Finset.card_le_card (ncSupport_add_subset p q)
    _ ≤ (ncSupport p).card + (ncSupport q).card := Finset.card_union_le _ _

lemma ncSupport_smul_subset {R X : Type*} [Semiring R] (c : R) (p : FreeAssocRing R X) :
    ncSupport (c • p) ⊆ ncSupport p := by
  intro w hw
  simp only [ncSupport, Finsupp.mem_support_iff] at hw ⊢
  intro h0
  apply hw
  simp [h0]

lemma ncDeg_smul_le {R X : Type*} [Semiring R] (c : R) (p : FreeAssocRing R X) :
    ncDeg (c • p) ≤ ncDeg p :=
  Finset.sup_mono (ncSupport_smul_subset c p)

lemma ncMonomialCount_smul_le {R X : Type*} [Semiring R] (c : R) (p : FreeAssocRing R X) :
    ncMonomialCount (c • p) ≤ ncMonomialCount p :=
  Finset.card_le_card (ncSupport_smul_subset c p)

lemma ncSupport_neg {R X : Type*} [Ring R] (p : FreeAssocRing R X) :
    ncSupport (-p) = ncSupport p := by
  ext w
  simp [ncSupport]

lemma ncDeg_sub_le {R X : Type*} [Ring R] (p q : FreeAssocRing R X) :
    ncDeg (p - q) ≤ max (ncDeg p) (ncDeg q) := by
  rw [sub_eq_add_neg]
  simpa [ncDeg, ncSupport_neg] using ncDeg_add_le p (-q)

lemma ncMonomialCount_sub_le {R X : Type*} [Ring R] (p q : FreeAssocRing R X) :
    ncMonomialCount (p - q) ≤ ncMonomialCount p + ncMonomialCount q := by
  rw [sub_eq_add_neg]
  simpa [ncMonomialCount, ncSupport_neg] using ncMonomialCount_add_le p (-q)

lemma ncDeg_sum_le {R X ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → FreeAssocRing R X) (D : ℕ) (h : ∀ i ∈ s, ncDeg (f i) ≤ D) :
    ncDeg (s.sum f) ≤ D := by
  induction s using Finset.induction_on with
  | empty => simp [ncDeg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (ncDeg_add_le _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) ?_)
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeff_ncVar_mul {R X : Type*} [Semiring R] (x : X) (p : FreeAssocRing R X)
    (w : FreeMonoid X) :
    (ncVar R x * p).coeff w =
      match FreeMonoid.toList w with
      | [] => 0
      | y :: rest => if y = x then p.coeff (FreeMonoid.ofList rest) else 0 := by
  have h1 : ncVar R x * p = MonoidAlgebra.single (FreeMonoid.of x) (1 : R) * p := rfl
  rw [h1, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum]
  cases hw : FreeMonoid.toList w with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.toList.injective (by simpa using hw)
    subst hw1
    apply Finset.sum_eq_zero
    intro u _
    have hne : FreeMonoid.of x * u ≠ (1 : FreeMonoid X) := by
      intro heq
      have := congr_arg FreeMonoid.toList heq
      simp at this
    simp [hne]
  | cons y rest =>
    have hw' : w = FreeMonoid.of y * FreeMonoid.ofList rest :=
      FreeMonoid.toList.injective (by simp [hw])
    by_cases hyx : y = x
    · subst hyx
      have huniq : ∀ u : FreeMonoid X,
          (FreeMonoid.of y * u = w) ↔ (u = FreeMonoid.ofList rest) := by
        intro u
        rw [hw']
        constructor
        · intro heq
          have := congr_arg FreeMonoid.toList heq
          simp at this
          exact FreeMonoid.toList.injective (by simpa using this)
        · intro heq; rw [heq]
      simp only [ite_true]
      by_cases hmem : FreeMonoid.ofList rest ∈ p.coeff.support
      · rw [Finset.sum_eq_single (FreeMonoid.ofList rest)]
        · simp [hw']
        · intro u _ hne
          have : FreeMonoid.of y * u ≠ w := fun h => hne ((huniq u).mp h)
          simp [this]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · simp only [Finsupp.mem_support_iff, not_not] at hmem
          exact hmem.symm
        · intro u hu
          have hne : u ≠ FreeMonoid.ofList rest := fun h => hmem (h ▸ hu)
          have : FreeMonoid.of y * u ≠ w := fun h => hne ((huniq u).mp h)
          simp [this]
    · simp only [hyx, ite_false]
      apply Finset.sum_eq_zero
      intro u _
      have hne : FreeMonoid.of x * u ≠ w := by
        intro heq
        have := congr_arg FreeMonoid.toList heq
        rw [hw] at this
        simp at this
        exact hyx this.1.symm
      simp [hne]

lemma ncSupport_ncVar_mul {R X : Type*} [Semiring R] (x : X) (p : FreeAssocRing R X) :
    ncSupport (ncVar R x * p) = (ncSupport p).image (fun w => FreeMonoid.of x * w) := by
  ext w
  simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_image]
  rw [coeff_ncVar_mul]
  cases hw : FreeMonoid.toList w with
  | nil =>
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro u _ heq
    have := congr_arg FreeMonoid.toList heq
    rw [hw] at this
    simp at this
  | cons y rest =>
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
      constructor
      · intro hne
        refine ⟨FreeMonoid.ofList rest, hne, ?_⟩
        exact FreeMonoid.toList.injective (by simp [hw])
      · rintro ⟨u, hu, heq⟩
        have hlist := congr_arg FreeMonoid.toList heq
        rw [hw] at hlist
        simp at hlist
        have hu' : u = FreeMonoid.ofList rest :=
          FreeMonoid.toList.injective (by simpa using hlist)
        rwa [← hu']
    · simp only [hyx, ite_false, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      intro u _ heq
      have hlist := congr_arg FreeMonoid.toList heq
      rw [hw] at hlist
      simp at hlist
      exact hyx hlist.1.symm

lemma ncMonomialCount_ncVar_mul {R X : Type*} [Semiring R] (x : X) (p : FreeAssocRing R X) :
    ncMonomialCount (ncVar R x * p) = ncMonomialCount p := by
  unfold ncMonomialCount
  rw [ncSupport_ncVar_mul, Finset.card_image_of_injective]
  intro w₁ w₂ h
  have := congr_arg FreeMonoid.toList h
  simp at this
  exact FreeMonoid.toList.injective this

lemma ncDeg_ncVar_mul_le {R X : Type*} [Semiring R] (x : X) (p : FreeAssocRing R X) :
    ncDeg (ncVar R x * p) ≤ ncDeg p + 1 := by
  unfold ncDeg
  rw [ncSupport_ncVar_mul, Finset.sup_image]
  refine Finset.sup_le ?_
  intro w hw
  change wordDeg (FreeMonoid.of x * w) ≤ (ncSupport p).sup wordDeg + 1
  rw [wordDeg_mul, wordDeg_of, add_comm]
  exact Nat.add_le_add_right (Finset.le_sup (f := wordDeg) hw) 1

lemma ncSupport_mul_ncVar_subset {R X : Type*} [Semiring R] (p : FreeAssocRing R X) (x : X) :
    ncSupport (p * ncVar R x) ⊆ (ncSupport p).image (fun w => w * FreeMonoid.of x) := by
  intro w hw
  simp only [ncSupport, Finsupp.mem_support_iff] at hw
  have h1 : p * ncVar R x = p * MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := rfl
  rw [h1, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single] at hw
  by_contra hnot
  apply hw
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum_single_index (by simp)]
  have hne : u * FreeMonoid.of x ≠ w := fun heq => hnot (Finset.mem_image.mpr ⟨u, hu, heq⟩)
  simp [hne]

lemma ncMonomialCount_mul_ncVar_le {R X : Type*} [Semiring R] (p : FreeAssocRing R X) (x : X) :
    ncMonomialCount (p * ncVar R x) ≤ ncMonomialCount p := by
  unfold ncMonomialCount
  calc (ncSupport (p * ncVar R x)).card
      ≤ ((ncSupport p).image (fun w => w * FreeMonoid.of x)).card :=
        Finset.card_le_card (ncSupport_mul_ncVar_subset p x)
    _ ≤ (ncSupport p).card := Finset.card_image_le

lemma ncDeg_mul_ncVar_le {R X : Type*} [Semiring R] (p : FreeAssocRing R X) (x : X) :
    ncDeg (p * ncVar R x) ≤ ncDeg p + 1 := by
  unfold ncDeg
  refine (Finset.sup_mono (ncSupport_mul_ncVar_subset p x)).trans ?_
  rw [Finset.sup_image]
  refine Finset.sup_le ?_
  intro w hw
  change wordDeg (w * FreeMonoid.of x) ≤ (ncSupport p).sup wordDeg + 1
  rw [wordDeg_mul, wordDeg_of]
  exact Nat.add_le_add_right (Finset.le_sup (f := wordDeg) hw) 1

/-! ### 2. Abelianization Degree and Lower Bound -/

/-- Multiplicity vector of a word `w ∈ X*` as an exponent `X →₀ ℕ`. -/
noncomputable def wordExp {X : Type*} (w : FreeMonoid X) : X →₀ ℕ :=
  (FreeMonoid.toList w).foldr (fun x m => m + Finsupp.single x 1) 0

lemma wordExp_one {X : Type*} : wordExp (1 : FreeMonoid X) = 0 := by
  simp [wordExp]

lemma wordExp_of {X : Type*} (x : X) : wordExp (FreeMonoid.of x) = Finsupp.single x 1 := by
  simp [wordExp]

lemma wordExp_mul {X : Type*} (w₁ w₂ : FreeMonoid X) :
    wordExp (w₁ * w₂) = wordExp w₁ + wordExp w₂ := by
  unfold wordExp
  rw [FreeMonoid.toList_mul]
  induction (FreeMonoid.toList w₁) with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    abel

lemma wordExp_sum_eq_wordDeg {X : Type*} (w : FreeMonoid X) :
    (wordExp w).sum (fun _ k => k) = wordDeg w := by
  unfold wordExp wordDeg
  induction (FreeMonoid.toList w) with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp [ih]

lemma abelianize_single {F X : Type*} [CommSemiring F] (w : FreeMonoid X) (c : F) :
    abelianize F (MonoidAlgebra.single w c) = MvPolynomial.monomial (wordExp w) c := by
  have h1 : abelianize F (MonoidAlgebra.single w (1 : F)) =
      MvPolynomial.monomial (wordExp w) (1 : F) := by
    unfold abelianize
    rw [MonoidAlgebra.lift_single, one_smul]
    induction w using FreeMonoid.recOn with
    | one => simp [wordExp_one]
    | of_mul x u ih =>
      change FreeMonoid.lift (fun y => MvPolynomial.X y) (FreeMonoid.of x * u) = _
      rw [map_mul, FreeMonoid.lift_eval_of, ih, wordExp_mul, wordExp_of,
          MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have hmon : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : F) := by
    simp [MonoidAlgebra.smul_single]
  rw [hmon, map_smul, h1, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

lemma abelianize_eq_sum {F X : Type*} [CommSemiring F] (p : FreeAssocRing F X) :
    abelianize F p = (ncSupport p).sum (fun w => MvPolynomial.monomial (wordExp w) (p.coeff w)) := by
  conv_lhs => rw [as_sum_nc p]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  exact abelianize_single w (p.coeff w)

lemma totalDegree_abelianize_le {F X : Type*} [CommSemiring F] (p : FreeAssocRing F X) :
    (abelianize F p).totalDegree ≤ ncDeg p := by
  rw [abelianize_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le ?_
  intro w hw
  calc (MvPolynomial.monomial (wordExp w) (p.coeff w)).totalDegree
      ≤ (wordExp w).sum (fun _ k => k) := MvPolynomial.totalDegree_monomial_le (wordExp w) (p.coeff w)
    _ = wordDeg w := wordExp_sum_eq_wordDeg w
    _ ≤ ncDeg p := Finset.le_sup (f := wordDeg) hw

lemma abelianize_commutator (F : Type u) [Field F] (n : ℕ) (i j : Fin n) :
    abelianize F (ncVar F i * ncVar F j - ncVar F j * ncVar F i) = 0 := by
  simp [abelianize, ncVar, mul_comm]

lemma evalNCPCSteps_append_one {R X : Type*} [Semiring R]
    (steps : List (NCPCStep R X)) (s : NCPCStep R X) :
    evalNCPCSteps (steps ++ [s]) =
      evalNCPCSteps steps ++ [match s with
        | .ax f => f
        | .linComb c₁ c₂ i j =>
            c₁ • ((evalNCPCSteps steps).getD i 0) + c₂ • ((evalNCPCSteps steps).getD j 0)
        | .mulLeft x i => ncVar R x * ((evalNCPCSteps steps).getD i 0)
        | .mulRight i x => ((evalNCPCSteps steps).getD i 0) * ncVar R x] := by
  simp only [evalNCPCSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

lemma evalPCSteps_append_one {F X : Type*} [CommSemiring F]
    (steps : List (PCStep F X)) (s : PCStep F X) :
    evalPCSteps (steps ++ [s]) =
      evalPCSteps steps ++ [match s with
        | .ax f => f
        | .linComb c₁ c₂ i j =>
            c₁ • ((evalPCSteps steps).getD i 0) + c₂ • ((evalPCSteps steps).getD j 0)
        | .mulVar x i => MvPolynomial.X x * ((evalPCSteps steps).getD i 0)] := by
  simp only [evalPCSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

lemma foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (init D : ℕ)
    (hinit : init ≤ D) (hl : ∀ a ∈ l, f a ≤ D) :
    l.foldl (fun acc a => max acc (f a)) init ≤ D := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f a)) (max_le hinit (hl a (by simp)))
      (fun b hb => hl b (by simp [hb]))

lemma le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    ∀ a ∈ l, f a ≤ l.foldl (fun acc b => max acc (f b)) init := by
  have hmono : ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc b => max acc (f b)) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons b rest ih =>
      intro init
      simp only [List.foldl_cons]
      exact (le_max_left init (f b)).trans (ih _)
  induction l generalizing init with
  | nil => intro a ha; simp at ha
  | cons b rest ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    simp only [List.foldl_cons]
    rcases ha with rfl | hrest
    · exact (le_max_right init (f a)).trans (hmono rest _)
    · exact ih _ a hrest

/-- Every `NCPC^{2-sided}/F` refutation of `ℱ ∪ 𝒞_n` abelianizes to a `PC/F` refutation
    of `ℱ_comm` of no larger degree, so `pcRefutationDeg (ℱ_comm) ≤ pf'.deg`. -/
theorem pcRefutationDeg_le_ncpc_commutator (F : Type u) [Field F] (n : ℕ)
    (ℱ : Set (FreeAssocRing F (Fin n)))
    (pf' : NCPCRefutation .twoSided (ℱ ∪ commutatorAxioms F n)) :
    pcRefutationDeg (abelianizeSet F ℱ) ≤ (pf'.deg : WithTop ℕ) := by
  have hex_ax : ∃ a₀ ∈ ℱ, a₀ ∈ pf'.lines := by
    by_contra hno
    push Not at hno
    let ev0 : FreeAssocRing F (Fin n) →ₐ[F] F :=
      MonoidAlgebra.lift F F (FreeMonoid (Fin n)) (FreeMonoid.lift (fun _ => (0 : F)))
    have hkill : ∀ k (hk : k < pf'.steps.length),
        NCPCStepValid .twoSided (commutatorAxioms F n) k (pf'.steps[k]'hk) := by
      intro k hk
      have hv := pf'.valid k hk
      cases hs : pf'.steps[k]'hk with
      | ax f =>
        rw [hs] at hv
        rcases hv with hfF | hfC
        · exfalso
          have hmem : f ∈ evalNCPCSteps pf'.steps := by
            have hax_mem : NCPCStep.ax f ∈ pf'.steps := hs ▸ List.getElem_mem hk
            have hstep : ∀ (l : List (NCPCStep F (Fin n))),
                NCPCStep.ax f ∈ l → f ∈ evalNCPCSteps l := by
              intro l
              induction l using List.reverseRecOn with
              | nil => intro h; simp at h
              | append_singleton init s ih =>
                intro h
                rw [evalNCPCSteps_append_one]
                rcases List.mem_append.mp h with h1 | h2
                · exact List.mem_append_left _ (ih h1)
                · simp only [List.mem_singleton] at h2
                  subst h2
                  exact List.mem_append_right _ (by simp)
            exact hstep pf'.steps hax_mem
          exact hno f hfF hmem
        · exact hfC
      | linComb _ _ _ _ => rw [hs] at hv; exact hv
      | mulLeft _ _ => rw [hs] at hv; exact hv
      | mulRight _ _ => rw [hs] at hv; exact hv
    have pfC : NCPCRefutation .twoSided (commutatorAxioms F n) :=
      ⟨pf'.steps, pf'.nonempty, hkill, pf'.refutes⟩
    have htop : ncpcDeg .twoSided (commutatorAxioms F n) = ⊤ := by
      apply ncpcDeg_eq_top_of_ringHom ev0.toRingHom
      rintro p ⟨i, j, _, rfl⟩
      simp [RingHom.coe_coe, ev0, ncVar]
    have hle : ncpcDeg .twoSided (commutatorAxioms F n) ≤ (pfC.deg : WithTop ℕ) :=
      sInf_le ⟨pfC, le_rfl⟩
    rw [htop] at hle
    exact (WithTop.coe_ne_top (a := pfC.deg)) (top_le_iff.mp hle)
  rcases hex_ax with ⟨a₀, ha₀_mem, ha₀_line⟩
  let mapStep : NCPCStep F (Fin n) → PCStep F (Fin n)
    | .ax f => if f ∈ ℱ then .ax (abelianize F f) else .linComb 0 0 1 1
    | .linComb c₁ c₂ i j => .linComb c₁ c₂ (i + 2) (j + 2)
    | .mulLeft x i => .mulVar x (i + 2)
    | .mulRight i x => .mulVar x (i + 2)
  let pcSteps : List (PCStep F (Fin n)) :=
    [.ax (abelianize F a₀), .linComb 0 0 0 0] ++ pf'.steps.map mapStep
  have heval_map : ∀ (l : List (NCPCStep F (Fin n))),
      (∀ k (hk : k < l.length), NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) k (l[k]'hk)) →
      evalPCSteps ([.ax (abelianize F a₀), .linComb 0 0 0 0] ++ l.map mapStep) =
        [abelianize F a₀, 0] ++ (evalNCPCSteps l).map (abelianize F) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      simp [evalPCSteps, evalNCPCSteps, List.getD]
    | append_singleton init s ih =>
      intro hv
      have hv_init : ∀ k (hk : k < init.length),
          NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) k (init[k]'hk) := by
        intro k hk
        have h := hv k (by simp; omega)
        simpa [List.getElem_append_left hk] using h
      have hs_v : NCPCStepValid .twoSided (ℱ ∪ commutatorAxioms F n) init.length s := by
        simpa using hv init.length (by simp)
      have hih := ih hv_init
      have hgetD : ∀ i,
          ([abelianize F a₀, 0] ++ (evalNCPCSteps init).map (abelianize F)).getD (i + 2) 0 =
            abelianize F ((evalNCPCSteps init).getD i 0) := by
        intro i
        by_cases hi : i < (evalNCPCSteps init).length
        · simp [List.getD, hi]
        · have hi' : (evalNCPCSteps init).length ≤ i := Nat.le_of_not_lt hi
          simp [List.getD, List.getElem?_eq_none hi']
      rw [List.map_append, List.map_singleton, ← List.append_assoc,
          evalPCSteps_append_one, hih, evalNCPCSteps_append_one,
          List.map_append, List.map_singleton, List.append_assoc]
      congr 2
      cases s with
      | ax f =>
        dsimp only [mapStep]
        by_cases hf : f ∈ ℱ
        · simp [hf]
        · simp only [hf, ite_false]
          have hC : f ∈ commutatorAxioms F n := by
            rcases hs_v with hF | hC
            · exact absurd hF hf
            · exact hC
          rcases hC with ⟨i, j, _, rfl⟩
          simp [List.getD, abelianize_commutator]
      | linComb c₁ c₂ i j =>
        dsimp only [mapStep]
        rw [hgetD i, hgetD j, map_add, map_smul, map_smul]
      | mulLeft x i =>
        dsimp only [mapStep]
        rw [hgetD i, map_mul, abelianize, ncVar]
        simp
      | mulRight i x =>
        dsimp only [mapStep]
        rw [hgetD i, map_mul, mul_comm, abelianize, ncVar]
        simp
  have hlines : evalPCSteps pcSteps = [abelianize F a₀, 0] ++ pf'.lines.map (abelianize F) :=
    heval_map pf'.steps pf'.valid
  have hne : pcSteps ≠ [] := by simp [pcSteps]
  have hvalid : ∀ k (hk : k < pcSteps.length),
      PCStepValid (abelianizeSet F ℱ) k (pcSteps[k]'hk) := by
    intro k hk
    match k with
    | 0 => exact ⟨a₀, ha₀_mem, rfl⟩
    | 1 => exact ⟨by omega, by omega⟩
    | k + 2 =>
      have hk' : k < pf'.steps.length := by simp [pcSteps] at hk; omega
      have hget : pcSteps[k + 2]'hk = mapStep (pf'.steps[k]'hk') := by
        simp [pcSteps]
      rw [hget]
      have hv := pf'.valid k hk'
      cases hs : pf'.steps[k]'hk' with
      | ax f =>
        rw [hs] at hv
        dsimp only [mapStep]
        by_cases hf : f ∈ ℱ
        · simp only [hf, ite_true]
          exact ⟨f, hf, rfl⟩
        · simp only [hf, ite_false]
          exact ⟨by omega, by omega⟩
      | linComb c₁ c₂ i j =>
        rw [hs] at hv
        simp only [NCPCStepValid] at hv
        exact ⟨by omega, by omega⟩
      | mulLeft x i =>
        rw [hs] at hv
        simp only [NCPCStepValid] at hv
        exact Nat.add_lt_add_right hv.2 2
      | mulRight i x =>
        rw [hs] at hv
        simp only [NCPCStepValid] at hv
        exact Nat.add_lt_add_right hv.2 2
  have href : (evalPCSteps pcSteps).getLast (evalPCSteps_ne_nil hne) = 1 := by
    have hmap_ne : pf'.lines.map (abelianize F) ≠ [] := by
      simp [NCPCRefutation.lines, evalNCPCSteps_ne_nil pf'.nonempty]
    have hlast : ([abelianize F a₀, 0] ++ pf'.lines.map (abelianize F)).getLast
        (by simp) = (pf'.lines.map (abelianize F)).getLast hmap_ne :=
      List.getLast_append_of_ne_nil _ hmap_ne
    have hlast2 : (pf'.lines.map (abelianize F)).getLast hmap_ne =
        abelianize F (pf'.lines.getLast (evalNCPCSteps_ne_nil pf'.nonempty)) :=
      List.getLast_map (f := abelianize F) _
    calc (evalPCSteps pcSteps).getLast (evalPCSteps_ne_nil hne)
        = ([abelianize F a₀, 0] ++ pf'.lines.map (abelianize F)).getLast (by simp) := by
          simp [hlines]
      _ = abelianize F (pf'.lines.getLast (evalNCPCSteps_ne_nil pf'.nonempty)) := by
          rw [hlast, hlast2]
      _ = abelianize F 1 := by
          have href' : pf'.lines.getLast (evalNCPCSteps_ne_nil pf'.nonempty) = 1 := pf'.refutes
          rw [href']
      _ = 1 := map_one _
  let pc : PCRefutation (abelianizeSet F ℱ) := ⟨pcSteps, hne, hvalid, href⟩
  have hdeg_le : pc.deg ≤ pf'.deg := by
    unfold PCRefutation.deg PCRefutation.lines
    rw [hlines]
    apply foldl_max_le _ _ _ _ (Nat.zero_le _)
    intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hq
    rcases hq with (rfl | rfl) | ⟨p, hp, rfl⟩
    · exact (totalDegree_abelianize_le a₀).trans (le_foldl_max ncDeg pf'.lines 0 a₀ ha₀_line)
    · simp
    · exact (totalDegree_abelianize_le p).trans (le_foldl_max ncDeg pf'.lines 0 p hp)
  exact sInf_le ⟨pc, WithTop.coe_le_coe.mpr hdeg_le⟩

/-! ### 3. Canonical Sorted Words and `liftSorted` -/

/-- The canonical lexicographically sorted list of variables for exponent vector `m : Fin n →₀ ℕ`. -/
def canonList {n : ℕ} (m : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (m i) i)

/-- The canonical sorted monomial `canonWord m ∈ FreeMonoid (Fin n)`. -/
def canonWord {n : ℕ} (m : Fin n →₀ ℕ) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList (canonList m)

lemma count_canonList {n : ℕ} (m : Fin n →₀ ℕ) (j : Fin n) :
    (canonList m).count j = m j := by
  unfold canonList
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap (fun i => List.replicate (m i) i)).count j = if j ∈ l then m j else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hnd.2,
          List.mem_cons]
      by_cases hja : j = a
      · subst hja
        simp [hnd.1]
      · have hne : (a == j) = false := beq_false_of_ne (Ne.symm hja)
        simp [hja, hne]
  rw [h1 (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

lemma count_toList_eq_wordExp {n : ℕ} (w : FreeMonoid (Fin n)) (j : Fin n) :
    (FreeMonoid.toList w).count j = wordExp w j := by
  unfold wordExp
  induction (FreeMonoid.toList w) with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases haj : a = j
    · subst haj; simp
    · have hne : (a == j) = false := beq_false_of_ne haj
      simp [haj, hne]

lemma wordExp_canonWord {n : ℕ} (m : Fin n →₀ ℕ) :
    wordExp (canonWord m) = m := by
  ext j
  rw [← count_toList_eq_wordExp, canonWord, FreeMonoid.toList_ofList, count_canonList]

lemma canonWord_injective {n : ℕ} : Function.Injective (@canonWord n) := by
  intro m₁ m₂ h
  have := congr_arg wordExp h
  simpa [wordExp_canonWord] using this

lemma wordDeg_canonWord {n : ℕ} (m : Fin n →₀ ℕ) :
    wordDeg (canonWord m) = m.sum (fun _ k => k) := by
  rw [← wordExp_sum_eq_wordDeg, wordExp_canonWord]

lemma pairwise_canonList {n : ℕ} (m : Fin n →₀ ℕ) :
    (canonList m).Pairwise (· ≤ ·) := by
  unfold canonList
  have h : ∀ (l : List (Fin n)), l.Pairwise (· ≤ ·) →
      (l.flatMap (fun i => List.replicate (m i) i)).Pairwise (· ≤ ·) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih hp.2, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · intro x hx y hy
        rw [List.mem_replicate] at hx
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨b, hb, hyb⟩
        rw [List.mem_replicate] at hyb
        rw [hx.2, hyb.2]
        exact hp.1 b hb
  apply h
  exact (List.pairwise_lt_finRange n).imp (fun hlt => le_of_lt hlt)

/-- The canonical sorted word associated with any word `w ∈ FreeMonoid (Fin n)`. -/
noncomputable def sortWord {n : ℕ} (w : FreeMonoid (Fin n)) : FreeMonoid (Fin n) :=
  canonWord (wordExp w)

lemma wordExp_sortWord {n : ℕ} (w : FreeMonoid (Fin n)) :
    wordExp (sortWord w) = wordExp w :=
  wordExp_canonWord (wordExp w)

lemma wordDeg_sortWord {n : ℕ} (w : FreeMonoid (Fin n)) :
    wordDeg (sortWord w) = wordDeg w := by
  rw [sortWord, wordDeg_canonWord, wordExp_sum_eq_wordDeg]

lemma perm_toList_sortWord {n : ℕ} (w : FreeMonoid (Fin n)) :
    (FreeMonoid.toList w).Perm (FreeMonoid.toList (sortWord w)) := by
  rw [List.perm_iff_count]
  intro j
  rw [count_toList_eq_wordExp, count_toList_eq_wordExp, wordExp_sortWord]

lemma eq_sortWord_of_pairwise {n : ℕ} (w : FreeMonoid (Fin n))
    (h : (FreeMonoid.toList w).Pairwise (· ≤ ·)) :
    w = sortWord w := by
  apply FreeMonoid.toList.injective
  have hperm := perm_toList_sortWord w
  have h2 : (FreeMonoid.toList (sortWord w)).Pairwise (· ≤ ·) := by
    simpa [sortWord, canonWord] using pairwise_canonList (wordExp w)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h h2

/-- Lift a commutative polynomial `q ∈ F[x_0, ..., x_{n-1}]` to its canonical sorted
    non-commutative normal form in `F⟨x_0, ..., x_{n-1}⟩`. -/
noncomputable def liftSorted (F : Type u) [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) : FreeAssocRing F (Fin n) :=
  q.support.sum (fun m => MonoidAlgebra.single (canonWord m) (q.coeff m))

lemma coeff_liftSorted {F : Type u} [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) (w : FreeMonoid (Fin n)) :
    (liftSorted F q).coeff w = if w = canonWord (wordExp w) then q.coeff (wordExp w) else 0 := by
  unfold liftSorted
  rw [coeff_sum_apply]
  split_ifs with hw
  · by_cases hm : wordExp w ∈ q.support
    · rw [Finset.sum_eq_single (wordExp w)]
      · rw [coeff_single_apply]; split_ifs with h
        · rfl
        · exact absurd hw.symm h
      · intro m _ hne
        have hne' : canonWord m ≠ w := by
          intro heq; apply hne; rw [← wordExp_canonWord m, heq]
        rw [coeff_single_apply]; split_ifs with h
        · exact absurd h hne'
        · rfl
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · simp only [MvPolynomial.mem_support_iff, not_not] at hm
        exact hm.symm
      · intro m hm'
        have hne' : canonWord m ≠ w := by
          intro heq; apply hm; rwa [← heq, wordExp_canonWord]
        rw [coeff_single_apply]; split_ifs with h
        · exact absurd h hne'
        · rfl
  · apply Finset.sum_eq_zero
    intro m _
    have hne' : canonWord m ≠ w := by
      intro heq; apply hw; rw [← heq, wordExp_canonWord]
    rw [coeff_single_apply]; split_ifs with h
    · exact absurd h hne'
    · rfl

lemma ncSupport_liftSorted {F : Type u} [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) :
    ncSupport (liftSorted F q) = q.support.image canonWord := by
  ext w
  simp only [ncSupport, Finsupp.mem_support_iff, Finset.mem_image, MvPolynomial.mem_support_iff]
  rw [coeff_liftSorted]
  constructor
  · intro hne
    by_cases hw : w = canonWord (wordExp w)
    · rw [if_pos hw] at hne
      exact ⟨wordExp w, hne, hw.symm⟩
    · rw [if_neg hw] at hne
      exact absurd rfl hne
  · rintro ⟨m, hm, rfl⟩
    rw [wordExp_canonWord, if_pos rfl]
    exact hm

lemma ncMonomialCount_liftSorted {F : Type u} [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) :
    ncMonomialCount (liftSorted F q) = pcMonomialCount q := by
  unfold ncMonomialCount pcMonomialCount
  rw [ncSupport_liftSorted, Finset.card_image_of_injective _ canonWord_injective]

lemma ncDeg_liftSorted {F : Type u} [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) :
    ncDeg (liftSorted F q) = q.totalDegree := by
  unfold ncDeg MvPolynomial.totalDegree
  rw [ncSupport_liftSorted, Finset.sup_image]
  refine Finset.sup_congr rfl ?_
  intro m _
  exact wordDeg_canonWord m

lemma liftSorted_zero {F : Type u} [CommSemiring F] {n : ℕ} :
    liftSorted F (0 : MvPolynomial (Fin n) F) = 0 := by
  simp [liftSorted]

lemma liftSorted_one {F : Type u} [CommSemiring F] {n : ℕ} :
    liftSorted F (1 : MvPolynomial (Fin n) F) = 1 := by
  ext w
  rw [coeff_liftSorted, coeff_one_apply]
  have h1_canon : (1 : FreeMonoid (Fin n)) = canonWord 0 :=
    FreeMonoid.toList.injective (by simp [canonWord, canonList])
  by_cases hw1 : w = 1
  · subst hw1
    rw [wordExp_one, if_pos h1_canon, if_pos rfl, MvPolynomial.coeff_one, if_pos rfl]
  · rw [if_neg (Ne.symm hw1)]
    by_cases hw : w = canonWord (wordExp w)
    · rw [if_pos hw]
      have hne0 : wordExp w ≠ 0 := by
        intro h0; apply hw1; rw [hw, h0, ← h1_canon]
      rw [MvPolynomial.coeff_one, if_neg hne0.symm]
    · rw [if_neg hw]

lemma liftSorted_add {F : Type u} [CommSemiring F] {n : ℕ}
    (q₁ q₂ : MvPolynomial (Fin n) F) :
    liftSorted F (q₁ + q₂) = liftSorted F q₁ + liftSorted F q₂ := by
  ext w
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_liftSorted, coeff_liftSorted, coeff_liftSorted]
  split_ifs with h
  · exact MvPolynomial.coeff_add (wordExp w) q₁ q₂
  · simp

lemma liftSorted_smul {F : Type u} [CommSemiring F] {n : ℕ}
    (c : F) (q : MvPolynomial (Fin n) F) :
    liftSorted F (c • q) = c • liftSorted F q := by
  ext w
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_liftSorted, coeff_liftSorted]
  split_ifs with h
  · rw [MvPolynomial.coeff_smul, smul_eq_mul]
  · simp

lemma abelianize_liftSorted {F : Type u} [CommSemiring F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) :
    abelianize F (liftSorted F q) = q := by
  unfold liftSorted
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [abelianize_single, wordExp_canonWord]

lemma liftSorted_abelianize_eq_sum_sortWord {F : Type u} [CommSemiring F] {n : ℕ}
    (p : FreeAssocRing F (Fin n)) :
    liftSorted F (abelianize F p) =
      (ncSupport p).sum (fun w => MonoidAlgebra.single (sortWord w) (p.coeff w)) := by
  ext u
  rw [coeff_liftSorted, abelianize_eq_sum, coeff_sum_apply]
  rw [MvPolynomial.coeff_sum]
  by_cases hu : u = canonWord (wordExp u)
  · rw [if_pos hu]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [MvPolynomial.coeff_monomial, coeff_single_apply]
    have hiff : wordExp w = wordExp u ↔ sortWord w = u := by
      constructor
      · intro h; rw [sortWord, h, ← hu]
      · intro h; rw [← h, wordExp_sortWord]
    by_cases h : wordExp w = wordExp u
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun heq => h (hiff.mpr heq))]
  · rw [if_neg hu]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have hne : sortWord w ≠ u := by
      intro heq; apply hu; rw [← heq, sortWord, wordExp_canonWord]
    rw [coeff_single_apply, if_neg hne]

lemma p_sub_liftSorted_abelianize {F : Type u} [Field F] {n : ℕ}
    (p : FreeAssocRing F (Fin n)) :
    p - liftSorted F (abelianize F p) =
      (ncSupport p).sum (fun w =>
        (p.coeff w) • (MonoidAlgebra.single w (1 : F) - MonoidAlgebra.single (sortWord w) 1)) := by
  rw [liftSorted_abelianize_eq_sum_sortWord]
  conv_lhs => arg 1; rw [as_sum_nc p]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [smul_sub, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end ProofComplexity.Proofs.NonComm
