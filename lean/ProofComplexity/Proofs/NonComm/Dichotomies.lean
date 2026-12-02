/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.NonCommAlgebra
public import ProofComplexity.Proofs.NonComm.ExpSeparation
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# One-Sided vs. Two-Sided and Dynamic vs. Static Degree Dichotomies

Proofs of Theorem 1.1(2):
- `thm_1_1_2_xy_dichotomy`: `{xy - 1, y}` over every field `F`
- `thm_1_1_2_xyz_dichotomy`: `{xyz - 1, y}` over every field `F`
- `thm_1_1_2_chain_dichotomy`: `ℱ_d^(n)` over every field `F` for all `d ≥ 2`, `n ≥ 1`
-/

open scoped Classical
open ProofComplexity.NonComm

namespace ProofComplexity.Proofs.NonComm.Parts23

universe u

/-! ### Shared helpers for `NCPC` / `NCNS` mode lifting and field leading-word degree -/

section ModeLifting

variable {R X : Type*} [Semiring R]

private def ncpcLiftToTwoSided {mode : NCPCMode} {ℱ : Set (FreeAssocRing R X)}
    (pf : NCPCRefutation mode ℱ) : NCPCRefutation .twoSided ℱ where
  steps := pf.steps
  nonempty := pf.nonempty
  valid := by
    intro k hk
    have h := pf.valid k hk
    cases hs : pf.steps[k]'hk <;> rw [hs] at h
    · exact h
    · exact h
    · exact ⟨Or.inr rfl, h.2⟩
    · exact ⟨Or.inr rfl, h.2⟩
  refutes := pf.refutes

private lemma ncpcDeg_twoSided_le (mode : NCPCMode) (ℱ : Set (FreeAssocRing R X)) :
    ncpcDeg .twoSided ℱ ≤ ncpcDeg mode ℱ := by
  apply le_sInf
  rintro d ⟨pf, hpf⟩
  exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨ncpcLiftToTwoSided pf, hpf⟩

private noncomputable def ncnsLeftToTwoSided {ℱ : Set (FreeAssocRing R X)}
    (pf : NCNSLeftRefutation ℱ) : NCNSTwoSidedRefutation ℱ where
  terms := pf.terms.map (fun t => (t.1, t.2, 1))
  axioms_mem := by
    intro term hmem
    rcases List.mem_map.mp hmem with ⟨t, ht, rfl⟩
    exact pf.axioms_mem t ht
  sum_eq_one := by
    simpa [List.map_map, Function.comp_def, mul_one] using pf.sum_eq_one

private lemma ncnsLeftToTwoSided_deg {ℱ : Set (FreeAssocRing R X)}
    (pf : NCNSLeftRefutation ℱ) :
    (ncnsLeftToTwoSided pf).deg = pf.deg := by
  unfold NCNSTwoSidedRefutation.deg NCNSLeftRefutation.deg ncnsLeftToTwoSided
  simp [List.foldl_map, mul_one]

private lemma ncnsTwoSidedDeg_le_left (ℱ : Set (FreeAssocRing R X)) :
    ncnsTwoSidedDeg ℱ ≤ ncnsLeftDeg ℱ := by
  apply le_sInf
  rintro d ⟨pf, hpf⟩
  exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨ncnsLeftToTwoSided pf, by rwa [ncnsLeftToTwoSided_deg]⟩

end ModeLifting

section FieldMaxWord

variable {F X : Type*} [Field F]

/-- Over a field `F`, multiplying a nonzero `L` on the right by `mon - 1` (with `wordDeg mon ≥ 1`)
    produces a polynomial of degree `≥ wordDeg mon`. -/
private lemma ncDeg_mul_single_sub_one_ge {L : FreeAssocRing F X} (hL : L ≠ 0)
    (mon : FreeMonoid X) (hmon : 1 ≤ wordDeg mon) :
    wordDeg mon ≤ ncDeg (L * (MonoidAlgebra.single mon 1 - 1)) := by
  have hne : (ncSupport L).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hL
    ext w
    have : w ∉ ncSupport L := by simp [hemp]
    rw [mem_ncSupport_iff, not_not] at this
    simpa using this
  rcases Finset.exists_max_image (ncSupport L) wordDeg hne with ⟨u, hu, hmax⟩
  have hcoeff_ne : (L * (MonoidAlgebra.single mon 1 - 1)).coeff (u * mon) ≠ 0 := by
    rw [mul_sub, mul_one, ncCoeff_sub]
    have h1 : (L * MonoidAlgebra.single mon (1 : F)).coeff (u * mon) = L.coeff u := by
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul u]
      · simp
      · intro u' _
        constructor
        · intro h
          have hl := congr_arg FreeMonoid.toList h
          simp only [FreeMonoid.toList_mul] at hl
          exact FreeMonoid.toList.injective (List.append_cancel_right hl)
        · rintro rfl; rfl
    have h2 : L.coeff (u * mon) = 0 := by
      by_contra hne0
      have hmem : u * mon ∈ ncSupport L := (mem_ncSupport_iff).mpr hne0
      have hle := hmax (u * mon) hmem
      rw [wordDeg_mul] at hle
      omega
    rw [h1, h2, sub_zero]
    exact (mem_ncSupport_iff).mp hu
  have hmem : u * mon ∈ ncSupport (L * (MonoidAlgebra.single mon 1 - 1)) :=
    (mem_ncSupport_iff).mpr hcoeff_ne
  have hle : wordDeg (u * mon) ≤ ncDeg (L * (MonoidAlgebra.single mon 1 - 1)) :=
    Finset.le_sup (f := wordDeg) hmem
  rw [wordDeg_mul] at hle
  omega

/-- Over a field `F`, multiplying `L * (mon - 1) * R'` with `L ≠ 0`, `R' ≠ 0`, and `wordDeg mon ≥ 1`
    produces a polynomial of degree `≥ wordDeg mon`. -/
private lemma ncDeg_twoSided_single_sub_one_ge {L R' : FreeAssocRing F X}
    (hL : L ≠ 0) (hR : R' ≠ 0) (mon : FreeMonoid X) (hmon : 1 ≤ wordDeg mon) :
    wordDeg mon ≤ ncDeg (L * (MonoidAlgebra.single mon 1 - 1) * R') := by
  have hneL : (ncSupport L).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; apply hL; ext w
    have : w ∉ ncSupport L := by simp [hemp]
    rw [mem_ncSupport_iff, not_not] at this; simpa using this
  have hneR : (ncSupport R').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; apply hR; ext w
    have : w ∉ ncSupport R' := by simp [hemp]
    rw [mem_ncSupport_iff, not_not] at this; simpa using this
  rcases Finset.exists_max_image (ncSupport L) wordDeg hneL with ⟨u, hu, hmaxL⟩
  rcases Finset.exists_max_image (ncSupport R') wordDeg hneR with ⟨v, hv, hmaxR⟩
  have hcoeff_ne : (L * (MonoidAlgebra.single mon 1 - 1) * R').coeff (u * mon * v) ≠ 0 := by
    rw [mul_sub, sub_mul, mul_one, ncCoeff_sub]
    have h2 : (L * R').coeff (u * mon * v) = 0 := by
      by_contra hne0
      rcases ncSupport_mul_mem ((mem_ncSupport_iff).mpr hne0) with ⟨u', hu', v', hv', hmul⟩
      have hdeg := congr_arg wordDeg hmul
      simp only [wordDeg_mul] at hdeg
      have := hmaxL u' hu'
      have := hmaxR v' hv'
      omega
    have h1 : (L * MonoidAlgebra.single mon (1 : F) * R').coeff (u * mon * v) =
        L.coeff u * R'.coeff v := by
      rw [MonoidAlgebra.coeff_mul]
      rw [Finsupp.sum]
      rw [Finset.sum_eq_single (u * mon)]
      · rw [Finsupp.sum, Finset.sum_eq_single v]
        · rw [if_pos rfl, MonoidAlgebra.coeff_mul_single_eq_coeff_mul u]
          · simp
          · intro u' _
            constructor
            · intro h
              have hl := congr_arg FreeMonoid.toList h
              simp only [FreeMonoid.toList_mul] at hl
              exact FreeMonoid.toList.injective (List.append_cancel_right hl)
            · rintro rfl; rfl
        · intro v' hv' hvne
          split_ifs with hmul
          · exfalso
            have hl := congr_arg FreeMonoid.toList hmul
            simp only [FreeMonoid.toList_mul] at hl
            exact hvne (FreeMonoid.toList.injective (List.append_cancel_left hl))
          · rfl
        · intro hvnot
          exact absurd hv hvnot
      · intro a ha hane
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro v' hv'
        split_ifs with hmul
        · exfalso
          -- a ∈ supp(L * single mon 1), so a = u' * mon with u' ∈ supp L
          rcases ncSupport_mul_mem ha with ⟨u', hu', m', hm', rfl⟩
          rw [mem_ncSupport_iff, ncCoeff_single] at hm'
          have hm'_eq : m' = mon := by
            by_contra h
            rw [if_neg (Ne.symm h)] at hm'
            exact hm' rfl
          subst hm'_eq
          have hdeg := congr_arg wordDeg hmul
          simp only [wordDeg_mul] at hdeg
          have hlu := hmaxL u' hu'
          have hrv := hmaxR v' hv'
          have hlen_u : u'.toList.length = u.toList.length := by
            simp only [wordDeg] at hdeg hlu hrv; omega
          have hl := congr_arg FreeMonoid.toList hmul
          simp only [FreeMonoid.toList_mul, List.append_assoc] at hl
          have hu_eq : u'.toList = u.toList := by
            have := List.append_inj hl hlen_u
            exact this.1
          exact hane (by rw [FreeMonoid.toList.injective hu_eq])
        · rfl
      · intro hnot
        exfalso
        apply hnot
        change u * mon ∈ ncSupport (L * MonoidAlgebra.single mon (1 : F))
        rw [mem_ncSupport_iff, MonoidAlgebra.coeff_mul_single_eq_coeff_mul u]
        · simpa using (mem_ncSupport_iff).mp hu
        · intro u' _
          constructor
          · intro h
            have hl := congr_arg FreeMonoid.toList h
            simp only [FreeMonoid.toList_mul] at hl
            exact FreeMonoid.toList.injective (List.append_cancel_right hl)
          · rintro rfl; rfl
    rw [h1, h2, sub_zero]
    exact mul_ne_zero ((mem_ncSupport_iff).mp hu) ((mem_ncSupport_iff).mp hv)
  have hmem : u * mon * v ∈ ncSupport (L * (MonoidAlgebra.single mon 1 - 1) * R') :=
    (mem_ncSupport_iff).mpr hcoeff_ne
  have hle : wordDeg (u * mon * v) ≤ ncDeg (L * (MonoidAlgebra.single mon 1 - 1) * R') :=
    Finset.le_sup (f := wordDeg) hmem
  simp only [wordDeg_mul] at hle
  omega

/-- All-zero variable evaluation `F⟨X⟩ →+* F` sending every indeterminate to `0`. -/
private noncomputable def evalZero (F : Type u) [Field F] (X : Type*) :
    FreeAssocRing F X →+* F :=
  MonoidAlgebra.liftNCRingHom (RingHom.id F) (FreeMonoid.lift (fun _ => (0 : F)))
    (fun r w => Commute.all r _)

private lemma evalZero_smul {F : Type u} [Field F] {X : Type*} (c : F) (p : FreeAssocRing F X) :
    evalZero F X (c • p) = c * evalZero F X p := by
  have h : c • p = MonoidAlgebra.single (1 : FreeMonoid X) c * p := by
    ext w; simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single_one_mul]
  rw [h, map_mul]
  simp [evalZero, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]

private lemma evalZero_ncVar {F : Type u} [Field F] {X : Type*} (x : X) :
    evalZero F X (ncVar F x) = 0 := by
  simp [evalZero, ncVar, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]

/-- General linear functional `p ↦ ∑_{w : pred w.toList} p.coeff w` on `F⟨X⟩`. -/
private noncomputable def wordPredFunc (F : Type u) [Field F] {X : Type*}
    (pred : List X → Bool) : FreeAssocRing F X →+ F where
  toFun p := p.coeff.sum (fun w c => if pred w.toList then c else 0)
  map_zero' := by simp
  map_add' p q := by
    simp only [MonoidAlgebra.coeff_add]
    rw [Finsupp.sum_add_index']
    · intro w; simp
    · intro w c₁ c₂; split_ifs <;> simp

private lemma wordPredFunc_smul {F : Type u} [Field F] {X : Type*}
    (pred : List X → Bool) (c : F) (p : FreeAssocRing F X) :
    wordPredFunc F pred (c • p) = c * wordPredFunc F pred p := by
  change (c • p).coeff.sum (fun w r => if pred w.toList then r else 0) =
    c * p.coeff.sum (fun w r => if pred w.toList then r else 0)
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

private lemma wordPredFunc_single {F : Type u} [Field F] {X : Type*}
    (pred : List X → Bool) (w : FreeMonoid X) (c : F) :
    wordPredFunc F pred (MonoidAlgebra.single w c) = if pred w.toList then c else 0 := by
  change (MonoidAlgebra.single w c).coeff.sum (fun u r => if pred u.toList then r else 0) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- Right-ideal impossibility via `wordPredFunc`: if `λ(f * u) = 0` for all `f ∈ ℱ` and words `u`,
    while `λ(1) ≠ 0`, then no `NCPC^right` refutation of `ℱ` exists. -/
private lemma no_ncpc_right_of_wordPredFunc {F : Type u} [Field F] {X : Type*}
    {ℱ : Set (FreeAssocRing F X)} (pred : List X → Bool)
    (h1 : pred [] = true)
    (hax : ∀ f ∈ ℱ, ∀ u : FreeMonoid X,
      wordPredFunc F pred (f * MonoidAlgebra.single u 1) = 0) :
    ncpcDeg .right ℱ = ⊤ := by
  have hempty : IsEmpty (NCPCRefutation .right ℱ) := by
    refine ⟨fun pf => ?_⟩
    have hkill : ∀ (k : ℕ) (hk : k < pf.steps.length) (u : FreeMonoid X),
        wordPredFunc F pred
          ((evalNCPCSteps pf.steps)[k]'(by rwa [evalNCPCSteps_length]) *
            MonoidAlgebra.single u 1) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk u
        rw [evalNCPCSteps_getElem pf.steps k hk]
        have hval := pf.valid k hk
        cases hs : pf.steps[k]'hk with
        | ax f =>
          rw [hs] at hval
          exact hax f hval u
        | linComb c₁ c₂ i j =>
          rw [hs] at hval
          rcases hval with ⟨hi, hj⟩
          have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
          have hj_len : j < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hj]
          have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
              (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
            rw [← hsp] at hpref
            have hi_ev : i < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hi hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
          have hget_j : (evalNCPCSteps (pf.steps.take k)).getD j 0 =
              (evalNCPCSteps pf.steps)[j]'(by rw [evalNCPCSteps_length]; exact lt_trans hj hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) j hj_len
            rw [← hsp] at hpref
            have hj_ev : j < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hj hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_ev] using hpref.symm
          simp only [stepEval, add_mul, smul_mul_assoc, map_add, wordPredFunc_smul,
            hget_i, hget_j, ih i hi (lt_trans hi hk) u, ih j hj (lt_trans hj hk) u, mul_zero, add_zero]
        | mulLeft x i =>
          rw [hs] at hval
          rcases hval with ⟨hmode, _⟩
          cases hmode with
          | inl h => cases h
          | inr h => cases h
        | mulRight i x =>
          rw [hs] at hval
          rcases hval with ⟨_, hi⟩
          have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
          have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
              (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
            rw [← hsp] at hpref
            have hi_ev : i < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hi hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
          simp only [stepEval, hget_i, mul_assoc, ncVar, MonoidAlgebra.single_mul_single, one_mul]
          exact ih i hi (lt_trans hi hk) (FreeMonoid.of x * u)
    have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
      have := List.length_pos_of_ne_nil pf.nonempty; omega
    have hzero := hkill (pf.steps.length - 1) hlast_idx 1
    have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
        rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
      have := pf.refutes
      rw [List.getLast_eq_getElem] at this
      simpa [evalNCPCSteps_length] using this
    rw [hlast_eq, one_mul, wordPredFunc_single] at hzero
    simp [h1] at hzero
  unfold ncpcDeg
  have hset : { d : WithTop ℕ | ∃ pf : NCPCRefutation .right ℱ, (pf.deg : WithTop ℕ) ≤ d } = ∅ := by
    ext d; simp [hempty.false]
  rw [hset, sInf_empty]

/-- Left-ideal impossibility via `wordPredFunc`: if `λ(u * f) = 0` for all `f ∈ ℱ` and words `u`,
    while `λ(1) ≠ 0`, then no `NCPC^left` refutation of `ℱ` exists. -/
private lemma no_ncpc_left_of_wordPredFunc {F : Type u} [Field F] {X : Type*}
    {ℱ : Set (FreeAssocRing F X)} (pred : List X → Bool)
    (h1 : pred [] = true)
    (hax : ∀ f ∈ ℱ, ∀ u : FreeMonoid X,
      wordPredFunc F pred (MonoidAlgebra.single u 1 * f) = 0) :
    ncpcDeg .left ℱ = ⊤ := by
  have hempty : IsEmpty (NCPCRefutation .left ℱ) := by
    refine ⟨fun pf => ?_⟩
    have hkill : ∀ (k : ℕ) (hk : k < pf.steps.length) (u : FreeMonoid X),
        wordPredFunc F pred
          (MonoidAlgebra.single u 1 *
            (evalNCPCSteps pf.steps)[k]'(by rwa [evalNCPCSteps_length])) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk u
        rw [evalNCPCSteps_getElem pf.steps k hk]
        have hval := pf.valid k hk
        cases hs : pf.steps[k]'hk with
        | ax f =>
          rw [hs] at hval
          exact hax f hval u
        | linComb c₁ c₂ i j =>
          rw [hs] at hval
          rcases hval with ⟨hi, hj⟩
          have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
          have hj_len : j < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hj]
          have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
              (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
            rw [← hsp] at hpref
            have hi_ev : i < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hi hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
          have hget_j : (evalNCPCSteps (pf.steps.take k)).getD j 0 =
              (evalNCPCSteps pf.steps)[j]'(by rw [evalNCPCSteps_length]; exact lt_trans hj hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) j hj_len
            rw [← hsp] at hpref
            have hj_ev : j < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hj hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_ev] using hpref.symm
          simp only [stepEval, mul_add, mul_smul_comm, map_add, wordPredFunc_smul,
            hget_i, hget_j, ih i hi (lt_trans hi hk) u, ih j hj (lt_trans hj hk) u, mul_zero, add_zero]
        | mulLeft x i =>
          rw [hs] at hval
          rcases hval with ⟨_, hi⟩
          have hi_len : i < (pf.steps.take k).length := by simp [Nat.le_of_lt hk, hi]
          have hget_i : (evalNCPCSteps (pf.steps.take k)).getD i 0 =
              (evalNCPCSteps pf.steps)[i]'(by rw [evalNCPCSteps_length]; exact lt_trans hi hk) := by
            have hsp : pf.steps = pf.steps.take k ++ pf.steps.drop k :=
              (List.take_append_drop k pf.steps).symm
            have hpref := evalNCPCSteps_prefix_getD (pf.steps.take k) (pf.steps.drop k) i hi_len
            rw [← hsp] at hpref
            have hi_ev : i < (evalNCPCSteps pf.steps).length := by
              rw [evalNCPCSteps_length]; exact lt_trans hi hk
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ev] using hpref.symm
          simp only [stepEval, hget_i, ← mul_assoc, ncVar, MonoidAlgebra.single_mul_single, one_mul]
          exact ih i hi (lt_trans hi hk) (u * FreeMonoid.of x)
        | mulRight i x =>
          rw [hs] at hval
          rcases hval with ⟨hmode, _⟩
          cases hmode with
          | inl h => cases h
          | inr h => cases h
    have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
      have := List.length_pos_of_ne_nil pf.nonempty; omega
    have hzero := hkill (pf.steps.length - 1) hlast_idx 1
    have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
        rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
      have := pf.refutes
      rw [List.getLast_eq_getElem] at this
      simpa [evalNCPCSteps_length] using this
    rw [hlast_eq, mul_one, wordPredFunc_single] at hzero
    simp [h1] at hzero
  unfold ncpcDeg
  have hset : { d : WithTop ℕ | ∃ pf : NCPCRefutation .left ℱ, (pf.deg : WithTop ℕ) ≤ d } = ∅ := by
    ext d; simp [hempty.false]
  rw [hset, sInf_empty]

end FieldMaxWord

/-! ### Part 1: Theorem 1.1(2) part 1 — `{xy - 1, y}` dichotomy -/

section XYDichotomy

private def isXYPow : List (Fin 2) → Bool
  | [] => true
  | 0 :: 1 :: rest => isXYPow rest
  | _ => false

theorem thm_1_1_2_xy_dichotomy_proved (F : Type u) [Field F] :
    ncnsLeftDeg (F_xy F) = 2 ∧
    ncpcDeg .left (F_xy F) = 2 ∧
    ncpcDeg .right (F_xy F) = ⊤ := by
  let x : FreeAssocRing F (Fin 2) := ncVar F 0
  let y : FreeAssocRing F (Fin 2) := ncVar F 1
  have hxy_eq : x * y = MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) 1 := by
    simp [x, y, ncVar, MonoidAlgebra.single_mul_single]
  -- 1. NCNS^left = 2
  have hns_upper : ncnsLeftDeg (F_xy F) ≤ 2 := by
    let pf : NCNSLeftRefutation (F_xy F) := {
      terms := [(-1, x * y - 1), (x, y)]
      axioms_mem := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      sum_eq_one := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        noncomm_ring
    }
    have hdeg : pf.deg ≤ 2 := by
      rw [NCNSLeftRefutation.deg, foldl_max_ge_iff]
      intro t ht
      simp only [pf, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [neg_mul, one_mul, ncDeg_neg]
        exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
          (le_trans ncDeg_one_le (by omega)))
      · exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  have hns_lower : (2 : WithTop ℕ) ≤ ncnsLeftDeg (F_xy F) := by
    apply le_sInf
    rintro d ⟨pf, hpf⟩
    suffices hge : 2 ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    by_contra hlt
    have hle1 : pf.deg ≤ 1 := by omega
    rw [NCNSLeftRefutation.deg, foldl_max_ge_iff] at hle1
    have hzero : evalZero F (Fin 2) 1 = 0 := by
      rw [← pf.sum_eq_one, map_list_sum]
      apply List.sum_eq_zero
      intro val hval
      rcases List.mem_map.mp hval with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨term, hterm, rfl⟩
      have hax := pf.axioms_mem term hterm
      rcases hax with h1 | h2
      · -- term.2 = x * y - 1
        have hL0 : term.1 = 0 := by
          by_contra hLne
          have hge2 : 2 ≤ ncDeg (term.1 * (x * y - 1)) := by
            rw [hxy_eq]
            have hdeg2 : wordDeg (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) = 2 := by
              simp [wordDeg_mul, wordDeg_of]
            calc 2 = wordDeg (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) := hdeg2.symm
              _ ≤ ncDeg (term.1 * (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) 1 - 1)) :=
                  ncDeg_mul_single_sub_one_ge hLne _ (by omega)
          dsimp only [x, y] at hge2
          have hle := hle1 term hterm
          rw [h1] at hle
          omega
        simp [hL0]
      · -- term.2 = y
        rw [h2, map_mul, evalZero_ncVar, mul_zero]
    simp at hzero
  -- 2. NCPC^left = 2
  have hpc_upper : ncpcDeg .left (F_xy F) ≤ 2 := by
    let pf : NCPCRefutation .left (F_xy F) := {
      steps := [.ax (x * y - 1), .ax y, .mulLeft 0 1, .linComb (-1) 1 0 2]
      nonempty := by simp
      valid := by
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact ⟨Or.inl rfl, by omega⟩
        · exact ⟨by omega, by omega⟩
      refutes := by
        simp [evalNCPCSteps, x, y]
    }
    have hdeg : pf.deg ≤ 2 := by
      rw [NCPCRefutation.deg, foldl_max_ge_iff]
      intro p hp
      simp only [NCPCRefutation.lines, pf, evalNCPCSteps, List.foldl_cons, List.foldl_nil,
        List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
        one_smul, neg_smul, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
          (le_trans ncDeg_one_le (by omega)))
      · exact le_trans (ncDeg_ncVar_le _) (by omega)
      · exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _))
      · have heq : -(x * y - 1) + x * y = 1 := by noncomm_ring
        rw [heq]
        exact le_trans ncDeg_one_le (by omega)
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  have hpc_lower : (2 : WithTop ℕ) ≤ ncpcDeg .left (F_xy F) := by
    apply le_sInf
    rintro d ⟨pf, hpf⟩
    suffices hge : 2 ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    by_contra hlt
    have hle1 : pf.deg ≤ 1 := by omega
    rw [NCPCRefutation.deg, foldl_max_ge_iff] at hle1
    have hax_zero : ∀ (k : ℕ) (hk : k < pf.steps.length) (f : FreeAssocRing F (Fin 2)),
        pf.steps[k]'hk = .ax f → evalZero F (Fin 2) f = 0 := by
      intro k hk f hsk
      have hval := pf.valid k hk
      rw [hsk] at hval
      have hmem : f ∈ pf.lines := by
        unfold NCPCRefutation.lines
        have hg := evalNCPCSteps_getElem pf.steps k hk
        rw [hsk] at hg
        simp only [stepEval] at hg
        rw [← hg]
        exact List.getElem_mem _
      rcases hval with h1 | h2
      · have hge2 : 2 ≤ ncDeg (x * y - 1) := by
          have h1m : (1 : FreeAssocRing F (Fin 2)) * (x * y - 1) = x * y - 1 := one_mul _
          rw [← h1m, hxy_eq]
          have hdeg2 : wordDeg (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) = 2 := by
            simp [wordDeg_mul, wordDeg_of]
          calc 2 = wordDeg (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) := hdeg2.symm
            _ ≤ ncDeg (1 * (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) 1 - 1)) :=
                ncDeg_mul_single_sub_one_ge one_ne_zero _ (by omega)
        dsimp only [x, y] at hge2
        have hfdeg := hle1 f hmem
        rw [h1] at hfdeg
        omega
      · rw [h2]; exact evalZero_ncVar 1
    have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
      have := List.length_pos_of_ne_nil pf.nonempty; omega
    have hzero := evalNCPCSteps_map_eq_zero pf (evalZero F (Fin 2)) evalZero_smul
      hax_zero (pf.steps.length - 1) hlast_idx
    have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
        rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
      have := pf.refutes
      rw [List.getLast_eq_getElem] at this
      simpa [evalNCPCSteps_length] using this
    rw [hlast_eq, map_one] at hzero
    exact one_ne_zero hzero
  -- 3. NCPC^right = ⊤
  have hright : ncpcDeg .right (F_xy F) = ⊤ := by
    apply no_ncpc_right_of_wordPredFunc isXYPow rfl
    intro f hf u
    rcases hf with rfl | rfl
    · rw [sub_mul, one_mul, map_sub, hxy_eq, MonoidAlgebra.single_mul_single, one_mul,
        wordPredFunc_single, wordPredFunc_single]
      have htl : (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 * u).toList = 0 :: 1 :: u.toList := by
        simp [FreeMonoid.toList_mul]
      rw [htl]
      simp [isXYPow]
    · unfold ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul, wordPredFunc_single]
      have htl : (FreeMonoid.of (1 : Fin 2) * u).toList = 1 :: u.toList := by
        simp [FreeMonoid.toList_mul]
      rw [htl]
      simp [isXYPow]
  exact ⟨le_antisymm hns_upper hns_lower, le_antisymm hpc_upper hpc_lower, hright⟩

end XYDichotomy

/-! ### Part 2: Theorem 1.1(2) part 2 — `{xyz - 1, y}` dichotomy -/

section XYZDichotomy

private def isXYZPow : List (Fin 3) → Bool
  | [] => true
  | 0 :: 1 :: 2 :: rest => isXYZPow rest
  | _ => false

private lemma isXYZPow_append_xyz (u : List (Fin 3)) :
    isXYZPow (u ++ [0, 1, 2]) = isXYZPow u := by
  match u with
  | [] => rfl
  | [a] =>
    fin_cases a <;> rfl
  | [a, b] =>
    fin_cases a <;> fin_cases b <;> rfl
  | a :: b :: c :: rest =>
    fin_cases a <;> fin_cases b <;> fin_cases c
    · -- 0, 0, 0
      rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · -- 0, 1, 2
      simpa [isXYZPow] using isXYZPow_append_xyz rest
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private lemma isXYZPow_append_y (u : List (Fin 3)) :
    isXYZPow (u ++ [1]) = false := by
  match u with
  | [] => rfl
  | [a] => fin_cases a <;> rfl
  | [a, b] => fin_cases a <;> fin_cases b <;> rfl
  | a :: b :: c :: rest =>
    fin_cases a <;> fin_cases b <;> fin_cases c
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simpa [isXYZPow] using isXYZPow_append_y rest
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

theorem thm_1_1_2_xyz_dichotomy_proved (F : Type u) [Field F] :
    ncnsTwoSidedDeg (F_xyz F) = 3 ∧
    ncpcDeg .twoSided (F_xyz F) = 3 ∧
    ncpcDeg .left (F_xyz F) = ⊤ ∧
    ncpcDeg .right (F_xyz F) = ⊤ := by
  let x : FreeAssocRing F (Fin 3) := ncVar F 0
  let y : FreeAssocRing F (Fin 3) := ncVar F 1
  let z : FreeAssocRing F (Fin 3) := ncVar F 2
  have hxyz_eq : x * y * z =
      MonoidAlgebra.single (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) 1 := by
    simp [x, y, z, ncVar, MonoidAlgebra.single_mul_single]
  -- 1. NCNS^{2-sided} = 3
  have hns_upper : ncnsTwoSidedDeg (F_xyz F) ≤ 3 := by
    let pf : NCNSTwoSidedRefutation (F_xyz F) := {
      terms := [(-1, x * y * z - 1, 1), (x, y, z)]
      axioms_mem := by
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      sum_eq_one := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        noncomm_ring
    }
    have hdeg : pf.deg ≤ 3 := by
      rw [NCNSTwoSidedRefutation.deg, foldl_max_ge_iff]
      intro t ht
      simp only [pf, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [mul_one, neg_mul, one_mul, ncDeg_neg]
        exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add
            (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
            (ncDeg_ncVar_le _)))
          (le_trans ncDeg_one_le (by omega)))
      · exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
          (ncDeg_ncVar_le _))
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  have hns_lower : (3 : WithTop ℕ) ≤ ncnsTwoSidedDeg (F_xyz F) := by
    apply le_sInf
    rintro d ⟨pf, hpf⟩
    suffices hge : 3 ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    by_contra hlt
    have hle2 : pf.deg ≤ 2 := by omega
    rw [NCNSTwoSidedRefutation.deg, foldl_max_ge_iff] at hle2
    have hzero : evalZero F (Fin 3) 1 = 0 := by
      rw [← pf.sum_eq_one, map_list_sum]
      apply List.sum_eq_zero
      intro val hval
      rcases List.mem_map.mp hval with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨term, hterm, rfl⟩
      rcases pf.axioms_mem term hterm with h1 | h2
      · by_cases hL0 : term.1 = 0
        · simp [hL0]
        · by_cases hR0 : term.2.2 = 0
          · simp [hR0]
          · exfalso
            have hge3 : 3 ≤ ncDeg (term.1 * (x * y * z - 1) * term.2.2) := by
              rw [hxyz_eq]
              have hdeg3 : wordDeg (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) = 3 := by
                simp [wordDeg_mul, wordDeg_of]
              calc 3 = wordDeg (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) := hdeg3.symm
                _ ≤ ncDeg (term.1 * (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) 1 - 1) * term.2.2) :=
                    ncDeg_twoSided_single_sub_one_ge hL0 hR0 _ (by omega)
            dsimp only [x, y, z] at hge3
            have hle := hle2 term hterm
            rw [h1] at hle
            omega
      · rw [h2, map_mul, map_mul, evalZero_ncVar, mul_zero, zero_mul]
    simp at hzero
  -- 2. NCPC^{2-sided} = 3
  have hpc_upper : ncpcDeg .twoSided (F_xyz F) ≤ 3 := by
    let pf : NCPCRefutation .twoSided (F_xyz F) := {
      steps := [.ax (x * y * z - 1), .ax y, .mulLeft 0 1, .mulRight 2 2, .linComb (-1) 1 0 3]
      nonempty := by simp
      valid := by
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact ⟨Or.inr rfl, by omega⟩
        · exact ⟨Or.inr rfl, by omega⟩
        · exact ⟨by omega, by omega⟩
      refutes := by
        simp [evalNCPCSteps, x, y, z]
    }
    have hdeg : pf.deg ≤ 3 := by
      rw [NCPCRefutation.deg, foldl_max_ge_iff]
      intro p hp
      simp only [NCPCRefutation.lines, pf, evalNCPCSteps, List.foldl_cons, List.foldl_nil,
        List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
        one_smul, neg_smul, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add
            (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
            (ncDeg_ncVar_le _)))
          (le_trans ncDeg_one_le (by omega)))
      · exact le_trans (ncDeg_ncVar_le _) (by omega)
      · exact le_trans (ncDeg_mul_le _ _) (le_trans
          (Nat.add_le_add (ncDeg_ncVar_le (R := F) (0 : Fin 3)) (ncDeg_ncVar_le (R := F) (1 : Fin 3)))
          (by omega))
      · exact le_trans (ncDeg_mul_le _ _) (Nat.add_le_add
          (le_trans (ncDeg_mul_le _ _) (Nat.add_le_add (ncDeg_ncVar_le _) (ncDeg_ncVar_le _)))
          (ncDeg_ncVar_le _))
      · have heq : -(x * y * z - 1) + x * y * z = 1 := by noncomm_ring
        rw [heq]
        exact le_trans ncDeg_one_le (by omega)
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  have hpc_lower : (3 : WithTop ℕ) ≤ ncpcDeg .twoSided (F_xyz F) := by
    apply le_sInf
    rintro d ⟨pf, hpf⟩
    suffices hge : 3 ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    by_contra hlt
    have hle2 : pf.deg ≤ 2 := by omega
    rw [NCPCRefutation.deg, foldl_max_ge_iff] at hle2
    have hax_zero : ∀ (k : ℕ) (hk : k < pf.steps.length) (f : FreeAssocRing F (Fin 3)),
        pf.steps[k]'hk = .ax f → evalZero F (Fin 3) f = 0 := by
      intro k hk f hsk
      have hval := pf.valid k hk
      rw [hsk] at hval
      have hmem : f ∈ pf.lines := by
        unfold NCPCRefutation.lines
        have hg := evalNCPCSteps_getElem pf.steps k hk
        rw [hsk] at hg
        simp only [stepEval] at hg
        rw [← hg]
        exact List.getElem_mem _
      rcases hval with h1 | h2
      · have hge3 : 3 ≤ ncDeg (x * y * z - 1) := by
          have h1m : (1 : FreeAssocRing F (Fin 3)) * (x * y * z - 1) = x * y * z - 1 := one_mul _
          rw [← h1m, hxyz_eq]
          have hdeg3 : wordDeg (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) = 3 := by
            simp [wordDeg_mul, wordDeg_of]
          calc 3 = wordDeg (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) := hdeg3.symm
            _ ≤ ncDeg (1 * (MonoidAlgebra.single (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2) 1 - 1)) :=
                ncDeg_mul_single_sub_one_ge one_ne_zero _ (by omega)
        dsimp only [x, y, z] at hge3
        have hfdeg := hle2 f hmem
        rw [h1] at hfdeg
        omega
      · rw [h2]; exact evalZero_ncVar 1
    have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
      have := List.length_pos_of_ne_nil pf.nonempty; omega
    have hzero := evalNCPCSteps_map_eq_zero pf (evalZero F (Fin 3)) evalZero_smul
      hax_zero (pf.steps.length - 1) hlast_idx
    have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
        rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
      have := pf.refutes
      rw [List.getLast_eq_getElem] at this
      simpa [evalNCPCSteps_length] using this
    rw [hlast_eq, map_one] at hzero
    exact one_ne_zero hzero
  -- 3. NCPC^left = ⊤
  have hleft : ncpcDeg .left (F_xyz F) = ⊤ := by
    apply no_ncpc_left_of_wordPredFunc isXYZPow rfl
    intro f hf u
    rcases hf with rfl | rfl
    · rw [mul_sub, mul_one, map_sub, hxyz_eq, MonoidAlgebra.single_mul_single, one_mul,
        wordPredFunc_single, wordPredFunc_single]
      have htl : (u * (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2)).toList =
          u.toList ++ [0, 1, 2] := by
        simp [FreeMonoid.toList_mul]
      rw [htl, isXYZPow_append_xyz]
      simp
    · unfold ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul, wordPredFunc_single]
      have htl : (u * FreeMonoid.of (1 : Fin 3)).toList = u.toList ++ [1] := by
        simp [FreeMonoid.toList_mul]
      rw [htl, isXYZPow_append_y]
      simp
  -- 4. NCPC^right = ⊤
  have hright : ncpcDeg .right (F_xyz F) = ⊤ := by
    apply no_ncpc_right_of_wordPredFunc isXYZPow rfl
    intro f hf u
    rcases hf with rfl | rfl
    · rw [sub_mul, one_mul, map_sub, hxyz_eq, MonoidAlgebra.single_mul_single, one_mul,
        wordPredFunc_single, wordPredFunc_single]
      have htl : (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1 * FreeMonoid.of 2 * u).toList =
          0 :: 1 :: 2 :: u.toList := by
        simp [FreeMonoid.toList_mul]
      rw [htl]
      simp [isXYZPow]
    · unfold ncVar
      rw [MonoidAlgebra.single_mul_single, one_mul, wordPredFunc_single]
      have htl : (FreeMonoid.of (1 : Fin 3) * u).toList = 1 :: u.toList := by
        simp [FreeMonoid.toList_mul]
      rw [htl]
      simp [isXYZPow]
  exact ⟨le_antisymm hns_upper hns_lower, le_antisymm hpc_upper hpc_lower, hleft, hright⟩

end XYZDichotomy

/-! ### Part 3: Theorem 1.1(2) part 3 — Dynamic vs. static dichotomy on `ℱ_d^(n)` -/

section ChainDichotomy

private lemma digitSum_add_le (d : ℕ) (hd : 2 ≤ d) :
    ∀ a b : ℕ, (Nat.digits d (a + b)).sum ≤ (Nat.digits d a).sum + (Nat.digits d b).sum := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    have hpos : 0 < a + b := by omega
    have ha_dig : Nat.digits d a = (a % d) :: Nat.digits d (a / d) :=
      Nat.digits_def' (by omega) (by omega)
    have hb_dig : Nat.digits d b = (b % d) :: Nat.digits d (b / d) :=
      Nat.digits_def' (by omega) (by omega)
    have hab_dig : Nat.digits d (a + b) = ((a + b) % d) :: Nat.digits d ((a + b) / d) :=
      Nat.digits_def' (by omega) hpos
    rw [ha_dig, hb_dig, hab_dig]
    simp only [List.sum_cons]
    have ha_lt : a / d < a := Nat.div_lt_self (by omega) (by omega)
    have hsplit_ab : a + b = d * (a / d + b / d) + (a % d + b % d) := by
      have ha_dm := Nat.div_add_mod a d
      have hb_dm := Nat.div_add_mod b d
      linarith
    by_cases hcarry : a % d + b % d < d
    · have hmod : (a + b) % d = a % d + b % d := by
        rw [hsplit_ab, Nat.mul_add_mod, Nat.mod_eq_of_lt hcarry]
      have hdiv : (a + b) / d = a / d + b / d := by
        rw [hsplit_ab, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcarry, add_zero]
      rw [hmod, hdiv]
      have := ih (a / d) ha_lt (b / d)
      omega
    · have hrem_lt : a % d + b % d - d < d := by
        have := Nat.mod_lt a (by omega : 0 < d)
        have := Nat.mod_lt b (by omega : 0 < d)
        omega
      have hsplit_ab2 : a + b = d * (a / d + (b / d + 1)) + (a % d + b % d - d) := by
        have h1 : d + (a % d + b % d - d) = a % d + b % d := by omega
        linarith
      have hmod : (a + b) % d = a % d + b % d - d := by
        rw [hsplit_ab2, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hdiv : (a + b) / d = a / d + (b / d + 1) := by
        rw [hsplit_ab2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, add_zero]
      have h1_le : (Nat.digits d (b / d + 1)).sum ≤ (Nat.digits d (b / d)).sum + 1 := by
        have hsucc : ∀ x : ℕ, (Nat.digits d (x + 1)).sum ≤ (Nat.digits d x).sum + 1 := by
          intro x
          induction x using Nat.strong_induction_on with
          | h x ihx =>
            by_cases hx : x = 0
            · subst hx
              rw [Nat.digits_def' (by omega) (by omega)]
              simp [Nat.mod_eq_of_lt (by omega : 1 < d), Nat.div_eq_of_lt (by omega : 1 < d)]
            · rw [Nat.digits_def' (by omega) (by omega : 0 < x + 1),
                Nat.digits_def' (by omega) (by omega : 0 < x)]
              simp only [List.sum_cons]
              have hx_sp : x + 1 = d * (x / d) + (x % d + 1) := by
                have := Nat.div_add_mod x d; linarith
              by_cases hxm : x % d + 1 < d
              · have hm : (x + 1) % d = x % d + 1 := by
                  rw [hx_sp, Nat.mul_add_mod, Nat.mod_eq_of_lt hxm]
                have hdv : (x + 1) / d = x / d := by
                  rw [hx_sp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxm, add_zero]
                rw [hm, hdv]; omega
              · have hxmod_eq : x % d + 1 = d := by
                  have := Nat.mod_lt x (by omega : 0 < d); omega
                have hx_sp2 : x + 1 = d * (x / d + 1) := by
                  rw [hx_sp, hxmod_eq]; ring
                have hm : (x + 1) % d = 0 := by rw [hx_sp2, Nat.mul_mod_right]
                have hdv : (x + 1) / d = x / d + 1 := by
                  rw [hx_sp2, Nat.mul_div_cancel_left _ (by omega)]
                have hlt : x / d < x := Nat.div_lt_self (by omega) (by omega)
                rw [hm, hdv]
                have := ihx (x / d) hlt
                omega
        exact hsucc (b / d)
      rw [hmod, hdiv]
      have hih := ih (a / d) ha_lt (b / d + 1)
      omega

private lemma digitSum_pow (d : ℕ) (hd : 2 ≤ d) :
    ∀ k : ℕ, (Nat.digits d (d ^ k)).sum = 1
  | 0 => by
    rw [pow_zero, Nat.digits_def' (by omega) (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 1 < d), Nat.div_eq_of_lt (by omega : 1 < d)]
  | k + 1 => by
    have hpos : 0 < d ^ (k + 1) := Nat.pow_pos (by omega)
    rw [Nat.digits_def' (by omega) hpos]
    rw [pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega)]
    simp [digitSum_pow d hd k]

private lemma digitSum_mul_pow_sub_one_ge (d : ℕ) (hd : 2 ≤ d) :
    ∀ n m : ℕ, 1 ≤ m → (d - 1) * n ≤ (Nat.digits d (m * d ^ n - 1)).sum
  | 0, _, _ => by simp
  | n + 1, m, hm => by
    have hdn_pos : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
    have hmdn : 1 ≤ m * d ^ n := Nat.mul_pos hm hdn_pos
    have hmul_ge2 : 2 ≤ m * d ^ (n + 1) := by
      have : m * d ^ (n + 1) = (m * d ^ n) * d := by rw [pow_succ, mul_assoc]
      nlinarith
    have hpos : 0 < m * d ^ (n + 1) - 1 := by omega
    rw [Nat.digits_def' (by omega) hpos]
    have hdecomp : m * d ^ (n + 1) - 1 = d * (m * d ^ n - 1) + (d - 1) := by
      have h1 : m * d ^ (n + 1) = d * (m * d ^ n) := by rw [pow_succ]; ring
      rw [h1]
      have hge1 : 1 ≤ d * (m * d ^ n) := by nlinarith
      have hd1 : 1 ≤ d := by omega
      zify [hmdn, hd1, hge1]
      ring
    have hmod : (m * d ^ (n + 1) - 1) % d = d - 1 := by
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (m * d ^ (n + 1) - 1) / d = m * d ^ n - 1 := by
      rw [hdecomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hmod, hdiv, List.sum_cons]
    have hih := digitSum_mul_pow_sub_one_ge d hd n m hm
    nlinarith

private lemma digitSum_list_sum_pow_le (d : ℕ) (hd : 2 ≤ d) (l : List ℕ) :
    (Nat.digits d (l.map (fun i => d ^ i)).sum).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := digitSum_add_le d hd (d ^ i) (rest.map (fun j => d ^ j)).sum
    rw [digitSum_pow d hd i] at h1
    omega

/-- Dynamic `NCPC^left` step list for a single stage `k : Fin n` of `F_chain F d n`:
    derives `x_{k+1}` from `x_k` (at index `(d + 1) * k`) in `d + 1` steps of degree `≤ d`. -/
private noncomputable def chainStageSteps (F : Type u) [Field F] (d n : ℕ) (k : Fin n) :
    List (NCPCStep F (Fin (n + 1))) :=
  let idxPrev := (d + 1) * k.val
  let mulSteps : List (NCPCStep F (Fin (n + 1))) :=
    (List.range (d - 1)).map (fun r => NCPCStep.mulLeft k.castSucc (idxPrev + r))
  mulSteps ++
    [NCPCStep.ax (ncVar F k.succ - (ncVar F k.castSucc) ^ d),
     NCPCStep.linComb 1 1 (idxPrev + d) (idxPrev + d - 1)]

private lemma chainStageSteps_length (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) (k : Fin n) :
    (chainStageSteps F d n k).length = d + 1 := by
  simp only [chainStageSteps, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]
  omega

private noncomputable def chainPrefixSteps (F : Type u) [Field F] (d n : ℕ) :
    ∀ m : ℕ, m ≤ n → List (NCPCStep F (Fin (n + 1)))
  | 0, _ => [NCPCStep.ax (ncVar F (0 : Fin (n + 1)))]
  | m + 1, hm => chainPrefixSteps F d n m (Nat.le_of_succ_le hm) ++ chainStageSteps F d n ⟨m, hm⟩

private lemma chainPrefixSteps_length (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ n), (chainPrefixSteps F d n m hm).length = (d + 1) * m + 1
  | 0, _ => by simp [chainPrefixSteps]
  | m + 1, hm => by
    simp only [chainPrefixSteps, List.length_append,
      chainPrefixSteps_length F d n hd m (Nat.le_of_succ_le hm),
      chainStageSteps_length F d n hd ⟨m, hm⟩]
    ring

private noncomputable def chainStageEvalLines (F : Type u) [Field F] (d n : ℕ) (k : Fin n) :
    List (FreeAssocRing F (Fin (n + 1))) :=
  ((List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2))) ++
    [ncVar F k.succ - (ncVar F k.castSucc) ^ d, ncVar F k.succ]

private lemma eval_chainStageSteps (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) (k : Fin n)
    (init : List (FreeAssocRing F (Fin (n + 1))))
    (hlen : init.length = (d + 1) * k.val + 1)
    (hprev : init.getD ((d + 1) * k.val) 0 = ncVar F k.castSucc) :
    (chainStageSteps F d n k).foldl (fun acc s => acc ++ [stepEval acc s]) init =
      init ++ chainStageEvalLines F d n k := by
  let idxPrev := (d + 1) * k.val
  have hmul : ∀ (q : ℕ) (hq : q ≤ d - 1),
      ((List.range q).map (fun r => NCPCStep.mulLeft k.castSucc (idxPrev + r))).foldl
        (fun acc s => acc ++ [stepEval acc s]) init =
        init ++ (List.range q).map (fun r => (ncVar F k.castSucc) ^ (r + 2)) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ihq =>
      intro hq
      rw [List.range_succ, List.map_append, List.foldl_append, ihq (Nat.le_of_succ_le hq)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_assoc]
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
      have hget : (init ++ (List.range q).map (fun r => (ncVar F k.castSucc) ^ (r + 2))).getD
          (idxPrev + q) 0 = (ncVar F k.castSucc) ^ (q + 1) := by
        cases q with
        | zero =>
          simp only [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil, zero_add, pow_one]
          exact hprev
        | succ q' =>
          have hge : init.length ≤ idxPrev + (q' + 1) := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
          have hsub : idxPrev + (q' + 1) - init.length = q' := by omega
          rw [hsub, List.getElem?_eq_getElem (by simp)]
          simp
      dsimp only [stepEval]
      rw [hget, ← pow_succ']
  unfold chainStageSteps chainStageEvalLines
  rw [List.foldl_append, hmul (d - 1) le_rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  have hax : stepEval (init ++ (List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2)))
      (NCPCStep.ax (ncVar F k.succ - (ncVar F k.castSucc) ^ d)) =
      ncVar F k.succ - (ncVar F k.castSucc) ^ d := rfl
  rw [hax]
  have hlen1 : (init ++ (List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2))).length =
      idxPrev + d := by
    simp only [List.length_append, hlen, List.length_map, List.length_range, idxPrev]; omega
  have hget_ax : (init ++ (List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2)) ++
      [ncVar F k.succ - (ncVar F k.castSucc) ^ d]).getD (idxPrev + d) 0 =
      ncVar F k.succ - (ncVar F k.castSucc) ^ d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
    simp
  have hget_pow : (init ++ (List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2)) ++
      [ncVar F k.succ - (ncVar F k.castSucc) ^ d]).getD (idxPrev + d - 1) 0 =
      (ncVar F k.castSucc) ^ d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rw [List.getElem?_append_right (by omega)]
    have hsub : idxPrev + d - 1 - init.length = d - 2 := by omega
    rw [hsub, List.getElem?_eq_getElem (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some]
    congr 1; omega
  have hfin : stepEval (init ++ (List.range (d - 1)).map (fun r => (ncVar F k.castSucc) ^ (r + 2)) ++
      [ncVar F k.succ - (ncVar F k.castSucc) ^ d])
      (NCPCStep.linComb 1 1 (idxPrev + d) (idxPrev + d - 1)) = ncVar F k.succ := by
    simp only [stepEval, hget_ax, hget_pow, one_smul]
    abel
  rw [hfin]
  simp [List.append_assoc]

private lemma eval_chainPrefixSteps_last (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (evalNCPCSteps (chainPrefixSteps F d n m hm)).getD ((d + 1) * m) 0 =
        ncVar F ⟨m, Nat.lt_succ_of_le hm⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [chainPrefixSteps, evalNCPCSteps]
  | succ m ihm =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    simp only [chainPrefixSteps, evalNCPCSteps_append]
    have hlen : (evalNCPCSteps (chainPrefixSteps F d n m hm')).length = (d + 1) * m + 1 := by
      rw [evalNCPCSteps_length, chainPrefixSteps_length F d n hd m hm']
    rw [eval_chainStageSteps F d n hd ⟨m, hm⟩ _ hlen (ihm hm')]
    have hidx : (d + 1) * (m + 1) = (evalNCPCSteps (chainPrefixSteps F d n m hm')).length + d := by
      rw [hlen]; ring
    rw [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    have hlen_st : (chainStageEvalLines F d n ⟨m, hm⟩).length = d + 1 := by
      simp [chainStageEvalLines]; omega
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [chainStageEvalLines, Option.getD_some]
    rw [List.getElem_append_right (by simp)]
    have hsub2 : d - ((List.range (d - 1)).map (fun r => (ncVar F (⟨m, hm⟩ : Fin n).castSucc) ^ (r + 2))).length = 1 := by
      simp; omega
    simp only [hsub2, List.getElem_cons_succ, List.getElem_cons_zero]
    rfl

private lemma chainPrefixSteps_props (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∀ idx (hidx : idx < (chainPrefixSteps F d n m hm).length),
        NCPCStepValid .left (F_chain F d n) idx ((chainPrefixSteps F d n m hm)[idx]'hidx)) ∧
      (∀ p ∈ evalNCPCSteps (chainPrefixSteps F d n m hm), ncDeg p ≤ d) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · intro idx hidx
      have h0 : idx = 0 := by simp [chainPrefixSteps] at hidx; omega
      subst h0
      exact Or.inl (Or.inl rfl)
    · intro p hp
      simp [chainPrefixSteps, evalNCPCSteps] at hp
      subst hp
      exact le_trans (ncDeg_ncVar_le _) (by omega)
  | succ m ihm =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    rcases ihm hm' with ⟨hval_prev, hdeg_prev⟩
    have hlen_prev : (chainPrefixSteps F d n m hm').length = (d + 1) * m + 1 :=
      chainPrefixSteps_length F d n hd m hm'
    have hev_len : (evalNCPCSteps (chainPrefixSteps F d n m hm')).length = (d + 1) * m + 1 := by
      rw [evalNCPCSteps_length, hlen_prev]
    have hev_eq : evalNCPCSteps (chainPrefixSteps F d n (m + 1) hm) =
        evalNCPCSteps (chainPrefixSteps F d n m hm') ++ chainStageEvalLines F d n ⟨m, hm⟩ := by
      simp only [chainPrefixSteps, evalNCPCSteps_append]
      exact eval_chainStageSteps F d n hd ⟨m, hm⟩ _ hev_len (eval_chainPrefixSteps_last F d n hd m hm')
    refine ⟨?_, ?_⟩
    · intro idx hidx
      simp only [chainPrefixSteps] at hidx ⊢
      by_cases hlt : idx < (chainPrefixSteps F d n m hm').length
      · rw [List.getElem_append_left hlt]
        exact hval_prev idx hlt
      · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
        set j := idx - (chainPrefixSteps F d n m hm').length with hj_def
        have hj_lt : j < d + 1 := by
          rw [List.length_append, chainStageSteps_length F d n hd ⟨m, hm⟩] at hidx
          omega
        simp only [chainStageSteps]
        by_cases hj1 : j < d - 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range, NCPCStepValid]
          exact ⟨Or.inl trivial, by omega⟩
        · rw [List.getElem_append_right (by simp; omega)]
          set L1 : List (NCPCStep F (Fin (n + 1))) :=
            (List.range (d - 1)).map (fun r => NCPCStep.mulLeft (⟨m, hm⟩ : Fin n).castSucc ((d + 1) * (⟨m, hm⟩ : Fin n).val + r))
          have hL1 : L1.length = d - 1 := by simp [L1]
          by_cases hj2 : j = d - 1
          · have hsub : j - L1.length = 0 := by omega
            change NCPCStepValid .left (F_chain F d n) idx
              ([NCPCStep.ax (ncVar F (⟨m, hm⟩ : Fin n).succ - (ncVar F (⟨m, hm⟩ : Fin n).castSucc) ^ d),
                NCPCStep.linComb 1 1 ((d + 1) * m + d) ((d + 1) * m + d - 1)][j - L1.length]'(by simp [hsub]))
            simp only [hsub, List.getElem_cons_zero, NCPCStepValid]
            exact Or.inr ⟨⟨m, hm⟩, rfl⟩
          · have hj3 : j = d := by omega
            have hsub : j - L1.length = 1 := by omega
            change NCPCStepValid .left (F_chain F d n) idx
              ([NCPCStep.ax (ncVar F (⟨m, hm⟩ : Fin n).succ - (ncVar F (⟨m, hm⟩ : Fin n).castSucc) ^ d),
                NCPCStep.linComb 1 1 ((d + 1) * m + d) ((d + 1) * m + d - 1)][j - L1.length]'(by simp [hsub]))
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, NCPCStepValid]
            omega
    · intro p hp
      rw [hev_eq, List.mem_append] at hp
      rcases hp with hp | hp
      · exact hdeg_prev p hp
      · simp only [chainStageEvalLines, List.mem_append, List.mem_map, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨r, hr, rfl⟩ | (rfl | rfl)
        · exact le_trans (ncDeg_pow_le _ _) (by
            have h1 := ncDeg_ncVar_le (R := F) (⟨m, hm⟩ : Fin n).castSucc
            have h2 : r + 2 ≤ d := by omega
            nlinarith)
        · exact le_trans (ncDeg_sub_le _ _) (max_le
            (le_trans (ncDeg_ncVar_le _) (by omega))
            (le_trans (ncDeg_pow_le _ _) (by
              have := ncDeg_ncVar_le (R := F) (⟨m, hm⟩ : Fin n).castSucc
              nlinarith)))
        · exact le_trans (ncDeg_ncVar_le _) (by omega)

/-- Descending product `P(m) = x_{n-1}^{d-1} ⋯ x_m^{d-1}` for `m ≤ n`. -/
private noncomputable def chainDescProd (F : Type u) [Field F] (d n : ℕ) :
    ∀ m : ℕ, m ≤ n → FreeAssocRing F (Fin (n + 1)) := fun m hm =>
  match h : n - m with
  | 0 => 1
  | r + 1 =>
    chainDescProd F d n (m + 1) (by omega) *
      (ncVar F ⟨m, by omega⟩) ^ (d - 1)
termination_by m _ => n - m

private lemma chainDescProd_last (F : Type u) [Field F] (d n : ℕ) :
    chainDescProd F d n n le_rfl = 1 := by
  rw [chainDescProd]
  split
  · rfl
  · omega

private lemma chainDescProd_step (F : Type u) [Field F] (d n : ℕ) (m : ℕ) (hm : m < n) :
    chainDescProd F d n m (Nat.le_of_lt hm) =
      chainDescProd F d n (m + 1) hm * (ncVar F ⟨m, Nat.lt_succ_of_lt hm⟩) ^ (d - 1) := by
  conv_lhs => rw [chainDescProd]
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  split
  · omega
  · rfl

private lemma chainDescProd_deg_le (F : Type u) [Field F] (d n : ℕ) :
    ∀ (r m : ℕ) (hm : m ≤ n), n - m = r →
      ncDeg (chainDescProd F d n m hm) ≤ r * (d - 1) := by
  intro r
  induction r with
  | zero =>
    intro m hm hsub
    have hmeq : m = n := by omega
    subst hmeq
    rw [chainDescProd_last]
    simpa using ncDeg_one_le
  | succ r ihr =>
    intro m hm hsub
    have hlt : m < n := by omega
    rw [chainDescProd_step F d n m hlt]
    have h1 := ihr (m + 1) hlt (by omega)
    have h2 : ncDeg ((ncVar F (⟨m, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1))) ^ (d - 1)) ≤ d - 1 := by
      simpa using le_trans (ncDeg_pow_le _ (d - 1)) (Nat.mul_le_mul_left _ (ncDeg_ncVar_le _))
    exact le_trans (ncDeg_mul_le _ _) (by nlinarith)

private lemma chain_telescoping (F : Type u) [Field F] (d n : ℕ) (hd : 2 ≤ d) :
    (-1 : FreeAssocRing F (Fin (n + 1))) * (ncVar F (Fin.last n) - 1) +
    (∑ k : Fin n, chainDescProd F d n (k.val + 1) k.isLt *
      (ncVar F k.succ - (ncVar F k.castSucc) ^ d)) +
    chainDescProd F d n 0 (Nat.zero_le n) * ncVar F 0 = 1 := by
  have htele : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter (fun k => k.val < m),
        chainDescProd F d n (k.val + 1) k.isLt * (ncVar F k.succ - (ncVar F k.castSucc) ^ d) =
      chainDescProd F d n m hm * ncVar F ⟨m, Nat.lt_succ_of_le hm⟩ -
        chainDescProd F d n 0 (Nat.zero_le n) * ncVar F 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun k => k.val < m + 1) =
          insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin n)).filter (fun k => k.val < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), ihm (Nat.le_of_succ_le hm)]
      have hpow : (ncVar F ⟨m, Nat.lt_succ_of_lt hm⟩ : FreeAssocRing F (Fin (n + 1))) ^ d =
          (ncVar F ⟨m, Nat.lt_succ_of_lt hm⟩) ^ (d - 1) * ncVar F ⟨m, Nat.lt_succ_of_lt hm⟩ := by
        have hd1 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [hd1, pow_succ]
      have hterm : chainDescProd F d n (m + 1) hm *
          (ncVar F (⟨m, hm⟩ : Fin n).succ - (ncVar F (⟨m, hm⟩ : Fin n).castSucc) ^ d) =
          chainDescProd F d n (m + 1) hm * ncVar F ⟨m + 1, Nat.lt_succ_of_le hm⟩ -
          chainDescProd F d n m (Nat.le_of_lt hm) * ncVar F ⟨m, Nat.lt_succ_of_lt hm⟩ := by
        rw [mul_sub, chainDescProd_step F d n m hm]
        congr 1
        rw [mul_assoc, ← hpow]
        rfl
      rw [hterm]
      abel
  have hfull := htele n le_rfl
  have hfilt_all : (Finset.univ : Finset (Fin n)).filter (fun k => k.val < n) = Finset.univ := by
    ext k; simp
  rw [hfilt_all, chainDescProd_last, one_mul] at hfull
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast] at hfull
  rw [hfull, neg_mul, one_mul, neg_sub]
  abel

theorem thm_1_1_2_chain_dichotomy_proved (F : Type u) [Field F] (d n : ℕ)
    (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ncpcDeg .left (F_chain F d n) = d ∧
    ncpcDeg .twoSided (F_chain F d n) = d ∧
    ncnsLeftDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) ∧
    ncnsTwoSidedDeg (F_chain F d n) = ((d - 1) * n + 1 : ℕ) := by
  -- 1. Dynamic upper: ncpcDeg .left ≤ d
  have hdyn_upper : ncpcDeg .left (F_chain F d n) ≤ d := by
    rcases chainPrefixSteps_props F d n hd n le_rfl with ⟨hval_p, hdeg_p⟩
    have hlen_p : (chainPrefixSteps F d n n le_rfl).length = (d + 1) * n + 1 :=
      chainPrefixSteps_length F d n hd n le_rfl
    have hev_p_len : (evalNCPCSteps (chainPrefixSteps F d n n le_rfl)).length = (d + 1) * n + 1 := by
      rw [evalNCPCSteps_length, hlen_p]
    let fullSteps := chainPrefixSteps F d n n le_rfl ++
      [NCPCStep.ax (ncVar F (Fin.last n) - 1),
       NCPCStep.linComb 1 (-1) ((d + 1) * n) ((d + 1) * n + 1)]
    have hev_full : evalNCPCSteps fullSteps =
        evalNCPCSteps (chainPrefixSteps F d n n le_rfl) ++ [ncVar F (Fin.last n) - 1, 1] := by
      simp only [fullSteps, evalNCPCSteps_append, List.foldl_cons, List.foldl_nil]
      have hax : stepEval (evalNCPCSteps (chainPrefixSteps F d n n le_rfl))
          (NCPCStep.ax (ncVar F (Fin.last n) - 1)) = ncVar F (Fin.last n) - 1 := rfl
      rw [hax]
      have hget1 : (evalNCPCSteps (chainPrefixSteps F d n n le_rfl) ++
          [ncVar F (Fin.last n) - 1]).getD ((d + 1) * n) 0 = ncVar F (Fin.last n) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        have hlast_eq : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [← hlast_eq]
        simpa [List.getD_eq_getElem?_getD] using eval_chainPrefixSteps_last F d n hd n le_rfl
      have hget2 : (evalNCPCSteps (chainPrefixSteps F d n n le_rfl) ++
          [ncVar F (Fin.last n) - 1]).getD ((d + 1) * n + 1) 0 = ncVar F (Fin.last n) - 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hev_p_len,
          Nat.sub_self]
        simp
      have hfin : stepEval (evalNCPCSteps (chainPrefixSteps F d n n le_rfl) ++
          [ncVar F (Fin.last n) - 1])
          (NCPCStep.linComb 1 (-1) ((d + 1) * n) ((d + 1) * n + 1)) = 1 := by
        simp only [stepEval, hget1, hget2, one_smul, neg_smul]
        abel
      rw [hfin]
      simp [List.append_assoc]
    let pf : NCPCRefutation .left (F_chain F d n) := {
      steps := fullSteps
      nonempty := by simp [fullSteps]
      valid := by
        intro idx hidx
        simp only [fullSteps] at hidx ⊢
        by_cases hlt : idx < (chainPrefixSteps F d n n le_rfl).length
        · rw [List.getElem_append_left hlt]
          exact hval_p idx hlt
        · rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
          by_cases h0 : idx = (d + 1) * n + 1
          · have hsub : idx - (chainPrefixSteps F d n n le_rfl).length = 0 := by omega
            simp only [hsub, List.getElem_cons_zero, NCPCStepValid]
            exact Or.inl (Or.inr rfl)
          · have h1 : idx = (d + 1) * n + 2 := by
              rw [List.length_append, hlen_p] at hidx
              simp at hidx; omega
            have hsub : idx - (chainPrefixSteps F d n n le_rfl).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, NCPCStepValid]
            omega
      refutes := by simp [hev_full]
    }
    have hdeg : pf.deg ≤ d := by
      rw [NCPCRefutation.deg, foldl_max_ge_iff]
      intro p hp
      simp only [NCPCRefutation.lines, pf, hev_full, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with hp | (rfl | rfl)
      · exact hdeg_p p hp
      · exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_ncVar_le _) (by omega)) (le_trans ncDeg_one_le (by omega)))
      · exact le_trans ncDeg_one_le (by omega)
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  -- 2. Dynamic lower: d ≤ ncpcDeg .twoSided
  have hdyn_lower : (d : WithTop ℕ) ≤ ncpcDeg .twoSided (F_chain F d n) := by
    apply le_sInf
    rintro deg_val ⟨pf, hpf⟩
    suffices hge : d ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    by_contra hlt
    have hlt' : pf.deg < d := by omega
    have hall : ∀ p ∈ pf.lines, ncDeg p ≤ pf.deg := by
      have h : pf.deg ≤ pf.deg := le_rfl
      rw [NCPCRefutation.deg, foldl_max_ge_iff] at h
      exact h
    let evXn : FreeAssocRing F (Fin (n + 1)) →+* F :=
      MonoidAlgebra.liftNCRingHom (RingHom.id F)
        (FreeMonoid.lift (fun t : Fin (n + 1) => if t = Fin.last n then (1 : F) else 0))
        (fun r w => Commute.all r _)
    have hev_smul : ∀ (c : F) (p : FreeAssocRing F (Fin (n + 1))),
        evXn (c • p) = c * evXn p := by
      intro c p
      have h : c • p = MonoidAlgebra.single (1 : FreeMonoid (Fin (n + 1))) c * p := by
        ext w; simp [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single_one_mul]
      rw [h, map_mul]
      simp [evXn, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]
    have hax_zero : ∀ (m : ℕ) (hm : m < pf.steps.length) (f : FreeAssocRing F (Fin (n + 1))),
        pf.steps[m]'hm = .ax f → evXn f = 0 := by
      intro m hm f hsm
      have hval := pf.valid m hm
      rw [hsm] at hval
      have hmem : f ∈ pf.lines := by
        unfold NCPCRefutation.lines
        have hg := evalNCPCSteps_getElem pf.steps m hm
        rw [hsm] at hg
        simp only [stepEval] at hg
        rw [← hg]
        exact List.getElem_mem _
      rcases hval with (rfl | rfl) | ⟨k, rfl⟩
      · have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        simp [evXn, ncVar, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC, h0ne]
      · rw [map_sub, map_one]
        simp [evXn, ncVar, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]
      · -- ncDeg (x_{k+1} - x_k^d) ≥ d, impossible since pf.deg < d
        exfalso
        let wd : FreeMonoid (Fin (n + 1)) := (FreeMonoid.of k.castSucc) ^ d
        have hpow_single : (ncVar F k.castSucc : FreeAssocRing F (Fin (n + 1))) ^ d =
            MonoidAlgebra.single wd 1 := by
          unfold ncVar wd
          rw [MonoidAlgebra.single_pow, one_pow]
        have hwd_deg : wordDeg wd = d := by
          have hgen : ∀ q : ℕ, wordDeg ((FreeMonoid.of k.castSucc : FreeMonoid (Fin (n + 1))) ^ q) = q := by
            intro q
            induction q with
            | zero => simp [wordDeg_one]
            | succ q ihq => rw [pow_succ, wordDeg_mul, wordDeg_of, ihq]
          exact hgen d
        have hcoeff : (ncVar F k.succ - (ncVar F k.castSucc) ^ d).coeff wd = -1 := by
          rw [hpow_single, ncCoeff_sub, ncCoeff_single, if_pos rfl]
          have h1 : (ncVar F k.succ : FreeAssocRing F (Fin (n + 1))).coeff wd = 0 := by
            unfold ncVar
            rw [ncCoeff_single]
            have hne : FreeMonoid.of k.succ ≠ wd := by
              intro h; have := congr_arg wordDeg h; rw [wordDeg_of, hwd_deg] at this; omega
            simp [hne]
          rw [h1, zero_sub]
        have hmem_wd : wd ∈ ncSupport (ncVar F k.succ - (ncVar F k.castSucc) ^ d) := by
          rw [mem_ncSupport_iff, hcoeff]; simp
        have hge : d ≤ ncDeg (ncVar F k.succ - (ncVar F k.castSucc) ^ d) :=
          calc d = wordDeg wd := hwd_deg.symm
            _ ≤ ncDeg (ncVar F k.succ - (ncVar F k.castSucc) ^ d) := Finset.le_sup (f := wordDeg) hmem_wd
        have hfdeg := hall _ hmem
        omega
    have hlast_idx : pf.steps.length - 1 < pf.steps.length := by
      have := List.length_pos_of_ne_nil pf.nonempty; omega
    have hzero := evalNCPCSteps_map_eq_zero pf evXn hev_smul hax_zero (pf.steps.length - 1) hlast_idx
    have hlast_eq : (evalNCPCSteps pf.steps)[pf.steps.length - 1]'(by
        rw [evalNCPCSteps_length]; exact hlast_idx) = 1 := by
      have := pf.refutes
      rw [List.getLast_eq_getElem] at this
      simpa [evalNCPCSteps_length] using this
    rw [hlast_eq, map_one] at hzero
    exact one_ne_zero hzero
  -- 3. Static upper: ncnsLeftDeg ≤ (d - 1) * n + 1
  have hst_upper : ncnsLeftDeg (F_chain F d n) ≤ ((d - 1) * n + 1 : ℕ) := by
    let pf : NCNSLeftRefutation (F_chain F d n) := {
      terms :=
        ((-1 : FreeAssocRing F (Fin (n + 1))), ncVar F (Fin.last n) - 1) ::
        ((List.finRange n).map (fun k =>
          (chainDescProd F d n (k.val + 1) k.isLt, ncVar F k.succ - (ncVar F k.castSucc) ^ d))) ++
        [(chainDescProd F d n 0 (Nat.zero_le n), ncVar F 0)]
      axioms_mem := by
        intro t ht
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_finRange, true_and, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | ⟨k, rfl⟩ | rfl
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl (Or.inl rfl)
      sum_eq_one := by
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_map,
          List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, Function.comp_def]
        have hfin : ((List.finRange n).map (fun k =>
            chainDescProd F d n (k.val + 1) k.isLt *
              (ncVar F k.succ - (ncVar F k.castSucc) ^ d))).sum =
            ∑ k : Fin n, chainDescProd F d n (k.val + 1) k.isLt *
              (ncVar F k.succ - (ncVar F k.castSucc) ^ d) := by
          rw [← Fin.sum_univ_def]
        rw [hfin, ← add_assoc]
        exact chain_telescoping F d n hd
    }
    have hdeg : pf.deg ≤ (d - 1) * n + 1 := by
      rw [NCNSLeftRefutation.deg, foldl_max_ge_iff]
      intro t ht
      simp only [pf, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | ⟨k, rfl⟩ | rfl
      · simp only [neg_mul, one_mul, ncDeg_neg]
        exact le_trans (ncDeg_sub_le _ _) (max_le
          (le_trans (ncDeg_ncVar_le _) (by nlinarith))
          (le_trans ncDeg_one_le (by omega)))
      · have h1 := chainDescProd_deg_le F d n (n - (k.val + 1)) (k.val + 1) k.isLt rfl
        have h2 : ncDeg (ncVar F k.succ - (ncVar F k.castSucc) ^ d) ≤ d := by
          exact le_trans (ncDeg_sub_le _ _) (max_le
            (le_trans (ncDeg_ncVar_le _) (by omega))
            (le_trans (ncDeg_pow_le _ d) (by
              have := ncDeg_ncVar_le (R := F) k.castSucc
              nlinarith)))
        have hle := le_trans (ncDeg_mul_le _ _) (Nat.add_le_add h1 h2)
        have hkl : k.val + 1 ≤ n := k.isLt
        have hcalc : (n - (k.val + 1)) * (d - 1) + d ≤ (d - 1) * n + 1 := by
          have hd1 : d = (d - 1) + 1 := by omega
          have hstep1 : (n - (k.val + 1)) * (d - 1) + d = (n - (k.val + 1) + 1) * (d - 1) + 1 := by
            calc (n - (k.val + 1)) * (d - 1) + d
                = (n - (k.val + 1)) * (d - 1) + ((d - 1) + 1) := by rw [← hd1]
              _ = (n - (k.val + 1) + 1) * (d - 1) + 1 := by ring
          have hstep2 : (n - (k.val + 1) + 1) * (d - 1) ≤ n * (d - 1) :=
            Nat.mul_le_mul_right (d - 1) (by omega)
          rw [hstep1, mul_comm (d - 1) n]
          omega
        exact le_trans hle hcalc
      · have h1 := chainDescProd_deg_le F d n n 0 (Nat.zero_le n) (Nat.sub_zero n)
        have h2 := ncDeg_ncVar_le (R := F) (0 : Fin (n + 1))
        have hle := le_trans (ncDeg_mul_le _ _) (Nat.add_le_add h1 h2)
        rw [mul_comm] at hle
        omega
    exact csInf_le ⟨0, fun _ _ => bot_le⟩ ⟨pf, WithTop.coe_le_coe.mpr hdeg⟩
  -- 4. Static lower: (d - 1) * n + 1 ≤ ncnsTwoSidedDeg via MonoidAlgebra F (Multiplicative (ZMod (d^n)))
  have hst_lower : (((d - 1) * n + 1 : ℕ) : WithTop ℕ) ≤ ncnsTwoSidedDeg (F_chain F d n) := by
    apply le_sInf
    rintro deg_val ⟨pf, hpf⟩
    suffices hge : (d - 1) * n + 1 ≤ pf.deg from le_trans (WithTop.coe_le_coe.mpr hge) hpf
    haveI : NeZero (d ^ n) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
    let M := Multiplicative (ZMod (d ^ n))
    let g : FreeMonoid (Fin (n + 1)) →* MonoidAlgebra F M :=
      FreeMonoid.lift (fun k : Fin (n + 1) =>
        MonoidAlgebra.single (Multiplicative.ofAdd ((d ^ k.val : ℕ) : ZMod (d ^ n))) (1 : F))
    let φ : FreeAssocRing F (Fin (n + 1)) →+* MonoidAlgebra F M :=
      MonoidAlgebra.liftNCRingHom (MonoidAlgebra.singleOneRingHom) g
        (fun r w => by
          change Commute (MonoidAlgebra.single (1 : M) r) (g w)
          exact MonoidAlgebra.single_commute (fun _ => Commute.one_left _) (fun _ => Commute.all _ _) _)
    have hφ_single : ∀ (w : FreeMonoid (Fin (n + 1))) (c : F),
        φ (MonoidAlgebra.single w c) =
          MonoidAlgebra.single
            (Multiplicative.ofAdd (((w.toList.map (fun k : Fin (n + 1) => d ^ k.val)).sum : ℕ) : ZMod (d ^ n))) c := by
      intro w c
      have h1 : φ (MonoidAlgebra.single w c) = MonoidAlgebra.single (1 : M) c * g w := by
        simp [φ, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC, MonoidAlgebra.singleOneRingHom]
      rw [h1]
      suffices hg : ∀ u : FreeMonoid (Fin (n + 1)),
          g u = MonoidAlgebra.single
            (Multiplicative.ofAdd (((u.toList.map (fun k : Fin (n + 1) => d ^ k.val)).sum : ℕ) : ZMod (d ^ n))) 1 by
        rw [hg w, MonoidAlgebra.single_mul_single, one_mul, mul_one]
      intro u
      induction u using FreeMonoid.inductionOn with
      | one =>
        simp [g, MonoidAlgebra.one_def]
      | of x =>
        simp [g]
      | mul x y ihx ihy =>
        rw [map_mul, ihx, ihy, MonoidAlgebra.single_mul_single, one_mul]
        congr 1
        simp only [FreeMonoid.toList_mul, List.map_append, List.sum_append, Nat.cast_add, ofAdd_add]
    have hφ_kills_xn : φ (ncVar F (Fin.last n) - 1) = 0 := by
      rw [map_sub, map_one]
      unfold ncVar
      rw [hφ_single]
      simp only [FreeMonoid.toList_of, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Fin.val_last, ZMod.natCast_self]
      change MonoidAlgebra.single (1 : M) (1 : F) - 1 = 0
      rw [← MonoidAlgebra.one_def, sub_self]
    have hφ_kills_step : ∀ k : Fin n, φ (ncVar F k.succ - (ncVar F k.castSucc) ^ d) = 0 := by
      intro k
      rw [map_sub, map_pow]
      unfold ncVar
      rw [hφ_single, hφ_single, MonoidAlgebra.single_pow, one_pow]
      simp only [FreeMonoid.toList_of, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Fin.val_succ, Fin.val_castSucc]
      have hpow_m : (Multiplicative.ofAdd ((d ^ k.val : ℕ) : ZMod (d ^ n))) ^ d =
          Multiplicative.ofAdd ((d ^ (k.val + 1) : ℕ) : ZMod (d ^ n)) := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, pow_succ']
      rw [hpow_m, sub_self]
    -- Apply φ to 1 = ∑ L f R' and extract coeff at 1 : M
    have h1 : (φ 1).coeff (1 : M) = 1 := by simp [MonoidAlgebra.coeff_one_one]
    rw [← pf.sum_eq_one, map_list_sum] at h1
    -- Some term in pf.terms has nonzero coeff at 1 : M
    have hex_t : ∃ term ∈ pf.terms, (φ (term.1 * term.2.1 * term.2.2)).coeff (1 : M) ≠ 0 := by
      by_contra h
      push Not at h
      have hzero : ((pf.terms.map (fun t => φ (t.1 * t.2.1 * t.2.2))).sum).coeff (1 : M) = 0 := by
        have : ∀ (l : List (MonoidAlgebra F M)), (∀ p ∈ l, p.coeff 1 = 0) → l.sum.coeff 1 = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons p rest ih =>
            simp [MonoidAlgebra.coeff_add, hl p (by simp), ih (fun q hq => hl q (by simp [hq]))]
        apply this
        intro p hp
        rcases List.mem_map.mp hp with ⟨term, hterm, rfl⟩
        exact h term hterm
      rw [List.map_map] at h1
      exact one_ne_zero (h1.symm.trans hzero)
    rcases hex_t with ⟨term, hterm, hterm_ne⟩
    have hx0 : term.2.1 = ncVar F (0 : Fin (n + 1)) := by
      rcases pf.axioms_mem term hterm with (h1 | h2) | ⟨k, hk⟩
      · exact h1
      · exfalso; rw [h2, map_mul, map_mul, hφ_kills_xn] at hterm_ne; simp at hterm_ne
      · exfalso; rw [hk, map_mul, map_mul, hφ_kills_step k] at hterm_ne; simp at hterm_ne
    -- Expand P = term.1 * x_0 * term.2.2 over its support; some word w ∈ supp(P) maps to 1 : M
    let P := term.1 * term.2.1 * term.2.2
    have hP_sum : P = P.coeff.sum (fun w c => MonoidAlgebra.single w c) := by
      ext u
      rw [MonoidAlgebra.coeff_finsuppSum]
      simp [Finsupp.sum_apply, ncCoeff_single]
    have hex_w : ∃ w ∈ ncSupport P,
        ((w.toList.map (fun k : Fin (n + 1) => d ^ k.val)).sum : ZMod (d ^ n)) = 0 := by
      by_contra h
      push Not at h
      have hzero : (φ P).coeff (1 : M) = 0 := by
        conv_lhs => rw [hP_sum]
        rw [Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro w hw
        rw [hφ_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hne : Multiplicative.ofAdd
            (((w.toList.map (fun k : Fin (n + 1) => d ^ k.val)).sum : ℕ) : ZMod (d ^ n)) ≠ (1 : M) := by
          intro heq
          exact h w hw (Multiplicative.ofAdd.injective heq)
        rw [if_neg hne]
      exact hterm_ne hzero
    rcases hex_w with ⟨w, hw_supp, hw_mod⟩
    have hw_len : w.toList.length ≤ pf.deg := by
      have hdeg_all : pf.deg ≤ pf.deg := le_rfl
      rw [NCNSTwoSidedRefutation.deg, foldl_max_ge_iff] at hdeg_all
      exact le_trans (Finset.le_sup (f := wordDeg) hw_supp) (hdeg_all term hterm)
    have hw_has_0 : (0 : Fin (n + 1)) ∈ w.toList := by
      rcases ncSupport_mul_mem hw_supp with ⟨u₁, hu₁, u₂, _, rfl⟩
      rcases ncSupport_mul_mem hu₁ with ⟨v₁, _, v₂, hv₂, rfl⟩
      rw [hx0, mem_ncSupport_iff, ncVar, ncCoeff_single] at hv₂
      have hv2_eq : v₂ = FreeMonoid.of (0 : Fin (n + 1)) := by
        by_contra hne
        rw [if_neg (Ne.symm hne)] at hv₂
        exact hv₂ rfl
      subst hv2_eq
      simp [FreeMonoid.toList_mul]
    -- Split w.toList around an occurrence of 0, then filter out Fin.last n
    rcases List.append_of_mem hw_has_0 with ⟨pre, post, hw_eq⟩
    let w_rem : List (Fin (n + 1)) := (pre ++ post).filter (fun k => decide (k.val < n))
    have hw_rem_len : w_rem.length + 1 ≤ w.toList.length := by
      have h1 : w_rem.length ≤ (pre ++ post).length := List.length_filter_le _ _
      have h2 : w.toList.length = (pre ++ post).length + 1 := by
        rw [hw_eq]; simp; omega
      omega
    have hsum_mod : ((w_rem.map (fun k : Fin (n + 1) => d ^ k.val)).sum + 1 : ZMod (d ^ n)) = 0 := by
      have hsplit : (w.toList.map (fun k : Fin (n + 1) => d ^ k.val)).sum =
          ((pre ++ post).map (fun k : Fin (n + 1) => d ^ k.val)).sum + 1 := by
        rw [hw_eq]; simp; omega
      have hfilt_mod : (((pre ++ post).map (fun k : Fin (n + 1) => d ^ k.val)).sum : ZMod (d ^ n)) =
          ((w_rem.map (fun k : Fin (n + 1) => d ^ k.val)).sum : ZMod (d ^ n)) := by
        suffices ∀ l : List (Fin (n + 1)),
            ((l.map (fun k => d ^ k.val)).sum : ZMod (d ^ n)) =
            (((l.filter (fun k => decide (k.val < n))).map (fun k => d ^ k.val)).sum : ZMod (d ^ n)) by
          exact this (pre ++ post)
        intro l
        induction l with
        | nil => simp
        | cons k rest ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.filter_cons]
          by_cases hkn : k.val < n
          · simp [hkn, ih]
          · have hkeq : k.val = n := by omega
            simp [hkn, hkeq, ih]
      rw [hsplit, Nat.cast_add, Nat.cast_one, hfilt_mod] at hw_mod
      exact hw_mod
    set S := (w_rem.map (fun k : Fin (n + 1) => d ^ k.val)).sum
    have hdvd : d ^ n ∣ S + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [S] using hsum_mod
    rcases hdvd with ⟨m, hm_eq⟩
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      subst this; simp at hm_eq
    have hS_eq : S = m * d ^ n - 1 := by
      have : S + 1 = m * d ^ n := by rw [hm_eq, mul_comm]
      omega
    have hdig1 : (d - 1) * n ≤ (Nat.digits d S).sum := by
      rw [hS_eq]
      exact digitSum_mul_pow_sub_one_ge d hd n m hm_pos
    have hdig2 : (Nat.digits d S).sum ≤ w_rem.length := by
      have hS_map : S = ((w_rem.map Fin.val).map (fun i => d ^ i)).sum := by
        simp [S, List.map_map, Function.comp_def]
      rw [hS_map]
      simpa using digitSum_list_sum_pow_le d hd (w_rem.map Fin.val)
    omega
  exact ⟨le_antisymm hdyn_upper (le_trans hdyn_lower (ncpcDeg_twoSided_le .left _)),
    le_antisymm (le_trans (ncpcDeg_twoSided_le .left _) hdyn_upper) hdyn_lower,
    le_antisymm hst_upper (le_trans hst_lower (ncnsTwoSidedDeg_le_left _)),
    le_antisymm (le_trans (ncnsTwoSidedDeg_le_left _) hst_upper) hst_lower⟩

end ChainDichotomy

end ProofComplexity.Proofs.NonComm.Parts23
