/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ProofComplexity.Defs.FregeSpace
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section
set_option backward.proofsInPublic true

/-!
# Single-Block Real Halfspace Protocol and Discrepancy (Lemma 3.2)

Proves:
1. `lem_3_2_1_ltf_gt_protocol_proved`: Every unbounded-real-weight halfspace
   `1[a^⊤ u + b^⊤ v ≥ θ]` on `{0, 1}^K × {0, 1}^K` admits a public-coin two-party
   communication protocol exchanging at most `B_GT(K + 1, δ')` bits with pointwise
   error at most `δ'` (reduction to `(K + 1)`-bit Greater-Than + randomized binary search).
2. `lem_3_2_2_ltf_lin_discrepancy_proved`: Any Boolean function `E` of `S_LTF` real
   halfspaces and `S_lin` modular congruences `mod q ≤ Q` obeys the single-block
   inner-product discrepancy bound
   `|E_{u,v}[E(u, v) (-1)^{IP_K(u, v)}]| ≤ (ε₀ / 2) · 1[S_LTF ≥ 1] + 2^{B - K/2}`.
-/

open scoped Classical BigOperators

namespace ProofComplexity.Proofs.FregeSpace

open ProofComplexity.FregeSpace

/-! ### 1. Protocol Combinators and Transcript Rectangle Partitions -/

/-- Cast a deterministic protocol along an equality of bit lengths. -/
def castProtocol {U V : Type*} {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : DetProtocol U V d₁) :
    DetProtocol U V d₂ :=
  h ▸ p

@[simp]
lemma eval_castProtocol {U V : Type*} {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (p : DetProtocol U V d₁) (u : U) (v : V) :
    (castProtocol h p).eval u v = p.eval u v := by
  subst h
  rfl

/-- Alice sends `r` bits `f u : Fin r → Bool`, followed by a continuation protocol of depth `d`. -/
def aliceSendBits {U V : Type*} {d : ℕ} :
    ∀ (r : ℕ), (U → Fin r → Bool) → ((Fin r → Bool) → DetProtocol U V d) →
      DetProtocol U V (d + r)
  | 0, _, cont => cont Fin.elim0
  | r + 1, f, cont =>
    DetProtocol.alice (fun u => f u (Fin.last r))
      (aliceSendBits r (fun u j => f u j.castSucc) (fun bs => cont (Fin.snoc bs false)))
      (aliceSendBits r (fun u j => f u j.castSucc) (fun bs => cont (Fin.snoc bs true)))

lemma aliceSendBits_eval {U V : Type*} {d : ℕ} :
    ∀ (r : ℕ) (f : U → Fin r → Bool) (cont : (Fin r → Bool) → DetProtocol U V d)
      (u : U) (v : V),
      (aliceSendBits r f cont).eval u v = (cont (f u)).eval u v
  | 0, f, cont, u, v => by
    have hfun : Fin.elim0 = f u := by funext i; exact Fin.elim0 i
    simp [aliceSendBits, hfun]
  | r + 1, f, cont, u, v => by
    simp only [aliceSendBits, DetProtocol.eval]
    have hsnoc : Fin.snoc (fun j : Fin r => f u j.castSucc) (f u (Fin.last r)) = f u := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc]
      · intro j
        simp [Fin.snoc]
    cases hb : f u (Fin.last r)
    · simp only [Bool.false_eq_true, ↓reduceIte, aliceSendBits_eval]
      rw [← hb, hsnoc]
    · simp only [↓reduceIte, aliceSendBits_eval]
      rw [← hb, hsnoc]

/-- One round of randomized equality testing: Alice sends `r` hash bits, Bob replies `1` bit
    indicating whether all `r` hash bits match, then execution continues with `cont`. -/
noncomputable def gtRound {U V : Type*} {d : ℕ} (r : ℕ)
    (hA : U → Fin r → Bool) (hB : V → Fin r → Bool)
    (cont : Bool → DetProtocol U V d) : DetProtocol U V (d + (r + 1)) :=
  castProtocol (by omega)
    (aliceSendBits r hA fun bits =>
      DetProtocol.bob (fun v => decide (hB v = bits)) (cont false) (cont true))

lemma gtRound_eval {U V : Type*} {d : ℕ} (r : ℕ)
    (hA : U → Fin r → Bool) (hB : V → Fin r → Bool)
    (cont : Bool → DetProtocol U V d) (u : U) (v : V) :
    (gtRound r hA hB cont).eval u v = (cont (decide (hB v = hA u))).eval u v := by
  simp only [gtRound, eval_castProtocol, aliceSendBits_eval, DetProtocol.eval]
  by_cases h : hB v = hA u <;> simp [h]

/-- A partition `τ : U → V → T` is rectangular if every fiber is a combinatorial rectangle. -/
def IsRectPartition {U V T : Type*} (τ : U → V → T) : Prop :=
  ∀ t : T, ∃ (A : Set U) (B : Set V), ∀ u v, τ u v = t ↔ u ∈ A ∧ v ∈ B

/-- Transcript of a deterministic protocol of depth `d` on `(u, v)`. -/
def protocolTranscript {U V : Type*} :
    ∀ {d : ℕ}, DetProtocol U V d → U → V → (Fin d → Bool)
  | _, .leaf _, _, _ => Fin.elim0
  | _, .alice msg c0 c1, u, v =>
    Fin.cons (msg u) (if msg u then protocolTranscript c1 u v else protocolTranscript c0 u v)
  | _, .bob msg c0 c1, u, v =>
    Fin.cons (msg v) (if msg v then protocolTranscript c1 u v else protocolTranscript c0 u v)

/-- Output bit of a deterministic protocol determined purely by its transcript. -/
def protocolLeafOut {U V : Type*} :
    ∀ {d : ℕ}, DetProtocol U V d → (Fin d → Bool) → Bool
  | _, .leaf out, _ => out
  | _, .alice _ c0 c1, t =>
    if t 0 then protocolLeafOut c1 (Fin.tail t) else protocolLeafOut c0 (Fin.tail t)
  | _, .bob _ c0 c1, t =>
    if t 0 then protocolLeafOut c1 (Fin.tail t) else protocolLeafOut c0 (Fin.tail t)

lemma eval_eq_leafOut_transcript {U V : Type*} :
    ∀ {d : ℕ} (p : DetProtocol U V d) (u : U) (v : V),
      p.eval u v = protocolLeafOut p (protocolTranscript p u v)
  | _, .leaf _, _, _ => rfl
  | _, .alice msg c0 c1, u, v => by
    simp only [DetProtocol.eval, protocolTranscript, protocolLeafOut, Fin.cons_zero, Fin.tail_cons]
    cases msg u
    · simp [eval_eq_leafOut_transcript]
    · simp [eval_eq_leafOut_transcript]
  | _, .bob msg c0 c1, u, v => by
    simp only [DetProtocol.eval, protocolTranscript, protocolLeafOut, Fin.cons_zero, Fin.tail_cons]
    cases msg v
    · simp [eval_eq_leafOut_transcript]
    · simp [eval_eq_leafOut_transcript]

lemma protocolTranscript_isRectPartition {U V : Type*} :
    ∀ {d : ℕ} (p : DetProtocol U V d), IsRectPartition (protocolTranscript p)
  | _, .leaf _ => fun t =>
    ⟨Set.univ, Set.univ, fun u v => by
      simp only [Set.mem_univ, and_self, iff_true]
      funext i; exact Fin.elim0 i⟩
  | _, .alice msg c0 c1 => fun t => by
    cases ht0 : t 0
    · rcases protocolTranscript_isRectPartition c0 (Fin.tail t) with ⟨A, B, hAB⟩
      refine ⟨{u | msg u = false} ∩ A, B, fun u v => ?_⟩
      simp only [protocolTranscript, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : msg u = false := by
          have := congrFun h 0
          simpa [ht0] using this
        have htail : protocolTranscript c0 u v = Fin.tail t := by
          have := congrArg Fin.tail h
          simpa [h0] using this
        exact ⟨⟨h0, ((hAB u v).mp htail).1⟩, ((hAB u v).mp htail).2⟩
      · rintro ⟨⟨h0, huA⟩, hvB⟩
        have htail : protocolTranscript c0 u v = Fin.tail t := (hAB u v).mpr ⟨huA, hvB⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0, ht0]
        · intro j; simpa [h0, Fin.tail] using congrFun htail j
    · rcases protocolTranscript_isRectPartition c1 (Fin.tail t) with ⟨A, B, hAB⟩
      refine ⟨{u | msg u = true} ∩ A, B, fun u v => ?_⟩
      simp only [protocolTranscript, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : msg u = true := by
          have := congrFun h 0
          simpa [ht0] using this
        have htail : protocolTranscript c1 u v = Fin.tail t := by
          have := congrArg Fin.tail h
          simpa [h0] using this
        exact ⟨⟨h0, ((hAB u v).mp htail).1⟩, ((hAB u v).mp htail).2⟩
      · rintro ⟨⟨h0, huA⟩, hvB⟩
        have htail : protocolTranscript c1 u v = Fin.tail t := (hAB u v).mpr ⟨huA, hvB⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0, ht0]
        · intro j; simpa [h0, Fin.tail] using congrFun htail j
  | _, .bob msg c0 c1 => fun t => by
    cases ht0 : t 0
    · rcases protocolTranscript_isRectPartition c0 (Fin.tail t) with ⟨A, B, hAB⟩
      refine ⟨A, {v | msg v = false} ∩ B, fun u v => ?_⟩
      simp only [protocolTranscript, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : msg v = false := by
          have := congrFun h 0
          simpa [ht0] using this
        have htail : protocolTranscript c0 u v = Fin.tail t := by
          have := congrArg Fin.tail h
          simpa [h0] using this
        exact ⟨((hAB u v).mp htail).1, ⟨h0, ((hAB u v).mp htail).2⟩⟩
      · rintro ⟨huA, ⟨h0, hvB⟩⟩
        have htail : protocolTranscript c0 u v = Fin.tail t := (hAB u v).mpr ⟨huA, hvB⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0, ht0]
        · intro j; simpa [h0, Fin.tail] using congrFun htail j
    · rcases protocolTranscript_isRectPartition c1 (Fin.tail t) with ⟨A, B, hAB⟩
      refine ⟨A, {v | msg v = true} ∩ B, fun u v => ?_⟩
      simp only [protocolTranscript, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : msg v = true := by
          have := congrFun h 0
          simpa [ht0] using this
        have htail : protocolTranscript c1 u v = Fin.tail t := by
          have := congrArg Fin.tail h
          simpa [h0] using this
        exact ⟨((hAB u v).mp htail).1, ⟨h0, ((hAB u v).mp htail).2⟩⟩
      · rintro ⟨huA, ⟨h0, hvB⟩⟩
        have htail : protocolTranscript c1 u v = Fin.tail t := (hAB u v).mpr ⟨huA, hvB⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0, ht0]
        · intro j; simpa [h0, Fin.tail] using congrFun htail j

lemma isRectPartition_prod {U V T₁ T₂ : Type*}
    {τ₁ : U → V → T₁} {τ₂ : U → V → T₂}
    (h₁ : IsRectPartition τ₁) (h₂ : IsRectPartition τ₂) :
    IsRectPartition (fun u v => (τ₁ u v, τ₂ u v)) := by
  rintro ⟨t₁, t₂⟩
  rcases h₁ t₁ with ⟨A₁, B₁, hAB₁⟩
  rcases h₂ t₂ with ⟨A₂, B₂, hAB₂⟩
  refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, fun u v => ?_⟩
  simp only [Prod.mk.injEq, Set.mem_inter_iff, hAB₁, hAB₂]
  tauto

lemma isRectPartition_pi {U V ι : Type*} {T : ι → Type*}
    (τ : ∀ i, U → V → T i) (hτ : ∀ i, IsRectPartition (τ i)) :
    IsRectPartition (fun u v i => τ i u v) := by
  intro t
  have hchoose : ∀ i, ∃ p : Set U × Set V, ∀ u v, τ i u v = t i ↔ u ∈ p.1 ∧ v ∈ p.2 := by
    intro i
    rcases hτ i (t i) with ⟨A, B, hAB⟩
    exact ⟨(A, B), hAB⟩
  choose AB hAB using hchoose
  refine ⟨⋂ i, (AB i).1, ⋂ i, (AB i).2, fun u v => ?_⟩
  simp only [funext_iff, Set.mem_iInter, hAB]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨hu, hv⟩ i => ⟨hu i, hv i⟩⟩

lemma isRectPartition_aliceOnly {U V T : Type*} (m : U → T) :
    IsRectPartition (fun u (_ : V) => m u) := by
  intro t
  refine ⟨{u | m u = t}, Set.univ, fun u v => ?_⟩
  simp

/-! ### 2. Binary Search Protocol for Greater-Than and Lemma 3.2(1) -/

/-- MSB-first bit representation of a natural number `n < 2^m`, padded to length `L ≥ m + 1`
    with sentinel `x_m = true, y_m = false` so `X` and `Y` always differ on `Fin L`. -/
def paddedMSBBits (m L : ℕ) (sentinel : Bool) (n : ℕ) (i : Fin L) : Bool :=
  if i.1 < m then Nat.testBit n (m - 1 - i.1)
  else if i.1 = m then sentinel
  else false

/-- Two numbers `< 2^m` ordered by `≤` correspond to the first differing MSB bit. -/
lemma nat_le_iff_msb_diff :
    ∀ (m : ℕ) (x y : ℕ), x < 2 ^ m → y < 2 ^ m →
      (y ≤ x ↔ (x = y ∨ ∃ p < m,
        (∀ i < p, Nat.testBit x (m - 1 - i) = Nat.testBit y (m - 1 - i)) ∧
        Nat.testBit x (m - 1 - p) = true ∧ Nat.testBit y (m - 1 - p) = false))
  | 0, x, y, hx, hy => by
    have hx0 : x = 0 := by simpa using hx
    have hy0 : y = 0 := by simpa using hy
    subst hx0; subst hy0
    simp
  | m + 1, x, y, hx, hy => by
    have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hqx_lt : x / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      rw [hpow2] at hx
      linarith
    have hqy_lt : y / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      rw [hpow2] at hy
      linarith
    have hqx_cases : x / 2 ^ m = 0 ∨ x / 2 ^ m = 1 :=
      match h : x / 2 ^ m, hqx_lt with
      | 0, _ => Or.inl rfl
      | 1, _ => Or.inr rfl
    have hqy_cases : y / 2 ^ m = 0 ∨ y / 2 ^ m = 1 :=
      match h : y / 2 ^ m, hqy_lt with
      | 0, _ => Or.inl rfl
      | 1, _ => Or.inr rfl
    have htb_x : Nat.testBit x m = decide (x / 2 ^ m = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases hqx_cases with h | h <;> simp [h]
    have htb_y : Nat.testBit y m = decide (y / 2 ^ m = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases hqy_cases with h | h <;> simp [h]
    have hdivmod_x : x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
    have hdivmod_y : y = 2 ^ m * (y / 2 ^ m) + y % 2 ^ m := (Nat.div_add_mod y (2 ^ m)).symm
    have hrx : x % 2 ^ m < 2 ^ m := Nat.mod_lt x hpow_pos
    have hry : y % 2 ^ m < 2 ^ m := Nat.mod_lt y hpow_pos
    by_cases hq : x / 2 ^ m = y / 2 ^ m
    · have htop : Nat.testBit x m = Nat.testBit y m := by rw [htb_x, htb_y, hq]
      have hle_iff : y ≤ x ↔ y % 2 ^ m ≤ x % 2 ^ m := by
        conv_lhs => rw [hdivmod_x, hdivmod_y, hq]
        omega
      have heq_iff : x = y ↔ x % 2 ^ m = y % 2 ^ m := by
        conv_lhs => rw [hdivmod_x, hdivmod_y, hq]
        omega
      rw [hle_iff, nat_le_iff_msb_diff m (x % 2 ^ m) (y % 2 ^ m) hrx hry, ← heq_iff]
      constructor
      · rintro (hxy | ⟨p, hp, hpre, hpx, hpy⟩)
        · exact Or.inl hxy
        · right
          refine ⟨p + 1, by omega, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simpa using htop
            | succ i' =>
              have hi' : i' < p := by omega
              have hlt : m - 1 - i' < m := by omega
              have h1 := hpre i' hi'
              rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
              have hsub : m + 1 - 1 - (i' + 1) = m - 1 - i' := by omega
              rw [hsub]
              simpa [hlt] using h1
          · have hlt : m - 1 - p < m := by omega
            rw [Nat.testBit_mod_two_pow] at hpx
            have hsub : m + 1 - 1 - (p + 1) = m - 1 - p := by omega
            rw [hsub]
            simpa [hlt] using hpx
          · have hlt : m - 1 - p < m := by omega
            rw [Nat.testBit_mod_two_pow] at hpy
            have hsub : m + 1 - 1 - (p + 1) = m - 1 - p := by omega
            rw [hsub]
            simpa [hlt] using hpy
      · rintro (hxy | ⟨p, hp, hpre, hpx, hpy⟩)
        · exact Or.inl hxy
        · cases p with
          | zero =>
            simp only [Nat.add_sub_cancel, Nat.sub_zero] at hpx hpy
            rw [htop] at hpx
            rw [hpx] at hpy
            cases hpy
          | succ p' =>
            right
            refine ⟨p', by omega, ?_, ?_, ?_⟩
            · intro i hi
              have hlt : m - 1 - i < m := by omega
              have h1 := hpre (i + 1) (by omega)
              have hsub : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
              rw [hsub] at h1
              rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
              simpa [hlt] using h1
            · have hlt : m - 1 - p' < m := by omega
              have hsub : m + 1 - 1 - (p' + 1) = m - 1 - p' := by omega
              rw [hsub] at hpx
              rw [Nat.testBit_mod_two_pow]
              simpa [hlt] using hpx
            · have hlt : m - 1 - p' < m := by omega
              have hsub : m + 1 - 1 - (p' + 1) = m - 1 - p' := by omega
              rw [hsub] at hpy
              rw [Nat.testBit_mod_two_pow]
              simpa [hlt] using hpy
    · have hne : x ≠ y := fun h => hq (by rw [h])
      have hcases : (x / 2 ^ m = 1 ∧ y / 2 ^ m = 0) ∨ (x / 2 ^ m = 0 ∧ y / 2 ^ m = 1) := by
        rcases hqx_cases with hx0 | hx1 <;> rcases hqy_cases with hy0 | hy1
        · exact (hq (by rw [hx0, hy0])).elim
        · exact Or.inr ⟨hx0, hy1⟩
        · exact Or.inl ⟨hx1, hy0⟩
        · exact (hq (by rw [hx1, hy1])).elim
      rcases hcases with ⟨hx1, hy0⟩ | ⟨hx0, hy1⟩
      · have hle : y ≤ x := by
          rw [hdivmod_x, hdivmod_y, hx1, hy0]
          omega
        simp only [hle, true_iff]
        right
        refine ⟨0, Nat.succ_pos m, fun i hi => (Nat.not_lt_zero i hi).elim, ?_, ?_⟩
        · simp [htb_x, hx1]
        · simp [htb_y, hy0]
      · have hnle : ¬ y ≤ x := by
          rw [hdivmod_x, hdivmod_y, hx0, hy1]
          omega
        simp only [hnle, false_iff, hne, false_or, not_exists, not_and]
        intro p _ hpre hpx hpy
        cases p with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.sub_zero, htb_x, hx0] at hpx
          simp at hpx
        | succ p' =>
          have h0 := hpre 0 (Nat.succ_pos p')
          simp only [Nat.add_sub_cancel, Nat.sub_zero, htb_x, htb_y, hx0, hy1] at h0
          simp at h0

/-- Padded MSB bit vectors always have a unique first differing index `p ≤ m < L`,
    whose Alice-bit equals `decide (y ≤ x)`. -/
lemma paddedMSBBits_first_diff {m L : ℕ} (hL : m + 1 ≤ L)
    (x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    ∃ p : Fin L,
      (∀ i : Fin L, i.1 < p.1 → paddedMSBBits m L true x i = paddedMSBBits m L false y i) ∧
      paddedMSBBits m L true x p ≠ paddedMSBBits m L false y p ∧
      paddedMSBBits m L true x p = decide (y ≤ x) := by
  let X := paddedMSBBits m L true x
  let Y := paddedMSBBits m L false y
  have hdiff_set : (Finset.univ.filter fun i : Fin L => X i ≠ Y i).Nonempty := by
    refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [X, Y, paddedMSBBits]
  set p := (Finset.univ.filter fun i : Fin L => X i ≠ Y i).min' hdiff_set
  have hp_mem : p ∈ Finset.univ.filter (fun i : Fin L => X i ≠ Y i) := Finset.min'_mem _ hdiff_set
  have hp_diff : X p ≠ Y p := (Finset.mem_filter.mp hp_mem).2
  have hp_min : ∀ i : Fin L, i.1 < p.1 → X i = Y i := by
    intro i hi
    by_contra hne
    have hi_mem : i ∈ Finset.univ.filter (fun i : Fin L => X i ≠ Y i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hle : p ≤ i := Finset.min'_le _ i hi_mem
    exact not_lt_of_ge hle hi
  have hp_le_m : p.1 ≤ m := by
    let pm : Fin L := ⟨m, by omega⟩
    have hm_mem : pm ∈ Finset.univ.filter (fun i : Fin L => X i ≠ Y i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [X, Y, paddedMSBBits, pm]
    exact Finset.min'_le _ pm hm_mem
  refine ⟨p, hp_min, hp_diff, ?_⟩
  change X p = decide (y ≤ x)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_le_iff_msb_diff m x y hx hy]
  by_cases hpm : p.1 = m
  · have hX_true : X p = true := by simp [X, paddedMSBBits, hpm]
    have hxy : x = y := by
      by_contra hne
      have hdiff_lt : ∃ k < m, Nat.testBit x k ≠ Nat.testBit y k := by
        by_contra hall
        push Not at hall
        apply hne
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < m
        · exact hall k hk
        · have hx0 : Nat.testBit x k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
          have hy0 : Nat.testBit y k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
          rw [hx0, hy0]
      rcases hdiff_lt with ⟨k, hk, hkne⟩
      let i : Fin L := ⟨m - 1 - k, by omega⟩
      have hi_lt : i.1 < p.1 := by dsimp only [i]; omega
      have heq := hp_min i hi_lt
      have hsub : m - 1 - (m - 1 - k) = k := by omega
      have hiltm : i.1 < m := by dsimp only [i]; omega
      simp only [X, Y, paddedMSBBits, hiltm, ↓reduceIte, i, hsub] at heq
      exact hkne heq
    simp [hX_true, hxy]
  · have hplt : p.1 < m := by omega
    have hX_eq : X p = Nat.testBit x (m - 1 - p.1) := by simp [X, paddedMSBBits, hplt]
    have hY_eq : Y p = Nat.testBit y (m - 1 - p.1) := by simp [Y, paddedMSBBits, hplt]
    have hxy_ne : x ≠ y := by
      intro hxy; subst hxy
      exact hp_diff (by rw [hX_eq, hY_eq])
    constructor
    · intro hXt
      right
      refine ⟨p.1, hplt, ?_, ?_, ?_⟩
      · intro i hi
        have heq := hp_min ⟨i, by omega⟩ hi
        simpa [X, Y, paddedMSBBits, show i < m by omega] using heq
      · rwa [← hX_eq]
      · rw [← hY_eq]
        cases hYp : Y p
        · rfl
        · exact (hp_diff (by rw [hXt, hYp])).elim
    · rintro (hxy | ⟨q, hq, hpre, hqx, hqy⟩)
      · exact (hxy_ne hxy).elim
      · have hqp : q = p.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have heq := hp_min ⟨q, by omega⟩ hlt
            simp only [X, Y, paddedMSBBits, hq, ↓reduceIte] at heq
            rw [hqx, hqy] at heq
            cases heq
          · have heq := hpre p.1 hgt
            exact hp_diff (by rw [hX_eq, hY_eq, heq])
        rw [hX_eq, ← hqp, hqx]

/-- Inner product modulo 2 on the sub-range `[lo, mid)` of `Fin L`. -/
noncomputable def rangeIP {L : ℕ} (lo mid : ℕ) (v w : Fin L → Bool) : Bool :=
  decide (((Finset.univ : Finset (Fin L)).filter fun i =>
    lo ≤ i.1 ∧ i.1 < mid ∧ v i = true ∧ w i = true).card % 2 = 1)

lemma rangeIP_eq_of_agree {L : ℕ} {lo mid : ℕ} {X Y w : Fin L → Bool}
    (hagree : ∀ i : Fin L, lo ≤ i.1 → i.1 < mid → X i = Y i) :
    rangeIP lo mid X w = rangeIP lo mid Y w := by
  unfold rangeIP
  apply congrArg (fun n => decide (n % 2 = 1))
  apply congrArg Finset.card
  refine Finset.filter_congr fun i _ => ?_
  by_cases h : lo ≤ i.1 ∧ i.1 < mid
  · simp [h.1, h.2, hagree i h.1 h.2]
  · simp only [and_congr_right_iff]
    intro h1 h2
    exact (h ⟨h1, h2⟩).elim

lemma rangeIP_flip_at {L : ℕ} {lo mid : ℕ} (v w : Fin L → Bool) {i₀ : Fin L}
    (hlo : lo ≤ i₀.1) (hmid : i₀.1 < mid) (hv : v i₀ = true) :
    rangeIP lo mid v (Function.update w i₀ (!w i₀)) = !rangeIP lo mid v w := by
  let S := (Finset.univ : Finset (Fin L)).filter fun i =>
    lo ≤ i.1 ∧ i.1 < mid ∧ v i = true ∧ w i = true
  let S' := (Finset.univ : Finset (Fin L)).filter fun i =>
    lo ≤ i.1 ∧ i.1 < mid ∧ v i = true ∧ Function.update w i₀ (!w i₀) i = true
  have hcard : S'.card % 2 ≠ S.card % 2 := by
    cases hw : w i₀
    · have hnotin : i₀ ∉ S := by simp [S, hw]
      have hS' : S' = insert i₀ S := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [S', S, hlo, hmid, hv, hw]
        · simp [S', S, hi]
      rw [hS', Finset.card_insert_of_notMem hnotin]
      omega
    · have hin : i₀ ∈ S := by simp [S, hlo, hmid, hv, hw]
      have hS' : S' = S.erase i₀ := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [S', S, hw]
        · simp [S', S, hi]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i₀, hin⟩
      rw [hS', Finset.card_erase_of_mem hin]
      omega
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  have h1 : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
  have h2 : S'.card % 2 = 0 ∨ S'.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S'.card
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

lemma rangeIP_unchanged_at {L : ℕ} {lo mid : ℕ} (v w : Fin L → Bool) {i₀ : Fin L}
    (hv : v i₀ = false) :
    rangeIP lo mid v (Function.update w i₀ (!w i₀)) = rangeIP lo mid v w := by
  unfold rangeIP
  apply congrArg (fun n => decide (n % 2 = 1))
  apply congrArg Finset.card
  refine Finset.filter_congr fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi; simp [hv]
  · simp [Function.update_of_ne hi]

/-- If `X` and `Y` differ at some index `i₀ ∈ [lo, mid)`, then exactly half of all
    hash vectors `w : Fin L → Bool` cause a collision `rangeIP lo mid X w = rangeIP lo mid Y w`. -/
lemma card_rangeIP_eq_half {L : ℕ} {lo mid : ℕ} {X Y : Fin L → Bool} {i₀ : Fin L}
    (hlo : lo ≤ i₀.1) (hmid : i₀.1 < mid) (hdiff : X i₀ ≠ Y i₀) :
    2 * (Finset.univ.filter fun w : Fin L → Bool =>
      rangeIP lo mid X w = rangeIP lo mid Y w).card = Fintype.card (Fin L → Bool) := by
  let S := Finset.univ.filter fun w : Fin L → Bool => rangeIP lo mid X w = rangeIP lo mid Y w
  let Sc := Finset.univ.filter fun w : Fin L → Bool => rangeIP lo mid X w ≠ rangeIP lo mid Y w
  let flip : (Fin L → Bool) → (Fin L → Bool) := fun w => Function.update w i₀ (!w i₀)
  have hflip_inv : ∀ w, flip (flip w) = w := by
    intro w; funext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, Function.update_of_ne hi]
  have hflip_ne : ∀ w, rangeIP lo mid X (flip w) = rangeIP lo mid Y (flip w) ↔
      rangeIP lo mid X w ≠ rangeIP lo mid Y w := by
    intro w
    cases hX : X i₀ <;> cases hY : Y i₀
    · exact (hdiff (by rw [hX, hY])).elim
    · rw [rangeIP_unchanged_at X w hX, rangeIP_flip_at Y w hlo hmid hY]
      cases rangeIP lo mid X w <;> cases rangeIP lo mid Y w <;> simp
    · rw [rangeIP_flip_at X w hlo hmid hX, rangeIP_unchanged_at Y w hY]
      cases rangeIP lo mid X w <;> cases rangeIP lo mid Y w <;> simp
    · exact (hdiff (by rw [hX, hY])).elim
  have hcard_eq : S.card = Sc.card := by
    refine Finset.card_bij (fun w _ => flip w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hEq
      exact ((hflip_ne w).mp hEq) hw.2
    · intro w₁ _ w₂ _ hEq
      have := congrArg flip hEq
      rwa [hflip_inv, hflip_inv] at this
    · intro w hw
      refine ⟨flip w, ?_, hflip_inv w⟩
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, (hflip_ne w).mpr hw.2⟩
  have hsum : S.card + Sc.card = Fintype.card (Fin L → Bool) := by
    have hdisj : Disjoint S Sc :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S ∪ Sc = Finset.univ := by
      ext w
      simp only [S, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change 2 * S.card = Fintype.card (Fin L → Bool)
  omega

/-- `k`-round randomized binary search protocol on length-`L` bit-vectors `X, Y`,
    using `r` public-coin hash bits per round and `1` final bit from Alice. -/
noncomputable def gtProtocol {U V : Type*} (L r : ℕ)
    (X : U → Fin L → Bool) (Y : V → Fin L → Bool) :
    ∀ (k : ℕ), ℕ → (Fin k → Fin r → Fin L → Bool) →
      DetProtocol U V (k * (r + 1) + 1)
  | 0, lo, _ =>
    castProtocol (by simp)
      (DetProtocol.alice (fun u => if h : lo < L then X u ⟨lo, h⟩ else false)
        (DetProtocol.leaf false) (DetProtocol.leaf true))
  | k + 1, lo, ω =>
    let mid := lo + 2 ^ k
    let hA : U → Fin r → Bool := fun u j => rangeIP lo mid (X u) (ω 0 j)
    let hB : V → Fin r → Bool := fun v j => rangeIP lo mid (Y v) (ω 0 j)
    castProtocol (by ring)
      (gtRound r hA hB fun eqFlag =>
        gtProtocol L r X Y k (if eqFlag then mid else lo) (fun t => ω t.succ))

/-- Deterministic correctness of `gtProtocol`: if `p` is the first differing index in an aligned
    interval `[lo, lo + 2^k)` (`2^k ∣ lo`) and no round suffers an all-`r` hash collision when `p`
    falls in the left half, then `gtProtocol` outputs `X u p`. -/
lemma gtProtocol_eval_of_good {U V : Type*} (L r : ℕ)
    (X : U → Fin L → Bool) (Y : V → Fin L → Bool) (u : U) (v : V) (p : Fin L)
    (hpre : ∀ i : Fin L, i.1 < p.1 → X u i = Y v i) :
    ∀ (k : ℕ) (lo : ℕ) (ω : Fin k → Fin r → Fin L → Bool),
      2 ^ k ∣ lo → lo ≤ p.1 → p.1 < lo + 2 ^ k →
      (∀ t : Fin k,
        let rem := k - 1 - t.1
        let lo_t := (p.1 / 2 ^ (rem + 1)) * 2 ^ (rem + 1)
        let mid_t := lo_t + 2 ^ rem
        p.1 < mid_t →
        ∃ j : Fin r, rangeIP lo_t mid_t (X u) (ω t j) ≠ rangeIP lo_t mid_t (Y v) (ω t j)) →
      (gtProtocol L r X Y k lo ω).eval u v = X u p
  | 0, lo, ω, _, hlo, hhi, _ => by
    have hEq : lo = p.1 := by omega
    simp only [gtProtocol, eval_castProtocol, DetProtocol.eval, hEq, p.2, ↓reduceDIte, Fin.eta]
    by_cases h : X u p = true <;> simp [h]
  | k + 1, lo, ω, hdvd, hlo, hhi, hgood => by
    simp only [gtProtocol, eval_castProtocol, gtRound_eval]
    set mid := lo + 2 ^ k
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hdvd_k : 2 ^ k ∣ lo := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hdvd
    have hlo_eq : (p.1 / 2 ^ (k + 1)) * 2 ^ (k + 1) = lo := by
      rcases hdvd with ⟨q, hq⟩
      have hdiv : p.1 / 2 ^ (k + 1) = q := by
        apply Nat.div_eq_of_lt_le
        · rw [mul_comm]; omega
        · rw [add_mul, one_mul, mul_comm q]; omega
      rw [hdiv, mul_comm, ← hq]
    have hgood_tail : ∀ t : Fin k,
        let rem := k - 1 - t.1
        let lo_t := (p.1 / 2 ^ (rem + 1)) * 2 ^ (rem + 1)
        let mid_t := lo_t + 2 ^ rem
        p.1 < mid_t →
        ∃ j : Fin r, rangeIP lo_t mid_t (X u) (ω t.succ j) ≠ rangeIP lo_t mid_t (Y v) (ω t.succ j) := by
      intro t
      have h := hgood t.succ
      have hrem : k + 1 - 1 - t.succ.1 = k - 1 - t.1 := by
        simp only [Fin.val_succ]; omega
      simpa only [hrem] using h
    by_cases hleft : p.1 < mid
    · have hgood0 := hgood 0
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, hlo_eq] at hgood0
      rcases hgood0 hleft with ⟨j₀, hj₀⟩
      have hne : (fun j : Fin r => rangeIP lo mid (Y v) (ω 0 j)) ≠
          (fun j : Fin r => rangeIP lo mid (X u) (ω 0 j)) := by
        intro hEq
        exact hj₀ (congrFun hEq j₀).symm
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact gtProtocol_eval_of_good L r X Y u v p hpre k lo (fun t => ω t.succ)
        hdvd_k hlo hleft hgood_tail
    · have hagree : ∀ i : Fin L, lo ≤ i.1 → i.1 < mid → X u i = Y v i := by
        intro i _ himid
        exact hpre i (by omega)
      have heq : (fun j : Fin r => rangeIP lo mid (Y v) (ω 0 j)) =
          (fun j : Fin r => rangeIP lo mid (X u) (ω 0 j)) := by
        funext j
        exact (rangeIP_eq_of_agree hagree).symm
      simp only [decide_eq_true heq, ↓reduceIte]
      have hdvd_mid : 2 ^ k ∣ mid := dvd_add hdvd_k dvd_rfl
      exact gtProtocol_eval_of_good L r X Y u v p hpre k mid (fun t => ω t.succ)
        hdvd_mid (by omega) (by omega) hgood_tail

/-- Public-coin error bound for the `R`-round Greater-Than protocol on `m`-bit integers. -/
lemma gtProtocol_error_le {U V : Type*} (m R r : ℕ) (hL : m + 1 ≤ 2 ^ R)
    (x : U → ℕ) (y : V → ℕ) (hx : ∀ u, x u < 2 ^ m) (hy : ∀ v, y v < 2 ^ m)
    (u : U) (v : V) :
    let L := 2 ^ R
    let X : U → Fin L → Bool := fun u => paddedMSBBits m L true (x u)
    let Y : V → Fin L → Bool := fun v => paddedMSBBits m L false (y v)
    let Ω := Fin R → Fin r → Fin L → Bool
    (((Finset.univ.filter fun ω : Ω =>
        (gtProtocol L r X Y R 0 ω).eval u v ≠ decide (y v ≤ x u)).card : ℝ) /
      (Fintype.card Ω : ℝ)) ≤ (R : ℝ) / (2 : ℝ) ^ r := by
  intro L X Y Ω
  rcases paddedMSBBits_first_diff hL (x u) (y v) (hx u) (hy v) with ⟨p, hpre, hdiff, hout⟩
  let rem : Fin R → ℕ := fun t => R - 1 - t.1
  let lo_t : Fin R → ℕ := fun t => (p.1 / 2 ^ (rem t + 1)) * 2 ^ (rem t + 1)
  let mid_t : Fin R → ℕ := fun t => lo_t t + 2 ^ (rem t)
  let badSlice : Fin R → Finset (Fin r → Fin L → Bool) := fun t =>
    if p.1 < mid_t t then
      Fintype.piFinset fun _ : Fin r =>
        Finset.univ.filter fun w : Fin L → Bool =>
          rangeIP (lo_t t) (mid_t t) (X u) w = rangeIP (lo_t t) (mid_t t) (Y v) w
    else ∅
  let badSet : Fin R → Finset Ω := fun t =>
    Fintype.piFinset fun s : Fin R => if s = t then badSlice t else Finset.univ
  have hsub : (Finset.univ.filter fun ω : Ω =>
      (gtProtocol L r X Y R 0 ω).eval u v ≠ decide (y v ≤ x u)) ⊆
      Finset.univ.biUnion badSet := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have hgood : ∀ t : Fin R,
        p.1 < mid_t t →
        ∃ j : Fin r, rangeIP (lo_t t) (mid_t t) (X u) (ω t j) ≠
          rangeIP (lo_t t) (mid_t t) (Y v) (ω t j) := by
      intro t hlt
      have hnt := hnot t (Finset.mem_univ t)
      by_contra hall
      push Not at hall
      apply hnt
      dsimp only [badSet]
      rw [Fintype.mem_piFinset]
      intro s
      by_cases hs : s = t
      · subst hs
        simp only [↓reduceIte, badSlice, hlt, Fintype.mem_piFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact hall
      · simp [hs]
    have heval := gtProtocol_eval_of_good L r X Y u v p hpre R 0 ω (dvd_zero _) (Nat.zero_le _)
      (by simp [L]) hgood
    exact hω.2 (heval.trans hout)
  have hbad_card : ∀ t : Fin R, (badSet t).card * 2 ^ r ≤ Fintype.card Ω := by
    intro t
    by_cases hlt : p.1 < mid_t t
    · have hlo_le : lo_t t ≤ p.1 := Nat.div_mul_le_self p.1 _
      have hhalf : 2 * (Finset.univ.filter fun w : Fin L → Bool =>
          rangeIP (lo_t t) (mid_t t) (X u) w = rangeIP (lo_t t) (mid_t t) (Y v) w).card =
          Fintype.card (Fin L → Bool) :=
        card_rangeIP_eq_half hlo_le hlt hdiff
      have hslice_card : (badSlice t).card * 2 ^ r = Fintype.card (Fin r → Fin L → Bool) := by
        dsimp only [badSlice]
        simp only [hlt, ↓reduceIte]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← mul_pow, mul_comm, hhalf]
        symm
        rw [Fintype.card_fun, Fintype.card_fin]
      have hset_card : (badSet t).card * 2 ^ r = Fintype.card Ω := by
        dsimp only [badSet]
        rw [Fintype.card_piFinset]
        have hprod : ∏ s : Fin R, (if s = t then badSlice t else Finset.univ).card =
            (badSlice t).card * ∏ s ∈ Finset.univ.erase t, Fintype.card (Fin r → Fin L → Bool) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun s hs => ?_
          have hne : s ≠ t := (Finset.mem_erase.mp hs).1
          simp [hne]
        rw [hprod, mul_right_comm, hslice_card]
        have htot : Fintype.card (Fin r → Fin L → Bool) *
            ∏ s ∈ Finset.univ.erase t, Fintype.card (Fin r → Fin L → Bool) =
            ∏ _s : Fin R, Fintype.card (Fin r → Fin L → Bool) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun _ => Fintype.card (Fin r → Fin L → Bool))
            (Finset.mem_univ t)]
        rw [htot, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        change Fintype.card (Fin r → Fin L → Bool) ^ R = Fintype.card (Fin R → Fin r → Fin L → Bool)
        symm
        rw [Fintype.card_fun, Fintype.card_fin]
      exact le_of_eq hset_card
    · have hempty : badSlice t = ∅ := by simp [badSlice, hlt]
      have hzero : (badSet t).card = 0 := by
        rw [Finset.card_eq_zero]
        ext ω
        dsimp only [badSet]
        rw [Fintype.mem_piFinset]
        simp only [Finset.notMem_empty, iff_false]
        intro h
        have ht := h t
        simp [hempty] at ht
      simp [hzero]
  have hcard_le : (Finset.univ.filter fun ω : Ω =>
      (gtProtocol L r X Y R 0 ω).eval u v ≠ decide (y v ≤ x u)).card * 2 ^ r ≤
      R * Fintype.card Ω := by
    calc (Finset.univ.filter fun ω : Ω =>
            (gtProtocol L r X Y R 0 ω).eval u v ≠ decide (y v ≤ x u)).card * 2 ^ r
        ≤ (Finset.univ.biUnion badSet).card * 2 ^ r :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ t : Fin R, (badSet t).card) * 2 ^ r :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ t : Fin R, (badSet t).card * 2 ^ r := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : Fin R, Fintype.card Ω := Finset.sum_le_sum fun t _ => hbad_card t
      _ = R * Fintype.card Ω := by simp
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [div_le_div_iff₀ hΩpos h2pos]
  exact_mod_cast hcard_le

/-- **Lemma 3.2(1) (Real halfspace reduction to Greater-Than and public-coin protocol):**
    For every `K ≥ 1`, every unbounded-real-weight halfspace `G(u, v) = 1[a^⊤ u + b^⊤ v ≥ θ]`,
    and every `δ' ∈ (0, 1)`, there is a public-coin two-party protocol exchanging at most
    `B_GT(K + 1, δ')` bits with error `≤ δ'` on every input `(u, v) ∈ {0, 1}^K × {0, 1}^K`. -/
theorem lem_3_2_1_ltf_gt_protocol_proved (K : ℕ) (hK : 1 ≤ K)
    (G : (Fin K → Bool) → (Fin K → Bool) → Bool) (hG : IsSingleBlockHalfspace G)
    (δ' : ℝ) (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    HasPublicCoinProtocol G (bGT (K + 1) δ') δ' := by
  let _ := hδ1
  rcases hG with ⟨a, b, θ, hGeq⟩
  let α : (Fin K → Bool) → ℝ := fun u => ∑ j : Fin K, a j * (if u j then 1 else 0)
  let β : (Fin K → Bool) → ℝ := fun v => ∑ j : Fin K, b j * (if v j then 1 else 0)
  let S : Finset ℝ := Finset.univ.image α
  let M : ℕ := S.card
  let e : Fin M ≃o S := S.orderIsoOfFin rfl
  have hM_le : M ≤ 2 ^ K := by
    calc M = (Finset.univ.image α).card := rfl
      _ ≤ (Finset.univ : Finset (Fin K → Bool)).card := Finset.card_image_le
      _ = 2 ^ K := by simp
  let x : (Fin K → Bool) → ℕ := fun u =>
    (e.symm ⟨α u, Finset.mem_image_of_mem α (Finset.mem_univ u)⟩).1
  let valid : (Fin K → Bool) → Finset (Fin M) := fun v =>
    Finset.univ.filter fun i : Fin M => θ ≤ (e i : ℝ) + β v
  let y : (Fin K → Bool) → ℕ := fun v =>
    if h : (valid v).Nonempty then ((valid v).min' h).1 else M
  have hx_lt : ∀ u, x u < 2 ^ (K + 1) := by
    intro u
    have h1 : x u < M := (e.symm ⟨α u, Finset.mem_image_of_mem α (Finset.mem_univ u)⟩).2
    have h2 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K)
    omega
  have hy_lt : ∀ v, y v < 2 ^ (K + 1) := by
    intro v
    have hleM : y v ≤ M := by
      unfold y
      split_ifs with h
      · exact le_of_lt ((valid v).min' h).2
      · exact le_rfl
    have h2 : 2 ^ K < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K)
    omega
  have hG_iff : ∀ u v, G u v = decide (y v ≤ x u) := by
    intro u v
    rw [hGeq u v]
    change decide (θ ≤ α u + β v) = decide (y v ≤ x u)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    let iu : Fin M := e.symm ⟨α u, Finset.mem_image_of_mem α (Finset.mem_univ u)⟩
    have hiu_val : (e iu : ℝ) = α u := congrArg Subtype.val (e.apply_symm_apply _)
    constructor
    · intro hθ
      have hmem : iu ∈ valid v := by
        simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, hiu_val]
        exact hθ
      have hne : (valid v).Nonempty := ⟨iu, hmem⟩
      simp only [y, hne, ↓reduceDIte]
      exact Finset.min'_le (valid v) iu hmem
    · intro hle
      by_cases hne : (valid v).Nonempty
      · simp only [y, hne, ↓reduceDIte] at hle
        set imin := (valid v).min' hne
        have hmin_mem : imin ∈ valid v := Finset.min'_mem (valid v) hne
        have hmin_θ : θ ≤ (e imin : ℝ) + β v := (Finset.mem_filter.mp hmin_mem).2
        have hmono : (e imin : ℝ) ≤ (e iu : ℝ) := e.monotone hle
        rw [hiu_val] at hmono
        linarith
      · simp only [y, hne, ↓reduceDIte] at hle
        have hlt : x u < M := iu.2
        omega
  let R : ℕ := Nat.clog 2 (K + 2)
  let r : ℕ := Nat.ceil (Real.logb 2 ((R : ℝ) / δ'))
  let L : ℕ := 2 ^ R
  have hL : (K + 1) + 1 ≤ L := Nat.le_pow_clog (by norm_num : 1 < 2) (K + 2)
  let X : (Fin K → Bool) → Fin L → Bool := fun u => paddedMSBBits (K + 1) L true (x u)
  let Y : (Fin K → Bool) → Fin L → Bool := fun v => paddedMSBBits (K + 1) L false (y v)
  let Ω := Fin R → Fin r → Fin L → Bool
  refine ⟨Ω, inferInstance, inferInstance, R * (r + 1) + 1, le_rfl,
    fun ω => gtProtocol L r X Y R 0 ω, ?_⟩
  intro u v
  have herr := gtProtocol_error_le (K + 1) R r hL x y hx_lt hy_lt u v
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have hR1 : 1 ≤ R := by
      have hpow : 1 < 2 ^ R := by omega
      by_contra h0
      have hR0 : R = 0 := by omega
      simp [hR0] at hpow
    exact_mod_cast (by omega : 0 < R)
  have hratio_pos : 0 < (R : ℝ) / δ' := div_pos hRpos hδ0
  have hceil : Real.logb 2 ((R : ℝ) / δ') ≤ (r : ℝ) := Nat.le_ceil _
  have hpow_ge : (R : ℝ) / δ' ≤ (2 : ℝ) ^ r := by
    have h1 : (R : ℝ) / δ' = (2 : ℝ) ^ (Real.logb 2 ((R : ℝ) / δ')) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hratio_pos).symm
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have hbound : (R : ℝ) / (2 : ℝ) ^ r ≤ δ' := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ0] at hpow_ge
    linarith
  have hEq : (Finset.univ.filter fun ω : Ω =>
      (gtProtocol L r X Y R 0 ω).eval u v ≠ G u v) =
      (Finset.univ.filter fun ω : Ω =>
      (gtProtocol L r X Y R 0 ω).eval u v ≠ decide (y v ≤ x u)) := by
    refine Finset.filter_congr fun ω _ => ?_
    rw [hG_iff u v]
  rw [hEq]
  exact herr.trans hbound

/-! ### 3. Inner-Product Character Orthogonality and Lindsey's Lemma -/

/-- `IP_K` is linear in the second argument over `𝔽_2`, so `bitSign ∘ ip` is multiplicative. -/
lemma bitSign_ip_mul {K : ℕ} (u v₁ v₂ : Fin K → Bool) :
    bitSign (ip u v₁) * bitSign (ip u v₂) = bitSign (ip u (fun j => xor (v₁ j) (v₂ j))) := by
  let S₁ := (Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ v₁ j = true
  let S₂ := (Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ v₂ j = true
  let S₁₂ := (Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ xor (v₁ j) (v₂ j) = true
  have hsymm : S₁₂ = symmDiff S₁ S₂ := by
    ext j
    simp only [S₁₂, S₁, S₂, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u j <;> cases v₁ j <;> cases v₂ j <;> simp
  have hcard : S₁.card + S₂.card = S₁₂.card + 2 * (S₁ ∩ S₂).card := by
    rw [hsymm]
    have h1 : (S₁ \ S₂).card + (S₁ ∩ S₂).card = S₁.card := Finset.card_sdiff_add_card_inter S₁ S₂
    have h2 : (S₂ \ S₁).card + (S₂ ∩ S₁).card = S₂.card := Finset.card_sdiff_add_card_inter S₂ S₁
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hsd : (symmDiff S₁ S₂).card = (S₁ \ S₂).card + (S₂ \ S₁).card := by
      rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj]
    rw [Finset.inter_comm] at h2
    omega
  have hmod : (S₁.card + S₂.card) % 2 = S₁₂.card % 2 := by omega
  change bitSign (decide (S₁.card % 2 = 1)) * bitSign (decide (S₂.card % 2 = 1)) =
    bitSign (decide (S₁₂.card % 2 = 1))
  have hm1 : S₁.card % 2 = 0 ∨ S₁.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S₁.card
  have hm2 : S₂.card % 2 = 0 ∨ S₂.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S₂.card
  rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2 <;>
    simp [bitSign, hm1, hm2, ← hmod, Nat.add_mod]

lemma ip_flip_at {K : ℕ} (u w : Fin K → Bool) {j₀ : Fin K} (hw : w j₀ = true) :
    ip (Function.update u j₀ (!u j₀)) w = !ip u w := by
  let S := (Finset.univ : Finset (Fin K)).filter fun j => u j = true ∧ w j = true
  let S' := (Finset.univ : Finset (Fin K)).filter fun j =>
    Function.update u j₀ (!u j₀) j = true ∧ w j = true
  have hcard : S'.card % 2 ≠ S.card % 2 := by
    cases hu : u j₀
    · have hnotin : j₀ ∉ S := by simp [S, hu]
      have hS' : S' = insert j₀ S := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [S', S, hw, hu]
        · simp [S', S, hj]
      rw [hS', Finset.card_insert_of_notMem hnotin]
      omega
    · have hin : j₀ ∈ S := by simp [S, hw, hu]
      have hS' : S' = S.erase j₀ := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [S', S, hu]
        · simp [S', S, hj]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j₀, hin⟩
      rw [hS', Finset.card_erase_of_mem hin]
      omega
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  have h1 : S.card % 2 = 0 ∨ S.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S.card
  have h2 : S'.card % 2 = 0 ∨ S'.card % 2 = 1 := Nat.mod_two_eq_zero_or_one S'.card
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

/-- Character orthogonality for `IP_K`: `∑_u (-1)^{IP_K(u, w)} = 2^K` if `w = 0`, else `0`. -/
lemma sum_bitSign_ip_eq {K : ℕ} (w : Fin K → Bool) :
    ∑ u : Fin K → Bool, bitSign (ip u w) = if w = (fun _ => false) then (2 : ℝ) ^ K else 0 := by
  by_cases hw : w = (fun _ => false)
  · subst hw
    simp only [↓reduceIte]
    have hip0 : ∀ u : Fin K → Bool, ip u (fun _ => false) = false := by
      intro u; simp [ip]
    simp [hip0, bitSign]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ j₀ : Fin K, w j₀ = true := by
      by_contra hall
      push Not at hall
      apply hw
      funext j
      cases h : w j
      · rfl
      · exact (hall j h).elim
    rcases hex with ⟨j₀, hj₀⟩
    let flip : (Fin K → Bool) ≃ (Fin K → Bool) :=
      { toFun := fun u => Function.update u j₀ (!u j₀)
        invFun := fun u => Function.update u j₀ (!u j₀)
        left_inv := fun u => by
          funext j; by_cases hj : j = j₀
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        right_inv := fun u => by
          funext j; by_cases hj : j = j₀
          · subst hj; simp
          · simp [Function.update_of_ne hj] }
    have hneg : ∑ u : Fin K → Bool, bitSign (ip u w) =
        -(∑ u : Fin K → Bool, bitSign (ip u w)) := by
      calc ∑ u : Fin K → Bool, bitSign (ip u w)
          = ∑ u : Fin K → Bool, bitSign (ip (flip u) w) :=
            (Equiv.sum_comp flip (fun u => bitSign (ip u w))).symm
        _ = ∑ u : Fin K → Bool, -bitSign (ip u w) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            change bitSign (ip (Function.update u j₀ (!u j₀)) w) = -bitSign (ip u w)
            rw [ip_flip_at u w hj₀]
            cases ip u w <;> simp [bitSign]
        _ = -(∑ u : Fin K → Bool, bitSign (ip u w)) :=
            Finset.sum_neg_distrib (f := fun u => bitSign (ip u w))
    linarith

/-- Exact bias of `IP_K`: `E_{u,v}[(-1)^{IP_K(u, v)}] = 2^{-K}`. -/
lemma unifExpIP_bitSign_ip (K : ℕ) :
    unifExpIP (fun (u v : Fin K → Bool) => bitSign (ip u v)) = (2 : ℝ) ^ (-(K : ℝ)) := by
  unfold unifExpIP
  have hsum : ∑ u : Fin K → Bool, ∑ v : Fin K → Bool, bitSign (ip u v) = (2 : ℝ) ^ K := by
    rw [Finset.sum_comm]
    simp_rw [sum_bitSign_ip_eq]
    simp
  rw [hsum]
  have hcard : (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) = (2 : ℝ) ^ (2 * K) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
  rw [show (2 : ℝ) ^ (2 * K) = (2 : ℝ) ^ K * (2 : ℝ) ^ K by ring]
  field_simp [h2K]

/-- Surjectivity of `IP_K` onto `Bool` for every `K ≥ 1`. -/
lemma ip_surjective {K : ℕ} (hK : 1 ≤ K) :
    ∀ b : Bool, ∃ z : (Fin K → Bool) × (Fin K → Bool), ip z.1 z.2 = b := by
  intro b
  cases b
  · refine ⟨(fun _ => false, fun _ => false), ?_⟩
    simp [ip]
  · let e₀ : Fin K → Bool := fun j => decide (j = ⟨0, hK⟩)
    refine ⟨(e₀, e₀), ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin K => e₀ j = true ∧ e₀ j = true) =
        {⟨0, hK⟩} := by
      ext j
      simp [e₀]
    unfold ip
    rw [hfilt]
    simp

/-- Lindsey's Lemma for `IP_K`: every combinatorial rectangle `A × B ⊆ {0, 1}^K × {0, 1}^K`
    satisfies `|∑_{u ∈ A} ∑_{v ∈ B} (-1)^{IP_K(u, v)}| ≤ 2^{3K/2}`. -/
lemma lindsey_ip_rect {K : ℕ} (A B : Finset (Fin K → Bool)) :
    |∑ u ∈ A, ∑ v ∈ B, bitSign (ip u v)| ≤ (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := by
  set S : ℝ := ∑ u ∈ A, ∑ v ∈ B, bitSign (ip u v)
  have hcs : S ^ 2 ≤ (A.card : ℝ) * ∑ u ∈ A, (∑ v ∈ B, bitSign (ip u v)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun u => ∑ v ∈ B, bitSign (ip u v))
    simpa [S] using h
  have hsum_univ : ∑ u ∈ A, (∑ v ∈ B, bitSign (ip u v)) ^ 2 ≤
      ∑ u : Fin K → Bool, (∑ v ∈ B, bitSign (ip u v)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg _
  have horth : ∑ u : Fin K → Bool, (∑ v ∈ B, bitSign (ip u v)) ^ 2 =
      (B.card : ℝ) * (2 : ℝ) ^ K := by
    calc ∑ u : Fin K → Bool, (∑ v ∈ B, bitSign (ip u v)) ^ 2
        = ∑ u : Fin K → Bool, ∑ v₁ ∈ B, ∑ v₂ ∈ B, bitSign (ip u v₁) * bitSign (ip u v₂) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ v₁ ∈ B, ∑ v₂ ∈ B, ∑ u : Fin K → Bool, bitSign (ip u v₁) * bitSign (ip u v₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
      _ = ∑ v₁ ∈ B, ∑ v₂ ∈ B, (if v₁ = v₂ then (2 : ℝ) ^ K else 0) := by
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
            simp_rw [bitSign_ip_mul, sum_bitSign_ip_eq]
            have hxor : (fun j : Fin K => xor (v₁ j) (v₂ j)) = (fun _ => false) ↔ v₁ = v₂ := by
              constructor
              · intro h; funext j
                have hj := congrFun h j
                cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp_all
              · intro h; subst h; funext j; cases v₁ j <;> rfl
            simp [hxor]
      _ = ∑ v₁ ∈ B, (2 : ℝ) ^ K := by
            refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
            simp [hv₁]
      _ = (B.card : ℝ) * (2 : ℝ) ^ K := by simp
  have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ K := by
    have h : A.card ≤ Fintype.card (Fin K → Bool) := Finset.card_le_univ A
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ K := by
    have h : B.card ≤ Fintype.card (Fin K → Bool) := Finset.card_le_univ B
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  have hsq : S ^ 2 ≤ ((2 : ℝ) ^ ((3 * (K : ℝ)) / 2)) ^ 2 := by
    have h3K : ((2 : ℝ) ^ ((3 * (K : ℝ)) / 2)) ^ 2 = (2 : ℝ) ^ K * ((2 : ℝ) ^ K * (2 : ℝ) ^ K) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 * (K : ℝ)) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      have hexp : (3 * (K : ℝ)) / 2 * (2 : ℕ) = ((3 * K : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      ring
    rw [h3K]
    calc S ^ 2 ≤ (A.card : ℝ) * ∑ u ∈ A, (∑ v ∈ B, bitSign (ip u v)) ^ 2 := hcs
      _ ≤ (A.card : ℝ) * ∑ u : Fin K → Bool, (∑ v ∈ B, bitSign (ip u v)) ^ 2 := by gcongr
      _ = (A.card : ℝ) * ((B.card : ℝ) * (2 : ℝ) ^ K) := by rw [horth]
      _ ≤ (2 : ℝ) ^ K * ((2 : ℝ) ^ K * (2 : ℝ) ^ K) := by gcongr
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := by positivity
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg S) hpos).mp hsq

/-- Rectangle-partition discrepancy bound: if `τ : U × V → T` partitions `{0, 1}^K × {0, 1}^K`
    into `|T|` combinatorial rectangles and `E'` is Bob-determined given `τ`, then
    `|E_{u,v}[E'(u, v) (-1)^{IP_K(u, v)}]| ≤ |T| · 2^{-K/2}`. -/
lemma unifExpIP_of_rectPartition {K : ℕ} {T : Type*} [Fintype T]
    (τ : (Fin K → Bool) → (Fin K → Bool) → T) (hτ : IsRectPartition τ)
    (E' : (Fin K → Bool) → (Fin K → Bool) → Bool)
    (hBob : ∀ u₁ u₂ v, τ u₁ v = τ u₂ v → E' u₁ v = E' u₂ v) :
    |unifExpIP (fun u v => (if E' u v then (1 : ℝ) else 0) * bitSign (ip u v))| ≤
      (Fintype.card T : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / 2) := by
  have hsplit : ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
        (if E' u v then (1 : ℝ) else 0) * bitSign (ip u v) =
      ∑ t : T, ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
        if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0 := by
    calc ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
          (if E' u v then (1 : ℝ) else 0) * bitSign (ip u v)
        = ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
            ∑ t : T, if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single (τ u v)]
              · cases E' u v <;> simp
              · intro t _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      _ = ∑ u : Fin K → Bool, ∑ t : T, ∑ v : Fin K → Bool,
            if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ t : T, ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
            if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0 := Finset.sum_comm
  have hterm : ∀ t : T,
      |∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
        if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0| ≤
      (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := by
    intro t
    rcases hτ t with ⟨A, B, hAB⟩
    let Af : Finset (Fin K → Bool) := Finset.univ.filter fun u => u ∈ A
    let Bf : Finset (Fin K → Bool) := Finset.univ.filter fun v => v ∈ B ∧ ∃ u ∈ A, E' u v = true
    have heq : (∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
          if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0) =
        ∑ u ∈ Af, ∑ v ∈ Bf, bitSign (ip u v) := by
      simp only [Af, Bf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ A
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hiff : (τ u v = t ∧ E' u v = true) ↔ (v ∈ B ∧ ∃ u' ∈ A, E' u' v = true) := by
          constructor
          · rintro ⟨hτuv, hEuv⟩
            exact ⟨((hAB u v).mp hτuv).2, ⟨u, hu, hEuv⟩⟩
          · rintro ⟨hvB, ⟨u', hu'A, hEu'v⟩⟩
            have hτ1 : τ u v = t := (hAB u v).mpr ⟨hu, hvB⟩
            have hτ2 : τ u' v = t := (hAB u' v).mpr ⟨hu'A, hvB⟩
            exact ⟨hτ1, (hBob u u' v (hτ1.trans hτ2.symm)).trans hEu'v⟩
        simp [hiff]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : τ u v ≠ t := fun h => hu ((hAB u v).mp h).1
        simp [hne]
    rw [heq]
    exact lindsey_ip_rect Af Bf
  unfold unifExpIP
  rw [hsplit, abs_mul]
  have hcard : (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) = (2 : ℝ) ^ (2 * K) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * K))⁻¹)]
  have htri : |∑ t : T, ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
        if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0| ≤
      (Fintype.card T : ℝ) * (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := by
    calc |∑ t : T, ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
            if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0|
        ≤ ∑ t : T, |∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
            if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : T, (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := Finset.sum_le_sum fun t _ => hterm t
      _ = (Fintype.card T : ℝ) * (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) := by simp
  have hexp : ((2 : ℝ) ^ (2 * K))⁻¹ * (2 : ℝ) ^ ((3 * (K : ℝ)) / 2) =
      (2 : ℝ) ^ (-(K : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * K), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  calc ((2 : ℝ) ^ (2 * K))⁻¹ * |∑ t : T, ∑ u : Fin K → Bool, ∑ v : Fin K → Bool,
          if τ u v = t ∧ E' u v = true then bitSign (ip u v) else 0|
      ≤ ((2 : ℝ) ^ (2 * K))⁻¹ * ((Fintype.card T : ℝ) * (2 : ℝ) ^ ((3 * (K : ℝ)) / 2)) := by
        gcongr
    _ = (Fintype.card T : ℝ) * (((2 : ℝ) ^ (2 * K))⁻¹ * (2 : ℝ) ^ ((3 * (K : ℝ)) / 2)) := by
        ring
    _ = (Fintype.card T : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / 2) := by rw [hexp]

/-! ### 4. Proof of Lemma 3.2(2) -/

/-- Alice's `Fin Q`-valued residue message for a single-block linear congruence mod `q ≤ Q`. -/
lemma modCongruence_alice_msg {K Q : ℕ}
    {g : (Fin K → Bool) → (Fin K → Bool) → Bool} (hg : IsSingleBlockModCongruence Q g) :
    ∃ m : (Fin K → Bool) → Fin Q,
      ∀ u₁ u₂ v, m u₁ = m u₂ → g u₁ v = g u₂ v := by
  rcases hg with ⟨q, hq1, hqQ, a, b, c, hgeq⟩
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun u => ⟨(∑ j : Fin K, a j * (if u j then 1 else 0)).val,
    lt_of_lt_of_le (ZMod.val_lt _) hqQ⟩, ?_⟩
  intro u₁ u₂ v hm
  have hval : (∑ j : Fin K, a j * (if u₁ j then 1 else 0)).val =
      (∑ j : Fin K, a j * (if u₂ j then 1 else 0)).val := congrArg Fin.val hm
  have hsum : (∑ j : Fin K, a j * (if u₁ j then 1 else 0)) =
      (∑ j : Fin K, a j * (if u₂ j then 1 else 0)) := ZMod.val_injective q hval
  rw [hgeq u₁ v, hgeq u₂ v, hsum]

/-- **Lemma 3.2(2) (Single-block discrepancy of `S_LTF` halfspaces and `S_lin` mod-`q` congruences):**
    For any `K ≥ 1`, `Q ≥ 2`, `ε₀ ∈ (0, 1)`, and any Boolean function `E` of `S_LTF` real
    halfspaces and `S_lin` linear congruences mod `q ≤ Q`, putting
    `B := B'_LTF + S_lin ⌈log_2 Q⌉`, we have
    `|E_{u,v}[E(u, v)(-1)^{IP_K(u, v)}]| ≤ (ε₀ / 2) 1[S_LTF ≥ 1] + 2^{B - K/2}`. -/
theorem lem_3_2_2_ltf_lin_discrepancy_proved (K Q : ℕ) (hK : 1 ≤ K) (hQ : 2 ≤ Q)
    (G_LTF G_lin : Finset ((Fin K → Bool) → (Fin K → Bool) → Bool))
    (hLTF : ∀ g ∈ G_LTF, IsSingleBlockHalfspace g)
    (hlin : ∀ g ∈ G_lin, IsSingleBlockModCongruence Q g)
    (E : (Fin K → Bool) → (Fin K → Bool) → Bool)
    (hE : ∀ u₁ v₁ u₂ v₂,
      (∀ g ∈ G_LTF, g u₁ v₁ = g u₂ v₂) →
      (∀ g ∈ G_lin, g u₁ v₁ = g u₂ v₂) →
      E u₁ v₁ = E u₂ v₂)
    (ε₀ : ℝ) (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) :
    let S_LTF := G_LTF.card
    let S_lin := G_lin.card
    let B'_LTF : ℕ := if S_LTF = 0 then 0 else S_LTF * bGT (K + 1) (ε₀ / (2 * (S_LTF : ℝ)))
    let B : ℕ := B'_LTF + S_lin * Nat.clog 2 Q
    |unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v))| ≤
      (if 1 ≤ S_LTF then ε₀ / 2 else 0) + (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
  intro S_LTF S_lin B'_LTF B
  let _ := hQ
  -- Enumerate `G_LTF` and `G_lin`
  let eLTF : Fin S_LTF ≃ G_LTF := G_LTF.equivFin.symm
  let eLin : Fin S_lin ≃ G_lin := G_lin.equivFin.symm
  let gLTF : Fin S_LTF → (Fin K → Bool) → (Fin K → Bool) → Bool := fun i => (eLTF i).1
  let gLin : Fin S_lin → (Fin K → Bool) → (Fin K → Bool) → Bool := fun j => (eLin j).1
  -- Extract Alice's residue messages for every modular congruence
  have hm_ex : ∀ j : Fin S_lin, ∃ m : (Fin K → Bool) → Fin Q,
      ∀ u₁ u₂ v, m u₁ = m u₂ → gLin j u₁ v = gLin j u₂ v := fun j =>
    modCongruence_alice_msg (hlin (gLin j) (eLin j).2)
  choose mLin hmLin using hm_ex
  -- Factor `E` through `(gLTF, gLin)`
  let Φ : (Fin S_LTF → Bool) → (Fin S_lin → Bool) → Bool := fun a b =>
    if h : ∃ u v, (fun i => gLTF i u v) = a ∧ (fun j => gLin j u v) = b then
      E h.choose h.choose_spec.choose
    else false
  have hE_eq : ∀ u v, E u v = Φ (fun i => gLTF i u v) (fun j => gLin j u v) := by
    intro u v
    have hex : ∃ u' v', (fun i => gLTF i u' v') = (fun i => gLTF i u v) ∧
        (fun j => gLin j u' v') = (fun j => gLin j u v) := ⟨u, v, rfl, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    have hspec := hex.choose_spec.choose_spec
    apply hE
    · intro g hg
      have hi := congrFun hspec.1 (eLTF.symm ⟨g, hg⟩)
      simpa [gLTF] using hi.symm
    · intro g hg
      have hj := congrFun hspec.2 (eLin.symm ⟨g, hg⟩)
      simpa [gLin] using hj.symm
  have hQ_le : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by norm_num : 1 < 2) Q
  by_cases hS0 : S_LTF = 0
  · -- Case `S_LTF = 0`: purely deterministic Alice-only congruence message
    have hB_eq : B = S_lin * Nat.clog 2 Q := by simp [B, B'_LTF, hS0]
    have h1not : ¬ (1 ≤ S_LTF) := by omega
    simp only [h1not, ↓reduceIte, zero_add]
    let τ : (Fin K → Bool) → (Fin K → Bool) → (Fin S_lin → Fin Q) :=
      fun u _ j => mLin j u
    have hτ : IsRectPartition τ := isRectPartition_aliceOnly (fun u j => mLin j u)
    have hBob : ∀ u₁ u₂ v, τ u₁ v = τ u₂ v → E u₁ v = E u₂ v := by
      intro u₁ u₂ v hEq
      rw [hE_eq u₁ v, hE_eq u₂ v]
      congr 1
      · funext i; exact (Nat.not_lt_zero i.1 (hS0 ▸ i.2)).elim
      · funext j; exact hmLin j u₁ u₂ v (congrFun hEq j)
    have hdisc := unifExpIP_of_rectPartition τ hτ E hBob
    have hcard_le : (Fintype.card (Fin S_lin → Fin Q) : ℝ) ≤ (2 : ℝ) ^ B := by
      have hnat : Fintype.card (Fin S_lin → Fin Q) ≤ 2 ^ B := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hB_eq, mul_comm, pow_mul]
        exact Nat.pow_le_pow_left hQ_le S_lin
      exact_mod_cast hnat
    calc |unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v))|
        ≤ (Fintype.card (Fin S_lin → Fin Q) : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / 2) := hdisc
      _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (-(K : ℝ) / 2) := by gcongr
      _ = (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) B, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  · -- Case `1 ≤ S_LTF`: run Lemma 3.2(1) on each halfspace with error `δ' = ε₀ / (2 S_LTF)`
    have hS1 : 1 ≤ S_LTF := Nat.one_le_iff_ne_zero.mpr hS0
    simp only [hS1, ↓reduceIte]
    have hSpos : (0 : ℝ) < (S_LTF : ℝ) := Nat.cast_pos.mpr hS1
    let δ' : ℝ := ε₀ / (2 * (S_LTF : ℝ))
    have h2Spos : (0 : ℝ) < 2 * (S_LTF : ℝ) := mul_pos (by norm_num) hSpos
    have hδ0 : 0 < δ' := div_pos hε0 h2Spos
    have hδ1 : δ' < 1 := by
      dsimp only [δ']
      rw [div_lt_one h2Spos]
      have hSge1 : (1 : ℝ) ≤ (S_LTF : ℝ) := by exact_mod_cast hS1
      linarith
    have hprot_ex : ∀ i : Fin S_LTF,
        HasPublicCoinProtocol (gLTF i) (bGT (K + 1) δ') δ' := fun i =>
      lem_3_2_1_ltf_gt_protocol_proved K hK (gLTF i) (hLTF (gLTF i) (eLTF i).2) δ' hδ0 hδ1
    -- Extract public-coin protocols for all `i : Fin S_LTF`
    choose Ωi hFinΩi hNeΩi di hdi Pi hPi using hprot_ex
    let _ : ∀ i : Fin S_LTF, Fintype (Ωi i) := hFinΩi
    let _ : ∀ i : Fin S_LTF, Nonempty (Ωi i) := hNeΩi
    let Ω := ∀ i : Fin S_LTF, Ωi i
    let Eω : Ω → (Fin K → Bool) → (Fin K → Bool) → Bool := fun ω u v =>
      Φ (fun i => (Pi i (ω i)).eval u v) (fun j => gLin j u v)
    have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    -- Step A: For each fixed `ω`, bound `|unifExpIP (Eω ω * sign)| ≤ 2^{B - K/2}`
    have hfiber_disc : ∀ ω : Ω,
        |unifExpIP (fun u v => (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))| ≤
          (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
      intro ω
      let Tω := (∀ i : Fin S_LTF, Fin (di i) → Bool) × (Fin S_lin → Fin Q)
      let τω : (Fin K → Bool) → (Fin K → Bool) → Tω := fun u v =>
        (fun i => protocolTranscript (Pi i (ω i)) u v, fun j => mLin j u)
      have hτω : IsRectPartition τω :=
        isRectPartition_prod
          (isRectPartition_pi (fun i => protocolTranscript (Pi i (ω i)))
            (fun i => protocolTranscript_isRectPartition (Pi i (ω i))))
          (isRectPartition_aliceOnly (fun u j => mLin j u))
      have hBob : ∀ u₁ u₂ v, τω u₁ v = τω u₂ v → Eω ω u₁ v = Eω ω u₂ v := by
        intro u₁ u₂ v hEq
        have h1 := Prod.mk.inj hEq
        unfold Eω
        congr 1
        · funext i
          rw [eval_eq_leafOut_transcript (Pi i (ω i)) u₁ v,
            eval_eq_leafOut_transcript (Pi i (ω i)) u₂ v, congrFun h1.1 i]
        · funext j
          exact hmLin j u₁ u₂ v (congrFun h1.2 j)
      have hdisc := unifExpIP_of_rectPartition τω hτω (Eω ω) hBob
      have hcard_le : (Fintype.card Tω : ℝ) ≤ (2 : ℝ) ^ B := by
        have hnat : Fintype.card Tω ≤ 2 ^ B := by
          have hB_eq : B = S_LTF * bGT (K + 1) δ' + S_lin * Nat.clog 2 Q := by
            simp [B, B'_LTF, hS0, δ']
          rw [hB_eq, pow_add, Fintype.card_prod]
          refine Nat.mul_le_mul ?_ ?_
          · rw [Fintype.card_pi]
            calc ∏ i : Fin S_LTF, Fintype.card (Fin (di i) → Bool)
                = ∏ i : Fin S_LTF, 2 ^ (di i) := by
                    refine Finset.prod_congr rfl fun i _ => by simp
              _ ≤ ∏ _i : Fin S_LTF, 2 ^ bGT (K + 1) δ' :=
                    Finset.prod_le_prod fun i _ =>
                      Nat.pow_le_pow_right (by norm_num) (hdi i)
              _ = (2 ^ bGT (K + 1) δ') ^ S_LTF := by simp
              _ = 2 ^ (S_LTF * bGT (K + 1) δ') := by rw [← pow_mul, mul_comm]
          · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm, pow_mul]
            exact Nat.pow_le_pow_left hQ_le S_lin
        exact_mod_cast hnat
      calc |unifExpIP (fun u v => (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))|
          ≤ (Fintype.card Tω : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / 2) := hdisc
        _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (-(K : ℝ) / 2) := by gcongr
        _ = (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) B, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
    -- Step B: Pointwise error probability averaged over `ω` is at most `ε₀ / 2`
    have hpoint_err : ∀ u v : Fin K → Bool,
        (((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) /
          (Fintype.card Ω : ℝ)) ≤ ε₀ / 2 := by
      intro u v
      let badI : Fin S_LTF → Finset Ω := fun i =>
        Fintype.piFinset fun j : Fin S_LTF =>
          if j = i then
            Finset.univ.filter fun ωj : Ωi j => (Pi j ωj).eval u v ≠ gLTF j u v
          else Finset.univ
      have hsub : (Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v) ⊆
          Finset.univ.biUnion badI := by
        intro ω hω
        rw [Finset.mem_filter] at hω
        have hex : ∃ i : Fin S_LTF, (Pi i (ω i)).eval u v ≠ gLTF i u v := by
          by_contra hall
          push Not at hall
          apply hω.2
          rw [hE_eq u v]
          unfold Eω
          congr 1
          funext i
          exact hall i
        rcases hex with ⟨i, hi⟩
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ i, ?_⟩
        dsimp only [badI]
        rw [Fintype.mem_piFinset]
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      have hbadI_prob : ∀ i : Fin S_LTF,
          ((badI i).card : ℝ) / (Fintype.card Ω : ℝ) ≤ δ' := by
        intro i
        let Si : Finset (Ωi i) :=
          Finset.univ.filter fun ωi : Ωi i => (Pi i ωi).eval u v ≠ gLTF i u v
        have hcard_bad : (badI i).card =
            Si.card * ∏ j ∈ Finset.univ.erase i, Fintype.card (Ωi j) := by
          dsimp only [badI]
          rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hne]
        have hcard_Ω : Fintype.card Ω =
            Fintype.card (Ωi i) * ∏ j ∈ Finset.univ.erase i, Fintype.card (Ωi j) := by
          rw [Fintype.card_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest_pos : (0 : ℝ) < ∏ j ∈ Finset.univ.erase i, (Fintype.card (Ωi j) : ℝ) :=
          Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Fintype.card_pos (α := Ωi j))
        have hdiv : ((badI i).card : ℝ) / (Fintype.card Ω : ℝ) =
            (Si.card : ℝ) / (Fintype.card (Ωi i) : ℝ) := by
          rw [hcard_bad, hcard_Ω]
          push_cast
          exact mul_div_mul_right _ _ (ne_of_gt hrest_pos)
        rw [hdiv]
        exact hPi i u v
      calc (((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) / (Fintype.card Ω : ℝ))
          ≤ ((Finset.univ.biUnion badI).card : ℝ) / (Fintype.card Ω : ℝ) := by gcongr
        _ ≤ (∑ i : Fin S_LTF, ((badI i).card : ℝ)) / (Fintype.card Ω : ℝ) := by
              gcongr; exact_mod_cast Finset.card_biUnion_le
        _ = ∑ i : Fin S_LTF, ((badI i).card : ℝ) / (Fintype.card Ω : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _i : Fin S_LTF, δ' := Finset.sum_le_sum fun i _ => hbadI_prob i
        _ = (S_LTF : ℝ) * δ' := by simp
        _ = ε₀ / 2 := by
              dsimp only [δ']
              field_simp [ne_of_gt hSpos]
    -- Step C: Combine approximation error and average discrepancy by triangle inequality
    set mainExp : ℝ := unifExpIP (fun u v => (if E u v then (1 : ℝ) else 0) * bitSign (ip u v))
    set avgExp : ℝ := ((Fintype.card Ω : ℝ)⁻¹) *
      ∑ ω : Ω, unifExpIP (fun u v => (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))
    have hdiff_le : |mainExp - avgExp| ≤ ε₀ / 2 := by
      have hrewrite : mainExp - avgExp =
          unifExpIP (fun u v =>
            (((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω,
              ((if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0))) *
            bitSign (ip u v)) := by
        unfold mainExp avgExp unifExpIP
        set cIP : ℝ := (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹
        set cΩ : ℝ := (Fintype.card Ω : ℝ)⁻¹
        calc cIP * (∑ u, ∑ v, (if E u v then (1 : ℝ) else 0) * bitSign (ip u v)) -
              cΩ * ∑ ω : Ω, (cIP * ∑ u, ∑ v, (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))
            = cIP * (∑ u, ∑ v, (if E u v then (1 : ℝ) else 0) * bitSign (ip u v) -
                cΩ * ∑ ω : Ω, ∑ u, ∑ v, (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v)) := by
              rw [← Finset.mul_sum]; ring
          _ = cIP * (∑ u, ∑ v, (if E u v then (1 : ℝ) else 0) * bitSign (ip u v) -
                ∑ u, ∑ v, cΩ * ∑ ω : Ω, (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v)) := by
              congr 2
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; arg 2; ext u
                rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
          _ = cIP * ∑ u, ∑ v,
                ((cΩ * ∑ ω : Ω, ((if E u v then (1 : ℝ) else 0) -
                  (if Eω ω u v then (1 : ℝ) else 0))) * bitSign (ip u v)) := by
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
                mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hΩpos), one_mul, sub_mul,
                mul_assoc, Finset.sum_mul]
      rw [hrewrite]
      unfold unifExpIP
      rw [abs_mul, abs_of_nonneg (by positivity)]
      let term : (Fin K → Bool) → (Fin K → Bool) → ℝ := fun u v =>
        (((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω,
          ((if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0))) *
        bitSign (ip u v)
      have hterm_le : ∀ u v : Fin K → Bool, |term u v| ≤ ε₀ / 2 := by
        intro u v
        dsimp only [term]
        have hbs : |bitSign (ip u v)| = 1 := by cases ip u v <;> simp [bitSign]
        rw [abs_mul, hbs, mul_one, abs_mul, abs_of_nonneg (by positivity)]
        have hsum_le : |∑ ω : Ω,
              ((if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0))| ≤
            ((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) := by
          calc |∑ ω : Ω, ((if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0))|
              ≤ ∑ ω : Ω, |(if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ ω : Ω, if Eω ω u v ≠ E u v then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                cases E u v <;> cases Eω ω u v <;> simp
            _ = ((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) := by
                rw [Finset.sum_boole]
        calc (Fintype.card Ω : ℝ)⁻¹ * |∑ ω : Ω,
              ((if E u v then (1 : ℝ) else 0) - (if Eω ω u v then (1 : ℝ) else 0))|
            ≤ (Fintype.card Ω : ℝ)⁻¹ *
                ((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) := by gcongr
          _ = ((Finset.univ.filter fun ω : Ω => Eω ω u v ≠ E u v).card : ℝ) /
                (Fintype.card Ω : ℝ) := by rw [inv_mul_eq_div]
          _ ≤ ε₀ / 2 := hpoint_err u v
      have hdouble : |∑ u : Fin K → Bool, ∑ v : Fin K → Bool, term u v| ≤
          (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) * (ε₀ / 2) := by
        calc |∑ u : Fin K → Bool, ∑ v : Fin K → Bool, term u v|
            ≤ ∑ u : Fin K → Bool, |∑ v : Fin K → Bool, term u v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ u : Fin K → Bool, ∑ v : Fin K → Bool, |term u v| :=
              Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : Fin K → Bool, ∑ _v : Fin K → Bool, (ε₀ / 2) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
          _ = (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) * (ε₀ / 2) := by
              rw [Fintype.card_prod]; simp [mul_assoc]
      have hcIP_pos : (0 : ℝ) < (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹ *
            |∑ u : Fin K → Bool, ∑ v : Fin K → Bool, term u v|
          ≤ (Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ)⁻¹ *
              ((Fintype.card ((Fin K → Bool) × (Fin K → Bool)) : ℝ) * (ε₀ / 2)) := by gcongr
        _ = ε₀ / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcIP_pos), one_mul]
    have havg_le : |avgExp| ≤ (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
      unfold avgExp
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (Fintype.card Ω : ℝ)⁻¹ *
            |∑ ω : Ω, unifExpIP (fun u v => (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))|
          ≤ (Fintype.card Ω : ℝ)⁻¹ *
            ∑ ω : Ω, |unifExpIP (fun u v => (if Eω ω u v then (1 : ℝ) else 0) * bitSign (ip u v))| := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
              gcongr with ω
              exact hfiber_disc ω
        _ = (2 : ℝ) ^ ((B : ℝ) - (K : ℝ) / 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (ne_of_gt hΩpos), one_mul]
    have htri : |mainExp| ≤ |mainExp - avgExp| + |avgExp| := by
      simpa using abs_add_le (mainExp - avgExp) avgExp
    linarith

end ProofComplexity.Proofs.FregeSpace
