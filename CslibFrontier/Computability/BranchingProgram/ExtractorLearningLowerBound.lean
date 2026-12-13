/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Parameter `L₂`-Extractor and Parity-Learning Lower Bounds

This module proves the full three-parameter `(k, ℓ, r)`-`L₂`-extractor memory-sample lower bound
of [GargRazTal2018, Theorem 1] (`learningSuccProb_le_of_isL2Extractor`), together with
an `Ω(n²)`-memory vs. `2 ^ Ω(n)`-sample lower bound for parity learning on read-once branching
programs (`parityLearning_memory_sample_lower_bound`, `readOnceProgram_parityLearning_lower_bound`)
— a fixed-constant specialization (`c = 1 / 400`, `α = 1 / 40`) of [Raz2018, Theorem 1] for all
`n : ℕ`.

Given any `(k', ℓ')`-`L₂`-extractor `M : A → X → Bool` with error `2 ^ (-r')`
(`IsL2Extractor M k' ℓ' r'`, [GargRazTal2018, Definition 2.1]),
`learningSuccProb_le_of_isL2Extractor` shows that for any `0 < γ`, `c < γ ^ 2`,
`k', ℓ' ≥ 4 / (γ ^ 2 - c)`, and exponent `r` with `2 * r ≤ r'`, `2 * r ≤ (1 - γ) * k'`, and
`2 * r + 2 ≤ (1 - γ) * ℓ'`, every `ReadOnceProgram m S (A × Bool)` with final-state decoder
`guess : S → X`, sample length `m ≤ 2 ^ r`, and width `Fintype.card S ≤ 2 ^ (c * k' * ℓ')`
achieves `learningSuccProb P guess M ≤ 4 * 2 ^ (-r)`. This recovers memory `Ω(k' * ℓ')` even when
`k' ≫ ℓ'` or `k' ≫ r'`.

## Model and proof overview

* **Read-once branching-program learners (`ReadOnceProgram`, `learningSuccProb`):** A sample-level
  learner of sample length `m` and width `Fintype.card S` is directly modeled as a standard-order
  `ReadOnceProgram m S (A × Bool)` equipped with a final-state decoder `guess : S → X`. At each
  layer `i : Fin m`, the program reads a labeled sample `(a_i, M a_i x) : A × Bool`, and at layer
  `m` it emits `guess (P.finalState fun i => (a_i, M a_i x))`. Bit-by-bit read-once programs
  `ReadOnceProgram (m * (n + 1)) S Bool` embed into this model with identical width via
  `ReadOnceProgram.blocks` and `encodeSampleStream`.
* **Three-parameter `L₂`-extractors (`IsL2Extractor`) and two-parameter second-moment extractors
  (`IsSecondMomentExtractor`):** `IsL2Extractor M k ℓ r` formalizes [GargRazTal2018, Definition
  2.1] in probability-distribution form (`∑ x, q x ^ 2 ≤ 2 ^ (2 * ℓ) / |X|` implies at most
  `2 ^ (-k) * |A|` rows have signed bias `≥ 2 ^ (-r)`). `IsSecondMomentExtractor M ℓ_def r_exp`
  strengthens this to a mean-squared row bias bound `(∑ a, (∑ x, q x * signVal (M a x)) ^ 2) / |A|
  ≤ 2 ^ (-(2 * r_exp))` whenever `∑ x, q x ^ 2 ≤ 2 ^ ℓ_def / |X|`, implying
  `IsL2Extractor M (2 * (r_exp - r')) (ℓ_def / 2) r'` by Markov's inequality
  (`IsSecondMomentExtractor.toL2Extractor`). For inner product modulo two `a ⬝ᵥ x`, Parseval's
  identity (`BitString.sum_sq_sum_mul_signVal_dotProduct`) yields
  `IsSecondMomentExtractor (fun a x => a ⬝ᵥ x) (c * n) ((1 - c) * n / 2)` for every `c : ℝ`
  (`isSecondMomentExtractor_dotProduct`).
* **3-condition truncated walk and high-order moment martingale (after [GargRazTal2018, §4]):**
  To prevent a single high-posterior secret from inflating `‖P_v‖₂` on a low-width branch, walks
  are truncated whenever they hit (1) a *significant vertex* (`‖P_v‖₂² > 2 ^ ℓ₀ / |X|`), (2) a
  *significant value* (`P_v(x) > 2 ^ ℓ₁ / |X|`, whose total mass is absorbed by `∑ vProb ≤ 1`
  with zero width factor), or (3) a *bad edge* (`|∑ x, truncPost_v(x) * signVal (M a x)| > 2^(-r')`,
  bounded directly via `IsL2Extractor`, again with zero width factor). For every fixed significant
  vertex `v*` at layer `t₀ ≥ 1`, all incoming good edges obey the uniform `L_∞` bound
  `P_{v*}(x) ≤ 4 * 2 ^ ℓ₁ / |X|`; tracking the `k`-th moment progress function
  `Z_t = ∑_u Pr_T[u] * ⟨P_u, |X| · P_{v*}⟩ ^ k` via perspective-Jensen yields a shared master
  inequality (`succProb_le_master`):
  - *Three-parameter `L₂`-extractor step (`learningSuccProb_le_of_isL2Extractor`):* splitting rows
    into good (`≤ 2 ^ (-r')`) and at most `2 ^ (-k') * |A|` bad (`≤ 1`) rows bounds the step
    multiplier by `R ≤ exp(4 * k * 2 ^ (-2 * r))`, so `R ^ m ≤ 2 ^ (2 * k)` for all `m ≤ 2 ^ r`
    even when `k ≫ 2 ^ r`, giving `Pr_T[v*] ≤ (m + 1) * 2 ^ (2 * k - k * ℓ₀)` and total success
    probability `≤ 4 * 2 ^ (-r)` (with `2 ^ (2 * ℓ') < |X|` derived automatically from
    `IsL2Extractor` on point-mass distributions).
  - *Parity learning (`parityLearning_memory_sample_lower_bound`):* for `100 ≤ n`, inner product
    modulo two is an `(n / 4, n / 4, n / 8)`-`L₂`-extractor (`isSecondMomentExtractor_dotProduct`
    with `IsSecondMomentExtractor.toL2Extractor`), and `learningSuccProb_le_of_isL2Extractor` at
    `γ = 1 / 2`, `c = 1 / 16`, `r = n / 40 + 2` gives the fixed-constant parity bound.

## Main definitions

* `Cslib.BranchingPrograms.Learning.learningSuccProb`: success probability of a
  `ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X`.
* `Cslib.BranchingPrograms.Learning.IsL2Extractor`: three-parameter `(k, ℓ, r)`-`L₂`-extractor
  property of [GargRazTal2018, Definition 2.1].
* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor`: two-parameter second-moment
  extractor condition, bridged to `IsL2Extractor` by Markov's inequality.
* `Cslib.BranchingPrograms.Learning.encodeSample`, `encodeSampleStream`: canonical bit-stream
  encoding for `ReadOnceProgram (m * (n + 1)) S Bool`.

## Main results

* `Cslib.BranchingPrograms.Learning.IsL2Extractor.two_pow_two_mul_lt_card`: point-mass
  domain-size lower bound `2 ^ (2 * ℓ') < |X|` for any `L₂`-extractor with `0 < k'` and `0 ≤ r'`.
* `Cslib.BranchingPrograms.Learning.IsSecondMomentExtractor.toL2Extractor`: Markov bridge from
  `IsSecondMomentExtractor` to `IsL2Extractor` (`k = 2 * (r_exp - r')`).
* `Cslib.BranchingPrograms.Learning.isSecondMomentExtractor_dotProduct`: inner product modulo two
  satisfies `IsSecondMomentExtractor` via `BitString.sum_sq_sum_mul_signVal_dotProduct`.
* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_two_pow_div_card`: unconditional query-bit
  upper bound `learningSuccProb P guess M ≤ 2 ^ m / |X|`.
* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isL2Extractor`: full three-parameter
  `(k', ℓ', r')`-`L₂`-extractor memory-sample lower bound of [GargRazTal2018, Theorem 1].
* `Cslib.BranchingPrograms.Learning.parityLearning_memory_sample_lower_bound`: fixed-constant
  (`c = 1 / 400`, `α = 1 / 40`) specialization of [Raz2018, Theorem 1] for all `n : ℕ` on
  `ReadOnceProgram m S (BitString n × Bool)`.
* `Cslib.BranchingPrograms.Learning.readOnceProgram_parityLearning_lower_bound`: bit-by-bit
  `ReadOnceProgram (m * (n + 1)) S Bool` specialization via `ReadOnceProgram.blocks`.

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
* [R. Raz, *Fast Learning Requires Good Memory: A Time-Space Lower Bound for Parity
  Learning*][Raz2018]
-/

public section

namespace Cslib.BranchingPrograms.Learning

open Finset Cslib.BitString

/-! ### Part 1: Read-once learner model, `L₂`-extractors, and second-moment extractors -/

/-- Success probability of a read-once branching program `P : ReadOnceProgram m S (A × Bool)`
equipped with a final-state decoder `guess : S → X` learning a uniformly random secret `x : X`
from `m` independent uniformly random labeled samples `(a_i, M a_i x)` over nonempty finite spaces
`A` and `X`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] noncomputable def learningSuccProb {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) : ℝ :=
  (#{p : X × (Fin m → A) |
    guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} : ℝ) /
    (Fintype.card (X × (Fin m → A)) : ℝ)

open Classical in
/-- Three-parameter `(k, ℓ)`-`L₂`-extractor with error `2 ^ (-r)` ([GargRazTal2018, Definition
2.1], written in probability-distribution form via `q x = f x / ∑ y, f y`) over nonempty finite
spaces `A` and `X`: for every probability distribution `q : X → ℝ` with collision probability
`∑ x, q x ^ 2 ≤ 2 ^ (2 * ℓ) / |X|` (equivalently `‖f‖₂ / ‖f‖₁ ≤ 2 ^ ℓ` under uniform-expectation
norms `‖f‖_p = (𝔼_x |f x| ^ p) ^ (1 / p)`), at most `2 ^ (-k) * |A|` rows `a : A` satisfy
`|∑ x, q x * signVal (M a x)| ≥ 2 ^ (-r)`.

The full three-parameter `Ω(k * ℓ)`-memory / `2 ^ Ω(r)`-sample lower bound of
[GargRazTal2018, Theorem 1] is proved in `learningSuccProb_le_of_isL2Extractor`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] def IsL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (k ℓ r : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ) / Fintype.card X) →
    (#{a : A | (2 : ℝ) ^ (-r) ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) / Fintype.card A ≤
      (2 : ℝ) ^ (-k)

/-- **Domain-size lower bound for `L₂`-extractors**: every `(k', ℓ')`-`L₂`-extractor with error
`2 ^ (-r')` and parameters `0 < k'`, `0 ≤ r'` satisfies `2 ^ (2 * ℓ') < |X|` (in particular
`ℓ' < log₂ |X| / 2`), obtained by evaluating `IsL2Extractor` on a point-mass distribution. -/
theorem IsL2Extractor.two_pow_two_mul_lt_card {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hk' : 0 < k') (hr' : 0 ≤ r') :
    (2 : ℝ) ^ (2 * ℓ') < Fintype.card X := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let q : X → ℝ := fun x => if x = x₀ then 1 else 0
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    dsimp only [q]
    split_ifs <;> norm_num
  have hq2 : ∑ x : X, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') / Fintype.card X := by
    have hsum : ∑ x : X, q x ^ 2 = 1 := by
      simp [q, apply_ite (· ^ 2)]
    rw [hsum, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul]
    exact hle
  have hbd := hExt q hq0 (by simp [q]) hq2
  have hall : ∀ a : A, (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)| := fun a => by
    simp only [q, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      abs_signVal]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -r' ≤ 0)).trans_eq
      (Real.rpow_zero 2)
  rw [Finset.filter_true_of_mem fun a _ => hall a, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hbd
  have hlt1 : (2 : ℝ) ^ (-k') < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -k' < 0)
  linarith

/-- Two-parameter second-moment extractor condition over nonempty finite spaces `A` and `X` — a
strictly stronger specialization of the three-parameter `(k, ℓ)`-`L₂`-extractor with error
`2 ^ (-r)` (`IsL2Extractor`, [GargRazTal2018, Definition 2.1]): for every probability distribution
`q : X → ℝ` with collision probability `∑ x, q x ^ 2 ≤ 2 ^ ℓ_def / |X|`, the mean squared signed
bias `(∑ a, (∑ x, q x * signVal (M a x)) ^ 2) / |A|` over uniform `a : A` is at most
`2 ^ (-(2 * r_exp))`.

By Markov's inequality (`IsSecondMomentExtractor.toL2Extractor`), `IsSecondMomentExtractor M
ℓ_def r_exp` implies `IsL2Extractor M (2 * (r_exp - r')) (ℓ_def / 2) r'` for every `r' : ℝ`;
conversely, `IsL2Extractor M k (ℓ_def / 2) r` only bounds the second moment with exponent
roughly `min k (2 * r) / 2`. -/
-- Nonemptiness restricts the public domain so division by `Fintype.card` is never `0 / 0`.
@[expose, nolint unusedArguments] def IsSecondMomentExtractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] (M : A → X → Bool) (ℓ_def r_exp : ℝ) : Prop :=
  ∀ q : X → ℝ,
    (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
    (∑ x, q x ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X) →
    (∑ a : A, (∑ x : X, q x * signVal (M a x)) ^ 2) / Fintype.card A ≤
      (2 : ℝ) ^ (-(2 * r_exp))

/-- **Markov bridge (`IsSecondMomentExtractor` → `IsL2Extractor`)**: every
`(ℓ_def, r_exp)`-second-moment extractor is a `(2 * (r_exp - r'), ℓ_def / 2, r')`-`L₂`-extractor
in the three-parameter sense of [GargRazTal2018, Definition 2.1] for every `r' : ℝ`. -/
theorem IsSecondMomentExtractor.toL2Extractor {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → Bool} {ℓ_def r_exp : ℝ}
    (hExt : IsSecondMomentExtractor M ℓ_def r_exp) (r' : ℝ) :
    IsL2Extractor M (2 * (r_exp - r')) (ℓ_def / 2) r' := by
  classical
  intro q hq0 hq1 hq2
  have hq2' : ∑ x, q x ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X := by
    have h2 : 2 * (ℓ_def / 2) = ℓ_def := by ring
    rwa [h2] at hq2
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hExt_q := hExt q hq0 hq1 hq2'
  have hmarkov :
      ((2 : ℝ) ^ (-r')) ^ 2 *
        (#{a : A | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) ≤
      ∑ a : A, (∑ x : X, q x * signVal (M a x)) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · rw [Nat.cast_one, mul_one]
      conv_rhs => rw [← sq_abs]
      exact pow_le_pow_left₀ (by positivity) ha 2
    · simp only [Nat.cast_zero, mul_zero]
      exact sq_nonneg _
  have hthr2 : (0 : ℝ) < ((2 : ℝ) ^ (-r')) ^ 2 := by positivity
  have hdiv :
      (#{a : A | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) / Fintype.card A ≤
      (2 : ℝ) ^ (-(2 * r_exp)) / ((2 : ℝ) ^ (-r')) ^ 2 := by
    rw [le_div_iff₀' hthr2, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hmarkov hApos.le).trans hExt_q
  have hsimp : (2 : ℝ) ^ (-(2 * r_exp)) / ((2 : ℝ) ^ (-r')) ^ 2 =
      (2 : ℝ) ^ (-(2 * (r_exp - r'))) := by real_log
  exact hdiv.trans_eq hsimp

/-- **Hadamard second-moment extractor**: for every `n : ℕ` and `c : ℝ`, inner product modulo two
`fun a x : BitString n => a ⬝ᵥ x` satisfies `IsSecondMomentExtractor` with collision-entropy
deficit `c * n` and second-moment exponent `(1 - c) * n / 2`, via Parseval's identity
(`BitString.sum_sq_sum_mul_signVal_dotProduct`). -/
theorem isSecondMomentExtractor_dotProduct (n : ℕ) (c : ℝ) :
    IsSecondMomentExtractor (fun a x : BitString n => a ⬝ᵥ x) (c * n) ((1 - c) * n / 2) := by
  intro q _ _ hq2
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hparseval :
      ∑ a : BitString n, (∑ x : BitString n, q x * signVal (a ⬝ᵥ x)) ^ 2 =
        (2 : ℝ) ^ n * ∑ x : BitString n, q x ^ 2 := by
    have hcomm : ∀ a : BitString n,
        (∑ x : BitString n, q x * signVal (a ⬝ᵥ x)) ^ 2 =
          (∑ x : BitString n, q x * signVal (x ⬝ᵥ a)) ^ 2 := fun a => by
      congr 1
      exact Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]
    simp_rw [hcomm]
    simpa only [Fintype.card_fin] using sum_sq_sum_mul_signVal_dotProduct q
  rw [hparseval, hcard, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
  calc ∑ x : BitString n, q x ^ 2
      ≤ (2 : ℝ) ^ (c * n) / (2 : ℝ) ^ n := by rwa [hcard] at hq2
    _ = (2 : ℝ) ^ (-(2 * ((1 - c) * n / 2))) := by real_log

private theorem learningSuccProb_le_of_card_le {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) {c : ℕ}
    (hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
      Fintype.card (Fin m → A) * c) :
    learningSuccProb P guess M ≤ (c : ℝ) / Fintype.card X := by
  have hA_pos : (0 : ℝ) < Fintype.card (Fin m → A) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  unfold learningSuccProb
  rw [Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (mul_pos hX_pos hA_pos) hX_pos]
  cast_nlinarith [hcard_le]

private theorem learningSuccProb_le_inv_card_of_subsingleton {m : ℕ} {S A X : Type*}
    [Subsingleton S] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ 1 / Fintype.card X := by
  have hinj : Set.InjOn (fun p : X × (Fin m → A) => p.2)
      (↑({p : X × (Fin m → A) |
        guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} :
        Finset (X × (Fin m → A)))) := by
    intro p hp q hq hEq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rw [Subsingleton.elim (P.finalState _) P.start] at hp' hq'
    exact Prod.ext (hp'.symm.trans hq') hEq
  have hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
      Fintype.card (Fin m → A) * 1 := by
    rw [mul_one]
    exact (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj).trans_eq
      Finset.card_univ
  simpa only [Nat.cast_one] using learningSuccProb_le_of_card_le P guess M hcard_le

/-- **Query-bit upper bound**: after `m` single-bit answers `M (samples i) x`, any
`ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X` (of arbitrary width)
achieves success probability at most `2 ^ m / |X|`. -/
theorem learningSuccProb_le_two_pow_div_card {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ (2 : ℝ) ^ m / Fintype.card X := by
  have hfiber : ∀ samples : Fin m → A,
      #{x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x} ≤ 2 ^ m := by
    intro samples
    have hinj : Set.InjOn (fun x (i : Fin m) => M (samples i) x)
        (↑({x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x} :
          Finset X)) := by
      intro x hx y hy hEq
      have hx' : guess (P.finalState fun i => (samples i, M (samples i) x)) = x :=
        (Finset.mem_filter.mp hx).2
      have hy' : guess (P.finalState fun i => (samples i, M (samples i) y)) = y :=
        (Finset.mem_filter.mp hy).2
      have hword : (fun i : Fin m => (samples i, M (samples i) x)) =
          (fun i : Fin m => (samples i, M (samples i) y)) := by
        funext i
        exact Prod.ext rfl (congrFun hEq i)
      rw [← hx', ← hy', hword]
    have hle := Finset.card_le_card_of_injOn (fun x (i : Fin m) => M (samples i) x)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_bool, Fintype.card_fin] using hle
  have hcard_eq :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} =
      ∑ samples : Fin m → A,
        #{x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun samples _ => (Finset.card_filter _ _).symm
  have hcard_le :
      #{p : X × (Fin m → A) | guess (P.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1} ≤
      Fintype.card (Fin m → A) * 2 ^ m := by
    rw [hcard_eq]
    calc ∑ samples : Fin m → A,
            #{x : X | guess (P.finalState fun i => (samples i, M (samples i) x)) = x}
        ≤ ∑ _samples : Fin m → A, 2 ^ m := Finset.sum_le_sum fun samples _ => hfiber samples
      _ = Fintype.card (Fin m → A) * 2 ^ m := by simp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using learningSuccProb_le_of_card_le P guess M hcard_le

/-! ### Part 2: Elementary scalar and perspective-Jensen inequalities -/

section AuxInequalities

private theorem perspective_pow_sum_le {ι : Type*} (s : Finset ι) (p y : ι → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hp : ∀ i ∈ s, 0 ≤ p i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hzero : ∀ i ∈ s, p i = 0 → y i = 0) (hP : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, y i) ^ k / (∑ i ∈ s, p i) ^ (k - 1) ≤
      ∑ i ∈ s, if p i = 0 then 0 else y i ^ k / p i ^ (k - 1) := by
  set P := ∑ i ∈ s, p i
  let w : ι → ℝ := fun i => p i / P
  let z : ι → ℝ := fun i => if p i = 0 then 0 else y i / p i
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi => div_nonneg (hp i hi) hP.le
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hP.ne'
  have hz0 : ∀ i ∈ s, z i ∈ Set.Ici (0 : ℝ) := fun i hi => by
    dsimp only [z, Set.mem_Ici]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hy i hi) (hp i hi)
  have hjensen := (convexOn_pow k).map_sum_le hw0 hw1 hz0
  simp only [smul_eq_mul] at hjensen
  have hlin : ∑ i ∈ s, w i * z i = (∑ i ∈ s, y i) / P := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [w, z]
    split_ifs with hpi
    · rw [hzero i hi hpi, hpi]
      ring
    · field_simp [hpi, hP.ne']
  rw [hlin] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hP.le
  have hlhs : P * ((∑ i ∈ s, y i) / P) ^ k = (∑ i ∈ s, y i) ^ k / P ^ (k - 1) := by
    rw [div_pow]
    have hk_eq : P ^ k = P * P ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hk_eq]
    field_simp [hP.ne']
  have hrhs : P * ∑ i ∈ s, w i * z i ^ k =
      ∑ i ∈ s, if p i = 0 then 0 else y i ^ k / p i ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [w, z]
    split_ifs with hpi
    · simp [hpi]
    · rw [div_pow]
      have hk_eq : p i ^ k = p i * p i ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [hk_eq]
      field_simp [hpi, hP.ne']
  rw [← hlhs, ← hrhs]
  exact hmul

private theorem learningSuccProb_le_one {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ 1 := by
  have hden : (0 : ℝ) < Fintype.card (X × (Fin m → A)) := by positivity
  unfold learningSuccProb
  rw [div_le_one hden]
  exact_mod_cast Finset.card_le_univ _

private theorem inv_one_sub_pow_le_exp {δ c : ℝ} (hδ0 : 0 ≤ δ) (hc : 1 ≤ c)
    (hδ1 : c * δ ≤ c - 1) (n : ℕ) :
    ((1 - δ) ^ n)⁻¹ ≤ Real.exp (c * n * δ) := by
  have h1 : 0 < 1 - δ := by nlinarith
  have hstep : (1 - δ)⁻¹ ≤ Real.exp (c * δ) := by
    have hle : (1 - δ)⁻¹ ≤ 1 + c * δ := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith
    exact hle.trans (by linarith [Real.add_one_le_exp (c * δ)])
  calc ((1 - δ) ^ n)⁻¹ = ((1 - δ)⁻¹) ^ n := (inv_pow _ _).symm
    _ ≤ (Real.exp (c * δ)) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr h1.le) hstep n
    _ = Real.exp (n * (c * δ)) := (Real.exp_natCast_mul _ _).symm
    _ = Real.exp (c * n * δ) := by ring_nf

private theorem recurrence_le_succ_mul_pow {Z : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (h0 : Z 0 ≤ 1) {t₀ : ℕ} (hstep : ∀ t < t₀, Z (t + 1) ≤ R + R * Z t) :
    ∀ t ≤ t₀, Z t ≤ (t + 1 : ℝ) * R ^ t := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using h0
  | succ t ih =>
    intro ht
    have hR0 : 0 ≤ R := by linarith
    have hRt : 1 ≤ R ^ t := one_le_pow₀ hR
    have hZ := ih (Nat.le_of_succ_le ht)
    calc Z (t + 1) ≤ R + R * Z t := hstep t (Nat.lt_of_succ_le ht)
      _ ≤ R + R * ((t + 1 : ℝ) * R ^ t) := by gcongr
      _ ≤ R * R ^ t + R * ((t + 1 : ℝ) * R ^ t) := by
            have : R ≤ R * R ^ t := le_mul_of_one_le_right hR0 hRt
            linarith
      _ = ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) := by
            push_cast
            rw [pow_succ']
            ring

end AuxInequalities

/-! ### Part 3: 3-condition truncated walk and moment martingale (after [GargRazTal2018, §4]) -/

section TruncatedWalk

variable {m : ℕ} {S A X : Type*}

private def runPrefix (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (x : X)
    (samples : Fin m → A) : ℕ → S
  | 0 => L.start
  | t + 1 =>
    if h : t < m then
      L.step ⟨t, h⟩ (runPrefix L M x samples t) (samples ⟨t, h⟩, M (samples ⟨t, h⟩) x)
    else
      runPrefix L M x samples t

private theorem runPrefix_self (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (x : X)
    (samples : Fin m → A) :
    runPrefix L M x samples m = L.finalState (fun i => (samples i, M (samples i) x)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      runPrefix L M x samples k =
        Fin.foldl k (fun s i => L.step ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ s
          (samples ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
            M (samples ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) x)) L.start := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      have hlt : k < m := Nat.lt_of_succ_le hk
      rw [runPrefix, dite_eq_left hlt, Fin.foldl_succ_last, ih (Nat.le_of_succ_le hk)]
      rfl
  exact hgen m le_rfl

private theorem runPrefix_congr_lt (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (x : X)
    {s₁ s₂ : Fin m → A} {t : ℕ} (heq : ∀ i : Fin m, i.val < t → s₁ i = s₂ i) :
    runPrefix L M x s₁ t = runPrefix L M x s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runPrefix]
    split_ifs with h
    · rw [ih (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq ⟨t, h⟩ (Nat.lt_succ_self t)]
    · exact ih (fun i hi => heq i (Nat.lt_succ_of_lt hi))

section MassRecursion

variable [Fintype S] [Fintype A] [Fintype X]

/-! Layer-local helper functionals of a layer mass table `prev : S → X → ℝ`, shared identically
between the recursion `walkMass` and its derived predicates. -/

private noncomputable def vProbOf (prev : S → X → ℝ) (s : S) : ℝ :=
  ∑ x : X, prev s x

private noncomputable def postOf (prev : S → X → ℝ) (s : S) (x : X) : ℝ :=
  if vProbOf prev s = 0 then 0 else prev s x / vProbOf prev s

private def isSigVertOf (prev : S → X → ℝ) (ℓ₀ : ℝ) (s : S) : Prop :=
  0 < vProbOf prev s ∧ (2 : ℝ) ^ ℓ₀ / Fintype.card X < ∑ y : X, postOf prev s y ^ 2

private def isSigValOf (prev : S → X → ℝ) (ℓ₁ : ℝ) (s : S) (x : X) : Prop :=
  (2 : ℝ) ^ ℓ₁ / Fintype.card X < postOf prev s x

open Classical in
private noncomputable def truncPostOf (prev : S → X → ℝ) (ℓ₁ : ℝ) (s : S) (x : X) : ℝ :=
  if isSigValOf prev ℓ₁ s x then 0 else postOf prev s x

open Classical in
private noncomputable def truncMassOf (prev : S → X → ℝ) (ℓ₀ ℓ₁ : ℝ) (s : S) (x : X) : ℝ :=
  if isSigVertOf prev ℓ₀ s ∨ isSigValOf prev ℓ₁ s x then 0 else prev s x

private def isBadEdgeOf (M : A → X → Bool) (prev : S → X → ℝ) (ℓ₁ r' : ℝ) (s : S) (a : A) : Prop :=
  (2 : ℝ) ^ (-r') < |∑ y : X, truncPostOf prev ℓ₁ s y * signVal (M a y)|

open Classical in
/-- Layer-by-layer sub-probability mass `walkMass t s x` of unstopped walks reaching `(t, s)` with
secret `x`, applying Conditions 1 (significant vertex), 2 (significant value), and 3 (bad edge). -/
private noncomputable def walkMass (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) : ℕ → S → X → ℝ
  | 0, s, _ => if s = L.start then (1 : ℝ) / Fintype.card X else 0
  | t + 1, s', x =>
    if h : t < m then
      let prev := walkMass L M ℓ₀ ℓ₁ r' t
      ∑ s : S, truncMassOf prev ℓ₀ ℓ₁ s x *
        ((∑ a : A, if ¬ isBadEdgeOf M prev ℓ₁ r' s a ∧ L.step ⟨t, h⟩ s (a, M a x) = s'
          then (1 : ℝ) else 0) / Fintype.card A)
    else
      walkMass L M ℓ₀ ℓ₁ r' t s' x

private noncomputable def vProb (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) : ℝ :=
  vProbOf (walkMass L M ℓ₀ ℓ₁ r' t) s

private noncomputable def post (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : ℝ :=
  postOf (walkMass L M ℓ₀ ℓ₁ r' t) s x

private def isSigVert (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) : Prop :=
  isSigVertOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ s

private def isSigVal (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : Prop :=
  isSigValOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x

open Classical in
private noncomputable def truncPost (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : ℝ :=
  truncPostOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x

open Classical in
private noncomputable def truncMass (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : ℝ :=
  truncMassOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ ℓ₁ s x

private def isBadEdge (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) : Prop :=
  isBadEdgeOf M (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ r' s a

open Classical in
private noncomputable def edgeMass (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool) (x : X) : ℝ :=
  if ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧ M a x = b then
    truncMass L M ℓ₀ ℓ₁ r' t s x / Fintype.card A else 0

private noncomputable def edgeProb (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool) : ℝ :=
  ∑ x : X, edgeMass L M ℓ₀ ℓ₁ r' t s a b x

/-- Predicate that walk `(x, samples)` avoids Conditions 1, 2, and 3 at all layers `< t`. -/
private def survives (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) : ℕ → X → (Fin m → A) → Prop
  | 0, _, _ => True
  | t + 1, x, samples =>
    survives L M ℓ₀ ℓ₁ r' t x samples ∧
      if h : t < m then
        let s := runPrefix L M x samples t
        ¬ isSigVert L M ℓ₀ ℓ₁ r' t s ∧
        ¬ isSigVal L M ℓ₀ ℓ₁ r' t s x ∧
        ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s (samples ⟨t, h⟩)
      else True

open Classical in
private theorem walkMass_succ_eq (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {t : ℕ} (h : t < m) (s' : S) (x : X) :
    walkMass L M ℓ₀ ℓ₁ r' (t + 1) s' x =
      ∑ s : S, truncMass L M ℓ₀ ℓ₁ r' t s x *
        ((∑ a : A, if ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧ L.step ⟨t, h⟩ s (a, M a x) = s'
          then (1 : ℝ) else 0) / Fintype.card A) := by
  rw [walkMass, dite_eq_left h]
  rfl

open Classical in
private theorem walkMass_succ_eq_sum_edgeMass (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) {t : ℕ} (h : t < m) (s' : S) (x : X) :
    walkMass L M ℓ₀ ℓ₁ r' (t + 1) s' x =
      ∑ s : S, ∑ a : A, ∑ b : Bool,
        if L.step ⟨t, h⟩ s (a, b) = s' then edgeMass L M ℓ₀ ℓ₁ r' t s a b x else 0 := by
  rw [walkMass_succ_eq L M ℓ₀ ℓ₁ r' h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [edgeMass]
  cases hM : M a x <;> by_cases hbad : isBadEdge L M ℓ₀ ℓ₁ r' t s a <;>
    simp only [hbad, not_true_eq_false, not_false_eq_true, ↓reduceIte, true_and, false_and,
      Bool.false_eq_true, Bool.true_eq_false] <;>
    split_ifs <;> ring

private theorem walkMass_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) :
    0 ≤ walkMass L M ℓ₀ ℓ₁ r' t s x := by
  classical
  induction t generalizing s with
  | zero =>
    dsimp only [walkMass]
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  | succ t ih =>
    by_cases h : t < m
    · rw [walkMass_succ_eq L M ℓ₀ ℓ₁ r' h]
      refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ (div_nonneg ?_ (Nat.cast_nonneg _))
      · dsimp only [truncMass, truncMassOf]
        split_ifs
        · exact le_rfl
        · exact ih u
      · exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
    · simp only [walkMass, h, ↓reduceDIte]
      exact ih s

private theorem vProb_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) : 0 ≤ vProb L M ℓ₀ ℓ₁ r' t s :=
  Finset.sum_nonneg fun x _ => walkMass_nonneg L M ℓ₀ ℓ₁ r' t s x

private theorem post_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : 0 ≤ post L M ℓ₀ ℓ₁ r' t s x := by
  dsimp only [post, postOf]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (walkMass_nonneg L M ℓ₀ ℓ₁ r' t s x) (vProb_nonneg L M ℓ₀ ℓ₁ r' t s)

private theorem sum_post_eq_one (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (hpos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) :
    ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x = 1 := by
  have hne : vProbOf (walkMass L M ℓ₀ ℓ₁ r' t) s ≠ 0 := hpos.ne'
  simp only [post, postOf, hne, ↓reduceIte, ← Finset.sum_div]
  exact div_self hne

private theorem walkMass_eq_vProb_mul_post (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) :
    walkMass L M ℓ₀ ℓ₁ r' t s x = vProb L M ℓ₀ ℓ₁ r' t s * post L M ℓ₀ ℓ₁ r' t s x := by
  dsimp only [post, postOf, vProb]
  by_cases h0 : vProbOf (walkMass L M ℓ₀ ℓ₁ r' t) s = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hsum : ∑ y : X, walkMass L M ℓ₀ ℓ₁ r' t s y = 0 := h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => walkMass_nonneg L M ℓ₀ ℓ₁ r' t s y)).mp
      hsum x (Finset.mem_univ x)
  · simp only [h0, ↓reduceIte, mul_div_cancel₀ _ h0]

private theorem truncMass_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : 0 ≤ truncMass L M ℓ₀ ℓ₁ r' t s x := by
  classical
  dsimp only [truncMass, truncMassOf]
  split_ifs
  · exact le_rfl
  · exact walkMass_nonneg L M ℓ₀ ℓ₁ r' t s x

private theorem truncPost_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) : 0 ≤ truncPost L M ℓ₀ ℓ₁ r' t s x := by
  classical
  dsimp only [truncPost, truncPostOf]
  split_ifs
  · exact le_rfl
  · exact post_nonneg L M ℓ₀ ℓ₁ r' t s x

private theorem truncPost_le_post (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) :
    truncPost L M ℓ₀ ℓ₁ r' t s x ≤ post L M ℓ₀ ℓ₁ r' t s x := by
  classical
  dsimp only [truncPost, truncPostOf]
  split_ifs
  · exact post_nonneg L M ℓ₀ ℓ₁ r' t s x
  · exact le_rfl

private theorem truncPost_le_bound (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X) :
    truncPost L M ℓ₀ ℓ₁ r' t s x ≤ (2 : ℝ) ^ ℓ₁ / Fintype.card X := by
  classical
  by_cases h : isSigValOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x
  · rw [truncPost, truncPostOf, ite_eq_left h]
    exact div_nonneg (by positivity) (Nat.cast_nonneg _)
  · rw [truncPost, truncPostOf, ite_eq_right h]
    exact not_lt.mp h

private theorem truncMass_eq_vProb_mul_truncPost (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X)
    (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) :
    truncMass L M ℓ₀ ℓ₁ r' t s x = vProb L M ℓ₀ ℓ₁ r' t s * truncPost L M ℓ₀ ℓ₁ r' t s x := by
  classical
  have hns' : ¬ isSigVertOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ s := hns
  dsimp only [truncMass, truncMassOf, truncPost, truncPostOf]
  simp only [hns', false_or]
  split_ifs
  · ring
  · exact walkMass_eq_vProb_mul_post L M ℓ₀ ℓ₁ r' t s x

private theorem truncMass_eq_zero_of_isSigVert (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (x : X)
    (hs : isSigVert L M ℓ₀ ℓ₁ r' t s) :
    truncMass L M ℓ₀ ℓ₁ r' t s x = 0 := by
  classical
  have hs' : isSigVertOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ s := hs
  simp [truncMass, truncMassOf, hs']

private theorem edgeMass_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool) (x : X) :
    0 ≤ edgeMass L M ℓ₀ ℓ₁ r' t s a b x := by
  classical
  dsimp only [edgeMass]
  split_ifs
  · exact div_nonneg (truncMass_nonneg L M ℓ₀ ℓ₁ r' t s x) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem edgeProb_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool) :
    0 ≤ edgeProb L M ℓ₀ ℓ₁ r' t s a b :=
  Finset.sum_nonneg fun x _ => edgeMass_nonneg L M ℓ₀ ℓ₁ r' t s a b x

open Classical in
private theorem vProb_succ_eq_sum_edgeProb (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {t : ℕ} (h : t < m) (s' : S) :
    vProb L M ℓ₀ ℓ₁ r' (t + 1) s' =
      ∑ s : S, ∑ a : A, ∑ b : Bool,
        if L.step ⟨t, h⟩ s (a, b) = s' then edgeProb L M ℓ₀ ℓ₁ r' t s a b else 0 := by
  simp only [vProb, vProbOf, walkMass_succ_eq_sum_edgeMass L M ℓ₀ ℓ₁ r' h, edgeProb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

private theorem not_isSigVert_zero [Nonempty X] (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) {ℓ₀ : ℝ} (hℓ₀ : 0 ≤ ℓ₀) (ℓ₁ r' : ℝ) (s : S) :
    ¬ isSigVert L M ℓ₀ ℓ₁ r' 0 s := by
  classical
  rintro ⟨hpos, hgt⟩
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  by_cases hs : s = L.start
  · subst hs
    have hvp : vProbOf (walkMass L M ℓ₀ ℓ₁ r' 0) L.start = 1 := by
      simp only [vProbOf, walkMass, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hXpos.ne'
    have hpost : ∀ x : X, postOf (walkMass L M ℓ₀ ℓ₁ r' 0) L.start x = (1 : ℝ) / Fintype.card X :=
      fun x => by
        have hvp_ne : vProbOf (walkMass L M ℓ₀ ℓ₁ r' 0) L.start ≠ 0 := by
          rw [hvp]
          norm_num
        rw [postOf, ite_eq_right hvp_ne, hvp, div_one]
        simp [walkMass]
    have hsum : ∑ y : X, postOf (walkMass L M ℓ₀ ℓ₁ r' 0) L.start y ^ 2 =
        (1 : ℝ) / Fintype.card X := by
      simp only [hpost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, sq]
      field_simp [hXpos.ne']
    rw [hsum] at hgt
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ₀ := Real.one_le_rpow (by norm_num) hℓ₀
    have hle : (1 : ℝ) / Fintype.card X ≤ (2 : ℝ) ^ ℓ₀ / Fintype.card X :=
      div_le_div_of_nonneg_right h1 hXpos.le
    linarith
  · have hvp0 : vProbOf (walkMass L M ℓ₀ ℓ₁ r' 0) s = 0 := by
      simp [vProbOf, walkMass, hs]
    linarith

private theorem survives_congr_lt (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (x : X) {s₁ s₂ : Fin m → A} {t : ℕ}
    (heq : ∀ i : Fin m, i.val < t → s₁ i = s₂ i) :
    survives L M ℓ₀ ℓ₁ r' t x s₁ ↔ survives L M ℓ₀ ℓ₁ r' t x s₂ := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    simp only [survives]
    refine and_congr (ih fun i hi => heq i (Nat.lt_succ_of_lt hi)) ?_
    split_ifs with h
    · rw [runPrefix_congr_lt L M x (fun i hi => heq i (Nat.lt_succ_of_lt hi)),
        heq ⟨t, h⟩ (Nat.lt_succ_self t)]
    · exact Iff.rfl

private theorem card_pi_split_pred [Nonempty A] {t : ℕ} (h : t < m)
    (P : (Fin m → A) → Prop) (Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ s₁ s₂ : Fin m → A, (∀ i : Fin m, i.val < t → s₁ i = s₂ i) → (P s₁ ↔ P s₂)) :
    (#{samples : Fin m → A | P samples ∧ Q (samples ⟨t, h⟩)} : ℝ) =
      (#{samples : Fin m → A | P samples} : ℝ) * ((#{a : A | Q a} : ℝ) / Fintype.card A) := by
  let e : (Fin m → A) ≃ A × ({j : Fin m // j ≠ ⟨t, h⟩} → A) :=
    Equiv.piSplitAt ⟨t, h⟩ (fun _ : Fin m => A)
  let P' : ({j : Fin m // j ≠ ⟨t, h⟩} → A) → Prop := fun rest =>
    P (e.symm (Classical.arbitrary A, rest))
  have : DecidablePred P' := fun rest => inferInstanceAs (Decidable (P _))
  have hPe : ∀ (a : A) (rest : {j : Fin m // j ≠ ⟨t, h⟩} → A),
      P (e.symm (a, rest)) ↔ P' rest := fun a rest => by
    apply hP
    intro i hi
    have hne : i ≠ ⟨t, h⟩ := fun hEq => by
      subst hEq
      exact Nat.lt_irrefl t hi
    have h1 : e (e.symm (a, rest)) = (a, rest) := e.apply_symm_apply _
    have h2 : e (e.symm (Classical.arbitrary A, rest)) = (Classical.arbitrary A, rest) :=
      e.apply_symm_apply _
    exact (congrFun (congrArg Prod.snd h1) ⟨i, hne⟩).trans
      (congrFun (congrArg Prod.snd h2) ⟨i, hne⟩).symm
  have hQ_eq : ∀ (a : A) (rest : {j : Fin m // j ≠ ⟨t, h⟩} → A),
      e.symm (a, rest) ⟨t, h⟩ = a := fun a rest =>
    congrArg Prod.fst (e.apply_symm_apply (a, rest))
  have hcard_gen : ∀ (R : A → Prop) [DecidablePred R],
      #{samples : Fin m → A | P samples ∧ R (samples ⟨t, h⟩)} =
        #{a : A | R a} * #{rest : {j : Fin m // j ≠ ⟨t, h⟩} → A | P' rest} := fun R _ => by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hPs, hRs⟩ := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      have hsym : e.symm (e s) = s := e.symm_apply_apply s
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
      · have hcur : s ⟨t, h⟩ = (e s).1 := by rw [← hQ_eq (e s).1 (e s).2, Prod.mk.eta, hsym]
        rwa [← hcur]
      · exact (hPe (e s).1 (e s).2).mp (by rwa [Prod.mk.eta, hsym])
    · intro s₁ _ s₂ _ hEq
      exact e.injective hEq
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
      · exact (hPe p.1 p.2).mpr hp.2.2
      · rw [hQ_eq p.1 p.2]
        exact hp.1.2
  have hcard1 := hcard_gen Q
  have hcard2 : #{samples : Fin m → A | P samples} =
      Fintype.card A * #{rest : {j : Fin m // j ≠ ⟨t, h⟩} → A | P' rest} := by
    have hT := hcard_gen (fun _ => True)
    have h1 : #{samples : Fin m → A | P samples ∧ True} = #{samples : Fin m → A | P samples} := by
      congr 1
      ext s
      simp
    have h2 : #{a : A | True} = Fintype.card A := by simp
    rw [h1, h2] at hT
    exact hT
  have hApos : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard1, hcard2, Nat.cast_mul, Nat.cast_mul]
  field_simp [hApos]

open Classical in
private theorem card_survives_succ_eq_sum (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {t : ℕ} (hlt : t < m) (s' : S) (x : X) :
    (#{samples : Fin m → A |
      survives L M ℓ₀ ℓ₁ r' (t + 1) x samples ∧ runPrefix L M x samples (t + 1) = s'} : ℝ) =
    ∑ s : S,
      if isSigVert L M ℓ₀ ℓ₁ r' t s ∨ isSigVal L M ℓ₀ ℓ₁ r' t s x then 0 else
        (#{samples : Fin m → A |
          (survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s) ∧
          (¬ isBadEdge L M ℓ₀ ℓ₁ r' t s (samples ⟨t, hlt⟩) ∧
            L.step ⟨t, hlt⟩ s (samples ⟨t, hlt⟩, M (samples ⟨t, hlt⟩) x) = s')} : ℝ) := by
  have hnat :
      #{samples : Fin m → A |
        survives L M ℓ₀ ℓ₁ r' (t + 1) x samples ∧ runPrefix L M x samples (t + 1) = s'} =
      ∑ s : S, #{samples : Fin m → A |
        (survives L M ℓ₀ ℓ₁ r' (t + 1) x samples ∧ runPrefix L M x samples (t + 1) = s') ∧
          runPrefix L M x samples t = s} := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext samples
      simp
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro samples h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hstop
  · have hempty : #{samples : Fin m → A |
        (survives L M ℓ₀ ℓ₁ r' (t + 1) x samples ∧ runPrefix L M x samples (t + 1) = s') ∧
          runPrefix L M x samples t = s} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro samples _ hcond
      obtain ⟨⟨hsurv, _⟩, hst⟩ := hcond
      simp only [survives, hlt, ↓reduceDIte, hst] at hsurv
      rcases hstop with h1 | h2
      · exact hsurv.2.1 h1
      · exact hsurv.2.2.1 h2
    simp [hempty]
  · push Not at hstop
    congr 2
    ext samples
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, survives,
      runPrefix, hlt, ↓reduceDIte]
    constructor
    · rintro ⟨⟨⟨hsurv, _, _, hbad⟩, hstep⟩, hst⟩
      rw [hst] at hstep hbad
      exact ⟨⟨hsurv, hst⟩, hbad, hstep⟩
    · rintro ⟨⟨hsurv, hst⟩, hbad, hstep⟩
      rw [hst]
      exact ⟨⟨⟨hsurv, hstop.1, hstop.2, hbad⟩, hstep⟩, rfl⟩

open Classical in
/-- Exact probabilistic identity: `walkMass t s x` equals the uniform fraction of `(x, samples)`
(out of `X × (Fin m → A)`) that survive layers `< t` and reach `(t, s)`. -/
private theorem walkMass_eq_card_survives [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) :
    ∀ t ≤ m, ∀ (s : S) (x : X),
      walkMass L M ℓ₀ ℓ₁ r' t s x =
        (#{samples : Fin m → A |
          survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s} : ℝ) /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro _ s x
    simp only [walkMass, survives, true_and, runPrefix]
    have hAm : (Fintype.card (Fin m → A) : ℝ) ≠ 0 := by positivity
    split_ifs with hs
    · subst hs
      simp only [Finset.filter_true, Finset.card_univ]
      field_simp [hAm]
    · have hempty : #{samples : Fin m → A | L.start = s} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _ hEq
        exact hs hEq.symm
      rw [hempty, Nat.cast_zero, zero_div]
  | succ t ih =>
    intro ht s' x
    have hlt : t < m := Nat.lt_of_succ_le ht
    rw [walkMass_succ_eq L M ℓ₀ ℓ₁ r' hlt, card_survives_succ_eq_sum L M ℓ₀ ℓ₁ r' hlt s' x,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hstop : isSigVert L M ℓ₀ ℓ₁ r' t s ∨ isSigVal L M ℓ₀ ℓ₁ r' t s x
    · have hstop' : isSigVertOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ s ∨
          isSigValOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x := hstop
      rw [ite_eq_left hstop, truncMass, truncMassOf, ite_eq_left hstop', zero_mul, zero_div]
    · have hstop' : ¬ (isSigVertOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₀ s ∨
          isSigValOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x) := hstop
      rw [ite_eq_right hstop, truncMass, truncMassOf, ite_eq_right hstop',
        ih (Nat.le_of_succ_le ht) s x]
      have hsplit := card_pi_split_pred hlt
        (fun samples => survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s)
        (fun a => ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧ L.step ⟨t, hlt⟩ s (a, M a x) = s')
        (fun s₁ s₂ heq => and_congr (survives_congr_lt L M ℓ₀ ℓ₁ r' x heq)
          (by rw [runPrefix_congr_lt L M x heq]))
      have hsplit' : (#{samples : Fin m → A |
          (survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s) ∧
          (¬ isBadEdge L M ℓ₀ ℓ₁ r' t s (samples ⟨t, hlt⟩) ∧
            L.step ⟨t, hlt⟩ s (samples ⟨t, hlt⟩, M (samples ⟨t, hlt⟩) x) = s')} : ℝ) =
          (#{samples : Fin m → A |
            survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s} : ℝ) *
            ((#{a : A | ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧
              L.step ⟨t, hlt⟩ s (a, M a x) = s'} : ℝ) / Fintype.card A) := by
        simpa only [Finset.filter_congr_decidable] using hsplit
      rw [hsplit']
      have hcard_a : (#{a : A | ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧
          L.step ⟨t, hlt⟩ s (a, M a x) = s'} : ℝ) =
          ∑ a : A, if ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a ∧ L.step ⟨t, hlt⟩ s (a, M a x) = s'
            then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hcard_a]
      ring

private theorem sum_vProb_le_one [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) {t : ℕ} (ht : t ≤ m) :
    ∑ s : S, vProb L M ℓ₀ ℓ₁ r' t s ≤ 1 := by
  classical
  have hden : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  simp only [vProb, vProbOf, walkMass_eq_card_survives L M ℓ₀ ℓ₁ r' t ht]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div]
  rw [div_le_one hden]
  have hsum : ∀ x : X,
      ∑ s : S, #{samples : Fin m → A |
        survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s} ≤
      Fintype.card (Fin m → A) := fun x => by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro samples h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)
  have hnat : ∑ x : X, ∑ s : S,
      #{samples : Fin m → A |
        survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s} ≤
      Fintype.card X * Fintype.card (Fin m → A) := by
    calc _ ≤ ∑ _x : X, Fintype.card (Fin m → A) := Finset.sum_le_sum fun x _ => hsum x
      _ = Fintype.card X * Fintype.card (Fin m → A) := by simp
  exact_mod_cast hnat

/-! #### Condition 2 (Significant Values) and Condition 3 (Bad Edges) bounds -/

open Classical in
private theorem sum_sigVal_post_le [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ)
    (t : ℕ) (s : S) (hpos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) :
    ∑ x : X, (if isSigVal L M ℓ₀ ℓ₁ r' t s x then post L M ℓ₀ ℓ₁ r' t s x else 0) ≤
      (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) := by
  have hL2 : ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x ^ 2 ≤ (2 : ℝ) ^ ℓ₀ / Fintype.card X := by
    by_contra hlt
    exact hns ⟨hpos, not_le.mp hlt⟩
  have hthr_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ₁ / Fintype.card X := by positivity
  have hmul : ((2 : ℝ) ^ ℓ₁ / Fintype.card X) *
      ∑ x : X, (if isSigVal L M ℓ₀ ℓ₁ r' t s x then post L M ℓ₀ ℓ₁ r' t s x else 0) ≤
      ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · have hp0 : 0 ≤ post L M ℓ₀ ℓ₁ r' t s x := post_nonneg L M ℓ₀ ℓ₁ r' t s x
      have hx' : (2 : ℝ) ^ ℓ₁ / Fintype.card X ≤ post L M ℓ₀ ℓ₁ r' t s x := le_of_lt hx
      rw [sq]
      exact mul_le_mul_of_nonneg_right hx' hp0
    · rw [mul_zero]
      exact sq_nonneg _
  have hdiv : ∑ x : X, (if isSigVal L M ℓ₀ ℓ₁ r' t s x then post L M ℓ₀ ℓ₁ r' t s x else 0) ≤
      ((2 : ℝ) ^ ℓ₀ / Fintype.card X) / ((2 : ℝ) ^ ℓ₁ / Fintype.card X) := by
    rw [le_div_iff₀' hthr_pos]
    exact hmul.trans hL2
  have hsimp : ((2 : ℝ) ^ ℓ₀ / Fintype.card X) / ((2 : ℝ) ^ ℓ₁ / Fintype.card X) =
      (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) := by real_log
  exact hdiv.trans_eq hsimp

private theorem sum_truncPost_ge [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ)
    (t : ℕ) (s : S) (hpos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) :
    1 - (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) ≤ ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x := by
  classical
  have hsplit : ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x +
      ∑ x : X, (if isSigVal L M ℓ₀ ℓ₁ r' t s x then post L M ℓ₀ ℓ₁ r' t s x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_post_eq_one L M ℓ₀ ℓ₁ r' t s hpos]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [truncPost, truncPostOf, isSigVal, post]
    by_cases h : isSigValOf (walkMass L M ℓ₀ ℓ₁ r' t) ℓ₁ s x <;> simp [h]
  linarith [sum_sigVal_post_le L M ℓ₀ ℓ₁ r' t s hpos hns]

private theorem l2_truncPost_div_le [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) {ℓ_def ℓ₀ ℓ₁ r' : ℝ}
    (hℓ01 : 2 ≤ ℓ₁ - ℓ₀) (hℓdef : ℓ₀ + 1 ≤ ℓ_def)
    (t : ℕ) (s : S) (hpos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) :
    let α := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x
    (3 / 4 : ℝ) ≤ α ∧
      ∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x / α) ^ 2 ≤
        (2 : ℝ) ^ (2 * (ℓ_def / 2)) / Fintype.card X := by
  intro α
  have hpow2 : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) ≤ 1 / 4 := by real_log
  have hα_ge : (3 / 4 : ℝ) ≤ α := by
    linarith [sum_truncPost_ge L M ℓ₀ ℓ₁ r' t s hpos hns]
  refine ⟨hα_ge, ?_⟩
  have hα_pos : 0 < α := by linarith
  have hL2_post : ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x ^ 2 ≤ (2 : ℝ) ^ ℓ₀ / Fintype.card X := by
    by_contra hlt
    exact hns ⟨hpos, not_le.mp hlt⟩
  have h2 : 2 * (ℓ_def / 2) = ℓ_def := by ring
  rw [h2]
  have hsq : ∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x / α) ^ 2 ≤
      (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x ^ 2) / α ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
    refine Finset.sum_le_sum fun x _ =>
      pow_le_pow_left₀ (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x)
        (truncPost_le_post L M ℓ₀ ℓ₁ r' t s x) 2
  have hα2 : (1 / 2 : ℝ) ≤ α ^ 2 := by nlinarith
  have hinv : (α ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sq_pos_of_pos hα_pos) (by norm_num)]
    linarith
  have h2' : ((2 : ℝ) ^ ℓ₀ / Fintype.card X) / α ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X := by
    real_log [hinv, hℓdef]
  exact hsq.trans ((div_le_div_of_nonneg_right hL2_post (sq_nonneg α)).trans h2')

open Classical in
private theorem card_badEdge_div_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ01 : 2 ≤ ℓ₁ - ℓ₀) (hℓdef : ℓ₀ + 1 ≤ 2 * ℓ')
    (t : ℕ) (s : S) (hpos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) :
    (#{a : A | isBadEdge L M ℓ₀ ℓ₁ r' t s a} : ℝ) / Fintype.card A ≤
      (2 : ℝ) ^ (-k') := by
  set α := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x
  obtain ⟨hα_ge, hq2⟩ := l2_truncPost_div_le L M hℓ01 hℓdef t s hpos hns
  have hα_pos : 0 < α := by linarith
  have hα_le : α ≤ 1 := by
    calc α ≤ ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x :=
          Finset.sum_le_sum fun x _ => truncPost_le_post L M ℓ₀ ℓ₁ r' t s x
      _ = 1 := sum_post_eq_one L M ℓ₀ ℓ₁ r' t s hpos
  let q : X → ℝ := fun x => truncPost L M ℓ₀ ℓ₁ r' t s x / α
  have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) hα_pos.le
  have hq1 : ∑ x, q x = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hα_pos.ne'
  have hq2' : ∑ x : X, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') / Fintype.card X := by
    simpa only [show 2 * (2 * ℓ' / 2) = 2 * ℓ' by ring] using hq2
  have hsub :
      Finset.univ.filter (fun a : A => isBadEdge L M ℓ₀ ℓ₁ r' t s a) ⊆
        Finset.univ.filter (fun a : A => (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|) := by
    intro a ha
    have hbad : (2 : ℝ) ^ (-r') < |∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * signVal (M a x)| :=
      (Finset.mem_filter.mp ha).2
    have hscale : ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * signVal (M a x) =
        α * ∑ x : X, q x * signVal (M a x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [q]
      field_simp [hα_pos.ne']
    rw [hscale, abs_mul, abs_of_pos hα_pos] at hbad
    have hle : α * |∑ x : X, q x * signVal (M a x)| ≤ |∑ x : X, q x * signVal (M a x)| :=
      mul_le_of_le_one_left (abs_nonneg _) hα_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad.le.trans hle⟩
  have hcard : (#{a : A | isBadEdge L M ℓ₀ ℓ₁ r' t s a} : ℝ) ≤
      (#{a : A | (2 : ℝ) ^ (-r') ≤ |∑ x : X, q x * signVal (M a x)|} : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)).trans (hExt q hq0 hq1 hq2')

/-! #### Exact edge identities, `L_∞` bound on incoming layers, and moment martingale -/

private theorem edgeInner_eq_half_sum (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool) (f : X → ℝ)
    (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) (hgood : ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a) :
    ∑ x : X, edgeMass L M ℓ₀ ℓ₁ r' t s a b x * f x =
      (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
        ((∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x +
          signVal b * ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)) / 2) := by
  classical
  simp only [edgeMass, hgood, not_false_eq_true, true_and]
  have hpt : ∀ x : X,
      (if M a x = b then truncMass L M ℓ₀ ℓ₁ r' t s x / Fintype.card A else 0) * f x =
        (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
          (truncPost L M ℓ₀ ℓ₁ r' t s x * f x * ((1 + signVal b * signVal (M a x)) / 2)) :=
    fun x => by
      rw [truncMass_eq_vProb_mul_truncPost L M ℓ₀ ℓ₁ r' t s x hns]
      cases M a x <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        signVal] <;> ring
  simp_rw [hpt, ← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem edgeProb_eq_half_sum (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (t : ℕ) (s : S) (a : A) (b : Bool)
    (hns : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) (hgood : ¬ isBadEdge L M ℓ₀ ℓ₁ r' t s a) :
    edgeProb L M ℓ₀ ℓ₁ r' t s a b =
      (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
        ((∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x +
          signVal b * ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * signVal (M a x)) / 2) := by
  simpa only [edgeProb, mul_one] using
    edgeInner_eq_half_sum L M ℓ₀ ℓ₁ r' t s a b (fun _ => 1) hns hgood

private theorem neg_abs_le_signVal_mul (b : Bool) (z : ℝ) : -|z| ≤ signVal b * z := by
  cases b
  · simp only [signVal_false, one_mul]
    exact neg_abs_le z
  · simp only [signVal_true, neg_one_mul]
    linarith [le_abs_self z]

private theorem post_succ_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) {ℓ₀ ℓ₁ r' : ℝ}
    (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {t : ℕ} (ht : t < m) (s' : S) (x : X) :
    post L M ℓ₀ ℓ₁ r' (t + 1) s' x ≤ 4 * (2 : ℝ) ^ ℓ₁ / Fintype.card X := by
  classical
  dsimp only [post, postOf]
  split_ifs with h0
  · positivity
  · have hpos : 0 < vProb L M ℓ₀ ℓ₁ r' (t + 1) s' :=
      lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' (t + 1) s') (Ne.symm h0)
    change walkMass L M ℓ₀ ℓ₁ r' (t + 1) s' x / vProb L M ℓ₀ ℓ₁ r' (t + 1) s' ≤ _
    rw [div_le_iff₀ hpos, walkMass_succ_eq_sum_edgeMass L M ℓ₀ ℓ₁ r' ht,
      vProb_succ_eq_sum_edgeProb L M ℓ₀ ℓ₁ r' ht, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hstep
    · by_cases hgood : isBadEdge L M ℓ₀ ℓ₁ r' t s a
      · simp [edgeMass, edgeProb, hgood]
      · by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' t s
        · simp [edgeMass, edgeProb, truncMass_eq_zero_of_isSigVert L M ℓ₀ ℓ₁ r' t s _ hsig]
        · by_cases hvp0 : vProb L M ℓ₀ ℓ₁ r' t s = 0
          · have ht0 : ∀ y, truncMass L M ℓ₀ ℓ₁ r' t s y = 0 := fun y => by
              rw [truncMass_eq_vProb_mul_truncPost L M ℓ₀ ℓ₁ r' t s y hsig, hvp0, zero_mul]
            simp [edgeMass, edgeProb, ht0]
          · have hvp_pos : 0 < vProb L M ℓ₀ ℓ₁ r' t s :=
              lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' t s) (Ne.symm hvp0)
            have hα := sum_truncPost_ge L M ℓ₀ ℓ₁ r' t s hvp_pos hsig
            have hβ : |∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y)| ≤
                (2 : ℝ) ^ (-r') := not_lt.mp hgood
            have hsb := neg_abs_le_signVal_mul b
              (∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y))
            have hlow : (1 / 4 : ℝ) ≤
                (∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y +
                  signVal b * ∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y)) / 2 := by
              linarith
            have hep_ge : (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) * (1 / 4 : ℝ) ≤
                edgeProb L M ℓ₀ ℓ₁ r' t s a b := by
              rw [edgeProb_eq_half_sum L M ℓ₀ ℓ₁ r' t s a b hsig hgood]
              exact mul_le_mul_of_nonneg_left hlow (by positivity)
            have hem_le : edgeMass L M ℓ₀ ℓ₁ r' t s a b x ≤
                (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) * ((2 : ℝ) ^ ℓ₁ / Fintype.card X) := by
              dsimp only [edgeMass]
              split_ifs
              · rw [truncMass_eq_vProb_mul_truncPost L M ℓ₀ ℓ₁ r' t s x hsig, mul_div_right_comm]
                exact mul_le_mul_of_nonneg_left (truncPost_le_bound L M ℓ₀ ℓ₁ r' t s x)
                  (by positivity)
              · positivity
            calc edgeMass L M ℓ₀ ℓ₁ r' t s a b x
                ≤ (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) * ((2 : ℝ) ^ ℓ₁ / Fintype.card X) :=
                  hem_le
              _ = (4 * (2 : ℝ) ^ ℓ₁ / Fintype.card X) *
                    ((vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) * (1 / 4 : ℝ)) := by ring
              _ ≤ (4 * (2 : ℝ) ^ ℓ₁ / Fintype.card X) * edgeProb L M ℓ₀ ℓ₁ r' t s a b :=
                  mul_le_mul_of_nonneg_left hep_ge (by positivity)
    · simp

/-- `k`-th moment progress function `Z_t(f) = ∑_s vProb(t, s) * ⟨post(t, s), f⟩ ^ k`. -/
private noncomputable def momentPot (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (f : X → ℝ) (k t : ℕ) : ℝ :=
  ∑ s : S, vProb L M ℓ₀ ℓ₁ r' t s * (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x) ^ k

private theorem momentPot_zero [Nonempty X] (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {f : X → ℝ} (hf_avg : (∑ x : X, f x) / Fintype.card X = 1) (k : ℕ) :
    momentPot L M ℓ₀ ℓ₁ r' f k 0 = 1 := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  have hvp_start : vProb L M ℓ₀ ℓ₁ r' 0 L.start = 1 := by
    simp only [vProb, vProbOf, walkMass, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact mul_one_div_cancel hXpos.ne'
  have hterm : ∀ s : S, vProb L M ℓ₀ ℓ₁ r' 0 s * (∑ x : X, post L M ℓ₀ ℓ₁ r' 0 s x * f x) ^ k =
      if s = L.start then 1 else 0 := fun s => by
    by_cases hs : s = L.start
    · subst hs
      rw [ite_eq_left rfl, hvp_start, one_mul]
      have hvp_of : vProbOf (walkMass L M ℓ₀ ℓ₁ r' 0) L.start = 1 := hvp_start
      have hinner : ∑ x : X, post L M ℓ₀ ℓ₁ r' 0 L.start x * f x = 1 := by
        simp only [post, postOf, hvp_of, one_ne_zero, ↓reduceIte, div_one]
        simp only [walkMass, ↓reduceIte, one_div_mul_eq_div, ← Finset.sum_div]
        exact hf_avg
      rw [hinner, one_pow]
    · rw [ite_eq_right hs]
      have hvp0 : vProb L M ℓ₀ ℓ₁ r' 0 s = 0 := by simp [vProb, vProbOf, walkMass, hs]
      rw [hvp0, zero_mul]
  simp [momentPot, hterm]

private theorem edge_pow_ratio_cancel {c num den : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hc : c ≠ 0) (hden : den ≠ 0) :
    (c * (num / 2)) ^ k / (c * (den / 2)) ^ (k - 1) = c * (num ^ k / (2 * den ^ (k - 1))) := by
  rw [mul_pow, mul_pow, div_pow, div_pow]
  have hck : c ^ k = c * c ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hck, h2k]
  field_simp [hc, hden]

/-- Per-edge perspective contribution `(∑ x, edgeMass(t,s,a,b,x) * f x)^k / edgeProb(t,s,a,b)^(k-1)`
(extended by `0` when `edgeProb = 0`). -/
private noncomputable def edgePotTerm (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (f : X → ℝ) (k t : ℕ) (s : S) (a : A) (b : Bool) : ℝ :=
  if edgeProb L M ℓ₀ ℓ₁ r' t s a b = 0 then 0
  else (∑ x : X, edgeMass L M ℓ₀ ℓ₁ r' t s a b x * f x) ^ k /
    edgeProb L M ℓ₀ ℓ₁ r' t s a b ^ (k - 1)

private theorem edgePotTerm_nonneg (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (k t : ℕ) (s : S) (a : A) (b : Bool) :
    0 ≤ edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b := by
  dsimp only [edgePotTerm]
  split_ifs
  · exact le_rfl
  · exact div_nonneg
      (pow_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (edgeMass_nonneg L M ℓ₀ ℓ₁ r' t s a b x) (hf0 x)) k)
      (pow_nonneg (edgeProb_nonneg L M ℓ₀ ℓ₁ r' t s a b) _)

open Classical in
private theorem momentPot_vertex_le_sum_incoming (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m) (s' : S) :
    vProb L M ℓ₀ ℓ₁ r' (t + 1) s' * (∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) s' x * f x) ^ k ≤
      ∑ e : S × A × Bool,
        if L.step ⟨t, ht⟩ e.1 e.2 = s' then
          edgePotTerm L M ℓ₀ ℓ₁ r' f k t e.1 e.2.1 e.2.2
        else 0 := by
  by_cases hvp0 : vProb L M ℓ₀ ℓ₁ r' (t + 1) s' = 0
  · rw [hvp0, zero_mul]
    exact Finset.sum_nonneg fun e _ => by
      split_ifs
      · exact edgePotTerm_nonneg L M ℓ₀ ℓ₁ r' hf0 k t e.1 e.2.1 e.2.2
      · exact le_rfl
  · have hvp_pos : 0 < vProb L M ℓ₀ ℓ₁ r' (t + 1) s' :=
      lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' (t + 1) s') (Ne.symm hvp0)
    set E := Finset.univ.filter (fun e : S × A × Bool => L.step ⟨t, ht⟩ e.1 e.2 = s')
    let pE : S × A × Bool → ℝ := fun e => edgeProb L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2
    let yE : S × A × Bool → ℝ := fun e =>
      ∑ x : X, edgeMass L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2 x * f x
    have hP_eq : ∑ e ∈ E, pE e = vProb L M ℓ₀ ℓ₁ r' (t + 1) s' := by
      rw [vProb_succ_eq_sum_edgeProb L M ℓ₀ ℓ₁ r' ht, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
    have hY_eq : ∑ e ∈ E, yE e = ∑ x : X, walkMass L M ℓ₀ ℓ₁ r' (t + 1) s' x * f x := by
      dsimp only [E, yE]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [walkMass_succ_eq_sum_edgeMass L M ℓ₀ ℓ₁ r' ht, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    have hlhs_eq :
        vProb L M ℓ₀ ℓ₁ r' (t + 1) s' * (∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) s' x * f x) ^ k =
          (∑ e ∈ E, yE e) ^ k / (∑ e ∈ E, pE e) ^ (k - 1) := by
      rw [hP_eq, hY_eq]
      have hvp0' : vProbOf (walkMass L M ℓ₀ ℓ₁ r' (t + 1)) s' ≠ 0 := hvp0
      have hpost_sum : ∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) s' x * f x =
          (∑ x : X, walkMass L M ℓ₀ ℓ₁ r' (t + 1) s' x * f x) /
            vProb L M ℓ₀ ℓ₁ r' (t + 1) s' := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [post, postOf, hvp0', ↓reduceIte, vProb]
        ring
      rw [hpost_sum, div_pow]
      have hk_eq : vProb L M ℓ₀ ℓ₁ r' (t + 1) s' ^ k =
          vProb L M ℓ₀ ℓ₁ r' (t + 1) s' * vProb L M ℓ₀ ℓ₁ r' (t + 1) s' ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      rw [hk_eq]
      field_simp [hvp0]
    rw [hlhs_eq]
    have hj := perspective_pow_sum_le E pE yE hk1
      (fun e _ => edgeProb_nonneg L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2)
      (fun e _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (edgeMass_nonneg L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2 x) (hf0 x))
      (fun e _ hpe => by
        have hzero_x : ∀ x : X, edgeMass L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2 x = 0 := fun x =>
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun y _ => edgeMass_nonneg L M ℓ₀ ℓ₁ r' t e.1 e.2.1 e.2.2 y)).mp
            hpe x (Finset.mem_univ x)
        simp [yE, hzero_x])
      (hP_eq.symm ▸ hvp_pos)
    simpa only [E, Finset.sum_filter, edgePotTerm, pE, yE] using hj

private theorem momentPot_succ_le_sum_edges (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m) :
    momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) ≤
      ∑ s : S, ∑ a : A, ∑ b : Bool, edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b := by
  classical
  calc momentPot L M ℓ₀ ℓ₁ r' f k (t + 1)
      ≤ ∑ s' : S, ∑ e : S × A × Bool,
          if L.step ⟨t, ht⟩ e.1 e.2 = s' then
            edgePotTerm L M ℓ₀ ℓ₁ r' f k t e.1 e.2.1 e.2.2
          else 0 := Finset.sum_le_sum fun s' _ =>
            momentPot_vertex_le_sum_incoming L M ℓ₀ ℓ₁ r' hf0 hk1 ht s'
    _ = ∑ e : S × A × Bool, edgePotTerm L M ℓ₀ ℓ₁ r' f k t e.1 e.2.1 e.2.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => by simp
    _ = _ := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => Fintype.sum_prod_type _

private theorem abs_sum_truncPost_mul_signVal_le (L : ReadOnceProgram m S (A × Bool))
    (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (t : ℕ) (s : S) (a : A) :
    |∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)| ≤
      ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x := by
  calc |∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)|
      ≤ ∑ x : X, |truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x := Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_signVal, mul_one,
          abs_of_nonneg (mul_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x))]

private theorem sum_bool_edgePotTerm_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) {ℓ₀ ℓ₁ r' : ℝ}
    (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) (s : S)
    (hvp_pos : 0 < vProb L M ℓ₀ ℓ₁ r' t s) (hsig : ¬ isSigVert L M ℓ₀ ℓ₁ r' t s) (a : A) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
    let D_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)
    ∑ b : Bool, edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b ≤
      (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
        (((S_u + D_u) ^ k + (S_u - D_u) ^ k) / 2 / (1 - δ) ^ (k - 1)) := by
  classical
  intro δ S_u D_u
  have h1δ_pos : 0 < 1 - δ := by
    dsimp only [δ]
    linarith
  have hDu_le : |D_u| ≤ S_u := abs_sum_truncPost_mul_signVal_le L M ℓ₀ ℓ₁ r' hf0 t s a
  by_cases hbad : isBadEdge L M ℓ₀ ℓ₁ r' t s a
  · have h0 : ∀ b, edgeProb L M ℓ₀ ℓ₁ r' t s a b = 0 := fun b => by
      simp [edgeProb, edgeMass, hbad]
    simp only [edgePotTerm, h0, ↓reduceIte, Finset.sum_const_zero]
    have hSD1 : 0 ≤ S_u + D_u := by linarith [neg_abs_le D_u, hDu_le]
    have hSD2 : 0 ≤ S_u - D_u := by linarith [le_abs_self D_u, hDu_le]
    positivity
  · have hα := sum_truncPost_ge L M ℓ₀ ℓ₁ r' t s hvp_pos hsig
    have hβ : |∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y)| ≤ (2 : ℝ) ^ (-r') :=
      not_lt.mp hbad
    have hper_b : ∀ b : Bool,
        edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b ≤
        (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
          ((S_u + signVal b * D_u) ^ k / (2 * (1 - δ) ^ (k - 1))) := fun b => by
      have hsb := neg_abs_le_signVal_mul b
        (∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y))
      have hden_b : 1 - δ ≤ ∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y +
          signVal b * ∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y) := by
        dsimp only [δ]
        linarith
      have hden_pos : 0 < ∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y +
          signVal b * ∑ y : X, truncPost L M ℓ₀ ℓ₁ r' t s y * signVal (M a y) :=
        lt_of_lt_of_le h1δ_pos hden_b
      have hep_eq := edgeProb_eq_half_sum L M ℓ₀ ℓ₁ r' t s a b hsig hbad
      have hep_pos : 0 < edgeProb L M ℓ₀ ℓ₁ r' t s a b := by
        rw [hep_eq]
        positivity
      rw [edgePotTerm, ite_eq_right hep_pos.ne', hep_eq,
        edgeInner_eq_half_sum L M ℓ₀ ℓ₁ r' t s a b f hsig hbad]
      have hc_pos : 0 < vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A := by positivity
      have hnum0 : 0 ≤ S_u + signVal b * D_u := by
        linarith [neg_abs_le_signVal_mul b D_u, hDu_le]
      rw [edge_pow_ratio_cancel hk1 hc_pos.ne' hden_pos.ne']
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      refine div_le_div_of_nonneg_left (pow_nonneg hnum0 k) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1δ_pos.le hden_b _) zero_le_two
    rw [Fintype.sum_bool]
    calc _ ≤ (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
            ((S_u + signVal true * D_u) ^ k / (2 * (1 - δ) ^ (k - 1))) +
          (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
            ((S_u + signVal false * D_u) ^ k / (2 * (1 - δ) ^ (k - 1))) :=
          add_le_add (hper_b true) (hper_b false)
      _ = (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
            (((S_u + D_u) ^ k + (S_u - D_u) ^ k) / 2 / (1 - δ) ^ (k - 1)) := by
          simp only [signVal_true, signVal_false]
          ring

private theorem l2_truncPost_mul_le [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) {ℓ_def ℓ₀ ℓ₁ r' : ℝ}
    (hℓ1_def : 2 * ℓ₁ + 3 ≤ ℓ_def) {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf_ub : ∀ x, f x ≤ 4 * (2 : ℝ) ^ ℓ₁) (t : ℕ) (s : S)
    (hSu_gt : (1 / 2 : ℝ) < ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x) :
    let S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
    ∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x * f x / S_u) ^ 2 ≤
      (2 : ℝ) ^ ℓ_def / Fintype.card X := by
  intro S_u
  have hSu_pos : 0 < S_u := by linarith
  have hpt_le : ∀ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x ≤
      4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X := fun x => by
    calc truncPost L M ℓ₀ ℓ₁ r' t s x * f x
        ≤ ((2 : ℝ) ^ ℓ₁ / Fintype.card X) * (4 * (2 : ℝ) ^ ℓ₁) :=
          mul_le_mul (truncPost_le_bound L M ℓ₀ ℓ₁ r' t s x) (hf_ub x) (hf0 x) (by positivity)
      _ = 4 * ((2 : ℝ) ^ ℓ₁ * (2 : ℝ) ^ ℓ₁) / Fintype.card X := by ring
      _ = 4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← two_mul]
  have hnum : ∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x * f x) ^ 2 ≤
      (4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X) * S_u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hpt_le x)
      (mul_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x))
  calc ∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x * f x / S_u) ^ 2
      = (∑ x : X, (truncPost L M ℓ₀ ℓ₁ r' t s x * f x) ^ 2) / S_u ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
    _ ≤ ((4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X) * S_u) / S_u ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg S_u)
    _ = (4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X) / S_u := by
        rw [sq, mul_div_mul_right _ _ hSu_pos.ne']
    _ ≤ (4 * (2 : ℝ) ^ (2 * ℓ₁) / Fintype.card X) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hSu_gt.le
    _ = (2 : ℝ) ^ (2 * ℓ₁ + 3) / Fintype.card X := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
        ring
    _ ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ1_def) (Nat.cast_nonneg _)

private theorem avg_half_add_sub_pow_le_one_of_le_half [Nonempty A]
    {S_u : ℝ} {D_u : A → ℝ} (hDu_le : ∀ a : A, |D_u a| ≤ S_u) (hsmall : S_u ≤ 1 / 2) (k : ℕ) :
    (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤ 1 := by
  have hApos : (0 : ℝ) < Fintype.card A := by positivity
  have h1 : ∀ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2 ≤ 1 := fun a => by
    have hp1 : (S_u + D_u a) ^ k ≤ 1 :=
      pow_le_one₀ (by linarith [neg_abs_le (D_u a), hDu_le a])
        (by linarith [le_abs_self (D_u a), hDu_le a])
    have hp2 : (S_u - D_u a) ^ k ≤ 1 :=
      pow_le_one₀ (by linarith [le_abs_self (D_u a), hDu_le a])
        (by linarith [neg_abs_le (D_u a), hDu_le a])
    linarith
  rw [div_le_one hApos]
  calc _ ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ => h1 a
    _ = Fintype.card A := by simp

private theorem avg_pow_one_add_bias_le_of_isL2Extractor [Nonempty A] [Nonempty X]
    {M : A → X → Bool} {k' ℓ' r' : ℝ} (hExt : IsL2Extractor M k' ℓ' r')
    {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : X, q x = 1)
    (hq2 : ∑ x : X, q x ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') / Fintype.card X) (k : ℕ) :
    (∑ a : A, (1 + |∑ x : X, q x * signVal (M a x)|) ^ k) / Fintype.card A ≤
      (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') := by
  classical
  let bias : A → ℝ := fun a => |∑ x : X, q x * signVal (M a x)|
  set B := Finset.univ.filter fun a : A => (2 : ℝ) ^ (-r') ≤ bias a
  have hApos : (0 : ℝ) < Fintype.card A := by positivity
  have hle1 : ∀ a : A, bias a ≤ 1 := fun a => by
    calc bias a ≤ ∑ x : X, |q x * signVal (M a x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, q x := Finset.sum_congr rfl fun x _ => by
            rw [abs_mul, abs_signVal, mul_one, abs_of_nonneg (hq0 x)]
      _ = 1 := hq1
  have hB_sum : ∑ a ∈ B, (1 + bias a) ^ k ≤ (B.card : ℝ) * (2 : ℝ) ^ k :=
    (Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (by positivity) (show 1 + bias a ≤ 2 by linarith [hle1 a]) k).trans_eq
      (by simp)
  have hG_sum : ∑ a ∈ Bᶜ, (1 + bias a) ^ k ≤ (Fintype.card A : ℝ) * (1 + (2 : ℝ) ^ (-r')) ^ k := by
    have hpt : ∑ a ∈ Bᶜ, (1 + bias a) ^ k ≤ (Bᶜ.card : ℝ) * (1 + (2 : ℝ) ^ (-r')) ^ k :=
      (Finset.sum_le_sum fun a ha => by
        have hlt : bias a < (2 : ℝ) ^ (-r') :=
          not_le.mp (Finset.mem_filter.not.mp (Finset.mem_compl.mp ha) ∘ fun h =>
            ⟨Finset.mem_univ a, h⟩)
        exact pow_le_pow_left₀ (by positivity)
          (show 1 + bias a ≤ 1 + (2 : ℝ) ^ (-r') by linarith) k).trans_eq (by simp)
    have hcard : (Bᶜ.card : ℝ) ≤ Fintype.card A := by exact_mod_cast Finset.card_le_univ Bᶜ
    exact hpt.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hdiv : (∑ a : A, (1 + bias a) ^ k) / Fintype.card A ≤
      (B.card : ℝ) / Fintype.card A * (2 : ℝ) ^ k + (1 + (2 : ℝ) ^ (-r')) ^ k := by
    rw [← Finset.sum_add_sum_compl B, add_div]
    refine add_le_add ?_ ?_
    · rw [← mul_div_right_comm]
      exact div_le_div_of_nonneg_right hB_sum hApos.le
    · rw [div_le_iff₀ hApos, mul_comm]
      exact hG_sum
  have hpow : (2 : ℝ) ^ (-k') * (2 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) - k') := by real_log
  exact (hdiv.trans (add_le_add (mul_le_mul_of_nonneg_right (hExt q hq0 hq1 hq2)
    (pow_nonneg zero_le_two k)) le_rfl)).trans_eq (by rw [hpow, add_comm])

private theorem avg_half_add_sub_pow_le_of_isL2Extractor [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ1_def : 2 * ℓ₁ + 3 ≤ 2 * ℓ')
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf_ub : ∀ x, f x ≤ 4 * (2 : ℝ) ^ ℓ₁)
    (k t : ℕ) (s : S) :
    let S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
    let D_u : A → ℝ := fun a => ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)
    (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
      1 + ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k := by
  intro S_u D_u
  have hApos : (0 : ℝ) < Fintype.card A := by positivity
  have hSu0 : 0 ≤ S_u := Finset.sum_nonneg fun x _ =>
    mul_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x)
  have hDu_le : ∀ a : A, |D_u a| ≤ S_u :=
    fun a => abs_sum_truncPost_mul_signVal_le L M ℓ₀ ℓ₁ r' hf0 t s a
  by_cases hsmall : S_u ≤ 1 / 2
  · linarith [avg_half_add_sub_pow_le_one_of_le_half hDu_le hsmall k,
      show 0 ≤ ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k by positivity]
  · have hSu_pos : 0 < S_u := by linarith
    let q : X → ℝ := fun x => truncPost L M ℓ₀ ℓ₁ r' t s x * f x / S_u
    have hq0 : ∀ x, 0 ≤ q x := fun x =>
      div_nonneg (mul_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x)) hSu_pos.le
    have hq1 : ∑ x : X, q x = 1 := by
      rw [← Finset.sum_div]
      exact div_self hSu_pos.ne'
    have hpt : ∀ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2 ≤
        S_u ^ k * (1 + |∑ x : X, q x * signVal (M a x)|) ^ k := fun a => by
      have hsc : D_u a = S_u * ∑ x : X, q x * signVal (M a x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [q]
        field_simp [hSu_pos.ne']
      have habs : |D_u a| = S_u * |∑ x : X, q x * signVal (M a x)| := by
        rw [hsc, abs_mul, abs_of_pos hSu_pos]
      have hp (d : ℝ) (hd : |d| = |D_u a|) :
          (S_u + d) ^ k ≤ S_u ^ k * (1 + |∑ x : X, q x * signVal (M a x)|) ^ k :=
        (pow_le_pow_left₀ (by linarith [neg_abs_le d, hDu_le a])
          (by linarith [le_abs_self d, habs]) k).trans_eq (mul_pow _ _ _)
      have h2 := hp (-D_u a) (abs_neg _)
      rw [← sub_eq_add_neg] at h2
      linarith [hp (D_u a) rfl]
    have havg := avg_pow_one_add_bias_le_of_isL2Extractor hExt hq0 hq1
      (l2_truncPost_mul_le L M hℓ1_def hf0 hf_ub t s (not_le.mp hsmall)) k
    have hbound : (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) * S_u ^ k := by
      calc _ ≤ (∑ a : A, S_u ^ k * (1 + |∑ x : X, q x * signVal (M a x)|) ^ k) / Fintype.card A :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hApos.le
        _ = S_u ^ k * ((∑ a : A, (1 + |∑ x : X, q x * signVal (M a x)|) ^ k) / Fintype.card A) := by
            rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right havg (pow_nonneg hSu0 k)
    linarith

private theorem sum_edges_from_vertex_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {ℓ₀ ℓ₁ r' C_step : ℝ}
    (hC1 : 1 ≤ C_step) (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) (t : ℕ) (s : S)
    (hAvg :
      let S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
      let D_u : A → ℝ := fun a => ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)
      (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        1 + C_step * S_u ^ k) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let R := C_step / (1 - δ) ^ (k - 1)
    ∑ a : A, ∑ b : Bool, edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b ≤
      vProb L M ℓ₀ ℓ₁ r' t s * (R + R * (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x) ^ k) := by
  classical
  intro δ R
  have h1δ_pos : 0 < 1 - δ := by
    dsimp only [δ]
    linarith
  have hR_den_pos : 0 < (1 - δ) ^ (k - 1) := pow_pos h1δ_pos _
  have hC0 : 0 ≤ C_step := by linarith
  by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' t s
  · have h0 : ∀ a b, edgeProb L M ℓ₀ ℓ₁ r' t s a b = 0 := fun a b => by
      simp [edgeProb, edgeMass, truncMass_eq_zero_of_isSigVert L M ℓ₀ ℓ₁ r' t s _ hsig]
    simp only [edgePotTerm, h0, ↓reduceIte, Finset.sum_const_zero]
    exact mul_nonneg (vProb_nonneg L M ℓ₀ ℓ₁ r' t s)
      (add_nonneg (div_nonneg hC0 hR_den_pos.le)
        (mul_nonneg (div_nonneg hC0 hR_den_pos.le)
          (pow_nonneg (Finset.sum_nonneg fun x _ =>
            mul_nonneg (post_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x)) k)))
  · by_cases hvp0 : vProb L M ℓ₀ ℓ₁ r' t s = 0
    · have h0 : ∀ a b, edgeProb L M ℓ₀ ℓ₁ r' t s a b = 0 := fun a b => by
        have ht0 : ∀ y, truncMass L M ℓ₀ ℓ₁ r' t s y = 0 := fun y => by
          rw [truncMass_eq_vProb_mul_truncPost L M ℓ₀ ℓ₁ r' t s y hsig, hvp0, zero_mul]
        simp [edgeProb, edgeMass, ht0]
      simp [edgePotTerm, h0, hvp0]
    · have hvp_pos : 0 < vProb L M ℓ₀ ℓ₁ r' t s :=
        lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' t s) (Ne.symm hvp0)
      set S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
      set D_u : A → ℝ := fun a => ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)
      have hSu0 : 0 ≤ S_u := Finset.sum_nonneg fun x _ =>
        mul_nonneg (truncPost_nonneg L M ℓ₀ ℓ₁ r' t s x) (hf0 x)
      have hSu_le : S_u ≤ ∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (truncPost_le_post L M ℓ₀ ℓ₁ r' t s x) (hf0 x)
      calc ∑ a : A, ∑ b : Bool, edgePotTerm L M ℓ₀ ℓ₁ r' f k t s a b
          ≤ ∑ a : A, (vProb L M ℓ₀ ℓ₁ r' t s / Fintype.card A) *
              (((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2 / (1 - δ) ^ (k - 1)) :=
            Finset.sum_le_sum fun a _ =>
              sum_bool_edgePotTerm_le L M hδ hf0 hk1 t s hvp_pos hsig a
        _ = vProb L M ℓ₀ ℓ₁ r' t s *
              (((∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A) /
                (1 - δ) ^ (k - 1)) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
            ring
        _ ≤ vProb L M ℓ₀ ℓ₁ r' t s *
              ((1 + C_step * S_u ^ k) / (1 - δ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hAvg hR_den_pos.le) hvp_pos.le
        _ ≤ vProb L M ℓ₀ ℓ₁ r' t s * (R + R * (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x) ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ hvp_pos.le
            have hS_pow : S_u ^ k ≤ (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x) ^ k :=
              pow_le_pow_left₀ hSu0 hSu_le k
            have hR_ge : 1 / (1 - δ) ^ (k - 1) ≤ R :=
              div_le_div_of_nonneg_right hC1 hR_den_pos.le
            have hR0 : 0 ≤ R := div_nonneg hC0 hR_den_pos.le
            rw [add_div, mul_div_right_comm]
            exact add_le_add hR_ge (mul_le_mul_of_nonneg_left hS_pow hR0)

private theorem momentPot_succ_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {ℓ₀ ℓ₁ r' C_step : ℝ}
    (hC1 : 1 ≤ C_step) (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) {k : ℕ} (hk1 : 1 ≤ k) {t : ℕ} (ht : t < m)
    (hAvg : ∀ s : S,
      let S_u := ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x
      let D_u : A → ℝ := fun a => ∑ x : X, truncPost L M ℓ₀ ℓ₁ r' t s x * f x * signVal (M a x)
      (∑ a : A, ((S_u + D_u a) ^ k + (S_u - D_u a) ^ k) / 2) / Fintype.card A ≤
        1 + C_step * S_u ^ k) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let R := C_step / (1 - δ) ^ (k - 1)
    momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) ≤ R + R * momentPot L M ℓ₀ ℓ₁ r' f k t := by
  intro δ R
  have h1δ_pos : 0 < 1 - δ := by
    dsimp only [δ]
    linarith
  have hR0 : 0 ≤ R := div_nonneg (by linarith) (pow_nonneg h1δ_pos.le _)
  calc momentPot L M ℓ₀ ℓ₁ r' f k (t + 1)
      ≤ ∑ s : S, vProb L M ℓ₀ ℓ₁ r' t s *
          (R + R * (∑ x : X, post L M ℓ₀ ℓ₁ r' t s x * f x) ^ k) :=
        (momentPot_succ_le_sum_edges L M ℓ₀ ℓ₁ r' hf0 hk1 ht).trans
          (Finset.sum_le_sum fun s _ =>
            sum_edges_from_vertex_le L hC1 hδ hf0 hk1 t s (hAvg s))
    _ = R * (∑ s : S, vProb L M ℓ₀ ℓ₁ r' t s) + R * momentPot L M ℓ₀ ℓ₁ r' f k t := by
        simp only [mul_add, Finset.sum_add_distrib, momentPot]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ R * 1 + R * momentPot L M ℓ₀ ℓ₁ r' f k t :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_vProb_le_one L M ℓ₀ ℓ₁ r' ht.le) hR0) le_rfl
    _ = R + R * momentPot L M ℓ₀ ℓ₁ r' f k t := by rw [mul_one]

private theorem one_le_momentRatio {δ C_step : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hC1 : 1 ≤ C_step) (k : ℕ) :
    1 ≤ C_step / (1 - δ) ^ (k - 1) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_le1 : (1 - δ) ^ (k - 1) ≤ 1 := pow_le_one₀ h1δ_pos.le (by linarith)
  rw [le_div_iff₀ (pow_pos h1δ_pos _)]
  linarith

private theorem one_le_l2StepConst (r' k' : ℝ) (k : ℕ) :
    1 ≤ (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') := by
  linarith [one_le_pow₀ (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-r')))
    (n := k), show (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - k') by positivity]

/-- Probability of reaching any fixed significant vertex `(t₀, s*)` (`1 ≤ t₀ ≤ m`). -/
private theorem vProb_le_of_isSigVert [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ1_def : 2 * ℓ₁ + 3 ≤ 2 * ℓ') (hℓ₀ : 0 ≤ ℓ₀)
    (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k)
    {t₀ : ℕ} (ht₀ : t₀ ≤ m) {sStar : S}
    (hsig : isSigVert L M ℓ₀ ℓ₁ r' t₀ sStar) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
    vProb L M ℓ₀ ℓ₁ r' t₀ sStar ≤ (t₀ + 1 : ℝ) * R ^ t₀ * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀) := by
  intro δ R
  rcases t₀ with _ | t
  · exact absurd hsig (not_isSigVert_zero L M hℓ₀ ℓ₁ r' sStar)
  have ht_lt : t < m := Nat.lt_of_succ_le ht₀
  let f : X → ℝ := fun x => (Fintype.card X : ℝ) * post L M ℓ₀ ℓ₁ r' (t + 1) sStar x
  have hXpos : (0 : ℝ) < Fintype.card X := by positivity
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg hXpos.le (post_nonneg L M ℓ₀ ℓ₁ r' (t + 1) sStar x)
  have hf_ub : ∀ x, f x ≤ 4 * (2 : ℝ) ^ ℓ₁ := fun x => by
    dsimp only [f]
    have h := post_succ_le L M hδ ht_lt sStar x
    calc (Fintype.card X : ℝ) * post L M ℓ₀ ℓ₁ r' (t + 1) sStar x
        ≤ (Fintype.card X : ℝ) * (4 * (2 : ℝ) ^ ℓ₁ / Fintype.card X) :=
          mul_le_mul_of_nonneg_left h hXpos.le
      _ = 4 * (2 : ℝ) ^ ℓ₁ := mul_div_cancel₀ _ hXpos.ne'
  have hf_avg : (∑ x : X, f x) / Fintype.card X = 1 := by
    simp only [f, ← Finset.mul_sum, sum_post_eq_one L M ℓ₀ ℓ₁ r' (t + 1) sStar hsig.1, mul_one]
    exact div_self hXpos.ne'
  have hR_ge1 : 1 ≤ R := one_le_momentRatio (by positivity) hδ (one_le_l2StepConst r' k' k) k
  have hZ_ub : momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) ≤ ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) :=
    recurrence_le_succ_mul_pow hR_ge1
      (momentPot_zero L M ℓ₀ ℓ₁ r' hf_avg k).le
      (fun j hj => momentPot_succ_le L (one_le_l2StepConst r' k' k) hδ hf0 hk1
        (lt_of_lt_of_le hj ht₀)
        (avg_half_add_sub_pow_le_of_isL2Extractor L hExt hℓ1_def hf0 hf_ub k j))
      (t + 1) le_rfl
  have hinner_ge : (2 : ℝ) ^ ℓ₀ ≤ ∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar x * f x := by
    have hrew : ∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar x * f x =
        (Fintype.card X : ℝ) * ∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]
      ring
    rw [hrew]
    have hgt : (2 : ℝ) ^ ℓ₀ / Fintype.card X <
        ∑ y : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar y ^ 2 := hsig.2
    rw [div_lt_iff₀ hXpos] at hgt
    linarith
  have hZ_lb : vProb L M ℓ₀ ℓ₁ r' (t + 1) sStar * (2 : ℝ) ^ ((k : ℝ) * ℓ₀) ≤
      momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) := by
    have hsingle : vProb L M ℓ₀ ℓ₁ r' (t + 1) sStar *
        (∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar x * f x) ^ k ≤
        momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) :=
      Finset.single_le_sum (fun s _ => mul_nonneg (vProb_nonneg L M ℓ₀ ℓ₁ r' (t + 1) s)
        (pow_nonneg (Finset.sum_nonneg fun x _ =>
          mul_nonneg (post_nonneg L M ℓ₀ ℓ₁ r' (t + 1) s x) (hf0 x)) k)) (Finset.mem_univ sStar)
    have hpow : (2 : ℝ) ^ ((k : ℝ) * ℓ₀) ≤
        (∑ x : X, post L M ℓ₀ ℓ₁ r' (t + 1) sStar x * f x) ^ k := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hinner_ge k
    exact (mul_le_mul_of_nonneg_left hpow hsig.1.le).trans hsingle
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * ℓ₀) := by positivity
  calc vProb L M ℓ₀ ℓ₁ r' (t + 1) sStar
      ≤ momentPot L M ℓ₀ ℓ₁ r' f k (t + 1) / (2 : ℝ) ^ ((k : ℝ) * ℓ₀) :=
        (le_div_iff₀ h2pow_pos).mpr hZ_lb
    _ ≤ ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) / (2 : ℝ) ^ ((k : ℝ) * ℓ₀) :=
        div_le_div_of_nonneg_right hZ_ub h2pow_pos.le
    _ = ((t + 1 : ℕ) + 1 : ℝ) * R ^ (t + 1) * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul]

/-! #### 4-way partition of winning walks into the master second-moment inequality -/

open Classical in
private noncomputable def winWalks [DecidableEq X] (L : ReadOnceProgram m S (A × Bool))
    (guess : S → X) (M : A → X → Bool) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => guess (runPrefix L M p.1 p.2 m) = p.1

open Classical in
private noncomputable def sigVertWalks (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    survives L M ℓ₀ ℓ₁ r' (i.val + 1) p.1 p.2 ∧
    isSigVert L M ℓ₀ ℓ₁ r' (i.val + 1) (runPrefix L M p.1 p.2 (i.val + 1))

open Classical in
private noncomputable def sigValWalks (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    survives L M ℓ₀ ℓ₁ r' i.val p.1 p.2 ∧
    ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) ∧
    isSigVal L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) p.1

open Classical in
private noncomputable def badEdgeWalks (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    survives L M ℓ₀ ℓ₁ r' i.val p.1 p.2 ∧
    ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) ∧
    ¬ isSigVal L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) p.1 ∧
    isBadEdge L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) (p.2 i)

open Classical in
private noncomputable def survWinWalks [DecidableEq X] (L : ReadOnceProgram m S (A × Bool))
    (guess : S → X) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p =>
    survives L M ℓ₀ ℓ₁ r' m p.1 p.2 ∧
    ¬ isSigVert L M ℓ₀ ℓ₁ r' m (runPrefix L M p.1 p.2 m) ∧
    guess (runPrefix L M p.1 p.2 m) = p.1

open Classical in
private theorem mem_sigVertWalks_of_isSigVert [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) {ℓ₀ ℓ₁ r' : ℝ} (hℓ₀ : 0 ≤ ℓ₀)
    {p : X × (Fin m → A)} {t : ℕ} (ht : t ≤ m)
    (hst : survives L M ℓ₀ ℓ₁ r' t p.1 p.2)
    (hsig : isSigVert L M ℓ₀ ℓ₁ r' t (runPrefix L M p.1 p.2 t)) :
    p ∈ sigVertWalks L M ℓ₀ ℓ₁ r' := by
  rcases t with _ | t'
  · exact absurd hsig (not_isSigVert_zero L M hℓ₀ ℓ₁ r' _)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t', ht⟩, hst, hsig⟩⟩

open Classical in
private theorem winWalks_subset_union [Nonempty X] [DecidableEq X]
    (L : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool)
    {ℓ₀ ℓ₁ r' : ℝ} (hℓ₀ : 0 ≤ ℓ₀) :
    winWalks L guess M ⊆
      sigVertWalks L M ℓ₀ ℓ₁ r' ∪ sigValWalks L M ℓ₀ ℓ₁ r' ∪
        badEdgeWalks L M ℓ₀ ℓ₁ r' ∪ survWinWalks L guess M ℓ₀ ℓ₁ r' := by
  intro p hp
  have hwin : guess (runPrefix L M p.1 p.2 m) = p.1 := (Finset.mem_filter.mp hp).2
  by_cases hsm : survives L M ℓ₀ ℓ₁ r' m p.1 p.2
  · by_cases hsigm : isSigVert L M ℓ₀ ℓ₁ r' m (runPrefix L M p.1 p.2 m)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_sigVertWalks_of_isSigVert L M hℓ₀ le_rfl hsm hsigm)))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, hsigm, hwin⟩)
  · have hex : ∃ t < m, survives L M ℓ₀ ℓ₁ r' t p.1 p.2 ∧
        ¬ survives L M ℓ₀ ℓ₁ r' (t + 1) p.1 p.2 := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ t ≤ m, survives L M ℓ₀ ℓ₁ r' t p.1 p.2 := by
        intro t
        induction t with
        | zero =>
          intro _
          trivial
        | succ t ih =>
          intro ht
          exact hnone t (Nat.lt_of_succ_le ht) (ih (Nat.le_of_succ_le ht))
      exact hsm (hall m le_rfl)
    obtain ⟨t, ht, hst, hnst⟩ := hex
    simp only [survives, ht, ↓reduceDIte, hst, true_and, not_and_or, not_not] at hnst
    by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' t (runPrefix L M p.1 p.2 t)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_sigVertWalks_of_isSigVert L M hℓ₀ ht.le hst hsig)))
    · by_cases hval : isSigVal L M ℓ₀ ℓ₁ r' t (runPrefix L M p.1 p.2 t) p.1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t, ht⟩, hst, hsig, hval⟩⟩)))
      · rcases hnst with h1 | h2 | hbad
        · exact absurd h1 hsig
        · exact absurd h2 hval
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t, ht⟩, hst, hsig, hval, hbad⟩⟩))

open Classical in
private theorem card_survives_reach_div_eq_vProb [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ)
    {t : ℕ} (ht : t ≤ m) (s : S) :
    (#{p : X × (Fin m → A) |
      survives L M ℓ₀ ℓ₁ r' t p.1 p.2 ∧ runPrefix L M p.1 p.2 t = s} : ℝ) /
    ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) =
      vProb L M ℓ₀ ℓ₁ r' t s := by
  simp only [vProb, vProbOf, walkMass_eq_card_survives L M ℓ₀ ℓ₁ r' t ht, ← Finset.sum_div]
  congr 1
  have hnat : #{p : X × (Fin m → A) |
      survives L M ℓ₀ ℓ₁ r' t p.1 p.2 ∧ runPrefix L M p.1 p.2 t = s} =
    ∑ x : X, #{samples : Fin m → A |
      survives L M ℓ₀ ℓ₁ r' t x samples ∧ runPrefix L M x samples t = s} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  rw [hnat, Nat.cast_sum]

open Classical in
private theorem prob_sigVertWalks_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ1_def : 2 * ℓ₁ + 3 ≤ 2 * ℓ') (hℓ₀ : 0 ≤ ℓ₀)
    (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
    ((sigVertWalks L M ℓ₀ ℓ₁ r').card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤
      (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀) := by
  intro δ R
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  have hR_ge1 : 1 ≤ R := one_le_momentRatio (by positivity) hδ (one_le_l2StepConst r' k' k) k
  have hsub : sigVertWalks L M ℓ₀ ℓ₁ r' ⊆ Finset.univ.biUnion fun i : Fin m =>
      Finset.univ.biUnion fun s : S =>
        if isSigVert L M ℓ₀ ℓ₁ r' (i.val + 1) s then
          Finset.univ.filter fun p : X × (Fin m → A) =>
            survives L M ℓ₀ ℓ₁ r' (i.val + 1) p.1 p.2 ∧ runPrefix L M p.1 p.2 (i.val + 1) = s
        else ∅ := by
    intro p hp
    obtain ⟨i, hsurv, hsig⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨runPrefix L M p.1 p.2 (i.val + 1), Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left hsig]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv, rfl⟩
  have hnat : (sigVertWalks L M ℓ₀ ℓ₁ r').card ≤ ∑ i : Fin m, ∑ s : S,
      if isSigVert L M ℓ₀ ℓ₁ r' (i.val + 1) s then
        #{p : X × (Fin m → A) |
          survives L M ℓ₀ ℓ₁ r' (i.val + 1) p.1 p.2 ∧ runPrefix L M p.1 p.2 (i.val + 1) = s}
      else 0 := by
    calc (sigVertWalks L M ℓ₀ ℓ₁ r').card
        ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun s _ => by split_ifs <;> simp)
  have hcard : ((sigVertWalks L M ℓ₀ ℓ₁ r').card : ℝ) ≤ ∑ i : Fin m, ∑ s : S,
      if isSigVert L M ℓ₀ ℓ₁ r' (i.val + 1) s then
        (#{p : X × (Fin m → A) |
          survives L M ℓ₀ ℓ₁ r' (i.val + 1) p.1 p.2 ∧ runPrefix L M p.1 p.2 (i.val + 1) = s} : ℝ)
      else 0 := by
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using (Nat.cast_le (α := ℝ)).mpr hnat
  calc ((sigVertWalks L M ℓ₀ ℓ₁ r').card : ℝ) /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ))
      ≤ ∑ i : Fin m, ∑ s : S,
          if isSigVert L M ℓ₀ ℓ₁ r' (i.val + 1) s then vProb L M ℓ₀ ℓ₁ r' (i.val + 1) s else 0 := by
        refine (div_le_div_of_nonneg_right hcard hden_pos.le).trans_eq ?_
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs
        · exact card_survives_reach_div_eq_vProb L M ℓ₀ ℓ₁ r' i.isLt s
        · exact zero_div _
    _ ≤ ∑ _i : Fin m, ∑ _s : S, ((m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
        split_ifs with hsig
        · have hv := vProb_le_of_isSigVert L hExt hℓ1_def hℓ₀ hδ hk1 i.isLt hsig
          have hle1 : ((i.val + 1 : ℕ) + 1 : ℝ) ≤ (m + 1 : ℝ) := by
            exact_mod_cast Nat.succ_le_succ i.isLt
          have hle2 : R ^ (i.val + 1) ≤ R ^ m := pow_le_pow_right₀ hR_ge1 i.isLt
          exact hv.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hle1 hle2 (by positivity) (by positivity)) (by positivity))
        · have hR0 : 0 ≤ R := by linarith
          positivity
    _ = (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

open Classical in
private theorem card_layerEvent_le (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool)
    (ℓ₀ ℓ₁ r' : ℝ) (W : Finset (X × (Fin m → A))) (E : Fin m → S → X → (Fin m → A) → Prop)
    (hW : ∀ p ∈ W, ∃ i : Fin m,
      survives L M ℓ₀ ℓ₁ r' i.val p.1 p.2 ∧
      ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) ∧
      E i (runPrefix L M p.1 p.2 i.val) p.1 p.2) :
    (W.card : ℝ) ≤ ∑ i : Fin m, ∑ s : S,
      if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then
        ∑ x : X, (#{samples : Fin m → A |
          (survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s) ∧
          E i s x samples} : ℝ)
      else 0 := by
  have hsub : W ⊆ Finset.univ.biUnion fun i : Fin m =>
      Finset.univ.biUnion fun s : S =>
        if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then
          Finset.univ.filter fun p : X × (Fin m → A) =>
            (survives L M ℓ₀ ℓ₁ r' i.val p.1 p.2 ∧ runPrefix L M p.1 p.2 i.val = s) ∧
            E i s p.1 p.2
        else ∅ := by
    intro p hp
    obtain ⟨i, hsurv, hns, hE⟩ := hW p hp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨runPrefix L M p.1 p.2 i.val, Finset.mem_univ _, ?_⟩⟩
    rw [ite_eq_left hns]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hsurv, rfl⟩, hE⟩
  have hnat : W.card ≤ ∑ i : Fin m, ∑ s : S,
      if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then
        ∑ x : X, #{samples : Fin m → A |
          (survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s) ∧
          E i s x samples}
      else 0 := by
    calc W.card
        ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun s _ => by
            by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' i.val s
            · simp [hsig]
            · simp only [hsig, not_false_eq_true, ↓reduceIte]
              rw [Finset.card_filter, Fintype.sum_prod_type]
              exact Finset.sum_le_sum fun x _ => (Finset.card_filter _ _).ge)
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using (Nat.cast_le (α := ℝ)).mpr hnat

open Classical in
private theorem sum_nonSigVert_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ)
    (F : Fin m → S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hzero : ∀ (i : Fin m) (s : S), ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s →
      vProb L M ℓ₀ ℓ₁ r' i.val s = 0 → F i s = 0)
    (hpos : ∀ (i : Fin m) (s : S), ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s →
      0 < vProb L M ℓ₀ ℓ₁ r' i.val s → F i s ≤ vProb L M ℓ₀ ℓ₁ r' i.val s * B) :
    (∑ i : Fin m, ∑ s : S, if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then F i s else 0) ≤
      (m : ℝ) * B := by
  calc (∑ i : Fin m, ∑ s : S, if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then F i s else 0)
      ≤ ∑ i : Fin m, (∑ s : S, vProb L M ℓ₀ ℓ₁ r' i.val s) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' i.val s
        · simp only [hsig, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (vProb_nonneg L M ℓ₀ ℓ₁ r' i.val s) hB
        · simp only [hsig, not_false_eq_true, ↓reduceIte]
          by_cases hvp0 : vProb L M ℓ₀ ℓ₁ r' i.val s = 0
          · rw [hzero i s hsig hvp0, hvp0, zero_mul]
          · exact hpos i s hsig
              (lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' i.val s) (Ne.symm hvp0))
    _ ≤ ∑ _i : Fin m, (1 : ℝ) * B :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (sum_vProb_le_one L M ℓ₀ ℓ₁ r' i.isLt.le) hB
    _ = (m : ℝ) * B := by simp

open Classical in
private theorem prob_layerEvent_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ)
    (W : Finset (X × (Fin m → A))) (E : Fin m → S → X → (Fin m → A) → Prop)
    (F : Fin m → S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ p ∈ W, ∃ i : Fin m,
      survives L M ℓ₀ ℓ₁ r' i.val p.1 p.2 ∧
      ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val (runPrefix L M p.1 p.2 i.val) ∧
      E i (runPrefix L M p.1 p.2 i.val) p.1 p.2)
    (hF : ∀ (i : Fin m) (s : S), ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s →
      (∑ x : X, (#{samples : Fin m → A |
          (survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s) ∧
          E i s x samples} : ℝ)) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) = F i s)
    (hzero : ∀ (i : Fin m) (s : S), ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s →
      vProb L M ℓ₀ ℓ₁ r' i.val s = 0 → F i s = 0)
    (hpos : ∀ (i : Fin m) (s : S), ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s →
      0 < vProb L M ℓ₀ ℓ₁ r' i.val s → F i s ≤ vProb L M ℓ₀ ℓ₁ r' i.val s * B) :
    (W.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤ (m : ℝ) * B := by
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  have hstep1 : (W.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤
      ∑ i : Fin m, ∑ s : S, if ¬ isSigVert L M ℓ₀ ℓ₁ r' i.val s then F i s else 0 := by
    refine (div_le_div_of_nonneg_right
      (card_layerEvent_le L M ℓ₀ ℓ₁ r' W E hW) hden_pos.le).trans_eq ?_
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' i.val s
    · simp [hsig]
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      exact hF i s hsig
  exact hstep1.trans (sum_nonSigVert_le L M ℓ₀ ℓ₁ r' F hB hzero hpos)

open Classical in
private theorem prob_sigValWalks_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) :
    ((sigValWalks L M ℓ₀ ℓ₁ r').card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤
      (m : ℝ) * (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) := by
  refine prob_layerEvent_le L M ℓ₀ ℓ₁ r' (sigValWalks L M ℓ₀ ℓ₁ r')
    (fun i s x _ => isSigVal L M ℓ₀ ℓ₁ r' i.val s x)
    (fun i s => ∑ x : X,
      if isSigVal L M ℓ₀ ℓ₁ r' i.val s x then walkMass L M ℓ₀ ℓ₁ r' i.val s x else 0)
    (by positivity) (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_ ?_
  · intro i s _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : isSigVal L M ℓ₀ ℓ₁ r' i.val s x
    · simp only [hx, and_true, ↓reduceIte]
      exact (walkMass_eq_card_survives L M ℓ₀ ℓ₁ r' i.val i.isLt.le s x).symm
    · simp [hx]
  · intro i s _ hvp0
    have hm0 : ∀ x, walkMass L M ℓ₀ ℓ₁ r' i.val s x = 0 := fun x => by
      rw [walkMass_eq_vProb_mul_post L M ℓ₀ ℓ₁ r' i.val s x, hvp0, zero_mul]
    simp [hm0]
  · intro i s hsig hvp_pos
    have hrew : (∑ x : X, if isSigVal L M ℓ₀ ℓ₁ r' i.val s x then
        walkMass L M ℓ₀ ℓ₁ r' i.val s x else 0) =
        vProb L M ℓ₀ ℓ₁ r' i.val s * ∑ x : X, if isSigVal L M ℓ₀ ℓ₁ r' i.val s x then
          post L M ℓ₀ ℓ₁ r' i.val s x else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact walkMass_eq_vProb_mul_post L M ℓ₀ ℓ₁ r' i.val s x
      · ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (sum_sigVal_post_le L M ℓ₀ ℓ₁ r' i.val s hvp_pos hsig) hvp_pos.le

open Classical in
private theorem prob_badEdgeWalks_le [Nonempty A] [Nonempty X]
    (L : ReadOnceProgram m S (A × Bool)) {M : A → X → Bool} {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ01 : 2 ≤ ℓ₁ - ℓ₀) (hℓdef : ℓ₀ + 1 ≤ 2 * ℓ') :
    ((badEdgeWalks L M ℓ₀ ℓ₁ r').card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤
      (m : ℝ) * (2 : ℝ) ^ (-k') := by
  refine prob_layerEvent_le L M ℓ₀ ℓ₁ r' (badEdgeWalks L M ℓ₀ ℓ₁ r')
    (fun i s _ samples => isBadEdge L M ℓ₀ ℓ₁ r' i.val s (samples i))
    (fun i s => vProb L M ℓ₀ ℓ₁ r' i.val s *
      ((#{a : A | isBadEdge L M ℓ₀ ℓ₁ r' i.val s a} : ℝ) / Fintype.card A))
    (by positivity)
    (fun p hp => by
      obtain ⟨i, hsurv, hns, _, hbad⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨i, hsurv, hns, hbad⟩) ?_
    (fun _ _ _ hvp0 => by rw [hvp0, zero_mul])
    (fun i s hsig hvp_pos => mul_le_mul_of_nonneg_left
      (card_badEdge_div_le L hExt hℓ01 hℓdef i.val s hvp_pos hsig) hvp_pos.le)
  intro i s _
  simp only [Finset.sum_div, vProb, vProbOf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsp := card_pi_split_pred i.isLt
    (fun samples =>
      survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s)
    (fun a => isBadEdge L M ℓ₀ ℓ₁ r' i.val s a)
    (fun s₁ s₂ heq => and_congr (survives_congr_lt L M ℓ₀ ℓ₁ r' x heq)
      (by rw [runPrefix_congr_lt L M x heq]))
  rw [Fin.eta] at hsp
  have hsp' : (#{samples : Fin m → A |
      (survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s) ∧
      isBadEdge L M ℓ₀ ℓ₁ r' i.val s (samples i)} : ℝ) =
      (#{samples : Fin m → A |
        survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s} : ℝ) *
        ((#{a : A | isBadEdge L M ℓ₀ ℓ₁ r' i.val s a} : ℝ) / Fintype.card A) := by
    simpa only [Finset.filter_congr_decidable] using hsp
  have hwm : walkMass L M ℓ₀ ℓ₁ r' i.val s x =
      (#{samples : Fin m → A |
        survives L M ℓ₀ ℓ₁ r' i.val x samples ∧ runPrefix L M x samples i.val = s} : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) := by
    simpa only [Finset.filter_congr_decidable] using
      walkMass_eq_card_survives L M ℓ₀ ℓ₁ r' i.val i.isLt.le s x
  rw [hsp', hwm]
  ring

open Classical in
private theorem card_survWinWalks_eq [DecidableEq X] (L : ReadOnceProgram m S (A × Bool))
    (guess : S → X) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) :
    ((survWinWalks L guess M ℓ₀ ℓ₁ r').card : ℝ) = ∑ s : S,
      if ¬ isSigVert L M ℓ₀ ℓ₁ r' m s then
        (#{samples : Fin m → A |
          survives L M ℓ₀ ℓ₁ r' m (guess s) samples ∧
            runPrefix L M (guess s) samples m = s} : ℝ)
      else 0 := by
  have hnat : (survWinWalks L guess M ℓ₀ ℓ₁ r').card = ∑ s : S,
      if ¬ isSigVert L M ℓ₀ ℓ₁ r' m s then
        #{samples : Fin m → A |
          survives L M ℓ₀ ℓ₁ r' m (guess s) samples ∧
            runPrefix L M (guess s) samples m = s}
      else 0 := by
    have hpart : (survWinWalks L guess M ℓ₀ ℓ₁ r').card =
        ∑ s : S, #{p ∈ survWinWalks L guess M ℓ₀ ℓ₁ r' | runPrefix L M p.1 p.2 m = s} := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' m s
    · simp only [hsig, not_true_eq_false, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hrun
      exact (Finset.mem_filter.mp hp).2.2.1 (hrun.symm ▸ hsig)
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpW, hrun⟩ := Finset.mem_filter.mp hp
        obtain ⟨hsurv, _, hwin⟩ := (Finset.mem_filter.mp hpW).2
        rw [hrun] at hwin
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin.symm ▸ hsurv, hwin.symm ▸ hrun⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 := Finset.mem_filter.mp hp₁
        have h2 := Finset.mem_filter.mp hp₂
        have hw1 := (Finset.mem_filter.mp h1.1).2.2.2
        have hw2 := (Finset.mem_filter.mp h2.1).2.2.2
        rw [h1.2] at hw1
        rw [h2.2] at hw2
        exact Prod.ext (hw1.symm.trans hw2) hEq
      · intro samples hs
        obtain ⟨hsurv, hrun⟩ := (Finset.mem_filter.mp hs).2
        refine ⟨(guess s, samples), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv, hrun.symm ▸ hsig, by rw [hrun]⟩,
            hrun⟩, rfl⟩
  rw [hnat]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

open Classical in
private theorem prob_survWinWalks_le [Nonempty A] [Nonempty X] [DecidableEq X]
    (L : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) (ℓ₀ ℓ₁ r' : ℝ) :
    ((survWinWalks L guess M ℓ₀ ℓ₁ r').card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) ≤
      (2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X) := by
  have hdiv_eq : ((survWinWalks L guess M ℓ₀ ℓ₁ r').card : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) =
      ∑ s : S, if ¬ isSigVert L M ℓ₀ ℓ₁ r' m s then
        walkMass L M ℓ₀ ℓ₁ r' m s (guess s) else 0 := by
    rw [card_survWinWalks_eq L guess M ℓ₀ ℓ₁ r', Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' m s
    · simp [hsig]
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      exact (walkMass_eq_card_survives L M ℓ₀ ℓ₁ r' m le_rfl s (guess s)).symm
  rw [hdiv_eq]
  have hper : ∀ s : S, (if ¬ isSigVert L M ℓ₀ ℓ₁ r' m s then
      walkMass L M ℓ₀ ℓ₁ r' m s (guess s) else 0) ≤
      vProb L M ℓ₀ ℓ₁ r' m s * ((2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X)) := fun s => by
    by_cases hsig : isSigVert L M ℓ₀ ℓ₁ r' m s
    · simp only [hsig, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg (vProb_nonneg L M ℓ₀ ℓ₁ r' m s) (by positivity)
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      by_cases hvp0 : vProb L M ℓ₀ ℓ₁ r' m s = 0
      · rw [walkMass_eq_vProb_mul_post L M ℓ₀ ℓ₁ r' m s (guess s), hvp0, zero_mul, zero_mul]
      · have hvp_pos : 0 < vProb L M ℓ₀ ℓ₁ r' m s :=
          lt_of_le_of_ne (vProb_nonneg L M ℓ₀ ℓ₁ r' m s) (Ne.symm hvp0)
        rw [walkMass_eq_vProb_mul_post L M ℓ₀ ℓ₁ r' m s (guess s)]
        refine mul_le_mul_of_nonneg_left ?_ hvp_pos.le
        have hL2 : ∑ x : X, post L M ℓ₀ ℓ₁ r' m s x ^ 2 ≤ (2 : ℝ) ^ ℓ₀ / Fintype.card X := by
          by_contra hlt
          exact hsig ⟨hvp_pos, not_le.mp hlt⟩
        have hsq : post L M ℓ₀ ℓ₁ r' m s (guess s) ^ 2 ≤ (2 : ℝ) ^ ℓ₀ / Fintype.card X :=
          (Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ (guess s))).trans hL2
        have hsqrt : Real.sqrt ((2 : ℝ) ^ ℓ₀ / Fintype.card X) =
            (2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 2
          ring
        rw [← hsqrt]
        exact Real.le_sqrt_of_sq_le hsq
  calc _ ≤ (∑ s : S, vProb L M ℓ₀ ℓ₁ r' m s) *
          ((2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => hper s
    _ ≤ 1 * ((2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X)) :=
        mul_le_mul_of_nonneg_right (sum_vProb_le_one L M ℓ₀ ℓ₁ r' le_rfl) (by positivity)
    _ = _ := one_mul _

private theorem succProb_le_master [Nonempty A] [Nonempty X] [DecidableEq X]
    (L : ReadOnceProgram m S (A × Bool)) (guess : S → X) {M : A → X → Bool}
    {k' ℓ' ℓ₀ ℓ₁ r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hℓ1_def : 2 * ℓ₁ + 3 ≤ 2 * ℓ')
    (hℓ₀ : 0 ≤ ℓ₀) (hℓ01 : 2 ≤ ℓ₁ - ℓ₀)
    (hδ : (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r') ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let δ := (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) + (2 : ℝ) ^ (-r')
    let R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
    learningSuccProb L guess M ≤
      (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * ℓ₀) +
      (m : ℝ) * (2 : ℝ) ^ (-(ℓ₁ - ℓ₀)) +
      (m : ℝ) * (2 : ℝ) ^ (-k') +
      (2 : ℝ) ^ (ℓ₀ / 2) / Real.sqrt (Fintype.card X) := by
  classical
  intro δ R
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  have hunion : ((winWalks L guess M).card : ℝ) ≤
      (sigVertWalks L M ℓ₀ ℓ₁ r').card + (sigValWalks L M ℓ₀ ℓ₁ r').card +
        (badEdgeWalks L M ℓ₀ ℓ₁ r').card + (survWinWalks L guess M ℓ₀ ℓ₁ r').card := by
    have hnat : (winWalks L guess M).card ≤
        (sigVertWalks L M ℓ₀ ℓ₁ r').card + (sigValWalks L M ℓ₀ ℓ₁ r').card +
          (badEdgeWalks L M ℓ₀ ℓ₁ r').card + (survWinWalks L guess M ℓ₀ ℓ₁ r').card := by
      calc (winWalks L guess M).card
          ≤ (sigVertWalks L M ℓ₀ ℓ₁ r' ∪ sigValWalks L M ℓ₀ ℓ₁ r' ∪
              badEdgeWalks L M ℓ₀ ℓ₁ r' ∪ survWinWalks L guess M ℓ₀ ℓ₁ r').card :=
            Finset.card_le_card (winWalks_subset_union L guess M hℓ₀)
        _ ≤ (sigVertWalks L M ℓ₀ ℓ₁ r' ∪ sigValWalks L M ℓ₀ ℓ₁ r' ∪
              badEdgeWalks L M ℓ₀ ℓ₁ r').card + (survWinWalks L guess M ℓ₀ ℓ₁ r').card :=
            Finset.card_union_le _ _
        _ ≤ (sigVertWalks L M ℓ₀ ℓ₁ r' ∪ sigValWalks L M ℓ₀ ℓ₁ r').card +
              (badEdgeWalks L M ℓ₀ ℓ₁ r').card + (survWinWalks L guess M ℓ₀ ℓ₁ r').card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    exact_mod_cast hnat
  have hwin_eq :
      Finset.univ.filter (fun p : X × (Fin m → A) =>
        guess (L.finalState fun i => (p.2 i, M (p.2 i) p.1)) = p.1) = winWalks L guess M := by
    ext p
    simp only [winWalks, Finset.mem_filter, Finset.mem_univ, true_and, runPrefix_self]
  unfold learningSuccProb
  rw [hwin_eq, Fintype.card_prod, Nat.cast_mul]
  calc ((winWalks L guess M).card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ))
      ≤ ((sigVertWalks L M ℓ₀ ℓ₁ r').card + (sigValWalks L M ℓ₀ ℓ₁ r').card +
          (badEdgeWalks L M ℓ₀ ℓ₁ r').card + (survWinWalks L guess M ℓ₀ ℓ₁ r').card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) :=
        div_le_div_of_nonneg_right hunion hden_pos.le
    _ = (sigVertWalks L M ℓ₀ ℓ₁ r').card /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) +
        (sigValWalks L M ℓ₀ ℓ₁ r').card /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) +
        (badEdgeWalks L M ℓ₀ ℓ₁ r').card /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) +
        (survWinWalks L guess M ℓ₀ ℓ₁ r').card /
          ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add
        (prob_sigVertWalks_le L hExt hℓ1_def hℓ₀ hδ hk1)
        (prob_sigValWalks_le L M ℓ₀ ℓ₁ r'))
        (prob_badEdgeWalks_le L hExt hℓ01 (by linarith)))
        (prob_survWinWalks_le L guess M ℓ₀ ℓ₁ r')

end MassRecursion

end TruncatedWalk

/-! ### Part 4: Three-parameter `L₂`-extractor, second-moment, and parity-learning lower bounds -/

private theorem momentRatio_l2_pow_le_two_pow_two_mul {m k : ℕ} {k' r' r δ : ℝ}
    (hk3 : 3 ≤ k) (hr2 : 2 ≤ r) (hr_r' : 2 * r ≤ r') (hk_gap : (k : ℝ) - k' ≤ -(2 * r))
    (hδ0 : 0 ≤ δ) (hδ_bound : δ ≤ 2 * (2 : ℝ) ^ (-(2 * r))) (hm : (m : ℝ) ≤ (2 : ℝ) ^ r) :
    (((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)) ^ m ≤
      (2 : ℝ) ^ (2 * (k : ℝ)) := by
  set ε : ℝ := (2 : ℝ) ^ (-(2 * r))
  set R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
  have hε0 : 0 ≤ ε := by positivity
  have h2r_le : (2 : ℝ) ^ (-(2 * r)) ≤ 1 / 16 := by real_log
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hR0 : 0 ≤ R := div_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hnum : (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') ≤
      Real.exp ((4 / 3 : ℝ) * (k : ℝ) * ε) := by
    have hpow_le : (1 + (2 : ℝ) ^ (-r')) ^ k ≤ (1 + ε) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))) k
    have htail : (2 : ℝ) ^ ((k : ℝ) - k') ≤ ε :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_gap
    have hcomb : (1 + ε) ^ k + ε ≤ (1 + ε) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε) (n := k)]
    have hexp1 : (1 + ε) ^ (k + 1) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * ε) :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) _).trans_eq
        (Real.exp_natCast_mul _ _).symm
    refine (add_le_add hpow_le htail).trans (hcomb.trans (hexp1.trans (Real.exp_le_exp.mpr ?_)))
    cast_nlinarith
  have hinv : ((1 - δ) ^ (k - 1))⁻¹ ≤ Real.exp ((8 / 3 : ℝ) * (k : ℝ) * ε) :=
    (inv_one_sub_pow_le_exp hδ0 (by norm_num : (1 : ℝ) ≤ 4 / 3) (by linarith) (k - 1)).trans
      (Real.exp_le_exp.mpr (by cast_nlinarith [Nat.sub_le k 1]))
  have hR_exp : R ≤ Real.exp (4 * (k : ℝ) * ε) :=
    ((div_eq_mul_inv _ _).trans_le (mul_le_mul hnum hinv
      (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (by positivity))).trans_eq
      ((Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring)))
  have hRm_exp : R ^ m ≤ Real.exp ((m : ℝ) * (4 * (k : ℝ) * ε)) :=
    (pow_le_pow_left₀ hR0 hR_exp m).trans_eq (Real.exp_natCast_mul _ _).symm
  have hexp_le : (m : ℝ) * (4 * (k : ℝ) * ε) ≤ (k : ℝ) := by
    have h4r : 4 * (2 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * r)) ≤ 1 := by real_log
    have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 * (k : ℝ) * ε by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4r (Nat.cast_nonneg k)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hRm_exp.trans (Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9]))

private theorem sigVertTerm_l2_le {m k : ℕ} {S : Type*} [Fintype S] {k' ℓ' c γ r R : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hcγ : c < γ ^ 2)
    (hk' : 4 / (γ ^ 2 - c) ≤ k') (hℓ' : 4 / (γ ^ 2 - c) ≤ ℓ')
    (hr_k' : 2 * r ≤ (1 - γ) * k') (hγℓ : 2 < γ * ℓ')
    (hk_gt : γ * k' - 1 < (k : ℝ)) (hm : (m : ℝ) ≤ (2 : ℝ) ^ r)
    (hS : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ'))
    (hR0 : 0 ≤ R) (hRm : R ^ m ≤ (2 : ℝ) ^ (2 * (k : ℝ))) :
    (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) ≤
      (2 : ℝ) ^ (-r) := by
  rcases m with _ | m'
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hgap_pos : 0 < γ ^ 2 - c := by linarith
  have hk'_pos : 0 < k' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hk'
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hℓ'
  have hm_sq : ((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * r) := by
    have hcast : ((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ) ≤ 2 * ((m' + 1 : ℕ) : ℝ) ^ 2 := by
      cast_nlinarith
    exact hcast.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) zero_le_two).trans_eq (by real_log))
  have hprod_le :
      ((m' + 1 : ℕ) : ℝ) * Fintype.card S * ((m' + 1 : ℕ) + 1 : ℝ) * R ^ (m' + 1) *
        (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) ≤
      (2 : ℝ) ^ (2 * r + 1 + c * k' * ℓ' + 2 * (k : ℝ) - (k : ℝ) * (γ * ℓ')) := by
    calc _ = (((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ)) * (Fintype.card S : ℝ) *
              R ^ (m' + 1) * (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) := by ring
      _ ≤ (2 * (2 : ℝ) ^ (2 * r)) * (2 : ℝ) ^ (c * k' * ℓ') * (2 : ℝ) ^ (2 * (k : ℝ)) *
            (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) := by
          have hRm0 : 0 ≤ R ^ (m' + 1) := pow_nonneg hR0 _
          gcongr
      _ = _ := by real_log
  have hexp_le : 2 * r + 1 + c * k' * ℓ' + 2 * (k : ℝ) - (k : ℝ) * (γ * ℓ') ≤ -r := by
    have hk_prod := mul_le_mul_of_nonneg_right hk_gt.le (show 0 ≤ γ * ℓ' - 2 by linarith)
    have hgap_k' := (div_le_iff₀ hgap_pos).mp hk'
    have hgap_ℓ' := (div_le_iff₀ hgap_pos).mp hℓ'
    nlinarith [mul_nonneg hk'_pos.le hℓ'_pos.le]
  exact hprod_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

/-- **Three-parameter `L₂`-extractor memory-sample lower bound** ([GargRazTal2018, Theorem 1]):
for any `(k', ℓ')`-`L₂`-extractor `M : A → X → Bool` with error `2 ^ (-r')`
(`IsL2Extractor M k' ℓ' r'`), any `0 < γ` and `c < γ ^ 2` (covering the full
`1 / 100 < c < 2 / 3`, `3 * c / 2 < γ ^ 2 < 1` range of [GargRazTal2018, Theorem 1] and extending
up to `c < 1` via the `L_∞` incoming-layer bound), any `k', ℓ' ≥ 4 / (γ ^ 2 - c)`, and any
exponent `r : ℝ` satisfying `2 * r ≤ r'`, `2 * r ≤ (1 - γ) * k'`, and `2 * r + 2 ≤ (1 - γ) * ℓ'`,
every `ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X`, sample length
`m ≤ 2 ^ r`, and width `Fintype.card S ≤ 2 ^ (c * k' * ℓ')` achieves success probability at most
`4 * 2 ^ (-r)`.

In particular, setting `r := min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))`
recovers memory `Ω(k' * ℓ')` or `2 ^ Ω(r)` samples even when `k' ≫ ℓ'` or `k' ≫ r'`.
The size bound `2 ^ (2 * ℓ') < |X|` (stronger than `ℓ' ≤ log₂ |X|`) is inferred automatically
via `IsL2Extractor.two_pow_two_mul_lt_card`, and `γ < 1` follows from `2 * r ≤ (1 - γ) * k'`
whenever the bound is non-trivial (`2 < r`).

Model scope: learners are fixed-length `ReadOnceProgram`s that read all `m` samples, with no
early-halting leaves. A length-`≤ m`, width-`d` branching program in the sense of
[GargRazTal2018, Definition 2.3] embeds after carrying its early leaves forward to layer `m`, which
can raise the width to at most `(m + 1) * d`, that is, by at most `log₂ (m + 1)` bits of memory. -/
theorem learningSuccProb_le_of_isL2Extractor {m : ℕ} {S A X : Type*}
    [Fintype S] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    {M : A → X → Bool} {k' ℓ' r' c γ r : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r')
    (hγ0 : 0 < γ) (hcγ : c < γ ^ 2)
    (hk' : 4 / (γ ^ 2 - c) ≤ k') (hℓ' : 4 / (γ ^ 2 - c) ≤ ℓ')
    (hr_r' : 2 * r ≤ r') (hr_k' : 2 * r ≤ (1 - γ) * k') (hr_ℓ' : 2 * r + 2 ≤ (1 - γ) * ℓ')
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ r)
    (hS : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ')) :
    learningSuccProb P guess M ≤ 4 * (2 : ℝ) ^ (-r) := by
  by_cases hr2 : r ≤ 2
  · exact (learningSuccProb_le_one P guess M).trans (by real_log)
  have hr_gt2 : 2 < r := not_le.mp hr2
  have hgap_pos : 0 < γ ^ 2 - c := by linarith
  have hk'_pos : 0 < k' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hk'
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hℓ'
  have hγ1 : γ < 1 := by nlinarith
  have hc0 : 0 ≤ c := by
    by_contra hcneg
    have : Nonempty S := ⟨P.start⟩
    have hS1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
    have hlt1 : (2 : ℝ) ^ (c * k' * ℓ') < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.mp hcneg) hk'_pos) hℓ'_pos)
    linarith
  have hγk' : 4 < γ * k' := by nlinarith [(div_le_iff₀ hgap_pos).mp hk']
  have hγℓ' : 4 < γ * ℓ' := by nlinarith [(div_le_iff₀ hgap_pos).mp hℓ']
  set k : ℕ := Nat.floor (γ * k')
  have hk_le : (k : ℝ) ≤ γ * k' := Nat.floor_le (by linarith)
  have hk_gt : γ * k' - 1 < (k : ℝ) := Nat.sub_one_lt_floor (γ * k')
  have hk4 : 4 ≤ k := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hγk'.le)
  set δ := (2 : ℝ) ^ (-(γ * ℓ' + 2 * r - γ * ℓ')) + (2 : ℝ) ^ (-r')
  have hδ_le : δ ≤ 2 * (2 : ℝ) ^ (-(2 * r)) := by
    have h1 : (2 : ℝ) ^ (-(γ * ℓ' + 2 * r - γ * ℓ')) = (2 : ℝ) ^ (-(2 * r)) := by ring_nf
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -r' ≤ -(2 * r))]
  have hδ : δ ≤ 1 / 2 := by linarith [show (2 : ℝ) ^ (-(2 * r)) ≤ 1 / 16 by real_log]
  have hmaster := succProb_le_master P guess hExt (ℓ₀ := γ * ℓ') (ℓ₁ := γ * ℓ' + 2 * r)
    (by linarith) (by linarith) (by linarith) hδ (by omega : 1 ≤ k)
  set R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
  have hRm : R ^ m ≤ (2 : ℝ) ^ (2 * (k : ℝ)) :=
    momentRatio_l2_pow_le_two_pow_two_mul (by omega) hr_gt2.le hr_r' (by nlinarith)
      (by positivity) hδ_le hm
  have hT1 := sigVertTerm_l2_le hγ0 hγ1 hcγ hk' hℓ' hr_k' (by linarith) hk_gt hm hS
    (div_nonneg (by positivity) (pow_nonneg (by linarith) _)) hRm
  have hT2 : (m : ℝ) * (2 : ℝ) ^ (-(γ * ℓ' + 2 * r - γ * ℓ')) ≤ (2 : ℝ) ^ (-r) := by
    rw [show -(γ * ℓ' + 2 * r - γ * ℓ') = -(2 * r) by ring]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by real_log)
  have hT3 : (m : ℝ) * (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ (-r) :=
    (mul_le_mul hm (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith : -k' ≤ -(2 * r)))
      (by positivity) (by positivity)).trans_eq (by real_log)
  have hT4 : (2 : ℝ) ^ (γ * ℓ' / 2) / Real.sqrt (Fintype.card X) ≤ (2 : ℝ) ^ (-r) := by
    have hsqrt : (2 : ℝ) ^ ℓ' ≤ Real.sqrt (Fintype.card X) :=
      Real.le_sqrt_of_sq_le ((by real_log : ((2 : ℝ) ^ ℓ') ^ 2 = (2 : ℝ) ^ (2 * ℓ')).le.trans
        (hExt.two_pow_two_mul_lt_card hk'_pos (by linarith)).le)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt).trans
      (by real_log [hr_ℓ', hℓ'_pos, hγ0])
  linarith

private theorem parityLearning_lt_twenty_le {n m : ℕ} {S : Type*} [Fintype S]
    (hn20 : n < 20) (P : ReadOnceProgram m S (BitString n × Bool)) (guess : S → BitString n)
    (hS_lt : (Fintype.card S : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400)) :
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-(n : ℝ) / 40) := by
  have hsq_lt : (n : ℝ) ^ 2 / 400 < 1 := by
    have hn_lt : (n : ℝ) < 20 := by cast_linarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h2_lt : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) < 2 := by real_log
  have hS_le1 : Fintype.card S ≤ 1 := by
    have hlt2 : Fintype.card S < 2 := by exact_mod_cast (hS_lt.trans h2_lt)
    omega
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS_le1
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have hle := learningSuccProb_le_inv_card_of_subsingleton P guess (fun a x => a ⬝ᵥ x)
  rw [hcard, one_div, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hle
  exact hle.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith))

private theorem parityLearning_small_n_le {n m : ℕ} {S : Type*}
    (hn : 20 ≤ n) (hn100 : n < 100) (P : ReadOnceProgram m S (BitString n × Bool))
    (guess : S → BitString n) (hm_lt : (m : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 40)) :
    learningSuccProb P guess (fun a x => a ⬝ᵥ x) ≤ (2 : ℝ) ^ (-(n : ℝ) / 40) := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  have h25 : (2 : ℝ) ^ ((n : ℝ) / 40) < (2 : ℝ) ^ (5 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by cast_linarith)
  have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hm6 : (m : ℝ) < 6 := hm_lt.trans (h25.trans (by nlinarith))
  have hm_le5 : m ≤ 5 := by
    have : m < 6 := by exact_mod_cast hm6
    omega
  have hqb := learningSuccProb_le_two_pow_div_card P guess (fun a x => a ⬝ᵥ x)
  rw [hcard, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)] at hqb
  exact hqb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by cast_linarith))

/-- **Parity learning `Ω(n²)`-memory vs. `2 ^ Ω(n)`-sample lower bound** (fixed-constant
specialization `c = 1 / 400`, `α = 1 / 40` of [Raz2018, Theorem 1]): for every `n : ℕ`, any
sample-alphabet read-once branching program `P : ReadOnceProgram m S (BitString n × Bool)` with
final-state decoder `guess : S → BitString n` learning `BitString` inner product modulo two with
success probability strictly greater than `2 ^ (-n / 40)` satisfies either
`Fintype.card S ≥ 2 ^ (n ^ 2 / 400)` (`Ω(n²)` bits of memory) or `m ≥ 2 ^ (n / 40)` samples. -/
theorem parityLearning_memory_sample_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (P : ReadOnceProgram m S (BitString n × Bool)) (guess : S → BitString n)
    (hsucc : (2 : ℝ) ^ (-(n : ℝ) / 40) < learningSuccProb P guess (fun a x => a ⬝ᵥ x)) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) ≤ Fintype.card S ∨ (2 : ℝ) ^ ((n : ℝ) / 40) ≤ m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hS_lt, hm_lt⟩ := hcon
  by_cases hn20 : n < 20
  · linarith [parityLearning_lt_twenty_le hn20 P guess hS_lt]
  by_cases hn100 : n < 100
  · linarith [parityLearning_small_n_le (not_lt.mp hn20) hn100 P guess hm_lt]
  · have hn_ge : (100 : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn100
    have hExt : IsL2Extractor (fun a x : BitString n => a ⬝ᵥ x) (n / 4) (n / 4) (n / 8) := by
      have h := (isSecondMomentExtractor_dotProduct n (1 / 2)).toL2Extractor (n / 8)
      rwa [show 2 * ((1 - 1 / 2) * (n : ℝ) / 2 - n / 8) = n / 4 by ring,
        show 1 / 2 * (n : ℝ) / 2 = n / 4 by ring] at h
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 40 + 2) :=
      hm_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hS' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (1 / 16 * ((n : ℝ) / 4) * ((n : ℝ) / 4)) :=
      hS_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hgap : (4 : ℝ) / ((1 / 2) ^ 2 - 1 / 16) ≤ n / 4 := by
      norm_num
      linarith
    have hbd := learningSuccProb_le_of_isL2Extractor hExt (γ := 1 / 2) (c := 1 / 16)
      (by norm_num) (by norm_num) hgap hgap (by linarith) (by linarith) (by linarith)
      P guess hm' hS'
    have heq : 4 * (2 : ℝ) ^ (-((n : ℝ) / 40 + 2)) = (2 : ℝ) ^ (-(n : ℝ) / 40) := by real_log
    linarith

/-! ### Part 5: Bit-by-bit `ReadOnceProgram` specialization via `ReadOnceProgram.blocks` -/

/-- Canonical `(n + 1)`-bit encoding of one labeled parity sample `(a, b) : BitString n × Bool`:
the `n` bits of `a` followed by the label bit `b`. -/
@[expose] def encodeSample {n : ℕ} (a : BitString n) (b : Bool) : BitString (n + 1) :=
  Fin.snoc a b

/-- Canonical `(m * (n + 1))`-bit stream encoding `m` sequential labeled samples
`(samples j, M (samples j) x)` for a `ReadOnceProgram (m * (n + 1)) S Bool`. -/
@[expose] def encodeSampleStream {n m : ℕ} (M : BitString n → BitString n → Bool)
    (x : BitString n) (samples : Fin m → BitString n) : BitString (m * (n + 1)) :=
  BitString.blocksEquiv.symm fun j => encodeSample (samples j) (M (samples j) x)

/-- Regroup a bit-by-bit `ReadOnceProgram (m * (n + 1)) S Bool` into a sample-alphabet
`ReadOnceProgram m S (BitString n × Bool)` of identical width via `ReadOnceProgram.blocks`. -/
private def ofBitStream {n m : ℕ} {S : Type*}
    (P : ReadOnceProgram (m * (n + 1)) S Bool) :
    ReadOnceProgram m S (BitString n × Bool) where
  start := P.blocks.start
  step i s ab := P.blocks.step i s (encodeSample ab.1 ab.2)
  accept := P.blocks.accept

private theorem finalState_ofBitStream {n m : ℕ} {S : Type*}
    (P : ReadOnceProgram (m * (n + 1)) S Bool) (M : BitString n → BitString n → Bool)
    (x : BitString n) (samples : Fin m → BitString n) :
    (ofBitStream P).finalState (fun j => (samples j, M (samples j) x)) =
      P.finalState (encodeSampleStream M x samples) := by
  rw [encodeSampleStream, ← P.finalState_blocks]
  rfl

/-- **Bit-by-bit `ReadOnceProgram` parity-learning lower bound** (fixed-constant specialization
`c = 1 / 400`, `α = 1 / 40` of [Raz2018, Theorem 1] via `ReadOnceProgram.blocks`): for every
`n : ℕ`, any bit-alphabet `ReadOnceProgram (m * (n + 1)) S Bool` whose final state decodes via
`guess : S → BitString n` to recover a uniformly random secret `x : BitString n` from
`encodeSampleStream (· ⬝ᵥ ·) x samples` with probability `> 2 ^ (-n / 40)` satisfies either
`Fintype.card S ≥ 2 ^ (n ^ 2 / 400)` or `m ≥ 2 ^ (n / 40)`. -/
theorem readOnceProgram_parityLearning_lower_bound {n m : ℕ} {S : Type*} [Fintype S]
    (P : ReadOnceProgram (m * (n + 1)) S Bool) (guess : S → BitString n)
    (hsucc : (2 : ℝ) ^ (-(n : ℝ) / 40) <
      (#{p : BitString n × (Fin m → BitString n) |
        guess (P.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1} : ℝ) /
      (Fintype.card (BitString n × (Fin m → BitString n)) : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 400) ≤ Fintype.card S ∨ (2 : ℝ) ^ ((n : ℝ) / 40) ≤ m := by
  have hset :
      Finset.univ.filter (fun p : BitString n × (Fin m → BitString n) =>
        guess ((ofBitStream P).finalState fun i => (p.2 i, p.2 i ⬝ᵥ p.1)) = p.1) =
      Finset.univ.filter (fun p : BitString n × (Fin m → BitString n) =>
        guess (P.finalState (encodeSampleStream (fun a x => a ⬝ᵥ x) p.1 p.2)) = p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finalState_ofBitStream]
  have hsucc' : (2 : ℝ) ^ (-(n : ℝ) / 40) <
      learningSuccProb (ofBitStream P) guess (fun a x => a ⬝ᵥ x) := by
    unfold learningSuccProb
    rwa [hset]
  exact parityLearning_memory_sample_lower_bound (ofBitStream P) guess hsucc'

end Cslib.BranchingPrograms.Learning
