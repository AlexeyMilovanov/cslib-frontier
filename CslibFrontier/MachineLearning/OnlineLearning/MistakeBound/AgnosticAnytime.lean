/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AdaptiveAdversary
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticSharp
import CslibFrontier.MachineLearning.OnlineLearning.DoublingTrick
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime agnostic online learning and adaptive-adversary instantiations

Building on the sharp fixed-horizon learners (`MistakeBound.AgnosticSharp`) and adaptive-adversary
transfer (`MistakeBound.AdaptiveAdversary`), this module constructs unknown-horizon anytime
agnostic learners via the geometric doubling trick and instantiates the adaptive-adversary regret
bounds for both fixed-horizon and anytime learners ([BenDavidPalShalevShwartz2009, §6];
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]):

1. **Unknown-horizon doubling trick** (`doublingLearner`, `agnosticFiniteAnytime`,
   `agnosticSOAAnytime`): partitioning rounds `t = 0, 1, 2, …` into epochs `k = Nat.log 2 (t + 1)`
   of length `2 ^ k` starting at `2 ^ k - 1` turns any horizon-tuned learner family with regret
   `A B * √B` (for a monotone rate `A`) into a single horizon-free learner with regret
   `(2 + √2) * A T * √T` for every `T = S.length` (`expectedMistakes_doublingLearner_le`). This
   yields anytime regret `(√2 + 1) √(T log |C|)` for finite classes
   (`expectedMistakes_agnosticFiniteAnytime_le`) and `(√2 + 1) √(T d log (T + 1))` for classes of
   Littlestone dimension at most `d` (`expectedMistakes_agnosticSOAAnytime_le`).
2. **Adaptive-adversary instantiations**: applying `adaptive_regret_le_of_oblivious` transfers the
   fixed-horizon (`agnosticFinite`, `agnosticSOASharp`) and anytime (`agnosticFiniteAnytime`,
   `agnosticSOAAnytime`) bounds without constant loss to arbitrary adaptive adversaries.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.doublingLearner`: the doubling-trick
  meta-learner for unknown horizons.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticFiniteAnytime`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.agnosticSOAAnytime`: horizon-free anytime
  agnostic learners.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_doublingLearner_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticFiniteAnytime_le`,
  `Cslib.MachineLearning.OnlineLearning.MistakeBound.expectedMistakes_agnosticSOAAnytime_le`:
  unknown-horizon anytime regret bounds via doubling.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.adaptive_expectedMistakes_agnosticFinite_le`,
  `adaptive_expectedMistakes_agnosticFiniteAnytime_le`,
  `adaptive_expectedMistakes_agnosticSOASharp_le`,
  `adaptive_expectedMistakes_agnosticSOAAnytime_le`: adaptive-adversary instantiations for all four
  learners.

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)
open Finset
open scoped BigOperators

variable {α : Type*}

/-! ### Doubling trick for unknown horizons -/

section DoublingTrick

/-- **Doubling-trick meta-learner** for unknown horizons [BenDavidPalShalevShwartz2009, §6]
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]: partitions rounds
`t = 0, 1, 2, …` into epochs `k = Nat.log 2 (t + 1)` of length `2 ^ k` starting at `2 ^ k - 1`,
running `L (2 ^ k)` fresh on the current epoch's history `h.drop (2 ^ k - 1)`. -/
noncomputable def doublingLearner (L : ℕ → RandomizedLearner α) :
    RandomizedLearner α := fun h x =>
  let k := Nat.log 2 (h.length + 1)
  L (2 ^ k) (h.drop (2 ^ k - 1)) x

/-- On any history `h` whose length lies in epoch `k` (`2 ^ k - 1 ≤ h.length < 2 ^ (k + 1) - 1`),
`doublingLearner L` evaluates `L (2 ^ k)` on the current epoch's history `h.drop (2 ^ k - 1)`. -/
theorem doublingLearner_epoch (L : ℕ → RandomizedLearner α) {k : ℕ}
    {h : List (α × Bool)} (hlo : 2 ^ k - 1 ≤ h.length) (hhi : h.length < 2 ^ (k + 1) - 1)
    (x : α) :
    doublingLearner L h x = L (2 ^ k) (h.drop (2 ^ k - 1)) x := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hr : h.length - (2 ^ k - 1) < 2 ^ k := by
    rw [pow_succ] at hhi
    omega
  have hlog : Nat.log 2 (h.length + 1) = k := by
    simpa only [Nat.add_sub_of_le hlo] using Experts.epoch_log_eq hr
  simp only [doublingLearner, hlog]

private def epochSlice (S : List (α × Bool)) (k : ℕ) : List (α × Bool) :=
  (S.drop (2 ^ k - 1)).take (2 ^ k)

private theorem length_epochSlice_le (S : List (α × Bool)) (k : ℕ) :
    (epochSlice S k).length ≤ 2 ^ k := by
  simp [epochSlice]

private theorem sum_range_eq_sum_epochSlice {M : Type*} [AddCommMonoid M]
    (S : List (α × Bool)) (hS : 0 < S.length) (f : ℕ → M) :
    ∑ t ∈ range S.length, f t =
      ∑ k ∈ range (Nat.log 2 S.length + 1),
        ∑ j ∈ range (epochSlice S k).length, f (2 ^ k - 1 + j) := by
  set K := Nat.log 2 S.length
  have h2K : 2 ^ K ≤ S.length := Nat.pow_log_le_self 2 hS.ne'
  have hlt : S.length < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self one_lt_two S.length
  have hpowK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hstart : 2 ^ K - 1 ≤ S.length := by omega
  set r := S.length - (2 ^ K - 1)
  have hr : r ≤ 2 ^ K := by
    rw [pow_succ] at hlt
    omega
  have hlen_lt : ∀ k ∈ range K, (epochSlice S k).length = 2 ^ k := fun k hk => by
    have hk' : k < K := mem_range.mp hk
    have hpow : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk'
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ] at hpow
    simp only [epochSlice, List.length_take, List.length_drop]
    omega
  have hlen_K : (epochSlice S K).length = r := by
    simp only [epochSlice, List.length_take, List.length_drop]
    omega
  rw [show S.length = (2 ^ K - 1) + r from (Nat.add_sub_of_le hstart).symm,
    sum_range_add, Experts.sum_range_epoch_decomp, sum_range_succ, hlen_K]
  congr 1
  exact sum_congr rfl fun k hk => by rw [hlen_lt k hk]

private theorem expectedMistakes_doublingLearner (L : ℕ → RandomizedLearner α)
    (S : List (α × Bool)) (hS : 0 < S.length) :
    expectedMistakes (doublingLearner L) S =
      ∑ k ∈ range (Nat.log 2 S.length + 1), expectedMistakes (L (2 ^ k)) (epochSlice S k) := by
  let f : ℕ → ℝ := fun t =>
    if ht : t < S.length then (doublingLearner L (S.take t) S[t].1 (!S[t].2)).toReal else 0
  have hlhs : expectedMistakes (doublingLearner L) S = ∑ t ∈ range S.length, f t := by
    rw [expectedMistakes_eq, sum_range]
    refine sum_congr rfl fun t _ => ?_
    simp only [f, t.isLt, ↓reduceDIte]
    rfl
  rw [hlhs, sum_range_eq_sum_epochSlice S hS f]
  refine sum_congr rfl fun k _ => ?_
  rw [expectedMistakes_eq, sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < (epochSlice S k).length := j.isLt
  have hjlen : j.val < 2 ^ k ∧ 2 ^ k - 1 + j.val < S.length := by
    simp only [epochSlice, List.length_take, List.length_drop, lt_min_iff] at hj
    omega
  have htake : (S.take (2 ^ k - 1 + j.val)).drop (2 ^ k - 1) = (epochSlice S k).take j.val := by
    simp only [epochSlice, List.take_take, min_eq_left hjlen.1.le, List.drop_take,
      Nat.add_sub_cancel_left]
  have hlen : (S.take (2 ^ k - 1 + j.val)).length = 2 ^ k - 1 + j.val :=
    List.length_take_of_le hjlen.2.le
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hhi : (S.take (2 ^ k - 1 + j.val)).length < 2 ^ (k + 1) - 1 := by
    rw [hlen, pow_succ]
    omega
  have hget : (epochSlice S k)[j.val]'hj = S[2 ^ k - 1 + j.val]'hjlen.2 := by
    simp only [epochSlice, List.getElem_take, List.getElem_drop]
  simp only [f, hjlen.2, ↓reduceDIte, doublingLearner_epoch L (by omega) hhi, htake]
  exact congrArg (fun p => (L (2 ^ k) ((epochSlice S k).take j.val) p.1 (!p.2)).toReal) hget.symm

private theorem countP_eq_sum_epochSlice (p : α × Bool → Bool) (S : List (α × Bool))
    (hS : 0 < S.length) :
    S.countP p = ∑ k ∈ range (Nat.log 2 S.length + 1), (epochSlice S k).countP p := by
  have hcount : ∀ L : List (α × Bool),
      L.countP p = ∑ t ∈ range L.length, (L[t]?.map fun x => if p x then 1 else 0).getD 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.countP_cons, ih, List.length_cons, sum_range_succ']
      simp
  rw [hcount S, sum_range_eq_sum_epochSlice S hS]
  refine sum_congr rfl fun k _ => ?_
  rw [hcount (epochSlice S k)]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < (epochSlice S k).length := mem_range.mp hj
  have hj2 : j < 2 ^ k := hj'.trans_le (length_epochSlice_le S k)
  simp [epochSlice, List.getElem?_take_of_lt hj2]

/-- **General doubling-trick regret bound** [BenDavidPalShalevShwartz2009, §6]
[BlumMansour2007AGT, §4.3.2 note, p. 85, and §4.3.3 footnote 1, p. 87]: if each epoch learner
`L B` has regret at most `A B * √B` against `c` on sequences of length at most `B` (for a monotone
rate `A`), then `doublingLearner L` has regret at most `(2 + √2) * A S.length * √S.length` on every
sequence `S` of unknown length. -/
theorem expectedMistakes_doublingLearner_le {L : ℕ → RandomizedLearner α} {A : ℕ → ℝ}
    (hAmono : Monotone A) {c : α → Bool}
    (hL : ∀ B (S' : List (α × Bool)), S'.length ≤ B →
      expectedMistakes (L B) S' ≤ (S'.countP fun p => c p.1 ≠ p.2) + A B * √(B : ℝ))
    (S : List (α × Bool)) :
    expectedMistakes (doublingLearner L) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + (2 + √2) * A S.length * √(S.length : ℝ) := by
  rcases Nat.eq_zero_or_pos S.length with h0 | hpos
  · rcases List.eq_nil_of_length_eq_zero h0 with rfl
    simp
  have hA : 0 ≤ A S.length := by
    have h0 := hL S.length [] (Nat.zero_le _)
    rw [expectedMistakes_nil, List.countP_nil, Nat.cast_zero, zero_add] at h0
    exact nonneg_of_mul_nonneg_left h0 (Real.sqrt_pos.mpr (by exact_mod_cast hpos))
  set K : ℕ := Nat.log 2 S.length
  have h2K : 2 ^ K ≤ S.length := Nat.pow_log_le_self 2 hpos.ne'
  rw [expectedMistakes_doublingLearner L S hpos,
    countP_eq_sum_epochSlice (fun p => decide (c p.1 ≠ p.2)) S hpos, Nat.cast_sum]
  calc ∑ k ∈ range (K + 1), expectedMistakes (L (2 ^ k)) (epochSlice S k)
      ≤ ∑ k ∈ range (K + 1),
          (((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℕ) +
            A (2 ^ k) * √((2 ^ k : ℕ) : ℝ)) :=
        sum_le_sum fun k _ => hL (2 ^ k) (epochSlice S k) (length_epochSlice_le S k)
    _ = (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          ∑ k ∈ range (K + 1), A (2 ^ k) * √((2 ^ k : ℕ) : ℝ) := sum_add_distrib
    _ ≤ (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          ∑ k ∈ range (K + 1), A S.length * √((2 ^ k : ℕ) : ℝ) := by
        refine add_le_add_right (sum_le_sum fun k hk => ?_) _
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h2k : 2 ^ k ≤ S.length := (Nat.pow_le_pow_right (by norm_num) hkK).trans h2K
        exact mul_le_mul_of_nonneg_right (hAmono h2k) (Real.sqrt_nonneg _)
    _ = (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          A S.length * ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ) := by rw [← mul_sum]
    _ ≤ (∑ k ∈ range (K + 1), ((epochSlice S k).countP fun p => c p.1 ≠ p.2 : ℝ)) +
          (2 + √2) * A S.length * √(S.length : ℝ) := by
        refine add_le_add_right ?_ _
        have hsum := Experts.sum_sqrt_two_pow_le K
        have hsqrt : √((2 ^ K : ℕ) : ℝ) ≤ √(S.length : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast h2K)
        calc A S.length * ∑ k ∈ range (K + 1), √((2 ^ k : ℕ) : ℝ)
            ≤ A S.length * ((2 + √2) * √((2 ^ K : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum hA
          _ = (2 + √2) * A S.length * √((2 ^ K : ℕ) : ℝ) := by ring
          _ ≤ (2 + √2) * A S.length * √(S.length : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)

private theorem two_add_sqrt_two_mul_sqrt_div_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2 + √2) * √(x / 2) * √y = (√2 + 1) * √(y * x) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div hx, Real.sqrt_mul hy]
  field_simp [h2.ne']
  calc (2 + √2) * √x * √y = (2 + √2) * (√x * √y) := by ring
    _ = (√2 * (√2 + 1)) * (√x * √y) := by
        congr 1
        nlinarith [hsq]
    _ = √2 * √x * √y * (√2 + 1) := by ring

/-- **Unknown-horizon anytime agnostic learner for a finite concept class**
[BenDavidPalShalevShwartz2009, §6]: applies the doubling trick to `agnosticFinite C`. -/
noncomputable def agnosticFiniteAnytime (C : ConceptClass α Bool) [Fintype C]
    [Nonempty C] : RandomizedLearner α :=
  doublingLearner (agnosticFinite C)

/-- **Anytime unknown-horizon regret bound for finite concept classes**
[BenDavidPalShalevShwartz2009, §6]: for every labelled sequence `S` of arbitrary unknown length
`T = S.length`, `agnosticFiniteAnytime C` incurs expected regret at most
`(√2 + 1) * √(T * log |C|)` against every `c ∈ C`. -/
theorem expectedMistakes_agnosticFiniteAnytime_le {C : ConceptClass α Bool} [Fintype C]
    [Nonempty C] (S : List (α × Bool)) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticFiniteAnytime C) S ≤
      (S.countP fun p => c p.1 ≠ p.2) +
        (√2 + 1) * √((S.length : ℝ) * Real.log (Fintype.card C)) := by
  have hL0 : 0 ≤ Real.log (Fintype.card C) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := C))
  have h := expectedMistakes_doublingLearner_le (L := agnosticFinite C)
    (A := fun _ => √(Real.log (Fintype.card C) / 2)) monotone_const
    (fun B S' hS' => by
      refine (expectedMistakes_agnosticFinite_le S' hS' hc).trans_eq ?_
      congr 1
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring)
    S
  exact h.trans_eq (congrArg _ (two_add_sqrt_two_mul_sqrt_div_two hL0 (Nat.cast_nonneg _)))

/-- **Unknown-horizon anytime agnostic SOA learner** [BenDavidPalShalevShwartz2009, §6]: applies the
doubling trick to `agnosticSOASharp C · d`, requiring no prior knowledge of the time horizon `T`. -/
noncomputable def agnosticSOAAnytime (C : ConceptClass α Bool) (d : ℕ) :
    RandomizedLearner α :=
  doublingLearner fun B => agnosticSOASharp C B d

/-- **Anytime unknown-horizon Littlestone agnostic regret bound**
[BenDavidPalShalevShwartz2009, §6]: if `littlestoneDim C ≤ d`, then on every labelled sequence `S`
of arbitrary unknown length `T = S.length`, `agnosticSOAAnytime C d` incurs expected regret at most
`(√2 + 1) * √(T * d * log (T + 1))` against every `c ∈ C`. -/
theorem expectedMistakes_agnosticSOAAnytime_le {C : ConceptClass α Bool} {d : ℕ}
    (hC : littlestoneDim C ≤ d) (S : List (α × Bool)) {c : α → Bool} (hc : c ∈ C) :
    expectedMistakes (agnosticSOAAnytime C d) S ≤
      (S.countP fun p => c p.1 ≠ p.2) +
        (√2 + 1) * √((S.length : ℝ) * d * Real.log (S.length + 1)) := by
  have hlog0 : ∀ B : ℕ, 0 ≤ Real.log ((B : ℝ) + 1) := fun B =>
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  have hmono : Monotone fun B : ℕ => √((d : ℝ) * Real.log ((B : ℝ) + 1) / 2) := fun a b hab => by
    apply Real.sqrt_le_sqrt
    gcongr
  have h := expectedMistakes_doublingLearner_le (L := fun B => agnosticSOASharp C B d)
    (A := fun B => √((d : ℝ) * Real.log ((B : ℝ) + 1) / 2)) hmono
    (fun B S' hS' => by
      refine (expectedMistakes_agnosticSOASharp_le hC S' hS' hc).trans_eq ?_
      congr 1
      have harg : 0 ≤ (d : ℝ) * Real.log ((B : ℝ) + 1) / 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hlog0 B)) (by norm_num)
      rw [← Real.sqrt_mul harg]
      congr 1
      ring)
    S
  refine h.trans_eq (congrArg _ ?_)
  have h0 : 0 ≤ (d : ℝ) * Real.log ((S.length : ℝ) + 1) := mul_nonneg (Nat.cast_nonneg d) (hlog0 _)
  rw [two_add_sqrt_two_mul_sqrt_div_two h0 (Nat.cast_nonneg _), mul_assoc (S.length : ℝ)]

end DoublingTrick

/-! ### Adaptive-adversary instantiations -/

section AdaptiveInstantiations

/-- **Adaptive-adversary finite-class bound** [BenDavidPalShalevShwartz2009, §1.1, Theorem 1; §6]:
against any adaptive adversary `Adv`, `agnosticFinite C T` incurs expected regret at most
`√(T * log |C| / 2)` relative to the best concept in hindsight. -/
theorem adaptive_expectedMistakes_agnosticFinite_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} [Fintype C] [Nonempty C] (T : ℕ) :
    ∑' τ, (Adv.play (agnosticFinite C T) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFinite C T) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) + √((T : ℝ) * Real.log (Fintype.card C) / 2) :=
  adaptive_regret_le_of_oblivious Adv (agnosticFinite C T) (Set.nonempty_coe_sort.mp inferInstance)
    fun S hS _ hc => expectedMistakes_agnosticFinite_le S hS.le hc

/-- **Adaptive-adversary unknown-horizon finite-class bound** [BenDavidPalShalevShwartz2009, §6]:
against any adaptive adversary `Adv` and any unknown horizon `T`, `agnosticFiniteAnytime C` incurs
expected regret at most `(√2 + 1) * √(T * log |C|)`. -/
theorem adaptive_expectedMistakes_agnosticFiniteAnytime_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} [Fintype C] [Nonempty C] (T : ℕ) :
    ∑' τ, (Adv.play (agnosticFiniteAnytime C) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFiniteAnytime C) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * Real.log (Fintype.card C)) :=
  adaptive_regret_le_of_oblivious Adv (agnosticFiniteAnytime C)
    (Set.nonempty_coe_sort.mp inferInstance) fun S hS _ hc => by
      simpa only [hS] using expectedMistakes_agnosticFiniteAnytime_le S hc

/-- **Adaptive-adversary sharp Littlestone bound** [BenDavidPalShalevShwartz2009, §1.1, Theorem 1;
§6]: if `C` is nonempty with `littlestoneDim C ≤ d`, then against any adaptive adversary `Adv`,
`agnosticSOASharp C T d` incurs expected regret at most `√(T * d * log (T + 1) / 2)`. -/
theorem adaptive_expectedMistakes_agnosticSOASharp_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} (hCne : C.Nonempty) {d : ℕ} (hC : littlestoneDim C ≤ d) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOASharp C T d) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOASharp C T d) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        √((T : ℝ) * d * Real.log (T + 1) / 2) :=
  adaptive_regret_le_of_oblivious Adv (agnosticSOASharp C T d) hCne fun S hS _ hc =>
    expectedMistakes_agnosticSOASharp_le hC S hS.le hc

/-- **Adaptive-adversary unknown-horizon Littlestone bound** [BenDavidPalShalevShwartz2009, §6]: if
`C` is nonempty with `littlestoneDim C ≤ d`, then against any adaptive adversary `Adv` and any
unknown horizon `T`, `agnosticSOAAnytime C d` incurs expected regret at most
`(√2 + 1) * √(T * d * log (T + 1))`. -/
theorem adaptive_expectedMistakes_agnosticSOAAnytime_le (Adv : AdaptiveAdversary α)
    {C : ConceptClass α Bool} (hCne : C.Nonempty) {d : ℕ} (hC : littlestoneDim C ≤ d) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOAAnytime C d) T τ).toReal * (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOAAnytime C d) T τ).toReal *
        (optMistakes C (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * d * Real.log (T + 1)) :=
  adaptive_regret_le_of_oblivious Adv (agnosticSOAAnytime C d) hCne fun S hS _ hc => by
    simpa only [hS] using expectedMistakes_agnosticSOAAnytime_le hC S hc

end AdaptiveInstantiations

end Cslib.MachineLearning.OnlineLearning.MistakeBound
