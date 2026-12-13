/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.HeavyHittersLowerBound -- shake: keep
public import CslibFrontier.Computability.Streaming.SeedChargedMomentLowerBound -- shake: keep
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Computability.Communication.InformationDisjointness
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Computability.Streaming.GapHammingLowerBound
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space lower bounds for join-size estimation, heavy hitters, and distinct elements

This module proves three complementary one-pass streaming space lower bounds directly on canonical
`Cslib.Streaming.Randomized` algorithms (`CslibFrontier.Computability.Streaming.Basic`):

1. **Alon–Gibbons–Matias–Szegedy join-size space lower bounds**
   [AlonGibbonsMatiasSzegedy1999, Theorem 4.3]:
   For tagged equijoin streams `s : List (α ⊕ α)` (matching
   `CslibFrontier.Computability.Streaming.JoinSize`, where `Sum.inl` populates the left relation
   `s.filterMap Sum.getLeft?` and `Sum.inr` populates the right relation
   `s.filterMap Sum.getRight?`):
   * **Sanity-bound lower bound (`joinSize_sanity_space_lower_bound`):** distinguishing
     `joinSize = 0` from `joinSize ≥ B` (`1 ≤ B`) with error at most `1 / 3` on relations of size
     at most `M` requires `min |α| (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1)` bits of memory
     (via the `Ω(r)` randomized disjointness bound
     `Cslib.Communication.disjointness_ecomplexityFun_ge` with key multiplicity
     `Nat.sqrt (B - 1) + 1`).
   * **Multiplicative approximation lower bound (`joinSize_multiplicative_space_lower_bound`):**
     approximating `joinSize` within any finite multiplicative factor `C ≥ 1` on streams of length
     at most `2 |α|` requires `|α| ≤ 80 * (b + 1)` bits.
   * **Precision lower bound on balanced joins (`joinSize_approx_space_lower_bound`,
     `joinSize_inv_sq_space_lower_bound`):** estimating `joinSize` within additive error
     `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
     `1 / 3` satisfies `N ≤ 7056 * b + 21312` on `Fin M ⊕ Fin M` whenever `2 * N ≤ M` and
     `9 * ε ^ 2 * N < 1` (`joinSize_approx_space_lower_bound`), and over any finite key type `α`
     with `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`
     (`joinSize_inv_sq_space_lower_bound`, via
     `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`, matching the `O(ε⁻²)` tug-of-war
     sketch in `CslibFrontier.Computability.Streaming.JoinSize`).
  2. **Heavy-hitter lower bounds** (re-exported from
     `CslibFrontier.Computability.Streaming.HeavyHittersLowerBound`, matching [MisraGries1982] in
     `CslibFrontier.Computability.Streaming.MisraGries`):
     `heavyHitters_randomized_space_lower_bound` and
     `heavyHitters_pointQuery_randomized_space_lower_bound`.
  3. **Seed-charged `Ω(log n)` moment lower bounds** (re-exported from
     `CslibFrontier.Computability.Streaming.SeedChargedMomentLowerBound`, adapting
     [AlonMatiasSzegedy1999, Proposition 3.7] and complementing [Woodruff2004]):
     `freqMoment_seedCharged_log_lower_bound` and `distinctElements_seedCharged_log_lower_bound`.

## Scope

* **Insert-only streams:** All lower bounds in this module and its re-exported submodules
  (`HeavyHittersLowerBound`, `SeedChargedMomentLowerBound`) are proved on canonical insert-only
  `Cslib.Streaming.Randomized` algorithms over `List α` (without deletions or turnstile updates);
  turnstile join sketches and turnstile heavy-hitter algorithms are outside this module.
* **Tagged equijoin streams (`α ⊕ α`):** Join-size lower bounds follow
  `CslibFrontier.Computability.Streaming.JoinSize`, representing the two relations as
  `s.filterMap Sum.getLeft?` and `s.filterMap Sum.getRight?` on a single tagged stream
  `s : List (α ⊕ α)`.

## Main results

* `Cslib.Streaming.joinSize_sanity_space_lower_bound`: AGMS sanity-bound lower bound
  `Ω(min(|α|, M / (√(B - 1) + 1)))` (`1 ≤ B`) for join-size estimation
  [AlonGibbonsMatiasSzegedy1999, Theorem 4.3].
* `Cslib.Streaming.joinSize_multiplicative_space_lower_bound`: `Ω(|α|)` lower bound for any
  multiplicative join-size approximation [AlonGibbonsMatiasSzegedy1999, Theorem 4.3].
* `Cslib.Streaming.joinSize_approx_space_lower_bound`,
  `Cslib.Streaming.joinSize_inv_sq_space_lower_bound`: `Ω(min(|α|, ε⁻²))` precision lower bounds
  for estimating join size within `ε * √(F₂(L) * F₂(R))` via Gap-Hamming Distance
  [AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1].
* `Cslib.Streaming.heavyHitters_randomized_space_lower_bound`,
  `Cslib.Streaming.heavyHitters_pointQuery_randomized_space_lower_bound`: re-exported from
  `HeavyHittersLowerBound`.
* `Cslib.Streaming.freqMoment_seedCharged_log_lower_bound`,
  `Cslib.Streaming.distinctElements_seedCharged_log_lower_bound`: re-exported from
  `SeedChargedMomentLowerBound`.

## References

* [N. Alon, P. B. Gibbons, Y. Matias, and M. Szegedy, *Tracking join and self-join sizes in
  limited storage*][AlonGibbonsMatiasSzegedy1999]
* [N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency
  moments*][AlonMatiasSzegedy1999]
* [T. S. Jayram, R. Kumar, and D. Sivakumar, *The one-way communication complexity of Hamming
  distance*][JayramKumarSivakumar2008]
* [J. Misra and D. Gries, *Finding repeated elements*][MisraGries1982]
* [D. P. Woodruff, *Optimal space lower bounds for all frequency moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset Communication
open scoped ENNReal

/-! ### Section 1: AGMS join-size space lower bounds via Disjointness and Gap-Hamming Distance -/

/-- Exact arithmetic lower bound for `disjointness_ecomplexityFun_ge` at error `1 / 3`:
`r ≤ 80 * c` whenever `PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ c`. -/
private theorem card_le_eighty_mul_of_disjointness_ecomplexity_le {r c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ (c : ℕ∞)) :
    r ≤ 80 * c := by
  have hlb := disjointness_ecomplexityFun_ge r (ε := 1 / 3) (by norm_num) (by norm_num)
  have hle : ENNReal.ofReal ((r : ℝ) * ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4)) ≤
      ENNReal.ofReal (c : ℝ) := by
    have h1 : (PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) : ℝ≥0∞) ≤
        ((c : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hc
    have h2 : ((c : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := by
      simp [ENNReal.ofReal_natCast]
    exact hlb.trans (h2 ▸ h1)
  have hreal : (r : ℝ) * ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4) ≤ (c : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c)).mp hle
  have hconst : (1 / 80 : ℝ) ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4 := by
    have hsq2 : Real.sqrt 2 ≤ 57 / 40 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hprod : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (1 / 3 : ℝ) = Real.sqrt 2 / 3 := by real_log
    have hsq : (Real.sqrt (1 - 1 / 3 : ℝ) - Real.sqrt (1 / 3 : ℝ)) ^ 2 =
        1 - 2 * (Real.sqrt 2 / 3) := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, sub_sq, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), mul_assoc, hprod]
      ring
    rw [hsq]
    linarith
  have hr : (r : ℝ) ≤ 80 * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg (α := ℝ) r)
    linarith
  exact_mod_cast hr

/-- Encode a bit string `x : BitString r` into a tagged stream over `α ⊕ α` by embedding `Fin r`
along `e : Fin r ↪ α`, tagging with `tag : α → α ⊕ α`, and repeating each active key `q` times. -/
private def taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α) (tag : α → α ⊕ α)
    (q : ℕ) (x : BitString r) : List (α ⊕ α) :=
  ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (tag (e i))

private theorem length_taggedRepeatStream_le {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (tag : α → α ⊕ α) (q : ℕ) (x : BitString r) :
    (taggedRepeatStream e tag q x).length ≤ r * q := by
  simp only [taggedRepeatStream, List.length_flatMap, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_replicate]
  have hlen : ((List.finRange r).filter fun i => x i).length ≤ r := by
    simpa [List.length_finRange] using List.length_filter_le (fun i => x i) (List.finRange r)
  exact Nat.mul_le_mul_right q hlen

private theorem filterMap_left_taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (q : ℕ) (x y : BitString r) :
    (taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getLeft? =
      ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i) := by
  have hL : (taggedRepeatStream e Sum.inl q x).filterMap Sum.getLeft? =
      ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i) := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  have hR : (taggedRepeatStream e Sum.inr q y).filterMap Sum.getLeft? = [] := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  rw [List.filterMap_append, hL, hR, List.append_nil]

private theorem filterMap_right_taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (q : ℕ) (x y : BitString r) :
    (taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getRight? =
      ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i) := by
  have hL : (taggedRepeatStream e Sum.inl q x).filterMap Sum.getRight? = [] := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  have hR : (taggedRepeatStream e Sum.inr q y).filterMap Sum.getRight? =
      ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i) := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  rw [List.filterMap_append, hL, hR, List.nil_append]

private theorem count_flatMap_replicate_finRange {α : Type*} [DecidableEq α] {r : ℕ}
    (e : Fin r ↪ α) (q : ℕ) (x : BitString r) (a : α) :
    (((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i)).count a =
      ∑ i : Fin r, if x i = true ∧ e i = a then q else 0 := by
  have h1 : (((List.finRange r).filter fun i => x i).flatMap
      fun i => List.replicate q (e i)).count a =
      (((List.finRange r).filter fun i => x i).map
        fun i => (List.replicate q (e i)).count a).sum := List.count_flatMap
  rw [h1]
  have hsum : ∀ l : List (Fin r),
      ((l.filter fun i => x i).map fun i => (List.replicate q (e i)).count a).sum =
      (l.map fun i => if x i = true ∧ e i = a then q else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases hx : x i = true
      · simp only [hx, List.filter_cons_of_pos, List.map_cons, List.sum_cons, true_and]
        rw [ih, List.count_replicate]
        congr 1
        by_cases h : e i = a
        · subst h
          simp
        · simp [h]
      · simp [hx, ih]
  rw [hsum, ← Fin.sum_univ_def]

private theorem joinSize_taggedRepeatStream {α : Type*} [DecidableEq α] {r : ℕ}
    (e : Fin r ↪ α) (q : ℕ) (x y : BitString r) :
    joinSize
      ((taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getLeft?)
      ((taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getRight?) =
      #{i : Fin r | x i = true ∧ y i = true} * q ^ 2 := by
  rw [filterMap_left_taggedRepeatStream, filterMap_right_taggedRepeatStream]
  set u := ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i)
  set v := ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i)
  have hsub : u.toFinset ⊆ (Finset.univ : Finset (Fin r)).image e := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rcases List.mem_flatMap.mp ha with ⟨i, _, hi⟩
    rw [List.mem_replicate] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2.symm⟩
  rw [joinSize_eq_sum_of_subset hsub, Finset.sum_image fun _ _ _ _ h => e.injective h]
  have hcount (z : BitString r) (i : Fin r) :
      (((List.finRange r).filter fun j => z j).flatMap fun j => List.replicate q (e j)).count
        (e i) = if z i = true then q else 0 := by
    rw [count_flatMap_replicate_finRange, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : e j ≠ e i := fun h => hji (e.injective h)
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hterm (i : Fin r) :
      u.count (e i) * v.count (e i) = if x i = true ∧ y i = true then q ^ 2 else 0 := by
    rw [hcount x i, hcount y i]
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy, sq]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

private theorem disjointness_ecomplexity_le_of_joinSize_sanity {σ α : Type*} [DecidableEq α]
    {r M q B b : ℕ} {T : ℝ} (hq_sq : B ≤ q ^ 2) (hrq_le : r * q ≤ M) (e : Fin r ↪ α)
    (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < T) ∧
      (B ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) → T ≤ ans)) (2 * M))
    (hspace : μ.SpaceLE M b) :
    PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ (b + 1 : ℕ∞) := by
  let u : BitString r → List (α ⊕ α) := taggedRepeatStream e Sum.inl q
  let v : BitString r → List (α ⊕ α) := taggedRepeatStream e Sum.inr q
  let dec : ℝ → Bool := fun ans => decide (ans < T)
  refine μ.ecomplexityFun_le_of_spaceLE hspace u v
    (fun x => (length_taggedRepeatStream_le e Sum.inl q x).trans hrq_le) dec
    (disjointness (ι := Fin r)) fun x y => ?_
  have hlen : (u x ++ v y).length ≤ 2 * M := by
    rw [List.length_append]
    have h1 : (u x).length ≤ M := (length_taggedRepeatStream_le e Sum.inl q x).trans hrq_le
    have h2 : (v y).length ≤ M := (length_taggedRepeatStream_le e Sum.inr q y).trans hrq_le
    omega
  have hjs := joinSize_taggedRepeatStream e q x y
  refine (Probability.PMF.toOuterMeasure_toReal_mono μ (s := {A | dec (A.run (u x ++ v y)) ≠
      disjointness x y}) (t := {A | ¬ ((joinSize ((u x ++ v y).filterMap Sum.getLeft?)
      ((u x ++ v y).filterMap Sum.getRight?) = 0 → A.run (u x ++ v y) < T) ∧
      (B ≤ joinSize ((u x ++ v y).filterMap Sum.getLeft?)
        ((u x ++ v y).filterMap Sum.getRight?) → T ≤ A.run (u x ++ v y)))}) fun A hA => ?_).trans
    (hsolves (u x ++ v y) hlen)
  intro hgood
  apply hA
  change decide (A.run (u x ++ v y) < T) = disjointness x y
  by_cases hdisj : disjointness x y = true
  · rw [hdisj]
    have hempty : #{i : Fin r | x i = true ∧ y i = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hx, hy⟩
      simp only [disjointness, decide_eq_true_eq] at hdisj
      have := hdisj i
      simp [hx, hy] at this
    exact decide_eq_true (hgood.1 (by rw [hjs, hempty, zero_mul]))
  · have hfalse : disjointness x y = false := Bool.eq_false_iff.mpr hdisj
    rw [hfalse]
    have hpos : 1 ≤ #{i : Fin r | x i = true ∧ y i = true} := by
      rw [Finset.one_le_card]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hdisj
      simp only [disjointness, decide_eq_true_eq]
      intro i
      by_contra hnot
      have hboth : x i = true ∧ y i = true := by
        cases hx : x i <;> cases hy : y i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun i => x i = true ∧ y i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1, hboth.2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    exact decide_eq_false (not_lt.mpr (hgood.2 (by
      rw [hjs]
      exact hq_sq.trans (Nat.le_mul_of_pos_left _ hpos))))

/-- **AGMS sanity-bound space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Theorem 4.3]: any randomized one-pass streaming algorithm over tagged
equijoin streams `α ⊕ α` using at most `b` bits of memory on streams of length at most `M` that
distinguishes `joinSize = 0` from `joinSize ≥ B` (`1 ≤ B`, accepting `ans = 0` vs `ans > 0`, or
more generally separating `ans < T` on `joinSize = 0` from `T ≤ ans` on `joinSize ≥ B`) with error
at most `1 / 3` on streams of length at most `2 * M` satisfies
`min |α| (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1)`. -/
theorem joinSize_sanity_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {M B b : ℕ} {T : ℝ} (hB : 1 ≤ B) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < T) ∧
      (B ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) → T ≤ ans)) (2 * M))
    (hspace : μ.SpaceLE M b) :
    min (Fintype.card α) (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1) := by
  set q : ℕ := Nat.sqrt (B - 1) + 1 with hq_def
  set r : ℕ := min (Fintype.card α) (M / q) with hr_def
  have hq_sq : B ≤ q ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (B - 1)
    rw [hq_def, sq]
    have hle : B - 1 < (Nat.sqrt (B - 1) + 1) * (Nat.sqrt (B - 1) + 1) := hlt
    omega
  have hrq_le : r * q ≤ M :=
    (Nat.mul_le_mul_right q (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self M q)
  let e : Fin r ↪ α :=
    (Fin.castLEEmb (Nat.min_le_left _ _)).trans (Fintype.equivFin α).symm.toEmbedding
  exact card_le_eighty_mul_of_disjointness_ecomplexity_le
    (disjointness_ecomplexity_le_of_joinSize_sanity hq_sq hrq_le e μ hsolves hspace)

/-- **AGMS multiplicative-approximation space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Theorem 4.3]: any randomized one-pass streaming algorithm over
`α ⊕ α` that approximates `joinSize` within any finite multiplicative factor `C ≥ 1`
(`joinSize / C ≤ ans ≤ C * joinSize`) with error at most `1 / 3` on streams of length at most
`2 * |α|` and uses at most `b` bits of memory on streams of length at most `|α|` satisfies
`|α| ≤ 80 * (b + 1)`. -/
theorem joinSize_multiplicative_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {C : ℝ} (hC : 1 ≤ C) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) / C ≤ ans ∧
      ans ≤ C * (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ))
      (2 * Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α) b) :
    Fintype.card α ≤ 80 * (b + 1) := by
  have hsan : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < 1 / (2 * C)) ∧
      (1 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
        1 / (2 * C) ≤ ans)) (2 * Fintype.card α) := by
    intro s hs
    refine (Probability.PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsolves s hs)
    intro ⟨hlo, hhi⟩
    apply hA
    refine ⟨fun hj0 => ?_, fun hj1 => ?_⟩
    · rw [hj0, Nat.cast_zero, mul_zero] at hhi
      have hpos : (0 : ℝ) < 1 / (2 * C) := by positivity
      linarith
    · have hj1R : (1 : ℝ) ≤ (joinSize (s.filterMap Sum.getLeft?)
          (s.filterMap Sum.getRight?) : ℝ) := by exact_mod_cast hj1
      have hhalf : 1 / (2 * C) ≤ 1 / C := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hdiv : 1 / C ≤ (joinSize (s.filterMap Sum.getLeft?)
          (s.filterMap Sum.getRight?) : ℝ) / C :=
        div_le_div_of_nonneg_right hj1R (by positivity)
      linarith
  have h := joinSize_sanity_space_lower_bound (M := Fintype.card α) (B := 1)
    (T := 1 / (2 * C)) (by decide) μ hsan hspace
  have hmin : min (Fintype.card α) (Fintype.card α / (Nat.sqrt (1 - 1) + 1)) =
      Fintype.card α := by simp
  rwa [hmin] at h

open scoped Classical in
/-- Package a `b`-bit one-pass streaming algorithm `A` (on streams of length `≤ N`) with encodings
`encL`, `encR` and a Boolean post-processor `accept` into a `b`-bit one-way protocol. -/
private noncomputable def streamingToOneWay {σ α β : Type*} {N : ℕ} (b : ℕ)
    (encL encR : BitString N → List α) (accept : β → Bool) (A : Algorithm σ α β) :
    (BitString N → BitString b) × (BitString b → BitString N → Bool) :=
  if hA : A.SpaceLE N b then
    haveI : Nonempty σ := ⟨A.init⟩
    (fun u => Classical.choose hA (A.state (encL u)),
     fun m v => accept (A.output
       (A.stateFrom (Function.invFunOn (Classical.choose hA) (A.reachable N) m) (encR v))))
  else
    (fun _ _ => false, fun _ _ => false)

private theorem streamingToOneWay_run {σ α β : Type*} {N b : ℕ}
    (encL encR : BitString N → List α) (accept : β → Bool) {A : Algorithm σ α β}
    (hsp : A.SpaceLE N b) {u v : BitString N} (hlen : (encL u).length ≤ N) :
    (streamingToOneWay b encL encR accept A).2 ((streamingToOneWay b encL encR accept A).1 u) v =
      accept (A.run (encL u ++ encR v)) := by
  classical
  simp only [streamingToOneWay, dite_eq_left hsp]
  have : Nonempty σ := ⟨A.init⟩
  rw [(Classical.choose_spec hsp).leftInvOn_invFunOn (A.state_mem_reachable hlen),
    Algorithm.run, Algorithm.state_append]

private theorem freqMoment_two_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u : BitString N) :
    freqMoment 2 ((graphStream u).map e) = N := by
  rw [freqMoment_map e.injective, freqMoment]
  have hT : (graphStream u).toFinset =
      (Finset.univ : Finset (Fin N)).image fun i => (i, u i) := by
    ext ⟨i, b⟩
    simp [mem_graphStream, eq_comm]
  have hinj : Function.Injective fun i : Fin N => (i, u i) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  have hterm (i : Fin N) : (graphStream u).count (i, u i) ^ 2 = 1 := by
    simp [count_graphStream]
  rw [hT, Finset.sum_image fun _ _ _ _ h => hinj h]
  simp [hterm]

private theorem joinSize_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u v : BitString N) :
    joinSize ((graphStream u).map e) ((graphStream v).map e) = N - hammingDist u v := by
  have hsub : ((graphStream u).map e).toFinset ⊆
      (Finset.univ : Finset (Fin N × Bool)).image e := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨p, _, rfl⟩
    exact Finset.mem_image_of_mem e (Finset.mem_univ p)
  rw [joinSize_eq_sum_of_subset hsub, Finset.sum_image fun _ _ _ _ h => e.injective h]
  have hterm (p : Fin N × Bool) :
      ((graphStream u).map e).count (e p) * ((graphStream v).map e).count (e p) =
        if u p.1 = p.2 ∧ v p.1 = p.2 then 1 else 0 := by
    rw [List.count_map_of_injective _ _ e.injective, List.count_map_of_injective _ _ e.injective,
      count_graphStream, count_graphStream]
    by_cases hu : u p.1 = p.2 <;> by_cases hv : v p.1 = p.2 <;> simp [hu, hv]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hcoord (i : Fin N) :
      (∑ c : Bool, if u i = c ∧ v i = c then (1 : ℕ) else 0) = if u i = v i then 1 else 0 := by
    cases hu : u i <;> cases hv : v i <;> simp
  simp_rw [hcoord, Finset.sum_boole, Nat.cast_id]
  have hcard := card_filter_eq_add_hammingDist u v
  rw [Fintype.card_fin] at hcard
  omega

private theorem solvesOneWayGapHamming_of_joinSize_approx {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hNpos : 0 < N) (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)),
      SolvesOneWayGapHamming ν (Real.sqrt N) (1 / 3) := by
  classical
  let e : Fin N × Bool ↪ Fin M := pairBoolEmbedding hMN
  let encL : BitString N → List (Fin M ⊕ Fin M) :=
    fun u => (graphStream u).map fun p => Sum.inl (e p)
  let encR : BitString N → List (Fin M ⊕ Fin M) :=
    fun v => (graphStream v).map fun p => Sum.inr (e p)
  have hlenL (u : BitString N) : (encL u).length = N := by simp [encL, length_graphStream]
  have hL (u v : BitString N) :
      (encL u ++ encR v).filterMap Sum.getLeft? = (graphStream u).map e := by
    simp [encL, encR, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hR (u v : BitString N) :
      (encL u ++ encR v).filterMap Sum.getRight? = (graphStream v).map e := by
    simp [encL, encR, List.filterMap_append, List.filterMap_map, Function.comp_def]
  let accept : ℝ → Bool := fun ans => decide ((N : ℝ) / 2 ≤ ans)
  let toOneWay := streamingToOneWay (σ := σ) b encL encR accept
  have hεN_lt : ε * (N : ℝ) < Real.sqrt N := by
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hsq : (ε * (N : ℝ)) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hNR.le, mul_pow]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg N) hsq
  have hprob_le (u v : BitString N) (target : Bool)
      (htarget : ∀ ans : ℝ, |ans - ((N : ℝ) - (hammingDist u v : ℝ))| ≤ ε * (N : ℝ) →
        accept ans = target) :
      ((μ.map toOneWay).toOuterMeasure {p | p.2 (p.1 u) v ≠ target}).toReal ≤ 1 / 3 := by
    refine le_trans ?_ (hsolves (encL u ++ encR v) (by
      simp [encL, encR, length_graphStream, two_mul]))
    rw [PMF.toOuterMeasure_map_apply, Randomized.errorProb]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ _) ?_
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ μ.support
    · unfold Set.indicator
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hd_le : hammingDist u v ≤ N := by
          simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := v)
        have hgood := by simpa only [Set.mem_ofPred_eq, not_not] using h2
        rw [hL u v, hR u v, joinSize_graphStream_map, freqMoment_two_graphStream_map,
          freqMoment_two_graphStream_map, Nat.cast_sub hd_le,
          Real.sqrt_mul_self (Nat.cast_nonneg N)] at hgood
        exact h1 ((streamingToOneWay_run encL encR accept (hspace A hA) (hlenL u).le).trans
          (htarget _ hgood))
      · exact zero_le
      · exact le_rfl
    · simp only [Set.indicator, (μ.apply_eq_zero_iff A).mpr hA, ite_self, le_rfl]
  refine ⟨μ.map toOneWay, fun u v hle => hprob_le u v true fun ans hans => ?_,
    fun u v hge => hprob_le u v false fun ans hans => ?_⟩
  · have h := (abs_le.mp hans).1
    simp only [accept, decide_eq_true_eq]
    linarith
  · have h := (abs_le.mp hans).2
    simp only [accept, decide_eq_false_iff_not, not_le]
    linarith

/-- **AGMS precision lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
any randomized one-pass streaming algorithm over `Fin M ⊕ Fin M` that estimates `joinSize` within
additive error `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with
error at most `1 / 3` on streams of length at most `2 * N` (`2 * N ≤ M`, `9 * ε ^ 2 * N < 1`) and
uses at most `b` bits of memory on streams of length at most `N` satisfies
`N ≤ 7056 * b + 21312`. See `joinSize_inv_sq_space_lower_bound` for the general finite-key
`1 / (10 * ε ^ 2) ≤ 7056 * b + 21313` corollary whenever `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|`
(matching the `O(ε⁻²)` tug-of-war join sketch of
`CslibFrontier.Computability.Streaming.JoinSize`). -/
theorem joinSize_approx_space_lower_bound {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Nat.zero_le _
  obtain ⟨ν, hν⟩ := solvesOneWayGapHamming_of_joinSize_approx hNpos hMN hN μ hsolves hspace
  exact oneWay_gapHamming_lower_bound_one_third ν hν

private theorem joinSize_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u v : List α) :
    joinSize (u.map f) (v.map f) = joinSize u v := by
  have hT : (u.map f).toFinset = u.toFinset.image f := Finset.ext fun _ => by simp
  rw [joinSize, hT, Finset.sum_image fun _ _ _ _ h => hf h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.count_map_of_injective _ _ hf, List.count_map_of_injective _ _ hf]

/-- **Precision `Ω(ε⁻²)` space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
over any finite key type `α` with `1 / (5 * ε ^ 2) ≤ |α|` (`0 < ε`), any one-pass randomized
streaming algorithm over `α ⊕ α` that estimates `joinSize` within additive error
`ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
`1 / 3` on streams of length at most `|α|` and uses at most `b` bits of memory on streams of length
at most `|α| / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem joinSize_inv_sq_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hα : 1 / (5 * ε ^ 2) ≤ (Fintype.card α : ℝ))
    (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eSum : Fin (Fintype.card α) ⊕ Fin (Fintype.card α) → α ⊕ α := Sum.map e e
  have hL (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getLeft? = (s.filterMap Sum.getLeft?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact congrArg (e a :: ·) ih; exact ih]
  have hR (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getRight? = (s.filterMap Sum.getRight?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact ih; exact congrArg (e a :: ·) ih]
  let μ' : Randomized σ (Fin (Fintype.card α) ⊕ Fin (Fintype.card α)) ℝ :=
    μ.map fun A => A.reduce [] eSum id
  have hμ' : μ'.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α) := by
    intro s hs
    have hmap := Randomized.errorProb_map_reduce_le μ [] eSum id s
      (R := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (R' := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (fun ans ht => by
        simpa only [List.nil_append, id, hL s, hR s, joinSize_map e.injective,
          freqMoment_map e.injective] using ht)
    exact hmap.trans (hsolves (s.map eSum) (by simpa [List.length_map] using hs))
  have hspace' : μ'.SpaceLE (Fintype.card α / 2) b :=
    Randomized.SpaceLE.map_reduce [] (by simpa only [List.length_nil, Nat.zero_add] using hspace)
      eSum id
  have h := inv_sq_le_of_floor_bound hε0 hα fun N h2NM hNε =>
    joinSize_approx_space_lower_bound h2NM hNε μ'
      (hμ'.mono le_rfl h2NM) (hspace'.mono (by omega))
  cast_linarith [h]

end Cslib.Streaming
