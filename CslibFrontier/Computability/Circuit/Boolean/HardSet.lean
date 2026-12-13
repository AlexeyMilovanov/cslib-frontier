/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.DepthFunctions
import CslibFrontier.Computability.Circuit.Boolean.HardDistribution
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Hard sets for shallow formulas

[ChukhinKulikovMihajlinSmal2026], Lemma 6.3 (printed pp. 15–16; PDF pp. 16–17): if every
nonempty `S ⊆ {0, 1}ⁿ` admits a formula of depth at most `t` that agrees with `g` on at least
`2|S|/3` points of `S`, then `D(g) ≤ t + O(log n)`. Here
`formulaDepth_le_add_of_forall_exists_agree` gives
`D(g) ≤ t + 4 ⌈log₂ n⌉ + ⌈log₂(4n + 4)⌉ + 32`. Depth is `binaryCost` depth, so negations
and constants are free.

The proof follows the source.
1. A hard distribution, by minimax and Lemma 3.7 for formulas, spread out by removing the `K`
   heaviest points: `exists_spread_hardDistribution_of_lt_formulaDepth`. It has
   `ν(x) < 1/(7K)` and accuracy below `9/14` for every formula of depth at most
   `⌈log₂ n⌉ + ⌈log₂ K⌉ ≥ t`.
2. Rounding (`exists_hardSet_of_spread`). Each point joins a random set `S` independently with
   probability `K ν(x)` for `K = 14117 · 2^t · (4n + 4)`. A union bound over the functions of
   depth-`t` formulas (`depthFunctions`) leaves an `S` on which every such formula agrees with `g`
   on fewer than `2|S|/3` points.

Two points differ from the source; neither changes the statement.
* The source bounds `Pr[w_h ≥ 0]` for `w_h = Σ_{x ∈ S} (1[h(x) = g(x)] - 2/3)` by Bernstein's
  inequality. Here the event `3X ≥ 2|S|`, for `X` the agreements in `S`, is split into an upper
  tail of `X` and a lower tail of `|S|` with `δ = 1/55`, and each tail is bounded by the
  multiplicative Chernoff bounds of `Probability.Chernoff`.
* The source takes `K = c_K 2^t log₂(4n + 4)`. The cruder `K = 14117 · 2^t · (4n + 4)` here only
  changes the `O(log n)` term. The source's union bound over padded formulas is a union bound over
  computed functions here, because free negations make the formulas of bounded depth infinitely
  many.

## Main results

* `Cslib.Circuits.Boolean.formulaDepth_le_add_of_forall_exists_agree`: Lemma 6.3 as
  `D(g) ≤ t + 4 ⌈log₂ n⌉ + ⌈log₂(4n + 4)⌉ + 32`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
-/

public section

namespace Cslib.Circuits.Boolean

open Formula Cslib.Probability.PMF

variable {n : ℕ}

/-- The number of sampled points in the rounding of [ChukhinKulikovMihajlinSmal2026], Lemma 6.3:
`K = 14117 · 2^t · (4n + 4)`. The source takes `K = c_K 2^t log₂(4n + 4)`; the cruder size here
changes only the `O(log n)` term of the lemma. -/
private def hardSetSize (n t : ℕ) : ℕ := 14117 * 2 ^ t * (4 * n + 4)

/-- With `K = hardSetSize n t`, the union bound over `(4n + 4)^{2^t}` functions succeeds:
`(4n + 4)^{2^t} exp(-3K/42350) < 1`. -/
private theorem pow_mul_exp_hardSetSize_lt_one (n t : ℕ) :
    ((4 * n + 4 : ℕ) : ℝ) ^ 2 ^ t * Real.exp (-(3 * (hardSetSize n t : ℝ) / 42350)) < 1 := by
  set c : ℝ := ((4 * n + 4 : ℕ) : ℝ)
  have hc : 0 < c := by positivity
  have hK : (2 : ℝ) ^ t * c ≤ 3 * (hardSetSize n t : ℝ) / 42350 := by
    simp only [hardSetSize, c]
    push_cast
    have : (0 : ℝ) ≤ 2 ^ t * (4 * n + 4) := by positivity
    nlinarith
  have hexp : Real.exp (-(3 * (hardSetSize n t : ℝ) / 42350)) ≤ Real.exp (-c) ^ 2 ^ t := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    cast_linarith
  have hlt : c * Real.exp (-c) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos c), one_mul]
    linarith [Real.add_one_le_exp c]
  calc c ^ 2 ^ t * Real.exp (-(3 * (hardSetSize n t : ℝ) / 42350))
      ≤ c ^ 2 ^ t * Real.exp (-c) ^ 2 ^ t := by gcongr
    _ = (c * Real.exp (-c)) ^ 2 ^ t := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (by positivity) hlt (by positivity)

open scoped Classical unitInterval in
/-- **Rounding to a hard set** ([ChukhinKulikovMihajlinSmal2026], proof of Lemma 6.3, printed
pp. 15–16; PDF pp. 16–17). Let `ν` have `7K ν(x) < 1` everywhere, let every formula of depth at
most `t` have accuracy below `9/14` under `ν`, and let `(4n + 4)^{2^t} exp(-3K/42350) < 1`. Then
some set `S` has `3 · |{x ∈ S | h(x) = g(x)}| < 2 |S|` for every formula `h` of depth at most `t`.

Each point `x` joins `S` independently with probability `K ν(x)` (`Probability.PMF.coin` under
`Probability.PMF.pi`). Then the number `X` of points of `S` where `h` agrees with `g` has mean
`K · accuracy < 9K/14`, and `|S|` has mean `K`. With `δ = 1/55`, `3X ≥ 2|S|` forces
`X ≥ (1 + δ) 9K/14` or `|S| ≤ (1 - δ) K`. The multiplicative Chernoff bounds
(`Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`, `Probability.PMF.pi_sum_le_one_sub_mul`)
bound each by `exp(-3K/42350)`. A union bound over the at most `(4n + 4)^{2^t} / 2` functions of
such formulas (`two_mul_card_depthFunctions_le`) leaves a set `S` good for all of them. The source
uses Bernstein's inequality for `X - 2|S|/3` instead; the two tails here give the same
`2^{-Ω(K)}`. -/
private theorem exists_hardSet_of_spread (g : BitString n → Bool) {t K : ℕ} {ν : PMF (BitString n)}
    (hν : ∀ x, 7 * K * (ν x).toReal < 1)
    (hacc : ∀ F : Formula signature n, F.depthWith binaryCost ≤ t → accuracy ν g F < 9 / 14)
    (hK : ((4 * n + 4 : ℕ) : ℝ) ^ 2 ^ t * Real.exp (-(3 * (K : ℝ) / 42350)) < 1) :
    ∃ S : Finset (BitString n), ∀ F : Formula signature n, F.depthWith binaryCost ≤ t →
      3 * (S.filter fun x => F.eval interpretation x = g x).card < 2 * S.card := by
  have hνr (x : BitString n) : 0 ≤ (K : ℝ) * (ν x).toReal :=
    mul_nonneg (Nat.cast_nonneg K) ENNReal.toReal_nonneg
  have hν1 (x : BitString n) : (K : ℝ) * (ν x).toReal ≤ 1 := by
    have := hν x
    have := hνr x
    nlinarith
  let q (x : BitString n) : I := ⟨(K : ℝ) * (ν x).toReal, hνr x, hν1 x⟩
  let P : PMF (BitString n → Bool) := pi fun x => coin (q x)
  set H := (depthFunctions n t).filter fun f =>
    ∃ F : Formula signature n, F.depthWith binaryCost ≤ t ∧ F.eval interpretation = f
  set δ : ℝ := 1 / 55
  let scoreX (f : BitString n → Bool) (x : BitString n) (b : Bool) : ℝ :=
    if b ∧ f x = g x then 1 else 0
  let scoreY (_ : BitString n) (b : Bool) : ℝ := if b then 1 else 0
  let X (f y : BitString n → Bool) : ℝ := ∑ x, scoreX f x (y x)
  let Y (y : BitString n → Bool) : ℝ := ∑ x, scoreY x (y x)
  set e : ℝ := Real.exp (-(3 * (K : ℝ) / 42350))
  have htailX (f : BitString n → Bool) (hf : f ∈ H) :
      (P.toOuterMeasure {y | (1 + δ) * (9 / 14 * K) ≤ X f y}).toReal ≤ e := by
    obtain ⟨F, hFd, rfl⟩ := (Finset.mem_filter.1 hf).2
    have hmean : ∑ x, ∑ b, (coin (q x) b).toReal * scoreX (F.eval interpretation) x b ≤
        9 / 14 * K := by
      have hA := hacc F hFd
      have heq : ∑ x, ∑ b, (coin (q x) b).toReal * scoreX (F.eval interpretation) x b =
          K * accuracy ν g F := by
        rw [accuracy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_bool, coin_apply_toReal, coin_apply_toReal]
        by_cases hx : F.eval interpretation x = g x <;> simp [scoreX, q, hx]
      rw [heq]
      nlinarith
    refine (pi_sum_ge_one_add_mul_of_le_one (fun x => coin (q x)) _ (fun x b _ => by
      simp only [scoreX]
      split_ifs <;> norm_num) hmean (by norm_num) (by norm_num)).trans ?_
    refine Real.exp_le_exp.2 ?_
    simp only [δ]
    nlinarith
  have htailY : (P.toOuterMeasure {y | Y y ≤ (1 - δ) * K}).toReal ≤ e := by
    have hmean : (K : ℝ) ≤ ∑ x, ∑ b, (coin (q x) b).toReal * scoreY x b := by
      have heq : ∑ x, ∑ b, (coin (q x) b).toReal * scoreY x b = K * ∑ x, (ν x).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [coin_apply_toReal, scoreY, q]
      rw [heq, sum_toReal, mul_one]
    refine (pi_sum_le_one_sub_mul (fun x => coin (q x)) _ (fun x b _ => by
      simp only [scoreY]
      split_ifs <;> norm_num) hmean (by norm_num)).trans ?_
    refine Real.exp_le_exp.2 ?_
    simp only [δ]
    nlinarith
  let Bad (f : BitString n → Bool) : Set (BitString n → Bool) := {y | 2 * Y y ≤ 3 * X f y}
  have hBad (f : BitString n → Bool) (hf : f ∈ H) : (P.toOuterMeasure (Bad f)).toReal ≤ 2 * e := by
    have hsub : Bad f ⊆ {y | (1 + δ) * (9 / 14 * K) ≤ X f y} ∪ {y | Y y ≤ (1 - δ) * K} := by
      intro y hy
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, δ] at hcon
      linarith [show 2 * Y y ≤ 3 * X f y from hy]
    exact (toOuterMeasure_toReal_le_add P hsub).trans
      ((add_le_add (htailX f hf) htailY).trans (two_mul e).ge)
  have hU : (P.toOuterMeasure (⋃ f ∈ H, Bad f)).toReal < 1 := by
    have hHcard : 2 * (H.card : ℝ) ≤ ((4 * n + 4 : ℕ) : ℝ) ^ 2 ^ t := by
      have h₁ : H.card ≤ (depthFunctions n t).card := Finset.card_filter_le _ _
      have h₂ := two_mul_card_depthFunctions_le (n := n) t
      exact_mod_cast (show 2 * H.card ≤ (4 * n + 4) ^ 2 ^ t by omega)
    calc (P.toOuterMeasure (⋃ f ∈ H, Bad f)).toReal
        ≤ H.card * (2 * e) := toOuterMeasure_toReal_le_card_mul P H Bad
          (fun _ hx => by simpa using hx) hBad
      _ = 2 * H.card * e := by ring
      _ ≤ ((4 * n + 4 : ℕ) : ℝ) ^ 2 ^ t * e := mul_le_mul_of_nonneg_right hHcard (Real.exp_pos _).le
      _ < 1 := hK
  obtain ⟨y, hy, -⟩ := (toOuterMeasure_toReal_pos_iff P (⋃ f ∈ H, Bad f)ᶜ).1
    (by linarith [toOuterMeasure_toReal_add_compl P (⋃ f ∈ H, Bad f)])
  refine ⟨Finset.univ.filter fun x => y x = true, fun F hF => ?_⟩
  have hFH : F.eval interpretation ∈ H :=
    Finset.mem_filter.2 ⟨(eval_mem_depthFunctions F hF).1, F, hF, rfl⟩
  have hnot : ¬ 2 * Y y ≤ 3 * X (F.eval interpretation) y := fun h =>
    hy (Set.mem_biUnion (Finset.mem_coe.2 hFH) h)
  have hX : X (F.eval interpretation) y =
      ((Finset.univ.filter fun x => y x = true).filter
        fun x => F.eval interpretation x = g x).card := by
    simp only [X, scoreX, Finset.filter_filter, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all
  have hY : Y y = (Finset.univ.filter fun x => y x = true).card := by
    simp only [Y, scoreY, Finset.card_filter]
    push_cast
    rfl
  rw [hX, hY] at hnot
  push Not at hnot
  exact_mod_cast hnot

/-- **[ChukhinKulikovMihajlinSmal2026], Lemma 6.3** (printed pp. 15–16; PDF pp. 16–17). Let
`g : {0, 1}ⁿ → {0, 1}` and `t ≥ 0`. Suppose that every nonempty `S ⊆ {0, 1}ⁿ` admits a formula of
`binaryCost` depth at most `t` that agrees with `g` on at least `2|S|/3` points of `S`. Then
`D(g) ≤ t + 4 ⌈log₂ n⌉ + ⌈log₂(4n + 4)⌉ + 32` (`D(g) ≤ t + O(log n)`).

Otherwise `D(g)` exceeds `d + 18 + 3 ⌈log₂ n⌉` for `d = ⌈log₂ n⌉ + ⌈log₂ K⌉ ≥ t` with
`K = 14117 · 2^t · (4n + 4)`. Then a spread hard distribution exists
(`exists_spread_hardDistribution_of_lt_formulaDepth`), and rounding it
(`exists_hardSet_of_spread`) gives a set `S` violating the assumption. Such an `S` is nonempty,
since on the empty set the strict inequality `0 < 0` fails. -/
theorem formulaDepth_le_add_of_forall_exists_agree (g : BooleanFunction n) (t : ℕ)
    (h : ∀ S : Finset (BitString n), S.Nonempty → ∃ F : Formula signature n,
      F.depthWith binaryCost ≤ t ∧
        2 * S.card ≤ 3 * (S.filter fun x => F.eval interpretation x = g x).card) :
    formulaDepth g ≤ t + 4 * Nat.clog 2 n + Nat.clog 2 (4 * n + 4) + 32 := by
  have hclog : Nat.clog 2 (hardSetSize n t) ≤ t + Nat.clog 2 (4 * n + 4) + 14 := by
    refine Nat.clog_le_of_le_pow ?_
    have h₁ := Nat.le_pow_clog one_lt_two (4 * n + 4)
    calc hardSetSize n t = 14117 * 2 ^ t * (4 * n + 4) := rfl
      _ ≤ 2 ^ 14 * 2 ^ t * 2 ^ Nat.clog 2 (4 * n + 4) := by
          gcongr
          norm_num
      _ = 2 ^ (t + Nat.clog 2 (4 * n + 4) + 14) := by
          rw [← pow_add, ← pow_add]
          ring_nf
  suffices hK : formulaDepth g ≤ 4 * Nat.clog 2 n + Nat.clog 2 (hardSetSize n t) + 18 by omega
  by_contra hlt
  push Not at hlt
  set K := hardSetSize n t
  obtain ⟨ν, hν, hacc⟩ := exists_spread_hardDistribution_of_lt_formulaDepth (K := K) g
    (by omega)
  have htK : t ≤ Nat.clog 2 K := by
    have : 2 ^ t ≤ K := by
      simp only [K, hardSetSize]
      have := Nat.one_le_two_pow (n := t)
      nlinarith
    exact (Nat.clog_pow 2 t one_lt_two).symm.le.trans (Nat.clog_mono_right 2 this)
  obtain ⟨S, hS⟩ := exists_hardSet_of_spread g hν
    (fun F hF => hacc F (hF.trans (by omega))) (pow_mul_exp_hardSetSize_lt_one n t)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hS (.const false) (by simp)
  obtain ⟨F, hF, hagree⟩ := h S hne
  have := hS F hF
  omega

-- Concrete nonvacuous consequence at `n = 80, t = 0`: some 80-bit function has formula depth
-- above `69 = 0 + 4 ⌈log₂ 80⌉ + ⌈log₂ 324⌉ + 32`, so Lemma 6.3 yields a nonempty set `S` on
-- which no depth-`0` formula agrees with `g` on `2|S|/3` points.
private example : ∃ g : BooleanFunction 80, ∃ S : Finset (BitString 80), S.Nonempty ∧
    ∀ F : Formula signature 80, F.depthWith binaryCost ≤ 0 →
      3 * (S.filter fun x => F.eval interpretation x = g x).card < 2 * S.card := by
  obtain ⟨g, hg⟩ := exists_lt_formulaDepth (n := 80) (t := 69) (by
    have hpow {a b c : ℕ} (ha : a ≤ 2 ^ 9) (hbc : 9 * b ≤ c) : a ^ b < 2 * 2 ^ c := by
      have h₁ : a ^ b ≤ 2 ^ c :=
        (Nat.pow_le_pow_left ha b).trans ((pow_mul 2 9 b).symm.le.trans
          (Nat.pow_le_pow_right two_pos hbc))
      have h₂ : 0 < 2 ^ c := pow_pos two_pos c
      omega
    exact hpow (by norm_num) (by norm_num))
  refine ⟨g, ?_⟩
  by_contra hno
  push Not at hno
  have h := formulaDepth_le_add_of_forall_exists_agree g 0 fun S hS => by
    obtain ⟨F, hF, hagree⟩ := hno S hS
    exact ⟨F, hF, hagree⟩
  have h80 : Nat.clog 2 80 = 7 := by decide
  have h324 : Nat.clog 2 (4 * 80 + 4) = 9 := by decide
  omega

end Cslib.Circuits.Boolean
