/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Littlestone
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Randomized
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Agnostic online learning regret lower bounds

This module proves the lower-bound half of the agnostic online learning theorem of Ben-David, Pál,
and Shalev-Shwartz [BenDavidPalShalevShwartz2009]: for every binary concept class
`C : ConceptClass α Bool` with a shattered mistake tree of height `d ≥ 1` (in particular, whenever
`d ≤ littlestoneDim C`), every randomized online learner `A` suffers expected regret at least
`Ω(√(d T))` against an oblivious adversary over `T ≥ d` rounds.

**Proof outline.**

1. **Khintchine `L¹` lower bound:** Instantiating the optimal-constant Khintchine–Kahane inequality
   (`BitString.expect_norm_sum_sq_le_two_mul_sq`, in
   `CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane`) together with the Rademacher
   second moment (`BitString.expect_sq_sum_mul_signVal`) on unit weights gives
   `√(k / 2) ≤ 𝔼 |∑ r : Fin k, signVal (b r)|`.
2. **Shattered-tree block adversary:** Given a shattered mistake tree `T` of height `d` and block
   length `k`, the adversary draws `d` independent blocks of `k` uniform random labels
   `σ : Fin d → Fin k → Bool`, repeats each tree node's instance `k` times with the block's labels,
   and descends along the majority branch.
   * For *every* randomized learner `A`, averaging over `σ` gives
     `𝔼_σ [expectedMistakes A S_σ] = d k / 2`, because each round's label is uniform and
     independent of the history before it.
   * For every `σ`, some realizing concept `c_σ ∈ C` agrees with every majority branch and therefore
     makes exactly `d k / 2 - (1 / 2) ∑ j, |∑ r, signVal (σ j r)|` mistakes.
   * Applying the Khintchine lower bound to each block and averaging over `σ` yields an oblivious
     sequence of length `d k` with expected regret at least `√(d (d k) / 8)`
     (`exists_expectedMistakes_ge_of_hasMistakeTree_mul`) [BenDavidPalShalevShwartz2009].
3. **General horizon `T ≥ d` and realizable / infinite-dimension corollaries:** Setting
   `k = T / d ≥ 1` (`d k ≥ T / 2`) and padding the remaining `T % d` rounds with `(x₀, c x₀)`
   (where `c` makes `0` extra mistakes) produces an exact-length `T` sequence with expected regret
   at least `√(d T / 16)` (`exists_expectedMistakes_ge_of_hasMistakeTree`,
   `exists_expectedMistakes_ge_of_le_littlestoneDim`). The constant `1 / 4 = 1 / √16` comes from
   the sharp Khintchine constant `1 / √2` and integer block rounding `d ⌊T / d⌋ ≥ T / 2`
   (compare the `√(d T / 8)` constant on exact multiples `d ∣ T` [BenDavidPalShalevShwartz2009]).
   Specializing to `k = 1` gives the randomized realizable mistake lower bound `d / 2`
   (`exists_realizable_expectedMistakes_ge_of_hasMistakeTree`) and linear `T / 2` regret whenever
   `littlestoneDim C = ⊤` (`exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top`).

## Main results

* `exists_expectedMistakes_ge_of_hasMistakeTree_mul`:
  `√(d (d k) / 8)` agnostic regret lower bound on exact block horizon `d * k`.
* `exists_realizable_expectedMistakes_ge_of_hasMistakeTree`:
  `d / 2` randomized realizable mistake lower bound from a complete `d`-mistake tree.
* `exists_expectedMistakes_ge_of_hasMistakeTree`,
  `exists_expectedMistakes_ge_of_le_littlestoneDim`,
  `exists_expectedMistakes_ge_of_littlestoneDim_eq`:
  `√(d T / 16)` agnostic regret lower bound for every horizon `T ≥ d` (`d ≥ 1`).
* `exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top`:
  classes of infinite Littlestone dimension incur linear `T / 2` expected regret on realizable
  sequences of every length `T`.

## References

* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*][Littlestone1988]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)
open Finset BitString
open scoped BigOperators

/-! ### Khintchine `L¹` lower bound for unweighted Rademacher sums -/

section Khintchine

private theorem expect_abs_sum_signVal_ge (k : ℕ) :
    √((k : ℝ) / 2) ≤ 𝔼 b : Fin k → Bool, |∑ r : Fin k, signVal (b r)| := by
  have hkk := expect_norm_sum_sq_le_two_mul_sq (fun _ : Fin k => (1 : ℝ))
  have h2 := expect_sq_sum_mul_signVal (fun _ : Fin k => (1 : ℝ))
  simp only [smul_eq_mul, mul_one, one_mul, one_pow, Real.norm_eq_abs, sq_abs,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hkk h2
  have hdiv : (k : ℝ) / 2 ≤ (𝔼 b : Fin k → Bool, |∑ r : Fin k, signVal (b r)|) ^ 2 := by
    linarith
  have hnonneg : 0 ≤ 𝔼 b : Fin k → Bool, |∑ r : Fin k, signVal (b r)| :=
    Finset.expect_nonneg fun _ _ => abs_nonneg _
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hnonneg)

end Khintchine

/-! ### Uniform-label expectation of `expectedMistakes` -/

section UniformExpectation

variable {α : Type*}

private theorem expect_pmf_bool_not (p : PMF Bool) : 𝔼 c : Bool, (p (!c)).toReal = 1 / 2 := by
  have hsum : (p false).toReal + (p true).toReal = 1 := by
    have h := Probability.PMF.sum_toReal p
    rw [Fintype.sum_bool] at h
    linarith
  rw [Fintype.expect_bool, Bool.not_false, Bool.not_true]
  linarith

private theorem expect_expectedMistakes_ofFn_uniform (A : RandomizedLearner α) (x : α) (k : ℕ) :
    𝔼 b : Fin k → Bool, expectedMistakes A (List.ofFn fun r : Fin k => (x, b r)) = (k : ℝ) / 2 := by
  have hrew : ∀ b : Fin k → Bool,
      expectedMistakes A (List.ofFn fun r : Fin k => (x, b r)) =
        ∑ t : Fin k, (A ((List.ofFn fun r : Fin k => (x, b r)).take t) x (!(b t))).toReal :=
    fun b => by
      rw [expectedMistakes_eq]
      exact Fintype.sum_equiv (finCongr (List.length_ofFn)) _ _ fun t => by
        have hget : (List.ofFn fun r : Fin k => (x, b r))[t.val]'t.isLt =
            (x, b (finCongr List.length_ofFn t)) := List.getElem_ofFn t.isLt
        change (A ((List.ofFn fun r : Fin k => (x, b r)).take t.val)
            ((List.ofFn fun r : Fin k => (x, b r))[t.val]'t.isLt).1
            (!((List.ofFn fun r : Fin k => (x, b r))[t.val]'t.isLt).2)).toReal = _
        rw [hget]
        simp only [finCongr_apply, Fin.val_cast]
  simp_rw [hrew]
  rw [expect_sum_comm]
  have hterm : ∀ t : Fin k,
      𝔼 b : Fin k → Bool, (A ((List.ofFn fun r : Fin k => (x, b r)).take t) x (!(b t))).toReal =
        1 / 2 := fun t => by
    rw [← Fintype.expect_expect_update_pi
      (fun b : Fin k → Bool =>
        (A ((List.ofFn fun r : Fin k => (x, b r)).take t) x (!(b t))).toReal) t]
    have htake : ∀ (b : Fin k → Bool) (c : Bool),
        (List.ofFn fun r : Fin k => (x, Function.update b t c r)).take t =
          (List.ofFn fun r : Fin k => (x, b r)).take t := fun b c => by
      refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
      · simp
      · have hit : i < t.val := by
          simp only [List.length_take, List.length_ofFn, min_eq_left t.isLt.le] at hi₁
          exact hi₁
        have hne : (⟨i, hit.trans t.isLt⟩ : Fin k) ≠ t := fun h =>
          Nat.ne_of_lt hit (congrArg Fin.val h)
        simp only [List.getElem_take, List.getElem_ofFn, Function.update_of_ne hne]
    simp_rw [htake, Function.update_self, expect_pmf_bool_not, Fintype.expect_const]
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end UniformExpectation

/-! ### Shattered mistake-tree block adversary -/

section BlockAdversary

variable {α : Type*}

private def majorityBranch {k : ℕ} (y₀ y₁ : Bool) (b : Fin k → Bool) : Bool :=
  decide (#(univ.filter fun r : Fin k => b r = y₀) < #(univ.filter fun r : Fin k => b r = y₁))

private def blockSeq :
    {d : ℕ} → MistakeTree α Bool d → (k : ℕ) → (Fin d → Fin k → Bool) → List (α × Bool)
  | 0, .leaf, _, _ => []
  | _ + 1, .node x y₀ y₁ _ left right, k, σ =>
      (List.ofFn fun r : Fin k => (x, σ 0 r)) ++
        blockSeq (if majorityBranch y₀ y₁ (σ 0) then right else left) k (σ ∘ Fin.succ)

private def blockPath :
    {d : ℕ} → MistakeTree α Bool d → (k : ℕ) → (Fin d → Fin k → Bool) → Fin d → Bool
  | 0, .leaf, _, _ => Fin.elim0
  | _ + 1, .node _ y₀ y₁ _ left right, k, σ =>
      Fin.cons (majorityBranch y₀ y₁ (σ 0))
        (blockPath (if majorityBranch y₀ y₁ (σ 0) then right else left) k (σ ∘ Fin.succ))

private theorem length_blockSeq {d : ℕ} (T : MistakeTree α Bool d) (k : ℕ)
    (σ : Fin d → Fin k → Bool) : (blockSeq T k σ).length = d * k := by
  induction d with
  | zero =>
    cases T
    simp [blockSeq]
  | succ d ih =>
    cases T with
    | node x y₀ y₁ hne left right =>
      simp only [blockSeq, List.length_append, List.length_ofFn,
        ih (if majorityBranch y₀ y₁ (σ 0) then right else left) (σ ∘ Fin.succ)]
      ring

private theorem expect_expectedMistakes_blockSeq (A : RandomizedLearner α) {d : ℕ}
    (T : MistakeTree α Bool d) (k : ℕ) :
    𝔼 σ : Fin d → Fin k → Bool, expectedMistakes A (blockSeq T k σ) = (d * k : ℝ) / 2 := by
  induction d generalizing A with
  | zero =>
    cases T
    simp only [blockSeq, expectedMistakes_nil, Fintype.expect_const, Nat.cast_zero, zero_mul,
      zero_div]
  | succ d ih =>
    cases T with
    | node x y₀ y₁ hne left right =>
      rw [Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (d + 1) => Fin k → Bool).symm
        (fun σ : Fin (d + 1) → Fin k → Bool =>
          expectedMistakes A (blockSeq (.node x y₀ y₁ hne left right) k σ))
        (fun p : (Fin k → Bool) × (Fin d → Fin k → Bool) =>
          expectedMistakes A (blockSeq (.node x y₀ y₁ hne left right) k (Fin.cons p.1 p.2)))
        fun σ => by
          change expectedMistakes A (blockSeq (.node x y₀ y₁ hne left right) k σ) =
            expectedMistakes A (blockSeq (.node x y₀ y₁ hne left right) k
              (Fin.cons (σ 0) (Fin.tail σ)))
          rw [Fin.cons_self_tail]]
      rw [Fintype.expect_prod_type]
      have hsplit : ∀ (b : Fin k → Bool) (σ' : Fin d → Fin k → Bool),
          expectedMistakes A (blockSeq (.node x y₀ y₁ hne left right) k (Fin.cons b σ')) =
            expectedMistakes A (List.ofFn fun r : Fin k => (x, b r)) +
              expectedMistakes (fun h y => A ((List.ofFn fun r : Fin k => (x, b r)) ++ h) y)
                (blockSeq (if majorityBranch y₀ y₁ b then right else left) k σ') := fun b σ' => by
        simp only [blockSeq, Fin.cons_zero, Fin.cons_comp_succ, expectedMistakes_append]
      simp_rw [hsplit, Finset.expect_add_distrib, Fintype.expect_const, ih]
      rw [expect_expectedMistakes_ofFn_uniform, Fintype.expect_const]
      push_cast
      ring

private theorem sum_signVal_eq_sub_card_filter {k : ℕ} (b : Fin k → Bool) :
    ∑ r : Fin k, signVal (b r) =
      (#(univ.filter fun r : Fin k => b r = false) : ℝ) -
        (#(univ.filter fun r : Fin k => b r = true) : ℝ) := by
  have hpt (r : Fin k) :
      signVal (b r) = (if b r = false then (1 : ℝ) else 0) - (if b r = true then 1 else 0) := by
    cases b r <;> simp [signVal_false, signVal_true]
  simp_rw [hpt, sum_sub_distrib, sum_boole]

private theorem two_mul_countP_ofFn_majority {k : ℕ} (x : α) {y₀ y₁ : Bool} (hne : y₀ ≠ y₁)
    (b : Fin k → Bool) {c : α → Bool}
    (hc : c x = if majorityBranch y₀ y₁ b then y₁ else y₀) :
    2 * (((List.ofFn fun r : Fin k => (x, b r)).countP fun p => decide (c p.1 ≠ p.2) : ℕ) : ℝ) =
      (k : ℝ) - |∑ r : Fin k, signVal (b r)| := by
  have hcount : ((List.ofFn fun r : Fin k => (x, b r)).countP fun p => decide (c p.1 ≠ p.2)) =
      #(univ.filter fun r : Fin k => c x ≠ b r) := by
    rw [List.countP_ofFn]
    congr 1
  set n₀ : ℕ := #(univ.filter fun r : Fin k => b r = y₀)
  set n₁ : ℕ := #(univ.filter fun r : Fin k => b r = y₁)
  have hbool (u v z : Bool) (h : u ≠ v) : u ≠ z ↔ z = v := by
    cases u <;> cases v <;> cases z <;> simp_all
  have hne0 : (univ.filter fun r : Fin k => y₀ ≠ b r) = univ.filter fun r => b r = y₁ :=
    filter_congr fun r _ => hbool y₀ y₁ (b r) hne
  have hne1 : (univ.filter fun r : Fin k => y₁ ≠ b r) = univ.filter fun r => b r = y₀ :=
    filter_congr fun r _ => hbool y₁ y₀ (b r) hne.symm
  have hsum_card : n₀ + n₁ = k := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun r => b r = y₀)
    have hnot : (univ.filter fun r : Fin k => ¬ b r = y₀) = univ.filter fun r => b r = y₁ :=
      filter_congr fun r _ => (ne_comm.trans (hbool y₀ y₁ (b r) hne))
    simpa only [n₀, n₁, hnot, card_univ, Fintype.card_fin] using h
  have hmin : #(univ.filter fun r : Fin k => c x ≠ b r) = min n₀ n₁ := by
    rw [hc]
    unfold majorityBranch
    change #(univ.filter fun r => (if decide (n₀ < n₁) then y₁ else y₀) ≠ b r) = min n₀ n₁
    by_cases hlt : n₀ < n₁
    · simp only [hlt, decide_true, ↓reduceIte, hne1, min_eq_left hlt.le]
      rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hne0,
        min_eq_right (Nat.le_of_not_lt hlt)]
      rfl
  have habs : |∑ r : Fin k, signVal (b r)| = |(n₀ : ℝ) - n₁| := by
    rw [sum_signVal_eq_sub_card_filter]
    cases y₀ <;> cases y₁
    · exact absurd rfl hne
    · rfl
    · exact abs_sub_comm _ _
    · exact absurd rfl hne
  rw [hcount, hmin, habs]
  rcases le_total n₀ n₁ with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (by cast_linarith)]
    cast_linarith
  · rw [min_eq_right hle, abs_of_nonneg (by cast_linarith)]
    cast_linarith

private theorem two_mul_countP_blockSeq {d : ℕ} (T : MistakeTree α Bool d) (k : ℕ)
    (σ : Fin d → Fin k → Bool) {c : α → Bool}
    (hc : ∀ p ∈ T.path (blockPath T k σ), c p.1 = p.2) :
    2 * (((blockSeq T k σ).countP fun p => decide (c p.1 ≠ p.2) : ℕ) : ℝ) =
      (d * k : ℝ) - ∑ j : Fin d, |∑ r : Fin k, signVal (σ j r)| := by
  induction d with
  | zero =>
    cases T
    simp [blockSeq]
  | succ d ih =>
    cases T with
    | node x y₀ y₁ hne left right =>
      have hhead : c x = if majorityBranch y₀ y₁ (σ 0) then y₁ else y₀ := by
        cases hdir : majorityBranch y₀ y₁ (σ 0) <;>
          simpa [blockPath, hdir] using hc (x, _) (by simp [blockPath, hdir])
      have htail : ∀ p ∈ (if majorityBranch y₀ y₁ (σ 0) then right else left).path
          (blockPath (if majorityBranch y₀ y₁ (σ 0) then right else left) k (σ ∘ Fin.succ)),
          c p.1 = p.2 := fun p hp => by
        cases hdir : majorityBranch y₀ y₁ (σ 0) <;>
          simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hp
        · exact hc p (by simp [blockPath, hdir, hp])
        · exact hc p (by simp [blockPath, hdir, hp])
      simp only [blockSeq, List.countP_append, Nat.cast_add, mul_add]
      rw [two_mul_countP_ofFn_majority x hne (σ 0) hhead,
        ih (if majorityBranch y₀ y₁ (σ 0) then right else left) (σ ∘ Fin.succ) htail,
        Fin.sum_univ_succ]
      simp only [Function.comp_apply]
      push_cast
      ring

end BlockAdversary

/-! ### Agnostic online regret lower bounds -/

section LowerBounds

variable {α : Type*}

/-- **Agnostic online learning regret lower bound on exact block horizon `d * k`**
[BenDavidPalShalevShwartz2009]: if `C` has a complete mistake tree of height `d`, then for every
block length `k` and every randomized learner `A`, there is an oblivious sequence `S` of length
`d * k` and a concept `c ∈ C` such that `A`'s expected mistakes exceed those of `c` by at least
`√(d (d k) / 8)`. -/
theorem exists_expectedMistakes_ge_of_hasMistakeTree_mul {C : ConceptClass α Bool}
    {d : ℕ} (hT : HasMistakeTree d C) (k : ℕ) (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = d * k ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((d * (d * k) : ℝ) / 8) ≤
        expectedMistakes A S := by
  obtain ⟨T, hShat⟩ := hasMistakeTree_iff_exists_tree.mp hT
  choose concept hconcept_mem hconcept_agree using fun σ : Fin d → Fin k → Bool =>
    hShat (blockPath T k σ)
  have hregret : ∀ σ : Fin d → Fin k → Bool,
      expectedMistakes A (blockSeq T k σ) -
          (((blockSeq T k σ).countP fun p => decide (concept σ p.1 ≠ p.2) : ℕ) : ℝ) =
        expectedMistakes A (blockSeq T k σ) - (d * k : ℝ) / 2 +
          (1 / 2) * ∑ j : Fin d, |∑ r : Fin k, signVal (σ j r)| := fun σ => by
    have h2 := two_mul_countP_blockSeq T k σ (hconcept_agree σ)
    linarith
  have hexp_sum :
      𝔼 σ : Fin d → Fin k → Bool, ∑ j : Fin d, |∑ r : Fin k, signVal (σ j r)| =
        (d : ℝ) * 𝔼 b : Fin k → Bool, |∑ r : Fin k, signVal (b r)| := by
    rw [expect_sum_comm]
    have hcoord : ∀ j : Fin d,
        (𝔼 σ : Fin d → Fin k → Bool, |∑ r : Fin k, signVal (σ j r)|) =
          𝔼 b : Fin k → Bool, |∑ r : Fin k, signVal (b r)| := fun j => by
      let e : (Fin d → Fin k → Bool) ≃ (Fin k → Bool) × ({i : Fin d // i ≠ j} → Fin k → Bool) :=
        Equiv.piSplitAt j (fun _ : Fin d => Fin k → Bool)
      rw [Fintype.expect_equiv e
        (fun σ : Fin d → Fin k → Bool => |∑ r : Fin k, signVal (σ j r)|)
        (fun p => |∑ r : Fin k, signVal (p.1 r)|) fun _ => rfl,
        Fintype.expect_prod_type]
      simp only [Fintype.expect_const]
    simp_rw [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_regret :
      √((d * (d * k) : ℝ) / 8) ≤
        𝔼 σ : Fin d → Fin k → Bool,
          (expectedMistakes A (blockSeq T k σ) -
            (((blockSeq T k σ).countP fun p => decide (concept σ p.1 ≠ p.2) : ℕ) : ℝ)) := by
    simp_rw [hregret]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, expect_expectedMistakes_blockSeq,
      Fintype.expect_const, sub_self, zero_add, ← Finset.mul_expect, hexp_sum]
    have hkh := expect_abs_sum_signVal_ge k
    have hsqrt_eq : √((d * (d * k) : ℝ) / 8) = (1 / 2) * ((d : ℝ) * √((k : ℝ) / 2)) := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc √((d * (d * k) : ℝ) / 8)
          = √(((d : ℝ) / 2) ^ 2 * ((k : ℝ) / 2)) := by congr 1; ring
        _ = √(((d : ℝ) / 2) ^ 2) * √((k : ℝ) / 2) := Real.sqrt_mul (sq_nonneg _) _
        _ = ((d : ℝ) / 2) * √((k : ℝ) / 2) := by rw [Real.sqrt_sq (by positivity)]
        _ = (1 / 2) * ((d : ℝ) * √((k : ℝ) / 2)) := by ring
    rw [hsqrt_eq]
    gcongr
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_le_expect univ_nonempty hexp_regret
  refine ⟨blockSeq T k σ, length_blockSeq T k σ, concept σ, hconcept_mem σ, ?_⟩
  linarith

/-- **Randomized realizable mistake lower bound** [BenDavidPalShalevShwartz2009, §2],
[Littlestone1988]: if `C` has a complete mistake tree of height `d`, then every randomized learner
suffers at least `d / 2` expected mistakes on some realizable sequence of length `d`. -/
theorem exists_realizable_expectedMistakes_ge_of_hasMistakeTree {C : ConceptClass α Bool}
    {d : ℕ} (hT : HasMistakeTree d C) (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = d ∧ Realizable C S ∧
      (d : ℝ) / 2 ≤ expectedMistakes A S := by
  obtain ⟨T, hShat⟩ := hasMistakeTree_iff_exists_tree.mp hT
  have hexp := expect_expectedMistakes_blockSeq A T 1
  rw [Nat.cast_one, mul_one] at hexp
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_le_expect univ_nonempty hexp.ge
  obtain ⟨c, hc_mem, hc_agree⟩ := hShat (blockPath T 1 σ)
  have hcount0 : ((blockSeq T 1 σ).countP fun p => decide (c p.1 ≠ p.2)) = 0 := by
    have h2 := two_mul_countP_blockSeq T 1 σ hc_agree
    have hsum1 : ∑ j : Fin d, |∑ r : Fin 1, signVal (σ j r)| = (d : ℝ) := by
      simp only [Fin.sum_univ_one, abs_signVal, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [Nat.cast_one, mul_one, hsum1, sub_self] at h2
    have hzero : (((blockSeq T 1 σ).countP fun p => decide (c p.1 ≠ p.2) : ℕ) : ℝ) = 0 := by
      linarith
    exact_mod_cast hzero
  have hreal : Realizable C (blockSeq T 1 σ) := by
    refine ⟨c, hc_mem, fun p hp => ?_⟩
    have hfalse := List.countP_eq_zero.mp hcount0 p hp
    simpa using hfalse
  exact ⟨blockSeq T 1 σ, by simpa using length_blockSeq T 1 σ, hreal, hσ⟩

/-- **Agnostic online learning regret lower bound `Ω(√(d T))`** [BenDavidPalShalevShwartz2009]:
if `C` has a complete mistake tree of height `d ≥ 1`, then for every horizon `T ≥ d` and every
randomized learner `A`, there is an oblivious sequence `S` of exact length `T` and a concept
`c ∈ C` such that `A`'s expected mistakes exceed those of `c` by at least `√(d T / 16)`. -/
theorem exists_expectedMistakes_ge_of_hasMistakeTree {C : ConceptClass α Bool}
    {d T : ℕ} (hd : 1 ≤ d) (hT : HasMistakeTree d C) (hdT : d ≤ T) (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = T ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((d * T : ℝ) / 16) ≤
        expectedMistakes A S := by
  obtain ⟨x₀, _, _, _, _, _⟩ := hasMistakeTree_succ.mp (hT.of_le hd)
  set k : ℕ := T / d
  have hk : 1 ≤ k := Nat.div_pos hdT hd
  obtain ⟨S₀, hS₀len, c, hc, hS₀reg⟩ := exists_expectedMistakes_ge_of_hasMistakeTree_mul hT k A
  set pad : List (α × Bool) := List.replicate (T % d) (x₀, c x₀)
  refine ⟨S₀ ++ pad, ?_, c, hc, ?_⟩
  · rw [List.length_append, hS₀len, List.length_replicate, Nat.div_add_mod]
  · have hpad_count : (pad.countP fun p => decide (c p.1 ≠ p.2)) = 0 := by
      simp [pad]
    have hcount_eq : ((S₀ ++ pad).countP fun p => decide (c p.1 ≠ p.2)) =
        (S₀.countP fun p => decide (c p.1 ≠ p.2)) := by
      rw [List.countP_append, hpad_count, add_zero]
    have hle : T ≤ 2 * (d * k) := by
      have hdm : d * k + T % d = T := Nat.div_add_mod T d
      have hmod : T % d < d := Nat.mod_lt T (by omega)
      nlinarith
    have hsqrt_le : √((d * T : ℝ) / 16) ≤ √((d * (d * k) : ℝ) / 8) := by
      refine Real.sqrt_le_sqrt ?_
      cast_nlinarith
    have hm_le : expectedMistakes A S₀ ≤ expectedMistakes A (S₀ ++ pad) := by
      rw [expectedMistakes_append]
      linarith [expectedMistakes_nonneg (fun h x => A (S₀ ++ h) x) pad]
    rw [hcount_eq]
    linarith

/-- **Agnostic online regret lower bound in terms of `littlestoneDim`**: for any concept class `C`
with `(d : ℕ∞) ≤ littlestoneDim C` (`1 ≤ d ≤ T`), every randomized learner suffers expected regret
at least `√(d T / 16)` on some sequence of length `T`. -/
theorem exists_expectedMistakes_ge_of_le_littlestoneDim {C : ConceptClass α Bool}
    {d T : ℕ} (hd : 1 ≤ d) (hdim : (d : ℕ∞) ≤ littlestoneDim C) (hdT : d ≤ T)
    (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = T ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((d * T : ℝ) / 16) ≤
        expectedMistakes A S := by
  have hC : C.Nonempty :=
    nonempty_of_littlestoneDim_pos (lt_of_lt_of_le (by exact_mod_cast hd) hdim)
  exact exists_expectedMistakes_ge_of_hasMistakeTree hd
    (hasMistakeTree_of_le_littlestoneDim hC hdim) hdT A

/-- **Agnostic online regret lower bound for classes of finite Littlestone dimension `d ≥ 1`**
[BenDavidPalShalevShwartz2009]: if `littlestoneDim C = d` (`1 ≤ d ≤ T`), every randomized learner
suffers expected regret at least `√(d T / 16)` on some sequence of length `T`. -/
theorem exists_expectedMistakes_ge_of_littlestoneDim_eq {C : ConceptClass α Bool}
    {d T : ℕ} (hd : 1 ≤ d) (hdim : littlestoneDim C = d) (hdT : d ≤ T) (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = T ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((d * T : ℝ) / 16) ≤
        expectedMistakes A S :=
  exists_expectedMistakes_ge_of_le_littlestoneDim hd hdim.ge hdT A

/-- **Necessity of finite Littlestone dimension for sublinear regret**
[BenDavidPalShalevShwartz2009; ShalevShwartzBenDavid2014]: if `littlestoneDim C = ⊤`, then for
every horizon `T` and every randomized learner `A`, there is a realizable sequence `S` of length
`T` on which `A` suffers at least `T / 2` expected mistakes (linear `Ω(T)` regret). -/
theorem exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top
    {C : ConceptClass α Bool} (hinf : littlestoneDim C = ⊤) (T : ℕ)
    (A : RandomizedLearner α) :
    ∃ S : List (α × Bool), S.length = T ∧ Realizable C S ∧
      (T : ℝ) / 2 ≤ expectedMistakes A S := by
  have hC : C.Nonempty := nonempty_of_littlestoneDim_pos (by simp [hinf])
  exact exists_realizable_expectedMistakes_ge_of_hasMistakeTree
    (hasMistakeTree_of_le_littlestoneDim hC (by simp [hinf])) A

end LowerBounds

end Cslib.MachineLearning.OnlineLearning.MistakeBound
