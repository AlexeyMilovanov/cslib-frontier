/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import Mathlib.Tactic.IntervalCases
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagLaw
public import CslibFrontier.Probability.FlagCompletion

/-!
# Insertion sums of centered indicators

Fix events `H_0, …, H_{N-1}` and a centering constant `c`. Inserting the centered indicators
`1_{H_i} - c` in the order of a permutation `π`, in the flag completion
(`Cslib.SubspaceExpr.FlagCompletion.insertionSpace`), gives after `k` steps the integer flag of the
thresholds of the first `k` events in that order, shifted by `-k c`
(`Cslib.SubspaceExpr.Flag.insertionSum_eq`) [OpenAI2026HamiltonianPermanent, Section 10.3]. Its
squared norm is the second moment of this integer flag, so the second-moment bound of random
insertion (`Cslib.InsertionSpace.expect_norm_insertionSum_sq_le`) controls the thresholds of a
random insertion order (`Cslib.SubspaceExpr.Flag.expect_sq_prefixFlag_le`).

## Main definitions

* `Flag.prefixThr` and `Flag.prefixFlag` give the thresholds and the shifted integer flag
  of a prefix. There are `N + 1` thresholds so that the last threshold stays zero.
* `Flag.centeredInd` represents one centered event in the completion.

## Main results

* `Flag.insertionSum_eq` identifies a partial insertion with the shifted prefix flag.
* `Flag.dist_insertionSum_sq` and `Flag.expect_sq_prefixFlag_le` control its second moment.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset UniformSpace
open scoped BigOperators

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K]

namespace Flag

variable {N : ℕ} (H : Fin N → PPExpr K J Unit)

/-- The thresholds after inserting the first `k` events in the order `π`. -/
@[expose] def prefixThr (π : Equiv.Perm (Fin N)) (k : ℕ) (hk : k ≤ N) :
    Fin (N + 1) → PPExpr K J Unit :=
  thresholds (m := N + 1) fun i : Fin k => H (π (Fin.castLE hk i))

theorem nested_prefixThr (π : Equiv.Perm (Fin N)) (k : ℕ) (hk : k ≤ N) :
    Nested (prefixThr H π k hk) :=
  nested_thresholds _

/-- The integer flag of the first `k` insertions in the order `π`, shifted by `-k c`. -/
@[expose] def prefixFlag (π : Equiv.Perm (Fin N)) (c : ℝ) (k : ℕ) (hk : k ≤ N) : Flag K J :=
  intFlag (prefixThr H π k hk) (nested_prefixThr H π k hk) (k * c)

variable (D : DimCalculus K J) (c : ℝ)

/-- The centered indicators `1_{H_i} - c` as points of the flag completion. -/
@[expose] noncomputable def centeredInd (i : Fin N) (_ : Unit) : FlagCompletion D :=
  ((⟨indFlag (H i) c⟩ : FlagSpace K J D) : FlagCompletion D)

private theorem sqDist_zeroFlag_eq_expect (F : Flag K J) :
    F.sqDist zeroFlag D = F.expect D fun x => x ^ 2 := by
  rw [sqDist_zeroFlag, expect_sq]

private theorem expect_intFlag_zero_sq {m : ℕ} (hL : Nested (fun _ : Fin m => (PPExpr.zero Unit :
    PPExpr K J Unit))) :
    (intFlag (fun _ : Fin m => (PPExpr.zero Unit : PPExpr K J Unit)) hL 0).expect D
      (fun x => x ^ 2) = 0 := by
  refine sum_eq_zero fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [lev_of_lt _ (by simp [intFlag])]
    simp [intFlag]
  · rw [mass, intFlag_thr _ _ _ (mem_range.mp hk)]
    have h2 : D.dim ((intFlag (fun _ : Fin m => (PPExpr.zero Unit : PPExpr K J Unit)) hL 0).thr
        (k + 1)) = 0 := by
      by_cases hk1 : k + 1 < m + 1
      · rw [intFlag_thr _ _ _ hk1]
        simp [intThr, D.dim_zero_expr]
      · rw [thr_of_le _ (by simpa [intFlag] using (Nat.le_of_not_lt hk1)), D.dim_zero_expr]
    rw [h2]
    simp [intThr, show k ≠ 0 by omega, D.dim_zero_expr]

/-- **The insertion sum is the integer flag of the prefix thresholds.** -/
theorem insertionSum_eq (π : Equiv.Perm (Fin N)) (ξ : Fin N → Unit) :
    ∀ (k : ℕ) (hk : k ≤ N), (FlagCompletion.insertionSpace D).insertionSum
      (centeredInd H D c) π ξ k =
        ((⟨prefixFlag H π c k hk⟩ : FlagSpace K J D) : FlagCompletion D)
  | 0, _ => by
    refine (eq_of_dist_eq_zero ?_).symm
    rw [InsertionSpace.insertionSum_zero]
    change dist _ (FlagCompletion.base D) = 0
    rw [FlagCompletion.base, Completion.dist_eq, FlagSpace.dist_def, FlagSpace.zero]
    change √((prefixFlag H π c 0 _).sqDist zeroFlag D) = 0
    rw [sqDist_zeroFlag_eq_expect, prefixFlag, show ((0 : ℕ) : ℝ) * c = 0 by simp]
    simp only [prefixThr, thresholds]
    rw [expect_intFlag_zero_sq, Real.sqrt_zero]
  | k + 1, hk => by
    have hs := InsertionSpace.insertionSum_succ (S := FlagCompletion.insertionSpace D)
      (X := centeredInd H D c) π ξ ⟨k, by omega⟩
    simp only at hs
    rw [hs, insertionSum_eq π ξ k (by omega)]
    change FlagCompletion.ins D _ _ = _
    rw [centeredInd, FlagCompletion.ins_coe]
    refine eq_of_dist_eq_zero ?_
    rw [Completion.dist_eq, FlagSpace.dist_def]
    change √((Flag.ins (prefixFlag H π c k _) (indFlag (H (π ⟨k, _⟩)) c)).sqDist
      (prefixFlag H π c (k + 1) hk) D) = 0
    have htop := thresholds_le_zero (m := N + 1)
      (fun i : Fin k => H (π (Fin.castLE (by omega) i))) (Fin.last N) (Nat.le_of_succ_le hk)
    have := sqDist_ins_intFlag (prefixThr H π k (by omega)) (nested_prefixThr H π k (by omega))
      (H (π ⟨k, by omega⟩)) D (by omega) htop (k * c) c
    have e1 : ((k + 1 : ℕ) : ℝ) * c = k * c + c := by simp [add_mul]
    rw [prefixFlag, prefixFlag, e1]
    exact (congrArg Real.sqrt this).trans Real.sqrt_zero

/-- The squared norm of the insertion sum is the second moment of the prefix flag. -/
theorem dist_insertionSum_sq (π : Equiv.Perm (Fin N)) (ξ : Fin N → Unit) :
    dist ((FlagCompletion.insertionSpace D).insertionSum (centeredInd H D c) π ξ N)
      (FlagCompletion.insertionSpace D).base ^ 2 =
        (prefixFlag H π c N le_rfl).expect D fun x => x ^ 2 := by
  rw [insertionSum_eq H D c π ξ N le_rfl]
  change dist _ (FlagCompletion.base D) ^ 2 = _
  rw [FlagCompletion.dist_coe_base_sq, sqDist_zeroFlag_eq_expect]

private theorem sum_mass (F : Flag K J) :
    ∑ k ∈ range F.n, F.mass D k = D.dim (PPExpr.top : PPExpr K J Unit) := by
  unfold mass
  rw [sum_range_sub', thr_of_le _ le_rfl, D.dim_zero_expr, sub_zero]
  exact D.dim_eq_of_eval_eq fun M _ _ S => by rw [eval_thr_zero, PPExpr.eval_top]

/-- A centered indicator has norm at most one when `dim_* X ≤ 1` and `0 ≤ c ≤ 1`. -/
private theorem expect_indFlag_sq_le (hD : D.dim (PPExpr.top : PPExpr K J Unit) ≤ 1)
    (G : PPExpr K J Unit) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (indFlag G c).expect D (fun x => x ^ 2) ≤ 1 := by
  have hlev : ∀ k ∈ range (indFlag G c).n, (indFlag G c).lev k ^ 2 ≤ 1 := fun k hk => by
    rw [lev_of_lt _ (mem_range.mp hk)]
    have : k < 2 := mem_range.mp hk
    simp only [indFlag, intFlag]
    interval_cases k
    · simp only [Nat.cast_zero, zero_sub, neg_sq]
      nlinarith
    · simp only [Nat.cast_one]
      nlinarith
  calc (indFlag G c).expect D (fun x => x ^ 2)
      ≤ ∑ k ∈ range (indFlag G c).n, (indFlag G c).mass D k * 1 :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hlev k hk) ((indFlag G c).mass_nonneg D k)
    _ = D.dim (PPExpr.top : PPExpr K J Unit) := by simp [sum_mass]
    _ ≤ 1 := hD

/-- **The second moment of a random insertion order** [OpenAI2026HamiltonianPermanent,
Section 10.3]: if the centered indicators are centered against every point `Q` of the flag
completion up to `ε ‖Q‖`, the integer flag of a uniformly random insertion order has second moment
at most `(√(5 N) + ε N)²`. Constant flags force `0 ≤ ε` unless the total mass is zero. -/
theorem expect_sq_prefixFlag_le (hD : D.dim (PPExpr.top : PPExpr K J Unit) ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {ε : ℝ}
    (hcenter : ∀ Q : FlagCompletion D, 𝔼 i, (FlagCompletion.insertionSpace D).pair Q
      (centeredInd H D c i ()) ≤ ε * dist Q (FlagCompletion.insertionSpace D).base) :
    𝔼 π : Equiv.Perm (Fin N), (prefixFlag H π c N le_rfl).expect D (fun x => x ^ 2) ≤
      (√(5 * N) + ε * N) ^ 2 := by
  rcases (D.dim_nonneg (PPExpr.top : PPExpr K J Unit)).eq_or_lt with hzero | hpos
  · have h (F : Flag K J) : F.expect D (fun x => x ^ 2) = 0 := by
      have hm := (sum_eq_zero_iff_of_nonneg fun k _ => F.mass_nonneg D k).mp
        ((sum_mass D F).trans hzero.symm)
      exact sum_eq_zero fun k hk => by rw [hm k hk, zero_mul]
    simp only [h, expect_const_zero]
    exact sq_nonneg _
  have hε : 0 ≤ ε := by
    -- Constant flags at opposite levels give opposite pairings with every indicator.
    let F (r : ℝ) : Flag K J := { zeroFlag with a := fun _ => r, a_mono := monotone_const }
    let Q (r : ℝ) : FlagCompletion D := ((⟨F r⟩ : FlagSpace K J D) : FlagCompletion D)
    have hopp (i : Fin N) :
        (FlagCompletion.insertionSpace D).pair (Q (-1)) (centeredInd H D c i ()) =
          -(FlagCompletion.insertionSpace D).pair (Q 1) (centeredInd H D c i ()) := by
      change FlagCompletion.pair D _ _ = -FlagCompletion.pair D _ _
      unfold Q centeredInd
      rw [FlagCompletion.pair_coe, FlagCompletion.pair_coe]
      simp [pairing, F, zeroFlag, Order.delta, lev, pairDim, thr, sum_neg_distrib]
    have hsq : dist (Q 1) (FlagCompletion.insertionSpace D).base ^ 2 =
        D.dim (PPExpr.top : PPExpr K J Unit) := by
      change dist (Q 1) (FlagCompletion.base D) ^ 2 = _
      unfold Q
      rw [FlagCompletion.dist_coe_base_sq, sqDist_zeroFlag_eq_expect]
      simp [F, zeroFlag, expect, mass, lev, thr, D.dim_zero_expr]
    have hd := lt_of_le_of_ne dist_nonneg (sq_pos_iff.mp (hsq.symm ▸ hpos)).symm
    by_contra! hneg
    have hp := (hcenter (Q 1)).trans_lt (mul_neg_of_neg_of_pos hneg hd)
    have hn := (hcenter (Q (-1))).trans (mul_nonpos_of_nonpos_of_nonneg hneg.le dist_nonneg)
    simp only [hopp, expect_neg_distrib, neg_nonpos] at hn
    exact hp.not_ge hn
  have hX : ∀ i g, dist (centeredInd H D c i g) (FlagCompletion.insertionSpace D).base ≤ 1 :=
    fun i g => by
      change dist _ (FlagCompletion.base D) ≤ 1
      rw [← abs_of_nonneg dist_nonneg, ← Real.sqrt_sq_eq_abs, centeredInd,
        FlagCompletion.dist_coe_base_sq, sqDist_zeroFlag_eq_expect]
      exact Real.sqrt_le_one.mpr (expect_indFlag_sq_le D c hD (H i) hc0 hc1)
  have h := InsertionSpace.expect_norm_insertionSum_sq_le (S := FlagCompletion.insertionSpace D)
    (X := centeredInd H D c) (G := Unit) hX hε fun Q => by simpa using hcenter Q
  simp only [dist_insertionSum_sq] at h
  simpa using h

end Flag

end Cslib.SubspaceExpr
