/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FuzzyMapping
public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Integer `L_p` Hyperball Metric and Additive-Share Threshold `FuzzyMapping`

Original formalization of an integer `L_p` hyperball metric and additive-share modular threshold
instantiation of `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping` motivated by van Baarsen and Pu
([vanBaarsenPu2024]), tracked under `#14000`, reusing the `L_1`/`L_∞` ball predicates from
`Cslib.Crypto.Protocols.StructureAwarePSI`:

1. **Exact integer `L_p` Minkowski metric (`distLpPow`, `ballLp`, `IsSeparatedLp`)**: links `L_p`
   balls to `StructureAwarePSI.ballL1` (`p = 1`) and `StructureAwarePSI.ballLinf` (`1 ≤ p`), proves
   Minkowski's triangle inequality (`distLp_minkowski`), and proves pairwise ball disjointness under
   strict `2 * δ`-separation (`disjoint_ballLp_of_separated`).
2. **Clear-mask-sum additive-share threshold `FuzzyMapping` over `ZMod M` (`vbp24LpFuzzyMapping`)**:
   an original non-receiver-private statistical instantiation (motivated by [vanBaarsenPu2024], not
   its receiver-private OT/VOLE protocol) that secret-shares coordinatewise `p`-th power distances
   `coordShare` modulo `M`, proving exact additive reconstruction
   (`senderDistShare_sub_receiverMaskSum`), exact thresholding under the no-wraparound guard
   `d * maxDiff ^ p < M` (`distLpPowMod_val_eq_distLpPow`, `senderDistShare_threshold_iff`),
   single-query share uniformity (`coordShare_uniform`, `senderDistShare_uniform`), sharpness of
   the no-wraparound guard (`lp_wraparound_false_match`), and `vbp24LpFuzzyMapping_consistent` /
   `vbp24LpFuzzyMapping_outOfBallUniform` on bounded boxes `Fin d → Fin B`.

## Scope and assumption boundary

* **Bounded integer box and no-wraparound guard:** `vbp24LpFuzzyMapping` encodes inputs on
  `Fin d → Fin B` over `ZMod M` and requires `d * (B - 1) ^ p < M` (plus `1 ≤ p` for consistency
  on `IsSeparatedBox` centers); `lp_wraparound_false_match` proves false matches occur whenever
  `δ ^ p < d * maxDiff ^ p = M`.
* **Non-receiver-private clear-mask-sum statistical model (#14000):** `vbp24LpFuzzyMapping` is an
  original clear-mask-sum statistical instantiation (not the receiver-private OT/VOLE protocol of
  [vanBaarsenPu2024]): `fmGen` sends both the full coordinate-share table and `receiverMaskSum s`
  in the clear inside `msg1` (and `fmEval` draws an exponential full-domain table
  `outKey : (Fin d → Fin B) → Y`), so under `1 ≤ p` and `d * (B - 1) ^ p < M` the receiver set `R`
  is uniquely recoverable from `msg1` (`ε_hide = 1`, zero receiver privacy). Single-query share
  uniformity (`coordShare_uniform`, `senderDistShare_uniform`), `IsConsistent 0`, and
  `IsOutOfBallUniform 0` hold unconditionally in the `PMF` model; replacing this clear-mask-sum
  model with a receiver-private OT/VOLE-compressed instantiation remains tracked under `#14000`.
* **Bibliographic note:** Metadata for [vanBaarsenPu2024] comes from Springer LNCS 14655 / IACR
  ePrint 2024/330; the full proceedings PDF was not directly inspected, so internal PDF theorem
  numbering is omitted.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyPSI.distLpPow`,
  `Cslib.Crypto.Protocols.FuzzyPSI.ballLp`,
  `Cslib.Crypto.Protocols.FuzzyPSI.IsSeparatedLp`: exact integer `L_p` power distance, hyperballs,
  and strict `2 * δ`-separation.
* `Cslib.Crypto.Protocols.FuzzyPSI.distLpPowMod`,
  `Cslib.Crypto.Protocols.FuzzyPSI.coordShare`,
  `Cslib.Crypto.Protocols.FuzzyPSI.receiverMaskSum`,
  `Cslib.Crypto.Protocols.FuzzyPSI.senderDistShare`: additive-share arithmetic over `ZMod M`.
* `Cslib.Crypto.Protocols.FuzzyPSI.toIntVec`,
  `Cslib.Crypto.Protocols.FuzzyPSI.boxBall`,
  `Cslib.Crypto.Protocols.FuzzyPSI.IsSeparatedBox`,
  `Cslib.Crypto.Protocols.FuzzyPSI.Vbp24Msg1`,
  `Cslib.Crypto.Protocols.FuzzyPSI.Vbp24Key`,
  `Cslib.Crypto.Protocols.FuzzyPSI.vbp24Eval`,
  `Cslib.Crypto.Protocols.FuzzyPSI.vbp24LpFuzzyMapping`: bounded-box `L_p` threshold
  `FuzzyMapping` construction.

## Main results

* `Cslib.Crypto.Protocols.FuzzyPSI.ballLp_eq_ballL1_of_p1`,
  `Cslib.Crypto.Protocols.FuzzyPSI.ballLp_subset_ballLinf`,
  `Cslib.Crypto.Protocols.FuzzyPSI.distLp_minkowski`,
  `Cslib.Crypto.Protocols.FuzzyPSI.disjoint_ballLp_of_separated`: `L_p` metric and disjointness
  bounds.
* `Cslib.Crypto.Protocols.FuzzyPSI.senderDistShare_threshold_iff`,
  `Cslib.Crypto.Protocols.FuzzyPSI.senderDistShare_uniform`,
  `Cslib.Crypto.Protocols.FuzzyPSI.lp_wraparound_false_match`: modular threshold soundness, share
  uniformity, and wraparound sharpness.
* `Cslib.Crypto.Protocols.FuzzyPSI.vbp24LpFuzzyMapping_consistent`,
  `Cslib.Crypto.Protocols.FuzzyPSI.vbp24LpFuzzyMapping_outOfBallUniform`: zero-error consistency
  and multi-query out-of-ball uniformity of `vbp24LpFuzzyMapping`.

## References

* A. van Baarsen and S. Pu, *Fuzzy Private Set Intersection with Large Hyperballs*, EUROCRYPT
  2024, LNCS 14655, pp. 340–369, Springer, 2024 / IACR ePrint 2024/330 [vanBaarsenPu2024].
-/

public section

noncomputable section

open scoped Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype)

namespace Cslib.Crypto.Protocols.FuzzyPSI

/-! ### Exact integer `L_p` Minkowski metric -/

section LpMetric

/-- Exact integer `p`-th power `L_p` Minkowski distance `∑ i, |x i - y i| ^ p` on
`Fin d → ℤ`. -/
@[expose] def distLpPow {d : ℕ} (p : ℕ) (x y : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs ^ p

/-- Closed integer `L_p` hyperball of radius `δ` centered at `c`:
`{x | distLpPow p x c ≤ δ ^ p}`. -/
@[expose] def ballLp {d : ℕ} (p δ : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {x | distLpPow p x c ≤ δ ^ p}

/-- Pairwise strict `2 * δ`-separation of `n` integer centers in the `L_p` metric. -/
@[expose] def IsSeparatedLp {d n : ℕ} (p δ : ℕ) (X : Fin n → Fin d → ℤ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (2 * δ) ^ p < distLpPow p (X i) (X j)

/-- Symmetry of `distLpPow`. -/
theorem distLpPow_comm {d : ℕ} (p : ℕ) (x y : Fin d → ℤ) :
    distLpPow p x y = distLpPow p y x :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [← Int.natAbs_neg, neg_sub]

/-- Zero self-distance for `1 ≤ p`. -/
theorem distLpPow_self {d p : ℕ} (hp : 1 ≤ p) (x : Fin d → ℤ) : distLpPow p x x = 0 := by
  simp [distLpPow, show p ≠ 0 by omega]

/-- For `1 ≤ p`, `distLpPow p x y = 0` if and only if `x = y`. -/
theorem distLpPow_eq_zero_iff {d p : ℕ} (hp : 1 ≤ p) (x y : Fin d → ℤ) :
    distLpPow p x y = 0 ↔ x = y := by
  have hp0 : p ≠ 0 := by omega
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp ((pow_eq_zero_iff hp0).mp hi))
  · rintro rfl
    exact distLpPow_self hp x

/-- For `p = 1`, the `L_p` hyperball coincides with `StructureAwarePSI.ballL1`. -/
theorem ballLp_eq_ballL1_of_p1 {d : ℕ} (δ : ℕ) (c : Fin d → ℤ) :
    ballLp 1 δ c = ↑(Cslib.Crypto.Protocols.StructureAwarePSI.ballL1 δ c) := by
  ext x
  simp [ballLp, Cslib.Crypto.Protocols.StructureAwarePSI.mem_ballL1_iff,
    distLpPow, Cslib.Crypto.Protocols.StructureAwarePSI.distL1]

/-- Every point in `ballLp p δ c` (`1 ≤ p`) has every coordinate within `δ` of `c`. -/
theorem coord_dist_le_of_distLpPow_le {d p δ : ℕ} (hp : 1 ≤ p) {x c : Fin d → ℤ}
    (h : distLpPow p x c ≤ δ ^ p) (i : Fin d) : (x i - c i).natAbs ≤ δ := by
  have hterm : (x i - c i).natAbs ^ p ≤ distLpPow p x c :=
    Finset.single_le_sum (f := fun j ↦ (x j - c j).natAbs ^ p)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.pow_le_pow_iff_left (by omega : p ≠ 0)).mp (hterm.trans h)

/-- For `1 ≤ p`, every `L_p` hyperball of radius `δ` lies in `StructureAwarePSI.ballLinf δ c`. -/
theorem ballLp_subset_ballLinf {d p δ : ℕ} (hp : 1 ≤ p) (c : Fin d → ℤ) :
    ballLp p δ c ⊆ ↑(Cslib.Crypto.Protocols.StructureAwarePSI.ballLinf δ c) := by
  intro x hx
  rw [Finset.mem_coe, Cslib.Crypto.Protocols.StructureAwarePSI.mem_ballLinf_iff,
    Cslib.Crypto.Protocols.StructureAwarePSI.distLinf_le_iff]
  exact coord_dist_le_of_distLpPow_le hp hx

/-- Minkowski triangle inequality for integer `L_p` distances (`1 ≤ p`). -/
theorem distLp_minkowski {d p : ℕ} (hp : 1 ≤ p) (x y z : Fin d → ℤ) :
    (distLpPow p x z : ℝ) ^ (1 / (p : ℝ)) ≤
      (distLpPow p x y : ℝ) ^ (1 / (p : ℝ)) + (distLpPow p y z : ℝ) ^ (1 / (p : ℝ)) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hconv : ∀ (u v : Fin d → ℤ),
      (∑ i : Fin d, (((u i - v i).natAbs : ℝ) ^ (p : ℝ))) = (distLpPow p u v : ℝ) :=
    fun u v ↦ by
      rw [distLpPow, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Real.rpow_natCast]
  have hsum_le : (distLpPow p x z : ℝ) ≤
      ∑ i : Fin d, (((x i - y i).natAbs : ℝ) + ((y i - z i).natAbs : ℝ)) ^ (p : ℝ) := by
    rw [← hconv x z]
    refine Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
    have htri : (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
      rw [← sub_add_sub_cancel (x i) (y i) (z i)]
      exact Int.natAbs_add_le _ _
    exact_mod_cast htri
  have hmink := Real.Lp_add_le_of_nonneg (Finset.univ : Finset (Fin d)) hpR
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
    (f := fun i ↦ ((x i - y i).natAbs : ℝ)) (g := fun i ↦ ((y i - z i).natAbs : ℝ))
  simpa only [hconv] using
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_le (by positivity)).trans hmink

/-- Pairwise disjointness of `L_p` hyperballs of radius `δ` around strictly `(2 * δ)`-separated
centers (`1 ≤ p`), proved via Minkowski's inequality. -/
theorem disjoint_ballLp_of_separated {d n p δ : ℕ} (hp : 1 ≤ p) (X : Fin n → Fin d → ℤ)
    (hsep : IsSeparatedLp p δ X) :
    Pairwise fun i j ↦ Disjoint (ballLp p δ (X i)) (ballLp p δ (X j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ u v : Fin d → ℤ, distLpPow p u v ≤ δ ^ p →
      (distLpPow p u v : ℝ) ^ (1 / (p : ℝ)) ≤ (δ : ℝ) := fun u v huv ↦ by
    have h1 : (distLpPow p u v : ℝ) ≤ (δ : ℝ) ^ (p : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast huv
    calc (distLpPow p u v : ℝ) ^ (1 / (p : ℝ))
        ≤ ((δ : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = (δ : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h1 := hbound (X i) x (by
    rw [distLpPow_comm]
    exact hxi)
  have h2 := hbound x (X j) hxj
  have htri : (distLpPow p (X i) (X j) : ℝ) ^ (1 / (p : ℝ)) ≤ ((2 * δ : ℕ) : ℝ) := by
    have hm := distLp_minkowski hp (X i) x (X j)
    cast_linarith [hm, h1, h2]
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) htri p
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← Nat.cast_pow] at hpow
  exact (not_le_of_gt (hsep i j hij)) (Nat.cast_le.mp hpow)

/-- Upper bound on `distLpPow` when every coordinate difference is bounded by `maxDiff`. -/
theorem distLpPow_le_of_coord_bound {d p maxDiff : ℕ} {x y : Fin d → ℤ}
    (h : ∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) : distLpPow p x y ≤ d * maxDiff ^ p :=
  (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (h i) p).trans_eq (by simp)

end LpMetric

/-! ### General-`L_p` additive-share threshold instantiation -/

section AdditiveShareLp

/-- Modular `L_p` power distance `∑ i, |x_i - y_i| ^ p` in `ZMod M`. -/
@[expose] def distLpPowMod {d : ℕ} (M p : ℕ) (x y : Fin d → ℤ) : ZMod M :=
  ∑ i : Fin d, (((x i - y i).natAbs ^ p : ℕ) : ZMod M)

/-- Coordinatewise additive secret share of `|x_i - R_{j,i}| ^ p` over `ZMod M`. -/
def coordShare {d nR : ℕ} (M p : ℕ) (R : Fin nR → Fin d → ℤ)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (i : Fin d) (x : Fin d → ℤ) : ZMod M :=
  (((x i - R j i).natAbs ^ p : ℕ) : ZMod M) + s j i

/-- Receiver's aggregated additive mask `∑ i, s j i` in `ZMod M` for center `j`. -/
def receiverMaskSum {d nR M : ℕ} (s : Fin nR → Fin d → ZMod M) (j : Fin nR) :
    ZMod M :=
  ∑ i, s j i

/-- Sender's aggregated distance share `∑ i, coordShare M p R s j i x` in `ZMod M`. -/
def senderDistShare {d nR : ℕ} (M p : ℕ) (R : Fin nR → Fin d → ℤ)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → ℤ) : ZMod M :=
  ∑ i : Fin d, coordShare M p R s j i x

/-- Exact additive reconstruction of `distLpPowMod M p x (R j)`. -/
theorem senderDistShare_sub_receiverMaskSum {d nR : ℕ} (M p : ℕ)
    (R : Fin nR → Fin d → ℤ) (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → ℤ) :
    senderDistShare M p R s j x - receiverMaskSum s j = distLpPowMod M p x (R j) := by
  simp [senderDistShare, coordShare, receiverMaskSum, distLpPowMod, Finset.sum_add_distrib]

/-- No-wraparound exactness: under `d * maxDiff ^ p < M`, `(distLpPowMod M p x y).val` equals
the exact integer distance `distLpPow p x y`. -/
theorem distLpPowMod_val_eq_distLpPow {d M p maxDiff : ℕ} (hM : d * maxDiff ^ p < M)
    {x y : Fin d → ℤ} (hbound : ∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) :
    (distLpPowMod M p x y).val = distLpPow p x y := by
  have : NeZero M := ⟨by omega⟩
  rw [show distLpPowMod M p x y = ((distLpPow p x y : ℕ) : ZMod M) by
    simp [distLpPowMod, distLpPow]]
  exact ZMod.val_natCast_of_lt ((distLpPow_le_of_coord_bound hbound).trans_lt hM)

/-- Under `d * maxDiff ^ p < M`, the modular threshold check on reconstructed additive shares
holds if and only if `x ∈ ballLp p δ (R j)`. -/
theorem senderDistShare_threshold_iff {d nR M p δ maxDiff : ℕ} (hM : d * maxDiff ^ p < M)
    (R : Fin nR → Fin d → ℤ) (s : Fin nR → Fin d → ZMod M) (j : Fin nR) {x : Fin d → ℤ}
    (hbound : ∀ i : Fin d, (x i - R j i).natAbs ≤ maxDiff) :
    (senderDistShare M p R s j x - receiverMaskSum s j).val ≤ δ ^ p ↔
      x ∈ ballLp p δ (R j) := by
  rw [senderDistShare_sub_receiverMaskSum, distLpPowMod_val_eq_distLpPow hM hbound]
  rfl

/-- Exact single-query uniformity of coordinatewise additive shares over `ZMod M`. -/
theorem coordShare_uniform {d nR M : ℕ} [NeZero M] (p : ℕ)
    (R : Fin nR → Fin d → ℤ) (x : Fin d → ℤ) :
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map
      (fun s j i ↦ coordShare M p R s j i x) =
      uniformOfFintype (Fin nR → Fin d → ZMod M) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.addLeft fun j i ↦ (((x i - R j i).natAbs ^ p : ℕ) : ZMod M))

/-- Exact single-query uniformity of aggregated sender distance shares (for `1 ≤ d`). -/
theorem senderDistShare_uniform {d nR M : ℕ} [NeZero M] (hd : 1 ≤ d) (p : ℕ)
    (R : Fin nR → Fin d → ℤ) (x : Fin d → ℤ) :
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map
      (fun s j ↦ senderDistShare M p R s j x) =
      uniformOfFintype (Fin nR → ZMod M) := by
  rw [show (fun s : Fin nR → Fin d → ZMod M ↦ fun j ↦ senderDistShare M p R s j x) =
      (fun c j ↦ ∑ i : Fin d, c j i) ∘ (fun s j i ↦ coordShare M p R s j i x) from rfl,
    ← PMF.map_comp, coordShare_uniform]
  let f : (Fin nR → Fin d → ZMod M) →+ (Fin nR → ZMod M) :=
    { toFun := fun c j ↦ ∑ i : Fin d, c j i
      map_zero' := funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ funext fun _ ↦ Finset.sum_add_distrib }
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom f fun y ↦
    ⟨fun j ↦ Pi.single ⟨0, hd⟩ (y j), funext fun j ↦ by simp [f]⟩

/-- Sharpness counterexample for the no-wraparound guard `d * maxDiff ^ p < M`:
whenever `δ ^ p < d * maxDiff ^ p` and `M = d * maxDiff ^ p`, there exist `x, y : Fin d → ℤ`
with coordinate differences `≤ maxDiff` outside `ballLp p δ y` whose modular distance wraps
around modulo `M` to `0 ≤ δ ^ p`, causing a false match for every additive mask `s`. -/
theorem lp_wraparound_false_match {d p maxDiff δ : ℕ} (h : δ ^ p < d * maxDiff ^ p) :
    ∃ (x y : Fin d → ℤ),
      (∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) ∧
      x ∉ ballLp p δ y ∧
      (distLpPowMod (d * maxDiff ^ p) p x y).val ≤ δ ^ p ∧
      (∀ s : Fin 1 → Fin d → ZMod (d * maxDiff ^ p),
        (senderDistShare (d * maxDiff ^ p) p (fun _ ↦ y) s 0 x -
          receiverMaskSum s 0).val ≤ δ ^ p) := by
  have hmod : distLpPowMod (d * maxDiff ^ p) p
      (fun _ : Fin d ↦ (maxDiff : ℤ)) (fun _ ↦ 0) = 0 := by
    rw [show distLpPowMod (d * maxDiff ^ p) p (fun _ : Fin d ↦ (maxDiff : ℤ)) (fun _ ↦ 0) =
        ((d * maxDiff ^ p : ℕ) : ZMod (d * maxDiff ^ p)) by
      simp only [distLpPowMod, sub_zero, Int.natAbs_natCast, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul], ZMod.natCast_self]
  refine ⟨fun _ ↦ (maxDiff : ℤ), fun _ ↦ 0, fun _ ↦ by simp, ?_, by simp [hmod], fun s ↦ by
    rw [senderDistShare_sub_receiverMaskSum, hmod]
    simp⟩
  intro hmem
  have hle : d * maxDiff ^ p ≤ δ ^ p := by simpa [ballLp, distLpPow] using hmem
  omega

/-- Embed a bounded-box integer vector `Fin d → Fin B` into `Fin d → ℤ`. -/
@[expose] def toIntVec {d B : ℕ} (x : Fin d → Fin B) : Fin d → ℤ :=
  fun i ↦ (x i : ℤ)

/-- Every pair of bounded-box vectors in `Fin d → Fin B` has coordinatewise distance `≤ B - 1`. -/
theorem toIntVec_coord_diff_le {d B : ℕ} (x y : Fin d → Fin B) (i : Fin d) :
    (toIntVec x i - toIntVec y i).natAbs ≤ B - 1 := by
  have hx := (x i).isLt
  have hy := (y i).isLt
  dsimp [toIntVec]
  omega

/-- Closed `L_p` ball of radius `δ` on the bounded integer box `Fin d → Fin B`. -/
@[expose] def boxBall {d B : ℕ} (p δ : ℕ) (c : Fin d → Fin B) : Set (Fin d → Fin B) :=
  {x | toIntVec x ∈ ballLp p δ (toIntVec c)}

/-- Pairwise strict `(2 * δ)`-separation of `nR` centers in `Fin d → Fin B`. -/
@[expose] def IsSeparatedBox {d B nR : ℕ} (p δ : ℕ) (R : Fin nR → Fin d → Fin B) : Prop :=
  IsSeparatedLp p δ (toIntVec ∘ R)

/-- First message of `vbp24LpFuzzyMapping`: coordinatewise additive-share tables and per-center
mask sums sent in the clear. -/
@[ext] structure Vbp24Msg1 (nR d B M : ℕ) where
  /-- Coordinatewise additive-share table over `Fin B`. -/
  shares : Fin nR → Fin d → Fin B → ZMod M
  /-- Per-center aggregated receiver mask sum `receiverMaskSum s`. -/
  maskSum : Fin nR → ZMod M

instance instFintypeVbp24Msg1 {nR d B M : ℕ} [NeZero M] : Fintype (Vbp24Msg1 nR d B M) :=
  Fintype.ofEquiv ((Fin nR → Fin d → Fin B → ZMod M) × (Fin nR → ZMod M))
    { toFun := fun (shares, maskSum) ↦ ⟨shares, maskSum⟩
      invFun := fun m ↦ (m.shares, m.maskSum)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Sender evaluation key of `vbp24LpFuzzyMapping`: first message, per-center tags, and
full-domain fallback output table. -/
@[ext] structure Vbp24Key (nR d B M : ℕ) (Y : Type*) where
  /-- Received first message containing share tables and mask sums. -/
  msg1 : Vbp24Msg1 nR d B M
  /-- Per-center matching tags returned inside each center's ball. -/
  tag : Fin nR → Y
  /-- Independent uniform fallback outputs for out-of-ball queries. -/
  outKey : (Fin d → Fin B) → Y

instance instFintypeVbp24Key {nR d B M : ℕ} {Y : Type*} [Fintype Y] [NeZero M] :
    Fintype (Vbp24Key nR d B M Y) :=
  Fintype.ofEquiv (Vbp24Msg1 nR d B M × (Fin nR → Y) × ((Fin d → Fin B) → Y))
    { toFun := fun (msg1, tag, outKey) ↦ ⟨msg1, tag, outKey⟩
      invFun := fun k ↦ (k.msg1, k.tag, k.outKey)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Threshold evaluator for `vbp24LpFuzzyMapping`: returns `tag j` for the first matching
center `j` (if any) and `outKey x` otherwise. -/
def vbp24Eval {nR d B M δ : ℕ} {Y : Type*}
    (m1 : Vbp24Msg1 nR d B M) (tag : Fin nR → Y) (outKey : (Fin d → Fin B) → Y)
    (p : ℕ) (x : Fin d → Fin B) : Y :=
  let pred : Fin nR → Prop := fun j ↦ ((∑ i : Fin d, m1.shares j i (x i)) - m1.maskSum j).val ≤
    δ ^ p
  if h : ∃ j : Fin nR, pred j then tag (Fin.find pred h) else outKey x

/-- Original non-receiver-private clear-mask-sum statistical `FuzzyMapping` instantiation over
`ZMod M` with threshold check `≤ δ ^ p`, motivated by [vanBaarsenPu2024] (not its receiver-private
OT/VOLE protocol; tracked under `#14000`). Because `fmGen` places both the full coordinate-share
table and `receiverMaskSum s` in `msg1` (and `fmEval` draws an exponential `outKey` table), `R` is
uniquely recoverable from `msg1` under `1 ≤ p` and `d * (B - 1) ^ p < M` (`ε_hide = 1`). -/
def vbp24LpFuzzyMapping (nR d B M p δ : ℕ) (Y : Type*)
    [Fintype Y] [Nonempty Y] [NeZero M] :
    FuzzyMapping nR (Fin d → Fin B) Y (Vbp24Msg1 nR d B M) (Fin nR → Y)
      (Fin nR → Fin d → ZMod M) (Vbp24Key nR d B M Y) where
  fmGen R :=
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map fun s ↦
      (s, ⟨fun j i t ↦ (((t : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i, receiverMaskSum s⟩)
  fmEval m1 :=
    (uniformOfFintype ((Fin nR → Y) × ((Fin d → Fin B) → Y))).map fun (tag, outKey) ↦
      (⟨m1, tag, outKey⟩, tag)
  fmSenderMap k x := vbp24Eval (δ := δ) k.msg1 k.tag k.outKey p x
  fmReceiverDerive _ m2 j := m2 j

private theorem vbp24_threshold_check_iff {nR d B M p δ : ℕ}
    (hM : d * (B - 1) ^ p < M) (R : Fin nR → Fin d → Fin B)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → Fin B) :
    ((∑ i : Fin d, ((((x i : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i : ZMod M)) -
      receiverMaskSum s j).val ≤ δ ^ p ↔ x ∈ boxBall p δ (R j) :=
  senderDistShare_threshold_iff hM (fun k ↦ toIntVec (R k)) s j
    (toIntVec_coord_diff_le x (R j))

/-- Exact consistency (`ε_corr = 0`) of `vbp24LpFuzzyMapping` for `(2 * δ)`-separated centers
under the no-wraparound guard `d * (B - 1) ^ p < M`. -/
theorem vbp24LpFuzzyMapping_consistent {nR d B M p δ : ℕ} {Y : Type*}
    [Fintype Y] [Nonempty Y] [NeZero M] (hp : 1 ≤ p) (hM : d * (B - 1) ^ p < M) :
    (vbp24LpFuzzyMapping nR d B M p δ Y).IsConsistent
      (boxBall p δ) (IsSeparatedBox p δ) 0 := by
  intro R hR j x hx
  have hdisj := disjoint_ballLp_of_separated hp (toIntVec ∘ R) hR
  have hzero : ((vbp24LpFuzzyMapping nR d B M p δ Y).exec R).toOuterMeasure
      {t | (vbp24LpFuzzyMapping nR d B M p δ Y).fmSenderMap t.key x ≠
          (vbp24LpFuzzyMapping nR d B M p δ Y).fmReceiverDerive t.st t.msg2 j} = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun t ht ↦ ?_
    simp only [FuzzyMapping.exec, vbp24LpFuzzyMapping] at ht
    supp_cases ht
    simp only [Set.mem_ofPred_eq, not_not, vbp24LpFuzzyMapping, vbp24Eval]
    split_ifs with h
    · exact congrArg _ (by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne)
          ((vbp24_threshold_check_iff hM R _ _ x).mp (Fin.find_spec h)) hx)
    · exact absurd ⟨j, (vbp24_threshold_check_iff hM R _ j x).mpr hx⟩ h
  simp [hzero]

/-- Exact multi-query out-of-ball uniformity (`ε_out = 0`) of `vbp24LpFuzzyMapping` for any
validity predicate `ValidR` (including arbitrary unseparated or overlapping sets) under the
no-wraparound guard `d * (B - 1) ^ p < M`. -/
theorem vbp24LpFuzzyMapping_outOfBallUniform {nR d B M p δ : ℕ} {Y : Type*}
    [Fintype Y] [Nonempty Y] [NeZero M] {ValidR : (Fin nR → Fin d → Fin B) → Prop}
    (hM : d * (B - 1) ^ p < M) :
    (vbp24LpFuzzyMapping nR d B M p δ Y).IsOutOfBallUniform (boxBall p δ) ValidR 0 := by
  intro R _ x hx q qs hqs
  have heq : (vbp24LpFuzzyMapping nR d B M p δ Y).outOfBallReal R qs x =
      (vbp24LpFuzzyMapping nR d B M p δ Y).outOfBallIdeal R qs := by
    simp only [FuzzyMapping.outOfBallReal, FuzzyMapping.outOfBallIdeal, FuzzyMapping.exec,
      vbp24LpFuzzyMapping, pmf_norm]
    refine congrArg (uniformOfFintype (Fin nR → Fin d → ZMod M)).bind (funext fun s ↦ ?_)
    let m1 : Vbp24Msg1 nR d B M :=
      ⟨fun j i t ↦ (((t : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i, receiverMaskSum s⟩
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp_rw [pmf_norm]
    refine congrArg (uniformOfFintype (Fin nR → Y)).bind (funext fun tag ↦ ?_)
    have hres : ∀ (outKey : (Fin d → Fin B) → Y) (u : Y),
        (⟨s, m1, tag, (fun i ↦ vbp24Eval (δ := δ) m1 tag (Function.update outKey x u) p (qs i)),
          vbp24Eval (δ := δ) m1 tag (Function.update outKey x u) p x⟩ :
            OutOfBallSample Y (Vbp24Msg1 nR d B M) (Fin nR → Y) (Fin nR → Fin d → ZMod M) q) =
        ⟨s, m1, tag, (fun i ↦ vbp24Eval (δ := δ) m1 tag outKey p (qs i)), u⟩ :=
      fun outKey u ↦ by
        refine OutOfBallSample.ext rfl rfl rfl (funext fun i ↦ ?_) ?_
        · dsimp only [vbp24Eval]
          split_ifs
          · rfl
          · update_simp [hqs i]
        · have hnot : ¬ ∃ j : Fin nR,
              ((∑ i : Fin d, m1.shares j i (x i)) - m1.maskSum j).val ≤ δ ^ p := by
            rintro ⟨j, hj⟩
            exact hx j ((vbp24_threshold_check_iff hM R s j x).mp hj)
          simp only [vbp24Eval, hnot, ↓reduceDIte]
          update_simp
    have hadapt := Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (fun (_ : (Fin d → Fin B) → Y) ↦ x) (fun _ _ ↦ rfl)
      (fun outKey ↦ PMF.pure (⟨s, m1, tag,
        (fun i ↦ vbp24Eval (δ := δ) m1 tag outKey p (qs i)),
        vbp24Eval (δ := δ) m1 tag outKey p x⟩ :
          OutOfBallSample Y (Vbp24Msg1 nR d B M) (Fin nR → Y) (Fin nR → Fin d → ZMod M) q))
    rw [← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    rw [← hadapt]
    simp_rw [hres, ← PMF.bind_pure_comp, Function.comp_def]
    dsimp only [m1]
  rw [heq, dist_self]

/-! ### Concrete non-vacuity and wraparound witnesses -/

/-- Concrete `p = 2, d = 2, δ = 2, B = 6, M = 101, Y = ZMod 17` non-vacuity witness for the
clear-mask-sum `vbp24LpFuzzyMapping` instantiation (correctness, sender privacy, unseparated
out-of-ball uniformity, and `M = 72` wraparound sharpness; receiver privacy is not claimed for
this clear-mask-sum model). -/
private example :
    let R : Fin 2 → Fin 2 → Fin 6 := ![ ![(0 : Fin 6), 0], ![(5 : Fin 6), 0] ]
    let S : Fin 2 → Fin 2 → Fin 6 := ![ ![(1 : Fin 6), 1], ![(2 : Fin 6), 2] ]
    let fm := vbp24LpFuzzyMapping 2 2 6 101 2 2 (ZMod 17)
    let inter := fuzzyInter (boxBall 2 2) R S
    let matchIdx : Fin 2 → Fin 2 := fun _ ↦ 0
    Pairwise (fun i j ↦ Disjoint (ballLp 2 2 (toIntVec (R i))) (ballLp 2 2 (toIntVec (R j)))) ∧
    distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) = 2 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 0)) = 8 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 1)) = 13 ∧
    inter = {0} ∧
    ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 ∧
    dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
      (4 : ℝ) / 17 ∧
    ((4 : ℝ) / 17 < 1) ∧
    fm.IsOutOfBallUniform (boxBall 2 2) (fun _ ↦ True) 0 ∧
    (∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2) := by
  intro R S fm inter matchIdx
  have hM : 2 * (6 - 1) ^ 2 < 101 := by norm_num
  have hcorr := vbp24LpFuzzyMapping_consistent (nR := 2) (δ := 2) (Y := ZMod 17) (by omega) hM
  have hout := vbp24LpFuzzyMapping_outOfBallUniform (nR := 2) (δ := 2) (Y := ZMod 17)
    (ValidR := IsSeparatedBox 2 2) hM
  have houtAny := vbp24LpFuzzyMapping_outOfBallUniform (nR := 2) (δ := 2) (Y := ZMod 17)
    (ValidR := fun _ ↦ True) hM
  have hsep : IsSeparatedBox 2 2 R := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hinter : inter = {0} := by
    ext i
    fin_cases i <;>
      simp only [inter, fuzzyInter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, show distLpPow 2 _ _ ≤ 4 by decide⟩⟩
    · refine ⟨?_, fun h ↦ absurd h (by decide)⟩
      rintro ⟨j, hj⟩
      fin_cases j
      · exact absurd hj (show ¬ distLpPow 2 _ _ ≤ 4 by decide)
      · exact absurd hj (show ¬ distLpPow 2 _ _ ≤ 4 by decide)
  have hpsi_corr :
      ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 := by
    refine (fuzzyPSI_of_fuzzyMapping_correct fm (boxBall 2 2) (IsSeparatedBox 2 2)
      (le_refl 0) (le_refl 0) hcorr hout hsep S).trans_eq ?_
    rw [ZMod.card]
    norm_num
  have hS_inj : Function.Injective S := by decide
  have hmatch : ∀ i, i ∈ inter → S i ∈ boxBall 2 2 (R (matchIdx i)) := by
    intro i hi
    rw [hinter, Finset.mem_singleton] at hi
    subst hi
    exact show distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) ≤ 2 ^ 2 by decide
  have hpsi_sim :
      dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
        (4 : ℝ) / 17 := by
    refine (fuzzyPSI_of_fuzzyMapping_sender_private_of_matchIdx fm (boxBall 2 2)
      (IsSeparatedBox 2 2) (le_refl 0) (le_refl 0) hcorr hout hsep hS_inj matchIdx hmatch).trans_eq
      ?_
    rw [ZMod.card]
    norm_num
  have hwrap : ∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2 := by
    rcases lp_wraparound_false_match (d := 2) (p := 2) (maxDiff := 6) (δ := 2) (by norm_num) with
      ⟨x, y, hb, hnot, hmod, _⟩
    exact ⟨x, y, hb, hnot, hmod⟩
  exact ⟨disjoint_ballLp_of_separated (by omega : 1 ≤ 2) (fun j ↦ toIntVec (R j)) hsep,
    by decide, by decide, by decide, hinter, hpsi_corr, hpsi_sim, by norm_num, houtAny, hwrap⟩

end AdditiveShareLp

end Cslib.Crypto.Protocols.FuzzyPSI
