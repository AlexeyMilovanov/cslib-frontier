/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.BitString.ToeplitzHash
import CslibFrontier.Probability.MinEntropy.LeftoverHash
import CslibFrontier.Probability.PairwiseIndependentHash.Universal

/-! Leftover hashing in bits, with concrete parameters.

A source with min-entropy at least `k`, hashed by an independent public two-universal family into
a set of size `2 ^ m`, is within statistical distance `Real.sqrt (2 ^ (m - k)) / 2` of the seed
paired with an independent uniform value. With `k = 128` and `m = 64` this is `2⁻³³`, for the
affine Toeplitz family over `ZMod 2` and for the linear Toeplitz family of bit strings
(`Cslib.BitString.toeplitzMul`). The bits form is
`Cslib.Probability.IsTwoUniversal.leftover_hash_two_pow`.

For comparison of numerical bounds, with `k` bits of min-entropy and `m = k - 2 e` output bits
(positive integer `e`) the bound is `2 ^ (-(e + 1))`, matching
[Håstad, Impagliazzo, Levin, Luby][HILL1999], Section 4.5, Lemma 4.8 (pp. 1378–1379), which uses
the same half-`L¹` convention with swapped coordinates, a public uniform bit seed, an efficient
pairwise-independent family (Def. 4.6, p. 1377), and collision (Rényi) entropy (Def. 2.4, p. 1369).
Collision entropy does not imply the min-entropy hypothesis of `leftover_hash_two_pow` (which uses
a two-universal family under the supplied seed distribution); `IsTwoUniversal.leftover_hash` has
the collision-probability scope. That paper does not use the name "leftover hash lemma". -/

namespace CslibFrontierTests.Probability.LeftoverHash

open Cslib Cslib.Probability Cslib.Probability.PMF

/-- Toeplitz hashing of a source with 128 bits of min-entropy to 64 bits is within `2⁻³³` of
uniform, with the seed public — both for the affine Toeplitz family over `ZMod 2` and for the
linear Toeplitz family of bit strings (`Cslib.BitString.toeplitzMul`, `(63 + n)`-bit seed, no
offset). -/
example {n : ℕ} :
    (∀ (source : PMF (Fin n → ZMod 2)), (128 : ℝ) ≤ minEntropy source →
      dist (seededHash (PMF.uniformOfFintype ((Fin (64 + n - 1) → ZMod 2) × (Fin 64 → ZMod 2)))
          source toeplitzHash)
        ((PMF.uniformOfFintype ((Fin (64 + n - 1) → ZMod 2) × (Fin 64 → ZMod 2))).bind
          fun s => (PMF.uniformOfFintype (Fin 64 → ZMod 2)).map (s, ·)) ≤ 1 / 2 ^ 33) ∧
    (∀ (source : PMF (BitString n)), (128 : ℝ) ≤ minEntropy source →
      dist (seededHash (PMF.uniformOfFintype (BitString (64 + n - 1))) source
          (BitString.toeplitzMul (L := 64) (M := n)))
        ((PMF.uniformOfFintype (BitString (64 + n - 1))).bind fun s =>
          (PMF.uniformOfFintype (BitString 64)).map (s, ·)) ≤ 1 / 2 ^ 33) := by
  have hsqrt : Real.sqrt (2 ^ (((64 : ℕ) : ℝ) - 128)) / 2 = 1 / 2 ^ 33 := by
    rw [show ((64 : ℕ) : ℝ) - 128 = ((-32 : ℤ) : ℝ) * 2 by norm_num, Real.rpow_mul zero_le_two,
      Real.rpow_intCast, Real.rpow_two, Real.sqrt_sq (by positivity)]
    norm_num
  exact ⟨fun source hk =>
      ((isPairwiseIndependentHash_toeplitzHash (F := ZMod 2)).isTwoUniversal.leftover_hash_two_pow
        (m := 64) (by simp [ZMod.card]) hk).trans_eq hsqrt,
    fun source hk =>
      ((BitString.isTwoUniversal_toeplitzMul 64 n).leftover_hash_two_pow (by simp) hk).trans_eq
        hsqrt⟩

-- The entropy hypothesis is satisfiable: the uniform 128-bit source has min-entropy 128.
example : (128 : ℝ) ≤ minEntropy (PMF.uniformOfFintype (BitString 128)) := by
  rw [minEntropy_uniformOfFintype, BitString.logb_card]
  norm_num

end CslibFrontierTests.Probability.LeftoverHash
