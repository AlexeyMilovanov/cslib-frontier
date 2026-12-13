/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.UniformNat

/-!
# Supported residues of bounded samplers

The positive-modulus support bound for `sampleModNat` lets callers recover a canonical residue
from a supported sampled natural. It is kept separate from the sampler's definition and exact law.

## Main results

* `Cslib.ProbComp.lt_of_mem_support_sampleModNat`: every sampled residue is below a positive
  modulus.
* `Cslib.ProbComp.uniformFin_hit_factor`: marginal-vs-hit identity for a uniform coordinate
  in `Fin M`.
-/

public section

namespace Cslib.ProbComp

open Probability

/-- Every supported residue is strictly below a positive modulus. -/
theorem lt_of_mem_support_sampleModNat {width modulus value : ℕ} (hmodulus : 0 < modulus)
    (hvalue : value ∈ (ProbComp.eval (sampleModNat width modulus)).support) :
    value < modulus := by
  rw [eval_sampleModNat, PMF.mem_support_map_iff] at hvalue
  obtain ⟨i, _, rfl⟩ := hvalue
  exact Nat.mod_lt _ hmodulus

/-- Marginal success probability of `(b, idx)` equals `M` times the probability of `b = true`
together with a uniform hit `idx = j` for `j ← Fin M`, whenever `idx < M` on the support. -/
theorem uniformFin_hit_factor {M : ℕ} [NeZero M] (p : PMF (Bool × ℕ))
    (hp : ∀ b idx, (b, idx) ∈ p.support → idx < M) :
    (p.map Prod.fst) true =
      (M : ENNReal) *
        ((PMF.uniformOfFintype (Fin M)).bind fun j : Fin M =>
          p.map fun x => x.1 && decide (x.2 = j.val)) true := by
  have hM0 : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMtop : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
  rw [PMF.bind_apply, PMF.map_apply]
  simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_apply]
  rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.mul_inv_cancel hM0 hMtop, one_mul, tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]
  by_cases hx : x ∈ p.support
  · have hx_lt : x.2 < M := hp x.1 x.2 hx
    rw [Finset.sum_eq_single ⟨x.2, hx_lt⟩]
    · cases x.1 <;> simp
    · intro j _ hj
      have hne : x.2 ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · simp only [PMF.mem_support_iff, ne_eq, not_not] at hx
    simp [hx]

end Cslib.ProbComp
