/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.BorderCover
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Analysis.MeanInequalities

/-!
# Simultaneous rectangular matrix products

We use the spectral argument of Strassen [Strassen1988] as presented in [AlmanLi2026],
Appendix A, proof of Theorem 43. Evaluate all summands at one point attaining the maximum
perimeter and at its two cyclic rotations. In the geometric mean each dimension gets the
same exponent. Additivity lets us charge the sum of these means to a single rank bound.

This form of Schönhage's asymptotic sum inequality [Schonhage1981] uses polynomial
degeneration over the given field (`BorderCoveredBy` with one source). The coefficient
estimate of [AnthropicVPVNP2026], Lemma N.3, bounds each spectral value directly.
The restriction semiring handles block sums of unequal shapes, and the result applies to
any finite power of the whole sum. We use three cyclic permutations in place of all six.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open PartyTensor

private theorem cyclic_mean {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (a b c : ℝ) :
    (x * y * z) ^ ((a + b + c) / 3) ≤
      (1 / 3) * (x ^ a * y ^ b * z ^ c) + (1 / 3) * (x ^ b * y ^ c * z ^ a) +
      (1 / 3) * (x ^ c * y ^ a * z ^ b) := by
  refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean3_weighted
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (by positivity) (by norm_num))
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), div_eq_mul_one_div,
    Real.rpow_mul (by positivity)]
  congr 1
  simp only [Real.mul_rpow (mul_pos hx hy).le hz.le, Real.mul_rpow hx.le hy.le,
    Real.rpow_add hx, Real.rpow_add hy, Real.rpow_add hz]
  ring

/-- If the `n`-th power of a block sum of matrix products is a restriction of a tensor
obtained by polynomial degeneration of a unit tensor of size `m`, the sum of volumes raised
individually to `omega K / 3`, raised in turn to `n`, is at most `m`. The degeneration has
arbitrary order `D` and all local maps have coefficients in `K[ε]`. -/
theorem sum_volume_rpow_pow_le_of_borderCoveredBy (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (p q r : ι → ℕ) {n m D : ℕ} {T : PartyTensor K (Fin 3)}
    (h : (∑ i, toAntisymmetrization (· ≤ ·) (matrixWires K (p i) (q i) (r i))) ^ n ≤
      toAntisymmetrization (· ≤ ·) T)
    (hb : T.BorderCoveredBy D (fun _ : Unit => unit K (Fin 3) m)) :
    (∑ i, ((p i : ℝ) * q i * r i) ^ (omega K / 3)) ^ n ≤ m := by
  obtain ⟨F, hF⟩ := (isGreatest_perimeter K).1
  let t (i : ι) := matrixWires K (p i) (q i) (r i)
  let G := F.toSpectralPoint
  let s : Fin 3 → Fin 3 := ![1, 2, 0]
  let u : Fin 3 → Fin 3 := ![2, 0, 1]
  have hs : Function.Surjective s := fun i => ⟨u i, by fin_cases i <;> rfl⟩
  have hu : Function.Surjective u := fun i => ⟨s i, by fin_cases i <;> rfl⟩
  let volume (i : ι) := ((p i : ℝ) * q i * r i) ^ (omega K / 3)
  by_contra! hlt
  have small (P : SpectralPoint K (Fin 3)) (hP : P.IsAdditive) :
      ∑ i, P (t i) < ∑ i, volume i := by
    let A := AdditiveSpectralPoint.ofIsAdditive P hP
    have hA := A.monotone' h
    rw [map_pow, map_sum] at hA
    have hT : (A T : ℝ) ≤ m := by
      have hm : A.toSpectralPoint (unit K (Fin 3) m) ≤ m := by simp [A.map_unit]
      simpa using A.toSpectralPoint.apply_le_of_borderCoveredBy id T
        (fun i hi => (hi ⟨i, rfl⟩).elim) hb (fun _ => hm)
    apply lt_of_pow_lt_pow_left₀ n (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
    apply lt_of_le_of_lt _ (hT.trans_lt hlt)
    change (∑ i, (A (t i) : ℝ)) ^ n ≤ _
    exact_mod_cast hA
  have avg (i : ι) : volume i ≤
      (1 / 3) * G (t i) + (1 / 3) * G.pull s (t i) + (1 / 3) * G.pull u (t i) := by
    by_cases hd : 0 < p i ∧ 0 < q i ∧ 0 < r i
    · obtain ⟨hp, hq, hr⟩ := hd
      unfold t volume
      rw [← hF, G.apply_matrixWires hp hq hr, (G.pull s).apply_matrixWires hp hq hr,
        (G.pull u).apply_matrixWires hp hq hr]
      simpa [s, u, G.wireExponent_comm 2 0, G.wireExponent_comm 1 0,
        G.wireExponent_comm 2 1] using
        cyclic_mean (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hr)
          (G.wireExponent 0 2) (G.wireExponent 0 1) (G.wireExponent 1 2)
    · have hz : (p i : ℝ) * q i * r i = 0 := by
        simp only [mul_eq_zero, Nat.cast_eq_zero]
        lia
      have hp : 0 < omega K / 3 := by linarith [two_le_omega K]
      unfold volume
      rw [hz, Real.zero_rpow hp.ne']
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (G.nonneg _))
        (mul_nonneg (by norm_num) ((G.pull s).nonneg _)))
        (mul_nonneg (by norm_num) ((G.pull u).nonneg _))
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => avg i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at bound
  linarith [small G F.isAdditive, small _ (F.isAdditive.pull hs), small _ (F.isAdditive.pull hu)]

/-- The exact rank bound for a power of a block sum of rectangular matrix products.
Zero dimensions, empty sums and the zeroth power are allowed. -/
theorem sum_volume_rpow_pow_le_of_restriction (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (p q r : ι → ℕ) {n m : ℕ}
    (h : (∑ i, toAntisymmetrization (· ≤ ·) (matrixWires K (p i) (q i) (r i))) ^ n ≤ m) :
    (∑ i, ((p i : ℝ) * q i * r i) ^ (omega K / 3)) ^ n ≤ m :=
  sum_volume_rpow_pow_le_of_borderCoveredBy K p q r (T := unit K (Fin 3) m)
    (by rwa [toAntisymmetrization_unit])
    (CoveredBy.single le_rfl).borderCoveredBy

/-- Schönhage's asymptotic sum inequality in exponent form [AlmanLi2026], Theorems 2
and 43. A trial exponent suffices in place of the exact solution. At least one volume
must exceed one for the volume sum to be strictly increasing. We use polynomial local
maps of arbitrary order over `K` for the degeneration. -/
theorem omega_le_three_mul_of_borderCoveredBy (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (p q r : ι → ℕ) {m D : ℕ} {T : PartyTensor K (Fin 3)}
    (h : (∑ i, toAntisymmetrization (· ≤ ·) (matrixWires K (p i) (q i) (r i))) ≤
      toAntisymmetrization (· ≤ ·) T)
    (hb : T.BorderCoveredBy D (fun _ : Unit => unit K (Fin 3) m))
    (hpos : ∀ i, 1 ≤ p i * q i * r i) (hn : ∃ i, 1 < p i * q i * r i)
    {τ : ℝ} (hτ : (m : ℝ) ≤ ∑ i, ((p i : ℝ) * q i * r i) ^ τ) :
    omega K ≤ 3 * τ := by
  have bound := sum_volume_rpow_pow_le_of_borderCoveredBy K p q r (n := 1)
    (by rwa [pow_one]) hb
  rw [pow_one] at bound
  by_contra! hlt
  have hlt' : τ < omega K / 3 := by linarith
  apply (bound.trans hτ).not_gt
  obtain ⟨j, hj⟩ := hn
  exact Finset.sum_lt_sum
    (fun i _ => Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos i) hlt'.le)
    ⟨j, Finset.mem_univ _, Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hj) hlt'⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication
