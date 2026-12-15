/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Duality
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WirePower
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Prices.Norm

/-!
# Bounded-width covers for finite wire motifs

For each spectral point, suppose some integer supply widths dominate the demand price
and have energy at most `B`. The positive weights in the energy need no normalization.
Then `exists_width_cover` gives exact covers of large demand powers using a subexponential
number of products. Packing each product adds widths along each wire (`pack_width_cover`).
For a power of order `n`, the resulting widths have energy at most `n ^ 2 * B`.
-/

public section

namespace Cslib.WireWidthCover

open Finset Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.Prices

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A nonnegative weighted sum of width vectors has energy at most the common energy
budget times the square of the total weight. -/
theorem sum_width_energy {S ι : Type*} [Fintype S] {q : S → ℝ}
    (hq : ∀ e, 0 < q e) [Fintype ι] (w : ι → S → ℝ) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    {B : ℝ} (hw : ∀ i, ∑ e, (w i e) ^ 2 / q e ≤ B) :
    ∑ e, (∑ i, v i * w i e) ^ 2 / q e ≤ (∑ i, v i) ^ 2 * B := by
  let n := ∑ i, v i
  have hn : 0 ≤ n := sum_nonneg fun i _ => hv i
  calc
    _ ≤ ∑ e, (n * ∑ i, v i * (w i e) ^ 2) / q e := by
      refine sum_le_sum fun e _ => div_le_div_of_nonneg_right ?_ (hq e).le
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => hv i)
        (fun i _ => mul_nonneg (hv i) (sq_nonneg (w i e)))
        fun _ _ => le_of_eq (by ring)
    _ = n * ∑ i, v i * ∑ e, (w i e) ^ 2 / q e := by
      simp only [mul_div_assoc, sum_div, mul_sum]
      rw [sum_comm]
    _ ≤ n * ∑ i, v i * B := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hw i) (hv i)) hn
    _ = _ := by rw [← sum_mul, sq, mul_assoc]

/-- Any finite motif whose supply widths can meet every spectral price within a fixed
energy budget gives exact covers of large demand powers by products of bounded supplies. -/
theorem exists_width_cover {K : Type} [Field K]
    {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (demandSrc demandTgt : D → I) (supplySrc supplyTgt : S → I) (b : D → ℕ)
    (q : S → ℝ) (hq : ∀ e, 0 < q e) {B : ℝ}
    (hc : ∀ F : SpectralPoint K I, ∃ w : S → ℕ,
      (∑ e, (b e : ℝ) * F.wireExponent (demandSrc e) (demandTgt e)) ≤
        ∑ e, (w e : ℝ) * F.wireExponent (supplySrc e) (supplyTgt e) ∧
      ∑ e, (w e : ℝ) ^ 2 / q e ≤ B) :
    ∃ W : Finset (S → ℕ), (∀ w ∈ W, ∑ e, (w e : ℝ) ^ 2 / q e ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (v : Fin m → W → ℕ),
        (m : ℝ) ≤ 2 ^ (ε * n) ∧ (∀ i, ∑ w, v i w = n) ∧
        (∀ i, ∑ e, (∑ w : W, (v i w : ℝ) * w.val e) ^ 2 / q e ≤ (n : ℝ) ^ 2 * B) ∧
        ((binaryWireProduct K demandSrc demandTgt b) ^ n).CoveredBy
          (fun i => PartyTensor.prod fun w : W => binaryWireProduct K supplySrc supplyTgt w.val ^
            v i w) := by
  classical
  obtain ⟨w₀, -, hw₀⟩ := hc (SpectralPoint.support K I)
  have hB : 0 ≤ B := le_trans (sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hq e).le) hw₀
  rcases isEmpty_or_nonempty I with hempty | hne
  · have : IsEmpty D := Function.isEmpty demandSrc
    have : IsEmpty S := Function.isEmpty supplySrc
    refine ⟨{w₀}, by simpa using hw₀, fun ε hε => ⟨0, fun n _ =>
      ⟨1, fun _ _ => n, ?_, ?_, ?_, ?_⟩⟩⟩
    · simpa using Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) (mul_nonneg hε.le n.cast_nonneg)
    · simp
    · simpa using mul_nonneg (sq_nonneg (n : ℝ)) hB
    · refine ⟨fun _ => ⟨fun p => isEmptyElim p⟩, fun x => ?_⟩
      have power {E : Type} [Fintype E] [DecidableEq E] [IsEmpty E] (a b : E → I)
          (w : E → ℕ) (y : ∀ i, ((binaryWireProduct K a b w) ^ n).Index i) :
          ((binaryWireProduct K a b w) ^ n).entry y = 1 := by
        change (PartyTensor.prod fun _ : Fin n => binaryWireProduct K a b w).entry y = 1
        simp [binaryWireProduct, wires, PartyTensor.prod]
      simp [LocalMap.eval, power, prod_entry]
  have hfin : {w : S → ℕ | ∑ e, (w e : ℝ) ^ 2 / q e ≤ B}.Finite := by
    rw [← Set.finite_coe_iff]
    simpa only [Loads, loadNorm, Real.sqrt_le_sqrt_iff hB] using! finite_loads q hq (Real.sqrt B)
  let W := hfin.toFinset
  have hmem (w) : w ∈ W ↔ ∑ e, (w e : ℝ) ^ 2 / q e ≤ B := hfin.mem_toFinset
  refine ⟨W, fun w hw => (hmem w).mp hw, fun ε hε => ?_⟩
  let A := fun w : W => binaryWireProduct K supplySrc supplyTgt w.val
  have hprice (F : SpectralPoint K I) :
      ∃ w : W, F (binaryWireProduct K demandSrc demandTgt b) ≤ F (A w) := by
    obtain ⟨w, hprice, henergy⟩ := hc F
    refine ⟨⟨w, (hmem w).mpr henergy⟩, ?_⟩
    simp only [A, SpectralPoint.apply_wires_two_pow]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hprice
  obtain ⟨N, hN⟩ := exists_coveredBy_pow_of_forall_le (A := A)
    (binaryWireProduct_ne_zero K demandSrc demandTgt b)
    ⟨⟨w₀, (hmem _).mpr hw₀⟩, binaryWireProduct_ne_zero K supplySrc supplyTgt w₀⟩ hprice hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, v, hm, hv, hcov⟩ := hN n hn
  refine ⟨m, v, hm, hv, fun i => ?_, hcov⟩
  have he := sum_width_energy hq (fun (w : W) e => (w.val e : ℝ)) (fun w => (v i w : ℝ))
    (fun _ => Nat.cast_nonneg _)
    (B := B) (fun w => (hmem _).mp w.property)
  simpa only [← Nat.cast_sum, hv i] using he

end Cslib.WireWidthCover
