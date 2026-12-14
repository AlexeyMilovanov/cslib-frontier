/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchVolume
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.PayloadSlicing
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.SortBack
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.SortForward
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring tagged-permutation bounds to distinctness batches

A joint distinctness network yields a single verifier for a tagged permutation on a longer list.
Retain the largest dyadic sub-batch, widen its records in six slices, sort the short lists
jointly, and apply two column lifts. The resulting graph sorts each of the two lists needed by
the single verifier. Each construction charges volume at most a constant times the starting
volume throughout the range of batch sizes needed by the matrix-multiplication comparison.

This is the bounded-batch transfer step of
[the Lean companion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Reduction.lean#L277-L405)
to [OpenAI2026MatrixExponentNineFourths]. The single-verifier lower bound is the input to the
transfer, which is an intermediate step of the matrix-multiplication lower-bound argument.
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Frontier Frontier.Compiler

open scoped Classical in
private theorem exists_taggedPermutationNetwork_of_distinctness_batch {R V E : Type} [CommRing R]
    [Fintype V] [Fintype E] [DecidableEq E] {w t : ℕ}
    (hw : 11 ≤ w) (ht : 0 < t) (ht' : t ≤ 2 ^ (w + 1))
    (N : OpenBitNetwork R (Fin t × Fin (2 ^ (w + 1) * (2 * (w + 1)))) V E)
    (hN : N.Trivalent)
    (hc : ∀ z, N.contraction z = ∏ i : Fin t,
      if elementDistinctness (2 ^ (w + 1)) (2 * (w + 1)) (fun q => z (i, q)) then 1 else 0) :
    let a := w + Nat.log 2 t
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork R (RoutingBit a) V' E'), M.Trivalent ∧
        M.volume ≤ 1324224 * N.volume ∧
        ∀ z, M.contraction z = if TaggedPermutation z then 1 else 0 := by
  classical
  let v := Nat.log 2 t
  let a := w + v
  have hpow : 2 ^ v ≤ t := Nat.pow_log_le_self _ (Nat.ne_of_gt ht)
  have hv : v ≤ w + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans ht')
  obtain ⟨A, _, hA, hAv, hAc⟩ := exists_restrictedTaggedPermutationNetwork hpow N hN hc
  obtain ⟨W, F, _, _, _, B, hB, hBv, hBc⟩ :=
    exists_slicedTaggedPermutationNetwork (l := (a + a) + w) (r := 6) (by decide)
      (by dsimp [a]; omega) A hA hAc
  have hAv' : A.volume ≤ N.volume := by omega
  have hcard : Nat.card (Fin (2 ^ v) × RoutingBit w) ≤ A.volume := by
    unfold OpenBitNetwork.volume
    omega
  have hBv' : B.volume ≤ 114 * N.volume := by omega
  let : LinearOrder (Cslib.BitString (a + a)) := lexOrder _
  have hsort := hasGraphNetwork_sort_of_tagged B hB hBc
  let input := (Equiv.punitProd (Fin (2 ^ v))).prodCongr
    (Equiv.refl (Fin (2 ^ w) × Fin (a + a)))
  have hinput : HasGraphNetwork R
      (batchSortRecordBits (B := PUnit × Fin (2 ^ v)) (n := 2 ^ w) (k := a + a))
      (121 * B.volume) := by
    unfold batchSortRecordBits
    simpa only [batchSortRecordBits, input, Function.comp_def, Equiv.prodCongr_apply,
      Equiv.prodCongr_symm, Prod.map_apply', Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl,
      Equiv.punitProd_apply, Equiv.punitProd_symm_apply, id_eq, Prod.eta]
      using hsort.reindex input input
  have hlift := hinput.columnSort_lift_pow_two hw hv
  let output := (Equiv.punitProd (Fin (2 ^ a) × Fin (a + a))).symm
  have hsingle : HasGraphNetwork R (sortRecordBits (n := 2 ^ a) (k := a + a))
      (16 * (121 * B.volume)) := by
    simpa only [batchSortRecordBits, output, Function.comp_def, Equiv.symm_symm,
      Equiv.punitProd_apply, Equiv.punitProd_symm_apply] using hlift.reindex output output
  obtain ⟨U, G, _, _, _, M, hM, hMv, hMc⟩ := exists_taggedPermutationNetwork_of_sort hsingle
  refine ⟨U, G, inferInstance, inferInstance, inferInstance, M, hM, ?_, hMc⟩
  calc
    M.volume ≤ 6 * (16 * (121 * B.volume)) := hMv
    _ ≤ 6 * (16 * (121 * (114 * N.volume))) := by gcongr
    _ = 1324224 * N.volume := by ring

open scoped Classical in
/-- A power-of-logarithm volume lower bound for a single tagged-permutation test transfers
to joint element-distinctness batches with at most `2^n` lists at width `n`.
The transfer can halve the exponent. -/
public theorem exists_batchVolume_lower_of_taggedPermutation_lower {R : Type} [CommRing R]
    (hard : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ h : ℕ in Filter.atTop,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (M : OpenBitNetwork R (RoutingBit h) V E), M.Trivalent →
        (∀ z, M.contraction z = if TaggedPermutation z then 1 else 0) →
        (2 ^ h * h : ℕ) * (h : ℝ) ^ σ ≤ M.volume) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ n →
      (t * listBits n : ℕ) * (n : ℝ) ^ η < batchVolume R n t := by
  obtain ⟨σ, hσ, hhard⟩ := hard
  let η := σ / 2
  have hη : 0 < η := half_pos hσ
  let D : ℕ := 1324224
  have hcast : 0 < (D : ℝ) := by norm_num [D]
  let K := 16 * (D : ℝ) * (2 : ℝ) ^ η
  have hgrow := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp (hhard.and (hgrow.eventually_ge_atTop K))
  refine ⟨η, hη, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 11 H + 1)] with n hn t ht hmax
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let v := Nat.log 2 t
  let a := w + v
  obtain ⟨V, E, _, _, _, N, hN, hNval, hNv⟩ := exists_network_eq_batchVolume R (w + 1) t
  obtain ⟨U, G, _, _, _, M, hM, hMv, hMc⟩ :=
    exists_taggedPermutationNetwork_of_distinctness_batch (by omega) ht hmax N hN hNval
  have hpos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hspace : t * listBits (w + 1) < 16 * (2 ^ a * a) := by
    calc
      _ < 2 ^ (v + 1) * listBits (w + 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (by
          unfold listBits
          positivity)
      _ = 2 ^ a * (8 * (w + 1)) := by
        dsimp [listBits, a]
        rw [pow_add, pow_add, pow_add]
        ring
      _ ≤ 2 ^ a * (16 * a) := Nat.mul_le_mul_left _ (by
        dsimp [a]
        omega)
      _ = 16 * (2 ^ a * a) := by ring
  have hcmp : K * (w : ℝ) ^ η ≤ (a : ℝ) ^ σ := by
    calc
      _ ≤ (w : ℝ) ^ η * (w : ℝ) ^ η := by
        gcongr
        exact (hH w (by omega)).2
      _ = (w : ℝ) ^ σ := by
        rw [← Real.rpow_add hpos, show η + η = σ by dsimp [η]; ring]
      _ ≤ _ := by
        gcongr
        exact_mod_cast (show w ≤ a from Nat.le_add_right ..)
  have hlog : ((w + 1 : ℕ) : ℝ) ^ η ≤ (2 : ℝ) ^ η * (w : ℝ) ^ η := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le]
    gcongr
    exact_mod_cast (by omega : w + 1 ≤ 2 * w)
  apply (mul_lt_mul_iff_right₀ hcast).mp
  calc
    _ < (D : ℝ) * (16 * ((2 ^ a * a : ℕ) : ℝ)) * ((w + 1 : ℕ) : ℝ) ^ η := by
      have hb : ((t * listBits (w + 1) : ℕ) : ℝ) < 16 * ((2 ^ a * a : ℕ) : ℝ) := by
        exact_mod_cast hspace
      convert mul_lt_mul_of_pos_right hb (show 0 < (D : ℝ) * ((w + 1 : ℕ) : ℝ) ^ η by
        positivity) using 1 <;> ring
    _ ≤ (D : ℝ) * (16 * ((2 ^ a * a : ℕ) : ℝ)) * ((2 : ℝ) ^ η * (w : ℝ) ^ η) := by
      gcongr
    _ = ((2 ^ a * a : ℕ) : ℝ) * (K * (w : ℝ) ^ η) := by
      dsimp [K]
      ring
    _ ≤ ((2 ^ a * a : ℕ) : ℝ) * (a : ℝ) ^ σ := by gcongr
    _ ≤ M.volume := (hH a (by dsimp [a]; omega)).1 U G M hM hMc
    _ ≤ (D : ℝ) * (batchVolume R (w + 1) t : ℝ) := by exact_mod_cast hNv ▸ hMv

end Cslib.Circuits.Boolean.ElementDistinctness
