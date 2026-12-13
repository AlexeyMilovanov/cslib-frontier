/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Online.PrimalDualCoveringAndSetCover.FractionalCovering
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `harmonic d` Fractional Online Covering Lower Bound

This module formalizes the deterministic monotone online fractional covering lower bound of
[BuchbinderNaor2009], showing that every online solver (`OnlineFractionalSolver d`) incurs cost at
least `harmonic d` against an offline unit-cost optimum of `1`.

## Main definitions

* `Cslib.Algorithms.Online.PrimalDualCovering.OnlineFractionalSolver`: deterministic monotone
  online fractional covering solver interface on `n` variables.

## Main results

* `Cslib.Algorithms.Online.PrimalDualCovering.exists_fractional_harmonic_witness`: for every
  `1 ≤ d` and every `A : OnlineFractionalSolver d`, there exist `d` valid `{0, 1}` covering rows
  sharing a single column `jStar` (so `OPT = 1`) on which `A` pays at least `harmonic d`.

## Implementation notes

* The adversary iteratively submits the indicator row of the surviving column set `S` of size
  `d - k`, then drops a maximum-value column `jMax ∈ S` whose value is at least `1 / (d - k)`.
  The invariant is recorded in the private structure `HarmonicPrefix`.
* Reversing the accumulated harmonic tail `∑ i ∈ range (d - 1), (d - i)⁻¹` to match `harmonic d`
  uses `Finset.sum_range_reflect`.

## References

* [N. Buchbinder and J. Naor, *Online Primal-Dual Algorithms for Covering and
  Packing*][BuchbinderNaor2009]
-/

public section

namespace Cslib.Algorithms.Online.PrimalDualCovering

open Finset
open scoped BigOperators

/-- Deterministic monotone online fractional covering solver on `n` variables. -/
structure OnlineFractionalSolver (n : ℕ) where
  /-- Current fractional solution after seeing prefix `rows`. -/
  solve : List (Fin n → ℝ) → Fin n → ℝ
  /-- Nonnegativity at every prefix. -/
  nonneg : ∀ rows j, 0 ≤ solve rows j
  /-- Monotonicity on row arrival. -/
  mono : ∀ rows a j, solve rows j ≤ solve (rows ++ [a]) j
  /-- Immediate coverage of every valid unit-minimum covering row after valid prefixes. -/
  covers : ∀ rows a, (∀ b ∈ rows, ValidRow n 1 b) → ValidRow n 1 a →
    1 ≤ ∑ j, a j * solve (rows ++ [a]) j

/-- Adversary invariant after `k` rounds: `S` has `d - k` surviving columns covered by all prior
rows, while the eliminated columns already carry total fractional weight at least
`∑ i < k, (d - i)⁻¹`. -/
private structure HarmonicPrefix {d : ℕ} (A : OnlineFractionalSolver d) (k : ℕ)
    (rows : List (Fin d → ℝ)) (S : Finset (Fin d)) : Prop where
  length_eq : rows.length = k
  card_eq : S.card = d - k
  rows_valid : ∀ a ∈ rows, ValidRow d 1 a
  rows_one_on : ∀ a ∈ rows, ∀ j ∈ S, a j = 1
  cost_ge : (∑ i ∈ range k, ((d - i : ℕ) : ℝ)⁻¹) ≤ ∑ j ∈ Sᶜ, A.solve rows j

private theorem fractional_harmonic_prefix {d : ℕ} (A : OnlineFractionalSolver d) :
    ∀ k ≤ d, ∃ (rows : List (Fin d → ℝ)) (S : Finset (Fin d)),
      HarmonicPrefix A k rows S := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], Finset.univ, ⟨rfl, by simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_zero],
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      by simp only [Finset.range_zero, Finset.sum_empty, Finset.compl_univ, le_refl]⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨rows, S, hpre⟩ := ih (by omega)
    have hcard := hpre.card_eq
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin d → ℝ := fun j => if j ∈ S then 1 else 0
    have ha_valid : ValidRow d 1 a := validRow_indicator S hSne (by omega)
    -- Covering `a` forces total mass at least `1` on `S`, so some `jMax ∈ S` gets `≥ 1 / (d - k)`.
    have hcov : 1 ≤ ∑ j ∈ S, A.solve (rows ++ [a]) j := by
      have h1 := A.covers rows a hpre.rows_valid ha_valid
      have hsum_eq : ∑ j, a j * A.solve (rows ++ [a]) j = ∑ j ∈ S, A.solve (rows ++ [a]) j := by
        simp only [a, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      linarith
    obtain ⟨jMax, hjMax_mem, hjMax_le⟩ :=
      Finset.exists_max_image S (fun j => A.solve (rows ++ [a]) j) hSne
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hSne)
    have hjMax_ge : ((d - k : ℕ) : ℝ)⁻¹ ≤ A.solve (rows ++ [a]) jMax := by
      have hle : ∑ j ∈ S, A.solve (rows ++ [a]) j ≤ (S.card : ℝ) * A.solve (rows ++ [a]) jMax :=
        (Finset.sum_le_sum fun j hj => hjMax_le j hj).trans_eq
          (by simp only [Finset.sum_const, nsmul_eq_mul])
      rw [← hcard, inv_le_iff_one_le_mul₀ hcard_pos]
      linarith
    -- Eliminate `jMax` from `S` and update the invariant.
    refine ⟨rows ++ [a], S.erase jMax,
      ⟨by simp only [List.length_append, List.length_singleton, hpre.length_eq],
        (Finset.card_erase_of_mem hjMax_mem).trans
          ((congrArg (· - 1) hcard).trans (Nat.sub_sub d k 1)),
        ?_, ?_, ?_⟩⟩
    · intro b hb
      rcases List.mem_append.mp hb with hbr | hba
      · exact hpre.rows_valid b hbr
      · simp only [List.mem_singleton] at hba
        exact hba ▸ ha_valid
    · intro b hb j hj
      rcases List.mem_append.mp hb with hbr | hba
      · exact hpre.rows_one_on b hbr j (Finset.mem_of_mem_erase hj)
      · simp only [List.mem_singleton] at hba
        subst hba
        simp only [a, Finset.mem_of_mem_erase hj, ↓reduceIte]
    · have hcompl : (S.erase jMax)ᶜ = insert jMax Sᶜ := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        tauto
      have hnotmem : jMax ∉ Sᶜ := by simp only [Finset.mem_compl, not_not, hjMax_mem]
      rw [Finset.sum_range_succ, hcompl, Finset.sum_insert hnotmem]
      have hmono_prev : ∑ j ∈ Sᶜ, A.solve rows j ≤ ∑ j ∈ Sᶜ, A.solve (rows ++ [a]) j :=
        Finset.sum_le_sum fun j _ => A.mono rows a j
      linarith [hpre.cost_ge]

private theorem harmonic_eq_rev_sum_add_one {d : ℕ} (hd : 1 ≤ d) :
    (harmonic d : ℝ) = (∑ i ∈ range (d - 1), ((d - i : ℕ) : ℝ)⁻¹) + 1 := by
  unfold harmonic
  push_cast
  have hd_eq : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd_eq, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, inv_one]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => ((d - i : ℕ) : ℝ)⁻¹) (d - 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have heq : d - (d - 1 - 1 - i) = i + 1 + 1 := by omega
  rw [heq]
  push_cast
  ring

/-- **Exact `harmonic d` fractional online covering lower bound** (`1 ≤ d`,
`[BuchbinderNaor2009]`). -/
theorem exists_fractional_harmonic_witness {d : ℕ} (hd : 1 ≤ d) (A : OnlineFractionalSolver d) :
    ∃ (rows : List (Fin d → ℝ)) (jStar : Fin d),
      rows.length = d ∧ (∀ a ∈ rows, ValidRow d 1 a ∧ a jStar = 1) ∧
      (harmonic d : ℝ) ≤ primalCost (fun _ => 1) (A.solve rows) := by
  classical
  obtain ⟨rows, S, hpre⟩ := fractional_harmonic_prefix A (d - 1) (Nat.sub_le d 1)
  have hcard1 : S.card = 1 := by
    have := hpre.card_eq
    omega
  obtain ⟨jStar, hjStar_eq⟩ := Finset.card_eq_one.mp hcard1
  let aLast : Fin d → ℝ := fun j => if j ∈ ({jStar} : Finset (Fin d)) then 1 else 0
  have haLast_valid : ValidRow d 1 aLast :=
    validRow_indicator {jStar} (Finset.singleton_nonempty jStar) (by simp [hd])
  -- The final singleton row forces `A` to assign at least `1` to `jStar`.
  have hcovLast : 1 ≤ A.solve (rows ++ [aLast]) jStar := by
    have h1 := A.covers rows aLast hpre.rows_valid haLast_valid
    have hsum_eq : ∑ j, aLast j * A.solve (rows ++ [aLast]) j =
        A.solve (rows ++ [aLast]) jStar := by
      simp only [aLast, Finset.mem_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    linarith
  have hlen_final : (rows ++ [aLast]).length = d := by
    simp only [List.length_append, List.length_singleton, hpre.length_eq]
    omega
  refine ⟨rows ++ [aLast], jStar, hlen_final, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hbr | hbl
    · have hjStar_mem : jStar ∈ S := by
        rw [hjStar_eq]
        exact Finset.mem_singleton_self _
      exact ⟨hpre.rows_valid b hbr, hpre.rows_one_on b hbr jStar hjStar_mem⟩
    · simp only [List.mem_singleton] at hbl
      subst hbl
      exact ⟨haLast_valid, by simp only [aLast, Finset.mem_singleton, ↓reduceIte]⟩
  · have hcompl : Sᶜ = Finset.univ.erase jStar := by
      ext j
      simp only [Finset.mem_compl, hjStar_eq, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
    have hcost : primalCost (fun _ => 1) (A.solve (rows ++ [aLast])) =
        A.solve (rows ++ [aLast]) jStar + ∑ j ∈ Sᶜ, A.solve (rows ++ [aLast]) j := by
      simp only [primalCost, one_mul, hcompl, Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
    have hmono_prev : ∑ j ∈ Sᶜ, A.solve rows j ≤ ∑ j ∈ Sᶜ, A.solve (rows ++ [aLast]) j :=
      Finset.sum_le_sum fun j _ => A.mono rows aLast j
    rw [harmonic_eq_rev_sum_add_one hd, hcost]
    linarith [hpre.cost_ge]

end Cslib.Algorithms.Online.PrimalDualCovering
