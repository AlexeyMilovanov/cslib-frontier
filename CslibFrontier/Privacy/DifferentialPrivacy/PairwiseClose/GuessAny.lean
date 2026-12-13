/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product

/-!
# Guessing any of several leaky secrets

Several secrets `k j`, one for each index `j : ι`, are independent and uniform on a finite type
`S`, and independent of further data `w ~ μ`. An observation `o ~ L k w` may depend on all of
them, but with the other secrets and `w` held fixed it is `(ε j, δ j)`-pairwise close as a
function of `k j` (`Cslib.Privacy.PairwiseClose`). A randomized strategy turns `o` and `w` into
at most `q` candidate secrets. Then some secret is among the candidates with probability at most
`∑ j, (q · exp (ε j) / |S| + δ j)` (`Cslib.Privacy.PairwiseClose.guess_any_le`).

The proof is the union bound over `j`, then the guessing theorem for one uniform secret
(`Cslib.Privacy.PairwiseClose.sum_inv_card_mul_measure_mem_le`) with the other secrets and `w`
fixed. The candidate set is the observation of the composite mechanism `s ↦ L (k[j ↦ s]) w`
followed by the strategy, which is again pairwise close by post-processing
(`Cslib.Privacy.DifferentiallyPrivate.bind`, on probability mass functions). Nothing in the
statement is measured outside a discrete space, so no measurability side condition appears.

This is the step that bounds an adversary's hits on the keys of a leaky key chain: the CTR_DRBG
next-output theorem of #10769 (milestone 4c) applies it to the `T + 1` keys of the chain, with the
adversary's queried keys as the candidates.

## Main results

* `Cslib.Privacy.PairwiseClose.guess_any_le`: guessing any of several independent uniform
  secrets after leakage that is pairwise close in each of them.
-/

open MeasureTheory Cslib.Probability
open scoped ENNReal

public section

namespace Cslib.Privacy.PairwiseClose

/-- **Guessing any of several independent uniform secrets.** The secrets `k : ι → S` are
independent and uniform, and independent of `w ~ μ`. The observation `o ~ L k w` is
`(ε j, δ j)`-pairwise close in `k j` whenever the other secrets and `w` are fixed. A randomized
strategy `g o w` that proposes at most `q` candidates finds some `k j` with probability at most
`∑ j, (q · exp (ε j) / |S| + δ j)`. -/
theorem guess_any_le {ι S W O : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
    [MeasurableSpace O] [DiscreteMeasurableSpace O] (μ : PMF W) (L : (ι → S) → W → PMF O)
    {ε : ι → ℝ} {δ : ι → ℝ≥0∞}
    (hL : ∀ j k w, PairwiseClose (fun s => (L (Function.update k j s) w).toMeasure) (ε j) (δ j))
    (g : O → W → PMF (Finset S)) {q : ℕ} (hg : ∀ o w, ∀ C ∈ (g o w).support, C.card ≤ q) :
    ((PMF.uniformOfFintype (ι → S)).bind fun k => μ.bind fun w => (L k w).bind fun o =>
        (g o w).map fun C => (k, C)).toOuterMeasure {x | ∃ j, x.1 j ∈ x.2} ≤
      ∑ j, (q * ENNReal.ofReal (Real.exp (ε j)) / Fintype.card S + δ j) := by
  classical
  have hunion : {x : (ι → S) × Finset S | ∃ j, x.1 j ∈ x.2} = ⋃ j, {x | x.1 j ∈ x.2} := by
    ext; simp
  rw [hunion]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Cslib.Probability.PMF.bind_uniformOfFintype_update j, PMF.bind_comm]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun k => ?_
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun w => ?_
  -- The candidates, truncated to at most `q` elements, which changes nothing on the support.
  let trunc : Finset S → Finset S := fun C => if C.card ≤ q then C else ∅
  let M : S → PMF (Finset S) := fun s => (L (Function.update k j s) w).bind fun o => g o w
  have hM (s : S) : (M s).map trunc = M s := by
    refine (Cslib.Probability.PMF.map_congr_on_support (M s) trunc id fun C hC => ?_).trans
      (PMF.map_id _)
    obtain ⟨o, -, hC⟩ := (PMF.mem_support_bind_iff _ _ _).mp hC
    simp [trunc, hg o w C hC]
  have hclose : PairwiseClose (fun s => (M s).toMeasure) (ε j) (δ j) :=
    pairwiseClose_toMeasure_iff.mpr ((pairwiseClose_toMeasure_iff.mp (hL j k w)).bind _)
  have hguess := hclose.sum_inv_card_mul_measure_mem_le (g := trunc) (q := q)
    (fun _ => MeasurableSet.of_discrete) fun C => by
      by_cases h : C.card ≤ q <;> simp [trunc, h]
  refine le_of_eq_of_le ?_ hguess
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PMF.uniformOfFintype_apply, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    MeasurableSet.of_discrete]
  congr 1
  have hbind : ((L (Function.update k j s) w).bind fun o =>
      (g o w).map fun C => (Function.update k j s, C)) =
        (M s).map fun C => (Function.update k j s, C) := by
    simp only [M, PMF.map_bind]
  have htrunc : (M s).toOuterMeasure {C | s ∈ trunc C} = (M s).toOuterMeasure {C | s ∈ C} := by
    conv_rhs => rw [← hM s]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hbind, htrunc, PMF.toOuterMeasure_map_apply]
  congr 1
  ext C
  simp

end Cslib.Privacy.PairwiseClose
