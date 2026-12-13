/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup

/-!
# Spectral spaces from finite subsets

This library application of the ultralimit argument in [OpenAI2026EuclideanSpectrum,
"Limits of spectral spaces"] uses finite subsets ordered by inclusion. Each pair of sites
eventually belongs to the chosen subset, so its distance is eventually exact.

## Main results

* `SpectralSpace.nonempty_of_finite` constructs a spectral system on a pseudometric space
  from realizations on a cofinal family of finite subsets.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, 24 November 2026,
  prices.tex, lines 152–164][OpenAI2026EuclideanSpectrum]
-/

public section

open Filter Finset

namespace Cslib.PartyTensor.SpectralSpace

variable {K X : Type*} [Field K] [PseudoMetricSpace X] [DecidableEq X]

/-- It suffices to realize each nonempty finite set inside a finite spectral subspace.
The choices of rates and spectral points on these subspaces need not agree. -/
theorem nonempty_of_finite (h : ∀ A : Finset X, A.Nonempty →
    ∃ B : Finset X, A ⊆ B ∧ Nonempty (SpectralSpace K B)) : Nonempty (SpectralSpace K X) := by
  rcases isEmpty_or_nonempty X with hx | hx
  · exact ⟨{ point := fun {_} _ _ _ => SpectralPoint.support K _
             delta := fun _ => 0
             delta_nonneg := fun _ => le_rfl
             delta_empty := rfl
             delta_pair := fun x => isEmptyElim x
             point_unit := fun _ hpos => (lt_irrefl _ hpos).elim
             price_push := by simp }⟩
  obtain ⟨o⟩ := hx
  choose B hB S using fun A => h (insert o A) (insert_nonempty ..)
  let r (A : Finset X) (x : X) : ↥(B A) :=
    if hx : x ∈ B A then ⟨x, hx⟩ else ⟨o, hB A (mem_insert_self ..)⟩
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  refine ⟨(exists_of_rescaled_family (V := fun A => ↥(B A)) (fun A => (S A).some)
    U r (fun _ => 1) ?_).choose⟩
  intro x y
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_ge_atTop ({x, y} : Finset X)).filter_mono (Ultrafilter.of_le _)]
    with A hA
  have hAB : A ⊆ B A := (subset_insert _ _).trans (hB A)
  have hx : x ∈ B A := hAB (hA (mem_insert_self ..))
  have hy : y ∈ B A := hAB (hA (mem_insert_of_mem (mem_singleton_self y)))
  simp only [r, dite_eq_left hx, dite_eq_left hy, one_mul]
  rfl

end Cslib.PartyTensor.SpectralSpace
