/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Map

/-!
# Conditioning under coordinate bijections

Conditional laws commute with bijective relabelling of both coordinates, including the marginal
fallback at a null observation.

## Main results

* `Cslib.Probability.PMF.conditionalSnd_map_prodCongr`: conditioning commutes with
  `Equiv.prodCongr`.
-/

public section

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- Conditional laws commute with bijective relabelling of both coordinates, including
the marginal fallback at a null observation. -/
theorem conditionalSnd_map_prodCongr {γ δ : Type*} (joint : PMF (α × β))
    (e : α ≃ γ) (f : β ≃ δ) (a : α) :
    conditionalSnd (joint.map (e.prodCongr f)) (e a) = (conditionalSnd joint a).map f := by
  let J := joint.map (e.prodCongr f)
  have hfst : J.map Prod.fst = (joint.map Prod.fst).map e := by
    simp only [J, PMF.map_comp]
    rfl
  have hmass : (J.map Prod.fst) (e a) = (joint.map Prod.fst) a := by
    rw [hfst, map_equiv_apply, Equiv.symm_apply_apply]
  by_cases ha : a ∈ (joint.map Prod.fst).support
  · have hJ : e a ∈ (J.map Prod.fst).support := by
      simpa only [PMF.mem_support_iff, hmass] using ha
    ext d
    change conditionalSnd J (e a) d = _
    rw [map_equiv_apply, conditionalSnd_apply J _ hJ,
      conditionalSnd_apply joint _ ha, hmass, show J (e a, d) = joint (a, f.symm d) by
        dsimp only [J]
        rw [map_equiv_apply, Equiv.prodCongr_symm]
        simp]
  · have hJ : e a ∉ (J.map Prod.fst).support := by
      simpa only [PMF.mem_support_iff, hmass] using ha
    classical
    change conditionalSnd J (e a) = (conditionalSnd joint a).map f
    simp only [conditionalSnd, show e a ∉ (J.bind (fun p => PMF.pure p.1)).support from hJ,
      show a ∉ (joint.bind (fun p => PMF.pure p.1)).support from ha, dite_false,
      J, PMF.map_comp]
    rfl

end Cslib.Probability.PMF
