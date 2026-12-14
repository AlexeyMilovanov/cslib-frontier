/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Simplex

/-!
# A symmetric pair law from weighted edges

Sample an edge proportionally to its weight divided by its cost, then orient it uniformly.
The expected cost of the resulting walk converts normalized edge loads into expectations
of symmetric functions on vertex pairs. Different edges can have the same endpoints.

## Main results

* `exists_symmetric_edgeLaw` gives a symmetric law, its support, its expected cost and
  the change of weights for every symmetric function.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 7.3, `build/lamps.tex` lines 207–212.
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

variable {E V : Type*} [Fintype E] [Fintype V]

/-- Reweight the edges by inverse cost and sample either orientation with equal probability.
The law is supported on the two orientations of each edge of positive weight. -/
theorem exists_symmetric_edgeLaw (src dst : E → V) (c : V → V → ℝ)
    (hc : ∀ e, 0 < c (src e) (dst e)) (hrev : ∀ e, c (dst e) (src e) = c (src e) (dst e))
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) :
    ∃ α : PMF (V × V), (∀ x y, α (x, y) = α (y, x)) ∧
      (∀ p, p ∈ α.support ↔ ∃ e, 0 < w e ∧ ((src e, dst e) = p ∨ (dst e, src e) = p)) ∧
      let C := ∑ p, (α p).toReal * c p.1 p.2
      0 < C ∧ (∀ a b, (∀ e, a ≤ c (src e) (dst e) ∧ c (src e) (dst e) ≤ b) → a ≤ C ∧ C ≤ b) ∧
        ∀ t : V → V → ℝ, (∀ e, t (dst e) (src e) = t (src e) (dst e)) →
          ∑ e, w e * (t (src e) (dst e) / c (src e) (dst e)) =
            (∑ p, (α p).toReal * t p.1 p.2) / C := by
  classical
  let r (e : E) := w e / c (src e) (dst e)
  let Z := ∑ e, r e
  have hr (e) : 0 ≤ r e := div_nonneg (hw e) (hc e).le
  have hZ : 0 < Z := by
    obtain ⟨e, he, he'⟩ := (sum_pos_iff_of_nonneg (s := univ)
      (fun e _ => hw e)).mp (h1.symm ▸ zero_lt_one)
    exact sum_pos' (fun e _ => hr e) ⟨e, he, div_pos he' (hc e)⟩
  let μ := ofRealWeights (w := fun e => r e / Z)
    ⟨fun e => div_nonneg (hr e) hZ.le, by rw [← sum_div, div_self hZ.ne']⟩
  let edge (b : Bool) (e : E) := cond b (src e, dst e) (dst e, src e)
  let α := (PMF.uniformOfFintype Bool).bind fun b => μ.map (edge b)
  have hsupp (p) : p ∈ α.support ↔ ∃ e, 0 < w e ∧ ((src e, dst e) = p ∨ (dst e, src e) = p) := by
    have hcoin (b : Bool) : b ∈ (PMF.uniformOfFintype Bool).support := by
      simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    simp only [α, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, hcoin, true_and, μ,
      mem_support_ofRealWeights_iff, div_pos_iff_of_pos_right hZ, r,
      div_pos_iff_of_pos_right (hc _)]
    rw [exists_comm]
    simp [Bool.exists_bool, edge, and_or_left, or_comm]
  have hmean (t : V → V → ℝ) (ht : ∀ e, t (dst e) (src e) = t (src e) (dst e)) :
      (∑ p, (α p).toReal * t p.1 p.2) =
        (∑ e, w e * (t (src e) (dst e) / c (src e) (dst e))) / Z := by
    rw [sum_bind_mul]
    have he (b : Bool) (e : E) : t (edge b e).1 (edge b e).2 = t (src e) (dst e) := by
      cases b <;> simp [edge, ht]
    simp only [sum_map_mul, he, ← sum_mul, sum_toReal, one_mul, μ, ofRealWeights_toReal]
    rw [sum_div]
    exact sum_congr rfl fun e _ => by simp [r, div_mul_eq_mul_div, mul_div_assoc]
  have hC : (∑ p, (α p).toReal * c p.1 p.2) = 1 / Z := by
    rw [hmean c hrev]
    simp [div_self (hc _).ne', h1]
  refine ⟨α, ?_, hsupp, ?_, ?_, ?_⟩
  · intro x y
    simp only [α, uniformOfFintype_bool_bind_apply, PMF.map_apply]
    simp [edge, Prod.ext_iff, and_comm, add_comm]
  · rw [hC]
    exact one_div_pos.mpr hZ
  · intro a b hab
    have hp (p) (h : p ∈ α.support) : a ≤ c p.1 p.2 ∧ c p.1 p.2 ≤ b := by
      obtain ⟨e, -, rfl | rfl⟩ := (hsupp p).mp h
      · exact hab e
      · simpa only [hrev] using hab e
    exact ⟨le_sum_toReal_mul_of_support α fun p h => (hp p h).1,
      sum_toReal_mul_le_of_support α fun p h => (hp p h).2⟩
  · intro t ht
    rw [hC, hmean t ht, div_div_div_cancel_right₀ hZ.ne', div_one]

end Cslib.Probability.MarkovChain
