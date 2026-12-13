/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Discrete-grid sampling lemma for the Micciancio–Regev reduction

This module formalizes the finite discrete-grid sampling lemma (discrete-grid step toward
[MicciancioRegev2007], Lemma 5.7, §5.2, p. 20). Given a full-rank integer lattice basis `B`,
modulus `q > 0`, Gaussian width `s > 0`, and target `t ∈ ℝⁿ`, `idealGridSample` pushes the
discrete Gaussian `D_{G_q, s, t}` on the fine grid `G_q = (1 / q) ℤⁿ` through the bijection
`r ↦ (c, y)` where `c = (-r) mod P(B) ∈ GridRep B q` and `y = r + c ∈ L(B)`.

## Main definitions

* `Cslib.Crypto.SIS.MR07.gridSplit`: bijection splitting a fine-grid point `r ∈ G_q` into
  `(c, y) ∈ GridRep B q × intLattice B` with `c = (-r) mod P(B)` and `y = r + c`.
* `Cslib.Crypto.SIS.MR07.idealGridSample`: ideal discrete-grid sampler producing `(c, y)` with
  `c ∈ G_q ∩ P(B)` and `y ∈ L(B)`.

## Main results

* `Cslib.Crypto.SIS.MR07.gridSplit_fst_toVec`, `Cslib.Crypto.SIS.MR07.gridSplit_snd_val`:
  component specifications `c = (-r) mod P(B)` and `y = r + c` of `gridSplit`.

* `Cslib.Crypto.SIS.MR07.idealGridSample_eq_map`: characterization of `idealGridSample` as
  pushing `D_{G_q, s, t}` through any splitting map satisfying `c = (-r) mod P(B)` and
  `y = r + c`.
* `Cslib.Crypto.SIS.MR07.idealGridSample_eq_bind_discreteGaussian`: exact conditional law
  `y | c ~ D_{L(B), s, t + c}` ([MicciancioRegev2007], Lemma 5.7, item 2).
* `Cslib.Crypto.SIS.MR07.idealGridSample_fst_closeTo_uniform`: marginal closeness of `c` to the
  uniform distribution on `GridRep B q` within `ε / (2 * (1 - ε))` under the dual-mass premise
  `ρ_{1/s}(L(B)* \ {0}) ≤ ε` ([MicciancioRegev2007], Lemma 5.7, item 1).

## Implementation notes

* The statistical-distance bound on `c` factors through a general finite-distribution helper
  `closeTo_uniform_of_mem_Icc`: if weights `a : α → ℝ` lie in `[1 - ε, 1 + ε]` (`0 ≤ ε < 1`),
  then the positive deviation above the mean `finMean a` is bounded by `|α| * ε / 2` via
  `sum_pos_dev_le`, yielding `CloseTo` distance `ε / (2 * (1 - ε))` to uniform.
* Splitting `r ∈ G_q` via `c = (-r) mod P(B)` and `y = r + c` yields `r - t = y - (t + c)`, so
  the point-mass formula on `(c, y)` immediately separates the marginal on `GridRep B q` from the
  conditional discrete Gaussian `D_{L(B), s, t + c}`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §5.2 (Lemma 5.7, p. 20 of the December 27, 2005 author's copy).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open ZLattice Module MeasureTheory ProbabilityTheory Cslib.Probability
open scoped _root_.Matrix BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Finite uniformity bound for near-constant weights -/

section UniformityBound

variable {α : Type} [Fintype α] [Nonempty α]

/-- Arithmetic mean `(∑ y, a y) / |α|` of a real-valued weight function on a finite type. -/
private noncomputable def finMean (a : α → ℝ) : ℝ :=
  (∑ y : α, a y) / Fintype.card α

private theorem finMean_ge {a : α → ℝ} {c : ℝ} (hc : ∀ x, c ≤ a x) :
    c ≤ finMean a :=
  (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2 <| by
    simpa only [Finset.card_univ, nsmul_eq_mul, mul_comm] using
      Finset.card_nsmul_le_sum Finset.univ a c fun y _ => hc y

private theorem finMean_le {a : α → ℝ} {c : ℝ} (hc : ∀ x, a x ≤ c) :
    finMean a ≤ c :=
  (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2 <| by
    simpa only [Finset.card_univ, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_card_nsmul Finset.univ a c fun y _ => hc y

/-- Pure real bound underlying `closeTo_uniform_of_mem_Icc`: if `a x ∈ [1 - ε, 1 + ε]` with mean
`finMean a`, then `∑ x with finMean a ≤ a x, (a x - finMean a) ≤ |α| * ε / 2`. -/
private theorem sum_pos_dev_le {a : α → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (ha_lo : ∀ x, 1 - ε ≤ a x) (ha_hi : ∀ x, a x ≤ 1 + ε) :
    ∑ x ∈ Finset.univ.filter (fun x => finMean a ≤ a x), (a x - finMean a) ≤
      (Fintype.card α : ℝ) * ε / 2 := by
  classical
  set N : ℝ := (Fintype.card α : ℝ)
  set A : ℝ := finMean a
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hA_lo : 1 - ε ≤ A := finMean_ge ha_lo
  have hA_hi : A ≤ 1 + ε := finMean_le ha_hi
  set sPos := Finset.univ.filter fun x => A ≤ a x
  set sNeg := Finset.univ.filter fun x => ¬ A ≤ a x
  set T : ℝ := ∑ x ∈ sPos, (a x - A)
  -- Partition `univ` into points above and below the mean so excesses balance.
  have hcard : (sPos.card : ℝ) + (sNeg.card : ℝ) = N := by
    dsimp only [N]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun x => A ≤ a x)).trans Finset.card_univ
  have hT_neg : T = ∑ x ∈ sNeg, (A - a x) := by
    have hsum_zero : ∑ x : α, (a x - A) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hNpos.ne').symm
    have hs := Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun x => A ≤ a x) (fun x => a x - A)
    have hneg : ∑ x ∈ sNeg, (A - a x) = -∑ x ∈ sNeg, (a x - A) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith
  -- Bound `T` from both sides using `[1 - ε, 1 + ε]` and combine by eliminating `sPos.card`.
  have hT1 : T ≤ (sPos.card : ℝ) * (1 + ε - A) :=
    (Finset.sum_le_card_nsmul sPos (fun x => a x - A) (1 + ε - A)
      fun x _ => by linarith [ha_hi x]).trans_eq (nsmul_eq_mul _ _)
  have hT2 : T ≤ (sNeg.card : ℝ) * (A - (1 - ε)) :=
    hT_neg.trans_le <| (Finset.sum_le_card_nsmul sNeg (fun x => A - a x) (A - (1 - ε))
      fun x _ => by linarith [ha_lo x]).trans_eq (nsmul_eq_mul _ _)
  rcases hε0.eq_or_lt with rfl | hεpos
  · have hA1 : A = 1 := by linarith
    simpa [hA1] using hT1
  · have h1 := mul_le_mul_of_nonneg_right hT1 (by linarith : 0 ≤ A - (1 - ε))
    have h2 := mul_le_mul_of_nonneg_right hT2 (by linarith : 0 ≤ 1 + ε - A)
    have hcomb : 2 * ε * T ≤ N * (ε ^ 2 - (A - 1) ^ 2) := by nlinarith
    nlinarith [mul_nonneg hNpos.le (sq_nonneg (A - 1))]

/-- Elementary finite-distribution uniformity bound: if positive weights `a : α → ℝ` lie in
`[1 - ε, 1 + ε]` (`0 ≤ ε < 1`), then the normalized PMF is within `ε / (2 * (1 - ε))` of uniform
in `CloseTo`. -/
private theorem closeTo_uniform_of_mem_Icc (p : PMF α) {a : α → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (ha_lo : ∀ x, 1 - ε ≤ a x) (ha_hi : ∀ x, a x ≤ 1 + ε)
    (hp : ∀ x, (p x).toReal = a x / ∑ y : α, a y) :
    CloseTo p (PMF.uniformOfFintype α) (ENNReal.ofReal (ε / (2 * (1 - ε)))) := by
  classical
  set N : ℝ := (Fintype.card α : ℝ)
  set S : ℝ := ∑ y : α, a y
  set A : ℝ := finMean a
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hS_lo : (1 - ε) * N ≤ S := (le_div_iff₀ hNpos).1 (finMean_ge ha_lo)
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS_lo
  -- Express each truncated excess `p x - 1 / N` in terms of `(a x - A) / S`.
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype]
  have hterm (x : α) : p x - PMF.uniformOfFintype α x =
      ENNReal.ofReal (if A ≤ a x then (a x - A) / S else 0) := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top p x),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (PMF.uniformOfFintype α) x),
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, hp x, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hdiff : a x / S - N⁻¹ = (a x - A) / S := by
      have hSN : S = N * A := (mul_div_cancel₀ S hNpos.ne').symm
      field_simp [hSpos.ne', hNpos.ne']
      linarith
    rw [hdiff]
    split_ifs with h
    · rfl
    · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hSpos.le),
        ENNReal.ofReal_zero]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by
    split_ifs with h
    · exact div_nonneg (sub_nonneg.2 h) hSpos.le
    · rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_filter, ← Finset.sum_div, div_le_div_iff₀ hSpos (by positivity)]
  nlinarith [sum_pos_dev_le hε0 ha_lo ha_hi, hS_lo, show 0 ≤ 1 - ε by linarith]

end UniformityBound

/-! ### Ideal discrete-grid sampler (finite MR07 Lemma 5.7, p. 20) -/

section IdealGridSample

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (q : ℕ) (hq : 0 < q)

/-- Map a grid point `r ∈ G_q` to its parallelepiped representative `c = (-r) mod P(B)`
and lattice point `y = r + c ∈ L(B)`. -/
noncomputable def gridSplit (r : gridLattice n q) : GridRep B q × intLattice B :=
  let c := mkGridRep B hB q hq (-r.val) (Submodule.neg_mem _ r.property)
  have hy : r.val + c.toVec ∈ intLattice B := by
    have heq : r.val + c.toVec = -(-r.val - modParallelepiped B (-r.val)) := by
      rw [← mkGridRep_toVec B hB q hq (-r.val) (Submodule.neg_mem _ r.property)]
      abel
    exact heq ▸ Submodule.neg_mem _ (sub_modParallelepiped_mem hB (-r.val))
  (c, ⟨r.val + c.toVec, hy⟩)

/-- The parallelepiped component of `gridSplit` satisfies `c = (-r) mod P(B)`. -/
theorem gridSplit_fst_toVec (r : gridLattice n q) :
    (gridSplit B hB q hq r).1.toVec = modParallelepiped B (-r.val) := by
  exact mkGridRep_toVec B hB q hq (-r.val) (Submodule.neg_mem _ r.property)

/-- The lattice component of `gridSplit` satisfies `y = r + c`. -/
theorem gridSplit_snd_val (r : gridLattice n q) :
    ((gridSplit B hB q hq r).2 : EuclideanSpace ℝ (Fin n)) =
      r.val + (gridSplit B hB q hq r).1.toVec := by
  rfl

private theorem gridSplit_bijective : Function.Bijective (gridSplit B hB q hq) := by
  refine ⟨fun r₁ r₂ h => ?_, fun ⟨c, y⟩ => ?_⟩
  · have h1 : (gridSplit B hB q hq r₁).1 = (gridSplit B hB q hq r₂).1 := congrArg Prod.fst h
    have h2 : r₁.val + (gridSplit B hB q hq r₁).1.toVec =
        r₂.val + (gridSplit B hB q hq r₂).1.toVec :=
      congrArg (fun p : GridRep B q × intLattice B => (p.2 : EuclideanSpace ℝ (Fin n))) h
    exact Subtype.ext (add_right_cancel (h1 ▸ h2))
  · set r : gridLattice n q :=
      ⟨(y : EuclideanSpace ℝ (Fin n)) - c.toVec,
        Submodule.sub_mem _ (intLattice_le_gridLattice hq B y.property) c.mem_gridLattice⟩
    have hneg : -r.val = c.toVec + -(y : EuclideanSpace ℝ (Fin n)) :=
      (neg_sub _ _).trans (sub_eq_add_neg _ _)
    have hc : (gridSplit B hB q hq r).1 = c := GridRep.ext_toVec hq <| by
      rw [gridSplit_fst_toVec, hneg, modParallelepiped_add_mem hB (Submodule.neg_mem _ y.property),
        c.modParallelepiped_toVec]
    refine ⟨r, Prod.ext hc (Subtype.ext ?_)⟩
    change (y : EuclideanSpace ℝ (Fin n)) - c.toVec + (gridSplit B hB q hq r).1.toVec = y.val
    rw [hc, sub_add_cancel]

/-- Ideal discrete-grid sampler `S_q(B, t, s)` (finite MR07 Lemma 5.7, p. 20). -/
noncomputable def idealGridSample (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    PMF (GridRep B q × intLattice B) :=
  (ZLattice.discreteGaussian (gridLattice n q) s hs t).map (gridSplit B hB q hq)

/-- Characterization of `idealGridSample` as pushing the discrete Gaussian on `G_q` through any
splitting map `r ↦ (c, y)` satisfying `c = (-r) mod P(B)` and `y = r + c`. -/
theorem idealGridSample_eq_map (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n))
    (f : gridLattice n q → GridRep B q × intLattice B)
    (hf_fst : ∀ r, (f r).1.toVec = modParallelepiped B (-r.val))
    (hf_snd : ∀ r, ((f r).2 : EuclideanSpace ℝ (Fin n)) = r.val + (f r).1.toVec) :
    idealGridSample B hB q hq s hs t =
      (ZLattice.discreteGaussian (gridLattice n q) s hs t).map f := by
  unfold idealGridSample
  congr 1
  funext r
  have h1 := GridRep.ext_toVec hq ((gridSplit_fst_toVec B hB q hq r).trans (hf_fst r).symm)
  refine Prod.ext h1 (Subtype.ext ?_)
  change r.val + (gridSplit B hB q hq r).1.toVec = _
  rw [hf_snd, h1]

private theorem idealGridSample_apply (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n))
    (c : GridRep B q) (y : intLattice B) :
    idealGridSample B hB q hq s hs t (c, y) =
      ENNReal.ofReal (gaussianWeight s ((y : EuclideanSpace ℝ (Fin n)) - (t + c.toVec)) /
        gaussianMass (gridLattice n q) s t) := by
  have hbij := gridSplit_bijective B hB q hq
  set r : gridLattice n q := ⟨(y : EuclideanSpace ℝ (Fin n)) - c.toVec,
    Submodule.sub_mem _ (intLattice_le_gridLattice hq B y.property) c.mem_gridLattice⟩
  have hr : gridSplit B hB q hq r = (c, y) := by
    obtain ⟨r', hr'⟩ := hbij.2 (c, y)
    have h2 : r'.val + (gridSplit B hB q hq r').1.toVec = y.val :=
      congrArg (fun p : GridRep B q × intLattice B => (p.2 : EuclideanSpace ℝ (Fin n))) hr'
    rw [congrArg Prod.fst hr'] at h2
    exact (Subtype.ext (eq_sub_of_add_eq h2) : r' = r) ▸ hr'
  have hsub : (r : EuclideanSpace ℝ (Fin n)) - t =
      (y : EuclideanSpace ℝ (Fin n)) - (t + c.toVec) := by
    rw [sub_right_comm, sub_sub]
  rw [idealGridSample, Cslib.Probability.PMF.map_apply_eq_of_unique _ hr fun r' _ hr' =>
    hbij.1 (hr'.trans hr.symm)]
  rw [ZLattice.discreteGaussian_apply, hsub,
    ← ENNReal.ofReal_div_of_pos (gaussianMass_pos _ s hs t)]

/-- Marginal of `idealGridSample` on `GridRep B q` has exact mass proportional to
`gaussianMass (intLattice B) s (t + c.toVec)`. -/
private theorem idealGridSample_fst_apply (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n))
    (c : GridRep B q) :
    ((idealGridSample B hB q hq s hs t).map Prod.fst c).toReal =
      gaussianMass (intLattice B) s (t + c.toVec) / gaussianMass (gridLattice n q) s t := by
  classical
  have hZpos : 0 < gaussianMass (gridLattice n q) s t := gaussianMass_pos _ s hs t
  have hmap : (idealGridSample B hB q hq s hs t).map Prod.fst c =
      ∑' y : intLattice B, idealGridSample B hB q hq s hs t (c, y) := by
    rw [PMF.map_apply, ← (Equiv.sigmaEquivProd _ _).tsum_eq, tsum_sigma',
      tsum_eq_single c (fun c' hc' => by simp [Ne.symm hc'])]
    simp
  rw [hmap]
  simp_rw [idealGridSample_apply]
  have hnn : ∀ y : intLattice B, 0 ≤ gaussianWeight s ((y : EuclideanSpace ℝ (Fin n)) -
      (t + c.toVec)) / gaussianMass (gridLattice n q) s t := fun _ =>
    div_nonneg (gaussianWeight_pos _ _).le hZpos.le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
    ((summable_gaussianWeight (intLattice B) s hs (t + c.toVec)).div_const _),
    ENNReal.toReal_ofReal (tsum_nonneg hnn), tsum_div_const]
  rfl

/-- Exact conditional law `y | c ~ D_{L(B), s, t + c}` (MR07 Lemma 5.7, item 2). -/
theorem idealGridSample_eq_bind_discreteGaussian (s : ℝ) (hs : 0 < s)
    (t : EuclideanSpace ℝ (Fin n)) :
    idealGridSample B hB q hq s hs t =
      ((idealGridSample B hB q hq s hs t).map Prod.fst).bind fun c =>
        (ZLattice.discreteGaussian (intLattice B) s hs (t + c.toVec)).map fun y => (c, y) := by
  ext ⟨c, y⟩
  rw [Cslib.Probability.PMF.bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h => Prod.mk.inj h,
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ c), idealGridSample_fst_apply,
    idealGridSample_apply, ZLattice.discreteGaussian_apply,
    ← ENNReal.ofReal_div_of_pos (gaussianMass_pos _ s hs _)]
  have hMc := gaussianMass_pos (intLattice B) s hs (t + c.toVec)
  have hMq := gaussianMass_pos (gridLattice n q) s hs t
  rw [← ENNReal.ofReal_mul (div_nonneg hMc.le hMq.le)]
  congr 1
  field_simp [hMc.ne', hMq.ne']

/-- Marginal closeness of `c` to uniform on `GridRep B q` (finite MR07 Lemma 5.7, p. 20). -/
theorem idealGridSample_fst_closeTo_uniform {s ε : ℝ} (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) (1 / s) 0 - 1 ≤ ε)
    (t : EuclideanSpace ℝ (Fin n)) :
    CloseTo ((idealGridSample B hB q hq s hs t).map Prod.fst)
      (PMF.uniformOfFintype (GridRep B q)) (ENNReal.ofReal (ε / (2 * (1 - ε)))) := by
  have := isZLattice_intLattice hB
  set M : ℝ := s ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) / covolume (intLattice B)
  have hMpos : 0 < M := div_pos (pow_pos hs _) (covolume_pos (intLattice B) volume)
  set a : GridRep B q → ℝ := fun c => gaussianMass (intLattice B) s (t + c.toVec) / M
  -- Normalize the marginal weights by `M = s^n / det(L(B))` and invoke the Poisson mass bounds.
  have hsumMass : ∑ c : GridRep B q, gaussianMass (intLattice B) s (t + c.toVec) =
      gaussianMass (gridLattice n q) s t := by
    have h1 := ((idealGridSample B hB q hq s hs t).map Prod.fst).tsum_coe
    rw [tsum_fintype] at h1
    ennreal_to_real at h1
    simp_rw [idealGridSample_fst_apply B hB q hq s hs t] at h1
    rw [← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq (gaussianMass_pos (gridLattice n q) s hs t).ne').1 h1
  refine closeTo_uniform_of_mem_Icc _ hε0 hε1 (a := a) (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · have hmem := gaussianMass_mem_Icc_of_dual_mass_le (intLattice B) s hs ε hdual (t + c.toVec)
    exact (le_div_iff₀ hMpos).2 (by simpa [M, mul_comm] using hmem.1)
  · have hmem := gaussianMass_mem_Icc_of_dual_mass_le (intLattice B) s hs ε hdual (t + c.toVec)
    exact (div_le_iff₀ hMpos).2 (by simpa [M, mul_comm] using hmem.2)
  · rw [idealGridSample_fst_apply]
    simp only [a, ← Finset.sum_div, hsumMass, div_div_div_cancel_right₀ hMpos.ne']

end IdealGridSample

end Cslib.Crypto.SIS.MR07
