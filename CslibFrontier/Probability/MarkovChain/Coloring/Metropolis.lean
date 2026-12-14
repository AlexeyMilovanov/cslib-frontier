/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ProperColoring
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Ext
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast

/-!
# Metropolis chain for proper colorings

The Metropolis `q`-coloring chain on a finite graph `G` with `n` vertices and maximum degree `Δ`
([LevinPeres2017], Example 3.5, printed p. 43 / PDF p. 59): at each step, a vertex `w` and a color
`c : Fin q` are chosen uniformly at random; if no neighbor of `w` currently has color `c`, then `w`
is recolored to `c`, and otherwise the coloring is unchanged
(`Cslib.Probability.MarkovChain.metropolisColoring`, with single-site update
`Cslib.Probability.MarkovChain.metropolisColoringStep`).

As in `CslibFrontier.Probability.MarkovChain.Coloring` and [LevinPeres2017], Section 5.4.1 and
Chapter 14, the chain is defined on all colorings `V → Fin q`, proper or not. On every proper
coloring it coincides with the general Metropolis chain (`Cslib.Probability.MarkovChain.metropolis`)
for the symmetric uniform single-site proposal (`Cslib.Probability.MarkovChain.coloringProposal`)
and the uniform target distribution on proper `q`-colorings
(`Cslib.Probability.MarkovChain.metropolisColoring_eq_metropolis`). Detailed balance and
stationarity follow directly from `Cslib.Probability.MarkovChain.isReversible_metropolis`
(`Cslib.Probability.MarkovChain.isReversible_metropolisColoring`,
`Cslib.Probability.MarkovChain.isStationary_metropolisColoring`).

**Rapid mixing** ([LevinPeres2017], Section 5.4.1, Theorem 5.8 eq. (5.18), printed pp. 70–72 /
PDF pp. 86–88, proved via path coupling as in [LevinPeres2017], Section 14.2, Theorem 14.6,
printed p. 203 / PDF p. 219, and Corollary 14.8, printed p. 204 / PDF p. 220). Coupling two
colorings at Hamming distance one (differing at a single vertex `v`) by proposing the same uniformly
random pair `(w, c)` to both chains
(`Cslib.Probability.MarkovChain.exists_coupling_metropolisColoring`):
* at `w = v`, the neighborhoods agree, so every allowed color (at least `q - Δ` choices) coalesces
  to distance `0` and at most `Δ` blocked colors stay at distance `1`;
* at each neighbor `w` of `v` (at most `Δ` vertices), the two acceptance tests can disagree only
  when `c ∈ {x v, y v}` (at most `2` colors), increasing the distance from `1` to `2`;
* at every other vertex `w`, both chains take identical steps and stay at distance `1`.

Averaging over all `n q` pairs `(w, c)` gives one-step Hamming contraction by at most
`1 - (q - 3Δ) / (n q)`. By path coupling (`CslibFrontier.Probability.MarkovChain.PathCoupling`),
whenever `3Δ < q` the mixing time satisfies
`t_mix(ε) ≤ ⌈(q / (q - 3Δ)) n (log n - log ε)⌉`
(`Cslib.Probability.MarkovChain.mixingTime_metropolisColoring_le`).

## Main definitions

* `Cslib.Probability.MarkovChain.metropolisColoringStep`: deterministic accept/reject update for a
  proposed vertex-color pair `(w, c)`.
* `Cslib.Probability.MarkovChain.coloringProposal`: uniform single-site recoloring proposal chain.
* `Cslib.Probability.MarkovChain.metropolisColoring`: the Metropolis `q`-coloring chain
  ([LevinPeres2017], Example 3.5).

## Main results

* `Cslib.Probability.MarkovChain.metropolisColoring_eq_metropolis`: agreement on proper colorings
  with `Cslib.Probability.MarkovChain.metropolis`.
* `Cslib.Probability.MarkovChain.isReversible_metropolisColoring`,
  `Cslib.Probability.MarkovChain.isStationary_metropolisColoring`: detailed balance and
  stationarity for the uniform distribution on proper `q`-colorings.
* `Cslib.Probability.MarkovChain.exists_coupling_metropolisColoring`: one-step identity coupling
  with contraction `1 - (q - 3Δ) / (n q)`.
* `Cslib.Probability.MarkovChain.distToStationary_metropolisColoring_le`,
  `Cslib.Probability.MarkovChain.mixingTime_metropolisColoring_le`: `O(n log n)` mixing for
  `q > 3Δ` ([LevinPeres2017], Theorem 5.8, Theorem 14.6, and Corollary 14.8).

## References

* [LevinPeres2017], Example 3.5 (printed p. 43 / PDF p. 59); Section 5.4.1, Theorem 5.8 eq. (5.18)
  (printed pp. 70–72 / PDF pp. 86–88); Section 14.2, Theorem 14.6 (printed p. 203 / PDF p. 219)
  and Corollary 14.8 (printed p. 204 / PDF p. 220).
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF SimpleGraph Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {q : ℕ} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Metropolis `q`-coloring chain -/

/-- One proposed update of the Metropolis `q`-coloring chain ([LevinPeres2017], Example 3.5):
recolor vertex `w` to `c` if no neighbor of `w` currently has color `c`, and leave `x` unchanged
otherwise. -/
@[expose] def metropolisColoringStep (q : ℕ) (x : V → Fin q) (w : V) (c : Fin q) : V → Fin q :=
  if ∀ u, G.Adj w u → x u ≠ c then Function.update x w c else x

theorem metropolisColoringStep_eq_ite_mem (x : V → Fin q) (w : V) (c : Fin q) :
    metropolisColoringStep G q x w c =
      if c ∈ allowedColors G x w then Function.update x w c else x := by
  simp [metropolisColoringStep, mem_allowedColors]

theorem metropolisColoringStep_of_mem {x : V → Fin q} {w : V} {c : Fin q}
    (hc : c ∈ allowedColors G x w) :
    metropolisColoringStep G q x w c = Function.update x w c := by
  rw [metropolisColoringStep_eq_ite_mem, ite_eq_left hc]

theorem metropolisColoringStep_of_notMem {x : V → Fin q} {w : V} {c : Fin q}
    (hc : c ∉ allowedColors G x w) :
    metropolisColoringStep G q x w c = x := by
  rw [metropolisColoringStep_eq_ite_mem, ite_eq_right hc]

private theorem metropolisColoringStep_eq_update (x : V → Fin q) (w : V) (c : Fin q) :
    metropolisColoringStep G q x w c =
      Function.update x w (if c ∈ allowedColors G x w then c else x w) := by
  rw [metropolisColoringStep_eq_ite_mem]
  split_ifs <;> simp

/-- The uniform single-site recoloring proposal chain on `V → Fin q`: pick a vertex `w` and a
color `c` uniformly at random and propose `Function.update x w c` ([LevinPeres2017],
Example 3.5). -/
noncomputable def coloringProposal (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) [NeZero q] : MarkovChain (V → Fin q) where
  step x := (uniformOfFintype (V × Fin q)).map fun p => Function.update x p.1 p.2

theorem coloringProposal_apply [Nonempty V] (q : ℕ) [NeZero q] (x : V → Fin q) :
    coloringProposal V q x =
      (uniformOfFintype (V × Fin q)).map fun p => Function.update x p.1 p.2 := by
  rfl

/-- **The Metropolis `q`-coloring chain** ([LevinPeres2017], Example 3.5): at each step, pick a
vertex `w` and a color `c` uniformly at random, recolor `w` to `c` if no neighbor of `w` has color
`c`, and otherwise stay at the current coloring. -/
noncomputable def metropolisColoring [Nonempty V] (q : ℕ) [NeZero q] : MarkovChain (V → Fin q) where
  step x := (uniformOfFintype (V × Fin q)).map fun p => metropolisColoringStep G q x p.1 p.2

theorem metropolisColoring_apply [Nonempty V] (q : ℕ) [NeZero q] (x : V → Fin q) :
    metropolisColoring G q x =
      (uniformOfFintype (V × Fin q)).map fun p => metropolisColoringStep G q x p.1 p.2 := by
  rfl

/-! ### Agreement with the general Metropolis construction and reversibility -/

omit [Fintype V] in
private theorem eq_of_update_eq {x y : V → Fin q} {w₀ w : V} {c : Fin q}
    (hw₀ne : x w₀ ≠ y w₀) (hwc : Function.update x w c = y) : (w, c) = (w₀, y w₀) := by
  have hw : w = w₀ := by
    by_contra hne
    exact hw₀ne (by simpa [Function.update_of_ne (Ne.symm hne)] using congrFun hwc w₀)
  subst hw
  exact Prod.ext rfl (by simpa using congrFun hwc w)

/-- Off the diagonal, the single-site proposal chain assigns probability `1 / (n q)` to pairs at
Hamming distance one and `0` to all other states. -/
theorem coloringProposal_apply_of_ne [Nonempty V] [NeZero q] {x y : V → Fin q} (hxy : x ≠ y) :
    coloringProposal V q x y =
      if hammingDist x y = 1 then (Fintype.card (V × Fin q) : ℝ≥0∞)⁻¹ else 0 := by
  rw [coloringProposal_apply]
  split_ifs with h1
  · obtain ⟨w₀, hw₀ne, -⟩ := hammingDist_eq_one_iff.1 h1
    have hupd : Function.update x w₀ (y w₀) = y :=
      update_eq_of_hammingDist_le_one h1.le hw₀ne
    rw [map_apply_eq_of_unique _ (a₀ := (w₀, y w₀)) hupd, uniformOfFintype_apply]
    rintro ⟨w, c⟩ _ hwc
    exact eq_of_update_eq hw₀ne hwc
  · refine map_apply_eq_zero_of_forall_ne _ fun ⟨w, c⟩ _ hwc => h1 ?_
    have hne : x w ≠ c := fun h => hxy (by rw [← hwc, ← h, Function.update_eq_self])
    exact hwc ▸ hammingDist_update_of_ne hne

/-- The uniform single-site recoloring proposal chain is symmetric. -/
theorem coloringProposal_symm [Nonempty V] [NeZero q] (x y : V → Fin q) :
    coloringProposal V q x y = coloringProposal V q y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [coloringProposal_apply_of_ne hxy, coloringProposal_apply_of_ne hxy.symm, hammingDist_comm]

/-- Off the diagonal from a proper coloring `x`, the Metropolis `q`-coloring chain moves to `y`
with probability `1 / (n q)` precisely when `y` is a proper coloring at Hamming distance one from
`x`. -/
theorem metropolisColoring_apply_of_ne [Nonempty V] [NeZero q] {x y : V → Fin q}
    (hx : G.IsProperColoring x) (hxy : x ≠ y) :
    metropolisColoring G q x y =
      if hammingDist x y = 1 ∧ G.IsProperColoring y then
        (Fintype.card (V × Fin q) : ℝ≥0∞)⁻¹ else 0 := by
  rw [metropolisColoring_apply]
  split_ifs with h
  · obtain ⟨h1, hy⟩ := h
    obtain ⟨w₀, hw₀ne, hw₀⟩ := hammingDist_eq_one_iff.1 h1
    have hupd : Function.update x w₀ (y w₀) = y :=
      update_eq_of_hammingDist_le_one h1.le hw₀ne
    have hmem : y w₀ ∈ allowedColors G x w₀ :=
      (mem_allowedColors G).2 fun u hu => by
        rw [hw₀ u (G.ne_of_adj hu).symm]
        exact ((isProperColoring_iff G).1 hy w₀ u hu).symm
    have hstep : metropolisColoringStep G q x w₀ (y w₀) = y := by
      rw [metropolisColoringStep_of_mem G hmem, hupd]
    rw [map_apply_eq_of_unique _ (a₀ := (w₀, y w₀)) hstep, uniformOfFintype_apply]
    rintro ⟨w, c⟩ _ hwc
    rw [metropolisColoringStep_eq_ite_mem] at hwc
    split_ifs at hwc with hc
    · exact eq_of_update_eq hw₀ne hwc
    · exact absurd hwc hxy
  · refine map_apply_eq_zero_of_forall_ne _ fun ⟨w, c⟩ _ hwc => h ?_
    rw [metropolisColoringStep_eq_ite_mem] at hwc
    split_ifs at hwc with hc
    · have hne : x w ≠ c := fun heq => hxy (by rw [← hwc, ← heq, Function.update_eq_self])
      exact ⟨hwc ▸ hammingDist_update_of_ne hne, hwc ▸ hx.update_of_mem hc⟩
    · exact absurd hwc hxy

/-- On every proper coloring `x`, one step of `metropolisColoring` agrees with the general
Metropolis chain (`Cslib.Probability.MarkovChain.metropolis`) for `coloringProposal` and target
distribution `uniformOfFinset (G.properColorings q) hne` ([LevinPeres2017], Example 3.5). -/
theorem metropolisColoring_eq_metropolis [Nonempty V] [NeZero q]
    (hne : (G.properColorings q).Nonempty) {x : V → Fin q} (hx : G.IsProperColoring x) :
    metropolisColoring G q x =
      metropolis (coloringProposal V q) (uniformOfFinset (G.properColorings q) hne) x := by
  refine ext_of_forall_ne x fun y hyx => ?_
  have hxy : x ≠ y := hyx.symm
  rw [metropolisColoring_apply_of_ne G hx hxy, metropolis_apply_of_ne _ _ hxy]
  by_cases h1 : hammingDist x y = 1
  · have hpos : coloringProposal V q x y ≠ 0 := by
      rw [coloringProposal_apply_of_ne hxy, ite_eq_left h1]
      exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    rw [metropolisRatio_of_symm _ _ (coloringProposal_symm x y) hpos,
      coloringProposal_apply_of_ne hxy, ite_eq_left h1]
    have hxπ : uniformOfFinset (G.properColorings q) hne x ≠ 0 :=
      (PMF.mem_support_iff _ _).1 ((mem_support_uniformOfFinset_iff hne x).2
        ((mem_properColorings G).2 hx))
    by_cases hy : G.IsProperColoring y
    · have hπeq : uniformOfFinset (G.properColorings q) hne y =
          uniformOfFinset (G.properColorings q) hne x := by
        simp [uniformOfFinset_apply, mem_properColorings, hx, hy]
      rw [ite_eq_left ⟨h1, hy⟩, hπeq, ENNReal.div_self hxπ (PMF.apply_ne_top _ _), min_self,
        mul_one]
    · have hy0 : uniformOfFinset (G.properColorings q) hne y = 0 := by
        simp [uniformOfFinset_apply, mem_properColorings, hy]
      rw [ite_eq_right (fun h => hy h.2), hy0, ENNReal.zero_div, min_eq_left zero_le_one, mul_zero]
  · rw [ite_eq_right (fun h => h1 h.1), coloringProposal_apply_of_ne hxy, ite_eq_right h1,
      zero_mul]

/-- **Reversibility** ([LevinPeres2017], Example 3.5): the Metropolis `q`-coloring chain is
reversible with respect to the uniform distribution on proper `q`-colorings. -/
theorem isReversible_metropolisColoring [Nonempty V] [NeZero q]
    (hne : (G.properColorings q).Nonempty) :
    (metropolisColoring G q).IsReversible (uniformOfFinset (G.properColorings q) hne) := by
  intro x y
  have h (z w : V → Fin q) :
      uniformOfFinset (G.properColorings q) hne z * metropolisColoring G q z w =
        uniformOfFinset (G.properColorings q) hne z *
          metropolis (coloringProposal V q) (uniformOfFinset (G.properColorings q) hne) z w := by
    by_cases hz : G.IsProperColoring z
    · rw [metropolisColoring_eq_metropolis G hne hz]
    · simp [uniformOfFinset_apply, mem_properColorings, hz]
  rw [h x y, h y x]
  exact isReversible_metropolis (coloringProposal V q) (uniformOfFinset (G.properColorings q) hne)
    x y

/-- The uniform distribution on proper `q`-colorings is stationary for the Metropolis `q`-coloring
chain. -/
theorem isStationary_metropolisColoring [Nonempty V] [NeZero q]
    (hne : (G.properColorings q).Nonempty) :
    (metropolisColoring G q).IsStationary (uniformOfFinset (G.properColorings q) hne) :=
  (isReversible_metropolisColoring G hne).isStationary

/-! ### Path coupling and rapid mixing -/

/-- **One-step contraction for the Metropolis `q`-coloring chain** ([LevinPeres2017], Theorem 5.8
and Section 14.2): under the identity coupling of the proposed vertex-color pair `(w, c)`, two
colorings at Hamming distance one contract in expectation by at most
`1 - (q - 3Δ) / (n q)`. -/
theorem exists_coupling_metropolisColoring [Nonempty V] [NeZero q] {x y : V → Fin q}
    (hxy : hammingDist x y = 1) :
    ∃ ω : PMF ((V → Fin q) × (V → Fin q)),
      ω.map Prod.fst = metropolisColoring G q x ∧
      ω.map Prod.snd = metropolisColoring G q y ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - ((q : ℝ) - 3 * G.maxDegree) / (Fintype.card V * q)) * (hammingDist x y : ℝ) := by
  obtain ⟨v, hvne, hv⟩ := hammingDist_eq_one_iff.1 hxy
  refine ⟨(uniformOfFintype (V × Fin q)).map fun p =>
      (metropolisColoringStep G q x p.1 p.2, metropolisColoringStep G q y p.1 p.2),
    (PMF.map_comp ..), (PMF.map_comp ..), ?_⟩
  rw [hxy, Nat.cast_one, mul_one, sum_map_mul]
  have hpt (w : V) (c : Fin q) :
      (hammingDist (metropolisColoringStep G q x w c)
          (metropolisColoringStep G q y w c) : ℝ) ≤
        (1 - if w = v then (1 : ℝ) else 0) +
          (if w = v ∧ c ∈ (G.neighborFinset v).image x then 1 else 0) +
          if G.Adj v w ∧ c ∈ ({x v, y v} : Finset (Fin q)) then 1 else 0 := by
    rw [metropolisColoringStep_eq_update, metropolisColoringStep_eq_update]
    set a := if c ∈ allowedColors G x w then c else x w
    set b := if c ∈ allowedColors G y w then c else y w
    have hxw : x w ≠ y w ↔ w = v :=
      ⟨fun h => by_contra fun hwv => h (hv w hwv), fun h => h ▸ hvne⟩
    have hu := hxy ▸ hammingDist_update_update x y w a b
    simp only [hxw] at hu
    have h1 : (if a ≠ b then (1 : ℝ) else 0) ≤
        (if w = v ∧ c ∈ (G.neighborFinset v).image x then 1 else 0) +
          if G.Adj v w ∧ c ∈ ({x v, y v} : Finset (Fin q)) then 1 else 0 := by
      split_ifs with hne h1 h2 h2
      all_goals norm_num
      have hiff : c ∈ allowedColors G x w ↔ c ∈ allowedColors G y w := by
        simp only [mem_allowedColors]
        refine forall_congr' fun u => imp_congr_right fun hwu => ?_
        rcases eq_or_ne u v with rfl | huv
        · exact iff_of_true (fun h => h2 ⟨hwu.symm, by simp [h]⟩)
            (fun h => h2 ⟨hwu.symm, by simp [h]⟩)
        · rw [hv u huv]
      rcases eq_or_ne w v with rfl | hwv
      · exact absurd (by simp [a, b, ← hiff, show c ∈ allowedColors G x w by
          simpa [mem_allowedColors, SimpleGraph.mem_neighborFinset] using h1]) hne
      · exact absurd (by simp [a, b, hiff, hv w hwv]) hne
    cast_linarith only [hu, h1]
  have hnq : (0 : ℝ) < (Fintype.card V : ℝ) * q :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (NeZero.pos q))
  simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  ennreal_to_real
  simp only [Nat.cast_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
  calc ((Fintype.card V : ℝ) * q)⁻¹ * _
      ≤ ((Fintype.card V : ℝ) * q)⁻¹ *
          ((Fintype.card V : ℝ) * q - ((q : ℝ) - 3 * G.maxDegree)) := by
        refine mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun c _ => hpt w c).trans ?_)
          (inv_nonneg.2 hnq.le)
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel,
          Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_filter,
          ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
        have himg : (((G.neighborFinset v).image x).card : ℝ) ≤ G.maxDegree :=
          mod_cast Finset.card_image_le.trans (G.degree_le_maxDegree v)
        have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := mod_cast G.degree_le_maxDegree v
        have hcard : (({x v, y v} : Finset (Fin q)).card : ℝ) ≤ 2 :=
          mod_cast (Finset.card_insert_le _ _).trans (by simp)
        nlinarith
    _ = 1 - ((q : ℝ) - 3 * G.maxDegree) / (Fintype.card V * q) := by
        rw [inv_mul_eq_div, sub_div, div_self hnq.ne']

/-- **Path coupling bound for the Metropolis `q`-coloring chain** ([LevinPeres2017], Theorem 5.8
and Corollary 14.8): `d(t) ≤ (1 - (q - 3Δ) / (n q)) ^ t n`. -/
theorem distToStationary_metropolisColoring_le [Nonempty V] [NeZero q]
    (hne : (G.properColorings q).Nonempty) (t : ℕ) :
    (metropolisColoring G q).distToStationary (uniformOfFinset (G.properColorings q) hne) t ≤
      (1 - ((q : ℝ) - 3 * G.maxDegree) / (Fintype.card V * q)) ^ t * Fintype.card V := by
  have hn : (1 : ℝ) ≤ Fintype.card V := mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hκ : 0 ≤ 1 - ((q : ℝ) - 3 * G.maxDegree) / (Fintype.card V * q) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]
  exact (isStationary_metropolisColoring G hne).distToStationary_le_of_pathCoupling
    (isPathMetric_hammingDist (β := fun _ : V => Fin q)) hκ
    (fun _ _ hxy => exists_coupling_metropolisColoring G hxy)
    (fun _ _ => mod_cast hammingDist_le_card_fintype) t

/-- **Rapid mixing of the Metropolis `q`-coloring chain** ([LevinPeres2017], Theorem 5.8,
Theorem 14.6, and Corollary 14.8): for a graph with `n` vertices and maximum degree `Δ`, if
`3Δ < q` then `t_mix(ε) ≤ ⌈(q / (q - 3Δ)) n (log n - log ε)⌉`. -/
theorem mixingTime_metropolisColoring_le [Nonempty V] [NeZero q] (hq : 3 * G.maxDegree < q)
    (hne : (G.properColorings q).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (metropolisColoring G q).mixingTime (uniformOfFinset (G.properColorings q) hne) ε ≤
      (⌈((q : ℝ) / ((q : ℝ) - 3 * (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
        (Real.log (Fintype.card V) - Real.log ε)⌉₊ : ℕ) := by
  have hn : (1 : ℝ) ≤ Fintype.card V := mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hgap : (0 : ℝ) < (q : ℝ) - 3 * G.maxDegree := by cast_linarith
  set α : ℝ := ((q : ℝ) - 3 * G.maxDegree) / (Fintype.card V * q) with hα_def
  have hα : 0 < α := by positivity
  have hκ : 0 ≤ 1 - α := by
    rw [sub_nonneg, hα_def, div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree]
  have heq : ((q : ℝ) / ((q : ℝ) - 3 * (G.maxDegree : ℝ))) * (Fintype.card V : ℝ) *
      (Real.log (Fintype.card V) - Real.log ε) =
      (Real.log (Fintype.card V) - Real.log ε) / α := by
    rw [hα_def]
    field_simp
  rw [heq]
  exact (isStationary_metropolisColoring G hne).mixingTime_le_of_pathCoupling
    (isPathMetric_hammingDist (β := fun _ : V => Fin q)) (κ := 1 - α)
    (D := (Fintype.card V : ℝ)) hκ hα
    (by linarith [Real.add_one_le_exp (-α)])
    (fun _ _ hxy => exists_coupling_metropolisColoring G hxy)
    (by linarith) (fun _ _ => mod_cast hammingDist_le_card_fintype) hε

/-! ### Concrete checks on `K₂` -/

-- On `K₂` from `(0, 1)`, recoloring vertex `0` to `2` is accepted while recoloring `0` to `1`
-- (the color of neighbor `1`) is rejected.
private example :
    let K2 : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let x0 : Fin 2 → Fin 4 := fun i => Fin.castLE (by decide) i
    metropolisColoringStep K2 4 x0 0 2 0 = 2 ∧ metropolisColoringStep K2 4 x0 0 1 = x0 := by
  decide

-- On `K₂` (`n = 2`, `Δ = 1`) with `q = 4` (`3 * 1 < 4`), contraction is `7 / 8 < 1` and
-- `t_mix(1 / 4) ≤ ⌈8 * (log 2 - log (1 / 4))⌉₊`.
private example (t : ℕ) :
    let K2 : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let x0 : Fin 2 → Fin 4 := fun i => Fin.castLE (by decide) i
    let hne : (K2.properColorings 4).Nonempty := ⟨x0, (mem_properColorings K2).2 (by decide)⟩
    (metropolisColoring K2 4).distToStationary (uniformOfFinset (K2.properColorings 4) hne) t ≤
        ((7 : ℝ) / 8) ^ t * 2 ∧
      (metropolisColoring K2 4).mixingTime (uniformOfFinset (K2.properColorings 4) hne) (1 / 4) ≤
        (⌈(8 : ℝ) * (Real.log 2 - Real.log (1 / 4))⌉₊ : ℕ) := by
  intro K2 x0 hne
  have hΔ : K2.maxDegree = 1 := by decide
  refine ⟨?_, ?_⟩
  · have h := distToStationary_metropolisColoring_le K2 hne t
    rw [hΔ, Fintype.card_fin] at h
    convert h using 1
    norm_num
  · have h := mixingTime_metropolisColoring_le K2 (by omega) hne
      (show (0 : ℝ) < 1 / 4 by norm_num)
    rw [hΔ, Fintype.card_fin] at h
    convert h using 2
    norm_num

end Cslib.Probability.MarkovChain
