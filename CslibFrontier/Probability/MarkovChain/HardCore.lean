/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepCount
public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.MarkovChain.PathCoupling
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.StatisticalDistance.ClosedForm

/-!
# Glauber dynamics for the hard-core model

The hard-core model on a finite simple graph `G = (V, E)` at fugacity `lam ≥ 0`
([LevinPeres2017], Section 3.3.4, pp. 43–44) assigns each spin configuration `x : V → Bool`
unnormalized weight `lam ^ |{v | x v = true}|` when `{v | x v = true}` is an independent set of
`G` and `0` otherwise (`Cslib.Probability.MarkovChain.hardCoreWeight`). Summing over all
configurations yields the hard-core partition function `Z(G, lam)`
(`Cslib.Probability.MarkovChain.hardCorePartitionFn`), which is strictly positive for all
`lam ≥ 0` (witnessed by the empty independent set `fun _ => false` of weight `1`) and equals
`G.indepSetCount` at `lam = 1`
(`Cslib.Probability.MarkovChain.hardCorePartitionFn_one_eq_indepSetCount`). Normalizing gives the
hard-core Gibbs distribution `hardCoreGibbs G lam hlam` on the ambient space `V → Bool`.

**Glauber dynamics and reversibility** ([LevinPeres2017], Section 3.3.4, pp. 43–44, and
Exercise 3.2, p. 45). As in `CslibFrontier.Probability.MarkovChain.Coloring`, the single-site
heat-bath dynamics runs on all of `V → Bool`: at each step a vertex `w` is chosen uniformly at
random; if all neighbors of `w` are unoccupied (`false`), `w` is set to `true` with probability
`lam / (1 + lam)` and `false` with probability `1 / (1 + lam)`, and otherwise `w` is forced to
`false` (`Cslib.Probability.MarkovChain.hardCoreUpdate`,
`Cslib.Probability.MarkovChain.glauberHardCore`). Detailed balance holds across all of `V → Bool`
(`Cslib.Probability.MarkovChain.isReversible_glauberHardCore`), so the hard-core Gibbs
distribution is stationary (`Cslib.Probability.MarkovChain.isStationary_glauberHardCore`).

**Path coupling and rapid mixing** ([LevinPeres2017], Section 5.4.2, Theorem 5.9, pp. 72–73,
proved via path coupling, Theorem 14.6, p. 203, and Corollary 14.8, p. 204). Two configurations
`x, y : V → Bool` at Hamming distance one differ at a unique vertex `v`. Coupling the single-site
updates at each uniformly chosen vertex `w` via an optimal coupling of the two Boolean site laws
leaves the updated laws identical whenever `¬ G.Adj v w` (in particular at `w = v`, where the
disagreement vanishes), and at statistical distance at most `lam / (1 + lam)` when `G.Adj v w`
(`Cslib.Probability.MarkovChain.exists_coupling_glauberHardCore`). Hence for `n = |V|` and
maximum degree `Δ = G.maxDegree`,
`d(t) ≤ (1 - (1 + lam - Δ * lam) / (1 + lam) / n) ^ t * n`
(`Cslib.Probability.MarkovChain.distToStationary_glauberHardCore_le`). Under the Dobrushin /
path-coupling uniqueness condition `Δ * lam < 1 + lam` (equivalently `lam < (Δ - 1)⁻¹` when
`Δ ≥ 2`, strictly stronger than the tree uniqueness threshold for `Δ ≥ 3`, and unconditional for
`Δ ≤ 1`),
`t_mix(ε) ≤ ⌈((1 + lam) / (1 + lam - Δ * lam)) * n * (log n - log ε)⌉₊`
(`Cslib.Probability.MarkovChain.mixingTime_glauberHardCore_le`). Relative to the printed statement
of [LevinPeres2017], Theorem 5.9 (p. 72), this formalization makes three deliberate adjustments:
(1) running on the ambient state space `V → Bool` strengthens the mixing-time upper bound over
valid independent sets (since valid configurations are closed under `hardCoreUpdate` and the
supremum in `distToStationary` ranges over all of `V → Bool`); (2) writing the contraction
hypothesis as `Δ * lam < 1 + lam` handles `Δ ≤ 1` without `Δ - 1` subtraction or division
degenerate cases; and (3) taking the ceiling `⌈…⌉₊` matches Corollary 14.8 (p. 204) and corrects
p. 72's printed unceiled formula.

## Main definitions

* `Cslib.Probability.MarkovChain.hardCoreWeight`: unnormalized hard-core weight on `V → Bool`.
* `Cslib.Probability.MarkovChain.hardCorePartitionFn`: the hard-core partition function.
* `Cslib.Probability.MarkovChain.hardCoreGibbs`: the hard-core Gibbs distribution.
* `Cslib.Probability.MarkovChain.hardCoreUpdate`: single-site heat-bath update at a vertex.
* `Cslib.Probability.MarkovChain.glauberHardCore`: Glauber dynamics for the hard-core model.

## Main results

* `Cslib.Probability.MarkovChain.hardCorePartitionFn_pos`: positivity of `Z(G, lam)` for `lam ≥ 0`.
* `Cslib.Probability.MarkovChain.hardCorePartitionFn_one_eq_indepSetCount`: `Z(G, 1) = i(G)`.
* `Cslib.Probability.MarkovChain.isReversible_glauberHardCore`,
  `Cslib.Probability.MarkovChain.isStationary_glauberHardCore`: reversibility and stationarity
  ([LevinPeres2017], Section 3.3.4, pp. 43–44, and Exercise 3.2, p. 45).
* `Cslib.Probability.MarkovChain.exists_coupling_glauberHardCore`: one-step path-coupling
  contraction in Hamming distance.
* `Cslib.Probability.MarkovChain.distToStationary_glauberHardCore_le`,
  `Cslib.Probability.MarkovChain.mixingTime_glauberHardCore_le`: rapid mixing under the Dobrushin
  / path-coupling uniqueness condition `Δ * lam < 1 + lam` ([LevinPeres2017], Section 5.4.2,
  Theorem 5.9, pp. 72–73, via Theorem 14.6, p. 203, and Corollary 14.8, p. 204).

## References

* [LevinPeres2017], Section 3.3.4 (printed pp. 43–44 / PDF pp. 59–60), Exercise 3.2 (printed p. 45
  / PDF p. 61), Section 5.4.2 Theorem 5.9 (printed pp. 72–73 / PDF pp. 88–89), Theorem 14.6
  (printed p. 203 / PDF p. 219), and Corollary 14.8 (printed p. 204 / PDF p. 220).
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Cslib.Probability.PMF SimpleGraph

section Weight

variable {V : Type*} (G : SimpleGraph V)

private theorem isIndepSet_setOf_eq_true_iff (x : V → Bool) :
    G.IsIndepSet {v | x v = true} ↔ ∀ u w, G.Adj u w → ¬(x u = true ∧ x w = true) :=
  ⟨fun h _ _ hadj ⟨hu, hw⟩ => h hu hw (G.ne_of_adj hadj) hadj,
    fun h u hu w hw _ hadj => h u w hadj ⟨hu, hw⟩⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- The unnormalized hard-core weight of a spin configuration `x : V → Bool` at fugacity `lam`:
`lam ^ |{v | x v = true}|` when `{v | x v = true}` is an independent set of `G`, and `0`
otherwise ([LevinPeres2017], Section 3.3.4, pp. 43–44). -/
@[expose] noncomputable def hardCoreWeight (lam : ℝ) (x : V → Bool) : ℝ :=
  if ∀ u w, G.Adj u w → ¬(x u = true ∧ x w = true) then
    lam ^ Fintype.card {v | x v = true}
  else 0

/-- On an independent set, the hard-core weight is `lam ^ |{v | x v = true}|`. -/
theorem hardCoreWeight_of_isIndepSet {lam : ℝ} {x : V → Bool}
    (hx : G.IsIndepSet {v | x v = true}) :
    hardCoreWeight G lam x = lam ^ Fintype.card {v | x v = true} := by
  rw [hardCoreWeight, ite_eq_left ((isIndepSet_setOf_eq_true_iff G x).1 hx)]

/-- A configuration with two adjacent `true` vertices has hard-core weight `0`. -/
theorem hardCoreWeight_of_not_isIndepSet {lam : ℝ} {x : V → Bool}
    (hx : ¬ G.IsIndepSet {v | x v = true}) :
    hardCoreWeight G lam x = 0 := by
  rw [hardCoreWeight, ite_eq_right (mt (isIndepSet_setOf_eq_true_iff G x).2 hx)]

/-- Hard-core weights are nonnegative whenever `lam ≥ 0`. -/
theorem hardCoreWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : V → Bool) :
    0 ≤ hardCoreWeight G lam x := by
  unfold hardCoreWeight
  split_ifs
  · exact pow_nonneg hlam _
  · exact le_rfl

/-- The all-`false` configuration (empty independent set) always has hard-core weight `1`. -/
@[simp] theorem hardCoreWeight_false (lam : ℝ) :
    hardCoreWeight G lam (fun _ => false) = 1 := by
  rw [hardCoreWeight, ite_eq_left (by simp)]
  have hcard : Fintype.card {v : V | (fun _ : V => false) v = true} = 0 := by
    simp
  rw [hcard, pow_zero]

end Weight

/-! ### Partition function and Gibbs distribution -/

section Gibbs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The hard-core partition function `Z(G, lam) = ∑ x, hardCoreWeight G lam x`
([LevinPeres2017], Section 3.3.4, pp. 43–44). -/
noncomputable def hardCorePartitionFn (lam : ℝ) : ℝ :=
  ∑ x : V → Bool, hardCoreWeight G lam x

theorem hardCorePartitionFn_eq (lam : ℝ) :
    hardCorePartitionFn G lam = ∑ x : V → Bool, hardCoreWeight G lam x := by
  rfl

/-- The hard-core partition function is strictly positive for all `lam ≥ 0`, witnessed by the
all-`false` configuration of weight `1`. -/
theorem hardCorePartitionFn_pos {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < hardCorePartitionFn G lam := by
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = hardCoreWeight G lam (fun _ => false) := (hardCoreWeight_false G lam).symm
    _ ≤ hardCorePartitionFn G lam :=
      Finset.single_le_sum (fun x _ => hardCoreWeight_nonneg G hlam x) (Finset.mem_univ _)

/-- At fugacity `lam = 1`, the hard-core partition function equals `G.indepSetCount`. -/
theorem hardCorePartitionFn_one_eq_indepSetCount :
    hardCorePartitionFn G 1 = (G.indepSetCount : ℝ) := by
  classical
  have hsum : hardCorePartitionFn G 1 =
      ((Finset.univ.filter fun x : V → Bool =>
        ∀ u w, G.Adj u w → ¬(x u = true ∧ x w = true)).card : ℝ) := by
    rw [hardCorePartitionFn, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold hardCoreWeight
    split_ifs <;> simp
  rw [hsum]
  congr 1
  rw [← Set.ncard_coe_finset, ← G.ncard_indepIndicator_eq_indepSetCount]
  congr 1
  ext x
  simp

/-- The hard-core Gibbs distribution on `V → Bool` at fugacity `lam ≥ 0`
([LevinPeres2017], Section 3.3.4, pp. 43–44): configuration `x` has probability
`hardCoreWeight G lam x / hardCorePartitionFn G lam`. -/
noncomputable def hardCoreGibbs (lam : ℝ) (hlam : 0 ≤ lam) : PMF (V → Bool) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (hardCoreWeight G lam x / hardCorePartitionFn G lam)) (by
    have hZ := hardCorePartitionFn_pos G hlam
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => div_nonneg (hardCoreWeight_nonneg G hlam x) hZ.le),
      ← Finset.sum_div, ← hardCorePartitionFn, div_self hZ.ne', ENNReal.ofReal_one])

theorem hardCoreGibbs_apply (lam : ℝ) (hlam : 0 ≤ lam) (x : V → Bool) :
    hardCoreGibbs G lam hlam x =
      ENNReal.ofReal (hardCoreWeight G lam x / hardCorePartitionFn G lam) := by
  rw [hardCoreGibbs, PMF.ofFintype_apply]

theorem hardCoreGibbs_apply_toReal (lam : ℝ) (hlam : 0 ≤ lam) (x : V → Bool) :
    (hardCoreGibbs G lam hlam x).toReal =
      hardCoreWeight G lam x / hardCorePartitionFn G lam := by
  rw [hardCoreGibbs_apply,
    ENNReal.toReal_ofReal (div_nonneg (hardCoreWeight_nonneg G hlam x)
      (hardCorePartitionFn_pos G hlam).le)]

/-! ### Glauber dynamics and reversibility -/

private noncomputable def hardCoreProb (lam : ℝ) (hlam : 0 ≤ lam) : unitInterval :=
  ⟨lam / (1 + lam), div_nonneg hlam (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private noncomputable def hardCoreSiteCoin (lam : ℝ) (hlam : 0 ≤ lam)
    (x : V → Bool) (w : V) : PMF Bool :=
  if ∀ u, G.Adj w u → x u = false then
    PMF.coin (hardCoreProb lam hlam)
  else
    PMF.pure false

/-- Single-site heat-bath update at vertex `w` for the hard-core model at fugacity `lam ≥ 0`
([LevinPeres2017], Section 3.3.4, pp. 43–44): if every neighbor of `w` is `false`, draw the new
spin of `w` from `Bernoulli(lam / (1 + lam))`; otherwise set `w` to `false`. -/
noncomputable def hardCoreUpdate (lam : ℝ) (hlam : 0 ≤ lam)
    (x : V → Bool) (w : V) : PMF (V → Bool) :=
  (hardCoreSiteCoin G lam hlam x w).map (Function.update x w)

private theorem hardCoreUpdate_apply_eq_siteCoin (lam : ℝ) (hlam : 0 ≤ lam)
    (x : V → Bool) (w : V) (y : V → Bool) :
    hardCoreUpdate G lam hlam x w y =
      if Function.update x w (y w) = y then hardCoreSiteCoin G lam hlam x w (y w) else 0 := by
  rw [hardCoreUpdate, PMF.map_apply, tsum_eq_single (y w)]
  · by_cases h : Function.update x w (y w) = y <;> simp [h, Ne.symm]
  · intro b hb
    exact ite_eq_right fun hyb => hb (by rw [hyb, Function.update_self])

/-- Exact transition probabilities of a single-site hard-core heat-bath update. -/
theorem hardCoreUpdate_apply (lam : ℝ) (hlam : 0 ≤ lam)
    (x : V → Bool) (w : V) (y : V → Bool) :
    hardCoreUpdate G lam hlam x w y =
      if Function.update x w (y w) = y then
        if ∀ u, G.Adj w u → x u = false then
          ENNReal.ofReal (if y w then lam / (1 + lam) else 1 / (1 + lam))
        else if y w = false then 1 else 0
      else 0 := by
  rw [hardCoreUpdate_apply_eq_siteCoin]
  by_cases hxy : Function.update x w (y w) = y
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    unfold hardCoreSiteCoin
    by_cases hfree : ∀ u, G.Adj w u → x u = false
    · rw [ite_eq_left hfree, ite_eq_left hfree, PMF.coin_apply]
      cases hyw : y w
      · have hsub : 1 - lam / (1 + lam) = 1 / (1 + lam) := by
          have hpos : (1 : ℝ) + lam ≠ 0 := by linarith
          field_simp
          ring
        simp [hardCoreProb, hsub]
      · simp [hardCoreProb]
    · rw [ite_eq_right hfree, ite_eq_right hfree, PMF.pure_apply]
      cases y w <;> simp
  · simp [hxy]

/-- **Glauber dynamics for the hard-core model** ([LevinPeres2017], Section 3.3.4, pp. 43–44):
choose a vertex uniformly at random and update its spin with `hardCoreUpdate`. -/
noncomputable def glauberHardCore [Nonempty V] (lam : ℝ) (hlam : 0 ≤ lam) :
    MarkovChain (V → Bool) where
  step x := (uniformOfFintype V).bind (hardCoreUpdate G lam hlam x)

theorem glauberHardCore_apply [Nonempty V] (lam : ℝ) (hlam : 0 ≤ lam) (x : V → Bool) :
    glauberHardCore G lam hlam x = (uniformOfFintype V).bind (hardCoreUpdate G lam hlam x) := by
  rfl

/-- Flipping an isolated-from-occupied vertex `w` from `false` to `true` multiplies the hard-core
weight by `lam`, including when both configurations have weight `0`. -/
private theorem hardCoreWeight_update_true_eq_mul_update_false (lam : ℝ) (x : V → Bool) (w : V)
    (hfree : ∀ u, G.Adj w u → x u = false) :
    hardCoreWeight G lam (Function.update x w true) =
      lam * hardCoreWeight G lam (Function.update x w false) := by
  set x0 := Function.update x w false
  set x1 := Function.update x w true
  have h01 (v : V) (hv : x0 v = true) : x1 v = true := by
    have hvw : v ≠ w := fun h => by simp [x0, h] at hv
    simpa [x0, x1, hvw] using hv
  have hnbr {u : V} (hu : G.Adj w u) (hx1 : x1 u = true) : False := by
    have hxu : x u = true := by simpa [x1, (G.ne_of_adj hu).symm] using hx1
    exact Bool.false_ne_true ((hfree u hu).symm.trans hxu)
  have hind : (∀ u z, G.Adj u z → ¬(x1 u = true ∧ x1 z = true)) ↔
      (∀ u z, G.Adj u z → ¬(x0 u = true ∧ x0 z = true)) := by
    refine ⟨fun h u z hadj ⟨hu, hz⟩ => h u z hadj ⟨h01 u hu, h01 z hz⟩,
      fun h u z hadj ⟨hu, hz⟩ => ?_⟩
    rcases eq_or_ne u w with rfl | huw
    · exact hnbr hadj hz
    rcases eq_or_ne z w with rfl | hzw
    · exact hnbr hadj.symm hu
    exact h u z hadj ⟨by simpa [x0, x1, huw] using hu, by simpa [x0, x1, hzw] using hz⟩
  have hcard : Fintype.card {v | x1 v = true} = Fintype.card {v | x0 v = true} + 1 := by
    simp only [Fintype.card_subtype, Set.mem_ofPred_eq]
    have hset : (Finset.univ.filter fun v => x1 v = true) =
        insert w (Finset.univ.filter fun v => x0 v = true) := by
      ext v
      rcases eq_or_ne v w with rfl | hv <;> simp [x0, x1, *]
    rw [hset, Finset.card_insert_of_notMem (by simp [x0])]
  unfold hardCoreWeight
  by_cases h0 : ∀ u z, G.Adj u z → ¬(x0 u = true ∧ x0 z = true)
  · rw [ite_eq_left (hind.2 h0), ite_eq_left h0, hcard, pow_succ']
  · rw [ite_eq_right (mt hind.1 h0), ite_eq_right h0, mul_zero]

private theorem hardCoreUpdate_balance_false_true (lam : ℝ) (hlam : 0 ≤ lam) (w : V)
    {x y : V → Bool} (hxy : Function.update x w (y w) = y)
    (hx : x w = false) (hy : y w = true) :
    hardCoreGibbs G lam hlam x * hardCoreUpdate G lam hlam x w y =
      hardCoreGibbs G lam hlam y * hardCoreUpdate G lam hlam y w x := by
  have hyx : Function.update y w (x w) = x := by
    rw [← hxy, Function.update_idem, Function.update_eq_self]
  have hnbr : ∀ u, G.Adj w u → y u = x u := fun u hu => by
    rw [← hxy, Function.update_of_ne (G.ne_of_adj hu).symm]
  have hfree_iff : (∀ u, G.Adj w u → x u = false) ↔ (∀ u, G.Adj w u → y u = false) :=
    forall₂_congr fun u hu => by rw [hnbr u hu]
  rw [hardCoreUpdate_apply, hardCoreUpdate_apply, ite_eq_left hxy, ite_eq_left hyx]
  by_cases hfree : ∀ u, G.Adj w u → x u = false
  · have hwy : hardCoreWeight G lam y = lam * hardCoreWeight G lam x := by
      have hx0 : Function.update x w false = x := by rw [← hx, Function.update_eq_self]
      have hy1 : Function.update x w true = y := by rw [← hy, hxy]
      rw [← hy1, hardCoreWeight_update_true_eq_mul_update_false G lam x w hfree, hx0]
    have hZ := (hardCorePartitionFn_pos G hlam).le
    rw [ite_eq_left hfree, ite_eq_left (hfree_iff.1 hfree), hx, hy,
      hardCoreGibbs_apply, hardCoreGibbs_apply]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_mul (div_nonneg (hardCoreWeight_nonneg G hlam x) hZ),
      ← ENNReal.ofReal_mul (div_nonneg (hardCoreWeight_nonneg G hlam y) hZ), hwy]
    congr 1
    ring
  · rw [ite_eq_right hfree, ite_eq_right (mt hfree_iff.2 hfree)]
    push Not at hfree
    obtain ⟨u, hu, hxu⟩ := hfree
    have hwy : hardCoreWeight G lam y = 0 := by
      rw [hardCoreWeight, ite_eq_right (fun h =>
        h w u hu ⟨hy, hnbr u hu ▸ Bool.eq_true_of_not_eq_false hxu⟩)]
    simp [hx, hy, hardCoreGibbs_apply, hwy]

private theorem hardCoreUpdate_balance (lam : ℝ) (hlam : 0 ≤ lam) (w : V) (x y : V → Bool) :
    hardCoreGibbs G lam hlam x * hardCoreUpdate G lam hlam x w y =
      hardCoreGibbs G lam hlam y * hardCoreUpdate G lam hlam y w x := by
  by_cases hxy : Function.update x w (y w) = y
  · have hyx : Function.update y w (x w) = x := by
      rw [← hxy, Function.update_idem, Function.update_eq_self]
    cases hx : x w <;> cases hy : y w
    · have : x = y := by rw [← hxy, hy, ← hx, Function.update_eq_self]
      rw [this]
    · exact hardCoreUpdate_balance_false_true G lam hlam w hxy hx hy
    · exact (hardCoreUpdate_balance_false_true G lam hlam w hyx hy hx).symm
    · have : x = y := by rw [← hxy, hy, ← hx, Function.update_eq_self]
      rw [this]
  · have hyx : Function.update y w (x w) ≠ x := fun h =>
      hxy (by rw [← h, Function.update_idem, Function.update_eq_self])
    simp [hardCoreUpdate_apply, hxy, hyx]

/-- **Reversibility** ([LevinPeres2017], Section 3.3.4, pp. 43–44, and Exercise 3.2, p. 45):
Glauber dynamics for the hard-core model is reversible with respect to
`hardCoreGibbs G lam hlam`. -/
theorem isReversible_glauberHardCore [Nonempty V] (lam : ℝ) (hlam : 0 ≤ lam) :
    (glauberHardCore G lam hlam).IsReversible (hardCoreGibbs G lam hlam) := by
  intro x y
  rw [glauberHardCore_apply, glauberHardCore_apply, PMF.bind_apply, PMF.bind_apply,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [mul_left_comm, hardCoreUpdate_balance G lam hlam w x y, mul_left_comm]

/-- The hard-core Gibbs distribution is stationary for Glauber dynamics. -/
theorem isStationary_glauberHardCore [Nonempty V] (lam : ℝ) (hlam : 0 ≤ lam) :
    (glauberHardCore G lam hlam).IsStationary (hardCoreGibbs G lam hlam) :=
  (isReversible_glauberHardCore G lam hlam).isStationary

/-! ### Path coupling and rapid mixing -/

omit [DecidableEq V] in
private theorem dist_hardCoreSiteCoin_le {lam : ℝ} (hlam : 0 ≤ lam) {x y : V → Bool} {v : V}
    (hxy : ∀ u, u ≠ v → x u = y u) (w : V) :
    dist (hardCoreSiteCoin G lam hlam x w) (hardCoreSiteCoin G lam hlam y w) ≤
      if G.Adj v w then lam / (1 + lam) else 0 := by
  split_ifs with hvw
  · have hbound (z : V → Bool) :
        0 ≤ (hardCoreSiteCoin G lam hlam z w true).toReal ∧
          (hardCoreSiteCoin G lam hlam z w true).toReal ≤ lam / (1 + lam) := by
      unfold hardCoreSiteCoin
      split_ifs
      · rw [PMF.coin_apply_toReal, ite_eq_left rfl]
        exact ⟨div_nonneg hlam (by linarith), le_rfl⟩
      · simp [div_nonneg hlam (by linarith : (0 : ℝ) ≤ 1 + lam)]
    rw [dist_bool, abs_sub_le_iff]
    exact ⟨by linarith [(hbound x).2, (hbound y).1], by linarith [(hbound y).2, (hbound x).1]⟩
  · have hcoin : hardCoreSiteCoin G lam hlam x w = hardCoreSiteCoin G lam hlam y w := by
      have hiff : (∀ u, G.Adj w u → x u = false) ↔ (∀ u, G.Adj w u → y u = false) :=
        forall₂_congr fun u hu => by
          rw [hxy u fun h => hvw (h ▸ hu.symm)]
      simp only [hardCoreSiteCoin, hiff]
    rw [hcoin, _root_.dist_self]

/-- **One-step path-coupling contraction for the hard-core model** ([LevinPeres2017], Section 5.4.2,
Theorem 5.9, pp. 72–73, via Theorem 14.6, p. 203): two configurations at Hamming distance one admit
a coupling of one Glauber step under which the expected Hamming distance is at most
`1 - (1 - Δ * (lam / (1 + lam))) / n`. -/
theorem exists_coupling_glauberHardCore [Nonempty V] {lam : ℝ} (hlam : 0 ≤ lam)
    {x y : V → Bool} (hxy : hammingDist x y = 1) :
    ∃ ω : PMF ((V → Bool) × (V → Bool)),
      ω.map Prod.fst = glauberHardCore G lam hlam x ∧
      ω.map Prod.snd = glauberHardCore G lam hlam y ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - (1 - (G.maxDegree : ℝ) * (lam / (1 + lam))) / Fintype.card V) *
          (hammingDist x y : ℝ) := by
  obtain ⟨v, _, hv⟩ := hammingDist_eq_one_iff.1 hxy
  have h := exists_coupling_singleSiteUpdate Finset.univ_nonempty
    (hardCoreSiteCoin G lam hlam x) (hardCoreSiteCoin G lam hlam y) hxy (by simp) <|
    calc ∑ w : V, dist (hardCoreSiteCoin G lam hlam x w) (hardCoreSiteCoin G lam hlam y w)
        ≤ ∑ w : V, (if G.Adj v w then lam / (1 + lam) else 0) :=
          Finset.sum_le_sum fun w _ => dist_hardCoreSiteCoin_le G hlam hv w
      _ = G.degree v * (lam / (1 + lam)) := by
          rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter, Finset.sum_const,
            SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ (G.maxDegree : ℝ) * (lam / (1 + lam)) :=
          mul_le_mul_of_nonneg_right (mod_cast G.degree_le_maxDegree v)
            (div_nonneg hlam (by linarith))
  rwa [Finset.card_univ] at h

omit [DecidableEq V] in
private theorem one_sub_maxDegree_mul_div_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - (G.maxDegree : ℝ) * (lam / (1 + lam)) =
      (1 + lam - (G.maxDegree : ℝ) * lam) / (1 + lam) := by
  have hpos : (1 : ℝ) + lam ≠ 0 := by linarith
  field_simp

/-- **Path-coupling total-variation bound for the hard-core model** ([LevinPeres2017],
Section 5.4.2, Theorem 5.9, pp. 72–73, via Corollary 14.8, p. 204): for any `lam ≥ 0`,
`d(t) ≤ (1 - (1 + lam - Δ * lam) / (1 + lam) / n) ^ t * n`. -/
theorem distToStationary_glauberHardCore_le [Nonempty V] {lam : ℝ} (hlam : 0 ≤ lam) (t : ℕ) :
    (glauberHardCore G lam hlam).distToStationary (hardCoreGibbs G lam hlam) t ≤
      (1 - (1 + lam - (G.maxDegree : ℝ) * lam) / (1 + lam) / Fintype.card V) ^ t *
        Fintype.card V := by
  have h1lam : (0 : ℝ) < 1 + lam := by linarith
  have hr : (1 + lam - (G.maxDegree : ℝ) * lam) / (1 + lam) ≤ Fintype.card V :=
    ((div_le_one h1lam).2 (by nlinarith [Nat.cast_nonneg (α := ℝ) G.maxDegree])).trans
      (mod_cast Fintype.card_pos)
  exact (isStationary_glauberHardCore G lam hlam).distToStationary_le_of_hammingCoupling hr
    (fun _ _ hxy => one_sub_maxDegree_mul_div_eq G hlam ▸
      exists_coupling_glauberHardCore G hlam hxy) t

/-- **Rapid mixing of Glauber dynamics for the hard-core model** ([LevinPeres2017], Section 5.4.2,
Theorem 5.9, pp. 72–73, via Theorem 14.6, p. 203, and Corollary 14.8, p. 204): for a graph with
`n` vertices and maximum degree `Δ`, whenever `0 ≤ lam` and the Dobrushin / path-coupling
uniqueness condition `Δ * lam < 1 + lam` holds (equivalently `lam < (Δ - 1)⁻¹` for `Δ ≥ 2`,
strictly stronger than tree uniqueness for `Δ ≥ 3`, and unconditional for `Δ ≤ 1`),
`t_mix(ε) ≤ ⌈((1 + lam) / (1 + lam - Δ * lam)) * n * (log n - log ε)⌉₊`. The ambient state space
`V → Bool` strengthens the upper bound over valid independent sets, and the ceiling `⌈…⌉₊` matches
Corollary 14.8 (p. 204), correcting p. 72's printed unceiled formula. -/
theorem mixingTime_glauberHardCore_le [Nonempty V] {lam : ℝ} (hlam : 0 ≤ lam)
    (hreg : (G.maxDegree : ℝ) * lam < 1 + lam) {ε : ℝ} (hε : 0 < ε) :
    (glauberHardCore G lam hlam).mixingTime (hardCoreGibbs G lam hlam) ε ≤
      (⌈(1 + lam) / (1 + lam - (G.maxDegree : ℝ) * lam) * Fintype.card V *
        (Real.log (Fintype.card V) - Real.log ε)⌉₊ : ℕ) := by
  have h := (isStationary_glauberHardCore G lam hlam).mixingTime_le_of_hammingCoupling
    (r := (1 + lam - (G.maxDegree : ℝ) * lam) / (1 + lam))
    (div_pos (sub_pos.2 hreg) (by linarith))
    (fun _ _ hxy => one_sub_maxDegree_mul_div_eq G hlam ▸
      exists_coupling_glauberHardCore G hlam hxy) hε
  rwa [one_div_div] at h

end Gibbs

-- Concrete non-vacuity and boundary witnesses: K₂ (Δ = 1, lam = 1), P₃ (Δ = 2, lam = 1 / 2),
-- lam = 0, and a non-independent configuration with weight 0.

private example :
    hardCorePartitionFn (completeGraph (Fin 2)) 1 = 3 ∧
      (glauberHardCore (completeGraph (Fin 2)) 1 zero_le_one).IsReversible
        (hardCoreGibbs (completeGraph (Fin 2)) 1 zero_le_one) ∧
      (glauberHardCore (completeGraph (Fin 2)) 1 zero_le_one).mixingTime
          (hardCoreGibbs (completeGraph (Fin 2)) 1 zero_le_one) (1 / 4) ≤
        (⌈4 * (Real.log 2 - Real.log (1 / 4))⌉₊ : ℕ) := by
  have heq : completeGraph (Fin 2) = pathGraph 2 := by
    ext i j
    simp only [completeGraph_eq_top, top_adj, pathGraph_adj]
    omega
  have hind : (completeGraph (Fin 2)).indepSetCount = 3 := by
    rw [heq, indepSetCount_pathGraph]
    rfl
  have hdeg : (completeGraph (Fin 2)).maxDegree = 1 := by decide
  refine ⟨?_, isReversible_glauberHardCore (completeGraph (Fin 2)) 1 zero_le_one, ?_⟩
  · rw [hardCorePartitionFn_one_eq_indepSetCount, hind]
    norm_num
  · have hreg : ((completeGraph (Fin 2)).maxDegree : ℝ) * 1 < 1 + 1 := by
      rw [hdeg]
      norm_num
    have hmix := mixingTime_glauberHardCore_le (completeGraph (Fin 2)) zero_le_one
      hreg (ε := (1 / 4 : ℝ)) (by norm_num)
    rw [hdeg, Fintype.card_fin] at hmix
    refine hmix.trans_eq ?_
    congr 2
    push_cast
    ring

private example :
    hardCorePartitionFn (pathGraph 3) 1 = 5 ∧
      (glauberHardCore (pathGraph 3) (1 / 2) (by norm_num)).IsReversible
        (hardCoreGibbs (pathGraph 3) (1 / 2) (by norm_num)) ∧
      (glauberHardCore (pathGraph 3) (1 / 2) (by norm_num)).mixingTime
          (hardCoreGibbs (pathGraph 3) (1 / 2) (by norm_num)) (1 / 4) ≤
        (⌈9 * (Real.log 3 - Real.log (1 / 4))⌉₊ : ℕ) := by
  have hind : (pathGraph 3).indepSetCount = 5 := by
    rw [indepSetCount_pathGraph]
    rfl
  have hdeg : (pathGraph 3).maxDegree = 2 := by decide
  refine ⟨?_, isReversible_glauberHardCore (pathGraph 3) (1 / 2) (by norm_num), ?_⟩
  · rw [hardCorePartitionFn_one_eq_indepSetCount, hind]
    norm_num
  · have hreg : ((pathGraph 3).maxDegree : ℝ) * (1 / 2) < 1 + 1 / 2 := by
      rw [hdeg]
      norm_num
    have hmix := mixingTime_glauberHardCore_le (pathGraph 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hreg (ε := (1 / 4 : ℝ)) (by norm_num)
    rw [hdeg, Fintype.card_fin] at hmix
    refine hmix.trans_eq ?_
    congr 2
    push_cast
    ring

private example :
    hardCoreWeight (completeGraph (Fin 2)) 0 (fun _ => false) = 1 ∧
      0 < hardCorePartitionFn (completeGraph (Fin 2)) 0 ∧
      hardCoreWeight (completeGraph (Fin 2)) 1 (fun _ => true) = 0 :=
  ⟨hardCoreWeight_false (completeGraph (Fin 2)) 0,
    hardCorePartitionFn_pos (completeGraph (Fin 2)) le_rfl,
    hardCoreWeight_of_not_isIndepSet (completeGraph (Fin 2)) fun h =>
      h (x := (0 : Fin 2)) rfl (y := (1 : Fin 2)) rfl (by decide) (by decide)⟩

end Cslib.Probability.MarkovChain
