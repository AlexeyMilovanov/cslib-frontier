/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.FTRL.Core
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeUpdate
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Follow the Perturbed Leader

In an online linear optimization problem ([KalaiVempala2005]; discussed in prose in
[BlumMansour2007AGT, §4.7.1, p. 98]), a learner chooses in each round `t` an element `a` from a
finite decision set `α` represented by action vectors `v : α → ι → ℝ` in `ℝ^ι`, observes a stage
cost vector `ℓ t : ι → ℝ`, and incurs linear cost `v a ⬝ᵥ ℓ t = ∑ i, v a i * ℓ t i`.

*Follow the Perturbed Leader* (FPL, due to Hannan (1957) and analyzed for general online linear
decision problems by Kalai and Vempala [KalaiVempala2005]) draws a random perturbation uniformly
from the cube `[0, 1 / ε]^ι` (equivalently `(1 / ε) • u` for `u` uniform on the unit cube
`Set.Icc (0 : ι → ℝ) 1`) and plays in round `t` the decision minimizing
`v a ⬝ᵥ (∑ s ∈ range t, ℓ s + (1 / ε) • u)` (`fplLeader`, inducing the round-`t` distribution
`fplProb v ε ℓ t : α → ℝ`).

Source note: [BlumMansour2007AGT, §4.7.1, p. 98] summarizes the online linear optimization model of
Kalai and Vempala in prose without stating a numbered theorem, and [KalaiVempala2005] was not
directly inspected. The uniform-cube formulation and regret bounds below are self-contained
mathematical statements over real vectors and Lebesgue volume, without claiming offline-oracle
running time, and are not registered as a cited theorem.

## Proof architecture and connection to FTRL

1. **Fixed-perturbation FPL via `OCO.IsFTRL`** (`isFTRL_fplLeader`):
   For any fixed `u : ι → ℝ` and `ε > 0`, positive scaling by `ε` preserves the lexicographic
   leader (`fplLeader_smul_pos`), so `t ↦ fplLeader v (ε • ∑ s ∈ range t, ℓ s + u)` is an instance
   of `Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL` on `Set.univ` with linear regularizer
   `ψ a = (1 / ε) * (v a ⬝ᵥ u)`. Applying `OCO.IsFTRL.regret_le_add_sum_sub` bounds the realized
   regret on each trajectory cell by `D / ε` plus the per-round stability differences
   `v (x_t u) ⬝ᵥ ℓ t - v (x_{t + 1} u) ⬝ᵥ ℓ t`.
2. **Cube translation-overlap stability** (`fpl_stability_step`):
   Between round `t` and round `t + 1`, the scaled cumulative cost shifts by `δ = ε • ℓ t`. By
   translation invariance of Lebesgue volume on `ℝ^ι`, `fplProb v ε ℓ (t + 1) a` equals the volume
   of the leader region inside the shifted cube `Set.Icc δ (1 + δ)`. Cancelling the overlap with
   `Set.Icc 0 1` leaves only `Set.Icc (0 : ι → ℝ) 1 \ Set.Icc δ (1 + δ)`, which is covered by `|ι|`
   coordinate slabs of total volume at most `∑ i, |δ i| = ε * ∑ i, |ℓ t i|`.
3. **Expected regret bounds** (`fpl_regret_le`, `fpl_regret_le_sqrt`, `fpl_experts_regret_le_sqrt`):
   Combining the `D / ε` perturbation term with `T` rounds of `ε * R * A` stability gives expected
   regret `D / ε + ε * (R * A * T)`, and tuning `ε = √(D / (R * A * T))` yields `2 * √(D * R * A *
   T)`. On the standard basis vectors `Pi.single a 1` (`fplExpertsProb`), `[0, 1]` losses have
   `D = 1`, `R = 1`, and `A = |ι|`, specializing to `2 * √(|ι| * T)`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.FPL.fplLeader`: lexicographic minimum-cost leader in `α`
  minimizing `v a ⬝ᵥ c`.
* `Cslib.MachineLearning.OnlineLearning.FPL.fplProb`: round-`t` action distribution of FPL under a
  uniform perturbation on `Set.Icc (0 : ι → ℝ) 1`.
* `Cslib.MachineLearning.OnlineLearning.FPL.fplExpertsProb`: FPL specialized to the `N`-expert
  setting (`v a = Pi.single a 1`).

## Main results

* `Cslib.MachineLearning.OnlineLearning.FPL.isFTRL_fplLeader`: fixed-perturbation FPL is an
  instance of `OCO.IsFTRL`.
* `Cslib.MachineLearning.OnlineLearning.FPL.fpl_stability_step`: per-round `ε * R * ‖ℓ t‖₁`
  distribution stability from unit-cube translation overlap.
* `Cslib.MachineLearning.OnlineLearning.FPL.fpl_regret_le`: expected regret bound
  `D / ε + ε * (R * A * T)`.
* `Cslib.MachineLearning.OnlineLearning.FPL.fpl_regret_le_sqrt`: tuned `2 * √(D * (R * A * T))`
  expected regret bound.
* `Cslib.MachineLearning.OnlineLearning.FPL.isOnlineAlgorithm_fplExpertsProb`,
  `Cslib.MachineLearning.OnlineLearning.FPL.fpl_experts_regret_le_sqrt`: experts specialization
  satisfying `Experts.IsOnlineAlgorithm` and achieving `2 * √(|ι| * T)` expected regret on `[0, 1]`
  losses.

## References

* [A. Kalai and S. Vempala, *Efficient Algorithms for Online Decision Problems*][KalaiVempala2005]
* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.FPL

open Finset MeasureTheory Real
open scoped ENNReal

variable {α ι : Type*} [Fintype α] [Fintype ι]

section Leader

variable [Nonempty α] [LinearOrder α]

omit [LinearOrder α] in
private theorem minimizers_nonempty (v : α → ι → ℝ) (c : ι → ℝ) :
    (univ.filter fun b =>
      v b ⬝ᵥ c ≤ univ.inf' univ_nonempty fun b' => v b' ⬝ᵥ c).Nonempty := by
  obtain ⟨b₀, hb₀, heq⟩ := exists_mem_eq_inf' univ_nonempty (fun b' => v b' ⬝ᵥ c)
  exact ⟨b₀, mem_filter.mpr ⟨hb₀, heq.symm.le⟩⟩

/-- Deterministic leader choosing the smallest `a : α` (under `LinearOrder α`) minimizing the
linear cost `v a ⬝ᵥ c`. -/
noncomputable def fplLeader (v : α → ι → ℝ) (c : ι → ℝ) : α :=
  (univ.filter fun b =>
    v b ⬝ᵥ c ≤ univ.inf' univ_nonempty fun b' => v b' ⬝ᵥ c).min' (minimizers_nonempty v c)

theorem fplLeader_le (v : α → ι → ℝ) (c : ι → ℝ) (b : α) :
    v (fplLeader v c) ⬝ᵥ c ≤ v b ⬝ᵥ c :=
  (mem_filter.mp (min'_mem _ (minimizers_nonempty v c))).2.trans (inf'_le _ (mem_univ b))

/-- Exact characterization of `fplLeader`: `a` is chosen iff it minimizes `v · ⬝ᵥ c` and has
strictly smaller cost than every `b < a`. -/
theorem fplLeader_eq_iff (v : α → ι → ℝ) (c : ι → ℝ) (a : α) :
    fplLeader v c = a ↔
      (∀ b : α, v a ⬝ᵥ c ≤ v b ⬝ᵥ c) ∧
      (∀ b : α, b < a → v a ⬝ᵥ c < v b ⬝ᵥ c) := by
  set S := univ.filter fun b => v b ⬝ᵥ c ≤ univ.inf' univ_nonempty fun b' => v b' ⬝ᵥ c
  refine ⟨?_, fun ⟨hle, hlt⟩ => ?_⟩
  · rintro rfl
    refine ⟨fplLeader_le v c, fun b hlt => lt_of_le_of_ne (fplLeader_le v c b) fun heq =>
      not_le_of_gt hlt (min'_le S b (mem_filter.mpr ⟨mem_univ b,
        heq ▸ (mem_filter.mp (min'_mem S (minimizers_nonempty v c))).2⟩))⟩
  · have haS : a ∈ S := mem_filter.mpr ⟨mem_univ a, Finset.le_inf' _ _ fun b _ => hle b⟩
    exact (min'_le S a haS).eq_or_lt.resolve_right fun h =>
      not_le_of_gt (hlt _ h) (fplLeader_le v c a)

/-- Positive scaling of the cost vector preserves `fplLeader`. -/
theorem fplLeader_smul_pos (v : α → ι → ℝ) {r : ℝ} (hr : 0 < r) (c : ι → ℝ) :
    fplLeader v (r • c) = fplLeader v c := by
  rw [fplLeader_eq_iff]
  have h1 := (fplLeader_eq_iff v c (fplLeader v c)).mp rfl
  simp only [dotProduct_smul, smul_eq_mul]
  exact ⟨fun b => mul_le_mul_of_nonneg_left (h1.1 b) hr.le,
    fun b hb => mul_lt_mul_of_pos_left (h1.2 b hb) hr⟩

/-- **Fixed-perturbation FPL is an instance of `OCO.IsFTRL`**: for `ε > 0` and perturbation
`u : ι → ℝ`, `t ↦ fplLeader v (ε • ∑ s ∈ range t, ℓ s + u)` minimizes the FTRL objective with
linear regularizer `a ↦ (1 / ε) * (v a ⬝ᵥ u)`. -/
theorem isFTRL_fplLeader (v : α → ι → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ → ι → ℝ) (u : ι → ℝ) :
    OCO.IsFTRL (Set.univ : Set α) (fun a => (1 / ε) * (v a ⬝ᵥ u))
      (fun t a => v a ⬝ᵥ ℓ t)
      (fun t => fplLeader v (ε • ∑ s ∈ range t, ℓ s + u)) where
  mem _ := Set.mem_univ _
  isMinOn t b _ := by
    have hscale : ε • ∑ s ∈ range t, ℓ s + u = ε • (∑ s ∈ range t, ℓ s + (1 / ε) • u) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hobj (a : α) : OCO.ftrlObjective (fun a => (1 / ε) * (v a ⬝ᵥ u))
        (fun s a => v a ⬝ᵥ ℓ s) t a = v a ⬝ᵥ (∑ s ∈ range t, ℓ s + (1 / ε) • u) := by
      rw [OCO.ftrlObjective_def, ← dotProduct_sum, dotProduct_add, dotProduct_smul, smul_eq_mul,
        add_comm]
    change OCO.ftrlObjective _ _ t _ ≤ OCO.ftrlObjective _ _ t b
    rw [hobj, hobj, hscale, fplLeader_smul_pos v hε]
    exact fplLeader_le v _ b

/-! ### Measurability, unit-cube action distribution, and translation overlap -/

omit [Fintype α] [Nonempty α] [LinearOrder α] in
private theorem continuous_dotProduct_shift (v : α → ι → ℝ) (a : α) (c₀ : ι → ℝ) :
    Continuous (fun u : ι → ℝ => v a ⬝ᵥ (c₀ + u)) := by
  unfold dotProduct
  fun_prop

private theorem measurableSet_fplLeader_shift_eq (v : α → ι → ℝ) (c₀ : ι → ℝ) (a : α) :
    MeasurableSet {u : ι → ℝ | fplLeader v (c₀ + u) = a} := by
  have heq : {u : ι → ℝ | fplLeader v (c₀ + u) = a} =
      (⋂ b ∈ (univ : Finset α), {u | v a ⬝ᵥ (c₀ + u) ≤ v b ⬝ᵥ (c₀ + u)}) ∩
      (⋂ b ∈ univ.filter (· < a), {u | v a ⬝ᵥ (c₀ + u) < v b ⬝ᵥ (c₀ + u)}) := by
    ext u
    simp only [Set.mem_ofPred_eq, fplLeader_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
      mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun b _ => h1 b, h2⟩, fun ⟨h1, h2⟩ => ⟨fun b => h1 b trivial, h2⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun b _ =>
      (isClosed_le (continuous_dotProduct_shift v a c₀)
        (continuous_dotProduct_shift v b c₀)).measurableSet).inter
    (Finset.measurableSet_biInter _ fun b _ =>
      (isOpen_lt (continuous_dotProduct_shift v a c₀)
        (continuous_dotProduct_shift v b c₀)).measurableSet)

omit [Fintype α] [Nonempty α] [LinearOrder α] in
private theorem volume_unitIcc : volume (Set.Icc (0 : ι → ℝ) 1) = 1 := by
  simp only [Real.volume_Icc_pi, Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one,
    prod_const_one]

private theorem sum_volume_inter_fplLeader_toReal (v : α → ι → ℝ) (c₀ : ι → ℝ)
    {T : Set (ι → ℝ)} (hTm : MeasurableSet T) (hTf : volume T ≠ ⊤) :
    ∑ a : α, (volume (T ∩ {u : ι → ℝ | fplLeader v (c₀ + u) = a})).toReal =
      (volume T).toReal := by
  have hdisj : Pairwise fun a b : α =>
      Disjoint (T ∩ {u | fplLeader v (c₀ + u) = a}) (T ∩ {u | fplLeader v (c₀ + u) = b}) :=
    fun _ _ hab => Set.disjoint_left.mpr fun _ h1 h2 => hab (h1.2.symm.trans h2.2)
  have hunion : (⋃ a ∈ (univ : Finset α), T ∩ {u | fplLeader v (c₀ + u) = a}) = T := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hu, _⟩ => hu, fun hu => ⟨fplLeader v (c₀ + u), mem_univ _, hu, rfl⟩⟩
  rw [← ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top hTf (measure_mono Set.inter_subset_left),
    ← measure_biUnion_finset (fun _ _ _ _ hab => hdisj hab)
      (fun a _ => hTm.inter (measurableSet_fplLeader_shift_eq v c₀ a)), hunion]

/-- Probability that FPL with parameter `ε` plays decision `a : α` in round `t` under a uniform
perturbation `u` on the unit cube `Set.Icc (0 : ι → ℝ) 1`. -/
noncomputable def fplProb (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : α) : ℝ :=
  (volume (Set.Icc (0 : ι → ℝ) 1 ∩
    {u : ι → ℝ | fplLeader v (ε • ∑ s ∈ range t, ℓ s + u) = a})).toReal

theorem fplProb_nonneg (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : α) :
    0 ≤ fplProb v ε ℓ t a :=
  ENNReal.toReal_nonneg

theorem fplProb_congr (v : α → ι → ℝ) (ε : ℝ) {ℓ ℓ' : ℕ → ι → ℝ} {t : ℕ}
    (h : ∀ s < t, ℓ s = ℓ' s) :
    fplProb v ε ℓ t = fplProb v ε ℓ' t := by
  funext a
  simp only [fplProb, sum_congr rfl fun s hs => h s (mem_range.mp hs)]

theorem sum_fplProb (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    ∑ a : α, fplProb v ε ℓ t a = 1 :=
  (sum_volume_inter_fplLeader_toReal v (ε • ∑ s ∈ range t, ℓ s) isClosed_Icc.measurableSet
    (by simp [volume_unitIcc])).trans
    (by rw [volume_unitIcc, ENNReal.toReal_one])

omit [Fintype α] [Nonempty α] [LinearOrder α] in
/-- One coordinate slab covering points of `[0, 1]^ι` that leave `[δ, 1 + δ]` in coordinate `i`. -/
private noncomputable def coordSlab [DecidableEq ι] (δ : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  if 0 ≤ δ i then Set.Icc 0 (Function.update 1 i |δ i|)
  else Set.Icc (Function.update 0 i (1 - |δ i|)) 1

omit [Fintype α] [Nonempty α] [LinearOrder α] in
private theorem volume_coordSlab [DecidableEq ι] (δ : ι → ℝ) (i : ι) :
    volume (coordSlab δ i) = ENNReal.ofReal |δ i| := by
  unfold coordSlab
  split_ifs <;>
  · rw [Real.volume_Icc_pi, prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

omit [Fintype α] [Nonempty α] [LinearOrder α] in
/-- Volume of `Set.Icc (0 : ι → ℝ) 1 \ Set.Icc δ (1 + δ)` is at most `∑ i, |δ i|` (covered by `|ι|`
coordinate slabs each of volume `|δ i|`). -/
private theorem volume_Icc_diff_shift_le (δ : ι → ℝ) :
    volume (Set.Icc (0 : ι → ℝ) 1 \ Set.Icc δ (1 + δ)) ≤ ENNReal.ofReal (∑ i : ι, |δ i|) := by
  classical
  have hsub : Set.Icc (0 : ι → ℝ) 1 \ Set.Icc δ (1 + δ) ⊆
      ⋃ i ∈ (univ : Finset ι), coordSlab δ i := by
    rintro u ⟨hu01, hnot⟩
    have ⟨i, hi⟩ : ∃ i : ι, ¬ (δ i ≤ u i ∧ u i ≤ 1 + δ i) := by
      by_contra! hall
      exact hnot ⟨fun i => (hall i).1, fun i => (hall i).2⟩
    refine Set.mem_iUnion₂.mpr ⟨i, mem_univ i, ?_⟩
    have h0i : 0 ≤ u i := hu01.1 i
    have h1i : u i ≤ 1 := hu01.2 i
    unfold coordSlab
    rcases not_and_or.mp hi with hlt | hgt
    · have hδi : 0 ≤ δ i := by linarith
      rw [ite_eq_left hδi]
      refine ⟨hu01.1, fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self, abs_of_nonneg hδi]
        linarith
      · simpa [Function.update_of_ne hji] using hu01.2 j
    · have hδi : ¬ 0 ≤ δ i := by linarith
      rw [ite_eq_right hδi]
      refine ⟨fun j => ?_, hu01.2⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self, abs_of_neg (not_le.mp hδi)]
        linarith
      · simpa [Function.update_of_ne hji] using hu01.1 j
  exact (measure_mono hsub).trans <| (measure_biUnion_finset_le univ _).trans_eq <| by
    simp [volume_coordSlab, ENNReal.ofReal_sum_of_nonneg]

/-- Translation-invariance form of `fplProb` at round `t + 1`: shifts the unit cube by `δ = ε • ℓ t`
while keeping the round-`t` leader partition `{z | fplLeader v (c₀ + z) = a}` fixed. -/
private theorem fplProb_succ_eq_volume_shift (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ)
    (t : ℕ) (a : α) :
    fplProb v ε ℓ (t + 1) a =
      (volume (Set.Icc (ε • ℓ t) (1 + ε • ℓ t) ∩
        {z | fplLeader v (ε • ∑ s ∈ range t, ℓ s + z) = a})).toReal := by
  set c₀ := ε • ∑ s ∈ range t, ℓ s
  set δ := ε • ℓ t
  have hpre : Set.Icc (0 : ι → ℝ) 1 ∩ {u | fplLeader v (ε • ∑ s ∈ range (t + 1), ℓ s + u) = a} =
      (fun u i => u i + δ i) ⁻¹' (Set.Icc δ (1 + δ) ∩ {z | fplLeader v (c₀ + z) = a}) := by
    have hc (u : ι → ℝ) : ε • ∑ s ∈ range (t + 1), ℓ s + u = c₀ + fun j => u j + δ j := by
      ext i
      simp only [c₀, δ, sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    ext u
    simp only [hc, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, Pi.add_apply, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨⟨h0, h1⟩, ha⟩ <;>
      exact ⟨⟨fun i => by linarith [h0 i], fun i => by linarith [h1 i]⟩, ha⟩
  unfold fplProb
  rw [hpre, (volume_preserving_pi fun i : ι =>
    measurePreserving_add_right volume (δ i)).measure_preimage
      (isClosed_Icc.measurableSet.inter
        (measurableSet_fplLeader_shift_eq v c₀ a)).nullMeasurableSet]

/-- Per-round stability of `fplProb`: if `v a ⬝ᵥ ℓ t - v b ⬝ᵥ ℓ t ≤ R` for all `a, b : α`, then
for `ε ≥ 0`,
`∑ a, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * (v a ⬝ᵥ ℓ t) ≤ ε * R * ∑ i, |ℓ t i|`. -/
theorem fpl_stability_step (v : α → ι → ℝ) {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (ℓ : ℕ → ι → ℝ) (t : ℕ)
    (hspan : ∀ a b : α, v a ⬝ᵥ ℓ t - v b ⬝ᵥ ℓ t ≤ R) :
    ∑ a : α, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * (v a ⬝ᵥ ℓ t) ≤
      ε * R * ∑ i : ι, |ℓ t i| := by
  set c₀ : ι → ℝ := ε • ∑ s ∈ range t, ℓ s
  set δ : ι → ℝ := ε • ℓ t
  set S := Set.Icc (0 : ι → ℝ) 1
  set S' := Set.Icc δ (1 + δ)
  set m := univ.inf' univ_nonempty fun b : α => v b ⬝ᵥ ℓ t
  let h (a : α) : ℝ := v a ⬝ᵥ ℓ t - m
  have hh0 (a : α) : 0 ≤ h a := sub_nonneg.mpr (inf'_le (fun b => v b ⬝ᵥ ℓ t) (mem_univ a))
  have hhR (a : α) : h a ≤ R := by
    obtain ⟨b₀, _, hb₀⟩ := exists_mem_eq_inf' univ_nonempty (fun b : α => v b ⬝ᵥ ℓ t)
    dsimp only [h, m]
    rw [hb₀]
    exact hspan a b₀
  have hdrop (a : α) : fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a ≤
      (volume ((S \ S') ∩ {z | fplLeader v (c₀ + z) = a})).toReal := by
    rw [fplProb_succ_eq_volume_shift]
    set A := {z | fplLeader v (c₀ + z) = a}
    have hvol := (measure_mono (μ := volume) (show S ∩ A ⊆ (S' ∩ A) ∪ ((S \ S') ∩ A) from
      fun u ⟨huS, huA⟩ => if huS' : u ∈ S' then Or.inl ⟨huS', huA⟩ else Or.inr ⟨⟨huS, huS'⟩, huA⟩)
      ).trans (measure_union_le _ _)
    have hfin1 : volume (S' ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.inter_subset_left)
    have hfin2 : volume ((S \ S') ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
        (measure_mono (Set.inter_subset_left.trans Set.sdiff_subset))
    ennreal_to_real at hvol
    change (volume (S ∩ A)).toReal - (volume (S' ∩ A)).toReal ≤ _
    linarith
  calc ∑ a : α, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * (v a ⬝ᵥ ℓ t)
      = ∑ a : α, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * h a +
          (∑ a : α, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a)) * m := by sum_ring [h]
    _ = ∑ a : α, (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * h a := by
        rw [sum_sub_distrib, sum_fplProb, sum_fplProb, sub_self, zero_mul, add_zero]
    _ ≤ ∑ a : α, (volume ((S \ S') ∩ {z | fplLeader v (c₀ + z) = a})).toReal * R :=
        sum_le_sum fun a _ =>
          (mul_le_mul_of_nonneg_right (hdrop a) (hh0 a)).trans
            (mul_le_mul_of_nonneg_left (hhR a) ENNReal.toReal_nonneg)
    _ = (volume (S \ S')).toReal * R := by
        rw [← sum_mul, sum_volume_inter_fplLeader_toReal v c₀
          (isClosed_Icc.measurableSet.diff isClosed_Icc.measurableSet)
          (ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono Set.sdiff_subset))]
    _ ≤ (∑ i : ι, |δ i|) * R :=
        mul_le_mul_of_nonneg_right (by ennreal_to_real using volume_Icc_diff_shift_le δ) hR
    _ = ε * R * ∑ i : ι, |ℓ t i| := by
        sum_ring [δ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε]

/-! ### Expected regret bounds -/

/-- Trajectory cell of unit-cube perturbations realizing leader sequence `w : Fin (T + 1) → α`. -/
private def fplTrajCell (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ) {T : ℕ}
    (w : Fin (T + 1) → α) : Set (ι → ℝ) :=
  Set.Icc (0 : ι → ℝ) 1 ∩
    ⋂ k ∈ (univ : Finset (Fin (T + 1))),
      {u | fplLeader v (ε • ∑ s ∈ range k.val, ℓ s + u) = w k}

/-- Marginalizing trajectory-cell volumes at round `k` recovers `fplProb v ε ℓ k.val`. -/
private theorem sum_fplTrajCell_marginal (v : α → ι → ℝ) (ε : ℝ) (ℓ : ℕ → ι → ℝ) {T : ℕ}
    (k : Fin (T + 1)) (F : α → ℝ) :
    ∑ w : Fin (T + 1) → α, (volume (fplTrajCell v ε ℓ w)).toReal * F (w k) =
      ∑ a : α, fplProb v ε ℓ k.val a * F a := by
  classical
  have hmeas (w : Fin (T + 1) → α) : MeasurableSet (fplTrajCell v ε ℓ w) :=
    isClosed_Icc.measurableSet.inter (Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_fplLeader_shift_eq v (ε • ∑ s ∈ range j.val, ℓ s) (w j))
  have hdisj : Pairwise fun w₁ w₂ : Fin (T + 1) → α =>
      Disjoint (fplTrajCell v ε ℓ w₁) (fplTrajCell v ε ℓ w₂) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne <| funext fun j =>
      (Set.mem_iInter₂.mp h1.2 j (mem_univ j)).symm.trans (Set.mem_iInter₂.mp h2.2 j (mem_univ j))
  have hprob_k (a : α) :
      fplProb v ε ℓ k.val a = ∑ w with w k = a, (volume (fplTrajCell v ε ℓ w)).toReal := by
    have hunion : Set.Icc (0 : ι → ℝ) 1 ∩ {u | fplLeader v (ε • ∑ s ∈ range k.val, ℓ s + u) = a} =
        ⋃ w ∈ univ.filter (fun w : Fin (T + 1) → α => w k = a), fplTrajCell v ε ℓ w := by
      ext u
      simp only [fplTrajCell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter,
        mem_univ, true_and, Set.mem_iInter]
      exact ⟨fun ⟨hu, hxk⟩ => ⟨fun j => fplLeader v (ε • ∑ s ∈ range j.val, ℓ s + u), hxk, hu,
          fun _ _ => rfl⟩,
        fun ⟨_, hwk, hu, hw⟩ => ⟨hu, (hw k trivial).trans hwk⟩⟩
    unfold fplProb
    rw [hunion, measure_biUnion_finset (fun w₁ _ w₂ _ hne => hdisj hne) (fun w _ => hmeas w),
      ENNReal.toReal_sum fun w _ =>
        ne_top_of_le_ne_top isCompact_Icc.measure_ne_top
          (measure_mono (show fplTrajCell v ε ℓ w ⊆ Set.Icc 0 1 from Set.inter_subset_left))]
  rw [← sum_fiberwise_of_maps_to (g := fun w : Fin (T + 1) → α => w k) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], ← sum_mul, hprob_k]

/-- Per-trajectory-cell BTL bound from `OCO.IsFTRL.regret_le_add_sum_sub`. -/
private theorem fplTrajCell_btl_le (v : α → ι → ℝ) {ε D : ℝ} (hε : 0 < ε)
    {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hD : ∀ a b : α, ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, v a ⬝ᵥ u - v b ⬝ᵥ u ≤ D)
    (a_star : α) (w : Fin (T + 1) → α) :
    (volume (fplTrajCell v ε ℓ w)).toReal * (∑ t : Fin T, (v (w t.castSucc) ⬝ᵥ ℓ t.val)) ≤
      (volume (fplTrajCell v ε ℓ w)).toReal * (∑ t : Fin T, (v a_star ⬝ᵥ ℓ t.val) + D / ε +
        ∑ t : Fin T, (v (w t.castSucc) ⬝ᵥ ℓ t.val - v (w t.succ) ⬝ᵥ ℓ t.val)) := by
  by_cases hzero : volume (fplTrajCell v ε ℓ w) = 0
  · simp [hzero]
  · obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hzero
    have hxu (k : Fin (T + 1)) : fplLeader v (ε • ∑ s ∈ range k.val, ℓ s + u) = w k :=
      Set.mem_iInter₂.mp hu.2 k (mem_univ k)
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hftrl := (isFTRL_fplLeader v hε ℓ u).regret_le_add_sum_sub (Set.mem_univ a_star) T
    rw [sum_sub_distrib, sum_range (fun t => v _ ⬝ᵥ ℓ t), sum_range (fun t => v a_star ⬝ᵥ ℓ t),
      sum_range (fun t => v _ ⬝ᵥ ℓ t - v _ ⬝ᵥ ℓ t)] at hftrl
    have hxu0 (t : Fin T) : fplLeader v (ε • ∑ s ∈ range t.val, ℓ s + u) = w t.castSucc :=
      hxu t.castSucc
    have hxu1 (t : Fin T) : fplLeader v (ε • ∑ s ∈ range (t.val + 1), ℓ s + u) = w t.succ :=
      hxu t.succ
    simp only [hxu0, hxu1] at hftrl
    have hpert : (1 / ε) * (v a_star ⬝ᵥ u) -
        (1 / ε) * (v (fplLeader v (ε • ∑ s ∈ range 0, ℓ s + u)) ⬝ᵥ u) ≤ D / ε := by
      rw [← mul_sub, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hD a_star _ u hu.1) hε.le
    linarith

/-- **Follow-the-Perturbed-Leader expected regret bound**: suppose on the unit cube
`u ∈ Set.Icc (0 : ι → ℝ) 1` every pair `a, b` satisfies `v a ⬝ᵥ u - v b ⬝ᵥ u ≤ D` (for example
when `∑ i, |v a i - v b i| ≤ D`), and in every round `t < T` the cost vector `ℓ t` has decision
span `v a ⬝ᵥ ℓ t - v b ⬝ᵥ ℓ t ≤ R` and `L¹` norm `∑ i, |ℓ t i| ≤ A`. Then for every `ε > 0` and
comparator `a_star : α`, expected cost is at most
`∑ t ∈ range T, v a_star ⬝ᵥ ℓ t + D / ε + ε * (R * A * T)`. -/
theorem fpl_regret_le (v : α → ι → ℝ) {ε D R A : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hD : ∀ a b : α, ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, v a ⬝ᵥ u - v b ⬝ᵥ u ≤ D)
    (hspan : ∀ t < T, ∀ a b : α, v a ⬝ᵥ ℓ t - v b ⬝ᵥ ℓ t ≤ R)
    (hl1 : ∀ t < T, ∑ i : ι, |ℓ t i| ≤ A)
    (a_star : α) :
    ∑ t ∈ range T, ∑ a : α, fplProb v ε ℓ t a * (v a ⬝ᵥ ℓ t) ≤
      ∑ t ∈ range T, (v a_star ⬝ᵥ ℓ t) + D / ε + ε * (R * A * T) := by
  let μw (w : Fin (T + 1) → α) : ℝ := (volume (fplTrajCell v ε ℓ w)).toReal
  have hsum_μw : ∑ w : Fin (T + 1) → α, μw w = 1 := by
    simpa only [mul_one, Fin.val_zero, sum_fplProb] using
      sum_fplTrajCell_marginal v ε ℓ (T := T) 0 (fun _ => 1)
  have hmarg (k : Fin T → Fin (T + 1)) :
      ∑ w : Fin (T + 1) → α, μw w * ∑ t : Fin T, (v (w (k t)) ⬝ᵥ ℓ t.val) =
        ∑ t : Fin T, ∑ a : α, fplProb v ε ℓ (k t).val a * (v a ⬝ᵥ ℓ t.val) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_fplTrajCell_marginal v ε ℓ (k t) (fun a => v a ⬝ᵥ ℓ t.val)
  have hsum_btl := sum_le_sum fun (w : Fin (T + 1) → α) (_ : w ∈ univ) =>
    fplTrajCell_btl_le v hε (ℓ := ℓ) hD a_star w
  change ∑ w : Fin (T + 1) → α, μw w * _ ≤ ∑ w : Fin (T + 1) → α, μw w * _ at hsum_btl
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum_μw, one_mul,
    sum_sub_distrib, mul_sub] at hsum_btl
  rw [hmarg Fin.castSucc, hmarg Fin.succ] at hsum_btl
  have hstab_sum : ∑ t ∈ range T, ∑ a : α,
      (fplProb v ε ℓ t a - fplProb v ε ℓ (t + 1) a) * (v a ⬝ᵥ ℓ t) ≤ ε * (R * A * T) :=
    (sum_le_sum fun t ht =>
      (fpl_stability_step v hε.le hR ℓ t (hspan t (mem_range.mp ht))).trans
        (mul_le_mul_of_nonneg_left (hl1 t (mem_range.mp ht)) (mul_nonneg hε.le hR))).trans_eq
      (by sum_ring [card_range])
  simp only [sub_mul, sum_sub_distrib, sum_range] at hstab_sum ⊢
  simp only [Fin.val_castSucc, Fin.val_succ] at hsum_btl
  linarith

/-- **Tuned FPL expected regret `2 * √(D * (R * A * T))`**: setting `ε = √(D / (R * A * T))`
balances the perturbation and stability terms to `2 * √(D * (R * A * T))`. -/
theorem fpl_regret_le_sqrt (v : α → ι → ℝ) {D R A : ℝ} (hD_pos : 0 < D) (hR_pos : 0 < R)
    (hA_pos : 0 < A) {ℓ : ℕ → ι → ℝ} {T : ℕ} (hT : 0 < T)
    (hD : ∀ a b : α, ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, v a ⬝ᵥ u - v b ⬝ᵥ u ≤ D)
    (hspan : ∀ t < T, ∀ a b : α, v a ⬝ᵥ ℓ t - v b ⬝ᵥ ℓ t ≤ R)
    (hl1 : ∀ t < T, ∑ i : ι, |ℓ t i| ≤ A)
    (a_star : α) :
    let ε := √(D / (R * A * T))
    ∑ t ∈ range T, ∑ a : α, fplProb v ε ℓ t a * (v a ⬝ᵥ ℓ t) ≤
      ∑ t ∈ range T, (v a_star ⬝ᵥ ℓ t) + 2 * √(D * (R * A * T)) := by
  intro ε
  set M := R * A * T
  have hM : 0 < M := by have : (0 : ℝ) < T := Nat.cast_pos.mpr hT; positivity
  refine (fpl_regret_le v (sqrt_pos.mpr (div_pos hD_pos hM))
    hR_pos.le hD hspan hl1 a_star).trans_eq ?_
  rw [add_assoc]
  congr 1
  change D / √(D / M) + √(D / M) * M = 2 * √(D * M)
  rw [add_comm]
  exact (Real.sqrt_div_mul_add_div_sqrt_div hD_pos hM).trans (by rw [mul_comm M D])

end Leader

/-! ### Specialization to `N`-expert prediction -/

section ExpertsSpecialization

variable [Nonempty ι] [LinearOrder ι]

/-- Follow-the-Perturbed-Leader specialized to the `N`-expert setting, representing each expert
`a : ι` by its standard basis vector `Pi.single a 1`. -/
noncomputable def fplExpertsProb (ε : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) (a : ι) : ℝ :=
  fplProb (fun a => Pi.single a 1) ε ℓ t a

theorem fplExpertsProb_def (ε : ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    fplExpertsProb (ι := ι) ε ℓ t = fplProb (fun a => Pi.single a 1) ε ℓ t := by rfl

/-- `fplExpertsProb ε` is a causal online experts algorithm (`Experts.IsOnlineAlgorithm`). -/
theorem isOnlineAlgorithm_fplExpertsProb (ε : ℝ) :
    Experts.IsOnlineAlgorithm (fplExpertsProb (ι := ι) ε) where
  nonneg _ a := fplProb_nonneg _ ε _ _ a
  sum_eq_one _ := sum_fplProb _ ε _ _
  congr _ h := fplProb_congr _ ε h

/-- **FPL expected regret `2 * √(|ι| * T)` for `N` experts on `[0, 1]` losses**: on the standard
basis vectors `Pi.single a 1`, the one-sided cube span is `D = 1`, the stage span is `R = 1`, and
the `L¹` loss bound is `A = |ι|`, giving `2 * √(|ι| * T)` with `ε = √(1 / (|ι| * T))`. -/
theorem fpl_experts_regret_le_sqrt {ℓ : ℕ → ι → ℝ} {T : ℕ} (hT : 0 < T)
    (hℓ : ∀ t < T, ∀ i : ι, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (k : ι) :
    let ε := √(1 / ((Fintype.card ι : ℝ) * T))
    ∑ t ∈ range T, ∑ a : ι, fplExpertsProb ε ℓ t a * ℓ t a ≤
      ∑ t ∈ range T, ℓ t k + 2 * √((Fintype.card ι : ℝ) * T) := by
  intro ε
  have hD (a b : ι) (u : ι → ℝ) (hu : u ∈ Set.Icc (0 : ι → ℝ) 1) :
      Pi.single a (1 : ℝ) ⬝ᵥ u - Pi.single b (1 : ℝ) ⬝ᵥ u ≤ 1 := by
    simp only [single_dotProduct, one_mul]
    have hb0 : 0 ≤ u b := hu.1 b
    have ha1 : u a ≤ 1 := hu.2 a
    linarith
  have hspan (t : ℕ) (ht : t < T) (a b : ι) :
      Pi.single a (1 : ℝ) ⬝ᵥ ℓ t - Pi.single b (1 : ℝ) ⬝ᵥ ℓ t ≤ 1 := by
    simp only [single_dotProduct, one_mul]
    linarith [(hℓ t ht b).1, (hℓ t ht a).2]
  have hl1 (t : ℕ) (ht : t < T) : ∑ i : ι, |ℓ t i| ≤ Fintype.card ι := by
    calc ∑ i : ι, |ℓ t i| ≤ ∑ _i : ι, (1 : ℝ) :=
          sum_le_sum fun i _ => by
            rw [abs_of_nonneg (hℓ t ht i).1]
            exact (hℓ t ht i).2
      _ = Fintype.card ι := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  simpa only [one_mul, single_dotProduct, fplExpertsProb] using
    fpl_regret_le_sqrt (fun a : ι => Pi.single a (1 : ℝ)) zero_lt_one zero_lt_one
      (Nat.cast_pos.mpr Fintype.card_pos) hT hD hspan hl1 k

end ExpertsSpecialization

end Cslib.MachineLearning.OnlineLearning.FPL
