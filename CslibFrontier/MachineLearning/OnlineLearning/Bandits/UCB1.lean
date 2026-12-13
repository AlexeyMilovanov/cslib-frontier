/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Stochastic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The UCB1 algorithm for stochastic multi-armed bandits

The **UCB1** policy of Auer, Cesa-Bianchi and Fischer ([AuerCesaBianchiFischer2002, §2.1,
Figure 1 and Theorem 1], locator not re-verified against primary PDF) is a deterministic,
horizon-free index policy for `[0, 1]`-bounded stochastic `K`-armed bandits (`StochasticBandit ι`):

* **Initialization:** while any arm has not yet been pulled (`pullCount hist i = 0`), pull the
  least unpulled arm in the arm order `[LinearOrder ι]`. After `K = Fintype.card ι` plays every arm
  has been pulled once (`one_le_pullCount_ucb1`).
* **Upper-confidence loop:** once every arm has been pulled at least once (`t = hist.length ≥ K`),
  pull an arm maximizing the upper confidence index (`ucb1Index`) `x̄_i + √(2 ln t / n_i)`,
  breaking ties deterministically toward the least arm in `[LinearOrder ι]` (`ucb1Policy`).

Because `ucb1Policy` is a `DeterministicPolicy ι`, it accesses only the observed `(arm, value)`
pairs of previous pulls, and its deterministic tie-breaking makes it Borel-measurable
(`ucb1Policy_isMeasurable`).

## Proof overview

1. **Hoeffding sub-Gaussian tails on the reward stack**: under `B.sampleMeasure T`, the first `m`
   entries of arm `i`'s reward stack are independent `[0, 1]` a.e. random variables with mean
   `B.mean i`. Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
   `HasSubgaussianMGF.sum_of_iIndepFun` yield one-sided sub-Gaussian tails `≤ exp (-2 m c²)`; at
   the UCB radius `c = √(2 ln t / m)` (`t ≥ 2`), each tail is at most `1 / t ^ 4`.
2. **Expected pulls of suboptimal arms** (`ucb1_expectedPulls_le_add_two`): for any arm `i` with
   `Δ_i = B.gap i > 0`, partitioning the pulls of `i` before and after `ℓ = ⌈8 ln T / Δ_i²⌉₊` leaves
   only rounds `t ∈ [K, T)` where either the optimal arm `i*` under-performs by `√(2 ln t / s)` for
   some `s ∈ [1, t]` or arm `i` over-performs by `√(2 ln t / s_i)` for some `s_i ∈ [ℓ, t]`. Because
   the two events decouple across `s` and `s_i`, the union bound at round `t ≥ K ≥ 2` costs at most
   `2 t * t⁻⁴ = 2 / t³ ≤ 1 / (t - 1) - 1 / t`, which telescopes to at most `1`. Together with
   `ℓ ≤ 8 ln T / Δ_i² + 1`, this gives the sharp finite-time pull bound
   `B.expectedPulls ucb1Policy T i ≤ 8 * log T / (B.gap i) ^ 2 + 2` (sharpening `1 + π² / 3`
   since `2 < 4 < 1 + π² / 3`).
3. **Instance-dependent logarithmic regret and `O(√(K T ln T))` minimax regret**:
   - Combining `ucb1_expectedPulls_le_add_two` with Wald's identity
     (`B.stochasticRegret_eq_pseudoRegret`) proves both the sharpened bound with constant `2`
     (`ucb1_stochasticRegret_le_sharp`) and the exact display of
     [AuerCesaBianchiFischer2002, Theorem 1] (`ucb1_stochasticRegret_le`):
     `B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + (1 + π² / 3) ∑_i Δ_i`.
   - Applying Cauchy–Schwarz across arms
     (`(Δ_i 𝔼[N_i])² = 𝔼[N_i] (Δ_i² 𝔼[N_i]) ≤ 𝔼[N_i] (8 ln T + 2)`) yields problem-independent
     minimax bounds `√(K T (8 ln T + 2))` for all `T ≥ 1` (`ucb1_stochasticRegret_le_sqrt_add`)
     and `2 √(3 K T ln T)` for all `T ≥ 2` (`ucb1_stochasticRegret_le_sqrt`, compare
     [BubeckCesaBianchi2012, Theorem 2.1], locator not re-verified against primary PDF).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Index`: upper confidence index
  `empiricalMean hist i + √(2 * log hist.length / pullCount hist i)`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Policy`: deterministic `UCB1` policy.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Policy_isMeasurable`: Borel measurability of
  `ucb1Policy`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.one_le_pullCount_ucb1`: after `K` rounds, every arm
  has been pulled at least once.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_expectedPulls_le_add_two`: suboptimal arm pull
  bound `𝔼[N_i(T)] ≤ 8 ln T / Δ_i² + 2`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sharp`: logarithmic
  instance-dependent expected regret ([AuerCesaBianchiFischer2002, Theorem 1], locator not
  re-verified against primary PDF).
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sqrt_add`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sqrt`: minimax
  `O(√(K T ln T))` expected regret bounds.

## References

* [P. Auer, N. Cesa-Bianchi, P. Fischer, *Finite-Time Analysis of the Multiarmed Bandit
  Problem*][AuerCesaBianchiFischer2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

section Policy

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Upper confidence index `x̄_i + √(2 ln t / n_i)` of arm `i` after transcript `hist`
([AuerCesaBianchiFischer2002, Figure 1], locator not re-verified against primary PDF). -/
noncomputable def ucb1Index (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  empiricalMean hist i + √(2 * log hist.length / pullCount hist i)

omit [Fintype ι] in
theorem ucb1Index_def (hist : List (BanditStep ι)) (i : ι) :
    ucb1Index hist i = empiricalMean hist i + √(2 * log hist.length / pullCount hist i) := by
  rw [ucb1Index]

/-- Arms not yet pulled in `hist`. -/
def unpulledArms (hist : List (BanditStep ι)) : Finset ι :=
  univ.filter fun i => pullCount hist i = 0

@[simp]
theorem mem_unpulledArms (hist : List (BanditStep ι)) (i : ι) :
    i ∈ unpulledArms hist ↔ pullCount hist i = 0 := by
  simp [unpulledArms]

/-- Deterministic arm selection of `UCB1`: pull the least unpulled arm if any exists; otherwise pull
the least arm maximizing `ucb1Index hist`. -/
private noncomputable def ucb1Choose [Nonempty ι] (hist : List (BanditStep ι)) : ι :=
  if h : (unpulledArms hist).Nonempty then
    (unpulledArms hist).min' h
  else
    let M := univ.filter fun i : ι => ∀ j : ι, ucb1Index hist j ≤ ucb1Index hist i
    have hM : M.Nonempty := by
      obtain ⟨i, _, hi⟩ := exists_max_image univ (ucb1Index hist) univ_nonempty
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j => hi j (mem_univ j)⟩⟩
    M.min' hM

/-- The deterministic `UCB1` bandit policy ([AuerCesaBianchiFischer2002, §2.1, Figure 1]). -/
noncomputable def ucb1Policy [Nonempty ι] : DeterministicPolicy ι where
  choose := ucb1Choose

private theorem ucb1Policy_choose [Nonempty ι] (hist : List (BanditStep ι)) :
    ucb1Policy.choose hist = ucb1Choose hist := by
  rw [ucb1Policy]

/-- While any arm is unpulled, `UCB1` selects the least unpulled arm. -/
theorem ucb1Policy_choose_of_nonempty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : (unpulledArms hist).Nonempty) :
    ucb1Policy.choose hist = (unpulledArms hist).min' h := by
  simp only [ucb1Policy_choose, ucb1Choose, h, ↓reduceDIte]

/-- When all arms have been pulled (`unpulledArms hist = ∅`), the arm chosen by `UCB1` maximizes
`ucb1Index hist` across all arms. -/
theorem ucb1Index_le_choose_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) (j : ι) :
    ucb1Index hist j ≤ ucb1Index hist (ucb1Policy.choose hist) := by
  simp only [ucb1Policy_choose, ucb1Choose, h, ↓reduceDIte]
  exact (mem_filter.mp
    (min'_mem (univ.filter fun m : ι => ∀ k : ι, ucb1Index hist k ≤ ucb1Index hist m) _)).2 j

/-- Deterministic tie-breaking of `UCB1`: when all arms have been pulled,
`ucb1Policy.choose hist ≤ i` for every arm `i` maximizing `ucb1Index hist`. -/
theorem ucb1Policy_choose_le_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) {i : ι}
    (hi : ∀ j : ι, ucb1Index hist j ≤ ucb1Index hist i) :
    ucb1Policy.choose hist ≤ i := by
  simp only [ucb1Policy_choose, ucb1Choose, h, ↓reduceDIte]
  exact min'_le _ i (mem_filter.mpr ⟨mem_univ i, hi⟩)

omit [Fintype ι] in
/-- For any measurable family of real-valued scores indexed by a finite linear order `ι`, the fiber
where `i` is the least maximizer is measurable. -/
private theorem measurableSet_least_argmax {α : Type*} [MeasurableSpace α] [Finite ι]
    (score : α → ι → ℝ) (hscore : ∀ j : ι, Measurable fun x => score x j)
    (choose : α → ι) (hmax : ∀ x j, score x j ≤ score x (choose x))
    (hle : ∀ x k, (∀ j, score x j ≤ score x k) → choose x ≤ k) (i : ι) :
    MeasurableSet {x : α | choose x = i} := by
  have heq : {x : α | choose x = i} =
      (⋂ j : ι, {x | score x j ≤ score x i}) ∩
        ⋂ k ∈ {k : ι | k < i}, (⋂ j : ι, {x | score x j ≤ score x k})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, not_forall]
    refine ⟨fun h => ⟨fun j => h ▸ hmax x j, fun k hki => by_contra fun hall =>
        not_le_of_gt hki (h ▸ hle x k (by simpa using hall))⟩,
      fun ⟨hi_max, hlt_not⟩ => le_antisymm (hle x i hi_max) (by_contra fun hlt => ?_)⟩
    obtain ⟨j, hj⟩ := hlt_not (choose x) (not_le.mp hlt)
    exact hj (hmax x j)
  rw [heq]
  exact (MeasurableSet.iInter fun j => measurableSet_le (hscore j) (hscore i)).inter <|
    (Set.toFinite {k : ι | k < i}).measurableSet_biInter fun k _ =>
      (MeasurableSet.iInter fun j => measurableSet_le (hscore j) (hscore k)).compl

/-- `ucb1Policy` is Borel-measurable: for fixed past arms `arms : Fin t → ι`, pull counts and
`unpulledArms` do not depend on the observed reward values `vals : Fin t → ℝ`, and the index
maximizer fiber is a finite Boolean combination of linear half-spaces. -/
theorem ucb1Policy_isMeasurable [Nonempty ι] : (ucb1Policy (ι := ι)).IsMeasurable := by
  rw [DeterministicPolicy.isMeasurable_def]
  intro t arms i
  let H (vals : Fin t → ℝ) : List (BanditStep ι) := List.ofFn fun r => ⟨arms r, vals r⟩
  have hpull_const (vals : Fin t → ℝ) (j : ι) :
      pullCount (H vals) j = (univ.filter fun r : Fin t => arms r = j).card := pullCount_ofFn _ j
  have hunpulled_const (vals : Fin t → ℝ) : unpulledArms (H vals) = unpulledArms (H 0) := by
    ext j
    simp [unpulledArms, hpull_const]
  by_cases hun : (unpulledArms (H 0)).Nonempty
  · have hconst (vals : Fin t → ℝ) :
        ucb1Policy.choose (H vals) = (unpulledArms (H 0)).min' hun := by
      rw [ucb1Policy_choose_of_nonempty (by rwa [hunpulled_const])]
      simp_rw [hunpulled_const vals]
    by_cases hi : (unpulledArms (H 0)).min' hun = i
    · have hset : {vals : Fin t → ℝ | ucb1Policy.choose (H vals) = i} = Set.univ := by
        ext vals
        simp [hconst vals, hi]
      exact hset ▸ MeasurableSet.univ
    · have hset : {vals : Fin t → ℝ | ucb1Policy.choose (H vals) = i} = ∅ := by
        ext vals
        simp [hconst vals, hi]
      exact hset ▸ MeasurableSet.empty
  · have hmeas_idx (j : ι) : Measurable fun vals : Fin t → ℝ => ucb1Index (H vals) j := by
      have hmeas_sum : Measurable fun vals : Fin t → ℝ => feedbackSum (H vals) j := by
        rw [show (fun vals => feedbackSum (H vals) j) =
            fun vals => ∑ r : Fin t, if arms r = j then vals r else 0 from
          funext fun _ => feedbackSum_ofFn _ j]
        exact Finset.measurable_sum univ fun r _ => by
          by_cases hr : arms r = j <;> simp only [hr, ↓reduceIte]
          exacts [measurable_pi_apply r, measurable_const]
      rw [show (fun vals => ucb1Index (H vals) j) = fun vals =>
          feedbackSum (H vals) j / ((univ.filter fun r : Fin t => arms r = j).card : ℝ) +
            √(2 * log t / ((univ.filter fun r : Fin t => arms r = j).card : ℝ)) from
        funext fun vals => by simp [ucb1Index_def, empiricalMean_def, hpull_const, H]]
      exact (hmeas_sum.div_const _).add measurable_const
    exact measurableSet_least_argmax (fun vals j => ucb1Index (H vals) j) hmeas_idx
      (fun vals => ucb1Policy.choose (H vals))
      (fun vals j => ucb1Index_le_choose_of_unpulled_empty (by rwa [hunpulled_const]) j)
      (fun vals _ hk => ucb1Policy_choose_le_of_unpulled_empty (by rwa [hunpulled_const]) hk) i

/-- Initialization invariant: at round `r`, either every arm has been pulled at least once or at
least `r` distinct arms have been pulled. -/
private theorem card_pulled_ge_min [Nonempty ι] {T : ℕ} (X : ι × Fin T → ℝ) (r : ℕ) :
    min r (Fintype.card ι) ≤
      (univ.filter fun i : ι => 0 < pullCount (runStochastic ucb1Policy X r) i).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    set hist := runStochastic ucb1Policy X r
    set S := univ.filter fun i : ι => 0 < pullCount hist i
    set S' := univ.filter fun i : ι => 0 < pullCount (runStochastic ucb1Policy X (r + 1)) i
    have hsub : S ⊆ S' := fun j hj => by
      simp only [S, S', mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.trans_le (pullCount_runStochastic_mono ucb1Policy X (Nat.le_succ r) j)
    by_cases hun : (unpulledArms hist).Nonempty
    · set a := ucb1Choose hist
      have ha_zero : pullCount hist a = 0 := by
        have ha_mem : a ∈ unpulledArms hist := by
          simp only [a, ucb1Choose, hun, ↓reduceDIte]
          exact min'_mem _ hun
        exact (mem_filter.mp ha_mem).2
      have ha_not : a ∉ S := by simp [S, ha_zero]
      have ha_in : a ∈ S' := by
        simp only [S', mem_filter, mem_univ, true_and, runStochastic_succ, pullCount_append,
          pullCount_singleton, ucb1Policy_choose, ← show hist = runStochastic ucb1Policy X r from
            rfl, ← show a = ucb1Choose hist from rfl, ↓reduceIte]
        omega
      have hcard := card_le_card (insert_subset ha_in hsub)
      rw [card_insert_of_notMem ha_not] at hcard
      have hleK : S'.card ≤ Fintype.card ι := card_le_univ S'
      omega
    · have hall : S = univ := eq_univ_of_forall fun j => mem_filter.mpr ⟨mem_univ j,
        by_contra fun h0 =>
          hun ⟨j, mem_filter.mpr ⟨mem_univ j, Nat.eq_zero_of_le_zero (by omega)⟩⟩⟩
      have hcard : Fintype.card ι ≤ S'.card :=
        (by simp [hall] : S.card = Fintype.card ι) ▸ card_le_card hsub
      omega

/-- After `K = Fintype.card ι` rounds, `UCB1` has pulled every arm at least once. -/
theorem one_le_pullCount_ucb1 [Nonempty ι] {T t : ℕ} (X : ι × Fin T → ℝ)
    (ht : Fintype.card ι ≤ t) (i : ι) :
    1 ≤ pullCount (runStochastic ucb1Policy X t) i := by
  have hcard := card_pulled_ge_min X t
  rw [min_eq_right ht] at hcard
  have heq : (univ.filter fun j : ι => 0 < pullCount (runStochastic ucb1Policy X t) j) = univ :=
    eq_of_subset_of_card_le (subset_univ _) hcard
  have hi : i ∈ univ.filter (fun j : ι => 0 < pullCount (runStochastic ucb1Policy X t) j) :=
    heq.symm ▸ mem_univ i
  exact Nat.succ_le_of_lt (mem_filter.mp hi).2

/-- In any round `r < Fintype.card ι` (and overall whenever an arm has `pullCount = 0`), `UCB1`
only pulls unpulled arms; hence if `pullCount hist i ≥ 1` and `UCB1` pulls `i` at round `t`, we must
have `Fintype.card ι ≤ t`. -/
private theorem card_le_of_choose_of_pos [Nonempty ι] {T t : ℕ} (X : ι × Fin T → ℝ) {i : ι}
    (hpos : 1 ≤ pullCount (runStochastic ucb1Policy X t) i)
    (hchoose : ucb1Policy.choose (runStochastic ucb1Policy X t) = i) :
    Fintype.card ι ≤ t := by
  by_contra hlt
  set hist := runStochastic ucb1Policy X t
  have hun : (unpulledArms hist).Nonempty := by_contra fun hemp => by
    have hall : ∀ j : ι, 1 ≤ pullCount hist j := fun j => by_contra fun hj0 =>
      hemp ⟨j, mem_filter.mpr ⟨mem_univ j, Nat.eq_zero_of_le_zero (by omega)⟩⟩
    have hsum : Fintype.card ι ≤ t := by
      calc Fintype.card ι = ∑ _j : ι, 1 := by simp
        _ ≤ ∑ j : ι, pullCount hist j := sum_le_sum fun j _ => hall j
        _ = t := (sum_pullCount_eq_length hist).trans (length_runStochastic ucb1Policy X t)
    omega
  have hmem : i ∈ unpulledArms hist := by
    simp only [← hchoose, ucb1Policy_choose, ucb1Choose, hun, ↓reduceDIte]
    exact min'_mem _ hun
  have h0 : pullCount hist i = 0 := (mem_filter.mp hmem).2
  omega

end Policy

/-! ### Hoeffding concentration on the reward stack and suboptimal pull bound -/

section Regret

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Prefix empirical average `(∑_{r < m} X (i, r)) / m` on arm `i`'s reward stack (`m ≤ T`). -/
private noncomputable def stackMean {T : ℕ} (X : ι × Fin T → ℝ) (i : ι) (m : ℕ) (hmT : m ≤ T) :
    ℝ :=
  (∑ r : Fin m, X (i, ⟨r.val, r.isLt.trans_le hmT⟩)) / m

omit [Fintype ι] in
/-- When `t ≤ T`, `empiricalMean (runStochastic pol X t) i` equals `stackMean` at `pullCount`. -/
private theorem empiricalMean_runStochastic_eq_stackMean (pol : DeterministicPolicy ι)
    {T t : ℕ} (ht : t ≤ T) (X : ι × Fin T → ℝ) (i : ι) :
    empiricalMean (runStochastic pol X t) i =
      stackMean X i (pullCount (runStochastic pol X t) i)
        ((pullCount_le_length _ i).trans (ht.trans_eq' (length_runStochastic pol X t).symm)) := by
  rw [stackMean, empiricalMean_def, feedbackSum_runStochastic_eq pol X ht i]
  congr 1
  exact Fin.sum_ite_lt_eq_sum_fin
    ((pullCount_le_length _ i).trans (ht.trans_eq' (length_runStochastic pol X t).symm))
    (fun s => X (i, s))

omit [LinearOrder ι] in
/-- Sub-Gaussian MGF of `∑_{r < m} (X (i, r) - μ_i)` and `∑_{r < m} (μ_i - X (i, r))` under
`B.sampleMeasure T` (`Variance proxy = m / 4`). -/
private theorem hasSubgaussianMGF_stack_sum_sub (B : StochasticBandit ι) {T : ℕ} (i : ι)
    {m : ℕ} (hmT : m ≤ T) :
    HasSubgaussianMGF
        (fun X : ι × Fin T → ℝ =>
          ∑ r : Fin m, (X (i, ⟨r.val, r.isLt.trans_le hmT⟩) - B.mean i))
        (m * (‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (B.sampleMeasure T) ∧
      HasSubgaussianMGF
        (fun X : ι × Fin T → ℝ =>
          ∑ r : Fin m, (B.mean i - X (i, ⟨r.val, r.isLt.trans_le hmT⟩)))
        (m * (‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (B.sampleMeasure T) := by
  rw [B.sampleMeasure_def]
  let emb (r : Fin m) : ι × Fin T := (i, ⟨r.val, r.isLt.trans_le hmT⟩)
  have hemb_inj : Function.Injective emb := fun _ _ h => Fin.ext (Fin.mk.inj (Prod.mk.inj h).2)
  have hcoord_pos (r : Fin m) :
      HasSubgaussianMGF (fun X : ι × Fin T → ℝ => X (emb r) - B.mean i)
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (Measure.pi fun p => B.law p.1) := by
    have hmp := measurePreserving_eval (fun p : ι × Fin T => B.law p.1) (emb r)
    have hmean : ∫ X, X (emb r) ∂(Measure.pi fun p => B.law p.1) = B.mean i := by
      have hid := integral_map (μ := Measure.pi fun p => B.law p.1)
        (measurable_pi_apply (emb r)).aemeasurable (f := id) aestronglyMeasurable_id
      rw [B.mean_def, ← hmp.map_eq]
      exact hid.symm
    have hae : ∀ᵐ X ∂(Measure.pi fun p => B.law p.1), X (emb r) ∈ Set.Icc (0 : ℝ) 1 :=
      hmp.quasiMeasurePreserving.ae (B.mem_unitInterval i)
    simpa [hmean] using hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun p => B.law p.1)
      (measurable_pi_apply (emb r)).aemeasurable hae
  have hind_pos : iIndepFun (fun (r : Fin m) (X : ι × Fin T → ℝ) => X (emb r) - B.mean i)
      (Measure.pi fun p => B.law p.1) :=
    (iIndepFun_pi (μ := fun p : ι × Fin T => B.law p.1) (X := fun p x => x - B.mean p.1)
      fun _ => (measurable_id.sub measurable_const).aemeasurable).precomp hemb_inj
  have hsum_pos := HasSubgaussianMGF.sum_of_iIndepFun hind_pos (s := univ) fun r _ => hcoord_pos r
  have hsum_neg := hsum_pos.neg
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_pos hsum_neg
  exact ⟨hsum_pos, hsum_neg.congr (ae_of_all _ fun X => by simp [Pi.neg_apply, emb])⟩

omit [LinearOrder ι] in
/-- Upper and lower Hoeffding tail bounds at the UCB radius `√(2 ln t / m)` (`t ≥ 2`, `1 ≤ m ≤ T`):
both probabilities are at most `1 / t ^ 4`. -/
private theorem measureReal_stackMean_deviation_le (B : StochasticBandit ι) {T t m : ℕ}
    (ht2 : 2 ≤ t) (hm : 0 < m) (hmT : m ≤ T) (i : ι) :
    (B.sampleMeasure T).real
        {X | B.mean i + √(2 * log t / m) ≤ stackMean X i m hmT} ≤ 1 / (t : ℝ) ^ 4 ∧
      (B.sampleMeasure T).real
        {X | stackMean X i m hmT ≤ B.mean i - √(2 * log t / m)} ≤ 1 / (t : ℝ) ^ 4 := by
  obtain ⟨hpos, hneg⟩ := hasSubgaussianMGF_stack_sum_sub B i hmT
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htR : (0 : ℝ) < t := by positivity
  have hlog : 0 < log t := log_pos (by exact_mod_cast ht2)
  set c := √(2 * log t / m)
  have hc0 : 0 ≤ m * c := by positivity
  have hexp : exp (-(m * c) ^ 2 / (2 * ((m * (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) =
      1 / (t : ℝ) ^ 4 := by
    have harg : -(m * c) ^ 2 / (2 * ((m * (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
        -(4 * log t) := by
      push_cast
      rw [sub_zero, norm_one, mul_pow, sq_sqrt (by positivity)]
      field_simp
      ring
    rw [harg, exp_neg, show (4 : ℝ) * log t = (4 : ℕ) * log t by norm_num, exp_natCast_mul,
      exp_log htR, one_div]
  constructor
  · refine le_trans (measureReal_mono fun X hX => ?_) ((hpos.measure_ge_le hc0).trans_eq hexp)
    simp only [Set.mem_ofPred_eq, stackMean, le_div_iff₀ hmR, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hX ⊢
    linarith
  · refine le_trans (measureReal_mono fun X hX => ?_) ((hneg.measure_ge_le hc0).trans_eq hexp)
    simp only [Set.mem_ofPred_eq, stackMean, div_le_iff₀ hmR, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hX ⊢
    linarith

/-- Pathwise pull-count decomposition: for any positive threshold `ℓ ≥ 1`, arm `i` is pulled at most
`ℓ` times plus the number of post-initialization rounds `t ∈ [K, T)` at which `UCB1` selects `i`
while `ℓ ≤ pullCount hist_t i`. -/
private theorem pullCount_ucb1_le_add_sum [Nonempty ι] {T ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (X : ι × Fin T → ℝ) (i : ι) :
    pullCount (runStochastic ucb1Policy X T) i ≤
      ℓ + ∑ t ∈ Ico (Fintype.card ι) T,
        if ucb1Policy.choose (runStochastic ucb1Policy X t) = i ∧
            ℓ ≤ pullCount (runStochastic ucb1Policy X t) i
          then 1 else 0 := by
  rw [pullCount_runStochastic_eq_card_filter]
  set S := (range T).filter fun t => ucb1Policy.choose (runStochastic ucb1Policy X t) = i
  set S₁ := S.filter fun t => pullCount (runStochastic ucb1Policy X t) i < ℓ
  set S₂ := S.filter fun t => ℓ ≤ pullCount (runStochastic ucb1Policy X t) i
  have hpart : S.card = S₁.card + S₂.card := by
    simpa only [not_lt] using (card_filter_add_card_filter_not (s := S)
      (p := fun t => pullCount (runStochastic ucb1Policy X t) i < ℓ)).symm
  have hcard₁ : S₁.card ≤ ℓ := by
    have hinj : Set.InjOn (fun t => pullCount (runStochastic ucb1Policy X t) i) S₁ := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases lt_trichotomy t₁ t₂ with h | rfl | h
      · exact absurd heq (pullCount_runStochastic_lt_of_choose ucb1Policy X
          (mem_filter.mp (mem_filter.mp ht₁).1).2 h).ne
      · rfl
      · exact absurd heq.symm (pullCount_runStochastic_lt_of_choose ucb1Policy X
          (mem_filter.mp (mem_filter.mp ht₂).1).2 h).ne
    calc S₁.card = (S₁.image fun t => pullCount (runStochastic ucb1Policy X t) i).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (range ℓ).card := card_le_card fun u hu => by
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
          exact mem_range.mpr (mem_filter.mp ht).2
      _ = ℓ := card_range ℓ
  have hcard₂ : S₂.card ≤ ∑ t ∈ Ico (Fintype.card ι) T,
      if ucb1Policy.choose (runStochastic ucb1Policy X t) = i ∧
          ℓ ≤ pullCount (runStochastic ucb1Policy X t) i
        then 1 else 0 := by
    rw [← card_filter]
    refine card_le_card fun t ht => ?_
    obtain ⟨htS, hge⟩ := mem_filter.mp ht
    obtain ⟨htT, hch⟩ := mem_filter.mp htS
    exact mem_filter.mpr
      ⟨mem_Ico.mpr ⟨card_le_of_choose_of_pos X (hℓ.trans hge) hch, mem_range.mp htT⟩, hch, hge⟩
  omega

/-- Elementary telescoping bound `∑_{t ∈ Ico K T} 2 / t³ ≤ 1` for `2 ≤ K`. -/
private theorem sum_Ico_two_div_cube_le_one {K T : ℕ} (hK : 2 ≤ K) :
    ∑ t ∈ Ico K T, (2 / (t : ℝ) ^ 3) ≤ 1 := by
  calc ∑ t ∈ Ico K T, (2 / (t : ℝ) ^ 3)
      ≤ ∑ t ∈ Ico K T, (1 / (t : ℝ) ^ 2) := sum_le_sum fun t ht => by
        have ht2 : 2 ≤ t := hK.trans (mem_Ico.mp ht).1
        rw [div_le_div_iff₀ (pow_pos (by cast_linarith) 3) (pow_pos (by cast_linarith) 2)]
        cast_nlinarith
    _ ≤ 1 / ((K : ℝ) - 1) := Finset.sum_Ico_inv_sq_le hK
    _ ≤ 1 := (div_le_one (by cast_linarith)).mpr (by cast_linarith)

/-- **UCB1 bad-round trichotomy**: if `UCB1` picks a suboptimal arm `i` at a post-initialization
round `t ∈ [K, T)` after at least `8 ln T / Δ_i²` pulls of `i`, then either the optimal arm `iStar`
under-concentrates at some pull count `s ∈ [1, t]` or arm `i` over-concentrates at some
`s ∈ [1, t]`. -/
private theorem ucb1_badRound_trichotomy [Nonempty ι] (B : StochasticBandit ι) {T t ℓ : ℕ}
    (hKt : Fintype.card ι ≤ t) (htT : t < T) {i iStar : ι}
    (hiStar : B.mean iStar = B.bestMean) (hgap : 0 < B.gap i)
    (hx_le_ℓ : 8 * log T / B.gap i ^ 2 ≤ ℓ) {X : ι × Fin T → ℝ}
    (hch : ucb1Policy.choose (runStochastic ucb1Policy X t) = i)
    (hℓ_le_ni : ℓ ≤ pullCount (runStochastic ucb1Policy X t) i) :
    ∃ s : Fin t,
      stackMean X iStar (s.val + 1) (Nat.succ_le_of_lt (s.isLt.trans htT)) ≤
          B.mean iStar - √(2 * log t / (s.val + 1 : ℕ)) ∨
        B.mean i + √(2 * log t / (s.val + 1 : ℕ)) ≤
          stackMean X i (s.val + 1) (Nat.succ_le_of_lt (s.isLt.trans htT)) := by
  let hist := runStochastic ucb1Policy X t
  have hun_empty : ¬ (unpulledArms hist).Nonempty := fun ⟨j, hj⟩ => by
    have h0 : pullCount (runStochastic ucb1Policy X t) j = 0 := (mem_filter.mp hj).2
    have h1 := one_le_pullCount_ucb1 X hKt j
    omega
  have hidx_le : ucb1Index hist iStar ≤ ucb1Index hist i :=
    hch ▸ ucb1Index_le_choose_of_unpulled_empty hun_empty iStar
  set s_star := pullCount hist iStar
  set s_i := pullCount hist i
  have hs_star_1 : 1 ≤ s_star := one_le_pullCount_ucb1 X hKt iStar
  have hs_i_1 : 1 ≤ s_i := one_le_pullCount_ucb1 X hKt i
  have hs_star_t : s_star ≤ t := (pullCount_le_length hist iStar).trans_eq (length_runStochastic ..)
  have hs_i_t : s_i ≤ t := (pullCount_le_length hist i).trans_eq (length_runStochastic ..)
  rw [ucb1Index_def, ucb1Index_def, length_runStochastic ucb1Policy X t,
    empiricalMean_runStochastic_eq_stackMean ucb1Policy htT.le X iStar,
    empiricalMean_runStochastic_eq_stackMean ucb1Policy htT.le X i] at hidx_le
  have hbonus_le : 2 * √(2 * log t / s_i) ≤ B.gap i := by
    have hlog_le : log t ≤ log T :=
      log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast htT.le)
    have hsi_ge : 8 * log T / B.gap i ^ 2 ≤ s_i := hx_le_ℓ.trans (by exact_mod_cast hℓ_le_ni)
    have hfrac : 2 * log t / s_i ≤ (B.gap i / 2) ^ 2 := by
      rw [div_le_iff₀ (by cast_linarith [hs_i_1])]
      have hmul : (B.gap i / 2) ^ 2 * (8 * log T / B.gap i ^ 2) = 2 * log T := by
        have := hgap.ne'
        field_simp
        ring
      linarith [mul_le_mul_of_nonneg_left hsi_ge (sq_nonneg (B.gap i / 2))]
    linarith [(sqrt_le_sqrt hfrac).trans_eq (sqrt_sq (by positivity))]
  by_contra hneither
  push Not at hneither
  have h1 := (hneither ⟨s_star - 1, by omega⟩).1
  have h2 := (hneither ⟨s_i - 1, by omega⟩).2
  simp only [show s_star - 1 + 1 = s_star by omega, show s_i - 1 + 1 = s_i by omega] at h1 h2
  have hgap_eq : B.mean iStar - B.mean i = B.gap i := by rw [B.gap_def, hiStar]
  linarith

/-- Union-bound probability estimate at a post-initialization round `t ∈ [K, T)` for `UCB1`:
the bad-round event has probability at most `2 / t ^ 3`. -/
private theorem measureReal_badRound_le [Nonempty ι] (B : StochasticBandit ι) {T t ℓ : ℕ}
    (hK2 : 2 ≤ Fintype.card ι) (hKt : Fintype.card ι ≤ t) (htT : t < T) {i iStar : ι}
    (hiStar : B.mean iStar = B.bestMean) (hgap : 0 < B.gap i)
    (hx_le_ℓ : 8 * log T / B.gap i ^ 2 ≤ ℓ) :
    (B.sampleMeasure T).real
        {X : ι × Fin T → ℝ | ucb1Policy.choose (runStochastic ucb1Policy X t) = i ∧
          ℓ ≤ pullCount (runStochastic ucb1Policy X t) i} ≤
      2 / (t : ℝ) ^ 3 := by
  let E (p : Bool × Fin t) : Set (ι × Fin T → ℝ) :=
    if p.1 then
      {X | stackMean X iStar (p.2.val + 1) (Nat.succ_le_of_lt (p.2.isLt.trans htT)) ≤
        B.mean iStar - √(2 * log t / (p.2.val + 1 : ℕ))}
    else
      {X | B.mean i + √(2 * log t / (p.2.val + 1 : ℕ)) ≤
        stackMean X i (p.2.val + 1) (Nat.succ_le_of_lt (p.2.isLt.trans htT))}
  refine (measureReal_le_card_mul (B.sampleMeasure T) (univ : Finset (Bool × Fin t)) E
    (c := 1 / (t : ℝ) ^ 4) ?_ ?_).trans_eq ?_
  · intro X ⟨hch, hℓ_le_ni⟩
    obtain ⟨s, h1 | h2⟩ := ucb1_badRound_trichotomy B hKt htT hiStar hgap hx_le_ℓ hch hℓ_le_ni
    · exact ⟨(true, s), mem_univ _, h1⟩
    · exact ⟨(false, s), mem_univ _, h2⟩
  · rintro ⟨_ | _, s⟩ _
    · exact (measureReal_stackMean_deviation_le B (hK2.trans hKt) (Nat.succ_pos _) _ i).1
    · exact (measureReal_stackMean_deviation_le B (hK2.trans hKt) (Nat.succ_pos _) _ iStar).2
  · simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat]
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- **Expected pulls of a suboptimal arm under `UCB1`** (sharpened step of
[AuerCesaBianchiFischer2002, Theorem 1], locator not re-verified against primary PDF): for every
`T ≥ 1` and every suboptimal arm `i` (`B.gap i > 0`),
`B.expectedPulls ucb1Policy T i ≤ 8 * log T / (B.gap i) ^ 2 + 2`. -/
theorem ucb1_expectedPulls_le_add_two [Nonempty ι] (B : StochasticBandit ι) {T : ℕ} (hT : 1 ≤ T)
    {i : ι} (hgap : 0 < B.gap i) :
    B.expectedPulls ucb1Policy T i ≤ 8 * log T / B.gap i ^ 2 + 2 := by
  obtain ⟨iStar, hiStar_mean, _⟩ := B.exists_optimal_arm
  have hK2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, iStar, fun h => by
    subst h
    rw [B.gap_def, hiStar_mean, sub_self] at hgap
    exact lt_irrefl 0 hgap⟩
  rcases eq_or_lt_of_le hT with rfl | hT2
  · have hsum := B.sum_expectedPulls_eq ucb1Policy_isMeasurable 1
    have hsingle := single_le_sum (fun j _ => B.expectedPulls_nonneg ucb1Policy 1 j) (mem_univ i)
    simp only [Nat.cast_one, log_one, mul_zero, zero_div, zero_add] at hsum ⊢
    linarith
  have hlogT_pos : 0 < log T := log_pos (by exact_mod_cast hT2)
  set x := 8 * log T / B.gap i ^ 2
  have hx_pos : 0 < x := by positivity
  set ℓ := ⌈x⌉₊
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr hx_pos
  have hℓ_le : (ℓ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  let badRound (t : ℕ) : Set (ι × Fin T → ℝ) :=
    {X | ucb1Policy.choose (runStochastic ucb1Policy X t) = i ∧
      ℓ ≤ pullCount (runStochastic ucb1Policy X t) i}
  have hbad_meas (t : ℕ) : MeasurableSet (badRound t) :=
    (measurableSet_choose_runStochastic ucb1Policy ucb1Policy_isMeasurable t i).inter
      ((measurable_pullCount ucb1Policy ucb1Policy_isMeasurable t i) measurableSet_Ici)
  have hint_bad : ∀ t ∈ Ico (Fintype.card ι) T,
      Integrable ((badRound t).indicator fun _ => (1 : ℝ)) (B.sampleMeasure T) := fun t _ =>
    Integrable.of_mem_Icc 0 1 (measurable_const.indicator (hbad_meas t)).aemeasurable
      (ae_of_all _ fun X => by by_cases h : X ∈ badRound t <;> simp [h])
  have hint_le := integral_mono (B.integrable_pullCount ucb1Policy_isMeasurable T i)
    ((integrable_const (ℓ : ℝ)).add (integrable_finsetSum _ hint_bad)) fun X => by
      have hnat : (pullCount (runStochastic ucb1Policy X T) i : ℝ) ≤
          (ℓ : ℝ) + ∑ t ∈ Ico (Fintype.card ι) T,
            if ucb1Policy.choose (runStochastic ucb1Policy X t) = i ∧
                ℓ ≤ pullCount (runStochastic ucb1Policy X t) i
              then (1 : ℝ) else 0 := by exact_mod_cast pullCount_ucb1_le_add_sum hℓ1 X i
      simpa [Set.indicator_apply, badRound] using hnat
  simp only [Pi.add_apply] at hint_le
  rw [← B.expectedPulls_def, integral_add (integrable_const _) (integrable_finsetSum _ hint_bad),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_finsetSum _ hint_bad] at hint_le
  have hsum_prob : (∑ t ∈ Ico (Fintype.card ι) T,
      ∫ X, (badRound t).indicator (fun _ => (1 : ℝ)) X ∂(B.sampleMeasure T)) ≤ 1 := by
    calc _ = ∑ t ∈ Ico (Fintype.card ι) T, (B.sampleMeasure T).real (badRound t) :=
          sum_congr rfl fun t _ => by
            rw [integral_indicator_const _ (hbad_meas t), smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ Ico (Fintype.card ι) T, (2 / (t : ℝ) ^ 3) :=
          sum_le_sum fun t ht => measureReal_badRound_le B hK2 (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
            hiStar_mean hgap (Nat.le_ceil x)
      _ ≤ 1 := sum_Ico_two_div_cube_le_one hK2
  linarith

/-- **Sharpened logarithmic expected regret of `UCB1`** (sharpening the `1 + π² / 3` constant of
[AuerCesaBianchiFischer2002, Theorem 1] to `2`, locator not re-verified against primary PDF): for
every `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + 2 ∑_i Δ_i`. -/
theorem ucb1_stochasticRegret_le_sharp [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      (∑ i ∈ univ.filter (fun i => 0 < B.gap i), 8 * log T / B.gap i) +
        2 * ∑ i : ι, B.gap i := by
  rw [B.stochasticRegret_eq_pseudoRegret ucb1Policy_isMeasurable T, B.pseudoRegret_def]
  have hterm : ∀ i : ι, B.gap i * B.expectedPulls ucb1Policy T i ≤
      (if 0 < B.gap i then 8 * log T / B.gap i else 0) + 2 * B.gap i := fun i => by
    by_cases hpos : 0 < B.gap i
    · simp only [hpos, ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_left (ucb1_expectedPulls_le_add_two B hT hpos) hpos.le
      have hsimp : B.gap i * (8 * log T / B.gap i ^ 2 + 2) = 8 * log T / B.gap i + 2 * B.gap i := by
        have := hpos.ne'
        field_simp
      linarith
    · simp [le_antisymm (le_of_not_gt hpos) (B.gap_nonneg i)]
  calc ∑ i : ι, B.gap i * B.expectedPulls ucb1Policy T i
      ≤ ∑ i : ι, ((if 0 < B.gap i then 8 * log T / B.gap i else 0) + 2 * B.gap i) :=
        sum_le_sum fun i _ => hterm i
    _ = (∑ i ∈ univ.filter (fun i => 0 < B.gap i), 8 * log T / B.gap i) +
          2 * ∑ i : ι, B.gap i := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum]

/-- **Instance-dependent logarithmic regret of `UCB1`** ([AuerCesaBianchiFischer2002, Theorem 1],
locator not re-verified against primary PDF): for any `[0, 1]`-bounded stochastic `K`-armed bandit
`B` and horizon `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + (1 + π² / 3) ∑_i Δ_i`. -/
theorem ucb1_stochasticRegret_le [Nonempty ι] (B : StochasticBandit ι) {T : ℕ} (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      (∑ i ∈ univ.filter (fun i => 0 < B.gap i), 8 * log T / B.gap i) +
        (1 + π ^ 2 / 3) * ∑ i : ι, B.gap i := by
  refine (ucb1_stochasticRegret_le_sharp B hT).trans ?_
  have hpi : (2 : ℝ) ≤ 1 + π ^ 2 / 3 := by
    nlinarith [Real.pi_gt_three]
  have hsum_nonneg : 0 ≤ ∑ i : ι, B.gap i := sum_nonneg fun i _ => B.gap_nonneg i
  gcongr

/-- **Problem-independent (minimax) regret of `UCB1` for `T ≥ 1`**: for every `[0, 1]`-bounded
stochastic `K`-armed bandit `B` and `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ √(K T (8 ln T + 2))`. -/
theorem ucb1_stochasticRegret_le_sqrt_add [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      √((Fintype.card ι : ℝ) * T * (8 * log T + 2)) := by
  rw [B.stochasticRegret_eq_pseudoRegret ucb1Policy_isMeasurable T, B.pseudoRegret_def]
  have hlog_nonneg : 0 ≤ log T := log_nonneg (by exact_mod_cast hT)
  have hsq_arm : ∀ i : ι,
      (B.gap i * B.expectedPulls ucb1Policy T i) ^ 2 ≤
        B.expectedPulls ucb1Policy T i * (8 * log T + 2) := fun i => by
    have hN0 := B.expectedPulls_nonneg ucb1Policy T i
    by_cases hpos : 0 < B.gap i
    · have hgap_sq1 : B.gap i ^ 2 ≤ 1 := by nlinarith [B.gap_le_one i]
      have hΔ2N : B.gap i ^ 2 * B.expectedPulls ucb1Policy T i ≤ 8 * log T + 2 := by
        have hmul := mul_le_mul_of_nonneg_left (ucb1_expectedPulls_le_add_two B hT hpos)
          (sq_nonneg (B.gap i))
        have : B.gap i ^ 2 * (8 * log T / B.gap i ^ 2 + 2) = 8 * log T + 2 * B.gap i ^ 2 := by
          have := (pow_pos hpos 2).ne'
          field_simp
        linarith
      calc (B.gap i * B.expectedPulls ucb1Policy T i) ^ 2
          = B.expectedPulls ucb1Policy T i * (B.gap i ^ 2 * B.expectedPulls ucb1Policy T i) := by
            ring
        _ ≤ B.expectedPulls ucb1Policy T i * (8 * log T + 2) := mul_le_mul_of_nonneg_left hΔ2N hN0
    · rw [le_antisymm (le_of_not_gt hpos) (B.gap_nonneg i), zero_mul, sq, zero_mul]
      positivity
  refine le_sqrt_of_sq_le ?_
  calc (∑ i : ι, B.gap i * B.expectedPulls ucb1Policy T i) ^ 2
      ≤ (univ.card : ℝ) * ∑ i ∈ univ, (B.gap i * B.expectedPulls ucb1Policy T i) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, B.expectedPulls ucb1Policy T i * (8 * log T + 2) := by
        rw [card_univ]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsq_arm i) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) * T * (8 * log T + 2) := by
        rw [← sum_mul, B.sum_expectedPulls_eq ucb1Policy_isMeasurable T, mul_assoc]

/-- **Minimax `O(√(K T ln T))` expected regret of `UCB1`** (compare [BubeckCesaBianchi2012,
Theorem 2.1], locator not re-verified against primary PDF): for every `[0, 1]`-bounded stochastic
`K`-armed bandit `B` and every horizon `T ≥ 2`,
`B.stochasticRegret ucb1Policy T ≤ 2 √(3 K T ln T)`. -/
theorem ucb1_stochasticRegret_le_sqrt [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 2 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      2 * √(3 * (Fintype.card ι : ℝ) * T * log T) := by
  refine (ucb1_stochasticRegret_le_sqrt_add B (by omega)).trans ?_
  have hlog2 : (1 : ℝ) / 2 ≤ log T :=
    (by linarith [log_two_gt_d9] : (1 : ℝ) / 2 ≤ log 2).trans
      (log_le_log zero_lt_two (by exact_mod_cast hT))
  calc √((Fintype.card ι : ℝ) * T * (8 * log T + 2))
      ≤ √((Fintype.card ι : ℝ) * T * (12 * log T)) :=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = √((2 : ℝ) ^ 2 * (3 * (Fintype.card ι : ℝ) * T * log T)) := by
      congr 1
      ring
    _ = 2 * √(3 * (Fintype.card ι : ℝ) * T * log T) := by
        rw [sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]

end Regret

end Cslib.MachineLearning.OnlineLearning.Bandits
