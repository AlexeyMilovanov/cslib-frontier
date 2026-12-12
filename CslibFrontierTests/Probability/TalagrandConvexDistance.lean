/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MartonConditionalTransport
import CslibFrontier.Probability.MartonTransportation
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.TalagrandConvexDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Client tests for Marton transportation, conditional `T₂`, and Talagrand convex distance

Concrete finite non-vacuity and boundary witnesses exercising:
1. `MartonTransportation`: Kantorovich–Rubinstein 1-Lipschitz duality, weighted `T₁` bound,
   good-coordinate extraction, and two-event weighted Hamming concentration.
2. `MartonConditionalTransport`: exact 1D `oneDimT2` values, Dembo's sharp `2 * (1 - θ)` bound on
   `Ber(1 / 3)`, exact TV-optimal coupling diagonal formulas, support-inclusion necessity
   (`klSum < 0` when support inclusion fails), exact 2-bit diagonal tensorization values, strict
   coordinate-order sensitivity (`11 / 36` vs `5 / 18`), and non-uniform Dembo coupling witnesses.
3. `TalagrandConvexDistance`: exact convex distance evaluations (`0`, `1`, `√2`, the mixed-dual
   weight-1 slice `1 / √2`, and empty-set enlargements `{x | d_T(x, ∅) ≤ t} = ∅` plus `A = ∅`
   separation witnesses), primal-dual attainment, exponential-moment bounds, and two-event
   concentration under Dembo (`4 * (1 - θ)`), unconditional (`4`), and uniform Boolean (`2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.TalagrandConvexDistance

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-- Correlated uniform diagonal distribution on `Fin 2 → Bool`: mass `1 / 2` on `(false, false)`
and mass `1 / 2` on `(true, true)`. -/
private noncomputable def diag2PMF : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b _ => b

/-- Uniform product factors on `Fin 2 → Bool`. -/
private noncomputable abbrev unif2Factor : Fin 2 → PMF Bool :=
  fun _ => PMF.uniformOfFintype Bool

/-- Non-uniform product factor `Ber(1 / 3)` on `Bool` (support floor `θ = 1 / 3`). -/
private noncomputable def thirdCoin : PMF Bool :=
  PMF.coin ⟨1 / 3, by norm_num, by norm_num⟩

/-- Non-uniform product factors on `Fin 2 → Bool`: `Ber(1 / 3) ⊗ Unif(Bool)` with support floor
`θ = 1 / 3`. -/
private noncomputable def nonUnif2Factor : Fin 2 → PMF Bool :=
  fun i => if i = 0 then thirdCoin else PMF.uniformOfFintype Bool

private theorem diag2PMF_support_subset_nonUnif :
    diag2PMF.support ⊆ (pi nonUnif2Factor).support := by
  intro u _
  rw [mem_support_pi_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    cases u 0
    · simp [nonUnif2Factor, thirdCoin, PMF.mem_support_iff, PMF.coin_apply]
      norm_num
    · simp [nonUnif2Factor, thirdCoin, PMF.mem_support_iff, PMF.coin_apply]
  · simp [nonUnif2Factor, hi, PMF.mem_support_iff]

private theorem nonUnif2Factor_floor :
    ∀ i : Fin 2, ∀ b ∈ (nonUnif2Factor i).support, (1 / 3 : ℝ) ≤ (nonUnif2Factor i b).toReal := by
  intro i b _
  by_cases hi : i = 0
  · subst hi
    cases b
    · simp [nonUnif2Factor, thirdCoin, PMF.coin_apply_toReal]
      norm_num
    · simp [nonUnif2Factor, thirdCoin, PMF.coin_apply_toReal]
  · simp only [nonUnif2Factor, ite_eq_right hi, PMF.uniformOfFintype_apply]
    norm_num

/-! ### 1. Marton weighted `T₁` and Hamming concentration witnesses -/

/-- Weighted `T₁` bound, Kantorovich–Rubinstein duality, and two-event weighted Hamming
concentration on `Fin 2 → Bool`. -/
example :
    let w : Fin 2 → ℝ := fun _ => 1
    let A : Set (Fin 2 → Bool) := {fun _ => false}
    let B : Set (Fin 2 → Bool) := {fun _ => true}
    weightedWasserstein1 w diag2PMF (pi unif2Factor) ≤
        Real.sqrt (2 * klSum diag2PMF (pi unif2Factor) / 2) ∧
      ((pi unif2Factor).toOuterMeasure A).toReal * ((pi unif2Factor).toOuterMeasure B).toReal ≤
        Real.exp (-2) := by
  intro w A B
  have hsupp : diag2PMF.support ⊆ (pi unif2Factor).support := fun u _ => by
    rw [mem_support_pi_iff]
    intro i
    simp [unif2Factor, PMF.mem_support_iff]
  have hw2 : ∑ _i : Fin 2, w _i ^ 2 = 2 := by simp [w]
  have ht1 := weightedWasserstein1_pi_le (w := w) (fun _ => zero_le_one) diag2PMF unif2Factor hsupp
  rw [hw2] at ht1
  have hsep : ∀ u ∈ A, ∀ v ∈ B, (2 : ℝ) ≤ weightedHammingDist w u v := fun u hu v hv => by
    rw [Set.mem_singleton_iff] at hu hv
    subst hu
    subst hv
    rw [weightedHammingDist, Fin.sum_univ_two]
    simp [w]
    norm_num
  have hconc := mul_toOuterMeasure_le_exp_neg_sq_div (w := w) (fun _ => zero_le_one)
    (by rw [hw2]; norm_num) unif2Factor A B (by norm_num) hsep
  rw [hw2] at hconc
  have hexp : -(2 : ℝ) ^ 2 / 2 = -2 := by norm_num
  rw [hexp] at hconc
  exact ⟨ht1, hconc⟩

/-- Kantorovich–Rubinstein 1-Lipschitz duality on a coordinate indicator `f u = 1_{u 0 = true}`. -/
example :
    let w : Fin 2 → ℝ := fun _ => 1
    let f : (Fin 2 → Bool) → ℝ := fun u => if u 0 then 1 else 0
    |∑ u, (diag2PMF u).toReal * f u - ∑ v, ((pi nonUnif2Factor) v).toReal * f v| ≤
      weightedWasserstein1 w diag2PMF (pi nonUnif2Factor) := by
  intro w f
  refine abs_expect_sub_le_weightedWasserstein1 w diag2PMF (pi nonUnif2Factor) f fun u v => ?_
  rw [weightedHammingDist, Fin.sum_univ_two]
  dsimp only [w, f]
  cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;> norm_num

/-- Good-coordinate extraction (`exists_coord_disagree_lt_of_klSum_lt`) on `diag2PMF` vs
`nonUnif2Factor` (`S = Finset.univ`, `τ = 1 / 2`): `klSum = (1 / 2) * (log 3 + log (3 / 2)) < 1`,
yielding a coordinate `i` with coupling disagreement and marginal TV distance strictly below
`1 / 2`. -/
example :
    ∃ ω, IsCoupling ω diag2PMF (pi nonUnif2Factor) ∧ ∃ i : Fin 2,
      (ω.toOuterMeasure {uv | uv.1 i ≠ uv.2 i}).toReal < 1 / 2 ∧
        dist (diag2PMF.map fun u => u i) (nonUnif2Factor i) < 1 / 2 := by
  let f00 : Fin 2 → Bool := fun _ => false
  let f11 : Fin 2 → Bool := fun _ => true
  have h01 : f00 ≠ f11 := fun h => Bool.false_ne_true (congrFun h 0)
  have hb_eq (x y : Bool) : ((fun _ : Fin 2 => x) = (fun _ : Fin 2 => y)) ↔ x = y :=
    ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩
  have hdiag_val (b : Bool) : diag2PMF (fun _ => b) = (2 : ℝ≥0∞)⁻¹ := by
    rw [diag2PMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> simp [hb_eq, PMF.uniformOfFintype_apply]
  have hdiag_zero {u : Fin 2 → Bool} (h0 : u ≠ f00) (h1 : u ≠ f11) : diag2PMF u = 0 := by
    rw [diag2PMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hneq : ∀ b : Bool, u ≠ fun _ : Fin 2 => b := fun b => by cases b <;> assumption
    simp [hneq]
  have hpi (u : Fin 2 → Bool) :
      ((pi nonUnif2Factor) u).toReal =
        (thirdCoin (u 0)).toReal * ((PMF.uniformOfFintype Bool) (u 1)).toReal := by
    rw [pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
    simp [nonUnif2Factor]
  have hkl : klSum diag2PMF (pi nonUnif2Factor) =
      (1 / 2 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (3 / 2) := by
    unfold klSum
    have hsub :
        ∑ u ∈ ({f00, f11} : Finset (Fin 2 → Bool)),
            (diag2PMF u).toReal *
              Real.log ((diag2PMF u).toReal / ((pi nonUnif2Factor) u).toReal) =
          ∑ u : Fin 2 → Bool,
            (diag2PMF u).toReal *
              Real.log ((diag2PMF u).toReal / ((pi nonUnif2Factor) u).toReal) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [hdiag_zero hu.1 hu.2]
    rw [← hsub, Finset.sum_pair h01]
    simp only [f00, f11, hdiag_val, hpi, thirdCoin, PMF.coin_apply_toReal,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
    ring
  have hlog3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlt : klSum diag2PMF (pi nonUnif2Factor) <
      2 * (1 / 2 : ℝ) ^ 2 * (Finset.univ : Finset (Fin 2)).card := by
    rw [hkl, hlog3, Finset.card_univ, Fintype.card_fin]
    have h1 : Real.log (2 : ℝ) < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    have h2 : Real.log (3 / 2 : ℝ) < 3 / 2 - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    linarith
  obtain ⟨ω, hω, i, _, hdis, hdist⟩ :=
    exists_coord_disagree_lt_of_klSum_lt diag2PMF_support_subset_nonUnif Finset.univ
      (by norm_num : (0 : ℝ) < 1 / 2) hlt
  exact ⟨ω, hω, i, hdis, hdist⟩

/-! ### 2. Exact 1D Marton–Dembo and optimal-coupling checks -/

/-- Exact 1D `oneDimT2` and Dembo `2 * (1 - 1 / 3) = 4 / 3` check on `PMF.pure true` vs
`Ber(1 / 3)`. -/
private theorem oneDimT2_pure_vs_thirdCoin :
    oneDimT2 (PMF.pure true) thirdCoin = 4 / 9 ∧
      oneDimT2 thirdCoin (PMF.pure true) = 2 / 3 ∧
      oneDimT2 (PMF.pure true) thirdCoin ≤ (4 / 3) * klSum (PMF.pure true) thirdCoin ∧
      oneDimT2 thirdCoin (PMF.pure true) ≤ (4 / 3) * klSum (PMF.pure true) thirdCoin ∧
      oneDimT2 (PMF.pure true) thirdCoin + oneDimT2 thirdCoin (PMF.pure true) ≤
        2 * klSum (PMF.pure true) thirdCoin := by
  have hsupp : (PMF.pure true).support ⊆ thirdCoin.support := by
    intro b hb
    rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    simp [thirdCoin, PMF.mem_support_iff, PMF.coin_apply]
  have hfloor : ∀ b ∈ thirdCoin.support, (1 / 3 : ℝ) ≤ (thirdCoin b).toReal := fun b _ => by
    cases b
    · simp [thirdCoin, PMF.coin_apply_toReal]
      norm_num
    · simp [thirdCoin, PMF.coin_apply_toReal]
  have hX : oneDimT2 (PMF.pure true) thirdCoin = 4 / 9 := by
    rw [oneDimT2, Fintype.sum_bool]
    simp [thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hY : oneDimT2 thirdCoin (PMF.pure true) = 2 / 3 := by
    rw [oneDimT2, Fintype.sum_bool]
    simp [thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hDX := oneDimT2_le_dembo_klSum hsupp (θ := 1 / 3) hfloor
  have hDY := oneDimT2_swap_le_dembo_klSum hsupp (θ := 1 / 3) hfloor
  have h43 : (2 : ℝ) * (1 - 1 / 3) = 4 / 3 := by norm_num
  rw [h43] at hDX hDY
  exact ⟨hX, hY, hDX, hDY, oneDimT2_add_swap_le_two_mul_klSum hsupp⟩

/-- Concrete TV-optimal 1D coupling check on `(PMF.pure true, thirdCoin)`. -/
example :
    let ω : PMF (Bool × Bool) := thirdCoin.map fun b => (true, b)
    IsCoupling ω (PMF.pure true) thirdCoin ∧
      ω (true, true) = min ((PMF.pure true) true) (thirdCoin true) ∧
      ((conditionalSnd ω true).toOuterMeasure {b | true ≠ b}).toReal = 2 / 3 ∧
      ∑ a, ((PMF.pure true) a).toReal *
          ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal ^ 2 = 4 / 9 ∧
      ∑ b, (thirdCoin b).toReal *
          ((conditionalSnd (ω.map Prod.swap) b).toOuterMeasure {a | a ≠ b}).toReal ^ 2 = 2 / 3 := by
  intro ω
  have hω : IsCoupling ω (PMF.pure true) thirdCoin := by
    refine ⟨?_, by rw [PMF.map_comp]; exact PMF.map_id _⟩
    dsimp only [ω]
    rw [PMF.map_comp]
    exact PMF.map_const thirdCoin true
  have hdis_val : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = 2 / 3 := by
    rw [PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
    have htf : ω (true, false) = thirdCoin false := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp
    have hff : ω (false, true) = 0 := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp
    simp [htf, hff, thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hdist_val : dist (PMF.pure true) thirdCoin = 2 / 3 := by
    rw [PMF.dist_eq, Fintype.sum_bool]
    simp [thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist (PMF.pure true) thirdCoin :=
    hdis_val.trans hdist_val.symm
  have hcond := optimal_coupling_condDisagree_left hω hdis (a := true) (by simp)
  have hcond' : ((conditionalSnd ω true).toOuterMeasure {b | true ≠ b}).toReal = 2 / 3 := by
    rw [hcond]
    simp [thirdCoin, PMF.coin_apply_toReal]
    norm_num
  refine ⟨hω, optimal_coupling_diag_eq_min hω hdis true, hcond', ?_, ?_⟩
  · rw [optimal_coupling_condDisagreeSq_left hω hdis, oneDimT2_pure_vs_thirdCoin.1]
  · rw [optimal_coupling_condDisagreeSq_right hω hdis, oneDimT2_pure_vs_thirdCoin.2.1]

/-- Support-inclusion necessity witness: when `P.support ⊆ Q.support` fails,
`klSum (uniformOfFintype Bool) (PMF.pure false) = -(1 / 2) * Real.log 2 < 0`. -/
example :
    klSum (PMF.uniformOfFintype Bool) (PMF.pure false) = -(1 / 2) * Real.log 2 ∧
      klSum (PMF.uniformOfFintype Bool) (PMF.pure false) < 0 := by
  have heq : klSum (PMF.uniformOfFintype Bool) (PMF.pure false) = -(1 / 2) * Real.log 2 := by
    unfold klSum
    rw [Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply, Real.log_inv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨heq, by linarith⟩

/-! ### 3. Exact 2-bit diagonal tensorization and ordering witnesses -/

private theorem diag2PMF_map_piCongrLeft_symm (σ : Fin 2 ≃ Fin 2) :
    diag2PMF.map (Equiv.piCongrLeft (fun _ : Fin 2 => Bool) σ).symm = diag2PMF := by
  rw [diag2PMF, PMF.map_comp]
  rfl

private theorem diag2PMF_condCoordPMF_zero (pref : Fin (0 : Fin 2).val → Bool) :
    condCoordPMF diag2PMF 0 pref = PMF.uniformOfFintype Bool := by
  rw [condCoordPMF]
  have hmarg : ((diag2PMF.map fun u => (finPrefix 0 u, u 0)).map Prod.fst) pref = 1 := by
    rw [PMF.map_comp]
    have hconst : (Prod.fst ∘ fun u : Fin 2 → Bool => (finPrefix 0 u, u 0)) =
        Function.const _ pref := funext fun _ => funext fun j => j.elim0
    rw [hconst, PMF.map_const, PMF.pure_apply_self]
  have hsupp : pref ∈ ((diag2PMF.map fun u => (finPrefix 0 u, u 0)).map Prod.fst).support :=
    (PMF.mem_support_iff _ _).mpr (by rw [hmarg]; exact one_ne_zero)
  ext b
  rw [conditionalSnd_apply _ pref hsupp, hmarg, div_one, diag2PMF, PMF.map_comp, PMF.map_apply,
    tsum_fintype, Fintype.sum_bool]
  have hpeq (x : Bool) : finPrefix 0 (fun _ : Fin 2 => x) = pref := funext fun j => j.elim0
  cases b <;> simp [hpeq, PMF.uniformOfFintype_apply]

private theorem diag2PMF_map_finPrefix_one (pref : Fin (1 : Fin 2).val → Bool) :
    (diag2PMF.map (finPrefix 1)) pref = (2 : ℝ≥0∞)⁻¹ := by
  let j0 : Fin (1 : Fin 2).val := ⟨0, by decide⟩
  have hj0 (j : Fin (1 : Fin 2).val) : j = j0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  rw [diag2PMF, PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hiff (b : Bool) : pref = finPrefix 1 (fun _ : Fin 2 => b) ↔ pref j0 = b :=
    ⟨fun h => congrFun h j0, fun h => funext fun j => by rw [hj0 j]; exact h⟩
  cases hp : pref j0 <;> simp [hiff, hp, PMF.uniformOfFintype_apply]

private theorem diag2PMF_condCoordPMF_one (pref : Fin (1 : Fin 2).val → Bool) :
    condCoordPMF diag2PMF 1 pref = PMF.pure (pref ⟨0, by decide⟩) := by
  let j0 : Fin (1 : Fin 2).val := ⟨0, by decide⟩
  have hj0 (j : Fin (1 : Fin 2).val) : j = j0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  rw [condCoordPMF]
  have hfst : (diag2PMF.map fun u => (finPrefix 1 u, u 1)).map Prod.fst =
      diag2PMF.map (finPrefix 1) := by
    rw [PMF.map_comp]
    rfl
  have hsupp : pref ∈ ((diag2PMF.map fun u => (finPrefix 1 u, u 1)).map Prod.fst).support := by
    rw [hfst, PMF.mem_support_iff, diag2PMF_map_finPrefix_one]
    norm_num
  ext b
  rw [conditionalSnd_apply _ pref hsupp, hfst, diag2PMF_map_finPrefix_one, diag2PMF, PMF.map_comp,
    PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hiff (x : Bool) :
      (pref, b) = (finPrefix 1 (fun _ : Fin 2 => x), x) ↔ pref j0 = x ∧ b = x :=
    ⟨fun h => ⟨congrFun (congrArg Prod.fst h) j0, congrArg Prod.snd h⟩,
     fun ⟨h1, h2⟩ => Prod.ext (funext fun j => by rw [hj0 j]; exact h1) h2⟩
  cases hp : pref j0 <;> cases b <;>
    simp [hiff, hp, PMF.uniformOfFintype_apply, ENNReal.div_self]

/-- Exact evaluation of `expectedCondTVSq`, `seqCondT2Left`, and `seqCondT2RightUpper` on
`diag2PMF` vs `Unif(Bool²)`. -/
example :
    expectedCondTVSq (Equiv.refl (Fin 2)) diag2PMF unif2Factor = 1 / 4 ∧
      seqCondT2Left (Equiv.refl (Fin 2)) diag2PMF unif2Factor = 1 / 4 ∧
      seqCondT2RightUpper (Equiv.refl (Fin 2)) diag2PMF unif2Factor = 1 / 2 := by
  have hmap_id := diag2PMF_map_piCongrLeft_symm (Equiv.refl (Fin 2))
  have hdist_pure (b : Bool) : dist (PMF.pure b) (PMF.uniformOfFintype Bool) = 1 / 2 := by
    rw [dist_uniformOfFintype_bool]
    cases b <;> simp
    norm_num
  have hT2X_pure (b : Bool) : oneDimT2 (PMF.pure b) (PMF.uniformOfFintype Bool) = 1 / 4 := by
    rw [oneDimT2, Fintype.sum_bool]
    cases b <;> simp [PMF.uniformOfFintype_apply] <;> norm_num
  have hT2Y_pure (b : Bool) : oneDimT2 (PMF.uniformOfFintype Bool) (PMF.pure b) = 1 / 2 := by
    rw [oneDimT2, Fintype.sum_bool]
    cases b <;> simp [PMF.uniformOfFintype_apply]
  have hcard1 : Fintype.card (∀ j : Fin (1 : Fin 2).val, Bool) = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [expectedCondTVSq_eq, hmap_id, Fin.sum_univ_two]
    simp only [unif2Factor, diag2PMF_condCoordPMF_zero, dist_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, zero_add,
      diag2PMF_condCoordPMF_one, hdist_pure, diag2PMF_map_finPrefix_one, Finset.sum_const,
      Finset.card_univ, hcard1, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · rw [seqCondT2Left_eq, hmap_id, Fin.sum_univ_two]
    simp only [unif2Factor, diag2PMF_condCoordPMF_zero, oneDimT2_self, mul_zero,
      Finset.sum_const_zero, zero_add, diag2PMF_condCoordPMF_one, hT2X_pure,
      diag2PMF_map_finPrefix_one, Finset.sum_const, Finset.card_univ, hcard1, nsmul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  · rw [seqCondT2RightUpper_eq, hmap_id, Fin.sum_univ_two]
    simp only [unif2Factor, diag2PMF_condCoordPMF_zero, oneDimT2_self, mul_zero,
      Finset.sum_const_zero, zero_add, diag2PMF_condCoordPMF_one, hT2Y_pure,
      diag2PMF_map_finPrefix_one, Finset.sum_const, Finset.card_univ, hcard1, nsmul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num

/-- **Coordinate-order sensitivity witness**: `seqCondT2Left id = 11 / 36` while
`seqCondT2Left (Equiv.swap 0 1) = 5 / 18` on `diag2PMF` vs `Ber(1 / 3) ⊗ Unif(Bool)`. -/
example :
    seqCondT2Left (Equiv.refl (Fin 2)) diag2PMF nonUnif2Factor = 11 / 36 ∧
      seqCondT2Left (Equiv.swap 0 1) diag2PMF nonUnif2Factor = 5 / 18 ∧
      seqCondT2Left (Equiv.swap 0 1) diag2PMF nonUnif2Factor <
        seqCondT2Left (Equiv.refl (Fin 2)) diag2PMF nonUnif2Factor := by
  have hT2_unif_third : oneDimT2 (PMF.uniformOfFintype Bool) thirdCoin = 1 / 18 := by
    rw [oneDimT2, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hT2_pure_unif (b : Bool) : oneDimT2 (PMF.pure b) (PMF.uniformOfFintype Bool) = 1 / 4 := by
    rw [oneDimT2, Fintype.sum_bool]
    cases b <;> simp [PMF.uniformOfFintype_apply] <;> norm_num
  have hT2_pure_third_false : oneDimT2 (PMF.pure false) thirdCoin = 1 / 9 := by
    rw [oneDimT2, Fintype.sum_bool]
    simp [thirdCoin, PMF.coin_apply_toReal]
    norm_num
  have hsum0 : ∑ pref : ∀ j : Fin (0 : Fin 2).val, Bool,
      ((diag2PMF.map (finPrefix 0)) pref).toReal = 1 := sum_toReal _
  let e1 : Bool ≃ (∀ j : Fin (1 : Fin 2).val, Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => by
        have : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        rw [this] }
  have hid : seqCondT2Left (Equiv.refl (Fin 2)) diag2PMF nonUnif2Factor = 11 / 36 := by
    rw [seqCondT2Left_eq, diag2PMF_map_piCongrLeft_symm, Fin.sum_univ_two]
    have hcard1 : Fintype.card (∀ j : Fin (1 : Fin 2).val, Bool) = 2 := by simp
    simp only [Equiv.refl_apply, nonUnif2Factor, ite_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ite_false, diag2PMF_condCoordPMF_zero,
      diag2PMF_condCoordPMF_one, hT2_unif_third, hT2_pure_unif, ← Finset.sum_mul, hsum0, one_mul,
      diag2PMF_map_finPrefix_one, Finset.sum_const, Finset.card_univ, hcard1, nsmul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hswap : seqCondT2Left (Equiv.swap 0 1) diag2PMF nonUnif2Factor = 5 / 18 := by
    rw [seqCondT2Left_eq, diag2PMF_map_piCongrLeft_symm, Fin.sum_univ_two]
    have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
    have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
    simp only [hs0, hs1, nonUnif2Factor, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ite_false, ite_true, diag2PMF_condCoordPMF_zero, oneDimT2_self,
      mul_zero, Finset.sum_const_zero, zero_add, diag2PMF_condCoordPMF_one,
      diag2PMF_map_finPrefix_one]
    rw [← e1.sum_comp, Fintype.sum_bool]
    simp only [e1, Equiv.coe_fn_mk, oneDimT2_pure_vs_thirdCoin.1, hT2_pure_third_false,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  exact ⟨hid, hswap, by linarith⟩

/-- Non-vacuity witness under non-identity permutation `Equiv.swap 0 1` on `nonUnif2Factor`
(`θ = 1 / 3`) and the uniform Boolean hypercube sandwich. -/
example :
    let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    expectedCondTVSq σ diag2PMF nonUnif2Factor ≤ klSum diag2PMF (pi nonUnif2Factor) / 2 ∧
      expectedCondTVSq σ diag2PMF nonUnif2Factor ≤ seqCondT2Left σ diag2PMF nonUnif2Factor ∧
      expectedCondTVSq σ diag2PMF nonUnif2Factor ≤ seqCondT2RightUpper σ diag2PMF nonUnif2Factor ∧
      seqCondT2Left σ diag2PMF nonUnif2Factor + seqCondT2RightUpper σ diag2PMF nonUnif2Factor ≤
        2 * klSum diag2PMF (pi nonUnif2Factor) ∧
      seqCondT2Left σ diag2PMF nonUnif2Factor ≤ (4 / 3) * klSum diag2PMF (pi nonUnif2Factor) ∧
      seqCondT2RightUpper σ diag2PMF nonUnif2Factor ≤
        (4 / 3) * klSum diag2PMF (pi nonUnif2Factor) ∧
      weightedWasserstein1 (fun _ => (1 : ℝ)) diag2PMF (pi nonUnif2Factor) ^ 2 ≤
        2 * expectedCondTVSq σ diag2PMF nonUnif2Factor ∧
      seqCondT2RightUpper σ diag2PMF unif2Factor ≤ klSum diag2PMF (pi unif2Factor) := by
  intro σ
  have hsupp := diag2PMF_support_subset_nonUnif
  have hDX := seqCondT2Left_le_dembo_klSum σ diag2PMF nonUnif2Factor hsupp (θ := 1 / 3)
    nonUnif2Factor_floor
  have hDY := seqCondT2RightUpper_le_dembo_klSum σ diag2PMF nonUnif2Factor hsupp (θ := 1 / 3)
    nonUnif2Factor_floor
  have h43 : (2 : ℝ) * (1 - 1 / 3) = 4 / 3 := by norm_num
  rw [h43] at hDX hDY
  have hW1 := sq_weightedWasserstein1_pi_le_expectedCondTVSq σ (w := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) diag2PMF nonUnif2Factor hsupp
  have hw2 : ∑ _i : Fin 2, (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [hw2] at hW1
  exact ⟨expectedCondTVSq_le_half_klSum σ diag2PMF nonUnif2Factor hsupp,
    expectedCondTVSq_le_seqCondT2Left σ diag2PMF nonUnif2Factor hsupp,
    expectedCondTVSq_le_seqCondT2RightUpper σ diag2PMF nonUnif2Factor hsupp,
    seqCondT2Left_add_rightUpper_le_two_mul_klSum σ diag2PMF nonUnif2Factor hsupp,
    hDX, hDY, hW1, (uniformBool_marton_sandwich σ diag2PMF).2.2.2⟩

/-- Explicit coupling non-vacuity check exercising `exists_isCoupling_condDisagreeSq_le_dembo`. -/
example :
    ∃ ω, IsCoupling ω diag2PMF (pi nonUnif2Factor) ∧
      0 ≤ condDisagreeSqLeft ω ∧ 0 ≤ condDisagreeSqRight ω ∧
      condDisagreeSqLeft ω ≤ (4 / 3) * klSum diag2PMF (pi nonUnif2Factor) ∧
      condDisagreeSqRight ω ≤ (4 / 3) * klSum diag2PMF (pi nonUnif2Factor) ∧
      condDisagreeSqLeft ω + condDisagreeSqRight ω ≤ 2 * klSum diag2PMF (pi nonUnif2Factor) := by
  obtain ⟨ω, hω, hL, hR, hLR⟩ := exists_isCoupling_condDisagreeSq_le_dembo diag2PMF nonUnif2Factor
    diag2PMF_support_subset_nonUnif (θ := 1 / 3) nonUnif2Factor_floor
  have h43 : (2 : ℝ) * (1 - 1 / 3) = 4 / 3 := by norm_num
  rw [h43] at hL hR
  exact ⟨ω, hω, condDisagreeSqLeft_nonneg ω, condDisagreeSqRight_nonneg ω, hL, hR, hLR⟩

/-! ### 4. Talagrand convex distance exact evaluation and concentration witnesses -/

/-- Opposite half-cubes on `Fin 2 → Bool`: `talagrandConvexDist x A = 1`, exercising Dembo,
unconditional, and uniform Boolean two-event concentration. -/
example :
    let A : Set (Fin 2 → Bool) := {u | u 0 = false}
    let B : Set (Fin 2 → Bool) := {u | u 0 = true}
    talagrandConvexDist (fun _ => false) A = 0 ∧
      (∀ x ∈ B, talagrandConvexDist x A = 1) ∧
      ((pi unif2Factor).toOuterMeasure A).toReal * ((pi unif2Factor).toOuterMeasure B).toReal ≤
        Real.exp (-1 / 2) ∧
      ((pi nonUnif2Factor).toOuterMeasure A).toReal *
        ((pi nonUnif2Factor).toOuterMeasure B).toReal ≤
        Real.exp (-3 / 8) ∧
      ((pi nonUnif2Factor).toOuterMeasure A).toReal *
        ((pi nonUnif2Factor).toOuterMeasure B).toReal ≤
        Real.exp (-1 / 4) := by
  intro A B
  have hd_eq : ∀ x ∈ B, talagrandConvexDist x A = 1 := fun x hx => by
    have hlb : (1 : ℝ≥0∞) ≤ talagrandConvexDist x A := by
      refine le_talagrandConvexDist_of_forall (w := fun i => if i = 0 then 1 else 0)
        (fun i => by split_ifs <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) fun y hy => ?_
      rw [weightedHammingDist, Fin.sum_univ_two]
      have hne : x 0 ≠ y 0 := by
        rw [hx, hy]
        decide
      simp [hne]
    have hub : talagrandConvexDist x A ^ 2 ≤ 1 := by
      let yx : Fin 2 → Bool := fun i => if i = 0 then false else x i
      have hyxA : (PMF.pure yx).support ⊆ A := by
        intro u hu
        rw [PMF.support_pure, Set.mem_singleton_iff] at hu
        subst hu
        rfl
      refine (talagrandConvexDist_sq_le_sum_disagree_sq x (PMF.pure yx) hyxA).trans_eq ?_
      rw [Fin.sum_univ_two, PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
      have hx0 : x 0 = true := hx
      have h0 : x 0 ≠ yx 0 := by simp [yx, hx0]
      have h1 : ¬x 1 ≠ yx 1 := by simp [yx]
      simp [h0, h1]
    have hub' : talagrandConvexDist x A ≤ 1 :=
      (one_mul _).symm.trans_le ((mul_le_mul' hlb le_rfl).trans (by rwa [← sq]))
    exact le_antisymm hub' hlb
  have hsep : ∀ x ∈ B, ENNReal.ofReal 1 ≤ talagrandConvexDist x A := fun x hx => by
    rw [ENNReal.ofReal_one, hd_eq x hx]
  have hUnif := mul_toOuterMeasure_uniformBool_le_exp_neg_sq_div_two A B zero_le_one hsep
  have hDembo := mul_toOuterMeasure_le_exp_neg_sq_div_dembo nonUnif2Factor A B zero_le_one
    (θ := 1 / 3) (by norm_num) nonUnif2Factor_floor hsep
  have hFour := mul_toOuterMeasure_le_exp_neg_sq_div_four nonUnif2Factor A B zero_le_one hsep
  have h1 : -(1 : ℝ) ^ 2 / 2 = -1 / 2 := by norm_num
  have h2 : -(1 : ℝ) ^ 2 / (4 * (1 - 1 / 3)) = -3 / 8 := by norm_num
  have h3 : -(1 : ℝ) ^ 2 / 4 = -1 / 4 := by norm_num
  rw [h1] at hUnif
  rw [h2] at hDembo
  rw [h3] at hFour
  exact ⟨talagrandConvexDist_eq_zero_of_mem rfl, hd_eq, hUnif, hDembo, hFour⟩

/-- Antipodal corners on `Fin 2 → Bool`: `talagrandConvexDist = √2`, primal-dual attainment,
exponential-moment bound, and sharp two-event concentration `Pr[A] · Pr[B] ≤ exp (-1)`. -/
example :
    let A : Set (Fin 2 → Bool) := {fun _ => false}
    let B : Set (Fin 2 → Bool) := {fun _ => true}
    talagrandConvexDist (fun _ => true) A = ENNReal.ofReal (Real.sqrt 2) ∧
      (∃ ν : PMF (Fin 2 → Bool), ν.support ⊆ A ∧
        ∑ i : Fin 2, ν.toOuterMeasure {y | true ≠ y i} ^ 2 = 2) ∧
      (∑ x : Fin 2 → Bool, (pi unif2Factor x).toReal *
          Real.exp ((talagrandConvexDist x A).toReal ^ 2 / 2)) ≤
        1 / ((pi unif2Factor).toOuterMeasure A).toReal ∧
      ((pi unif2Factor).toOuterMeasure A).toReal * ((pi unif2Factor).toOuterMeasure B).toReal ≤
        Real.exp (-1) := by
  intro A B
  have hA_ne : A.Nonempty := ⟨fun _ => false, rfl⟩
  have hd_eq : talagrandConvexDist (fun _ => true) A = ENNReal.ofReal (Real.sqrt 2) := by
    have hlb : ENNReal.ofReal (Real.sqrt 2) ≤ talagrandConvexDist (fun _ => true) A := by
      refine le_talagrandConvexDist_of_forall (w := fun _ => 1 / Real.sqrt 2)
        (fun _ => by positivity) ?_ fun y hy => ENNReal.ofReal_le_ofReal ?_
      · rw [Fin.sum_univ_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [weightedHammingDist, Fin.sum_univ_two]
        have hsqrt2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
          rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', Real.mul_self_sqrt (by norm_num)]
        simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ite_true]
        linarith [show (1 : ℝ) / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring]
    have hub : talagrandConvexDist (fun _ => true) A ^ 2 ≤ 2 := by
      have hsupp : (PMF.pure (fun _ : Fin 2 => false)).support ⊆ A := by
        intro u hu
        rw [PMF.support_pure, Set.mem_singleton_iff] at hu
        exact hu
      refine (talagrandConvexDist_sq_le_sum_disagree_sq (fun _ => true) _ hsupp).trans_eq ?_
      rw [Fin.sum_univ_two, PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply]
      norm_num
    have hne : talagrandConvexDist (fun _ => true) A ≠ ⊤ :=
      (talagrandConvexDist_eq_top_iff _ A).not.mpr hA_ne.ne_empty
    have hub_real : (talagrandConvexDist (fun _ => true) A).toReal ^ 2 ≤ 2 := by
      have h := ENNReal.toReal_mono (by norm_num) hub
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h
    have hub' : talagrandConvexDist (fun _ => true) A ≤ ENNReal.ofReal (Real.sqrt 2) :=
      (ENNReal.ofReal_toReal hne).symm.trans_le
        (ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hub_real))
    exact le_antisymm hub' hlb
  obtain ⟨ν, hν_supp, hν_eq⟩ :=
    exists_pmf_sum_disagree_sq_eq_talagrandConvexDist_sq (fun _ : Fin 2 => true) hA_ne
  rw [hd_eq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num),
    ENNReal.ofReal_ofNat] at hν_eq
  have hUnif := mul_toOuterMeasure_uniformBool_le_exp_neg_sq_div_two A B (t := Real.sqrt 2)
    (by positivity) fun x hx => by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hd_eq.ge
  have hsq : -(Real.sqrt 2) ^ 2 / 2 = -1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq] at hUnif
  exact ⟨hd_eq, ⟨ν, hν_supp, hν_eq⟩,
    sum_toReal_mul_exp_talagrandConvexDist_sq_div_two_le hA_ne, hUnif⟩

/-- **Non-pure convex-hull witness**: for `x = (true, true)` and the weight-1 slice
`A = {(true, false), (false, true)}`, every single point has Hamming distance `1`, yet
`talagrandConvexDist x A = 1 / √2` (`d_T² = 1 / 2`), attained by the mixed uniform law on `A`. -/
example :
    let A : Set (Fin 2 → Bool) := {u | u 0 ≠ u 1}
    talagrandConvexDist (fun _ => true) A = ENNReal.ofReal (1 / Real.sqrt 2) ∧
      (∀ y ∈ A, weightedHammingDist (fun _ => (1 : ℝ)) (fun _ => true) y = 1) ∧
      ∃ ν : PMF (Fin 2 → Bool), ν.support ⊆ A ∧
        ∑ i : Fin 2, ν.toOuterMeasure {y | true ≠ y i} ^ 2 = ENNReal.ofReal (1 / 2) := by
  intro A
  let y₀ : Fin 2 → Bool := fun i => if i = 0 then true else false
  let y₁ : Fin 2 → Bool := fun i => if i = 0 then false else true
  have hA_ne : A.Nonempty := ⟨y₀, by simp [A, y₀]⟩
  have hham : ∀ y ∈ A, weightedHammingDist (fun _ => (1 : ℝ)) (fun _ => true) y = 1 := by
    intro y hy
    rw [weightedHammingDist, Fin.sum_univ_two]
    cases h0 : y 0 <;> cases h1 : y 1
    · exact ((by simp [A, h0, h1] : ¬y ∈ A) hy).elim
    · simp
    · simp
    · exact ((by simp [A, h0, h1] : ¬y ∈ A) hy).elim
  have hlb : ENNReal.ofReal (1 / Real.sqrt 2) ≤ talagrandConvexDist (fun _ => true) A := by
    refine le_talagrandConvexDist_of_forall (w := fun _ => 1 / Real.sqrt 2)
      (fun _ => by positivity) ?_ fun y hy => ENNReal.ofReal_le_ofReal ?_
    · rw [Fin.sum_univ_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [weightedHammingDist, Fin.sum_univ_two]
      cases h0 : y 0 <;> cases h1 : y 1
      · exact ((by simp [A, h0, h1] : ¬y ∈ A) hy).elim
      · simp
      · simp
      · exact ((by simp [A, h0, h1] : ¬y ∈ A) hy).elim
  let ν : PMF (Fin 2 → Bool) := (PMF.uniformOfFintype Bool).map fun b => if b then y₀ else y₁
  have hν_supp : ν.support ⊆ A := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    cases b <;> simp [A, y₀, y₁]
  have hν_dis : ∑ i : Fin 2, ν.toOuterMeasure {y | true ≠ y i} ^ 2 = ENNReal.ofReal (1 / 2) := by
    have hdis (i : Fin 2) : ν.toOuterMeasure {y | true ≠ y i} = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype, Fintype.sum_bool]
      fin_cases i <;> simp [y₀, y₁, PMF.uniformOfFintype_apply]
    rw [Fin.sum_univ_two, hdis 0, hdis 1]
    have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hhalf]
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h4 : (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
      rw [sq, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2ne (by norm_num), one_mul]
    exact h4
  have hne : talagrandConvexDist (fun _ => true) A ≠ ⊤ :=
    (talagrandConvexDist_eq_top_iff _ A).not.mpr hA_ne.ne_empty
  have hub : talagrandConvexDist (fun _ => true) A ≤ ENNReal.ofReal (1 / Real.sqrt 2) := by
    have hsq :=
      (talagrandConvexDist_sq_le_sum_disagree_sq (fun _ => true) ν hν_supp).trans_eq hν_dis
    have hsq_real : (talagrandConvexDist (fun _ => true) A).toReal ^ 2 ≤ 1 / 2 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at h
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact (ENNReal.ofReal_toReal hne).symm.trans_le
      (ENNReal.ofReal_le_ofReal ((Real.le_sqrt_of_sq_le hsq_real).trans_eq hsqrt))
  exact ⟨le_antisymm hub hlb, hham, ⟨ν, hν_supp, hν_dis⟩⟩

/-- **Empty-set boundary witnesses**: every finite-radius enlargement
`{x | talagrandConvexDist x ∅ ≤ ENNReal.ofReal t}` is `∅` (on both `Fin 2 → Bool` and empty index
types `Empty → Bool`), and the separation hypothesis `∀ x ∈ Set.univ, ENNReal.ofReal t ≤ d_T(x, ∅)`
is satisfiable at `A = ∅` via `le_talagrandConvexDist_of_forall` without an `A.Nonempty` guard. -/
example (t : ℝ) :
    {x : Fin 2 → Bool | talagrandConvexDist x ∅ ≤ ENNReal.ofReal t} = ∅ ∧
      {x : Empty → Bool | talagrandConvexDist x ∅ ≤ ENNReal.ofReal t} = ∅ ∧
      ∀ x ∈ (Set.univ : Set (Fin 2 → Bool)),
        ENNReal.ofReal t ≤ talagrandConvexDist x ∅ := by
  have henlarge₂ : {x : Fin 2 → Bool | talagrandConvexDist x ∅ ≤ ENNReal.ofReal t} = ∅ := by
    ext x
    simp [ENNReal.ofReal_ne_top]
  have henlarge₀ : {x : Empty → Bool | talagrandConvexDist x ∅ ≤ ENNReal.ofReal t} = ∅ := by
    ext x
    simp [ENNReal.ofReal_ne_top]
  have hsep : ∀ x ∈ (Set.univ : Set (Fin 2 → Bool)),
      ENNReal.ofReal t ≤ talagrandConvexDist x ∅ := fun _ _ =>
    le_talagrandConvexDist_of_forall (w := fun _ => 0) (fun _ => le_rfl) (by simp)
      fun _ hy => hy.elim
  exact ⟨henlarge₂, henlarge₀, hsep⟩

end CslibFrontierTests.Probability.TalagrandConvexDistance
