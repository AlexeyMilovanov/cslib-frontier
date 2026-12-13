/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialBasis
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Miss
import CslibFrontier.Foundations.Data.Finset.SumAveraging

/-!
# Thinning a large family of frontier states

A Boolean target may be covered by a large family of rectangles even when many rectangles contain
each accepting input. Choose only `d` state labels uniformly. Inclusion--exclusion is then exact
at degree `d`, so the restricted acceptance sign is `±1`-valued with real cut-matrix rank at most
`2 ^ d`, while an accepting input is lost precisely when the chosen labels miss all of its feasible
states. Hypergeometric averaging selects one restriction whose total loss is no larger than the
exact average miss probability.

The resulting rank budget is `2 ^ d`, independently of the original number of state labels, giving
a rank-gap residual `√(2 ^ d / 2 ^ cutRank)` alongside the explicit miss term. Thus the theorem is
useful when accepting inputs have many distinct feasible states; it does not by itself provide such
a state-spreading property for general circuits.

The ingredients (random restriction, hypergeometric miss bounds, inclusion--exclusion, and the
real-rank Lindsey bound) are standard; the state-thinning correlation packaging is original here.

## Main results

* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateThinning`: exact hypergeometric
  miss-plus-rank correlation bound for any rectangle family inside a target set `T`.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateDensity`: normalized exponential
  miss-plus-rank correlation bound when every accepting input lies in at least `u` rectangles.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_stateThinning`: Boolean
  constraint-network endpoint for exact state thinning at a cut.
* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_stateDensity`: Boolean
  constraint-network endpoint for dense feasible cut-state families.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset

variable {ι κ : Type*}

private theorem exists_stateSample_miss_le [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (T : Set (ι → Bool)) [DecidablePred (· ∈ T)]
    (A : (ι → Bool) → Finset κ) {d : ℕ} (hdK : d ≤ Fintype.card κ) :
    ∃ R ∈ (Finset.univ : Finset κ).powersetCard d,
      (∑ x, if x ∈ T ∧ Disjoint (A x) R then (1 : ℝ) else 0) ≤
        (∑ x, if x ∈ T then
          (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0) /
            ((Fintype.card κ).choose d : ℕ) := by
  let P := (Finset.univ : Finset κ).powersetCard d
  let total : ℝ := ∑ x, if x ∈ T then
    (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
  have hPcard : P.card = (Fintype.card κ).choose d := by simp [P]
  have hP : P.Nonempty := Finset.card_pos.mp (hPcard ▸ Nat.choose_pos hdK)
  have hden : (0 : ℝ) < ((Fintype.card κ).choose d : ℕ) := by
    exact_mod_cast Nat.choose_pos hdK
  have hsum : ∑ R ∈ P, (∑ x, if x ∈ T ∧ Disjoint (A x) R then (1 : ℝ) else 0) = total := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · simp only [hx, true_and, ite_true, Finset.sum_boole]
      exact_mod_cast Cslib.card_filter_disjoint_powersetCard
        (s := (Finset.univ : Finset κ)) (U := A x) (Finset.subset_univ _) d
    · simp [hx]
  have havg : ∑ R ∈ P, (∑ x, if x ∈ T ∧ Disjoint (A x) R then (1 : ℝ) else 0) ≤
      (P.card : ℝ) * (total / ((Fintype.card κ).choose d : ℕ)) := by
    rw [hsum, hPcard]
    exact (mul_div_cancel₀ total hden.ne').ge
  exact Finset.exists_le_of_sum_le_card_mul hP havg

/-- **State-thinning correlation bound.** From an arbitrary family of rectangles inside `T`,
retain one `d`-element set of state labels. The restricted acceptance sign has exact degree-`d`
inclusion--exclusion and real cut-matrix rank at most `2 ^ d`, while the first term is twice the
average fraction of accepting inputs missed by a uniform `d`-subset of all state labels.

The indicator `x ∈ T` in the miss term is essential: rejecting inputs have empty fibers (by `hT`)
and do not count as errors, whereas any uncovered accepting input (`A x = ∅`) pays miss
probability `1`. -/
theorem abs_correlation_quadForm_le_of_stateThinning [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) [DecidablePred (· ∈ T)] (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, (A x).Nonempty → x ∈ T)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    {d : ℕ} (hdK : d ≤ Fintype.card κ) :
    let N : ℝ := Fintype.card (ι → Bool)
    let H : ℝ := ∑ x, if x ∈ T then
      (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
    |correlation {x | BitString.quadForm Q x} T| * N ≤
      2 * H / ((Fintype.card κ).choose d : ℕ) +
        √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank X) * N := by
  classical
  intro N H
  obtain ⟨R, hRP, hmiss⟩ := exists_stateSample_miss_le T A hdK
  have hRcard : R.card = d := (Finset.mem_powersetCard.mp hRP).2
  let AR : (ι → Bool) → Finset ↥R := fun x => R.attach.filter fun s => s.val ∈ A x
  have hARcard (x : ι → Bool) : (AR x).card = (A x ∩ R).card := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact congrArg Finset.card (Finset.ext fun s => by simp [AR, and_comm])
  have hARle (x : ι → Bool) : (AR x).card ≤ d :=
    (hARcard x).trans_le ((Finset.card_le_card Finset.inter_subset_right).trans_eq hRcard)
  have hrect (s : ↥R) : ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ AR x} = rectangle X U V :=
    let ⟨U, V, hs⟩ := hr s.val
    ⟨U, V, hs ▸ Set.ext fun x => by simp [AR]⟩
  let F : (ι → Bool) → ℝ := fun x => if (AR x).card = 0 then -1 else 1
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  have hrank : ((Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      F (e.symm (p, q))).rank : ℝ) ≤ (2 : ℝ) ^ d := by
    have hM : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) => F (e.symm (p, q))) =
        Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
          ∑ j ∈ Finset.range (d + 1), binomialSignWeight j *
            (((AR (e.symm (p, q))).card.choose j : ℕ) : ℝ) :=
      Matrix.ext fun _ _ => (sum_binomialSignWeight_choose_eq_of_le (hARle _)).symm
    rw [hM]
    exact_mod_cast (rank_binomialBasis_le X AR hrect binomialSignWeight d).trans_eq
      (by rw [Fintype.card_coe, hRcard, Nat.sum_range_choose])
  have hP : ∑ x, F x ^ 2 = N := by
    simp [N, F, apply_ite (fun t : ℝ => t ^ 2)]
  have herror : ∀ (inst : ∀ x, Decidable (x ∈ T)),
      (∑ x, |(@ite _ (x ∈ T) (inst x) (1 : ℝ) (-1)) - F x|) =
        2 * ∑ x, if x ∈ T ∧ Disjoint (A x) R then (1 : ℝ) else 0 := by
    intro _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · have hdisj : Disjoint (A x) R ↔ AR x = ∅ := by
        rw [← Finset.card_eq_zero, hARcard, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
      by_cases hm : AR x = ∅
      · norm_num [F, hx, hdisj, hm]
      · simp [F, hx, hdisj, hm]
    · have hm : AR x = ∅ := by
        rw [← Finset.card_eq_zero, hARcard, Finset.not_nonempty_iff_eq_empty.mp (mt (hT x) hx),
          Finset.empty_inter, Finset.card_empty]
      norm_num [F, hx, hm]
  have hW := abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F
  dsimp only at hW
  rw [herror (fun _ => Classical.propDecidable _), hP] at hW
  have hsqrt : √((2 : ℝ) ^ d * N * N / 2 ^ (Q + Qᵀ).cutRank X) =
      √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank X) * N := by
    rw [show (2 : ℝ) ^ d * N * N / 2 ^ (Q + Qᵀ).cutRank X =
        ((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank X) * N ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine hW.trans ?_
  rw [← hsqrt, mul_div_assoc (2 : ℝ) H]
  exact add_le_add (mul_le_mul_of_nonneg_left (by convert hmiss) (by norm_num)) (by gcongr)

/-- **Dense-state thinning bound.** If every accepting input lies in at least `u` rectangles from
a nonempty state universe `κ`, the exact hypergeometric miss term in
`abs_correlation_quadForm_le_of_stateThinning` is at most `exp (-u * d / |κ|)`. This gives a
normalized exponential tradeoff between state density and the retained rank budget `2 ^ d`, for
every `d : ℕ` (when `d > |κ|`, retaining all states gives zero miss error).

The density is measured in distinct state labels. It is not implied by having many witnesses if
those witnesses induce the same state. -/
theorem abs_correlation_quadForm_le_of_stateDensity [Fintype ι] [Fintype κ] [Nonempty κ]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (T : Set (ι → Bool)) (A : (ι → Bool) → Finset κ)
    (hT : ∀ x, (A x).Nonempty → x ∈ T)
    (hr : ∀ s, ∃ (U : Set (X → Bool)) (V : Set (↥Xᶜ → Bool)),
      {x | s ∈ A x} = rectangle X U V)
    {u : ℕ} (hspread : ∀ x, x ∈ T → u ≤ (A x).card) (d : ℕ) :
    |correlation {x | BitString.quadForm Q x} T| ≤
      2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) +
        √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank X) := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  have hNpos : 0 < N := by
    simp only [N, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  have hK : 0 < Fintype.card κ := Fintype.card_pos
  by_cases hdK : d ≤ Fintype.card κ
  · let H : ℝ := ∑ x, if x ∈ T then
      (((Fintype.card κ - (A x).card).choose d : ℕ) : ℝ) else 0
    have hden : (0 : ℝ) < ((Fintype.card κ).choose d : ℕ) := by
      exact_mod_cast Nat.choose_pos hdK
    have hH : H ≤ ((Fintype.card κ).choose d : ℕ) *
        Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N := by
      calc
        H ≤ ∑ _x : ι → Bool, (((Fintype.card κ).choose d : ℕ) : ℝ) *
            Real.exp (-((u : ℝ) * d / Fintype.card κ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ T
          · simp only [hx, ite_true]
            refine (Cslib.choose_sub_le_choose_mul_exp hK (Finset.card_le_univ _) d).trans ?_
            have hu : (u : ℝ) ≤ (A x).card := by exact_mod_cast hspread x hx
            gcongr
          · simp only [hx, ite_false]
            positivity
        _ = ((Fintype.card κ).choose d : ℕ) *
            Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N := by
          simp [N, mul_comm]
    have hthin := abs_correlation_quadForm_le_of_stateThinning Q X T A hT hr hdK
    dsimp only at hthin
    have hmiss : 2 * H / ((Fintype.card κ).choose d : ℕ) ≤
        2 * Real.exp (-((u : ℝ) * d / Fintype.card κ)) * N :=
      (div_le_iff₀ hden).mpr ((mul_le_mul_of_nonneg_left hH (by norm_num)).trans_eq (by ring))
    refine le_of_mul_le_mul_right ?_ hNpos
    rw [add_mul]
    exact hthin.trans (add_le_add hmiss le_rfl)
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
      exact (abs_correlation_le_one _ _).trans (by
        linarith [Real.sqrt_nonneg ((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank X)])
    · have hthin := abs_correlation_quadForm_le_of_stateThinning Q X T A hT hr
        (d := Fintype.card κ) le_rfl
      dsimp only at hthin
      have hH0 : (∑ x, if x ∈ T then
          (((Fintype.card κ - (A x).card).choose (Fintype.card κ) : ℕ) : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.sub_lt hK (hu.trans_le (hspread x hx)))
        · rfl
      rw [hH0, mul_zero, zero_div, zero_add] at hthin
      have hpow : (2 : ℝ) ^ Fintype.card κ ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) (le_of_not_ge hdK)
      refine (le_of_mul_le_mul_right hthin hNpos).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      gcongr

namespace Network

variable {V E : Type*} [Finite E]

open Classical in
/-- **Constraint-network endpoint for state thinning.** At a cut, uniformly retain `d` of the
`2 ^ w` crossing states, where `w` is the edge-cut width. The correlation bound pays twice the
exact average probability that this sample misses all feasible states of an accepted input, while
its rank term is `√(2 ^ d / 2 ^ cutRank)`.

This hypothesis concerns the number of *distinct feasible cut states*, not the number of hidden
witnesses: different witnesses may induce the same state. -/
theorem abs_correlation_quadForm_le_of_stateThinning [Fintype ι] [DecidableEq ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {d : ℕ} (hdK : d ≤ 2 ^ (N.edgeCut L).ncard) :
    let C : ℝ := Fintype.card (ι → Bool)
    let H : ℝ := ∑ x, if x ∈ N.accepted then
      (((2 ^ (N.edgeCut L).ncard - (N.feasibleCutStates L x).ncard).choose d : ℕ) : ℝ)
        else 0
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      2 * H / (((2 ^ (N.edgeCut L).ncard).choose d : ℕ) : ℝ) +
        √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) * C := by
  intro C H
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, hT, hrect⟩ := N.exists_feasibleCutStateData L
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Fintype.card_bool, Set.fintypeCard_eq_ncard]
  have h := Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateThinning
    Q (N.readIn L) N.accepted A (fun x hx => (hT x).mpr (Finset.card_ne_zero.mpr hx))
    hrect (hcard ▸ hdK)
  dsimp only at h
  simp_rw [ha] at h
  simpa only [C, H, hcard] using h

/-- **Dense feasible-state network endpoint.** If every accepted input realizes at least `u`
distinct states on the cut, retaining `d` states loses at most an
`exp (-u * d / 2 ^ w)` fraction of accepting inputs, while the rank term is
`√(2 ^ d / 2 ^ cutRank)`.

This is a state-spreading hypothesis, not a witness-count hypothesis. -/
theorem abs_correlation_quadForm_le_of_stateDensity [Fintype ι]
    (N : Network Bool ι V E) (L : Set V) (Q : Matrix ι ι (ZMod 2))
    {u : ℕ}
    (hspread : ∀ x, x ∈ N.accepted → u ≤ (N.feasibleCutStates L x).ncard) (d : ℕ) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤
      2 * Real.exp (-((u : ℝ) * d / 2 ^ (N.edgeCut L).ncard)) +
        √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  obtain ⟨A, ha, hT, hrect⟩ := N.exists_feasibleCutStateData L
  have hcard : Fintype.card (N.edgeCut L → Bool) = 2 ^ (N.edgeCut L).ncard := by
    simp [Fintype.card_bool, Set.fintypeCard_eq_ncard]
  have hspreadA : ∀ x, x ∈ N.accepted → u ≤ (A x).card := fun x hx =>
    (hspread x hx).trans_eq (ha x).symm
  have h := Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateDensity
    Q (N.readIn L) N.accepted A (fun x hx => (hT x).mpr (Finset.card_ne_zero.mpr hx))
    hrect hspreadA d
  simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using h

end Network

end Cslib.Circuits.Frontier
