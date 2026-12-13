/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Johnson–Lindenstrauss Exact `CBD_1` Second Moment and Upper-Tail Completeness

Establishes the exact second moment of `CBD_1` projection rows and matrices (stated as uniform
averages `𝔼` over `Bool × Bool` coin pairs pushing forward to `jlRowPMF` and `jlMatrixPMF`) and
unconditional Markov upper-tail completeness bounds for modular Johnson–Lindenstrauss projections,
including the concrete `m = 512, γ_eff = 3` completeness bound (`≤ 25 / 36`).

## Main results

* `Cslib.Probability.ModularJL.jlRow_expected_ell2_sq`,
  `Cslib.Probability.ModularJL.jlMatrix_expected_ell2_sq`: exact `CBD_1` second moments
  `(1 / 2) * ∑ j, (s j)^2` and `(m / 2) * ∑ j, (s j)^2`.
* `Cslib.Probability.ModularJL.modular_jl_upper_tail_markov`,
  `Cslib.Probability.ModularJL.modular_jl_upper_tail_ratio`,
  `Cslib.Probability.ModularJL.modular_jl_gamma_3_0_completeness`: unconditional `CBD_1` Markov
  upper-tail and completeness bounds.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky, N. K. Nguyen, and M. Plançon, *Lattice-Based Zero-Knowledge Proofs and
  Applications: Shorter, Simpler, and More General*][LyubashevskyNguyenPlancon2022], CRYPTO 2022
  (locator not verified).
-/

public section

namespace Cslib.Probability.ModularJL

open scoped BigOperators

/-- Single `CBD_1` coordinate has mean `0` and second moment `1 / 2`. -/
private theorem cbd1OfBoolPair_expect :
    (𝔼 p : Bool × Bool, (cbd1OfBoolPair p : ℝ)) = 0 ∧
    (𝔼 p : Bool × Bool, (cbd1OfBoolPair p : ℝ) ^ 2) = 1 / 2 := by
  constructor <;>
  · rw [Fintype.expect_prod_type, Fintype.expect_bool, Fintype.expect_bool, Fintype.expect_bool]
    norm_num [cbd1OfBoolPair]

/-- Pairwise product expectation for i.i.d. `CBD_1` coordinates equals `1 / 2` on the diagonal and
`0` off the diagonal. -/
private theorem cbd1_pi_pair_expect {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) :
    (𝔼 f : ι → Bool × Bool, (cbd1OfBoolPair (f p) : ℝ) * (cbd1OfBoolPair (f q) : ℝ)) =
      if p = q then (1 / 2 : ℝ) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    rw [← Fintype.expect_expect_update (fun f : ι → Bool × Bool =>
      (cbd1OfBoolPair (f p) : ℝ) * (cbd1OfBoolPair (f p) : ℝ)) p]
    simp only [Function.update_self, ← sq, cbd1OfBoolPair_expect.2, Fintype.expect_const,
      ↓reduceIte]
  · rw [Fintype.expect_apply_pair
      (fun a b => (cbd1OfBoolPair a : ℝ) * (cbd1OfBoolPair b : ℝ)) hpq]
    simp only [← Finset.mul_expect, cbd1OfBoolPair_expect.1, mul_zero,
      Finset.expect_const_zero, hpq, ↓reduceIte]

/-- **Exact Single-Row `CBD_1` Second-Moment Identity**: stated as a uniform average `𝔼` over
`Bool × Bool` coin pairs pushing forward to `jlRowPMF N`, the expected square of `⟨π, s⟩` equals
`(1 / 2) * ∑ j, (s j)^2`. -/
theorem jlRow_expected_ell2_sq (N : ℕ) (s : Fin N → ℝ) :
    (𝔼 ω : Fin N → Bool × Bool,
      (∑ j : Fin N, (cbd1OfBoolPair (ω j) : ℝ) * s j) ^ 2) =
      (1 / 2 : ℝ) * ∑ j : Fin N, s j ^ 2 := by
  have hexp (ω : Fin N → Bool × Bool) :
      (∑ j : Fin N, (cbd1OfBoolPair (ω j) : ℝ) * s j) ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N,
          (s j * s k) *
            ((cbd1OfBoolPair (ω j) : ℝ) * (cbd1OfBoolPair (ω k) : ℝ)) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp, Finset.expect_sum_comm, ← Finset.mul_expect, cbd1_pi_pair_expect]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- **Exact `CBD_1` JL Second-Moment Identity**: stated as a uniform average `𝔼` over
`Bool × Bool` coin pairs pushing forward to `jlMatrixPMF m N`, the expected squared Euclidean norm
of `M s` equals `(m / 2) * ∑ j, (s j)^2`. -/
theorem jlMatrix_expected_ell2_sq (m N : ℕ) (s : Fin N → ℝ) :
    (𝔼 Ω : Fin m → Fin N → Bool × Bool,
      ∑ i : Fin m, (∑ j : Fin N, (cbd1OfBoolPair (Ω i j) : ℝ) * s j) ^ 2) =
      ((m : ℝ) / 2) * ∑ j : Fin N, s j ^ 2 := by
  rw [Finset.expect_sum_comm]
  have hrow (i : Fin m) :
      (𝔼 Ω : Fin m → Fin N → Bool × Bool,
        (∑ j : Fin N, (cbd1OfBoolPair (Ω i j) : ℝ) * s j) ^ 2) =
        (1 / 2 : ℝ) * ∑ j : Fin N, s j ^ 2 := by
    rw [← Fintype.expect_expect_update (fun Ω : Fin m → Fin N → Bool × Bool =>
      (∑ j : Fin N, (cbd1OfBoolPair (Ω i j) : ℝ) * s j) ^ 2) i]
    simp only [Function.update_self, jlRow_expected_ell2_sq, Fintype.expect_const]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Unconditional Modular JL Upper-Tail Completeness (Markov Form)**:
for all `q, m, N : ℕ`, `T : ℝ`, and any vector `s : Fin N → ℤ`,
`T * Pr_M[ ∑ i, ((⟨M_i, s⟩ : ZMod q).valMinAbs)^2 ≥ T ] ≤ (m / 2) * ∑ j, (s j)^2`. -/
theorem modular_jl_upper_tail_markov (q m N : ℕ) (T : ℝ) (s : Fin N → ℤ) :
    T * ((jlMatrixPMF m N).toOuterMeasure
      {M | T ≤ ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2}).toReal ≤
      ((m : ℝ) / 2) * ∑ j : Fin N, (s j : ℝ) ^ 2 := by
  classical
  let Xmod : (Fin m → Fin N → Bool × Bool) → ℝ := fun Ω =>
    ∑ i : Fin m, (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2
  let Xint : (Fin m → Fin N → Bool × Bool) → ℝ := fun Ω =>
    ∑ i : Fin m, (∑ j : Fin N, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2
  have hXle (Ω) : Xmod Ω ≤ Xint Ω := Finset.sum_le_sum fun i _ => by
    have habs : |(((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ)| ≤
        |((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ℝ)| := by
      rcases eq_or_ne q 0 with rfl | hq
      · exact le_rfl
      · have : NeZero q := ⟨hq⟩
        exact_mod_cast ZMod.abs_valMinAbs_intCast_le (q := q) (∑ j, cbd1OfBoolPair (Ω i j) * s j)
    rw [← sq_abs (((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ZMod q).valMinAbs : ℝ),
      show (∑ j : Fin N, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2 =
        |((∑ j, cbd1OfBoolPair (Ω i j) * s j : ℤ) : ℝ)| ^ 2 by
          rw [sq_abs]; simp only [Int.cast_sum, Int.cast_mul]]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hprob :
      ((jlMatrixPMF m N).toOuterMeasure
        {M | T ≤ ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2}).toReal =
        (Finset.dens {Ω | T ≤ Xmod Ω} : ℝ) := by
    rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Finset.nnratCast_dens]
    rfl
  rw [hprob, ← jlMatrix_expected_ell2_sq m N (fun j => (s j : ℝ))]
  exact (Fintype.mul_dens_filter_le_expect
    (fun Ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) T).trans
    (Finset.expect_le_expect fun Ω _ => hXle Ω)

/-- **Ratio Form of Modular JL Upper-Tail Completeness**: for `0 < m`, `0 < c`, and nonzero `s`,
`Pr_M[ ∑ i, ((⟨M_i, s⟩ : ZMod q).valMinAbs)^2 ≥ c * (m / 2) * ‖s‖₂² ] ≤ 1 / c`. -/
theorem modular_jl_upper_tail_ratio {q m N : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c)
    (s : Fin N → ℤ) (hs_pos : 0 < ∑ j : Fin N, (s j : ℝ) ^ 2) :
    ((jlMatrixPMF m N).toOuterMeasure
      {M | c * ((m : ℝ) / 2) * (∑ j : Fin N, (s j : ℝ) ^ 2) ≤
        ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2}).toReal ≤ 1 / c := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmk := modular_jl_upper_tail_markov q m N
    (c * ((m : ℝ) / 2) * ∑ j : Fin N, (s j : ℝ) ^ 2) s
  have hden : 0 < ((m : ℝ) / 2) * ∑ j : Fin N, (s j : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hc]
  nlinarith

/-- **Concrete `γ_eff = 3` Completeness Slack vs `γ_JL = 5 / 2` (`m = 512`)**:
for any `0 < B_hon`, when the verifier's JL check threshold is set at
`B_p = √(512 / 2) * (3 * B_hon) / (5 / 2)`, any honest witness with `‖s‖₂ ≤ B_hon` (including
`s = 0`) exceeds `B_p` with probability at most `25 / 36` (guaranteeing honest acceptance
probability at least `11 / 36`). -/
theorem modular_jl_gamma_3_0_completeness {q N : ℕ} {B_hon : ℝ} (hB : 0 < B_hon)
    (s : Fin N → ℤ) (hs_hon : ∑ j : Fin N, (s j : ℝ) ^ 2 ≤ B_hon ^ 2) :
    let B_p := Real.sqrt (512 / 2 : ℝ) * (3 * B_hon) / (5 / 2 : ℝ)
    ((jlMatrixPMF 512 N).toOuterMeasure
      {M | B_p ^ 2 ≤ ∑ i : Fin 512,
        (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2}).toReal ≤ 25 / 36 := by
  intro B_p
  have hmk := modular_jl_upper_tail_markov q 512 N (B_p ^ 2) s
  have hBp_sq : B_p ^ 2 = (36 / 25 : ℝ) * ((512 : ℝ) / 2) * B_hon ^ 2 := by
    dsimp only [B_p]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hBsq : 0 < B_hon ^ 2 := sq_pos_of_pos hB
  rw [hBp_sq] at hmk ⊢
  rw [Nat.cast_ofNat] at hmk
  nlinarith

-- Concrete non-vacuity witness exercising `modular_jl_upper_tail_ratio` at `m = 1, N = 1, q = 101`,
-- `c = 2`, `s = ![1]`: the event holds iff `M 0 0 ∈ {-1, 1}`, so `0 < 1/2 = LHS ≤ 1/2 < 1`.
private example :
    let E : Set (Fin 1 → Fin 1 → ℤ) :=
      {M | (2 : ℝ) * (((1 : ℕ) : ℝ) / 2) * (∑ _j : Fin 1, ((1 : ℤ) : ℝ) ^ 2) ≤
        ∑ i : Fin 1, (((∑ j : Fin 1, M i j * (1 : ℤ) : ℤ) : ZMod 101).valMinAbs : ℝ) ^ 2}
    0 < ((jlMatrixPMF 1 1).toOuterMeasure E).toReal ∧
      ((jlMatrixPMF 1 1).toOuterMeasure E).toReal ≤ 1 / 2 := by
  intro E
  refine ⟨?_, modular_jl_upper_tail_ratio (q := 101) (m := 1) (N := 1) (by decide)
    (c := 2) (by norm_num) (fun _ => 1)
    (by simp only [Fin.sum_univ_one, Int.cast_one, one_pow, zero_lt_one])⟩
  classical
  rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  refine div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun _ _ => (true, false), ?_⟩))
    (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, E, Set.mem_ofPred_eq,
    Fin.sum_univ_one, cbd1OfBoolPair, ↓reduceIte, Bool.false_eq_true, sub_zero, mul_one,
    Int.cast_one, Nat.cast_one, one_pow]
  rw [show (1 : ZMod 101).valMinAbs = 1 by decide]
  norm_num

end Cslib.Probability.ModularJL
