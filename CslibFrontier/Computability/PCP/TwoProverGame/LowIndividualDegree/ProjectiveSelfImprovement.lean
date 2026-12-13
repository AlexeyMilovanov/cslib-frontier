/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.TensorSelfImprovement
import CslibFrontier.Foundations.Quantum.Algebra.CompletionConsistency
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
import CslibFrontier.Foundations.Quantum.Algebra.TensorState
import CslibFrontier.Foundations.Quantum.Orthogonalization

/-!
# Projective self-improvement

Complete the nonprojective output with its failure outcome, and apply
same-space orthogonalization with the state's local marginal. The completed
agreement controls relabeling by polynomial evaluation, allowing the four
bounds to pass to the projective output.

## Main results

* `Cslib.PCP.LowIndividualDegree.exists_projectiveSymmetricSelfImprovement`
  proves the symmetric self-improvement theorem with projective output.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Real Matrix.Norms.L2Operator

variable {F ι : Type*} {n d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

local notation "Q" => Question F (n + 1)
local notation "Ans" => Answer F (n + 1)
local notation "Poly" => BoundedPolynomial F (n + 1) d
local notation "Local" => Matrix ι ι ℂ

private theorem exists_projective_approx_of_symmetric_successfulGap
    {α : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1)
    (hswap : ∀ a b, ψ.ofLp (a, b) = ψ.ofLp (b, a))
    (H : POVM (Option α) ι) (ζ : ℝ)
    (hgap : let φ := AlgState.vector ψ hψ
      let L := QuantumStrategy.leftMeasurement (κ := ι) H
      let R := QuantumStrategy.rightMeasurement (ι := ι) H
      (φ L.successfulEffect).re - ∑ a, (φ (L.effect (some a) * R.effect (some a))).re ≤ ζ) :
    ∃ P : POVM (Option α) ι, P.toMeasurement.IsProjective ∧
      let φ := AlgState.vector ψ hψ
      1 - 2 * ζ ≤ Measurement.agreement φ
        (QuantumStrategy.leftMeasurement H) (QuantumStrategy.rightMeasurement H) ∧
      (∑ a : Option α, φ.norm ((H.effect a - P.effect a) ⊗ₖ (1 : Local)) ^ 2) ≤ 18 * ζ ∧
      (∑ a : Option α, φ.norm ((1 : Local) ⊗ₖ (H.effect a - P.effect a)) ^ 2) ≤ 18 * ζ := by
  classical
  let φ := AlgState.vector ψ hψ
  let L := QuantumStrategy.leftMeasurement (κ := ι) H
  let R := QuantumStrategy.rightMeasurement (ι := ι) H
  have hφ (X Y : Local) : φ (X ⊗ₖ Y) = φ (Y ⊗ₖ X) :=
    AlgState.vector_kronecker_swap ψ hψ hswap X Y
  have hmass : (φ L.successfulEffect).re = (φ R.successfulEffect).re := by
    suffices φ L.successfulEffect = φ R.successfulEffect by rw [this]
    rw [Measurement.successfulEffect, Measurement.successfulEffect, map_sum, map_sum]
    exact sum_congr rfl fun a _ => hφ (H.effect (some a)) 1
  have hc (a b : Option α) : Commute (L.effect a) (R.effect b) :=
    commute_kroneckerOne_oneKronecker (H.effect a) (H.effect b)
  have hcomplete : 1 - 2 * ζ ≤ Measurement.agreement φ L R := by
    change (φ L.successfulEffect).re - ∑ a, (φ (L.effect (some a) * R.effect (some a))).re ≤
      ζ at hgap
    linarith only [Measurement.one_sub_agreement_le_two_mul_successfulGap φ L R hc hmass, hgap]
  have hsquare (a : Option α) : (φ (L.effect a * L.effect a)).re =
      (φ (R.effect a * R.effect a)).re := by
    change (φ ((H.effect a ⊗ₖ (1 : Local)) * (H.effect a ⊗ₖ (1 : Local)))).re =
      (φ (((1 : Local) ⊗ₖ H.effect a) * ((1 : Local) ⊗ₖ H.effect a))).re
    simpa only [← mul_kronecker_mul, Matrix.one_mul] using
      congrArg Complex.re (hφ (H.effect a * H.effect a) 1)
  have hlocal : 1 - 2 * ζ ≤ ∑ a, (φ (kroneckerOne (κ := ι)
      (H.toMeasurement.effect a * H.toMeasurement.effect a))).re :=
    hcomplete.trans <| (Measurement.agreement_le_sum_effect_sq_of_equal φ L R
      (fun a => hc a a) hsquare).trans_eq <| sum_congr rfl fun a _ => by
        change (φ (kroneckerOne (H.effect a) * kroneckerOne (H.effect a))).re = _
        rw [map_mul (kroneckerOne (κ := ι)), POVM.toMeasurement_effect]
  obtain ⟨P, hP, hround⟩ := Measurement.exists_isProjective_sum_norm_map_sub_sq_le_of_le
    φ (kroneckerOne (κ := ι)) H.toMeasurement hlocal
  simp only [← map_sub (kroneckerOne (κ := ι))] at hround
  simp only [POVM.toMeasurement_effect, kroneckerOne_apply] at hround
  have hround' := hround.trans_eq (by ring : (9 : ℝ) * (2 * ζ) = 18 * ζ)
  refine ⟨P.toPOVM, hP, hcomplete, ?_, ?_⟩
  · simpa only [Measurement.toPOVM_effect] using hround'
  · have he (a : Option α) :
        φ.norm ((H.effect a - P.effect a) ⊗ₖ (1 : Local)) ^ 2 =
          φ.norm ((1 : Local) ⊗ₖ (H.effect a - P.effect a)) ^ 2 := by
      let X := H.effect a - P.effect a
      change φ.norm (kroneckerOne X) ^ 2 = φ.norm (oneKronecker X) ^ 2
      rw [AlgState.norm_sq, AlgState.norm_sq, ← map_star (kroneckerOne (κ := ι)),
        ← map_star (oneKronecker (ι := ι)), ← map_mul (kroneckerOne (κ := ι)),
        ← map_mul (oneKronecker (ι := ι)), kroneckerOne_apply, oneKronecker_apply]
      exact congrArg Complex.re (hφ _ _)
    simpa only [he, Measurement.toPOVM_effect] using hround'

private theorem boundedness_le_evaluatedGap
    (φ : AlgState (Matrix (ι × ι) (ι × ι) ℂ))
    (A : Point F (n + 1) → Measurement F (Matrix (ι × ι) (ι × ι) ℂ))
    (P : Measurement (Option Poly) (Matrix (ι × ι) (ι × ι) ℂ))
    (Z : Matrix (ι × ι) (ι × ι) ℂ)
    (hmajor : ∀ g : Poly, averagePolynomialPointEffect A g ≤ Z)
    (hcomm : ∀ g u b, Commute (P.effect g) ((A u).effect b))
    (hZ : ∀ g, Commute (P.effect g) Z) :
    (φ (Z * P.effect none)).re ≤ (φ Z).re -
      𝔼 u : Point F (n + 1), ∑ b,
        (φ ((A u).effect b * (evaluatePolynomialMeasurement P u).effect (some b))).re := by
  have hscore (u : Point F (n + 1)) :
      (∑ b, (φ ((A u).effect b * (evaluatePolynomialMeasurement P u).effect (some b))).re) =
        ∑ g : Poly, (φ ((A u).effect (MvPolynomial.eval u g.val) * P.effect (some g))).re := by
    simpa only [mul_one] using
      sum_re_mul_evaluatePolynomialMeasurement_some φ P u (A u).effect (fun _ => 1)
  simp_rw [hscore, expect_sum_comm, expect_re_effect_mul_eq_averagePolynomialPointEffect]
  have hle : (∑ g : Poly, (φ (averagePolynomialPointEffect A g * P.effect (some g))).re) ≤
      (φ (Z * P.successfulEffect)).re := by
    rw [Measurement.successfulEffect, mul_sum, map_sum, Complex.re_sum]
    refine sum_le_sum fun g _ => φ.re_apply_mono ?_
    rw [← sub_nonneg, ← sub_mul]
    exact ((hZ (some g)).sub_right (commute_averagePolynomialPointEffect A g _
      (hcomm (some g)))).symm.mul_nonneg (sub_nonneg.mpr (hmajor g)) (P.nonneg _)
  rw [P.effect_none_eq_one_sub_successfulEffect, mul_sub, mul_one, map_sub, Complex.sub_re]
  linarith only [hle]

private theorem exists_roundedSymmetricSelfImprovement
    (S : QuantumStrategy Q Q Ans Ans ι ι) (G : POVM (Option Poly) ι) (η : ℝ)
    (hM : S.bob = S.alice)
    (hψ : ∀ a b, S.state.ofLp (a, b) = S.state.ofLp (b, a))
    (hprojective : ∀ q, ((S.alice q).toMeasurement).IsProjective)
    (hinput : 1 - η ≤ 𝔼 u : Point F (n + 1), ∑ g : Poly,
      (S.toCommuting.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
        (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re) :
    let C := S.toCommuting
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb C
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb C
    let ζ := 100 * (n + 1 : ℝ) * (√ε + √δ + √((d : ℝ) / Fintype.card F))
    let s := √(18 * ζ)
    let t := √(16 * ζ + 4 * s)
    ∃ (P : POVM (Option Poly) ι) (Z : Local),
      let L := QuantumStrategy.leftMeasurement (κ := ι) P
      let R := QuantumStrategy.rightMeasurement (ι := ι) P
      let A := decodedPoint C.alice
      P.toMeasurement.IsProjective ∧ 0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - (ζ + s) ≤ (C.state L.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement R u) (A u)) ≤ ζ + s + t ∧
      (C.state ((Z ⊗ₖ (1 : Local)) * R.effect none)).re ≤ ζ + t ∧
      Measurement.successfulCopyDefect C.state L R ≤ 4 * ζ + 4 * s := by
  classical
  intro C δ ε ζ s t
  obtain ⟨H, Z, hZ, hmajor, hmass, hpoint, hgap, hstrong⟩ :=
    exists_symmetricSelfImprovement S G η hM hψ hprojective hinput
  let HL := QuantumStrategy.leftMeasurement (κ := ι) H
  let HR := QuantumStrategy.rightMeasurement (ι := ι) H
  obtain ⟨P, hP, hcomplete, hdistL, hdistR⟩ :=
    exists_projective_approx_of_symmetric_successfulGap S.state S.norm_state hψ H ζ hstrong
  let A := decodedPoint C.alice
  let PL := QuantumStrategy.leftMeasurement (κ := ι) P
  let PR := QuantumStrategy.rightMeasurement (ι := ι) P
  have haL : (∑ a, C.state.norm (HL.effect a - PL.effect a) ^ 2) ≤ 18 * ζ :=
    (sum_congr rfl fun a _ => congrArg (C.state.norm · ^ 2)
      (map_sub (kroneckerOne (κ := ι)) (H.effect a) (P.effect a)).symm).trans_le hdistL
  have haR : (∑ a, C.state.norm (HR.effect a - PR.effect a) ^ 2) ≤ 18 * ζ :=
    (sum_congr rfl fun a _ => congrArg (C.state.norm · ^ 2)
      (map_sub (oneKronecker (ι := ι)) (H.effect a) (P.effect a)).symm).trans_le hdistR
  have hcomm (L R : POVM (Option Poly) ι) (a b : Option Poly) :
      Commute ((QuantumStrategy.leftMeasurement (κ := ι) L).effect a)
        ((QuantumStrategy.rightMeasurement (ι := ι) R).effect b) :=
    commute_kroneckerOne_oneKronecker (L.effect a) (R.effect b)
  have hmassClose (L R : Measurement (Option Poly) (Matrix (ι × ι) (ι × ι) ℂ))
      (h : (∑ a, C.state.norm (L.effect a - R.effect a) ^ 2) ≤ 18 * ζ) :
      |(C.state L.successfulEffect).re - (C.state R.successfulEffect).re| ≤ s := by
    refine (Measurement.abs_successfulMass_sub_le C.state L R).trans ?_
    rw [C.state.norm_sub_comm, ← Real.sqrt_sq (C.state.norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((single_le_sum (fun a _ => sq_nonneg (C.state.norm
      (L.effect a - R.effect a))) (mem_univ (none : Option Poly))).trans h)
  have hmL := hmassClose HL PL haL
  have hmR := hmassClose HR PR haR
  have hcoarse (u : Point F (n + 1)) :
      (∑ b, C.state.norm ((evaluatePolynomialMeasurement HR u).effect b -
        (evaluatePolynomialMeasurement PR u).effect b) ^ 2) ≤ 16 * ζ + 4 * s := by
    have h16 : (8 : ℝ) * (2 * ζ) = 16 * ζ := by ring
    simpa only [evaluatePolynomialMeasurement, h16] using
      Measurement.sum_norm_sub_sq_map_le_of_agreement C.state HL HR PR
        (Option.map fun g => MvPolynomial.eval u g.val) (hcomm H H) (hcomm H P) hcomplete haR
  have hscore (u : Point F (n + 1)) :
      |(∑ b, (C.state ((A u).effect b *
          (evaluatePolynomialMeasurement HR u).effect (some b))).re) -
        (∑ b, (C.state ((A u).effect b *
          (evaluatePolynomialMeasurement PR u).effect (some b))).re)| ≤ t := by
    simpa only [Measurement.agreement_map_left] using
      (Measurement.abs_agreement_sub_right_le C.state ((A u).map some)
        (evaluatePolynomialMeasurement HR u) (evaluatePolynomialMeasurement PR u)).trans
        (Real.sqrt_le_sqrt (hcoarse u))
  have hA (N : POVM (Option Poly) ι) (a : Option Poly) (u : Point F (n + 1)) (b : F) :
      Commute ((A u).effect b) ((QuantumStrategy.rightMeasurement (ι := ι) N).effect a) :=
    (Measurement.commute_map_right (C.alice (.point u)) decodePoint _ (fun c =>
      (commute_kroneckerOne_oneKronecker ((S.alice (.point u)).effect c) (N.effect a)).symm) b).symm
  have hmatch : 1 - (2 * ζ + 2 * s) ≤ Measurement.agreement C.state PL PR := by
    have hagree := Measurement.one_sub_agreement_le_of_close C.state HL HR PL PR hcomplete haL haR
    linarith only [hagree]
  refine ⟨P, Z, hP, hZ, hmajor, ?_, ?_, ?_, ?_⟩
  · linarith only [hmass, (abs_le.mp hmL).2]
  · have hpt (u : Point F (n + 1)) :
        Measurement.successfulMismatch C.state (evaluatePolynomialMeasurement PR u) (A u) ≤
          Measurement.successfulMismatch C.state (evaluatePolynomialMeasurement HR u) (A u) +
            (s + t) := by
      have hbad (N : Measurement (Option Poly) (Matrix (ι × ι) (ι × ι) ℂ))
          (hc : ∀ a b, Commute ((A u).effect b) (N.effect a)) :
          Measurement.successfulMismatch C.state (evaluatePolynomialMeasurement N u) (A u) =
            (C.state N.successfulEffect).re - ∑ b,
              (C.state ((A u).effect b *
                (evaluatePolynomialMeasurement N u).effect (some b))).re := by
        have hd (b : F) :
            Commute ((A u).effect b) ((evaluatePolynomialMeasurement N u).effect (some b)) := by
          rw [evaluatePolynomialMeasurement_effect_some]
          exact Commute.sum_right _ _ _ fun a _ => hc a b
        unfold Measurement.successfulMismatch
        simp only [mul_sub, mul_one, map_sub, Complex.sub_re, sum_sub_distrib, ← (hd _).eq,
          ← Complex.re_sum, ← map_sum]
        change (C.state (evaluatePolynomialMeasurement N u).successfulEffect).re - _ = _
        rw [evaluatePolynomialMeasurement_successfulEffect]
      rw [hbad PR (fun a b => hA P a u b), hbad HR (fun a b => hA H a u b)]
      linarith only [(abs_le.mp hmR).1, (abs_le.mp (hscore u)).2]
    have he := expect_le_expect (s := univ) fun u _ => hpt u
    rw [Finset.expect_add_distrib, Fintype.expect_const] at he
    exact he.trans (by linarith only [hpoint])
  · have hlift (g : Poly) : averagePolynomialPointEffect A g ≤ Z ⊗ₖ (1 : Local) := by
      change averagePolynomialPointEffect
        (decodedPoint fun q => QuantumStrategy.leftMeasurement (κ := ι) (S.alice q)) g ≤ _
      rw [← averagePolynomialPointEffect_leftMeasurement]
      exact OrderHomClass.mono (kroneckerOne (κ := ι)) (hmajor g)
    have hb := boundedness_le_evaluatedGap C.state A PR (Z ⊗ₖ (1 : Local)) hlift
      (fun g u b => (hA P g u b).symm)
      (fun g => (commute_kroneckerOne_oneKronecker Z (P.effect g)).symm)
    have he := expect_le_expect (s := univ) fun u _ => sub_le_iff_le_add.mp (abs_le.mp (hscore u)).2
    rw [Finset.expect_add_distrib, Fintype.expect_const] at he
    exact hb.trans (by linarith only [hgap, he])
  · have h := Measurement.sum_norm_sub_sq_le_of_agreement C.state PL PR
      (fun a => hcomm P P a a) hmatch
    rw [Fintype.sum_option] at h
    unfold Measurement.successfulCopyDefect
    linarith only [h, sq_nonneg (C.state.norm (PL.effect none - PR.effect none))]

private theorem projective_budget (m ε δ r : ℝ) (hm : 1 ≤ m)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let ζ := 100 * m * (√ε + √δ + √r)
    let s := √(18 * ζ)
    let t := √(16 * ζ + 4 * s)
    let κ := 3000 * m * (ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ))
    ζ + s ≤ κ ∧ ζ + s + t ≤ κ ∧ ζ + t ≤ κ ∧ 4 * ζ + 4 * s ≤ κ := by
  intro ζ s t κ
  let v := max ε (max δ r)
  let u := v ^ (1 / 32 : ℝ)
  have hv : 0 ≤ v := hε.1.trans (le_max_left _ _)
  have hv1 : v ≤ 1 := max_le hε.2 (max_le hδ.2 hr.2)
  have hu : 0 ≤ u := Real.rpow_nonneg hv _
  have hu1 : u ≤ 1 := Real.rpow_le_one hv hv1 (by norm_num)
  have hv_pow : √v = u ^ 16 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 16, ← Real.rpow_mul hv]
    norm_num
  have hpow {a b : ℕ} (h : a ≤ b) : u ^ b ≤ u ^ a := pow_le_pow_of_le_one hu hu1 h
  have hm₀ : 0 ≤ m := zero_le_one.trans hm
  have hζ : ζ ≤ 300 * m * u ^ 16 := by
    rw [← hv_pow]
    nlinarith only [Real.sqrt_le_sqrt (le_max_left ε (max δ r)),
      Real.sqrt_le_sqrt ((le_max_left δ r).trans (le_max_right ε _)),
      Real.sqrt_le_sqrt ((le_max_right δ r).trans (le_max_right ε _)), hm₀]
  have hs : s ≤ 74 * m * u ^ 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl]
    nlinarith only [hζ, mul_nonneg hm₀ (pow_nonneg hu 16),
      mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hm₀ (pow_nonneg hu 16))]
  have ht : t ≤ 72 * m * u ^ 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, ← pow_mul, show 4 * 2 = 8 from rfl]
    nlinarith only [hζ, hs, mul_le_mul_of_nonneg_left (hpow (by norm_num : 8 ≤ 16)) hm₀,
      mul_nonneg hm₀ (pow_nonneg hu 8),
      mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hm₀ (pow_nonneg hu 8))]
  have hsum : u ≤ ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ) := by
    have hnn (x : ℝ) (hx : 0 ≤ x) := Real.rpow_nonneg hx (1 / 32 : ℝ)
    rcases max_choice ε (max δ r) with h1 | h1
    · simpa only [u, v, h1] using by linarith only [hnn δ hδ.1, hnn r hr.1]
    · rcases max_choice δ r with h2 | h2 <;>
        simpa only [u, v, h1, h2] using by linarith only [hnn ε hε.1, hnn δ hδ.1, hnn r hr.1]
  have hκ : 3000 * m * u ≤ κ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hmu := mul_nonneg hm₀ hu
  have hle (j : ℕ) (hj : 1 ≤ j) : m * u ^ j ≤ m * u :=
    (mul_le_mul_of_nonneg_left (hpow hj) hm₀).trans_eq (by rw [pow_one])
  have h16 := hle 16 (by norm_num)
  have h8 := hle 8 (by norm_num)
  have h4 := hle 4 (by norm_num)
  exact ⟨by linarith only [hζ, hs, hκ, h16, h8, hmu],
    by linarith only [hζ, hs, ht, hκ, h16, h8, h4, hmu],
    by linarith only [hζ, ht, hκ, h16, h4, hmu],
    by linarith only [hζ, hs, hκ, h16, h8, hmu]⟩

/-- Projective self-improvement for the symmetric low individual degree test
[JNVWY2020LowIndividualDegree, Theorem 9.4]. The failure outcome completes
the projective submeasurement. Strong self-consistency compares the successful
effects on opposite sides, and the majorant bounds the mass on failure. -/
theorem exists_projectiveSymmetricSelfImprovement
    (S : QuantumStrategy Q Q Ans Ans ι ι) (G : POVM (Option Poly) ι) (η : ℝ)
    (hM : S.bob = S.alice)
    (hψ : ∀ a b, S.state.ofLp (a, b) = S.state.ofLp (b, a))
    (hprojective : ∀ q, ((S.alice q).toMeasurement).IsProjective)
    (hinput : 1 - η ≤ 𝔼 u : Point F (n + 1), ∑ g : Poly,
      (S.toCommuting.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
        (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re) :
    let C := S.toCommuting
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb C
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb C
    let r := (d : ℝ) / Fintype.card F
    let κ := 3000 * (n + 1 : ℝ) * (ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ))
    ∃ (P : POVM (Option Poly) ι) (Z : Local),
      let L := QuantumStrategy.leftMeasurement (κ := ι) P
      let R := QuantumStrategy.rightMeasurement (ι := ι) P
      let A := decodedPoint C.alice
      P.toMeasurement.IsProjective ∧ 0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - κ ≤ (C.state L.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement R u) (A u)) ≤ κ ∧
      (C.state ((Z ⊗ₖ (1 : Local)) * R.effect none)).re ≤ κ ∧
      Measurement.successfulCopyDefect C.state L R ≤ κ := by
  classical
  intro C δ ε r κ
  have hε : ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (TwoProverGame.commutingWinProb_le_one _ _),
      sub_le_self _ (TwoProverGame.commutingWinProb_nonneg _ _)⟩
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (TwoProverGame.commutingWinProb_le_one _ _),
      sub_le_self _ (TwoProverGame.commutingWinProb_nonneg _ _)⟩
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm : 1 ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
  by_cases hr1 : r ≤ 1
  · obtain ⟨P, Z, hP, hZ, hmajor, hmass, hpoint, hgap, hcopy⟩ :=
      exists_roundedSymmetricSelfImprovement S G η hM hψ hprojective hinput
    obtain ⟨hmass', hpoint', hgap', hcopy'⟩ :=
      projective_budget (n + 1) ε δ r hm hε hδ ⟨hr, hr1⟩
    exact ⟨P, Z, hP, hZ, hmajor, (sub_le_sub_left hmass' _).trans hmass,
      hpoint.trans hpoint', hgap.trans hgap', hcopy.trans hcopy'⟩
  · let P : POVM (Option Poly) ι := POVM.const none
    have hP : P.toMeasurement.IsProjective := by
      rintro (_ | _) <;> simp [P, POVM.const, POVM.toMeasurement_effect]
    have hκ : 1 ≤ κ := by
      refine (show (1 : ℝ) ≤ 3000 * (n + 1 : ℝ) by linarith only [hm]).trans
        (le_mul_of_one_le_right (by positivity) ?_)
      linarith only [Real.one_le_rpow (le_of_not_ge hr1) (by norm_num : (0 : ℝ) ≤ 1 / 32),
        Real.rpow_nonneg hε.1 (1 / 32 : ℝ), Real.rpow_nonneg hδ.1 (1 / 32 : ℝ)]
    have hscore : (𝔼 u : Point F (n + 1), ∑ g : Poly,
        (C.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
          (decodedPoint C.alice u).effect (MvPolynomial.eval u g.val))).re) ≤ 1 := by
      refine (expect_le_expect (s := univ) fun u _ => ?_).trans_eq (Fintype.expect_const _)
      let G' := QuantumStrategy.rightMeasurement (ι := ι) G
      let A := decodedPoint C.alice u
      calc
        _ ≤ ∑ g : Poly, (C.state (G'.effect (some g))).re :=
          sum_le_sum fun g _ => C.state.re_apply_mono <| by
            have hc := Measurement.commute_map_right (C.alice (.point u)) decodePoint _ (fun a =>
              (commute_kroneckerOne_oneKronecker ((S.alice (.point u)).effect a)
                (G.effect (some g))).symm) (MvPolynomial.eval u g.val)
            simpa only [mul_sub, mul_one, sub_nonneg] using
              ((Commute.one_right _).sub_right hc).mul_nonneg (G'.nonneg _)
                (sub_nonneg.mpr (A.effect_le_one _))
        _ ≤ ∑ a : Option Poly, (C.state (G'.effect a)).re := by
          rw [Fintype.sum_option]
          exact le_add_of_nonneg_left (C.state.re_apply_nonneg (G'.nonneg none))
        _ = 1 := G'.sum_prob C.state
    have ηnonneg : 0 ≤ η := by linarith only [hinput.trans hscore]
    have hvL (g : Poly) : (QuantumStrategy.leftMeasurement (κ := ι) P).effect (some g) = 0 := by
      simp [QuantumStrategy.leftMeasurement, P, POVM.const]
    have hvR (g : Poly) : (QuantumStrategy.rightMeasurement (ι := ι) P).effect (some g) = 0 := by
      simp [QuantumStrategy.rightMeasurement, P, POVM.const]
    refine ⟨P, 1, hP, zero_le_one, fun g => (averagePolynomialPointEffect_mem_Icc _ g).2,
      ?_, ?_, ?_, ?_⟩
    · simp only [Measurement.successfulEffect, hvL, sum_const_zero, map_zero, Complex.zero_re]
      linarith only [ηnonneg, hκ]
    · simp only [Measurement.successfulMismatch, evaluatePolynomialMeasurement_effect_some,
        hvR, sum_const_zero, zero_mul, map_zero, Complex.zero_re, Fintype.expect_const]
      exact zero_le_one.trans hκ
    · simpa [QuantumStrategy.rightMeasurement, P, POVM.const, one_kronecker_one] using hκ
    · simp only [Measurement.successfulCopyDefect, hvL, hvR, sub_zero, AlgState.norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero]
      exact zero_le_one.trans hκ

end Cslib.PCP.LowIndividualDegree
