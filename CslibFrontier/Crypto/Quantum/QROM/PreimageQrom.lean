/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QROM Multi-Target Preimage Bounds via Zhandry's Compressed Oracle

Derives the bad-database / good-database compressed-oracle splitting reduction
(`qrom_bad_good_split_bound`) and concrete multi-target preimage bounds (`qrom_preimage_bound`,
`qrom_preimage_bound_quad`) in the Quantum Random Oracle Model (QROM) from
`CslibFrontier.Crypto.Quantum.QROM.CompressedOracle` ([Zhandry2019]).

Any `q`-query quantum algorithm (`QuantumOracleAlg`: fixed query count `q`, additive oracle
`addStep`, finite domain `ι`, finite `[AddCommGroup Y]`, subnormalized initial state `‖A.init‖ ≤ 1`)
finds an input mapping into a target set `T` with probability at most
`(q * √(6 * |T|) + √(2 * |T|))² / |Y| ≤ (12 * q² + 4) * |T| / |Y|`. These are unverified-locator
compressed-oracle bounds whose explicit constants differ from `[Zhandry2019]`'s constant.

## Main results

* `Cslib.Crypto.QROM.qrom_bad_good_split_bound`: shared compressed-oracle bad/good database
  splitting reduction for arbitrary QROM search events.
* `Cslib.Crypto.QROM.qrom_preimage_bound`, `Cslib.Crypto.QROM.qrom_preimage_bound_quad`:
  multi-target QROM preimage bounds `(q * √(6 * |T|) + √(2 * |T|))² / |Y|` and
  `(12 * q² + 4) * |T| / |Y|`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Shared Compressed-Oracle Reduction Helpers -/

section Helpers

private theorem measureProb_event_le_projOutcomes {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (q : ℕ)
    (E : (ι × Y × W) → (ι → Y) → Prop) [∀ H, DecidablePred fun a => E a H]
    (Hit : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred Hit]
    (himp : ∀ a H, E a H → Hit (a, Option.some ∘ H)) :
    (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) ≤
      ‖projOutcomes Hit (decompAll (compJointRun A q))‖ ^ 2 := by
  have hcl := measureProb_stdJointRun_eq_expect A q E
  have hfilt :
      (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) =
        𝔼 H : ι → Y, measureProb (A.runAt addStep H q)
          (@Finset.filter _ (fun a => E a H) (fun _ => Classical.propDecidable _) univ) :=
    expect_congr rfl fun H _ => congrArg (measureProb _) (by
      ext a; simp only [mem_filter, mem_univ, true_and])
  rw [hfilt, ← hcl, ← stdJointRun_eq_decompAll_compJointRun, norm_projOutcomes_sq]
  refine measureProb_mono _ fun ⟨a, D⟩ hp => ?_
  simp only [mem_filter] at hp
  obtain ⟨H, hD, hE⟩ := hp.2
  subst hD
  exact mem_filter.mpr ⟨mem_univ _, himp a H hE⟩

/-- **Compressed-oracle bad/good database splitting lemma**: bounds the expected probability of a
QROM search event `E` by `(cBad + cGood)²`, given an amplitude bound `cBad` on reaching a bad
compressed database `Bad` and an amplitude bound `cGood` on triggering `Hit` after decompressing
any state supported outside `Bad`. -/
theorem qrom_bad_good_split_bound {ι Y W : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [Fintype W] [AddCommGroup Y]
    (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ)
    (E : (ι × Y × W) → (ι → Y) → Prop) [∀ H, DecidablePred fun a => E a H]
    (Bad : OracleDB ι Y → Prop) [DecidablePred Bad]
    (Hit : (ι × Y × W) × OracleDB ι Y → Prop) [DecidablePred Hit]
    (himp : ∀ a H, E a H → Hit (a, Option.some ∘ H))
    {cBad cGood : ℝ} (hcGood : 0 ≤ cGood)
    (hbad : ‖projDB Bad (compJointRun A q)‖ ≤ cBad * ‖A.init‖)
    (hgood : ∀ φ : JointState ι Y W,
      (∀ a D, Bad D → φ.ofLp (a, D) = 0) → ‖projOutcomes Hit (decompAll φ)‖ ≤ cGood * ‖φ‖) :
    (𝔼 H : ι → Y, measureProb (A.runAt addStep H q) (univ.filter fun a => E a H)) ≤
      (cBad + cGood) ^ 2 := by
  by_cases hA0 : ‖A.init‖ = 0
  · have hφ0 : compJointRun A q = 0 := norm_eq_zero.mp ((norm_compJointRun A q).trans hA0)
    refine (measureProb_event_le_projOutcomes A q E Hit himp).trans ?_
    rw [hφ0, map_zero, map_zero, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have hcBad : 0 ≤ cBad := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hbad)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0))
  let φ := compJointRun A q
  let ψ_bad := projDB Bad φ
  let ψ_good := projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => ¬ Bad p.2) φ
  have h1 : ‖projOutcomes Hit (decompAll ψ_bad)‖ ≤ cBad := by
    have hnorm := (norm_projOutcomes_le Hit (decompAll ψ_bad)).trans_eq (decompAll.norm_map _)
    exact (hnorm.trans hbad).trans (mul_le_of_le_one_right hcBad hinit)
  have h2 : ‖projOutcomes Hit (decompAll ψ_good)‖ ≤ cGood := by
    have hg := hgood ψ_good fun a D hD => by
      simp only [ψ_good, projOutcomes_apply, hD, not_true_eq_false, ↓reduceIte]
    have hng : ‖ψ_good‖ ≤ 1 :=
      (norm_projOutcomes_le _ φ).trans ((norm_compJointRun A q).le.trans hinit)
    exact hg.trans (mul_le_of_le_one_right hcGood hng)
  have htri : ‖projOutcomes Hit (decompAll φ)‖ ≤ cBad + cGood := by
    have hde : projOutcomes Hit (decompAll φ) =
        projOutcomes Hit (decompAll ψ_bad) + projOutcomes Hit (decompAll ψ_good) := by
      conv_lhs =>
        rw [← projOutcomes_add_projOutcomes_not (fun p : (ι × Y × W) × OracleDB ι Y => Bad p.2) φ,
          map_add, map_add]
      rfl
    rw [hde]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (measureProb_event_le_projOutcomes A q E Hit himp).trans
    (pow_le_pow_left₀ (norm_nonneg _) htri 2)

end Helpers

/-! ### QROM Multi-Target Preimage Bounds -/

section Preimage

private def BadPreimage {ι Y : Type*} (T : Finset Y) (D : OracleDB ι Y) : Prop :=
  ∃ x : ι, ∃ y ∈ T, D x = some y

private def HitPreimage {ι Y W : Type*} (T : Finset Y) (outX : ι × Y × W → ι)
    (p : (ι × Y × W) × OracleDB ι Y) : Prop :=
  ∃ y ∈ T, p.2 (outX p.1) = some y

private theorem badPreimage_stable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset Y) (t : ℕ) (x : ι) (D : OracleDB ι Y) (_ : (dbSupport D).card ≤ t) :
    ∃ F : Finset Y, (F.card : ℝ) ≤ (T.card : ℝ) ∧
      ((∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ BadPreimage T (Function.update D x d)) ∨
       (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → BadPreimage T (Function.update D x d))) := by
  by_cases hex : ∃ j : ι, j ≠ x ∧ ∃ y ∈ T, D j = some y
  · refine ⟨T, le_rfl, Or.inr fun d _ => ?_⟩
    obtain ⟨j, hjx, y, hyT, hDj⟩ := hex
    exact ⟨j, y, hyT, by rw [Function.update_of_ne hjx, hDj]⟩
  · refine ⟨T, le_rfl, Or.inl fun d hd ⟨j, y, hyT, hupd⟩ => ?_⟩
    by_cases hjx : j = x
    · subst hjx
      rw [Function.update_self] at hupd
      exact hd y hyT hupd
    · rw [Function.update_of_ne hjx] at hupd
      exact hex ⟨j, hjx, y, hyT, hupd⟩

variable {ι Y W : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
  [Fintype W] [AddCommGroup Y]

private theorem norm_hitPreimage_single_le
    (T : Finset Y) (outX : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadPreimage T D → φ.ofLp (a, D) = 0) {y : Y} (hy : y ∈ T) :
    ‖projOutcomes (fun p : (ι × Y × W) × OracleDB ι Y => p.2 (outX p.1) = some y)
        (decompAll φ)‖ ^ 2 ≤
      (2 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
  have h := norm_projOutcomes_involutive_dual_le decompAll decompAll_involutive
    (fun p : (ι × Y × W) × OracleDB ι Y => p.2 (outX p.1) = some y) (Real.sqrt_nonneg _)
    (fun ξ hξ => norm_mismatch_decompAll_le outX (fun _ => y) ξ fun a D hne => hξ (a, D) hne)
    φ fun ⟨a, D⟩ hD => hgood a D ⟨outX a, y, hy, hD⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq <| by
    rw [mul_pow, Real.sq_sqrt (by positivity)]

open Classical in
private theorem norm_hitPreimage_decompAll_good_le
    (T : Finset Y) (outX : ι × Y × W → ι) (φ : JointState ι Y W)
    (hgood : ∀ a D, BadPreimage T D → φ.ofLp (a, D) = 0) :
    ‖projOutcomes (HitPreimage T outX) (decompAll φ)‖ ≤
      Real.sqrt (2 * (T.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb, sum_filter]
  have hpt (p : (ι × Y × W) × OracleDB ι Y) :
      (if HitPreimage T outX p then ‖(decompAll φ).ofLp p‖ ^ 2 else 0) =
        ∑ y ∈ T, if p.2 (outX p.1) = some y then ‖(decompAll φ).ofLp p‖ ^ 2 else 0 := by
    by_cases hhit : HitPreimage T outX p
    · obtain ⟨y₀, hy₀, hp0⟩ := hhit
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨y₀, hy₀, hp0⟩ h, sum_eq_single y₀ (fun y _ hy =>
          ite_eq_right_iff.mpr fun h => absurd (Option.some.inj (h.symm.trans hp0)) hy)
        (fun h' => absurd hy₀ h'), ite_eq_left_iff.mpr fun h => absurd hp0 h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hhit]
      exact (sum_eq_zero fun y hy => ite_eq_right_iff.mpr fun h => absurd ⟨y, hy, h⟩ hhit).symm
  simp_rw [hpt]
  rw [sum_comm]
  calc
    ∑ y ∈ T, ∑ p : (ι × Y × W) × OracleDB ι Y,
        (if p.2 (outX p.1) = some y then ‖(decompAll φ).ofLp p‖ ^ 2 else 0)
        ≤ ∑ _y ∈ T, (2 / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := sum_le_sum fun y hy => by
      simpa only [norm_projOutcomes_sq, measureProb, sum_filter] using
        norm_hitPreimage_single_le T outX φ hgood hy
    _ = (2 * (T.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- **QROM Multi-Target Preimage Bound**: for any `QromRange Y`, `q`-query algorithm `A`
(`‖A.init‖ ≤ 1`), output readout `outX`, and target set `T : Finset Y`, the expected success
probability of finding an input `x` with `H x ∈ T` is at most
`(q * √(6 * |T|) + √(2 * |T|))² / |Y|`.

Unverified-locator compressed-oracle bound after [Zhandry2019] (explicit constant differs from
Zhandry's constant). -/
theorem qrom_preimage_bound
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (T : Finset Y) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) ∈ T)) ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 /
        (Fintype.card Y : ℝ) := by
  classical
  have hbad : ‖projDB (BadPreimage T) (compJointRun A q)‖ ≤
      ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ) / (Fintype.card Y : ℝ))) * ‖A.init‖ := by
    have hb := norm_projDB_compJointRun_le R (BadPreimage T)
      (by rintro ⟨_, _, _, h⟩; cases h) (fun _ => (T.card : ℝ)) (badPreimage_stable T) A q
    simpa only [sum_const, card_range, nsmul_eq_mul] using hb
  have hres := qrom_bad_good_split_bound A hinit q (fun a H => H (outX a) ∈ T) (BadPreimage T)
    (HitPreimage T outX) (fun a H hH => ⟨H (outX a), hH, rfl⟩)
    (Real.sqrt_nonneg _) hbad (norm_hitPreimage_decompAll_good_le T outX)
  refine hres.trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), mul_div_assoc', ← add_div,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Quadratic form of the QROM multi-target preimage bound:
`(𝔼 H, Pr[H (outX a) ∈ T]) ≤ (12 * q² + 4) * |T| / |Y|`. -/
theorem qrom_preimage_bound_quad
    (R : QromRange Y) (A : QuantumOracleAlg ι Y W) (hinit : ‖A.init‖ ≤ 1)
    (outX : ι × Y × W → ι) (T : Finset Y) (q : ℕ) :
    (𝔼 H : ι → Y,
      measureProb (A.runAt addStep H q) (univ.filter fun a => H (outX a) ∈ T)) ≤
      (12 * (q : ℝ) ^ 2 + 4) * (T.card : ℝ) / (Fintype.card Y : ℝ) := by
  refine (qrom_preimage_bound R A hinit outX T q).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) + Real.sqrt (2 * (T.card : ℝ))) ^ 2 ≤
      2 * (((q : ℝ) * Real.sqrt (6 * (T.card : ℝ))) ^ 2 + Real.sqrt (2 * (T.card : ℝ)) ^ 2) := by
    nlinarith [sq_nonneg ((q : ℝ) * Real.sqrt (6 * (T.card : ℝ)) - Real.sqrt (2 * (T.card : ℝ)))]
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  linarith

end Preimage

end Cslib.Crypto.QROM
