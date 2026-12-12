/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.TwoChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Two-Channel Compressed-Oracle Marginals, Stability, and Recording Lemmas

This module proves the exact two-channel QROM marginal equivalence, `QromRange`-free database
support-size invariants, iterative compressed-oracle stability bounds, and symmetric per-channel
Recording Lemmas on top of `CslibFrontier.Crypto.Quantum.QROM.TwoChannel` ([Zhandry2019];
[CMS2019]; [CFHL2021]).

## Main definitions

* No new public definitions; analyzes `Cslib.Crypto.QROM.TwoChannelQromAlg`,
  `Cslib.Crypto.QROM.stdTwoRun`, and `Cslib.Crypto.QROM.compTwoRun`.

## Main results

* `Cslib.Crypto.QROM.stdTwoRun_ofLp_eq`, `Cslib.Crypto.QROM.measureProb_stdTwoRun_eq_expect`,
  `Cslib.Crypto.QROM.measureProb_compTwoRun_adv_eq_expect`: exact amplitude formula and marginal
  equivalence between `compTwoRun` / `stdTwoRun` and uniform expectations over independent random
  oracles `(H₁, H₂)`.
* `Cslib.Crypto.QROM.compTwoRun_support_card_le`: per-channel database support-size invariant
  (requiring no `QromRange` witness).
* `Cslib.Crypto.QROM.norm_projTwoDB_compTwoRun_le`: iterative two-channel compressed-oracle
  stability bound.
* `Cslib.Crypto.QROM.norm_mismatch_chan1_decompBoth_le`,
  `Cslib.Crypto.QROM.norm_mismatch_chan2_decompBoth_le`: symmetric two-channel Recording Lemmas
  with an active adversary-register guard (requiring only `[Nonempty]` oracle ranges).

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

section TwoChannelStandard

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [AddCommGroup Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [AddCommGroup Y₂]
variable [Fintype W]

/-- Amplitude formula for `stdTwoRun A k` at basis state `(a, (D₁, D₂))`. -/
theorem stdTwoRun_ofLp_eq (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (a : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂) :
    (stdTwoRun A k).ofLp (a, (D₁, D₂)) =
      if h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome) then
        (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂))⁻¹ : ℝ) : ℂ) *
          (A.runAt (fun x => (D₁ x).get (h.1 x)) (fun z => (D₂ z).get (h.2 z)) k).ofLp a
      else 0 := by
  let c : ℂ := (((Real.sqrt ((Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁))⁻¹ : ℝ) : ℂ) *
    (((Real.sqrt ((Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂))⁻¹ : ℝ) : ℂ)
  induction k generalizing a with
  | zero =>
    rw [stdTwoRun, liftTwoAdv_apply]
    by_cases h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
    · have hvec : (WithLp.toLp 2 fun a' => (uniformTwoKet A.init).ofLp (a', (D₁, D₂))) =
          c • A.init := by
        ext a'
        simp only [uniformTwoKet, h, implies_true, and_self, ↓reduceIte, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, c]
      rw [hvec, map_smul]
      simp only [h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, TwoChannelQromAlg.runAt, c]
    · have hvec : (WithLp.toLp 2 fun a' => (uniformTwoKet A.init).ofLp (a', (D₁, D₂))) = 0 := by
        ext a'
        simp only [uniformTwoKet, h, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      rw [hvec, map_zero]
      simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
  | succ k ih =>
    cases hs : A.sched[k]? with
    | none =>
      simp only [stdTwoRun, TwoChannelQromAlg.runAt, hs]
      exact ih a
    | some b =>
      let st := if b then stdChan2 (stdTwoRun A k) else stdChan1 (stdTwoRun A k)
      have hst : (stdTwoRun A (k + 1)).ofLp (a, (D₁, D₂)) =
          (A.unitary (k + 1) (WithLp.toLp 2 fun a' => st.ofLp (a', (D₁, D₂)))).ofLp a := by
        cases b <;> simp only [st, stdTwoRun, hs, Bool.false_eq_true, ↓reduceIte, liftTwoAdv_apply]
      rw [hst]
      by_cases h : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
      · let H₁ : ι₁ → Y₁ := fun x => (D₁ x).get (h.1 x)
        let H₂ : ι₂ → Y₂ := fun z => (D₂ z).get (h.2 z)
        let r : TwoAdvState ι₁ Y₁ ι₂ Y₂ W :=
          if b then advOracleChan2 H₂ (A.runAt H₁ H₂ k) else advOracleChan1 H₁ (A.runAt H₁ H₂ k)
        have hvec : (WithLp.toLp 2 fun a' => st.ofLp (a', (D₁, D₂))) = c • r := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          cases b
          · simp only [st, r, Bool.false_eq_true, ↓reduceIte]
            rw [stdChan1_apply, (Option.some_get (h.1 x₁)).symm]
            simp only [ih, h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, advOracleChan1_apply, H₁, H₂, c]
          · simp only [st, r, ↓reduceIte]
            rw [stdChan2_apply, (Option.some_get (h.2 x₂)).symm]
            simp only [ih, h, implies_true, and_self, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, advOracleChan2_apply, H₁, H₂, c]
        rw [hvec, map_smul]
        cases b <;> simp only [h, implies_true, and_self, ↓reduceDIte, r, Bool.false_eq_true,
          ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, TwoChannelQromAlg.runAt, hs,
          H₁, H₂, c]
      · have hvec : (WithLp.toLp 2 fun a' => st.ofLp (a', (D₁, D₂))) = 0 := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          cases b <;> simp only [st, Bool.false_eq_true, ↓reduceIte, stdChan1_apply, stdChan2_apply,
            WithLp.ofLp_zero, Pi.zero_apply]
          · cases D₁ x₁ <;> simp only [ih, h, ↓reduceDIte]
          · cases D₂ x₂ <;> simp only [ih, h, ↓reduceDIte]
        rw [hvec, map_zero]
        simp only [h, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]

open Classical in
/-- **Exact Two-Channel Standard-QROM Marginal Identity**: Born probability in `stdTwoRun A k`
equals the uniform expectation over independent random oracles `(H₁, H₂)`. -/
theorem measureProb_stdTwoRun_eq_expect (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (E : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → (ι₁ → Y₁) → (ι₂ → Y₂) → Prop) :
    measureProb (stdTwoRun A k)
      (univ.filter fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
        ∃ H₁ H₂, p.2 = (Option.some ∘ H₁, Option.some ∘ H₂) ∧ E p.1 H₁ H₂) =
      𝔼 H : (ι₁ → Y₁) × (ι₂ → Y₂),
        measureProb (A.runAt H.1 H.2 k) (univ.filter fun a => E a H.1 H.2) := by
  have hEq :
      (univ.filter fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
        ∃ H₁ H₂, p.2 = (Option.some ∘ H₁, Option.some ∘ H₂) ∧ E p.1 H₁ H₂) =
      (univ.filter fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × (OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂) =>
        ∃ H : (ι₁ → Y₁) × (ι₂ → Y₂), p.2 = (Option.some ∘ H.1, Option.some ∘ H.2) ∧
          E p.1 H.1 H.2) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, Prod.exists]
  rw [hEq]
  exact measureProb_eq_expect_of_embedding (stdTwoRun A k)
    (fun H : (ι₁ → Y₁) × (ι₂ → Y₂) => (Option.some ∘ H.1, Option.some ∘ H.2))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext
      (funext fun x => Option.some.inj (congrFun (congrArg Prod.fst h) x))
      (funext fun z => Option.some.inj (congrFun (congrArg Prod.snd h) z)))
    (fun H => A.runAt H.1 H.2 k) (fun a H => E a H.1 H.2) fun ⟨H₁, H₂⟩ a => by
      have hcard :
          (Fintype.card ((ι₁ → Y₁) × (ι₂ → Y₂)) : ℝ) =
            (Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁ * (Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂ := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_pow]
      have hpos1 : (0 : ℝ) ≤ (Fintype.card Y₁ : ℝ) ^ Fintype.card ι₁ := by positivity
      have hpos2 : (0 : ℝ) ≤ (Fintype.card Y₂ : ℝ) ^ Fintype.card ι₂ := by positivity
      simp only [stdTwoRun_ofLp_eq A k a (Option.some ∘ H₁) (Option.some ∘ H₂),
        Function.comp_apply, Option.isSome_some, implies_true, and_self, ↓reduceDIte,
        Option.get_some, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hpos1, Real.sq_sqrt hpos2, hcard, mul_inv, mul_assoc]

end TwoChannelStandard

section TwoChannelStability

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [DecidableEq Y₁] [AddCommGroup Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [DecidableEq Y₂] [AddCommGroup Y₂]
variable [Fintype W]

/-- **Exact Two-Channel Adversary-Register Marginal Identity**: Born probability of any
adversary-register predicate `P` in `compTwoRun A k` equals the uniform expectation over
independent oracles `(H₁, H₂)`. -/
theorem measureProb_compTwoRun_adv_eq_expect (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ)
    (P : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred P] :
    measureProb (compTwoRun A k) (univ.filter fun p => P p.1) =
      𝔼 H : (ι₁ → Y₁) × (ι₂ → Y₂),
        measureProb (A.runAt H.1 H.2 k) (univ.filter fun a => P a) := by
  refine (Eq.trans ?_ (measureProb_stdTwoRun_eq_expect A k (fun a _ _ => P a))).trans ?_
  · have hcomp_std :
        measureProb (compTwoRun A k) (univ.filter fun p => P p.1) =
          measureProb (stdTwoRun A k) (univ.filter fun p => P p.1) := by
      rw [← norm_projOutcomes_sq, ← norm_projOutcomes_sq, stdTwoRun_eq_decompBoth_compTwoRun,
        decompBoth_comm_projAdv P (compTwoRun A k), LinearIsometryEquiv.norm_map]
    rw [hcomp_std, measureProb, measureProb, sum_filter, sum_filter]
    refine sum_congr rfl fun ⟨a, ⟨D₁, D₂⟩⟩ _ => ?_
    by_cases hfull : (∀ x : ι₁, (D₁ x).isSome) ∧ (∀ z : ι₂, (D₂ z).isSome)
    · have hex : ∃ H₁ H₂, (D₁, D₂) = (Option.some ∘ H₁, Option.some ∘ H₂) :=
        ⟨fun x => (D₁ x).get (hfull.1 x), fun z => (D₂ z).get (hfull.2 z),
          Prod.ext (funext fun x => (Option.some_get (hfull.1 x)).symm)
            (funext fun z => (Option.some_get (hfull.2 z)).symm)⟩
      by_cases hP : P a
      · simp only [hP, and_true, hex, ↓reduceIte]
      · simp only [hP, and_false, exists_false, ↓reduceIte]
    · have hzero : (stdTwoRun A k).ofLp (a, (D₁, D₂)) = 0 := by
        rw [stdTwoRun_ofLp_eq]
        simp only [hfull, ↓reduceDIte]
      simp only [hzero, norm_zero, zero_pow two_ne_zero, ite_self]
  · refine congrArg _ (funext fun _ => congrArg (measureProb _) ?_)
    ext a
    simp only [mem_filter, mem_univ, true_and]

/-- Two-channel support-size invariant: after `k` steps, channel-1 DB has size `≤ schedCountChan1`
and channel-2 DB has size `≤ schedCountChan2` (no `QromRange` witness required). -/
theorem compTwoRun_support_card_le (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) :
    ∀ a D₁ D₂,
      ((dbSupport D₁).card > schedCountChan1 A.sched k ∨
        (dbSupport D₂).card > schedCountChan2 A.sched k) →
      (compTwoRun A k).ofLp (a, (D₁, D₂)) = 0 := by
  induction k with
  | zero =>
    intro a D₁ D₂ hbig
    rw [compTwoRun, liftTwoAdv_apply]
    have hnot : (D₁, D₂) ≠ (fun _ => none, fun _ => none) := by
      intro hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      simp only [dbSupport_empty, card_empty, schedCountChan1_zero, schedCountChan2_zero,
        gt_iff_lt, Nat.not_lt_zero, or_self] at hbig
    have hvec : (WithLp.toLp 2 fun a' => (emptyTwoKet A.init).ofLp (a', (D₁, D₂))) = 0 := by
      ext a'
      simp only [emptyTwoKet, hnot, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    rw [hvec, map_zero]
    rfl
  | succ k ih =>
    have hcnt := schedCount_succ_of_getElem? A.sched k
    rw [compTwoRun]
    cases hs : A.sched[k]? with
    | none =>
      rw [hs] at hcnt
      intro a D₁ D₂ hbig
      rw [hcnt.1, hcnt.2] at hbig
      exact ih a D₁ D₂ hbig
    | some b =>
      rw [hs] at hcnt
      intro a D₁ D₂ hbig
      cases b
      · rw [hcnt.1, hcnt.2] at hbig
        rw [liftTwoAdv_apply]
        have hvec : (WithLp.toLp 2 fun a' =>
            (compChan1 (compTwoRun A k)).ofLp (a', (D₁, D₂))) = 0 := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          exact compJointOracle_ofLp_eq_zero_of_update
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv (compTwoRun A k))
            x₁ y₁ ((x₂, y₂, w), D₂) D₁ fun d y' =>
              ih ((x₁, y'), (x₂, y₂), w) (Function.update D₁ x₁ d) D₂
                (hbig.imp (card_dbSupport_update_gt x₁ d) id)
        rw [hvec, map_zero]
        rfl
      · rw [hcnt.1, hcnt.2] at hbig
        rw [liftTwoAdv_apply]
        have hvec : (WithLp.toLp 2 fun a' =>
            (compChan2 (compTwoRun A k)).ofLp (a', (D₁, D₂))) = 0 := by
          ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩
          exact compJointOracle_ofLp_eq_zero_of_update
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv (compTwoRun A k))
            x₂ y₂ ((x₁, y₁, w), D₁) D₂ fun d y' =>
              ih ((x₁, y₁), (x₂, y'), w) D₁ (Function.update D₂ x₂ d)
                (hbig.imp id (card_dbSupport_update_gt x₂ d))
        rw [hvec, map_zero]
        rfl

private theorem compJointOracle_drop_extra_work {ιa Ya ιb Yb W' : Type*}
    [Fintype ιa] [DecidableEq ιa] [Fintype Ya] [DecidableEq Ya] [AddCommGroup Ya]
    [Fintype ιb] [DecidableEq ιb] [Fintype Yb] [Fintype W']
    (ξ : JointState ιa Ya ((ιb × Yb × W') × OracleDB ιb Yb))
    (xa : ιa) (ya : Ya) (xb : ιb) (yb : Yb) (w : W')
    (Da : OracleDB ιa Ya) (Db : OracleDB ιb Yb) :
    (compJointOracle ξ).ofLp ((xa, ya, ((xb, yb, w), Db)), Da) =
      (compJointOracle (WithLp.toLp 2 fun ((xa', ya', (xb', yb', w')), Da') =>
        ξ.ofLp ((xa', ya', ((xb', yb', w'), Db)), Da'))).ofLp ((xa, ya, (xb, yb, w)), Da) := by
  rw [compJointOracle_eq, compJointOracle_eq]
  simp_rw [decompAll_eq_decompList]
  rw [decompList_drop_extra_work]
  refine decompList_eq_of_eq_on_adv (W := ιb × Yb × W') (univ : Finset ιa).toList
    (fun Da' => ?_) Da
  cases hD : Da' xa with
  | none =>
    rw [stdJointOracle_apply_none _ xa ya _ Da' hD, stdJointOracle_apply_none _ xa ya _ Da' hD,
      decompList_drop_extra_work]
  | some h =>
    rw [stdJointOracle_apply_some _ xa ya _ Da' hD, stdJointOracle_apply_some _ xa ya _ Da' hD,
      decompList_drop_extra_work]

omit [DecidableEq Y₂] [AddCommGroup Y₂] in
private theorem compChan1_transition_norm_le (R₁ : QromRange Y₁)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (k₁ k₂ : ℕ) (B₁ : ℝ)
    (hstable₁ : ∀ (x : ι₁) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ k₁ → (dbSupport D₂).card ≤ k₂ →
      ∃ F : Finset Y₁, (F.card : ℝ) ≤ B₁ ∧
        ((∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D₁ x d, D₂)) ∨
         (∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D₁ x d, D₂))))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hnotBad : ∀ a D₁ D₂, Bad (D₁, D₂) → ψ.ofLp (a, (D₁, D₂)) = 0)
    (hcard : ∀ a D₁ D₂, (dbSupport D₁).card > k₁ ∨ (dbSupport D₂).card > k₂ →
      ψ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projTwoDB Bad (compChan1 ψ)‖ ≤ Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) * ‖ψ‖ := by
  classical
  by_cases hι₁ : Nonempty ι₁
  · obtain ⟨x₀⟩ := hι₁
    obtain ⟨F₀, hF₀, _⟩ := hstable₁ x₀ (fun _ => none) (fun _ => none)
      (by simp only [dbSupport_empty, card_empty, Nat.zero_le])
      (by simp only [dbSupport_empty, card_empty, Nat.zero_le])
    have hB₁ : 0 ≤ B₁ := le_trans (Nat.cast_nonneg _) hF₀
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), projTwoDB, norm_projOutcomes_sq, measureProb,
      sum_filter, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right (f := fun Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ => _)]
    conv_rhs =>
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
        Fintype.sum_prod_type_right (f := fun Ds : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ => _), mul_sum]
    refine sum_le_sum fun D₂ _ => ?_
    let sliceD₂ : JointState ι₁ Y₁ (ι₂ × Y₂ × W) :=
      WithLp.toLp 2 fun ((x₁, y₁, (x₂, y₂, w)), D₁) => ψ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂))
    have hcomp_slice x₁ y₁ x₂ y₂ w D₁ :
        (compChan1 ψ).ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂)) =
          (compJointOracle sliceD₂).ofLp ((x₁, y₁, (x₂, y₂, w)), D₁) :=
      compJointOracle_drop_extra_work (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan1Equiv ψ)
        x₁ y₁ x₂ y₂ w D₁ D₂
    by_cases hD₂ : (dbSupport D₂).card > k₂
    · have hzero : sliceD₂ = 0 := by
        ext ⟨⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩, D₁⟩
        exact hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ (Or.inr hD₂)
      rw [sum_eq_zero fun D₁ _ => sum_eq_zero fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ _ => by
        simp [hcomp_slice, hzero]]
      positivity
    · push Not at hD₂
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (compJointOracle_transition_norm_le R₁
        (fun D₁ => Bad (D₁, D₂)) k₁ B₁ (fun x D₁ hD₁ => hstable₁ x D₁ D₂ hD₁ hD₂) sliceD₂
        (fun ⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩ D₁ hB => hnotBad ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hB)
        (fun ⟨x₁, y₁, ⟨x₂, y₂, w⟩⟩ D₁ hc => hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ (Or.inl hc))) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), projDB, norm_projOutcomes_sq, measureProb,
        sum_filter, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right (f := fun p : (ι₁ × Y₁ × (ι₂ × Y₂ × W)) × _ => _),
        Fintype.sum_prod_type_right (f := fun p : (ι₁ × Y₁ × (ι₂ × Y₂ × W)) × _ => _)] at hsq
      have hlhs : ∑ D₁, ∑ a, (if Bad (D₁, D₂) then ‖(compChan1 ψ).ofLp (a, (D₁, D₂))‖ ^ 2 else 0) =
          ∑ D₁, ∑ a, if Bad (D₁, D₂) then ‖(compJointOracle sliceD₂).ofLp (a, D₁)‖ ^ 2 else 0 :=
        sum_congr rfl fun D₁ _ => Fintype.sum_equiv advChan1Equiv _ _ fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ =>
          by rw [hcomp_slice]; rfl
      have hrhs : ∑ D₁, ∑ a, ‖ψ.ofLp (a, (D₁, D₂))‖ ^ 2 =
          ∑ D₁, ∑ a, ‖sliceD₂.ofLp (a, D₁)‖ ^ 2 :=
        sum_congr rfl fun D₁ _ => Fintype.sum_equiv advChan1Equiv _ _ fun _ => rfl
      rw [hlhs, hrhs]
      exact hsq
  · have hzero : projTwoDB Bad (compChan1 ψ) = 0 := by
      ext ⟨⟨⟨x₁, _⟩, _, _⟩, _⟩
      exact (hι₁ ⟨x₁⟩).elim
    rw [hzero, norm_zero]
    positivity

omit [DecidableEq Y₁] [AddCommGroup Y₁] in
private theorem compChan2_transition_norm_le (R₂ : QromRange Y₂)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (k₁ k₂ : ℕ) (B₂ : ℝ)
    (hstable₂ : ∀ (z : ι₂) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ k₁ → (dbSupport D₂).card ≤ k₂ →
      ∃ F : Finset Y₂, (F.card : ℝ) ≤ B₂ ∧
        ((∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → ¬ Bad (D₁, Function.update D₂ z d)) ∨
         (∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → Bad (D₁, Function.update D₂ z d))))
    (ψ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hnotBad : ∀ a D₁ D₂, Bad (D₁, D₂) → ψ.ofLp (a, (D₁, D₂)) = 0)
    (hcard : ∀ a D₁ D₂, (dbSupport D₁).card > k₁ ∨ (dbSupport D₂).card > k₂ →
      ψ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projTwoDB Bad (compChan2 ψ)‖ ≤ Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ)) * ‖ψ‖ := by
  let sw : TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] _ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ swapChans
  rw [compChan2_eq_swap, ← sw.norm_map, ← sw.norm_map ψ, show
      sw (projTwoDB Bad (sw.symm (compChan1 (sw ψ)))) =
        projTwoDB (fun p => Bad (p.2, p.1)) (compChan1 (sw ψ)) from by
    ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
    simp only [sw, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, projTwoDB,
      projOutcomes_apply, swapChans]
    rfl]
  exact compChan1_transition_norm_le R₂ (fun p => Bad (p.2, p.1)) k₂ k₁ B₂
    (fun z D₂ D₁ h2 h1 => hstable₂ z D₁ D₂ h1 h2) (sw ψ)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ hB => hnotBad ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hB)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ hc => hcard ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hc.symm)

/-- **Iterative Two-Channel Compressed-Oracle Stability Bound**: if `Bad` is false on the empty
databases and has uniform per-query stability budgets `B₁, B₂` on all reachable database sizes
`(≤ Q₁, ≤ Q₂)`, then `‖projTwoDB Bad (compTwoRun A k)‖` is bounded by
`(schedCountChan1 * √(6 * B₁ / |Y₁|) + schedCountChan2 * √(6 * B₂ / |Y₂|)) * ‖A.init‖`. -/
theorem norm_projTwoDB_compTwoRun_le (R₁ : QromRange Y₁) (R₂ : QromRange Y₂)
    (Bad : OracleDB ι₁ Y₁ × OracleDB ι₂ Y₂ → Prop) [DecidablePred Bad]
    (hinit_notBad : ¬ Bad (fun _ => none, fun _ => none))
    (A : TwoChannelQromAlg ι₁ Y₁ ι₂ Y₂ W) (k : ℕ) (B₁ B₂ : ℝ)
    (hstable₁ : ∀ (x : ι₁) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ schedCountChan1 A.sched k →
      (dbSupport D₂).card ≤ schedCountChan2 A.sched k →
      ∃ F : Finset Y₁, (F.card : ℝ) ≤ B₁ ∧
        ((∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → ¬ Bad (Function.update D₁ x d, D₂)) ∨
         (∀ d : Option Y₁, (∀ y ∈ F, d ≠ some y) → Bad (Function.update D₁ x d, D₂))))
    (hstable₂ : ∀ (z : ι₂) (D₁ : OracleDB ι₁ Y₁) (D₂ : OracleDB ι₂ Y₂),
      (dbSupport D₁).card ≤ schedCountChan1 A.sched k →
      (dbSupport D₂).card ≤ schedCountChan2 A.sched k →
      ∃ F : Finset Y₂, (F.card : ℝ) ≤ B₂ ∧
        ((∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → ¬ Bad (D₁, Function.update D₂ z d)) ∨
         (∀ d : Option Y₂, (∀ y ∈ F, d ≠ some y) → Bad (D₁, Function.update D₂ z d)))) :
    ‖projTwoDB Bad (compTwoRun A k)‖ ≤
      ((schedCountChan1 A.sched k : ℝ) * Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ))) *
        ‖A.init‖ := by
  suffices hgen : ∀ m ≤ k, ‖projTwoDB Bad (compTwoRun A m)‖ ≤
      ((schedCountChan1 A.sched m : ℝ) * Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ)) +
        (schedCountChan2 A.sched m : ℝ) * Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ))) *
        ‖A.init‖ from hgen k le_rfl
  intro m hm
  induction m with
  | zero =>
    rw [compTwoRun, projTwoDB, liftTwoAdv, projOutcomes_snd_liftLeftIso_comm,
      LinearIsometry.norm_map, schedCountChan1_zero, schedCountChan2_zero,
      show projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => Bad p.2)
          (emptyTwoKet A.init) = 0 from by
        ext ⟨a, Ds⟩
        simp only [projOutcomes_apply, emptyTwoKet, WithLp.ofLp_zero, Pi.zero_apply]
        by_cases hD : Ds = (fun _ => none, fun _ => none)
        · simp only [hD, hinit_notBad, ↓reduceIte]
        · simp only [hD, ↓reduceIte, ite_self]]
    simp only [norm_zero, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    have hcnt := schedCount_succ_of_getElem? A.sched m
    cases hs : A.sched[m]? with
    | none =>
      rw [hs] at hcnt
      simpa only [compTwoRun, hs, hcnt.1, hcnt.2] using ih hm_le
    | some b =>
      rw [hs] at hcnt
      let φ := compTwoRun A m
      have hmono1 := (List.take_prefix_take_left (l := A.sched) hm_le).sublist.count_le false
      have hmono2 := (List.take_prefix_take_left (l := A.sched) hm_le).sublist.count_le true
      have hnb : ∀ a D₁ D₂, Bad (D₁, D₂) →
          (projOutcomes (fun p => ¬ Bad p.2) φ).ofLp (a, (D₁, D₂)) = 0 := fun _ _ _ hB => by
        simp only [projOutcomes_apply, hB, not_true_eq_false, ↓reduceIte]
      have hcard_good : ∀ a D₁ D₂, (dbSupport D₁).card > schedCountChan1 A.sched m ∨
          (dbSupport D₂).card > schedCountChan2 A.sched m →
          (projOutcomes (fun p => ¬ Bad p.2) φ).ofLp (a, (D₁, D₂)) = 0 := fun a D₁ D₂ hc => by
        simp only [projOutcomes_apply]
        split_ifs <;> first | rfl | exact compTwoRun_support_card_le A m a D₁ D₂ hc
      let O : TwoJointState ι₁ Y₁ ι₂ Y₂ W ≃ₗᵢ[ℂ] _ := if b then compChan2 else compChan1
      let δ := if b then Real.sqrt (6 * B₂ / (Fintype.card Y₂ : ℝ))
        else Real.sqrt (6 * B₁ / (Fintype.card Y₁ : ℝ))
      have hstep := norm_projOutcomes_iso_step_le
        (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => Bad p.2) O.toLinearIsometry φ
        (δ := δ) (by cases b <;> exact Real.sqrt_nonneg _) (by
          cases b
          · simpa only [O, δ, Bool.false_eq_true, ↓reduceIte, projTwoDB,
              LinearIsometryEquiv.coe_toLinearIsometry] using
              compChan1_transition_norm_le R₁ Bad _ _ B₁
                (fun x D₁ D₂ h1 h2 => hstable₁ x D₁ D₂ (h1.trans hmono1) (h2.trans hmono2)) _ hnb
                hcard_good
          · simpa only [O, δ, ↓reduceIte, projTwoDB, LinearIsometryEquiv.coe_toLinearIsometry] using
              compChan2_transition_norm_le R₂ Bad _ _ B₂
                (fun z D₁ D₂ h1 h2 => hstable₂ z D₁ D₂ (h1.trans hmono1) (h2.trans hmono2)) _ hnb
                hcard_good)
      rw [show compTwoRun A (m + 1) = liftTwoAdv (A.unitary (m + 1)) (O φ) from by
        cases b <;> simp only [compTwoRun, hs, O, φ, Bool.false_eq_true, ↓reduceIte],
        projTwoDB, liftTwoAdv, projOutcomes_snd_liftLeftIso_comm, LinearIsometry.norm_map,
        ← projTwoDB]
      rw [norm_compTwoRun, LinearIsometryEquiv.coe_toLinearIsometry, ← projTwoDB] at hstep
      cases b <;> simp only [δ, Bool.false_eq_true, ↓reduceIte] at hstep <;>
        rw [hcnt.1, hcnt.2, Nat.cast_add, Nat.cast_one] <;> linarith [ih hm_le]

end TwoChannelStability

section TwoChannelRecording

variable {ι₁ Y₁ ι₂ Y₂ W : Type*}
variable [Fintype ι₁] [DecidableEq ι₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
variable [Fintype ι₂] [DecidableEq ι₂] [Fintype Y₂] [DecidableEq Y₂] [Nonempty Y₂]
variable [Fintype W]

/-- Two-channel Recording Lemma on channel 1 (with optional active guard `active`). -/
theorem norm_mismatch_chan1_decompBoth_le
    (active : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred active]
    (slotOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → ι₁) (valOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Y₁)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hmatch : ∀ a D₁ D₂, active a → D₁ (slotOf a) ≠ some (valOf a) → φ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projOutcomes
        (fun ⟨a, D₁, _⟩ => active a ∧ D₁ (slotOf a) ≠ some (valOf a))
        (decompBoth φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y₁ : ℝ)) * ‖φ‖ := by
  classical
  let φ' := projOutcomes (fun p : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W × _ => active p.1) φ
  have hproj_eq :
      projOutcomes (fun ⟨a, D₁, _⟩ => active a ∧ D₁ (slotOf a) ≠ some (valOf a)) (decompBoth φ) =
        projOutcomes (fun ⟨a, D₁, _⟩ => D₁ (slotOf a) ≠ some (valOf a)) (decompBoth φ') := by
    rw [← decompBoth_comm_projAdv active φ]
    ext ⟨a, ⟨D₁, D₂⟩⟩
    simp only [projOutcomes_apply]
    split_ifs <;> tauto
  rw [hproj_eq, decompBoth, LinearIsometryEquiv.trans_apply, ← decompChan1_decompChan2_comm]
  let ψ := decompChan2 φ'
  have hmatch_ψ : ∀ a D₁ D₂, D₁ (slotOf a) ≠ some (valOf a) → ψ.ofLp (a, (D₁, D₂)) = 0 := by
    intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, w⟩ D₁ D₂ hne
    change (decompAll (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ chan2Equiv φ')).ofLp
        ((x₂, y₂, ((x₁, y₁, w), D₁)), D₂) = 0
    have h0 : (decompAll (0 : JointState ι₂ Y₂ ((ι₁ × Y₁ × W) × OracleDB ι₁ Y₁))).ofLp
        ((x₂, y₂, ((x₁, y₁, w), D₁)), D₂) = 0 := by
      rw [map_zero]
      rfl
    rw [← h0]
    refine decompAll_eq_of_eq_on_adv (fun D₂' => ?_) D₂
    change (if active ((x₁, y₁), (x₂, y₂), w) then
        φ.ofLp (((x₁, y₁), (x₂, y₂), w), (D₁, D₂')) else 0) = 0
    by_cases ha : active ((x₁, y₁), (x₂, y₂), w)
    · rw [ite_eq_left_iff.mpr fun hn => absurd ha hn]
      exact hmatch _ D₁ D₂' ha hne
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc ha]
  let slot1 : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) → ι₁ :=
    fun (x₁, y₁, ((x₂, y₂, w), _)) => slotOf ((x₁, y₁), (x₂, y₂), w)
  let val1 : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) → Y₁ :=
    fun (x₁, y₁, ((x₂, y₂, w), _)) => valOf ((x₁, y₁), (x₂, y₂), w)
  let c1 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chan1Equiv (ι₁ := ι₁) (Y₁ := Y₁) (ι₂ := ι₂)
    (Y₂ := Y₂) (W := W))
  have hrec := norm_mismatch_decompAll_le slot1 val1 (c1 ψ)
    (fun ⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩ D₁ hne => hmatch_ψ ((x₁, y₁), (x₂, y₂), w) D₁ D₂ hne)
  have hnorm_lhs :
      ‖projOutcomes (fun ⟨a, D₁, _⟩ => D₁ (slotOf a) ≠ some (valOf a)) (decompChan1 ψ)‖ =
        ‖projOutcomes (fun p : (ι₁ × Y₁ × ((ι₂ × Y₂ × W) × OracleDB ι₂ Y₂)) × OracleDB ι₁ Y₁ =>
          p.2 (slot1 p.1) ≠ some (val1 p.1)) (decompAll (c1 ψ))‖ := by
    rw [← c1.norm_map]
    refine congrArg norm ?_
    ext ⟨⟨x₁, y₁, ⟨⟨x₂, y₂, w⟩, D₂⟩⟩, D₁⟩
    simp only [c1, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      projOutcomes_apply, decompChan1, LinearIsometryEquiv.trans_apply]
    rfl
  rw [hnorm_lhs]
  refine hrec.trans ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_projOutcomes_le _ _) (Real.sqrt_nonneg _)

/-- Two-channel Recording Lemma on channel 2 (with optional active guard `active`). -/
theorem norm_mismatch_chan2_decompBoth_le
    (active : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Prop) [DecidablePred active]
    (slotOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → ι₂) (valOf : TwoAdvReg ι₁ Y₁ ι₂ Y₂ W → Y₂)
    (φ : TwoJointState ι₁ Y₁ ι₂ Y₂ W)
    (hmatch : ∀ a D₁ D₂, active a → D₂ (slotOf a) ≠ some (valOf a) → φ.ofLp (a, (D₁, D₂)) = 0) :
    ‖projOutcomes
        (fun ⟨a, _, D₂⟩ => active a ∧ D₂ (slotOf a) ≠ some (valOf a))
        (decompBoth φ)‖ ≤
      Real.sqrt (2 / (Fintype.card Y₂ : ℝ)) * ‖φ‖ := by
  classical
  let sw := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapChans (ι₁ := ι₁) (Y₁ := Y₁) (ι₂ := ι₂)
    (Y₂ := Y₂) (W := W))
  have hnorm_lhs :
      ‖projOutcomes (fun ⟨a, _, D₂⟩ => active a ∧ D₂ (slotOf a) ≠ some (valOf a))
          (decompBoth φ)‖ =
        ‖projOutcomes
            (fun ⟨a, D₂, _⟩ => active (swapAdvChans.symm a) ∧
              D₂ (slotOf (swapAdvChans.symm a)) ≠ some (valOf (swapAdvChans.symm a)))
            (decompBoth (sw φ))‖ := by
    rw [← sw.norm_map]
    refine congrArg norm ?_
    rw [← swapChans_decompBoth_eq]
    ext ⟨⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩, ⟨D₂, D₁⟩⟩
    simp only [sw, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      projOutcomes_apply, swapChans, swapAdvChans]
    rfl
  rw [hnorm_lhs, ← sw.norm_map φ]
  exact norm_mismatch_chan1_decompBoth_le (fun a => active (swapAdvChans.symm a))
    (fun a => slotOf (swapAdvChans.symm a)) (fun a => valOf (swapAdvChans.symm a)) (sw φ)
    (fun ⟨⟨x₂, y₂⟩, ⟨x₁, y₁⟩, w⟩ D₂ D₁ ha hne => hmatch ((x₁, y₁), (x₂, y₂), w) D₁ D₂ ha hne)

end TwoChannelRecording

-- Concrete non-vacuous interleaved 2-query witness over `Y₁ = Y₂ = ZMod 8` (`|Y| = 8`):
-- `A` queries channel 1 (`false`) then channel 2 (`true`) from `|(((), 0), ((), 0), ())⟩`.
-- Exact adversary marginal for `y₁ = 0 ∧ y₂ = 0` is `1 / 64`; `Bad (D₁, D₂)` (`D₁ () = some 0`)
-- satisfies `0 < 1 / 16 ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ ≤ √(6 / 8) < 1`.
private example :
    let Y := ZMod 8
    let a0 : TwoAdvReg Unit Y Unit Y Unit := (((), 0), ((), 0), ())
    let A : TwoChannelQromAlg Unit Y Unit Y Unit :=
      { sched := [false, true], init := ket a0, unitary := fun _ => LinearIsometry.id }
    let Bad : OracleDB Unit Y × OracleDB Unit Y → Prop := fun Ds => Ds.1 () = some 0
    measureProb (compTwoRun A 2) (univ.filter fun p => p.1 = a0) = 1 / 64 ∧
      (1 / 16 : ℝ) ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ ∧
      ‖projTwoDB Bad (compTwoRun A 2)‖ ≤ Real.sqrt (6 / 8) ∧
      Real.sqrt (6 / 8) < 1 := by
  intro Y a0 A Bad
  have hcardY : (Fintype.card Y : ℝ) = 8 := by simp [Y, ZMod.card]
  have hrun (H₁ H₂ : Unit → Y) : A.runAt H₁ H₂ 2 = ket (((), H₁ ()), ((), H₂ ()), ()) := by
    ext ⟨⟨⟨⟩, y₁⟩, ⟨⟨⟩, y₂⟩, ⟨⟩⟩
    change (advOracleChan2 H₂ (advOracleChan1 H₁ (ket a0))).ofLp (((), y₁), ((), y₂), ()) = _
    simp only [advOracleChan2_apply, advOracleChan1_apply, ket_apply, a0, Prod.mk.injEq, true_and,
      and_true, sub_eq_zero]
  have hmarg : measureProb (compTwoRun A 2) (univ.filter fun p => p.1 = a0) = 1 / 64 := by
    rw [measureProb_compTwoRun_adv_eq_expect A 2 (fun a => a = a0), Fintype.expect_eq_sum_div_card]
    have hpt (H : (Unit → Y) × (Unit → Y)) :
        measureProb (A.runAt H.1 H.2 2) (univ.filter fun a => a = a0) =
          if H = (fun _ => 0, fun _ => 0) then (1 : ℝ) else 0 := by
      rw [hrun, measureProb_ket]
      have hiff : (((), H.1 ()), ((), H.2 ()), ()) = a0 ↔ H = (fun _ => 0, fun _ => 0) :=
        ⟨fun h => Prod.ext (funext fun () => congrArg (fun ((_, y₁), _, _) => y₁) h)
          (funext fun () => congrArg (fun (_, (_, y₂), _) => y₂) h), fun h => by simp [a0, h]⟩
      simp only [mem_filter, mem_univ, true_and, hiff]
    simp only [hpt, sum_ite_eq', mem_univ, ↓reduceIte, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_unique, pow_one, Nat.cast_mul, hcardY]
    norm_num
  let pB : TwoAdvReg Unit Y Unit Y Unit × _ → Prop := fun p => Bad p.2
  let φ := projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => p.1 = a0) (stdTwoRun A 2)
  have hdecomp_φ : decompBoth φ =
      projOutcomes (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => p.1 = a0) (compTwoRun A 2) := by
    simp only [φ, stdTwoRun_eq_decompBoth_compTwoRun, decompBoth_comm_projAdv (fun a => a = a0),
      decompBoth_involutive]
  have hφ_norm : ‖φ‖ = 1 / 8 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [← decompBoth.norm_map, hdecomp_φ, norm_projOutcomes_sq, hmarg]
    norm_num
  have hrec := norm_mismatch_chan1_decompBoth_le (fun _ => True) (fun _ => ()) (fun _ => (0 : Y))
    φ fun a D₁ D₂ _ hne => by
      simp only [φ, projOutcomes_apply, stdTwoRun_ofLp_eq]
      split_ifs with ha hfull
      · subst ha
        rw [hrun, ket_apply, ite_eq_right fun heq => (hne ((congrArg
          (fun ((_, y₁), _, _) => some y₁) heq).trans (Option.some_get (hfull.1 ()))).symm).elim,
          mul_zero]
      · rfl
      · rfl
  have hsum := norm_add_le (projOutcomes pB (decompBoth φ))
    (projOutcomes (fun p => ¬ pB p) (decompBoth φ))
  rw [projOutcomes_add_projOutcomes_not, LinearIsometryEquiv.norm_map, hφ_norm] at hsum
  have hsub : ‖projOutcomes pB (decompBoth φ)‖ ≤ ‖projTwoDB Bad (compTwoRun A 2)‖ := by
    suffices heq : projOutcomes pB (decompBoth φ) = projOutcomes
        (fun p : TwoAdvReg Unit Y Unit Y Unit × _ => p.1 = a0) (projTwoDB Bad (compTwoRun A 2)) from
      heq ▸ norm_projOutcomes_le _ _
    rw [hdecomp_φ, projTwoDB, projOutcomes_projOutcomes, projOutcomes_projOutcomes]
    ext ⟨_, _⟩
    simp only [projOutcomes_apply, pB, and_comm]
  simp only [pB, Bad, true_and, hcardY, hφ_norm] at hsum hsub hrec
  rw [show (2 : ℝ) / 8 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrec
  have hst := norm_projTwoDB_compTwoRun_le (zModQromRange 8) (zModQromRange 8) Bad (by simp [Bad])
    A 2 1 0 (fun _ _ _ _ _ => ⟨{0}, by simp, Or.inl fun d hd => by
      simpa only [Bad, Function.update_self] using hd 0 (mem_singleton_self 0)⟩)
    (fun _ D₁ _ _ _ => ⟨∅, by simp, if hB : D₁ () = some 0 then Or.inr fun _ _ => hB else
      Or.inl fun _ _ => hB⟩)
  simp only [show schedCountChan1 A.sched 2 = 1 from rfl,
    show schedCountChan2 A.sched 2 = 1 from rfl, A, ZMod.card, Nat.cast_ofNat, norm_ket,
    Nat.cast_one, one_mul, mul_one, mul_zero, zero_div, Real.sqrt_zero, add_zero] at hst
  exact ⟨hmarg, by linarith, hst, (Real.sqrt_lt' one_pos).mpr (by norm_num)⟩

end Cslib.Crypto.QROM
