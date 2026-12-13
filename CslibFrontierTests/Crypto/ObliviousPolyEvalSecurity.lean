/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Security
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for word-level Naor–Pinkas OPE and computational security

Concrete execution and boundary checks over the order-11 Schnorr subgroup modulo `23`
(`schnorrGroups`, `d23`) plus a generic fixed-group non-vacuity witness showing that
`PrimeOrderGroupFamily.DDH` is load-bearing in `DDH.opeExpSenderPrivacy`:

1. **Scalar OPE end-to-end execution:** `opeBuildChaffPairs`, `opeSenderEvalPairs`, `opeSelectOT`,
   and `opeInterpolateZeroNat` recover `P(4) = 5 (mod 11)` for `P(y) = 3 + 2 y + y²`, `dP = 2`,
   `k = 1`, `dR = 2`, `pts = [1, 2, 3]`, while flipping a choice bit changes the OT-selected view.
2. **Exponent-domain OPE end-to-end execution (`decide` + `opeExp_complete`):**
   `opeExpReceiverKeys`, `opeExpSenderReplyWithCoins`, and `opeExpDecryptSelected` recover the
   exact encoded group elements `Q(xᵢ, S(xᵢ)) • g` on `d23` (while flipping a choice bit fails),
   and `opeExpReceiverReconstruct` recovers `5 • g = P(4) • g`.
3. **Full-table non-hiding witness:** instantiating `opeChaffTable_full_ne_of_ne` on `d23` with
   `k = 1`, `pts = [1, 2]`, and `n = 4` separates secrets `0` and `1`.
4. **Fixed-group non-vacuity (`not_opeExpSenderPrivacy_const`):** for every
   `PrimeOrderGroupFamily F` and every fixed `d : F.Desc`, the constant-time PPT adversary
   `opeZeroBranchTest` distinguishes `opeExpSenderRealGame` (probability `1 / q` up to `1 / 2ⁿ`)
   from `opeExpSenderIdealGame` (probability `1 / q²` up to `2 / 2ⁿ`), refuting
   `OPEExpSenderPrivacy F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)`
   `(fun _ => 1)`.
-/

public section

namespace CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.ObliviousPolyEval
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete Schnorr group (`p = 23`, `q = 11`, `g = 2`) execution and boundary tests -/

/-- Order-11 Schnorr subgroup modulo `23` with generator `2`. -/
@[expose] def d23 : schnorrGroups.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by norm_num
  prime_order := by norm_num
  one_lt_generator := by norm_num
  generator_lt := by norm_num
  generator_pow := by norm_num

/-- Concrete scalar OPE round-trip and wrong-bit boundary on `d23` (`q = 11`):
`P(y) = 3 + 2 y + y²`, `α = 4`, `sTail = [5]`, `rTail = [6, 7]`, `pts = [1, 2, 3]`,
`chaff = [8, 9, 10]`, `bits = [false, true, false]` yields `P(4) = 27 ≡ 5 (mod 11)` via
`opeInterpolateZeroNat`, while flipping the first OT bit alters `opeSelectOT`. -/
theorem scalar_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3]
    let bits := [false, true, false]
    let pairs := opeBuildChaffPairs q 4 [5] pts [8, 9, 10] bits
    let evalPairs := opeSenderEvalPairs q pCoeffs [6, 7] pts pairs
    opeInterpolateZeroNat q pts (opeSelectOT bits evalPairs) = 5 ∧
      opePolyEvalNat q pCoeffs 4 = 5 ∧
      opeSelectOT [true, true, false] evalPairs ≠ opeSelectOT bits evalPairs := by
  have hpts : (([1, 2, 3] : List ℕ).map (Nat.cast : ℕ → ZMod (schnorrGroups.order d23))).Nodup := by
    decide
  have : Fact (schnorrGroups.order d23).Prime := ⟨schnorrGroups.prime_order d23⟩
  have hcomp := ope_complete (q := schnorrGroups.order d23) (dP := 2) (k := 1) (dR := 2) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5]) (rTail := [6, 7]) (pts := [1, 2, 3])
    (chaff := [8, 9, 10]) (bits := [false, true, false])
    (by decide) (by decide) (by decide) (by decide) hpts (by decide) (by decide) (by decide)
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hflip :
      let q := schnorrGroups.order d23
      let pairs := opeBuildChaffPairs q 4 [5] [1, 2, 3] [8, 9, 10] [false, true, false]
      let evalPairs := opeSenderEvalPairs q [3, 2, 1] [6, 7] [1, 2, 3] pairs
      opeSelectOT [true, true, false] evalPairs ≠ opeSelectOT [false, true, false] evalPairs := by
    decide
  exact ⟨hcomp.trans hev, hev, hflip⟩

/-- Concrete exponent-domain OPE word-level decryption (`decide`) and reconstruction
(`opeExp_complete`) on `d23`, plus wrong-bit boundary rejection. -/
theorem exp_ope_d23_complete_and_boundary :
    let q := schnorrGroups.order d23
    let pCoeffs := [3, 2, 1]
    let pts := [1, 2, 3]
    let bits := [false, true, false]
    let recvCoins := [2, 3, 4]
    let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
    let uWord := schnorrGroups.smul (d23, 7, gW)
    let pairs := opeBuildChaffPairs q 4 [5] pts [8, 9, 10] bits
    let evalPairs := opeSenderEvalPairs q pCoeffs [6, 7] pts pairs
    let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord bits recvCoins
    let ctPairs := opeExpSenderReplyWithCoins schnorrGroups d23 pCoeffs [6, 7] pts pairs uWord
      pk0s [(5, 6), (7, 8), (9, 10)]
    let expectedWords := (opeSelectOT bits evalPairs).map fun y => schnorrGroups.smul (d23, y, gW)
    opeExpDecryptSelected schnorrGroups d23 bits recvCoins ctPairs = expectedWords ∧
      opeExpDecryptSelected schnorrGroups d23 [true, true, false] recvCoins ctPairs ≠
        expectedWords ∧
      opeExpReceiverReconstruct schnorrGroups d23 pts
        ((opeSelectOT bits evalPairs).map fun (y : ℕ) =>
          (y : ZMod q) • schnorrGroups.generator d23) =
        (5 : ZMod q) • schnorrGroups.generator d23 := by
  have hdec :
      let q := schnorrGroups.order d23
      let gW := schnorrGroups.encode d23 (schnorrGroups.generator d23)
      let uWord := schnorrGroups.smul (d23, 7, gW)
      let pairs := opeBuildChaffPairs q 4 [5] [1, 2, 3] [8, 9, 10] [false, true, false]
      let evalPairs := opeSenderEvalPairs q [3, 2, 1] [6, 7] [1, 2, 3] pairs
      let pk0s := opeExpReceiverKeys schnorrGroups d23 uWord [false, true, false] [2, 3, 4]
      let ctPairs := opeExpSenderReplyWithCoins schnorrGroups d23 [3, 2, 1] [6, 7] [1, 2, 3] pairs
        uWord pk0s [(5, 6), (7, 8), (9, 10)]
      let expectedWords := (opeSelectOT [false, true, false] evalPairs).map fun y =>
        schnorrGroups.smul (d23, y, gW)
      opeExpDecryptSelected schnorrGroups d23 [false, true, false] [2, 3, 4] ctPairs =
          expectedWords ∧
        opeExpDecryptSelected schnorrGroups d23 [true, true, false] [2, 3, 4] ctPairs ≠
          expectedWords := by
    decide
  have hrec := (opeExp_complete schnorrGroups d23 (dP := 2) (k := 1) (dR := 2) (α := 4)
    (pCoeffs := [3, 2, 1]) (sTail := [5]) (rTail := [6, 7]) (pts := [1, 2, 3])
    (chaff := [8, 9, 10]) (bits := [false, true, false]) (recvCoins := [2, 3, 4])
    (randPairs := [(5, 6), (7, 8), (9, 10)])
    ((7 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2
  have hsel : opeSelectOT [false, true, false]
      (opeSenderEvalPairs (schnorrGroups.order d23) [3, 2, 1] [6, 7] [1, 2, 3]
        (opeBuildChaffPairs (schnorrGroups.order d23) 4 [5] [1, 2, 3] [8, 9, 10]
          [false, true, false])) =
      [1, 2, 3].map fun x =>
        opeEvalPointNat (schnorrGroups.order d23) [3, 2, 1] [6, 7] x
          (opePolyEvalNat (schnorrGroups.order d23) (4 :: [5]) x) :=
    opeSelectOT_senderEvalPairs_chaffPairs _ _ _ _ _ _ _ _ le_rfl le_rfl
  have hev : opePolyEvalNat (schnorrGroups.order d23) [3, 2, 1] 4 = 5 := by decide
  have hevZ : (opePolyOfList (schnorrGroups.order d23) [3, 2, 1]).eval
      (4 : ZMod (schnorrGroups.order d23)) = (5 : ZMod (schnorrGroups.order d23)) := by
    have h4 := opePolyEvalNat_cast_eq (schnorrGroups.order d23) [3, 2, 1] 4
    rw [hev] at h4
    simpa only [Nat.cast_ofNat] using h4.symm
  refine ⟨hdec.1, hdec.2, ?_⟩
  rw [hsel, List.map_map]
  simpa only [Function.comp_def, Nat.cast_ofNat, hevZ] using hrec

/-- Concrete instantiation of the full chaff-table non-hiding boundary on `d23`: with `k = 1`,
`pts = [1, 2]` (`k + 1 = 2`), and `n = 4`, secrets `0` and `1` induce distinct
full chaff-table laws. -/
theorem opeChaffTable_d23_full_ne :
    (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 0 [1, 2])).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare schnorrGroups 4 d23 1 1 [1, 2])).map Prod.snd :=
  opeChaffTable_full_ne_of_ne schnorrGroups 4 d23
    (hpts := by decide) (hcard := by decide) (hne := by decide)

/-! ### Generic fixed-group non-vacuity (`not_opeExpSenderPrivacy_const`) -/

/-- Constant valid input choice with `dP = 1`, `k = 0`, `dR = 0`, `m = 1`: `P(y) = y`, `α = 0`,
`pts = [1]`, `chaff = [1]`, `bits = [false]`, `recvCoins = [0]`. -/
@[expose] def opeZeroBranchChoice : OPEExpSenderChoice :=
  { pCoeffs := [0, 1]
    secret := 0
    sTail := []
    pts := [1]
    chaff := [1]
    bits := [false]
    recvCoins := [0]
    state := [] }

/-- Default empty `OPEExpOTPair` fallback for `List.headD`. -/
@[expose] def emptyOTPair : OPEExpOTPair :=
  ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- Constant-time PPT adversary for fixed-group non-vacuity: chooses `opeZeroBranchChoice` and
accepts iff `uWord = F.encode d 0` and the unchosen branch ciphertext body equals
`F.encode d (F.generator d)`. -/
noncomputable def opeZeroBranchTest (F : PrimeOrderGroupFamily) : OPEExpSenderAdversary F :=
  { choose := fun _ _ => pure opeZeroBranchChoice
    guess := fun _ d _ uWord ctPairs =>
      pure (decide (uWord = F.encode d 0) &&
        decide ((ctPairs.headD emptyOTPair).branch1.body = F.encode d (F.generator d))) }

/-- `opeZeroBranchTest` is uniform strict PPT. -/
theorem isPPT_opeZeroBranchTest (F : PrimeOrderGroupFamily) : (opeZeroBranchTest F).IsPPT := by
  rw [OPEExpSenderAdversary.isPPT_iff]
  constructor
  · ppt [opeZeroBranchTest]
  · have hhead : ComputableInPolyTime
        (fun x : OPEExpSenderGuessIn F => x.ctPairs.headD emptyOTPair)
        (encOPEExpSenderGuessIn F) encOPEExpOTPair :=
      ComputableInPolyTime.listHeadDWithInput (by polytime) (.const emptyOTPair)
    ppt [opeZeroBranchTest]

private theorem eval_opeExpSenderRealGame_zeroBranchTest (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeZeroBranchTest F) n =
      (ProbComp.eval (F.sampleExp n d)).map fun (a : ℕ) => decide ((a : ZMod (F.order d)) = 0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h1mod : 1 % F.order d = 1 := Nat.mod_eq_of_lt (F.prime_order d).one_lt
  have hv : OPEExpValid 1 0 1 opeZeroBranchChoice = true := by decide
  unfold opeExpSenderRealGame opeZeroBranchTest opeExpSenderReply
    opeExpSenderReplyWithCoins opeExpReceiverKeys opeBuildChaffPairs opeSenderEvalPairs
    opeEvalPointNat opePolyEvalNat opeExpEncryptBranch
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    hv, ↓reduceIte]
  simp only [opeZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Nat.zero_mod, Nat.add_zero, Nat.one_mul, Nat.mul_one, h1mod, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, F.smul_encode, F.add_encode, F.wordSub_encode, Nat.cast_zero, zero_smul,
    sub_zero, Nat.cast_one, one_smul]
  rw [← PMF.bind_pure_comp]
  congr 1; funext a
  simp only [Function.comp_apply, (F.encode_injective d).eq_iff, smul_eq_zero,
    F.generator_ne_zero d, or_false]
  by_cases ha : (a : ZMod (F.order d)) = 0
  · simp [ha, PMF.bind_const]
  · simp [ha, PMF.bind_const]

private theorem eval_opeExpSenderIdealGame_zeroBranchTest (F : PrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (opeZeroBranchTest F) n =
      (ProbComp.eval (F.sampleExp n d)).bind fun (a : ℕ) =>
        (ProbComp.eval (F.sampleExp n d)).map fun (zU : ℕ) =>
          decide ((a : ZMod (F.order d)) = 0) && decide ((zU : ZMod (F.order d)) = 1) := by
  have hv : OPEExpValid 1 0 1 opeZeroBranchChoice = true := by decide
  unfold opeExpSenderIdealGame opeZeroBranchTest opeExpSimCiphertexts
    opeExpSimCiphertextsWithCoins
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_pure, ProbComp.eval_bind,
    hv, ↓reduceIte]
  simp only [opeZeroBranchChoice, List.length_cons, List.length_nil, Nat.zero_add,
    OracleComp.replicate_zero, OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, F.smul_encode, (F.encode_injective d).eq_iff, smul_eq_zero,
    F.generator_ne_zero d, or_false, PMF.bind_const]
  congr 1; funext a
  rw [← PMF.bind_pure_comp]
  congr 1; funext zU
  have h1 : ((zU : ZMod (F.order d)) • F.generator d = F.generator d) ↔
      (zU : ZMod (F.order d)) = 1 := by
    conv_lhs => rhs; rw [← one_smul (ZMod (F.order d)) (F.generator d)]
    exact (F.smul_generator_injective d).eq_iff
  simp only [Function.comp_apply, h1]

private theorem succProbability_unif_zero_and_one (q : ℕ) [NeZero q] :
    Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map fun a => decide (a = 0)) =
      (q : ℝ≥0)⁻¹ ∧
    Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).map fun zU => decide (a = 0) && decide (zU = 1)) =
      (q : ℝ≥0)⁻¹ ^ 2 := by
  constructor
  · rw [Game.succProbability, ← PMF.bind_pure_comp]
    dsimp only [Function.comp_def]
    rw [PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  · rw [Game.succProbability, ← ENNReal.toNNReal_natCast, ← ENNReal.toNNReal_inv,
      ← ENNReal.toNNReal_pow]
    congr 1
    simp [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, ite_and,
      Finset.sum_ite_eq', sq]

/-- **Fixed-group non-vacuity of `OPEExpSenderPrivacy`:** for every `PrimeOrderGroupFamily F` and
every fixed descriptor `d : F.Desc`, `OPEExpSenderPrivacy` fails on `fun _ => PMF.pure d`, showing
that the `PrimeOrderGroupFamily.DDH` premise of `DDH.opeExpSenderPrivacy` is load-bearing. -/
theorem not_opeExpSenderPrivacy_const (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ¬ OPEExpSenderPrivacy F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  intro hsec
  have hneg := hsec (opeZeroBranchTest F) (isPPT_opeZeroBranchTest F)
  let uReal : Game := (PMF.uniformOfFintype (ZMod (F.order d))).map fun a => decide (a = 0)
  let uIdeal : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun zU => decide (a = 0) && decide (zU = 1)
  have hclose : ∀ n, Game.advantage uReal uIdeal ≤
      Game.advantage
        (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeZeroBranchTest F) n)
        (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeZeroBranchTest F) n) +
      (3 : ℝ≥0) / 2 ^ n := by
    intro n
    have hr : Game.advantage uReal
        (opeExpSenderRealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeZeroBranchTest F) n) ≤ (1 : ℝ≥0) / 2 ^ n := by
      rw [eval_opeExpSenderRealGame_zeroBranchTest]
      have hc := (F.closeTo_uniform_sampleExp n d).map (fun a : ZMod (F.order d) => decide (a = 0))
      rw [PMF.map_comp] at hc
      exact Game.closeTo_iff_advantage_le.mp (by simpa [Function.comp_def] using hc)
    have hi : Game.advantage
        (opeExpSenderIdealGame F (fun _ => PMF.pure d) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (fun _ => 1) (opeZeroBranchTest F) n) uIdeal ≤ (2 : ℝ≥0) / 2 ^ n := by
      rw [eval_opeExpSenderIdealGame_zeroBranchTest]
      have h1 := ((F.closeTo_uniform_sampleExp n d).symm).bind_left fun a =>
        (ProbComp.eval (F.sampleExp n d)).map fun (zU : ℕ) =>
          decide (a = 0) && decide ((zU : ZMod (F.order d)) = 1)
      have h2 := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun a _ =>
        ((F.closeTo_uniform_sampleExp n d).symm).map fun zU =>
          decide (a = 0) && decide (zU = 1)
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def] at h1 h2
      have hsum : (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) =
          (((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
        rw [← ENNReal.coe_add, ← add_div]
        congr 1
        ring
      exact Game.closeTo_iff_advantage_le.mp (hsum ▸ (h1.trans h2))
    have htri := (Game.advantage_triangle uReal _ uIdeal).trans
      (add_le_add hr ((Game.advantage_triangle _ _ uIdeal).trans (add_le_add le_rfl hi)))
    refine htri.trans_eq ?_
    have h12 : (1 : ℝ≥0) / 2 ^ n + (2 : ℝ≥0) / 2 ^ n = (3 : ℝ≥0) / 2 ^ n := by
      rw [← add_div]
      congr 1
      norm_num
    rw [← h12]
    ac_rfl
  have hneg_u : Negligible (fun _ : ℕ => Game.advantage uReal uIdeal) := by
    negligible using hclose
  refine not_negligible_const ?_ hneg_u
  rw [Game.advantage, (succProbability_unif_zero_and_one (F.order d)).1,
    (succProbability_unif_zero_and_one (F.order d)).2, ne_eq, nnDist_eq_zero]
  intro heq
  have hq : (2 : ℝ) ≤ F.order d := by exact_mod_cast (F.prime_order d).two_le
  have hr : ((F.order d : ℝ))⁻¹ = ((F.order d : ℝ))⁻¹ ^ 2 := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
      congrArg NNReal.toReal heq
  have hq_pos : (0 : ℝ) < F.order d := by linarith
  have hsq : ((F.order d : ℝ))⁻¹ * (1 - ((F.order d : ℝ))⁻¹) = 0 := by nlinarith
  rcases mul_eq_zero.mp hsq with h0 | h1
  · exact inv_ne_zero hq_pos.ne' h0
  · have : (F.order d : ℝ) = 1 := inv_eq_one.mp (sub_eq_zero.mp h1).symm
    linarith

end CslibFrontierTests.Crypto.ObliviousPolyEvalSecurity
