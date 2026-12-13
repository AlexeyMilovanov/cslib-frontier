/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.CleveComputational
import CslibFrontier.Crypto.Protocols.MPC.CleveMultiparty
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Checked examples for `CleveLowerBound`

Concrete non-vacuity, regime, tightness, and boundary witnesses for abstract `TwoPartyCoinFlip`
backup tables and the causal `PrefixBackup` bridge for `MPC.Protocol 2 noOracleSpec`:

* A 2-message sequential XOR coin flip sending both sampled bits in the clear (`honestProb = 1 / 2`,
  `disagreeProb = 0`, explicit bias `1 / 4` against the non-trivial lower bound `1 / 10 ∈ (0, 1)`).
* An unbalanced 2-message AND coin flip (`honestProb = 1 / 4`, `disagreeProb = 0`, lower bound
  `1 / 20`, actual bias `1 / 4`).
* A noisy 2-message approximate-agreement XOR protocol (`honestProb = 1 / 2`,
  `disagreeProb = 1 / 4`, `ε = 1 / 4`-consistent, half-bias lower bound `1 / 20 ∈ (0, 1)` vs.
  explicit bias `1 / 8`).
* A tight `0`-message approximate-agreement witness (`honestProb = 3 / 4 = 1 - disagreeProb`,
  `disagreeProb = 1 / 4`, achieving exact equality in `cleve_zero_round_bound` and
  `cleve_exists_half_biasing_abort`).
* Independent fair coins at `r = 0` (`honestProb = 1 / 2`, `disagreeProb = 1 / 2`) achieving zero
  bias against every strategy, witnessing sharpness of `δ < 1 / 2` / `δ < p < 1 - δ`.
* Constant-output protocols (`p = 0` and `p = 1`) showing the `δ < p` and `p < 1 - δ` hypotheses
  of `not_exists_perfectly_fair_twoParty_coinFlip` are essential, plus the `r = 0` boundary.
* The 2-message sequential XOR example realized both directly via `TwoPartyCoinFlip.ofProbComp`
  (checking `honestProb_ofProbComp`, `disagreeProb_ofProbComp`, and `abortProb_ofProbComp` on
  `List Bool` coins) and as a parameterized `MPC.Protocol 2 noOracleSpec` with `PrefixBackup`
  over both `Bool` and infinite-type `List Bool` coins (asserting `agree = 1` without
  `[Finite (Coins i)]`).
* A self-message schedule boundary showing `hneq` is needed to rule out sender fallback changes
  under `PrefixBackup.step_const_of_ne_receiver`.
* Multiparty fail-stop witnesses for `CleveMultiparty`: a 4-party (`n = 2t`, `t = 2`) XOR protocol
  with internal and cross-coalition rounds exercising `mpc_cleve_two_t_bias`, `protocolOutFailStop`,
  `protocolOutQuit_length`, `stepsLocalDefaultOut`, and `mpc_cleve_partition_bias` (exact bias
  `1 / 4` vs. lower bound `1 / 18 ∈ (0, 1)`), plus a 3-party (`m = 3`, `⌈m / 2⌉ = 2`) witness
  exercising `mpc_cleve_half_corrupt_bias` (lower bound `1 / 14 ∈ (0, 1)`).
-/

namespace CslibFrontierTests.Crypto.MPCCleveLowerBound

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Probability.PMF

private noncomputable def seqXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun (c₀, _) => c₀, fun (c₀, _) => c₀, fun (c₀, c₁) => c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ ^^ c₁, fun (c₀, c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem sum_const_mass {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (m : ℝ) (hm : ∀ a b, (μ a * ν b).toReal = m)
    (f : α × β → ℝ) :
    ∑ c : α × β, (μ c.1 * ν c.2).toReal * f c = m * ∑ a : α, ∑ b : β, f (a, b) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [hm a b]

private theorem uniform_bool_prod_toReal (a b : Bool) :
    (uniformOfFintype Bool a * uniformOfFintype Bool b).toReal = 1 / 4 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- A 2-message sequential XOR exchange sending both sampled bits in the clear achieves
`honestProb = 1 / 2`, `disagreeProb = 0`, and explicit fail-stop bias `1 / 4` vs. the non-trivial
lower bound `1 / (4 * 2 + 2) = 1 / 10 ∈ (0, 1)`. -/
example :
    seqXorCoinFlip.honestProb = 1 / 2 ∧
      seqXorCoinFlip.disagreeProb = 0 ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 ∧
      (0 : ℝ) < 1 / (4 * 2 + 2) ∧
      (1 : ℝ) / (4 * 2 + 2) ≤ seqXorCoinFlip.honestBias (.condAbort 1 false) ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) < 1 := by
  have hprob : seqXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [seqXorCoinFlip, Fintype.sum_bool]
    norm_num
  have hdis : seqXorCoinFlip.disagreeProb = 0 :=
    seqXorCoinFlip.disagreeProb_eq_zero_of_agreement fun _ _ _ _ => rfl
  have habort : seqXorCoinFlip.abortProb (.condAbort 1 false) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [seqXorCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_bool]
    norm_num
  have hbias : seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
    norm_num
  refine ⟨hprob, hdis, hbias, by norm_num, ?_, ?_⟩
  · rw [hbias]
    norm_num
  · rw [hbias]
    norm_num

private noncomputable def andCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun _ => false, fun _ => false, fun (c₀, c₁) => c₀ && c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ && c₁, fun (c₀, c₁) => c₀ && c₁]
  out₀_zero_indep := ⟨fun _ => false, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

/-- Unbalanced 2-message AND protocol (`honestProb = 1 / 4`): lower bound is `1 / 20 ∈ (0, 1)`
and initial abort by party `0` induces bias `1 / 4`. -/
example :
    andCoinFlip.honestProb = 1 / 4 ∧
      (1 - |2 * andCoinFlip.honestProb - 1|) / (4 * 2 + 2 : ℝ) = 1 / 20 ∧
      andCoinFlip.honestBias (.abortInitial 0) = 1 / 4 := by
  have hprob : andCoinFlip.honestProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [andCoinFlip, Fintype.sum_bool]
    norm_num
  have habort : andCoinFlip.abortProb (.abortInitial 0) = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [andCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_bool]
    norm_num
  refine ⟨hprob, ?_, ?_⟩
  · rw [hprob]
    norm_num
  · rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
    norm_num

private noncomputable def noisyXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool × Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun ((c₀, _), _) => c₀, fun ((c₀, _), _) => c₀,
    fun ((c₀, e), c₁) => if e && c₀ then !(c₀ ^^ c₁) else c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨fun (c₀, _) => c₀, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem uniform_pair_bool_toReal (a : Bool × Bool) (b : Bool) :
    (uniformOfFintype (Bool × Bool) a * uniformOfFintype Bool b).toReal = 1 / 8 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- Approximate-agreement 2-message noisy XOR witness: `honestProb = 1 / 2`,
`disagreeProb = 1 / 4` (so `1 / 4`-consistent with `Pr[out₀ = out₁] = 3 / 4`), Cleve half-bias
lower bound `(1 / 2 - 1 / 4) / (2 * 2 + 1) = 1 / 20 ∈ (0, 1)`, and explicit bias `1 / 8`. -/
example :
    noisyXorCoinFlip.honestProb = 1 / 2 ∧
      noisyXorCoinFlip.disagreeProb = 1 / 4 ∧
      (1 / 2 - noisyXorCoinFlip.disagreeProb) / (2 * 2 + 1 : ℝ) = 1 / 20 ∧
      |noisyXorCoinFlip.abortProb (.condAbort 1 false) - 1 / 2| = 1 / 8 := by
  have hprob : noisyXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have hdis : noisyXorCoinFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  have habort : noisyXorCoinFlip.abortProb (.condAbort 1 false) = 5 / 8 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (uniformOfFintype Bool) (1 / 8)
      uniform_pair_bool_toReal _).trans ?_
    simp only [noisyXorCoinFlip, TwoPartyCoinFlip.abortOut, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  refine ⟨hprob, hdis, ?_, ?_⟩
  · rw [hdis]
    norm_num
  · rw [habort]
    norm_num

private noncomputable def tightZeroRoundFlip : TwoPartyCoinFlip 0 where
  Coins₀ := Bool × Bool
  Coins₁ := Unit
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := PMF.pure ()
  sender t := t.elim0
  out₀ _ := fun ((a, b), _) => a || b
  out₁ _ _ := true
  out₀_zero_indep := ⟨fun (a, b) => a || b, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => true, fun _ _ => rfl⟩
  out₀_step_const t := t.elim0
  out₁_step_const t := t.elim0

/-- Tightness witness at `r = 0` with approximate agreement (`disagreeProb = 1 / 4`):
`honestProb = 3 / 4 = 1 - disagreeProb` achieves exact equality in `cleve_zero_round_bound`, and
`.abortInitial 1` achieves exact equality `(1 / 2 - 1 / 4) / (2 * 0 + 1) = 1 / 4` in
`cleve_exists_half_biasing_abort`. -/
example :
    tightZeroRoundFlip.honestProb = 3 / 4 ∧
      tightZeroRoundFlip.disagreeProb = 1 / 4 ∧
      tightZeroRoundFlip.honestProb = 1 - tightZeroRoundFlip.disagreeProb ∧
      (1 / 2 - tightZeroRoundFlip.disagreeProb) / (2 * 0 + 1 : ℝ) =
        |tightZeroRoundFlip.abortProb (.abortInitial 1) - 1 / 2| := by
  have hmass (a : Bool × Bool) (b : Unit) :
      (uniformOfFintype (Bool × Bool) a * PMF.pure () b).toReal = 1 / 4 := by
    rw [ENNReal.toReal_mul]
    simp
  have hprob : tightZeroRoundFlip.honestProb = 3 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (PMF.pure ()) (1 / 4)
      hmass _).trans ?_
    simp only [tightZeroRoundFlip, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
  have hdis : tightZeroRoundFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype (Bool × Bool)) (PMF.pure ()) (1 / 4)
      hmass _).trans ?_
    simp only [tightZeroRoundFlip, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
  have habort : tightZeroRoundFlip.abortProb (.abortInitial 1) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    rw [TwoPartyCoinFlip.honestProb_eq] at hprob
    exact hprob
  refine ⟨hprob, hdis, by linarith, ?_⟩
  rw [hdis, habort]
  norm_num

private noncomputable def indepFairCoinFlip (r : ℕ) : TwoPartyCoinFlip r where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender _ := 0
  out₀ _ c := c.1
  out₁ _ c := c.2
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

/-- Sharpness boundary at `disagreeProb = 1 / 2` (`ε = 0`): independent fair coins achieve
`honestProb = 1 / 2`, `disagreeProb = 1 / 2`, and zero bias (both relative to `honestProb` and
relative to `1 / 2`) against every fail-stop strategy, showing `δ < 1 / 2` / `δ < p < 1 - δ`
cannot be weakened to `≤`. -/
example (r : ℕ) :
    (indepFairCoinFlip r).honestProb = 1 / 2 ∧
      (indepFairCoinFlip r).disagreeProb = 1 / 2 ∧
      ∀ strat : AbortStrategy r,
        (indepFairCoinFlip r).honestBias strat = 0 ∧
          |(indepFairCoinFlip r).abortProb strat - 1 / 2| = 0 := by
  have hprob : (indepFairCoinFlip r).honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [indepFairCoinFlip, Fintype.sum_bool]
    norm_num
  have hprob₁ :
      ∑ c : Bool × Bool,
        (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
          (if c.2 then 1 else 0) = 1 / 2 := by
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [Fintype.sum_bool]
    norm_num
  have hdis : (indepFairCoinFlip r).disagreeProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    refine (sum_const_mass (uniformOfFintype Bool) (uniformOfFintype Bool) (1 / 4)
      uniform_bool_prod_toReal _).trans ?_
    simp only [indepFairCoinFlip, Fintype.sum_bool]
    norm_num
  have habort (strat : AbortStrategy r) : (indepFairCoinFlip r).abortProb strat = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    cases strat with
    | abortInitial corrupt =>
      fin_cases corrupt
      · exact hprob₁
      · rw [TwoPartyCoinFlip.honestProb_eq] at hprob
        simp_rw [TwoPartyCoinFlip.jointCoins_apply] at hprob
        exact hprob
    | condAbort t trigger =>
      refine (Finset.sum_congr rfl fun c _ => ?_).trans hprob₁
      dsimp only [TwoPartyCoinFlip.abortOut, indepFairCoinFlip]
      simp only [↓reduceIte, ite_self]
      rfl
  refine ⟨hprob, hdis, fun strat => ?_⟩
  rw [TwoPartyCoinFlip.honestBias_eq, habort strat, hprob]
  norm_num

private noncomputable def constCoinFlip (r : ℕ) (b : Bool) : TwoPartyCoinFlip r where
  Coins₀ := Unit
  Coins₁ := Unit
  coins₀ := PMF.pure ()
  coins₁ := PMF.pure ()
  sender _ := 0
  out₀ _ _ := b
  out₁ _ _ := b
  out₀_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

private theorem constCoinFlip_abortOut (r : ℕ) (b : Bool) (strat : AbortStrategy r)
    (c : Unit × Unit) :
    (constCoinFlip r b).abortOut strat c = b := by
  cases strat with
  | abortInitial corrupt =>
    fin_cases corrupt <;> rfl
  | condAbort t trigger =>
    dsimp only [TwoPartyCoinFlip.abortOut, constCoinFlip]
    split_ifs <;> rfl

/-- Boundary witnesses for `not_exists_perfectly_fair_twoParty_coinFlip`: at `p = 0` and `p = 1`,
constant-output protocols achieve zero bias against every fail-stop strategy (including `r = 0`).
-/
example (r : ℕ) :
    ((constCoinFlip r false).honestProb = 0 ∧
      ∀ strat, (constCoinFlip r false).honestBias strat = 0) ∧
    ((constCoinFlip r true).honestProb = 1 ∧
      ∀ strat, (constCoinFlip r true).honestBias strat = 0) := by
  have hzero (b : Bool) (strat : AbortStrategy r) :
      (constCoinFlip r b).honestBias strat = 0 := by
    rw [TwoPartyCoinFlip.honestBias_eq, TwoPartyCoinFlip.abortProb_eq,
      TwoPartyCoinFlip.honestProb_eq]
    have hsum : ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).abortOut strat c then 1 else 0) =
        ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).out₀ (Fin.last r) c then 1 else 0) :=
      Finset.sum_congr rfl fun c _ => by
        rw [constCoinFlip_abortOut r b strat c]
        rfl
    rw [hsum, sub_self, abs_zero]
  have hf : (constCoinFlip r false).honestProb = 0 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp [constCoinFlip]
  have ht : (constCoinFlip r true).honestProb = 1 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simpa [constCoinFlip] using sum_toReal (constCoinFlip r true).jointCoins
  exact ⟨⟨hf, hzero false⟩, ⟨ht, hzero true⟩⟩

private abbrev seqXorSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 Bool, .message 1 0 Bool]

private noncomputable def seqXorProtocol (Coin : Type) (samp : ProbComp Coin) (bit : Coin → Bool) :
    Protocol 2 noOracleSpec seqXorSchedule (fun _ => Unit) (fun _ => Coin) (fun _ => Bool) where
  sampleCoins _ := samp
  steps :=
    .message (fun (_, c₀) => bit c₀)
      (.message (fun ((_, c₁), _) => bit c₁)
        (.done fun i st =>
          match i with
          | 0 =>
            let (((_, c₀), _), r₁) := st
            bit c₀ ^^ r₁ rfl
          | 1 =>
            let (((_, c₁), r₀), _) := st
            r₀ rfl ^^ bit c₁))

private def seqXorBackup (Coin : Type) (samp : ProbComp Coin) (bit : Coin → Bool) :
    PrefixBackup (seqXorProtocol Coin samp bit) where
  eval i t v :=
    match i, t, v with
    | 0, ⟨0, _⟩, v => bit v.coins
    | 0, ⟨1, _⟩, v => bit v.coins
    | 0, ⟨2, _⟩, v =>
      let (_, r₁, ()) := v.received
      bit v.coins ^^ r₁ rfl
    | 1, ⟨0, _⟩, v => bit v.coins
    | 1, ⟨1, _⟩, v =>
      let (r₀, ()) := v.received
      r₀ rfl ^^ bit v.coins
    | 1, ⟨2, _⟩, v =>
      let (r₀, _, ()) := v.received
      r₀ rfl ^^ bit v.coins
  step_const_of_ne_receiver i t v hne := by
    fin_cases i <;> fin_cases t
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · rfl
  final_eq i v := by
    fin_cases i <;> rfl

/-- Direct external witness for `TwoPartyCoinFlip.ofProbComp` and its three transport lemmas
(`honestProb_ofProbComp`, `disagreeProb_ofProbComp`, `abortProb_ofProbComp`) on infinite-type
`List Bool` coins. -/
example :
    let samp : ProbComp (List Bool) := (fun b => [b]) <$> ProbComp.uniform Bool
    let P := TwoPartyCoinFlip.ofProbComp (r := 2) samp samp ![0, 1]
      ![fun (c₀, _) => c₀.headD false, fun (c₀, _) => c₀.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false]
      ![fun (_, c₁) => c₁.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false,
        fun (c₀, c₁) => c₀.headD false ^^ c₁.headD false]
      ⟨fun c₀ => c₀.headD false, fun _ _ => rfl⟩
      ⟨fun c₁ => c₁.headD false, fun _ _ => rfl⟩
      (fun t hs _ => by
        fin_cases t
        · rfl
        · simp at hs)
      (fun t hs _ => by
        fin_cases t
        · simp at hs
        · rfl)
    P.honestProb = 1 / 2 ∧
      P.disagreeProb = 0 ∧
      P.abortProb (.condAbort 1 false) = 3 / 4 := by
  intro samp P
  have hprod : ((ProbComp.eval samp).bind fun c₀ => (ProbComp.eval samp).map (c₀, ·)) =
      (uniformOfFintype Bool).bind fun b₀ =>
        (uniformOfFintype Bool).map fun b₁ => ([b₀], [b₁]) := by
    simp only [samp, ProbComp.eval_map, ProbComp.eval_uniform, pmf_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [TwoPartyCoinFlip.honestProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = (b₀ ^^ b₁) then (uniformOfFintype Bool b₁).toReal else 0) = 1 / 2
    simp
    norm_num
  · rw [TwoPartyCoinFlip.disagreeProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = decide ((b₀ ^^ b₁) ≠ (b₀ ^^ b₁)) then
        (uniformOfFintype Bool b₁).toReal else 0) = 0
    simp
  · rw [TwoPartyCoinFlip.abortProb_ofProbComp, hprod, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ b₀ : Bool, (uniformOfFintype Bool b₀).toReal *
      ∑ b₁ : Bool, (if true = (if (b₀ ^^ b₁) = false then b₀ else b₀ ^^ b₁) then
        (uniformOfFintype Bool b₁).toReal else 0) = 3 / 4
    simp
    norm_num

/-- Concrete `MPC.Protocol 2 noOracleSpec` witness via a 2-message sequential XOR protocol sending
both sampled bits in the clear: no self-messages, `disagreeProb = 0`, honest output probability
`1 / 2`, and post-abort bias `1 / 4` on the evaluated view law. -/
example :
    let proto := seqXorProtocol Bool (ProbComp.uniform Bool) id
    let backup := seqXorBackup Bool (ProbComp.uniform Bool) id
    ∃ hneq : ∀ t : Fin seqXorSchedule.length,
        roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t),
      (twoPartyCoinFlipOfMpcProtocol proto backup hneq).honestProb = 1 / 2 ∧
        (twoPartyCoinFlipOfMpcProtocol proto backup hneq).disagreeProb = 0 ∧
        |(((proto.evalWith noOracleWorld (fun _ => ())).map
            fun res => backup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal -
          1 / 2| = 1 / 4 := by
  intro proto backup
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  have heval : proto.evalWith noOracleWorld (fun _ => ()) =
      (uniformOfFintype Bool).bind fun c₀ =>
        (uniformOfFintype Bool).map fun c₁ =>
          let coins : (i : Fin 2) → Bool := Fin.cons c₀ (Fin.cons c₁ fun i => i.elim0)
          let r0 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 0 1 Bool).Received i :=
            Round.deliverMessage c₀
          let r1 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 1 0 Bool).Received i :=
            Round.deliverMessage c₁
          let views : (i : Fin 2) → PartyView (fun _ => Unit) (fun _ => Bool) seqXorSchedule i :=
            fun i => ⟨(), coins i, (r0 i, r1 i, ())⟩
          (views, fun i => proto.outputOfView i (views i)) := by
    rw [Protocol.evalWith_eq]
    simp only [proto, seqXorProtocol, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done, pmf_norm]
    rfl
  let P := twoPartyCoinFlipOfMpcProtocol proto backup hneq
  have hprob : P.honestProb = 1 / 2 := by
    rw [honestProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (c₀ ^^ c₁) then (uniformOfFintype Bool c₁).toReal else 0) = 1 / 2
    simp
    norm_num
  have hdis : P.disagreeProb = 0 := by
    rw [disagreeProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = decide (c₀ ^^ c₁ ≠ c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 0
    simp
  have habort : (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => backup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal = 3 / 4 := by
    rw [heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (if (c₀ ^^ c₁) = false then c₀ else c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 3 / 4
    simp
    norm_num
  refine ⟨hneq, hprob, hdis, ?_⟩
  rw [habort]
  norm_num

/-- Infinite coin-type (`List Bool`) witness exercising `mpc_cleve_exists_half_biasing_abort`
without `[Finite (Coins i)]`: verifies exact agreement `agree = 1` and non-trivial lower bound
`(1 - 1 / 2) / (2 * 2 + 1) = 1 / 10 ∈ (0, 1)`. -/
example :
    let samp : ProbComp (List Bool) := (fun b => [b]) <$> ProbComp.uniform Bool
    let proto := seqXorProtocol (List Bool) samp (fun l => l.headD false)
    let backup := seqXorBackup (List Bool) samp (fun l => l.headD false)
    let eval := proto.evalWith noOracleWorld (fun _ => ())
    ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal = 1 ∧
      ∃ strat : AbortStrategy seqXorSchedule.length,
        (1 / 10 : ℝ) ≤
          |((eval.map fun res => backup.abortOutOfViews strat res.1) true).toReal - 1 / 2| := by
  intro samp proto backup eval
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  have hagree : ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal = 1 := by
    dsimp only [eval]
    rw [Protocol.evalWith_eq]
    simp only [proto, seqXorProtocol, samp, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_map, ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done,
      Protocol.outputOfView, Steps.outputAt, Round.deliverMessage, pmf_norm]
    simp [PMF.bind_const]
  refine ⟨hagree, ?_⟩
  rcases mpc_cleve_exists_half_biasing_abort proto backup hneq with ⟨strat, hbound⟩
  refine ⟨strat, ?_⟩
  have hnum : (((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal - 1 / 2) /
      (2 * seqXorSchedule.length + 1 : ℝ) = 1 / 10 := by
    rw [hagree]
    norm_num [seqXorSchedule]
  simpa only [eval, hnum] using hbound

private abbrev selfMsgSchedule : Schedule 2 noOracleSpec :=
  [.message 0 0 Bool]

private noncomputable def selfMsgProtocol :
    Protocol 2 noOracleSpec selfMsgSchedule (fun _ => Unit) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .message (fun _ => false) (.done fun _ _ => true)

/-- Boundary witness for the self-message guard `hneq`: on `[.message 0 0 Bool]`,
`roundSender = roundReceiver = 0`, so `PrefixBackup.step_const_of_ne_receiver` does not prevent
party `0`'s fallback bit from jumping from `false` to `true` across its own send round. -/
example :
    ∃ backup : PrefixBackup selfMsgProtocol,
      roundSender (selfMsgSchedule.get 0) = roundReceiver (selfMsgSchedule.get 0) ∧
        backup.eval 0 0 ⟨(), (), ()⟩ = false ∧
        backup.eval 0 1 ⟨(), (), (fun _ => false, ())⟩ = true := by
  refine ⟨{
    eval := fun i t _ =>
      match i, t with
      | 0, ⟨0, _⟩ => false
      | _, _ => true
    step_const_of_ne_receiver := fun i t _ hne => by
      fin_cases i <;> fin_cases t
      · exact (hne rfl).elim
      · rfl
    final_eq := fun i _ => by
      fin_cases i <;> rfl
  }, rfl, rfl, rfl⟩

/-! ### Multiparty fail-stop witnesses (`CleveMultiparty`) -/

private theorem eval_map_const_of_det {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (f : ((i : Fin m) → Bool) → Bool) (b : Bool)
    (h : ∀ coins, f (protocolOutDet proto (fun _ => ()) coins) = b) :
    (((proto.evalWith noOracleWorld (fun _ => ())).map fun res => f res.2) true).toReal =
      if b then 1 else 0 := by
  rw [Protocol.evalWith_eq]
  simp_rw [stepsEvalWith_noOracle_eq_pure, PMF.pure_map]
  rw [PMF.map_bind]
  simp_rw [PMF.pure_map]
  have hconst : (fun a : (i : Fin m) → Coins i =>
      PMF.pure (f fun i => proto.outputOfView i
        { input := (), coins := a i, received := stepsExecDet proto.steps (fun j => ((), a j)) i }))
      = fun _ => PMF.pure b :=
    funext fun a => congrArg PMF.pure (h a)
  rw [hconst, PMF.bind_const]
  cases b <;> simp

private theorem eval_agree_one {m : ℕ} {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool)) (i j : Fin m)
    (h : ∀ coins, protocolOutDet proto (fun _ => ()) coins i =
      protocolOutDet proto (fun _ => ()) coins j) :
    (((proto.evalWith noOracleWorld (fun _ => ())).map
      fun res => decide (res.2 i = res.2 j)) true).toReal = 1 := by
  simpa using eval_map_const_of_det proto (fun out => decide (out i = out j)) true
    fun coins => decide_eq_true (h coins)

private abbrev seqXor4Schedule : Schedule 4 noOracleSpec :=
  [.message 1 0 Bool, .message 3 2 Bool, .message 0 2 Bool, .message 2 0 Bool]

private noncomputable def seqXor4Protocol :
    Protocol 4 noOracleSpec seqXor4Schedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₁) => c₁)
      (.message (fun ((_, c₃), _) => c₃)
        (.message (fun (((_, c₀), r₁), _) => c₀ ^^ r₁ rfl)
          (.message (fun ((((_, c₂), _), r₃), _) => c₂ ^^ r₃ rfl)
            (.done fun i st =>
              match i with
              | 0 =>
                let (((((_, c₀), r₁), _), _), r₂) := st
                (c₀ ^^ r₁ rfl) ^^ r₂ rfl
              | 2 =>
                let (((((_, c₂), _), r₃), r₀), _) := st
                r₀ rfl ^^ (c₂ ^^ r₃ rfl)
              | 1 =>
                let (((((_, c₁), _), _), _), _) := st
                c₁
              | 3 =>
                let (((((_, c₃), _), _), _), _) := st
                c₃))))

private def seqXor4Quit : QuitMsgs seqXor4Schedule :=
  (false, (false, (false, (false, ()))))

private theorem seqXor4_failStop_eval (c₀ c₁ c₂ c₃ : Bool) :
    protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 (by decide) 2 (by decide)
        (.condAbort ⟨3, by decide⟩ false)
        (Fin.cons c₀ (Fin.cons c₁ (Fin.cons c₂ (Fin.cons c₃ fun i => i.elim0)))) =
      if ((c₀ ^^ c₁) ^^ (c₂ ^^ c₃)) = false then c₀ ^^ c₁ else (c₀ ^^ c₁) ^^ (c₂ ^^ c₃) := by
  cases c₀ <;> cases c₁ <;> cases c₂ <;> cases c₃ <;> rfl

/-- Concrete `n = 2t` (`t = 2`, 4-party) multiparty witness with internal (`1 → 0`, `3 → 2`) and
cross-coalition (`0 → 2`, `2 → 0`) rounds: checks `protocolOutQuit_length`, causal
`stepsLocalDefaultOut`, `mpc_cleve_two_t_bias` (exact coalition size `2`, lower bound `1 / 18`),
and `mpc_cleve_partition_bias` at `p = 1 / 4` (lower bound `1 / 36`). -/
example :
    let hrep₀ : halfSide 4 0 = 0 := by decide
    let hrep₁ : halfSide 4 2 = 1 := by decide
    let prob (s : AbortStrategy seqXor4Schedule.length) : ℝ :=
      (((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
        protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ s coins)
        true).toReal
    (∀ coins, protocolOutQuit seqXor4Protocol seqXor4Quit (fun i => halfSide 4 i == 1) 4 coins 0 =
        protocolOutDet seqXor4Protocol (fun _ => ()) coins 0) ∧
      (∀ c₀ c₁, stepsLocalDefaultOut seqXor4Quit (fun i => halfSide 4 i == 0)
        seqXor4Protocol.steps (fun j _ => ((), if j = 0 then c₀ else c₁)) 0 (by decide) =
          c₀ ^^ c₁) ∧
      (∃ s, (s.corruptCoalition (halfSide 4)).card = 2 ∧
        s.honestRep (halfSide 4) 0 2 ∉ s.corruptCoalition (halfSide 4) ∧
        (1 / 18 : ℝ) ≤ |prob s - 1 / 2|) ∧
      (∃ s, (1 / 36 : ℝ) ≤ |prob s - 1 / 4|) := by
  intro hrep₀ hrep₁ prob
  refine ⟨fun coins => protocolOutQuit_length seqXor4Protocol seqXor4Quit _ coins 0,
    fun c₀ c₁ => by cases c₀ <;> cases c₁ <;> rfl, ?_, ?_⟩
  · rcases mpc_cleve_two_t_bias (t := 2) (by omega) seqXor4Protocol seqXor4Quit with
      ⟨s, hcard, hmem, hbound⟩
    refine ⟨s, hcard, hmem, le_trans ?_ hbound⟩
    rw [eval_agree_one seqXor4Protocol]
    · norm_num [seqXor4Schedule]
    · intro _
      rfl
  · rcases mpc_cleve_partition_bias seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁
      (1 / 4) with ⟨s, hbound⟩
    refine ⟨s, le_trans ?_ hbound⟩
    have hdis : (((seqXor4Protocol.evalWith noOracleWorld (fun _ => ())).map
        fun res => decide (res.2 0 ≠ res.2 2)) true).toReal = 0 := by
      simpa using eval_map_const_of_det seqXor4Protocol (fun out => decide (out 0 ≠ out 2)) false
        fun _ => decide_eq_false (not_not.mpr rfl)
    rw [hdis]
    norm_num [seqXor4Schedule]

/-- Explicit 4-party interactive fail-stop strategy `.condAbort ⟨3, _⟩ false` corrupts `{2, 3}`,
leaves honest representative `0` outside the coalition, and achieves exact bias `1 / 4`. -/
example :
    let hrep₀ : halfSide 4 0 = 0 := by decide
    let hrep₁ : halfSide 4 2 = 1 := by decide
    let strat : AbortStrategy seqXor4Schedule.length := .condAbort ⟨3, by decide⟩ false
    (strat.corruptCoalition (halfSide 4)).card = 2 ∧
      strat.honestRep (halfSide 4) 0 2 ∉ strat.corruptCoalition (halfSide 4) ∧
      |(((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
        protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ strat coins)
        true).toReal - 1 / 2| = 1 / 4 := by
  intro hrep₀ hrep₁ strat
  refine ⟨by decide, strat.honestRep_notMem_corruptCoalition (halfSide 4) hrep₀ hrep₁, ?_⟩
  have hpi : ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins) =
      (uniformOfFintype Bool).bind fun c₀ =>
        (uniformOfFintype Bool).bind fun c₁ =>
          (uniformOfFintype Bool).bind fun c₂ =>
            (uniformOfFintype Bool).bind fun c₃ =>
              PMF.pure
                (Fin.cons c₀ (Fin.cons c₁ (Fin.cons c₂ (Fin.cons c₃ fun i => i.elim0)))) := by
    simp only [seqXor4Protocol, OracleComp.pi_succ, OracleComp.pi_zero, ProbComp.eval_uniform,
      pmf_norm]
  have habort : (((ProbComp.eval (OracleComp.pi seqXor4Protocol.sampleCoins)).map fun coins =>
      protocolOutFailStop seqXor4Protocol seqXor4Quit (halfSide 4) 0 hrep₀ 2 hrep₁ strat coins)
      true).toReal = 3 / 4 := by
    dsimp only [strat]
    rw [hpi, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_bind, bind_apply_toReal, PMF.pure_map, seqXor4_failStop_eval]
    simp
    norm_num
  rw [habort]
  norm_num

private abbrev seqXor3Schedule : Schedule 3 noOracleSpec :=
  [.message 1 0 Bool, .message 0 2 Bool, .message 2 0 Bool]

private noncomputable def seqXor3Protocol :
    Protocol 3 noOracleSpec seqXor3Schedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₁) => c₁)
      (.message (fun ((_, c₀), r₁) => c₀ ^^ r₁ rfl)
        (.message (fun (((_, c₂), _), _) => c₂)
          (.done fun i st =>
            match i with
            | 0 =>
              let ((((_, c₀), r₁), _), r₂) := st
              (c₀ ^^ r₁ rfl) ^^ r₂ rfl
            | 2 =>
              let ((((_, c₂), _), r₀), _) := st
              r₀ rfl ^^ c₂
            | 1 =>
              let ((((_, c₁), _), _), _) := st
              c₁)))

private def seqXor3Quit : QuitMsgs seqXor3Schedule :=
  (false, (false, (false, ())))

/-- Odd-`m` (`m = 3`, `⌈3 / 2⌉ = 2`) multiparty witness exercising `mpc_cleve_half_corrupt_bias`:
coalition size `≤ 2`, honest representative outside the coalition, and non-trivial lower bound
`(1 - 1 / 2) / (2 * 3 + 1) = 1 / 14 ∈ (0, 1)`. -/
example :
    let hrep₀ : halfSide 3 0 = 0 := by decide
    let hrep₁ : halfSide 3 2 = 1 := by decide
    ∃ s : AbortStrategy seqXor3Schedule.length,
      (s.corruptCoalition (halfSide 3)).card ≤ 2 ∧
        s.honestRep (halfSide 3) 0 2 ∉ s.corruptCoalition (halfSide 3) ∧
        (1 / 14 : ℝ) ≤
          |(((ProbComp.eval (OracleComp.pi seqXor3Protocol.sampleCoins)).map fun coins =>
            protocolOutFailStop seqXor3Protocol seqXor3Quit (halfSide 3) 0 hrep₀ 2 hrep₁ s
              coins) true).toReal - 1 / 2| := by
  intro hrep₀ hrep₁
  rcases mpc_cleve_half_corrupt_bias (m := 3) (by omega) seqXor3Protocol seqXor3Quit with
    ⟨s, hcard, hmem, hbound⟩
  refine ⟨s, hcard, hmem, le_trans ?_ hbound⟩
  rw [eval_agree_one seqXor3Protocol]
  · norm_num [seqXor3Schedule]
  · intro _
    rfl

/-! ### Computational bit-selection witnesses (`CleveComputational.Basic`) -/

private noncomputable def seqXorParty : InteractiveParty where
  State := Bool × Bool
  encState := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
  init _ := (·, false) <$> ProbComp.uniform Bool
  send _ _ st := (st, [st.1])
  recv _ _ st msg := (st.1, msg.getD 0 false)
  output _ st := st.1 ^^ st.2

private noncomputable def seqXorScheme : BitSelectionScheme where
  rounds _ := 1
  partyA := seqXorParty
  partyB := seqXorParty

private theorem isPPT_seqXorParty : seqXorParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨fun _ => 0, by fun_prop, ?_, ?_⟩⟩
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · dsimp only [seqXorParty]
    realize_ppt
  · intro _ _ st
    exact Nat.le_add_right _ _
  · intro _ _ ⟨a, b⟩
    change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
      (a, false)).length ≤
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (a, b)).length + 0
    simp [Turing.MultiTapeTM.encBool_apply]

private theorem isPPT_seqXorScheme : seqXorScheme.IsPPT := by
  refine ⟨?_, isPPT_seqXorParty, isPPT_seqXorParty⟩
  dsimp only [seqXorScheme]
  realize_ppt

private theorem seqXorScheme_honestRun_agree (n : ℕ) :
    (((ProbComp.eval (seqXorScheme.honestRun n)).map
      fun ab => decide (ab.1 = ab.2)) true).toReal = 1 := by
  simp only [BitSelectionScheme.honestRun, execInteractive, seqXorScheme, seqXorParty,
    execRounds, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def, List.getD_cons_zero]
  have hcomm : ∀ a b : Bool, decide ((a ^^ b) = (b ^^ a)) = true := by decide
  simp_rw [hcomm, PMF.bind_const]
  simp

private theorem isEpsConsistent_seqXorScheme : seqXorScheme.IsEpsConsistent (1 / 2) := by
  intro n
  rw [seqXorScheme_honestRun_agree n]
  norm_num

/-- Concrete 1-round sequential XOR `BitSelectionScheme` witness: proves `IsPPT`,
`IsEpsConsistent (1 / 2)`, `length_encAbortAdvice`, and instantiates both uniform PPT aborting
strategy certificates `isPPT_cleveFaultyA` and `isPPT_cleveFaultyB` across the `module` boundary.
-/
example :
    seqXorScheme.IsPPT ∧ seqXorScheme.IsEpsConsistent (1 / 2) ∧
      (cleveFaultyA seqXorScheme).IsPPT ∧ (cleveFaultyB seqXorScheme).IsPPT ∧
      (encAbortAdvice ⟨true, 1, false⟩).length = 7 :=
  ⟨isPPT_seqXorScheme, isEpsConsistent_seqXorScheme,
    isPPT_cleveFaultyA seqXorScheme isPPT_seqXorScheme,
    isPPT_cleveFaultyB seqXorScheme isPPT_seqXorScheme,
    length_encAbortAdvice ⟨true, 1, false⟩⟩

private noncomputable def indepFairParty : InteractiveParty where
  State := Bool
  encState := Turing.MultiTapeTM.encBool
  init _ := ProbComp.uniform Bool
  send _ _ st := (st, [])
  recv _ _ st _ := st
  output _ st := st

private noncomputable def indepFairScheme : BitSelectionScheme where
  rounds _ := 0
  partyA := indepFairParty
  partyB := indepFairParty

private theorem isPPT_indepFairParty : indepFairParty.IsPPT := by
  refine ⟨?_, ?_, ?_, ?_, ⟨fun _ => 0, by fun_prop, ?_, ?_⟩⟩
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · dsimp only [indepFairParty]
    realize_ppt
  · intro _ _ _
    exact Nat.le_add_right _ _
  · intro _ _ _
    exact Nat.le_add_right _ _

/-- Concrete `0`-round independent fair-coin `BitSelectionScheme` witness: proves `IsPPT` and
`IsSecure` (with identically zero bias against every `FaultyParty`), demonstrating that `IsSecure`
is satisfiable when `ε = 0`. -/
example : indepFairScheme.IsPPT ∧ indepFairScheme.IsSecure := by
  refine ⟨⟨?_, isPPT_indepFairParty, isPPT_indepFairParty⟩, ?_⟩
  · dsimp only [indepFairScheme]
    realize_ppt
  intro F _ B _
  refine ⟨fun _ => 0, Cslib.Crypto.negligible_zero, fun n adv _ => ⟨?_, ?_⟩⟩
  · simp only [BitSelectionScheme.biasAgainstA, execInteractive, indepFairScheme, indepFairParty,
      execRounds, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    simp
  · simp only [BitSelectionScheme.biasAgainstB, execInteractive, indepFairScheme, indepFairParty,
      execRounds, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    simp

/-! ### Computational impossibility witnesses (`CleveComputational`) -/

/-- Checked two-party computational bias lower bound and asymptotic impossibility witness on
`seqXorScheme` (`1` round, `1 / 2`-consistent): instantiates `cleve_twoParty_bias_lower_bound`
(bias `≥ (1 - 1 / 2) / (4 * 1 + 1) = 1 / 10` with advice `adv.target ≤ 1`) and
`cleve_twoParty_impossibility` (`¬ seqXorScheme.IsSecure`) across the `module` boundary. -/
example (n : ℕ) :
    (∃ adv : AbortAdvice, adv.target ≤ 1 ∧
      ((1 / 10 : ℝ) ≤ seqXorScheme.biasAgainstA (cleveFaultyA seqXorScheme) adv n ∨
       (1 / 10 : ℝ) ≤ seqXorScheme.biasAgainstB (cleveFaultyB seqXorScheme) adv n)) ∧
      ¬ seqXorScheme.IsSecure := by
  refine ⟨?_, cleve_twoParty_impossibility seqXorScheme isPPT_seqXorScheme (by norm_num)
    isEpsConsistent_seqXorScheme⟩
  obtain ⟨adv, hle, hbias⟩ := cleve_twoParty_bias_lower_bound seqXorScheme n
  refine ⟨adv, hle, ?_⟩
  rw [seqXorScheme_honestRun_agree n] at hbias
  dsimp only [seqXorScheme] at hbias
  norm_num at hbias
  exact hbias

private noncomputable def multiXor4Party : InteractiveParty where
  State := Bool × Bool
  encState := Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
  init _ := (·, false) <$> ProbComp.uniform Bool
  send _ k st := (if k == 0 then (st.1, st.1) else (st.1, st.2 ^^ st.1), [st.1])
  recv _ k st msg := (st.1, if k == 0 then msg.getD 0 false else st.2 ^^ msg.getD 0 false)
  output _ st := st.2

private noncomputable def multiXor4Scheme : MultiBitSelectionScheme 4 where
  rounds _ := 1
  roundSteps := [(0, fun _ => true), (1, fun _ => true), (2, fun _ => true), (3, fun _ => true)]
  party _ := multiXor4Party

private theorem length_encBoolPair_eq (a b c d : Bool) :
    (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool (a, b)).length
      = (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (c, d)).length := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isPPT_multiXor4Scheme : multiXor4Scheme.IsPPT := by
  have hparty : multiXor4Party.IsPPT := by
    refine ⟨?_, ?_, ?_, ?_, ⟨fun _ => 0, by fun_prop, ?_, ?_⟩⟩
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · dsimp only [multiXor4Party]
      realize_ppt
    · intro n j ⟨a, b⟩
      rcases h : (multiXor4Party.send n j (a, b)).1 with ⟨x, y⟩
      change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (multiXor4Party.send n j (a, b)).1).length ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
          (a, b)).length + 0
      rw [h, length_encBoolPair_eq x y a b]
      exact Nat.le_add_right _ _
    · intro _ _ ⟨a, b⟩
      change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (a, _)).length ≤
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
          (a, b)).length + 0
      rw [length_encBoolPair_eq a _ a b]
      exact Nat.le_add_right _ _
  refine ⟨?_, fun _ => hparty, ⟨fun _ => 1, by fun_prop, ?_, ?_⟩⟩
  · dsimp only [multiXor4Scheme]
    realize_ppt
  · intro _ _ _ _
    simp [multiXor4Scheme, multiXor4Party]
  · intro _ _ _ ⟨a, b⟩ msg
    change (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
      (a, _)).length ≤
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encBool
        (a, b)).length + msg.length + 1
    rw [length_encBoolPair_eq a _ a b]
    omega

/-- Checked 4-party (`n = 2t`, `t = 2`) broadcast XOR `MultiBitSelectionScheme 4` witness: proves
`IsPPT`, `IsEpsConsistent (1 / 2)`, PPT preservation `isPPT_twoPartyOfMulti` under `halfSide 4`,
quantitative partition bias `≥ (1 - 1 / 2) / (4 * 4 + 1) = 1 / 34`, and asymptotic impossibility
`¬ multiXor4Scheme.IsCoalitionSecure 2` via `cleve_multiparty_two_t_impossibility` (which reduces
to `cleve_multiparty_half_impossibility`) across the `module` boundary. -/
example (n : ℕ) :
    let side := halfSide 4
    have h0 : side 0 = 0 := by decide
    have h2 : side 2 = 1 := by decide
    let S2 := twoPartyOfMulti multiXor4Scheme side 0 h0 2 h2
    multiXor4Scheme.IsPPT ∧ multiXor4Scheme.IsEpsConsistent (1 / 2) ∧ S2.IsPPT ∧
      (∃ adv : AbortAdvice, adv.target ≤ 4 ∧
        ((1 / 34 : ℝ) ≤ S2.biasAgainstA (cleveFaultyA S2) adv n ∨
         (1 / 34 : ℝ) ≤ S2.biasAgainstB (cleveFaultyB S2) adv n)) ∧
      ¬ multiXor4Scheme.IsCoalitionSecure 2 := by
  intro side h0 h2 S2
  have hagree_pt (m : ℕ) (st : ∀ k : Fin 4, (multiXor4Scheme.party k).State) (i j : Fin 4) :
      (multiXor4Scheme.party i).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st i) =
        (multiXor4Scheme.party j).output m
          (execMultiRounds multiXor4Scheme m 0
            (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st j) := by
    fin_cases i <;> fin_cases j <;>
      simp [execMultiRounds, execMultiStep, multiXor4Scheme, multiXor4Party]
  have heval (m : ℕ) (i j : Fin 4) :
      (((ProbComp.eval (multiXor4Scheme.honestRun m)).map
        fun out => decide (out i = out j)) true).toReal = 1 := by
    simp only [MultiBitSelectionScheme.honestRun, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    have hconst : ∀ st : ∀ k : Fin 4, (multiXor4Scheme.party k).State,
        decide ((multiXor4Scheme.party i).output m
            (execMultiRounds multiXor4Scheme m 0
              (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st i) =
          (multiXor4Scheme.party j).output m
            (execMultiRounds multiXor4Scheme m 0
              (multiXor4Scheme.rounds m * multiXor4Scheme.roundSteps.length) st j)) = true :=
      fun st => decide_eq_true (hagree_pt m st i j)
    simp_rw [hconst, PMF.bind_const]
    simp
  have hcons : multiXor4Scheme.IsEpsConsistent (1 / 2) := by
    intro m i j
    rw [heval m i j]
    norm_num
  refine ⟨isPPT_multiXor4Scheme, hcons,
    isPPT_twoPartyOfMulti multiXor4Scheme isPPT_multiXor4Scheme side 0 h0 2 h2, ?_,
    cleve_multiparty_two_t_impossibility (t := 2) (by omega) multiXor4Scheme
      isPPT_multiXor4Scheme (by norm_num) hcons⟩
  obtain ⟨adv, hle, hbias⟩ :=
    cleve_multiparty_partition_bias multiXor4Scheme side 0 h0 2 h2 n
  refine ⟨adv, hle, ?_⟩
  rw [heval n 0 2] at hbias
  dsimp only [multiXor4Scheme] at hbias
  norm_num at hbias
  exact hbias

end CslibFrontierTests.Crypto.MPCCleveLowerBound
