/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
import CslibFrontier.Crypto.Computational.ProgrammablePRF.Concrete
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# Checked tests for programmable PRF definitions

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`, `KeySize` and
`Pseudorandom` as a client: a scheme that meets the efficiency, correctness, privacy and key-size
notions together, so none of them is contradictory, refutations of the named assumptions on
failing instances, so none of them holds trivially, and the boundaries of the experiments.

The one-bit scheme `pointBit` has the one-point domain `{[]}`. Its master key is a uniform one-bit
word and is also its output; programming returns the target value as the programmed key, and
programmed evaluation returns the first bit of the key. It is strict PPT and perfectly correct.
For every δ′-random-to-random family it has functional programming privacy with error `δ′`
(`pointBit_functionalProgPrivate`): the programmed key is `f(U)` for the member `f` the adversary
chooses and a uniform bit `U`, so the privacy adversary is a random-to-random distinguisher that
chooses its member at run time. Hence it has `0`-XOR and `0`-general functional programming
privacy. It is the truth-table scheme of the `Basic` module docstring on a one-point domain, and
both of its keys have one bit. It and its certificates are public for the tests of Figure 7
(`CslibFrontierTests.Crypto.ProgrammablePRFParallel`).

Boundaries: both privacy experiments reject an invalid programming point. The scheme
`failAtFalse`, whose `Prog` fails (returns `⊥`) at the target value `[false]`, is not
programming-correct, although `PEval` returns `[false]` on the empty key. Its real privacy
experiment hands that `⊥` to the adversary, so an adversary that accepts exactly on `⊥` accepts
in the real experiment and rejects in the ideal one.

Refutations of the assumptions that `manual/programs-crypto-and-probability/assumptions.md`
registers for these definitions: `failAtFalse` is not programming-correct
(`not_programmingCorrect_failAtFalse`); with the XOR family it has no functional programming
privacy with error `0`, whatever the simulator (`not_functionalProgPrivateWith_failAtFalse`,
`not_xorFunctionalProgPrivate_failAtFalse`), since the adversary above has advantage one; its
evaluation, the constant `[false]`, is not pseudorandom (`not_pseudorandom_failAtFalse`). The
family whose member returns `[false]` is not `0`-random-to-random on one-bit words
(`not_randomToRandom_constFalseFamily`): the first bit of its output is always `false`.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRF

open Cslib Cslib.Crypto Cslib.Crypto.ProgrammablePRF Probability Turing.MultiTapeTM
open scoped NNReal

/-- One-bit programmable PRF on the one-point domain `{[]}`: the master key is a uniform one-bit
word that evaluation returns; programming returns the target value, whose first bit programmed
evaluation returns. -/
@[expose] public noncomputable def pointBit : ProgrammablePRF (List Bool) (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := BitString.sampleList 1
  eval _ msk _ := msk
  prog _ _ _ v := pure (some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ hmsk _ _ := by
    simp only [BitString.eval_sampleList] at hmsk
    exact BitString.length_of_mem_support_uniformList hmsk
  peval_length _ _ _ _ := rfl

public theorem pointBit_isPPT : pointBit.IsPPT encBits encBits where
  valid := by
    change ComputableInPolyTime (fun input : ℕ × List Bool => input.2.isEmpty) _ _
    fun_prop
  gen := by
    change IsPPTOn encUnary encBits (fun _ => BitString.sampleList 1)
    ppt
  eval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) _ _
    fun_prop
  prog := by
    change IsPPTOn _ _ (fun p : ℕ × List Bool × List Bool × List Bool => pure (some p.2.2.2))
    ppt
  peval := by
    change ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => [p.2.1.headD false]) _ _
    fun_prop

public theorem pointBit_programmingCorrect : pointBit.ProgrammingCorrect := by
  refine ⟨0, negligible_zero, fun n x v hx hv => ?_⟩
  have hx' : x = [] := by simpa [pointBit] using hx
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hv
  subst hx'
  have h : ProbComp.eval (pointBit.correctnessGame n [] [b]) = PMF.pure true := by
    simp only [correctnessGame, pointBit, List.isEmpty_iff, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    simp
  simp [Game.failProbability, h]

/-- A privacy adversary against `pointBit` as a random-to-random distinguisher: it passes the
chosen member on, keeps the point, and at a valid point guesses on the word it receives. -/
private noncomputable def pointBitReduction {Index σ : Type}
    (adversary : ℕ → TwoStage Unit (List Bool × Index) (Option (List Bool)) Bool σ) :
    ℕ → TwoStage Unit Index (List Bool) Bool (σ × List Bool) := fun n =>
  { choose := fun _ => do
      let ((x, i), state) ← (adversary n).choose ()
      pure (i, (state, x))
    guess := fun s y => if s.2.isEmpty then (adversary n).guess s.1 (some y) else pure false }

/-- For every δ′-random-to-random family, `pointBit` has functional programming privacy with error
`δ′`, with the uniform one-bit word as simulator: both privacy experiments are random-to-random
experiments of `pointBitReduction`. -/
private theorem pointBit_functionalProgPrivate {Index : Type} (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (δ' : ℕ → ℝ≥0)
    (hrtr : F.RandomToRandom encIndex pointBit.outLen δ') :
    pointBit.FunctionalProgPrivate encBits encIndex F δ' := by
  refine ⟨fun _ => BitString.sampleList 1, by ppt, fun {σ} encσ adversary hA => ?_⟩
  have hB : TwoStage.IsPPT encUnit encIndex encBits encBool (encProd encσ encBits)
      (pointBitReduction adversary) := by
    refine ⟨?_, ?_⟩
    · ppt [pointBitReduction]
    · ppt [pointBitReduction]
  obtain ⟨ν, hν, h⟩ := hrtr (encProd encσ encBits) (pointBitReduction adversary) hB
  refine ⟨ν, hν, fun n => ?_⟩
  have hreal : ProbComp.eval (pointBit.progPrivRealGame F adversary n) =
      ProbComp.eval (F.randomToRandomRealGame pointBit.outLen (pointBitReduction adversary) n) := by
    simp only [progPrivRealGame, FunctionFamily.randomToRandomRealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  have hideal : ProbComp.eval (pointBit.progPrivIdealGame (fun _ => BitString.sampleList 1)
      adversary n) = ProbComp.eval (FunctionFamily.randomToRandomIdealGame pointBit.outLen
        (pointBitReduction adversary) n) := by
    simp only [progPrivIdealGame, FunctionFamily.randomToRandomIdealGame, pointBitReduction,
      bind_assoc, pure_bind, ProbComp.eval_bind]
    refine congrArg _ (funext fun ⟨⟨x, i⟩, state⟩ => ?_)
    by_cases hx : x.isEmpty = true <;> simp [pointBit, hx]
  rw [hreal, hideal]
  exact h n

/-- `pointBit` has `0`-XOR functional programming privacy, since the XOR family is
`0`-random-to-random. -/
public theorem pointBit_xorPrivate : pointBit.XorFunctionalProgPrivate encBits 0 :=
  pointBit_functionalProgPrivate encBits _ 0 (xorFamily_randomToRandom _)

/-- `pointBit` has `0`-general functional programming privacy. -/
private theorem pointBit_generalPrivate : pointBit.GeneralFunctionalProgPrivate encBits 0 := by
  intro Index encIndex F δ' _ _ hrtr
  simpa only [zero_add] using pointBit_functionalProgPrivate encIndex F δ' hrtr

/-- The XOR family meets every condition that general privacy puts on a family (it is PPT, preserves
length and is `0`-random-to-random), so general privacy implies XOR privacy with the same error when
the output length is computable in polynomial time. -/
example {MasterKey ProgKey : Type} (P : ProgrammablePRF MasterKey ProgKey)
    {encProgKey : ProgKey ↪ List Bool} {δ : ℕ → ℝ≥0}
    (houtLen : ComputableInPolyTime P.outLen encUnary encUnary)
    (h : P.GeneralFunctionalProgPrivate encProgKey δ) :
    P.XorFunctionalProgPrivate encProgKey δ := by
  rw [← add_zero δ]
  exact h encBits _ 0 (xorFamily_isPPT houtLen) (xorFamily_preservesLength _)
    (xorFamily_randomToRandom _)

/-- Both keys of `pointBit` have one bit. -/
private theorem pointBit_keySizeBounded :
    pointBit.KeySizeBounded encBits encBits (fun _ => 1) (fun _ => 1) where
  master n msk hmsk := by
    simp only [pointBit, BitString.eval_sampleList] at hmsk
    simp [encBits_apply, BitString.length_of_mem_support_uniformList hmsk]
  programmed n msk _ x v _ hv sk hsk := by
    simp only [pointBit, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hsk
    subst hsk
    simpa [encBits_apply, pointBit] using hv.le

/-- An adversary that programs the invalid point `[true]` and always accepts. -/
private noncomputable def invalidPointAdversary :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option (List Bool)) Bool Unit := fun _ =>
  ⟨fun _ => pure (([true], []), ()), fun _ _ => pure true⟩

/-- At an invalid programming point both privacy experiments output `false`, although the
adversary's second stage always accepts. -/
example (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp.eval (pointBit.progPrivRealGame (xorFamily pointBit.outLen) invalidPointAdversary n) =
        PMF.pure false ∧
      ProbComp.eval (pointBit.progPrivIdealGame sim invalidPointAdversary n) = PMF.pure false := by
  constructor <;> simp [progPrivRealGame, progPrivIdealGame, invalidPointAdversary, pointBit]

/-- The one-point scheme whose `Prog` fails (returns `⊥`) at the target value `[false]` and
otherwise returns the target, whose first bit `PEval` returns. -/
@[expose] public noncomputable def failAtFalse : ProgrammablePRF Unit (List Bool) where
  valid _ x := x.isEmpty
  outLen _ := 1
  gen _ := pure ()
  eval _ _ _ := [false]
  prog _ _ _ v := pure (if v = [false] then none else some v)
  peval _ sk _ := [sk.headD false]
  eval_length _ _ _ _ _ := rfl
  peval_length _ _ _ _ := rfl

/-- **`ProgrammingCorrect` fails for `failAtFalse`.** A failure of `Prog` is a correctness error:
programming `[]` to `[false]` always fails, so `failAtFalse` is not programming-correct, although
`PEval` returns `[false]` on the empty key. -/
theorem not_programmingCorrect_failAtFalse : ¬ failAtFalse.ProgrammingCorrect := by
  rintro ⟨ν, hν, h⟩
  refine not_negligible_const one_ne_zero (negligible_of_le hν fun n => ?_)
  have hfail :
      Game.failProbability (ProbComp.eval (failAtFalse.correctnessGame n [] [false])) = 1 := by
    simp [Game.failProbability, correctnessGame, failAtFalse]
  have h1 := h n [] [false] rfl rfl
  rw [hfail] at h1
  exact h1

/-- An adversary that programs the valid point `[]` with the identity member `f_[]` of the XOR
family and accepts exactly when it receives `⊥`. -/
private noncomputable def failureAdversary :
    ℕ → TwoStage Unit (List Bool × List Bool) (Option (List Bool)) Bool Unit := fun _ =>
  ⟨fun _ => pure (([], []), ()), fun _ sk => pure sk.isNone⟩

/-- The real privacy experiment hands the adversary `Prog`'s failure `⊥`: on `failAtFalse`,
programming `[]` to `f_[](Eval(msk, [])) = [false]` fails, so `failureAdversary` accepts in the
real experiment and rejects in the ideal one, whatever the simulator. -/
private theorem eval_failureAdversary (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp.eval (failAtFalse.progPrivRealGame (xorFamily failAtFalse.outLen) failureAdversary
        n) = PMF.pure true ∧
      ProbComp.eval (failAtFalse.progPrivIdealGame sim failureAdversary n) = PMF.pure false := by
  refine ⟨by simp [progPrivRealGame, failureAdversary, failAtFalse, xorFamily,
    BitString.listXor], ?_⟩
  simp only [progPrivIdealGame, failureAdversary, failAtFalse, List.isEmpty_nil, ↓reduceIte,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, Option.isNone_some]
  exact PMF.bind_const _ _

private theorem failureAdversary_isPPT :
    TwoStage.IsPPT encUnit (encProd encBits encBits) (encOption encBits) encBool encUnit
      failureAdversary :=
  ⟨by ppt [failureAdversary], by ppt [failureAdversary]⟩

/-- **`FunctionalProgPrivateWith` fails for `failAtFalse`** with the XOR family and error `0`,
whatever the simulator: `failureAdversary` has advantage one at every parameter. -/
theorem not_functionalProgPrivateWith_failAtFalse (sim : ℕ → ProbComp (List Bool)) :
    ¬ failAtFalse.FunctionalProgPrivateWith encBits encBits (xorFamily failAtFalse.outLen) sim
      0 := by
  intro h
  obtain ⟨ν, hν, hle⟩ := h encUnit failureAdversary failureAdversary_isPPT
  refine not_negligible_const one_ne_zero (negligible_of_le hν fun n => ?_)
  have h1 := hle n
  rw [(eval_failureAdversary sim n).1, (eval_failureAdversary sim n).2] at h1
  simpa [Game.succProbability] using h1

/-- **`XorFunctionalProgPrivate` fails for `failAtFalse`** with error `0`. -/
theorem not_xorFunctionalProgPrivate_failAtFalse :
    ¬ failAtFalse.XorFunctionalProgPrivate encBits 0 :=
  fun ⟨sim, _, h⟩ => not_functionalProgPrivateWith_failAtFalse sim h

/-- Sure acceptance against a fair coin is advantage `1 / 2` at every parameter. -/
private theorem not_negligible_advantage_pure_true_uniform :
    ¬ Negligible fun _ : ℕ => Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) := by
  refine not_negligible_const ?_
  rw [Game.advantage_pure_true_left]
  norm_num [Game.failProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-- A uniform one-bit word is a uniform bit. -/
private theorem uniformList_one_eq :
    BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [BitString.uniformList_succ 0, BitString.uniformList_zero]
  simp [PMF.map, Function.comp_def]

/-- The family over a one-point index set whose member returns `[false]` on every word. -/
private def constFalseFamily : FunctionFamily Unit := ⟨fun _ _ _ => pure [false]⟩

/-- A random-to-random distinguisher that accepts when the first bit of its word is `false`. -/
private noncomputable def firstBitFalse : ℕ → TwoStage Unit Unit (List Bool) Bool Unit := fun _ =>
  ⟨fun _ => pure ((), ()), fun _ y => pure !(y.headD true)⟩

/-- **`RandomToRandom` fails for the constant family `constFalseFamily`** on one-bit words with
error `0`: `firstBitFalse` accepts `f(U) = [false]` surely and a uniform one-bit word with
probability `1 / 2`. -/
theorem not_randomToRandom_constFalseFamily :
    ¬ constFalseFamily.RandomToRandom encUnit (fun _ => 1) 0 := by
  intro h
  obtain ⟨ν, hν, hle⟩ := h encUnit firstBitFalse ⟨by ppt [firstBitFalse], by ppt [firstBitFalse]⟩
  refine not_negligible_advantage_pure_true_uniform (negligible_of_le hν fun n => ?_)
  have hreal : ProbComp.eval (constFalseFamily.randomToRandomRealGame (fun _ => 1) firstBitFalse
      n) = PMF.pure true := by
    simp only [FunctionFamily.randomToRandomRealGame, firstBitFalse, List.headD_eq_head?_getD,
      constFalseFamily, bind_pure_comp, map_pure, List.head?_cons, Option.getD_some, Bool.not_false,
      pure_bind, ProbComp.eval_map, BitString.eval_sampleList]
    exact PMF.map_const _ _
  have hideal : ProbComp.eval (FunctionFamily.randomToRandomIdealGame (fun _ => 1) firstBitFalse
      n) = PMF.uniformOfFintype Bool := by
    simp only [FunctionFamily.randomToRandomIdealGame, firstBitFalse, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, uniformList_one_eq]
    simp only [List.headD_eq_head?_getD, PMF.bind_map]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
  have h1 := hle n
  rw [hreal, hideal] at h1
  simpa using h1

/-- An oracle test that queries the point `[]` and accepts when the first bit of the answer is
`false`. -/
private noncomputable def firstBitFalseAtNil : OracleDistinguisher := fun _ _ => do
  let reply ← List.take 1 <$> ProbOracleComp.query ((), [])
  return !(reply.headD true)

private theorem firstBitFalseAtNil_isOraclePPT : IsOraclePPT encBool firstBitFalseAtNil := by
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => !(p.2.headD true))
      (encProd (encProd encUnary encBits) encBits) encBool := by
    polytime
  unfold firstBitFalseAtNil
  exact ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const [])
    (ComputableInPolyTime.const 1)).bind_with hout.isOraclePPTOn).isOraclePPT

/-- **`Pseudorandom` fails for `failAtFalse`**, whose evaluation is the constant `[false]`:
`firstBitFalseAtNil` accepts surely against `Eval` and with probability `1 / 2` against a random
function. -/
theorem not_pseudorandom_failAtFalse : ¬ failAtFalse.Pseudorandom := by
  intro h
  refine not_negligible_advantage_pure_true_uniform ?_
  have hneg := h firstBitFalseAtNil firstBitFalseAtNil_isOraclePPT
  have hreal (n : ℕ) : ProbComp.eval (failAtFalse.prfRealGame firstBitFalseAtNil n) =
      PMF.pure true := by
    simp [ProgrammablePRF.prfRealGame, ProbOracleComp.run, firstBitFalseAtNil, failAtFalse]
  have hideal (n : ℕ) : ProbComp.eval (prfIdealGameOn failAtFalse.valid failAtFalse.outLen
      firstBitFalseAtNil n) = PMF.uniformOfFintype Bool := by
    rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    simp only [cachedRandomFunctionOracle, failAtFalse, List.headD_eq_head?_getD,
      eval_cachedSamplerOracle, cachedDistOracle, List.isEmpty_iff, memoize, PMF.monad_pure_eq_pure,
      BitString.eval_sampleList, uniformList_one_eq, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, firstBitFalseAtNil, bind_pure_comp, Functor.map_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ↓reduceIte, List.lookup_nil,
      PMF.map_bind, PMF.pure_map, Prod.map_apply, List.take_succ_cons, List.take_nil,
      List.head?_cons, Option.getD_some, id_eq]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv Bool.involutive_not.toPerm
  simpa only [hreal, hideal] using hneg

/-! ### Concrete security bounds, regimes, and refutations (`Concrete`) -/

/-- Concrete `parallel` correctness bound and `0`-output boundary apply to `pointBit`. -/
example (outLen : ℕ → ℕ) (n : ℕ) (v : List Bool) (hv : v.length = outLen n) :
    Game.failProbability (ProbComp.eval ((pointBit.parallel outLen).correctnessGame n [] v)) ≤
      0 := by
  have h := failProbability_parallel_correctnessGame_le pointBit outLen hv (n := n) (x := [])
    (ν := 0) fun b => by
      have heval : ProbComp.eval (pointBit.correctnessGame n [] [b]) = PMF.pure true := by
        simp only [correctnessGame, pointBit, List.isEmpty_iff, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_pure]
        simp
      simp [Game.failProbability, heval]
  simpa using h

example (outLen : ℕ → ℕ) {n : ℕ} (h0 : outLen n = 0) (x : List Bool) :
    Game.failProbability (ProbComp.eval ((pointBit.parallel outLen).correctnessGame n x [])) =
      0 :=
  failProbability_parallel_correctnessGame_zero pointBit outLen h0

/-- Concrete `GGM.binBallError` inverse-power regime and vacuity threshold. -/
example (binBits ballBits : ℕ → ℕ) (n : ℕ) (hk : binBits n + 6 ≤ ballBits n) :
    GGM.binBallError binBits ballBits n ≤ ((2 : ℝ≥0) ^ 4)⁻¹ :=
  GGM.binBallError_le_inv_two_pow (k := 3) hk

example (n : ℕ) : (1 : ℝ≥0) ≤ GGM.binBallError (fun _ => 2) (fun _ => 0) n :=
  not_lt.mp fun h => absurd ((GGM.binBallError_lt_one_iff _ _ n).mp h) (by decide)

/-- Concrete `TwoStageControlWithin` privacy break on `failAtFalse`: `progFailAdversary` hits
advantage `1` along a fixed polynomial `TwoStageControlBudget` schedule. -/
example (sim : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 1 →
        ¬ Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval (failAtFalse.progPrivRealGame
            (xorFamily failAtFalse.outLen) adversary n))
          (fun adversary n => ProbComp.eval (failAtFalse.progPrivIdealGame sim adversary n))
          (TwoStageControlWithin encUnit (encProd encBits encBits) (encOption encBits) encBool
            encUnit) ε := by
  have hnone : ∀ msk ∈ (ProbComp.eval (failAtFalse.gen n)).support,
      ∀ v ∈ (ProbComp.eval ((xorFamily failAtFalse.outLen).apply n []
        (failAtFalse.eval n msk []))).support,
        ProbComp.eval (failAtFalse.prog n msk [] v) = PMF.pure none := by
    intro msk _ v hv
    simp only [failAtFalse, xorFamily, BitString.listXor, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hv
    subst hv
    simp [failAtFalse]
  obtain ⟨budget, hpoly, hbreak⟩ := not_functionalProgPrivateWithin_of_prog_none encBits
    failAtFalse sim (ComputableInPolyTime.const []) (ComputableInPolyTime.const [])
  exact ⟨budget, hpoly, fun hε => hbreak n rfl hnone hε⟩

/-- Concrete `TwoStageControlWithin` and `WithinQueries` breaks for `constFalseFamily` and
`failAtFalse` below `2⁻¹`. -/
example (n q : ℕ) (hq : 1 ≤ q) :
    (∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 2⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval (constFalseFamily.randomToRandomRealGame
            (fun _ => 1) adversary n))
          (fun adversary n => ProbComp.eval (FunctionFamily.randomToRandomIdealGame
            (fun _ => 1) adversary n))
          (TwoStageControlWithin encUnit encUnit encBits encBool encUnit) ε) ∧
      ¬ Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval (failAtFalse.prfRealGame adversary n))
          (fun adversary n => ProbComp.eval (prfIdealGameOn failAtFalse.valid failAtFalse.outLen
            adversary n))
          (Game.WithinQueries (Query := Unit × List Bool) (α := Bool) (spec := fun _ => List Bool))
          (fun _ _ => 4⁻¹) := by
  obtain ⟨budget, hpoly, hbreak⟩ := not_randomToRandomWithin_of_constHead
    constFalseFamily (fun _ => 1) (ComputableInPolyTime.const ()) false
  refine ⟨⟨budget, hpoly, fun hε => hbreak n le_rfl (fun _ _ w hw => by
    simp only [constFalseFamily, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    subst hw; rfl) hε⟩, ?_⟩
  exact not_pseudorandomWithin_queries_of_constEval failAtFalse (fun _ => []) false n q hq rfl
    (fun _ _ => rfl) (by norm_num)

/-- Concrete empty-bin refutation of `smallDomainPRF` with `4` bins and `1` ball: both uniform
polynomial `TwoStageControlWithin` below `2⁻¹` and asymptotic `XorFunctionalProgPrivate` with error
`4⁻¹` fail. -/
example (generator : List Bool → List Bool) (sim : ℕ → ProbComp GGM.SmallDomainProgKey) (n : ℕ) :
    (∃ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget ∧
      ∀ {ε : ℕ → TwoStageControlBudget → ℝ≥0}, ε n (budget n) < 2⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun adversary n => ProbComp.eval ((GGM.smallDomainPRF generator (fun _ => 2)
            (fun _ => 0)).progPrivRealGame
            (xorFamily (GGM.smallDomainPRF generator (fun _ => 2) (fun _ => 0)).outLen)
            adversary n))
          (fun adversary n => ProbComp.eval ((GGM.smallDomainPRF generator (fun _ => 2)
            (fun _ => 0)).progPrivIdealGame sim adversary n))
          (TwoStageControlWithin encUnit (encProd encBits encBits)
            (encOption GGM.encSmallDomainProgKey) encBool encUnit) ε) ∧
      ¬ (GGM.smallDomainPRF generator (fun _ => 2) (fun _ => 0)).XorFunctionalProgPrivate
          GGM.encSmallDomainProgKey (fun _ => 4⁻¹) := by
  obtain ⟨budget, hpoly, hbreak⟩ := GGM.not_smallDomainPRF_xorProgPrivateWithWithin_of_tooFewBalls
    generator (ComputableInPolyTime.const 2) sim
  refine ⟨⟨budget, hpoly, fun hε => hbreak n (by decide) hε⟩, ?_⟩
  exact GGM.not_smallDomainPRF_xorProgPrivate_of_tooFewBalls generator
    (ComputableInPolyTime.const 2) (c := 4⁻¹) (by norm_num)
    (Filter.Frequently.of_forall fun _ => ⟨by decide, by norm_num⟩)

/-- Concrete `TwoStageControlWithin` asymptotic recovery bridges preserve
`FunctionFamily.RandomToRandom` and `ProgrammablePRF.XorFunctionalProgPrivate`. -/
example {MasterKey ProgKey Index : Type} (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (encIndex : Index ↪ List Bool)
    (F : FunctionFamily Index) (sim : ℕ → ProbComp ProgKey)
    (hsim : IsPPTOn encUnary encProgKey sim) (outLen : ℕ → ℕ) (δ : ℕ → ℝ≥0)
    (ε1 ε2 : ℕ → TwoStageControlBudget → ℝ≥0)
    (hrtr : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (F.randomToRandomRealGame outLen adversary n))
        (fun adversary n =>
          ProbComp.eval (FunctionFamily.randomToRandomIdealGame outLen adversary n))
        (TwoStageControlWithin encUnit encIndex encBits encBool encσ)
        fun n B => δ n + ε1 n B)
    (hneg1 : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε1 n (budget n))
    (hxor : ∀ {σ : Type} (encσ : σ ↪ List Bool),
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (P.progPrivRealGame (xorFamily P.outLen) adversary n))
        (fun adversary n => ProbComp.eval (P.progPrivIdealGame sim adversary n))
        (TwoStageControlWithin encUnit (encProd encBits encBits) (encOption encProgKey) encBool
          encσ)
        fun n B => δ n + ε2 n B)
    (hneg2 : ∀ budget : ℕ → TwoStageControlBudget, TwoStageControlBudget.IsPolynomial budget →
      Negligible fun n => ε2 n (budget n)) :
    F.RandomToRandom encIndex outLen δ ∧ P.XorFunctionalProgPrivate encProgKey δ :=
  ⟨FunctionFamily.randomToRandom_of_controlWithin encIndex F outLen δ ε1 hrtr hneg1,
    xorFunctionalProgPrivate_of_controlWithin encProgKey P sim hsim δ ε2 hxor hneg2⟩

end CslibFrontierTests.Crypto.ProgrammablePRF
