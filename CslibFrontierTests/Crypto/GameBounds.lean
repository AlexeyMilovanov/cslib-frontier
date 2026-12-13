/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Multiplicative
import CslibFrontier.Crypto.Game.MultiplicativeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.NormNum

/-!
# Game-Hopping Bounds, Multiplicative Games, Forking, and Repeated-Inversion Tests

Consolidated tests for game bounds, multiplicative game composition, sharp `(ρ - 1 + ε) / ρ`
multiplicative bounds and Bernoulli tightness
(`CslibFrontier/Crypto/Game/MultiplicativeConcrete.lean`), forking, and repeated-inversion games.
-/

set_option linter.privateModule false

section

section

namespace CslibFrontierTests.GameBounds

open Cslib Cslib.Crypto
open scoped NNReal ENNReal

-- Mutual probability bounds compose through an arbitrary common first-stage sampler.
example {α : Type*} (d : PMF α) (game1 game2 : α → Game) (ε : ℝ≥0)
    (h1 : ∀ a, game1 a true ≤ game2 a true + (ε : ℝ≥0∞))
    (h2 : ∀ a, game2 a true ≤ game1 a true + (ε : ℝ≥0∞)) :
    (Game.advantage (d.bind game1) (d.bind game2) : ℝ) ≤ ε := by
  apply Game.advantage_bind_le
  intro a
  simpa using Game.advantage_le_of_apply_le (B := (ε : ℝ≥0∞)) (by simp) (h1 a) (h2 a)

-- Zero advantage is preserved without requiring a finite first-stage type.
example (d : PMF ℕ) (game : ℕ → Game) :
    (Game.advantage (d.bind game) (d.bind game) : ℝ) ≤ 0 := by
  apply Game.advantage_bind_le
  intro n
  simp

-- The finite-error premise matters: top has real value zero, but these games differ maximally.
example : ¬ ((Game.advantage (PMF.pure true) (PMF.pure false) : ℝ) ≤ (⊤ : ℝ≥0∞).toReal) := by
  simp [Game.succProbability]

open Cslib.Probability in
-- NNReal mixture, pointwise error-averaging, support, and bind-commutativity bounds on `Bool`.
example (game1 game2 err : Bool → Game) {ε : ℝ≥0}
    (h : ∀ a, Game.advantage (game1 a) (game2 a) ≤ ε)
    (herr : ∀ x, game1 x true ≤ game2 x true + err x true ∧
      game2 x true ≤ game1 x true + err x true)
    (f g : Bool → Bool → Game) :
    Game.advantage ((PMF.uniformOfFintype Bool).bind game1)
        ((PMF.uniformOfFintype Bool).bind game2) ≤ ε ∧
      Game.advantage ((PMF.pure true).bind game1) ((PMF.pure true).bind game2) ≤ ε ∧
      Game.advantage ((PMF.uniformOfFintype Bool).bind game1)
        ((PMF.uniformOfFintype Bool).bind game2) ≤
        Game.succProbability ((PMF.uniformOfFintype Bool).bind err) ∧
      Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (PMF.pure true).bind fun b => f a b)
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (PMF.pure true).bind fun b => g a b) =
      Game.advantage
        ((PMF.pure true).bind fun b =>
          (PMF.uniformOfFintype Bool).bind fun a => f a b)
        ((PMF.pure true).bind fun b =>
          (PMF.uniformOfFintype Bool).bind fun a => g a b) :=
  ⟨Game.advantage_bind_le_nnreal _ game1 game2 h,
   Game.advantage_bind_le_of_support _ game1 game2 (fun a _ => h a),
   Game.advantage_bind_le_succProbability_bind _ game1 game2 err herr,
   Game.advantage_bind_comm _ _ f g⟩

-- The two continuations agree on `pure true`'s support but disagree at `false`.
example : Game.advantage
    ((PMF.pure true).bind fun bit => PMF.pure bit)
    ((PMF.pure true).bind fun _ => PMF.pure true) ≤ 0 := by
  apply Game.advantage_bind_le_of_support
  intro bit hbit
  have hbit : bit = true := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hbit
  subst bit
  simp

open Cslib.Probability in
-- Concrete check of `succProbability_uniform_bool_xor`: when `g false = PMF.pure true` and
-- `g true = PMF.pure false`, `guess ^^ bit` is always `true`, so the success probability is `1`.
example :
    (Game.succProbability
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        ((if bit then PMF.pure false else PMF.pure true : Game)).map
          (fun guess => guess ^^ bit)) : ℝ) = 1 := by
  rw [Game.succProbability_uniform_bool_xor]
  simp [Game.succProbability]

open Cslib.Probability in
-- Concrete application of `advantage_le_two_mul_uniform_bool_xor` on `g₀ bit = PMF.pure (!bit)` and
-- `g₁ _ = PMF.pure false` (where the inequality holds with equality `1 ≤ 2 * (1 / 2) + 0`).
example :
    let g₀ : Bool → Game := fun bit => PMF.pure (!bit)
    let g₁ : Bool → Game := fun _ => PMF.pure false
    Game.advantage (g₀ false) (g₀ true) ≤
      2 * Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (fun guess => guess ^^ bit))
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₁ bit).map (fun guess => guess ^^ bit)) +
      Game.advantage (g₁ false) (g₁ true) :=
  Game.advantage_le_two_mul_uniform_bool_xor (fun bit => PMF.pure (!bit)) (fun _ => PMF.pure false)

open Cslib.Probability in
-- Tightness / refutation test: the factor `2` in `advantage_le_two_mul_uniform_bool_xor` cannot be
-- replaced by `1`. For `g₀ bit = PMF.pure (!bit)` and `g₁ _ = PMF.pure false`, the game gap of `g₀`
-- is `1`, the game gap of `g₁` is `0`, and the hidden-bit XOR mixture advantage is `1 / 2`.
example :
    let g₀ : Bool → Game := fun bit => PMF.pure (!bit)
    let g₁ : Bool → Game := fun _ => PMF.pure false
    ¬ (Game.advantage (g₀ false) (g₀ true) ≤
      1 * Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (fun guess => guess ^^ bit))
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₁ bit).map (fun guess => guess ^^ bit)) +
      Game.advantage (g₁ false) (g₁ true)) := by
  dsimp only
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, Game.coe_advantage,
    Game.succProbability_uniform_bool_xor, Game.succProbability]
  norm_num

end CslibFrontierTests.GameBounds

end

section

namespace CslibFrontierTests.Crypto.GameMultiplicative

open Cslib.Crypto
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal NNReal

/-- Even two-sided comparisons with multiplier two allow a constant gap. -/
private theorem multiplicative_two_has_constant_advantage :
    let real : Game := PMF.pure true
    let ideal : Game := uniformOfFintype Bool
    (real.succProbability : ℝ) ≤ 2 * (ideal.succProbability : ℝ) ∧
    (real.failProbability : ℝ) ≤ 2 * (ideal.failProbability : ℝ) ∧
    (Game.advantage real ideal : ℝ) = 1 / 2 := by
  dsimp only
  rw [Game.coe_advantage]
  simp [Game.succProbability, Game.failProbability, uniformOfFintype_apply]
  norm_num [ENNReal.toNNReal_ofNat]

example : (Game.advantage (PMF.pure true) (uniformOfFintype Bool) : ℝ) ≤ 2 - 1 + 0 := by
  obtain ⟨hYes, hNo, _⟩ := multiplicative_two_has_constant_advantage
  exact Game.advantage_le_of_output_comparisons _ _ (by norm_num)
    (by simpa only [add_zero] using hYes) (by simpa only [add_zero] using hNo)

private noncomputable def idealWithProgrammingFailure : PMF (Option Bool) :=
  (uniformOfFintype Bool).map fun b => if b then some true else none

private theorem abortGame_accept :
    idealWithProgrammingFailure.map (· == some true) = uniformOfFintype Bool := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_id (uniformOfFintype Bool) using 2
  funext b
  cases b <;> rfl

private theorem abortGame_reject :
    idealWithProgrammingFailure.map (· == some false) = PMF.pure false := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_const (uniformOfFintype Bool) false using 2
  funext b
  cases b <;> rfl

private theorem abortGame_advantage_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ ρ - 1 + 1 / 2 := by
  apply Game.advantage_le_of_multiplicative_comparisons _ _ hρ
  · rw [abortGame_accept]
    have hap : (Game.succProbability (uniformOfFintype Bool) : ℝ) = 1 / 2 := by
      norm_num [Game.succProbability, uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
    rw [hap]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
    linarith
  · rw [abortGame_reject]
    norm_num [Game.failProbability, Game.succProbability]

-- Rejecting after negation still requires `some false`; the ideal abort never counts as a hit.
example :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) = 1 / 2 := by
  apply le_antisymm (by simpa using abortGame_advantage_le (ρ := 1) le_rfl)
  rw [abortGame_accept, multiplicative_two_has_constant_advantage.2.2]

-- Illustrative FAEST-EM Spend with CRT witness reuse: sHide = 54,069 and Q = 2^64.
-- Only the exponent is taken from the example; the accept/abort games above are finite fixtures.
example :
    let x := (2 : ℝ) ^ 64 * 54069 / (2 : ℝ) ^ 128
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ x + x ^ 2 + 1 / 2 := by
  intro x
  have hx : |x| ≤ 1 := by norm_num [x, abs_of_nonneg]
  have hρ : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (by dsimp [x]; positivity)
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  refine (abortGame_advantage_le hρ).trans ?_
  calc Real.exp x - 1 + 1 / 2 = (Real.exp x - 1 - x) + (x + 1 / 2) := by ring
    _ ≤ x ^ 2 + (x + 1 / 2) := add_le_add_left h _
    _ = x + x ^ 2 + 1 / 2 := by ring

end CslibFrontierTests.Crypto.GameMultiplicative

end

section

namespace CslibFrontierTests.Crypto.Forking

open Cslib Cslib.Probability

/-- Always name the only answer. -/
def always (_ : Unit) (_ : Fin 1 → Bool) : Option (Fin 1) × Unit := (some 0, ())

example : (Forking.accept (PMF.pure ()) always true) = 1 := by
  simp [Forking.accept, always]

/-- The general forking lemma for `always`: `1 - 1 / 2 ≤ frk`. -/
example : (1 : ℝ) / 2 ≤ ((Forking.fork (PMF.pure ()) always).map Option.isSome true).toReal := by
  have h := Forking.sq_div_sub_le_fork one_pos (PMF.pure ()) always
  have hacc : (Forking.accept (PMF.pure ()) always true).toReal = 1 := by
    simp [Forking.accept, always]
  rw [hacc] at h
  simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_pow, div_one] at h
  linarith

/- ### Oracle programs -/

/-- Ask one query and name it. -/
def askOnce (_ : Unit) : OracleComp (fun _ : Unit => Bool) (Option ℕ × Bool) := do
  let a ← OracleComp.query (spec := fun _ : Unit => Bool) ()
  return (some 0, a)

/-- `askOnce` asks one query. -/
theorem askOnce_queries (s : Unit) : (askOnce s).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query ()).bind fun a => OracleComp.IsCostBounded.pure (some 0, a) 0

/-- Forking `askOnce`, which always names its query, succeeds with probability at least
`1 / 4`. -/
example : (1 : ℝ) / 4 ≤ ((Forking.fork (PMF.pure ())
    (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true).toReal := by
  have h := OracleComp.le_add_sqrt_fork (PMF.pure ()) askOnce false askOnce_queries
  have hacc : ((do
      let s ← PMF.pure ()
      let run ← (OracleComp.interpret OracleComp.countingUniform (askOnce s)).run 0
      return (OracleComp.validIndex 1 run.2 run.1.1).isSome : PMF Bool) true).toReal = 1 := by
    rw [Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, Probability.PMF.monad_bind_eq_bind,
      OracleComp.run_interpret_countingUniform_eq false (askOnce ()) (askOnce_queries ()),
      PMF.bind_map]
    simp [Function.comp_def, askOnce, OracleComp.validIndex]
  rw [hacc] at h
  simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_mul] at h
  have hsqrt : (1 : ℝ) / 2 ≤ √(((Forking.fork (PMF.pure ())
      (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true).toReal) := by
    linarith
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := ((Forking.fork (PMF.pure ())
    (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true))), Real.sqrt_nonneg
    (((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1 askOnce)).map
      Option.isSome true).toReal)]

/-- Both runs of a successful fork of `askOnce` ask the same query. -/
example {j : Fin 1} {out out' : (Option ℕ × Bool) × List Unit}
    (hfork : some (j, out, out') ∈
      (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1 askOnce)).support) :
    out.2.take (j + 1) = out'.2.take (j + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htake, -⟩ := OracleComp.mem_support_fork hfork
  exact htake

/-- Name position `0` without asking any query. -/
def nameWithoutAsking (_ : Unit) : OracleComp (fun _ : Unit => Bool) (Option ℕ × Unit) :=
  pure (some 0, ())

/-- A program that names position `0` without asking any query does not validly name it, so its
fork never succeeds. -/
example : (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1
    nameWithoutAsking)).map Option.isSome true = 0 := by
  simp [Forking.fork, Forking.onTapes,
    OracleComp.forkingAlgorithm, OracleComp.validIndex, nameWithoutAsking]

end CslibFrontierTests.Crypto.Forking

end

end

section

namespace CslibFrontierTests.Crypto.ConcreteGameMultiplicative

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open scoped ENNReal NNReal Probability

/-! ### Concrete `(ρ - 1 + ε) / ρ` multiplicative comparisons, scaling, and tightness -/

private theorem one_le_three_halves : (1 : ℝ≥0) ≤ 3 / 2 := NNReal.coe_le_coe.mp (by norm_num)
private theorem one_le_four_thirds : (1 : ℝ≥0) ≤ 4 / 3 := NNReal.coe_le_coe.mp (by norm_num)

private theorem div_three_halves_quarter :
    ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0) = 1 / 2 := by
  apply NNReal.eq
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
  norm_num

private noncomputable def bernGame (p : ℝ≥0) (hp : p ≤ 1) : Game :=
  Probability.PMF.coin ⟨p, p.coe_nonneg, NNReal.coe_le_coe.mpr hp⟩

private theorem succProbability_bernGame (p : ℝ≥0) (hp : p ≤ 1) :
    succProbability (bernGame p hp) = p := by
  rw [bernGame, succProbability, Probability.PMF.coin_apply, ite_eq_left rfl,
    ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]

private theorem failProbability_bernGame (p : ℝ≥0) (hp : p ≤ 1) :
    failProbability (bernGame p hp) = 1 - p := by
  rw [failProbability_eq, succProbability_bernGame]

private noncomputable def quarterAbortIdeal : PMF (Option Bool) :=
  PMF.ofFintype (fun o : Option Bool => match o with
    | some true => ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    | some false => ((1 / 4 : ℝ≥0) : ℝ≥0∞)
    | none => ((1 / 4 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_option, Fintype.sum_bool]
    dsimp
    norm_cast
    exact NNReal.coe_inj.mp (by norm_num))

private theorem quarterAbortIdeal_true :
    (quarterAbortIdeal.map (· == some true)) true = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

private theorem quarterAbortIdeal_false :
    (quarterAbortIdeal.map (· == some false)) true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

private theorem quarterAbortIdeal_none :
    (quarterAbortIdeal.map Option.isNone) true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterAbortIdeal, PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
  simp

example :
    advantage (quarterAbortIdeal.map (· == some true))
        ((quarterAbortIdeal.map (· == some false)).map Bool.not) = 1 / 4 := by
  rw [advantage_abort_map_eq quarterAbortIdeal, succProbability, quarterAbortIdeal_none,
    ENNReal.toNNReal_coe]

example :
    (advantage (PMF.pure true) (quarterAbortIdeal.map (· == some true)) : ℝ) ≤
        (3 / 2 - 1 + 1 / 4) / (3 / 2) ∧
      Probability.CloseTo (PMF.pure true) (quarterAbortIdeal.map (· == some true))
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hYesR : (succProbability (PMF.pure true) : ℝ) ≤
      (3 / 2) * succProbability (quarterAbortIdeal.map (· == some true)) + 1 / 4 := by
    simp only [succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one,
      quarterAbortIdeal_true, ENNReal.toNNReal_coe]
    norm_num
  have hNoR : (failProbability (PMF.pure true) : ℝ) ≤
      (3 / 2) * succProbability (quarterAbortIdeal.map (· == some false)) + 1 / 4 := by
    simp only [failProbability, succProbability, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero, quarterAbortIdeal_false, ENNReal.toNNReal_coe]
    norm_num
  have hYes : succProbability (PMF.pure true) ≤
      (3 / 2 : ℝ≥0) * succProbability (quarterAbortIdeal.map (· == some true)) + 1 / 4 := by
    exact_mod_cast hYesR
  have hNo : failProbability (PMF.pure true) ≤
      (3 / 2 : ℝ≥0) * succProbability (quarterAbortIdeal.map (· == some false)) + 1 / 4 := by
    exact_mod_cast hNoR
  refine ⟨advantage_le_div_of_multiplicative_comparisons (PMF.pure true) quarterAbortIdeal
    (by norm_num) hYesR hNoR, ?_⟩
  rw [← div_three_halves_quarter]
  exact closeTo_div_of_multiplicative_comparisons (PMF.pure true) quarterAbortIdeal
    (ρ := 3 / 2) (ε := 1 / 4) one_le_three_halves hYes hNo

example :
    ∃ real ideal : Game,
      (advantage real ideal : ℝ) ≤ (3 / 2 - 1 + 1 / 4) / (3 / 2) ∧
        advantage real ideal = 1 / 2 ∧
        Probability.CloseTo real ideal ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨real, ideal, hYes, hNo, hadv⟩ := exists_advantage_eq_div_of_output_comparisons
    (3 / 2 : ℝ≥0) (1 / 4 : ℝ≥0) one_le_three_halves (NNReal.coe_le_coe.mp (by norm_num))
  refine ⟨real, ideal, advantage_le_div_of_output_comparisons real ideal (by norm_num)
    (by exact_mod_cast hYes) (by exact_mod_cast hNo), hadv.trans div_three_halves_quarter, ?_⟩
  rw [← div_three_halves_quarter]
  exact closeTo_div_of_output_comparisons real ideal one_le_three_halves hYes hNo

private structure Budget where
  cap : ℕ

private def withinMinCap (n : ℕ) (b : Budget) (adv : ℕ → ℕ) : Prop :=
  adv n ≤ min n b.cap

private noncomputable def capBernGame (p : ℝ≥0) (hp : p ≤ 1) (fallback : Bool)
    (adv : ℕ → ℕ) (n : ℕ) : Game :=
  if adv n ≤ n then bernGame p hp else PMF.pure fallback

private noncomputable def capAbortIdeal (adv : ℕ → ℕ) (n : ℕ) : PMF (Option Bool) :=
  if adv n ≤ n then quarterAbortIdeal else PMF.pure (some false)

private theorem capBern_comparison {p₁ p₂ : ℝ≥0} (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1)
    {ρ ε : ℝ≥0} (hYes0 : p₁ ≤ ρ * p₂ + ε) (hNo0 : 1 - p₁ ≤ ρ * (1 - p₂) + ε)
    {f₁ f₂ : Bool} (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame p₁ hp₁ f₁ adv n).succProbability ≤
        ρ * (capBernGame p₂ hp₂ f₂ adv n).succProbability + ε ∧
      (capBernGame p₁ hp₁ f₁ adv n).failProbability ≤
        ρ * (capBernGame p₂ hp₂ f₂ adv n).failProbability + ε := by
  have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
  simp [capBernGame, hn, succProbability_bernGame, failProbability_bernGame, hYes0, hNo0]

private theorem capBern_hop01 {hp₀ : (21 / 32 : ℝ≥0) ≤ 1} {hp₁ : (19 / 48 : ℝ≥0) ≤ 1}
    (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame (21 / 32) hp₀ true adv n).succProbability ≤
        (3 / 2 : ℝ≥0) * (capBernGame (19 / 48) hp₁ false adv n).succProbability + 1 / 16 ∧
      (capBernGame (21 / 32) hp₀ true adv n).failProbability ≤
        (3 / 2 : ℝ≥0) * (capBernGame (19 / 48) hp₁ false adv n).failProbability + 1 / 16 := by
  have hY : (21 / 32 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (19 / 48) + 1 / 16 :=
    NNReal.coe_le_coe.mp (by norm_num)
  have hN : 1 - (21 / 32 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (1 - 19 / 48) + 1 / 16 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hp₀, NNReal.coe_sub hp₁,
      NNReal.coe_one]
    norm_num
  exact capBern_comparison hp₀ hp₁ hY hN n b adv hw

private theorem capBern_hop12 {hp₁ : (19 / 48 : ℝ≥0) ≤ 1} {hp₂ : (1 / 4 : ℝ≥0) ≤ 1}
    (n : ℕ) (b : Budget) (adv : ℕ → ℕ) (hw : withinMinCap n b adv) :
    (capBernGame (19 / 48) hp₁ false adv n).succProbability ≤
        (4 / 3 : ℝ≥0) * (capBernGame (1 / 4) hp₂ false adv n).succProbability + 1 / 16 ∧
      (capBernGame (19 / 48) hp₁ false adv n).failProbability ≤
        (4 / 3 : ℝ≥0) * (capBernGame (1 / 4) hp₂ false adv n).failProbability + 1 / 16 := by
  have hY : (19 / 48 : ℝ≥0) ≤ (4 / 3 : ℝ≥0) * (1 / 4) + 1 / 16 :=
    NNReal.coe_le_coe.mp (by norm_num)
  have hN : 1 - (19 / 48 : ℝ≥0) ≤ (4 / 3 : ℝ≥0) * (1 - 1 / 4) + 1 / 16 := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hp₁, NNReal.coe_sub hp₂,
      NNReal.coe_one]
    norm_num
  exact capBern_comparison hp₁ hp₂ hY hN n b adv hw

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (19 / 48) hp₁ false)
      withinMinCap (fun _ _ => 3 / 8) := by
  have hdiv : (fun (_ : ℕ) (_ : Budget) => ((3 / 2 : ℝ≥0) - 1 + 1 / 16) / (3 / 2 : ℝ≥0)) =
      fun _ _ => 3 / 8 := by
    funext _ _; apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  rw [← hdiv]
  exact indistinguishableWithin_div_of_output_comparisons _ _ withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 16) (fun _ _ _ _ => one_le_three_halves)
    (fun n b adv hw => (capBern_hop01 n b adv hw).1)
    (fun n b adv hw => (capBern_hop01 n b adv hw).2)

/-- Demonstrates that `hρ` only needs `1 ≤ ρ n b` when `Within n b adv` holds (`1 ≤ b.cap`
excludes `b = ⟨0⟩` where `ρ n ⟨0⟩ = 0 < 1`). -/
example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (19 / 48) hp₁ false)
      (fun n b adv => withinMinCap n b adv ∧ 1 ≤ b.cap)
      (fun _ b =>
        let r : ℝ≥0 := if 1 ≤ b.cap then 3 / 2 else 0
        (r - 1 + 1 / 16) / r) := by
  let ρ : ℕ → Budget → ℝ≥0 := fun _ b => if 1 ≤ b.cap then 3 / 2 else 0
  refine indistinguishableWithin_div_of_output_comparisons
    (capBernGame (21 / 32) _ true) (capBernGame (19 / 48) _ false)
    (fun n b adv => withinMinCap n b adv ∧ 1 ≤ b.cap) ρ (fun _ _ => 1 / 16)
    (fun _ b _ h => by simp [ρ, h.2, one_le_three_halves]) ?_ ?_
  · intro n b adv h
    simpa [ρ, h.2] using (capBern_hop01 n b adv h.1).1
  · intro n b adv h
    simpa [ρ, h.2] using (capBern_hop01 n b adv h.1).2

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₂ : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (1 / 4) hp₂ false)
      withinMinCap (fun _ _ => 37 / 64) := by
  have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  have hcompBound : (fun (_ : ℕ) (_ : Budget) =>
      ((3 / 2 : ℝ≥0) * (4 / 3) - 1 + ((3 / 2) * (1 / 16) + 1 / 16)) /
        ((3 / 2 : ℝ≥0) * (4 / 3))) = fun _ _ => 37 / 64 := by
    funext _ _; apply NNReal.eq
    have h12 : (1 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) * (4 / 3) := NNReal.coe_le_coe.mp (by norm_num)
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub h12, NNReal.coe_mul, NNReal.coe_one]
    norm_num
  rw [← hcompBound]
  exact indistinguishableWithin_div_of_output_comparisons_comp
    _ (capBernGame (19 / 48) hp₁ false) _ withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 16) (fun _ _ => 4 / 3) (fun _ _ => 1 / 16)
    (fun _ _ _ _ => one_le_three_halves) (fun _ _ _ _ => one_le_four_thirds)
    (fun n b adv hw => (capBern_hop01 n b adv hw).1)
    (fun n b adv hw => (capBern_hop01 n b adv hw).2)
    (fun n b adv hw => (capBern_hop12 n b adv hw).1)
    (fun n b adv hw => (capBern_hop12 n b adv hw).2)

example :
    have hp₀ : (21 / 32 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    have hp₂ : (1 / 4 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
    IndistinguishableWithin (capBernGame (21 / 32) hp₀ true) (capBernGame (1 / 4) hp₂ false)
      withinMinCap (fun _ _ => 43 / 64) := by
  have hp₁ : (19 / 48 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  let hyb : ℕ → (ℕ → ℕ) → ℕ → Game
    | 0, adv, n => capBernGame (21 / 32) (NNReal.coe_le_coe.mp (by norm_num)) true adv n
    | 1, adv, n => capBernGame (19 / 48) hp₁ false adv n
    | _, adv, n => capBernGame (1 / 4) (NNReal.coe_le_coe.mp (by norm_num)) false adv n
  have h0 : ((3 / 2 : ℝ≥0) - 1 + 1 / 16) / (3 / 2 : ℝ≥0) = 3 / 8 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves, NNReal.coe_one]
    norm_num
  have h1 : ((4 / 3 : ℝ≥0) - 1 + 1 / 16) / (4 / 3 : ℝ≥0) = 19 / 64 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_four_thirds, NNReal.coe_one]
    norm_num
  have hhybSum : (fun (_ : ℕ) (_ : Budget) => ∑ i ∈ Finset.range 2,
      ((if i = 0 then (3 / 2 : ℝ≥0) else 4 / 3) - 1 + 1 / 16) /
        (if i = 0 then (3 / 2 : ℝ≥0) else 4 / 3)) = fun _ _ => 43 / 64 := by
    funext _ _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [h0, h1]
  rw [← hhybSum]
  exact indistinguishableWithin_hybrid_div_of_output_comparisons hyb (fun _ => 2) withinMinCap
    (fun _ _ i => if i = 0 then 3 / 2 else 4 / 3) (fun _ _ _ => 1 / 16)
    (fun _ _ i _ _ _ => by split_ifs <;> [exact one_le_three_halves; exact one_le_four_thirds])
    (fun n b i hi adv hw => by
      interval_cases i
      · exact (capBern_hop01 n b adv hw).1
      · exact (capBern_hop12 n b adv hw).1)
    (fun n b i hi adv hw => by
      interval_cases i
      · exact (capBern_hop01 n b adv hw).2
      · exact (capBern_hop12 n b adv hw).2)

example :
    IndistinguishableWithin (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => (capAbortIdeal adv n).map (· == some true))
        withinMinCap (fun _ _ => 1 / 2) := by
  have hdiv : (fun (_ : ℕ) (_ : Budget) => ((3 / 2 : ℝ≥0) - 1 + 1 / 4) / (3 / 2 : ℝ≥0)) =
      fun _ _ => 1 / 2 := funext fun _ => funext fun _ => div_three_halves_quarter
  rw [← hdiv]
  refine indistinguishableWithin_div_of_multiplicative_comparisons _ capAbortIdeal withinMinCap
    (fun _ _ => 3 / 2) (fun _ _ => 1 / 4) (fun _ _ _ _ => one_le_three_halves) ?_ ?_
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, capAbortIdeal, hn, ↓reduceIte, succProbability_bernGame]
    exact NNReal.coe_le_coe.mp (by
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, succProbability,
        quarterAbortIdeal_true, ENNReal.toNNReal_coe]
      norm_num)
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, capAbortIdeal, hn, ↓reduceIte, failProbability_bernGame, tsub_self]
    exact zero_le

example :
    let p : ℕ → ℝ≥0 := fun n => 1 - 1 / (2 : ℝ≥0) ^ n
    have hp : ∀ n, p n ≤ 1 := fun _ => tsub_le_self
    Indistinguishable (fun adv n => capBernGame 1 le_rfl true adv n)
      (fun adv n => capBernGame (p n) (hp n) false adv n)
      (fun adv => ∃ B : ℕ, ∀ n, adv n ≤ B) := by
  intro p hp
  let polySched : (ℕ → Budget) → Prop := fun b => ∃ B : ℕ, ∀ n, (b n).cap ≤ B
  have hsched : ∀ adv : ℕ → ℕ, (∃ B : ℕ, ∀ n, adv n ≤ B) →
      ∃ b : ℕ → Budget, polySched b ∧ ∀ᶠ n in Filter.atTop, withinMinCap n (b n) adv := by
    rintro adv ⟨B, hB⟩
    refine ⟨fun _ => ⟨B⟩, ⟨B, fun _ => le_rfl⟩, Filter.eventually_atTop.2 ⟨B, fun n hn => ?_⟩⟩
    exact le_min ((hB n).trans hn) (hB n)
  have hρ : ∀ n (_ : Budget), (1 : ℝ≥0) ≤ 1 + 1 / (2 : ℝ≥0) ^ n := fun _ _ =>
    le_add_of_nonneg_right zero_le
  have hneg : ∀ b : ℕ → Budget, polySched b →
      Negligible fun n =>
        ((1 + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) - 1 + 1 / (2 : ℝ≥0) ^ n) /
          (1 + 1 / (2 : ℝ≥0) ^ n) := by
    intro _ _
    have hle : ∀ n : ℕ,
        (((1 + 1 / (2 : ℝ≥0) ^ n : ℝ≥0) - 1 + 1 / (2 : ℝ≥0) ^ n) /
          (1 + 1 / (2 : ℝ≥0) ^ n)) ≤ 2 / (2 : ℝ≥0) ^ n := fun n => by
      refine (div_le_self zero_le (hρ n ⟨0⟩)).trans (le_of_eq ?_)
      rw [add_tsub_cancel_left]
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
      ring
    exact negligible_of_eventually_le (by simpa using negligible_const_div_two_pow 2)
      (Filter.Eventually.of_forall hle)
  refine indistinguishable_div_of_output_comparisons polySched
    (fun n _ => 1 + 1 / (2 : ℝ≥0) ^ n) (fun n _ => 1 / (2 : ℝ≥0) ^ n)
    (fun n b _ _ => hρ n b) ?_ ?_ hsched hneg
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, hn, ↓reduceIte, succProbability_bernGame]
    have h1 : (1 : ℝ≥0) = (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) +
        (1 / (2 : ℝ≥0) ^ n) ^ 2 := by
      apply NNReal.eq
      have h2le : (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (NNReal.coe_le_coe.mp (by norm_num))) zero_le
      simp only [NNReal.coe_one, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_sub h2le, NNReal.coe_pow, NNReal.coe_ofNat]
      ring
    have hsq : ((1 / (2 : ℝ≥0) ^ n) ^ 2 : ℝ≥0) ≤ 1 / (2 : ℝ≥0) ^ n := by
      have h2le : (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (NNReal.coe_le_coe.mp (by norm_num))) zero_le
      rw [sq]
      exact mul_le_of_le_one_right zero_le h2le
    exact calc (1 : ℝ≥0)
        = (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) + (1 / (2 : ℝ≥0) ^ n) ^ 2 := h1
      _ ≤ (1 + 1 / (2 : ℝ≥0) ^ n) * (1 - 1 / (2 : ℝ≥0) ^ n) + 1 / (2 : ℝ≥0) ^ n :=
          add_le_add le_rfl hsq
  · intro n b adv hw
    have hn : adv n ≤ n := hw.trans (min_le_left n b.cap)
    simp only [capBernGame, hn, ↓reduceIte, failProbability_bernGame, tsub_self]
    exact zero_le

example :
    ¬ IndistinguishableWithin (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false adv n)
        (fun (_ : ℕ) (_ : Budget) (_ : ℕ → ℕ) => True) (fun _ _ => 1 / 2) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure false)
        (fun _ _ => PMF.pure true) withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure true)
        (fun _ _ => PMF.pure false) withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure true)
        (fun _ _ => (PMF.pure (none : Option Bool)).map (· == some true))
        withinMinCap (fun _ _ => 3 / 4) ∧
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => PMF.pure false)
        (fun _ _ => quarterAbortIdeal.map (· == some true))
        withinMinCap (fun _ _ => 1 / 4) := by
  have h1 : (1 / 2 : ℝ≥0) < advantage
      (capBernGame 1 le_rfl true (fun _ => 1) 0)
      (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false (fun _ => 1) 0) := by
    simp only [capBernGame, show ¬ (1 : ℕ) ≤ 0 by decide, ↓reduceIte,
      advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hw0 : withinMinCap 0 ⟨0⟩ (fun _ => 0) := by simp [withinMinCap]
  have hft : (3 / 4 : ℝ≥0) < advantage (PMF.pure false) (PMF.pure true) := by
    rw [advantage_pure_of_ne (by decide : false ≠ true)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have htf : (3 / 4 : ℝ≥0) < advantage (PMF.pure true) (PMF.pure false) := by
    rw [advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hnone : (3 / 4 : ℝ≥0) <
      advantage (PMF.pure true) ((PMF.pure (none : Option Bool)).map (· == some true)) := by
    have hm : (PMF.pure (none : Option Bool)).map (· == some true) = PMF.pure false := by simp
    rw [hm, advantage_pure_of_ne (by decide : true ≠ false)]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  have hq :
      (1 / 4 : ℝ≥0) < advantage (PMF.pure false) (quarterAbortIdeal.map (· == some true)) := by
    rw [advantage_pure_false_left, succProbability, quarterAbortIdeal_true, ENNReal.toNNReal_coe]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  exact ⟨IndistinguishableWithin.not_of_lt 0 (⟨0⟩ : Budget) (fun _ => 1) trivial h1,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hft,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 htf,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hnone,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) hw0 hq⟩

example :
    ¬ Indistinguishable (fun adv n => capBernGame 1 le_rfl true adv n)
        (fun adv n => capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false adv n)
        (fun _ => True) := by
  intro hind
  have hadv : ∀ n, advantage (capBernGame 1 le_rfl true (fun k => k + 1) n)
      (capBernGame (1 / 2 : ℝ≥0) (NNReal.coe_le_coe.mp (by norm_num)) false (fun k => k + 1) n) =
      1 := fun n => by
    have hn : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
    simp only [capBernGame, hn, ↓reduceIte, advantage_pure_of_ne (by decide : true ≠ false)]
  have hneg := hind (fun k => k + 1) trivial
  simp_rw [hadv] at hneg
  exact not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) hneg

example :
    ∃ real ideal : Game,
      ¬ IndistinguishableWithin (fun (_ : ℕ → ℕ) (_ : ℕ) => real) (fun _ _ => ideal)
        withinMinCap (fun _ _ => 7 / 16) := by
  obtain ⟨real, ideal, _, _, hadv⟩ := exists_advantage_eq_div_of_output_comparisons
    (3 / 2 : ℝ≥0) (1 / 4 : ℝ≥0) one_le_three_halves (NNReal.coe_le_coe.mp (by norm_num))
  have hlt : (7 / 16 : ℝ≥0) < advantage real ideal := by
    rw [hadv, div_three_halves_quarter]
    exact NNReal.coe_lt_coe.mp (by norm_num)
  exact ⟨real, ideal,
    IndistinguishableWithin.not_of_lt 0 ⟨0⟩ (fun _ => 0) (by simp [withinMinCap]) hlt⟩

-- Necessity of `1 ≤ ρ` in `advantage_le_div_of_output_comparisons` (`ρ = 1 / 2`, `ε = 1 / 2`)
-- and of `ε ≤ 1` in `exists_advantage_eq_div_of_output_comparisons` (`ρ = 3 / 2`, `ε = 3 / 2`).
example :
    (have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
      let real : Game := bernGame (1 / 2) hhalf
      let ideal : Game := PMF.pure true
      (real.succProbability : ℝ) ≤ (1 / 2) * ideal.succProbability + 1 / 2 ∧
        (real.failProbability : ℝ) ≤ (1 / 2) * ideal.failProbability + 1 / 2 ∧
        ¬ (advantage real ideal : ℝ) ≤ (1 / 2 - 1 + 1 / 2) / (1 / 2)) ∧
      ¬ ∃ real ideal : Game,
        advantage real ideal = ((3 / 2 : ℝ≥0) - 1 + 3 / 2) / (3 / 2 : ℝ≥0) := by
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [succProbability_bernGame]
    simp only [succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_div,
      NNReal.coe_one]
    norm_num
  · rw [failProbability_bernGame, NNReal.coe_sub hhalf]
    simp only [failProbability, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_zero]
    norm_num
  · rw [coe_advantage, succProbability_bernGame]
    simp only [succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_div,
      NNReal.coe_one]
    norm_num
  · rintro ⟨real, ideal, heq⟩
    have hle : (advantage real ideal : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (advantage_le_one real ideal)
    rw [heq] at hle
    simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub one_le_three_halves,
      NNReal.coe_one] at hle
    norm_num at hle

end CslibFrontierTests.Crypto.ConcreteGameMultiplicative

end
