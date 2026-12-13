/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature.CutAndChoose
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for Information-Checking Signature Games

Non-redundant finite witnesses exercising `Cslib.Crypto.Protocols.MPC.ICSignature`:

1. **`ZMod 7` single-vector witnesses:**
   - Honest `Verify` completeness (`decide`) and exact single-line unit-key forgery dichotomy
     (`eval_icForgeUnitsGame_eq`: `1 / 6` over `(ZMod 7)ˣ` with unique matching key `b = 5`, vs.
     `0` when `mask' = mask`).
2. **`ZMod 17` dishonest-dealer detection:**
   - Dishonest-dealer check where `(3, 5)` vs `(4, 1)` passes at the unique root `d = 15` and is
     caught with real probability `16 / 17`, while honest inputs pass with probability `1`.
3. **`ZMod 7` cut-and-choose verification (`k = 1`):**
   - Dealer data with exactly one consistent check vector out of two fools the intermediary with
     probability `1 / 2` (`eval_cutChooseFooledGame_eq`), consistent data never does, every
     cheating intermediary forges with probability at most `1 / 6` (`eval_cutChooseForgeGame_le`),
     and an explicit forger attains `1 / 6`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICSignature

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. `ZMod 7`: completeness and unit-key unforgeability dichotomy -/

/-- Over `ZMod 7`, honest `(3, 5)` verifies against `(2, 6)`, whereas the forged signature
`(1, 4)` collides with `(3, 5)` at the unique unit key `b = 5` and yields exact unit-key forgery
probability `1 / 6`, while keeping `mask' = 5` yields probability `0`. -/
theorem ic_single_zmod7_witness :
    let sig : Signature (ZMod 7) := ⟨3, 5⟩
    let chk : CheckVec (ZMod 7) := ⟨2, 3 + 5 * 2⟩
    let forgedDiffMask : Signature (ZMod 7) := ⟨1, 4⟩
    let forgedSameMask : Signature (ZMod 7) := ⟨1, 5⟩
    chk.Verify sig ∧
      (⟨5, 3 + 5 * 5⟩ : CheckVec (ZMod 7)).Verify forgedDiffMask ∧
      ¬ chk.Verify forgedDiffMask ∧
      (ProbComp.eval (icForgeUnitsGame (ZMod 7) sig forgedDiffMask)) true = (6 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (icForgeUnitsGame (ZMod 7) sig forgedSameMask)) true = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [eval_icForgeUnitsGame_eq (F := ZMod 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 4⟩) (by decide),
      ZMod.card]
    simp only [show ((4 : ZMod 7) = 5 ↔ False) by decide, ↓reduceIte]
    norm_num
  · simpa only [↓reduceIte] using
      eval_icForgeUnitsGame_eq (F := ZMod 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 5⟩) (by decide)

/-! ### 2. `ZMod 17`: dishonest-dealer detection -/

/-- Over `ZMod 17`, a dishonest dealer giving `sig = (3, 5)` vs `check = (4, 1)` and auxiliary
`((2, 3), 4)` passes `dealerCheckAccept` only at challenge `d = 15`, so `R` catches the dealer with
exact probability `16 / 17`, while honest primary+auxiliary inputs pass with probability `1`. -/
theorem dealer_consistency_zmod17_witness :
    let sig : Signature (ZMod 17) := ⟨3, 5⟩
    let chkCheat : CheckVec (ZMod 17) := ⟨4, 1⟩
    let chkHonest : CheckVec (ZMod 17) := ⟨4, 6⟩
    let aux : Signature (ZMod 17) := ⟨2, 3⟩
    dealerCheckAccept sig aux chkCheat 4 15 = true ∧
      dealerCheckAccept sig aux chkCheat 4 1 = false ∧
      ((ProbComp.eval (dealerCheckGame (ZMod 17) sig aux chkCheat 4)) false).toReal = 16 / 17 ∧
      (ProbComp.eval (dealerCheckGame (ZMod 17) sig aux chkHonest 14)) true = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [probability_dealerCheckGame_caught (F := ZMod 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 1⟩ 4 (by decide),
      ZMod.card]
    norm_num
  · exact eval_dealerCheckGame_honest (F := ZMod 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 6⟩ 14 (by decide)
      (by decide)

/-! ### 3. `ZMod 7`: cut-and-choose verification with `k = 1` -/

/-- Over `ZMod 7` with `k = 1` (two check vectors, one revealed): dealer data `(3, (5, 2))` with
exactly one consistent check vector fools the intermediary with probability `1 / 2`, consistent
check vectors never do, every cheating intermediary makes the receiver accept a wrong value with
probability at most `1 / 6`, and the explicit forger that reveals `{0}` and adds `1` to both value
and masks attains the exact bound `1 / 6`. -/
theorem cutChoose_zmod7_witness :
    let sig : BatchSignature (ZMod 7) (2 * 1) := ⟨3, fun i => if i.val = 0 then 5 else 2⟩
    let half : Fin (2 * 1) → CheckVec (ZMod 7) := fun i => if i.val = 0 then ⟨2, 6⟩ else ⟨1, 0⟩
    let honest : Fin (2 * 1) → CheckVec (ZMod 7) :=
      fun i => if i.val = 0 then ⟨2, 6⟩ else ⟨1, 5⟩
    let advTight : CutChoose.Forger (ZMod 7) 1 :=
      ⟨fun _ => ⟨{0}, by decide⟩, fun sig _ => ⟨sig.val + 1, fun i => sig.masks i + 1⟩⟩
    (ProbComp.eval (cutChooseFooledGame sig half)) true = (2 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (cutChooseFooledGame sig honest)) true = 0 ∧
      (∀ adv : CutChoose.Forger (ZMod 7) 1,
        (ProbComp.eval (cutChooseForgeGame (3 : ZMod 7) adv)) true ≤ (6 : ℝ≥0∞)⁻¹) ∧
      (ProbComp.eval (cutChooseForgeGame (3 : ZMod 7) advTight)) true = (6 : ℝ≥0∞)⁻¹ := by
  intro sig half honest advTight
  refine ⟨?_, ?_, fun adv => ?_, ?_⟩
  · rw [eval_cutChooseFooledGame_eq, ite_eq_left (by decide)]
    norm_num [Nat.choose]
  · rw [eval_cutChooseFooledGame_eq, ite_eq_right (by decide)]
  · simpa [ZMod.card] using eval_cutChooseForgeGame_le (3 : ZMod 7) adv
  · have hcond : ∀ (masks : Fin (2 * 1) → ZMod 7) (b : Fin (2 * 1) → (ZMod 7)ˣ),
        decide (((3 : ZMod 7) + 1 ≠ 3) ∧ CutChoose.RecvAccepts ⟨3 + 1, fun i => masks i + 1⟩
          (fun j => ⟨(b j : ZMod 7), 3 + masks j * (b j : ZMod 7)⟩) {0}) =
          decide ((-1 : (ZMod 7)ˣ) = b 1) := by
      intro masks b
      refine decide_eq_decide.mpr ?_
      simp only [CutChoose.RecvAccepts, CheckVec.Verify, Finset.mem_singleton]
      constructor
      · rintro ⟨-, i, hi, heq⟩
        have hi1 : i = 1 := by
          fin_cases i
          · exact absurd rfl hi
          · rfl
        subst hi1
        ext
        push_cast
        linear_combination -heq
      · intro hb
        refine ⟨by decide, 1, by decide, ?_⟩
        rw [← congrArg Units.val hb]
        push_cast
        ring
    simp only [cutChooseForgeGame, icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, advTight]
    simp only [hcond, PMF.bind_const]
    have hmap : (PMF.uniformOfFintype (Fin (2 * 1) → (ZMod 7)ˣ)).bind
        (fun b => PMF.pure (decide ((-1 : (ZMod 7)ˣ) = b 1))) =
        ((PMF.uniformOfFintype (Fin (2 * 1) → (ZMod 7)ˣ)).map fun b => b 1).bind
          (fun u => PMF.pure (decide ((-1 : (ZMod 7)ˣ) = u))) := by
      rw [PMF.bind_map]
      rfl
    rw [hmap, PMF.uniformOfFintype_pi_map_eval, PMF.uniformOfFintype_bind_decide_eq_apply_true,
      Fintype.card_units, ZMod.card]
    norm_num

end CslibFrontierTests.Crypto.MPCICSignature
