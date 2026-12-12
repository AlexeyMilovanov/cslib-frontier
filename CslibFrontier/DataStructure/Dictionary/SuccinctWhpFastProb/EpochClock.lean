/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.WorkPotential
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.ScanMeta

/-!
# Epoch Clock Progression, Rollover Reset, and `trySelfHeal` Entry for `SuccinctWhpFastProb`

Internal transition lemmas tracking `epochClock`, rollover clean-epoch initialization
(`epochTick_clean_or_clock`), and `trySelfHeal` clean entry (`trySelfHeal_clean`)
(not re-exported by `SuccinctWhpFastProb`).
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset

theorem epochTick_clean_or_clock {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys BadIns : Finset (Fin U)} {fs fs' : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hv' : ValidFastState c U V n_max θ fs' dict)
    (htick : epochTick c U n_max θ fs = some fs') :
    CleanWindowFast c U V n_max θ W_keys BadIns fs' dict ∨
    (fs'.epochClock = fs.epochClock + 1 ∧ fs.epochClock + 1 < qEpochWhp n_max) := by
  unfold epochTick at htick
  obtain ⟨_, hclk1, hs5_iff⟩ := epochTickStage_clk_and_stage5 c U n_max θ hc.rebStage_le
  dsimp only [epochTickRollover] at htick
  split_ifs at htick with hroll hs5 <;> cases htick
  · refine Or.inl (CleanWindowFast.of_clean_fast hv' ?_ rfl (fun h => by cases h))
    have hbo := hc.bufOld_valid
    rcases hs5_iff.mp hs5 with h5 | ⟨h4, hle8⟩
    · simp only [epochTickStage, h5, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte] at hbo ⊢
      exact hbo.2.2.2
    · simp only [epochTickStage, epochTickStage4, h4, Nat.reduceEqDiff, Nat.reduceLeDiff,
        ↓reduceIte] at hbo ⊢
      change (Function.update fs.buf fs.oldEp (bufClearSteps 8 (fs.buf fs.oldEp))
        fs.oldEp).itemAlloc = 0
      simpa only [Function.update_self] using
        (hbo.2.1.clearSteps_spec (cTabWhp c) (bCharWhp n_max) 8 hle8).2.2
  · exact Or.inr ⟨congrArg (· + 1) hclk1, by omega⟩

theorem fastDelete_epochClock (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (u : Fin U) :
    (fastDelete c U n_max θ fs u).epochClock = fs.epochClock := by
  dsimp only [fastDelete]
  refine (overmarsStep_meta c U n_max _ θ _).1.trans ?_
  rcases fastFindLoc c U n_max θ fs u with _ | loc_del
  · rfl
  · dsimp only [fastDeleteShrink]
    split <;> rfl

theorem fastInsert_epochClock {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs fs1 : FastState} {u : Fin U} {v : ℕ}
    (hins : fastInsert c U n_max θ fs u v = some fs1) :
    fs1.epochClock = fs.epochClock := by
  unfold fastInsert fastInsertAlloc at hins
  rcases hfl : fastFindLoc c U n_max θ fs u with _ | loc <;> rw [hfl] at hins
  · dsimp only at hins
    iterate 3 (split at hins <;> try cases hins)
    refine (overmarsStep_meta c U n_max _ θ _).1.trans ?_
    dsimp only [fastInsertFresh]
    split <;> rfl
  · cases hins
    exact (overmarsStep_meta c U n_max _ θ _).1

theorem trySelfHeal_clean {c U V n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    {θ : SeedWhp c U n_max} {W_keys BadIns : Finset (Fin U)}
    {csr : CsrState} {dict : State U}
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    (hgood : GoodSeedOnState c U n_max θ dict) :
    ∃ fs', trySelfHeal c U n_max θ csr = .fast fs' ∧
      CleanWindowFast c U V n_max θ W_keys BadIns fs' dict := by
  obtain ⟨hv, hclean⟩ := trySelfHeal_spec hth hcsr hqv
  obtain ⟨fs', hst', hb0, _, hep0, hclk0, hstg5⟩ := hclean hgood
  rw [hst'] at hv
  refine ⟨fs', hst', CleanWindowFast.of_clean_fast hv ?_ hclk0 (by omega)⟩
  rw [hep0, hb0]; rfl

end Cslib.DataStructure.Dictionary.SuccinctWhp
