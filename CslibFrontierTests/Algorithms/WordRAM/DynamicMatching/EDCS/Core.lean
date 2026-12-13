/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance

/-!
# Tests for EDCS Core and Maintenance modules

Tests instantiation of `balancedParams`, extremal graph parameters, and the end-to-end two-sided
EDCS degree invariants established upon draining all work stacks with `maintainCode`.
-/

namespace CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core

open Cslib.Algorithms.Lean.MaxFlow.EDCS
open Cslib.Algorithms.WordRAM.DynamicMatching.EDCS
open Cslib.WordRAM

/-- Test parameter instantiation for balancedParams. -/
example : (balancedParams 100 100 10 10 (by decide)).nL = 100 := by rfl

/-- Test extremal graph evaluation. -/
example : extremalGraph 3 (⟨0, by decide⟩, ⟨0, by decide⟩) = false := by decide

/-- Running `maintainCode` from any valid EDCS maintenance state establishes the two-sided EDCS
edge degree-sum bounds (`≤ P.beta` inside `H`, `≥ P.betaLo` outside `H`) for every alive edge
(using the drained-stack postconditions of `exec_maintainCode`). -/
example {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hm : EDCSMaintInv P base x.mem) :
    ∃ y T, ExecWithin w maintainCode x y T ∧
      (∀ h : Fin P.maxEdges, y.mem (aAlive P base + h.val) = 1 →
        (y.mem (aInH P base + h.val) = 1 →
          y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) +
            y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)) ≤ P.beta) ∧
        (y.mem (aInH P base + h.val) = 0 →
          P.betaLo ≤ y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) +
            y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)))) := by
  obtain ⟨y, T, he, _, _, _, hmf, hsy, hmy, hovL, hovR, hscL, hscR, _⟩ :=
    exec_maintainCode hw hb h0 h1 hhdr hp hs hm
  have hpy := hmf.pool hp
  refine ⟨y, T, he, fun h hal => ?_⟩
  obtain ⟨hu, hv⟩ := hpy.ends_lt h hal
  refine ⟨fun hin => ?_, fun hin => ?_⟩
  · by_contra hgt
    rcases hmy.p1_queued h hal hin (by omega) with hL | hR
    · obtain ⟨i, hi, _⟩ := (hsy.inOvL_iff ⟨_, hu⟩).2.mp hL
      omega
    · obtain ⟨i, hi, _⟩ := (hsy.inOvR_iff ⟨_, hv⟩).2.mp hR
      omega
  · have hscan := hmy.l2_scan h hal hin
    have hL : y.mem (aScanDegL P base + y.mem (aUEnd P base + h.val)) -
        y.mem (aDegHL P base + y.mem (aUEnd P base + h.val)) ≤ P.gamma := by
      by_contra hgt
      obtain ⟨i, hi, _⟩ :=
        (hsy.inScL_iff ⟨_, hu⟩).2.mp (hmy.l1_queuedL ⟨_, hu⟩ (Nat.lt_of_not_ge hgt))
      omega
    have hR : y.mem (aScanDegR P base + y.mem (aVEnd P base + h.val)) -
        y.mem (aDegHR P base + y.mem (aVEnd P base + h.val)) ≤ P.gamma := by
      by_contra hgt
      obtain ⟨i, hi, _⟩ :=
        (hsy.inScR_iff ⟨_, hv⟩).2.mp (hmy.l1_queuedR ⟨_, hv⟩ (Nat.lt_of_not_ge hgt))
      omega
    unfold Params.betaLo
    omega

end CslibFrontierTests.Algorithms.WordRAM.DynamicMatching.EDCS.Core
