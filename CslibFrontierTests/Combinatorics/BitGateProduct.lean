/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PolyTime.BitGateSchedule
import Mathlib.Data.Fin.VecNotation

/-! Checked clients for single-target bit gates, products of bit gates, and V-shaped
decompositions. The looping-color scan distinguishes two paired cycles at width two. -/

assert_not_exists Cslib.Complexity.Graph.RotationCertificate

set_option linter.privateModule false

namespace CslibFrontierTests.Combinatorics.BitGate

open Cslib

/-- Flipping bit `0` of a two-bit word changes only that bit. -/
example : flipBit (0 : Fin 2) ![0, 1] = ![1, 1] := by decide

/-- Flipping a bit is the gate with the constant control `1`. -/
example (i : Fin 2) : IsBitGate i (flipBit i) := ⟨fun _ => 1, fun _ => rfl, rfl⟩

/-- The control must ignore the target bit: the gate on bit `0` controlled by bit `0` is not an
involution. -/
example (w : Fin 2 → ZMod 2) (hw : w = ![1, 0]) :
    bitGate 0 (fun v => v 0) (bitGate 0 (fun v => v 0) w) ≠ w := by
  subst hw
  decide

end CslibFrontierTests.Combinatorics.BitGate

namespace CslibFrontierTests.Combinatorics.BitGateProduct

open Cslib

/-- The V shape of the bits `1, 0` is `1, 0, 1`, and of `2, 1, 0` it is `2, 1, 0, 1, 2`. -/
example : vShape ([1, 0] : List (Fin 2)) = [1, 0, 1] := by decide

example : vShape ([2, 1, 0] : List (Fin 3)) = [2, 1, 0, 1, 2] := by decide

/-- Exchange the two bits of a two-bit word. -/
abbrev swapWords : Equiv.Perm (Fin 2 → ZMod 2) :=
  Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ZMod 2))

/-- The exchange of two bits is a product of three gates, on bits `1`, `0`, `1`. -/
example : ∃ F : (Fin 2 → ZMod 2) → Fin 2 → ZMod 2, IsGateProduct [1, 0, 1] F ∧
    ∀ w, swapWords w = F w := by
  have h : vShape (List.finRange 2).reverse = [1, 0, 1] := by decide
  refine ⟨swapWords, ?_, fun _ => rfl⟩
  rw [← h]
  exact isGateProduct_vShape_finRange swapWords

/-- The exchange is not a single gate on bit `0`: it moves bit `1` too. This is why
`isBitGate_of_forall_ne` needs its hypothesis. -/
example : ¬ IsBitGate 0 (swapWords : (Fin 2 → ZMod 2) → Fin 2 → ZMod 2) := by
  rintro ⟨h, -, hG⟩
  have h1 := congrFun (congrFun hG ![1, 0]) 1
  rw [bitGate_apply_of_ne (by decide)] at h1
  revert h1
  decide

/-- The schedule of `n` turns of the descending bits: for two bits it is `1, 0, 1, 0`, and for
three bits `2, 1, 0, 2, 1, 0, 2, 1, 0`. -/
example : downSchedule 2 = [1, 0, 1, 0] := by decide

example : downSchedule 3 = [2, 1, 0, 2, 1, 0, 2, 1, 0] := by decide

/-- The exchange of two bits is a gate product on the schedule `1, 0, 1, 0`. -/
example : IsGateProduct (downSchedule 2) (swapWords : (Fin 2 → ZMod 2) → Fin 2 → ZMod 2) :=
  isGateProduct_downSchedule swapWords

/-- Bit one flips the more significant bit at width two. Its generated table and a three-cycle
produce the two orbits `{0, 1}` and `{2, 3}`. -/
private example :
    let flip := bitGateFlipTable 4 1
    let table := bitGateLoopingTable [1, 2, 0, 3] flip
    flip = [2, 3, 0, 1] ∧ table = [1, 0, 3, 2] ∧ bitGateLoopingColor table 1 3 = true ∧
      bitGateLoopingColor table 3 1 = false := by decide

/-- The higher-bit split of a three-cycle has different input and output gates. The middle
table swaps the last two indices, preserving the higher bit for all four words. -/
private example :
    let split := bitGateSplitTables [1, 2, 0, 3] 1
    split.before = [2, 3, 0, 1] ∧ split.middle = [0, 1, 3, 2] ∧ split.after = [0, 3, 2, 1] :=
  by decide

/-- The three-cycle uses the middle table directly at the final target. The first
and last tables differ, and following the schedule recovers all four images. -/
private example :
    let rows := bitGateVShapeTables [1, 2, 0, 3] [1, 0]
    rows = [[2, 3, 0, 1], [0, 1, 3, 2], [0, 3, 2, 1]] ∧
      (List.range 4).map (fun j => rows.foldl (fun i table => table.getD i 0) j) =
        [1, 2, 0, 3] := by decide

end CslibFrontierTests.Combinatorics.BitGateProduct
