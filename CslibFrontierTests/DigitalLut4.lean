/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Digital.Circuit
import CslibFrontier.Languages.Digital.DualRail
import CslibFrontier.Languages.Digital.Linear
import CslibFrontier.Languages.Digital.NetlistPrint
import CslibFrontier.Tactic.DecideParse

/-! # Tests for four-input lookup tables in digital netlists

The client is a dual-rail `XOR` as Yosys 0.62 maps it to the logic cells of an iCE40 FPGA
(`synth_ice40`): two `SB_LUT4` cells, one per rail, each reading the four input rails
`I0 = bf`, `I1 = bt`, `I2 = af`, `I3 = at`, with the truth tables `LUT_INIT` exactly as Yosys
writes them (most significant bit first), and a flip-flop per rail. The Verilog was three
`AND`/`OR` compound gates per rail; `abc9` merged each rail into one table.

* **The reading** (`wddlXor_parse`): the text is the netlist `wddlXorParsed`, whose tables are
  `0xEAC0` (`xt = at && bf || af && bt`) and `0xFCA8` (`xf = (at || bf) && (af || bt)`); it is in
  the printable normal form, so its printed text reads back (`wddlXor_print`).
* **The step map** (`wddlXor_step`): on valid dual-rail inputs `(a, !a)` and `(b, !b)` the
  registers take `(a ⊕ b, !(a ⊕ b))`, for every state.
* **The precharge** (`wddlXor_step_zero`): on the all-zero inputs both tables give `0`.
* **Structure**: a lookup table is `general` for the linearity analysis, so the netlist is not
  affine by structure (`wddlXor_not_isAffine`), and its step map is a De Morgan circuit with at
  most `2 * 161 + 2 = 324` gates (`Cslib.Digital.Netlist.exists_circuit_step`).
* **Rejections**: a truth table with fifteen digits or with a digit other than `0` and `1`, and a
  lookup table with three pins.
* **WDDL on lookup tables**: with the rail pairs `(at, af)`, `(bt, bf)`, `(yt, yf)` and
  `(xt, xf)`, the netlist is a WDDL netlist (`(xt, xf)` is a lookup-table pair, both tables are
  positive, `(yt, yf)` is a differential register), so on valid dual-rail data exactly four wires
  rise per cycle. With the true-rail table on both rails the pair is not dual; a table that is `1`
  on the all-zero operands, or one that is not monotone (`0x6AC0`), is not positive; a pair whose
  tables read a wire on no rail is not a lookup-table pair.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DigitalLut4

open Cslib Cslib.Digital Cslib.Digital.Text

/-- A dual-rail `XOR` on two iCE40 lookup tables, as converted from Yosys's JSON. -/
def wddlXorText : String := ".title WDDL XOR on iCE40 LUT4 cells
.input at
.input af
.input bt
.input bf
FFT dff yt xt
FFF dff yf xf
LT lut4 xt bf bt af at 1110101011000000
LF lut4 xf bf bt af at 1111110010101000
.end
"

/-- The netlist that `wddlXorText` describes: signals `0` to `3` are `at`, `af`, `bt`, `bf`,
`4` and `5` are `yt`, `yf`, and `6` and `7` are `xt`, `xf`. -/
abbrev wddlXorParsed : ParsedNetlist where
  netlist := { inputs := 4, next := [6, 7],
               gates := [(.lut4 0xEAC0#16, [3, 2, 1, 0]), (.lut4 0xFCA8#16, [3, 2, 1, 0])] }
  inputNames := ["at".toList, "af".toList, "bt".toList, "bf".toList]
  regInsts := ["FFT".toList, "FFF".toList]
  regNames := ["yt".toList, "yf".toList]
  gateInsts := ["LT".toList, "LF".toList]
  gateNames := ["xt".toList, "xf".toList]

/-- The dual-rail `XOR`. -/
abbrev wddlXor : Netlist := wddlXorParsed.netlist

/-- **The reading of the text.** -/
theorem wddlXor_parse : parse wddlXorText = .ok wddlXorParsed := by
  decide_parse

/-- The netlist is in the printable normal form, so its printed text reads back. -/
theorem wddlXor_print : parse (print wddlXorParsed) = .ok wddlXorParsed :=
  parse_print (by decide +kernel)

/-- **The step map**: on valid dual-rail inputs, the registers take the dual-rail `a ⊕ b`. -/
theorem wddlXor_step (a b : Bool) (x : BitString 2) :
    wddlXor.step ![a, !a, b, !b] x = ![a ^^ b, !(a ^^ b)] := by
  revert a b x
  decide +kernel

/-- **The precharge**: on the all-zero inputs, both rails are `0`. -/
theorem wddlXor_step_zero (x : BitString 2) : wddlXor.step 0 x = 0 := by
  revert x
  decide +kernel

/-- A lookup table is `general` for the linearity analysis. -/
theorem wddlXor_not_isAffine : wddlXor.isAffine = false := by
  decide +kernel

/-- The step map is a De Morgan circuit with at most `2 * 161 + 2 = 324` gates. -/
example : ∃ c : Circuits.Circuit Circuits.Boolean.signature 2 2,
    c.Computes Circuits.Boolean.interpretation (wddlXor.step ![true, false, false, true]) ∧
      c.size ≤ 324 :=
  wddlXor.exists_circuit_step _

/-- A truth table with fifteen digits is rejected. -/
theorem shortInit_rejected :
    parse ".title\n.input a\nFF1 dff q y\nU1 lut4 y a a a q 111111111111111\n.end" =
      .error "malformed LUT_INIT: U1" := by
  decide_parse

/-- A truth table with a digit other than `0` and `1` is rejected. -/
theorem badInit_rejected :
    parse ".title\n.input a\nFF1 dff q y\nU1 lut4 y a a a q 1111111111111112\n.end" =
      .error "malformed LUT_INIT: U1" := by
  decide_parse

/-- A lookup table with three pins is rejected. -/
theorem lutPins_rejected :
    parse ".title\n.input a\nFF1 dff q y\nU1 lut4 y a a q 1111111111111111\n.end" =
      .error "wrong number of pins: U1" := by
  decide_parse

/-! WDDL on lookup tables. -/

/-- The dual-rail `XOR` with its rail pairs. -/
private abbrev wddlXorDR : DualRailNetlist where
  netlist := wddlXor
  pairs := [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩]

/-- **The dual-rail `XOR` on lookup tables is a WDDL netlist.** -/
private theorem wddlXor_isWDDL : wddlXorDR.isWDDL = true := by decide +kernel

/-- With the true-rail table on both rails, the pair is not dual. -/
example : ({ wddlXorDR with netlist := { wddlXor with gates :=
    [(.lut4 0xEAC0#16, [3, 2, 1, 0]), (.lut4 0xEAC0#16, [3, 2, 1, 0])] } } :
    DualRailNetlist).isWDDL = false := by
  decide +kernel

/-- A table that is `1` on the all-zero operands is not positive. -/
example : ({ wddlXorDR with netlist := { wddlXor with gates :=
    [(.lut4 0xEAC1#16, [3, 2, 1, 0]), (.lut4 0xFCA8#16, [3, 2, 1, 0])] } } :
    DualRailNetlist).isWDDL = false := by
  decide +kernel

/-- A table that is `0` on the all-zero operands but not monotone is not positive: `0x6AC0` is `1`
on row `7` (`I0 = I1 = I2 = 1`, `I3 = 0`) and `0` on row `15`, where `I3` rises. -/
example : lutPositive 0x6AC0#16 = false := by decide +kernel

/-- A pair whose tables read a wire on no rail is not a lookup-table pair: without the pair
`(bt, bf)`, the two tables (gates `0` and `1`) fail the lookup-table check itself. -/
example : ({ wddlXorDR with pairs := [⟨0, 1⟩, ⟨4, 5⟩, ⟨6, 7⟩] } :
    DualRailNetlist).isLutPair 0 1 7 = false := by
  decide +kernel

/-- Valid dual-rail inputs: `(a, !a)` and `(b, !b)`. -/
private theorem inputsValid (a b : Bool) : wddlXorDR.InputsValid ![a, !a, b, !b] := by
  intro p hp _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp_all

/-- A valid dual-rail state: `(y, !y)`. -/
private theorem stateValid (y : Bool) : wddlXorDR.StateValid ![y, !y] := by
  simp only [DualRailNetlist.StateValid]
  revert y
  decide +kernel

/-- **Exactly four wires rise per cycle**, one per pair, on every valid data. -/
example (a b y : Bool) :
    (risingWires wddlXorDR.netlist.signalCount wddlXorDR.netlist.precharge
      (wddlXorDR.netlist.signals ![a, !a, b, !b] ![y, !y])).card = 4 :=
  DualRailNetlist.card_risingWires wddlXor_isWDDL (inputsValid a b) (stateValid y)

end CslibFrontierTests.DigitalLut4
