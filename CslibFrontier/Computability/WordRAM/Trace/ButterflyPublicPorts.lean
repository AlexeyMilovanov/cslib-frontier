/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native enumeration of the two physical butterfly ports

One scalar position identifier and the two public dimensions suffice to recover
both receiving vertices, both outgoing arc identifiers, and the chronological
range of the lane. The instruction count is independent of bucket size.

This is the per-position address calculation for the routing step of
[OpenAI2026HamiltonianPermanent, §14.3].

## Main definitions

* `index` and `arcIndex` give the cursor-major vertex and arc numbers.
* `code` computes the outgoing arcs and the interval of rows for a vertex.

## Main results

* `exec` computes both endpoints, both arc numbers and the bucket range in fifteen instructions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, “Routing the rows” (24 November 2026, gap.tex, lines 190–222)
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PublicPorts

/-- Public scalar identifier in cursor-major order. -/
@[expose] def index {h : ℕ} : Position h → ℕ
  | (k, l) => k.val * 2 ^ h + l.val

/-- Stay precedes flip in the outgoing arc list of every position. -/
@[expose] def arcIndex {h : ℕ} : Arc h → ℕ
  | (v, b) => index v + index v + b.toNat

/-- Fixed public lookup. Input registers 0, 1, 2 contain h, low and the position ID.
Registers 9 and 10 receive the two destination IDs, 11 and 12 the first row and length,
and 13 and 14 the outgoing arc IDs. -/
def code : Code .exact 15 :=
  .seq (.op (.const 3 1)) <|
  .seq (.op (.exactBin .shiftLeft 4 3 0)) <|
  .seq (.op (.exactBin .div 5 2 4)) <|
  .seq (.op (.exactBin .mod 6 2 4)) <|
  .seq (.op (.exactBin .add 7 5 3)) <|
  .seq (.op (.exactBin .mod 7 7 0)) <|
  .seq (.op (.exactBin .mul 7 7 4)) <|
  .seq (.op (.exactBin .shiftLeft 8 3 5)) <|
  .seq (.op (.exactBin .xor 8 6 8)) <|
  .seq (.op (.exactBin .add 9 7 6)) <|
  .seq (.op (.exactBin .add 10 7 8)) <|
  .seq (.op (.exactBin .shiftLeft 12 3 1)) <|
  .seq (.op (.exactBin .mul 11 6 12)) <|
  .seq (.op (.exactBin .add 13 2 2)) (.op (.exactBin .add 14 13 3))

/-- This program actually obtains the endpoints of the tensor network's stay and
flip arcs and frames the entire memory, in fifteen native instructions per vertex. -/
theorem exec {w h low : ℕ} (v : Position h) (x : Data 15) (h0 : x.regs 0 = h)
    (h1 : x.regs 1 = low) (h2 : x.regs 2 = index v)
    (hports : 2 * (h * 2 ^ h) ≤ 2 ^ w) (hrows : h + low ≤ w) :
    ∃ y, Exec w code x y 15 ∧ y.mem = x.mem ∧
      y.regs 9 = index (target (v, false)) ∧ y.regs 10 = index (target (v, true)) ∧
      y.regs 11 = v.2.val * 2 ^ low ∧ y.regs 12 = 2 ^ low ∧
      y.regs 13 = arcIndex (v, false) ∧ y.regs 14 = arcIndex (v, true) := by
  obtain ⟨k, l⟩ := v
  let L := 2 ^ h
  let B := 2 ^ low
  let pos := k.val * L + l.val
  let next := (k.val + 1) % h
  let flipped := l.val ^^^ 2 ^ k.val
  have hp : 0 < h := Nat.zero_lt_of_lt k.isLt
  have hL : 0 < L := Nat.two_pow_pos h
  have hB : 0 < B := Nat.two_pow_pos low
  have hl : l.val < L := l.isLt
  have hn : next < h := Nat.mod_lt _ hp
  have hxor : flipped < L := Nat.xor_lt_two_pow hl (Nat.pow_lt_pow_right Nat.one_lt_two k.isLt)
  have fit (a : ℕ) (ha : a < h * L) : Fits w a :=
    ha.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hports)
  have hi : pos < h * L := by
    simpa only [Nat.mul_comm L, pos] using Nat.mul_add_lt_mul_of_lt_of_lt k.isLt hl
  have big := Nat.le_mul_of_pos_left L hp
  have bigH := Nat.le_mul_of_pos_right h hL
  change 2 * (h * L) ≤ _ at hports
  have flipId : Fits w (pos + pos + 1) := by wram_omega
  have before (a : ℕ) (ha : a < L) : Fits w (next * L + a) := by
    apply fit
    simpa only [Nat.mul_comm L] using Nat.mul_add_lt_mul_of_lt_of_lt hn ha
  have hb : Fits w B := Nat.pow_lt_pow_right Nat.one_lt_two (by omega : low < w)
  have hlane : Fits w L := by wram_omega
  have hc := fit k.val (k.isLt.trans_le bigH)
  have hs := hlane.of_le (k.isLt.trans Nat.lt_two_pow_self).le
  have hnext := fit next (hn.trans_le bigH)
  have hlval := fit l.val (hl.trans_le big)
  have hfval := fit flipped (hxor.trans_le big)
  have hm := hlane.of_le (Nat.pow_lt_pow_right Nat.one_lt_two k.isLt).le
  have hstay := before l.val hl
  have hflip := before flipped hxor
  have hrow : Fits w (l.val * B) := by
    apply (Nat.mul_lt_mul_of_pos_right hl hB).trans_le
    rw [show L * B = 2 ^ (h + low) from (pow_add ..).symm]
    exact Nat.pow_le_pow_right (by decide) hrows
  have div : pos / L = k.val := by
    rw [show pos = L * k.val + l.val by rw [Nat.mul_comm L],
      Nat.mul_add_div hL, Nat.div_eq_of_lt hl, Nat.add_zero]
  have mod : pos % L = l.val := by simp [pos, Nat.mod_eq_of_lt hl]
  change x.regs 2 = pos at h2
  apply WP.Exact.exists_exec
  wram_exec [code, h0, h1, h2, Nat.shiftLeft_eq, L, B, pos, next, flipped, div, mod,
    hb, hlane, hc, hs, hnext, hlval, hfval, hm, hstay, hflip, hrow, flipId,
    hp, hL]
  change (k.val * 2 ^ h + l.val) / 2 ^ h = k.val at div
  simp [target, across, arcIndex, index, Fin.val_add, Nat.add_mod_mod, div,
    Nat.mod_eq_of_lt l.isLt]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.PublicPorts
