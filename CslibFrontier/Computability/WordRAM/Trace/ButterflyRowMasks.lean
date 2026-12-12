/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry

/-!
# XOR masks for the two inter-row contacts of the trace

For `h`-bit rows, a Batcher comparator flips one bit and a chronological successor flips
a suffix of bits. The `2 * h` labels of `rowMask` cover both kinds of contact independently
of the trace values. Different labels can denote the same mask. For example, flipping
the low bit is also a carry of length one.

The lemma `routed_contact` splits a common mask into lane and offset bits. This is a
routing step for the random access trace in
[OpenAI2026HamiltonianPermanent, §14.3, proof of Theorem 14.1(2)].
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

/-- Adjacent row numbers differ by a low-bit suffix mask of length at most the row width. -/
theorem successor_mask {row h : ℕ} (hr : row + 1 < 2 ^ h) :
    ∃ j : Fin h, row ^^^ (row + 1) = 2 ^ (j.val + 1) - 1 := by
  obtain ⟨j, hj, hz, hlow⟩ := Nat.exists_lowest_zero (N := row) (n := h) (by omega)
  exact ⟨⟨j, hj⟩, Nat.xor_succ_of_lowest_zero hz hlow⟩

/-- One type for each comparator bit and one for each chronological carry length. -/
@[expose] def rowMask {h : ℕ} : Fin h ⊕ Fin h → ℕ
  | .inl i => 2 ^ i.val
  | .inr i => 2 ^ (i.val + 1) - 1

/-- Each scheduled mask fits in the complete row address. -/
theorem rowMask_lt {h : ℕ} (i : Fin h ⊕ Fin h) : rowMask i < 2 ^ h := by
  rcases i with j | j
  · exact Nat.pow_lt_pow_right Nat.one_lt_two j.isLt
  · change 2 ^ (j.val + 1) - 1 < 2 ^ h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show j.val + 1 ≤ h from j.isLt)
    have h₂ := Nat.two_pow_pos (j.val + 1)
    omega

/-- Every contact of either kind has a schedule index independent of the carried data. -/
private theorem trace_contact_mask {h row dest : ℕ} (hd : dest < 2 ^ h)
    (hlink : (∃ i : Fin h, dest = BitonicSort.partner i.val row) ∨ dest = row + 1) :
    ∃ i : Fin h ⊕ Fin h, dest = row ^^^ rowMask i := by
  rcases hlink with ⟨i, rfl⟩ | rfl
  · refine ⟨.inl i, ?_⟩
    simpa only [rowMask, Nat.shiftLeft_eq, one_mul] using
      (BitonicSort.xor_one_shiftLeft_eq_partner i.val row).symm
  · obtain ⟨j, hj⟩ := successor_mask hd
    exact ⟨.inr j, by simp [rowMask, ← hj, ← Nat.xor_assoc]⟩

/-- Every physical trace contact has a mask label whose high bits give its destination
lane and whose low bits give its destination offset. There are two labels per row bit. -/
theorem routed_contact {h row dest : ℕ} (hd : dest < 2 ^ h)
    (hlink : (∃ i : Fin h, dest = BitonicSort.partner i.val row) ∨ dest = row + 1) (low : ℕ) :
    ∃ i : Fin h ⊕ Fin h,
      dest / 2 ^ low = row / 2 ^ low ^^^ rowMask i / 2 ^ low ∧
      dest % 2 ^ low = row % 2 ^ low ^^^ rowMask i % 2 ^ low := by
  obtain ⟨i, hi⟩ := trace_contact_mask hd hlink
  exact ⟨i, by rw [hi]; exact ⟨Nat.xor_div_two_pow, Nat.xor_mod_two_pow⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
