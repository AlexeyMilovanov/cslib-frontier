/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Computability.WordRAM.PackedFieldScan

/-!
# Writing one numeric coordinate of a six-party scalar key

A supply tape starts with selector bits followed by a concatenation of possibly
unequal slices. A demand tape contains equal-width slices of the input resized
by zero extension or truncation. The same native scan writes the requested
slice to one destination cell in either layout.

## Main results

* `NativePayload.write_slice` reads a source coordinate after its selector header.
* `NativePayload.write_target` reads the exterior coordinate used by `targetSlices`.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativePayload

open Cslib.WordRAM Cslib.Packing

private theorem write_part {w u n : ℕ} (base dest : ℕ) (mem : ℕ → ℕ)
    (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (bits : BitString n) (i : Fin u)
    (hSpace : Fits w (base + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin n, offset width id i ≤ j.val → j.val < offset width id i + width i →
      mem (base + j.val) = (bits j).toNat) :
    ∃ y, ExecWithin w PackedFieldScan.writeCode
      (PackedFieldScan.writeInitial (base + offset width id i) (width i) dest mem) y
      (11 * width i + 3) ∧
      y.mem = Function.update mem dest
        (BitString.equivFin (width i) (sliceAtWidth width hTotal bits i)).val := by
  have bound := (offset_add_le_sum width id i).trans_eq hTotal
  obtain ⟨y, run, frame, value, _⟩ := PackedFieldScan.exec_encoded
    (base + offset width id i) mem (sliceAtWidth width hTotal bits i)
    hSpace hWidth (by
      intro j
      rw [sliceAtWidth_apply, Nat.add_assoc]
      exact hRead ⟨_, (Nat.add_lt_add_left j.isLt _).trans_le bound⟩
        (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _))
  exact PackedFieldScan.write_of_exec ⟨y, run, frame, value⟩

/-- Read a selected supply slice after the full header and write its unsigned value.
Only cells of this slice must still contain the original encoded bits. -/
theorem write_slice {w u s n : ℕ} (base dest : ℕ) (mem : ℕ → ℕ)
    (field : SelectorField u s n) (width : Fin u → ℕ) (hTotal : (∑ i, width i) = n) (i : Fin u)
    (hSpace : Fits w (base + u * s + offset width id i + width i)) (hWidth : width i ≤ w)
    (hRead : ∀ j : Fin (u * s + n), u * s + offset width id i ≤ j.val →
      j.val < u * s + offset width id i + width i →
      mem (base + j.val) = (SelectorField.equivBits u s n field j).toNat) :
    ∃ y, ExecWithin w PackedFieldScan.writeCode
      (PackedFieldScan.writeInitial (base + u * s + offset width id i) (width i) dest mem) y
      (11 * width i + 3) ∧
      y.mem = Function.update mem dest
        (BitString.equivFin (width i) (sliceAtWidth width hTotal field.bits i)).val := by
  apply write_part (base + u * s) dest mem width hTotal field.bits i hSpace hWidth
  intro j lo hi
  have hm := hRead (finSumFinEquiv (.inr j)) (Nat.add_le_add_left lo _) (by
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left hi _)
  simp only [SelectorField.equivBits, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr] at hm
  rw [Nat.add_assoc]
  exact hm

/-- Write one demand coordinate. The tape holds the resized bits, so this also covers
zero-width auxiliary parties and truncation of an oversized input. -/
theorem write_target {w u : ℕ} (base dest : ℕ) (mem : ℕ → ℕ) (old target : Demand → ℕ)
    (x : TargetFields old) (v : Party) (i : Fin u) :
    let width := fun _ : Fin u => targetWidth target v
    let start := offset width id i
    Fits w (base + start + width i) → width i ≤ w →
    (∀ j : Fin (∑ k, width k), start ≤ j.val → j.val < start + width i →
      mem (base + j.val) = (BitString.zeroExtend (x v) j).toNat) →
    ∃ y, ExecWithin w PackedFieldScan.writeCode
      (PackedFieldScan.writeInitial (base + start) (width i) dest mem) y
      (11 * width i + 3) ∧
      y.mem = Function.update mem dest
        (BitString.equivFin (width i) (targetSlices old target x v i)).val :=
  write_part base dest mem (fun _ : Fin u => targetWidth target v) rfl
    (BitString.zeroExtend (x v)) i

end Cslib.Circuits.Frontier.SixPartyLayout.NativePayload
