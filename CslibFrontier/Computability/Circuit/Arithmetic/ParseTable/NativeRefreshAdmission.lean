/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshHeader
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectorAdmission

/-!
# The fixed native admission check of a refresh port

Compare the physical incident headers, pack the actual anchor into selector
words, and verify the full announced arc-width vector on those words. The
selector buffer is retained for extracting the admitted base-table entries.

## Main definitions

* `SelectorAdmission.Layout.Valid` separates the selector buffer from the headers and table.
* `code` runs the comparisons, packs the anchor and scans each declared width column.

## Main results

* `exec` relates the verdict to `readPortSelectors` and bounds the running time by `ticks`.
-/

public section

namespace Cslib.RotationMap.NativeRefreshAdmission

open Cslib.WordRAM Cslib.Circuits.Frontier.SixPartyLayout

/-- Register count of the incident-header checks. -/
abbrev headerRegs (probes : ℕ) := probes * 8 + 1

/-- The register count depends only on the incident and global arc counts. -/
abbrev registers (probes columns : ℕ) := SelectorAdmission.registers (headerRegs probes) columns

/-- The final admission bit. -/
abbrev verdict (probes columns : ℕ) : Fin (registers probes columns) :=
  SelectorAdmission.verdict (headerRegs probes) columns

/-- Compare incident headers before packing and scanning the public width columns. -/
def code (probes columns : ℕ) : Code .exact (registers probes columns) :=
  SelectorAdmission.code (NativeRefreshHeader.code probes) (ReadOnlyTests.verdict probes 8) columns

/-- Include every incident comparison, the native packer and every announced arc check. -/
@[expose] def ticks (probes columns u s : ℕ) : ℕ :=
  SelectorAdmission.ticks ((10 * (u * s) + 3) * probes + 1) columns u s

variable {V D : Type*} (G : RotationMap V D) (v : V) (i₀ : D) {probes columns : ℕ}
  (ports : Fin probes → G.PortArcs v) (arcs : Fin columns → V × D)
  (L : SelectorAdmission.Layout (G.PortArcs v))

/-- Supply the three scratch-separated register banks on the same physical memory. -/
@[expose] def initial (N u s : ℕ) (payload : V × D → ℕ) (mem : ℕ → ℕ) :
    Data (registers probes columns) :=
  SelectorAdmission.initial (NativeRefreshHeader.initial G v i₀ ports L.header (u * s) mem).regs
    ⟨(v, i₀), Or.inl rfl⟩ arcs L N u s payload mem

variable [Fintype V] [DecidableEq V] [Fintype D]

/-- The verdict is one exactly when the refresh selectors decode with the declared widths.
Probes and table columns may repeat arcs, provided both enumerations cover their domains.
Only the anchor's selected row sums must fit. The packed words remain in the selector buffer
even on rejection. -/
theorem exec {w N u s : ℕ} (cover : Function.Surjective ports)
    (allArcs : Function.Surjective arcs) (width : Fin N → V × D → ℕ) (payload : V × D → ℕ)
    (fields : (e : G.PortArcs v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (valid : L.Valid columns w N u s)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s (anchorHeader G v i₀ payload fields i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (k : Fin N) (j : Fin columns),
      mem (L.table + columns * k.val + j.val) = width k (arcs j))
    (hRead : ∀ (e : G.PortArcs v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    ∃ y, ExecWithin w (code probes columns) (initial G v i₀ ports arcs L N u s payload mem) y
        (ticks probes columns u s) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → y.mem a = mem a) ∧
      (∀ i : Fin u, y.mem (L.numbers + i.val) =
        (BitString.equivFin s (anchorHeader G v i₀ payload fields i)).val) ∧
      y.regs (verdict probes columns) ≤ 1 ∧ (y.regs (verdict probes columns) = 1 ↔
        (G.readPortSelectors i₀ width payload v fields).isSome) := by
  obtain ⟨j₀, _⟩ := allArcs (v, i₀)
  obtain ⟨y, run, frame, packed, hb, hv⟩ := SelectorAdmission.exec
    (E := G.PortArcs v) (F := V × D)
    (NativeRefreshHeader.initial G v i₀ ports L.header (u * s) mem).regs
    ⟨(v, i₀), Or.inl rfl⟩ arcs L payload (fun e => (fields e).header) mem allArcs
    (Nat.zero_lt_of_lt j₀.isLt) width valid hBudget hTable hRead
    (NativeRefreshHeader.exec G v i₀ ports L.header cover payload fields mem)
  refine ⟨y, run, frame, packed, hb, hv.trans ?_⟩
  exact (readPortSelectors_iff ..).symm

end Cslib.RotationMap.NativeRefreshAdmission
