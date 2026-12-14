/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PayloadWidthCheck
public import CslibFrontier.Computability.WordRAM.PackedFieldStream
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex

/-!
# Native selector admission from a read-only header test

Both the six-party compressor and a rotation-map refresh port compare incident
headers, pack the anchor into selector words and scan a public width table.
Only the first program and the column order depend on the application.

## Main definitions

* `Layout.Valid` separates the two read-only inputs from the selector buffer.
* `code` runs three disjoint register banks and conjoins the two verdicts.

## Main results

* `exec` combines a header specification with selector decoding and payload-width
  agreement, retaining the packed words even on rejection.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.SelectorAdmission

open Cslib.WordRAM

/-- Addresses of the literal field headers, public width table and private selector buffer. -/
structure Layout (E : Type*) where
  /-- One raw header address per incident arc. -/
  header : E → ℕ
  /-- The fixed public row-major base-width table. -/
  table : ℕ
  /-- The start of the private numeric selector buffer. -/
  numbers : ℕ

/-- The literal header and table addresses fit before the output selector buffer. -/
structure Layout.Valid {E : Type*} (L : Layout E) (columns w N u s : ℕ) : Prop where
  /-- Each raw incident header lies in read-only memory. -/
  header_before : ∀ e, L.header e + u * s ≤ L.numbers
  /-- The width table for all public coordinates is also read-only. -/
  table_before : L.table + columns * N ≤ L.numbers
  /-- The whole selector output buffer fits the word addresses. -/
  endpoint : Fits w (L.numbers + u)
  /-- A packed selector fits one word. -/
  selector_fits : s ≤ w
  /-- The bit-packing routine can use its constant two. -/
  two_fits : Fits w 2

/-- Registers for scanning the declared width columns. -/
abbrev widthRegs (columns : ℕ) := columns * 13 + 1

/-- The header test, selector packer and width test use disjoint register banks. -/
abbrev registers (hRegs columns : ℕ) := hRegs + (14 + widthRegs columns)

variable {hRegs columns : ℕ}

private abbrev headerBank : Fin hRegs → Fin (registers hRegs columns) :=
  Fin.castAdd (14 + widthRegs columns)

private abbrev numberBank (i : Fin 14) : Fin (registers hRegs columns) :=
  Fin.natAdd hRegs (Fin.castAdd (widthRegs columns) i)

private abbrev widthBank (i : Fin (widthRegs columns)) :
    Fin (registers hRegs columns) := Fin.natAdd hRegs (Fin.natAdd 14 i)

/-- The final admission bit. -/
abbrev verdict (hRegs columns : ℕ) : Fin (registers hRegs columns) :=
  Fin.natAdd hRegs (Fin.natAdd 14 (ReadOnlyTests.verdict columns 13))

private def joint (headBit : Fin hRegs) (columns : ℕ) : Code .exact (registers hRegs columns) :=
  .op (.exactBin .mul (verdict hRegs columns) (verdict hRegs columns) (headerBank headBit))

/-- Run the header test, pack the anchor and test all declared widths. -/
def code (header : Code .exact hRegs) (headBit : Fin hRegs) (columns : ℕ) :
    Code .exact (registers hRegs columns) :=
  .seq ((header.rename headerBank).seq (PackedFieldStream.code.rename numberBank)) <|
  .seq ((NativeWidth.columnsCode columns).rename widthBank) (joint headBit columns)

/-- Charge each stage once, including one multiplication for the final conjunction. -/
abbrev ticks (headerTime columns u s : ℕ) : ℕ :=
  headerTime + (u * (11 * s + 16) + 2) + ((10 * u + 6) * columns + 1) + 1

/-- A larger header budget or longer selector fields can only increase the clock. -/
@[gcongr] theorem ticks_mono {a b u s U S : ℕ} (ha : a ≤ b) (hu : u ≤ U) (hs : s ≤ S) :
    ticks a columns u s ≤ ticks b columns U S := by
  unfold ticks
  gcongr

variable {E F : Type*} (regs : Fin hRegs → ℕ) (anchor : E) (order : Fin columns → F) (L : Layout E)

/-- Install the header, packing and width registers on a common physical memory. -/
@[expose] def initial (N u s : ℕ) (payload : F → ℕ) (mem : ℕ → ℕ) :
    Data (registers hRegs columns) :=
  ⟨fun i => Fin.addCases regs
    (Fin.addCases (PackedFieldStream.initial (L.header anchor) L.numbers u s mem).regs
      (NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ order) mem).regs) i, mem⟩

variable {w N u s headerTime : ℕ} {header : Code .exact hRegs} {headBit : Fin hRegs}
  {agrees : Prop} (payload : F → ℕ) (bits : E → Fin u → BitString s) (mem : ℕ → ℕ)

/-- Packing preserves the header verdict and leaves the width registers ready to scan. -/
private theorem compare_pack (valid : L.Valid columns w N u s)
    (hRead : ∀ (i : Fin u) (j : Fin s),
      mem (L.header anchor + i.val * s + j.val) = (bits anchor i j).toNat)
    (hstate : Data hRegs) (hHeader : ExecWithin w header ⟨regs, mem⟩ hstate headerTime)
    (hmH : hstate.mem = mem) (hbH : hstate.regs headBit ≤ 1)
    (hvH : hstate.regs headBit = 1 ↔ agrees) :
    let bit := headerBank (columns := columns) headBit
    ∃ t, ExecWithin w ((header.rename headerBank).seq (PackedFieldStream.code.rename numberBank))
        (initial regs anchor order L N u s payload mem) t (headerTime + (u * (11 * s + 16) + 2)) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → t.mem a = mem a) ∧
      (∀ i : Fin u, t.mem (L.numbers + i.val) = (BitString.equivFin s (bits anchor i)).val) ∧
      t.comap widthBank = NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ order) t.mem ∧
      t.regs bit ≤ 1 ∧ (t.regs bit = 1 ↔ agrees) := by
  let x := initial regs anchor order L N u s payload mem
  have hh := Fin.castAdd_injective hRegs (14 + widthRegs columns)
  have hn : (numberBank (hRegs := hRegs) (columns := columns)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  have headerView : x.comap (headerBank (hRegs := hRegs) (columns := columns)) = ⟨regs, mem⟩ := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, Data.comap_regs, initial, Fin.addCases_left]
  let z := hstate.extend headerBank x
  have hH := ExecWithin.rename hh (headerView.symm ▸ hHeader)
  have numbersView : z.comap numberBank =
      PackedFieldStream.initial (L.header anchor) L.numbers u s mem := by
    refine Data.ext (funext fun i => ?_) hmH
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne hstate x _
      (fun j => by fin_index [headerBank, numberBank])]
    simp only [x, initial, numberBank, Fin.addCases_right, Fin.addCases_left]
  obtain ⟨pstate, hNumber, hNumeric, hmP⟩ := PackedFieldStream.exec
    (L.header anchor) L.numbers (bits anchor) mem valid.two_fits valid.selector_fits
      (valid.header_before _) valid.endpoint hRead
  let t := pstate.extend numberBank z
  have hP := ExecWithin.rename hn (numbersView.symm ▸ hNumber)
  have widthsView : t.comap widthBank =
      NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ order) t.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, Data.extend_regs_of_forall_ne pstate z _
      (fun j => by fin_index [numberBank, widthBank]),
      Data.extend_regs_of_forall_ne hstate x _ (fun j => by fin_index [headerBank, widthBank])]
    simp only [x, initial, widthBank, Fin.addCases_right]
    rfl
  have bit : t.regs (headerBank headBit) = hstate.regs headBit :=
    (Data.extend_regs_of_forall_ne pstate z _
      (fun i => by fin_index [numberBank, headerBank])).trans
      (Data.extend_regs_of_eq hh hstate x _ _ rfl)
  exact ⟨t, hH.seq hP, hmP, hNumeric, widthsView, bit.symm ▸ hbH, bit.symm ▸ hvH⟩

/-- A read-only Boolean header check yields a test for header agreement together with
successful decoding and the claimed payload widths. Repeated columns are allowed. -/
theorem exec (covers : Function.Surjective order) (positive : 0 < columns)
    (width : Fin N → F → ℕ) (valid : L.Valid columns w N u s)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s (bits anchor i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (k : Fin N) (j : Fin columns),
      mem (L.table + columns * k.val + j.val) = width k (order j))
    (hRead : ∀ (e : E) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = (bits e i j).toNat)
    (check : (∀ e, Fits w (L.header e + u * s)) → Fits w 1 →
      (∀ (e : E) (i : Fin u) (j : Fin s),
        mem (L.header e + (finProdFinEquiv (i, j)).val) = (bits e i j).toNat) →
      ∃ y, ExecWithin w header ⟨regs, mem⟩ y headerTime ∧ y.mem = mem ∧
        y.regs headBit ≤ 1 ∧ (y.regs headBit = 1 ↔ agrees)) :
    ∃ y, ExecWithin w (code header headBit columns) (initial regs anchor order L N u s payload mem)
        y (ticks headerTime columns u s) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → y.mem a = mem a) ∧
      (∀ i : Fin u, y.mem (L.numbers + i.val) = (BitString.equivFin s (bits anchor i)).val) ∧
      y.regs (verdict hRegs columns) ≤ 1 ∧ (y.regs (verdict hRegs columns) = 1 ↔ agrees ∧
        ∃ selector, decodeSelectors N (bits anchor) = some selector ∧
          payloadWidth width selector = payload) := by
  have headerFit (e : E) : Fits w (L.header e + u * s) :=
    valid.endpoint.of_le ((valid.header_before e).trans (Nat.le_add_right ..))
  have hOne : Fits w 1 := valid.two_fits.of_le (by decide)
  have headerBits (e : E) (i : Fin u) (j : Fin s) :
      mem (L.header e + (finProdFinEquiv (i, j)).val) = (bits e i j).toNat := by
    have offset : (finProdFinEquiv (i, j)).val = i.val * s + j.val := by
      change j.val + s * i.val = _
      ac_rfl
    rw [offset, ← Nat.add_assoc]
    exact hRead e i j
  obtain ⟨hs, he, hm, hb, hv⟩ := check headerFit hOne headerBits
  obtain ⟨t, run, hmP, hNumeric, widthsView, hbH, hvH⟩ :=
    compare_pack regs anchor order L payload bits mem valid (hRead anchor) hs he hm hb hv
  have hw : (widthBank (hRegs := hRegs) (columns := columns)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)
  have readTable (k : Fin N) (j : Fin columns) :
      t.mem (L.table + columns * k.val + j.val) = width k (order j) := by
    have row : columns * k.val + columns ≤ columns * N := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left columns k.isLt
    have hOld := valid.table_before
    have hCol := j.isLt
    exact (hmP _ (Or.inl (by omega))).trans (hTable k j)
  have tableFit := valid.endpoint.of_le (valid.table_before.trans (Nat.le_add_right ..))
  have budget (e : F) :
      Fits w (StridedColumn.widthSum (fun i => width i e) t.mem L.numbers u) := by
    unfold StridedColumn.widthSum
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hNumeric] using hBudget e
  obtain ⟨wstate, hWidth, hmW, hbW, hvW⟩ := NativeWidth.exec_anchor_columns width
    order covers L.table L.numbers payload t.mem (bits anchor) positive
    tableFit valid.endpoint budget hOne readTable hNumeric
  let after := wstate.extend widthBank t
  have hW := ExecWithin.rename hw (widthsView.symm ▸ hWidth)
  have hWidthBit : after.regs (verdict hRegs columns) =
      wstate.regs (ReadOnlyTests.verdict columns 13) :=
    Data.extend_regs_of_eq hw wstate t _ _ rfl
  have hHeaderBit : after.regs (headerBank headBit) = t.regs (headerBank headBit) :=
    Data.extend_regs_of_forall_ne wstate t _ (fun i => by fin_index [widthBank, headerBank])
  let product := wstate.regs (ReadOnlyTests.verdict columns 13) * t.regs (headerBank headBit)
  let y := after.set (verdict hRegs columns) product
  have hb : product ≤ 1 := Nat.mul_le_mul hbW hbH
  have hJoin : ExecWithin w (joint headBit columns) after y 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hWidthBit, hHeaderBit]
    exact Data.put_of_fits (hOne.of_le hb)
  have hm : y.mem = t.mem := hmW
  have hv : y.regs (verdict hRegs columns) = product := by
    dsimp only [y]
    rw [Data.set_regs, Function.update_self]
  refine ⟨y, (run.seq (hW.seq hJoin)).mono (by unfold ticks; omega),
    fun a ha => (congrFun hm a).trans (hmP a ha), fun i => (congrFun hm _).trans (hNumeric i),
    hv.symm ▸ hb, ?_⟩
  rw [hv, ← hvH, ← hvW]
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_left h, Nat.eq_one_of_mul_eq_one_right h⟩,
    fun ⟨h, g⟩ => by simp only [product, h, g, one_mul]⟩

end Cslib.Circuits.Frontier.SixPartyLayout.SelectorAdmission
