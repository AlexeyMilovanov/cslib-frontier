/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorHeaderCheck
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PayloadWidthCheck
public import CslibFrontier.Computability.WordRAM.PackedFieldStream
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Tactic.FinCases

/-!
# A private native admission check for a six-party local map

A single program checks every incident header, packs the anchor bits into a
selector-word buffer, and tests the selected payload widths. Its final bit is
exactly the option-admission predicate for the six-party scalar monomial. The
selector scratch remains available for reading the actual source slices.

## Main definitions

* `Layout` locates the input headers, width table and selector buffer.
* `supplyOrder` identifies the eight columns in each table row.
* `code` combines the three tests and stores the result in `verdict`.

## Main results

* `exec` proves that the machine accepts exactly when `localEntry` returns a value.
  It also specifies the contents of the selector buffer and the unchanged memory.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeAdmission

open Cslib.WordRAM

/-- The row-major supply column order, with each of the two absorption groups consecutive. -/
@[expose] def supplyOrder : Fin 8 ≃ Supply where
  toFun := ![.ac, .am, .cm, .dn, .bc, .bn, .cn, .dm]
  invFun
    | .ac => 0
    | .am => 1
    | .cm => 2
    | .dn => 3
    | .bc => 4
    | .bn => 5
    | .cn => 6
    | .dm => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Source headers, fixed row-major width table, and private numeric selector scratch. -/
structure Layout (v : Party) where
  /-- The start of each incident physical supply field. -/
  header : Incident v → ℕ
  /-- The row-major table of the constant base widths. -/
  table : ℕ
  /-- The contiguous writable selector-word buffer. -/
  numbers : ℕ

/-- Read-only data precede the scratch. The numeric selector scratch and the raw
field lengths fit the native word width. -/
structure Layout.Valid {v : Party} (L : Layout v) (w N u s : ℕ) : Prop where
  /-- Every raw header fits before the writable selector scratch. -/
  header_before : ∀ e, L.header e + u * s ≤ L.numbers
  /-- The fixed width table fits before the scratch. -/
  table_before : L.table + 8 * N ≤ L.numbers
  /-- The exclusive scratch endpoint fits. -/
  endpoint : Fits w (L.numbers + u)
  /-- A selector code can be stored in one word. -/
  selector_fits : s ≤ w
  /-- The bit reader can use its constant two. -/
  two_fits : Fits w 2

private abbrev headerBank : Fin 24 → Fin 143 := Fin.castAdd 119
private abbrev numberBank (i : Fin 14) : Fin 143 := Fin.natAdd 24 (Fin.castAdd 105 i)
private abbrev widthBank (i : Fin 105) : Fin 143 := Fin.natAdd 24 (Fin.natAdd 14 i)

/-- Final validity bit for the raw headers and selected payload widths. -/
abbrev verdict : Fin 143 := 142

private def joint : Code .exact 143 :=
  .op (.exactBin .mul verdict verdict (headerBank NativeHeader.verdict))

/-- The fixed local admission program uses the same order as `localEntry`. -/
def code : Code .exact 143 :=
  .seq ((NativeHeader.code.rename headerBank).seq (PackedFieldStream.code.rename numberBank)) <|
  .seq ((NativeWidth.columnsCode 8).rename widthBank) joint

/-- Install the three independent register banks for a map's physical description. -/
@[expose] def initial {v : Party} (L : Layout v) (N u s : ℕ) (payload : Supply → ℕ)
    (mem : ℕ → ℕ) : Data 143 :=
  ⟨fun i => Fin.addCases (NativeHeader.initial v L.header (u * s) mem).regs
      (Fin.addCases (PackedFieldStream.initial (L.header (anchor v)) L.numbers u s mem).regs
        (NativeWidth.columnsInitial L.numbers u L.table N
          (payload ∘ supplyOrder) mem).regs) i, mem⟩

/-- Common clock for the header, packing, all width scans and their conjunction. -/
@[expose] def ticks (u s : ℕ) : ℕ :=
  (30 * (u * s) + 8) + (u * (11 * s + 16) + 2) + ((10 * u + 6) * 8 + 1) + 1

private theorem survives_header (i : Fin 24) (r : Fin 143) (hr : 24 ≤ r.val) :
    headerBank i ≠ r := by
  intro he
  have hv : i.val = r.val := congrArg Fin.val he
  have := i.isLt
  omega

private theorem survives_number (i : Fin 14) (r : Fin 143) (hr : r.val < 24 ∨ 38 ≤ r.val) :
    numberBank i ≠ r := by
  intro he
  have hv : 24 + i.val = r.val := congrArg Fin.val he
  have := i.isLt
  omega

private theorem survives_width (i : Fin 105) (r : Fin 143) (hr : r.val < 38) :
    widthBank i ≠ r := by
  intro he
  have hv : 24 + (14 + i.val) = r.val := congrArg Fin.val he
  omega

private theorem admitted {N u s : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ)
    (v : Party) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) :
    (localEntry width target v payload fields output).isSome ↔
      HeadersAgree v (fun e => (fields e).header) ∧
        ∃ selector, decodeSelectors N (fields (anchor v)).header = some selector ∧
          payloadWidth width selector = payload := by
  by_cases h : HeadersAgree v (fun e => (fields e).header)
  · rw [localEntry, ite_eq_left h]
    cases hSel : decodeSelectors N (fields (anchor v)).header with
    | none => simp
    | some selector =>
      by_cases hWidth : payloadWidth width selector = payload <;> simp [h, hWidth]
  · simp [localEntry, h]

/-- Check incident agreement and pack the anchor into the writable selector area.
The width bank is still in its initial state when this stage ends. -/
private theorem check_pack {w N u s : ℕ} {v : Party} (L : Layout v)
    (valid : L.Valid w N u s) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (hRead : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    ∃ t, ExecWithin w
        ((NativeHeader.code.rename headerBank).seq (PackedFieldStream.code.rename numberBank))
        (initial L N u s payload mem) t ((30 * (u * s) + 8) + (u * (11 * s + 16) + 2)) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → t.mem a = mem a) ∧
      (∀ i : Fin u, t.mem (L.numbers + i.val) =
        (BitString.equivFin s ((fields (anchor v)).header i)).val) ∧
      t.comap widthBank =
        NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ supplyOrder) t.mem ∧
      t.regs (headerBank NativeHeader.verdict) ≤ 1 ∧
      (t.regs (headerBank NativeHeader.verdict) = 1 ↔
        HeadersAgree v (fun e => (fields e).header)) := by
  let x := initial L N u s payload mem
  have hh := Fin.castAdd_injective 24 119
  have hn : numberBank.Injective :=
    (Fin.natAdd_injective 119 24).comp (Fin.castAdd_injective 14 105)
  have hHeaderView : x.comap headerBank = NativeHeader.initial v L.header (u * s) mem := by
    apply Data.ext
    · funext i
      simp only [x, Data.comap_regs, initial, Fin.addCases_left]
    · rfl
  have headerFit (e : Incident v) : Fits w (L.header e + u * s) :=
    valid.endpoint.of_le ((valid.header_before e).trans (Nat.le_add_right ..))
  have hOne : Fits w 1 := valid.two_fits.of_le (by decide)
  have hHeaderBits (e : Incident v) (i : Fin u) (j : Fin s) :
      mem (L.header e + (finProdFinEquiv (i, j)).val) = ((fields e).header i j).toNat := by
    have hoff : (finProdFinEquiv (i, j)).val = i.val * s + j.val := by
      change j.val + s * i.val = _
      ac_rfl
    rw [hoff, ← Nat.add_assoc]
    exact hRead e i j
  obtain ⟨hstate, hHeader, hmH, hbH, hvH⟩ :=
    NativeHeader.exec_selectors v L.header mem payload fields headerFit hOne hHeaderBits
  let z := hstate.extend headerBank x
  have hH : ExecWithin w (NativeHeader.code.rename headerBank) x z (30 * (u * s) + 8) :=
    ExecWithin.rename hh (hHeaderView.symm ▸ hHeader)
  have hNumbersView : z.comap numberBank =
      PackedFieldStream.initial (L.header (anchor v)) L.numbers u s mem := by
    apply Data.ext
    · funext i
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne hstate x _
        (fun j => survives_header j _ (by change 24 ≤ 24 + i.val; omega))]
      simp only [x, initial, numberBank, Fin.addCases_right, Fin.addCases_left]
    · exact hmH
  obtain ⟨pstate, hNumber, hNumeric, hmP⟩ := PackedFieldStream.exec
    (L.header (anchor v)) L.numbers (fields (anchor v)).header mem
    valid.two_fits valid.selector_fits
    (valid.header_before _) valid.endpoint (hRead (anchor v))
  let t := pstate.extend numberBank z
  have hP : ExecWithin w (PackedFieldStream.code.rename numberBank) z t (u * (11 * s + 16) + 2) :=
    ExecWithin.rename hn (hNumbersView.symm ▸ hNumber)
  have hWidthsView : t.comap widthBank =
      NativeWidth.columnsInitial L.numbers u L.table N (payload ∘ supplyOrder) t.mem := by
    apply Data.ext
    · funext i
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne pstate z _
        (fun j => survives_number j _ (Or.inr (by change 38 ≤ 24 + (14 + i.val); omega))),
        Data.extend_regs_of_forall_ne hstate x _
          (fun j => survives_header j _ (by change 24 ≤ 24 + (14 + i.val); omega))]
      simp only [x, initial, widthBank, Fin.addCases_right]
      rfl
    · rfl
  have hVerdict : t.regs (headerBank NativeHeader.verdict) = hstate.regs NativeHeader.verdict :=
    (Data.extend_regs_of_forall_ne pstate z _
      (fun i => survives_number i _ (Or.inl (by decide)))).trans
      (Data.extend_regs_of_eq hh hstate x _ _ rfl)
  exact ⟨t, hH.seq hP, hmP, hNumeric, hWidthsView, hVerdict.symm ▸ hbH,
    by rw [hVerdict]; exact hvH⟩

/-- The native local map admits exactly the canonical selector/payload descriptor.
The raw fields and the base table are preserved, and the numeric selector buffer
contains exactly the read selectors even when the width declaration is rejected. -/
theorem exec {w N u s : ℕ} (v : Party) (L : Layout v) (valid : L.Valid w N u s)
    (width : Fin N → Supply → ℕ) (target : Demand → ℕ) (payload : Supply → ℕ)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hBudget : ∀ e, Fits w (∑ i : Fin u,
      let j := (BitString.equivFin s ((fields (anchor v)).header i)).val
      if h : j < N then width ⟨j, h⟩ e else 0))
    (hTable : ∀ (i : Fin N) (j : Fin 8),
      mem (L.table + 8 * i.val + j.val) = width i (supplyOrder j))
    (hRead : ∀ (e : Incident v) (i : Fin u) (j : Fin s),
      mem (L.header e + i.val * s + j.val) = ((fields e).header i j).toNat) :
    ∃ y, ExecWithin w code (initial L N u s payload mem) y (ticks u s) ∧
      (∀ a, a < L.numbers ∨ L.numbers + u ≤ a → y.mem a = mem a) ∧
      (∀ i : Fin u, y.mem (L.numbers + i.val) =
        (BitString.equivFin s ((fields (anchor v)).header i)).val) ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (localEntry width target v payload fields output).isSome) := by
  obtain ⟨t, run, hmP, hNumeric, hWidthsView, hbH, hvH⟩ :=
    check_pack L valid payload fields mem hRead
  have hOne : Fits w 1 := valid.two_fits.of_le (by decide)
  have hw : widthBank.Injective :=
    (Fin.natAdd_injective 119 24).comp (Fin.natAdd_injective 105 14)
  have hReadTable (i : Fin N) (j : Fin 8) :
      t.mem (L.table + 8 * i.val + j.val) = width i (supplyOrder j) := by
    have hCol := j.isLt
    have hTerm := i.isLt
    have hOld := valid.table_before
    have hAddress : L.table + 8 * i.val + j.val < L.numbers := by omega
    exact (hmP _ (Or.inl hAddress)).trans (hTable i j)
  have budget (e : Supply) :
      Fits w (StridedColumn.widthSum (fun i => width i e) t.mem L.numbers u) := by
    unfold StridedColumn.widthSum
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hNumeric] using hBudget e
  obtain ⟨wstate, hWidth, hmW, hbW, hvW⟩ := NativeWidth.exec_anchor_columns width
    supplyOrder supplyOrder.surjective L.table L.numbers payload t.mem (fields (anchor v)).header
    (by decide)
    (valid.endpoint.of_le (valid.table_before.trans (Nat.le_add_right ..))) valid.endpoint
    budget hOne hReadTable hNumeric
  let after := wstate.extend widthBank t
  have hW : ExecWithin w ((NativeWidth.columnsCode 8).rename widthBank) t after
      ((10 * u + 6) * 8 + 1) :=
    ExecWithin.rename hw (hWidthsView.symm ▸ hWidth)
  have hWidthVerdict : after.regs verdict = wstate.regs (ReadOnlyTests.verdict 8 13) :=
    Data.extend_regs_of_eq hw wstate t _ _ rfl
  have hHeaderVerdict :
      after.regs (headerBank NativeHeader.verdict) = t.regs (headerBank NativeHeader.verdict) :=
    Data.extend_regs_of_forall_ne wstate t _ (fun i => survives_width i _ (by decide))
  let product := wstate.regs (ReadOnlyTests.verdict 8 13) * t.regs (headerBank NativeHeader.verdict)
  let out := after.set verdict product
  have hb : product ≤ 1 := Nat.mul_le_mul hbW hbH
  have hJoin : ExecWithin w joint after out 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hWidthVerdict, hHeaderVerdict]
    exact Data.put_of_fits (hOne.of_le hb)
  have hm : out.mem = t.mem := hmW
  have hv : out.regs verdict = product := by
    dsimp only [out]
    rw [Data.set_regs, Function.update_self]
  refine ⟨out, (run.seq (hW.seq hJoin)).mono (by unfold ticks; omega),
    fun a ha => (congrFun hm a).trans (hmP a ha), fun i => (congrFun hm _).trans (hNumeric i),
    hv.symm ▸ hb, ?_⟩
  rw [hv, admitted]
  constructor
  · intro he
    exact ⟨hvH.mp (Nat.eq_one_of_mul_eq_one_left he), hvW.mp (Nat.eq_one_of_mul_eq_one_right he)⟩
  · rintro ⟨h₁, h₂⟩
    dsimp only [product]
    rw [hvH.mpr h₁, hvW.mpr h₂]

end Cslib.Circuits.Frontier.SixPartyLayout.NativeAdmission

end
