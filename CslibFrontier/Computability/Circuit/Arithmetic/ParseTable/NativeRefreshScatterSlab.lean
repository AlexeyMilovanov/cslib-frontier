/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Resolve refresh scatter triples from live padding and gather records

A tag selects a padding request or a gathered field. The next two words give the
request or header index and the width index. Each output triple records the payload
address, the width-table address and the stride between successive widths.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeRefreshScatterSlab

open Cslib.WordRAM

/-- A column uses either an actual padding request, or a typed incident-header lookup. -/
inductive Ref
  | tie (request width : ℕ)
  | arc (header width : ℕ)

/-- A reference contains only the branch and two ordinals. -/
@[expose] def Ref.words : Ref → Fin 3 → ℕ
  | .tie request width => ![0, request, width]
  | .arc header width => ![1, header, width]

/-- The numeric geometry and already prepared source banks of one refresh occurrence. -/
structure Layout where
  /-- Static column references. -/
  refs : ℕ
  /-- Ordered incident record ordinals. -/
  keys : ℕ
  /-- Relative offsets of the gathered fields. -/
  offsets : ℕ
  /-- Start of the one shared gathered field tape. -/
  gathered : ℕ
  /-- Start of the actual eleven-word padding request rows. -/
  padding : ℕ
  /-- Start of the installed base-width table. -/
  widthTable : ℕ
  /-- Start of the installed fixed tie widths. -/
  tieTable : ℕ
  /-- Length of the original selector header on every incident arc. -/
  headerWords : ℕ
  /-- Number of full arc columns in the base-width table. -/
  arcCount : ℕ
  /-- Start of the three-word columns in the slab. -/
  dest : ℕ

/-- The exact physical triple obtained from a typed reference. -/
@[expose] def Layout.resolve (L : Layout) (mem : ℕ → ℕ) : Ref → Fin 3 → ℕ
  | .tie request width => ![mem (L.padding + 11 * request + 1), L.tieTable + width, 0]
  | .arc header width =>
    ![L.gathered + mem (L.offsets + mem (L.keys + header)) + L.headerWords,
      L.widthTable + width, L.arcCount]

/-- Source cells precede the output, and arithmetic on payload and width addresses fits. -/
@[expose] def Layout.Ready (L : Layout) (w : ℕ) (mem : ℕ → ℕ) : Ref → Prop
  | .tie request width => L.padding + 11 * request + 1 < L.dest ∧ Fits w (L.tieTable + width)
  | .arc header width => L.keys + header < L.dest ∧
    L.offsets + mem (L.keys + header) < L.dest ∧
    Fits w (L.gathered + mem (L.offsets + mem (L.keys + header)) + L.headerWords) ∧
    Fits w (L.widthTable + width)

private abbrev index : Fin 22 := 0
private abbrev stop : Fin 22 := 1
private abbrev refs : Fin 22 := 2
private abbrev dst : Fin 22 := 3
private abbrev zero : Fin 22 := 4
private abbrev one : Fin 22 := 5
private abbrev gathered : Fin 22 := 6
private abbrev keys : Fin 22 := 7
private abbrev offsets : Fin 22 := 8
private abbrev padding : Fin 22 := 9
private abbrev widths : Fin 22 := 10
private abbrev ties : Fin 22 := 11
private abbrev header : Fin 22 := 12
private abbrev arcs : Fin 22 := 13
private abbrev eleven : Fin 22 := 14
private abbrev kind : Fin 22 := 15
private abbrev lookup : Fin 22 := 16
private abbrev column : Fin 22 := 17
private abbrev tmp : Fin 22 := 18
private abbrev payload : Fin 22 := 19
private abbrev table : Fin 22 := 20
private abbrev stride : Fin 22 := 21

private def loadRef : Code .exact 22 :=
  ram_exact[kind ← *refs; refs ← refs + one; lookup ← *refs; refs ← refs + one;
    column ← *refs; refs ← refs + one]

private def tie : Code .exact 22 :=
  ram_exact[tmp ← eleven * lookup; tmp ← padding + tmp; tmp ← tmp + one;
    payload ← *tmp; table ← ties + column; stride ← zero]

private def arc : Code .exact 22 :=
  ram_exact[tmp ← keys + lookup; tmp ← *tmp; tmp ← offsets + tmp; tmp ← *tmp;
    payload ← gathered + tmp; payload ← payload + header; table ← widths + column; stride ← arcs]

private def emit : Code .exact 22 :=
  ram_exact[*dst ← payload; dst ← dst + one; *dst ← table; dst ← dst + one;
    *dst ← stride; dst ← dst + one; index ← index + one]

private def visit : Code .exact 22 :=
  .seq loadRef (.seq (.branch (.eq kind zero) tie arc) emit)

/-- A single scan resolves every ordered scatter column. -/
def code : Code .exact 22 := .loop (.lt index stop) visit

private def state (L : Layout) (count i : ℕ) (aux : Fin 7 → ℕ) (mem : ℕ → ℕ) : Data 22 :=
  ⟨Fin.append ![i, count, L.refs + 3 * i, L.dest + 3 * i, 0, 1, L.gathered, L.keys, L.offsets,
    L.padding, L.widthTable, L.tieTable, L.headerWords, L.arcCount, 11] aux, mem⟩

/-- The scan starts with the actual source and destination layout. -/
def initial (L : Layout) (count : ℕ) (mem : ℕ → ℕ) : Data 22 :=
  state L count 0 (fun _ => 0) mem

private def store (mem : ℕ → ℕ) (addr : ℕ) (row : Fin 3 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update mem addr (row 0)) (addr + 1) (row 1))
    (addr + 2) (row 2)

private theorem store_at (mem : ℕ → ℕ) (addr : ℕ) (row : Fin 3 → ℕ) (j : Fin 3) :
    store mem addr row (addr + j.val) = row j := by
  fin_cases j <;> simp [store]

private theorem store_outside (mem : ℕ → ℕ) (addr : ℕ) (row : Fin 3 → ℕ)
    (b : ℕ) (away : b < addr ∨ addr + 3 ≤ b) :
    store mem addr row b = mem b := by
  unfold store
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private theorem step_exec {w : ℕ} (L : Layout) (count : ℕ) (i : Fin count)
    (aux : Fin 7 → ℕ) (r : Ref) (mem : ℕ → ℕ)
    (row : ∀ j : Fin 3, mem (L.refs + 3 * i.val + j.val) = r.words j)
    (ready : L.Ready w mem r) (refsFit : Fits w (L.refs + 3 * (i.val + 1)))
    (dstFit : Fits w (L.dest + 3 * (i.val + 1))) (idxFit : Fits w (i.val + 1)) :
    ∃ next aux', ExecWithin w visit (state L count i.val aux mem)
      (state L count (i.val + 1) aux' next) 23 ∧
      next = store mem (L.dest + 3 * i.val) (L.resolve mem r) := by
  let inBase := L.refs + 3 * i.val
  let outBase := L.dest + 3 * i.val
  have inFit (k : Fin 4) : Fits w (inBase + k.val) := refsFit.of_le (by
    have hk := k.isLt
    unfold inBase
    rw [Nat.mul_succ]
    omega)
  have outFit (k : Fin 4) : Fits w (outBase + k.val) := dstFit.of_le (by
    have hk := k.isLt
    unfold outBase
    rw [Nat.mul_succ]
    omega)
  have targetFit (x : ℕ) (low : x < L.dest) : Fits w x :=
    dstFit.of_le (low.le.trans (Nat.le_add_right ..))
  let x := state L count i.val aux mem
  have xmem : x.mem = mem := rfl
  have atIdx : x.regs index = i.val := rfl
  have atRefs : x.regs refs = inBase := rfl
  have atDst : x.regs dst = outBase := rfl
  have atZero : x.regs zero = 0 := rfl
  have atOne : x.regs one = 1 := rfl
  have atGathered : x.regs gathered = L.gathered := rfl
  have atKeys : x.regs keys = L.keys := rfl
  have atOffsets : x.regs offsets = L.offsets := rfl
  have atPadding : x.regs padding = L.padding := rfl
  have atWidths : x.regs widths = L.widthTable := rfl
  have atTies : x.regs ties = L.tieTable := rfl
  have atHeader : x.regs header = L.headerWords := rfl
  have atArcs : x.regs arcs = L.arcCount := rfl
  have atEleven : x.regs eleven = 11 := rfl
  let goal (r : Ref) := ∃ y, ExecWithin w visit x y 23 ∧
    (∀ k : Fin 15, y.regs (k.castAdd 7) =
      (state L count (i.val + 1) aux y.mem).regs (k.castAdd 7)) ∧
    y.mem = store mem outBase (L.resolve mem r)
  have result : goal r := by
    rcases r with ⟨req, rank⟩ | ⟨key, rank⟩
    · obtain ⟨inputAt, metaAt⟩ := ready
      have qFit := targetFit _ inputAt
      have mulFit : Fits w (11 * req) := qFit.of_le (by omega)
      have padFit : Fits w (L.padding + 11 * req) := qFit.of_le (Nat.le_add_right ..)
      have a0 : mem inBase = 0 := row 0
      have a1 : mem (inBase + 1) = req := row 1
      have a2 : mem (inBase + 2) = rank := row 2
      dsimp only [goal]
      apply WP.exists_execWithin
      wram_exec [visit, loadRef, tie, emit, xmem, atIdx, atRefs, atDst, atZero, atOne, atPadding,
        atTies, atEleven, a0, a1, a2, idxFit, qFit, mulFit, padFit, metaAt, inFit, outFit]
      · refine ⟨?_, rfl⟩
        intro k
        fin_cases k <;> rfl
    · obtain ⟨keyAt, offsetAt, payloadAt, metaAt⟩ := ready
      have keyFit := targetFit _ keyAt
      have offsetFit := targetFit _ offsetAt
      have payloadFit := payloadAt.of_le (Nat.le_add_right ..)
      have a0 : mem inBase = 1 := row 0
      have a1 : mem (inBase + 1) = key := row 1
      have a2 : mem (inBase + 2) = rank := row 2
      dsimp only [goal]
      apply WP.exists_execWithin
      wram_exec [visit, loadRef, arc, emit, xmem, atIdx, atRefs, atDst, atZero, atOne, atGathered,
        atKeys, atOffsets, atWidths, atHeader, atArcs, a0, a1, a2, idxFit, keyFit, offsetFit,
        payloadFit, payloadAt, metaAt, inFit, outFit]
      · refine ⟨?_, rfl⟩
        intro k
        fin_cases k <;> rfl
  obtain ⟨y, exec, fixed, image⟩ := result
  let aux' (j : Fin 7) := y.regs (Fin.natAdd 15 j)
  have shape : y = state L count (i.val + 1) aux' y.mem := by
    apply Data.ext
    · funext j
      change Fin (15 + 7) at j
      cases j using Fin.addCases with
      | left j => simpa only [state, Fin.append_left] using fixed j
      | right j => simp only [state, Fin.append_right, aux']
    · rfl
  exact ⟨y.mem, aux', shape ▸ exec, image⟩

/-- Ordered three-word references for the original scatter columns. -/
@[expose] def Layout.ReferenceImage {count : ℕ} (L : Layout) (r : Fin count → Ref)
    (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin count) (j : Fin 3), mem (L.refs + 3 * i.val + j.val) = (r i).words j

private theorem transport (L : Layout) {w : ℕ} {mem current : ℕ → ℕ}
    (r : Ref) (atInput : L.Ready w mem r) (same : ∀ b < L.dest, current b = mem b) :
    L.Ready w current r ∧ L.resolve current r = L.resolve mem r := by
  cases r with
  | tie req rank =>
    exact ⟨atInput, by simp only [Layout.resolve, same _ atInput.1]⟩
  | arc key rank =>
    have keyAt := same _ atInput.1
    have offsetAt := same _ atInput.2.1
    constructor
    · simpa only [Layout.Ready, keyAt, offsetAt] using atInput
    · simp only [Layout.resolve, keyAt, offsetAt]

/-- Resolve every physical column in order, with readback relative to the
original memory. All cells outside the triple slice are preserved. -/
theorem exec {w count : ℕ} (L : Layout) (r : Fin count → Ref) (mem : ℕ → ℕ)
    (refsAt : L.ReferenceImage r mem) (ready : ∀ i, L.Ready w mem (r i))
    (before : L.refs + 3 * count ≤ L.dest) (room : Fits w (L.dest + 3 * count)) :
    ∃ y, ExecWithin w code (initial L count mem) y (25 * count + 2) ∧
      (∀ (i : Fin count) (j : Fin 3),
        y.mem (L.dest + 3 * i.val + j.val) = L.resolve mem (r i) j) ∧
      ∀ b, b < L.dest ∨ L.dest + 3 * count ≤ b → y.mem b = mem b := by
  let P (done : ℕ) (x : Data 22) :=
    ∃ current aux, x = state L count done aux current ∧
      (∀ (i : Fin count) (j : Fin 3), i.val < done →
        current (L.dest + 3 * i.val + j.val) = L.resolve mem (r i) j) ∧
      ∀ b, b < L.dest ∨ L.dest + 3 * count ≤ b → current b = mem b
  have fixed (x : Data 22) (inv : P (x.regs index) x) : x.regs stop = count := by
    obtain ⟨mem, aux, shape, _⟩ := inv
    exact (congrArg (fun z : Data 22 => z.regs stop) shape).trans rfl
  have step (x : Data 22) (inv : P (x.regs index) x) (go : x.regs index < count) :
      ∃ y, ExecWithin w visit x y 23 ∧ P (x.regs index + 1) y ∧
        y.regs index = x.regs index + 1 := by
    let i : Fin count := ⟨x.regs index, go⟩
    obtain ⟨current, aux, shape, prior, keep⟩ := inv
    have inputAt (j : Fin 3) : current (L.refs + 3 * i.val + j.val) = (r i).words j := by
      have hi := i.isLt
      have hj := j.isLt
      exact (keep _ (.inl (by omega))).trans (refsAt i j)
    obtain ⟨nowReady, resolve⟩ := transport L (r i) (ready i) (fun b h => keep b (.inl h))
    have refsFit : Fits w (L.refs + 3 * (i.val + 1)) := room.of_le (by
      have hi := i.isLt
      omega)
    have dstFit : Fits w (L.dest + 3 * (i.val + 1)) := room.of_le (by
      have hi := i.isLt
      omega)
    have idxFit : Fits w (i.val + 1) := room.of_le (by
      have hi := i.isLt
      omega)
    obtain ⟨next, aux', run, image⟩ :=
      step_exec L count i aux (r i) current inputAt nowReady refsFit dstFit idxFit
    let y := state L count (i.val + 1) aux' next
    refine ⟨y, shape.symm ▸ run, ⟨next, aux', rfl, ?_, ?_⟩, rfl⟩
    · intro j k done
      rw [image, resolve]
      by_cases same : j = i
      · subst j
        exact store_at _ _ _ k
      · have ne : j.val ≠ i.val := fun h => same (Fin.ext h)
        have hi : j.val < i.val := by
          change j.val < i.val + 1 at done
          omega
        have hcol := k.isLt
        rw [store_outside _ _ _ _ (.inl (by omega))]
        exact prior j k hi
    · intro b away
      rw [image, store_outside _ _ _ _ (by
        have hi := i.isLt
        omega)]
      exact keep b away
  have init : P 0 (initial L count mem) :=
    ⟨mem, fun _ => 0, rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  let loop := @ExecWithin.loop_count .exact 22 w count 23 index stop visit P fixed
  obtain ⟨y, run, final, _⟩ := loop step (x := initial L count mem) (Nat.zero_le _) init
  obtain ⟨mem', aux, shape, written, frame⟩ := final
  have memAt : y.mem = mem' := (congrArg Data.mem shape).trans rfl
  refine ⟨y, run.mono ?_, ?_, memAt.symm ▸ frame⟩
  · change count * 25 + 2 ≤ 25 * count + 2
    rw [Nat.mul_comm count]
  · rw [memAt]
    exact fun i j => written i j i.isLt

end Cslib.Circuits.Frontier.SixPartyLayout.NativeRefreshScatterSlab
