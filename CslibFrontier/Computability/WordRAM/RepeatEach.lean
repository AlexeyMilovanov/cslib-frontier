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
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Materialize a site flag at every numbered half of that site

A native cursor ranges over the site-major half indices. Its quotient by the number of halves
per site is the source flag index. A zero repetition count skips the loop entirely.
-/

public section

namespace Cslib.WordRAM.RepeatEach


private abbrev cursor : Fin 8 := 0
private abbrev stop : Fin 8 := 1
private abbrev source : Fin 8 := 2
private abbrev target : Fin 8 := 3
private abbrev span : Fin 8 := 4
private abbrev one : Fin 8 := 5
private abbrev addr : Fin 8 := 6
private abbrev flag : Fin 8 := 7

private def setup : Code .exact 8 := ram_exact[stop ← stop * span]

private def body : Code .exact 8 :=
  ram_exact[addr ← cursor / span; addr ← source + addr; flag ← *addr;
    addr ← target + cursor; *addr ← flag; cursor ← cursor + one]

/-- The native eight-register expansion computes the half count and scans the output. -/
def code : Code .exact 8 := .seq setup (.loop (.lt cursor stop) body)

/-- Public site flag, destination, and geometry registers. -/
@[expose] def initial (src dst sites halves : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![0, sites, src, dst, halves, 1, 0, 0], mem⟩

/-- Repeat each site flag at all its consecutive half positions. The source and output tapes
are disjoint, memory outside the output keeps its original contents, and all final registers,
source flags, and written halves fit in `w` bits. -/
theorem exec {w src dst sites halves : ℕ} (mem : ℕ → ℕ)
    (disjoint : src + sites ≤ dst ∨ dst + sites * halves ≤ src)
    (srcRoom : Fits w (src + sites)) (dstRoom : Fits w (dst + sites * halves))
    (hMem : ∀ j < sites, Fits w (mem (src + j))) (hHalves : Fits w halves) (h1 : Fits w 1) :
    ∃ y, ExecWithin w code (initial src dst sites halves mem) y (8 * (sites * halves) + 3) ∧
      (∀ k : Fin (sites * halves), y.mem (dst + k.val) = mem (src + k.val / halves)) ∧
      (∀ a, a < dst ∨ dst + sites * halves ≤ a → y.mem a = mem a) ∧
      (∀ i, Fits w (y.regs i)) ∧
      (∀ j < sites, Fits w (y.mem (src + j))) ∧
      (∀ k : Fin (sites * halves), Fits w (y.mem (dst + k.val))) := by
  let total := sites * halves
  let start := (initial src dst sites halves mem).set stop total
  have productFit : Fits w (sites * halves) := by fits
  have sitesAt : (initial src dst sites halves mem).regs stop = sites := rfl
  have spanAt : (initial src dst sites halves mem).regs span = halves := rfl
  have initialized : ExecWithin w setup (initial src dst sites halves mem) start 1 := by
    apply WP.execWithin
    wram_exec [setup, sitesAt, spanAt, productFit]
    rfl
  let P (j : ℕ) (x : Data 8) : Prop :=
    (x.regs stop = total ∧ x.regs source = src ∧ x.regs target = dst ∧
      x.regs span = halves ∧ x.regs one = 1 ∧ Fits w (x.regs addr) ∧ Fits w (x.regs flag)) ∧
    (∀ i < j, x.mem (dst + i) = mem (src + i / halves)) ∧
    ∀ a, ¬(dst ≤ a ∧ a < dst + j) → x.mem a = mem a
  have ready : P (start.regs cursor) start :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, fits_zero w, fits_zero w⟩,
      fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  have step (x : Data 8) (ok : P (x.regs cursor) x) (more : x.regs cursor < total) :
      ∃ y, ExecWithin w body x y 6 ∧ P (x.regs cursor + 1) y ∧
        y.regs cursor = x.regs cursor + 1 := by
    obtain ⟨⟨atStop, atSource, atTarget, atSpan, atOne, _, _⟩, previous, frame⟩ := ok
    let j := x.regs cursor
    have atCursor : x.regs cursor = j := rfl
    have positive : 0 < halves := Nat.pos_of_ne_zero fun h => by simp [total, h] at more
    have siteBound : j / halves < sites := (Nat.div_lt_iff_lt_mul positive).2 more
    have untouched : ¬ (dst ≤ src + j / halves ∧ src + j / halves < dst + j) := by
      intro inside
      rcases disjoint with low | high
      · exact (Nat.not_le_of_lt ((Nat.add_lt_add_left siteBound src).trans_le low)) inside.1
      · exact (Nat.not_lt_of_ge ((Nat.add_le_add_left more.le dst).trans
          (high.trans (Nat.le_add_right ..)))) inside.2
    have read : x.mem (src + j / halves) = mem (src + j / halves) := frame _ untouched
    have quotientFit : Fits w (j / halves) := srcRoom.of_le (by omega)
    have srcFit : Fits w (src + j / halves) := srcRoom.of_le (by omega)
    have dstFit : Fits w (dst + j) := dstRoom.of_le (by omega)
    have nextFit : Fits w (j + 1) := productFit.of_le (Nat.succ_le_of_lt more)
    obtain ⟨y, run, atNext, atAddr, atFlag, write⟩ : ∃ y, ExecWithin w body x y 6 ∧
        y.regs cursor = j + 1 ∧ y.regs addr = dst + j ∧ y.regs flag = mem (src + j / halves) ∧
        y.mem = Function.update x.mem (dst + j) (mem (src + j / halves)) := by
      apply WP.exists_execWithin
      wram_exec [body, atCursor, atSource, atTarget, atSpan, atOne, positive.ne', quotientFit,
        srcFit, dstFit, nextFit, read]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have keep (k : Fin 8) (hk : 1 ≤ k.val ∧ k.val ≤ 5) : y.regs k = x.regs k :=
      run.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => 1 ≤ k.val ∧ k.val ≤ 5)
        (by decide) k hk)
    obtain ⟨rows, outside⟩ := prefix_write_step previous frame write
    exact ⟨y, run, ⟨⟨(keep stop (by decide)).trans atStop, (keep source (by decide)).trans atSource,
      (keep target (by decide)).trans atTarget, (keep span (by decide)).trans atSpan,
      (keep one (by decide)).trans atOne, atAddr.symm ▸ dstFit,
      atFlag.symm ▸ hMem _ siteBound⟩, rows, outside⟩, atNext⟩
  obtain ⟨y, scan, ⟨⟨atStop, atSrc, atDst, atSpan, atOne, addrFit, flagFit⟩, values, frame⟩,
      atEnd⟩ :=
    ExecWithin.loop_count (x := start) (index := cursor) (limit := stop) P
      (fun _ ok => ok.1.1) step (Nat.zero_le _) ready
  refine ⟨y, (initialized.seq scan).mono
      (show 1 + ((total - 0) * (6 + 2) + 2) ≤ 8 * total + 3 from by omega),
    fun k => values k.val k.isLt, fun a outside => frame a (by omega),
    fun
      | ⟨0, _⟩ => atEnd.symm ▸ productFit
      | ⟨1, _⟩ => atStop.symm ▸ productFit
      | ⟨2, _⟩ => atSrc.symm ▸ srcRoom.of_le (Nat.le_add_right ..)
      | ⟨3, _⟩ => atDst.symm ▸ dstRoom.of_le (Nat.le_add_right ..)
      | ⟨4, _⟩ => atSpan.symm ▸ hHalves
      | ⟨5, _⟩ => atOne.symm ▸ h1
      | ⟨6, _⟩ => addrFit
      | ⟨7, _⟩ => flagFit,
    fun j hj => (frame (src + j) (by rcases disjoint with h | h <;> omega)).symm ▸ hMem j hj,
    fun k => (values k.val k.isLt).symm ▸ hMem _ ((Nat.div_lt_iff_lt_mul
      (Nat.pos_of_ne_zero fun h => Nat.not_lt_zero k.val (by simpa [h] using k.isLt))).2 k.isLt)⟩

end Cslib.WordRAM.RepeatEach
