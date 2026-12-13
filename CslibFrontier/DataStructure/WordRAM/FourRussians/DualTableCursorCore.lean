/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild
public import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildReloc
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Width

/-!
# Core Definitions & Initialization for `DualTableCursor` (`DualTableCursorCore`)

Implements the constant-size cursor register layout, state invariant, instruction-level code
constructors, width-blindness proofs, and `O(qTab)` initialization for incremental Four-Russians
shadow-bank construction on top of `CslibFrontier.Computability.WordRAM.FourRussians.TableBuild`.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.CursorLayout`,
  `Cslib.WordRAM.FourRussians.BankSpec.cursorRegCount`,
  `Cslib.DataStructure.WordRAM.FourRussians.CursorRegs`,
  `Cslib.DataStructure.WordRAM.FourRussians.CursorRegs.DisjointInputs`: cursor layout and
  injective register bundle (`env`, `8` scalar cursors, `3` temporaries, and `B.buildScr`
  scratch registers).
* `Cslib.WordRAM.FourRussians.BankSpec.tickCost`,
  `Cslib.WordRAM.FourRussians.BankSpec.totalTicks`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorTicksLeft`,
  `Cslib.DataStructure.WordRAM.FourRussians.CursorInv`: constant per-tick instruction budget,
  potential/remaining-tick measure, and cursor representation invariant.
* `Cslib.DataStructure.WordRAM.FourRussians.cursorInitCode`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorPhase0Code`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorPhase1SubCode`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorPhase1Aux`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorPhase1Code`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorDispatchCapAux`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorAdvanceCode`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorPhase2Code`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorTickCode`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorStepKCode`: cursor initialization, `3`-phase
  incremental builder (`phase 0` scratch header and `clearRangeCode` register clearing, `phase 1`
  one relocated step via `dispatchList`, `phase 2` one scratch zeroing step and `(t, k, x)`
  advance), and `k`-tick loop.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.cursorTicksLeft_sub_le`: per-sub-table tick measure
  bound.
* `Cslib.DataStructure.WordRAM.FourRussians.cursorInitCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorTickCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorStepKCode_not_readsWidth`: width-independence of
  the cursor programs.
* `Cslib.DataStructure.WordRAM.FourRussians.clearScrRegs_execBounded`,
  `Cslib.DataStructure.WordRAM.FourRussians.cursorInitCode_execBounded`: bounded scratch clearing
  and `O(qTab)` initialization into `CursorInv` within `B.totalTicks Lc Lf` remaining ticks.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §1. Cursor Layout, Register Bundle, & Time Constants -/

/-- Logical parameters for an incremental shadow-bank build targeting
`B.bank shadowBase w Lc Lf`. -/
structure CursorLayout where
  /-- Base address of the shadow bank `[shadowBase, shadowBase + B.extraWords Lc Lf)`. -/
  shadowBase : ℕ
  /-- Word width `w`. -/
  wordWidth : ℕ
  /-- Target capacity `Lc` for compatibility tables. -/
  lc : ℕ
  /-- Target capacity `Lf` for friendly tables. -/
  lf : ℕ

/-- Total number of dedicated cursor registers (shadow `env`, 8 scalar cursors, 3 temporaries, and
evaluator/pass-1 scratch `B.buildScr`). -/
@[expose] def _root_.Cslib.WordRAM.FourRussians.BankSpec.cursorRegCount {qTab : ℕ}
    (B : BankSpec qTab) : ℕ :=
  4 * qTab + 1 + 11 + B.buildScr

/-- Injective register assignment for the incremental shadow-bank cursor. -/
structure CursorRegs {qTab : ℕ} (B : BankSpec qTab) (r : ℕ) where
  /-- Underlying injective embedding into the Word-RAM register file. -/
  emb : Fin B.cursorRegCount ↪ Fin r

namespace CursorRegs

variable {qTab r : ℕ} {B : BankSpec qTab} (C : CursorRegs B r)

/-- Shadow bank environment registers `Fin (4 * qTab + 1) → Fin r`. -/
@[expose] def env (u : Fin (4 * qTab + 1)) : Fin r :=
  C.emb ⟨u.val, by
    have hu := u.isLt
    dsimp only [BankSpec.cursorRegCount]
    omega⟩

/-- Internal scalar cursor register accessor `Fin 11 → Fin r`. -/
@[expose] def scalar (j : Fin 11) : Fin r :=
  C.emb ⟨4 * qTab + 1 + j.val, by
    have hj := j.isLt
    dsimp only [BankSpec.cursorRegCount]
    omega⟩

/-- Current sub-table index `t`. -/
@[expose] def rT : Fin r := C.scalar 0
/-- Current prefix length `k`. -/
@[expose] def rK : Fin r := C.scalar 1
/-- Current prefix value `x < 2 ^ k`. -/
@[expose] def rX : Fin r := C.scalar 2
/-- Cached `2 ^ k`. -/
@[expose] def rPowK : Fin r := C.scalar 3
/-- Cached scratch slice length `2 ^ (B.cMax * (k + 1))`. -/
@[expose] def rScrLen : Fin r := C.scalar 4
/-- Current phase (`0`: init, `1`: step VM, `2`: clear scratch & advance). -/
@[expose] def rPhase : Fin r := C.scalar 5
/-- Current scratch word index being cleared in `phase = 2`. -/
@[expose] def rClearCur : Fin r := C.scalar 6
/-- Completion flag (`1` when all sub-tables are built, `0` otherwise). -/
@[expose] def rDone : Fin r := C.scalar 7
/-- Scratch temporary register 0. -/
@[expose] def rTmp0 : Fin r := C.scalar 8
/-- Scratch temporary register 1. -/
@[expose] def rTmp1 : Fin r := C.scalar 9
/-- Scratch temporary register 2. -/
@[expose] def rTmp2 : Fin r := C.scalar 10

/-- Shared pass-1 / evaluator scratch frame `Fin B.buildScr → Fin r`. -/
@[expose] def scr (j : Fin B.buildScr) : Fin r :=
  C.emb ⟨4 * qTab + 1 + 11 + j.val, by
    have hj := j.isLt
    dsimp only [BankSpec.cursorRegCount]
    omega⟩

/-- Predicate that all read-only input registers lie outside the cursor register image. -/
@[expose] def DisjointInputs (rShadowBase rLc rLf rW : Fin r) : Prop :=
  ∀ i : Fin B.cursorRegCount,
    C.emb i ≠ rShadowBase ∧ C.emb i ≠ rLc ∧ C.emb i ≠ rLf ∧ C.emb i ≠ rW

/-- `C.env` is injective. -/
theorem env_inj : Function.Injective C.env := fun a b h => by
  have := congrArg Fin.val (C.emb.injective h)
  exact Fin.ext this

/-- `C.scr` is injective. -/
theorem scr_inj : Function.Injective C.scr := fun a b h => by
  have := congrArg Fin.val (C.emb.injective h)
  exact Fin.ext (by
    dsimp only at this
    omega)

/-- Every environment register is distinct from every scratch register. -/
theorem env_ne_scr (u : Fin (4 * qTab + 1)) (j : Fin B.buildScr) :
    C.env u ≠ C.scr j := fun h => by
  have := congrArg Fin.val (C.emb.injective h)
  have hu := u.isLt
  dsimp only at this
  omega

/-- Distinct scalar register indices map to distinct registers. -/
theorem scalar_inj {i j : Fin 11} (hne : i ≠ j) :
    C.scalar i ≠ C.scalar j := fun h => by
  have := congrArg Fin.val (C.emb.injective h)
  exact hne (Fin.ext (by
    dsimp only at this
    omega))

/-- Every scalar cursor register is distinct from every environment register. -/
theorem scalar_ne_env (j : Fin 11) (u : Fin (4 * qTab + 1)) :
    C.scalar j ≠ C.env u := fun h => by
  have := congrArg Fin.val (C.emb.injective h)
  have hu := u.isLt
  dsimp only at this
  omega

/-- Every scalar cursor register is distinct from every scratch register. -/
theorem scalar_ne_scr (j : Fin 11) (k : Fin B.buildScr) :
    C.scalar j ≠ C.scr k := fun h => by
  have := congrArg Fin.val (C.emb.injective h)
  dsimp only at this
  omega

/-- Every environment register is disjoint from the cursor input registers. -/
theorem env_disjoint {rShadowBase rLc rLf rW : Fin r}
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (u : Fin (4 * qTab + 1)) :
    C.env u ≠ rShadowBase ∧ C.env u ≠ rLc ∧ C.env u ≠ rLf ∧ C.env u ≠ rW :=
  hdis _

/-- Every scratch register is disjoint from the cursor input registers. -/
theorem scr_disjoint {rShadowBase rLc rLf rW : Fin r}
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (j : Fin B.buildScr) :
    C.scr j ≠ rShadowBase ∧ C.scr j ≠ rLc ∧ C.scr j ≠ rLf ∧ C.scr j ≠ rW :=
  hdis _

/-- Every scalar cursor register is disjoint from the cursor input registers. -/
theorem scalar_disjoint {rShadowBase rLc rLf rW : Fin r}
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    (j : Fin 11) :
    C.scalar j ≠ rShadowBase ∧ C.scalar j ≠ rLc ∧ C.scalar j ≠ rLf ∧ C.scalar j ≠ rW :=
  hdis _

end CursorRegs

end Cslib.DataStructure.WordRAM.FourRussians

namespace Cslib.WordRAM.FourRussians

open Cslib.DataStructure.WordRAM.FourRussians

/-- Nominal constant per-tick instruction budget for `cursorTickCode B` (independent of `Lc`,
`Lf`, and `w`; execution-time proof is deferred to the tick-lowering module). -/
@[expose] def BankSpec.tickCost {qTab : ℕ} (B : BankSpec qTab) : ℕ :=
  6 * Finset.univ.sup (fun t : Fin qTab => (B.prog t).length) + 4 * qTab + B.buildScr + 64

/-- Total cursor ticks sufficient to complete `B.bank shadowBase w Lc Lf` from initialization. -/
@[expose] def BankSpec.totalTicks {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) : ℕ :=
  ∑ t : Fin qTab, 4 * 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (B.cMax * (B.cap Lc Lf t + 1))

end Cslib.WordRAM.FourRussians

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.FourRussians

/-! ## §2. Cursor State Invariant (`CursorInv`) & Code Constructors -/

private theorem phase_rem_bound {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ)
    {t : Fin qTab} {k : ℕ} (hk : k ≤ B.cap Lc Lf t) :
    2 * 2 ^ (B.cMax * (k + 1)) + 2 ≤ 4 * 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) := by
  have hpow : 2 ^ (B.cMax * (k + 1)) ≤ 2 ^ (B.cMax * (B.cap Lc Lf t + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  have h1 : 1 ≤ 2 ^ (B.cMax * (k + 1)) := Nat.one_le_two_pow
  omega

/-- Abstract remaining ticks from cursor state `(t, k, x, phase, remEval, clearCur)` at
capacities `(Lc, Lf)`. -/
@[expose] def cursorTicksLeft {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | t, k, x, phase, remEval, clearCur =>
    if hdone : qTab ≤ t then 0
    else
      let tf : Fin qTab := ⟨t, Nat.lt_of_not_le hdone⟩
      let curEntry :=
        if phase = 0 then 1 + (2 ^ (B.cMax * (k + 1)) + 1) + 2 ^ (B.cMax * (k + 1))
        else if phase = 1 then (remEval + 1) + 2 ^ (B.cMax * (k + 1))
        else 2 ^ (B.cMax * (k + 1)) - clearCur
      let remSameK :=
        (2 ^ k - 1 - x) * (2 * 2 ^ (B.cMax * (k + 1)) + 2)
      let remSameT :=
        ∑ k' ∈ Finset.Ioo k (B.cap Lc Lf tf + 1),
          2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2)
      let remLaterT :=
        ∑ s : Fin qTab, if t < s.val then
          4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)) else 0
      curEntry + remSameK + remSameT + remLaterT

/-- Sum of per-entry tick bounds for a single sub-table is at most the `totalTicks` summand. -/
theorem cursorTicksLeft_sub_le {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) (s : Fin qTab) :
    1 + (2 ^ (B.cMax * (0 + 1)) + 1) + 2 ^ (B.cMax * (0 + 1)) +
      (2 ^ 0 - 1 - 0) * (2 * 2 ^ (B.cMax * (0 + 1)) + 2) +
      ∑ k' ∈ Finset.Ioo 0 (B.cap Lc Lf s + 1), 2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2) ≤
      4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)) := by
  have hcur : 1 + (2 ^ (B.cMax * (0 + 1)) + 1) + 2 ^ (B.cMax * (0 + 1)) +
      (2 ^ 0 - 1 - 0) * (2 * 2 ^ (B.cMax * (0 + 1)) + 2) =
      2 ^ 0 * (2 * 2 ^ (B.cMax * (0 + 1)) + 2) := by
    simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    omega
  have herase : Finset.Ioo 0 (B.cap Lc Lf s + 1) =
      (Finset.range (B.cap Lc Lf s + 1)).erase 0 := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_range]
    omega
  have h0 : 0 ∈ Finset.range (B.cap Lc Lf s + 1) := Finset.mem_range.mpr (by omega)
  have hsum : ∑ k' ∈ Finset.range (B.cap Lc Lf s + 1),
      2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2) ≤
      4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)) := by
    calc ∑ k' ∈ Finset.range (B.cap Lc Lf s + 1), 2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2)
        ≤ ∑ k' ∈ Finset.range (B.cap Lc Lf s + 1),
            2 ^ k' * (4 * 2 ^ (B.cMax * (B.cap Lc Lf s + 1))) :=
          Finset.sum_le_sum fun k' hk' => Nat.mul_le_mul_left _
            (phase_rem_bound B Lc Lf (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')))
      _ = (∑ k' ∈ Finset.range (B.cap Lc Lf s + 1), 2 ^ k') *
            (4 * 2 ^ (B.cMax * (B.cap Lc Lf s + 1))) := by rw [← Finset.sum_mul]
      _ ≤ 2 ^ (B.cap Lc Lf s + 1) * (4 * 2 ^ (B.cMax * (B.cap Lc Lf s + 1))) := by
          refine Nat.mul_le_mul_right _ ?_
          have hpow : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i ≤ 2 ^ n := fun n => by
            induction n with
            | zero => exact Nat.zero_le _
            | succ n ih =>
              rw [Finset.sum_range_succ, Nat.pow_succ]
              omega
          exact hpow (B.cap Lc Lf s + 1)
      _ = 4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1)) := by ring
  rw [hcur, herase, Finset.add_sum_erase _
    (fun k' => 2 ^ k' * (2 * 2 ^ (B.cMax * (k' + 1)) + 2)) h0]
  exact hsum

private theorem cursorTicksLeft_init {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) (hq : 0 < qTab) :
    cursorTicksLeft B Lc Lf 0 0 0 0 0 0 ≤ B.totalTicks Lc Lf := by
  dsimp only [cursorTicksLeft, BankSpec.totalTicks]
  simp only [Nat.not_le_of_gt hq, ↓reduceDIte, ↓reduceIte]
  let t0 : Fin qTab := ⟨0, hq⟩
  let f : Fin qTab → ℕ := fun s =>
    4 * 2 ^ (B.cap Lc Lf s + 1) * 2 ^ (B.cMax * (B.cap Lc Lf s + 1))
  have hsplit : ∑ s : Fin qTab, (if 0 < s.val then f s else 0) + f t0 = ∑ s : Fin qTab, f s := by
    have hs : ∑ s ∈ Finset.univ.erase t0, (if 0 < s.val then f s else 0) =
        ∑ s ∈ Finset.univ.erase t0, f s := Finset.sum_congr rfl fun s hs => by
      exact ite_eq_left_iff.mpr fun hle =>
        absurd (Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)) hle
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t0),
      ← Finset.add_sum_erase Finset.univ (fun s => if 0 < s.val then f s else 0)
        (Finset.mem_univ t0), hs]
    simp only [t0, Nat.lt_irrefl, ↓reduceIte, zero_add, Nat.add_comm]
  calc _ ≤ f t0 + ∑ s : Fin qTab, (if 0 < s.val then f s else 0) :=
          Nat.add_le_add_right (cursorTicksLeft_sub_le B Lc Lf t0) _
    _ = ∑ s : Fin qTab, f s := (add_comm _ _).trans hsplit

/-- Representation invariant for an in-progress or completed incremental shadow-bank build at
layout `L = ⟨shadowBase, w, Lc, Lf⟩`. -/
@[expose] def CursorInv {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) (L : CursorLayout) (initMem : ℕ → ℕ)
    (ticksLeft : ℕ) (d : Data r) : Prop :=
  let sb := L.shadowBase
  let w := L.wordWidth
  let Lc := L.lc
  let Lf := L.lf
  let scrBase := sb + B.tableWords Lc Lf
  d.Bounded w ∧
  d.regs rShadowBase = sb ∧ d.regs rLc = Lc ∧ d.regs rLf = Lf ∧ d.regs rW = w ∧
  d.regs ∘ C.env = (B.bank sb w Lc Lf).env ∧
  (∀ a, a < sb ∨ sb + B.extraWords Lc Lf ≤ a → d.mem a = initMem a) ∧
  ((d.regs C.rDone = 1 ∧ ticksLeft = 0 ∧ (B.bank sb w Lc Lf).Rep d.mem ∧
      ∀ a, scrBase ≤ a → a < sb + B.extraWords Lc Lf → d.mem a = 0) ∨
   (d.regs C.rDone = 0 ∧ ∃ (t : Fin qTab) (k xVal phase remEval clearCur : ℕ),
      d.regs C.rT = t.val ∧ d.regs C.rK = k ∧ d.regs C.rX = xVal ∧
      d.regs C.rPowK = 2 ^ k ∧ d.regs C.rScrLen = 2 ^ (B.cMax * (k + 1)) ∧
      d.regs C.rPhase = phase ∧ d.regs C.rClearCur = clearCur ∧
      k ≤ B.cap Lc Lf t ∧ ∃ (hx_lt : xVal < 2 ^ k),
      ticksLeft = cursorTicksLeft B Lc Lf t.val k xVal phase remEval clearCur ∧
      (∀ s : Fin qTab, s.val < t.val →
        ∀ k' (x' : Fin (2 ^ k')), k' ≤ B.cap Lc Lf s →
          d.mem (sb + B.tableOffset Lc Lf s + prefixIndex k' x'.val) = B.subOps s k' x') ∧
      (∀ k' (x' : Fin (2 ^ k')), k' < k →
        d.mem (sb + B.tableOffset Lc Lf t + prefixIndex k' x'.val) = B.subOps t k' x') ∧
      (∀ x' (hx' : x' < xVal),
        d.mem (sb + B.tableOffset Lc Lf t + prefixIndex k x') =
          B.subOps t k ⟨x', hx'.trans hx_lt⟩) ∧
      ((phase = 0 ∧ ∀ a, scrBase ≤ a → a < sb + B.extraWords Lc Lf → d.mem a = 0) ∨
       (phase = 1 ∧ ∃ (evalD : Data (B.nRegs t)) (pc : ℕ),
          let emb := C.scr ∘ bankEmb B t
          evalD.Bounded (B.cMax * (k + 1)) ∧ pc < (B.prog t).length ∧
          remEval ≤ 2 ^ (B.cMax * (k + 1)) ∧
          d.regs (emb (Fin.natAdd (B.nRegs t) 0)) = pc ∧
          d.regs (emb (Fin.natAdd (B.nRegs t) 1)) = 0 ∧
          (∀ j : Fin (B.nRegs t), d.regs (emb (Fin.castAdd 16 j)) = evalD.regs j) ∧
          (∀ a < 2 ^ (B.cMax * (k + 1)), d.mem (scrBase + a) = evalD.mem a) ∧
          (∀ a, scrBase + 2 ^ (B.cMax * (k + 1)) ≤ a → a < sb + B.extraWords Lc Lf → d.mem a = 0) ∧
          ∃ finalS, Runs (B.cMax * (k + 1)) (B.prog t) ⟨pc, evalD⟩ finalS remEval ∧
            step (B.cMax * (k + 1)) (B.prog t) finalS =
              .halt (B.subOps t k ⟨xVal, hx_lt⟩)) ∨
       (phase = 2 ∧ clearCur < 2 ^ (B.cMax * (k + 1)) ∧
          d.mem (sb + B.tableOffset Lc Lf t + prefixIndex k xVal) =
            B.subOps t k ⟨xVal, hx_lt⟩ ∧
          (∀ a < clearCur, d.mem (scrBase + a) = 0) ∧
          ∀ a, scrBase + 2 ^ (B.cMax * (k + 1)) ≤ a →
            a < sb + B.extraWords Lc Lf → d.mem a = 0))))

/-! ## §3. Cursor Code Constructors (`cursorInitCode`, `cursorTickCode`, `cursorStepKCode`) -/

/-- Initialize cursor `env` via `buildBankPass1Code` and reset cursor scalars in `O(qTab)` steps
without reading machine word width. -/
@[expose] def cursorInitCode {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) : Code .standard r :=
  .seq (buildBankPass1Code B C.env rShadowBase rLc rLf rW C.scr)
    (.seq (.op (.const C.rT 0))
      (.seq (.op (.const C.rK 0))
        (.seq (.op (.const C.rX 0))
          (.seq (.op (.const C.rPowK 1))
            (.seq (.op (.const C.rScrLen (if qTab = 0 then 0 else 2 ^ B.cMax)))
              (.seq (.op (.const C.rPhase 0))
                (.seq (.op (.const C.rClearCur 0))
                  (.op (.const C.rDone (if qTab = 0 then 1 else 0))))))))))

/-- Phase-0 tick: write `[2, k, x]` to `[scrBase, scrBase + 1, scrBase + 2]`, clear evaluator
scratch registers, and set `phase := 1`. -/
@[expose] def cursorPhase0Code {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r) :
    Code .standard r :=
  let rScr := C.rTmp0
  let rAddr := C.rTmp1
  let rVal := C.rTmp2
  let eEnd := C.env ⟨4 * qTab, by omega⟩
  .seq (.op (.copy rScr eEnd))
    (.seq (.op (.const rVal 2))
      (.seq (.op (.store rScr rVal))
        (.seq (.op (.const rVal 1))
          (.seq (.op (.bin .add rAddr rScr rVal))
            (.seq (.op (.store rAddr C.rK))
              (.seq (.op (.bin .add rAddr rAddr rVal))
                (.seq (.op (.store rAddr C.rX))
                  (.seq (.op (.const rAddr 0))
                    (.seq (.op (.const rVal 0))
                      (.seq (.op (.const rScr 0))
                        (.seq ((clearRangeCode (B := .standard) (N := B.buildScr) 0 B.buildScr
                            (Nat.zero_add _).le).rename C.scr)
                          (.op (.const C.rPhase 1)))))))))))))

/-- Sub-table `t` step inside phase 1: run 1 relocated step of `B.prog t` and store `out` to
`shadowTabBase_t + powK + x` upon halt (switching to `phase := 2`). -/
@[expose] def cursorPhase1SubCode {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (t : Fin qTab) : Code .standard r :=
  let emb : Fin (B.nRegs t + 16) → Fin r := C.scr ∘ bankEmb B t
  let lift : Fin (B.nRegs t + 5) → Fin r := emb ∘ Fin.castAdd 11
  let stepCode : Code .standard (B.nRegs t + 5) :=
    expandCode (relocateEvalOp (B.nRegs t)) (Fin.castAdd 2) (dispatchList 0 (B.prog t))
  let rHalted := emb (Fin.natAdd (B.nRegs t) 1)
  let rOut := emb (Fin.natAdd (B.nRegs t) 2)
  let rScrBase := emb (Fin.natAdd (B.nRegs t) 3)
  let rAddr := emb (Fin.natAdd (B.nRegs t) 4)
  let rOne := emb (Fin.natAdd (B.nRegs t) 5)
  let eTab := C.env ⟨4 * t.val + 0, by omega⟩
  let eEnd := C.env ⟨4 * qTab, by omega⟩
  .seq (.op (.copy rScrBase eEnd))
    (.seq (.op (.const rAddr 0))
      (.seq (stepCode.rename lift)
        (.seq (.op (.const rOne 1))
          (.branch (.eq rHalted rOne)
            (.seq (.op (.bin .add rAddr eTab C.rPowK))
              (.seq (.op (.bin .add rAddr rAddr C.rX))
                (.seq (.op (.store rAddr rOut))
                  (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rPhase 2))))))
            .skip))))

/-- Dispatch on `C.rT` across `0 ≤ m < qTab` to run one phase-1 step for `B.prog t`. -/
@[expose] def cursorPhase1Aux {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r) :
    (m : ℕ) → m ≤ qTab → Code .standard r
  | 0, _ => .skip
  | m + 1, hm =>
    .seq (.op (.const C.rTmp0 m))
      (.branch (.eq C.rT C.rTmp0)
        (cursorPhase1SubCode B C ⟨m, hm⟩)
        (cursorPhase1Aux B C m (by omega)))

/-- Phase-1 tick: dispatch on `C.rT` across all `qTab` sub-tables. -/
@[expose] def cursorPhase1Code {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r) :
    Code .standard r :=
  cursorPhase1Aux B C qTab le_rfl

/-- Dispatch on `C.rT` across `0 ≤ m < qTab` to compute `B.cap Lc Lf t` into `rDst`. -/
@[expose] def cursorDispatchCapAux {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf rDst rCmp rT1 rT2 : Fin r) : (m : ℕ) → m ≤ qTab → Code .standard r
  | 0, _ => .skip
  | m + 1, hm =>
    .seq (.op (.const rCmp m))
      (.branch (.eq C.rT rCmp)
        (bankCapCode B ⟨m, hm⟩ rDst rLc rLf rT1 rT2)
        (cursorDispatchCapAux B C rLc rLf rDst rCmp rT1 rT2 m (by omega)))

/-- Advance `(t, k, x, powK, scrLen, done)` after clearing the entire scratch slice
`[0, scrLen)`. -/
@[expose] def cursorAdvanceCode {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) : Code .standard r :=
  let rOne := C.rTmp0
  let rCap := C.rTmp1
  let rTmp := C.rTmp2
  let rS0 := C.scr ⟨0, by
    dsimp only [BankSpec.buildScr]
    omega⟩
  let rS1 := C.scr ⟨1, by
    dsimp only [BankSpec.buildScr]
    omega⟩
  .seq (.op (.const C.rClearCur 0))
    (.seq (.op (.const C.rPhase 0))
      (.seq (.op (.const rOne 1))
        (.seq (.op (.bin .add C.rX C.rX rOne))
          (.branch (.lt C.rX C.rPowK) .skip
            (.seq (.op (.const C.rX 0))
              (.seq (cursorDispatchCapAux B C rLc rLf rCap rTmp rS0 rS1 qTab le_rfl)
                (.branch (.lt C.rK rCap)
                  (.seq (.op (.bin .add C.rK C.rK rOne))
                    (.seq (.op (.const rTmp 2))
                      (.seq (.op (.bin .mul C.rPowK C.rPowK rTmp))
                        (.seq (.op (.const rTmp (2 ^ B.cMax)))
                          (.op (.bin .mul C.rScrLen C.rScrLen rTmp))))))
                  (.seq (.op (.const C.rK 0))
                    (.seq (.op (.const C.rPowK 1))
                      (.seq (.op (.const C.rScrLen (2 ^ B.cMax)))
                        (.seq (.op (.bin .add C.rT C.rT rOne))
                          (.seq (.op (.const rTmp qTab))
                            (.branch (.lt C.rT rTmp) .skip (.op (.const C.rDone 1)))))))))))))))

/-- Phase-2 tick: store `0` at `scrBase + clearCur`, increment `clearCur`, and advance `(t, k, x)`
when `clearCur == scrLen`. -/
@[expose] def cursorPhase2Code {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) : Code .standard r :=
  let rAddr := C.rTmp0
  let rZero := C.rTmp1
  let rOne := C.rTmp2
  let eEnd := C.env ⟨4 * qTab, by omega⟩
  .seq (.op (.bin .add rAddr eEnd C.rClearCur))
    (.seq (.op (.const rZero 0))
      (.seq (.op (.store rAddr rZero))
        (.seq (.op (.const rOne 1))
          (.seq (.op (.bin .add C.rClearCur C.rClearCur rOne))
            (.branch (.lt C.rClearCur C.rScrLen) .skip (cursorAdvanceCode B C rLc rLf))))))

/-- Single incremental cursor tick (targeting `≤ B.tickCost` instructions, independent of `Lc`,
`Lf`, and `w`; width-blindness is proved below). -/
@[expose] def cursorTickCode {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) : Code .standard r :=
  .seq (.op (.const C.rTmp0 1))
    (.branch (.lt C.rDone C.rTmp0)
      (.seq (.op (.const C.rTmp0 0))
        (.branch (.eq C.rPhase C.rTmp0)
          (cursorPhase0Code B C)
          (.seq (.op (.const C.rTmp0 1))
            (.branch (.eq C.rPhase C.rTmp0)
              (cursorPhase1Code B C)
              (cursorPhase2Code B C rLc rLf)))))
      .skip)

/-- Run `rSteps` incremental cursor ticks (targeting `O(rSteps)` instructions; width-blindness is
proved below). -/
@[expose] def cursorStepKCode {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf rSteps rIter rOne : Fin r) : Code .standard r :=
  .seq (.op (.const rIter 0))
    (.seq (.op (.const rOne 1))
      (.loop (.lt rIter rSteps)
        (.seq (cursorTickCode B C rLc rLf) (.op (.bin .add rIter rIter rOne)))))

/-! ## §4. Width-Blindness & Initialization Proofs -/

private theorem cursorPhase1Aux_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (m : ℕ) (hm : m ≤ qTab) :
    ¬(cursorPhase1Aux B C m hm).ReadsWidth := by
  induction m with
  | zero => exact id
  | succ m ih =>
    have hsub : ¬(cursorPhase1SubCode B C ⟨m, hm⟩).ReadsWidth := by
      have hexp := expandCode_not_readsWidth (liftReg := Fin.castAdd 2)
        (fun _ => relocateEvalOp_not_readsWidth) (dispatchList_not_readsWidth (B.hnw ⟨m, hm⟩))
      simpa only [cursorPhase1SubCode, Code.readsWidth_rename, Code.ReadsWidth,
        Op.ReadsWidth, Op.bin, reduceCtorEq, false_or, or_false] using hexp
    simp only [cursorPhase1Aux, Code.ReadsWidth, Op.ReadsWidth, not_or]
    exact ⟨id, hsub, ih (by omega)⟩

private theorem cursorDispatchCapAux_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (rLc rLf rDst rCmp rT1 rT2 : Fin r) (m : ℕ) (hm : m ≤ qTab) :
    ¬(cursorDispatchCapAux B C rLc rLf rDst rCmp rT1 rT2 m hm).ReadsWidth := by
  induction m with
  | zero => exact id
  | succ m ih =>
    simp only [cursorDispatchCapAux, Code.ReadsWidth, Op.ReadsWidth, not_or]
    exact ⟨id, bankCapCode_not_readsWidth B ⟨m, hm⟩ _ _ _ _ _, ih (by omega)⟩

/-- `cursorInitCode` does not read the machine word width. -/
theorem cursorInitCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rShadowBase rLc rLf rW : Fin r) :
    ¬(cursorInitCode B C rShadowBase rLc rLf rW).ReadsWidth := by
  simp only [cursorInitCode, Code.ReadsWidth, Op.ReadsWidth, not_or]
  exact ⟨buildBankPass1Code_not_readsWidth B C.env rShadowBase rLc rLf rW C.scr,
    id, id, id, id, id, id, id, id⟩

/-- `cursorTickCode` does not read the machine word width. -/
theorem cursorTickCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf : Fin r) : ¬(cursorTickCode B C rLc rLf).ReadsWidth := by
  have hp0 : ¬(cursorPhase0Code B C).ReadsWidth := by
    have hclr := (Code.readsWidth_rename C.scr
      (clearRangeCode (B := .standard) (N := B.buildScr) 0 B.buildScr (Nat.zero_add _).le)).not.mpr
      (clearRangeCode_not_readsWidth 0 B.buildScr (Nat.zero_add _).le)
    simp only [cursorPhase0Code, Code.ReadsWidth, Op.ReadsWidth, Op.bin, reduceCtorEq, not_or]
    repeat first | exact id | exact hclr | constructor
  have hp2 : ¬(cursorPhase2Code B C rLc rLf).ReadsWidth := by
    simp only [cursorPhase2Code, cursorAdvanceCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin,
      reduceCtorEq, not_or]
    repeat first
      | exact id
      | exact cursorDispatchCapAux_not_readsWidth B C rLc rLf _ _ _ _ qTab le_rfl
      | constructor
  simp only [cursorTickCode, cursorPhase1Code, Code.ReadsWidth, Op.ReadsWidth, not_or,
    not_false_eq_true, true_and, and_true]
  exact ⟨hp0, cursorPhase1Aux_not_readsWidth B C qTab le_rfl, hp2⟩

/-- `cursorStepKCode` does not read the machine word width. -/
theorem cursorStepKCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (rLc rLf rSteps rIter rOne : Fin r) :
    ¬(cursorStepKCode B C rLc rLf rSteps rIter rOne).ReadsWidth := by
  simp only [cursorStepKCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, reduceCtorEq, not_or]
  exact ⟨id, id, cursorTickCode_not_readsWidth B C rLc rLf, id⟩

/-- Bounded execution of `(clearRangeCode (N := B.buildScr) 0 B.buildScr _).rename C.scr`,
zeroing all `B.buildScr` scratch registers. -/
theorem clearScrRegs_execBounded {qTab r w L : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (x : Data r) :
    ∃ y, ExecBounded w L
        ((clearRangeCode (B := .standard) (N := B.buildScr) 0 B.buildScr
          (Nat.zero_add _).le).rename C.scr)
        x y B.buildScr ∧
      y.mem = x.mem ∧ (∀ j : Fin B.buildScr, y.regs (C.scr j) = 0) ∧
      ∀ reg, (∀ j : Fin B.buildScr, C.scr j ≠ reg) → y.regs reg = x.regs reg := by
  obtain ⟨y₀, hy₀, hm₀, _, hzero⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := L) (N := B.buildScr) 0 B.buildScr
      (Nat.zero_add _).le (x.comap C.scr)
  exact ⟨y₀.extend C.scr x, hy₀.rename C.scr_inj,
    (Data.extend_mem C.scr y₀ x).trans hm₀,
    fun j => (congrArg (fun d => d.regs j) (Data.comap_extend C.scr_inj y₀ x)).trans
      (hzero j (Nat.zero_le _) (by omega)),
    fun reg hreg => Data.extend_regs_of_forall_ne y₀ x reg fun j h => hreg j h⟩

private def setCursorInitScalars {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (scrLenVal doneVal : ℕ) (z : Data r) : Data r :=
  (((((((z.set C.rT 0).set C.rK 0).set C.rX 0).set C.rPowK 1).set
    C.rScrLen scrLenVal).set C.rPhase 0).set C.rClearCur 0).set C.rDone doneVal

private theorem setCursorInitScalars_execBounded {qTab r w L : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (scrLenVal doneVal : ℕ) (z : Data r)
    (h1 : Fits w 1) (hs : Fits w scrLenVal) (hd : Fits w doneVal) :
    ExecBounded (B := .standard) w L
      (.seq (.op (.const C.rT 0))
        (.seq (.op (.const C.rK 0))
          (.seq (.op (.const C.rX 0))
            (.seq (.op (.const C.rPowK 1))
              (.seq (.op (.const C.rScrLen scrLenVal))
                (.seq (.op (.const C.rPhase 0))
                  (.seq (.op (.const C.rClearCur 0)) (.op (.const C.rDone doneVal)))))))))
      z (setCursorInitScalars B C scrLenVal doneVal z) 8 :=
  (ExecBounded.const (B := .standard) (fits_zero w)).seq <|
    (ExecBounded.const (B := .standard) (fits_zero w)).seq <|
    (ExecBounded.const (B := .standard) (fits_zero w)).seq <|
    (ExecBounded.const (B := .standard) h1).seq <|
    (ExecBounded.const (B := .standard) hs).seq <|
    (ExecBounded.const (B := .standard) (fits_zero w)).seq <|
    (ExecBounded.const (B := .standard) (fits_zero w)).seq (ExecBounded.const (B := .standard) hd)

private theorem setCursorInitScalars_regs {qTab r : ℕ} (B : BankSpec qTab) (C : CursorRegs B r)
    (scrLenVal doneVal : ℕ) (z : Data r) :
    let y := setCursorInitScalars B C scrLenVal doneVal z
    y.regs C.rT = 0 ∧ y.regs C.rK = 0 ∧ y.regs C.rX = 0 ∧ y.regs C.rPowK = 1 ∧
      y.regs C.rScrLen = scrLenVal ∧ y.regs C.rPhase = 0 ∧ y.regs C.rClearCur = 0 ∧
      y.regs C.rDone = doneVal ∧
      ∀ reg, (∀ j : Fin 11, C.scalar j ≠ reg) → y.regs reg = z.regs reg := by
  have hu : ∀ {a b : Fin 11} {f : Fin r → ℕ} {v : ℕ}, a ≠ b →
      Function.update f (C.scalar a) v (C.scalar b) = f (C.scalar b) :=
    fun {a b f v} h => Function.update_of_ne (f := f) (v := v) (C.scalar_inj h).symm
  simp only [setCursorInitScalars, Data.set_regs, CursorRegs.rT, CursorRegs.rK, CursorRegs.rX,
    CursorRegs.rPowK, CursorRegs.rScrLen, CursorRegs.rPhase, CursorRegs.rClearCur, CursorRegs.rDone]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Function.update_self .., fun reg hreg => ?_⟩
  all_goals
    try
      repeat rw [hu (by decide)]
      exact Function.update_self ..
  have hupd : ∀ (j : Fin 11) (f : Fin r → ℕ) (v : ℕ),
      Function.update f (C.scalar j) v reg = f reg := fun j f v =>
    Function.update_of_ne (f := f) (v := v) (hreg j).symm
  simp only [hupd]

/-- Execute `cursorInitCode` in `O(qTab)` steps, establishing `CursorInv` with remaining ticks
`≤ B.totalTicks Lc Lf` while leaving all memory unchanged. -/
theorem cursorInitCode_execBounded {qTab r w L shadowBase Lc Lf : ℕ} (B : BankSpec qTab)
    (C : CursorRegs B r) (rShadowBase rLc rLf rW : Fin r)
    (hw0 : B.w₀ ≤ w)
    (hfit_tot : Fits w (shadowBase + B.tableWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hdis : C.DisjointInputs rShadowBase rLc rLf rW)
    {x : Data r} (hx : x.Bounded w) (hx_sb : x.regs rShadowBase = shadowBase)
    (hx_lc : x.regs rLc = Lc) (hx_lf : x.regs rLf = Lf) (hx_w : x.regs rW = w)
    (hzero : ∀ a, shadowBase + B.tableWords Lc Lf ≤ a → a < shadowBase + B.extraWords Lc Lf →
      x.mem a = 0) :
    ∃ y ticksLeft,
      ExecBounded w L (cursorInitCode B C rShadowBase rLc rLf rW) x y (13 * qTab + 11) ∧
      y.mem = x.mem ∧
      ticksLeft ≤ B.totalTicks Lc Lf ∧
      CursorInv B C rShadowBase rLc rLf rW ⟨shadowBase, w, Lc, Lf⟩ x.mem ticksLeft y ∧
      ∀ reg, (∀ i, C.emb i ≠ reg) → y.regs reg = x.regs reg := by
  have hw : 1 ≤ w := (B.hr1.trans_lt B.hrw).le.trans hw0
  have hf1 : Fits w 1 := fits_one (by omega)
  let scrLenVal := if qTab = 0 then 0 else 2 ^ B.cMax
  let doneVal := if qTab = 0 then 1 else 0
  have hfScr : Fits w scrLenVal := by
    by_cases hq : qTab = 0
    · simp only [scrLenVal, hq, ↓reduceIte, fits_zero w]
    · simp only [scrLenVal, hq, ↓reduceIte]
      exact Nat.pow_lt_pow_right one_lt_two
        ((Nat.le_mul_of_pos_right B.cMax (Nat.succ_pos _)).trans_lt
          (hcap ⟨0, Nat.pos_of_ne_zero hq⟩))
  have hfDone : Fits w doneVal := by
    by_cases hq : qTab = 0
    · simp only [doneVal, hq, ↓reduceIte, hf1]
    · simp only [doneVal, hq, ↓reduceIte, fits_zero w]
  obtain ⟨z, hz, hz_mem, hz_env, hz_pres⟩ :=
    buildBankPass1_execBounded (L := L) B C.env rShadowBase rLc rLf rW C.scr
      hw0 hfit_tot hcap C.env_inj C.scr_inj C.env_ne_scr
      (fun u => C.env_disjoint hdis u) (fun j => C.scr_disjoint hdis j)
      hx_sb hx_lc hx_lf hx_w
  let y := setCursorInitScalars B C scrLenVal doneVal z
  have hy_ex : ExecBounded w L (cursorInitCode B C rShadowBase rLc rLf rW) x y (13 * qTab + 11) :=
    (hz.seq (setCursorInitScalars_execBounded B C scrLenVal doneVal z hf1 hfScr hfDone)).mono
      (by omega)
  obtain ⟨ht, hk, hx_r, hpowK, hscrLen, hph, hcc, hdn, hother⟩ :=
    setCursorInitScalars_regs B C scrLenVal doneVal z
  have hpres : ∀ reg, (∀ i, C.emb i ≠ reg) → y.regs reg = x.regs reg := fun reg hr => by
    rw [hother reg (fun j => hr _), hz_pres reg (fun u => hr _) (fun j => hr _)]
  have hsb : ∀ i, C.emb i ≠ rShadowBase := fun i => match hdis i with | ⟨h, _, _, _⟩ => h
  have hlc : ∀ i, C.emb i ≠ rLc := fun i => match hdis i with | ⟨_, h, _, _⟩ => h
  have hlf : ∀ i, C.emb i ≠ rLf := fun i => match hdis i with | ⟨_, _, h, _⟩ => h
  have hwi : ∀ i, C.emb i ≠ rW := fun i => match hdis i with | ⟨_, _, _, h⟩ => h
  refine ⟨y, if qTab = 0 then 0 else cursorTicksLeft B Lc Lf 0 0 0 0 0 0, hy_ex, hz_mem, ?_,
    ⟨hy_ex.bounded hx, (hpres _ hsb).trans hx_sb, (hpres _ hlc).trans hx_lc,
      (hpres _ hlf).trans hx_lf, (hpres _ hwi).trans hx_w,
      funext fun u => (hother _ fun j => C.scalar_ne_env j u).trans (congrFun hz_env u),
      fun _ _ => hz_mem ▸ rfl, ?_⟩, hpres⟩
  · split_ifs with hq
    · exact Nat.zero_le _
    · exact cursorTicksLeft_init B Lc Lf (Nat.pos_of_ne_zero hq)
  · by_cases hq : qTab = 0
    · exact Or.inl ⟨hdn.trans (by simp only [doneVal, hq, ↓reduceIte]),
        by simp only [hq, ↓reduceIte], fun t => absurd t.isLt (by omega),
        fun a ha1 ha2 => hz_mem ▸ hzero a ha1 ha2⟩
    · exact Or.inr ⟨hdn.trans (by simp only [doneVal, hq, ↓reduceIte]),
        ⟨0, Nat.pos_of_ne_zero hq⟩, 0, 0, 0, 0, 0, ht, hk, hx_r, hpowK,
        hscrLen.trans (by simp only [scrLenVal, hq, ↓reduceIte, zero_add, mul_one]), hph, hcc,
        Nat.zero_le _,
        Nat.one_pos, by simp only [hq, ↓reduceIte], fun s hs => absurd hs (Nat.not_lt_zero _),
        fun _ _ hk' => absurd hk' (Nat.not_lt_zero _), fun _ hx0 => absurd hx0 (Nat.not_lt_zero _),
        Or.inl ⟨rfl, fun a ha1 ha2 => hz_mem ▸ hzero a ha1 ha2⟩⟩

end Cslib.DataStructure.WordRAM.FourRussians
