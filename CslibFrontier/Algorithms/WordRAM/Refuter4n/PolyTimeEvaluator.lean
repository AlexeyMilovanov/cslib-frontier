/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.Evaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.WordRAM.BoundedExecReplay
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.MemoryWindow
import CslibFrontier.Computability.WordRAM.OfTuring
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.WramOmega

/-!
# Polynomial-time framed Word-RAM evaluators from multi-tape Turing machines

This module resolves the polynomial-time evaluator adapter of issue `#4322` (Milestone 4): any
polynomial-time Boolean function family `f : ∀ n, BooleanFunction n`
(`Turing.MultiTapeTM.ComputableInPolyTime` on `encBits → encBool`) yields one uniform
`FramedEvaluator f (OfTuring.regs k + 8)` whose workspace `space n` and per-call instruction bound
`cost n` are both `Cslib.PolynomiallyBounded` (`exists_framedEvaluator_of_computableInPolyTime`).

**Construction.** Given a `k`-tape machine `tm` with `m = Fintype.card Q` states halting within
`D * (n + 1) ^ deg` steps (`1 ≤ D`), a single fixed standard-basis program works uniformly for
every input length `n` from arbitrary dirty memory and registers:
1. compute `S = n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) + m + 3` in `deg + 11` instructions;
2. compute the virtual window size `M = 2 ^ ⌈log₂ S⌉` (`S ≤ M < 2 * S`, polynomial in `n`) by
   doubling in `3 * M + 3` instructions;
3. zero the caller window `[b, b + M)` via `WordRAM.fillConst` in `5 * M + 5` instructions;
4. write `n` at `b` and unpack the `n` bits of `pointWord x` into `[b + 1, b + n]` in `8 * n + 5`
   instructions;
5. zero the `OfTuring.regs k` simulator registers in `OfTuring.regs k` instructions;
6. run `MemoryWindow.compile ((OfTuring.simCode tm.tr tm.q₀ e).mapOp Basis.additiveHomStandard)`
   inside `[b, b + M)` at virtual width `w₀ = ⌈log₂ S⌉` in at most
   `3 * OfTuring.simTime k m (D * (n + 1) ^ deg)` instructions, using `ExecBoundedExact.replay` to
   replace the unzeroed suffix beyond `2 ^ w₀` and `MemoryWindow.execWithin` to rebase all memory
   accesses into `[b, b + M)` while preserving every memory cell outside `[b, b + M)`.

Because `Fits w (b + M)` implies `M < 2 ^ w` and hence `w₀ < w` and `S < 2 ^ w`, every constant,
intermediate polynomial value, virtual width, and simulator address fits automatically at every
width `w ≥ n + 1` admitted by `FramedEvaluator`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exists_framedEvaluator_of_computableInPolyTime`: every
  polynomial-time Boolean function family has a uniform `FramedEvaluator` with polynomially bounded
  workspace and per-call cost.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.BitString Turing

/-! ### Workspace and cost bounds -/

/-- Upper bound strictly exceeding `OfTuring.simBound k m n (D * (n + 1) ^ deg)` and every
intermediate arithmetic value used to compute it. -/
private def evalSpan (k m D deg n : ℕ) : ℕ :=
  n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) + m + 3

/-- Power-of-two virtual memory window size `2 ^ ⌈log₂ (evalSpan k m D deg n)⌉`. -/
private def evalWindow (k m D deg n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (evalSpan k m D deg n)

/-- Per-call Word-RAM instruction bound of `tmEvalCode`. -/
private def evalCost (k m D deg n : ℕ) : ℕ :=
  deg + 11 + (3 * evalWindow k m D deg n + 3) + (5 * evalWindow k m D deg n + 5) +
    (8 * n + 5) + OfTuring.regs k + 3 * OfTuring.simTime k m (D * (n + 1) ^ deg)

private theorem six_le_evalSpan (k m D deg n : ℕ) (hD : 1 ≤ D) :
    6 ≤ evalSpan k m D deg n := by
  have hpow : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 : 1 ≤ D * (n + 1) ^ deg := Nat.mul_le_mul hD hpow
  have h2 : 2 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) := by
    have hmul : 1 * 2 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold evalSpan
  omega

private theorem three_le_clog_evalSpan (k m D deg n : ℕ) (hD : 1 ≤ D) :
    3 ≤ Nat.clog 2 (evalSpan k m D deg n) := by
  have hs := six_le_evalSpan k m D deg n hD
  by_contra h
  have hle : Nat.clog 2 (evalSpan k m D deg n) ≤ 2 := by omega
  have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).1 hle
  omega

private theorem simBound_lt_evalSpan {k m D deg n t : ℕ} (ht : t ≤ D * (n + 1) ^ deg) :
    OfTuring.simBound k m n t < evalSpan k m D deg n := by
  have hmul : 2 * k * (t + 1) ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hS : evalSpan k m D deg n =
      n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) + m + 3 := rfl
  wram_omega

private theorem evalWindow_le_evalCost (k m D deg n : ℕ) :
    evalWindow k m D deg n ≤ evalCost k m D deg n := by
  unfold evalCost
  omega

/-- `evalWindow k m D deg` is polynomially bounded in `n`. -/
private theorem polynomiallyBounded_evalWindow (k m D deg : ℕ) (hD : 1 ≤ D) :
    PolynomiallyBounded (evalWindow k m D deg) := by
  have hspan : PolynomiallyBounded (evalSpan k m D deg) := by
    unfold evalSpan
    exact ((((PolynomiallyBounded.id.add (.const 1)).add
      ((PolynomiallyBounded.const (2 * k + 1)).mul
        (((PolynomiallyBounded.const D).mul
          ((PolynomiallyBounded.id.add (.const 1)).pow deg)).add (.const 1)))).add
      (.const m)).add (.const 3))
  exact ((PolynomiallyBounded.const 2).mul hspan).mono_of_le fun n =>
    (Nat.pow_clog_lt_mul Nat.one_lt_two (by have := six_le_evalSpan k m D deg n hD; omega)).le

/-- `evalCost k m D deg` is polynomially bounded in `n`. -/
private theorem polynomiallyBounded_evalCost (k m D deg : ℕ) (hD : 1 ≤ D) :
    PolynomiallyBounded (evalCost k m D deg) := by
  have hw := polynomiallyBounded_evalWindow k m D deg hD
  have hsim : PolynomiallyBounded (fun n => OfTuring.simTime k m (D * (n + 1) ^ deg)) := by
    unfold OfTuring.simTime
    exact (PolynomiallyBounded.const (2 * k + 13)).add
      ((((PolynomiallyBounded.const D).mul
        ((PolynomiallyBounded.id.add (.const 1)).pow deg)).mul
        (.const (OfTuring.stepCost k m + 2))))
  unfold evalCost
  exact ((((((PolynomiallyBounded.const (deg + 11)).add
    (((PolynomiallyBounded.const 3).mul hw).add (.const 3))).add
    (((PolynomiallyBounded.const 5).mul hw).add (.const 5))).add
    (((PolynomiallyBounded.const 8).mul PolynomiallyBounded.id).add (.const 5))).add
    (.const (OfTuring.regs k))).add ((PolynomiallyBounded.const 3).mul hsim))

/-! ### Registers and subprograms -/

section Program

/-- Register bank of the `MemoryWindow`-compiled Turing-machine simulator (`OfTuring.regs k + 3`
registers) inside `OfTuring.regs k + 8`. -/
private abbrev winBank (k : ℕ) : Fin (OfTuring.regs k + 3) → Fin (OfTuring.regs k + 8) :=
  Fin.castAdd 5

/-- Workspace base address register (`MemoryWindow.Reg.base`). -/
private abbrev eBase (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.base

/-- Virtual word modulus register (`MemoryWindow.Reg.modulus`). -/
private abbrev eMod (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.modulus

/-- Address temporary register (`MemoryWindow.Reg.address`). -/
private abbrev eAddr (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k MemoryWindow.Reg.address

/-- Input length register `n`. -/
private abbrev eLen (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 3, by omega⟩

/-- Packed point register `pointWord x`. -/
private abbrev eInp (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 4, by omega⟩

/-- Scratch register `1`. -/
private abbrev eTmp1 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 5, by omega⟩

/-- Scratch register `2`. -/
private abbrev eTmp2 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 6, by omega⟩

/-- Scratch register `3`. -/
private abbrev eTmp3 (k : ℕ) : Fin (OfTuring.regs k + 8) := ⟨OfTuring.regs k + 7, by omega⟩

/-- Result register (`OfTuring.rVal` inside the simulator bank). -/
private abbrev eOut (k : ℕ) : Fin (OfTuring.regs k + 8) := winBank k (OfTuring.rVal.castAdd 3)

private theorem eBase_ne_eAddr (k : ℕ) : eBase k ≠ eAddr k := by
  fin_index [MemoryWindow.Reg.base, MemoryWindow.Reg.address]

private theorem eMod_ne_eAddr (k : ℕ) : eMod k ≠ eAddr k := by
  fin_index [MemoryWindow.Reg.modulus, MemoryWindow.Reg.address]

/-- Multiply `eTmp1` by `eTmp2` `d` times (`eTmp1 ← eTmp1 * eTmp2 ^ d`). -/
private def powCode (k : ℕ) : ℕ → Code .standard (OfTuring.regs k + 8)
  | 0 => .skip
  | d + 1 => .seq (powCode k d) (.op (.bin .mul (eTmp1 k) (eTmp1 k) (eTmp2 k)))

private theorem exec_powCode {k w baseVal : ℕ} (d : ℕ) (x : Data (OfTuring.regs k + 8))
    (h1 : x.regs (eTmp1 k) = 1) (h2 : x.regs (eTmp2 k) = baseVal)
    (hfit : ∀ j ≤ d, Fits w (baseVal ^ j)) :
    ∃ y, ExecWithin w (powCode k d) x y d ∧ y.mem = x.mem ∧
      y.regs (eTmp1 k) = baseVal ^ d ∧ y.regs (eTmp2 k) = baseVal ∧
      y.regs (eBase k) = x.regs (eBase k) ∧ y.regs (eLen k) = x.regs (eLen k) ∧
      y.regs (eInp k) = x.regs (eInp k) := by
  induction d with
  | zero => exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, h1, h2, rfl, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨y₁, e₁, m₁, t₁, t₂, hb, hl, hi⟩ := ih fun j hj => hfit j (by omega)
    have hf : Fits w (baseVal ^ d * baseVal) := by
      rw [← pow_succ]
      exact hfit (d + 1) le_rfl
    apply WP.exists_execWithin
    unfold powCode
    wram_call e₁
    wram_exec [t₁, t₂, hf]
    exact ⟨m₁, by wram_simp [pow_succ], by wram_simp [t₂], by wram_simp [hb],
      by wram_simp [hl], by wram_simp [hi]⟩

/-- Compute `evalSpan k m D deg n` into `eTmp1` from `n` in `eLen`. -/
private def spanCode (k m D deg : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.const (eTmp1 k) 1)) <|
  .seq (.op (.bin .add (eTmp2 k) (eLen k) (eTmp1 k))) <|
  .seq (powCode k deg) <|
  .seq (.op (.const (eTmp3 k) D)) <|
  .seq (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) <|
  .seq (.op (.const (eTmp3 k) 1)) <|
  .seq (.op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) <|
  .seq (.op (.const (eTmp3 k) (2 * k + 1))) <|
  .seq (.op (.bin .mul (eTmp1 k) (eTmp3 k) (eTmp1 k))) <|
  .seq (.op (.bin .add (eTmp1 k) (eTmp2 k) (eTmp1 k))) <|
  .seq (.op (.const (eTmp3 k) (m + 3))) <|
  .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))

private theorem exec_spanCode {k m D deg w n : ℕ} (hD : 1 ≤ D)
    (x : Data (OfTuring.regs k + 8)) (hlen : x.regs (eLen k) = n)
    (hfit : Fits w (evalSpan k m D deg n)) :
    ∃ y, ExecWithin w (spanCode k m D deg) x y (deg + 11) ∧ y.mem = x.mem ∧
      y.regs (eTmp1 k) = evalSpan k m D deg n ∧
      y.regs (eBase k) = x.regs (eBase k) ∧ y.regs (eLen k) = n ∧
      y.regs (eInp k) = x.regs (eInp k) := by
  have hfit' : Fits w (n + 1 + (2 * k + 1) * (D * (n + 1) ^ deg + 1) + m + 3) := hfit
  have hpow1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hDpow : D * (n + 1) ^ deg ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hfitPow : ∀ j ≤ deg, Fits w ((n + 1) ^ j) := fun j hj => by
    have h1 : (n + 1) ^ j ≤ (n + 1) ^ deg := Nat.pow_le_pow_right (Nat.succ_pos _) hj
    have h2 : (n + 1) ^ deg ≤ D * (n + 1) ^ deg := Nat.le_mul_of_pos_left _ hD
    fits
  have hfitD : Fits w D := by
    have : D ≤ D * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ hpow1
    fits
  have hfitDP1 : Fits w (D * (n + 1) ^ deg + 1) := by
    have : D * (n + 1) ^ deg + 1 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    fits
  have hfit2k : Fits w (2 * k + 1) := by
    have : 2 * k + 1 ≤ (2 * k + 1) * (D * (n + 1) ^ deg + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    fits
  apply WP.exists_execWithin
  wram_exec [spanCode, hlen]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨y, ey, my, yt₁, yt₂, yb, yl, yi⟩ :=
    exec_powCode deg x₂ (by wram_simp [hx₂]) (by wram_simp [hx₂]) hfitPow
  refine WP.of_execWithin ey ?_
  wram_exec [yt₁, yt₂]
  refine ⟨by wram_simp [my, hx₂], ?_, ?_, ?_, ?_⟩
  · wram_simp [evalSpan]
    omega
  · wram_simp [yb, hx₂]
  · wram_simp [yl, hx₂, hlen]
  · wram_simp [yi, hx₂]

/-- Compute `2 ^ ⌈log₂ s⌉` into `eMod` from `s` in `eTmp1`. -/
private def pow2Code (k : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.const (eMod k) 1))
    (.loop (.lt (eMod k) (eTmp1 k)) (.op (.bin .add (eMod k) (eMod k) (eMod k))))

private theorem exec_pow2Loop {k w s : ℕ} (hfit : Fits w (2 ^ Nat.clog 2 s)) :
    ∀ d j (x : Data (OfTuring.regs k + 8)), j + d = Nat.clog 2 s →
      x.regs (eTmp1 k) = s → x.regs (eMod k) = 2 ^ j →
      ∃ y, ExecWithin w (.loop (.lt (eMod k) (eTmp1 k))
            (.op (.bin .add (eMod k) (eMod k) (eMod k)))) x y (3 * d + 2) ∧
        y.mem = x.mem ∧ y.regs (eMod k) = 2 ^ Nat.clog 2 s ∧
        ∀ r : Fin (OfTuring.regs k + 8), r ≠ eMod k → y.regs r = x.regs r := by
  intro d
  induction d with
  | zero =>
    intro j x hj ht hm
    have hjeq : j = Nat.clog 2 s := by omega
    subst hjeq
    have hge : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog Nat.one_lt_two s
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), rfl, hm, fun _ _ => rfl⟩
    simp only [Cond.holds_lt, hm, ht]
    omega
  | succ d ih =>
    intro j x hj ht hm
    have hlt : 2 ^ j < s := by
      by_contra h
      have hle : s ≤ 2 ^ j := Nat.le_of_not_lt h
      have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hle
      omega
    have hstepFit : Fits w (2 ^ j + 2 ^ j) := by
      have hle : 2 ^ j + 2 ^ j ≤ 2 ^ Nat.clog 2 s := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      fits
    apply WP.exists_execWithin
    refine WP.loop_iter (by simpa only [Cond.holds_lt, hm, ht] using hlt) ?_
    wram_exec [hm, hstepFit]
    refine WP.name fun x₁ hx₁ => ?_
    have hm₁ : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by
      rw [← two_mul, pow_succ']
    obtain ⟨y, e₂, my, ym, yr⟩ :=
      ih (j + 1) x₁ (by omega) (by wram_simp [hx₁, ht]) (by wram_simp [hx₁, hm₁])
    refine WP.of_execWithin e₂ ⟨by omega, by wram_simp [my, hx₁], ym, fun r hr => ?_⟩
    rw [yr r hr, hx₁]
    wram_simp [hr]

private theorem exec_pow2Code {k w s : ℕ} (x : Data (OfTuring.regs k + 8))
    (hs : x.regs (eTmp1 k) = s) (hfit : Fits w (2 ^ Nat.clog 2 s)) :
    ∃ y, ExecWithin w (pow2Code k) x y (3 * 2 ^ Nat.clog 2 s + 3) ∧ y.mem = x.mem ∧
      y.regs (eMod k) = 2 ^ Nat.clog 2 s ∧ y.regs (eBase k) = x.regs (eBase k) ∧
      y.regs (eLen k) = x.regs (eLen k) ∧ y.regs (eInp k) = x.regs (eInp k) := by
  have h1 : Fits w 1 := hfit.of_le (Nat.one_le_pow _ _ Nat.zero_lt_two)
  apply WP.exists_execWithin
  wram_exec [pow2Code, h1]
  refine WP.name fun x₁ hx₁ => ?_
  obtain ⟨y, e₂, my, ym, yr⟩ := exec_pow2Loop hfit (Nat.clog 2 s) 0 x₁ (Nat.zero_add _)
    (by wram_simp [hx₁, hs]) (by wram_simp [hx₁, pow_zero])
  have hcl : Nat.clog 2 s < 2 ^ Nat.clog 2 s := Nat.lt_two_pow_self
  have hpres (r : Fin (OfTuring.regs k + 8)) (hr : r ≠ eMod k) : y.regs r = x.regs r := by
    rw [yr r hr, hx₁]
    wram_simp [hr]
  exact WP.of_execWithin e₂ ⟨by omega, by wram_simp [my, hx₁], ym,
    hpres _ (by fin_index [eBase, eMod, winBank, MemoryWindow.Reg.base, MemoryWindow.Reg.modulus]),
    hpres _ (by fin_index [eMod, winBank, MemoryWindow.Reg.modulus]),
    hpres _ (by fin_index [eMod, winBank, MemoryWindow.Reg.modulus])⟩

/-- Write `n` at `mem[b]` and unpack the `n` bits of `pointWord x` into `mem[b + 1 .. b + n]`. -/
private def unpackCode (k : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (.op (.store (eBase k) (eLen k))) <|
  .seq (.op (.const (eTmp1 k) 0)) <|
  .seq (.op (.const (eTmp3 k) 1)) <|
  .loop (.lt (eTmp1 k) (eLen k))
    (.seq (.op (.bin .shiftRight (eTmp2 k) (eInp k) (eTmp1 k))) <|
     .seq (.op (.bin .and (eTmp2 k) (eTmp2 k) (eTmp3 k))) <|
     .seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
     .seq (.op (.bin .add (eAddr k) (eAddr k) (eTmp3 k))) <|
     .seq (.op (.store (eAddr k) (eTmp2 k))) <|
     .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k)))

private theorem exec_unpackCode {k w b M n : ℕ} (pt : BitString n)
    (x : Data (OfTuring.regs k + 8)) (hb : x.regs (eBase k) = b) (hM : x.regs (eMod k) = M)
    (hlen : x.regs (eLen k) = n) (hinp : x.regs (eInp k) = pointWord pt)
    (hw : n + 1 ≤ w) (hnM : n + 1 ≤ M) (hfit : Fits w (b + M))
    (hzero : ∀ a < M, x.mem (b + a) = 0) :
    ∃ y, ExecWithin w (unpackCode k) x y (8 * n + 5) ∧
      (∀ a < M, y.mem (b + a) = (Data.init ((List.ofFn pt).map Bool.toNat) : Data 1).mem a) ∧
      Modifies (Block.mk b M).footprint x.mem y.mem ∧
      y.regs (eBase k) = b ∧ y.regs (eMod k) = M ∧
      y.regs (eLen k) = n ∧ y.regs (eInp k) = pointWord pt := by
  have h1 : Fits w 1 := fits_one (by omega)
  have hptFit : Fits w (pointWord pt) := Fits.mono (equivFin n pt).isLt (by omega)
  let P (j : ℕ) (z : Data (OfTuring.regs k + 8)) : Prop :=
    z.regs (eBase k) = b ∧ z.regs (eMod k) = M ∧ z.regs (eLen k) = n ∧
      z.regs (eInp k) = pointWord pt ∧ z.regs (eTmp3 k) = 1 ∧
      z.mem b = n ∧
      (∀ i (hi : i < j), ∀ (hin : i < n), z.mem (b + (i + 1)) = (pt ⟨i, hin⟩).toNat) ∧
      (∀ a, j < a → a < M → z.mem (b + a) = 0) ∧
      Modifies (Block.mk b M).footprint x.mem z.mem
  have hbody (z : Data (OfTuring.regs k + 8)) (hz : P (z.regs (eTmp1 k)) z)
      (hlt : z.regs (eTmp1 k) < n) :
      ∃ z', ExecWithin w
          (.seq (.op (.bin .shiftRight (eTmp2 k) (eInp k) (eTmp1 k))) <|
           .seq (.op (.bin .and (eTmp2 k) (eTmp2 k) (eTmp3 k))) <|
           .seq (.op (.bin .add (eAddr k) (eBase k) (eTmp1 k))) <|
           .seq (.op (.bin .add (eAddr k) (eAddr k) (eTmp3 k))) <|
           .seq (.op (.store (eAddr k) (eTmp2 k))) <|
           .op (.bin .add (eTmp1 k) (eTmp1 k) (eTmp3 k))) z z' 6 ∧
        P (z.regs (eTmp1 k) + 1) z' ∧ z'.regs (eTmp1 k) = z.regs (eTmp1 k) + 1 := by
    obtain ⟨zb, zM, zl, zi, z3, zmb, zbits, zrest, zmod⟩ := hz
    set j := z.regs (eTmp1 k) with hj
    have hshrFit : Fits w (pointWord pt >>> j) := by
      have := Nat.shiftRight_le (pointWord pt) j
      fits
    have hbit : (pointWord pt >>> j) &&& 1 = (pt ⟨j, hlt⟩).toNat := by
      rw [Nat.shiftRight_and_one, testBit_equivFin pt ⟨j, hlt⟩]
    have hbitFit : Fits w ((pt ⟨j, hlt⟩).toNat) := by
      have := Bool.toNat_le (pt ⟨j, hlt⟩)
      fits
    wram_exec [zb, zM, zl, zi, z3, ← hj, hbit, hshrFit, hbitFit]
    refine ⟨⟨by wram_simp [zb, Data.set_regs_of_ne (eBase_ne_eAddr k)],
      by wram_simp [zM, Data.set_regs_of_ne (eMod_ne_eAddr k)],
      by wram_simp [zl], by wram_simp [zi], by wram_simp [z3], by wram_simp [zmb],
      fun i hi hin => ?_, fun a ha haM => ?_, ?_⟩, by wram_simp⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · wram_simp
        exact zbits i hi hin
      · wram_simp
    · wram_simp
      exact zrest a (by omega) haM
    · refine Modifies.block_iff.2 fun a ha => ?_
      dsimp only at ha
      wram_simp
      exact Modifies.block_iff.1 zmod a ha
  apply WP.exists_execWithin
  wram_exec [unpackCode, hb, hlen, h1]
  refine WP.name fun x₁ hx₁ => ?_
  have hi0 : x₁.regs (eTmp1 k) = 0 := by
    wram_simp [hx₁]
  have hP₀ : P 0 x₁ :=
    ⟨by wram_simp [hx₁, hb], by wram_simp [hx₁, hM], by wram_simp [hx₁, hlen],
      by wram_simp [hx₁, hinp], by wram_simp [hx₁], by wram_simp [hx₁],
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun a ha haM => by
        wram_simp [hx₁]
        exact hzero a haM,
      Modifies.block_iff.2 fun a ha => by
        dsimp only at ha
        wram_simp [hx₁]⟩
  obtain ⟨y, e₂, ⟨yb, yM, yl, yi, -, ymb, ybits, yrest, ymod⟩, -⟩ :=
    ExecWithin.loop_count P (fun _ h => h.2.2.1) hbody (hi0.symm ▸ Nat.zero_le _) (hi0 ▸ hP₀)
  refine WP.of_execWithin e₂ ⟨?_, fun a ha => ?_, ymod, yb, yM, yl, yi⟩
  · rw [hi0, Nat.sub_zero]
    omega
  · rcases a with _ | a
    · simp [ymb]
    · rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
      by_cases han : a < n
      · simp only [List.getElem?_map, List.getElem?_ofFn, han, ↓reduceDIte, Option.map_some,
          Option.getD_some]
        exact ybits a han han
      · have hlenL : ((List.ofFn pt).map Bool.toNat).length ≤ a := by
          simp only [List.length_map, List.length_ofFn]
          omega
        rw [List.getElem?_eq_none hlenL]
        exact yrest (a + 1) (by omega) ha

/-- Zero the registers of `L` in the simulator bank `winBank k ∘ Fin.castAdd 3`. -/
private def zeroBankList (k : ℕ) :
    List (Fin (OfTuring.regs k)) → Code .standard (OfTuring.regs k + 8)
  | [] => .skip
  | i :: is => .seq (.op (.const (winBank k (i.castAdd 3)) 0)) (zeroBankList k is)

private theorem exec_zeroBankList {k w : ℕ} (L : List (Fin (OfTuring.regs k)))
    (x : Data (OfTuring.regs k + 8)) :
    ∃ y, ExecWithin w (zeroBankList k L) x y L.length ∧ y.mem = x.mem ∧
      (∀ i : Fin (OfTuring.regs k),
        y.regs (winBank k (i.castAdd 3)) = if i ∈ L then 0 else x.regs (winBank k (i.castAdd 3))) ∧
      ∀ r : Fin (OfTuring.regs k + 8), OfTuring.regs k ≤ r.val → y.regs r = x.regs r := by
  induction L generalizing x with
  | nil =>
    exact ⟨x, ⟨0, le_rfl, .skip⟩, rfl, fun _ => by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    apply WP.exists_execWithin
    wram_exec [zeroBankList]
    obtain ⟨y, e₂, my, hy0, hyr⟩ := ih _
    refine WP.of_execWithin e₂ ⟨by simp, my, fun j => ?_, fun r hr => ?_⟩
    · rw [hy0 j]
      by_cases hj : j ∈ is
      · simp [hj]
      · simp only [hj, ↓reduceIte, List.mem_cons, or_false]
        by_cases hji : j = i
        · subst hji
          wram_simp
        · simp only [hji, ↓reduceIte]
          have hne : winBank k (j.castAdd 3) ≠ winBank k (i.castAdd 3) := by
            fin_index [winBank]
          wram_simp [hne]
    · rw [hyr r hr]
      have hne : r ≠ winBank k (i.castAdd 3) := by
        fin_index [winBank]
      wram_simp [hne]

/-- **One uniform standard-basis Word-RAM evaluator program** for a `k`-tape Turing machine `tm`
with `m` states and polynomial time bound `D * (n + 1) ^ deg`. -/
private def tmEvalCode {k m : ℕ} {Q : Type}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (q₀ : Q) (e : Q ≃ Fin m)
    (D deg : ℕ) : Code .standard (OfTuring.regs k + 8) :=
  .seq (spanCode k m D deg) <|
  .seq (pow2Code k) <|
  .seq (.seq (.op (.const (eTmp2 k) 0)) (.op (.const (eTmp3 k) 1))) <|
  .seq (fillConst (eBase k) (eMod k) (eTmp2 k) (eTmp3 k) (eTmp1 k) (eAddr k)) <|
  .seq (unpackCode k) <|
  .seq (zeroBankList k (List.finRange (OfTuring.regs k))) <|
  (MemoryWindow.compile
    ((OfTuring.simCode δ q₀ e).mapOp Basis.additiveHomStandard)).rename (winBank k)

/-- Execution and framing correctness of `tmEvalCode`. -/
private theorem exec_tmEvalCode {k m : ℕ} {Q : Type} {f : ∀ n, BooleanFunction n}
    (tm : MultiTapeTM k Bool Q) (e : Q ≃ Fin m) (D deg : ℕ) (hD : 1 ≤ D)
    (htm : ∀ (n : ℕ) (x : BitString n),
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).state = none ∧
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output = [f n x])
    {w n : ℕ} (x : BitString n) (s : Data (OfTuring.regs k + 8)) (hw : n + 1 ≤ w)
    (hfit : Fits w (s.regs (eBase k) + evalWindow k m D deg n))
    (hlen : s.regs (eLen k) = n) (hinp : s.regs (eInp k) = pointWord x) :
    ∃ t, ExecWithin w (tmEvalCode tm.tr tm.q₀ e D deg) s t (evalCost k m D deg n) ∧
      EvalPost (f n) (eLen k) (eInp k) (eBase k) (eOut k) (evalWindow k m D deg n) x s t := by
  set b := s.regs (eBase k)
  set S := evalSpan k m D deg n
  set w₀ := Nat.clog 2 S
  set M := evalWindow k m D deg n
  have hSM : S ≤ M := Nat.le_pow_clog Nat.one_lt_two _
  have hw₀3 : 3 ≤ w₀ := three_le_clog_evalSpan k m D deg n hD
  have hMfit : Fits w M := by fits
  have hSfit : Fits w S := by fits
  have hw₀_le : w₀ ≤ w := ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 hMfit).le
  -- Phases 1–5: span, window size `M = 2 ^ w₀`, zeroing via `fillConst`, unpacking, zeroing bank.
  obtain ⟨s₁, e₁, m₁, st₁, sb₁, sl₁, si₁⟩ := exec_spanCode hD s hlen hSfit
  obtain ⟨s₂, e₂, m₂, sm₂, sb₂, sl₂, si₂⟩ := exec_pow2Code s₁ st₁ hMfit
  let s₂' := (s₂.set (eTmp2 k) 0).set (eTmp3 k) 1
  have sb₂' : s₂'.regs (eBase k) = b := by wram_simp [s₂', sb₂, sb₁, b]
  have sm₂' : s₂'.regs (eMod k) = M :=
    (by wram_simp [s₂'] : s₂'.regs (eMod k) = s₂.regs (eMod k)).trans sm₂
  have sl₂' : s₂'.regs (eLen k) = n := by wram_simp [s₂', sl₂, sl₁]
  have si₂' : s₂'.regs (eInp k) = pointWord x := by wram_simp [s₂', si₂, si₁, hinp]
  have ha_ne (r : Fin (OfTuring.regs k + 8)) (hr : OfTuring.regs k + 3 ≤ r.val) : eAddr k ≠ r := by
    fin_index [eAddr, winBank, MemoryWindow.Reg.address]
  obtain ⟨s₃, e₃, hr₃, -, hm₃⟩ := fillConst_exec (base := eBase k) (len := eMod k) (val := eTmp2 k)
    (one := eTmp3 k) (idx := eTmp1 k) (addr := eAddr k) (x := s₂')
    (by fin_index [eBase, winBank, MemoryWindow.Reg.base])
    (by fin_index [eMod, winBank, MemoryWindow.Reg.modulus]) (by fin_index) (by fin_index)
    (eBase_ne_eAddr k).symm (eMod_ne_eAddr k).symm (ha_ne _ (by fin_index)) (ha_ne _ (by fin_index))
    (ha_ne _ (by fin_index)) (by wram_simp [s₂']) (sb₂' ▸ sm₂' ▸ hfit) (sm₂' ▸ hMfit)
  have hm₃' : s₃.mem = fill s₂.mem b M 0 := by wram_simp [hm₃, sb₂', sm₂', s₂']
  have hnM : n + 1 ≤ M :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hSM))
  obtain ⟨s₄, e₄, hmem₄, hmod₄, sb₄, sm₄, sl₄, si₄⟩ :=
    exec_unpackCode x s₃
      ((hr₃ _ (by fin_index [eBase, winBank, MemoryWindow.Reg.base]) (eBase_ne_eAddr k)).trans sb₂')
      ((hr₃ _ (by fin_index [eMod, winBank, MemoryWindow.Reg.modulus])
        (eMod_ne_eAddr k)).trans sm₂')
      ((hr₃ _ (by fin_index) (ha_ne _ (by fin_index)).symm).trans sl₂')
      ((hr₃ _ (by fin_index) (ha_ne _ (by fin_index)).symm).trans si₂')
      hw hnM hfit fun a ha =>
        hm₃'.symm ▸ fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ha _⟩
  obtain ⟨s₅, e₅, m₅, hregs₅, hhi₅⟩ := exec_zeroBankList (List.finRange (OfTuring.regs k)) s₄
  -- Phase 6: simulate `tm` in `MemoryWindow`.
  obtain ⟨hhalt, hout⟩ := htm n x
  have houtLen :
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output.length < w₀ := by
    simpa only [hout, List.length_singleton] using lt_of_lt_of_le (by decide : 1 < 3) hw₀3
  obtain ⟨ySim, eSim, hsim⟩ := OfTuring.exec_simCode (fun _ _ _ => rfl) e hhalt (w := w₀)
    (by
      rw [List.length_ofFn]
      exact (simBound_lt_evalSpan le_rfl).trans_le hSM) houtLen
  obtain ⟨steps, hsteps, eSimExact⟩ := (eSim.mono (Nat.sub_le _ _)).mapOp Basis.additiveHomStandard
  have hInitBounded :
      (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).Bounded w₀ :=
    Data.Bounded.init ⟨by
        change ((List.ofFn x).map Bool.toNat).length < M
        simpa only [List.length_map, List.length_ofFn] using
          lt_of_lt_of_le (Nat.lt_succ_self n) hnM,
      fun v hv => by
        obtain ⟨bit, -, rfl⟩ := List.mem_map.1 hv
        exact lt_of_le_of_lt (Bool.toNat_le bit)
          (lt_of_lt_of_le (by decide : 1 < 2 ^ 3) (Nat.pow_le_pow_right Nat.zero_lt_two hw₀3))⟩
  let s₅Win : Data (OfTuring.regs k + 3) := s₅.comap (winBank k)
  let v₅ : Data (OfTuring.regs k) := MemoryWindow.view w₀ b s₅Win
  have hv₅_regs :
      v₅.regs = (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).regs :=
    funext fun i => by simpa [v₅, s₅Win, MemoryWindow.view] using hregs₅ i
  have hv₅_mem (a : ℕ) (ha : a < 2 ^ w₀) :
      v₅.mem a = (Data.init ((List.ofFn x).map Bool.toNat) : Data (OfTuring.regs k)).mem a := by
    change s₅.mem (b + a) % 2 ^ w₀ = _
    rw [m₅, hmem₄ a ha]
    exact Nat.mod_eq_of_lt (hInitBounded.2 a)
  obtain ⟨v₆, eReplay, hv₆_regs, -⟩ :=
    (ExecBoundedExact.of_exec_bounded hInitBounded eSimExact).replay hv₅_regs hv₅_mem
  have hv₅_bounded : v₅.Bounded w₀ :=
    MemoryWindow.view_bounded w₀ b s₅Win fun i => (congrFun hv₅_regs i).symm ▸ fits_zero w₀
  obtain ⟨yWin, eWin, hMatch₆, hMemWin⟩ := MemoryWindow.execWithin
    ⟨steps, hsteps, eReplay.toExec⟩
    (fun h => Code.not_readsWidth_additive _ (Code.readsWidth_of_mapOp Basis.additiveHomStandard h))
    hv₅_bounded ⟨rfl, (hhi₅ _ (by fin_index [eBase, winBank, MemoryWindow.Reg.base])).trans sb₄,
      (hhi₅ _ (by fin_index [eMod, winBank, MemoryWindow.Reg.modulus])).trans sm₄⟩ hw₀_le hfit
  obtain ⟨s₆, e₆, ⟨hMatch₆', hMemWin'⟩, hFrame₆⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective (OfTuring.regs k + 3) 5)
      (Q := fun z => MemoryWindow.Matches w₀ b v₆ z ∧
        ∀ a, a < b ∨ b + 2 ^ w₀ ≤ a → z.mem a = s₅Win.mem a)
      ⟨yWin, eWin, hMatch₆, hMemWin⟩
  refine ⟨s₆, (e₁.seq (e₂.seq (ExecWithin.seq
      ⟨2, le_rfl, (Exec.const (fits_zero w)).seq (Exec.const (fits_one (by omega)))⟩
      (ExecWithin.seq ⟨_, le_rfl, e₃⟩ (e₄.seq (e₅.seq e₆)))))).mono ?_,
    ⟨?_, ?_, ?_, hMatch₆'.base_eq, ?_⟩⟩
  · simp only [sm₂', M, evalCost, List.length_finRange, evalWindow]
    omega
  · exact (hMatch₆'.regs OfTuring.rVal).trans (by rw [hv₆_regs, hsim.val, hout, lsbValue_singleton])
  · exact (hFrame₆ (eLen k) fun j => by fin_index [winBank]).trans
      ((hhi₅ _ (by fin_index)).trans (sl₄.trans hlen.symm))
  · exact (hFrame₆ (eInp k) fun j => by fin_index [winBank]).trans
      ((hhi₅ _ (by fin_index)).trans (si₄.trans hinp.symm))
  · refine Modifies.block_iff.2 fun a ha => (hMemWin' a ha).trans ?_
    rw [show s₅Win.mem a = s₄.mem a from congrFun m₅ a, Modifies.block_iff.1 hmod₄ a ha, hm₃',
      fill_of_not_owns fun h => ha.elim (not_lt.2 h.1) (not_le.2 h.2), m₂, m₁]

/-- **Uniform framed Word-RAM evaluator from a polynomial-time multi-tape Turing machine.** -/
private noncomputable def tmFramedEvaluator {k m : ℕ} {Q : Type} {f : ∀ n, BooleanFunction n}
    (tm : MultiTapeTM k Bool Q) (e : Q ≃ Fin m) (D deg : ℕ) (hD : 1 ≤ D)
    (htm : ∀ (n : ℕ) (x : BitString n),
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).state = none ∧
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output = [f n x]) :
    FramedEvaluator f (OfTuring.regs k + 8) where
  code := tmEvalCode tm.tr tm.q₀ e D deg
  len := eLen k
  inp := eInp k
  base := eBase k
  out := eOut k
  space := evalWindow k m D deg
  cost := evalCost k m D deg
  len_ne_inp := by fin_index
  len_ne_base := by fin_index [eBase, winBank, MemoryWindow.Reg.base]
  inp_ne_base := by fin_index [eBase, winBank, MemoryWindow.Reg.base]
  space_le_cost := evalWindow_le_evalCost k m D deg
  exec := fun x s hw hfit hlen hinp => exec_tmEvalCode tm e D deg hD htm x s hw hfit hlen hinp

/-- **Polynomial-time evaluator adapter** (issue `#4322`, Milestone 4): every Boolean function
family `f : ∀ n, BooleanFunction n` computable in polynomial time by a multi-tape Turing machine
(`encBits → encBool`) has a uniform `FramedEvaluator f r` whose workspace `ev.space` and per-call
instruction bound `ev.cost` are both polynomially bounded in `n`. -/
theorem exists_framedEvaluator_of_computableInPolyTime {f : ∀ n, BooleanFunction n}
    (hf : MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x))
      MultiTapeTM.encBits MultiTapeTM.encBool) :
    ∃ (r : ℕ) (ev : FramedEvaluator f r),
      PolynomiallyBounded ev.space ∧ PolynomiallyBounded ev.cost := by
  obtain ⟨t, s, ht, -, k, Q, hfin, tm, htm⟩ := hf.exists_bounds
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨D₀, deg, hD₀⟩ := polynomiallyBounded_iff_le.1 ht
  set D := max D₀ 1
  have hD : 1 ≤ D := le_max_right D₀ 1
  have hrun : ∀ (n : ℕ) (x : BitString n),
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).state = none ∧
      (tm.runFrom (tm.initCfg (List.ofFn x)) (D * (n + 1) ^ deg)).output = [f n x] := by
    intro n x
    have hle : t (MultiTapeTM.encBits (List.ofFn x)).length ≤ D * (n + 1) ^ deg := by
      simp only [MultiTapeTM.encBits_apply, List.length_ofFn]
      exact (hD₀ n).trans (Nat.mul_le_mul_right _ (le_max_left D₀ 1))
    obtain ⟨hhalt, hout⟩ := (htm (List.ofFn x)).runFrom_of_le hle
    have hf_eq : ∀ {m : ℕ} (_ : m = n) (l : List Bool) (_ : l = List.ofFn x),
        f m (BitString.ofList m l) = f n x := by
      rintro _ rfl _ rfl
      rw [BitString.ofList_ofFn]
    refine ⟨hhalt, ?_⟩
    exact hout.trans (by
      rw [MultiTapeTM.encBool_apply]
      exact congrArg List.singleton (hf_eq List.length_ofFn (List.ofFn x) rfl))
  exact ⟨OfTuring.regs k + 8, tmFramedEvaluator tm (Fintype.equivFin Q) D deg hD hrun,
    polynomiallyBounded_evalWindow k (Fintype.card Q) D deg hD,
    polynomiallyBounded_evalCost k (Fintype.card Q) D deg hD⟩

end Program

end Cslib.Algorithms.WordRAM.Refuter4n
