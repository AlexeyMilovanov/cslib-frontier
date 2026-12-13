/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Resizable.Basic
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega

/-!
# Resizable single-word boundary cursor on tight bit-stream prefixes

This original module lifts `packedEndCode` and `maskTailCode` from `WordSize.BitStream` onto
`RCode .exact 12`, combining them with `Resizable.growDirtyCode` and `Resizable.shrinkCode` to grow
or shrink a tightly packed logical prefix by one `w₁`-bit word on any target width `w₂`. Because
`packedEndCode` executes `Op.exactWidth`, both routines satisfy `RCode.ReadsWidth`, unlike
`growDirtyCode` and `shrinkCode` alone. Results transfer to `Basis.standard` via
`RDemonicExec.mapSimulates` and `Basis.Simulates.exactStandard`.

## Main definitions

* `Cslib.WordRAM.WordSize.growWordCode`, `Cslib.WordRAM.WordSize.shrinkWordCode`: runtime-width
  resizable single-word boundary adjustment routines on `RData 12`.

## Main results

* `growWordCode_exec`, `shrinkWordCode_exec`: `RDemonicExec` specifications with exact frontier
  transitions and peak frontier `base + packedWords (S + 1) w₁ w₂`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM.Resizable

private abbrev embed12 (i : Fin 10) : Fin 12 := Fin.castAdd 2 i

private theorem embed12_inj : Function.Injective embed12 := Fin.castAdd_injective 10 2

private def liftEnd (c : Code .exact 10) : RCode .exact 12 :=
  RCode.ofCode (c.rename embed12)

private def resizeCode (stepOp : BinOp) (diffA diffB : Fin 12) (mid : RCode .exact 12) :
    RCode .exact 12 :=
  .seq (.op (.copy 1 10)) <|
  .seq (liftEnd packedEndCode) <|
  .seq (.op (.copy 11 6)) <|
  .seq (.op (.const 4 1)) <|
  .seq (.op (.exactBin stepOp 1 10 4)) <|
  .seq (liftEnd packedEndCode) <|
  .seq (.op (.exactBin .sub 11 diffA diffB)) <|
  .seq mid (liftEnd maskTailCode)

/-- Runtime-width exact-basis resizable subroutine growing the packed prefix from `S` (`reg 10`) to
`S + 1` logical `w₁`-bit (`reg 9`) words anchored at `base` (`reg 0`), reusing
`Resizable.growDirtyCode` and clearing trailing bits
`[(S + 1) * w₁, packedWords (S + 1) w₁ w₂ * w₂)`. Preserves registers `0`, `9`, and `10`.
Executes `Op.exactWidth` during offset computation and therefore satisfies `RCode.ReadsWidth`. -/
def growWordCode : RCode .exact 12 :=
  resizeCode .add 6 11 (growDirtyCode 11 4 6 7 8 2)

/-- Runtime-width exact-basis resizable subroutine shrinking the packed prefix from `S + 1`
(`reg 10`) to `S` logical `w₁`-bit (`reg 9`) words anchored at `base` (`reg 0`), reusing
`Resizable.shrinkCode` and clearing trailing bits `[S * w₁, packedWords S w₁ w₂ * w₂)` when
`(S * w₁) % w₂ ≠ 0`. Preserves registers `0`, `9`, and `10`. Executes `Op.exactWidth` during offset
computation and therefore satisfies `RCode.ReadsWidth`. -/
def shrinkWordCode : RCode .exact 12 :=
  resizeCode .sub 11 6 (shrinkCode 11 4 7 2)

private theorem liftEnd_exec {c : Code .exact 10} {w₂ L L_peak T : ℕ} {x : RData 12} {z : Data 10}
    (hx : x.Bounded w₂) (hLp : x.frontier ≤ L_peak) (hL : L ≤ x.frontier)
    (hz : ExecBounded w₂ L c (x.toData.comap embed12) z T)
    (hzero : ∀ a, x.frontier ≤ a → z.mem a = 0) :
    let y : RData 12 := ⟨(z.extend embed12 x.toData).regs, z.mem, x.frontier⟩
    RDemonicExec w₂ L_peak (liftEnd c) x T (· = y) ∧
    y.Bounded w₂ ∧ y.mem = z.mem ∧ y.frontier = x.frontier ∧
    (∀ i : Fin 10, y.regs (embed12 i) = z.regs i) ∧
    (∀ i : Fin 12, 10 ≤ i.val → y.regs i = x.regs i) := by
  have hren := hz.rename embed12_inj
  exact ⟨RDemonicExec.of_execBounded hLp hL hren, ⟨hren.bounded hx.1, hx.2.1, hzero⟩,
    rfl, rfl, fun i => Data.extend_regs_of_eq embed12_inj z x.toData i _ rfl,
    fun i hi => Data.extend_regs_of_forall_ne z x.toData i fun j h => by
      have := congrArg Fin.val h
      dsimp at this
      omega⟩

private theorem liftPackedEnd_exec {base N w₁ w₂ L_peak : ℕ} {x : RData 12} (hw₂ : 0 < w₂)
    (hx : x.Bounded w₂) (hLp : x.frontier ≤ L_peak) (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = N)
    (hr9 : x.regs 9 = w₁) (hfit : Fits w₂ (base + packedWords N w₁ w₂)) :
    ∃ y : RData 12, RDemonicExec w₂ L_peak (liftEnd packedEndCode) x 18 (· = y) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧
      y.regs 3 = base + (N * w₁) / w₂ ∧ y.regs 5 = (N * w₁) % w₂ ∧
      y.regs 6 = base + packedWords N w₁ w₂ := by
  obtain ⟨z, hz, hzm, hz0, _, hz9, hz3, hz5, hz6⟩ := packedEndCode_execBounded (L := 0)
    (x := x.toData.comap embed12) hw₂ (hx.1.comap _) hr0 hr1 hr9 hfit
  obtain ⟨hrun, hyb, hym, hyf, hin, hout⟩ := liftEnd_exec hx hLp (Nat.zero_le _) hz fun a ha =>
    (congrFun hzm a).trans (hx.zero_above ha)
  exact ⟨_, hrun, hyb, hym.trans hzm, hyf, (hin 0).trans hz0, (hin 9).trans hz9,
    hout 10 (by decide), hout 11 (by decide), (hin 3).trans hz3, (hin 5).trans hz5,
    (hin 6).trans hz6⟩

private theorem liftMaskTail_exec {base N w₁ w₂ L_peak : ℕ} {x : RData 12} (hw₂ : 0 < w₂)
    (hx : x.Bounded w₂) (hLp : x.frontier ≤ L_peak) (hfr : x.frontier = base + packedWords N w₁ w₂)
    (hr3 : x.regs 3 = base + (N * w₁) / w₂) (hr5 : x.regs 5 = (N * w₁) % w₂) :
    ∃ y : RData 12, RDemonicExec w₂ L_peak (liftEnd maskTailCode) x 9 (· = y) ∧
      y.Bounded w₂ ∧ y.mem = clearTailMem base N w₁ w₂ x.mem ∧ y.frontier = x.frontier ∧
      y.regs 0 = x.regs 0 ∧ y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 := by
  obtain ⟨z, hz, hzm, hz0, hz9⟩ :=
    maskTailCode_execBounded (x := x.toData.comap embed12) hw₂ (hx.1.comap _) hr3 hr5
  have hcs := clearTailMem_spec (base := base) (N := N) (w₁ := w₁) hw₂ x.mem
  obtain ⟨hrun, hyb, hym, hyf, hin, hout⟩ := liftEnd_exec hx hLp (by omega) hz fun a ha =>
    (congrFun hzm a).trans ((hcs.2.1 a (hfr ▸ ha)).trans (hx.zero_above ha))
  exact ⟨_, hrun, hyb, hym.trans hzm, hyf, (hin 0).trans hz0, (hin 9).trans hz9,
    hout 10 (by decide)⟩

private theorem resizeCode_exec {stepOp : BinOp} {diffA diffB : Fin 12} {mid : RCode .exact 12}
    {base n₀ n₁ w₁ w₂ L_peak Tmid delta : ℕ} {x : RData 12} {P : RData 12 → Prop}
    (hw₂ : 0 < w₂) (hx : x.Bounded w₂) (hLp : x.frontier ≤ L_peak)
    (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁) (hr10 : x.regs 10 = n₀)
    (hfit0 : Fits w₂ (base + packedWords n₀ w₁ w₂))
    (hfit1 : Fits w₂ (base + packedWords n₁ w₁ w₂))
    (hstep : stepOp.evalExact n₀ 1 = some n₁) (hfitn₁ : Fits w₂ n₁)
    (hdiff : ∀ r : Fin 12 → ℕ, r 6 = base + packedWords n₁ w₁ w₂ →
      r 11 = base + packedWords n₀ w₁ w₂ → BinOp.sub.evalExact (r diffA) (r diffB) = some delta)
    (hfitd : Fits w₂ delta)
    (hmid : ∀ x₇ : RData 12, x₇.Bounded w₂ → x₇.mem = x.mem → x₇.frontier = x.frontier →
      x₇.regs 0 = base → x₇.regs 3 = base + (n₁ * w₁) / w₂ → x₇.regs 5 = (n₁ * w₁) % w₂ →
      x₇.regs 9 = w₁ → x₇.regs 10 = n₀ → x₇.regs 11 = delta →
      RDemonicExec w₂ L_peak mid x₇ Tmid fun x₈ =>
        x₈.Bounded w₂ ∧ x₈.frontier = base + packedWords n₁ w₁ w₂ ∧ x₈.frontier ≤ L_peak ∧
        x₈.regs 0 = base ∧ x₈.regs 3 = base + (n₁ * w₁) / w₂ ∧ x₈.regs 5 = (n₁ * w₁) % w₂ ∧
        x₈.regs 9 = w₁ ∧ x₈.regs 10 = n₀ ∧
        ∀ y : RData 12, y.Bounded w₂ → y.mem = clearTailMem base n₁ w₁ w₂ x₈.mem →
          y.frontier = x₈.frontier → y.regs 0 = base → y.regs 9 = w₁ → y.regs 10 = n₀ → P y) :
    RDemonicExec w₂ L_peak (resizeCode stepOp diffA diffB mid) x (Tmid + 50) P := by
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
  obtain ⟨e1, hx1⟩ := RDemonicExec.copy_bdd (B := .exact) (L_peak := L_peak) 1 10 n₀ hx hLp hr10
  obtain ⟨x₂, e2, hx2, hm2, hf2, h20, h29, h210, _, _, _, h26⟩ := liftPackedEnd_exec (base := base)
    (N := n₀) (w₁ := w₁) (L_peak := L_peak) hw₂ hx1 hLp (by simp [hr0]) (by simp) (by simp [hr9])
    hfit0
  obtain ⟨e3, hx3⟩ := RDemonicExec.copy_bdd (B := .exact) (L_peak := L_peak) 11 6
    (base + packedWords n₀ w₁ w₂) hx2 (hf2 ▸ hLp) h26
  obtain ⟨e4, hx4⟩ := RDemonicExec.const_bdd (B := .exact) (L_peak := L_peak) 4 1 hx3 (hf2 ▸ hLp) h1
  let x₄ := (x₂.set 11 (base + packedWords n₀ w₁ w₂)).set 4 1
  have e5 : RDemonicExec (B := .exact) w₂ L_peak (.op (.exactBin stepOp 1 10 4)) x₄ 1
      (· = x₄.set 1 n₁) :=
    RDemonicExec.exactBin (hf2 ▸ hLp) (by simpa [x₄, RData.set_regs, h210, hr10] using hstep) hfitn₁
  obtain ⟨x₆, e6, hx6, hm6, hf6, h60, h69, h610, h611, h63, h65, h66⟩ := liftPackedEnd_exec
    (base := base) (N := n₁) (w₁ := w₁) (L_peak := L_peak) hw₂ (hx4.set (i := 1) hfitn₁)
    (hf2 ▸ hLp) (by simp [RData.set_regs, h20]) (by simp [RData.set_regs])
    (by simp [RData.set_regs, h29]) hfit1
  have e7 : RDemonicExec (B := .exact) w₂ L_peak (.op (.exactBin .sub 11 diffA diffB)) x₆ 1
      (· = x₆.set 11 delta) :=
    RDemonicExec.exactBin (hf6 ▸ hf2 ▸ hLp)
      (hdiff x₆.regs h66 (by simpa [x₄, RData.set_regs] using h611)) hfitd
  have hm := hmid (x₆.set 11 delta) (hx6.set (i := 11) hfitd) (hm6.trans hm2) (hf6.trans hf2)
    (by simp [RData.set_regs, h60]) (by simp [RData.set_regs, h63])
    (by simp [RData.set_regs, h65]) (by simp [RData.set_regs, h69])
    (by simp [RData.set_regs, h610, h210, hr10]) (by simp [RData.set_regs])
  refine (e1.seq_eq (e2.seq_eq (e3.seq_eq (e4.seq_eq (e5.seq_eq (e6.seq_eq (e7.seq_eq
    (hm.seq (T₂ := 9) fun x₈ ⟨hx8, hf8, hf8l, h80, h83, h85, h89, h810, hp⟩ => by
      obtain ⟨y, e9, hyb, hym, hyf, hy0, hy9, hy10⟩ :=
        liftMaskTail_exec (L_peak := L_peak) hw₂ hx8 hf8l hf8 h83 h85
      exact e9.mono le_rfl fun y' hy' => hy' ▸ hp y hyb hym hyf (hy0.trans h80) (hy9.trans h89)
        (hy10.trans h810))))))))).mono (by omega) fun _ h => h

/-- `growWordCode` advances the physical frontier from `base + packedWords S w₁ w₂` to
`base + packedWords (S + 1) w₁ w₂` (with identical peak frontier) in at most
`4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55` steps (hence `≤ 4 * C + 55` whenever
`w₁ ≤ C * w₂`, by `packedWords_succ_le`). For every demonic choice of newly grown physical words,
some logical `newVal < 2 ^ w₁` extends `PackedMem` while preserving all cells strictly below `base`.
-/
theorem growWordCode_exec {base S w₁ w₂ : ℕ} {src : ℕ → ℕ} {x : RData 12}
    (hx : x.Bounded w₂) (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁)
    (hr10 : x.regs 10 = S) (hfr : x.frontier = base + packedWords S w₁ w₂)
    (hpack : PackedMem base S w₁ w₂ src x.mem) (hfitS : Fits w₂ (S + 1))
    (hfitEnd : Fits w₂ (base + packedWords (S + 1) w₁ w₂)) :
    RDemonicExec w₂ (base + packedWords (S + 1) w₁ w₂) growWordCode x
      (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55) fun y =>
        y.Bounded w₂ ∧ y.frontier = base + packedWords (S + 1) w₁ w₂ ∧
        y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = S ∧
        (∃ newVal < 2 ^ w₁,
          PackedMem base (S + 1) w₁ w₂ (Function.update src S newVal) y.mem) ∧
        ∀ addr < base, y.mem addr = x.mem addr := by
  have hw₂ : 0 < w₂ := Nat.pos_of_ne_zero fun h => by simp [Fits, h] at hfitS
  have hle : packedWords S w₁ w₂ ≤ packedWords (S + 1) w₁ w₂ :=
    packedWords_mono (Nat.le_succ S) le_rfl
  set delta := packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂
  refine (resizeCode_exec (n₀ := S) (n₁ := S + 1) (Tmid := 4 * delta + 5) (delta := delta) hw₂ hx
    (by omega) hr0 hr9 hr10 (by fits) hfitEnd rfl hfitS
    (fun r h6 h11 => by
      simp only [BinOp.evalExact, h6, h11, show base + packedWords S w₁ w₂ ≤
        base + packedWords (S + 1) w₁ w₂ by omega, ↓reduceIte, Option.some.injEq, delta]
      omega)
    (by fits) fun x₇ hx7 hm7 hf7 h70 h73 h75 h79 h710 h711 => ?_).mono
    (by omega) fun _ h => h
  have hf7' : x₇.frontier = base + packedWords S w₁ w₂ := hf7.trans hfr
  have hgd := growDirtyCode_exec (L_peak := base + packedWords (S + 1) w₁ w₂)
    (count := (11 : Fin 12)) (result := 4) (cur := 6) (idx := 7) (zero := 8) (one := 2) hx7
    (by decide) (Nat.one_lt_two_pow (by omega)) (by omega) (by
      rw [show x₇.frontier + x₇.regs 11 = base + packedWords (S + 1) w₁ w₂ by omega]
      exact hfitEnd)
  refine hgd.mono (by rw [h711]) fun x₈ ⟨hx8, hdem, hf8, _, hf8r⟩ =>
    ⟨hx8, by omega, by omega,
      (hf8r 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h70,
      (hf8r 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h73,
      (hf8r 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h75,
      (hf8r 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h79,
      (hf8r 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h710,
      fun y hyb hym hyf hy0 hy9 hy10 => ?_⟩
  have hcs := clearTailMem_spec (base := base) (N := S + 1) (w₁ := w₁) hw₂ x₈.mem
  have hlt : ∀ a < base + packedWords S w₁ w₂, x₈.mem a = x.mem a := fun a ha =>
    (hdem.1 a (by omega)).trans (congrFun hm7 a)
  refine ⟨hyb, hyf.trans (by omega), hy0, hy9, hy10,
    ⟨readWord base w₁ w₂ y.mem S, readWord_lt base w₁ w₂ y.mem S, fun i hi => ?_,
      fun a _ _ => hym ▸ hcs.2.2.1 a (hx8.1.2 a), hym ▸ hcs.2.2.2.2⟩,
    fun a ha => (congrFun hym a).trans ((hcs.1 a ha).trans (hlt a (by omega)))⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlti
  · simp
  · rw [Function.update_of_ne hlti.ne, hym, readWord_clearTailMem_eq hw₂ x₈.mem hi,
      readWord_congr hw₂ (fun a _ ha => hlt a ha) hlti]
    exact hpack.read_eq i hlti

/-- `shrinkWordCode` retreats the physical frontier from `base + packedWords (S + 1) w₁ w₂` to
`base + packedWords S w₁ w₂` (peak frontier `base + packedWords (S + 1) w₁ w₂`) in at most
`4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55` steps (hence `≤ 4 * C + 55` whenever
`w₁ ≤ C * w₂`, by `packedWords_succ_le`), clearing trailing bits
`[S * w₁, packedWords S w₁ w₂ * w₂)` and preserving `PackedMem` on `[0, S)` as well as all cells
strictly below `base`. -/
theorem shrinkWordCode_exec {base S w₁ w₂ : ℕ} {src : ℕ → ℕ} {x : RData 12}
    (hx : x.Bounded w₂) (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁)
    (hr10 : x.regs 10 = S + 1) (hfr : x.frontier = base + packedWords (S + 1) w₁ w₂)
    (hpack : PackedMem base (S + 1) w₁ w₂ src x.mem) :
    RDemonicExec w₂ (base + packedWords (S + 1) w₁ w₂) shrinkWordCode x
      (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 55) fun y =>
        y.Bounded w₂ ∧ y.frontier = base + packedWords S w₁ w₂ ∧
        y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = S + 1 ∧
        PackedMem base S w₁ w₂ src y.mem ∧
        ∀ addr < base, y.mem addr = x.mem addr := by
  have hw₂ : 0 < w₂ := Nat.pos_of_ne_zero fun h => by
    have hfit := hr10 ▸ hx.regs_fits 10
    simp [Fits, h] at hfit
  have hle : packedWords S w₁ w₂ ≤ packedWords (S + 1) w₁ w₂ :=
    packedWords_mono (Nat.le_succ S) le_rfl
  have hfitEnd : Fits w₂ (base + packedWords (S + 1) w₁ w₂) := hfr ▸ hx.frontier_fits
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
  set delta := packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂
  refine (resizeCode_exec (n₀ := S + 1) (n₁ := S) (Tmid := 4 * delta + 5) (delta := delta) hw₂ hx
    (by omega) hr0 hr9 hr10 hfitEnd (by fits) (by simp [BinOp.evalExact])
    ((hr10 ▸ hx.regs_fits 10).of_le (Nat.le_succ S))
    (fun r h6 h11 => by
      simp only [BinOp.evalExact, h6, h11, show base + packedWords S w₁ w₂ ≤
        base + packedWords (S + 1) w₁ w₂ by omega, ↓reduceIte, Option.some.injEq, delta]
      omega)
    (by fits) fun x₇ hx7 hm7 hf7 h70 h73 h75 h79 h710 h711 => ?_).mono
    (by omega) fun _ h => h
  have hf7' : x₇.frontier = base + packedWords (S + 1) w₁ w₂ := hf7.trans hfr
  have hsh := shrinkCode_exec (L_peak := base + packedWords (S + 1) w₁ w₂)
    (count := (11 : Fin 12)) (idx := 4) (zero := 7) (one := 2) hx7 (by decide) h1 (by omega)
    (by omega)
  refine hsh.mono (by rw [h711]) fun x₈ hx8_eq => ?_
  subst hx8_eq
  have hx8 : (shrinkPost 11 4 7 2 x₇).Bounded w₂ :=
    (((hx7.set (i := 7) (fits_zero w₂)).set (i := 2) h1).set (i := 4) (hx7.regs_fits 11)).shrink
      (by
        simp only [RData.set_frontier]
        omega)
  have hf8 : (shrinkPost 11 4 7 2 x₇).frontier = base + packedWords S w₁ w₂ := by
    simp only [shrinkPost]
    omega
  refine ⟨hx8, hf8, by omega, by simpa [shrinkPost] using h70, by simpa [shrinkPost] using h73,
    by simpa [shrinkPost] using h75, by simpa [shrinkPost] using h79,
    by simpa [shrinkPost] using h710, fun y hyb hym hyf hy0 hy9 hy10 => ?_⟩
  have hcs := clearTailMem_spec (base := base) (N := S) (w₁ := w₁) hw₂
    (shrinkPost 11 4 7 2 x₇).mem
  have hlt (a : ℕ) (ha : a < base + packedWords S w₁ w₂) :
      (shrinkPost 11 4 7 2 x₇).mem a = x.mem a := by
    simp only [shrinkPost]
    rw [clear_of_not_owns (by wram_omega)]
    exact congrFun hm7 a
  exact ⟨hyb, hyf.trans hf8, hy0, hy9, hy10,
    ⟨fun i hi => by
      rw [hym, readWord_clearTailMem_eq hw₂ _ hi, readWord_congr hw₂ (fun a _ ha => hlt a ha) hi]
      exact hpack.read_eq i (Nat.lt_succ_of_lt hi),
      fun a _ _ => hym ▸ hcs.2.2.1 a (hx8.1.2 a), hym ▸ hcs.2.2.2.2⟩,
    fun a ha => (congrFun hym a).trans ((hcs.1 a ha).trans (hlt a (by omega)))⟩

end Cslib.WordRAM.WordSize
