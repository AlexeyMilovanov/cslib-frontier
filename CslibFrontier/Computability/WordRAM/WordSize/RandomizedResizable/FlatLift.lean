/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
public import CslibFrontier.Computability.WordRAM.Resizable.Clocked
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Dist
import CslibFrontier.Computability.WordRAM.Resizable.Randomized
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Union

/-!
# Flat-program expected-time lifting for fixed-memory `Code`

Connects fixed-memory `compileCodeRand_execCodeDistBounded` to
flat-program execution on `(compileCodeRand isExact C a c).program out`, establishing
fault-freedom, almost-sure halting, expected time and `expectedRandCalls` bounds, constant packed
frontier `base + packedWords S w₁ w₂`, and exact zero-bias halting probabilities on every
`bidirHaltedFiber`.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open scoped ENNReal

private theorem evalRand_fiber_le_of_lifted {C a r base S w₁ w₂ : ℕ}
    {src : Data r} {tgt : Data (randBidirRegs r C a)} {out : Fin (randBidirRegs r C a)}
    {p : Program .exact (randBidirRegs r C a)} {μ : PMF (Data (randBidirRegs r C a))}
    {μ_src : PMF (Data r)}
    (hsup : ∀ z ∈ μ.support, z.Bounded w₂ ∧
      (∀ addr < base, z.mem addr = tgt.mem addr) ∧
      MultiRel r (3 * oversampleCap C a) base S w₁ w₂
        (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
        (z.comap (Fin.castAdd r)))
    (hmap : μ.map (fun z => decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
      (z.comap (Fin.castAdd r))) = μ_src)
    (hhalted : ∀ z, μ z ≤ ⨆ t, evalRand w₂ p t ⟨0, tgt⟩ (.halted (z.regs out) z))
    (y : Data r) :
    μ_src y ≤ ⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y) := by
  classical
  set dec : Data (randBidirRegs r C a) → Data r := fun z =>
    decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))
  rw [← hmap, PMF.map_apply]
  have hpt (z : Data (randBidirRegs r C a)) : (if y = dec z then μ z else 0) ≤
      ⨆ t, if z ∈ μ.support ∧ y = dec z then
        evalRand w₂ p t ⟨0, tgt⟩ (.halted (z.regs out) z) else 0 := by
    split_ifs with h1 h2
    · exact hhalted z
    · simp [(PMF.apply_eq_zero_iff _ _).mpr fun hm => h2 ⟨hm, h1⟩]
    · exact zero_le
    · exact zero_le
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_iSup_of_monotone fun z _ _ hab => by
    split_ifs
    · exact evalRand_halted_mono w₂ p ⟨0, tgt⟩ (z.regs out) z hab
    · exact le_rfl]
  refine iSup_le fun t => le_iSup_of_le t ?_
  rw [PMF.toOuterMeasure_apply]
  let emb (z : Data (randBidirRegs r C a)) : RandCfg (randBidirRegs r C a) :=
    .halted (z.regs out) z
  refine (tsum_comp_le_tsum_of_injective (f := emb) (fun _ _ h => by injection h) _).trans'
    (tsum_le_tsum fun z => ?_)
  split_ifs with hz
  · obtain ⟨-, hzm, hzr⟩ := hsup z hz.1
    have hmem : emb z ∈ bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y :=
      ⟨z.regs out, z, rfl, hz.2 ▸ hzr,
        hz.2 ▸ fun addr ha => by simp [dec, decodeMultiData, Nat.not_lt.mpr ha], hzm⟩
    rw [Set.indicator_of_mem hmem]
  · exact zero_le

/-- Flat-program expected-time, `expectedRandCalls` (bounded by `T_tgt` via
`expectedRandCalls_le_expectedTime`), strict packed-memory safety, almost-sure halting, and exact
zero-bias halting-distribution theorem for full `ExecCodeDistBounded` derivations (including
`Code.loopUntil` and unbounded `loop_geometric` retry loops), valid for every `a : ℕ`. -/
theorem compileCodeRand_program {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let L := base + packedWords S w₁ w₂
    let p := (compileCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2)
      + 1
    RandFaultFree w₂ p ⟨0, tgt⟩ ∧
    AlmostSurelyHalts w₂ p ⟨0, tgt⟩ ∧
    RDemonicFaultFree w₂ ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    PeakFrontierLe w₂ L ((RCode.ofCode (compileCodeRand isExact C a c)).program out)
      ⟨0, ⟨tgt.regs, tgt.mem, L⟩⟩ ∧
    expectedTime w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    expectedRandCalls w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ y : Data r,
      (⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y)) =
        μ_src y := by
  let c' := compileCodeRand isExact C a c
  let p := c'.program out
  obtain ⟨μ, hcd, hsup, hmap⟩ := compileCodeRand_execCodeDistBounded hw₂ hC hfit htb hrel h
  obtain ⟨hexp, hff, -, hhalted⟩ := hcd.toExecCodeDist.program_halts out
  have hprog := (ExecRCodeDist.of_execCodeDistBounded
    (x := ⟨tgt.regs, tgt.mem, base + packedWords S w₁ w₂⟩) le_rfl le_rfl hcd).toExecRProgramDist out
  have hfib_le := evalRand_fiber_le_of_lifted
    (fun z hz => ⟨(hsup z hz).1, (hsup z hz).2.1, (hsup z hz).2.2.2⟩) hmap hhalted
  have hdisj : Pairwise fun y₁ y₂ => Disjoint
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₁)
      (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y₂) := fun y₁ y₂ hne =>
    Set.disjoint_left.mpr <| by
      rintro cfg ⟨v₁, d₁, hc₁, hr₁, ht₁, _⟩ ⟨v₂, d₂, hc₂, hr₂, ht₂, _⟩
      subst hc₁
      injection hc₂ with _ hd
      subst hd
      exact hne ((decodeMulti_eq hr₁ ht₁).symm.trans (decodeMulti_eq hr₂ ht₂))
  obtain ⟨hash, heq_fib⟩ := Cslib.Probability.PMF.iSup_disjoint_fiber_eq μ_src
    (fun t => evalRand w₂ p t ⟨0, tgt⟩) (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem)
    (RandCfg.haltedSet _)
    (fun y => evalRand_toOuterMeasure_mono w₂ p _ fun _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩)
    (fun y _ ⟨v, d, h, _⟩ => ⟨v, d, h⟩) hdisj hfib_le
  exact ⟨hff, ⟨hff, hash⟩, hprog.faultFree, hprog.peakFrontierLe, hexp,
    (expectedRandCalls_le_expectedTime w₂ p ⟨0, tgt⟩).trans hexp, heq_fib⟩

end Cslib.WordRAM.WordSize
