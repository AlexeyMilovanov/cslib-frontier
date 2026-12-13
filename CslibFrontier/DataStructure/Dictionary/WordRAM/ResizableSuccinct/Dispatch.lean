/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.ExecCtx
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits

/-!
# In-Epoch Operational Dispatcher on the Resizable Word RAM

This module formalizes the in-epoch operational dispatcher of the resizable succinct dynamic
dictionary on the word-granular **Resizable Word RAM** (`Cslib.WordRAM.Resizable`), wiring the
`RealizesBounded .exact` (`¬ReadsWidth`) subroutines from `Accessors.lean`, `SlotOps.lean`,
`BucketOps.lean`, and `RuntimeReducedKWise.lean` into parameter-free native `RCode .exact rEpoch`
operational dispatchers:

1. **Parameter-Free Native Dispatchers (`inEpochQueryCode`, `inEpochInsertCode`,
   `inEpochDeleteCode`, `inEpochOpCode`)**:
   Relocatable `RCode .exact rEpoch` programs independent of `(U, V, w, N, n, base)`:
   * `inEpochQueryCode`: reads `n` from `base + 6`, returns `none` in `O(1)` steps when `n = 0`,
     and otherwise loads `HashParams`/`CompParams` from `[base + 8, base + 63)`, reconstructs
     `x.frontier` into `rFr`, evaluates `h_q`, and runs `compQueryWithHashGenProg`;
   * `inEpochInsertCode`: searches `(b, m)` via `compInsertSearchWithHashGenProg`, updates the
     existing slot in place via `compWritePhysValGenProg` on a hit, and on a miss grows the item
     stream by `Δ ≤ 2` zeroed words via `growZeroCode`, appends the new slot via
     `compInsertAppendNewGenProg`, and increments `n` at `base + 6`;
   * `inEpochDeleteCode`: returns immediately when `n = 0`, and otherwise executes two-phase
     deletion (`compDeletePrepWithHashGenProg`, second hash evaluation on `q_last`, and
     `compDeleteFinishWithHashGenProg`), shrinking the item stream by `Δ ≤ 2` words via
     `shrinkCode` and decrementing `n` at `base + 6` when `found = 1`;
   * `inEpochOpCode`: unified per-operation dispatcher branching on `rTag`.
2. **Operational Invariant, `1 · OPT` Peak Space, and Expected Amortized $O(1)$ Cost**:
   * `inEpochOpCode_active_demonicExec` and `inEpochOpCode_demonicExec`: preserve
     `CompactedSplitRep` (with the same latent seed `θ`) and `CompactedRep` across every
     `InEpochValid` operation;
   * `inEpochPeakWords_le_succinctWords` and `inEpochOpCode_peakFrontierLe`: bound the hardware
     word frontier at every intermediate step by `base + Dynamic.succinctWords 1355 441 U V w
     (max n n')` (`1 · OPT`, never `2 · OPT`);
   * `inEpochOpCode_execRCodeDist` and `inEpochOpCode_expected_amortized`: lift execution to
     `ExecRCodeDist` and prove a parameter-free $O(1)$ expected amortized instruction bound
     `inEpochCharge` under a uniform `QuotHashSeed U N`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.rEpoch`: parameter-free register count.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.inEpochQueryCode`,
  `inEpochInsertCode`, `inEpochDeleteCode`, `inEpochOpCode`: parameter-free `RCode .exact rEpoch`
  operational dispatchers.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.InEpochValid`, `inEpochPeakWords`,
  `inEpochPotential`, `inEpochBaseCharge`, `inEpochCharge`: admissibility, peak-space, potential,
  and parameter-free $O(1)$ charge definitions.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.encode`, `argMatch`, `decode`:
  ABI register conventions for `Dynamic.Op U`.

## Main results

* `not_readsWidth_inEpochOpCode`: `inEpochOpCode` does not inspect the ambient word width `w`.
* `inEpochPeakWords_le_succinctWords`: `inEpochPeakWords` is bounded by `1 · OPT` succinct words.
* `inEpochOpCode_active_demonicExec`, `inEpochOpCode_demonicExec`: deterministic `RDemonicExec`
  preserving `CompactedSplitRep` / `CompactedRep` with `O(1 + probeExcess)` potential-amortized
  step bound.
* `inEpochOpCode_execRCodeDist`, `inEpochOpCode_peakFrontierLe`: non-vacuous distributional
  execution and stepwise `1 · OPT` `PeakFrontierLe` certificates.
* `inEpochOpCode_expected_amortized`: uniform-seed $O(1)$ expected amortized instruction bound.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select*, SODA 2026,
  Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability
open scoped BigOperators ENNReal

attribute [local irreducible] searchBucketProg


/-! ## Section 1: Native `RCode .exact rEpoch` Operational Dispatchers -/

/-- In-epoch query operational code (`RCode .exact rEpoch`, parameter-free):
loads `n` from `base + 6`, returns `none` when `n = 0`, and otherwise runs
`compQueryWithHashGenProg` to write `(rOutTag, rOutVal)`. -/
noncomputable def inEpochQueryCode : RCode .exact rEpoch :=
  .seq (loadAtOffCode rBase rCnt rCur 6) <|
  .seq (.op (.const rZero 0)) <|
  .branch (.eq rCnt rZero)
    (.seq (.op (.const rOutTag 0)) (.op (.const rOutVal 0)))
    (.seq loadActiveCtxCode
      (.seq evalKeyHashCode
            (RCode.ofCode (wQuery.code rFr srcKeyHashOp tmpQuery))))

private noncomputable def inEpochInsertMissTailCode : RCode .exact rEpoch :=
  .seq (RCode.ofCode (wGrowDelta.code rFr srcGrowDelta tmpGrowDelta)) <|
  .seq (growZeroCode rK rRes rCur rIdx rZero rOne) <|
  .seq (.op (.exactBin .add rFr rFr rK)) <|
  .seq (RCode.ofCode (wInsAppend.code rFr srcInsAppend tmpInsAppend)) <|
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.exactBin .add rCnt rCnt rOne))
       (storeAtOffCode rBase rCnt rCur 6)

/-- In-epoch insert operational code (`RCode .exact rEpoch`, parameter-free):
searches `(b, m)` via `compInsertSearchWithHashGenProg`, overwrites the value in place on a hit,
and on a miss grows `[0, frontier)` by `Δ ≤ 2` zeroed words (`growZeroCode`), appends the new
entry (`compInsertAppendNewGenProg`), and increments `n` at `base + 6`. -/
noncomputable def inEpochInsertCode : RCode .exact rEpoch :=
  .seq (loadAtOffCode rBase rCnt rCur 6) <|
  .seq loadActiveCtxCode <|
  .seq evalKeyHashCode <|
  .seq (RCode.ofCode (wInsSearch.code rFr srcKeyHashOp tmpInsSearch)) <|
  .seq (.op (.const rOne 1)) <|
  .branch (.eq rFound rOne)
    (RCode.ofCode (wWriteVal.code rFr srcWriteVal tmpWriteVal))
    inEpochInsertMissTailCode

private noncomputable def inEpochDeleteHitTailCode : RCode .exact rEpoch :=
  .seq (RCode.ofCode (wShrinkDelta.code rFr srcShrinkDelta tmpShrinkDelta)) <|
  .seq (shrinkCode rK rIdx rZero rOne) <|
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.exactBin .sub rCnt rCnt rOne))
       (storeAtOffCode rBase rCnt rCur 6)

/-- In-epoch delete operational code (`RCode .exact rEpoch`, parameter-free):
no-op when `n = 0`, and otherwise runs two-phase deletion (`compDeletePrepWithHashGenProg`,
second hash evaluation on `q_last`, and `compDeleteFinishWithHashGenProg`), shrinking
`[0, frontier)` by `Δ ≤ 2` words (`shrinkCode`) and decrementing `n` at `base + 6` on a hit. -/
noncomputable def inEpochDeleteCode : RCode .exact rEpoch :=
  .seq (loadAtOffCode rBase rCnt rCur 6) <|
  .seq (.op (.const rZero 0)) <|
  .branch (.eq rCnt rZero)
    (.op (.copy rZero rZero))
    (.seq loadActiveCtxCode <|
     .seq evalKeyHashCode <|
     .seq (.op (.copy rHq rHashOut)) <|
     .seq (RCode.ofCode (wDelPrep.code rFr srcDelPrep tmpDelPrep)) <|
     .seq (RCode.ofCode (wEvalHash.code rFr srcEvalHash tmpEvalHash)) <|
     .seq (RCode.ofCode (wDelFin.code rFr srcDelFin tmpDelFin)) <|
     .seq (.op (.const rOne 1)) <|
     .branch (.eq rFound rOne)
       inEpochDeleteHitTailCode
       (.op (.copy rZero rZero)))

/-- Unified parameter-free in-epoch operational dispatcher (`RCode .exact rEpoch`):
branches on `rTag` between `inEpochQueryCode` (`0`), `inEpochInsertCode` (`1`), and
`inEpochDeleteCode` (`2`). -/
noncomputable def inEpochOpCode : RCode .exact rEpoch :=
  .seq (.op (.const rZero 0)) <|
  .seq (.op (.const rOne 1)) <|
  .branch (.eq rTag rZero)
    inEpochQueryCode
    (.branch (.eq rTag rOne)
      inEpochInsertCode
      inEpochDeleteCode)


/-! ## Section 2: Width-Independence (`¬inEpochOpCode.ReadsWidth`) -/

/-- `inEpochQueryCode` does not inspect the ambient word width `w`. -/
theorem not_readsWidth_inEpochQueryCode : ¬inEpochQueryCode.ReadsWidth := by
  simp [inEpochQueryCode, RCode.ReadsWidth, RCode.readsWidth_ofCode, Op.ReadsWidth,
    not_readsWidth_loadAtOffCode, not_readsWidth_loadActiveCtxCode, not_readsWidth_evalKeyHashCode,
    (wQuery.code_spec rFr srcKeyHashOp tmpQuery
      tmpQuery_inj srcKeyHashOp_ne_tmpQuery tmpQuery_ne_rFr srcKeyHashOp_ne_rFr).1]

/-- `inEpochInsertCode` does not inspect the ambient word width `w`. -/
theorem not_readsWidth_inEpochInsertCode : ¬inEpochInsertCode.ReadsWidth := by
  simp [inEpochInsertCode, inEpochInsertMissTailCode, RCode.ReadsWidth, RCode.readsWidth_ofCode,
    Op.ReadsWidth, Op.exactBin, not_readsWidth_loadAtOffCode, not_readsWidth_loadActiveCtxCode,
    not_readsWidth_evalKeyHashCode, growZeroCode_not_readsWidth, not_readsWidth_storeAtOffCode,
    (wInsSearch.code_spec rFr srcKeyHashOp tmpInsSearch
      tmpInsSearch_inj srcKeyHashOp_ne_tmpInsSearch tmpInsSearch_ne_rFr srcKeyHashOp_ne_rFr).1,
    (wWriteVal.code_spec rFr srcWriteVal tmpWriteVal
      tmpWriteVal_inj srcWriteVal_ne_tmp tmpWriteVal_ne_rFr srcWriteVal_ne_rFr).1,
    (wGrowDelta.code_spec rFr srcGrowDelta tmpGrowDelta
      tmpGrowDelta_inj srcGrowDelta_ne_tmp tmpGrowDelta_ne_rFr srcGrowDelta_ne_rFr).1,
    (wInsAppend.code_spec rFr srcInsAppend tmpInsAppend
      tmpInsAppend_inj srcInsAppend_ne_tmp tmpInsAppend_ne_rFr srcInsAppend_ne_rFr).1]

/-- `inEpochDeleteCode` does not inspect the ambient word width `w`. -/
theorem not_readsWidth_inEpochDeleteCode : ¬inEpochDeleteCode.ReadsWidth := by
  simp [inEpochDeleteCode, inEpochDeleteHitTailCode, RCode.ReadsWidth, RCode.readsWidth_ofCode,
    Op.ReadsWidth, Op.exactBin, not_readsWidth_loadAtOffCode, not_readsWidth_loadActiveCtxCode,
    not_readsWidth_evalKeyHashCode, shrinkCode_not_readsWidth, not_readsWidth_storeAtOffCode,
    (wEvalHash.code_spec rFr srcEvalHash tmpEvalHash
      tmpEvalHash_inj srcEvalHash_ne_tmp tmpEvalHash_ne_rFr srcEvalHash_ne_rFr).1,
    (wDelPrep.code_spec rFr srcDelPrep tmpDelPrep
      tmpDelPrep_inj srcDelPrep_ne_tmp tmpDelPrep_ne_rFr srcDelPrep_ne_rFr).1,
    (wDelFin.code_spec rFr srcDelFin tmpDelFin
      tmpDelFin_inj srcDelFin_ne_tmp tmpDelFin_ne_rFr srcDelFin_ne_rFr).1,
    (wShrinkDelta.code_spec rFr srcShrinkDelta tmpShrinkDelta
      tmpShrinkDelta_inj srcShrinkDelta_ne_tmp tmpShrinkDelta_ne_rFr srcShrinkDelta_ne_rFr).1]

/-- `inEpochOpCode` does not inspect the ambient word width `w` (`¬inEpochOpCode.ReadsWidth`). -/
theorem not_readsWidth_inEpochOpCode : ¬inEpochOpCode.ReadsWidth := by
  simp [inEpochOpCode, RCode.ReadsWidth, Op.ReadsWidth, not_readsWidth_inEpochQueryCode,
    not_readsWidth_inEpochInsertCode, not_readsWidth_inEpochDeleteCode]

/-! ## Section 3: Shared Active-Epoch Register, Witness, and Header-Update Helpers -/

/-- The persistent active-epoch control and parameter registers: `rBase`, `rCnt`, `rItemBase`, and
the 36 `CompParams` registers `cpReg 0..35`. -/
private def IsEpochReg (reg : Fin rEpoch) : Prop :=
  reg = rBase ∨ reg = rCnt ∨ reg = rItemBase ∨ ∃ i : Fin 36, reg = cpReg i

private theorem IsEpochReg.lt_88 {reg : Fin rEpoch} (h : IsEpochReg reg) : reg.val < 88 := by
  rcases h with rfl | rfl | rfl | ⟨i, rfl⟩
  exacts [eReg_lt_88 _, eReg_lt_88 _, eReg_lt_88 _, cpReg_lt_88 i]

private theorem IsEpochReg.ne_eReg {reg : Fin rEpoch} (h : IsEpochReg reg) {c : Fin 88}
    (hc : c.val < 52 ∧ c ≠ 0 ∧ c ≠ 13 ∧ c ≠ 14) : reg ≠ eReg c := by
  obtain ⟨h52, h0, h13, h14⟩ := hc
  rcases h with rfl | rfl | rfl | ⟨i, rfl⟩
  exacts [eReg_ne h0.symm, eReg_ne h13.symm, eReg_ne h14.symm, cpReg_ne_eReg i h52]

/-- Persistent active-epoch register invariant carried across in-epoch subroutines: `x` is
`w`-bounded, `rFr` tracks `x.frontier`, `rBase = base`, `rCnt = n`, `rItemBase = base +
offCompItems`, and `cpReg` holds `mkCompParams`. -/
private structure EpochRegs (U V w N n base : ℕ) (x : RData rEpoch) : Prop where
  bdd : x.Bounded w
  fr : x.regs rFr = x.frontier
  rbase : x.regs rBase = base
  cnt : x.regs rCnt = n
  item : x.regs rItemBase = base + offCompItems U w N
  cp : ∀ i : Fin 36, x.regs (cpReg i) = mkCompParams U V w N i

private theorem EpochRegs.wf {U V w N n base : ℕ} {x : RData rEpoch}
    (h : EpochRegs U V w N n base x) :
    Memory.WellFormed w ⟨x.mem, x.frontier⟩ :=
  ⟨h.bdd.frontier_fits, h.bdd.mem_fits⟩

private theorem EpochRegs.of_pres {U V w N n base : ℕ} {x y : RData rEpoch}
    (h : EpochRegs U V w N n base x) (hyb : y.Bounded w) (hyfr : y.regs rFr = y.frontier)
    (hpres : ∀ reg, IsEpochReg reg → y.regs reg = x.regs reg) :
    EpochRegs U V w N n base y :=
  ⟨hyb, hyfr,
    (hpres rBase (.inl rfl)).trans h.rbase,
    (hpres rCnt (.inr (.inl rfl))).trans h.cnt,
    (hpres rItemBase (.inr (.inr (.inl rfl)))).trans h.item,
    fun i => (hpres (cpReg i) (.inr (.inr (.inr ⟨i, rfl⟩)))).trans (h.cp i)⟩

private theorem EpochRegs.set_eReg {U V w N n base : ℕ} {x : RData rEpoch}
    (h : EpochRegs U V w N n base x) {c : Fin 88} {v : ℕ} (hv : Fits w v)
    (hc : c.val < 52 ∧ c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 13 ∧ c ≠ 14) :
    EpochRegs U V w N n base (x.set (eReg c) v) :=
  let ⟨h52, h0, h1, h13, h14⟩ := hc
  h.of_pres (h.bdd.set hv) (by simp [RData.set, eReg_ne h1.symm, h.fr])
    fun _ hr => by simp [RData.set, hr.ne_eReg ⟨h52, h0, h13, h14⟩]

private theorem EpochRegs.regs_ctx {U V w N n base : ℕ} {x : RData rEpoch}
    (h : EpochRegs U V w N n base x) :
    RegsEncode x (pairSrc cpReg (pairSrc (reg1 rBase) (reg1 rItemBase)))
      (mkCompParams U V w N, (base, base + offCompItems U w N)) :=
  regs_pairSrc (regs_cp_eq h.cp)
    (regs_pairSrc (regs_reg1_eq rBase h.rbase) (regs_reg1_eq rItemBase h.item))

private theorem EpochRegs.regs_cpCnt {U V w N n base : ℕ} {x : RData rEpoch}
    (h : EpochRegs U V w N n base x) :
    x.regs ∘ pairSrc cpReg (reg1 rCnt) = WordEncoding.encode (mkCompParams U V w N, n) :=
  (regs_pairSrc (regs_cp_eq h.cp) (regs_reg1_eq rCnt h.cnt)).eq

private theorem factor_mul_const_mul (k a : ℕ) :
    inEpochFactor * (k * a) = (k * inEpochFactor) * a := by
  rw [Nat.mul_left_comm, Nat.mul_assoc]

private theorem fits_four_add_compactedItemWords {U V w N m base : ℕ}
    (hm : 0 < m) (hfit : Fits w (base + compactedEpochWords U V w N m)) :
    Fits w (4 + compactedItemWords U V w N m) := by
  have hoff := le_offCompItems_225 U w N
  simp only [compactedEpochWords, hm.ne', ↓reduceIte] at hfit
  fits

/-- Execute a frontier-preserving `RealizesBounded` witness from an `EpochRegs` state, rewriting
`memoryState rFr x.toData` to `⟨x.mem, x.frontier⟩` and preserving `EpochRegs`. -/
private theorem execWitness_epoch {U V w N n base L_peak k l : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    (W : RealizesBounded.Witness .exact p input output safe (fun _ _ => 0))
    (hfac : W.factor ≤ inEpochFactor)
    (src : Fin k → Fin rEpoch) (tmp : Fin (l + W.scratchSize + 1) → Fin rEpoch)
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    (hf : ∀ j, tmp j ≠ rFr) (hs : ∀ i, src i ≠ rFr)
    (hkeep : ∀ {reg}, IsEpochReg reg → ∀ j, tmp j ≠ reg)
    (d : δ) {x : RData rEpoch} (hr : EpochRegs U V w N n base x) (hL : x.frontier ≤ L_peak)
    (hin : x.regs ∘ src = input d)
    (hsafe : safe w d ⟨x.mem, x.frontier⟩)
    (hv : (Memory.spec w).ValidHistory ⟨x.mem, x.frontier⟩
      ((Memory.spec w).clientHistory ⟨x.mem, x.frontier⟩ (p d)))
    (hfr_eq : ((Memory.spec 0).clientState ⟨x.mem, x.frontier⟩ (p d)).frontier = x.frontier) :
    ∃ y : RData rEpoch,
      RDemonicExec w L_peak (RCode.ofCode (W.code rFr src tmp)) x
        (inEpochFactor * (memoryCost (p d) ⟨x.mem, x.frontier⟩ + 1)) (· = y) ∧
      EpochRegs U V w N n base y ∧
      y.frontier = x.frontier ∧
      y.mem = ((Memory.spec 0).clientState ⟨x.mem, x.frontier⟩ (p d)).mem ∧
      (⟨y.mem, y.frontier⟩ : Memory.State) = (Memory.spec 0).clientState ⟨x.mem, x.frontier⟩ (p d) ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (W.scratchSize + 1) i)) =
        output ((Memory.spec 0).clientResult ⟨x.mem, x.frontier⟩ (p d)) i) ∧
      ∀ reg, reg ≠ rFr → (∀ j, tmp j ≠ reg) → y.regs reg = x.regs reg := by
  have hms : memoryState rFr x.toData = ⟨x.mem, x.frontier⟩ := Memory.State.ext rfl hr.fr
  obtain ⟨y, hex, hyb, hyf, hm, hout, hframe⟩ :=
    execWitness W hfac rFr src tmp hi hd hf hs d hr.bdd hL hin (hms ▸ hsafe) (hms ▸ hv)
      (by rw [hms, hfr_eq])
  rw [hms] at hex hm hout
  have hy_fr : y.regs rFr = y.frontier :=
    (congrArg Memory.State.frontier hm).trans (hfr_eq.trans hyf.symm)
  have hym : y.mem = ((Memory.spec 0).clientState ⟨x.mem, x.frontier⟩ (p d)).mem :=
    congrArg Memory.State.mem hm
  exact ⟨y, hex,
    hr.of_pres hyb hy_fr fun _ hreg => hframe _ (hreg.ne_eReg (by decide)) (hkeep hreg),
    hyf, hym, Memory.State.ext hym (hyf.trans hfr_eq.symm), hout, hframe⟩

/-- Shared 5-instruction header-count update tail of `inEpochInsertMissTailCode` (`.add`) and
`inEpochDeleteHitTailCode` (`.sub`): updates `rCnt` from `n` to `n'`, writes `n'` to `base + 6`,
and re-establishes `CompactedSplitRep` and `inEpochPotential`. -/
private theorem updateCountAndStore_exec {U V w N n n' n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs' : Dictionary.State U} {s_fix' : Memory.State}
    {x : RData rEpoch} (f : BinOp)
    (hx : x.Bounded w) (hL : x.frontier ≤ L_peak)
    (hfr : x.frontier = base + compactedEpochWords U V w N n')
    (hbase : x.regs rBase = base) (hcnt : x.regs rCnt = n)
    (hfit1 : Fits w 1) (hfit6 : Fits w 6) (hfit_n' : Fits w n')
    (heval : BinOp.evalExact f n 1 = some n')
    (hw : 0 < w)
    (hhdr : RootHeaderValid U V w N n n_init base x.mem)
    (hpar : EpochParamsStored U V w N base x.mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ x.mem)
    (hcard' : (Dictionary.dom s_abs').card = n')
    (hvals' : Dictionary.ValuesBounded V s_abs')
    (hinv' : DictStateInv U V (ghostW w) N 0 θ s_abs' s_fix')
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix' ⟨x.mem, x.frontier⟩) :
    ∃ y : RData rEpoch,
      RDemonicExec w L_peak
        (.seq (.op (.const rOne 1)) <|
         .seq (.op (.exactBin f rCnt rCnt rOne))
              (storeAtOffCode rBase rCnt rCur 6)) x 5 (· = y) ∧
      y.Bounded w ∧
      y.frontier = base + compactedEpochWords U V w N n' ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      inEpochPotential U w N base y =
        (98 * inEpochFactor) * slotPotential N (compGmAt base U w N x.mem) := by
  obtain ⟨hex_o, hx₁b⟩ := RDemonicExec.const_bdd rOne 1 hx hL hfit1
  set x₁ := x.set rOne 1
  set x₂ := x₁.set rCnt n'
  have hex_op := RDemonicExec.exactBin (f := f) (d := rCnt) (i := rCnt) (j := rOne)
    (w := w) (L_peak := L_peak) (x := x₁) hL (v := n')
    (by rw [show x₁.regs rCnt = n by simp [x₁, RData.set, hcnt],
      show x₁.regs rOne = 1 by simp [x₁, RData.set]]; exact heval) hfit_n'
  have h8 : 8 ≤ compactedEpochWords U V w N n' := eight_le_compactedEpochWords U V w N n'
  obtain ⟨hex_st, hyb⟩ := storeAtOffCode_exec (rAddr := rBase) (rSrc := rCnt) (rTmp := rCur)
    (base := base) (val := n') (x := x₂) (hx₁b.set hfit_n') hL
    (eReg_ne (by decide)) (eReg_ne (by decide))
    (by simp [x₂, x₁, RData.set, hbase]) (by simp [x₂, RData.set]) hfit6
    (by simp only [x₂, x₁, RData.set_frontier, hfr]; omega)
  obtain ⟨hsplit_y, hgm_y⟩ := update_hdr_n_preserves_split (n_new := n')
    hw hhdr hpar hhash hcard' hvals' hinv' hcpl
  exact ⟨(x₂.set rCur (base + 6)).write (base + 6) n',
    hex_o.seq_eq (hex_op.seq_eq hex_st), hyb, hfr, hsplit_y,
    by simp [RData.write, RData.set, x₂, x₁, hbase],
    fun addr haddr => Function.update_of_ne (by omega) _ _,
    by unfold inEpochPotential; exact congrArg ((98 * inEpochFactor) * slotPotential N ·) hgm_y⟩

/-- Post-prologue active-epoch state after loading parameters and evaluating `h_q`. -/
private structure ActiveKeyCtx {U : ℕ} (V w N n n_init base : ℕ)
    (θ : QuotHashSeed U N) (s_abs : Dictionary.State U) (u : Fin U)
    (x x' : RData rEpoch) : Prop where
  regs : EpochRegs U V w N n base x'
  ff : x'.frontier = base + compactedEpochWords U V w N n
  hout : x'.regs rHashOut = hValOfSeed U N θ (keyQuotient (bucketBits N) u.val)
  split : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
    ⟨x'.mem, x'.frontier⟩
  env : CompEpochEnv U V w N base (base + offCompItems U w N) n ⟨x'.mem, x'.frontier⟩
  fit_off : Fits w (base + offCompItems U w N)
  out_mem : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → x'.mem a = x.mem a
  gm_eq : compGmAt base U w N x'.mem = compGmAt base U w N x.mem
  hash_reg : x'.regs rHashBase = base + epochHdrWords
  scr_reg : x'.regs rScratchBase = base + offScratch
  u_reg : x'.regs rArgU = u.val
  v_reg : x'.regs rArgV = x.regs rArgV
  hp_reg : ∀ i : Fin 19, x'.regs (hpReg i) =
    mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3 i

/-- Active-epoch context load followed by key-hash evaluation (`loadActiveCtxCode` then
`evalKeyHashCode`), shared by `inEpochQueryCode`, `inEpochInsertCode`, and `inEpochDeleteCode`. -/
private theorem loadActiveKeyHash_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hL : x.frontier ≤ L_peak)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (hcnt : x.regs rCnt = n) (hu_reg : x.regs rArgU = u.val) :
    ∃ x' : RData rEpoch,
      (∀ {rest : RCode .exact rEpoch} {T : ℕ} {y : RData rEpoch},
        RDemonicExec w L_peak rest x' T (· = y) →
        RDemonicExec w L_peak (.seq loadActiveCtxCode (.seq evalKeyHashCode rest)) x
          (45208 * inEpochFactor + 172 + T) (· = y)) ∧
      ActiveKeyCtx V w N n n_init base θ s_abs u x x' := by
  obtain ⟨x₁, hex_ctx, hx₁b, hx₁m, hx₁f, hx₁_base, hx₁_cnt, hx₁_scr, hx₁_hash, hx₁_item, hx₁_fr,
      _, hx₁_u, hx₁_v, hx₁_hp, hx₁_cp⟩ :=
    loadActiveCtxCode_exec hx hn hev hfr hL hsplit hbase hcnt
  obtain ⟨x', hex_kh, hx'b, hx'f, hx'_fr, hx'_hout, hsplit', hx'_out_mem, hx'_pres⟩ :=
    evalKeyHashCode_exec u hx₁b hn hev (hx₁f.trans hfr) (hx₁f.le.trans hL)
      (by rw [hx₁m, hx₁f]; exact hsplit) (hx₁_fr.trans hx₁f.symm) hx₁_hash hx₁_scr
      (hx₁_u.trans hu_reg) hx₁_hp hx₁_cp
  have hx'_ff : x'.frontier = base + compactedEpochWords U V w N n := hx'f.trans (hx₁f.trans hfr)
  obtain ⟨henv', hfit_off⟩ := compEpochEnv_of_split hx'b hn hev hx'_ff hsplit'
  have hout : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → x'.mem a = x.mem a :=
    fun a ha => (hx'_out_mem a ha).trans (congrFun hx₁m a)
  exact ⟨x', fun h => (hex_ctx.seq_eq (hex_kh.seq_eq h)).mono (by omega) fun _ h => h,
    ⟨⟨hx'b, hx'_fr, by simp [hx'_pres, hx₁_base], by simp [hx'_pres, hx₁_cnt],
        by simp [hx'_pres, hx₁_item],
        fun i => by simp [cpReg_ne_eReg, cpReg_lt_88, hx'_pres, hx₁_cp, -val_cpReg]⟩,
      hx'_ff, hx'_hout, hsplit', henv', hfit_off, hout,
      compGmAt_eq_of_scratch_mod henv'.pos_w hout,
      by simp [hx'_pres, hx₁_hash], by simp [hx'_pres, hx₁_scr],
      by simp [hx'_pres, hx₁_u, hu_reg], by simp [hx'_pres, hx₁_v],
      fun i => by simp [hpReg_ne_eReg, hpReg_lt_88, hx'_pres, hx₁_hp, -val_hpReg]⟩⟩

/-- The head of `inEpochQueryCode` and `inEpochDeleteCode`: load `n` from `base + 6`, clear
`rZero`, and branch on `n = 0`. -/
private theorem countHead_exec {w L_peak base n : ℕ} {x : RData rEpoch}
    (hx : x.Bounded w) (hL : x.frontier ≤ L_peak) (hbase : x.regs rBase = base)
    (hfit6 : Fits w 6) (hlt : base + 6 < x.frontier) (hcnt : x.mem (base + 6) = n) :
    let x₂ := ((x.set rCur (base + 6)).set rCnt n).set rZero 0
    x₂.Bounded w ∧
      (∀ {pos neg : RCode .exact rEpoch} {T : ℕ} {y : RData rEpoch}, n = 0 →
        RDemonicExec w L_peak pos x₂ T (· = y) →
        RDemonicExec w L_peak (.seq (loadAtOffCode rBase rCnt rCur 6) <|
          .seq (.op (.const rZero 0)) <| .branch (.eq rCnt rZero) pos neg) x (T + 5) (· = y)) ∧
      (∀ {pos neg : RCode .exact rEpoch} {T : ℕ} {y : RData rEpoch}, n ≠ 0 →
        RDemonicExec w L_peak neg x₂ T (· = y) →
        RDemonicExec w L_peak (.seq (loadAtOffCode rBase rCnt rCur 6) <|
          .seq (.op (.const rZero 0)) <| .branch (.eq rCnt rZero) pos neg) x (T + 6) (· = y)) := by
  intro x₂
  obtain ⟨hex_ld, hx₁b⟩ := loadAtOffCode_exec (rAddr := rBase) (rDst := rCnt) (rTmp := rCur) hx hL
    (eReg_ne (by decide)) hbase hfit6 hlt
  rw [hcnt] at hex_ld hx₁b
  obtain ⟨hex_z, hx₂b⟩ := RDemonicExec.const_bdd rZero 0 hx₁b hL (fits_zero w)
  have hc : (Cond.eq rCnt rZero).Holds x₂.toData ↔ n = 0 := by simp [x₂, RData.set]
  exact ⟨hx₂b,
    fun hn h => (hex_ld.seq_eq (hex_z.seq_eq (.branch_pos (hc.mpr hn) h))).mono (by omega)
      fun _ h => h,
    fun hn h => (hex_ld.seq_eq (hex_z.seq_eq (.branch_neg (mt hc.mp hn) h))).mono (by omega)
      fun _ h => h⟩

/-- The active head of `inEpochQueryCode` and `inEpochDeleteCode`: after `countHead_exec` takes
the `n ≠ 0` branch, load the active context and hash the key `u`. -/
private theorem activeKeyHash_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hL : x.frontier ≤ L_peak)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (hu_reg : x.regs rArgU = u.val) :
    ∃ x₄ : RData rEpoch,
      (∀ {pos rest : RCode .exact rEpoch} {T : ℕ} {y : RData rEpoch},
        RDemonicExec w L_peak rest x₄ T (· = y) →
        RDemonicExec w L_peak (.seq (loadAtOffCode rBase rCnt rCur 6) <|
          .seq (.op (.const rZero 0)) <|
          .branch (.eq rCnt rZero) pos (.seq loadActiveCtxCode (.seq evalKeyHashCode rest))) x
          (45208 * inEpochFactor + 178 + T) (· = y)) ∧
      ActiveKeyCtx V w N n n_init base θ s_abs u x x₄ := by
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  obtain ⟨hx₂b, -, hhead⟩ := countHead_exec hx hL hbase (hx.frontier_fits.of_le (by omega))
    (by omega) hsplit.root_hdr.hdr_n
  obtain ⟨x₄, hctx, hc⟩ :=
    loadActiveKeyHash_exec u hx₂b hn hev hfr hL hsplit (by simp [RData.set, hbase])
      (by simp [RData.set]) (by simp [RData.set, hu_reg])
  exact ⟨x₄, fun h => (hhead hn.ne' (hctx h)).mono (by omega) fun _ h => h,
    ⟨hc.regs, hc.ff, hc.hout, hc.split, hc.env, hc.fit_off, hc.out_mem, hc.gm_eq, hc.hash_reg,
      hc.scr_reg, hc.u_reg, by simpa [RData.set] using hc.v_reg, hc.hp_reg⟩⟩

/-- Shared postcondition of the per-operation active execution theorems (`inEpochQueryCode`,
`inEpochInsertCode`, `inEpochDeleteCode`), leaving 10 instructions of slack for top-level
`rTag` dispatch in `inEpochOpCode_active_demonicExec`. -/
private def ActiveOpPost {U : ℕ} (V w N n_init base L_peak : ℕ)
    (θ : QuotHashSeed U N) (s_abs : Dictionary.State U) (o : Dynamic.Op U)
    (c : RCode .exact rEpoch) (x : RData rEpoch) : Prop :=
  let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
  let n' := (Dictionary.dom s_abs').card
  ∃ (y : RData rEpoch) (steps : ℕ),
    RDemonicExec w L_peak c x steps (· = y) ∧
    decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
    y.Bounded w ∧
    y.frontier = base + compactedEpochWords U V w N n' ∧
    CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
      ⟨y.mem, y.frontier⟩ ∧
    y.regs rBase = base ∧
    (∀ addr < base, y.mem addr = x.mem addr) ∧
    steps + inEpochPotential U w N base y ≤
      inEpochPotential U w N base x + (inEpochBaseCharge - 10) +
        (12 * inEpochFactor) *
          probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
            (Dictionary.dom s_abs) (opKey o)


/-! ## Section 4: Per-Operation Active Execution Proofs -/

private theorem inEpochInsertMissTailCode_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) (v : ℕ)
    {s_fix : Memory.State} {x : RData rEpoch}
    (hr : EpochRegs U V w N n base x) (hn : 0 < n) (hn_lt_N : n < N)
    (henv : CompEpochEnv U V w N base (base + offCompItems U w N) n ⟨x.mem, x.frontier⟩)
    (hL : x.frontier ≤ L_peak)
    (hL_peak : base + compactedEpochWords U V w N (n + 1) ≤ L_peak)
    (hfit_peak : Fits w (base + compactedEpochWords U V w N (n + 1)))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (htot : totalSlots N (compGmAt base U w N x.mem) = n)
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix ⟨x.mem, x.frontier⟩)
    (hx_ff : x.frontier = base + compactedEpochWords U V w N n)
    (hx_b : x.regs rBucket = feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val)
    (hx_m : x.regs rMicro = mOfSeed U N θ (keyQuotient (bucketBits N) u.val))
    (hx_u : x.regs rArgU = u.val) (hx_v : x.regs rArgV = v)
    (hv_lt_V : v < V) (hvals' : Dictionary.ValuesBounded V (Function.update s_abs u (some v)))
    (hn'_eq : (Dictionary.dom (Function.update s_abs u (some v))).card = n + 1)
    (hhit : ((Memory.spec 0).clientResult s_fix
      (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val),
          keyQuotient (bucketBits N) u.val),
          mOfSeed U N θ (keyQuotient (bucketBits N) u.val)))).1.1 ≠ 1) :
    ∃ (y : RData rEpoch) (steps_m : ℕ),
      RDemonicExec w L_peak inEpochInsertMissTailCode x steps_m (· = y) ∧
      y.Bounded w ∧
      y.frontier = base + compactedEpochWords U V w N (n + 1) ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N (n + 1) n_init θ
        (Function.update s_abs u (some v)) ⟨y.mem, y.frontier⟩ ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      steps_m + inEpochPotential U w N base y ≤
        (98 * inEpochFactor) * slotPotential N (compGmAt base U w N x.mem) +
          202 * inEpochFactor + 22 := by
  set b := feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val
  set m := mOfSeed U N θ (keyQuotient (bucketBits N) u.val)
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have hfr_fit := hr.bdd.frontier_fits
  have hce_pos1 : compactedEpochWords U V w N (n + 1) =
      offCompItems U w N + compactedItemWords U V w N (n + 1) := by
    unfold compactedEpochWords; simp
  have hce_pos0 : compactedEpochWords U V w N n =
      offCompItems U w N + compactedItemWords U V w N n := by
    unfold compactedEpochWords; rw [ite_eq_right hn.ne']
  obtain ⟨x₆, hex_gd, hr₆, hx₆f, hx₆m, -, hout_gd, hframe_gd⟩ :=
    execWitness_epoch wGrowDelta factor_wGrowDelta_le srcGrowDelta tmpGrowDelta
      tmpGrowDelta_inj srcGrowDelta_ne_tmp tmpGrowDelta_ne_rFr srcGrowDelta_ne_rFr
      (fun h => tmpGrowDelta_ne_reg h.lt_88 (h.ne_eReg (by decide)))
      (mkCompParams U V w N, n) hr hL hr.regs_cpCnt
      ⟨U, V, N, henv.pos_w, hn_lt_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
        fits_four_add_compactedItemWords (Nat.succ_pos n) hfit_peak⟩
      (validProg_compGrowDeltaGen _ _ ⟨hr.wf, Nat.zero_le _⟩)
      (by rw [clientState_compGrowDeltaGenProg])
  rw [memoryCost_compGrowDeltaGenProg, zero_add, mul_one] at hex_gd
  rw [clientState_compGrowDeltaGenProg] at hx₆m
  set Δ := compactedItemWords U V w N (n + 1) - compactedItemWords U V w N n
  have hΔ_le2 : Δ ≤ 2 :=
    compactedItemWords_succ_sub_le_two henv.pos_w henv.lt_pow_U.le henv.le_pow_V
  have hx₆_k : x₆.regs rK = Δ := by
    have h0 := hout_gd 0
    rw [tmpGrowDelta_out, clientResult_compGrowDeltaGenProg henv.pos_w] at h0; exact h0
  have hfr_plus_Δ : x₆.frontier + Δ = base + compactedEpochWords U V w N (n + 1) := by
    have := compactedItemWords_mono (U := U) (V := V) (w := w) (N := N) (by omega : n ≤ n + 1)
    rw [hx₆f, hx_ff, hce_pos0, hce_pos1]; dsimp only [Δ]; omega
  have hex_gz := growZeroCode_exec (L_peak := L_peak) hr₆.bdd rGrow_nodup (by fits)
    (by rw [hx₆_k, hfr_plus_Δ]; exact hL_peak) (by rw [hx₆_k, hfr_plus_Δ]; exact hfit_peak)
  set x₇ := growZeroPost rK rRes rCur rIdx rZero rOne x₆
  set x₈ := x₇.set rFr (base + compactedEpochWords U V w N (n + 1))
  have hx₈_ff : x₈.frontier = base + compactedEpochWords U V w N (n + 1) := by
    change x₆.frontier + x₆.regs rK = _; rw [hx₆_k, hfr_plus_Δ]
  obtain ⟨hex_add_fr, hx₈b⟩ := RDemonicExec.add_bdd (x := x₇) rFr rFr rK
    (base + compactedEpochWords U V w N (n + 1))
    (growZeroPost_bounded hr₆.bdd (by fits) (by rw [hx₆_k, hfr_plus_Δ]; exact hfit_peak))
    (hx₈_ff.le.trans hL_peak) (by simp [x₇, growZeroPost, hr₆.fr, hx₆_k, hfr_plus_Δ]) hfit_peak
  have hr₈ : EpochRegs U V w N n base x₈ :=
    hr₆.of_pres hx₈b
      (by simp only [x₈, RData.set_regs, Function.update_self]; exact hx₈_ff.symm)
      fun _ hreg => by
        simp only [x₈, x₇, growZeroPost, RData.set_regs,
          Function.update_of_ne (hreg.ne_eReg (c := 1) (by decide)),
          Function.update_of_ne (hreg.ne_eReg (c := 9) (by decide)),
          Function.update_of_ne (hreg.ne_eReg (c := 10) (by decide)),
          Function.update_of_ne (hreg.ne_eReg (c := 8) (by decide)),
          Function.update_of_ne (hreg.ne_eReg (c := 12) (by decide)),
          Function.update_of_ne (hreg.ne_eReg (c := 11) (by decide))]
  have hx₈_pres : ∀ {c : Fin 88}, c ∉ ({1, 7, 8, 9, 10, 11, 12} : Finset (Fin 88)) →
      x₈.regs (eReg c) = x.regs (eReg c) := by
    intro c hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have h6 := hframe_gd (eReg c) (eReg_ne hmem.1)
      (tmpGrowDelta_ne_reg (eReg_lt_88 c) (eReg_ne hmem.2.1))
    simp [x₈, x₇, growZeroPost, RData.set, hmem, h6]
  have hmem8 : x₈.mem = x.mem := hx₆m
  have henv_grown : CompEpochEnv U V w N base (base + offCompItems U w N) (n + 1)
      ⟨x₈.mem, x₈.frontier⟩ :=
    ⟨henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, le_rfl,
      by change _ ≤ x₈.frontier; rw [hx₈_ff, hce_pos1]; omega⟩
  obtain ⟨hpre_app, hfr_app, hcost_app, s_fix', hinv', hcpl'⟩ :=
    compInsertMiss_dict_spec (s := ⟨x.mem, x.frontier⟩) henv_grown hmem8 hinv hcpl
      (htot.symm ▸ hn_lt_N) (by rw [htot]) u v hv_lt_V hhit
  set d_app := ((((mkCompParams U V w N, (base, base + offCompItems U w N)), (b, m)), (u.val, v)))
  have hin_app : x₈.regs ∘ srcInsAppend = WordEncoding.encode d_app :=
    (regs_pairSrc
      (regs_pairSrc hr₈.regs_ctx
        (regs_pairSrc
          (regs_reg1_eq rBucket ((hx₈_pres (by decide)).trans hx_b))
          (regs_reg1_eq rMicro ((hx₈_pres (by decide)).trans hx_m))))
      (regs_pairSrc
        (regs_reg1_eq rArgU ((hx₈_pres (by decide)).trans hx_u))
        (regs_reg1_eq rArgV ((hx₈_pres (by decide)).trans hx_v)))).eq
  obtain ⟨x₉, hex_app, hr₉, hx₉f, hx₉m, hs9_eq, -, -⟩ :=
    execWitness_epoch wInsAppend factor_wInsAppend_le srcInsAppend tmpInsAppend
      tmpInsAppend_inj srcInsAppend_ne_tmp tmpInsAppend_ne_rFr srcInsAppend_ne_rFr
      (fun h => tmpInsAppend_ne_reg h.lt_88) d_app hr₈ (hx₈_ff.le.trans hL_peak) hin_app hpre_app
      (validProg_compInsertAppendNewGen hpre_app ⟨hr₈.wf, Nat.zero_le _⟩) hfr_app.frontier_eq
  obtain ⟨hhdr9, hpar9, hhash9, hbelow9⟩ :=
    hdr_params_hash_of_opFrame (s := ⟨x₈.mem, x₈.frontier⟩)
      (hmem8 ▸ hsplit.root_hdr) (hmem8 ▸ hsplit.params_stored)
      (hmem8 ▸ hsplit.hash_rep) (hs9_eq ▸ hfr_app)
  obtain ⟨y, hex_tail, hyb, hy_ff, hsplit_y, hy_base, hbelow_y, hpot_y⟩ :=
    updateCountAndStore_exec .add hr₉.bdd ((hx₉f.trans hx₈_ff).le.trans hL_peak)
      (hx₉f.trans hx₈_ff) hr₉.rbase hr₉.cnt (by fits) (by fits)
      (by fits [henv.le_U, henv.lt_pow_U]) rfl henv.pos_w
      hhdr9 hpar9 hhash9 hn'_eq hvals' hinv' (hs9_eq ▸ hcpl')
  have hmul := Nat.mul_le_mul_left inEpochFactor hcost_app
  refine ⟨y, _,
    hex_gd.seq_eq (hex_gz.seq_eq (hex_add_fr.seq_eq (hex_app.seq_eq hex_tail))),
    hyb, hy_ff, hsplit_y, hy_base,
    fun addr haddr =>
      (hbelow_y addr haddr).trans ((hbelow9 addr haddr).trans (congrFun hmem8 addr)),
    ?_⟩
  rw [hpot_y, hx₉m, hx₆_k]
  simp only [mul_add, mul_one, factor_mul_const_mul] at hmul ⊢
  omega

private theorem inEpochQueryCode_active_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hL : x.frontier ≤ L_peak)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (hu_reg : x.regs rArgU = u.val) :
    ActiveOpPost V w N n_init base L_peak θ s_abs (.query u) inEpochQueryCode x := by
  obtain ⟨x₄, hpre, c⟩ := activeKeyHash_exec u hx hn hev hfr hL hsplit hbase hu_reg
  obtain ⟨s_fix₄, hinv₄, htot₄, hcpl₄⟩ := c.split.coupled
  obtain ⟨hpre_q, hst_q, hres_q, hcost_q⟩ :=
    compQueryWithHashGenProg_dict_spec c.env c.fit_off hinv₄ hcpl₄ htot₄.le u
  set d_q := ((mkCompParams U V w N, (base, base + offCompItems U w N)),
    (u.val, hValOfSeed U N θ (keyQuotient (bucketBits N) u.val)))
  have hin_q : x₄.regs ∘ srcKeyHashOp = WordEncoding.encode d_q :=
    (regs_pairSrc c.regs.regs_ctx
      (regs_pairSrc (regs_reg1_eq rArgU c.u_reg) (regs_reg1_eq rHashOut c.hout))).eq
  obtain ⟨y, hex_q, hry, hyf, hym, -, hout_q, -⟩ :=
    execWitness_epoch wQuery factor_wQuery_le srcKeyHashOp tmpQuery
      tmpQuery_inj srcKeyHashOp_ne_tmpQuery tmpQuery_ne_rFr srcKeyHashOp_ne_rFr
      (fun h => tmpQuery_ne_reg h.lt_88 (h.ne_eReg (by decide)) (h.ne_eReg (by decide)))
      d_q c.regs (c.ff.le.trans (hfr ▸ hL)) hin_q hpre_q
      (validProg_compQueryWithHashGen hpre_q ⟨c.regs.wf, Nat.zero_le _⟩) (by rw [hst_q])
  rw [hst_q] at hym
  have hmul := Nat.mul_le_mul_left inEpochFactor hcost_q
  have hf1 := one_le_inEpochFactor
  have hn'_eq : (Dictionary.dom s_abs).card = n := hsplit.card_eq
  refine ⟨y, _, hpre hex_q,
    decode_query_optionWords u (s_abs u) y.regs
      (by simpa only [tmpQuery_out_0, hres_q] using hout_q 0)
      (by simpa only [tmpQuery_out_1, hres_q] using hout_q 1),
    hry.bdd, by rw [hyf, c.ff, hn'_eq], by rw [hym, hyf, hn'_eq]; exact c.split, hry.rbase,
    fun addr haddr => by rw [hym]; exact c.out_mem addr (Or.inl (by omega)), ?_⟩
  have hpot : inEpochPotential U w N base y = inEpochPotential U w N base x := by
    unfold inEpochPotential; rw [hym, c.gm_eq]
  rw [hpot]; dsimp only [opKey]; unfold inEpochBaseCharge
  simp only [mul_add, mul_one, factor_mul_const_mul] at hmul ⊢
  omega

private theorem inEpochInsertCode_active_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) (v : ℕ) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs (.insert u v))
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hL_peak : base + inEpochPeakWords V w N n s_abs (.insert u v) ≤ L_peak)
    (hfit_peak : Fits w (base + inEpochPeakWords V w N n s_abs (.insert u v)))
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (hu_reg : x.regs rArgU = u.val) (hv_reg : x.regs rArgV = v) :
    ActiveOpPost V w N n_init base L_peak θ s_abs (.insert u v) inEpochInsertCode x := by
  dsimp only [ActiveOpPost, Dynamic.spec, opKey]
  set s_abs' := Function.update s_abs u (some v)
  set n' := (Dictionary.dom s_abs').card
  have hv_lt_V : v < V := hval.1.2
  have hvals' : Dictionary.ValuesBounded V s_abs' :=
    Dynamic.valuesBounded_step_of_valid (n_max := U) hsplit.vals_lt hval.1
  have hL : x.frontier ≤ L_peak := by
    rw [hfr]
    exact (Nat.add_le_add_left (compactedEpochWords_mono (le_max_left n n')) base).trans hL_peak
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have hfr_fit := hx.frontier_fits
  obtain ⟨hex_ld, hx₁b⟩ := loadAtOffCode_exec (rAddr := rBase) (rDst := rCnt) (rTmp := rCur)
    (off := 6) hx hL (eReg_ne (by decide)) hbase (by fits) (by omega)
  have hcnt : x.mem (base + 6) = n := hsplit.root_hdr.hdr_n
  rw [hcnt] at hex_ld hx₁b
  obtain ⟨x₃, hctx, c⟩ :=
    loadActiveKeyHash_exec u hx₁b hn hev hfr hL hsplit (by simp [RData.set, hbase])
      (by simp [RData.set]) (by simp [RData.set, hu_reg])
  have hx₃_v : x₃.regs rArgV = v := c.v_reg.trans (by simp [RData.set, hv_reg])
  obtain ⟨s_fix₃, hinv₃, htot₃, hcpl₃⟩ := c.split.coupled
  obtain ⟨hpre_sr, hst_sr, hres_sr, hf_iff, _, hcost_sr⟩ :=
    compInsertSearchWithHashGenProg_dict_spec c.env c.fit_off hinv₃ hcpl₃ htot₃.le u
  set q := keyQuotient (bucketBits N) u.val
  set b := feistelBucket (bucketBits N) (hValOfSeed U N θ) u.val
  set m := mOfSeed U N θ q
  set res_sb := (Memory.spec 0).clientResult s_fix₃
    (searchBucketProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (((0, b), q), m))
  set d_sr := ((mkCompParams U V w N, (base, base + offCompItems U w N)),
    (u.val, hValOfSeed U N θ q))
  have hin_sr : x₃.regs ∘ srcKeyHashOp = WordEncoding.encode d_sr :=
    (regs_pairSrc c.regs.regs_ctx
      (regs_pairSrc (regs_reg1_eq rArgU c.u_reg) (regs_reg1_eq rHashOut c.hout))).eq
  obtain ⟨x₄, hex_sr, hr₄, hx₄f, hx₄m, -, hout_sr, hframe_sr⟩ :=
    execWitness_epoch wInsSearch factor_wInsSearch_le srcKeyHashOp tmpInsSearch
      tmpInsSearch_inj srcKeyHashOp_ne_tmpInsSearch tmpInsSearch_ne_rFr srcKeyHashOp_ne_rFr
      (fun h => tmpInsSearch_ne_reg h.lt_88 (h.ne_eReg (by decide)) (h.ne_eReg (by decide))
        (h.ne_eReg (by decide)) (h.ne_eReg (by decide)))
      d_sr c.regs (c.ff.le.trans (hfr ▸ hL)) hin_sr hpre_sr
      (validProg_compInsertSearchWithHashGen hpre_sr ⟨c.regs.wf, Nat.zero_le _⟩) (by rw [hst_sr])
  rw [hst_sr] at hx₄m
  have hx₄_found : x₄.regs rFound = res_sb.1.1 := by
    have h := hout_sr 0; rw [tmpInsSearch_out, hres_sr] at h; exact h.trans (encode_pair2_0 ..)
  have hx₄_phys : x₄.regs rPhys = res_sb.2 := by
    have h := hout_sr 1; rw [tmpInsSearch_out, hres_sr] at h; exact h.trans (encode_pair2_1 ..)
  have hx₄_b : x₄.regs rBucket = b := by
    have h := hout_sr 2; rw [tmpInsSearch_out, hres_sr] at h; exact h.trans (encode_pair2_2 ..)
  have hx₄_m : x₄.regs rMicro = m := by
    have h := hout_sr 3; rw [tmpInsSearch_out, hres_sr] at h; exact h.trans (encode_pair2_3 ..)
  have hx₄_pres : ∀ reg, reg ≠ rFr → reg.val < 88 →
      reg ≠ rFound → reg ≠ rPhys → reg ≠ rBucket → reg ≠ rMicro → x₄.regs reg = x₃.regs reg :=
    fun reg h1 h88 hf hp hb hm => hframe_sr reg h1 (tmpInsSearch_ne_reg h88 hf hp hb hm)
  set x₅ := x₄.set rOne 1
  have hex_o := RDemonicExec.const (B := .exact) (w := w) (d := rOne) (v := 1) (x := x₄)
    ((hx₄f.trans c.ff).le.trans (hfr ▸ hL)) (by fits)
  have hr₅ : EpochRegs U V w N n base x₅ := hr₄.set_eReg (by fits) (by decide)
  have hx₅_ff : x₅.frontier = base + compactedEpochWords U V w N n := hx₄f.trans c.ff
  have hx₅_u : x₅.regs rArgU = u.val := by simp [x₅, RData.set, hx₄_pres, c.u_reg]
  have hx₅_v : x₅.regs rArgV = v := by simp [x₅, RData.set, hx₄_pres, hx₃_v]
  have hroute : ∀ {T : ℕ} {y : RData rEpoch}, RDemonicExec w L_peak
      (.branch (.eq rFound rOne) (RCode.ofCode (wWriteVal.code rFr srcWriteVal tmpWriteVal))
        inEpochInsertMissTailCode) x₅ T (· = y) →
      RDemonicExec w L_peak inEpochInsertCode x
        (3 + (45208 * inEpochFactor + 172 +
          (inEpochFactor * (memoryCost (compInsertSearchWithHashGenProg d_sr)
            ⟨x₃.mem, x₃.frontier⟩ + 1) + (1 + T)))) (· = y) := fun h =>
    hex_ld.seq_eq (hctx (hex_sr.seq_eq (hex_o.seq_eq h)))
  have hmul_sr := Nat.mul_le_mul_left inEpochFactor hcost_sr
  have hf1_ge := one_le_inEpochFactor
  have hs5_eq : (⟨x₅.mem, x₅.frontier⟩ : Memory.State) = ⟨x₃.mem, x₃.frontier⟩ :=
    Memory.State.ext hx₄m hx₄f
  by_cases hhit : res_sb.1.1 = 1
  · have hsome : (s_abs u).isSome := hf_iff.mp hhit
    have hn'_eq : n' = n := by
      dsimp only [n', s_abs']
      rw [Dictionary.dom_insert s_abs u v,
        Finset.insert_eq_of_mem (Dictionary.mem_dom_iff_isSome.mpr hsome), hsplit.card_eq]
    obtain ⟨hpre_wv, hfr_wv, hgm_wv, hcost_wv, s_fix', hinv', hcpl'⟩ :=
      compInsertHit_dict_spec c.env c.fit_off hinv₃ hcpl₃ htot₃.le u v hv_lt_V hhit
    set d_wv := (((mkCompParams U V w N, (base, base + offCompItems U w N)), res_sb.2), v)
    have hin_wv : x₅.regs ∘ srcWriteVal = WordEncoding.encode d_wv :=
      (regs_pairSrc (regs_pairSrc hr₅.regs_ctx
        (regs_reg1_eq rPhys (by simp [x₅, RData.set, hx₄_phys])))
        (regs_reg1_eq rArgV hx₅_v)).eq
    obtain ⟨y, hex_wv, hry, hyf, hym_wv, hsy_eq, -, -⟩ :=
      execWitness_epoch wWriteVal factor_wWriteVal_le srcWriteVal tmpWriteVal
        tmpWriteVal_inj srcWriteVal_ne_tmp tmpWriteVal_ne_rFr srcWriteVal_ne_rFr
        (fun h => tmpWriteVal_ne_reg h.lt_88) d_wv hr₅ (hx₅_ff.le.trans (hfr ▸ hL)) hin_wv
        (hs5_eq ▸ hpre_wv)
        (validProg_compWritePhysValGen (hs5_eq ▸ hpre_wv) ⟨hr₅.wf, Nat.zero_le _⟩)
        (hs5_eq ▸ hfr_wv).frontier_eq
    obtain ⟨hhdr_y, hpar_y, hhash_y, hbelow_y⟩ :=
      hdr_params_hash_of_opFrame (hx₄m ▸ c.split.root_hdr) (hx₄m ▸ c.split.params_stored)
        (hx₄m ▸ c.split.hash_rep) (hsy_eq ▸ hs5_eq ▸ hfr_wv)
    rw [hs5_eq] at hym_wv hex_wv
    have hsplit_y : CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ := by
      rw [hn'_eq]
      exact ⟨hhdr_y, hpar_y, hhash_y, hn'_eq ▸ rfl, hvals', s_fix', hinv',
        by rw [hym_wv, hgm_wv]; exact htot₃, by rw [hsy_eq, hs5_eq]; exact hcpl'⟩
    have hmul_wv := Nat.mul_le_mul_left inEpochFactor hcost_wv
    refine ⟨y, _,
      hroute (.branch_pos (by simp [x₅, RData.set, hx₄_found, hhit]) hex_wv),
      rfl, hry.bdd, by rw [hyf, hx₅_ff, hn'_eq], hsplit_y, hry.rbase,
      fun addr haddr => (hbelow_y addr haddr).trans
        ((congrFun hx₄m addr).trans (c.out_mem addr (Or.inl (by omega)))), ?_⟩
    have hpot_eq : inEpochPotential U w N base y = inEpochPotential U w N base x := by
      unfold inEpochPotential; rw [hym_wv, hgm_wv, c.gm_eq]; rfl
    rw [hpot_eq]; unfold inEpochBaseCharge
    simp only [mul_add, mul_one, factor_mul_const_mul] at hmul_sr hmul_wv ⊢
    omega
  · have hnot_mem : u ∉ Dictionary.dom s_abs :=
      mt Dictionary.mem_dom_iff_isSome.mp (mt hf_iff.mpr hhit)
    have hn'_eq : n' = n + 1 := by
      dsimp only [n', s_abs']
      rw [Dictionary.dom_insert s_abs u v, Finset.card_insert_of_notMem hnot_mem, hsplit.card_eq]
    have hn_lt_N : n < N := by
      have hev' : EpochValid U n' N := hval.2
      rw [hn'_eq] at hev'
      rcases hev' with ⟨hn0, _⟩ | ⟨_, hn1N, _, _⟩
      · exact absurd hn0 (Nat.succ_ne_zero n)
      · exact hn1N
    have hpeak_eq : inEpochPeakWords V w N n s_abs (.insert u v) =
        compactedEpochWords U V w N (n + 1) := by
      unfold inEpochPeakWords
      change compactedEpochWords U V w N (max n n') = _
      rw [hn'_eq, max_eq_right (Nat.le_succ n)]
    obtain ⟨y, steps_m, hex_miss, hyb, hy_ff, hsplit_y, hy_base, hbelow_y, hcost_m⟩ :=
      inEpochInsertMissTailCode_exec u v hr₅ hn hn_lt_N (hs5_eq ▸ c.env)
        (hx₅_ff.le.trans (hfr ▸ hL)) (hpeak_eq ▸ hL_peak) (hpeak_eq ▸ hfit_peak)
        (hs5_eq ▸ c.split) hinv₃ (hx₄m ▸ htot₃) (hs5_eq ▸ hcpl₃) hx₅_ff
        (by simp [x₅, RData.set, hx₄_b, b]) (by simp [x₅, RData.set, hx₄_m, m, q]) hx₅_u hx₅_v
        hv_lt_V hvals' hn'_eq hhit
    refine ⟨y, _,
      hroute (.branch_neg (by simp [x₅, RData.set, hx₄_found, hhit]) hex_miss),
      rfl, hyb, by rw [hy_ff, hn'_eq], by rw [hn'_eq]; exact hsplit_y, hy_base,
      fun addr haddr => (hbelow_y addr haddr).trans
        ((congrFun hx₄m addr).trans (c.out_mem addr (Or.inl (by omega)))), ?_⟩
    rw [show compGmAt base U w N x₅.mem = compGmAt base U w N x.mem from
      hx₄m.symm ▸ c.gm_eq] at hcost_m
    unfold inEpochPotential at hcost_m ⊢; unfold inEpochBaseCharge
    simp only [mul_add, mul_one, factor_mul_const_mul] at hmul_sr hcost_m ⊢
    omega

private theorem inEpochDeleteHitTailCode_exec {U V w N n n' n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs' : Dictionary.State U}
    {s_fix' : Memory.State} {x : RData rEpoch}
    (hr : EpochRegs U V w N n base x) (hn : 0 < n) (hn'_pos : 0 < n') (hn'_eq : n' = n - 1)
    (hcard' : (Dictionary.dom s_abs').card = n')
    (hvals' : Dictionary.ValuesBounded V s_abs')
    (hev : EpochValid U n N)
    (hw : 0 < w) (hNU : N ≤ U) (hltU : U < 2 ^ w) (hleV : V ≤ 2 ^ w)
    (hL : x.frontier ≤ L_peak)
    (hhdr : RootHeaderValid U V w N n n_init base x.mem)
    (hpar : EpochParamsStored U V w N base x.mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ x.mem)
    (hinv' : DictStateInv U V (ghostW w) N 0 θ s_abs' s_fix')
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix' ⟨x.mem, x.frontier⟩)
    (hx_ff : x.frontier = base + compactedEpochWords U V w N n) :
    ∃ (y : RData rEpoch) (steps_h : ℕ),
      RDemonicExec w L_peak inEpochDeleteHitTailCode x steps_h (· = y) ∧
      y.Bounded w ∧
      y.frontier = base + compactedEpochWords U V w N n' ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      inEpochPotential U w N base y =
        (98 * inEpochFactor) * slotPotential N (compGmAt base U w N x.mem) ∧
      steps_h ≤ inEpochFactor + 18 := by
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have hfr_fit := hr.bdd.frontier_fits
  have hce_n : compactedEpochWords U V w N n =
      offCompItems U w N + compactedItemWords U V w N n := by
    unfold compactedEpochWords; rw [ite_eq_right hn.ne']
  have hce_n' : compactedEpochWords U V w N n' =
      offCompItems U w N + compactedItemWords U V w N n' := by
    unfold compactedEpochWords; rw [ite_eq_right hn'_pos.ne']
  obtain ⟨x₁₀, hex_sd, hr₁₀, hx₁₀f, hx₁₀m, -, hout_sd, -⟩ :=
    execWitness_epoch wShrinkDelta factor_wShrinkDelta_le srcShrinkDelta tmpShrinkDelta
      tmpShrinkDelta_inj srcShrinkDelta_ne_tmp tmpShrinkDelta_ne_rFr srcShrinkDelta_ne_rFr
      (fun h => tmpShrinkDelta_ne_reg h.lt_88 (h.ne_eReg (by decide)))
      (mkCompParams U V w N, n) hr hL hr.regs_cpCnt
      ⟨U, V, N, hw, hn, hNU, hltU, hleV, rfl,
        fits_four_add_compactedItemWords hn (hx_ff ▸ hr.bdd.frontier_fits)⟩
      (validProg_compShrinkDeltaGen _ _ ⟨hr.wf, Nat.zero_le _⟩)
      (by rw [clientState_compShrinkDeltaGenProg])
  rw [memoryCost_compShrinkDeltaGenProg, zero_add, mul_one] at hex_sd
  rw [clientState_compShrinkDeltaGenProg] at hx₁₀m
  set Δ := compactedItemWords U V w N n - compactedItemWords U V w N (n - 1)
  have hΔ_le2 : Δ ≤ 2 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    dsimp only [Δ]; conv_lhs => rw [hn_eq]
    exact compactedItemWords_succ_sub_le_two hw hltU.le hleV
  have hx₁₀_k : x₁₀.regs rK = Δ := by
    have h0 := hout_sd 0
    rw [tmpShrinkDelta_out, clientResult_compShrinkDeltaGenProg hw] at h0; exact h0
  have hm_iw := compactedItemWords_mono (U := U) (V := V) (w := w) (N := N) (Nat.sub_le n 1)
  have hfr_sub_Δ : x₁₀.frontier - Δ = base + compactedEpochWords U V w N n' := by
    rw [hx₁₀f, hx_ff, hce_n, hce_n', hn'_eq]; dsimp only [Δ]; omega
  have hk_le_fr : x₁₀.regs rK ≤ x₁₀.frontier := by
    rw [hx₁₀_k, hx₁₀f, hx_ff, hce_n]; dsimp only [Δ]; omega
  have hex_sh := shrinkCode_exec hr₁₀.bdd rShrink_nodup (by fits) (hx₁₀f.le.trans hL) hk_le_fr
  set x₁₁ := shrinkPost rK rIdx rZero rOne x₁₀
  have hx₁₁_ff : x₁₁.frontier = base + compactedEpochWords U V w N n' := by
    change x₁₀.frontier - x₁₀.regs rK = _; rw [hx₁₀_k, hfr_sub_Δ]
  have hL_sh : x₁₁.frontier ≤ L_peak := by
    rw [hx₁₁_ff]
    exact (Nat.add_le_add_left (compactedEpochWords_mono (by omega : n' ≤ n)) base).trans
      (hx_ff ▸ hL)
  have hclr_below : ∀ a < base + compactedEpochWords U V w N n', x₁₁.mem a = x.mem a :=
    fun a ha => by
      change clear x₁₀.mem (x₁₀.frontier - x₁₀.regs rK) (x₁₀.regs rK) a = x.mem a
      rw [hx₁₀_k, hfr_sub_Δ, clear_of_not_owns (by simp only [Block.Owns]; omega), hx₁₀m]
  have hfr_sh : CompOpFrame base (base + offCompItems U w N) U V w N n
      ⟨x.mem, x.frontier⟩ ⟨x₁₁.mem, x.frontier⟩ :=
    ⟨rfl, fun a _ hi => by
      change clear x₁₀.mem (x₁₀.frontier - x₁₀.regs rK) (x₁₀.regs rK) a = x.mem a
      rw [hx₁₀_k, hfr_sub_Δ,
        clear_of_not_owns (by simp only [Block.Owns, hn'_eq] at *; dsimp only [Δ]; omega),
        hx₁₀m]⟩
  obtain ⟨hhdr11, hpar11, hhash11, _⟩ := hdr_params_hash_of_opFrame hhdr hpar hhash hfr_sh
  obtain ⟨hlm11, hgm11, htd11, hdt11⟩ := compMeta_congr (metaBase := base) (U := U) (N := N)
    hw (fun a _ ha => hclr_below a (by rw [hce_n']; omega))
  have htot8 : epochTotalSlots N (compGmAt base U w N x.mem) = n' := by
    change totalSlots N (compGmAt base U w N x.mem) = n'
    rw [hcpl.gm_eq]; exact hinv'.htot.trans hcard'
  have hq11 := compQuotAt_congr (itemBase := base + offCompItems U w N) (U := U) (V := V)
    (N := N) (n := n') hw fun a ha => hclr_below a (by rw [hce_n']; omega)
  have hv11 := compValAt_congr (itemBase := base + offCompItems U w N) (U := U) (V := V)
    (N := N) (n := n') hw fun a ha => hclr_below a (by rw [hce_n']; omega)
  have hcpl11 : FixedCoupled base (base + offCompItems U w N) U V w N s_fix'
      ⟨x₁₁.mem, x₁₁.frontier⟩ :=
    hcpl.of_views_eq htot8 hlm11 hgm11 htd11 hdt11 hq11 hv11
  obtain ⟨y, hex_tail, hyb, hy_ff, hsplit_y, hy_base, hbelow_y, hpot_y⟩ :=
    updateCountAndStore_exec .sub (shrinkPost_bounded hr₁₀.bdd (by fits) hk_le_fr) hL_sh hx₁₁_ff
      (by simp [shrinkPost, hr₁₀.rbase]) (by simp [shrinkPost, hr₁₀.cnt])
      (by fits) (by fits) (by fits [(epochValid_iff_capacity_bounds.mp hev).1])
      (by simp [BinOp.evalExact, show 1 ≤ n from hn, hn'_eq])
      hw hhdr11 hpar11 hhash11 hcard' hvals' hinv' hcpl11
  refine ⟨y, _, hex_sd.seq_eq (hex_sh.seq_eq hex_tail), hyb, hy_ff, hsplit_y, hy_base,
    fun addr haddr => (hbelow_y addr haddr).trans (hclr_below addr (Nat.lt_add_right _ haddr)),
    by rw [hpot_y, hgm11], by rw [hx₁₀_k]; omega⟩

private theorem inEpochDeleteCode_active_exec {U V w N n n_init base L_peak : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (u : Fin U) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs (.delete u))
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hL : x.frontier ≤ L_peak)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (hu_reg : x.regs rArgU = u.val) :
    ActiveOpPost V w N n_init base L_peak θ s_abs (.delete u) inEpochDeleteCode x := by
  dsimp only [ActiveOpPost, Dynamic.spec, opKey]
  set s_abs' := Function.update s_abs u none
  set n' := (Dictionary.dom s_abs').card
  have hvals' : Dictionary.ValuesBounded V s_abs' :=
    Dynamic.valuesBounded_delete hsplit.vals_lt u
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  have hfit1 : Fits w 1 := hx.frontier_fits.of_le (by omega)
  obtain ⟨x₄, hpre, c⟩ := activeKeyHash_exec u hx hn hev hfr hL hsplit hbase hu_reg
  set x₅ := x₄.set rHq (x₄.regs rHashOut)
  have hex_cp_hq := RDemonicExec.copy (B := .exact) (w := w) (d := rHq) (s := rHashOut) (x := x₄)
    (c.ff.le.trans (hfr ▸ hL))
  have hr₅ : EpochRegs U V w N n base x₅ :=
    c.regs.set_eReg (c.regs.bdd.regs_fits rHashOut) (by decide)
  obtain ⟨s_fix₄, hinv₄, htot₄, hcpl₄⟩ := c.split.coupled
  set q := keyQuotient (bucketBits N) u.val
  set h_q := hValOfSeed U N θ q
  set d_prep := ((mkCompParams U V w N, (base, base + offCompItems U w N)), (u.val, h_q))
  obtain ⟨found0, j_del0, phys_del0, q_last0, hres_prep0, _, hpre_prep, hst_prep,
      hq_last0_lt, _, _, _, _⟩ :=
    compDeleteWithHashGenProg_dict_spec (s_mid := ⟨x₄.mem, x₄.frontier⟩)
      c.env c.fit_off hinv₄ hcpl₄ htot₄.le rfl (fun _ _ => rfl) u
  have hx₅_u : x₅.regs rArgU = u.val := by simp [x₅, RData.set, c.u_reg]
  have hx₅_hq : x₅.regs rHq = h_q := by simp [x₅, RData.set, c.hout, h_q, q]
  have hin_prep : x₅.regs ∘ srcDelPrep = WordEncoding.encode d_prep :=
    (regs_pairSrc hr₅.regs_ctx
      (regs_pairSrc (regs_reg1_eq rArgU hx₅_u) (regs_reg1_eq rHq hx₅_hq))).eq
  obtain ⟨x₆, hex_prep, hr₆, hx₆f, hx₆m, -, hout_prep, hframe_prep⟩ :=
    execWitness_epoch wDelPrep factor_wDelPrep_le srcDelPrep tmpDelPrep
      tmpDelPrep_inj srcDelPrep_ne_tmp tmpDelPrep_ne_rFr srcDelPrep_ne_rFr
      (fun h => tmpDelPrep_ne_reg h.lt_88 (h.ne_eReg (by decide)) (h.ne_eReg (by decide))
        (h.ne_eReg (by decide)) (h.ne_eReg (by decide)))
      d_prep hr₅ (c.ff.le.trans (hfr ▸ hL)) hin_prep hpre_prep
      (validProg_compDeletePrepWithHashGen hpre_prep ⟨hr₅.wf, Nat.zero_le _⟩)
      (by dsimp only [x₅, RData.set_mem, RData.set_frontier, d_prep, h_q, q]; rw [hst_prep])
  dsimp only [x₅, RData.set_mem, RData.set_frontier, d_prep, h_q, q] at hex_prep hx₆m hout_prep
  rw [hst_prep] at hx₆m
  have hx₆_ff : x₆.frontier = base + compactedEpochWords U V w N n := hx₆f.trans c.ff
  have hx₆_found : x₆.regs rFound = found0 := by
    have h := hout_prep 0; rw [tmpDelPrep_out, hres_prep0] at h; exact h.trans (encode_left4_0 ..)
  have hx₆_jdel : x₆.regs rJDel = j_del0 := by
    have h := hout_prep 1; rw [tmpDelPrep_out, hres_prep0] at h; exact h.trans (encode_left4_1 ..)
  have hx₆_phys : x₆.regs rPhys = phys_del0 := by
    have h := hout_prep 2; rw [tmpDelPrep_out, hres_prep0] at h; exact h.trans (encode_left4_2 ..)
  have hx₆_quot : x₆.regs rQuot = q_last0 := by
    have h := hout_prep 3; rw [tmpDelPrep_out, hres_prep0] at h; exact h.trans (encode_left4_3 ..)
  have hx₆_pres : ∀ reg, reg ≠ rFr → reg.val < 88 →
      reg ≠ rFound → reg ≠ rJDel → reg ≠ rPhys → reg ≠ rQuot → x₆.regs reg = x₅.regs reg :=
    fun reg h1 h88 hf hj hp hq => hframe_prep reg h1 (tmpDelPrep_ne_reg h88 hf hj hp hq)
  obtain ⟨x₇, hex_h2, hx₇b, hx₇f, hx₇_fr, hx₇_hout, hsplit₇, hx₇_out_mem, hx₇_pres⟩ :=
    runEvalHashAtQuot hr₆.bdd hn hev hx₆_ff (hx₆_ff.le.trans (hfr ▸ hL))
      (by rw [hx₆m, hx₆f]; exact c.split) hr₆.fr
      (by simp [hx₆_pres, x₅, RData.set, c.hash_reg])
      (by simp [hx₆_pres, x₅, RData.set, c.scr_reg]) hx₆_quot
      (fun i => by simp [hpReg_ne_eReg, hpReg_lt_88, hx₆_pres, x₅, RData.set, c.hp_reg, -val_hpReg])
      hq_last0_lt
  have hx₇_ff : x₇.frontier = base + compactedEpochWords U V w N n := hx₇f.trans hx₆_ff
  have hr₇ : EpochRegs U V w N n base x₇ :=
    hr₆.of_pres hx₇b hx₇_fr fun _ hreg =>
      hx₇_pres _ (hreg.ne_eReg (by decide)) hreg.lt_88 (hreg.ne_eReg (by decide))
  have hmid_out : ∀ a, base + offCompLM U w N ≤ a → x₇.mem a = x₄.mem a := fun a ha => by
    have : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
    exact (hx₇_out_mem a (Or.inr (by omega))).trans (congrFun hx₆m a)
  obtain ⟨found, j_del, phys_del, q_last, hres_prep, hf_iff, _, _, _,
      hpre_fin, hfr_fin, ⟨s_fix', hinv', hcpl'⟩, hcost_del⟩ :=
    compDeleteWithHashGenProg_dict_spec (s_mid := ⟨x₇.mem, x₇.frontier⟩)
      c.env c.fit_off hinv₄ hcpl₄ htot₄.le (hx₇_ff.trans c.ff.symm) hmid_out u
  have hquad_eq := hres_prep.symm.trans hres_prep0
  simp only [Prod.mk.injEq] at hquad_eq
  rcases hquad_eq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  set d_fin := ((((mkCompParams U V w N, (base, base + offCompItems U w N)), (u.val, h_q)),
    ((found, j_del), phys_del)), hValOfSeed U N θ q_last)
  have hx₇_found : x₇.regs rFound = found := by simp [hx₇_pres, hx₆_found]
  have hin_fin : x₇.regs ∘ srcDelFin = WordEncoding.encode d_fin :=
    (regs_pairSrc
      (regs_pairSrc
        (regs_pairSrc hr₇.regs_ctx
          (regs_pairSrc
            (regs_reg1_eq rArgU (by simp [hx₇_pres, hx₆_pres, hx₅_u]))
            (regs_reg1_eq rHq (by simp [hx₇_pres, hx₆_pres, hx₅_hq]))))
        (regs_pairSrc
          (regs_pairSrc (regs_reg1_eq rFound hx₇_found)
            (regs_reg1_eq rJDel (by simp [hx₇_pres, hx₆_jdel])))
          (regs_reg1_eq rPhys (by simp [hx₇_pres, hx₆_phys]))))
      (regs_reg1_eq rHashOut hx₇_hout)).eq
  obtain ⟨x₈, hex_fin, hr₈, hx₈f, hx₈m, hs8_eq, -, hframe_fin⟩ :=
    execWitness_epoch wDelFin factor_wDelFin_le srcDelFin tmpDelFin
      tmpDelFin_inj srcDelFin_ne_tmp tmpDelFin_ne_rFr srcDelFin_ne_rFr
      (fun h => tmpDelFin_ne_reg h.lt_88) d_fin hr₇ (hx₇_ff.le.trans (hfr ▸ hL)) hin_fin hpre_fin
      (validProg_compDeleteFinishWithHashGen hpre_fin ⟨hr₇.wf, Nat.zero_le _⟩) hfr_fin.frontier_eq
  obtain ⟨hhdr8, hpar8, hhash8, hbelow8⟩ :=
    hdr_params_hash_of_opFrame hsplit₇.root_hdr hsplit₇.params_stored hsplit₇.hash_rep
      (hs8_eq ▸ hfr_fin)
  have hx₈_unch : ∀ reg, reg ≠ rFr → reg.val < 88 → x₈.regs reg = x₇.regs reg :=
    fun reg h1 h88 => hframe_fin reg h1 (tmpDelFin_ne_reg h88)
  have hx₈_ff : x₈.frontier = base + compactedEpochWords U V w N n := hx₈f.trans hx₇_ff
  set x₉ := x₈.set rOne 1
  have hex_o := RDemonicExec.const (B := .exact) (d := rOne) (x := x₈)
    (hx₈_ff.le.trans (hfr ▸ hL)) hfit1
  have hr₉ : EpochRegs U V w N n base x₉ := hr₈.set_eReg hfit1 (by decide)
  have hbelow_x₈ : ∀ addr < base, x₈.mem addr = x.mem addr := fun addr haddr =>
    (hbelow8 addr haddr).trans
      ((hx₇_out_mem addr (Or.inl (Nat.lt_add_right offScratch haddr))).trans
        ((congrFun hx₆m addr).trans
          (c.out_mem addr (Or.inl (Nat.lt_add_right offScratch haddr)))))
  have hcpl8 : FixedCoupled base (base + offCompItems U w N) U V w N s_fix'
      ⟨x₈.mem, x₈.frontier⟩ := hs8_eq ▸ hcpl'
  have hmul_del := Nat.mul_le_mul_left inEpochFactor hcost_del
  rw [← hx₈m, c.gm_eq] at hmul_del
  have hf1_ge := one_le_inEpochFactor
  have hroute : ∀ {T : ℕ} {y : RData rEpoch}, RDemonicExec w L_peak
      (.branch (.eq rFound rOne) inEpochDeleteHitTailCode (.op (.copy rZero rZero))) x₉ T (· = y) →
      RDemonicExec w L_peak inEpochDeleteCode x
        (45208 * inEpochFactor + 178 + (1 + (_ + (_ + (_ + (1 + T)))))) (· = y) := fun h =>
    hpre (hex_cp_hq.seq_eq (hex_prep.seq_eq (hex_h2.seq_eq (hex_fin.seq_eq (hex_o.seq_eq h)))))
  by_cases hhit : found = 1
  · have hsome : (s_abs u).isSome := hf_iff.mp hhit
    have hn'_eq : n' = n - 1 := by
      dsimp only [n', s_abs']
      rw [Dynamic.card_dom_delete_eq_of_isSome hsome, hsplit.card_eq]
    have hn'_pos : 0 < n' := by
      have hnN := (epochValid_iff_capacity_bounds.mp hev).1
      have hNn' := (epochValid_iff_capacity_bounds.mp
        (show EpochValid U n' N from hval.2)).2.1
      lia
    obtain ⟨y, steps_h, hex_hit, hyb, hy_ff, hsplit_y, hy_base, hbelow_y, hpot_y, hsteps_h⟩ :=
      inEpochDeleteHitTailCode_exec hr₉ hn hn'_pos hn'_eq rfl hvals' hev
        c.env.pos_w c.env.le_U c.env.lt_pow_U c.env.le_pow_V (hx₈_ff.le.trans (hfr ▸ hL))
        hhdr8 hpar8 hhash8 hinv' hcpl8 hx₈_ff
    refine ⟨y, _,
      hroute (.branch_pos (by simp [x₉, RData.set, hx₈_unch, hx₇_found, hhit]) hex_hit),
      rfl, hyb, hy_ff, hsplit_y, hy_base,
      fun addr haddr => (hbelow_y addr haddr).trans (hbelow_x₈ addr haddr), ?_⟩
    rw [hpot_y]; dsimp only [x₉, RData.set_mem]
    unfold inEpochPotential inEpochBaseCharge
    simp only [mul_add, mul_one, factor_mul_const_mul] at hmul_del ⊢
    omega
  · have hs_abs'_eq : s_abs' = s_abs :=
      Function.update_eq_self_iff.mpr (Option.not_isSome_iff_eq_none.mp (mt hf_iff.mpr hhit)).symm
    have hn'_eq : n' = n := by dsimp only [n']; rw [hs_abs'_eq, hsplit.card_eq]
    set y := x₉.set rZero (x₉.regs rZero)
    have hsplit_y : CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ := by
      rw [hn'_eq]
      refine ⟨hhdr8, hpar8, hhash8, by rw [hs_abs'_eq, hsplit.card_eq], hvals', s_fix', hinv', ?_,
        hcpl8⟩
      change totalSlots N (compGmAt base U w N x₈.mem) = n
      rw [hcpl8.gm_eq]; exact hinv'.htot.trans hn'_eq
    refine ⟨y, _,
      hroute (.branch_neg (by simp [x₉, RData.set, hx₈_unch, hx₇_found, hhit])
        (RDemonicExec.copy (B := .exact) (w := w) (d := rZero) (s := rZero) (x := x₉)
          (hx₈_ff.le.trans (hfr ▸ hL)))),
      rfl, hr₉.bdd.set (hr₉.bdd.regs_fits rZero),
      by change x₈.frontier = _; rw [hx₈_ff, hn'_eq],
      hsplit_y, by simp [y, RData.set, hr₉.rbase], hbelow_x₈, ?_⟩
    change _ + (98 * inEpochFactor) * slotPotential N (compGmAt base U w N x₈.mem) ≤ _
    unfold inEpochPotential inEpochBaseCharge
    simp only [mul_add, mul_one, factor_mul_const_mul] at hmul_del ⊢
    omega


/-! ## Section 5: Main Operational Execution, `1 · OPT` `PeakFrontierLe`, and `O(1)` Expectation -/

private noncomputable def opCodeOf {U : ℕ} : Dynamic.Op U → RCode .exact rEpoch
  | .query _ => inEpochQueryCode
  | .insert _ _ => inEpochInsertCode
  | .delete _ => inEpochDeleteCode

/-- Dispatch on `rTag` at the head of `inEpochOpCode`, setting `rZero := 0`, `rOne := 1`, and
routing each operation to its per-operation program within 6 overhead instructions. -/
private theorem opDispatch_exec {U w L_peak base : ℕ} {o : Dynamic.Op U} {x : RData rEpoch}
    (hx : x.Bounded w) (hL : x.frontier ≤ L_peak) (hfit1 : Fits w 1)
    (hbase : x.regs rBase = base) (harg : argMatch o x.regs) :
    let x₁ := (x.set rZero 0).set rOne 1
    x₁.Bounded w ∧ x₁.regs rBase = base ∧ argMatch o x₁.regs ∧
      ∀ {T : ℕ} {P : RData rEpoch → Prop},
        RDemonicExec w L_peak (opCodeOf o) x₁ T P →
        RDemonicExec w L_peak inEpochOpCode x (T + 6) P := by
  intro x₁
  obtain ⟨s_z0, hx₀b⟩ := RDemonicExec.const_bdd rZero 0 hx hL (fits_zero w)
  obtain ⟨s_o1, hx₁b⟩ := RDemonicExec.const_bdd rOne 1 hx₀b hL hfit1
  refine ⟨hx₁b, by simp [x₁, RData.set, hbase], ?_, ?_⟩
  · cases o <;> simpa [argMatch, x₁, RData.set] using harg
  · intro T P hex
    cases o with
    | query u =>
      exact (s_z0.seq_eq (s_o1.seq_eq (.branch_pos (by simp [RData.set, harg.1]) hex))).mono
        (by omega) fun _ h => h
    | insert u v =>
      exact (s_z0.seq_eq (s_o1.seq_eq (.branch_neg (by simp [RData.set, harg.1])
        (.branch_pos (by simp [RData.set, harg.1]) hex)))).mono (by omega) fun _ h => h
    | delete u =>
      exact (s_z0.seq_eq (s_o1.seq_eq (.branch_neg (by simp [RData.set, harg.1])
        (.branch_neg (by simp [RData.set, harg.1]) hex)))).mono (by omega) fun _ h => h

/-- **Active-Epoch Seeded Operational Execution (`inEpochOpCode_active_demonicExec`):**
For any active epoch (`0 < n`, latent seed `θ : QuotHashSeed U N`) and any `o : Dynamic.Op U`
satisfying `InEpochValid V N s_abs o`, `inEpochOpCode` executes deterministically in `steps`
instructions, keeps the hardware frontier `≤ base + inEpochPeakWords V w N n s_abs o` at every
step, decodes the exact `Dynamic.spec` result, preserves `CompactedSplitRep` at the **same** latent
seed `θ`, preserves `rBase` and caller memory `< base`, and satisfies the potential-amortized step
bound `steps + Φ(y) ≤ Φ(x) + inEpochBaseCharge + (12 * inEpochFactor) * probeExcess`. -/
theorem inEpochOpCode_active_demonicExec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : RData rEpoch}
    (hx : x.Bounded w) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs rBase = base) (harg : argMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : RData rEpoch) (steps : ℕ),
      RDemonicExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode x steps (· = y) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      y.Bounded w ∧
      y.frontier = base + compactedEpochWords U V w N n' ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
        ⟨y.mem, y.frontier⟩ ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) ∧
      steps + inEpochPotential U w N base y ≤
        inEpochPotential U w N base x + inEpochBaseCharge +
          (12 * inEpochFactor) *
            probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
              (Dictionary.dom s_abs) (opKey o) := by
  intro s_abs' n'
  have hL : x.frontier ≤ base + inEpochPeakWords V w N n s_abs o := by
    rw [hfr]; exact Nat.add_le_add_left (compactedEpochWords_mono (le_max_left n n')) base
  have h8 : 8 ≤ compactedEpochWords U V w N n := eight_le_compactedEpochWords U V w N n
  obtain ⟨hx₁b, hx₁_base, harg₁, hdisp⟩ :=
    opDispatch_exec hx hL (hx.frontier_fits.of_le (by omega)) hbase harg
  have hpost : ActiveOpPost V w N n_init base (base + inEpochPeakWords V w N n s_abs o) θ s_abs o
      (opCodeOf o) ((x.set rZero 0).set rOne 1) := by
    cases o with
    | query u =>
      exact inEpochQueryCode_active_exec u hx₁b hn hev hfr hL hsplit hx₁_base harg₁.2
    | insert u v =>
      exact inEpochInsertCode_active_exec u v hx₁b hn hev hval hfr le_rfl hfit hsplit
        hx₁_base harg₁.2.1 harg₁.2.2
    | delete u =>
      exact inEpochDeleteCode_active_exec u hx₁b hn hev hval hfr hL hsplit hx₁_base harg₁.2
  obtain ⟨y, st, hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow, hcost⟩ := hpost
  have hpot1 : inEpochPotential U w N base ((x.set rZero 0).set rOne 1) =
      inEpochPotential U w N base x := rfl
  have hf1_ge := one_le_inEpochFactor
  rw [hpot1] at hcost
  exact ⟨y, _, hdisp hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow,
    by unfold inEpochBaseCharge at hcost ⊢; omega⟩

/-- **In-Epoch Compacted Representation Execution (`inEpochOpCode_demonicExec`):**
For every resting `CompactedRep U V w N n n_init base s_abs x` (both `n = 0` and `0 < n`) and every
`o : Dynamic.Op U` satisfying `InEpochValid V N s_abs o`, `inEpochOpCode` executes without faulting
under peak hardware frontier `base + inEpochPeakWords V w N n s_abs o`, returns the `Dynamic.spec`
output via `decode o`, and preserves `CompactedRep`, `rBase`, and caller memory `< base`. -/
theorem inEpochOpCode_demonicExec {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : RData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (hbase : x.regs rBase = base) (harg : argMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : RData rEpoch) (steps : ℕ),
      RDemonicExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode x steps (· = y) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      CompactedRep U V w N n' n_init base s_abs' y ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) := by
  intro s_abs' n'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN0 : N = 0 := by rcases hrep.epoch_inv with ⟨_, hN0⟩ | ⟨h1, _, _, _⟩ <;> omega
    subst hN0
    have hs_none : ∀ u : Fin U, s_abs u = none := fun u => by
      by_contra hne
      exact Finset.notMem_empty u ((Finset.card_eq_zero.mp hrep.card_eq) ▸
        Dictionary.mem_dom_iff_isSome.mpr (Option.ne_none_iff_isSome.mp hne))
    set L_peak := base + inEpochPeakWords V w 0 0 s_abs o
    have hL : x.frontier ≤ L_peak := by
      rw [hrep.frontier_eq]
      exact Nat.add_le_add_left (compactedEpochWords_mono (Nat.zero_le _)) base
    have h8 : 8 ≤ compactedEpochWords U V w 0 0 := eight_le_compactedEpochWords U V w 0 0
    have hfit_x := hrep.bounded.frontier_fits
    obtain ⟨hx₁b, hx₁_base, -, hdisp⟩ :=
      opDispatch_exec hrep.bounded hL (hfit_x.of_le (by rw [hrep.frontier_eq]; omega)) hbase harg
    obtain ⟨hx₃b, hhead, -⟩ := countHead_exec hx₁b hL hx₁_base
      (hfit_x.of_le (by rw [hrep.frontier_eq]; omega))
      (by simp only [RData.set_frontier, hrep.frontier_eq]; omega) hrep.root_hdr.hdr_n
    set x₃ := ((((x.set rZero 0).set rOne 1).set rCur (base + 6)).set rCnt 0).set rZero 0
    have mkEmptyRep : ∀ {y : RData rEpoch}, y.Bounded w → y.frontier = x.frontier →
        y.mem = x.mem → CompactedRep U V w 0 0 n_init base s_abs y := fun hyb hyf hym =>
      ⟨hyb, hyf.trans hrep.frontier_eq, hym ▸ hrep.root_hdr, hrep.fits_U, hrep.pos_U, hrep.pos_V,
        hrep.card_eq, hrep.vals_lt, hrep.epoch_inv, fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
    cases o with
    | query u =>
      obtain ⟨s_ot, hx₄b⟩ := RDemonicExec.const_bdd rOutTag 0 hx₃b hL (fits_zero w)
      obtain ⟨s_ov, hyb⟩ := RDemonicExec.const_bdd rOutVal 0 hx₄b hL (fits_zero w)
      set y := (x₃.set rOutTag 0).set rOutVal 0
      exact ⟨y, _, hdisp (hhead rfl (s_ot.seq_eq s_ov)),
        by simp [decode, y, RData.set, hs_none u],
        by rw [show n' = 0 from hrep.card_eq]
           exact mkEmptyRep hyb rfl rfl,
        by simp [y, x₃, RData.set, hbase], fun _ _ => rfl⟩
    | insert u v =>
      exfalso
      have hn'_pos : 1 ≤ n' := Finset.card_pos.mpr
        ⟨u, by dsimp only [s_abs']; rw [Dictionary.dom_insert]; exact Finset.mem_insert_self u _⟩
      have hev' : EpochValid U n' 0 := hval.2
      rcases hev' with ⟨hn0, _⟩ | ⟨_, hnN, _, _⟩ <;> omega
    | delete u =>
      have hs_eq : s_abs' = s_abs := Function.update_eq_self_iff.mpr (hs_none u).symm
      have hn'_eq : n' = 0 := by dsimp only [n']; rw [hs_eq, hrep.card_eq]
      set y := x₃.set rZero (x₃.regs rZero)
      exact ⟨y, _,
        hdisp (hhead rfl (RDemonicExec.copy (B := .exact) (w := w) (d := rZero) (s := rZero)
          (x := x₃) hL)),
        rfl,
        by rw [hn'_eq, hs_eq]; exact mkEmptyRep (hx₃b.set (hx₃b.regs_fits rZero)) rfl rfl,
        by simp [y, x₃, RData.set, hbase], fun _ _ => rfl⟩
  · obtain ⟨θ, hsplit⟩ := hrep.active_inv hn
    obtain ⟨y, steps, hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow, _⟩ :=
      inEpochOpCode_active_demonicExec o hrep.bounded hn hrep.epoch_inv hval hrep.frontier_eq
        hsplit hbase harg hfit
    exact ⟨y, steps, hex, hdec, compactedRep_of_split hyb hyf hval.2 hsplit_y, hy_base, hbelow⟩

/-- **In-Epoch Distributional Execution (`inEpochOpCode_execRCodeDist`):**
Lifts `inEpochOpCode_demonicExec` directly to `ExecRCodeDist`, certifying fault-freedom across all
adaptive adversaries, exact `CompactedRep` preservation, and `1 · OPT` peak hardware frontier
bounded by `base + Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem inEpochOpCode_execRCodeDist {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : RData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (hbase : x.regs rBase = base) (harg : argMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    ∃ (y : RData rEpoch) (steps : ℕ),
      ExecRCodeDist w inEpochOpCode x (PMF.pure y) steps
        (base + Dynamic.succinctWords 1355 441 U V w (max n n')) ∧
      decode o y.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      CompactedRep U V w N n' n_init base s_abs' y ∧
      y.regs rBase = base ∧
      (∀ addr < base, y.mem addr = x.mem addr) := by
  obtain ⟨hw, _, _⟩ := rootHeaderValid_bounds hrep.bounded hrep.root_hdr
  obtain ⟨y, steps, hex, hdec, hy_rep, hy_base, hbelow⟩ :=
    inEpochOpCode_demonicExec o hrep hval hbase harg hfit
  have hle_succ := Nat.add_le_add_left
    (inEpochPeakWords_le_succinctWords hw hrep.fits_U hrep.pos_U hrep.pos_V hrep.epoch_inv hval)
    base
  exact ⟨y, steps, (ExecRCodeDist.of_demonicExec hex).mono_peak hle_succ,
    hdec, hy_rep, hy_base, hbelow⟩

/-- **Stepwise `1 · OPT` Hardware-Frontier Certificate (`inEpochOpCode_peakFrontierLe`):**
Throughout execution of `inEpochOpCode.program rOutTag` on any valid in-epoch operation, the active
hardware word frontier never exceeds `base + Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem inEpochOpCode_peakFrontierLe {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : RData rEpoch}
    (hrep : CompactedRep U V w N n n_init base s_abs x)
    (hval : InEpochValid V N s_abs o)
    (hbase : x.regs rBase = base) (harg : argMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    PeakFrontierLe w
      (base + Dynamic.succinctWords 1355 441 U V w
        (max n (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card))
      (inEpochOpCode.program rOutTag) ⟨0, x⟩ := by
  obtain ⟨_, _, hex_dist, _, _, _, _⟩ :=
    inEpochOpCode_execRCodeDist o hrep hval hbase harg hfit
  exact (hex_dist.toExecRProgramDist rOutTag).peakFrontierLe

/-- **Uniform-Seed $O(1)$ Expected Amortized In-Epoch Bound (`inEpochOpCode_expected_amortized`):**
For any seed-indexed family `xOf : QuotHashSeed U N → RData rEpoch` representing `s_abs` in an
active epoch (`0 < n`, `EpochValid U n N`, `InEpochValid V N s_abs o`), `inEpochOpCode` transitions
each `xOf θ` to `yOf θ` in `stepsOf θ` instructions with expected amortized cost at most the
parameter-free constant `inEpochCharge` under `PMF.uniformOfFintype (QuotHashSeed U N)`. -/
theorem inEpochOpCode_expected_amortized {U V w N n n_init base : ℕ}
    {s_abs : Dictionary.State U} (o : Dynamic.Op U)
    (xOf : QuotHashSeed U N → RData rEpoch)
    (hn : 0 < n) (hev : EpochValid U n N) (hval : InEpochValid V N s_abs o)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o))
    (hx_bdd : ∀ θ, (xOf θ).Bounded w)
    (hx_fr : ∀ θ, (xOf θ).frontier = base + compactedEpochWords U V w N n)
    (hx_split : ∀ θ, CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨(xOf θ).mem, (xOf θ).frontier⟩)
    (hx_base : ∀ θ, (xOf θ).regs rBase = base)
    (hx_arg : ∀ θ, argMatch o (xOf θ).regs) :
    let s_abs' := ((Dynamic.spec U V U).stepFn s_abs o).1
    let n' := (Dictionary.dom s_abs').card
    let μ := PMF.uniformOfFintype (QuotHashSeed U N)
    ∃ (yOf : QuotHashSeed U N → RData rEpoch) (stepsOf : QuotHashSeed U N → ℕ),
      (∀ θ,
        RDemonicExec w (base + inEpochPeakWords V w N n s_abs o) inEpochOpCode
          (xOf θ) (stepsOf θ) (· = yOf θ) ∧
        decode o (yOf θ).regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
        (yOf θ).Bounded w ∧
        (yOf θ).frontier = base + compactedEpochWords U V w N n' ∧
        CompactedSplitRep base (base + offCompItems U w N) U V w N n' n_init θ s_abs'
          ⟨(yOf θ).mem, (yOf θ).frontier⟩ ∧
        (yOf θ).regs rBase = base ∧
        (∀ addr < base, (yOf θ).mem addr = (xOf θ).mem addr)) ∧
      (∑' θ, μ θ * ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞)) ≤
        (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) + inEpochCharge := by
  intro s_abs' n' μ
  choose yOf stepsOf hspec using fun θ =>
    inEpochOpCode_active_demonicExec o (hx_bdd θ) hn hev hval (hx_fr θ) (hx_split θ)
      (hx_base θ) (hx_arg θ) hfit
  refine ⟨yOf, stepsOf, fun θ => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hspec θ
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨hnN, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
    obtain ⟨θ₀⟩ : Nonempty (QuotHashSeed U N) := inferInstance
    have hpr_le := tsum_uniform_probeExcess_reducedPolyHash_le_five hNU (Dictionary.dom s_abs)
      (opKey o) ((Finset.card_erase_le ..).trans ((hx_split θ₀).card_eq ▸ hnN))
    have hpt : ∀ θ ∈ μ.support,
        ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞) ≤
          (inEpochPotential U w N base (xOf θ) : ℝ≥0∞) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞) +
              (inEpochBaseCharge : ℝ≥0∞)) := fun θ _ => by
      obtain ⟨_, _, _, _, _, _, _, hle⟩ := hspec θ
      have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr hle
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc ⊢
      rw [add_assoc, add_comm (inEpochBaseCharge : ℝ≥0∞)] at hc
      exact hc
    calc (∑' θ, μ θ * ((stepsOf θ + inEpochPotential U w N base (yOf θ) : ℕ) : ℝ≥0∞))
        ≤ ∑' θ, μ θ * ((inEpochPotential U w N base (xOf θ) : ℝ≥0∞) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞) +
              (inEpochBaseCharge : ℝ≥0∞))) :=
          Cslib.Probability.PMF.tsum_mul_mono_support μ hpt
      _ = (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) +
            ((12 * inEpochFactor : ℝ≥0∞) *
              (∑' θ, μ θ * (probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
                (Dictionary.dom s_abs) (opKey o) : ℝ≥0∞)) +
              (inEpochBaseCharge : ℝ≥0∞)) := by
          simp only [mul_add _ (inEpochPotential U w N base (xOf _) : ℝ≥0∞),
            CompleteLattice.summable.tsum_add CompleteLattice.summable]
          congr 1
          exact Cslib.Probability.PMF.tsum_mul_affine μ _ _ _
      _ ≤ (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) +
            ((12 * inEpochFactor : ℝ≥0∞) * 5 + (inEpochBaseCharge : ℝ≥0∞)) := by
          gcongr
      _ = (∑' θ, μ θ * (inEpochPotential U w N base (xOf θ) : ℝ≥0∞)) + inEpochCharge := by
          have h60 : (12 * inEpochFactor : ℝ≥0∞) * 5 = (60 : ℝ≥0∞) * inEpochFactor := by
            rw [mul_right_comm]
            exact congrArg (· * (inEpochFactor : ℝ≥0∞)) (by norm_cast)
          rw [inEpochCharge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h60,
            add_comm (60 * (inEpochFactor : ℝ≥0∞))]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
