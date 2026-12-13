/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.AlgoReduce
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildPrefix
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionResizableRand
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Four-Russians Compilation, Backend, and Whole-Algorithm Reduction Tests

Covers `extendBitOps` per-op caps, `prefixIndex`, `StorageBackend.wordAligned` equations +
`Tabulatable.ofStep` initialization triples, `LookupEmitter.wordAligned`, non-vacuous execution
checks for `compileCode`, `compileCodeReloc`, `compileRCodeReloc`, `buildPrefixTableCode`, and
`buildBankCode`, `AlgoReduce` regression witnesses for `clipData`, `projMixed`, `capMixedCode`,
`elimMixed_execBounded_of_lowering`, `elimMixed_execCodeDist_of_lowering`, and
`elimMixed_execBounded`, and shared non-vacuity witnesses for deterministic and randomized
`Resizable` Four-Russians elimination (`elimMixed_resizableStateTransition`,
`elimMixed_resizableStateTransition_reloc_zero`, `elimMixed_resizableRandStateTransition`,
`elimMixed_resizableRandStateTransition_reloc_zero`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussians

open Cslib
open Cslib.WordRAM Cslib.WordRAM.Resizable Cslib.WordRAM.Realization
open Cslib.WordRAM.FourRussians Cslib.Probability
open Cslib.DataStructure Cslib.DataStructure.Memory

/-! ## Concrete `extendBitOps` and `prefixIndex` -/

private def oneOps : Fin 1 → BitOp := ![popcountBitOp]
private def oneCaps? : Fin 1 → Option ℕ := fun _ => some 1

example : prefixIndex 0 0 = 1 := rfl
example : prefixIndex 2 3 = 7 := rfl
example : prefixIndex 2 3 ≠ prefixIndex 3 3 := by decide
example : ¬(extendBitOps .standard oneOps oneCaps?).ReadsWidth (.inr (0 : Fin 1)) := by
  simp [extendBitOps]

/-! ## `StorageBackend.wordAligned` equations and `Tabulatable.ofStep` -/

private abbrev concreteLayout : TableLayout := ⟨0, 2, 2, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

example : StorageBackend.wordAligned.words 4 2 16 = 4 := by simp
example : StorageBackend.wordAligned.lookupCost = 1 ∧ StorageBackend.wordAligned.writeCost = 1 := by
  simp
example : StorageBackend.wordAligned.read concreteLayout
    (StorageBackend.wordAligned.write concreteLayout concreteMem.mem 1 3) 1 = 3 := by
  simp [concreteLayout]

private def trivialConstTable (S : StorageBackend)
    (hone : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
      (fun _ => 2 * (0 + S.writeCost)) (fun _ _ => 1)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
    (fun _ => 0) (fun _ _ => 1)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2)
    (fun h => h) (fun _ _ => by decide) (fun _ => pure 1) hone
    (by
      realize
      obtain ⟨hw, hv, _, _⟩ := h
      rw [← hw]
      exact (by decide : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by
        have h1 := hv.1.2.1
        have h2 := hv.2.2
        omega)))
    (fun hwf _ _ hprev => Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hprev⟩)

example : Memory.FramedTriple 16 concreteMem
    (do
      (trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
      StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
    3 (StorageBackend.wordAligned.region concreteLayout)
    fun r t => r = 1 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps concreteMem.frontier := by
    simp [concreteLayout]
  have htriple : Memory.FramedTriple 16 concreteMem
      (do
        (trivialConstTable StorageBackend.wordAligned
          StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
        StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
      (2 * (0 + StorageBackend.wordAligned.writeCost) + StorageBackend.wordAligned.lookupCost)
      (StorageBackend.wordAligned.region concreteLayout)
      fun r t => r = 1 ∧ t.frontier = 10 := by
    refine Memory.FramedTriple.bind_same
      (((trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).triple_init concreteMem_wf
          ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
    intro _ t ⟨hfr, _, hrep⟩
    have hok' : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps t.frontier := hfr ▸ hok
    have hlk : Memory.FramedTriple 16 t (StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
        StorageBackend.wordAligned.lookupCost ∅ fun r u => r = 1 ∧ u = t :=
      (StorageBackend.wordAligned.triple_lookup hok' (by decide)).mono le_rfl
        fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (hrep 1 (by decide)), ht⟩
    exact (hlk.frame_mono (Set.empty_subset _)).mono le_rfl
      fun r _ ⟨hr, hu⟩ => ⟨hr, hu ▸ hfr⟩
  simpa using htriple

/-! ## Non-vacuous `LookupEmitter.wordAligned`, `compileCode`, and relocated checks -/

private abbrev oneLayout : TableLayout := ⟨0, 4, 1, 8⟩

private abbrev oneBank : TableBank StorageBackend.wordAligned 1 :=
  ⟨![oneLayout], ![1], oneOps, 4⟩

private def oneTabMem : ℕ → ℕ
  | 3 => 1
  | _ => 0

private theorem oneBank_ok : oneBank.Ok 8 := by
  refine ⟨by decide, fun i => ?_⟩
  fin_cases i
  exact ⟨rfl, ⟨by decide, by decide, by simp⟩, by decide, by decide⟩

private theorem oneTabMem_bounded (a : ℕ) : Fits 8 (oneTabMem a) := by
  unfold oneTabMem
  split <;> decide

private theorem oneBank_rep (mem : ℕ → ℕ) (h : ∀ a < 4, mem a = oneTabMem a) :
    oneBank.Rep mem := by
  intro i k x hk
  fin_cases i
  have hk01 : k = 0 ∨ k = 1 := by
    have : k ≤ 1 := hk
    omega
  rcases hk01 with rfl | rfl <;> fin_cases x <;>
    · rw [StorageBackend.wordAligned_read]
      dsimp only [oneLayout, prefixIndex]
      norm_num only
      rw [h _ (by decide)]
      decide

private theorem oneBank_region_lt (a : ℕ) (ha : a ∈ oneBank.region) : 0 ≤ a ∧ a < 4 := by
  simp only [TableBank.region, Set.mem_iUnion, StorageOps.region, Set.mem_Ico,
    StorageBackend.wordAligned_words] at ha
  obtain ⟨w, ha0, ha4⟩ := ha
  fin_cases w
  exact ⟨ha0, ha4⟩

private theorem oneBank_hcaps (i : Fin 1) :
    ∃ cap, oneCaps? i = some cap ∧ cap ≤ oneBank.caps i := by
  fin_cases i
  exact ⟨1, rfl, le_rfl⟩

example :
    let c : Code (extendBitOps .standard oneOps oneCaps?) 3 :=
      .op (.alu (.inr (0 : Fin 1)) 0 ![1, 2])
    let x : Data 3 := ⟨![0, 1, 1], oneTabMem⟩
    let y := x.set 0 1
    let x' := embedData (Fin.append oneBank.env (fun _ => 0)) x
    let y' := embedData (Fin.append oneBank.env (fun _ => 0)) y
    LookupEmitter.wordAligned.nScr = 1 ∧ LookupEmitter.wordAligned.cost = 5 ∧
      ¬(compileCode LookupEmitter.wordAligned 1 c).ReadsWidth ∧
      ExecWithin 8 (compileCode LookupEmitter.wordAligned 1 c) x' y'
        (max 1 (LookupEmitter.wordAligned.cost + LookupEmitter.wordAligned.nScr) * 1) ∧
      y'.regs (Fin.castAdd _ 0) = 1 ∧ y'.regs (Fin.castAdd _ 0) ≠ x.regs 0 := by
  intro c x y x' y'
  have hp : popcountBitOp 1 1 = 1 := by decide
  have hf : Fits 8 1 := by decide
  have hev : Op.eval 8 (.alu (.inr (0 : Fin 1)) 0 ![1, 2] :
      Op (extendBitOps .standard oneOps oneCaps?) 3) x = some y := by
    simp only [Op.eval, extendBitOps, oneOps, oneCaps?, Data.put, x]
    norm_num [Option.bind]
    exact ⟨by simpa [hp] using hf, by simp [hp, y, x]⟩
  have ht : TraceExec 8 c x y 1 [] := by
    simpa [c, Op.probes] using TraceExec.op hev
  have hrep : oneBank.Rep x.mem := oneBank_rep _ fun _ _ => rfl
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, oneTabMem_bounded⟩
  have he := compileCode_traceExec LookupEmitter.wordAligned oneBank rfl oneBank_hcaps
    oneBank_ok hrep hx ht (fun _ h => absurd h (by simp [Probe.writes]))
  refine ⟨LookupEmitter.wordAligned_nScr, LookupEmitter.wordAligned_cost,
    compileCode_not_readsWidth _ _ _ id, he, ?_, ?_⟩ <;>
    simp [y', y, Data.set, x]

example :
    let E := LookupEmitter.wordAligned
    let c : Code (extendBitOps .standard oneOps oneCaps?) 2 := .op (.load 0 1)
    let x : Data 2 := ⟨![0, 0], fun a => if a = 0 then 42 else 0⟩
    let y := x.set 0 42
    ExecBounded 8 10 (compileCodeReloc E 1 c) (relocEmb E oneBank 0 4 oneTabMem x)
      (relocEmb E oneBank 0 4 oneTabMem y) (max 5 (E.cost + max 1 E.nScr) * 1) ∧
      (relocEmb E oneBank 0 4 oneTabMem y).regs (Fin.castAdd _ 0) = 42 ∧
      (relocEmb E oneBank 0 4 oneTabMem y).mem 4 = 42 := by
  intro E c x y
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide,
    fun a => by
      dsimp only [x]
      split_ifs <;> decide⟩
  have he : ExecBounded 8 1 c x y 1 := by
    simpa [y, x] using ExecBounded.load (B := extendBitOps .standard oneOps oneCaps?)
      (w := 8) (L := 1) (d := 0) (a := 1) (x := x) (by decide)
  have hr := compileCodeReloc_execBounded (L' := 10) (base := 0) (len := 4) E oneBank rfl
    oneBank_hcaps oneBank_ok oneTabMem (oneBank_rep _ fun _ _ => rfl)
    (fun a _ _ => oneTabMem_bounded a) (by decide)
    oneBank_region_lt (by decide) (by decide) (by decide) hx he
  refine ⟨hr, ?_, ?_⟩
  · simp [y, Data.set]
  · simp [memInsert, y, Data.set, x]

example :
    let E := LookupEmitter.wordAligned
    let c : RCode (extendBitOps .standard oneOps oneCaps?) 1 := .grow 0
    let z : RData 1 := ⟨![0], fun _ => 0, 1⟩
    ¬(compileRCodeReloc E 1 c).ReadsWidth ∧
      RDemonicExec 8 6 (compileRCodeReloc E 1 c) (relocEmbR E oneBank 4 oneTabMem z)
        (max 5 (E.cost + max 1 E.nScr) * 1)
        (fun y' => ∃ y : RData 1, y' = relocEmbR E oneBank 4 oneTabMem y ∧
          (y.frontier = 2 ∧ y.regs 0 = 1) ∧ y.Bounded 8) ∧
      (relocEmbR E oneBank 4 oneTabMem ⟨![1], fun _ => 0, 2⟩).frontier = 6 := by
  intro E c z
  have hz : z.Bounded 8 := ⟨⟨fun i => by
      fin_cases i
      simp [z],
    fun _ => by simp [z]⟩, by decide, fun _ _ => rfl⟩
  have hd : RDemonicExec 8 2 c z 1 (fun y => y.frontier = 2 ∧ y.regs 0 = 1) :=
    RDemonicExec.grow (by decide) (by decide) fun _ _ =>
      ⟨rfl, by simp [z, Function.update_self]⟩
  have hr := compileRCodeReloc_demonicExec (len := 4) E oneBank rfl oneBank_hcaps
    oneBank_ok oneTabMem (oneBank_rep _ fun _ _ => rfl)
    (fun a _ => oneTabMem_bounded a) (by decide) (by decide) hz hd
  refine ⟨compileRCodeReloc_not_readsWidth _ _ _ id, hr, ?_⟩
  simp

example {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ} (bank : TableBank S q)
    (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (v : Fin (4 * q + 1))
    (j : Fin (max 1 E.nScr)) :
    let d : Data (r + (4 * q + 3 + max 1 E.nScr)) :=
      ⟨Fin.append x.regs
          (Fin.append (Fin.append (m := 4 * q + 1) (n := 2) bank.env ![base, len]) (fun _ => 0)),
        memInsert base len tabMem x.mem⟩
    d = relocEmb E bank base len tabMem x ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 2 v))) = bank.env v ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))) =
        base ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))) =
        len ∧
      (relocEmb E bank base len tabMem x).regs (Fin.natAdd r (Fin.natAdd (4 * q + 3) j)) = 0 := by
  intro d
  refine ⟨Data.ext (funext (Fin.addCases (fun i => by simp [d]) (fun u => by simp [d])))
      (by simp [d]),
    by simp, by simp, by simp, by simp⟩

example {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ} (bank : TableBank S q)
    (len : ℕ) (tabMem : ℕ → ℕ) (z : RData r) (v : Fin (4 * q + 1))
    (j : Fin (max 1 E.nScr)) :
    let d : RData (r + (4 * q + 3 + max 1 E.nScr)) :=
      ⟨Fin.append z.regs
          (Fin.append (Fin.append (m := 4 * q + 1) (n := 2) bank.env ![0, len]) (fun _ => 0)),
        memInsert 0 len tabMem z.mem, z.frontier + len⟩
    d = relocEmbR E bank len tabMem z ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 2 v))) = bank.env v ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))) =
        0 ∧
      (relocEmbR E bank len tabMem z).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))) =
        len ∧
      (relocEmbR E bank len tabMem z).regs (Fin.natAdd r (Fin.natAdd (4 * q + 3) j)) = 0 := by
  intro d
  refine ⟨RData.ext (funext (Fin.addCases (fun i => by simp [d]) (fun u => by simp [d])))
      (by simp [d]) (by simp [d]),
    by simp, by simp, by simp, by simp⟩

/-! ## `buildPrefixTableCode` -/

private def doubleMemProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.bin .add 1 1 1), .halt 1]

private theorem doubleMemProg_eval (k : ℕ) (x : Fin (2 ^ k)) (hk : k ≤ 1) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) doubleMemProg (.init [k, x.val]) (2 * x.val) t := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> fin_cases x <;>
    exact ⟨4, by decide, Executes.of_run (fuel := 4) (by
      simp [run, WordRAM.step, WordRAM.State.init, Data.init, doubleMemProg, Op.eval, Op.bin,
        StandardOp.eval, BinOp.eval, Data.put, Data.set, Fits])⟩

example :
    let x : Data 18 :=
      { regs := fun i =>
          if i.val = 5 then 32
          else if i.val = 6 then 7
          else if i.val = 7 then 60
          else if i.val = 8 then 1
          else 0
        mem := fun a => if 32 ≤ a ∧ a < 48 then 0 else if a = 60 then 99 else a + 1 }
    (∃ y, ExecBounded 6 64 (buildPrefixTableCode doubleMemProg 2) x y 3948 ∧
        y.mem 60 = 0 ∧ y.mem 61 = 0 ∧ y.mem 62 = 0 ∧ y.mem 63 = 2 ∧
        y.mem 32 = 0 ∧ y.mem 33 = 0 ∧ y.mem 34 = 0 ∧ y.mem 35 = 0 ∧
        y.mem 10 = 11 ∧ y.mem 59 = 60 ∧ y.mem 64 = 65 ∧
        y.mem ≠ x.mem ∧ y.regs 5 = 32 ∧ y.regs 6 = 0 ∧ y.regs 7 = 60 ∧ y.regs 8 = 1) ∧
      ¬(buildPrefixTableCode doubleMemProg 2).ReadsWidth := by
  intro x
  have hnw : ¬doubleMemProg.ReadsWidth := by decide
  obtain ⟨y, hy, htab, hy60, hscr, hout, hr5, hr6, hr7, hr8⟩ :=
    buildPrefixTableCode_execBounded (r_p := 2) (w := 6) (L := 64)
      (tabBase := 60) (scrBase := 32) (kMax := 1) (cMax := 2)
      (f := fun _ x₀ => 2 * x₀.val) hnw (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide))
      doubleMemProg_eval (x := x) rfl rfl rfl fun a ha1 ha2 => by
        simp [x, ha1, show a < 48 by omega]
  have hy61 : y.mem 61 = 0 := htab 0 ⟨0, by decide⟩ (by decide)
  have hy62 : y.mem 62 = 0 := htab 1 ⟨0, by decide⟩ (by decide)
  have hy63 : y.mem 63 = 2 := htab 1 ⟨1, by decide⟩ (by decide)
  refine ⟨⟨y, hy, hy60, hy61, hy62, hy63, hscr 32 le_rfl (by decide),
      hscr 33 (by decide) (by decide), hscr 34 (by decide) (by decide),
      hscr 35 (by decide) (by decide), hout 10 (by decide) (by decide),
      hout 59 (by decide) (by decide), hout 64 (by decide) (by decide), ?_,
      hr5, hr6, hr7, hr8⟩,
    buildPrefixTableCode_not_readsWidth 2 hnw⟩
  intro hmem
  have h60 := congrFun hmem 60
  rw [hy60] at h60
  exact absurd h60 (by decide)

/-! ## `buildBankCode` -/

private def incProg : Program .standard 3 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.const 2 1), .op (.bin .add 1 1 2), .halt 1]

private def storeDoubleProg : Program .standard 3 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.const 2 3), .op (.store 2 1),
    .op (.bin .add 1 1 1), .halt 1]

private theorem incProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      Executes (3 * (k + 1)) incProg (.init [k, x.val]) (x.val + 1) t := by
  have h8 : 8 ≤ 2 ^ (3 * (k + 1)) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : Fits (3 * (k + 1)) 1 := by simp [Fits]
  have h2 : Fits (3 * (k + 1)) 2 := by
    simp [Fits]
    omega
  have hx1 : Fits (3 * (k + 1)) (x.val + 1) := by
    simp only [Fits]
    have hlt : 2 ^ k < 2 ^ (3 * (k + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  refine ⟨5, by omega, Executes.of_run (fuel := 5) ?_⟩
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, incProg, Op.eval, Op.bin,
    StandardOp.eval, BinOp.eval, Data.put, Data.set, Option.bind, Option.getD, Function.update,
    h1, h2, hx1]

private theorem storeDoubleProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      Executes (3 * (k + 1)) storeDoubleProg (.init [k, x.val]) (2 * x.val) t := by
  have h8 : 8 ≤ 2 ^ (3 * (k + 1)) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Fits (3 * (k + 1)) 2 := by
    simp [Fits]
    omega
  have h3 : Fits (3 * (k + 1)) 3 := by
    simp [Fits]
    omega
  have h2x : Fits (3 * (k + 1)) (x.val + x.val) := by
    simp only [Fits]
    calc x.val + x.val = 2 * x.val := (Nat.two_mul x.val).symm
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨6, by omega, Executes.of_run (fuel := 6) ?_⟩
  rw [Nat.two_mul]
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, storeDoubleProg, Op.eval, Op.bin,
    StandardOp.eval, BinOp.eval, Data.put, Data.set, Data.write, Option.bind, Option.getD,
    Function.update, h2, h3, h2x]

private def zeroProg : Program .standard 2 :=
  [.op (.const 0 0), .halt 0]

private theorem zeroProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) zeroProg (.init [k, x.val]) 0 t := by
  have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨2, by omega, Executes.of_run (fuel := 2) ?_⟩
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, zeroProg, Op.eval, Data.put,
    Data.set, Fits]

private def tightBankSpec : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := fun t => by
    fin_cases t
    decide
  subOps := fun _ _ _ => 0
  nRegs := fun _ => 2
  prog := fun _ => zeroProg
  hnw := fun _ => by decide
  hrun := fun _ k x => zeroProg_eval k x

example : (tightBankSpec.bank 0 4 1 0).Ok 4 :=
  tightBankSpec.bank_ok 0 4 1 0 (by decide) fun t => by
    fin_cases t
    decide

private def testBankSpec : BankSpec 2 where
  cMax := 3
  hc2 := by decide
  rSplit := 2
  w₀ := 3
  hr1 := by decide
  hrw := by decide
  isCompat := ![true, false]
  slack := ![0, 1]
  hsl := fun t => by fin_cases t <;> decide
  subOps := fun t _ x => if t.val = 0 then x.val + 1 else 2 * x.val
  nRegs := fun _ => 3
  prog := fun t => if t.val = 0 then incProg else storeDoubleProg
  hnw := fun t => by fin_cases t <;> decide
  hrun := fun t k x => by
    fin_cases t
    · simpa using incProg_eval k x
    · simpa using storeDoubleProg_eval k x

example :
    let env : Fin (4 * 2 + 1) → Fin 33 := fun u => ⟨u.val, by omega⟩
    let scr : Fin testBankSpec.buildScr → Fin 33 := fun j => ⟨13 + j.val, by
      have hj := j.isLt
      have hs : testBankSpec.buildScr = 19 := by decide
      omega⟩
    let x : Data 33 :=
      { regs := fun i =>
          if i.val = 9 then 10
          else if i.val = 10 then 0
          else if i.val = 11 then 2
          else if i.val = 12 then 10
          else if i.val = 32 then 55
          else 0
        mem := fun a => if 20 ≤ a ∧ a < 532 then 0 else 77 }
    (testBankSpec.bank 10 10 0 2).Ok 10 ∧
    (∃ y, ExecBounded 10 (10 + testBankSpec.extraWords 0 2)
        (buildBankCode testBankSpec env 9 10 11 12 scr) x y
        (testBankSpec.buildTime 0 2) ∧
      y.regs ∘ env = (testBankSpec.bank 10 10 0 2).env ∧
      (testBankSpec.bank 10 10 0 2).Rep y.mem ∧
      y.mem 11 = 1 ∧ y.mem 13 = 0 ∧ y.mem 15 = 2 ∧ y.mem 19 = 6 ∧
      y.mem 20 = 0 ∧ y.mem 21 = 0 ∧ y.mem 22 = 0 ∧ y.mem 23 = 0 ∧ y.mem 531 = 0 ∧
      y.mem 9 = 77 ∧ y.mem 532 = 77 ∧ y.mem ≠ x.mem ∧
      y.regs 9 = 10 ∧ y.regs 10 = 0 ∧ y.regs 11 = 2 ∧ y.regs 12 = 10 ∧ y.regs 32 = 55) ∧
    ¬(buildBankCode testBankSpec env 9 10 11 12 scr).ReadsWidth := by
  intro env scr x
  have hok : (testBankSpec.bank 10 10 0 2).Ok 10 :=
    testBankSpec.bank_ok 10 10 0 2 (by decide) (fun t => by fin_cases t <;> decide)
  have hlt9 : ∀ u, (env u).val < 9 := fun u => u.isLt
  have hge13 : ∀ j, 13 ≤ (scr j).val := fun j => Nat.le_add_right 13 j.val
  have hlt32 : ∀ j, (scr j).val < 32 := fun j => by
    have := j.isLt
    have : testBankSpec.buildScr = 19 := by decide
    dsimp [scr]
    omega
  have hdis_u : ∀ u (r : Fin 33), 9 ≤ r.val → env u ≠ r := fun u r hr =>
    Fin.ne_of_val_ne (Nat.ne_of_lt ((hlt9 u).trans_le hr))
  have hdis_j : ∀ j (r : Fin 33), r.val < 13 → scr j ≠ r := fun j r hr =>
    Fin.ne_of_val_ne (Nat.ne_of_gt (lt_of_lt_of_le hr (hge13 j)))
  obtain ⟨y, hy, henv, hrep, hzero, hout, h9, h10, h11, h12, hpres⟩ :=
    buildBankCode_execBounded testBankSpec env 9 10 11 12 scr (w := 10) (tabBase := 10)
      (Lc := 0) (Lf := 2) (by decide) (by decide)
      (fun t => by fin_cases t <;> decide)
      (fun a b h => Fin.ext (by simpa [env] using Fin.val_eq_of_eq h))
      (fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      (fun u j => hdis_u u (scr j) (Nat.le_trans (by decide) (hge13 j)))
      (fun u => ⟨hdis_u u 9 (by decide), hdis_u u 10 (by decide),
        hdis_u u 11 (by decide), hdis_u u 12 (by decide)⟩)
      (fun j => ⟨hdis_j j 9 (by decide), hdis_j j 10 (by decide),
        hdis_j j 11 (by decide), hdis_j j 12 (by decide)⟩)
      (x := x) rfl rfl rfl rfl (fun a ha1 ha2 => by
        have htw : testBankSpec.tableWords 0 2 = 10 := by decide
        have hew : testBankSpec.extraWords 0 2 = 522 := by decide
        dsimp only [x]
        simp [show 20 ≤ a by omega, show a < 532 by omega])
  have readAt : ∀ t k (x₀ : Fin (2 ^ k)), k ≤ testBankSpec.cap 0 2 t →
      y.mem (10 + testBankSpec.tableOffset 0 2 t + prefixIndex k x₀.val) =
        testBankSpec.subOps t k x₀ := fun t k x₀ hk => by
    simpa [BankSpec.bank, StorageBackend.wordAligned_read] using hrep t k x₀ hk
  have hy11 : y.mem 11 = 1 := by
    simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
      readAt 0 0 ⟨0, by decide⟩ (by decide)
  exact ⟨hok, ⟨y, hy, henv, hrep, hy11,
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 0 ⟨0, by decide⟩ (by decide),
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 1 ⟨1, by decide⟩ (by decide),
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 2 ⟨3, by decide⟩ (by decide),
      hzero 20 (by decide) (by decide), hzero 21 (by decide) (by decide),
      hzero 22 (by decide) (by decide), hzero 23 (by decide) (by decide),
      hzero 531 (by decide) (by decide), hout 9 (Or.inl (by decide)),
      hout 532 (Or.inr (by decide)),
      fun hmem => absurd (hy11.symm.trans (congrFun hmem 11)) (by decide),
      h9, h10, h11, h12,
      hpres 32 (fun u => hdis_u u 32 (by decide))
        (fun j => Fin.ne_of_val_ne (Nat.ne_of_lt (hlt32 j)))⟩,
    buildBankCode_not_readsWidth testBankSpec env 9 10 11 12 scr⟩

/-! ## `AlgoReduce` Regression Witnesses -/

/-- Verifies `clipData` and `projMixed` enforce word-boundedness and memory clipping above `M`. -/
theorem test_algoReduce_clip_proj :
    let x : Data 2 := ⟨![5, 11], fun _ => 42⟩
    let d : Data (2 + (4 + 3)) :=
      { regs := fun i => if i.val = 0 then 5 else if i.val = 1 then 11 else 99
        mem := fun a => if a < 2 then 42 else 17 }
    ((clipData 2 x).Bounded 8 ∧ ∀ a, 2 ≤ a → (clipData 2 x).mem a = 0) ∧
      (clipData 2 x).mem 1 = 42 ∧ (clipData 2 x).mem 2 = 0 ∧
      clipData 2 x ≠ x ∧ projMixed 2 d = clipData 2 x := by
  intro x d
  refine ⟨⟨⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [clipData, x]
      split_ifs <;> decide⟩, fun a ha => by
      dsimp only [clipData]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)⟩, rfl, rfl,
    fun h => absurd (congrFun (congrArg Data.mem h) 2) (by decide),
    Data.ext (funext fun i => by fin_cases i <;> rfl) (funext fun a => by
      dsimp only [projMixed, clipData, d, x]
      split_ifs <;> rfl)⟩

private abbrev arZeroFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 0]
  friendly := Fin.elim0
  compat_ok i := by
    fin_cases i
    exact ⟨2, le_rfl, 2, zeroProg, by decide, zeroProg_eval⟩
  friendly_ok j := j.elim0

private abbrev arZeroLowering :
    MixedLowering arZeroFamily StorageBackend.wordAligned ((1 : ℝ) / 2) where
  aMax := 1
  qTab := 1
  cMax := 2
  nScr := 0
  K := 1
  w₀ := 2
  rSplit := 1
  subOps := ![fun _ _ => 0]
  isCompat := ![true]
  slack := ![0]
  subCap := fun Lc _ _ => Lc
  emitOp := fun _ _ _ _ dst _ => .op (.const dst 0)
  one_le_aMax := le_rfl
  two_le_cMax := le_rfl
  one_le_K := le_rfl
  one_le_rSplit := le_rfl
  rSplit_lt_w₀ := by decide
  slack_lt_w₀ := Fin.forall_fin_one.mpr (by decide)
  subCap_eq := fun _ _ => Fin.forall_fin_one.mpr rfl
  cMax_subCap_lt := fun _ _ _ _ _ h => h
  subOps_compatible := Fin.forall_fin_one.mpr ⟨le_rfl, 2, zeroProg, by decide, zeroProg_eval⟩
  size_bound := ⟨8, fun Lc Lf => by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, one_mul]
    have hnat : 2 ^ (Lc + 1) * 2 ^ (2 * (Lc + 1)) = 8 * 2 ^ ((2 + 1) * Lc) := by
      rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      congr 1
      omega
    have hcast : ((2 ^ (Lc + 1) * 2 ^ (2 * (Lc + 1)) : ℕ) : ℝ) =
        (8 : ℝ) * (2 : ℝ) ^ ((2 + 1) * Lc) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Lf) := by positivity
    linarith⟩
  not_readsWidth := fun _ _ _ _ _ _ h => h
  execBounded := fun _ _ i _ _ dst _ d _ _ _ _ _ _ _ _ _ _ hev =>
    ⟨d.set dst 0, ExecBounded.const (Nat.two_pow_pos _), rfl, by
      fin_cases i
      have h01 : (0 : ℕ) < 1 := Nat.zero_lt_one
      simp only [arZeroFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, h01,
        ↓reduceDIte] at hev
      split_ifs at hev
      cases hev
      rw [Data.set_regs, Function.update_self]
      rfl,
      fun reg hne _ => by simp only [Data.set_regs, Function.update_of_ne hne]⟩

private def arZeroData (rAux w : ℕ) : Data (2 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 5 else if i.val = 1 then 0 else if i.val = 2 then 1
    else if i.val = 3 then 1 else if i.val = 4 then 2 else if i.val = 5 then w else 0
  mem a := if a = 0 then 7 else if a = 1 then 9 else 0

private def arZeroX : Data 2 :=
  ⟨![5, 0], fun a => if a = 0 then 7 else if a = 1 then 9 else 0⟩

private def arZeroCode : Code (arZeroFamily.toBasis .standard none none) 2 :=
  .op (.alu (.inr (0 : Fin (1 + 0))) 0 ![1, 1])

private theorem arZero_setup {rAux w : ℕ} (hw : 16 ≤ w) :
    (arZeroData rAux w).Bounded w ∧
      ExecBounded w 2 (capMixedCode 1 1 arZeroCode) arZeroX (arZeroX.set 0 0) 1 ∧
      ∀ a, 2 ≤ a → (arZeroData rAux w).mem a = 0 := by
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos ((by decide : 4 ≤ 16).trans hw))
  have hargs : arZeroX.regs ∘ ![1, 1] = ![0, 0] := funext fun i => by fin_cases i <;> rfl
  refine ⟨⟨fun i => by
    dsimp only [arZeroData]
    split_ifs <;> first | exact Nat.lt_two_pow_self | exact hlt16 _ (by decide), fun a => by
    dsimp only [arZeroData]
    split_ifs <;> exact hlt16 _ (by decide)⟩,
    .alu (B := arZeroFamily.toBasis .standard (some 1) (some 1)) (by
      simp only [arZeroFamily, MixedOpFamily.toBasis, extendBitOps, hargs]
      decide) (Nat.two_pow_pos w), fun a ha => by
    dsimp only [arZeroData]
    exact (ite_eq_right_iff.mpr fun h0 => absurd h0 (by omega)).trans
      (ite_eq_right_iff.mpr fun h1 => absurd h1 (by omega))⟩

/-- Exercises `elimMixed_execBounded_of_lowering` with `zeroProg`, checking `¬compiled.ReadsWidth`,
register write `5 ↦ 0`, memory preservation at addresses `0` and `1`, and `y' ≠ d`. -/
theorem test_algoReduce_execBounded_of_lowering :
    ∃ (rAux wMin K' : ℕ) (extra build : ℕ → ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 16 wMin) (2 + extra 1 1 + 1)
      let d := arZeroData rAux w
      ∃ y', ExecBounded w (2 + extra 1 1) compiled d y' (K' * 1 + build 1 1) ∧
        y'.regs (Fin.castAdd (4 + rAux) 0) = 0 ∧ y'.mem 0 = 7 ∧ y'.mem 1 = 9 ∧ y' ≠ d := by
  obtain ⟨rAux, wMin, K', _, extra, build, compiled, hnw, _, _, hrun⟩ :=
    elimMixed_execBounded_of_lowering arZeroFamily arZeroCode arZeroLowering
  let w := max (max 16 wMin) (2 + extra 1 1 + 1)
  have hw16 : 16 ≤ w := (le_max_left 16 wMin).trans (le_max_left _ _)
  obtain ⟨hdb, hex, hge⟩ := arZero_setup (rAux := rAux) hw16
  obtain ⟨y', hy', hyr, hym⟩ := hrun (x := arZeroX) (d := arZeroData rAux w)
    (max_le ((by decide : 1 * 1 ≤ 16).trans hw16) ((le_max_right 16 wMin).trans (le_max_left _ _)))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge hex
  have hy0 : y'.regs (Fin.castAdd (4 + rAux) 0) = 0 := hyr 0
  refine ⟨rAux, wMin, K', extra, build, compiled, hnw id, y', hy', hy0,
    hym 0 (by decide), hym 1 (by decide), fun heq => absurd
      (hy0.symm.trans (congrArg (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 0)) heq))
      (show (0 : ℕ) ≠ 5 by decide)⟩

/-- Non-vacuous `r = 2` witness for `elimMixed_execCodeDist_of_lowering` using an explicit `opOk`
filter and memory-preserving invariant `Inv`. -/
theorem test_algoReduce_execCodeDist :
    ∃ (rAux wMin K' : ℕ) (extra build : ℕ → ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      let w := max (max 16 wMin) (2 + extra 1 1 + 1)
      ∃ μ', ExecCodeDist w compiled (arZeroData rAux w) μ' (K' * (1 : ENNReal) + build 1 1) ∧
        μ'.map (projMixed 2) = PMF.pure (arZeroX.set 0 0) ∧ arZeroX.set 0 0 ≠ arZeroX := by
  obtain ⟨rAux, wMin, K', _, extra, build, compiled, _, _, _, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering arZeroFamily arZeroCode arZeroLowering
  have hw16 : 16 ≤ max (max 16 wMin) (2 + extra 1 1 + 1) :=
    (le_max_left 16 wMin).trans (le_max_left _ _)
  obtain ⟨hdb, hex, hge⟩ := arZero_setup (rAux := rAux) hw16
  obtain ⟨μ', hμ', hproj, _⟩ := hrun (fun z => z.mem 0 = 7 ∧ ∀ a, 2 ≤ a → z.mem a = 0)
    (max_le ((by decide : 1 * 1 ≤ 16).trans hw16) ((le_max_right 16 wMin).trans (le_max_left _ _)))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge hge ⟨rfl, hge⟩
    (fun _ _ _ _ hz _ => hz) (· = .alu (.inr (0 : Fin (1 + 0))) 0 ![1, 1]) rfl (by
      rintro _ rfl z y hz hev
      have ⟨_, _, hv⟩ : ∃ v, (arZeroFamily.toBasis .standard (some 1) (some 1)).interp _ (.inr 0)
          (z.regs ∘ ![1, 1]) = some v ∧ Data.put _ z 0 v = some y := Option.bind_eq_some_iff.mp hev
      dsimp only [Data.put] at hv
      split_ifs at hv
      cases hv
      exact ⟨trivial, hz⟩)
    (ExecCodeDist.of_execWithin hex.toExecWithin)
  exact ⟨rAux, wMin, K', extra, build, compiled, μ', by simpa only [Nat.cast_one] using hμ', hproj,
    fun h => absurd (congrFun (congrArg Data.regs h) 0) (by decide)⟩

private abbrev arMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![popcountBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly

private def arMixedCode : Code (arMixedFamily.toBasis .standard none none) 3 :=
  .seq (.op (.alu (.inr (1 : Fin (1 + 1))) 2 ![0, 1]))
    (.seq (.op (.alu (.inr (0 : Fin (1 + 1))) 0 ![0, 1]))
      (.op (.alu (.inl (.bin .add)) 2 ![2, 0])))

private def arMixedData (rAux w : ℕ) : Data (3 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 4 else if i.val = 1 then 13 else if i.val = 2 then 0
    else if i.val = 3 then 4 else if i.val = 4 then 4 else if i.val = 5 then 1
    else if i.val = 6 then w else 0
  mem a := if a = 0 then 7 else 0

/-- Exercises `elimMixed_execBounded` on `countZerosBitOp` + `popcountBitOp`, checking
`¬compiled.ReadsWidth`, `popcount(4, 13) + countZeros(4, 13) = 4`, sentinel `y'.mem 0 = 7`, and
`y' ≠ d`. -/
theorem test_algoReduce_execBounded_mixed :
    ∃ (rAux aMax cMax wMin K : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (3 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧ cMax + 1 ≤ wMin ∧
      let w := max (max 16 (max (aMax * 4) wMin)) (1 + extra 4 4 + 1)
      let d := arMixedData rAux w
      ∃ y', ExecBounded w (1 + extra 4 4) compiled d y' (K * 3 + build 4 4) ∧
        y'.regs (Fin.castAdd (4 + rAux) 2) = 4 ∧ y'.mem 0 = 7 ∧ y' ≠ d := by
  let B := arMixedFamily.toBasis .standard (some 4) (some 4)
  obtain ⟨rAux, aMax, cMax, wMin, K, _, extra, build, compiled, hnw, hwMin, _, hrun⟩ :=
    elimMixed_execBounded arMixedFamily arMixedCode (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 16 (max (aMax * 4) wMin)) (1 + extra 4 4 + 1)
  let x : Data 3 := ⟨![4, 13, 0], fun a => if a = 0 then 7 else 0⟩
  let d1 : Data 3 := x.set 2 3
  let d2 : Data 3 := d1.set 0 1
  have hw4 : 4 ≤ w :=
    (by decide : 4 ≤ 16).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos hw4)
  have hdb : (arMixedData rAux w).Bounded w := ⟨fun i => by
    dsimp only [arMixedData]
    split_ifs <;> first | exact Nat.lt_two_pow_self | exact hlt16 _ (by decide), fun a => by
    dsimp only [arMixedData]
    split_ifs <;> exact hlt16 _ (by decide)⟩
  have ha1 : x.regs ∘ ![0, 1] = ![4, 13] := funext fun i => by fin_cases i <;> rfl
  have ha0 : d1.regs ∘ ![0, 1] = ![4, 13] := funext fun i => by fin_cases i <;> rfl
  have ha2 : d2.regs ∘ ![2, 0] = ![3, 1] := funext fun i => by fin_cases i <;> rfl
  have h1 : ExecBounded (B := B) w 1 (.op (.alu (.inr (1 : Fin 2)) 2 ![0, 1])) x d1 1 :=
    .alu (v := 3) (by
      simp only [B, arMixedFamily, MixedOpFamily.toBasis, extendBitOps, ha1]
      decide) (hlt16 3 (by decide))
  have h0 : ExecBounded (B := B) w 1 (.op (.alu (.inr (0 : Fin 2)) 0 ![0, 1])) d1 d2 1 :=
    .alu (v := 1) (by
      simp only [B, arMixedFamily, MixedOpFamily.toBasis, extendBitOps, ha0]
      decide) (hlt16 1 (by decide))
  have h2 : ExecBounded (B := B) w 1 (.op (.alu (.inl (.bin .add)) 2 ![2, 0])) d2 (d2.set 2 4) 1 :=
    .alu (v := 4) (congrArg (StandardOp.eval w (.bin .add)) ha2) (hlt16 4 (by decide))
  obtain ⟨y', hy', hyr, hym⟩ := hrun (x := x) (d := arMixedData rAux w)
    ((le_max_right _ _).trans (le_max_left _ _))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) (fun a ha => by
      dsimp only [arMixedData]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)) (h1.seq (h0.seq h2))
  have hy2 : y'.regs (Fin.castAdd (4 + rAux) 2) = 4 := hyr 2
  refine ⟨rAux, aMax, cMax, wMin, K, extra, build, compiled,
    hnw (fun h => by rcases h with h | h | h <;> first | exact h | cases h), hwMin, y', hy', hy2,
    hym 0 (by decide), fun heq => absurd
      (hy2.symm.trans (congrArg (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 2)) heq))
      (show (4 : ℕ) ≠ 0 by decide)⟩

/-! ## Shared Deterministic and Randomized `Resizable` Elimination Witnesses -/

section ResizableFourRussiansWitnesses

open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.FourRussians
open scoped ENNReal

private def dblOp : BitOp := fun _ x => x.val + x.val

private def dblProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 0 0), .op (.bin .add 0 0 0), .halt 0]

private theorem dblProg_not_readsWidth : ¬dblProg.ReadsWidth := by
  rintro ⟨_, hw, hr⟩
  simp only [dblProg, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> cases hr

private theorem dblProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      WordRAM.Executes (3 * (k + 1)) dblProg (.init [k, x.val]) (dblOp k x) t := by
  have h2f : Fits (3 * (k + 1)) 2 := by fits
  have hlt : Fits (3 * (k + 1)) (x.val + x.val) :=
    (show x.val + x.val < 2 * 2 ^ k by omega).trans_le (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right Nat.two_pos (by omega))
  let d1 := (Data.init (r := 2) [k, x.val]).set 0 2
  let d2 := d1.set 0 x.val
  have h01 : WordRAM.step (3 * (k + 1)) dblProg ⟨0, .init [k, x.val]⟩ = .next ⟨1, d1⟩ := by
    dsimp only [WordRAM.step, dblProg, List.getElem?_cons_zero, Op.eval, Data.put, d1]
    simp only [h2f, ↓reduceIte]
  have h12 : WordRAM.step (3 * (k + 1)) dblProg ⟨1, d1⟩ = .next ⟨2, d2⟩ := by
    dsimp only [WordRAM.step, dblProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval,
      d1, d2]
    rw [show d1.regs 0 = 2 from by simp only [d1, Data.set_regs, Function.update_self]]
    rfl
  have h23 :
      WordRAM.step (3 * (k + 1)) dblProg ⟨2, d2⟩ = .next ⟨3, d2.set 0 (x.val + x.val)⟩ := by
    dsimp only [WordRAM.step, dblProg, List.getElem?_cons_zero, List.getElem?_cons_succ, Op.eval,
      Op.bin, StandardOp.eval, BinOp.eval, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Data.put, Bind.bind, Option.bind]
    have hr0 : d2.regs 0 = x.val := by update_simp [d2]
    simp only [hr0, hlt, ↓reduceIte]
  have hrun : WordRAM.run (3 * (k + 1)) dblProg 4 (.init [k, x.val]) = some (dblOp k x, 4) := by
    simp only [WordRAM.run, WordRAM.State.init, h01, h12, h23]
    rfl
  exact ⟨4, le_trans (by decide : 4 ≤ 8)
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 3 ≤ 3 * (k + 1))),
    WordRAM.Executes.of_run hrun⟩

private theorem dblFamily_compat_ok :
    ∀ j : Fin 1, LookupTableCompatible (![dblOp] j) :=
  Fin.forall_fin_one.mpr ⟨3, by decide, 2, dblProg, dblProg_not_readsWidth, dblProg_eval⟩

private abbrev dblFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![dblOp]
  friendly := Fin.elim0
  compat_ok := dblFamily_compat_ok
  friendly_ok j := j.elim0

private theorem dblSubCode_initParams_inj : Function.Injective ![ (3 : Fin 4) ] := by
  intro a b _
  fin_cases a
  fin_cases b
  rfl

private abbrev dblSubCode :
    DataStructure.WordRAM.Resizable.SubroutineCode (dblFamily.toBasis .standard none none) 4 1
      where
  baseReg := 0
  initParams := ⟨![3], dblSubCode_initParams_inj⟩
  input := ![false, true, true, false]
  input_baseReg_false := rfl
  initCode := .op (.copy 0 3)
  code := .seq (.op (.alu (.inr 0) 2 ![1, 2])) (.seq (.grow 3) (.op (.store 3 2)))

private abbrev dblSpec : StateTransitionSpec where
  State := ℕ
  Op := Unit
  Result _ := ℕ
  valid _ _ := True
  step s _ s' a := s' = s + 1 ∧ a = 2

private theorem dbl_initAbove {w base' : ℕ} (hfit : Fits w base') {x₀ : RData 4}
    (hx₀ : x₀.Bounded w) (hfr₀ : x₀.frontier = base')
    (hpar : ∀ j, x₀.regs (dblSubCode.initParams j) = ![base'] j) :
    ∃ y : RData 4, RDemonicExecAbove base' w (base' + 0)
        (capRSubroutine 1 1 dblSubCode).initCode x₀ 1 (· = y) ∧
      (y.Bounded w ∧ y.frontier = base' + 0 ∧ y.regs 0 = base') ∧ 0 ≤ 0 := by
  have hp0 : x₀.regs 3 = base' := hpar 0
  exact ⟨x₀.set 0 (x₀.regs 3), RDemonicExecAbove.op (by omega) (by omega) trivial rfl rfl,
    ⟨hx₀.set (hp0 ▸ hfit), hfr₀, by simp only [RData.set, Function.update_self, hp0]⟩, le_rfl⟩

private theorem dbl_alu_step {w base' s : ℕ} {x : RData 4} (hw2 : Fits w 2)
    (hfr : x.frontier = base' + s) (harg : x.regs 1 = 1 ∧ x.regs 2 = 1) :
    RDemonicExecAbove base' w (base' + (s + 1))
      (.op (capMixedOp 1 1 (.alu (B := dblFamily.toBasis .standard none none) (.inr 0) 2
        ![1, 2]))) x 1 (· = x.set 2 2) := by
  refine RDemonicExecAbove.op (by omega) (by omega) trivial ?_ rfl
  change (dblFamily.toBasis .standard (some 1) (some 1)).interp w (.inr 0)
      (x.regs ∘ ![1, 2]) >>= RData.put w x 2 = some (x.set 2 2)
  have h0 : x.regs (![(1 : Fin 4), 2] 0) = 1 := harg.1
  have h1 : x.regs (![(1 : Fin 4), 2] 1) = 1 := harg.2
  rw [show (dblFamily.toBasis .standard (some 1) (some 1)).interp w (.inr 0)
      (x.regs ∘ ![1, 2]) = some 2 from by
    dsimp only [dblFamily, MixedOpFamily.toBasis, extendBitOps, Function.comp_apply]
    rw [show (0 : Fin (1 + 0)) = Fin.castAdd 0 (0 : Fin 1) from rfl]
    simp only [Fin.addCases_left, Option.all_some, decide_eq_true_eq, h0, h1]
    split_ifs with hc
    · simp only [Matrix.cons_val_zero, dblOp]
    · exact absurd ⟨le_rfl, by decide⟩ hc]
  simp only [Bind.bind, Option.bind, RData.put, hw2, ↓reduceIte]

private theorem dbl_grow_store_step {w base' s : ℕ} {x x1 : RData 4}
    (hbd : x.Bounded w) (hx_fr : x.frontier = base' + s) (hx1_fr : x1.frontier = base' + s)
    (hx1_mem : x1.mem = x.mem) (hx1_r2 : x1.regs 2 = 2) (hfit : Fits w (base' + (s + 1))) :
    RDemonicExecAbove (B := dblFamily.toBasis .standard (some 1) (some 1)) base' w
      (base' + (s + 1)) (.seq (.grow 3) (.op (.store 3 2))) x1 2
      (· = ⟨Function.update x1.regs 3 (base' + s),
        fun a => if a = base' + s then 2 else x.mem a, base' + s + 1⟩) := by
  have hgrow : RDemonicExecAbove (B := dblFamily.toBasis .standard (some 1) (some 1)) base' w
      (base' + (s + 1)) (.grow 3) x1 1 (fun z => ∃ m, DemonicGrow w x1.frontier 1 x1.mem m ∧
        z = ⟨Function.update x1.regs 3 x1.frontier, m, x1.frontier + 1⟩) :=
    RDemonicExecAbove.grow (by omega) (by omega) (hx1_fr ▸ hfit) fun m hm => ⟨m, hm, rfl⟩
  refine hgrow.seq (T₂ := 1) fun z ⟨m, hm, hz⟩ => ?_
  subst hz
  let x2 : RData 4 := ⟨Function.update x1.regs 3 x1.frontier, m, x1.frontier + 1⟩
  have hx2_r3 : x2.regs 3 = base' + s := by simp only [x2, Function.update_self, hx1_fr]
  have hx2_r2 : x2.regs 2 = 2 := by
    dsimp only [x2]
    rw [Function.update_of_ne (by decide), hx1_r2]
  have hst := RDemonicExecAbove.store (B := dblFamily.toBasis .standard (some 1) (some 1))
    (base' := base') (w := w) (L_peak := base' + (s + 1)) (x := x2) 3 2
    (show x1.frontier + 1 ≤ base' + (s + 1) from by omega)
    (hx2_r3 ▸ show base' + s < x1.frontier + 1 from by omega) (hx2_r3 ▸ Nat.le_add_right base' s)
  refine hst.mono le_rfl fun _ hu => hu.trans (RData.ext
    (by simp only [RData.write, x2, hx1_fr]) (funext fun a => ?_)
    (by simp only [RData.write, x2, hx1_fr]))
  simp only [RData.write, Function.update_apply, hx2_r3, hx2_r2]
  split_ifs with ha
  · rfl
  · rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact (hm.1 a (hx1_fr ▸ hlt)).trans (congrFun hx1_mem a)
    · exact (hm.2.2 a (hx1_fr ▸ hgt)).trans (hbd.zero_above (by
        rw [hx_fr]
        omega)).symm

private theorem dbl_stepAbove {w base' : ℕ} (hw2 : Fits w 2) {s : ℕ} {x : RData 4}
    (hrep : x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base')
    (harg : x.regs 1 = 1 ∧ x.regs 2 = 1) (hfit : Fits w (base' + (s + 1))) :
    ∃ (y : RData 4) (s' a n : ℕ),
      RDemonicExecAbove base' w (base' + (s + 1)) (capRSubroutine 1 1 dblSubCode).code x n
          (· = y) ∧
        (s' = s + 1 ∧ a = 2) ∧ some (y.regs 2) = some a ∧
        (y.Bounded w ∧ y.frontier = base' + s' ∧ y.regs 0 = base') ∧ n + 0 ≤ 3 + 0 := by
  obtain ⟨hbd, hfr, hr0⟩ := hrep
  let x1 := x.set 2 2
  have hbd1 : x1.Bounded w := hbd.set hw2
  have hx1_r2 : x1.regs 2 = 2 := by simp only [x1, RData.set, Function.update_self]
  let yMem : ℕ → ℕ := fun a => if a = base' + s then 2 else x.mem a
  let y : RData 4 := ⟨Function.update x1.regs 3 (base' + s), yMem, base' + s + 1⟩
  have he23 := dbl_grow_store_step (x1 := x1) hbd hfr hfr rfl hx1_r2 hfit
  have hy_bd : y.Bounded w := by
    refine ⟨⟨fun i => ?_, fun a => ?_⟩, hfit, fun a ha => ?_⟩
    · dsimp only [y, RData.toData]
      by_cases hi : i = 3
      · rw [hi, Function.update_self]
        fits
      · simpa only [Function.update_of_ne hi] using hbd1.regs_fits i
    · dsimp only [y, yMem, RData.toData]
      split_ifs
      · exact hw2
      · exact hbd.mem_fits a
    · dsimp only [y, yMem, RData.toData] at ha ⊢
      rw [ite_eq_right_iff.mpr (fun heq => by omega)]
      exact hbd.zero_above (by omega)
  exact ⟨y, s + 1, 2, 3, (dbl_alu_step hw2 hfr harg).seq_eq he23, ⟨rfl, rfl⟩, rfl,
    ⟨hy_bd, Nat.add_assoc base' s 1, by
      dsimp only [y, x1, RData.set]
      update_simp
      exact hr0⟩, le_rfl⟩

private theorem dblDetImpl_frontier_le {w base' s : ℕ} {x : RData 4}
    (h : x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base') :
    base' ≤ x.frontier ∧ x.frontier ≤ base' + s ∧ x.regs 0 = base' :=
  ⟨by omega, by omega, h.2.2⟩

private theorem dblDetImpl_arguments_fit {w : ℕ} (hw2 : Fits w 2)
    (_s : ℕ) (_o : Unit) (_ : True) (i : Fin 4) :
    (capRSubroutine 1 1 dblSubCode).input i = true → Fits w (![0, 1, 1, 0] i) := by
  intro hi
  fin_cases i
  · contradiction
  · exact (by fits : Fits w 1)
  · exact (by fits : Fits w 1)
  · contradiction

private noncomputable def dblDetImpl (w base' : ℕ) (hw2 : Fits w 2) (hfit : Fits w base') :
    DataStructure.WordRAM.Resizable.StateTransitionImpl (capRSubroutine 1 1 dblSubCode) dblSpec w
      base' ![base'] 0 where
  spaceBound s := s
  peakSpaceBound s _ := s + 1
  initTime := 1
  charge _ _ := 3
  rep s x := x.Bounded w ∧ x.frontier = base' + s ∧ x.regs 0 = base'
  encode _ := ![0, 1, 1, 0]
  argMatch _ regs := regs 1 = 1 ∧ regs 2 = 1
  decode _ regs := some (regs 2)
  bounded h := h.1
  frontier_le := dblDetImpl_frontier_le
  rep_supported := fun hreg hfr _ hx ⟨_, hfrx, hr0⟩ =>
    ⟨hx, hfr.trans hfrx, (hreg 0 rfl).trans hr0⟩
  potential_supported _ _ _ _ := rfl
  arguments_fit := fun {s} => dblDetImpl_arguments_fit hw2 s
  encode_matches _ _ := ⟨rfl, rfl⟩
  init_exec := fun hx₀ hfr₀ hpar _ =>
    let ⟨y, he, hr, hp⟩ := dbl_initAbove hfit hx₀ hfr₀ hpar
    ⟨y, he.toRDemonicExec, hr, hp, rdemonicExecAbove_mem_agree he⟩
  step_exec := fun _o hrep _ harg hfitp =>
    let ⟨y, s', a, n, he, hst, hdec, hr', ham⟩ := dbl_stepAbove hw2 hrep harg hfitp
    ⟨y, s', a, n, he.toRDemonicExec, hst, hdec, hr', rdemonicExecAbove_mem_agree he, ham⟩

private theorem dblSub_not_rw :
    ¬dblSubCode.initCode.ReadsWidth ∧ ¬dblSubCode.code.ReadsWidth :=
  ⟨by simp only [RCode.ReadsWidth, Op.ReadsWidth, not_false_eq_true], by
    simp only [RCode.ReadsWidth, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps,
      not_or, not_false_eq_true, and_self]⟩

private noncomputable def initDataFor {r n : ℕ} (p : Fin n ↪ Fin r) (par : Fin n → ℕ)
    (mem : ℕ → ℕ) (base : ℕ) : RData r :=
  ⟨Function.extend p par (fun _ => 0), mem, base⟩

private theorem initDataFor_bounded {r n w : ℕ} (p : Fin n ↪ Fin r) (par : Fin n → ℕ)
    (mem : ℕ → ℕ) (base : ℕ) (hpar : ∀ j, Fits w (par j))
    (hmem : ∀ a, Fits w (mem a)) (hz : ∀ a ≥ base, mem a = 0) (hfr : Fits w base) :
    (initDataFor p par mem base).Bounded w := by
  refine ⟨⟨fun i => ?_, hmem⟩, hfr, hz⟩
  dsimp only [initDataFor, RData.toData]
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [p.injective.extend_apply]
    exact hpar j
  · rw [Function.extend_apply' _ _ _ hi]
    exact fits_zero w

private theorem dblRun_step {rAux w base b : ℕ} (hw2 : Fits w 2) (hfit_b : Fits w b)
    (hfit_base : Fits w base)
    {P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4}
    (C' : DataStructure.WordRAM.Resizable.StateTransitionImpl P' dblSpec w base
      (Fin.append ![b] ![1, 1, w]) 0)
    (hdec_eq : C'.decode = fun o regs => (dblDetImpl w b hw2 hfit_b).decode o
      (regs ∘ Fin.castAdd rAux))
    (mem₀ : ℕ → ℕ) (hmem : ∀ a, Fits w (mem₀ a)) (hz : ∀ a ≥ base, mem₀ a = 0)
    (hfit_init : Fits w (base + C'.spaceBound 0))
    (hfit_pk : Fits w (base + C'.peakSpaceBound 0 ())) :
    ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧ y.regs (Fin.castAdd rAux 2) = 2 ∧
      (∀ addr < base, y.mem addr = mem₀ addr) ∧ C'.rep 1 y := by
  let par := Fin.append ![b] ![1, 1, w]
  let x₀ := initDataFor P'.initParams par mem₀ base
  have h1 : Fits w 1 := by fits
  have hx₀ : x₀.Bounded w := initDataFor_bounded P'.initParams par mem₀ base (fun j => by
    fin_cases j
    · exact hfit_b
    · exact h1
    · exact h1
    · exact Nat.lt_two_pow_self) hmem hz hfit_base
  have hpar₀ : ∀ j, x₀.regs (P'.initParams j) = par j := fun j =>
    P'.initParams.injective.extend_apply par (fun _ => 0) j
  obtain ⟨x₁, _, hrep₁, _, hm₁⟩ := C'.init_exec hx₀ rfl hpar₀ hfit_init
  let x₁' := P'.prepare C'.encode () x₁
  have hx₁' : x₁'.Bounded w :=
    P'.prepare_bounded (C'.bounded hrep₁) (fun i hi => C'.arguments_fit (s := 0) () trivial i hi)
  have hrep₁' : C'.rep 0 x₁' :=
    C'.rep_supported (fun _ hi => P'.prepare_regs_of_not_input hi () x₁) rfl
      (fun _ _ _ => rfl) hx₁' hrep₁
  obtain ⟨y, s', _, _, _, hst, hdec, hrep', hm₂, _⟩ :=
    C'.step_exec () hrep₁' trivial (C'.encode_matches () x₁.regs) hfit_pk
  rw [hst.2] at hdec
  rw [hst.1] at hrep'
  have hreg2 : y.regs (Fin.castAdd rAux 2) = 2 := by
    have h := hdec
    rw [hdec_eq] at h
    exact Option.some.inj h
  exact ⟨y, hdec, hreg2, fun a ha => (hm₂ a ha).trans (hm₁ a ha), hrep'⟩

private theorem dblRandRun_step {rAux w base b : ℕ} (hw2 : Fits w 2) (hfit_b : Fits w b)
    (hfit_base : Fits w base)
    {P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4}
    (C' : DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl P' dblSpec w base
      (Fin.append ![b] ![1, 1, w]) 0)
    (hdec_eq : C'.decode = fun o regs => (dblDetImpl w b hw2 hfit_b).decode o
      (regs ∘ Fin.castAdd rAux))
    (mem₀ : ℕ → ℕ) (hmem : ∀ a, Fits w (mem₀ a)) (hz : ∀ a ≥ base, mem₀ a = 0)
    (hfit_init : Fits w (base + C'.spaceBound 0))
    (hfit_pk : Fits w (base + C'.peakSpaceBound 0 ())) :
    ∃ (y : RData (4 + rAux)) (θ : C'.Seed), C'.decode () y.regs = some 2 ∧
      y.regs (Fin.castAdd rAux 2) = 2 ∧ (∀ addr < base, y.mem addr = mem₀ addr) ∧ C'.rep θ 1 y := by
  let par := Fin.append ![b] ![1, 1, w]
  let x₀ := initDataFor P'.initParams par mem₀ base
  have h1 : Fits w 1 := by fits
  have hx₀ : x₀.Bounded w := initDataFor_bounded P'.initParams par mem₀ base (fun j => by
    fin_cases j
    · exact hfit_b
    · exact h1
    · exact h1
    · exact Nat.lt_two_pow_self) hmem hz hfit_base
  have hpar₀ : ∀ j, x₀.regs (P'.initParams j) = par j := fun j =>
    P'.initParams.injective.extend_apply par (fun _ => 0) j
  obtain ⟨ν₀, _, hs₀, hp₀⟩ := C'.init_exec hx₀ rfl hpar₀ hfit_init
  obtain ⟨μs, _, hst, _, _, _⟩ := C'.step_exec ()
    (ν₀.map fun p => ⟨p.1, 0, P'.prepare C'.encode () p.2⟩)
    (fun _ => ⟨0, fun _ h => let ⟨_, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      he ▸ rfl⟩)
    (fun s hs θ => by
      obtain ⟨p₀, hp₀m⟩ := ν₀.support_nonempty
      have hs0 : (0 : ℕ) = s := hs ⟨p₀.1, 0, P'.prepare C'.encode () p₀.2⟩
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨p₀, hp₀m, rfl⟩)
      subst hs0
      simpa only [PMF.map_comp, Function.comp_def] using hs₀ θ)
    (fun _ h => by
      obtain ⟨p, hp, ht⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨hr, _, _⟩ := hp₀ p hp
      let xp := P'.prepare C'.encode () p.2
      have hxp : xp.Bounded w :=
        P'.prepare_bounded (C'.bounded hr) (fun i hi => C'.arguments_fit (s := 0) () trivial i hi)
      rw [← ht]
      exact ⟨trivial, C'.rep_supported (fun _ hi => P'.prepare_regs_of_not_input hi () p.2) rfl
        (fun _ _ _ => rfl) hxp hr, C'.encode_matches () p.2.regs, hfit_pk⟩)
  obtain ⟨p0, hp0m⟩ := ν₀.support_nonempty
  obtain ⟨q, hqm⟩ := (μs ⟨p0.1, 0, P'.prepare C'.encode () p0.2⟩).support_nonempty
  obtain ⟨_, ha, hdec, hrepq, hmq⟩ :=
    (hst _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p0, hp0m, rfl⟩)).2 q hqm
  dsimp only at ha
  rw [ha.2] at hdec
  rw [ha.1] at hrepq
  have hreg2 : q.data.regs (Fin.castAdd rAux 2) = 2 := by
    have h := hdec
    rw [hdec_eq] at h
    exact Option.some.inj h
  exact ⟨q.data, q.seed, hdec, hreg2, fun a ha' => (hmq a ha').trans ((hp₀ p0 hp0m).2.2 a ha'),
    hrepq⟩

example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : DataStructure.WordRAM.Resizable.StateTransitionImpl P' dblSpec w 1
        (Fin.append ![1 + tabW 1 1] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ K * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.mem 0 = 77 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableStateTransition dblFamily dblSubCode (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 4))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have hfit_1 : Fits w 1 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (1 + 0 + extra 1 1) := by fits
  have hfit_b : Fits w (1 + tabW 1 1) := by fits
  let C := dblDetImpl w (1 + tabW 1 1) hw2 hfit_b
  obtain ⟨C', hsp, hpk, _, hit, _, _, _, hdec_eq, _⟩ := helim (base := 1) (Lc := 1) (Lf := 1) C
    (by omega) (fun hx hf hp _ => dbl_initAbove hfit_b hx hf hp)
    (fun o hr _ ha hf => dbl_stepAbove hw2 hr ha hf)
  let mem₀ : ℕ → ℕ := fun a => if a = 0 then 77 else 0
  have hfit_pk : Fits w (1 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, hy1, hy2, hym, _⟩ := dblRun_step hw2 hfit_b hfit_1 C' hdec_eq mem₀
    (fun a => by
      dsimp only [mem₀]
      split_ifs <;> fits)
    (fun _ ha => ite_eq_right_iff.mpr fun h => by omega)
    (by simpa only [hsp, C, dblDetImpl, add_assoc] using hfit)
    (by simpa only [hpk, C, dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab, hit, y, hy1, hy2, hym 0 (by decide)⟩

example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : DataStructure.WordRAM.Resizable.StateTransitionImpl P' dblSpec w 0
        (Fin.append ![0] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ K * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.frontier ≤ tabW 1 1 + 1 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableStateTransition_reloc_zero dblFamily dblSubCode
      (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 3))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (0 + extra 1 1) := by fits
  let C := dblDetImpl w 0 hw2 (fits_zero w)
  obtain ⟨C', hsp, hpk, hfr, hit, _, _, _, hdec_eq, _⟩ := helim (Lc := 1) (Lf := 1) C (by omega)
  have hfit_pk : Fits w (0 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, hy1, hy2, _, hrep'⟩ := dblRun_step hw2 (fits_zero w) (fits_zero w) C'
    hdec_eq (fun _ => 0) (fun _ => fits_zero w) (fun _ _ => rfl)
    (by simpa only [hsp, zero_add, C, dblDetImpl] using hfit)
    (by simpa only [hpk, C, dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab, hit, y, hy1, hy2, by
      have hyfr := hfr 1 y hrep'
      simpa only [C, dblDetImpl] using hyfr⟩

example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl P' dblSpec w 1
        (Fin.append ![1 + tabW 1 1] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ (K : ℝ≥0∞) * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.mem 0 = 77 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableRandStateTransition dblFamily dblSubCode (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 4))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have hfit_1 : Fits w 1 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (1 + 0 + extra 1 1) := by fits
  have hfit_b : Fits w (1 + tabW 1 1) := by fits
  let C := dblDetImpl w (1 + tabW 1 1) hw2 hfit_b
  obtain ⟨C', _, _, _, _, hsp, hpk, _, hit, _, _, _, hdec_eq, _⟩ :=
    helim (base := 1) (Lc := 1) (Lf := 1) C.toRandomized (by omega)
      (ResizableDetInitAbove.toRandomized (C := C) fun hx hf hp _ => dbl_initAbove hfit_b hx hf hp)
      (ResizableDetStepAbove.toRandomized (C := C) fun o hr _ ha hf => dbl_stepAbove hw2 hr ha hf)
  let mem₀ : ℕ → ℕ := fun a => if a = 0 then 77 else 0
  have hfit_pk : Fits w (1 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, _, hy1, hy2, hym, _⟩ := dblRandRun_step hw2 hfit_b hfit_1 C'
    (by simpa only [DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized] using
      hdec_eq) mem₀
    (fun a => by
      dsimp only [mem₀]
      split_ifs <;> fits)
    (fun _ ha => ite_eq_right_iff.mpr fun h => by omega)
    (by simpa only [hsp, DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C,
      dblDetImpl, add_assoc] using hfit)
    (by simpa only [hpk, DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C,
      dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab,
    by simpa only [DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C, dblDetImpl,
      Nat.cast_one] using hit,
    y, hy1, hy2, hym 0 (by decide)⟩

example :
    ∃ (rAux K K_init : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : DataStructure.WordRAM.Resizable.SubroutineCode .standard (4 + rAux) 4) (w : ℕ)
      (C' : DataStructure.WordRAM.Resizable.Randomized.StateTransitionImpl P' dblSpec w 0
        (Fin.append ![0] ![1, 1, w]) 0),
      (¬P'.initCode.ReadsWidth ∧ ¬P'.code.ReadsWidth) ∧ tabW 1 1 ≤ extra 1 1 ∧
      C'.initTime ≤ (K : ℝ≥0∞) * 1 + build 1 1 + K_init * extra 1 1 ∧
      ∃ y : RData (4 + rAux), C'.decode () y.regs = some 2 ∧
        y.regs (Fin.castAdd rAux 2) = 2 ∧ y.frontier ≤ tabW 1 1 + 1 := by
  obtain ⟨rAux, aMax, _, wMin, K, _, K_init, tabW, extra, build, P', _, _, _, hnw1, hnw2, hbd,
    helim⟩ := elimMixed_resizableRandStateTransition_reloc_zero dblFamily dblSubCode
      (ε := 1) one_pos
  let w := max (max 7 wMin) (max (aMax * 1) (extra 1 1 + 3))
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hw2 : Fits w 2 := by fits
  have htab : tabW 1 1 ≤ extra 1 1 := (hbd 1 1).1
  have hfit : Fits w (0 + extra 1 1) := by fits
  let C := dblDetImpl w 0 hw2 (fits_zero w)
  obtain ⟨C', _, _, _, _, hsp, hpk, hfr, hit, _, _, _, hdec_eq, _⟩ :=
    helim (Lc := 1) (Lf := 1) C.toRandomized (by omega)
  have hfit_pk : Fits w (0 + (tabW 1 1 + 1)) := by fits
  obtain ⟨y, θ, hy1, hy2, _, hrep'⟩ := dblRandRun_step hw2 (fits_zero w) (fits_zero w)
    C' (by simpa only [DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized] using
      hdec_eq)
    (fun _ => 0) (fun _ => fits_zero w) (fun _ _ => rfl)
    (by simpa only [hsp, zero_add, DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized,
      C, dblDetImpl] using hfit)
    (by simpa only [hpk, DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C,
      dblDetImpl] using hfit_pk)
  exact ⟨rAux, K, K_init, tabW, extra, build, P', w, C',
    ⟨hnw1 dblSub_not_rw.1, hnw2 dblSub_not_rw.2⟩, htab,
    by simpa only [DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C, dblDetImpl,
      Nat.cast_one] using hit,
    y, hy1, hy2, by
      have hyfr := hfr θ 1 y hrep'
      simpa only [DataStructure.WordRAM.Resizable.StateTransitionImpl.toRandomized, C, dblDetImpl,
        add_zero] using hyfr⟩

end ResizableFourRussiansWitnesses

end CslibFrontierTests.WordRAMFourRussians
