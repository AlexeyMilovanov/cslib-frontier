/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Single
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.ResizeWord
import CslibFrontier.Tactic.Fits

/-!
# Growing word-size simulation for address-space word RAMs (`w₁ ≤ w₂`)

This module compiles structured address-space programs running at uniform CPU and port width `w₁`
over `wordBasis isExact` into exact-basis programs with the same capability signature `σ` running at
uniform CPU and port width `w₂ ≥ w₁` (`0 < w₂`). Each port `t` is tightly packed starting at a
per-port anchor `baseOf t` with live target frontier `baseOf t + packedWords (src t).frontier w₁ w₂`
and `bgMem`-style preservation of cells below `baseOf t`. The target register file extends
`singleRegs r` with `k` logical-frontier slots indexed by an injection `portIdx : ι → Fin k` plus
two resize scratch lanes (matching `singleRegs r + 3` when `k = 1`).

Every flat data step (const, copy, ALU, load, and store) delegates directly to `compileOpSingle`:
stores lift through `Code.ofCode` using their `canWrite` witness, loads from possibly read-only
ports lift through `Code.ofCodeReadOnly` using `compileOpSingle_storeFree`, and register-only
operations lift port-free through `Code.ofCodeRegOnly` at `L = 0`. Growth and shrink delegate to
`WordSize.AddressSpace.growWordCode` and `shrinkWordCode`. A `compileRand` hook delegates
`Atom.rand` translation and is irrelevant to `CodeExecPeak`; `compileSingle` forwards `rand` to
`asSingleReg`-renamed `Atom.rand`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asSingleRegs`, `asSingleEmbed`, `asSingleReg`,
  `asSingleBaseReg`, `asSingleWidthReg`, `asSingleSizeReg`, `asSingleResizeMap`,
  `asSingleStepFactor`: register layout and per-step dilation bound (`71`).
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleScratchZero`: canonical zero-scratch predicate
  preserved by every compiled atom and re-established after scratch-using atoms by a `13`-step
  port-free clearing epilogue.
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleRel`: simulation invariant relating `w₁`-bounded
  source data and `w₂`-bounded target data across all ports.
* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleWithRand`, `compileSingle`: structured growing
  compiler with pluggable `rand` hook and its `rand`-forwarding specialization.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleWithRand_execPeak`,
  `compileSingle_execPeak`: deterministic `CodeExecPeak` simulation with exact per-run packed peaks,
  global per-port ceiling bounds, and preserved `< baseOf t` backgrounds.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Register layout, scratch clearing, and simulation relation -/

/-- Target register count for growing single-width simulation with `r` source registers and `k`
logical frontier slots plus `2` resize scratch lanes. -/
abbrev asSingleRegs (r k : ℕ) : ℕ := singleRegs r + (k + 2)

/-- Embed the `singleRegs r` window of `Compile.Single` into `asSingleRegs r k`. -/
abbrev asSingleEmbed (r k : ℕ) (i : Fin (singleRegs r)) : Fin (asSingleRegs r k) :=
  Fin.castAdd (k + 2) i

/-- Physical register holding logical source register `i`. -/
abbrev asSingleReg (r k : ℕ) (i : Fin r) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleReg r i)

/-- Per-operation base-anchor scratch register inherited from `singleBaseReg`. -/
abbrev asSingleBaseReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleBaseReg r)

/-- Physical register holding logical source width `w₁`. -/
abbrev asSingleWidthReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleWidthReg r)

/-- Physical register holding the logical frontier of the `j`-th port slot. -/
abbrev asSingleSizeReg (r k : ℕ) (j : Fin k) : Fin (asSingleRegs r k) :=
  ⟨singleRegs r + j.val, Nat.add_lt_add_left (Nat.lt_add_right 2 j.isLt) _⟩

/-- Injective embedding of the twelve resize scratch lanes (the `10` single-scratch lanes plus the
two trailing lanes) into `asSingleRegs r k`. -/
abbrev asSingleResizeMap (r k : ℕ) (i : Fin 12) : Fin (asSingleRegs r k) :=
  if hi : i.val < 10 then asSingleEmbed r k (singleScratch r ⟨i.val, hi⟩)
  else if i.val = 10 then ⟨singleRegs r + k, Nat.add_lt_add_left (by omega) _⟩
  else ⟨singleRegs r + k + 1, by
    have : k + 1 < k + 2 := Nat.lt_succ_self _
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left this _⟩

/-- Per-source-step dilation factor of the address-space growing compiler. -/
abbrev asSingleStepFactor : ℕ := 71

private theorem asSingleEmbed_inj (r k : ℕ) : Function.Injective (asSingleEmbed r k) :=
  Fin.castAdd_injective _ _

private theorem asSingleResizeMap_inj (r k : ℕ) : Function.Injective (asSingleResizeMap r k) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold asSingleResizeMap at hv
  split_ifs at hv <;>
    simp only [asSingleEmbed, Fin.val_castAdd, singleScratch, singleRegs] at hv <;>
    exact Fin.ext (by omega)

private def IsKept (r k : ℕ) (j : Fin (asSingleRegs r k)) : Prop :=
  j.val < r ∨ j.val = r + 1 ∨ (r + 12 ≤ j.val ∧ j.val < r + 12 + k)

private theorem isKept_reg (r k : ℕ) (i : Fin r) : IsKept r k (asSingleReg r k i) :=
  .inl i.isLt

private theorem isKept_width (r k : ℕ) : IsKept r k (asSingleWidthReg r k) :=
  .inr (.inl rfl)

private theorem isKept_size (r k : ℕ) (q : Fin k) : IsKept r k (asSingleSizeReg r k q) :=
  .inr (.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.isLt _⟩)

private theorem not_isKept_base (r k : ℕ) : ¬IsKept r k (asSingleBaseReg r k) := by
  unfold IsKept
  simp only [asSingleBaseReg, asSingleEmbed, Fin.val_castAdd, singleBaseReg]
  omega

private theorem not_isKept_resize (r k : ℕ) (m : Fin 12) :
    ¬IsKept r k (asSingleResizeMap r k m) := by
  unfold IsKept asSingleResizeMap
  split_ifs <;> simp only [asSingleEmbed, Fin.val_castAdd, singleScratch, singleRegs] <;> omega

private theorem ne_of_isKept {r k : ℕ} {a b : Fin (asSingleRegs r k)}
    (ha : IsKept r k a) (hb : ¬IsKept r k b) : a ≠ b :=
  fun h => hb (h ▸ ha)

private def asSingleScratchList (r k : ℕ) : List (Fin (asSingleRegs r k)) :=
  asSingleBaseReg r k :: List.ofFn (asSingleResizeMap r k)

/-- `asSingleBaseReg` and all twelve `asSingleResizeMap` lanes are zero in `tgt`. -/
@[expose] def ASSingleScratchZero (r k : ℕ) (tgt : AddressSpace.Data ι (asSingleRegs r k)) :
    Prop :=
  tgt.regs (asSingleBaseReg r k) = 0 ∧ ∀ m : Fin 12, tgt.regs (asSingleResizeMap r k m) = 0

private def clearASSingleScratch (r k : ℕ) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  AddressSpace.Code.ofCodeRegOnly (clearCode (asSingleScratchList r k))

/-- Simulation invariant linking `w₁`-bounded, uniformly `w₁`-wide source data `src` and
`w₂`-bounded, uniformly `w₂`-wide target data `tgt` with logical registers mirrored, `w₁` in the
width register, per-port logical frontiers in `sizeReg ∘ portIdx`, and per-port packed memory
anchored at `baseOf`. -/
structure ASSingleRel {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asSingleRegs r k)) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (asSingleWidthReg r k) = w₁
  /-- Each logical register mirrors its source word verbatim. -/
  reg_eq : ∀ i : Fin r, tgt.regs (asSingleReg r k i) = src.regs i
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (asSingleSizeReg r k (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

private theorem asSingleRel_of_kept {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x y : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src x) (hyb : y.Bounded w₂)
    (has : y.addressSpaces = x.addressSpaces)
    (hkept : ∀ j, IsKept r k j → y.regs j = x.regs j) :
    ASSingleRel r k w₁ w₂ portIdx baseOf src y where
  src_bounded := hrel.src_bounded
  tgt_bounded := hyb
  src_width := hrel.src_width
  tgt_width t := has ▸ hrel.tgt_width t
  width_eq := (hkept _ (isKept_width r k)).trans hrel.width_eq
  reg_eq i := (hkept _ (isKept_reg r k i)).trans (hrel.reg_eq i)
  frontier_eq t := has ▸ hrel.frontier_eq t
  size_eq t := (hkept _ (isKept_size r k (portIdx t))).trans (hrel.size_eq t)
  packed t := has ▸ hrel.packed t

private theorem asSingleRel_set_scratch {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    {d : Fin (asSingleRegs r k)} (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src x)
    (hd : ¬IsKept r k d) (hv : Fits w₂ v) :
    ASSingleRel r k w₁ w₂ portIdx baseOf src (x.set d v) :=
  asSingleRel_of_kept hrel (hrel.tgt_bounded.set hv) rfl fun _ hj =>
    Function.update_of_ne (ne_of_isKept hj hd) _ _

private theorem size_ne_reg {r k : ℕ} (q : Fin k) (d : Fin r) :
    asSingleSizeReg r k q ≠ asSingleReg r k d := fun h => by
  have hv := congrArg Fin.val h
  simp only [asSingleReg, asSingleEmbed, Fin.val_castAdd, singleReg, singleRegs] at hv
  omega

private theorem asSingleRel_set_reg {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src x)
    (d : Fin r) (hv : Fits w₁ v) :
    ASSingleRel r k w₁ w₂ portIdx baseOf (src.set d v) (x.set (asSingleReg r k d) v) where
  src_bounded := hrel.src_bounded.set hv
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_width := hrel.src_width
  tgt_width := hrel.tgt_width
  width_eq := (Function.update_of_ne (fun h => by
    have := congrArg Fin.val h
    simp only [asSingleWidthReg, asSingleReg, asSingleEmbed, Fin.val_castAdd,
      singleWidthReg, singleReg] at this
    omega) _ _).trans hrel.width_eq
  reg_eq i := by
    have heq : asSingleReg r k i = asSingleReg r k d ↔ i = d :=
      ⟨fun h => Fin.ext (by simpa [asSingleReg, asSingleEmbed, singleReg] using congrArg Fin.val h),
        congrArg _⟩
    simp only [AddressSpace.Data.set, Function.update_apply, heq, hrel.reg_eq]
  frontier_eq := hrel.frontier_eq
  size_eq t := (Function.update_of_ne (size_ne_reg _ d) _ _).trans (hrel.size_eq t)
  packed := hrel.packed

/-! ## Compiler definition -/

private def withClear {r k : ℕ}
    (c : AddressSpace.Code σ .exact (asSingleRegs r k)) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq c (clearASSingleScratch r k)

private def liftFlatOp (isExact : Bool) {r k : ℕ} (t : ι) (ht : (σ t).canWrite = true)
    (base : ℕ) (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq (.op (.const (asSingleBaseReg r k) base))
    ((AddressSpace.Code.ofCode t ht (compileOpSingle isExact o)).rename (asSingleEmbed r k))

private def liftFlatOpRO (isExact : Bool) {r k : ℕ} (t : ι)
    (base : ℕ) (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq (.op (.const (asSingleBaseReg r k) base))
    ((AddressSpace.Code.ofCodeReadOnly t (compileOpSingle isExact o)).rename (asSingleEmbed r k))

private def liftFlatOpReg (isExact : Bool) {r k : ℕ}
    (o : WordRAM.Op (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq (.op (.const (asSingleBaseReg r k) 0))
    ((AddressSpace.Code.ofCodeRegOnly (compileOpSingle isExact o)).rename (asSingleEmbed r k))

private def setupResize {r k : ℕ} (portIdx : ι → Fin k) (baseOf : ι → ℕ) (t : ι) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq (.op (.const (asSingleResizeMap r k 0) (baseOf t))) <|
  .seq (.op (.copy (asSingleResizeMap r k 9) (asSingleWidthReg r k))) <|
  .op (.copy (asSingleResizeMap r k 10) (asSingleSizeReg r k (portIdx t)))

private def bumpSize {r k : ℕ} (op : BinOp) (q : Fin k) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  .seq (.op (.const (asSingleResizeMap r k 0) 1))
    (.op (.exactBin op (asSingleSizeReg r k q) (asSingleSizeReg r k q) (asSingleResizeMap r k 0)))

private def compileOpAS (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ) :
    AddressSpace.Op σ (wordBasis isExact) r → AddressSpace.Code σ .exact (asSingleRegs r k)
  | .const d v => withClear (liftFlatOpReg isExact (.const d v))
  | .copy d s => withClear (liftFlatOpReg isExact (.copy d s))
  | .alu f d args => withClear (liftFlatOpReg isExact (.alu f d args))
  | .store t ht a s => withClear (liftFlatOp isExact t ht (baseOf t) (.store a s))
  | .load d t a => withClear (liftFlatOpRO isExact t (baseOf t) (.load d a))
  | .shrink t hs => withClear <|
      .seq (setupResize portIdx baseOf t) <|
      .seq ((shrinkWordCode t hs).rename (asSingleResizeMap r k)) <|
      bumpSize .sub (portIdx t)
  | .addressSpaceLen d t => .op (.copy (asSingleReg r k d) (asSingleSizeReg r k (portIdx t)))
  | .addressSpaceWidth d _ => .op (.copy (asSingleReg r k d) (asSingleWidthReg r k))

private def compileGrowAS {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (d : Fin r) (t : ι) (hg : (σ t).canGrow = true) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  withClear <|
    .seq (setupResize portIdx baseOf t) <|
    .seq ((growWordCode t hg).rename (asSingleResizeMap r k)) <|
    .seq (.op (.copy (asSingleReg r k d) (asSingleSizeReg r k (portIdx t)))) <|
    bumpSize .add (portIdx t)

/-- Compile structured address-space code over `wordBasis isExact` to exact-basis target code at
wider width `w₂ ≥ w₁`, threading `Atom.rand` through `compileRand`. -/
def compileSingleWithRand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    AddressSpace.Code σ (wordBasis isExact) r → AddressSpace.Code σ .exact (asSingleRegs r k)
  | Cslib.Program.Code.skip => .skip
  | Cslib.Program.Code.op (.op o) => compileOpAS isExact portIdx baseOf o
  | Cslib.Program.Code.op (.grow d t hg) => compileGrowAS portIdx baseOf d t hg
  | Cslib.Program.Code.op (.rand d s) => compileRand d s
  | Cslib.Program.Code.seq c₁ c₂ =>
    .seq (compileSingleWithRand isExact portIdx baseOf compileRand c₁)
      (compileSingleWithRand isExact portIdx baseOf compileRand c₂)
  | Cslib.Program.Code.branch cd p q =>
    .branch (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand p)
      (compileSingleWithRand isExact portIdx baseOf compileRand q)
  | Cslib.Program.Code.loop cd body =>
    .loop (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand body)
  | Cslib.Program.Code.loopUntil cd body =>
    .loopUntil (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand body)

/-- Wrapper instantiating `compileSingleWithRand` by forwarding `Atom.rand` through `asSingleReg`,
matching single-word randomized simulation when `w₁ ≤ w₂` (faulting under `CodeExecPeak`). -/
@[expose] def compileSingle (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  compileSingleWithRand isExact portIdx baseOf
    (fun d s => .rand (asSingleReg r k d) (asSingleReg r k s)) c

/-- Equation lemma for `compileSingleWithRand` on `Code.skip`. -/
@[simp] theorem compileSingleWithRand_skip (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    compileSingleWithRand isExact portIdx baseOf f .skip = .skip := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.rand`. -/
@[simp] theorem compileSingleWithRand_rand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) (d s : Fin r) :
    compileSingleWithRand isExact portIdx baseOf f (.rand d s) = f d s := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.seq`. -/
@[simp] theorem compileSingleWithRand_seq (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (c₁ c₂ : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.seq c₁ c₂) =
      .seq (compileSingleWithRand isExact portIdx baseOf f c₁)
        (compileSingleWithRand isExact portIdx baseOf f c₂) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.branch`. -/
@[simp] theorem compileSingleWithRand_branch (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (p q : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.branch cd p q) =
      .branch (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f p)
        (compileSingleWithRand isExact portIdx baseOf f q) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.loop`. -/
@[simp] theorem compileSingleWithRand_loop (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loop cd body) =
      .loop (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileSingleWithRand_loopUntil (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loopUntil cd body) =
      .loopUntil (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand]

/-! ## Simulation helpers and per-atom correctness -/

private theorem asSingleCond_holds {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt) (cd : Cond r) :
    (cd.rename (asSingleReg r k)).Holds ⟨tgt.regs, fun _ => 0⟩ ↔
      cd.Holds ⟨src.regs, fun _ => 0⟩ := by
  cases cd <;> simp only [Cond.rename, Cond.Holds, hrel.reg_eq]

private def PreClearPost {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (tgt : AddressSpace.Data ι (asSingleRegs r k))
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (u : AddressSpace.Data ι (asSingleRegs r k)) (pk : ι → ℕ) : Prop :=
  ∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y u ∧
    (∀ p, pk p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
    (∀ j : Fin k, j ∉ Set.range portIdx →
      u.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
    ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

private def SimPost {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (tgt : AddressSpace.Data ι (asSingleRegs r k))
    (post : AddressSpace.Data ι r → (ι → ℕ) → Prop)
    (z : AddressSpace.Data ι (asSingleRegs r k)) (pk₂ : ι → ℕ) : Prop :=
  (∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y z ∧
    ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
  (ASSingleScratchZero r k tgt → ASSingleScratchZero r k z) ∧
  (∀ j : Fin k, j ∉ Set.range portIdx →
    z.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
  ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a

private theorem clearASSingleScratch_exec [DecidableEq ι] {r k w₂ : ℕ}
    {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hx : x.Bounded w₂) :
    ∃ y : AddressSpace.Data ι (asSingleRegs r k),
      CodeExecPeak (σ := σ) w₂ (clearASSingleScratch r k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 13 ∧
      y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧ ASSingleScratchZero r k y ∧
      ∀ j, IsKept r k j → y.regs j = x.regs j := by
  obtain ⟨yd, hyd, hy0, _, hyf⟩ := exec_clearCode (w := w₂) (asSingleScratchList r k)
    ⟨x.regs, fun _ => 0⟩
  have hrun := CodeExecPeak.of_execBounded_zero (σ := σ) (x := x)
    (ExecBounded.of_execWithin_regOnly (isRegOnly_clearCode (asSingleScratchList r k)) hyd)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hrun.post_bounded hx).exists_post
  refine ⟨⟨yd.regs, x.addressSpaces⟩,
    by simpa [clearASSingleScratch, asSingleScratchList] using hrun, hyb, rfl,
    ⟨hy0 _ (List.mem_cons_self ..), fun m => hy0 _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨m, rfl⟩))⟩,
    fun j hj => hyf j fun hmem => ?_⟩
  rcases List.mem_cons.mp hmem with rfl | hmem'
  · exact not_isKept_base r k hj
  · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hmem'
    exact not_isKept_resize r k m hj

private theorem withClear_exec [DecidableEq ι] {r k w₁ w₂ T : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ}
    {c : AddressSpace.Code σ .exact (asSingleRegs r k)}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h : CodeExecPeak w₂ c tgt (PreClearPost r k w₁ w₂ portIdx baseOf tgt post) T) :
    CodeExecPeak w₂ (withClear c) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) (T + 13) :=
  h.frontier_le.seq fun _ pk ⟨⟨y, pk₁, hp, hru, hpk, hout, hbg⟩, hfr⟩ => by
    obtain ⟨z, e, hzb, has, hzs, hkept⟩ :=
      clearASSingleScratch_exec (σ := σ) hru.tgt_bounded
    refine e.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
    rw [show (fun p => max (pk p) (pk₂ p)) = pk from
      funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
    exact hz ▸ ⟨⟨y, pk₁, hp, asSingleRel_of_kept hru hzb has hkept, hpk⟩,
      fun _ => hzs, fun j hj => (hkept _ (isKept_size r k j)).trans (hout j hj),
      fun p a ha => has ▸ hbg p a ha⟩

private theorem mk_preClear_same {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src src' : AddressSpace.Data ι r} {tgt u : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop} {pk : ι → ℕ}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hp : post src' (fun p => (src.addressSpaces p).frontier))
    (hru : ASSingleRel r k w₁ w₂ portIdx baseOf src' u)
    (hpk : ∀ p, pk p = (tgt.addressSpaces p).frontier)
    (hout : ∀ j : Fin k, j ∉ Set.range portIdx →
      u.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j))
    (hbg : ∀ p a, a < baseOf p → (u.addressSpaces p).mem a = (tgt.addressSpaces p).mem a) :
    PreClearPost r k w₁ w₂ portIdx baseOf tgt post u pk :=
  ⟨src', _, hp, hru, fun p => (hpk p).trans (hrel.frontier_eq p), hout, hbg⟩

private theorem liftCompiled_exec [DecidableEq ι] {isExact : Bool} {r k base S w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {lifted : AddressSpace.Code σ .exact (singleRegs r)}
    {Has : AddressSpaceStore ι → (ℕ → ℕ) → Prop}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hlift : ∀ {x₁ : AddressSpace.Data ι (singleRegs r)} {yd : WordRAM.Data (singleRegs r)},
      x₁.Bounded w₂ → x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpSingle isExact o)
        ⟨x₁.regs, mem⟩ yd singleStepFactor →
      ∃ y₁ : AddressSpace.Data ι (singleRegs r),
        CodeExecPeak w₂ lifted x₁
          (fun u pk => u = y₁ ∧ ∀ p, pk p = (x₁.addressSpaces p).frontier) singleStepFactor ∧
        y₁.regs = yd.regs ∧ Has y₁.addressSpaces yd.mem) :
    ∃ (y : AddressSpace.Data ι (asSingleRegs r k)) (ym : ℕ → ℕ),
      CodeExecPeak w₂ (.seq (.op (.const (asSingleBaseReg r k) base))
          (lifted.rename (asSingleEmbed r k))) tgt
        (fun u pk => u = y ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) 58 ∧
      y.Bounded w₂ ∧
      (∀ i : Fin r, y.regs (asSingleReg r k i) = srcF'.regs i) ∧
      y.regs (asSingleWidthReg r k) = w₁ ∧
      (∀ q : Fin k, y.regs (asSingleSizeReg r k q) = tgt.regs (asSingleSizeReg r k q)) ∧
      PackedMem base S w₁ w₂ srcF'.mem ym ∧
      (∀ a < base, ym a = mem a) ∧
      Has y.addressSpaces ym := by
  let tgt₁ := tgt.set (asSingleBaseReg r k) base
  have hrel₁ := asSingleRel_set_scratch hrel (not_isKept_base r k) hfitB
  let x₁ := tgt₁.comap (asSingleEmbed r k)
  have hsrel : SingleRel r base S w₁ w₂ srcF ⟨x₁.regs, mem⟩ :=
    { tgt_bounded := ⟨(hrel₁.tgt_bounded.comap _).1, hmemF⟩
      src_regs_lt := fun i => hsregs ▸ hrel.src_bounded.1 i
      base_eq := by simp [x₁, tgt₁, AddressSpace.Data.set]
      width_eq := hrel₁.width_eq
      reg_eq := fun i => (hrel₁.reg_eq i).trans (congrFun hsregs.symm i)
      packed := hpack }
  obtain ⟨yd, hyd, hryd, hym⟩ := compileOpSingle_execBounded hw₂ hle hfit hsrel hb he
  obtain ⟨y₁, hy₁, hy₁r, hhas⟩ := hlift (hrel₁.tgt_bounded.comap _) rfl hyd
  have e2 := hy₁.rename_eq (asSingleEmbed_inj r k)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (e2.post_bounded hrel₁.tgt_bounded).exists_post
  have hin (i : Fin (singleRegs r)) :
      (y₁.extend (asSingleEmbed r k) tgt₁).regs (asSingleEmbed r k i) = yd.regs i :=
    (AddressSpace.Data.extend_regs_apply (asSingleEmbed_inj r k) _ _ i).trans (congrFun hy₁r i)
  refine ⟨_, yd.mem, CodeExecPeak.seq_eq_same (CodeExecPeak.const hfitB) (fun _ => le_rfl) e2, hyb,
    fun i => (hin (singleReg r i)).trans (hryd.reg_eq i),
    (hin (singleWidthReg r)).trans hryd.width_eq,
    fun q => (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨j, hj⟩ => by
      have hv := congrArg Fin.val hj
      have hjlt := j.isLt
      simp only [asSingleEmbed, Fin.val_castAdd] at hv
      omega).trans (Function.update_of_ne
        (ne_of_isKept (isKept_size r k q) (not_isKept_base r k)) _ _),
    hryd.packed, hym, hhas⟩

private theorem liftRO_sim [DecidableEq ι] {isExact : Bool} {r k base S w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {mem : ℕ → ℕ}
    {lifted : AddressSpace.Code σ .exact (singleRegs r)}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r}
    {srcF srcF' : WordRAM.Data r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfitB : Fits w₂ base) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hmemF : ∀ a, Fits w₂ (mem a)) (hsregs : srcF.regs = src.regs)
    (hpack : PackedMem base S w₁ w₂ srcF.mem mem)
    (hb : o.BoundedAccess S srcF) (he : o.eval w₁ srcF = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier))
    (hlift : ∀ {x₁ : AddressSpace.Data ι (singleRegs r)} {yd : WordRAM.Data (singleRegs r)},
      x₁.addressSpaces = tgt.addressSpaces →
      ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpSingle isExact o)
        ⟨x₁.regs, mem⟩ yd singleStepFactor →
      CodeExecPeak w₂ lifted x₁ (fun u pk => u = ⟨yd.regs, x₁.addressSpaces⟩ ∧
        ∀ p, pk p = (x₁.addressSpaces p).frontier) singleStepFactor) :
    CodeExecPeak (σ := σ) w₂ (withClear (.seq (.op (.const (asSingleBaseReg r k) base))
        (lifted.rename (asSingleEmbed r k)))) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  obtain ⟨y, _, hy, hyb, hreg, hweq, hsz, _, _, has⟩ := liftCompiled_exec (σ := σ)
    (Has := fun as _ => as = tgt.addressSpaces) hw₂ hle hrel hfitB hfit hmemF hsregs hpack hb he
    fun _ hx₁as hyd => ⟨_, hlift hx₁as hyd, rfl, hx₁as⟩
  have hru : ASSingleRel r k w₁ w₂ portIdx baseOf ⟨srcF'.regs, src.addressSpaces⟩ y :=
    ⟨hsrc', hyb, hrel.src_width, fun p => has ▸ hrel.tgt_width p, hweq, hreg,
      fun p => has ▸ hrel.frontier_eq p, fun p => (hsz _).trans (hrel.size_eq p),
      fun p => has ▸ hrel.packed p⟩
  exact withClear_exec (hy.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_preClear_same hrel hp hru hpk (fun j _ => hsz j)
      (fun p a _ => by rw [has])) le_rfl)

private theorem regOp_exec [DecidableEq ι] {isExact : Bool} {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {o : WordRAM.Op (wordBasis isExact) r} {src : AddressSpace.Data ι r} {srcF' : WordRAM.Data r}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hb : o.BoundedAccess 0 ⟨src.regs, fun _ => 0⟩)
    (he : o.eval w₁ ⟨src.regs, fun _ => 0⟩ = some srcF')
    (hsrc' : (⟨srcF'.regs, src.addressSpaces⟩ : AddressSpace.Data ι r).Bounded w₁)
    (hp : post ⟨srcF'.regs, src.addressSpaces⟩ (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂ (withClear (liftFlatOpReg isExact o)) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor :=
  liftRO_sim (base := 0) (S := 0) (mem := fun _ => 0) hw₂ hle hrel (fits_zero w₂) (by simp)
    (fun _ => fits_zero w₂) rfl (packedMem_zero hw₂ fun _ _ _ => rfl) hb he hsrc' hp
    fun _ hyd => CodeExecPeak.of_execBounded_zero (σ := σ) (by simpa using hyd)

private theorem loadOp_exec [DecidableEq ι] {isExact : Bool} {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι} {d a : Fin r}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.load (σ := σ) (B := wordBasis isExact) d t a).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) w₂
      (withClear (liftFlatOpRO isExact t (baseOf t) (.load d a))) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  obtain ⟨v, hrd, hput⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨halt, rfl⟩ := AddressSpace.read?_eq_some.mp hrd
  obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
  have hmf (addr : ℕ) : Fits w₂ ((tgt.addressSpaces t).mem addr) :=
    hrel.tgt_width t ▸ (hrel.tgt_bounded.2 t).mem_fits addr
  exact liftRO_sim (S := (src.addressSpaces t).frontier) (o := .load d a)
    (srcF := src.toWordRAMData t) hw₂ hle hrel (by fits) hfit.le hmf rfl (hrel.packed t)
    halt rfl (hrel.src_bounded.set hv) hp fun hx₁as hyd =>
      CodeExecPeak.of_execBounded_storeFree (σ := σ) (compileOpSingle_storeFree trivial)
        (hx₁as ▸ (hrel.frontier_eq t).symm.le) (fun addr _ => hx₁as ▸ hmf addr)
        (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd)

private theorem storeOp_exec [DecidableEq ι] {isExact : Bool} {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {ht : (σ t).canWrite = true} {a s : Fin r}
    {src src' : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.store (B := wordBasis isExact) t ht a s).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (withClear (liftFlatOp isExact t ht (baseOf t) (.store a s))) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  have hsb := AddressSpace.Op.eval_bounded hrel.src_bounded he
  have hsw := AddressSpace.Op.eval_width_eq he
  obtain ⟨bank, hwr, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨halt, _, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
  have hwt := hrel.tgt_width t
  obtain ⟨y, _, hy, hyb, hreg, hweq, hsz, hypack, hybg, hyw, hyf, hyne, hytm⟩ := liftCompiled_exec
    (isExact := isExact) (base := baseOf t) (S := (src.addressSpaces t).frontier)
    (Has := fun as m => (∀ p, (as p).width = w₂) ∧
      (∀ p, (as p).frontier = (tgt.addressSpaces p).frontier) ∧
      (∀ p, p ≠ t → as p = tgt.addressSpaces p) ∧ (as t).mem = m)
    (o := .store a s) (srcF := src.toWordRAMData t) hw₂ hle hrel
    (by fits) hfit.le (fun addr => hwt ▸ (hrel.tgt_bounded.2 t).mem_fits addr) rfl
    (hrel.packed t) halt rfl
    fun {x₁ yd} hx₁b hx₁as hyd =>
      ⟨x₁.embedWordRAM t yd, CodeExecPeak.of_execBounded ht (fun _ => hx₁as ▸ hwt.symm.le)
        (hx₁as ▸ (hrel.frontier_eq t).symm.le) (fun _ => hx₁b.1)
        (fun addr _ => hx₁as ▸ hwt ▸ (hrel.tgt_bounded.2 t).mem_fits addr)
        (by simpa [AddressSpace.Data.toWordRAMData, hx₁as] using hyd), rfl,
        fun p => by simp [hx₁as, hrel.tgt_width p], fun p => by simp [hx₁as],
        fun p hpne => (AddressSpace.Data.embedWordRAM_addressSpaces_ne hpne x₁ yd).trans
          (congrFun hx₁as p), by simp⟩
  have hsfr (p : ι) :
      ((src.setAddressSpace t ⟨(src.addressSpaces t).width, (src.addressSpaces t).frontier,
        Function.update (src.addressSpaces t).mem (src.regs a) (src.regs s)⟩).addressSpaces
        p).frontier = (src.addressSpaces p).frontier := by
    by_cases hpt : p = t <;> simp [AddressSpace.Data.setAddressSpace, hpt]
  have hru : ASSingleRel r k w₁ w₂ portIdx baseOf _ y :=
    ⟨hsb, hyb, fun p => (hsw p).trans (hrel.src_width p), hyw, hweq, hreg,
      fun p => (hyf p).trans ((hrel.frontier_eq p).trans (by rw [hsfr p])),
      fun p => (hsz _).trans ((hrel.size_eq p).trans (hsfr p).symm),
      fun p => by
        rcases eq_or_ne p t with rfl | hpne
        · rw [hytm]
          simpa [AddressSpace.Data.setAddressSpace, AddressSpace.Data.toWordRAMData] using hypack
        · rw [hyne p hpne]
          simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hpne] using
            hrel.packed p⟩
  exact (withClear_exec (hy.mono (fun _ pk ⟨hu, hpk⟩ =>
    hu ▸ mk_preClear_same hrel hp hru hpk (fun j _ => hsz j) fun p addr ha => by
      rcases eq_or_ne p t with rfl | hpne
      · exact hytm ▸ hybg addr ha
      · rw [hyne p hpne]) le_rfl)).mono_bound (by decide)

private theorem as_copy_eq [DecidableEq ι] {w r' v : ℕ} {x : AddressSpace.Data ι r'}
    (d s : Fin r') (hs : x.regs s = v) :
    CodeExecPeak (σ := σ) (B := .exact) w (.op (.copy d s)) x
      (fun y pk => y = x.set d v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
  .op (by simp [AddressSpace.Op.eval, hs]) ⟨rfl, fun _ => rfl⟩

private theorem seq_const_copy2 [DecidableEq ι] {w r k v₀ v₁ v₂ : ℕ}
    {d₀ d₁ d₂ s₁ s₂ : Fin (asSingleRegs r k)}
    {x : AddressSpace.Data ι (asSingleRegs r k)} (hx : x.Bounded w)
    (hd₀ : ¬IsKept r k d₀) (hd₁ : ¬IsKept r k d₁) (hd₂ : ¬IsKept r k d₂)
    (hs₁k : IsKept r k s₁) (hs₂k : IsKept r k s₂)
    (hne01 : d₀ ≠ d₁) (hne02 : d₀ ≠ d₂) (hne12 : d₁ ≠ d₂)
    (hf₀ : Fits w v₀) (hv₁ : x.regs s₁ = v₁) (hv₂ : x.regs s₂ = v₂) :
    let u := ((x.set d₀ v₀).set d₁ v₁).set d₂ v₂
    CodeExecPeak (σ := σ) (B := .exact) w
      (.seq (.op (.const d₀ v₀)) (.seq (.op (.copy d₁ s₁)) (.op (.copy d₂ s₂)))) x
      (fun z pk => z = u ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 3 ∧
    u.Bounded w ∧ u.addressSpaces = x.addressSpaces ∧
    (∀ j, IsKept r k j → u.regs j = x.regs j) ∧
    u.regs d₀ = v₀ ∧ u.regs d₁ = v₁ ∧ u.regs d₂ = v₂ := by
  have hr1 : (x.set d₀ v₀).regs s₁ = v₁ := by
    simp [AddressSpace.Data.set, ne_of_isKept hs₁k hd₀, hv₁]
  have hr2 : ((x.set d₀ v₀).set d₁ v₁).regs s₂ = v₂ := by
    simp [AddressSpace.Data.set, ne_of_isKept hs₂k hd₁, ne_of_isKept hs₂k hd₀, hv₂]
  refine ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const hf₀) (fun _ => le_rfl)
      (CodeExecPeak.seq_eq_same (as_copy_eq d₁ s₁ hr1) (fun _ => le_rfl) (as_copy_eq d₂ s₂ hr2)),
    ((hx.set hf₀).set (hv₁ ▸ hx.1 s₁)).set (hv₂ ▸ hx.1 s₂), rfl,
    fun j hj => by
      simp [AddressSpace.Data.set, ne_of_isKept hj hd₂, ne_of_isKept hj hd₁, ne_of_isKept hj hd₀],
    by simp [AddressSpace.Data.set, hne02, hne01],
    by simp [AddressSpace.Data.set, hne12],
    by simp [AddressSpace.Data.set]⟩

private theorem size_ne_width {r k : ℕ} (q : Fin k) :
    asSingleWidthReg r k ≠ asSingleSizeReg r k q := fun h => by
  have hv := congrArg Fin.val h
  simp only [asSingleWidthReg, asSingleEmbed, Fin.val_castAdd, singleWidthReg, singleRegs] at hv
  omega

private theorem size_inj {r k : ℕ} : Function.Injective (asSingleSizeReg r k) := fun _ _ h =>
  Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only [asSingleSizeReg] at hv
    omega)

private theorem setupResize_exec [DecidableEq ι] {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {t : ι} {src : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt) (hfitB : Fits w₂ (baseOf t)) :
    ∃ u : AddressSpace.Data ι (asSingleRegs r k),
      CodeExecPeak (σ := σ) w₂ (setupResize portIdx baseOf t) tgt
        (fun z pk => z = u ∧ ∀ p, pk p = (tgt.addressSpaces p).frontier) 3 ∧
      u.Bounded w₂ ∧ u.addressSpaces = tgt.addressSpaces ∧
      (∀ j, IsKept r k j → u.regs j = tgt.regs j) ∧
      u.regs (asSingleResizeMap r k 0) = baseOf t ∧
      u.regs (asSingleResizeMap r k 9) = w₁ ∧
      u.regs (asSingleResizeMap r k 10) = (src.addressSpaces t).frontier := by
  have hri := asSingleResizeMap_inj r k
  obtain ⟨e, hb, has, hk, h0, h9, h10⟩ := seq_const_copy2 (σ := σ) hrel.tgt_bounded
    (not_isKept_resize r k 0) (not_isKept_resize r k 9) (not_isKept_resize r k 10)
    (isKept_width r k) (isKept_size r k (portIdx t))
    (hri.ne (by decide)) (hri.ne (by decide)) (hri.ne (by decide))
    hfitB hrel.width_eq (hrel.size_eq t)
  exact ⟨_, e, hb, has, hk, h0, h9, h10⟩

private theorem bumpSize_exec [DecidableEq ι] {r k w₂ cur nxt : ℕ} {op : BinOp} {q : Fin k}
    {x : AddressSpace.Data ι (asSingleRegs r k)} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hcur : x.regs (asSingleSizeReg r k q) = cur) (hev : op.evalExact cur 1 = some nxt)
    (hfit : Fits w₂ nxt) :
    let y := (x.set (asSingleResizeMap r k 0) 1).set (asSingleSizeReg r k q) nxt
    CodeExecPeak (σ := σ) w₂ (bumpSize op q) x
      (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 ∧
    y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧
    y.regs (asSingleSizeReg r k q) = nxt ∧
    ∀ j, IsKept r k j → j ≠ asSingleSizeReg r k q → y.regs j = x.regs j := by
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow hw₂.ne'
  have hne : asSingleSizeReg r k q ≠ asSingleResizeMap r k 0 :=
    ne_of_isKept (isKept_size r k q) (not_isKept_resize r k 0)
  have he : CodeExecPeak (σ := σ) w₂
      (.op (.exactBin op (asSingleSizeReg r k q) (asSingleSizeReg r k q)
        (asSingleResizeMap r k 0))) (x.set (asSingleResizeMap r k 0) 1)
      (fun z pk => z = _ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 1 :=
    CodeExecPeak.exactBin (by simpa [AddressSpace.Data.set, hne, hcur] using hev) hfit
  exact ⟨CodeExecPeak.seq_eq_same (CodeExecPeak.const h1) (fun _ => le_rfl) he,
    (hx.set h1).set hfit, rfl, by simp [AddressSpace.Data.set],
    fun j hjk hjn => by
      simp [AddressSpace.Data.set, hjn, ne_of_isKept hjk (not_isKept_resize r k 0)]⟩

private theorem resize_post_rel [DecidableEq ι] {r k w₁ w₂ nxt : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {t : ι} {sbank : AddressSpace} {src : AddressSpace.Data ι r}
    {tgt y : AddressSpace.Data ι (asSingleRegs r k)}
    (hpInj : Function.Injective portIdx)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hsbb : sbank.Bounded) (hsbw : sbank.width = w₁) (hsbf : sbank.frontier = nxt)
    (hyb : y.Bounded w₂) (hytw : (y.addressSpaces t).width = w₂)
    (hytf : (y.addressSpaces t).frontier = baseOf t + packedWords nxt w₁ w₂)
    (hyo : ∀ p, p ≠ t → y.addressSpaces p = tgt.addressSpaces p)
    (hypack : PackedMem (baseOf t) nxt w₁ w₂ sbank.mem (y.addressSpaces t).mem)
    (hynxt : y.regs (asSingleSizeReg r k (portIdx t)) = nxt)
    (hyk : ∀ j, IsKept r k j → j ≠ asSingleSizeReg r k (portIdx t) → y.regs j = tgt.regs j) :
    ASSingleRel r k w₁ w₂ portIdx baseOf (src.setAddressSpace t sbank) y ∧
      ∀ j : Fin k, j ∉ Set.range portIdx →
        y.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j) := by
  refine ⟨⟨hrel.src_bounded.setAddressSpace hsbb, hyb, fun p => ?_, fun p => ?_,
    (hyk _ (isKept_width r k) (size_ne_width _)).trans hrel.width_eq,
    fun i => (hyk _ (isKept_reg r k i) (size_ne_reg _ i).symm).trans (hrel.reg_eq i),
    fun p => ?_, fun p => ?_, fun p => ?_⟩,
    fun j hj => hyk _ (isKept_size r k j) (size_inj.ne fun he => hj ⟨t, he.symm⟩)⟩
  · rcases eq_or_ne p t with rfl | hne
    · simpa [AddressSpace.Data.setAddressSpace] using hsbw
    · simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.src_width p
  · rcases eq_or_ne p t with rfl | hne
    · exact hytw
    · rw [hyo p hne]
      exact hrel.tgt_width p
  · rcases eq_or_ne p t with rfl | hne
    · simp [AddressSpace.Data.setAddressSpace, hytf, hsbf]
    · rw [hyo p hne]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.frontier_eq p
  · rcases eq_or_ne p t with rfl | hne
    · simp [AddressSpace.Data.setAddressSpace, hynxt, hsbf]
    · rw [hyk _ (isKept_size r k (portIdx p)) (size_inj.ne (hpInj.ne hne))]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.size_eq p
  · rcases eq_or_ne p t with rfl | hne
    · simpa [AddressSpace.Data.setAddressSpace, hsbf] using hypack
    · rw [hyo p hne]
      simpa [AddressSpace.Data.setAddressSpace, Function.update_of_ne hne] using hrel.packed p

private theorem extend_resize_kept {r k : ℕ} {gz : AddressSpace.Data ι 12}
    {u tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (huk : ∀ j, IsKept r k j → u.regs j = tgt.regs j) {j : Fin (asSingleRegs r k)}
    (hj : IsKept r k j) :
    (gz.extend (asSingleResizeMap r k) u).regs j = tgt.regs j :=
  (AddressSpace.Data.extend_regs_of_notMem _ _ fun ⟨m, hm⟩ =>
    not_isKept_resize r k m (hm ▸ hj)).trans (huk j hj)

private theorem shrinkOp_exec [DecidableEq ι] {isExact : Bool} {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {hs : (σ t).canShrink = true} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfit : Fits w₂ (baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂))
    (he : (AddressSpace.Op.shrink (B := wordBasis isExact) t hs).eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileOpAS isExact portIdx baseOf (.shrink t hs)) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  obtain ⟨sbank, hpop, rfl⟩ := Option.map_eq_some_iff.mp he
  have hsbb := (hrel.src_bounded.2 t).pop? hpop
  obtain ⟨hpos, hsbeq⟩ := AddressSpace.pop?_eq_some.mp hpop
  obtain ⟨S, hS⟩ : ∃ S, (src.addressSpaces t).frontier = S + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨u, hsu, hub, huas, huk, hu0, hu9, hu10⟩ :=
    setupResize_exec (σ := σ) (t := t) hrel (by fits)
  have huasc : (u.comap (asSingleResizeMap r k)).addressSpaces = tgt.addressSpaces := huas
  have hsh := (shrinkWordCode_exec (hs := hs) (x := u.comap (asSingleResizeMap r k))
    (hub.comap _) (huasc ▸ hrel.tgt_width t) hu0 hu9 (hu10.trans hS)
    (huasc ▸ (hrel.frontier_eq t).trans (by rw [hS]))
    (huasc ▸ hS ▸ hrel.packed t) (hS ▸ hfit)).rename (asSingleResizeMap_inj r k)
  have hd := packedWords_succ_le (S := S) (w₁ := w₁) (w₂ := w₂) (C := 1) (by omega)
  have hmain := CodeExecPeak.seq_eq_same hsu (fun p => by rw [huas])
    (hsh.frontier_le.seq (post := PreClearPost r k w₁ w₂ portIdx baseOf tgt post) (n₂ := 2)
      fun _ pk₁ ⟨⟨gz, ⟨hgzb, hgzw, hgzf, hgzo, _, _, _, hpack, hgzm, hpk₁⟩, hzeq⟩, hfr⟩ => by
        subst hzeq
        have hz₀b : (gz.extend (asSingleResizeMap r k) u).Bounded w₂ :=
          hgzb.extend fun j _ => hub.1 j
        have hfitS : Fits w₂ S :=
          ((hrel.size_eq t).trans hS ▸ hrel.tgt_bounded.1 _).of_le (Nat.le_succ S)
        obtain ⟨eb, hyb, _, hynxt, hybk⟩ := bumpSize_exec (σ := σ) (op := .sub) (nxt := S) hw₂ hz₀b
          ((extend_resize_kept huk (isKept_size r k (portIdx t))).trans
            ((hrel.size_eq t).trans hS)) (by simp [BinOp.evalExact]) hfitS
        have hpack' : PackedMem (baseOf t) S w₁ w₂ sbank.mem (gz.addressSpaces t).mem :=
          ⟨fun i hi => (hpack.read_eq i hi).trans (by
            rw [← hsbeq, hS]
            exact (Function.update_of_ne hi.ne _ _).symm), hpack.mem_lt, hpack.trailing⟩
        obtain ⟨hr', hout⟩ := resize_post_rel hpInj hrel hsbb
          (by
            rw [← hsbeq]
            exact hrel.src_width t)
          (by
            rw [← hsbeq, hS]
            rfl)
          hyb hgzw hgzf (fun p hne => (hgzo p hne).trans (by rw [huasc])) hpack' hynxt
          (fun j hj hjn => (hybk j hj hjn).trans (extend_resize_kept huk hj))
        refine eb.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
        rw [show (fun p => max (pk₁ p) (pk₂ p)) = pk₁ from
          funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
        exact hz ▸ mk_preClear_same hrel hp hr' (fun p => (hpk₁ p).trans (by rw [huasc]))
          hout fun p addr ha => by
            rcases eq_or_ne p t with rfl | hne
            · exact (hgzm addr ha).trans (by rw [huasc])
            · change (gz.addressSpaces p).mem addr = _
              rw [hgzo p hne, huasc])
  exact (withClear_exec hmain).mono_bound (by
    dsimp only [asSingleStepFactor]
    omega)

private theorem growAtom_exec [DecidableEq ι] {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf : ι → ℕ} {t : ι}
    {hg : (σ t).canGrow = true} {d : Fin r} {src : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hfitEnd : Fits w₂ (baseOf t + packedWords ((src.addressSpaces t).frontier + 1) w₁ w₂))
    (hfitS : Fits w₁ ((src.addressSpaces t).frontier + 1))
    (hp : ∀ v t', (src.addressSpaces t).push? v = some t' →
      let y := (src.setAddressSpace t t').set d (src.addressSpaces t).frontier
      post y (fun i => (y.addressSpaces i).frontier)) :
    CodeExecPeak w₂ (compileGrowAS portIdx baseOf d t hg) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  set S := (src.addressSpaces t).frontier
  obtain ⟨u, hsu, hub, huas, huk, hu0, hu9, hu10⟩ :=
    setupResize_exec (σ := σ) (t := t) hrel (by fits)
  have huasc : (u.comap (asSingleResizeMap r k)).addressSpaces = tgt.addressSpaces := huas
  have hgr := (growWordCode_exec (hg := hg) (x := u.comap (asSingleResizeMap r k))
    (hub.comap _) (huasc ▸ hrel.tgt_width t) hu0 hu9 hu10 (huasc ▸ hrel.frontier_eq t)
    (huasc ▸ hrel.packed t) (hfitS.mono hle) hfitEnd).rename (asSingleResizeMap_inj r k)
  have hd := packedWords_succ_le (S := S) (w₁ := w₁) (w₂ := w₂) (C := 1) (by omega)
  have hmain := CodeExecPeak.seq_eq_same hsu (fun p => by rw [huas])
    (hgr.frontier_le.seq (post := PreClearPost r k w₁ w₂ portIdx baseOf tgt post) (n₂ := 3)
      fun _ pk₁ ⟨⟨gz, ⟨hgzb, hgzw, hgzf, hgzo, _, _, _, ⟨nv, hnv, hpack⟩, hgzm, hpkt, hpko⟩,
        hzeq⟩, hfr⟩ => by
        subst hzeq
        have hpush : (src.addressSpaces t).push? nv =
            some ⟨(src.addressSpaces t).width, S + 1,
              Function.update (src.addressSpaces t).mem S nv⟩ :=
          AddressSpace.push?_eq_some.mpr ⟨(hrel.src_width t).symm ▸ hnv, rfl⟩
        let z₀ := gz.extend (asSingleResizeMap r k) u
        have hz₀b : z₀.Bounded w₂ := hgzb.extend fun j _ => hub.1 j
        have hsz₀ : z₀.regs (asSingleSizeReg r k (portIdx t)) = S :=
          (extend_resize_kept huk (isKept_size r k _)).trans (hrel.size_eq t)
        have hfitSw₁ : Fits w₁ S := hfitS.of_le (Nat.le_succ S)
        let z₁ := z₀.set (asSingleReg r k d) S
        have hsz₁ : z₁.regs (asSingleSizeReg r k (portIdx t)) = S :=
          (Function.update_of_ne (size_ne_reg _ d) _ _).trans hsz₀
        obtain ⟨eb, hyb, _, hynxt, hybk⟩ := bumpSize_exec (σ := σ) (op := .add) (nxt := S + 1)
          hw₂ (hz₀b.set (hfitSw₁.mono hle)) hsz₁ rfl (hfitS.mono hle)
        have hrelS := asSingleRel_set_reg hle hrel d hfitSw₁
        obtain ⟨hr', hout⟩ := resize_post_rel (t := t) hpInj hrelS
          ((hrel.src_bounded.2 t).push? hpush) (hrel.src_width t) rfl
          hyb hgzw hgzf (fun p hne => (hgzo p hne).trans (congrFun huasc p)) hpack hynxt
          (fun j hj hjn => (hybk j hj hjn).trans (by
            by_cases hjd : j = asSingleReg r k d
            · subst hjd
              simp [AddressSpace.Data.set]
            · exact (Function.update_of_ne hjd _ _).trans
                ((extend_resize_kept huk hj).trans (Function.update_of_ne hjd _ _).symm)))
        have het := CodeExecPeak.seq_eq_same
          (as_copy_eq (σ := σ) (asSingleReg r k d) (asSingleSizeReg r k (portIdx t)) hsz₀)
          (fun _ => le_rfl) eb
        refine het.mono (fun _ pk₂ ⟨hz, hpk₂⟩ => ?_) le_rfl
        rw [show (fun p => max (pk₁ p) (pk₂ p)) = pk₁ from
          funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hfr p))]
        refine hz ▸ ⟨_, _, hp nv _ hpush, hr', fun p => ?_,
          fun j hj => (hout j hj).trans (Function.update_of_ne (size_ne_reg j d) _ _),
          fun p addr ha => ?_⟩
        · rcases eq_or_ne p t with rfl | hne
          · rw [hpkt]
            simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace, S]
          · rw [hpko p hne, huasc, hrel.frontier_eq p]
            simp [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace,
              Function.update_of_ne hne]
        · rcases eq_or_ne p t with rfl | hne
          · exact (hgzm addr ha).trans (by rw [huasc])
          · change (gz.addressSpaces p).mem addr = _
            rw [hgzo p hne, huasc])
  exact (withClear_exec hmain).mono_bound (by
    dsimp only [asSingleStepFactor, S] at hd ⊢
    omega)

private theorem copyKept_exec [DecidableEq ι] {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {d : Fin r} {s : Fin (asSingleRegs r k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v)
    (hp : post (src.set d v) (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) (B := .exact) w₂ (.op (.copy (asSingleReg r k d) s)) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor :=
  (as_copy_eq (asSingleReg r k d) s hs).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨⟨src.set d v, _, hp, asSingleRel_set_reg hle hrel d hv,
      fun p => (hpk p).trans (hrel.frontier_eq p)⟩,
      fun ⟨hb, hm⟩ => ⟨(Function.update_of_ne
        (ne_of_isKept (isKept_reg r k d) (not_isKept_base r k)).symm _ _).trans hb,
        fun m => (Function.update_of_ne
          (ne_of_isKept (isKept_reg r k d) (not_isKept_resize r k m)).symm _ _).trans (hm m)⟩,
      fun j _ => Function.update_of_ne (size_ne_reg j d) _ _,
      fun _ _ _ => rfl⟩) (by decide)

private theorem compileOpAS_exec [DecidableEq ι] {isExact : Bool} {r k w₁ w₂ : ℕ}
    {portIdx : ι → Fin k} {baseOf S_peak : ι → ℕ}
    {o : AddressSpace.Op σ (wordBasis isExact) r} {src src' : AddressSpace.Data ι r}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpInj : Function.Injective portIdx) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hS : ∀ p, (src.addressSpaces p).frontier ≤ S_peak p)
    (he : o.eval w₁ src = some src')
    (hp : post src' (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak w₂ (compileOpAS isExact portIdx baseOf o) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor := by
  have hfitP (p : ι) : Fits w₂ (baseOf p + packedWords (src.addressSpaces p).frontier w₁ w₂) :=
    (hfitEnd p).of_le (Nat.add_le_add_left (packedWords_mono (hS p) le_rfl) _)
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact regOp_exec (o := .const d v) hw₂ hle hrel trivial
      (WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩) (hrel.src_bounded.set hv) hp
  | copy d s =>
    cases he
    exact regOp_exec (o := .copy d s) hw₂ hle hrel trivial rfl
      (hrel.src_bounded.set (hrel.src_bounded.1 s)) hp
  | alu f d args =>
    obtain ⟨v, hinterp, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp hput
    exact regOp_exec (o := .alu f d args) hw₂ hle hrel trivial
      (Option.bind_eq_some_iff.mpr ⟨v, hinterp, WordRAM.Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)
      (hrel.src_bounded.set hv) hp
  | store t ht a s => exact storeOp_exec hw₂ hle hrel (hfitP t) he hp
  | load d t a => exact loadOp_exec hw₂ hle hrel (hfitP t) he hp
  | shrink t hs => exact shrinkOp_exec hpInj hw₂ hle hrel (hfitP t) he hp
  | addressSpaceLen d t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    exact copyKept_exec hle hrel (hrel.size_eq t) hv hp
  | addressSpaceWidth d t =>
    obtain ⟨hv, rfl⟩ := AddressSpace.Data.put_eq_some.mp he
    rw [hrel.src_width t] at hv hp
    exact copyKept_exec hle hrel hrel.width_eq hv hp

private theorem sim_refl {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hp : post src (fun p => (src.addressSpaces p).frontier)) :
    SimPost r k w₁ w₂ portIdx baseOf tgt post tgt (fun p => (tgt.addressSpaces p).frontier) :=
  ⟨⟨src, _, hp, hrel, hrel.frontier_eq⟩, id, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem hpeak_left [DecidableEq ι] {B' : Basis} {r w T : ℕ} {S_peak : ι → ℕ}
    {c₂ : AddressSpace.Code σ B' r} {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (h₂ : ∀ y pk₁, mid y pk₁ →
      CodeExecPeak w c₂ y (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p))) T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w → ∀ p, pk p ≤ S_peak p) :
    ∀ y pk₁, mid y pk₁ → y.Bounded w → ∀ p, pk₁ p ≤ S_peak p := by
  intro y pk₁ hy hby p
  obtain ⟨z, pk₂, hpz, hbz⟩ := ((h₂ y pk₁ hy).post_bounded hby).exists_post
  exact (Nat.le_max_left _ _).trans (hpeak z _ hpz hbz p)

private theorem sim_join [DecidableEq ι] {r k w₁ w₂ T : ℕ} {portIdx : ι → Fin k}
    {baseOf S_peak : ι → ℕ} {c₂ : AddressSpace.Code σ .exact (asSingleRegs r k)}
    {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {mid post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p)
    (ih₂ : ∀ y pk₁, mid y pk₁ →
      ∀ {u : AddressSpace.Data ι (asSingleRegs r k)},
        ASSingleRel r k w₁ w₂ portIdx baseOf y u →
        (∀ z (pk₂ : ι → ℕ), post z (fun p => max (pk₁ p) (pk₂ p)) → z.Bounded w₁ →
          ∀ p, pk₂ p ≤ S_peak p) →
        CodeExecPeak w₂ c₂ u
          (SimPost r k w₁ w₂ portIdx baseOf u
            (fun z pk₂ => post z (fun p => max (pk₁ p) (pk₂ p)))) T) :
    ∀ u pk₁', SimPost r k w₁ w₂ portIdx baseOf tgt mid u pk₁' →
      CodeExecPeak w₂ c₂ u
        (fun z pk₂' => SimPost r k w₁ w₂ portIdx baseOf tgt post z
          (fun p => max (pk₁' p) (pk₂' p))) T := by
  rintro u pk₁' ⟨⟨y, pk₁, hy, hru, hpk₁⟩, hsz₁, hout₁, hbg₁⟩
  refine (ih₂ y pk₁ hy hru fun z pk₂ hpz hbz p =>
    (Nat.le_max_right _ _).trans (hpeak z _ hpz hbz p)).mono ?_ le_rfl
  rintro z pk₂' ⟨⟨y₂, pk₂, hp₂, hrz, hpk₂⟩, hsz₂, hout₂, hbg₂⟩
  exact ⟨⟨y₂, _, hp₂, hrz, fun p => by
      dsimp only
      rw [hpk₁ p, hpk₂ p]
      exact (Monotone.map_max
        (f := fun s => baseOf p + packedWords s w₁ w₂)
        (fun _ _ hs => Nat.add_le_add_left (packedWords_mono hs le_rfl) _)).symm⟩,
    fun hs => hsz₂ (hsz₁ hs), fun j hj => (hout₂ j hj).trans (hout₁ j hj),
    fun p a ha => (hbg₂ p a ha).trans (hbg₁ p a ha)⟩

private theorem compileSingleWithRand_op (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (o : AddressSpace.Op σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.op o) =
      compileOpAS isExact portIdx baseOf o := by
  rw [compileSingleWithRand]

private theorem compileSingleWithRand_grow (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (d : Fin r) (t : ι) (hg : (σ t).canGrow = true) :
    compileSingleWithRand isExact portIdx baseOf f (.grow d t hg) =
      compileGrowAS portIdx baseOf d t hg := by
  rw [compileSingleWithRand]

/-- Deterministic `CodeExecPeak` simulation of `compileSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂`
(valid for any `compileRand`, as `CodeExecPeak` executes no `rand` atoms). Each target per-port
peak equals `baseOf p + packedWords (pk₁ p) w₁ w₂` for some reachable source peak `pk₁` and is
bounded by the global ceiling `baseOf p + packedWords (S_peak p) w₁ w₂`; background cells below
`baseOf p`, scratch zeroing, and unused `sizeReg` slots are preserved. -/
theorem compileSingleWithRand_execPeak {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileSingleWithRand isExact portIdx baseOf compileRand c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASSingleScratchZero r k tgt → ASSingleScratchZero r k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asSingleStepFactor * T) := by
  suffices hsuff : CodeExecPeak w₂
      (compileSingleWithRand isExact portIdx baseOf compileRand c) tgt
      (SimPost r k w₁ w₂ portIdx baseOf tgt post) (asSingleStepFactor * T) from
    hsuff.mono (fun _ _ ⟨⟨y, pk₁, hp, hr, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hp, hr, hpk⟩,
      fun p => (hpk p).le.trans (Nat.add_le_add_left
        (packedWords_mono (hpeak y pk₁ hp hr.src_bounded p) le_rfl) _), rest⟩) le_rfl
  dsimp only [asSingleStepFactor]
  induction h generalizing tgt with
  | skip hp =>
    rw [compileSingleWithRand_skip]
    exact .skip (sim_refl hrel hp)
  | op he hp =>
    rw [compileSingleWithRand_op, Nat.mul_one]
    exact compileOpAS_exec hpInj hw₂ hle hfitEnd hrel
      (hpeak _ _ hp (AddressSpace.Op.eval_bounded hrel.src_bounded he)) he hp
  | @grow d t hg x _ hfitS hp =>
    rw [compileSingleWithRand_grow, Nat.mul_one]
    have hpush0 : (x.addressSpaces t).push? 0 = some _ :=
      AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩
    have hleS : (x.addressSpaces t).frontier + 1 ≤ S_peak t := by
      simpa [AddressSpace.Data.set, AddressSpace.Data.setAddressSpace] using
        hpeak _ _ (hp 0 _ hpush0) ((hrel.src_bounded.setAddressSpace
          ((hrel.src_bounded.2 t).push? hpush0)).set (by fits)) t
    exact growAtom_exec hpInj hw₂ hle hrel
      ((hfitEnd t).of_le (Nat.add_le_add_left (packedWords_mono hleS le_rfl) _)) hfitS hp
  | seq _ h₂ ih₁ ih₂ =>
    rw [compileSingleWithRand_seq, Nat.mul_add]
    exact (ih₁ hrel (hpeak_left h₂ hpeak)).seq (sim_join hpeak ih₂)
  | branch_pos hc _ ih =>
    rw [compileSingleWithRand_branch]
    exact ((ih hrel hpeak).branch_pos ((asSingleCond_holds hrel _).mpr hc)).mono_bound (by omega)
  | branch_neg hc _ ih =>
    rw [compileSingleWithRand_branch]
    exact ((ih hrel hpeak).branch_neg (mt (asSingleCond_holds hrel _).mp hc)).mono_bound (by omega)
  | loop_exit hc hp =>
    rw [compileSingleWithRand_loop]
    exact (CodeExecPeak.loop_exit (mt (asSingleCond_holds hrel _).mp hc)
      (sim_refl hrel hp)).mono_bound (by decide)
  | loop_iter hc _ hl ihb ihl =>
    rw [compileSingleWithRand_loop]
    exact ((ihb hrel (hpeak_left hl hpeak)).loop_iter ((asSingleCond_holds hrel _).mpr hc)
      (sim_join hpeak fun y pk hy _ hr hk =>
        compileSingleWithRand_loop .. ▸ ihl y pk hy hr hk)).mono_bound (by omega)
  | loopUntil_exit hc hp =>
    rw [compileSingleWithRand_loopUntil]
    exact (CodeExecPeak.loopUntil_exit ((asSingleCond_holds hrel _).mpr hc)
      (sim_refl hrel hp)).mono_bound (by decide)
  | loopUntil_iter hc _ hl ihb ihl =>
    rw [compileSingleWithRand_loopUntil]
    exact ((ihb hrel (hpeak_left hl hpeak)).loopUntil_iter (mt (asSingleCond_holds hrel _).mp hc)
      (sim_join hpeak fun y pk hy _ hr hk =>
        compileSingleWithRand_loopUntil .. ▸ ihl y pk hy hr hk)).mono_bound (by omega)
  | mono _ hpost hb ih =>
    exact (ih hrel fun y pk hp => hpeak y pk (hpost y pk hp)).mono
      (fun _ _ ⟨⟨y, pk₁, hp, hr, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hpost y pk₁ hp, hr, hpk⟩, rest⟩)
      (Nat.mul_le_mul_left _ hb)

/-- Deterministic `CodeExecPeak` simulation of `compileSingle` for `w₁ ≤ w₂` and `0 < w₂`. -/
theorem compileSingle_execPeak {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ)
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileSingle isExact portIdx baseOf c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASSingleScratchZero r k tgt → ASSingleScratchZero r k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asSingleStepFactor * T) :=
  compileSingleWithRand_execPeak hpInj baseOf _ hw₂ hle hfitEnd hrel h hpeak

/-! ## Boundary and non-vacuity witness -/

section Examples

private def exSig : AddressSpaceSig Bool
  | false => .readOnly
  | true => .readWrite .full

private def exPortIdx : Bool → Fin 2
  | false => 0
  | true => 1

private def exBaseOf : Bool → ℕ
  | false => 0
  | true => 1

private def exSrc : AddressSpace.Data Bool 3 :=
  AddressSpace.Data.init fun
    | false => AddressSpace.ofList 3 [5, 6]
    | true => AddressSpace.ofList 3 []

private def exTgt : AddressSpace.Data Bool (asSingleRegs 3 2) :=
  ((AddressSpace.Data.init fun
    | false => AddressSpace.ofList 4 [5, 3]
    | true => AddressSpace.ofList 4 [15]).set
    (asSingleWidthReg 3 2) 3).set (asSingleSizeReg 3 2 0) 2

private theorem exSrc_bounded : exSrc.Bounded 3 := by
  refine AddressSpace.Data.bounded_init 3 ?_
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_bounded : exTgt.Bounded 4 := by
  refine ((AddressSpace.Data.bounded_init 4 ?_).set (by decide)).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exRel : ASSingleRel 3 2 3 4 exPortIdx exBaseOf exSrc exTgt where
  src_bounded := exSrc_bounded
  tgt_bounded := exTgt_bounded
  src_width := by rintro (_ | _) <;> rfl
  tgt_width := by rintro (_ | _) <;> rfl
  width_eq := by decide
  reg_eq := by decide
  frontier_eq := by rintro (_ | _) <;> decide
  size_eq := by rintro (_ | _) <;> decide
  packed := by
    rintro (_ | _)
    · refine ⟨fun i hi => ?_, fun a _ ha => by
          change a < 2 at ha
          interval_cases a <;> decide,
        fun bit hlo hhi => by
          change 6 ≤ bit at hlo
          change bit < 8 at hhi
          interval_cases bit <;> decide⟩
      rw [readWord_eq_readPacked (by decide)]
      change i < 2 at hi
      interval_cases i <;> decide
    · exact packedMem_zero (base := 1) (S := 0) (w₁ := 3) (w₂ := 4) (by decide)
        fun _ hlo hhi => by
          simp only [packedWords_zero, Nat.add_zero] at hhi
          omega

private def exCode : AddressSpace.Code exSig (wordBasis true) 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 0 false 1)) <|
  .seq (.grow 1 true rfl) <|
  .seq (.op (.store true rfl 1 0)) <|
  .seq (.op (.addressSpaceLen 1 true)) <|
  .seq (.op (.addressSpaceWidth 2 false)) <|
  .op (.shrink true rfl)

private def exPost (y : AddressSpace.Data Bool 3) (pk : Bool → ℕ) : Prop :=
  y.regs 0 = 6 ∧ y.regs 1 = 1 ∧ y.regs 2 = 3 ∧ (y.addressSpaces true).frontier = 0 ∧
    pk false ≤ 2 ∧ pk true ≤ 1

private theorem exCode_exec : CodeExecPeak 3 exCode exSrc exPost 7 := by
  unfold exCode
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) ?_ le_rfl
  refine CodeExecPeak.seq_eq_same (CodeExecPeak.const (by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same (y := (exSrc.set 1 1).set 0 6)
    (.op (y := (exSrc.set 1 1).set 0 6) rfl ⟨rfl, fun _ => rfl⟩) (fun _ => le_rfl) ?_
  refine CodeExecPeak.grow_seq (by decide) fun v t' hpush => ?_
  obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.store (show 0 < 1 by decide) (show Fits 3 6 by decide))
    (fun p => by cases p <;> exact le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.addressSpaceLen (show Fits 3 1 by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (.op (AddressSpace.Data.put_eq_some.mpr ⟨show Fits 3 3 by decide, rfl⟩) ⟨rfl, fun _ => rfl⟩)
    (fun _ => le_rfl) ?_
  exact (CodeExecPeak.shrink (show 1 ≤ 1 by decide)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨rfl, rfl, rfl, rfl, (hpk false).le, (hpk true).le⟩) le_rfl

-- Non-vacuity: `k = 2` with a read-only input, a cross-boundary load of `6` (`w₁ = 3 < w₂ = 4`),
-- `grow`/`store`/`addressSpaceLen`/`addressSpaceWidth`/`shrink` on a `.full` state port with a
-- preserved header word at `0 < baseOf true = 1`, and canonical scratch zeroing.
private example : CodeExecPeak 4 (compileSingle true exPortIdx exBaseOf exCode) exTgt
    (fun z pk => z.Bounded 4 ∧ z.regs (asSingleReg 3 2 0) = 6 ∧ z.regs (asSingleReg 3 2 1) = 1 ∧
      z.regs (asSingleReg 3 2 2) = 3 ∧
      (z.addressSpaces true).frontier = 1 ∧ (z.addressSpaces true).mem 0 = 15 ∧
      ASSingleScratchZero 3 2 z ∧ pk false ≤ 2 ∧ pk true ≤ 2) 497 := by
  have hinj : Function.Injective exPortIdx := by decide
  have hfit : ∀ p : Bool, Fits 4 (exBaseOf p + packedWords (cond p 1 2) 3 4) := by decide
  have hsz : ASSingleScratchZero 3 2 exTgt := ⟨by decide, fun m => by fin_cases m <;> decide⟩
  refine (compileSingle_execPeak (S_peak := fun p => cond p 1 2) hinj exBaseOf
    (by decide) (by decide) hfit exRel exCode_exec
    (fun _ _ hp _ p => match p with
      | false => hp.2.2.2.2.1
      | true => hp.2.2.2.2.2)).mono ?_ le_rfl
  rintro z pk ⟨⟨y, _, ⟨hy0, hy1, hy2, hyf, _, _⟩, hrz, _⟩, hpk, hclr, _, hbg⟩
  refine ⟨hrz.tgt_bounded, (hrz.reg_eq 0).trans hy0, (hrz.reg_eq 1).trans hy1,
    (hrz.reg_eq 2).trans hy2,
    (hrz.frontier_eq true).trans (by simp [exBaseOf, hyf]),
    hbg true 0 (by decide), hclr hsz, hpk false, hpk true⟩

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
