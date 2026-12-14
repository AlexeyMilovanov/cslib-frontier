/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.Resizable.Rename
public import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.WordSize.BitStreamResizable
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# High-watermark corollaries, flat and resizable compilers, and front-door wrappers

Flat `Program` compilation, resizable `RCode` compilation, high-watermark arithmetic corollaries,
and startup/IO wrappers built on `CslibFrontier.Computability.WordRAM.WordSize.Compile`,
`CslibFrontier.Computability.WordRAM.WordSize.BitStream`, and
`CslibFrontier.Computability.WordRAM.Multiword.Exact`:

* **Contiguous bit-budget high-watermark arithmetic** (`mul_lt_two_pow_of_two_mul_le`,
  `one_add_packedWords_lt_two_pow`): turns `S * w₁ ≤ 2 ^ w₂` into the word-size fit and standalone
  `base = 1` frontier obligations (`2 ≤ w₂` already implies strict
  `1 + packedWords S w₁ w₂ < 2 ^ w₂`, with no dependence on the ratio cap `C`).
* **Uniform flat `Program` compilation** (`compileProgram`, `compileProgram_executesBounded`,
  `compileProgram_executesBounded_of_lt`): compiles arbitrary flat programs over `wordBasis isExact`
  via a static jump-offset table so per-step dilation `multiStepFactor C maxBits` is independent of
  `p.length`, `S`, `w₁`, and `w₂`, preserves explicit memory-access bounds
  `< base + packedWords S w₁ w₂` (`NextBounded` / `RunsBounded` / `ExecutesBounded`), writes the
  full logical halting value across `flatOutLimbs r C`, and halts with `min v (2 ^ w₂ - 1)` in
  `flatOutReg r C` (collapsing to `v` whenever `v < 2 ^ w₂`). Also exports generic simulation-map
  transport (`programMapSimulates`, `RunsBounded.mapSimulates`, `ExecutesBounded.mapSimulates`).
* **Resizable `RCode` compilation** (`compileRCodeSingleWithRand`, `compileRCodeMultiWithRand`,
  `compileRCodeWithRand`, plus deterministic specialization `compileRCode`): lifts `RDemonicExec`
  with exact live frontier `base + packedWords src.frontier w₁ w₂` and peak frontier
  `base + packedWords S_peak w₁ w₂`, reusing `growWordCode` and `shrinkWordCode`. The
  `WithRand` hooks, their constructor `@[simp]` equations, `compileRCodeWithRand_def`,
  `rBidir_exactWidth_exec`, `rBidir_unpackAndClear_exec`, and `rBidir_packAndClear_exec` remain
  public for randomized clients that inject custom `RCode.rand` gadgets.
* **Startup and I/O wrappers**: fixed source width (`compileBakeWidthCode`, initializes `w₁`;
  caller still supplies `base`), custom width initializers (`compileWithWidthRule`, initializes `w₁`
  via `initW`; caller still supplies `base`), doubling (`compileDoubleCode`, sets `w₁ = 2 * w₂`;
  caller still supplies `base`), halving (`compileHalveCode`, sets `w₁ = w₂ / 2` on the
  single-register path; caller still supplies `base`), sublinear-time standalone packed entry
  (`standalonePackedCode`, sets `base = 1` and preserves `mem 0`; caller still supplies `w₁`),
  linear-time packing of disjoint word-by-word inputs (`packInputCode`), and saturating single-word
  output extraction (`extractOutputCode`).

## Width sensitivity and literal step cost

Routines that must depend on the physical word width `w₂` (`compileRCodeWithRand`,
`compileDoubleCode`, `compileHalveCode`, and the underlying radix-setup, bit-stream, and resize
subroutines invoked on the multi-limb and resize paths) read `w₂` via `Op.exactWidth` so target code
is uniform in `w₂`. Pure limb-moving and helper fragments (such as `copyToScratch`,
`copyFromScratch`, bitwise, copy, multiplication, and zero-divisor check gadgets) are
width-independent; no `Code.ReadsWidth` theorem is exported by this file. On the multi-limb path,
the per-step dilation factor `multiStepFactor C maxBits` includes `(4 * (3 * C) + 1) * maxBits`,
where `maxBits` is the maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in
the source program (and `0` when none appear).

## Main definitions

* `Cslib.WordRAM.WordSize.NextBounded`, `RunsBounded`, `ExecutesBounded`, `programMapSimulates`
* `Cslib.WordRAM.WordSize.compileProgram`, `flatBlockLen`, `flatOffset` (with `flatOffset_zero`,
  `flatOffset_succ`), `flatOutLimbs`, `flatOutReg`, `programMaxConstBits`
* `Cslib.WordRAM.WordSize.packedRMem`, `rSingleRegs`, `rSingleSizeReg`, `rSingleResizeMap`,
  `rSingleStepFactor`, `RSingleScratchZero`, `clearRSingleScratch`, `RSingleRel`, `rMultiRegs`,
  `rMultiSizeReg`, `rMultiStepFactor`, `rMultiFlag`, `RMultiWorkZero`, `RMultiScratchZero`,
  `clearRMultiFlags`, `clearRMultiAll`, `rMultiCondClean`, `rMultiEncodeWith` (with
  `rMultiEncodeWith_size`), `rMultiEncode`,
  `RMultiRel`, `rBidirRegs`, `rBidirMultiMap` (with `rBidirMultiMap_injective`), `rBidirSingleMap`
  (with `rBidirSingleMap_injective`), `RBidirScratchZero`, `clearRBidirScratch`, `rBidirOverhead`,
  `rBidirEncode`
* `Cslib.WordRAM.WordSize.compileRCodeSingleWithRand` (with `@[simp]` constructor equations
  `compileRCodeSingleWithRand_*`), `compileRCodeMultiWithRand` (with `@[simp]` constructor equations
  `compileRCodeMultiWithRand_*`), `compileRCodeWithRand` (with `compileRCodeWithRand_def`),
  `compileRCode`
* `Cslib.WordRAM.WordSize.compileWithWidthRule`, `compileBakeWidthCode`, `compileDoubleCode`,
  `compileHalveCode`, `standalonePackedCode`, `packInputCode`, `extractOutputCode`

## Main results

* `Cslib.WordRAM.WordSize.mul_lt_two_pow_of_two_mul_le`,
  `Cslib.WordRAM.WordSize.one_add_packedWords_lt_two_pow`
* `Cslib.WordRAM.WordSize.compileProgram_executesBounded`,
  `Cslib.WordRAM.WordSize.compileProgram_executesBounded_of_lt`,
  `Cslib.WordRAM.WordSize.RunsBounded.mapSimulates`,
  `Cslib.WordRAM.WordSize.ExecutesBounded.mapSimulates`
* `Cslib.WordRAM.WordSize.packedRMem_spec`, `Cslib.WordRAM.WordSize.packedRMem_eq`
* `Cslib.WordRAM.WordSize.clearRMultiFlags_exec`, `Cslib.WordRAM.WordSize.clearRMultiAll_exec`,
  `Cslib.WordRAM.WordSize.rMultiCondClean_exec`, `Cslib.WordRAM.WordSize.rMultiRel_eq_encodeWith`,
  `Cslib.WordRAM.WordSize.clearRBidirScratch_exec`,
  `Cslib.WordRAM.WordSize.rBidirRel_eq_encode`, `Cslib.WordRAM.WordSize.rBidirEncode_comap_multi`,
  `Cslib.WordRAM.WordSize.rBidirEncode_extend_multi`, `Cslib.WordRAM.WordSize.rBidirEncode_spec`
* `Cslib.WordRAM.WordSize.rBidir_exactWidth_exec`,
  `Cslib.WordRAM.WordSize.rBidir_unpackAndClear_exec`,
  `Cslib.WordRAM.WordSize.rBidir_packAndClear_exec`
* `Cslib.WordRAM.WordSize.compileRCodeSingleWithRand_exec`,
  `Cslib.WordRAM.WordSize.compileRCodeMultiWithRand_exec`,
  `Cslib.WordRAM.WordSize.compileRCodeMultiWithRand_exec_loop`,
  `Cslib.WordRAM.WordSize.compileRCodeWithRand_exec`, `Cslib.WordRAM.WordSize.compileRCode_exec`
* `Cslib.WordRAM.WordSize.compileWithWidthRule_execBounded`,
  `Cslib.WordRAM.WordSize.compileBakeWidthCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileDoubleCode_execBounded`,
  `Cslib.WordRAM.WordSize.compileHalveCode_execBounded`,
  `Cslib.WordRAM.WordSize.standalonePackedCode_execBounded`,
  `Cslib.WordRAM.WordSize.packInputCode_execBounded`,
  `Cslib.WordRAM.WordSize.extractOutputCode_isRegOnlyCode`,
  `Cslib.WordRAM.WordSize.extractOutputCode_exec`
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Multiword.Workspace (IsDigit)
open Cslib.WordRAM.Multiword.Schoolbook (registers)
open Cslib.WordRAM.Multiword.Exact
open Cslib.WordRAM.Resizable

attribute [local wram_arith] multiScratchCount multiRegs bidirRegs multiStepFactor divModSteps

private theorem sq_lt_two_mul_two_pow {w : ℕ} (hw : 2 ≤ w) : w * w < 2 * 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw) with rfl | hk
    · decide
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk2
      · decide
      · have hih := ih (by omega)
        have hstep : 2 * k + 1 ≤ k * k := by nlinarith
        rw [Nat.pow_succ]
        nlinarith

/-! ## Section 1: Contiguous `M`-bit high-watermark arithmetic -/

/-- Any ratio cap `C` satisfying `max 2 (2 * C) ≤ w₂` ensures `C * w₂ < 2 ^ w₂` (so every logical
width `w₁ ≤ C * w₂` fits inside a single target word). -/
theorem mul_lt_two_pow_of_two_mul_le {C w₂ : ℕ} (hw₂ : max 2 (2 * C) ≤ w₂) : C * w₂ < 2 ^ w₂ := by
  have h1 : 2 ≤ w₂ := le_trans (le_max_left _ _) hw₂
  have h2 : 2 * C ≤ w₂ := le_trans (le_max_right _ _) hw₂
  have hsq := sq_lt_two_mul_two_pow h1
  have hmul : 2 * (C * w₂) ≤ w₂ * w₂ := by nlinarith
  omega

/-- Under a contiguous bit budget `S * w₁ ≤ 2 ^ w₂`, every target width `2 ≤ w₂` already places the
standalone `base = 1` frontier strictly below `2 ^ w₂` (`Fits w₂`). Callers with an intermediate
high-watermark `S * w₁ ≤ M ≤ 2 ^ w₂` can pass `hM.trans hwM`. -/
theorem one_add_packedWords_lt_two_pow {S w₁ w₂ : ℕ} (hM : S * w₁ ≤ 2 ^ w₂) (hw₂ : 2 ≤ w₂) :
    1 + packedWords S w₁ w₂ < 2 ^ w₂ := by
  have hwpos : 0 < w₂ := by omega
  have hdiv : packedWords S w₁ w₂ < 2 ^ w₂ - 1 := by
    unfold packedWords
    rw [Nat.div_lt_iff_lt_mul hwpos]
    have hlin : 2 * w₂ ≤ 2 ^ w₂ := by
      have hsq := sq_lt_two_mul_two_pow hw₂
      rcases eq_or_lt_of_le hw₂ with rfl | hgt
      · decide
      · rcases eq_or_lt_of_le (show 3 ≤ w₂ by omega) with rfl | h4
        · decide
        · nlinarith
    rcases eq_or_lt_of_le hw₂ with rfl | hgt
    · norm_num at hM ⊢
      omega
    · have : 2 ^ w₂ * 3 ≤ 2 ^ w₂ * w₂ := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_sub_right_distrib, Nat.one_mul]
      omega
  omega

/-! ## Section 2: Flat programs with bounded target memory access -/

/-- One non-halting step of a flat program `p` whose data operation (if any) accesses only addresses
strictly below `L`. -/
@[expose] def NextBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) (s t : State r) : Prop :=
  Next w p s t ∧ ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data

/-- Exact-step non-halting run of `p` with every memory access strictly below `L`. -/
abbrev RunsBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r) :
    State r → State r → ℕ → Prop :=
  Relation.RelatesInSteps (NextBounded w L p)

/-- Halting run of `p` returning `v` in exactly `n` instructions (including the final `halt`) with
every memory access strictly below `L`. -/
@[expose] def ExecutesBounded {B : Basis} {r : ℕ} (w L : ℕ) (p : Program B r)
    (s : State r) (v n : ℕ) : Prop :=
  ∃ t m, RunsBounded w L p s t m ∧ step w p t = .halt v ∧ n = m + 1

/-- Forget the memory-access bound on `RunsBounded`. -/
theorem RunsBounded.toRuns {B : Basis} {r w L n : ℕ} {p : Program B r} {s t : State r}
    (h : RunsBounded w L p s t n) : Runs w p s t n :=
  h.map id fun _ _ hs => hs.1

/-- Forget the memory-access bound on `ExecutesBounded`. -/
theorem ExecutesBounded.toExecutes {B : Basis} {r w L v n : ℕ} {p : Program B r} {s : State r}
    (h : ExecutesBounded w L p s v n) : Executes w p s v n :=
  let ⟨t, m, hr, hh, hn⟩ := h
  ⟨t, m, hr.toRuns, hh, hn⟩

/-- Translate a flat program along a basis simulation `ψ : B.Simulates B'`. -/
@[expose] def programMapSimulates {B B' : Basis} (ψ : B.Simulates B') {r : ℕ} (p : Program B r) :
    Program B' r :=
  p.map fun
    | .op o => .op (o.mapSimulates ψ)
    | .jump t => .jump t
    | .branch c t => .branch c t
    | .halt i => .halt i
    | .rand d s => .rand d s

/-- Lift `RunsBounded` along a basis simulation `ψ : B.Simulates B'`. -/
theorem RunsBounded.mapSimulates {B B' : Basis} (ψ : B.Simulates B') {r w L n : ℕ}
    {p : Program B r} {s t : State r} (h : RunsBounded w L p s t n) :
    RunsBounded w L (programMapSimulates ψ p) s t n := by
  refine h.map id fun a b ⟨hn, hb⟩ => ?_
  unfold Next step at hn
  rcases hget : p[a.pc]? with _ | instr
  · simp [hget] at hn
  · simp only [hget] at hn
    cases instr with
    | op o =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.op (o.mapSimulates ψ)) := by
        simp [programMapSimulates, hget]
      cases he : o.eval w a.data with
      | none => simp [he] at hn
      | some y =>
        simp only [he] at hn
        cases hn
        refine ⟨by simp [Next, step, hget', Op.eval_mapSimulates_of_some ψ he], fun o' ho' => ?_⟩
        cases Option.some.inj (hget'.symm.trans ho')
        exact (Op.boundedAccess_mapSimulates_iff ψ L o a.data).mpr (hb o hget)
    | jump k =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.jump k) := by
        simp [programMapSimulates, hget]
      exact ⟨by simpa [Next, step, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | branch c k =>
      have hget' : (programMapSimulates ψ p)[a.pc]? = some (.branch c k) := by
        simp [programMapSimulates, hget]
      exact ⟨by simpa [Next, step, hget'] using hn, fun _ ho => by simp [hget'] at ho⟩
    | halt _ | rand _ _ => simp at hn

/-- Lift `ExecutesBounded` along a basis simulation `ψ : B.Simulates B'`. -/
theorem ExecutesBounded.mapSimulates {B B' : Basis} (ψ : B.Simulates B') {r w L v n : ℕ}
    {p : Program B r} {s : State r} (h : ExecutesBounded w L p s v n) :
    ExecutesBounded w L (programMapSimulates ψ p) s v n := by
  obtain ⟨t, m, hr, hh, hn⟩ := h
  rcases hget : p[t.pc]? with _ | instr
  · simp [step, hget] at hh
  · cases instr with
    | halt _ =>
      exact ⟨t, m, hr.mapSimulates ψ, by simpa [step, programMapSimulates, hget] using hh, hn⟩
    | op o =>
      simp only [step, hget] at hh
      cases he : o.eval w t.data <;> simp [he] at hh
    | jump _ | branch _ _ | rand _ _ => simp [step, hget] at hh

private abbrev boundedFlatMachine (w L : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (boundedInstructionSet w L B r) where
  Instr := Instr B r
  op
    | .inl op => .op op
    | .inr (dst, src) => .rand dst src
  goto := .jump
  jumpIf := .branch
  Step p s t := NextBounded w L p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc op x y hp h
    cases op with
    | inl op =>
      obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp h
      exact ⟨step_op (s := ⟨pc, x⟩) hp he, fun o' ho' => by
        cases Option.some.inj (hp.symm.trans ho'); exact hb⟩
    | inr regs => cases h
  step_goto hp := ⟨step_jump hp, fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_pos := by
    intro p pc target cond x hp h
    change cond.Holds x at h
    exact ⟨by simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩
  step_jumpIf_neg := by
    intro p pc target cond x hp h
    change ¬cond.Holds x at h
    exact ⟨by simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp,
      fun _ ho => by simp [hp] at ho⟩

private theorem assemble_boundedFlatMachine {B : Basis} {r : ℕ} (w L : ℕ) (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (boundedFlatMachine w L B r) c pc = c.assemble pc := by
  induction c generalizing pc <;>
    simp_all [Code.assemble, Cslib.Program.Code.assemble, boundedFlatMachine, flatMachine]

private theorem ExecBoundedExact.runsBounded {B : Basis} {r w L pc n : ℕ} {c : Code B r}
    {p : Program B r} {x y : Data r} (hp : p.Contains pc (c.assemble pc))
    (h : ExecBoundedExact w L c x y n) :
    RunsBounded w L p ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  obtain ⟨pre, post, rfl, rfl⟩ := hp
  have run := Cslib.Program.Exec.runs (boundedFlatMachine w L B r) h pre post
  rw [assemble_boundedFlatMachine] at run
  exact run.map (r' := NextBounded w L (pre ++ c.assemble pre.length ++ post))
    (fun s : ℕ × Data r => (⟨s.1, s.2⟩ : State r)) fun _ _ hs => hs

/-! ## Section 3: Uniform flat `Program` compiler via static jump-offset table -/

/-- Maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in a flat program. -/
@[expose] def programMaxConstBits {B : Basis} {r : ℕ} : Program B r → ℕ
  | [] => 0
  | .op (.const _ v) :: rest => max (Nat.log 2 v + 1) (programMaxConstBits rest)
  | _ :: rest => programMaxConstBits rest

private theorem maxConstBits_le_programMaxConstBits {B : Basis} {r : ℕ} {p : Program B r}
    {pc : ℕ} {o : Op B r} (h : p[pc]? = some (.op o)) :
    maxConstBits (.op o) ≤ programMaxConstBits p := by
  induction p generalizing pc with
  | nil => simp at h
  | cons hd tl ih =>
    cases pc with
    | zero =>
      cases Option.some.inj h
      cases o <;> simp [maxConstBits, programMaxConstBits]
    | succ k =>
      have htl := ih h
      cases hd with
      | op o' => cases o' <;> simp only [programMaxConstBits] <;> omega
      | _ => exact htl

/-- Canonical output register holding `min v (2 ^ w₂ - 1)` when `compileProgram` halts. -/
abbrev flatOutReg (r C : ℕ) : Fin (multiRegs r (3 * C)) :=
  multiScratch r (3 * C) ⟨5, by dsimp [multiScratchCount]; omega⟩

/-- Canonical `3 * C`-limb output bank holding the full logical output `v` when `compileProgram`
halts. -/
abbrev flatOutLimbs (r C : ℕ) : List (Fin (multiRegs r (3 * C))) :=
  List.ofFn fun k : Fin (3 * C) =>
    multiScratch r (3 * C) ⟨9 + k.val, by dsimp [multiScratchCount]; omega⟩

private theorem contains_prepend {B : Basis} {r base : ℕ} {p q : Program B r} (pre : Program B r)
    (h : p.Contains base q) : (pre ++ p).Contains (pre.length + base) q := by
  obtain ⟨l, post, rfl, rfl⟩ := h
  exact ⟨pre ++ l, post, by simp [List.append_assoc], by simp⟩

/-- Compiled target instruction count of one source flat instruction. Note that the `.op` and
`.branch` arms reference `(compileOpMulti ...).size` and `(compileCondMulti ...).size`, whose
underlying multi-word and bit-stream subroutines are kept opaque in their defining modules. -/
@[expose] def flatBlockLen (isExact : Bool) (C : ℕ) {r : ℕ} : Instr (wordBasis isExact) r → ℕ
  | .op o => (compileOpMulti isExact C o).size
  | .jump _ => 1
  | .branch c _ => (compileCondMulti r (3 * C) c).size + 1
  | .halt _ => 3 * C + 2
  | .rand _ _ => 1

/-- Target instruction index where compiled source block `k` starts in `compileProgram`. -/
@[expose] def flatOffset (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r)
    (k : ℕ) : ℕ :=
  ((p.take k).map (flatBlockLen isExact C)).sum

private def flatBlock (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc pos : ℕ) :
    Instr (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | .op o => (compileOpMulti isExact C o).assemble pos
  | .jump t => [.jump (off t)]
  | .branch c t =>
    (compileCondMulti r (3 * C) c).assemble pos ++
      [.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C))) (off t)]
  | .halt out => (copyToScratch r (3 * C) out 9 (by omega)).assemble pos ++ [.jump haltPc]
  | .rand _ _ => [.rand ⟨0, by wram_omega⟩ ⟨0, by wram_omega⟩]

private theorem flatBlock_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (instr : Instr (wordBasis isExact) r) :
    (flatBlock isExact C off haltPc pos instr).length = flatBlockLen isExact C instr := by
  cases instr <;> simp [flatBlock, flatBlockLen]

private def assembleFlatBlocks (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ) (haltPc : ℕ) :
    ℕ → Program (wordBasis isExact) r → Program .exact (multiRegs r (3 * C))
  | _, [] => []
  | pos, i :: rest =>
    flatBlock isExact C off haltPc pos i ++
      assembleFlatBlocks isExact C off haltPc (pos + flatBlockLen isExact C i) rest

private theorem assembleFlatBlocks_length (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos : ℕ) (q : Program (wordBasis isExact) r) :
    (assembleFlatBlocks isExact C off haltPc pos q).length =
      (q.map (flatBlockLen isExact C)).sum := by
  induction q generalizing pos with
  | nil => rfl
  | cons i rest ih => simp [assembleFlatBlocks, flatBlock_length, ih]

private theorem assembleFlatBlocks_contains (isExact : Bool) (C : ℕ) {r : ℕ} (off : ℕ → ℕ)
    (haltPc pos k : ℕ) {q : Program (wordBasis isExact) r} {instr : Instr (wordBasis isExact) r}
    (hk : q[k]? = some instr) :
    (assembleFlatBlocks isExact C off haltPc pos q).Contains
      ((q.take k).map (flatBlockLen isExact C)).sum
      (flatBlock isExact C off haltPc (pos + ((q.take k).map (flatBlockLen isExact C)).sum)
        instr) := by
  induction q generalizing pos k with
  | nil => simp at hk
  | cons i rest ih =>
    cases k with
    | zero =>
      cases Option.some.inj hk
      simpa [assembleFlatBlocks] using (Program.Contains.self _).append_left
    | succ k =>
      have hsub := ih (pos + flatBlockLen isExact C i) k (by simpa using hk)
      have hlen := flatBlock_length isExact C off haltPc pos i
      simpa [assembleFlatBlocks, hlen, Nat.add_assoc] using
        contains_prepend (flatBlock isExact C off haltPc pos i) hsub

private def flatHaltEpilogue (r d : ℕ) : Code .exact (multiRegs r d) :=
  (assembleLimbsCode d).rename (scratchEmbed r d (d + 9) (by omega))

private theorem flatHaltEpilogue_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (out : Fin r)
    {src : Data r} {x u : Data (multiRegs r (3 * C))} (hrel : MultiRel r (3 * C) base S w₁ w₂ src x)
    (hmap_u : (List.ofFn (scratchSlice r (3 * C) 9 (3 * C) (by omega))).map u.regs =
      (multiLimbList r (3 * C) out).map x.regs) :
    let d := 3 * C
    ∃ y, ExecWithin w₂ (flatHaltEpilogue r d) u y (9 * d + 15) ∧
      y.regs (flatOutReg r C) = min (src.regs out) (2 ^ w₂ - 1) ∧
      Bounded (radix w₂) y (flatOutLimbs r C) ∧
      value (radix w₂) y (flatOutLimbs r C) = src.regs out ∧
      y.mem = u.mem := by
  let d := 3 * C
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  let emb := scratchEmbed r d (d + 9) hmA
  have hemb := scratchEmbed_injective r d (d + 9) hmA
  have hmap : (assembleIn d).map (u.comap emb).regs = (multiLimbList r d out).map x.regs :=
    (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) u).trans hmap_u
  obtain ⟨z, hz, _, _, hzout, hzm, hzpres⟩ := assembleLimbsCode_exec hw₂ (u.comap emb)
    (bounded_of_map_eq hmap (hrel.limbs_bounded out))
  have hmap_y : (flatOutLimbs r C).map (z.extend emb u).regs =
      (multiLimbList r d out).map x.regs := by
    refine (List.ext_getElem (by simp [flatOutLimbs, assembleIn, registers, d])
      fun k hk _ => ?_).trans hmap
    have hk' : k < d := by simpa [flatOutLimbs] using hk
    simp only [flatOutLimbs, assembleIn, registers, List.getElem_map, List.getElem_ofFn,
      Data.comap_regs, Data.extend]
    have hext := hemb.extend_apply z.regs u.regs ⟨9 + k, by omega⟩
    exact hext.trans (hzpres _ (List.mem_ofFn.mpr ⟨⟨k, hk'⟩, rfl⟩))
  refine ⟨z.extend emb u, hz.rename hemb, ?_,
    bounded_of_map_eq hmap_y (hrel.limbs_bounded out),
    (congrArg (Nat.ofDigits (radix w₂)) hmap_y).trans (hrel.reg_eq out), hzm⟩
  have hval : value (radix w₂) (u.comap emb) (assembleIn d) = src.regs out :=
    (congrArg (Nat.ofDigits (radix w₂)) hmap).trans (hrel.reg_eq out)
  exact (hemb.extend_apply z.regs u.regs (assembleOut d)).trans (by rw [hzout, hval])

/-- Compile a flat Word-RAM program over `wordBasis isExact` into a flat `Basis.exact` program
over `multiRegs r (3 * C)` via a static jump-offset table so per-step dilation is independent of
`p.length`. Runs uniformly for every `2 ≤ w₂` and `w₁ ≤ C * w₂` (reading `w₂` via
`Op.exactWidth`). -/
def compileProgram (isExact : Bool) (C : ℕ) {r : ℕ} (p : Program (wordBasis isExact) r) :
    Program .exact (multiRegs r (3 * C)) :=
  let haltPc := flatOffset isExact C p p.length
  assembleFlatBlocks isExact C (flatOffset isExact C p) haltPc 0 p ++
    (flatHaltEpilogue r (3 * C)).assemble haltPc ++ [.halt (flatOutReg r C)]

/-- Source entry PC `0` always maps to target instruction index `0`. -/
@[simp] theorem flatOffset_zero (isExact : Bool) (C : ℕ) {r : ℕ}
    (p : Program (wordBasis isExact) r) : flatOffset isExact C p 0 = 0 := by
  unfold flatOffset
  rfl

/-- Successor recurrence advancing `flatOffset` across source instruction `p[k]? = some instr`. -/
theorem flatOffset_succ (isExact : Bool) (C : ℕ) {r : ℕ}
    {p : Program (wordBasis isExact) r} {k : ℕ} {instr : Instr (wordBasis isExact) r}
    (hk : p[k]? = some instr) :
    flatOffset isExact C p (k + 1) = flatOffset isExact C p k + flatBlockLen isExact C instr := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
  simp [flatOffset, List.take_succ_eq_append_getElem hlt, hget]

/-- Frontier-bounded simulation of `compileProgram`: every halting source run accessing addresses
`< S` in `n` instructions compiles to a halting target run accessing addresses
`< base + packedWords S w₁ w₂` in at most `multiStepFactor C (programMaxConstBits p) * n + 30 * C +
  18`
instructions (independent of `p.length`, `S`, `w₁`, and `w₂`). The halting state stores the full
logical output `v` across `flatOutLimbs r C` and emits scalar `min v (2 ^ w₂ - 1)`. -/
theorem compileProgram_executesBounded {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {p : Program (wordBasis isExact) r} {s₀ : State r} {tgt₀ : Data (multiRegs r (3 * C))}
    (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    let d := 3 * C
    let L := base + packedWords S w₁ w₂
    let cp := compileProgram isExact C p
    ∃ tFin m, m + 1 ≤ multiStepFactor C (programMaxConstBits p) * n + 10 * d + 18 ∧
      RunsBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ tFin m ∧
      step w₂ cp tFin = .halt (min v (2 ^ w₂ - 1)) ∧
      ExecutesBounded w₂ L cp ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ (min v (2 ^ w₂ - 1)) (m + 1) ∧
      Bounded (radix w₂) tFin.data (flatOutLimbs r C) ∧
      value (radix w₂) tFin.data (flatOutLimbs r C) = v ∧
      ∀ addr < base, tFin.data.mem addr = tgt₀.mem addr := by
  intro d L cp
  let K := multiStepFactor C (programMaxConstBits p)
  let off := flatOffset isExact C p
  let haltPc := off p.length
  let pre := assembleFlatBlocks isExact C off haltPc 0 p
  let ep := (flatHaltEpilogue r d).assemble haltPc
  have hblk {k instr} (hk : p[k]? = some instr) :
      cp.Contains (off k) (flatBlock isExact C off haltPc (off k) instr) :=
    let ⟨l, post, hcat, hlen⟩ := assembleFlatBlocks_contains isExact C off haltPc 0 k hk
    ⟨l, post ++ ep ++ [.halt (flatOutReg r C)], by
      rw [show cp = pre ++ ep ++ [.halt (flatOutReg r C)] from rfl, show pre = _ from hcat]
      simp only [List.append_assoc, off, flatOffset, Nat.zero_add], hlen⟩
  let Sim (a b : State r) (ta : Data (multiRegs r d)) (B : ℕ) : Prop :=
    ∃ tb m, m ≤ B ∧ RunsBounded w₂ L cp ⟨off a.pc, ta⟩ ⟨off b.pc, tb⟩ m ∧
      MultiRel r d base S w₁ w₂ b.data tb ∧ ∀ addr < base, tb.mem addr = ta.mem addr
  have hstep {a b : State r} {ta} (hra : MultiRel r d base S w₁ w₂ a.data ta)
      (hs : NextBounded w₁ S p a b) : Sim a b ta K := by
    obtain ⟨hn, hb⟩ := hs
    rcases hk : p[a.pc]? with _ | instr
    · simp [Next, step, hk] at hn
    · have hc := hblk hk
      simp only [Next, step, hk] at hn
      cases instr with
      | op o =>
        cases he : o.eval w₁ a.data with
        | none => simp [he] at hn
        | some yd =>
          cases (show Outcome.next ⟨a.pc + 1, yd⟩ = .next b by simpa [he] using hn)
          obtain ⟨tb, ⟨m, hm, hex⟩, hrb, hmem⟩ := compileOpMulti_execBounded hw₂ hC hfit
            (maxConstBits_le_programMaxConstBits hk) hra (hb o hk) he
          exact ⟨tb, m, hm, by simpa [off, flatOffset_succ isExact C hk, flatBlockLen] using
            ExecBoundedExact.runsBounded (by simpa [flatBlock] using hc) hex, hrb, hmem⟩
      | jump t =>
        cases hn
        exact ⟨ta, 1, by dsimp only [K]; wram_omega, .single ⟨step_jump hc.head, fun _ ho => by
          cases hc.head.symm.trans ho⟩, hra, fun _ _ => rfl⟩
      | branch cond t =>
        cases hn
        obtain ⟨tu, ⟨m, hm, hex⟩, hru, hmu, h1, _, hiff⟩ :=
          compileCondMulti_execBounded (L := L) (by omega) cond hra
        have hbr : cp[off a.pc + (compileCondMulti r d cond).size]? =
            some (.branch (.eq (multiCondReg r d) (multiOneReg r d)) (off t)) := by
          simpa [Code.length_assemble] using hc.append_right.head
        have hsb := step_branch (w := w₂) (s := ⟨_, tu⟩) hbr
        have hpc : (if cond.Holds a.data then off t
            else off a.pc + (compileCondMulti r d cond).size + 1) =
            off (if cond.Holds a.data then t else a.pc + 1) := by
          split_ifs <;> simp [d, off, flatOffset_succ isExact C hk, flatBlockLen, Nat.add_assoc]
        simp only [show Cond.Holds (.eq (multiCondReg r d) (multiOneReg r d)) tu ↔
          cond.Holds a.data by simp [Cond.Holds, h1, hiff], hpc] at hsb
        exact ⟨tu, m + 1, by dsimp only [K, d]; wram_omega,
          (ExecBoundedExact.runsBounded hc.append_left hex).trans
            (.single ⟨hsb, fun _ ho => by cases hbr.symm.trans ho⟩),
          hru, fun addr _ => congrFun hmu addr⟩
      | halt _ | rand _ _ => simp at hn
  obtain ⟨sFin, steps, hruns, hhalt, rfl⟩ := h
  have hgo {k} {a b : State r} {ta} (hr : RunsBounded w₁ S p a b k)
      (hra : MultiRel r d base S w₁ w₂ a.data ta) : Sim a b ta (K * k) := by
    induction hr generalizing ta with
    | refl => exact ⟨ta, 0, Nat.zero_le _, .refl _, hra, fun _ _ => rfl⟩
    | @tail _ _ _ _ hlast ih =>
      obtain ⟨tm, m₁, hm₁, hr₁, hrm, hmem₁⟩ := ih hra
      obtain ⟨tb, m₂, hm₂, hr₂, hrb, hmem₂⟩ := hstep hrm hlast
      exact ⟨tb, m₁ + m₂, by rw [Nat.mul_add, Nat.mul_one]; omega, hr₁.trans hr₂, hrb,
        fun addr ha => (hmem₂ addr ha).trans (hmem₁ addr ha)⟩
  obtain ⟨tMid, m₀, hm₀, hr₀, hrMid, hmem₀⟩ := hgo hruns hrel₀
  obtain ⟨out, hkh, rfl⟩ : ∃ out, p[sFin.pc]? = some (.halt out) ∧ sFin.data.regs out = v :=
    match hkh : p[sFin.pc]? with
    | none => by simp [step, hkh] at hhalt
    | some (.op o) => by cases he : o.eval w₁ sFin.data <;> simp [step, hkh, he] at hhalt
    | some (.halt out) => ⟨out, rfl, by simpa [step, hkh] using hhalt⟩
    | some (.jump _) | some (.branch _ _) | some (.rand _ _) => by simp [step, hkh] at hhalt
  obtain ⟨t1, ⟨m₁, hm₁, hex₁⟩, hm₁m, hmap₁, _⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := L) (by omega : 9 + d ≤ _) out tMid
  have hjp : cp[off sFin.pc + (copyToScratch r d out 9 (by omega)).size]? =
      some (.jump haltPc) := by simpa [Code.length_assemble] using (hblk hkh).append_right.head
  obtain ⟨yFin, hyFin, hro, hbo, hvo, hmo⟩ := flatHaltEpilogue_exec hw₂ out hrMid hmap₁
  obtain ⟨m₃, hm₃, hex₃⟩ := ExecBounded.of_execWithin_regOnly (L := L)
    (isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d)) hyFin
  have hbl : pre.length = haltPc := by
    simpa [pre, haltPc, off, flatOffset] using assembleFlatBlocks_length isExact C off haltPc 0 p
  have hepi : cp.Contains haltPc ep := by
    simpa [cp, compileProgram, pre, ep, hbl, List.append_assoc] using
      contains_prepend pre (Program.Contains.self _).append_left
  have hhg : cp[haltPc + (flatHaltEpilogue r d).size]? = some (.halt (flatOutReg r C)) := by
    rw [show cp = pre ++ ep ++ [.halt (flatOutReg r C)] from rfl, ← hbl]
    simp [ep, Code.length_assemble]
  have hrun := hr₀.trans <| (ExecBoundedExact.runsBounded (hblk hkh).append_left hex₁).trans <|
    (Relation.RelatesInSteps.single ⟨step_jump hjp, fun _ ho => by cases hjp.symm.trans ho⟩).trans
      (ExecBoundedExact.runsBounded hepi hex₃)
  have hsh : step w₂ cp ⟨haltPc + (flatHaltEpilogue r d).size, yFin⟩ =
      .halt (min (sFin.data.regs out) (2 ^ w₂ - 1)) := by simp only [step, hhg, hro]
  have hm : m₀ + (m₁ + (1 + m₃)) + 1 ≤ K * (steps + 1) + 10 * d + 18 := by
    rw [Nat.mul_succ]
    omega
  exact ⟨⟨_, yFin⟩, m₀ + (m₁ + (1 + m₃)), hm, hrun, hsh,
    ⟨_, _, hrun, hsh, rfl⟩, hbo, hvo, fun a ha => (congrFun (hmo.trans hm₁m) a).trans (hmem₀ a ha)⟩

/-- Single-word scalar output corollary of `compileProgram_executesBounded`: whenever the source
halting value satisfies `v < 2 ^ w₂`, `compileProgram` halts with `v` verbatim while accessing only
addresses `< base + packedWords S w₁ w₂`. -/
theorem compileProgram_executesBounded_of_lt {isExact : Bool} {C r base S w₁ w₂ v n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (hv : v < 2 ^ w₂) {p : Program (wordBasis isExact) r} {s₀ : State r}
    {tgt₀ : Data (multiRegs r (3 * C))} (hrel₀ : MultiRel r (3 * C) base S w₁ w₂ s₀.data tgt₀)
    (h : ExecutesBounded w₁ S p s₀ v n) :
    ∃ m ≤ multiStepFactor C (programMaxConstBits p) * n + 30 * C + 18,
      ExecutesBounded w₂ (base + packedWords S w₁ w₂) (compileProgram isExact C p)
        ⟨flatOffset isExact C p s₀.pc, tgt₀⟩ v m := by
  obtain ⟨_, m, hm, _, _, hex, _⟩ := compileProgram_executesBounded hw₂ hC hfit hrel₀ h
  exact ⟨m + 1, by
    change m + 1 ≤ multiStepFactor C (programMaxConstBits p) * n + 10 * (3 * C) + 18 at hm
    omega,
    by rwa [Nat.min_eq_left (by omega)] at hex⟩

/-! ## Section 4: Resizable `RCode` compiler -/

/-- Maximum bit length `Nat.log 2 v + 1` of compile-time `.const` immediates in an `RCode`. -/
@[expose] def rMaxConstBits {B : Basis} {r : ℕ} : RCode B r → ℕ
  | .op (.const _ v) => Nat.log 2 v + 1
  | .seq c₁ c₂ | .branch _ c₁ c₂ => max (rMaxConstBits c₁) (rMaxConstBits c₂)
  | .loop _ body | .loopUntil _ body => rMaxConstBits body
  | .skip | .op _ | .grow _ | .shrink | .rand _ _ => 0

private abbrev rMkLoop {B : Basis} {r : ℕ} (isUntil : Bool) (t : Cond r) (body : RCode B r) :
    RCode B r :=
  if isUntil then .loopUntil t body else .loop t body

private theorem rdemonic_loopMode_pos {B : Basis} {r w L_peak T : ℕ} (isUntil : Bool)
    {t : Cond r} {body : RCode B r} {x : RData r} {P : RData r → Prop}
    (h : RDemonicExec w L_peak (rMkLoop isUntil t body) x T P) : 0 < T := by
  generalize hc : rMkLoop isUntil t body = c at h
  induction h with
  | loop_exit _ _ _ | loop_iter _ _ _ _ _ | loopUntil_exit _ _ _ | loopUntil_iter _ _ _ _ _ =>
    omega
  | mono _ hle _ ih => exact lt_of_lt_of_le (ih hc) hle
  | _ => cases isUntil <;> cases hc

private theorem fits_frontier_w₂ {base S_peak S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) (hL : S ≤ S_peak) (hfitS : Fits w₁ S) :
    Fits w₂ S := by
  by_cases hle : w₁ ≤ w₂
  · exact hfitS.mono hle
  · have h1 : S ≤ packedWords S w₁ w₂ := le_packedWords_of_le hw₂ (by omega)
    have h2 : packedWords S w₁ w₂ ≤ packedWords S_peak w₁ w₂ := packedWords_mono hL le_rfl
    fits

private theorem demonicGrow_update {w S newVal : ℕ} {mem : ℕ → ℕ} (hz : ∀ a, S ≤ a → mem a = 0)
    (hv : newVal < 2 ^ w) : DemonicGrow w S 1 mem (Function.update mem S newVal) := by
  refine ⟨fun a ha => Function.update_of_ne (by omega) _ _, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
  · have : a = S := by omega
    subst this
    simpa [Fits] using hv
  · exact (Function.update_of_ne (by omega) _ _).trans (hz a (by omega))

private theorem packedMem_congr_src {base S w₁ w₂ : ℕ} {src₁ src₂ mem : ℕ → ℕ}
    (h : PackedMem base S w₁ w₂ src₁ mem) (heq : ∀ i < S, src₁ i = src₂ i) :
    PackedMem base S w₁ w₂ src₂ mem :=
  ⟨fun i hi => (h.read_eq i hi).trans (heq i hi), h.mem_lt, h.trailing⟩

private theorem rdata_bounded_of_data {r w : ℕ} {x : RData r} (hd : x.toData.Bounded w)
    (hf : Fits w x.frontier) (hz : ∀ a, x.frontier ≤ a → x.mem a = 0) : x.Bounded w :=
  ⟨hd, hf, hz⟩

private theorem rdata_bounded_extend_data {m n w : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) {d : Data m} {u : RData n} (hdb : d.Bounded w) (hub : u.Bounded w)
    (hz : ∀ a, u.frontier ≤ a → d.mem a = 0) :
    (RData.extend f ⟨d.regs, d.mem, u.frontier⟩ u).Bounded w :=
  (rdata_bounded_of_data (x := ⟨d.regs, d.mem, u.frontier⟩) hdb hub.frontier_fits hz).extend hf hub

private theorem demonicGrow_bounded {r w newVal : ℕ} {x : RData r} (hb : x.Bounded w)
    (hfitS : Fits w (x.frontier + 1)) (hnv : newVal < 2 ^ w) :
    DemonicGrow w x.frontier 1 x.mem (Function.update x.mem x.frontier newVal) ∧
      (RData.mk x.regs (Function.update x.mem x.frontier newVal) (x.frontier + 1)).Bounded w := by
  have hd := demonicGrow_update (fun _ => hb.zero_above) hnv
  exact ⟨hd, ⟨hb.1.1, fun a => by
    by_cases ha : a = x.frontier
    · subst ha
      simpa [Function.update_self, Fits] using hnv
    · simpa [Function.update_of_ne ha] using hb.1.2 a⟩, hfitS, hd.2.2⟩

private theorem rdemonic_bumpSize_exec {n w₂ Lp cur next : ℕ} (isGrow : Bool) (hw₂ : 0 < w₂)
    (oneReg sizeReg : Fin n) (hne : sizeReg ≠ oneReg) {z : RData n} (hzfr : z.frontier ≤ Lp)
    (hsz : z.regs sizeReg = cur) (hnext : next = if isGrow then cur + 1 else cur - 1)
    (hpos : isGrow = false → 1 ≤ cur) (hfit : Fits w₂ next) :
    let op : BinOp := if isGrow then .add else .sub
    let y := (z.set oneReg 1).set sizeReg next
    RDemonicExec (B := .exact) w₂ Lp
      (.seq (.op (.const oneReg 1)) (.op (.exactBin op sizeReg sizeReg oneReg))) z 2 (· = y) := by
  have hc1 := RDemonicExec.const (B := .exact) (w := w₂) (d := oneReg) (v := 1) (x := z)
    hzfr (fits_one hw₂.ne')
  cases isGrow
  · exact hc1.seq_eq (RDemonicExec.exactBin (f := .sub) (d := sizeReg) (i := sizeReg) (j := oneReg)
      (x := z.set oneReg 1) hzfr (by simp [BinOp.evalExact, hne, hsz, hnext, hpos rfl]) hfit)
  · exact hc1.seq_eq (RDemonicExec.exactBin (f := .add) (d := sizeReg) (i := sizeReg) (j := oneReg)
      (x := z.set oneReg 1) hzfr (by simp [BinOp.evalExact, hne, hsz, hnext]) hfit)

private theorem rdemonic_copy_eq {B : Basis} {r w L_peak : ℕ} {d s : Fin r} {x : RData r} {v : ℕ}
    (hL : x.frontier ≤ L_peak) (hv : x.regs s = v) :
    RDemonicExec (B := B) w L_peak (.op (.copy d s)) x 1 (· = x.set d v) := by
  subst hv; exact RDemonicExec.copy hL

/-- Register count of the resizable single-register compiler: `singleRegs r` plus the logical
frontier slot and two scratch lanes reserved for `growWordCode` / `shrinkWordCode`. -/
abbrev rSingleRegs (r : ℕ) : ℕ := singleRegs r + 3

/-- Logical word-frontier register `S` in `rSingleRegs r`. -/
abbrev rSingleSizeReg (r : ℕ) : Fin (rSingleRegs r) :=
  ⟨singleRegs r, by dsimp [rSingleRegs]; omega⟩

/-- Injective map placing the twelve single-register resize scratch lanes in `rSingleRegs r`. -/
abbrev rSingleResizeMap (r : ℕ) (k : Fin 12) : Fin (rSingleRegs r) :=
  if hk : k.val < 10 then Fin.castAdd 3 (singleScratch r ⟨k.val, hk⟩)
  else if k.val = 10 then ⟨singleRegs r + 1, by dsimp [rSingleRegs]; omega⟩
  else ⟨singleRegs r + 2, by dsimp [rSingleRegs]; omega⟩

private theorem rSingleResizeMap_injective (r : ℕ) : Function.Injective (rSingleResizeMap r) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold rSingleResizeMap at hv
  split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch, singleRegs] at hv <;>
    exact Fin.ext (by omega)

/-- Canonical packed resizable memory storing `src.mem[0, src.frontier)` in
`[base, base + packedWords src.frontier w₁ w₂)`, retaining `bgMem` strictly below `base`, and
zeroing all addresses at or above `base + packedWords src.frontier w₁ w₂`. -/
@[expose] def packedRMem {r : ℕ} (base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) (a : ℕ) : ℕ :=
  let bg := fun k => if k < base then bgMem k else 0
  if a < base + packedWords src.frontier w₁ w₂ then
    packMemPrefix base src.frontier w₁ w₂ src.mem bg src.frontier a
  else 0

/-- Specification of `packedRMem`: `PackedMem` image, `w₂`-boundedness, preserved `< base` prefix,
and zeroed addresses at or above `base + packedWords src.frontier w₁ w₂`. -/
theorem packedRMem_spec {r base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) {bgMem : ℕ → ℕ}
    {src : RData r} (hsrc : ∀ i < src.frontier, Fits w₁ (src.mem i)) :
    PackedMem base src.frontier w₁ w₂ src.mem (packedRMem base w₁ w₂ bgMem src) ∧
      ((∀ a < base, Fits w₂ (bgMem a)) → ∀ a, Fits w₂ (packedRMem base w₁ w₂ bgMem src a)) ∧
      (∀ a < base, packedRMem base w₁ w₂ bgMem src a = bgMem a) ∧
      ∀ a, base + packedWords src.frontier w₁ w₂ ≤ a → packedRMem base w₁ w₂ bgMem src a = 0 := by
  let bg := fun k => if k < base then bgMem k else 0
  obtain ⟨hp, hf, hout⟩ := packMemPrefix_spec (base := base) (w₁ := w₁) (srcMem := src.mem)
    (bgMem := bg) hw₂ src.frontier le_rfl
  have hp' : PackedMem base src.frontier w₁ w₂
      (fun i => if i < src.frontier then src.mem i else 0)
      (packedRMem base w₁ w₂ bgMem src) :=
    (hp hsrc).congr hw₂ fun a _ hhi => by simp [packedRMem, bg, hhi]
  refine ⟨packedMem_congr_src hp' fun i hi => by simp [hi],
    fun hbg a => by
      have hbg' : ∀ k, k < base ∨ base + packedWords src.frontier w₁ w₂ ≤ k → Fits w₂ (bg k) :=
        fun k _ => by dsimp only [bg]; split_ifs with h; exacts [hbg k h, fits_zero w₂]
      dsimp only [packedRMem]
      split_ifs
      · exact hf hbg' a
      · exact fits_zero w₂,
    fun a ha => by
      have hlt : a < base + packedWords src.frontier w₁ w₂ :=
        Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
      simpa [packedRMem, bg, hlt, ha] using hout a (.inl ha),
    fun a ha => by simp [packedRMem, Nat.not_lt.mpr ha]⟩

/-- Uniqueness of `packedRMem` given a matching `PackedMem` image, preserved `< base` prefix,
matching frontier, and zeros at or above the frontier. -/
theorem packedRMem_eq {r base w₁ w₂ n : ℕ} (hw₂ : 0 < w₂) {bgMem : ℕ → ℕ}
    {src : RData r} {y : RData n}
    (hzero : ∀ a, y.frontier ≤ a → y.mem a = 0)
    (hfr : y.frontier = base + packedWords src.frontier w₁ w₂)
    (hpack : PackedMem base src.frontier w₁ w₂ src.mem y.mem)
    (hpre : ∀ a < base, y.mem a = bgMem a) :
    y.mem = packedRMem base w₁ w₂ bgMem src := by
  obtain ⟨hp, _, hpr, hhi⟩ := packedRMem_spec (bgMem := bgMem) hw₂
    fun i hi => hpack.read_eq i hi ▸ readWord_lt base w₁ w₂ y.mem i
  funext a
  by_cases ha : a < base
  · exact (hpre a ha).trans (hpr a ha).symm
  · by_cases hb : a < base + packedWords src.frontier w₁ w₂
    · exact hpack.unique hp (Nat.not_lt.mp ha) hb
    · exact (hzero a (hfr ▸ Nat.not_lt.mp hb)).trans (hhi a (Nat.not_lt.mp hb)).symm

private theorem rdemonic_clearCode {n w L_peak : ℕ} (ds : List (Fin n)) {x : RData n}
    (hxb : x.Bounded w) (hL : x.frontier ≤ L_peak) :
    ∃ y : RData n, RDemonicExec w L_peak (RCode.ofCode (clearCode ds)) x ds.length (· = y) ∧
      y.Bounded w ∧ y.frontier = x.frontier ∧ y.mem = x.mem ∧
      (∀ d ∈ ds, y.regs d = 0) ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  obtain ⟨yd, hyd, hy0, hym, hyf⟩ := exec_clearCode (w := w) ds x.toData
  let y : RData n := ⟨yd.regs, yd.mem, x.frontier⟩
  refine ⟨y, RDemonicExec.of_execWithin_regOnly hL (isRegOnly_clearCode ds) hyd,
    ⟨⟨fun i => by
        by_cases hi : i ∈ ds
        · exact (hy0 i hi).symm ▸ fits_zero w
        · exact (hyf i hi).symm ▸ hxb.regs_fits i,
      fun a => (congrFun hym a).symm ▸ hxb.mem_fits a⟩,
      hxb.frontier_fits, fun a ha => (congrFun hym a).trans (hxb.zero_above ha)⟩,
    rfl, hym, hy0, hyf⟩

/-- Per-step constant dilation factor of the resizable single-register compiler. -/
abbrev rSingleStepFactor : ℕ := 79

/-- All twelve temporary scratch lanes of `rSingleRegs r` are zero. -/
@[expose] def RSingleScratchZero (r : ℕ) (tgt : RData (rSingleRegs r)) : Prop :=
  ∀ k : Fin 12, tgt.regs (rSingleResizeMap r k) = 0

/-- Register-only gadget zeroing all twelve scratch lanes of `rSingleRegs r` in `12` steps. -/
def clearRSingleScratch (r : ℕ) : RCode .exact (rSingleRegs r) :=
  RCode.ofCode (clearCode (List.ofFn (rSingleResizeMap r)))

/-- Simulation invariant for the resizable single-register compiler (`w₁ ≤ w₂`), locking the target
hardware frontier to the exact tight ceiling `base + packedWords src.frontier w₁ w₂`. -/
structure RSingleRel (r base w₁ w₂ : ℕ) (src : RData r) (tgt : RData (rSingleRegs r)) : Prop where
  /-- Source resizable state is well-bounded at width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target resizable state is well-bounded at width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Core single-register data relation holds on the active prefix `[0, src.frontier)`. -/
  data_rel : SingleRel r base src.frontier w₁ w₂ src.toData (tgt.toData.comap (Fin.castAdd 3))
  /-- Target hardware frontier equals `base + packedWords src.frontier w₁ w₂`. -/
  frontier_eq : tgt.frontier = base + packedWords src.frontier w₁ w₂
  /-- Dedicated size register stores `src.frontier`. -/
  size_eq : tgt.regs (rSingleSizeReg r) = src.frontier

private def rSingleSetupResize (r : ℕ) : RCode .exact (rSingleRegs r) :=
  .seq (.op (.copy (rSingleResizeMap r 0) (Fin.castAdd 3 (singleBaseReg r)))) <|
  .seq (.op (.copy (rSingleResizeMap r 9) (Fin.castAdd 3 (singleWidthReg r)))) <|
  .op (.copy (rSingleResizeMap r 10) (rSingleSizeReg r))

/-- Compile a structured resizable program onto the growing single-register layout (`w₁ ≤ w₂`),
delegating `RCode.rand` to `compileRand`. -/
def compileRCodeSingleWithRand (isExact : Bool) {r : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rSingleRegs r)) :
    RCode (wordBasis isExact) r → RCode .exact (rSingleRegs r)
  | .skip => .skip
  | .op o =>
    .seq ((RCode.ofCode (compileOpSingle isExact o)).rename (Fin.castAdd 3)) (clearRSingleScratch r)
  | .grow dst =>
    .seq (rSingleSetupResize r) <|
    .seq (growWordCode.rename (rSingleResizeMap r)) <|
    .seq (.op (.copy (Fin.castAdd 3 (singleReg r dst)) (rSingleSizeReg r))) <|
    .seq (.seq (.op (.const (rSingleResizeMap r 0) 1))
      (.op (.exactBin .add (rSingleSizeReg r) (rSingleSizeReg r) (rSingleResizeMap r 0)))) <|
    clearRSingleScratch r
  | .shrink =>
    .seq (rSingleSetupResize r) <|
    .seq (shrinkWordCode.rename (rSingleResizeMap r)) <|
    .seq (.seq (.op (.const (rSingleResizeMap r 0) 1))
      (.op (.exactBin .sub (rSingleSizeReg r) (rSingleSizeReg r) (rSingleResizeMap r 0)))) <|
    clearRSingleScratch r
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileRCodeSingleWithRand isExact compileRand c₁)
      (compileRCodeSingleWithRand isExact compileRand c₂)
  | .branch t p q =>
    .branch (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand p)
      (compileRCodeSingleWithRand isExact compileRand q)
  | .loop t body =>
    .loop (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand body)
  | .loopUntil t body =>
    .loopUntil (t.rename (Fin.castAdd 3 ∘ singleReg r))
      (compileRCodeSingleWithRand isExact compileRand body)

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.rand`. -/
@[simp] theorem compileRCodeSingleWithRand_rand (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (d s : Fin r) :
    compileRCodeSingleWithRand isExact f (.rand d s) = f d s := by
  unfold compileRCodeSingleWithRand; rfl

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.seq`. -/
@[simp] theorem compileRCodeSingleWithRand_seq (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (c₁ c₂ : RCode (wordBasis isExact) r) :
    compileRCodeSingleWithRand isExact f (.seq c₁ c₂) =
      .seq (compileRCodeSingleWithRand isExact f c₁)
        (compileRCodeSingleWithRand isExact f c₂) := by
  conv_lhs => unfold compileRCodeSingleWithRand

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.branch`. -/
@[simp] theorem compileRCodeSingleWithRand_branch (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (t : Cond r)
    (p q : RCode (wordBasis isExact) r) :
    compileRCodeSingleWithRand isExact f (.branch t p q) =
      .branch (t.rename (Fin.castAdd 3 ∘ singleReg r))
        (compileRCodeSingleWithRand isExact f p)
        (compileRCodeSingleWithRand isExact f q) := by
  conv_lhs => unfold compileRCodeSingleWithRand

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.loop`. -/
@[simp] theorem compileRCodeSingleWithRand_loop (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (t : Cond r)
    (body : RCode (wordBasis isExact) r) :
    compileRCodeSingleWithRand isExact f (.loop t body) =
      .loop (t.rename (Fin.castAdd 3 ∘ singleReg r))
        (compileRCodeSingleWithRand isExact f body) := by
  conv_lhs => unfold compileRCodeSingleWithRand

/-- `@[simp]` equation for `compileRCodeSingleWithRand` on `.loopUntil`. -/
@[simp] theorem compileRCodeSingleWithRand_loopUntil (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rSingleRegs r)) (t : Cond r)
    (body : RCode (wordBasis isExact) r) :
    compileRCodeSingleWithRand isExact f (.loopUntil t body) =
      .loopUntil (t.rename (Fin.castAdd 3 ∘ singleReg r))
        (compileRCodeSingleWithRand isExact f body) := by
  conv_lhs => unfold compileRCodeSingleWithRand

private theorem rSingleCond_holds {r base w₁ w₂ : ℕ} {src : RData r}
    {tgt : RData (rSingleRegs r)} (hrel : RSingleRel r base w₁ w₂ src tgt) (t : Cond r) :
    (t.rename (Fin.castAdd 3 ∘ singleReg r)).Holds tgt.toData ↔ t.Holds src.toData := by
  cases t <;> simp only [Cond.rename, Cond.Holds, Function.comp_apply,
    show ∀ i, tgt.toData.regs (Fin.castAdd 3 (singleReg r i)) = src.toData.regs i from
      hrel.data_rel.reg_eq]

private theorem rSingleSetupResize_exec {r base w₁ w₂ L_peak : ℕ} {src : RData r}
    {tgt : RData (rSingleRegs r)} (hrel : RSingleRel r base w₁ w₂ src tgt)
    (hL : tgt.frontier ≤ L_peak) :
    let u1 := tgt.set (rSingleResizeMap r 0) base
    let u2 := u1.set (rSingleResizeMap r 9) w₁
    let u3 := u2.set (rSingleResizeMap r 10) src.frontier
    RDemonicExec w₂ L_peak (rSingleSetupResize r) tgt 3 (· = u3) ∧
      RSingleRel r base w₁ w₂ src u3 ∧
      u3.regs (rSingleResizeMap r 0) = base ∧ u3.regs (rSingleResizeMap r 9) = w₁ ∧
      u3.regs (rSingleResizeMap r 10) = src.frontier := by
  let u1 := tgt.set (rSingleResizeMap r 0) base
  let u2 := u1.set (rSingleResizeMap r 9) w₁
  let u3 := u2.set (rSingleResizeMap r 10) src.frontier
  have h1 : RDemonicExec (B := .exact) w₂ L_peak _ tgt 1 (· = u1) :=
    rdemonic_copy_eq hL hrel.data_rel.base_eq
  have h2 : RDemonicExec (B := .exact) w₂ L_peak _ u1 1 (· = u2) :=
    rdemonic_copy_eq hL ((Function.update_of_ne (fun h => by
      have : r + 1 = r + 2 := congrArg Fin.val h; omega) _ _).trans hrel.data_rel.width_eq)
  have h3 : RDemonicExec (B := .exact) w₂ L_peak _ u2 1 (· = u3) :=
    rdemonic_copy_eq hL ((Function.update_of_ne (fun h => by
      have : r + 12 = r + 2 + 9 := congrArg Fin.val h; omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have : r + 12 = r + 2 := congrArg Fin.val h; omega) _ _).trans hrel.size_eq))
  have hb3 : u3.Bounded w₂ :=
    ((hrel.tgt_bounded.set (hrel.data_rel.base_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.size_eq ▸ hrel.tgt_bounded.regs_fits _)
  have hlo : ∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 ∨ j.val = r + 12 → u3.regs j = tgt.regs j :=
    by
    intro j hj
    have ha : j ≠ rSingleResizeMap r 10 := fun h => by
      have : j.val = r + 13 := congrArg Fin.val h; omega
    have hb : j ≠ rSingleResizeMap r 9 := fun h => by
      have : j.val = r + 11 := congrArg Fin.val h; omega
    have hc : j ≠ rSingleResizeMap r 0 := fun h => by
      have : j.val = r + 2 := congrArg Fin.val h; omega
    dsimp only [u3, u2, u1, RData.set_regs]
    update_simp
  have hneS : ∀ a b : Fin 12, a ≠ b → rSingleResizeMap r a ≠ rSingleResizeMap r b :=
    fun _ _ h he => h (rSingleResizeMap_injective r he)
  exact ⟨h1.seq_eq (h2.seq_eq h3),
    ⟨hrel.src_bounded, hb3,
      ⟨⟨fun k => hb3.regs_fits _, hb3.mem_fits⟩, hrel.data_rel.src_regs_lt,
        (hlo _ (.inl (by simp [singleBaseReg]))).trans hrel.data_rel.base_eq,
        (hlo _ (.inl (by simp [singleWidthReg]))).trans hrel.data_rel.width_eq,
        fun i => (hlo _ (.inl (by simp [singleReg]; omega))).trans (hrel.data_rel.reg_eq i),
        hrel.data_rel.packed⟩,
      hrel.frontier_eq, (hlo _ (.inr (by simp [singleRegs]))).trans hrel.size_eq⟩,
    (Function.update_of_ne (hneS 0 10 (by decide)) _ _).trans
      ((Function.update_of_ne (hneS 0 9 (by decide)) _ _).trans (by simp)),
    (Function.update_of_ne (hneS 9 10 (by decide)) _ _).trans (by simp), by simp⟩

private theorem rSingle_set_reg {r base w₁ w₂ : ℕ} {src : RData r} {tgt : RData (rSingleRegs r)}
    (hle : w₁ ≤ w₂) (hrel : RSingleRel r base w₁ w₂ src tgt) (d : Fin r) {v : ℕ} (hv : Fits w₁ v) :
    RSingleRel r base w₁ w₂ (src.set d v) (tgt.set (Fin.castAdd 3 (singleReg r d)) v) where
  src_bounded := hrel.src_bounded.set hv
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  data_rel :=
    { tgt_bounded := (hrel.tgt_bounded.set (hv.mono hle)).1.comap _
      src_regs_lt := fun i => by by_cases hi : i = d <;> simp [hi, hv, hrel.src_bounded.regs_fits]
      base_eq := (Function.update_of_ne (by fin_index [singleReg, singleBaseReg]) _ _).trans
        hrel.data_rel.base_eq
      width_eq := (Function.update_of_ne (by fin_index [singleReg, singleWidthReg]) _ _).trans
        hrel.data_rel.width_eq
      reg_eq := fun i => by
        by_cases hi : i = d
        · subst hi
          simp
        · have hne : Fin.castAdd 3 (singleReg r i) ≠ Fin.castAdd 3 (singleReg r d) :=
            (Fin.castAdd_injective _ _).ne fun h => hi (Fin.ext (by
              have := congrArg Fin.val h; simpa [singleReg] using this))
          exact (Function.update_of_ne hne _ _).trans
            ((hrel.data_rel.reg_eq i).trans (Function.update_of_ne hi _ _).symm)
      packed := hrel.data_rel.packed }
  frontier_eq := hrel.frontier_eq
  size_eq := by
    have hne : rSingleSizeReg r ≠ Fin.castAdd 3 (singleReg r d) := by
      fin_index [rSingleSizeReg, singleRegs, singleReg]
    exact (Function.update_of_ne hne _ _).trans hrel.size_eq

private theorem rSingleResize_frame {r base w₁ w₂ S' : ℕ} {src : RData r} {mem' : ℕ → ℕ}
    {u3 : RData (rSingleRegs r)} {gz : RData 12} (hru : RSingleRel r base w₁ w₂ src u3)
    (hsb' : (RData.mk src.regs mem' S').Bounded w₁) (_hgzb : gz.Bounded w₂)
    (hgzfr : gz.frontier = base + packedWords S' w₁ w₂)
    (hpack : PackedMem base S' w₁ w₂ mem' gz.mem) :
    let z0 := gz.extend (rSingleResizeMap r) u3
    z0.regs (rSingleSizeReg r) = src.frontier ∧
      ∀ {y : RData (rSingleRegs r)}, y.Bounded w₂ → y.frontier = z0.frontier → y.mem = z0.mem →
        y.regs (rSingleSizeReg r) = S' →
        (∀ j : Fin (rSingleRegs r), j.val ≤ r + 1 → y.regs j = z0.regs j) →
        RSingleRel r base w₁ w₂ ⟨src.regs, mem', S'⟩ y := by
  intro z0
  have hnot (j : Fin (rSingleRegs r)) (hj : j.val ≤ r + 1 ∨ j.val = r + 12) :
      z0.regs j = u3.regs j :=
    RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have hv := congrArg Fin.val hk
      have hklt := k.isLt
      unfold rSingleResizeMap at hv
      split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch, singleRegs] at hv <;> omega
  refine ⟨(hnot _ (.inr (by simp [singleRegs]))).trans hru.size_eq,
    @fun y hyb hfr hmem hsz hlo => ⟨hsb', hyb, ⟨hyb.1.comap _, hsb'.regs_fits,
      (hlo _ (by simp)).trans ((hnot _ (.inl (by simp))).trans hru.data_rel.base_eq),
      (hlo _ (by simp)).trans ((hnot _ (.inl (by simp))).trans hru.data_rel.width_eq),
      fun i => (hlo _ (by simp; omega)).trans
        ((hnot _ (.inl (by simp; omega))).trans (hru.data_rel.reg_eq i)),
      by change PackedMem _ _ _ _ _ y.mem; rw [hmem]; exact hpack⟩, hfr.trans hgzfr, hsz⟩⟩

private theorem rSingleSize_ne_zero (r : ℕ) : rSingleSizeReg r ≠ rSingleResizeMap r 0 := by
  fin_index [rSingleSizeReg, rSingleResizeMap, singleRegs, singleScratch]

private theorem rSingleSize_ne_reg (r : ℕ) (dst : Fin r) :
    rSingleSizeReg r ≠ Fin.castAdd 3 (singleReg r dst) := by
  fin_index [rSingleSizeReg, singleRegs, singleReg]

private theorem rSingle_afterBump_rel {r base w₁ w₂ S' : ℕ} {src : RData r} {mem' : ℕ → ℕ}
    {u3 : RData (rSingleRegs r)} {gz : RData 12} (hw₂ : 0 < w₂)
    (hru : RSingleRel r base w₁ w₂ src u3) (hsb' : (RData.mk src.regs mem' S').Bounded w₁)
    (hgzb : gz.Bounded w₂) (hgzfr : gz.frontier = base + packedWords S' w₁ w₂)
    (hpack : PackedMem base S' w₁ w₂ mem' gz.mem) (hfit : Fits w₂ S') :
    let z0 := gz.extend (rSingleResizeMap r) u3
    z0.regs (rSingleSizeReg r) = src.frontier ∧
      RSingleRel r base w₁ w₂ ⟨src.regs, mem', S'⟩
        ((z0.set (rSingleResizeMap r 0) 1).set (rSingleSizeReg r) S') := by
  obtain ⟨hsz, hmk⟩ := rSingleResize_frame hru hsb' hgzb hgzfr hpack
  exact ⟨hsz, hmk (((hgzb.extend (rSingleResizeMap_injective r) hru.tgt_bounded).set
    (fits_one hw₂.ne')).set hfit) rfl rfl (by simp) fun j hj => by
      simp only [RData.set_regs]
      rw [Function.update_of_ne (by fin_index [rSingleSizeReg, singleRegs]),
        Function.update_of_ne (by fin_index [rSingleResizeMap, singleScratch])]⟩

/-- Execute `clearRSingleScratch r` in `12` steps, preserving `RSingleRel` and memory while zeroing
all twelve scratch lanes. -/
private theorem clearRSingleScratch_exec {r base w₁ w₂ Lp : ℕ} {src : RData r}
    {x : RData (rSingleRegs r)} (hL : x.frontier ≤ Lp) (hsrc : src.Bounded w₁)
    (hdata : SingleRel r base src.frontier w₁ w₂ src.toData (x.toData.comap (Fin.castAdd 3)))
    (hfr : x.frontier = base + packedWords src.frontier w₁ w₂)
    (hfr_fit : Fits w₂ x.frontier) (hzero : ∀ a, x.frontier ≤ a → x.mem a = 0)
    (hsz : x.regs (rSingleSizeReg r) = src.frontier)
    (hsz_fit : Fits w₂ (x.regs (rSingleSizeReg r))) :
    ∃ y : RData (rSingleRegs r), RDemonicExec w₂ Lp (clearRSingleScratch r) x 12 (· = y) ∧
      RSingleRel r base w₁ w₂ src y ∧ RSingleScratchZero r y ∧ y.mem = x.mem := by
  let ds := List.ofFn (rSingleResizeMap r)
  obtain ⟨yd, hyd, hy0, hym, hyf⟩ := exec_clearCode (w := w₂) ds x.toData
  let y : RData (rSingleRegs r) := ⟨yd.regs, yd.mem, x.frontier⟩
  have hy := RDemonicExec.of_execWithin_regOnly hL (isRegOnly_clearCode ds) hyd
  have hkeep (j : Fin (rSingleRegs r)) (hj : j.val ≤ r + 1 ∨ j.val = r + 12) :
      y.regs j = x.regs j := hyf j fun hm => by
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
    have hv := congrArg Fin.val hk
    unfold rSingleResizeMap at hv
    split_ifs at hv <;> simp only [Fin.val_castAdd, singleScratch, singleRegs] at hv <;> omega
  have hyb : y.Bounded w₂ := ⟨⟨fun j => by
    change Fits w₂ (yd.regs j)
    by_cases hj : j.val < singleRegs r
    · by_cases hm : j ∈ ds
      · exact (hy0 j hm).symm ▸ fits_zero w₂
      · rw [hyf j hm]
        exact hdata.tgt_bounded.1 ⟨j.val, hj⟩
    · by_cases h12 : j = rSingleSizeReg r
      · subst h12
        exact show Fits w₂ (y.regs (rSingleSizeReg r)) from
          (hkeep (rSingleSizeReg r) (.inr (by simp [singleRegs]))).symm ▸ hsz_fit
      · have hmem : j ∈ ds := List.mem_ofFn.mpr <| by
          have := j.isLt
          dsimp [rSingleRegs, rSingleSizeReg, singleRegs] at this hj h12
          by_cases h13 : j.val = r + 13
          · exact ⟨10, Fin.ext (by simp [rSingleResizeMap, singleRegs, h13])⟩
          · exact ⟨11, Fin.ext (by
              have hne12 : j.val ≠ r + 12 := fun h => h12 (Fin.ext h)
              simp [rSingleResizeMap, singleRegs]; omega)⟩
        exact (hy0 j hmem).symm ▸ fits_zero w₂,
    fun a => (congrFun hym a).symm ▸ hdata.tgt_bounded.2 a⟩,
    hfr_fit, fun a ha => (congrFun hym a).trans (hzero a ha)⟩
  exact ⟨y, by simpa [clearRSingleScratch, ds] using hy,
    ⟨hsrc, hyb,
      ⟨hyb.1.comap _, hdata.src_regs_lt,
        (hkeep _ (.inl (by simp [singleBaseReg]))).trans hdata.base_eq,
        (hkeep _ (.inl (by simp [singleWidthReg]))).trans hdata.width_eq,
        fun i => (hkeep _ (.inl (by simp [singleReg]; omega))).trans (hdata.reg_eq i),
        show PackedMem base src.frontier w₁ w₂ src.mem yd.mem from hym ▸ hdata.packed⟩,
      hfr, (hkeep _ (.inr (by simp [singleRegs]))).trans hsz⟩,
    fun k => hy0 _ (List.mem_ofFn.mpr ⟨k, rfl⟩), hym⟩

private theorem rSingle_seq_cont {r base w₁ w₂ Lp T : ℕ} {c : RCode .exact (rSingleRegs r)}
    {t : RData (rSingleRegs r)} {Q R : RData r → Prop}
    (ih : ∀ x₁, Q x₁ → ∀ u, RSingleRel r base w₁ w₂ x₁ u → RDemonicExec w₂ Lp c u T fun y =>
      ∃ x₂, R x₂ ∧ RSingleRel r base w₁ w₂ x₂ y ∧
        (RSingleScratchZero r u → RSingleScratchZero r y) ∧ ∀ a < base, y.mem a = u.mem a) :
    ∀ u, (∃ x₁, Q x₁ ∧ RSingleRel r base w₁ w₂ x₁ u ∧
        (RSingleScratchZero r t → RSingleScratchZero r u) ∧ ∀ a < base, u.mem a = t.mem a) →
      RDemonicExec w₂ Lp c u T fun y =>
        ∃ x₂, R x₂ ∧ RSingleRel r base w₁ w₂ x₂ y ∧
          (RSingleScratchZero r t → RSingleScratchZero r y) ∧ ∀ a < base, y.mem a = t.mem a :=
  fun _ ⟨x₁, hq, hru, hsu, hm₁⟩ => (ih x₁ hq _ hru).mono le_rfl fun _ ⟨x₂, hp, hry, hsy, hm₂⟩ =>
    ⟨x₂, hp, hry, fun ht => hsy (hsu ht), fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩

private theorem rSingle_grow_rel {r base w₁ w₂ : ℕ} {x : RData r} {nv : ℕ}
    {u3 : RData (rSingleRegs r)} {gz : RData 12} (dst : Fin r) (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂)
    (hru : RSingleRel r base w₁ w₂ x u3)
    (hsb0 : (RData.mk x.regs (Function.update x.mem x.frontier nv) (x.frontier + 1)).Bounded w₁)
    (hgzb : gz.Bounded w₂) (hgzfr : gz.frontier = base + packedWords (x.frontier + 1) w₁ w₂)
    (hpack : PackedMem base (x.frontier + 1) w₁ w₂ (Function.update x.mem x.frontier nv) gz.mem)
    (hfitS : Fits w₁ (x.frontier + 1)) :
    let z0 := gz.extend (rSingleResizeMap r) u3
    z0.regs (rSingleSizeReg r) = x.frontier ∧
      RSingleRel r base w₁ w₂
        ⟨Function.update x.regs dst x.frontier, Function.update x.mem x.frontier nv, x.frontier + 1⟩
        (((z0.set (Fin.castAdd 3 (singleReg r dst)) x.frontier).set (rSingleResizeMap r 0) 1).set
          (rSingleSizeReg r) (x.frontier + 1)) := by
  obtain ⟨hsz, hpre⟩ := rSingle_afterBump_rel hw₂ hru hsb0 hgzb hgzfr hpack (hfitS.mono hle)
  have h3 : rSingleResizeMap r 0 ≠ Fin.castAdd 3 (singleReg r dst) := by
    fin_index [rSingleResizeMap, singleReg, singleScratch]
  have hsw : (((gz.extend (rSingleResizeMap r) u3).set (Fin.castAdd 3 (singleReg r dst))
      x.frontier).set (rSingleResizeMap r 0) 1).set (rSingleSizeReg r) (x.frontier + 1) =
      (((gz.extend (rSingleResizeMap r) u3).set (rSingleResizeMap r 0) 1).set (rSingleSizeReg r)
        (x.frontier + 1)).set (Fin.castAdd 3 (singleReg r dst)) x.frontier := by
    refine RData.ext ?_ rfl rfl
    simp only [RData.set_regs]
    rw [Function.update_comm h3.symm, Function.update_comm (rSingleSize_ne_reg r dst).symm]
  exact ⟨hsz, hsw ▸ rSingle_set_reg hle hpre dst (by fits)⟩

private theorem rSingle_clear_step {r base w₁ w₂ Lp : ℕ} {x' : RData r}
    {tgt u : RData (rSingleRegs r)} {Q : RData r → Prop} (hL : u.frontier ≤ Lp)
    (hp : Q x') (hru : RSingleRel r base w₁ w₂ x' u)
    (hmu : ∀ a < base, u.mem a = tgt.mem a) :
    RDemonicExec w₂ Lp (clearRSingleScratch r) u 12 fun y =>
      ∃ src', Q src' ∧ RSingleRel r base w₁ w₂ src' y ∧
        (RSingleScratchZero r tgt → RSingleScratchZero r y) ∧
        ∀ a < base, y.mem a = tgt.mem a :=
  let ⟨_, hyc, hry, hsy, hym⟩ := clearRSingleScratch_exec hL hru.src_bounded hru.data_rel
    hru.frontier_eq hru.tgt_bounded.frontier_fits (fun _ => hru.tgt_bounded.zero_above)
    hru.size_eq (hru.tgt_bounded.regs_fits _)
  hyc.mono le_rfl fun _ hz =>
    hz ▸ ⟨x', hp, hry, fun _ => hsy, fun a ha => (congrFun hym a).trans (hmu a ha)⟩

/-- Demonic frontier-bounded simulation of `compileRCodeSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂`,
keeping live target frontier at `base + packedWords src'.frontier w₁ w₂` and peak frontier at
`base + packedWords S_peak w₁ w₂`. -/
theorem compileRCodeSingleWithRand_exec {isExact : Bool} {r base S_peak w₁ w₂ T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rSingleRegs r)}
    {P : RData r → Prop}
    (hrel : RSingleRel r base w₁ w₂ src tgt) (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeSingleWithRand isExact compileRand c) tgt (rSingleStepFactor * T)
      fun y => ∃ src', P src' ∧ RSingleRel r base w₁ w₂ src' y ∧
        (RSingleScratchZero r tgt → RSingleScratchZero r y) ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  dsimp only [rSingleStepFactor]
  let Lp := base + packedWords S_peak w₁ w₂
  have hleLp S (hS : S ≤ S_peak) : base + packedWords S w₁ w₂ ≤ Lp :=
    Nat.add_le_add_left (packedWords_mono hS le_rfl) base
  induction h generalizing tgt with
  | skip hL hp => exact .skip (hrel.frontier_eq ▸ hleLp _ hL) ⟨_, hp, hrel, id, fun _ _ => rfl⟩
  | @op o x x' Q hL he hp =>
    obtain ⟨hb, hop, hfr⟩ := evalResizable_eq_some he
    have hfp := hleLp _ hL
    obtain ⟨yd, hyd, hryd, hmem⟩ :=
      compileOpSingle_execBounded hw₂ hle (le_trans hfp hfitEnd.le) hrel.data_rel hb hop
    have hrx := (RDemonicExec.of_execBounded (x := tgt.comap (Fin.castAdd 3))
      (hrel.frontier_eq ▸ hfp) (le_of_eq hrel.frontier_eq.symm) hyd).rename_eq
      (Fin.castAdd_injective _ _)
    have hrm : RSingleRel r base w₁ w₂ x'
        (RData.extend (Fin.castAdd 3) ⟨yd.regs, yd.mem, tgt.frontier⟩ tgt) :=
      ⟨hrel.src_bounded.evalResizable he,
        rdata_bounded_extend_data (Fin.castAdd_injective _ _) hryd.tgt_bounded hrel.tgt_bounded
          fun a ha => let ⟨_, _, hex⟩ := hyd
            (hex.mem_eq_of_ge (hrel.frontier_eq ▸ ha)).trans (hrel.tgt_bounded.zero_above ha),
        by
          rw [hfr, RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _)]
          exact hryd,
        hrel.frontier_eq.trans (by rw [hfr]),
        (RData.extend_regs_of_forall_ne _ _ _ fun j hj => by fin_index).trans
          (hrel.size_eq.trans hfr.symm)⟩
    exact (hrx.seq_eq (rSingle_clear_step (hrel.frontier_eq ▸ hfp) hp hrm hmem)).mono
      (by decide) fun _ => id
  | @grow dst x Q hL hfitS hp =>
    have hfp := hleLp _ hL
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ :=
      rSingleSetupResize_exec (L_peak := Lp) hrel (hrel.frontier_eq ▸ hleLp _ (by omega))
    have hgr := ((growWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 hu10 hru.frontier_eq
      hru.data_rel.packed (hfitS.mono hle) (hfitEnd.of_le hfp)).mono_peak hfp).rename
      (rSingleResizeMap_injective r)
    have hd := packedWords_succ_le (S := x.frontier) (w₁ := w₁) (w₂ := w₂) (C := 1) (by omega)
    refine (hsu.seq_eq (hgr.seq (T₂ := 15) fun _ hgz => ?_)).mono (by omega) fun _ => id
    rcases hgz with ⟨gz, ⟨hgzb, hgzfr, _, _, _, ⟨nv, hnv, hpack⟩, hgzm⟩, rfl⟩
    obtain ⟨hdem, hsb0⟩ := demonicGrow_bounded hrel.src_bounded hfitS hnv
    obtain ⟨hsz, hpost⟩ := rSingle_grow_rel dst hw₂ hle hru hsb0 hgzb hgzfr hpack hfitS
    exact (rdemonic_copy_eq (d := Fin.castAdd 3 (singleReg r dst)) (hgzfr ▸ hfp) hsz).seq_eq
      ((rdemonic_bumpSize_exec true hw₂ _ _ (rSingleSize_ne_zero r) (hgzfr ▸ hfp)
        ((Function.update_of_ne (rSingleSize_ne_reg r dst) _ _).trans hsz) rfl nofun
        (hfitS.mono hle)).seq_eq
        (rSingle_clear_step (hpost.frontier_eq ▸ hfp) (hp _ hdem) hpost hgzm))
  | @shrink x Q hL hpos hp =>
    have hfp := hleLp _ hL
    obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (show x.frontier ≠ 0 by omega)
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ :=
      rSingleSetupResize_exec (L_peak := Lp) hrel (hrel.frontier_eq ▸ hfp)
    have hsh := ((shrinkWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 (hu10.trans hS)
      (hru.frontier_eq.trans (by rw [hS])) (hS ▸ hru.data_rel.packed)).mono_peak (hS ▸ hfp)).rename
      (rSingleResizeMap_injective r)
    have hd := packedWords_succ_le (S := S) (w₁ := w₁) (w₂ := w₂) (C := 1) (by omega)
    refine (hsu.seq_eq (hsh.seq (T₂ := 14) fun _ hgz => ?_)).mono (by omega) fun _ => id
    rcases hgz with ⟨gz, ⟨hgzb, hgzfr, _, _, _, hpack, hgzm⟩, rfl⟩
    have hfit' : Fits w₂ (x.frontier - 1) :=
      (hrel.src_bounded.frontier_fits.of_le (by omega)).mono hle
    have hpack' : PackedMem base S w₁ w₂ (clear x.mem S 1) gz.mem :=
      packedMem_congr_src hpack fun a ha => by simp only [clear]; split_ifs <;> first | omega | rfl
    obtain ⟨hsz, hpost⟩ := rSingle_afterBump_rel (S' := x.frontier - 1) hw₂ hru
      (hrel.src_bounded.shrink hpos) hgzb (by rw [hS]; exact hgzfr) (by rw [hS]; exact hpack') hfit'
    exact (rdemonic_bumpSize_exec false hw₂ _ _ (rSingleSize_ne_zero r)
      (hgzfr ▸ hleLp S (by omega)) hsz rfl (fun _ => hpos) hfit').seq_eq
      (rSingle_clear_step (hpost.frontier_eq ▸ hleLp (x.frontier - 1) (by omega)) hp hpost hgzm)
  | seq _ _ ih₁ ih₂ =>
    exact ((ih₁ hrel).seq
      (rSingle_seq_cont (t := tgt) fun x₁ hq u => ih₂ x₁ hq)).mono
      (by rw [Nat.mul_add]) fun _ => id
  | branch_pos hc _ ih =>
    exact (RDemonicExec.branch_pos ((rSingleCond_holds hrel _).mpr hc)
      (ih hrel)).mono (by omega) fun _ => id
  | branch_neg hc _ ih =>
    exact (RDemonicExec.branch_neg (mt (rSingleCond_holds hrel _).mp hc)
      (ih hrel)).mono (by omega) fun _ => id
  | loop_exit hL hc hp =>
    exact (RDemonicExec.loop_exit (hrel.frontier_eq ▸ hleLp _ hL)
      (mt (rSingleCond_holds hrel _).mp hc) ⟨_, hp, hrel, id, fun _ _ => rfl⟩).mono (by decide)
      fun _ => id
  | loop_iter hc _ _ ihb ihl =>
    exact (RDemonicExec.loop_iter ((rSingleCond_holds hrel _).mpr hc) (ihb hrel)
      (rSingle_seq_cont (t := tgt) fun x₁ hq u => ihl x₁ hq)).mono (by omega) fun _ => id
  | loopUntil_exit hL hc hp =>
    exact (RDemonicExec.loopUntil_exit (hrel.frontier_eq ▸ hleLp _ hL)
      ((rSingleCond_holds hrel _).mpr hc) ⟨_, hp, hrel, id, fun _ _ => rfl⟩).mono (by decide)
      fun _ => id
  | loopUntil_iter hc _ _ ihb ihl =>
    exact (RDemonicExec.loopUntil_iter (mt (rSingleCond_holds hrel _).mp hc) (ihb hrel)
      (rSingle_seq_cont (t := tgt) fun x₁ hq u => ihl x₁ hq)).mono (by omega) fun _ => id
  | mono _ hT hPQ ih =>
    exact (ih hrel).mono (Nat.mul_le_mul_left _ hT) fun _ ⟨x', hq, hr, hs, hm⟩ =>
      ⟨x', hPQ x' hq, hr, hs, hm⟩

/-- Register count of the resizable multi-limb compiler (`multiRegs r d` plus the logical frontier
slot `S`). -/
abbrev rMultiRegs (r d : ℕ) : ℕ := multiRegs r d + 1

/-- Logical word-frontier register `S` in `rMultiRegs r d`. -/
abbrev rMultiSizeReg (r d : ℕ) : Fin (rMultiRegs r d) := Fin.last (multiRegs r d)

/-- Simulation invariant for the resizable multi-limb compiler (`2 ≤ w₂`, `w₁ ≤ C * w₂`), tracking
exact live target frontier `base + packedWords src.frontier w₁ w₂`. -/
structure RMultiRel (r d base w₁ w₂ : ℕ) (src : RData r) (tgt : RData (rMultiRegs r d)) : Prop where
  /-- Source resizable state is well-bounded at width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target resizable state is well-bounded at width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Multi-limb data invariant on the active prefix `[0, src.frontier)`. -/
  data_rel : MultiRel r d base src.frontier w₁ w₂ src.toData (tgt.toData.comap (Fin.castAdd 1))
  /-- Target hardware frontier equals `base + packedWords src.frontier w₁ w₂`. -/
  frontier_eq : tgt.frontier = base + packedWords src.frontier w₁ w₂
  /-- Dedicated size register stores `src.frontier`. -/
  size_eq : tgt.regs (rMultiSizeReg r d) = src.frontier

private def rMultiResizeMap (r d : ℕ) : Fin 12 → Fin (rMultiRegs r d) :=
  Fin.castAdd 1 ∘ scratchEmbed r d 12 (by omega)

private theorem rMultiResizeMap_injective (r d : ℕ) : Function.Injective (rMultiResizeMap r d) :=
  (Fin.castAdd_injective _ _).comp (scratchEmbed_injective r d 12 (by omega))

private def rMultiSetupResize (r d : ℕ) : RCode .exact (rMultiRegs r d) :=
  .seq (.op (.copy (rMultiResizeMap r d 0) (Fin.castAdd 1 (multiBaseReg r d)))) <|
  .seq (.op (.copy (rMultiResizeMap r d 9) (Fin.castAdd 1 (multiWidthReg r d)))) <|
  .op (.copy (rMultiResizeMap r d 10) (rMultiSizeReg r d))

private def rMultiGrowCode (r d : ℕ) (dst : Fin r) : RCode .exact (rMultiRegs r d) :=
  .seq (rMultiSetupResize r d) <|
  .seq (growWordCode.rename (rMultiResizeMap r d)) <|
  .seq (.op (.copy (rMultiResizeMap r d 4) (rMultiSizeReg r d))) <|
  .seq ((RCode.ofCode (splitWordCode d)).rename
    (Fin.castAdd 1 ∘ scratchEmbed r d (d + 5) (by omega))) <|
  .seq ((RCode.ofCode (copyFromScratch r d 5 (by omega) dst)).rename (Fin.castAdd 1)) <|
  .seq (.op (.const (rMultiResizeMap r d 0) 1)) <|
  .op (.exactBin .add (rMultiSizeReg r d) (rMultiSizeReg r d) (rMultiResizeMap r d 0))

/-- Per-step dilation factor of the resizable multi-limb compiler, including trailing scratch and
flag clearing (`7 * (3 * C) + 16` instructions). -/
@[expose] def rMultiStepFactor (C maxBits : ℕ) : ℕ :=
  multiStepFactor C maxBits + (7 * (3 * C) + 16)

/-- Loop-header flag comparison `multiCondReg = multiOneReg` in `rMultiRegs r d`. -/
abbrev rMultiFlag (r d : ℕ) : Cond (rMultiRegs r d) :=
  .eq (Fin.castAdd 1 (multiCondReg r d)) (Fin.castAdd 1 (multiOneReg r d))

/-- All `7 * d + 14` working scratch registers of `rMultiRegs r d` are zero (leaving `multiCondReg`
and `multiOneReg` unconstrained). -/
@[expose] def RMultiWorkZero (r d : ℕ) (tgt : RData (rMultiRegs r d)) : Prop :=
  ∀ k : Fin (multiScratchCount d), tgt.regs (Fin.castAdd 1 (multiScratch r d k)) = 0

/-- Both condition-flag registers and all working scratch registers of `rMultiRegs r d` are zero. -/
@[expose] def RMultiScratchZero (r d : ℕ) (tgt : RData (rMultiRegs r d)) : Prop :=
  tgt.regs (Fin.castAdd 1 (multiCondReg r d)) = 0 ∧
    tgt.regs (Fin.castAdd 1 (multiOneReg r d)) = 0 ∧ RMultiWorkZero r d tgt

/-- Zero `multiCondReg` and `multiOneReg` in `rMultiRegs r d` (`2` instructions). -/
def clearRMultiFlags (r d : ℕ) : RCode .exact (rMultiRegs r d) :=
  RCode.ofCode (clearCode [Fin.castAdd 1 (multiCondReg r d), Fin.castAdd 1 (multiOneReg r d)])

private def clearRMultiScratch (r d : ℕ) : RCode .exact (rMultiRegs r d) :=
  RCode.ofCode (clearCode (List.ofFn (Fin.castAdd 1 ∘ scratchEmbed r d (7 * d + 14) le_rfl)))

/-- Zero both flag registers and all working scratch registers in `rMultiRegs r d`. -/
def clearRMultiAll (r d : ℕ) : RCode .exact (rMultiRegs r d) :=
  .seq (clearRMultiFlags r d) (clearRMultiScratch r d)

/-- Evaluate condition `t` into canonical `0`/`1` flag `multiCondReg` (with `multiOneReg = 1`)
and wipe all working scratch registers (`13 * d + 22` steps). -/
def rMultiCondClean (r d : ℕ) (t : Cond r) : RCode .exact (rMultiRegs r d) :=
  .seq ((RCode.ofCode (compileCondMulti r d t)).rename (Fin.castAdd 1)) <|
  .seq (.branch (rMultiFlag r d) .skip (.op (.const (Fin.castAdd 1 (multiCondReg r d)) 0))) <|
  clearRMultiScratch r d

/-- Canonical multi-limb resizable state encoding `src` with explicit flag values `(cVal, oVal)`,
zeroed working scratch registers, and prefix memory `bgMem` strictly below `base`. -/
@[expose] def rMultiEncodeWith (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (cVal oVal : ℕ)
    (src : RData r) : RData (rMultiRegs r d) where
  regs j :=
    if j.val = r * d + 2 then cVal
    else if j.val = r * d + 3 then oVal
    else if j.val = multiRegs r d then src.frontier
    else multiEncodeRegs r d base w₁ w₂ src.regs j.val
  mem := packedRMem base w₁ w₂ bgMem src
  frontier := base + packedWords src.frontier w₁ w₂

/-- `rMultiEncodeWith` stores `src.frontier` in `rMultiSizeReg r d`. -/
@[simp] theorem rMultiEncodeWith_size (r d base w₁ w₂ cVal oVal : ℕ) (bgMem : ℕ → ℕ)
    (src : RData r) :
    (rMultiEncodeWith r d base w₁ w₂ bgMem cVal oVal src).regs (rMultiSizeReg r d) =
      src.frontier := by
  dsimp only [rMultiEncodeWith, rMultiSizeReg, multiRegs, multiScratchCount, Fin.val_last]
  split_ifs <;> first | rfl | omega

/-- Canonical multi-limb resizable state with all scratch and flag registers zeroed. -/
abbrev rMultiEncode (r d base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RData (rMultiRegs r d) :=
  rMultiEncodeWith r d base w₁ w₂ bgMem 0 0 src

/-- Compile a structured resizable program onto the multi-limb layout (`3 * C` digits per source
register), clearing temporary scratch and flag registers and delegating `RCode.rand` to
`compileRand`. -/
def compileRCodeMultiWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) :
    RCode (wordBasis isExact) r → RCode .exact (rMultiRegs r (3 * C))
  | .skip => .skip
  | .op o =>
    .seq ((RCode.ofCode (compileOpMulti isExact C o)).rename (Fin.castAdd 1))
      (clearRMultiAll r (3 * C))
  | .grow dst => .seq (rMultiGrowCode r (3 * C) dst) (clearRMultiAll r (3 * C))
  | .shrink =>
    .seq (.seq (rMultiSetupResize r (3 * C)) <|
      .seq (shrinkWordCode.rename (rMultiResizeMap r (3 * C))) <|
      .seq (.op (.const (rMultiResizeMap r (3 * C) 0) 1))
        (.op (.exactBin .sub (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))
          (rMultiResizeMap r (3 * C) 0))))
      (clearRMultiAll r (3 * C))
  | .rand dst s => compileRand dst s
  | .seq c₁ c₂ =>
    .seq (compileRCodeMultiWithRand isExact C compileRand c₁)
      (compileRCodeMultiWithRand isExact C compileRand c₂)
  | .branch t p q =>
    .seq (rMultiCondClean r (3 * C) t) <|
      .branch (rMultiFlag r (3 * C))
        (.seq (clearRMultiFlags r (3 * C)) (compileRCodeMultiWithRand isExact C compileRand p))
        (.seq (clearRMultiFlags r (3 * C)) (compileRCodeMultiWithRand isExact C compileRand q))
  | .loop t body =>
    .seq (rMultiCondClean r (3 * C) t) <|
      .seq (.loop (rMultiFlag r (3 * C))
        (.seq (clearRMultiFlags r (3 * C))
          (.seq (compileRCodeMultiWithRand isExact C compileRand body)
            (rMultiCondClean r (3 * C) t))))
        (clearRMultiFlags r (3 * C))
  | .loopUntil t body =>
    .seq (rMultiCondClean r (3 * C) t) <|
      .seq (.loopUntil (rMultiFlag r (3 * C))
        (.seq (clearRMultiFlags r (3 * C))
          (.seq (compileRCodeMultiWithRand isExact C compileRand body)
            (rMultiCondClean r (3 * C) t))))
        (clearRMultiFlags r (3 * C))

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.rand`. -/
@[simp] theorem compileRCodeMultiWithRand_rand (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (d s : Fin r) :
    compileRCodeMultiWithRand isExact C f (.rand d s) = f d s := by
  conv_lhs => unfold compileRCodeMultiWithRand

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.seq`. -/
@[simp] theorem compileRCodeMultiWithRand_seq (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (c₁ c₂ : RCode (wordBasis isExact) r) :
    compileRCodeMultiWithRand isExact C f (.seq c₁ c₂) =
      .seq (compileRCodeMultiWithRand isExact C f c₁)
        (compileRCodeMultiWithRand isExact C f c₂) := by
  conv_lhs => unfold compileRCodeMultiWithRand

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.branch`. -/
@[simp] theorem compileRCodeMultiWithRand_branch (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (t : Cond r)
    (p q : RCode (wordBasis isExact) r) :
    compileRCodeMultiWithRand isExact C f (.branch t p q) =
      .seq (rMultiCondClean r (3 * C) t)
        (.branch (rMultiFlag r (3 * C))
          (.seq (clearRMultiFlags r (3 * C)) (compileRCodeMultiWithRand isExact C f p))
          (.seq (clearRMultiFlags r (3 * C)) (compileRCodeMultiWithRand isExact C f q))) := by
  conv_lhs => unfold compileRCodeMultiWithRand

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.loop`. -/
@[simp] theorem compileRCodeMultiWithRand_loop (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (t : Cond r)
    (body : RCode (wordBasis isExact) r) :
    compileRCodeMultiWithRand isExact C f (.loop t body) =
      .seq (rMultiCondClean r (3 * C) t)
        (.seq (.loop (rMultiFlag r (3 * C))
          (.seq (clearRMultiFlags r (3 * C))
            (.seq (compileRCodeMultiWithRand isExact C f body)
              (rMultiCondClean r (3 * C) t))))
          (clearRMultiFlags r (3 * C))) := by
  conv_lhs => unfold compileRCodeMultiWithRand

/-- `@[simp]` equation for `compileRCodeMultiWithRand` on `.loopUntil`. -/
@[simp] theorem compileRCodeMultiWithRand_loopUntil (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (t : Cond r)
    (body : RCode (wordBasis isExact) r) :
    compileRCodeMultiWithRand isExact C f (.loopUntil t body) =
      .seq (rMultiCondClean r (3 * C) t)
        (.seq (.loopUntil (rMultiFlag r (3 * C))
          (.seq (clearRMultiFlags r (3 * C))
            (.seq (compileRCodeMultiWithRand isExact C f body)
              (rMultiCondClean r (3 * C) t))))
          (clearRMultiFlags r (3 * C))) := by
  conv_lhs => unfold compileRCodeMultiWithRand

private theorem rMultiRel_of_limbs {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)}
    (hyb : y.Bounded w₂) (hsrc : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hbase : y.regs (multiBaseReg r d) = base) (hwidth : y.regs (multiWidthReg r d) = w₁)
    (hlo : ∀ k : Fin (multiRegs r d), k.val < r * d → y.regs k = x.regs k)
    (hbd : ∀ i : Fin r, Bounded (radix w₂) x (multiLimbList r d i))
    (hval : ∀ i : Fin r, value (radix w₂) x (multiLimbList r d i) = src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem y.mem) :
    MultiRel r d base S w₁ w₂ src y where
  tgt_bounded := hyb
  src_regs_lt := hsrc
  base_eq := hbase
  width_eq := hwidth
  limbs_bounded i a ha := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    rw [hlo _ (multiLimb_lt r d i k)]
    exact hbd i _ ha
  reg_eq i := (value_congr fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hlo _ (multiLimb_lt r d i k)).trans (hval i)
  packed := hpack

private theorem rMultiRel_frame {r d base w₁ w₂ : ℕ} {src : RData r}
    {x y : RData (rMultiRegs r d)} (hrel : RMultiRel r d base w₁ w₂ src x) (hyb : y.Bounded w₂)
    (hlo : ∀ k : Fin (multiRegs r d), k.val < r * d + 2 →
      y.regs (Fin.castAdd 1 k) = x.regs (Fin.castAdd 1 k))
    (hsz : y.regs (rMultiSizeReg r d) = x.regs (rMultiSizeReg r d))
    (hfr : y.frontier = x.frontier) (hmem : y.mem = x.mem) :
    RMultiRel r d base w₁ w₂ src y where
  src_bounded := hrel.src_bounded
  tgt_bounded := hyb
  data_rel := rMultiRel_of_limbs (x := x.toData.comap (Fin.castAdd 1)) (hyb.1.comap _)
    hrel.data_rel.src_regs_lt ((hlo _ (by simp)).trans hrel.data_rel.base_eq)
    ((hlo _ (by simp)).trans hrel.data_rel.width_eq)
    (fun k hk => hlo k (by omega)) hrel.data_rel.limbs_bounded hrel.data_rel.reg_eq
    (by change PackedMem _ _ _ _ _ y.mem; rw [hmem]; exact hrel.data_rel.packed)
  frontier_eq := hfr.trans hrel.frontier_eq
  size_eq := hsz.trans hrel.size_eq

private theorem rMultiSetupResize_exec {r d base w₁ w₂ L_peak : ℕ} {src : RData r}
    {tgt : RData (rMultiRegs r d)} (hrel : RMultiRel r d base w₁ w₂ src tgt)
    (hL : tgt.frontier ≤ L_peak) :
    let u1 := tgt.set (rMultiResizeMap r d 0) base
    let u2 := u1.set (rMultiResizeMap r d 9) w₁
    let u3 := u2.set (rMultiResizeMap r d 10) src.frontier
    RDemonicExec w₂ L_peak (rMultiSetupResize r d) tgt 3 (· = u3) ∧
      RMultiRel r d base w₁ w₂ src u3 ∧
      u3.regs (rMultiResizeMap r d 0) = base ∧ u3.regs (rMultiResizeMap r d 9) = w₁ ∧
      u3.regs (rMultiResizeMap r d 10) = src.frontier := by
  let u1 := tgt.set (rMultiResizeMap r d 0) base
  let u2 := u1.set (rMultiResizeMap r d 9) w₁
  let u3 := u2.set (rMultiResizeMap r d 10) src.frontier
  have h1 := rdemonic_copy_eq (B := .exact) (w := w₂) (d :=
    rMultiResizeMap r d 0) hL hrel.data_rel.base_eq
  have h2 := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 9) (x := u1) hL
    ((Function.update_of_ne (fun h => by
      have : r * d + 1 = r * d + 4 := congrArg Fin.val h; omega) _ _).trans hrel.data_rel.width_eq)
  have h3 := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 10) (x := u2) hL
    ((Function.update_of_ne (fun h => by
      have : multiRegs r d = r * d + 4 + 9 := congrArg Fin.val h
      wram_omega) _ _).trans
      ((Function.update_of_ne (fun h => by
        have : multiRegs r d = r * d + 4 := congrArg Fin.val h
        wram_omega) _ _).trans hrel.size_eq))
  have hb3 : u3.Bounded w₂ :=
    ((hrel.tgt_bounded.set (hrel.data_rel.base_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.data_rel.width_eq ▸ hrel.tgt_bounded.regs_fits _)).set
      (hrel.size_eq ▸ hrel.tgt_bounded.regs_fits _)
  have hne : ∀ (j : Fin (rMultiRegs r d)), j.val < r * d + 2 ∨ j.val = multiRegs r d →
      u3.regs j = tgt.regs j := fun j hj => by
    have ha : j ≠ rMultiResizeMap r d 10 := fun h => by
      have hv : j.val = r * d + 4 + 10 := congrArg Fin.val h
      wram_omega
    have hb : j ≠ rMultiResizeMap r d 9 := fun h => by
      have hv : j.val = r * d + 4 + 9 := congrArg Fin.val h
      wram_omega
    have hc : j ≠ rMultiResizeMap r d 0 := fun h => by
      have hv : j.val = r * d + 4 := congrArg Fin.val h
      wram_omega
    dsimp only [u3, u2, u1, RData.set_regs]
    update_simp
  have hni : ∀ a b : Fin 12, a ≠ b → rMultiResizeMap r d a ≠ rMultiResizeMap r d b :=
    fun _ _ h he => h (rMultiResizeMap_injective r d he)
  exact ⟨h1.seq_eq (h2.seq_eq h3),
    rMultiRel_frame hrel hb3 (fun k hk => hne _ (.inl hk)) (hne _ (.inr rfl)) rfl rfl,
    (Function.update_of_ne (hni 0 10 (by decide)) _ _).trans
      ((Function.update_of_ne (hni 0 9 (by decide)) _ _).trans (by simp)),
    (Function.update_of_ne (hni 9 10 (by decide)) _ _).trans (by simp), by simp⟩

private theorem rMultiStep_ge (C maxBits : ℕ) :
    let d := 3 * C
    4 * C + 3 * d + 69 ≤ multiStepFactor C maxBits := by
  dsimp only [multiStepFactor, divModSteps]; rw [Nat.add_mul, Nat.mul_add]; omega

private theorem rMulti_lift_execBounded {r d base w₁ w₂ L Lp S' T : ℕ}
    {code : Code .exact (multiRegs r d)}
    {src' : Data r} {u : RData (rMultiRegs r d)} {v : Data (multiRegs r d)}
    (hub : u.Bounded w₂) (hufr : u.frontier ≤ Lp) (hLu : L ≤ u.frontier)
    (hex : ExecBounded w₂ L code (u.toData.comap (Fin.castAdd 1)) v T)
    (hrv : MultiRel r d base S' w₁ w₂ src' v) :
    let y := RData.extend (Fin.castAdd 1) ⟨v.regs, v.mem, u.frontier⟩ u
    RDemonicExec w₂ Lp ((RCode.ofCode code).rename (Fin.castAdd 1)) u T (· = y) ∧
      y.Bounded w₂ ∧ MultiRel r d base S' w₁ w₂ src' (y.toData.comap (Fin.castAdd 1)) ∧
      y.regs (rMultiSizeReg r d) = u.regs (rMultiSizeReg r d) := by
  refine ⟨(RDemonicExec.of_execBounded (x := u.comap (Fin.castAdd 1)) hufr hLu hex).rename_eq
    (Fin.castAdd_injective _ _),
    rdata_bounded_extend_data (Fin.castAdd_injective _ _) hrv.tgt_bounded hub
      fun a ha => let ⟨_, _, hx⟩ := hex
        (hx.mem_eq_of_ge (le_trans hLu ha)).trans (hub.zero_above ha),
    ?_, RData.extend_regs_of_forall_ne _ _ _ fun k hk => by fin_index⟩
  rw [RData.toData_extend, Data.comap_extend (Fin.castAdd_injective _ _)]
  exact hrv

private theorem toData_comap_extend_comp {a b c : ℕ} {f : Fin a → Fin b} {g : Fin b → Fin c}
    (hf : f.Injective) (hg : g.Injective) (s : Data a) (x : RData c) (fr : ℕ) :
    (RData.extend (g ∘ f) ⟨s.regs, s.mem, fr⟩ x).toData.comap g =
      s.extend f (x.toData.comap g) := by
  refine Data.ext (funext fun k => ?_) rfl
  by_cases hk : ∃ l, f l = k
  · obtain ⟨l, rfl⟩ := hk
    exact ((hg.comp hf).extend_apply s.regs x.regs l).trans (hf.extend_apply s.regs _ l).symm
  · exact (RData.extend_regs_of_forall_ne _ _ _ fun l hl => hk ⟨l, hg hl⟩).trans
      (Function.extend_apply' s.regs (x.toData.comap g).regs k hk).symm

private theorem rMultiSize_ne_zero (r d : ℕ) :
    rMultiSizeReg r d ≠ rMultiResizeMap r d 0 := by
  fin_index [rMultiSizeReg, rMultiResizeMap, Function.comp_apply, scratchEmbed, multiRegs,
    multiScratchCount]

private theorem rMultiResize_rel {r d base w₁ w₂ S' : ℕ} {src : RData r} {mem' : ℕ → ℕ}
    {u3 : RData (rMultiRegs r d)} {gz : RData 12} (hru : RMultiRel r d base w₁ w₂ src u3)
    (hsb' : (RData.mk src.regs mem' S').Bounded w₁) (hgzb : gz.Bounded w₂)
    (_hgzfr : gz.frontier = base + packedWords S' w₁ w₂)
    (hpack : PackedMem base S' w₁ w₂ mem' gz.mem) :
    let z0 := gz.extend (rMultiResizeMap r d) u3
    z0.Bounded w₂ ∧ z0.regs (rMultiSizeReg r d) = src.frontier ∧
      MultiRel r d base S' w₁ w₂ ⟨src.regs, mem'⟩ (z0.toData.comap (Fin.castAdd 1)) := by
  intro z0
  have hz0b := hgzb.extend (rMultiResizeMap_injective r d) hru.tgt_bounded
  have hne (j : Fin (rMultiRegs r d)) (hj : j.val < r * d + 2 ∨ j.val = multiRegs r d) :
      z0.regs j = u3.regs j :=
    RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have hv := congrArg Fin.val hk
      dsimp only [rMultiResizeMap, Function.comp_apply, Fin.val_castAdd, scratchEmbed] at hv
      wram_omega
  refine ⟨hz0b, (hne _ (.inr rfl)).trans hru.size_eq,
    rMultiRel_of_limbs (x := u3.toData.comap (Fin.castAdd 1)) (hz0b.1.comap _) hsb'.regs_fits
      ((hne _ (.inl (by simp))).trans hru.data_rel.base_eq)
      ((hne _ (.inl (by simp))).trans hru.data_rel.width_eq)
      (fun k hk => hne (Fin.castAdd 1 k) (.inl (by simp; omega))) hru.data_rel.limbs_bounded
        hru.data_rel.reg_eq hpack⟩

private theorem rMulti_afterBump_rel {r d base w₁ w₂ : ℕ} {src : RData r}
    {z : RData (rMultiRegs r d)} (hwb : z.Bounded w₂) (hsb : src.Bounded w₁)
    (hdata : MultiRel r d base src.frontier w₁ w₂ src.toData (z.toData.comap (Fin.castAdd 1)))
    (hfr : z.frontier = base + packedWords src.frontier w₁ w₂) (hw₂ : 2 ≤ w₂)
    (hfit : Fits w₂ src.frontier) :
    RMultiRel r d base w₁ w₂ src
      ((z.set (rMultiResizeMap r d 0) 1).set (rMultiSizeReg r d) src.frontier) := by
  have hyb : ((z.set (rMultiResizeMap r d 0) 1).set (rMultiSizeReg r d) src.frontier).Bounded w₂ :=
    (hwb.set (fits_one (by omega))).set hfit
  have hlo (k : Fin (multiRegs r d)) (hk : k.val < r * d + 2) :
      ((z.set (rMultiResizeMap r d 0) 1).set (rMultiSizeReg r d) src.frontier).regs
        (Fin.castAdd 1 k) = z.regs (Fin.castAdd 1 k) := by
    simp only [RData.set_regs]
    rw [Function.update_of_ne (by fin_index [rMultiSizeReg]),
      Function.update_of_ne (by fin_index [rMultiResizeMap, Function.comp_apply, scratchEmbed])]
  exact ⟨hsb, hyb, rMultiRel_of_limbs (x := z.toData.comap (Fin.castAdd 1)) (hyb.1.comap _)
    hsb.regs_fits ((hlo _ (by simp)).trans hdata.base_eq) ((hlo _ (by simp)).trans hdata.width_eq)
    (fun k hk => hlo k (by omega)) hdata.limbs_bounded hdata.reg_eq hdata.packed, hfr, by simp⟩

private theorem rMultiGrowCode_exec {r C base S_peak w₁ w₂ : ℕ} (dst : Fin r)
    {x : RData r} {tgt : RData (rMultiRegs r (3 * C))} {Q : RData r → Prop}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂)) (hL : x.frontier + 1 ≤ S_peak)
    (hfitS : Fits w₁ (x.frontier + 1)) (hrel : RMultiRel r (3 * C) base w₁ w₂ x tgt)
    (hp : ∀ m, DemonicGrow w₁ x.frontier 1 x.mem m →
      Q ⟨Function.update x.regs dst x.frontier, m, x.frontier + 1⟩) (maxBits : ℕ) :
    let d := 3 * C
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (rMultiGrowCode r d dst)
      tgt (multiStepFactor C maxBits)
      fun y => ∃ x', Q x' ∧ RMultiRel r d base w₁ w₂ x' y ∧
        ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let Lp := base + packedWords S_peak w₁ w₂
  have hfitS_w₂ := fits_frontier_w₂ (by omega) hfitEnd hL hfitS
  have hfp : base + packedWords (x.frontier + 1) w₁ w₂ ≤ Lp :=
    Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rMultiSetupResize_exec (L_peak := Lp) hrel
    (hrel.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (by omega) le_rfl) base)
  have hgr := ((growWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 hu10 hru.frontier_eq
    hru.data_rel.packed hfitS_w₂ (hfitEnd.of_le hfp)).mono_peak hfp).rename
    (rMultiResizeMap_injective r d)
  have hdelta := packedWords_succ_le (S := x.frontier) hC
  have hstep := rMultiStep_ge C maxBits
  refine (hsu.seq_eq (hgr.seq (T₂ := 3 * d + 10) fun _ hgz => ?_)).mono
    (by dsimp only [d] at hstep ⊢; omega) fun _ => id
  rcases hgz with ⟨gz, ⟨hgzb, hgzfr, _, _, _, ⟨nv, hnv, hpack⟩, hgzm⟩, rfl⟩
  obtain ⟨hdem, hsb0⟩ := demonicGrow_bounded hrel.src_bounded hfitS hnv
  let src0 : RData r := ⟨x.regs, Function.update x.mem x.frontier nv, x.frontier + 1⟩
  obtain ⟨hz0b, hsz, hz0rel⟩ := rMultiResize_rel hru hsb0 hgzb hgzfr hpack
  set z0 := gz.extend (rMultiResizeMap r d) _
  have hz0fr : z0.frontier ≤ Lp := hgzfr ▸ hfp
  have hcp := rdemonic_copy_eq (B := .exact) (w := w₂) (d := rMultiResizeMap r d 4) hz0fr hsz
  let z1 := z0.set (rMultiResizeMap r d 4) x.frontier
  have hz1b : z1.Bounded w₂ := hz0b.set (by fits)
  let hmS : d + 5 ≤ 7 * d + 14 := by omega
  let embS := scratchEmbed r d (d + 5) hmS
  let fS := Fin.castAdd 1 ∘ embS
  have hfS : Function.Injective fS :=
    (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
  obtain ⟨sp, hsp, hspb, hspval, hspm, _⟩ := splitWordCode_exec hw₂ d (z1.toData.comap fS)
    (by simpa [fS, embS, rMultiResizeMap, z1] using hfitS_w₂.of_le (Nat.le_succ _))
  have hrsp := (RDemonicExec.of_execWithin_regOnly (L_peak := Lp) (x := z1.comap fS) hz0fr
    (splitWordCode_isRegOnlyCode d) hsp).rename_eq hfS
  let z2 := RData.extend fS ⟨sp.regs, sp.mem, z1.frontier⟩ z1
  have hz2b := rdata_bounded_extend_data hfS (hsp.bounded (hz1b.1.comap fS)) hz1b
    fun a ha => (congrFun hspm a).trans (hz1b.zero_above ha)
  have hlo (k : Fin (multiRegs r d)) (hk : k.val < r * d + 2) :
      z2.regs (Fin.castAdd 1 k) = z0.regs (Fin.castAdd 1 k) :=
    (RData.extend_regs_of_forall_ne _ _ _ fun l hl => by
      fin_index [fS, embS, Function.comp_apply]).trans
      (Function.update_of_ne
        (by fin_index [rMultiResizeMap, Function.comp_apply, scratchEmbed]) _ _)
  have hz2rel := rMultiRel_of_limbs (x := z0.toData.comap (Fin.castAdd 1)) (hz2b.1.comap _)
    hsb0.regs_fits ((hlo _ (by simp)).trans hz0rel.base_eq)
    ((hlo _ (by simp)).trans hz0rel.width_eq) (fun k hk => hlo k (by omega))
    hz0rel.limbs_bounded hz0rel.reg_eq
    (by change PackedMem _ _ _ _ _ sp.mem; rw [hspm]; exact hpack)
  have hext := (toData_comap_extend_comp (scratchEmbed_injective _ _ _ _)
    (Fin.castAdd_injective _ _) sp z1 z1.frontier) ▸
    extend_slice_map hmS (show 5 + d ≤ d + 5 by omega) sp (z1.toData.comap (Fin.castAdd 1))
  have hmod : x.frontier % radix w₂ ^ d = x.frontier := Nat.mod_eq_of_lt
    (lt_of_lt_of_le (hfitS.of_le (Nat.le_succ _))
      (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)))
  obtain ⟨cb, hcb, hrcb_rel, hcbm⟩ := copyFromScratch_exec (L := 0) (by omega) hz2rel dst
    (hfitS.of_le (Nat.le_succ _)) (bounded_of_map_eq hext hspb) (by
      rw [show value (radix w₂) (z2.toData.comap (Fin.castAdd 1))
          (List.ofFn (scratchSlice r d 5 d (by omega))) =
          value (radix w₂) sp (splitWordOut d) from congrArg (Nat.ofDigits (radix w₂)) hext]
      simpa [fS, embS, rMultiResizeMap, z1, hmod] using hspval)
  obtain ⟨hrcb, hz3b, hz3rel, hz3sz⟩ :=
    rMulti_lift_execBounded hz2b hz0fr (Nat.zero_le _) hcb hrcb_rel
  have hz2sz : z2.regs (rMultiSizeReg r d) = x.frontier :=
    (RData.extend_regs_of_forall_ne _ _ _ fun l hl => by
      fin_index [fS, embS, Function.comp_apply, rMultiSizeReg, scratchEmbed, multiRegs,
        multiScratchCount]).trans ((Function.update_of_ne (by
      fin_index [rMultiSizeReg, rMultiResizeMap, Function.comp_apply, scratchEmbed, multiRegs,
        multiScratchCount]) _ _).trans hsz)
  let z3 := RData.extend (Fin.castAdd 1) ⟨cb.regs, cb.mem, z2.frontier⟩ z2
  have hbm := rdemonic_bumpSize_exec true (by omega) _ _ (rMultiSize_ne_zero r d) (z := z3) hz0fr
    (hz3sz.trans hz2sz) rfl nofun hfitS_w₂
  exact (hcp.seq_eq (hrsp.seq_eq (hrcb.seq_eq (hbm.mono le_rfl (Q := fun y =>
    ∃ x', Q x' ∧ RMultiRel r d base w₁ w₂ x' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr)
    fun _ hy' => hy' ▸ ⟨_, hp _ hdem,
      rMulti_afterBump_rel hz3b (hsb0.set (hfitS.of_le (Nat.le_succ _))) hz3rel
        hgzfr hw₂ hfitS_w₂,
      fun a ha => (congrFun (hcbm.trans hspm) a).trans (hgzm a ha)⟩)))).mono
    (by omega) fun _ => id

private theorem rMulti_clear_list {r d base w₁ w₂ Lp : ℕ} (ds : List (Fin (rMultiRegs r d)))
    (hhi : ∀ q ∈ ds, r * d + 2 ≤ q.val ∧ q ≠ rMultiSizeReg r d)
    {src : RData r} {x : RData (rMultiRegs r d)} (hL : x.frontier ≤ Lp)
    (hrel : RMultiRel r d base w₁ w₂ src x) :
    ∃ y : RData (rMultiRegs r d), RDemonicExec w₂ Lp (RCode.ofCode (clearCode ds)) x ds.length
        (· = y) ∧ RMultiRel r d base w₁ w₂ src y ∧ y.mem = x.mem ∧
      (∀ q ∈ ds, y.regs q = 0) ∧ ∀ q ∉ ds, y.regs q = x.regs q := by
  obtain ⟨y, hy, hyb, hyfr, hym, hy0, hyf⟩ := rdemonic_clearCode ds hrel.tgt_bounded hL
  refine ⟨y, hy, ⟨hrel.src_bounded, hyb, multiRel_frame_ge hrel.data_rel (hyb.1.comap _)
      (fun j hj => hyf (Fin.castAdd 1 j) fun hm => by have := (hhi _ hm).1; simp at this; omega)
      hym, hyfr.trans hrel.frontier_eq,
      (hyf _ fun hm => (hhi _ hm).2 rfl).trans hrel.size_eq⟩, hym, hy0, hyf⟩

/-- Zero `multiCondReg` and `multiOneReg` in `2` steps, preserving `RMultiRel`, memory, and
`RMultiWorkZero`. -/
theorem clearRMultiFlags_exec {r d base w₁ w₂ Lp : ℕ} {src : RData r}
    {x : RData (rMultiRegs r d)} (hL : x.frontier ≤ Lp) (hrel : RMultiRel r d base w₁ w₂ src x) :
    ∃ y : RData (rMultiRegs r d), RDemonicExec w₂ Lp (clearRMultiFlags r d) x 2 (· = y) ∧
      RMultiRel r d base w₁ w₂ src y ∧ y.mem = x.mem ∧
      y.regs (Fin.castAdd 1 (multiCondReg r d)) = 0 ∧
      y.regs (Fin.castAdd 1 (multiOneReg r d)) = 0 ∧
      (RMultiWorkZero r d x → RMultiScratchZero r d y) := by
  let ds : List (Fin (rMultiRegs r d)) :=
    [Fin.castAdd 1 (multiCondReg r d), Fin.castAdd 1 (multiOneReg r d)]
  obtain ⟨y, hy, hry, hym, hy0, hyf⟩ := rMulti_clear_list ds (fun q hq => by
    simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      exact ⟨by dsimp [multiCondReg, multiOneReg]; omega,
        by fin_index [multiRegs, multiScratchCount]⟩)
    hL hrel
  have hc0 : y.regs (Fin.castAdd 1 (multiCondReg r d)) = 0 := hy0 _ (by simp [ds])
  have ho0 : y.regs (Fin.castAdd 1 (multiOneReg r d)) = 0 := hy0 _ (by simp [ds])
  refine ⟨y, hy, hry, hym, hc0, ho0,
    fun hw => ⟨hc0, ho0, fun k => (hyf _ fun hm => ?_).trans (hw k)⟩⟩
  simp only [ds, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h <;> have := congrArg Fin.val h <;>
    simp [multiScratch, multiCondReg, multiOneReg] at this <;> omega

private theorem clearRMultiScratch_exec {r d base w₁ w₂ Lp : ℕ} {src : RData r}
    {x : RData (rMultiRegs r d)} (hL : x.frontier ≤ Lp) (hrel : RMultiRel r d base w₁ w₂ src x) :
    ∃ y : RData (rMultiRegs r d), RDemonicExec w₂ Lp (clearRMultiScratch r d) x (7 * d + 14)
        (· = y) ∧ RMultiRel r d base w₁ w₂ src y ∧ y.mem = x.mem ∧ RMultiWorkZero r d y ∧
      y.regs (Fin.castAdd 1 (multiCondReg r d)) = x.regs (Fin.castAdd 1 (multiCondReg r d)) ∧
      y.regs (Fin.castAdd 1 (multiOneReg r d)) = x.regs (Fin.castAdd 1 (multiOneReg r d)) := by
  let ds := List.ofFn (Fin.castAdd 1 ∘ scratchEmbed r d (7 * d + 14) le_rfl)
  obtain ⟨y, hy, hry, hym, hy0, hyf⟩ := rMulti_clear_list ds (fun q hq => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨by dsimp [scratchEmbed, multiScratch]; omega,
      fun h => by
        have hv := congrArg Fin.val h
        dsimp [scratchEmbed, multiScratch, rMultiSizeReg, multiRegs, multiScratchCount] at hv
        omega⟩) hL hrel
  have hkeep (q : Fin (rMultiRegs r d)) (hq : q.val < r * d + 4) : y.regs q = x.regs q :=
    hyf q fun hm => by
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp hm
      have := congrArg Fin.val hk; simp [scratchEmbed] at this; omega
  exact ⟨y, by simpa [clearRMultiScratch, ds] using hy, hry, hym,
    fun k => hy0 _ (List.mem_ofFn.mpr ⟨⟨k.val, k.isLt⟩, rfl⟩),
    hkeep _ (by simp [multiCondReg]), hkeep _ (by simp [multiOneReg])⟩

/-- Zero both flag registers and all working scratch registers of `rMultiRegs r d` in `7 * d + 16`
steps, preserving `RMultiRel` and memory. -/
theorem clearRMultiAll_exec {r d base w₁ w₂ Lp : ℕ} {src : RData r}
    {x : RData (rMultiRegs r d)} (hL : x.frontier ≤ Lp) (hrel : RMultiRel r d base w₁ w₂ src x) :
    ∃ y : RData (rMultiRegs r d), RDemonicExec w₂ Lp (clearRMultiAll r d) x (7 * d + 16) (· = y) ∧
      RMultiRel r d base w₁ w₂ src y ∧ RMultiScratchZero r d y ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hru, hum, huc, huo, _⟩ := clearRMultiFlags_exec hL hrel
  obtain ⟨y, hy, hry, hym, hyw, hyc, hyo⟩ :=
    clearRMultiScratch_exec (hru.frontier_eq.trans hrel.frontier_eq.symm ▸ hL) hru
  exact ⟨y, (hu.seq_eq hy).mono (by omega) fun _ h => h, hry,
    ⟨hyc.trans huc, hyo.trans huo, hyw⟩, hym.trans hum⟩

/-- Evaluate condition `t` into canonical `0`/`1` `multiCondReg` (with `multiOneReg = 1`) and zero
all working scratch registers in `13 * d + 22` steps. -/
theorem rMultiCondClean_exec {r d base w₁ w₂ Lp : ℕ} (hw₂ : 1 ≤ w₂) (t : Cond r)
    {x : RData r} {u : RData (rMultiRegs r d)} (hfp : u.frontier ≤ Lp)
    (hru : RMultiRel r d base w₁ w₂ x u) :
    let cVal := if t.Holds x.toData then 1 else 0
    RDemonicExec w₂ Lp (rMultiCondClean r d t) u (13 * d + 22)
      fun v => RMultiRel r d base w₁ w₂ x v ∧ v.mem = u.mem ∧
        v.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
        v.regs (Fin.castAdd 1 (multiCondReg r d)) = cVal ∧ RMultiWorkZero r d v := by
  obtain ⟨v, hv, hrv, hvm, hv1, _, hviff⟩ :=
    compileCondMulti_execBounded (L := 0) hw₂ t hru.data_rel
  obtain ⟨hlift, hvb, hvd, hvsz⟩ :=
    rMulti_lift_execBounded hru.tgt_bounded hfp (Nat.zero_le _) hv hrv
  set v' := RData.extend (Fin.castAdd 1) ⟨v.regs, v.mem, u.frontier⟩ u
  have hrv' : RMultiRel r d base w₁ w₂ x v' :=
    ⟨hru.src_bounded, hvb, hvd, hru.frontier_eq, hvsz.trans hru.size_eq⟩
  have h1' : v'.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 :=
    (RData.extend_regs_apply (Fin.castAdd_injective _ _) _ _ _).trans hv1
  have hiff' : v'.regs (Fin.castAdd 1 (multiCondReg r d)) = 1 ↔ t.Holds x.toData := by
    rwa [RData.extend_regs_apply (Fin.castAdd_injective _ _)]
  have hnorm : ∃ w : RData (rMultiRegs r d), RDemonicExec w₂ Lp
      (.branch (B := .exact) (rMultiFlag r d) .skip
        (.op (.const (Fin.castAdd 1 (multiCondReg r d)) 0))) v' 3
      (· = w) ∧ RMultiRel r d base w₁ w₂ x w ∧ w.mem = v'.mem ∧
      w.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
      w.regs (Fin.castAdd 1 (multiCondReg r d)) = if t.Holds x.toData then 1 else 0 := by
    by_cases hc : t.Holds x.toData
    · refine ⟨v', (RDemonicExec.branch_pos
        (show (rMultiFlag r d).Holds v'.toData by
          change v'.regs _ = v'.regs _; rw [h1', hiff'.mpr hc])
        (.skip hfp rfl)).mono (by decide : 0 + 1 ≤ 3) fun _ h => h.symm,
        hrv', rfl, h1', by rw [ite_eq_left hc]; exact hiff'.mpr hc⟩
    · let w := v'.set (Fin.castAdd 1 (multiCondReg r d)) 0
      refine ⟨w, RDemonicExec.branch_neg
        (show ¬(rMultiFlag r d).Holds v'.toData by
          change v'.regs _ ≠ v'.regs _; rw [h1']; exact mt hiff'.mp hc)
        (RDemonicExec.op hfp (by simp [evalResizable, RData.put, fits_zero, w]) rfl),
        ⟨hru.src_bounded, hvb.set (fits_zero w₂),
          multiRel_frame_ge hvd ((hvb.set (fits_zero w₂)).1.comap _)
          (fun j hj => Function.update_of_ne (by fin_index [multiCondReg]) _ _) rfl,
          hru.frontier_eq,
          (Function.update_of_ne (by fin_index [multiRegs, multiScratchCount]) _ _).trans
            hrv'.size_eq⟩,
        rfl, (Function.update_of_ne (by fin_index [multiOneReg, multiCondReg]) _ _).trans h1',
        by simp [w, hc]⟩
  obtain ⟨w, hw, hrw, hwm, hw1, hwc⟩ := hnorm
  obtain ⟨z, hz, hrz, hzm, hzw, hzc, hzo⟩ :=
    clearRMultiScratch_exec (hrw.frontier_eq.trans hru.frontier_eq.symm ▸ hfp) hrw
  exact (hlift.seq_eq (hw.seq_eq hz)).mono (by omega) fun _ he =>
    he ▸ ⟨hrz, hzm.trans (hwm.trans hvm), hzo.trans hw1, hzc.trans hwc, hzw⟩

/-- Any `RMultiRel` state with zeroed working scratch and fixed flags equals `rMultiEncodeWith`. -/
theorem rMultiRel_eq_encodeWith {r d base w₁ w₂ cVal oVal : ℕ} {bgMem : ℕ → ℕ} {src : RData r}
    {y : RData (rMultiRegs r d)} (hw₂ : 0 < w₂) (hrel : RMultiRel r d base w₁ w₂ src y)
    (hwork : RMultiWorkZero r d y) (hc : y.regs (Fin.castAdd 1 (multiCondReg r d)) = cVal)
    (ho : y.regs (Fin.castAdd 1 (multiOneReg r d)) = oVal)
    (hpre : ∀ a < base, y.mem a = bgMem a) :
    y = rMultiEncodeWith r d base w₁ w₂ bgMem cVal oVal src := by
  refine RData.ext (funext fun j => ?_)
    (packedRMem_eq hw₂
      (fun _ => hrel.tgt_bounded.zero_above) hrel.frontier_eq hrel.data_rel.packed hpre)
    hrel.frontier_eq
  dsimp only [rMultiEncodeWith, multiEncodeRegs]
  split_ifs with h4 h5 h6 h1 h2 h3
  · exact (congrArg y.regs (Fin.ext (by simpa [multiCondReg] using h4))).trans hc
  · exact (congrArg y.regs (Fin.ext (by simpa [multiOneReg] using h5))).trans ho
  · exact (congrArg y.regs (Fin.ext (by simpa [rMultiSizeReg] using h6))).trans hrel.size_eq
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    let i : Fin r := ⟨j.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ h1)⟩
    let k : Fin d := ⟨j.val % d, Nat.mod_lt _ hd_pos⟩
    have hj : Fin.castAdd 1 (multiLimb r d i k) = j :=
      Fin.ext (by dsimp [multiLimb, i, k]; stride_omega)
    refine (congrArg y.regs hj.symm).trans ?_
    change y.regs (Fin.castAdd 1 (multiLimb r d i k)) =
      (src.toData.regs i / radix w₂ ^ k.val) % radix w₂
    rw [← hrel.data_rel.reg_eq i]
    simpa only [value, multiLimbList, List.map_ofFn, Function.comp_def, Data.comap_regs,
      RData.toData_regs] using (Nat.ofDigits_ofFn_div_mod (B := radix w₂)
      (fun m => y.regs (Fin.castAdd 1 (multiLimb r d i m)))
      (fun m => hrel.data_rel.limbs_bounded i _ (List.mem_ofFn.mpr ⟨m, rfl⟩)) k).symm
  · exact (congrArg y.regs (Fin.ext (by simpa [multiBaseReg] using h2))).trans hrel.data_rel.base_eq
  · exact (congrArg y.regs (Fin.ext (by simpa [multiWidthReg] using h3))).trans
      hrel.data_rel.width_eq
  · have hj := j.isLt
    dsimp only [rMultiRegs, multiRegs, multiScratchCount] at h6 hj
    exact (congrArg y.regs (Fin.ext (by dsimp [multiScratch]; omega))).trans
      (hwork ⟨j.val - (r * d + 4), by dsimp [multiScratchCount]; omega⟩)

private abbrev rMultiSyncedPred {r : ℕ} (d base w₁ w₂ : ℕ) (t : Cond r) (x : RData r)
    (v : RData (rMultiRegs r d)) : Prop :=
  RMultiRel r d base w₁ w₂ x v ∧ v.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
    v.regs (Fin.castAdd 1 (multiCondReg r d)) = (if t.Holds x.toData then 1 else 0) ∧
    RMultiWorkZero r d v

private abbrev rMultiLoopBody {isExact : Bool} (C : ℕ) {r : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (t : Cond r)
    (body : RCode (wordBasis isExact) r) : RCode .exact (rMultiRegs r (3 * C)) :=
  .seq (clearRMultiFlags r (3 * C))
    (.seq (compileRCodeMultiWithRand isExact C compileRand body) (rMultiCondClean r (3 * C) t))

private abbrev rMultiLoopSpec {isExact : Bool} (C r base S_peak w₁ w₂ maxBits : ℕ)
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))) (isU : Bool) (t : Cond r)
    (body : RCode (wordBasis isExact) r) (x : RData r) (steps : ℕ) (Q : RData r → Prop) : Prop :=
  let d := 3 * C
  ∀ tgt, rMultiSyncedPred d base w₁ w₂ t x tgt →
    ∃ m, m + (13 * d + 24) ≤ rMultiStepFactor C maxBits * steps ∧
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (rMkLoop isU (rMultiFlag r d) (rMultiLoopBody C compileRand t body)) tgt m
        fun y => ∃ src', Q src' ∧ rMultiSyncedPred d base w₁ w₂ t src' y ∧
          ∀ a < base, y.mem a = tgt.mem a

private theorem rMulti_loop_wrap {isExact : Bool} {C r base S_peak w₁ w₂ maxBits steps : ℕ}
    {compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))} (hw₂ : 2 ≤ w₂)
    (isU : Bool) (t : Cond r) (body : RCode (wordBasis isExact) r) {x : RData r}
    {Q : RData r → Prop} (hposS : 0 < steps) (hL : x.frontier ≤ S_peak)
    (hinner : rMultiLoopSpec C r base S_peak w₁ w₂ maxBits compileRand isU t body x steps Q) :
    (∀ tgt, RMultiRel r (3 * C) base w₁ w₂ x tgt →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (compileRCodeMultiWithRand isExact C compileRand (rMkLoop isU t body)) tgt
        (rMultiStepFactor C maxBits * steps) fun y =>
          ∃ src', Q src' ∧ RMultiRel r (3 * C) base w₁ w₂ src' y ∧
            (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) y) ∧
            ∀ a < base, y.mem a = tgt.mem a) ∧
    (∀ isU' t' body', rMkLoop isU t body = rMkLoop isU' t' body' →
      rMultiLoopSpec C r base S_peak w₁ w₂ maxBits compileRand isU' t' body' x steps Q) := by
  refine ⟨fun tgt hr => ?_, fun isU' t' body' heq => by
    cases isU <;> cases isU' <;> cases heq <;> exact hinner⟩
  let d := 3 * C
  let K := rMultiStepFactor C maxBits
  have hKc : 13 * d + 26 ≤ K := by dsimp only [K, rMultiStepFactor, d]; wram_omega
  have hKs := Nat.mul_le_mul_left K hposS
  have hcode : compileRCodeMultiWithRand isExact C compileRand (rMkLoop isU t body) =
      .seq (rMultiCondClean r d t) (.seq (rMkLoop isU (rMultiFlag r d)
        (rMultiLoopBody C compileRand t body)) (clearRMultiFlags r d)) := by
    cases isU <;> rfl
  rw [hcode]
  have hfp : tgt.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  refine ((rMultiCondClean_exec (by omega) t hfp hr).seq fun u ⟨hru, hmu, hu1, huc, huw⟩ => ?_).mono
    (show 13 * d + 22 + (K * steps - (13 * d + 24) + 2) ≤ K * steps by omega) fun _ h => h
  obtain ⟨m, hm, he⟩ := hinner u ⟨hru, hu1, huc, huw⟩
  refine (he.mono (show m ≤ K * steps - (13 * d + 24) by dsimp only [K, d] at hm ⊢; omega)
    fun _ h => h).post_frontier_le.seq
    fun v ⟨⟨x', hq, ⟨hrv, _, _, hvw⟩, hvm⟩, hvfr⟩ => ?_
  obtain ⟨y, hy, hry, hym, _, _, hys⟩ := clearRMultiFlags_exec hvfr hrv
  exact hy.mono le_rfl fun _ hz => hz ▸ ⟨x', hq, hry, fun _ => hys hvw,
    fun a ha => (congrFun hym a).trans ((hvm a ha).trans (congrFun hmu a))⟩

private theorem rMulti_loop_iter {isExact : Bool} {C r base S_peak w₁ w₂ maxBits T₁ T₂ : ℕ}
    {compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C))} (hw₂ : 2 ≤ w₂)
    (isU : Bool) (t : Cond r) (body : RCode (wordBasis isExact) r) {x : RData r}
    {Q R : RData r → Prop} (hL : x.frontier ≤ S_peak) (hposT : ∀ x₁, Q x₁ → 0 < T₂)
    (hfl : ∀ x₁, Q x₁ → x₁.frontier ≤ S_peak)
    (ihb : ∀ tgt, RMultiRel r (3 * C) base w₁ w₂ x tgt →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (compileRCodeMultiWithRand isExact C compileRand body) tgt
        (rMultiStepFactor C maxBits * T₁) fun u =>
          ∃ x₁, Q x₁ ∧ RMultiRel r (3 * C) base w₁ w₂ x₁ u ∧
            (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) u) ∧
            ∀ a < base, u.mem a = tgt.mem a)
    (ihl : ∀ x₁, Q x₁ →
      rMultiLoopSpec C r base S_peak w₁ w₂ maxBits compileRand isU t body x₁ T₂ R)
    (hmk : ∀ {tgt Mid m₂}, rMultiSyncedPred (3 * C) base w₁ w₂ t x tgt →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (rMultiLoopBody C compileRand t body) tgt
        (rMultiStepFactor C maxBits * T₁ + (13 * (3 * C) + 24)) Mid →
      (∀ v, Mid v → RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (rMkLoop isU (rMultiFlag r (3 * C)) (rMultiLoopBody C compileRand t body)) v m₂
        fun y => ∃ src', R src' ∧ rMultiSyncedPred (3 * C) base w₁ w₂ t src' y ∧
          ∀ a < base, y.mem a = tgt.mem a) →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (rMkLoop isU (rMultiFlag r (3 * C)) (rMultiLoopBody C compileRand t body)) tgt
        (rMultiStepFactor C maxBits * T₁ + (13 * (3 * C) + 24) + 2 + m₂)
        fun y => ∃ src', R src' ∧ rMultiSyncedPred (3 * C) base w₁ w₂ t src' y ∧
          ∀ a < base, y.mem a = tgt.mem a) :
    (∀ tgt, RMultiRel r (3 * C) base w₁ w₂ x tgt →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (compileRCodeMultiWithRand isExact C compileRand (rMkLoop isU t body)) tgt
        (rMultiStepFactor C maxBits * (T₁ + 2 + T₂)) fun y =>
          ∃ src', R src' ∧ RMultiRel r (3 * C) base w₁ w₂ src' y ∧
            (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) y) ∧
            ∀ a < base, y.mem a = tgt.mem a) ∧
    (∀ isU' t' body', rMkLoop isU t body = rMkLoop isU' t' body' →
      rMultiLoopSpec C r base S_peak w₁ w₂ maxBits compileRand isU' t' body' x (T₁ + 2 + T₂) R) :=
  rMulti_loop_wrap hw₂ isU t body (steps := T₁ + 2 + T₂) (by omega) hL fun tgt hsy => by
    let d := 3 * C
    let K := rMultiStepFactor C maxBits
    have hKc : 13 * d + 26 ≤ K := by dsimp only [K, rMultiStepFactor, d]; wram_omega
    have hfp : tgt.frontier ≤ base + packedWords S_peak w₁ w₂ :=
      hsy.1.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl) base
    obtain ⟨t0, ht0, hrt0, ht0m, _, _, ht0s⟩ := clearRMultiFlags_exec hfp hsy.1
    let Mid v := ∃ x₁, Q x₁ ∧ rMultiSyncedPred d base w₁ w₂ t x₁ v ∧ ∀ a < base, v.mem a = tgt.mem a
    have hstep : RDemonicExec w₂ _ (rMultiLoopBody C compileRand t body) tgt
        (K * T₁ + (13 * d + 24)) Mid :=
      (ht0.seq_eq ((ihb t0 hrt0).seq fun u ⟨x₁, hq, hru, _, hmu⟩ =>
        (rMultiCondClean_exec (by omega) t
          (hru.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono (hfl x₁ hq) le_rfl) base)
          hru).mono le_rfl
          fun v ⟨hrv, hmv, hv1, hvc, hvw⟩ =>
            ⟨x₁, hq, ⟨hrv, hv1, hvc, hvw⟩,
              fun a ha => (congrFun hmv a).trans ((hmu a ha).trans (congrFun ht0m a))⟩)).mono
        (by dsimp only [K, d]; omega) fun _ h => h
    refine ⟨K * T₁ + (13 * d + 24) + 2 + (K * T₂ - (13 * d + 24)),
      by dsimp only [K, d] at hKc ⊢; rw [Nat.mul_add, Nat.mul_add]; omega,
      hmk hsy hstep fun v ⟨x₁, hq, hsyv, hmv⟩ => ?_⟩
    have := Nat.mul_le_mul_left K (hposT x₁ hq)
    obtain ⟨_, hm₂, he₂⟩ := ihl x₁ hq v hsyv
    exact he₂.mono (by dsimp only [K, d] at hKc this ⊢; omega) fun y ⟨x₂, hp, hsyy, hmy⟩ =>
      ⟨x₂, hp, hsyy, fun a ha => (hmy a ha).trans (hmv a ha)⟩

private theorem rMulti_flag_holds {r d : ℕ} {u : RData (rMultiRegs r d)} {Q : Prop} [Decidable Q]
    (h1 : u.regs (Fin.castAdd 1 (multiOneReg r d)) = 1)
    (hc : u.regs (Fin.castAdd 1 (multiCondReg r d)) = if Q then 1 else 0) :
    (rMultiFlag r d).Holds u.toData ↔ Q := by
  change u.regs (Fin.castAdd 1 (multiCondReg r d)) = u.regs (Fin.castAdd 1 (multiOneReg r d)) ↔ Q
  rw [h1, hc]
  split_ifs with h <;> simp [h]

private theorem rMulti_branch_exec (takePos : Bool) {r C base S_peak w₁ w₂ maxBits T : ℕ}
    (hw₂ : 2 ≤ w₂) (t : Cond r) {pos neg : RCode .exact (rMultiRegs r (3 * C))} {x : RData r}
    {tgt : RData (rMultiRegs r (3 * C))} {Q : RData r → Prop} (hL : x.frontier ≤ S_peak)
    (hr : RMultiRel r (3 * C) base w₁ w₂ x tgt)
    (hc : if takePos then t.Holds x.toData else ¬t.Holds x.toData)
    (hbr : ∀ u, RMultiRel r (3 * C) base w₁ w₂ x u →
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (if takePos then pos else neg) u
        (rMultiStepFactor C maxBits * T) fun y => ∃ x', Q x' ∧
          RMultiRel r (3 * C) base w₁ w₂ x' y ∧
          (RMultiScratchZero r (3 * C) u → RMultiScratchZero r (3 * C) y) ∧
          ∀ a < base, y.mem a = u.mem a) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (.seq (rMultiCondClean r (3 * C) t)
        (.branch (rMultiFlag r (3 * C)) (.seq (clearRMultiFlags r (3 * C)) pos)
          (.seq (clearRMultiFlags r (3 * C)) neg))) tgt
      (rMultiStepFactor C maxBits * (T + if takePos then 1 else 2))
      fun y => ∃ x', Q x' ∧ RMultiRel r (3 * C) base w₁ w₂ x' y ∧
        (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) y) ∧
        ∀ a < base, y.mem a = tgt.mem a := by
  have hKc : 13 * (3 * C) + 26 ≤ rMultiStepFactor C maxBits := by
    dsimp only [rMultiStepFactor]
    wram_omega
  have hfp : tgt.frontier ≤ base + packedWords S_peak w₁ w₂ :=
    hr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hL le_rfl) base
  refine ((rMultiCondClean_exec (by omega) t hfp hr).seq
    (T₂ := 2 + rMultiStepFactor C maxBits * T + if takePos then 1 else 2)
    fun u ⟨hru, hmu, hu1, huc, huw⟩ => ?_).mono
    (by rw [Nat.mul_add]; split_ifs <;> nlinarith)
    fun _ h => h
  obtain ⟨u0, hu0, hru0, hu0m, _, _, hu0s⟩ :=
    clearRMultiFlags_exec (hru.frontier_eq.trans hr.frontier_eq.symm ▸ hfp) hru
  have harm : RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (.seq (clearRMultiFlags r (3 * C)) (if takePos then pos else neg)) u
      (2 + rMultiStepFactor C maxBits * T) fun y => ∃ x', Q x' ∧
        RMultiRel r (3 * C) base w₁ w₂ x' y ∧
        (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) y) ∧
        ∀ a < base, y.mem a = tgt.mem a :=
    (hu0.seq_eq (hbr u0 hru0)).mono le_rfl fun _ ⟨x', hp, hry, hsy', hm⟩ =>
      ⟨x', hp, hry, fun _ => hsy' (hu0s huw), fun a ha =>
        (hm a ha).trans ((congrFun hu0m a).trans (congrFun hmu a))⟩
  cases takePos
  · exact .branch_neg (mt (rMulti_flag_holds hu1 huc).mp hc) harm
  · exact .branch_pos ((rMulti_flag_holds hu1 huc).mpr hc) harm

private theorem rMulti_clear_step {r d base w₁ w₂ Lp T : ℕ} {c : RCode .exact (rMultiRegs r d)}
    {tgt : RData (rMultiRegs r d)} {Q : RData r → Prop}
    (hd : RDemonicExec w₂ Lp c tgt T fun u =>
      ∃ x', Q x' ∧ RMultiRel r d base w₁ w₂ x' u ∧ ∀ a < base, u.mem a = tgt.mem a) :
    RDemonicExec w₂ Lp (.seq c (clearRMultiAll r d)) tgt (T + (7 * d + 16)) fun y =>
      ∃ x', Q x' ∧ RMultiRel r d base w₁ w₂ x' y ∧
        (RMultiScratchZero r d tgt → RMultiScratchZero r d y) ∧
        ∀ a < base, y.mem a = tgt.mem a :=
  hd.post_frontier_le.seq fun _ ⟨⟨x', hq, hru, hmu⟩, hufr⟩ =>
    let ⟨_, hy, hry, hsy, hym⟩ := clearRMultiAll_exec hufr hru
    hy.mono le_rfl fun _ hz =>
      hz ▸ ⟨x', hq, hry, fun _ => hsy, fun a ha => (congrFun hym a).trans (hmu a ha)⟩

private theorem compileRCodeMulti_exec_aux {isExact : Bool} {C r base S_peak w₁ w₂ maxBits T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {P : RData r → Prop}
    (hbits : rMaxConstBits c ≤ maxBits)
    (h : RDemonicExec w₁ S_peak c src T P) :
    let d := 3 * C
    let K := rMultiStepFactor C maxBits
    let Lp := base + packedWords S_peak w₁ w₂
    let cc := compileRCodeMultiWithRand isExact C compileRand
    (∀ tgt, RMultiRel r d base w₁ w₂ src tgt →
      RDemonicExec w₂ Lp (cc c) tgt (K * T) fun y =>
        ∃ src', P src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
          (RMultiScratchZero r d tgt → RMultiScratchZero r d y) ∧
          ∀ a < base, y.mem a = tgt.mem a) ∧
    (∀ (isUntil : Bool) t body, c = rMkLoop isUntil t body →
      rMultiLoopSpec C r base S_peak w₁ w₂ maxBits compileRand isUntil t body src T P) := by
  let d := 3 * C
  let K := rMultiStepFactor C maxBits
  let Lp := base + packedWords S_peak w₁ w₂
  have hKc : 13 * d + 26 ≤ K := by dsimp only [K, rMultiStepFactor, d]; wram_omega
  have hleLp S (hS : S ≤ S_peak) : base + packedWords S w₁ w₂ ≤ Lp :=
    Nat.add_le_add_left (packedWords_mono hS le_rfl) base
  induction h with
  | skip hL hp =>
    exact ⟨fun tgt hr => .skip (hr.frontier_eq ▸ hleLp _ hL) ⟨_, hp, hr, id, fun _ _ => rfl⟩,
      fun b _ _ h => by cases b <;> cases h⟩
  | @op o x x' Q hL he hp =>
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨hb, hop, hfr⟩ := evalResizable_eq_some he
    obtain ⟨yd, hyd, hryd, hmem⟩ := compileOpMulti_execBounded hw₂ hC
      (le_trans (hleLp _ hL) hfitEnd.le) (by cases o <;> exact hbits) hr.data_rel hb hop
    obtain ⟨hlift, hvb, hvd, hvsz⟩ := rMulti_lift_execBounded hr.tgt_bounded
      (hr.frontier_eq ▸ hleLp _ hL) (le_of_eq hr.frontier_eq.symm) hyd (hfr ▸ hryd)
    exact (rMulti_clear_step (hlift.mono le_rfl fun _ hy => hy ▸ ⟨x', hp,
      ⟨hr.src_bounded.evalResizable he, hvb, hvd, hr.frontier_eq.trans (by rw [hfr]),
        hvsz.trans (hr.size_eq.trans hfr.symm)⟩, hmem⟩)).mono
      (by simp [rMultiStepFactor]) fun _ h => h
  | @grow dst x Q hL hfitS hp =>
    exact ⟨fun tgt hr => (rMulti_clear_step
        (rMultiGrowCode_exec dst hw₂ hC hfitEnd hL hfitS hr hp maxBits)).mono
        (by simp [rMultiStepFactor]) fun _ h => h,
      fun b _ _ h => by cases b <;> cases h⟩
  | @shrink x Q hL hpos hp =>
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (show x.frontier ≠ 0 by omega)
    have hfp := hleLp _ hL
    obtain ⟨hsu, hru, hu0, hu9, hu10⟩ := rMultiSetupResize_exec (L_peak := Lp) hr
      (hr.frontier_eq ▸ hfp)
    have hsh := ((shrinkWordCode_exec (hru.tgt_bounded.comap _) hu0 hu9 (hu10.trans hS)
      (hru.frontier_eq.trans (by rw [hS])) (hS ▸ hru.data_rel.packed)).mono_peak (hS ▸ hfp)).rename
      (rMultiResizeMap_injective r d)
    have hdelta := packedWords_succ_le (S := S) hC
    have hstep : 4 * C + 3 * d + 69 ≤ multiStepFactor C maxBits := rMultiStep_ge C maxBits
    refine (rMulti_clear_step (hsu.seq_eq (hsh.seq (T₂ := 2) fun _ hgz => ?_))).mono
      (show _ ≤ K * 1 by dsimp only [K, rMultiStepFactor, d] at hstep ⊢; omega) fun _ => id
    rcases hgz with ⟨gz, ⟨hgzb, hgzfr, _, _, _, hpack, hgzm⟩, rfl⟩
    have hpack' : PackedMem base S w₁ w₂ (clear x.mem S 1) gz.mem :=
      packedMem_congr_src hpack fun a ha => (clear_of_not_owns (by wram_omega)).symm
    obtain ⟨hz0b, hsz, hz0rel⟩ := rMultiResize_rel (S' := x.frontier - 1) hru
      (hr.src_bounded.shrink hpos) hgzb (hS ▸ hgzfr) (hS ▸ hpack')
    have hfit' : Fits w₂ (x.frontier - 1) :=
      (hr.size_eq ▸ hr.tgt_bounded.regs_fits (rMultiSizeReg r d)).of_le (by omega)
    exact (rdemonic_bumpSize_exec false (by omega) _ _ (rMultiSize_ne_zero r d)
      (hgzfr ▸ hleLp S (by omega)) hsz rfl (fun _ => hpos) hfit').mono le_rfl fun _ hy' =>
        hy' ▸ ⟨_, hp, rMulti_afterBump_rel hz0b (hr.src_bounded.shrink hpos) hz0rel
          (hS ▸ hgzfr) hw₂ hfit', hgzm⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun tgt hr => ((ih₁ hbits.1).1 tgt hr).seq (fun u ⟨x₁, hq, hru, hsu, hm₁⟩ =>
      ((ih₂ x₁ hq hbits.2).1 u hru).mono le_rfl fun _ ⟨x₂, hp, hry, hsy, hm₂⟩ =>
        ⟨x₂, hp, hry, fun ht => hsy (hsu ht), fun a ha => (hm₂ a ha).trans (hm₁ a ha)⟩)
      |>.mono (by rw [Nat.mul_add]) fun _ h => h, fun b _ _ h => by cases b <;> cases h⟩
  | branch_pos hc hbr ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun _ hr => rMulti_branch_exec true hw₂ _ hbr.frontier_le hr hc (ih hbits.1).1,
      fun b _ _ h => by cases b <;> cases h⟩
  | branch_neg hc hbr ih =>
    simp only [rMaxConstBits, Nat.max_le] at hbits
    exact ⟨fun _ hr => rMulti_branch_exec false hw₂ _ hbr.frontier_le hr hc (ih hbits.2).1,
      fun b _ _ h => by cases b <;> cases h⟩
  | @loop_exit t body x Q hL hc hp =>
    exact rMulti_loop_wrap hw₂ false t body (by omega) hL fun _ hsy =>
      ⟨2, by omega, .loop_exit (hsy.1.frontier_eq ▸ hleLp _ hL)
        (mt (rMulti_flag_holds hsy.2.1 hsy.2.2.1).mp hc) ⟨x, hp, hsy, fun _ _ => rfl⟩⟩
  | @loopUntil_exit t body x Q hL hc hp =>
    exact rMulti_loop_wrap hw₂ true t body (by omega) hL fun _ hsy =>
      ⟨1, by omega, .loopUntil_exit (hsy.1.frontier_eq ▸ hleLp _ hL)
        ((rMulti_flag_holds hsy.2.1 hsy.2.2.1).mpr hc) ⟨x, hp, hsy, fun _ _ => rfl⟩⟩
  | @loop_iter t body _ _ _ _ _ hc hb hl ihb ihl =>
    exact rMulti_loop_iter hw₂ false t body hb.frontier_le
      (fun x₁ hq => rdemonic_loopMode_pos false (hl x₁ hq)) (fun x₁ hq => (hl x₁ hq).frontier_le)
      (ihb hbits).1 (fun x₁ hq => (ihl x₁ hq hbits).2 false t body rfl)
      fun hsy => .loop_iter ((rMulti_flag_holds hsy.2.1 hsy.2.2.1).mpr hc)
  | @loopUntil_iter t body _ _ _ _ _ hc hb hl ihb ihl =>
    exact rMulti_loop_iter hw₂ true t body hb.frontier_le
      (fun x₁ hq => rdemonic_loopMode_pos true (hl x₁ hq)) (fun x₁ hq => (hl x₁ hq).frontier_le)
      (ihb hbits).1 (fun x₁ hq => (ihl x₁ hq hbits).2 true t body rfl)
      fun hsy => .loopUntil_iter (mt (rMulti_flag_holds hsy.2.1 hsy.2.2.1).mp hc)
  | mono _ hT hPQ ih =>
    have hmul : K * _ ≤ K * _ := Nat.mul_le_mul_left K hT
    exact ⟨fun tgt hr => ((ih hbits).1 tgt hr).mono hmul fun _ ⟨x', hq, hrx, hs, hm⟩ =>
        ⟨x', hPQ x' hq, hrx, hs, hm⟩,
      fun isU t body heq tgt hsy =>
        let ⟨m, hm, he⟩ := (ih hbits).2 isU t body heq tgt hsy
        ⟨m, le_trans hm hmul, he.mono le_rfl fun _ ⟨x', hq, hsy', hmem⟩ =>
          ⟨x', hPQ x' hq, hsy', hmem⟩⟩⟩

/-- Demonic frontier-bounded simulation of `compileRCodeMultiWithRand` for `2 ≤ w₂` and
`w₁ ≤ C * w₂`, preserving exact live frontier `base + packedWords src'.frontier w₁ w₂`, peak
frontier `base + packedWords S_peak w₁ w₂`, and zeroed scratch/flag registers. -/
theorem compileRCodeMultiWithRand_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rMultiRegs r (3 * C))}
    {P : RData r → Prop}
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src tgt) (h : RDemonicExec w₁ S_peak c src T P) :
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeMultiWithRand isExact C compileRand c) tgt
      (rMultiStepFactor C (rMaxConstBits c) * T)
      fun y => ∃ src', P src' ∧ RMultiRel r (3 * C) base w₁ w₂ src' y ∧
        (RMultiScratchZero r (3 * C) tgt → RMultiScratchZero r (3 * C) y) ∧
        ∀ addr < base, y.mem addr = tgt.mem addr :=
  (compileRCodeMulti_exec_aux compileRand hw₂ hC hfitEnd le_rfl h).1 tgt hrel

/-- Synced-loop demonic simulation of `compileRCodeMultiWithRand` when the loop-header condition
flag is already normalized in `multiCondReg` / `multiOneReg` with zeroed working scratch, saving the
initial `rMultiCondClean` and trailing `clearRMultiFlags` steps (`13 * (3 * C) + 24` total). -/
theorem compileRCodeMultiWithRand_exec_loop {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (compileRand : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    (isUntil : Bool) (t : Cond r) (body : RCode (wordBasis isExact) r)
    {src : RData r} {tgt : RData (rMultiRegs r (3 * C))} {P : RData r → Prop}
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src tgt)
    (h1 : tgt.regs (Fin.castAdd 1 (multiOneReg r (3 * C))) = 1)
    (hc : tgt.regs (Fin.castAdd 1 (multiCondReg r (3 * C))) = if t.Holds src.toData then 1 else 0)
    (hwork : RMultiWorkZero r (3 * C) tgt)
    (h : RDemonicExec w₁ S_peak (if isUntil then .loopUntil t body else .loop t body) src T P) :
    let d := 3 * C
    let step := RCode.seq (clearRMultiFlags r d)
      (.seq (compileRCodeMultiWithRand isExact C compileRand body) (rMultiCondClean r d t))
    ∃ m, m + (13 * d + 24) ≤ rMultiStepFactor C (rMaxConstBits body) * T ∧
      RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
        (if isUntil then .loopUntil (rMultiFlag r d) step else .loop (rMultiFlag r d) step) tgt m
        fun y => ∃ src', P src' ∧ RMultiRel r d base w₁ w₂ src' y ∧
          y.regs (Fin.castAdd 1 (multiOneReg r d)) = 1 ∧
          y.regs (Fin.castAdd 1 (multiCondReg r d)) = (if t.Holds src'.toData then 1 else 0) ∧
          RMultiWorkZero r d y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  by
    cases isUntil
    · obtain ⟨m, hm, he⟩ :=
        (compileRCodeMulti_exec_aux (c := .loop t body) (maxBits := rMaxConstBits body)
          compileRand hw₂ hC hfitEnd le_rfl h).2 false t body rfl tgt ⟨hrel, h1, hc, hwork⟩
      exact ⟨m, hm, he.mono le_rfl fun _ ⟨s', hp, ⟨hr, h1', hc', hw'⟩, hm'⟩ =>
        ⟨s', hp, hr, h1', hc', hw', hm'⟩⟩
    · obtain ⟨m, hm, he⟩ :=
        (compileRCodeMulti_exec_aux (c := .loopUntil t body) (maxBits := rMaxConstBits body)
          compileRand hw₂ hC hfitEnd le_rfl h).2 true t body rfl tgt ⟨hrel, h1, hc, hwork⟩
      exact ⟨m, hm, he.mono le_rfl fun _ ⟨s', hp, ⟨hr, h1', hc', hw'⟩, hm'⟩ =>
        ⟨s', hp, hr, h1', hc', hw', hm'⟩⟩

/-- Runtime-dispatched bidirectional resizable compiler accepting custom `RCode.rand` handlers.
Register layout appends one frontier register `S` and two single-path resize scratch lanes after
`bidirRegs r C`. -/
abbrev rBidirRegs (r C : ℕ) : ℕ := bidirRegs r C + 3

/-- Injective map embedding `rMultiRegs r (3 * C)` into `rBidirRegs r C`, sharing the logical
frontier slot at index `bidirRegs r C`. -/
abbrev rBidirMultiMap (r C : ℕ) (k : Fin (rMultiRegs r (3 * C))) : Fin (rBidirRegs r C) :=
  if hk : k.val < multiRegs r (3 * C) then ⟨k.val, by dsimp [rBidirRegs, bidirRegs]; omega⟩
  else ⟨bidirRegs r C, by dsimp [rBidirRegs]; omega⟩

/-- Injective map embedding `rSingleRegs r` into `rBidirRegs r C`, reusing `bidirSingleMap r C`
and placing the frontier slot and two resize scratch lanes at the top three indices. -/
abbrev rBidirSingleMap (r C : ℕ) (k : Fin (rSingleRegs r)) : Fin (rBidirRegs r C) :=
  if hk : k.val < singleRegs r then Fin.castAdd 3 (bidirSingleMap r C ⟨k.val, hk⟩)
  else ⟨bidirRegs r C + (k.val - singleRegs r), by
    have := k.isLt
    dsimp only [rSingleRegs, rBidirRegs] at this ⊢
    omega⟩

/-- `rBidirMultiMap r C` is injective. -/
theorem rBidirMultiMap_injective (r C : ℕ) : Function.Injective (rBidirMultiMap r C) := by
  intro a b h
  have hv := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  dsimp only [rMultiRegs] at ha hb
  unfold rBidirMultiMap at hv
  split_ifs at hv <;> dsimp only [bidirRegs] at hv <;> exact Fin.ext (by omega)

/-- `rBidirSingleMap r C` is injective. -/
theorem rBidirSingleMap_injective (r C : ℕ) : Function.Injective (rBidirSingleMap r C) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  dsimp only [rSingleRegs] at ha hb
  unfold rBidirSingleMap at h
  split_ifs at h with h1 h2 h2
  · have h' := congrArg Fin.val
      (bidirSingleMap_injective r C (Fin.castAdd_injective (bidirRegs r C) 3 h))
    exact Fin.ext h'
  · have hlt := (bidirSingleMap r C ⟨a.val, h1⟩).isLt
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd] at hv
    omega
  · have hlt := (bidirSingleMap r C ⟨b.val, h2⟩).isLt
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd] at hv
    omega
  · have hv := congrArg Fin.val h
    exact Fin.ext (by dsimp only at hv; omega)

/-- All non-persistent registers of `rBidirRegs r C` (outside the multi-limb register bank,
`base`, `w₁`, and the shared frontier register `bidirRegs r C`) are zero. -/
@[expose] def RBidirScratchZero (r C : ℕ) (tgt : RData (rBidirRegs r C)) : Prop :=
  ∀ j : Fin (rBidirRegs r C), r * (3 * C) + 2 ≤ j.val → j.val ≠ bidirRegs r C → tgt.regs j = 0

private def rBidirScratchList (r C : ℕ) : List (Fin (rBidirRegs r C)) :=
  let d := 3 * C
  List.ofFn (fun k : Fin (r + 7 * d + 16) =>
    ⟨r * d + 2 + k.val,
      by dsimp [rBidirRegs, bidirRegs, multiRegs, multiScratchCount, d]; omega⟩) ++
  [⟨bidirRegs r C + 1, by dsimp [rBidirRegs]; omega⟩,
   ⟨bidirRegs r C + 2, by dsimp [rBidirRegs]; omega⟩]

/-- Register-only gadget zeroing all `r + 7 * (3 * C) + 18` non-persistent registers in
`rBidirRegs r C`. -/
def clearRBidirScratch (r C : ℕ) : RCode .exact (rBidirRegs r C) :=
  RCode.ofCode (clearCode (rBidirScratchList r C))

/-- One-time dispatch, register-file conversion, and canonical scratch-clearing overhead of
`compileRCodeWithRand`. -/
@[expose] def rBidirOverhead (r C w₁ w₂ : ℕ) : ℕ :=
  let d := 3 * C
  if w₁ ≤ w₂ then r * (13 * d + 25) + r + 7 * d + 33 else r + 7 * d + 20

/-- Canonical bidirectional resizable state representing `src : RData r` with zeroed non-persistent
registers and prefix memory `bgMem` strictly below `base`. -/
@[expose] def rBidirEncode (r C base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    RData (rBidirRegs r C) where
  regs j :=
    if j.val = bidirRegs r C then src.frontier
    else multiEncodeRegs r (3 * C) base w₁ w₂ src.regs j.val
  mem := packedRMem base w₁ w₂ bgMem src
  frontier := base + packedWords src.frontier w₁ w₂

/-- Execute `clearRBidirScratch r C` in `r + 7 * (3 * C) + 18` steps, establishing full
word-boundedness and zeroing every non-persistent register while preserving `RMultiRel` and
memory. -/
theorem clearRBidirScratch_exec {r C base w₁ w₂ Lp : ℕ} {src : RData r}
    {x : RData (rBidirRegs r C)} (hL : x.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (x.comap (rBidirMultiMap r C))) :
    ∃ y : RData (rBidirRegs r C),
      RDemonicExec w₂ Lp (clearRBidirScratch r C) x (r + 7 * (3 * C) + 18) (· = y) ∧
      y.Bounded w₂ ∧ RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)) ∧
      RBidirScratchZero r C y ∧ y.mem = x.mem := by
  let d := 3 * C
  let ds := rBidirScratchList r C
  obtain ⟨yd, hyd, hy0, hym, hyf⟩ := exec_clearCode (w := w₂) ds x.toData
  let y : RData (rBidirRegs r C) := ⟨yd.regs, yd.mem, x.frontier⟩
  have hy := RDemonicExec.of_execWithin_regOnly hL (isRegOnly_clearCode ds) hyd
  have hkeep (j : Fin (rBidirRegs r C)) (hj : j.val < r * d + 2 ∨ j.val = bidirRegs r C) :
      y.regs j = x.regs j := hyf j fun hm => by
    simp only [ds, rBidirScratchList, List.mem_append, List.mem_ofFn, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with ⟨k, rfl⟩ | rfl | rfl <;> wram_omega
  have hmem_scr (j : Fin (rBidirRegs r C)) (hlo : r * d + 2 ≤ j.val) (hne : j.val ≠ bidirRegs r C) :
      j ∈ ds := by
    have hj := j.isLt
    simp only [ds, rBidirScratchList, List.mem_append, List.mem_ofFn, List.mem_cons,
      List.not_mem_nil, or_false]
    by_cases hlt : j.val < bidirRegs r C
    · exact .inl ⟨⟨j.val - (r * d + 2), by
        dsimp only [bidirRegs, multiRegs, multiScratchCount, d] at hlt ⊢; omega⟩,
        Fin.ext (by dsimp only [Fin.val_mk, d] at hlo ⊢; omega)⟩
    · dsimp only [rBidirRegs] at hj
      by_cases h1 : j.val = bidirRegs r C + 1
      · exact .inr (.inl (Fin.ext h1))
      · exact .inr (.inr (Fin.ext (by dsimp only [Fin.val_mk]; omega)))
  have hyb : y.Bounded w₂ := ⟨⟨fun j => by
    change Fits w₂ (y.regs j)
    by_cases h1 : j.val < r * d + 2
    · have hjlt : j.val < multiRegs r d := by dsimp only [multiRegs, multiScratchCount]; omega
      rw [hkeep j (.inl h1)]
      simpa [RData.comap, rBidirMultiMap, hjlt, d] using
        hrel.tgt_bounded.regs_fits ⟨j.val, Nat.lt_succ_of_lt hjlt⟩
    · by_cases h2 : j.val = bidirRegs r C
      · rw [hkeep j (.inr h2)]
        have hj : rBidirMultiMap r C (rMultiSizeReg r d) = j :=
          Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg, h2, d])
        exact hj ▸ hrel.tgt_bounded.regs_fits (rMultiSizeReg r d)
      · change Fits w₂ (yd.regs j)
        exact (hy0 j (hmem_scr j (by omega) h2)).symm ▸ fits_zero w₂,
    fun a => (congrFun hym a).symm ▸ hrel.tgt_bounded.mem_fits a⟩,
    hrel.tgt_bounded.frontier_fits,
    fun a ha => (congrFun hym a).trans (hrel.tgt_bounded.zero_above ha)⟩
  refine ⟨y, by simpa [clearRBidirScratch, ds, rBidirScratchList, d] using hy, hyb,
    ⟨hrel.src_bounded, hyb.comap _, multiRel_frame_ge hrel.data_rel (hyb.1.comap _)
      (fun j hj => hkeep (rBidirMultiMap r C (Fin.castAdd 1 j))
        (.inl (by simpa [rBidirMultiMap, d, j.isLt] using hj))) hym,
      hrel.frontier_eq,
      (hkeep (rBidirMultiMap r C (rMultiSizeReg r d)) (.inr (by
        simp only [rBidirMultiMap, rMultiSizeReg, d, Fin.val_last, lt_self_iff_false,
          ↓reduceDIte]))).trans
        hrel.size_eq⟩,
    fun j hlo hne => hy0 j (hmem_scr j hlo hne), hym⟩

private theorem rBidirScratchZero_multi {r C : ℕ} {y : RData (rBidirRegs r C)}
    (hscr : RBidirScratchZero r C y) :
    RMultiScratchZero r (3 * C) (y.comap (rBidirMultiMap r C)) := by
  have hof (k : Fin (rMultiRegs r (3 * C))) (hlo : r * (3 * C) + 2 ≤ k.val)
      (hlt : k.val < multiRegs r (3 * C)) : (y.comap (rBidirMultiMap r C)).regs k = 0 :=
    hscr _ (by simp [rBidirMultiMap, hlt, hlo])
      (by simp [rBidirMultiMap, hlt, bidirRegs]; omega)
  exact ⟨hof _ (by dsimp [multiCondReg]; omega)
      (by dsimp [multiCondReg, multiRegs, multiScratchCount]; omega),
    hof _ (by dsimp [multiOneReg]; omega)
      (by dsimp [multiOneReg, multiRegs, multiScratchCount]; omega),
    fun k => hof _ (by dsimp [multiScratch]; omega)
      (by dsimp [multiScratch, multiRegs, multiScratchCount]; omega)⟩

private theorem rBidirScratchZero_extend_multi {r C : ℕ} {mv : RData (rMultiRegs r (3 * C))}
    {t2 : RData (rBidirRegs r C)} (hs : RMultiScratchZero r (3 * C) mv)
    (hscr2 : RBidirScratchZero r C t2) :
    RBidirScratchZero r C (mv.extend (rBidirMultiMap r C) t2) := by
  intro j hlo hne
  by_cases hj : j.val < multiRegs r (3 * C)
  · have hk : rBidirMultiMap r C ⟨j.val, Nat.lt_succ_of_lt hj⟩ = j := by
      apply Fin.ext
      dsimp [rBidirMultiMap]
      simp only [hj, ↓reduceIte]
    rw [← hk, RData.extend_regs_apply (rBidirMultiMap_injective r C)]
    by_cases hc : j.val = r * (3 * C) + 2
    · exact (congrArg mv.regs (Fin.ext (by simpa [multiCondReg] using hc))).trans hs.1
    · by_cases ho : j.val = r * (3 * C) + 3
      · exact (congrArg mv.regs (Fin.ext (by simpa [multiOneReg] using ho))).trans hs.2.1
      · exact (congrArg mv.regs (Fin.ext (by dsimp [multiScratch]; omega))).trans
          (hs.2.2 ⟨j.val - (r * (3 * C) + 4), by
            dsimp [multiRegs, multiScratchCount] at hj ⊢; omega⟩)
  · rw [RData.extend_regs_of_forall_ne _ _ _ fun k hk => by
      have hv := congrArg Fin.val hk
      dsimp only [rBidirMultiMap] at hv
      split_ifs at hv <;> simp only at hv <;> omega]
    exact hscr2 j hlo hne

/-- Any `RMultiRel` state in `rBidirRegs r C` with zeroed non-persistent registers equals
`rBidirEncode`. -/
theorem rBidirRel_eq_encode {r C base w₁ w₂ : ℕ} {bgMem : ℕ → ℕ} {src : RData r}
    {y : RData (rBidirRegs r C)} (hw₂ : 0 < w₂)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)))
    (hscr : RBidirScratchZero r C y) (hpre : ∀ a < base, y.mem a = bgMem a) :
    y = rBidirEncode r C base w₁ w₂ bgMem src := by
  have hms := rBidirScratchZero_multi hscr
  have hm := rMultiRel_eq_encodeWith (cVal := 0) (oVal := 0) hw₂ hrel hms.2.2 hms.1 hms.2.1 hpre
  have hmem : y.mem = packedRMem base w₁ w₂ bgMem src := congrArg RData.mem hm
  refine RData.ext (funext fun j => ?_) hmem hrel.frontier_eq
  dsimp only [rBidirEncode]
  by_cases h1 : j.val < r * (3 * C) + 2
  · have hjlt : j.val < multiRegs r (3 * C) := by wram_omega
    have h := congrArg (fun u => u.regs ⟨j.val, Nat.lt_succ_of_lt hjlt⟩) hm
    dsimp only [RData.comap_regs, Function.comp_apply, rBidirMultiMap, rMultiEncodeWith] at h
    simp only [hjlt, ↓reduceDIte, show j.val ≠ r * (3 * C) + 2 by omega,
      show j.val ≠ r * (3 * C) + 3 by omega, show j.val ≠ multiRegs r (3 * C) by omega,
      show j.val ≠ bidirRegs r C by dsimp [bidirRegs]; omega, ↓reduceIte] at h ⊢
    exact h
  · by_cases hsz : j.val = bidirRegs r C
    · have h := (congrArg (fun u => u.regs (rMultiSizeReg r (3 * C))) hm).trans
        (rMultiEncodeWith_size r (3 * C) base w₁ w₂ 0 0 bgMem src)
      have hjb : rBidirMultiMap r C (rMultiSizeReg r (3 * C)) = j := Fin.ext (by
        simp [rBidirMultiMap, rMultiSizeReg, hsz])
      simpa only [RData.comap_regs, Function.comp_apply, hjb, hsz, ↓reduceIte] using h
    · simp only [hsz, multiEncodeRegs, show ¬j.val < r * (3 * C) by omega,
        show j.val ≠ r * (3 * C) by omega, show j.val ≠ r * (3 * C) + 1 by omega,
        ↓reduceDIte, ↓reduceIte]
      exact hscr j (by omega) hsz

/-- `rBidirEncode` restricts along `rBidirMultiMap` to `rMultiEncode`. -/
theorem rBidirEncode_comap_multi (r C base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src : RData r) :
    (rBidirEncode r C base w₁ w₂ bgMem src).comap (rBidirMultiMap r C) =
      rMultiEncode r (3 * C) base w₁ w₂ bgMem src := by
  refine RData.ext (funext fun j => ?_) rfl rfl
  by_cases hlt : j.val < multiRegs r (3 * C)
  · dsimp only [RData.comap_regs, Function.comp_apply, rBidirEncode, rMultiEncode, rMultiEncodeWith,
      rBidirMultiMap]
    simp only [hlt, ↓reduceDIte, show j.val ≠ multiRegs r (3 * C) by omega,
      show j.val ≠ bidirRegs r C by dsimp [bidirRegs]; omega, ↓reduceIte]
    split_ifs with h2 h3
    · simp [multiEncodeRegs, h2]
    · simp [multiEncodeRegs, h3]
    · rfl
  · have hj : j = rMultiSizeReg r (3 * C) :=
      Fin.ext (by have := j.isLt; dsimp [rMultiRegs] at *; omega)
    subst hj
    rw [rMultiEncodeWith_size]
    simp [rBidirEncode, rBidirMultiMap, rMultiSizeReg]

/-- Extending `rMultiEncode y` over `rBidirEncode src` yields `rBidirEncode y`. -/
theorem rBidirEncode_extend_multi (r C base w₁ w₂ : ℕ) (bgMem : ℕ → ℕ) (src y : RData r) :
    (rMultiEncode r (3 * C) base w₁ w₂ bgMem y).extend (rBidirMultiMap r C)
      (rBidirEncode r C base w₁ w₂ bgMem src) = rBidirEncode r C base w₁ w₂ bgMem y := by
  refine RData.ext (funext fun j => ?_) rfl rfl
  by_cases hm : ∃ k, rBidirMultiMap r C k = j
  · obtain ⟨k, rfl⟩ := hm
    rw [RData.extend_regs_apply (rBidirMultiMap_injective r C)]
    exact (congrArg (fun u => u.regs k) (rBidirEncode_comap_multi r C base w₁ w₂ bgMem y)).symm
  · rw [RData.extend_regs_of_forall_ne _ _ _ fun k hk => hm ⟨k, hk⟩]
    have hj1 : ¬j.val < multiRegs r (3 * C) := fun hlt =>
      hm ⟨⟨j.val, Nat.lt_succ_of_lt hlt⟩, Fin.ext (by simp [rBidirMultiMap, hlt])⟩
    have hj2 : j.val ≠ bidirRegs r C := fun heq =>
      hm ⟨rMultiSizeReg r (3 * C), Fin.ext (by simp [rBidirMultiMap, heq])⟩
    simp [rBidirEncode, multiEncodeRegs, hj2,
      show ¬j.val < r * (3 * C) by dsimp [multiRegs, multiScratchCount] at hj1; omega,
      show j.val ≠ r * (3 * C) by dsimp [multiRegs, multiScratchCount] at hj1; omega,
      show j.val ≠ r * (3 * C) + 1 by dsimp [multiRegs, multiScratchCount] at hj1; omega]

/-- `rBidirEncode` satisfies `Bounded w₂`, `RMultiRel`, `RBidirScratchZero`, and preserves `bgMem`
strictly below `base`. -/
theorem rBidirEncode_spec {r C base w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hw₁ : Fits w₂ w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a < base, Fits w₂ (bgMem a))
    {src : RData r} (hsrc : src.Bounded w₁)
    (hfr : Fits w₂ (base + packedWords src.frontier w₁ w₂)) :
    let e := rBidirEncode r C base w₁ w₂ bgMem src
    e.Bounded w₂ ∧ RMultiRel r (3 * C) base w₁ w₂ src (e.comap (rBidirMultiMap r C)) ∧
      RBidirScratchZero r C e ∧ ∀ a < base, e.mem a = bgMem a := by
  have hbase : Fits w₂ base := hfr.of_le le_self_add
  obtain ⟨hp, hmf, hpre, hhi⟩ :=
    packedRMem_spec (base := base) (w₁ := w₁) (w₂ := w₂) (bgMem := bgMem) (by omega)
      fun i _ => hsrc.mem_fits i
  have hbd : (rBidirEncode r C base w₁ w₂ bgMem src).Bounded w₂ :=
    ⟨⟨fun j => by
        change Fits w₂ ((rBidirEncode r C base w₁ w₂ bgMem src).regs j)
        dsimp only [rBidirEncode]
        split_ifs
        · exact fits_frontier_w₂ (by omega) hfr le_rfl hsrc.frontier_fits
        · exact multiEncodeRegs_fits hbase hw₁ src.regs j.val,
      hmf hbg⟩, hfr, hhi⟩
  refine ⟨hbd, ⟨hsrc, hbd.comap _, multiEncodeRegs_multiRel
      (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)) (hbd.1.comap _) hsrc.regs_fits
      (fun j hj => by
        have hlt := j.isLt
        simp [RData.comap, rBidirMultiMap, hlt, rBidirEncode,
          show j.val ≠ bidirRegs r C by dsimp [bidirRegs]; omega]) hp,
      rfl, by simp [rBidirEncode, rBidirMultiMap, rMultiSizeReg]⟩,
    fun j hlo hne => by
      simp [rBidirEncode, multiEncodeRegs, hne, show ¬j.val < r * (3 * C) by omega,
        show j.val ≠ r * (3 * C) by omega, show j.val ≠ r * (3 * C) + 1 by omega], hpre⟩

/-- Runtime-dispatched bidirectional resizable compiler reading `w₂` via `Op.exactWidth`, routing
`w₁ ≤ w₂` to `compileRCodeSingleWithRand` and `w₂ < w₁` to `compileRCodeMultiWithRand`, and zeroing
all non-persistent registers on both branches. -/
def compileRCodeWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (randMulti : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (c : RCode (wordBasis isExact) r) : RCode .exact (rBidirRegs r C) :=
  .seq (.op (.exactWidth (Fin.castAdd 3 (Fin.castAdd r
      (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩))))) <|
  .branch (.lt (Fin.castAdd 3 (Fin.castAdd r
        (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)))
      (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r (3 * C)))))
    (.seq (clearRBidirScratch r C)
      ((compileRCodeMultiWithRand isExact C randMulti c).rename (rBidirMultiMap r C)))
    (.seq ((RCode.ofCode (unpackAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) <|
      .seq ((clearRSingleScratch r).rename (rBidirSingleMap r C)) <|
      .seq ((compileRCodeSingleWithRand isExact randSingle c).rename (rBidirSingleMap r C)) <|
      .seq ((RCode.ofCode (packAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) <|
      clearRBidirScratch r C)

/-- Unfolding equation exposing the runtime dispatch body of `compileRCodeWithRand` for
plain-import module clients. -/
theorem compileRCodeWithRand_def (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (randMulti : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (c : RCode (wordBasis isExact) r) :
    compileRCodeWithRand isExact C randSingle randMulti c =
      .seq (.op (.exactWidth (Fin.castAdd 3 (Fin.castAdd r
          (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)))))
        (.branch (.lt (Fin.castAdd 3 (Fin.castAdd r
            (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)))
          (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r (3 * C)))))
        (.seq (clearRBidirScratch r C)
          ((compileRCodeMultiWithRand isExact C randMulti c).rename (rBidirMultiMap r C)))
        (.seq ((RCode.ofCode (unpackAllRegsCode r (3 * C))).rename (Fin.castAdd 3))
          (.seq ((clearRSingleScratch r).rename (rBidirSingleMap r C))
            (.seq ((compileRCodeSingleWithRand isExact randSingle c).rename (rBidirSingleMap r C))
              (.seq ((RCode.ofCode (packAllRegsCode r (3 * C))).rename (Fin.castAdd 3))
                (clearRBidirScratch r C)))))) := by
  unfold compileRCodeWithRand
  rfl

/-- Deterministic runtime-dispatched bidirectional resizable compiler. -/
def compileRCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : RCode (wordBasis isExact) r) :
    RCode .exact (rBidirRegs r C) :=
  compileRCodeWithRand isExact C
    (fun d s => .rand (Fin.castAdd 3 (singleReg r d)) (Fin.castAdd 3 (singleReg r s)))
    (fun _ _ => .rand (rMultiSizeReg r (3 * C)) (rMultiSizeReg r (3 * C))) c

private theorem rBidir_lift_regOnly {r C w₂ Lp T : ℕ} {code : Code .exact (bidirRegs r C)}
    (hreg : IsRegOnlyCode code) {s : RData (rBidirRegs r C)} {d : Data (bidirRegs r C)}
    (hfr : s.frontier ≤ Lp) (hfr_fit : Fits w₂ s.frontier)
    (hzero : ∀ a, s.frontier ≤ a → s.mem a = 0)
    (hex : ExecWithin w₂ code (s.toData.comap (Fin.castAdd 3)) d T)
    (hdb : d.Bounded w₂) (hdm : d.mem = s.mem) :
    let u := RData.extend (Fin.castAdd 3) ⟨d.regs, d.mem, s.frontier⟩ s
    RDemonicExec w₂ Lp ((RCode.ofCode code).rename (Fin.castAdd 3)) s T (· = u) ∧
      (u.comap (Fin.castAdd 3)).Bounded w₂ ∧
      u.regs ⟨bidirRegs r C, Nat.lt_add_of_pos_right (by decide)⟩ =
        s.regs ⟨bidirRegs r C, Nat.lt_add_of_pos_right (by decide)⟩ :=
  ⟨(RDemonicExec.of_execWithin_regOnly (L_peak := Lp) (x := s.comap (Fin.castAdd 3)) hfr hreg
    hex).rename_eq (Fin.castAdd_injective _ _),
    by
      rw [RData.comap_extend (Fin.castAdd_injective _ _)]
      exact ⟨hdb, hfr_fit, fun a ha => (congrFun hdm a).trans (hzero a ha)⟩,
    RData.extend_regs_of_forall_ne _ _ _ fun k hk => by fin_index⟩

/-- Extending a `w₂`-bounded single-register state over a `rBidirRegs r C` state bounded on its
`bidirRegs r C` prefix keeps that prefix `w₂`-bounded. -/
private theorem rBidir_extend_single_bounded {r C w₂ : ℕ} {s : RData (rSingleRegs r)}
    {u : RData (rBidirRegs r C)} (hs : s.Bounded w₂) (hu : (u.comap (Fin.castAdd 3)).Bounded w₂) :
    ((s.extend (rBidirSingleMap r C) u).comap (Fin.castAdd 3)).Bounded w₂ := by
  refine ⟨⟨fun q => ?_, hs.mem_fits⟩, hs.frontier_fits, fun _ => hs.zero_above⟩
  change Fits w₂ ((s.extend (rBidirSingleMap r C) u).regs (Fin.castAdd 3 q))
  by_cases hm : ∃ k, rBidirSingleMap r C k = Fin.castAdd 3 q
  · obtain ⟨k, hk⟩ := hm
    rw [← hk, RData.extend_regs_apply (rBidirSingleMap_injective r C)]
    exact hs.regs_fits k
  · rw [RData.extend_regs_of_forall_ne _ _ _ fun k h => hm ⟨k, h⟩]
    exact hu.regs_fits q

/-- Execute the leading `.exactWidth` probe into scratch slot 0 of `rBidirRegs r C`, preserving
`RMultiRel` and returning the equality witnesses for target width `w₂` and stored source width
`w₁`. -/
theorem rBidir_exactWidth_exec {r C base w₁ w₂ Lp : ℕ} {src : RData r}
    {tgt : RData (rBidirRegs r C)} (hfr0 : tgt.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (tgt.comap (rBidirMultiMap r C))) :
    let d := 3 * C
    let wSlot := Fin.castAdd 3 (Fin.castAdd r (multiScratch r d ⟨0, by wram_omega⟩))
    let t₁ := tgt.set wSlot w₂
    RDemonicExec (B := .exact) w₂ Lp (.op (.exactWidth wSlot)) tgt 1 (· = t₁) ∧
      RMultiRel r d base w₁ w₂ src (t₁.comap (rBidirMultiMap r C)) ∧
      t₁.regs wSlot = w₂ ∧
      t₁.regs (Fin.castAdd 3 (Fin.castAdd r (multiWidthReg r d))) = w₁ := by
  intro d wSlot t₁
  have ht₁cb : (t₁.comap (rBidirMultiMap r C)).Bounded w₂ :=
    ⟨⟨fun k => by
        change Fits w₂ (t₁.regs (rBidirMultiMap r C k))
        by_cases hk : rBidirMultiMap r C k = wSlot
        · simpa [t₁, hk] using fits_self w₂
        · simpa [t₁, hk] using hrel.tgt_bounded.regs_fits k,
      hrel.tgt_bounded.mem_fits⟩, hrel.tgt_bounded.frontier_fits,
      fun _ => hrel.tgt_bounded.zero_above⟩
  have hrel₁ : RMultiRel r d base w₁ w₂ src (t₁.comap (rBidirMultiMap r C)) :=
    rMultiRel_frame hrel ht₁cb
      (fun k hk => Function.update_of_ne (by
        fin_index [rBidirMultiMap, wSlot, multiScratch, d]) _ _)
      (Function.update_of_ne (by
        fin_index [rBidirMultiMap, rMultiSizeReg, wSlot, multiScratch, multiRegs,
          multiScratchCount, bidirRegs, d]) _ _) rfl rfl
  have hlt := (multiWidthReg r d).isLt
  exact ⟨.op hfr0 (RData.put_of_fits (fits_self w₂)) rfl, hrel₁, by simp [t₁],
    (congrArg t₁.regs (Fin.ext (by simp [rBidirMultiMap, hlt, d]))).symm.trans
      hrel₁.data_rel.width_eq⟩

/-- Unpack multi-word source registers in `rBidirRegs r C` into the single-word layout via
`unpackAllRegsCode` when `w₁ ≤ w₂`, returning a lifted `RDemonicExec` step preserving memory,
establishing word-boundedness on `bidirRegs r C`, `SingleRel`, and the logical frontier slot. -/
private theorem rBidir_unpackAllRegs_exec {r C base w₁ w₂ Lp : ℕ} (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂)
    {src : RData r} {t : RData (rBidirRegs r C)} (hfr : t.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (t.comap (rBidirMultiMap r C))) :
    ∃ u : RData (rBidirRegs r C),
      RDemonicExec w₂ Lp ((RCode.ofCode (unpackAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) t
        (r * (10 * (3 * C) + 17)) (· = u) ∧
      (u.comap (Fin.castAdd 3)).Bounded w₂ ∧ u.mem = t.mem ∧
      u.frontier = base + packedWords src.frontier w₁ w₂ ∧
      SingleRel r base src.frontier w₁ w₂ src.toData
        ((u.comap (rBidirSingleMap r C)).toData.comap (Fin.castAdd 3)) ∧
      (u.comap (rBidirSingleMap r C)).regs (rSingleSizeReg r) = src.frontier ∧
      Fits w₂ ((u.comap (rBidirSingleMap r C)).regs (rSingleSizeReg r)) := by
  have hdm1 : (t.comap (rBidirMultiMap r C)).toData.comap (Fin.castAdd 1) =
      (t.comap (Fin.castAdd 3)).toData.comap (Fin.castAdd r) :=
    Data.ext (funext fun k => congrArg t.regs (Fin.ext (by simp [rBidirMultiMap, k.isLt]))) rfl
  obtain ⟨up, hup, hupb, hupm, huprel⟩ :=
    unpackAllRegsCode_exec hw₂ hle (hdm1 ▸ hrel.data_rel)
  obtain ⟨hrup, hub, husz⟩ := rBidir_lift_regOnly (unpackAllRegsCode_isRegOnlyCode r (3 * C))
    hfr hrel.tgt_bounded.frontier_fits (fun _ => hrel.tgt_bounded.zero_above) hup hupb hupm
  set u := RData.extend (Fin.castAdd 3) ⟨up.regs, up.mem, t.frontier⟩ t
  have hsu_data : (u.comap (rBidirSingleMap r C)).toData.comap (Fin.castAdd 3) =
      up.comap (bidirSingleMap r C) :=
    Data.ext (funext fun k => (congrArg u.regs (Fin.ext (by simp [rBidirSingleMap, k.isLt]))).trans
      (RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r C) 3) _ _ _)) rfl
  have hsz_eq : (u.comap (rBidirSingleMap r C)).regs (rSingleSizeReg r) =
      (t.comap (rBidirMultiMap r C)).regs (rMultiSizeReg r (3 * C)) :=
    (congrArg u.regs (Fin.ext (by dsimp [rBidirSingleMap, rSingleSizeReg]; simp))).trans <|
      husz.trans (congrArg t.regs (Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg]))).symm
  exact ⟨u, hrup, hub, hupm, hrel.frontier_eq, hsu_data ▸ huprel, hsz_eq.trans hrel.size_eq,
    hsz_eq ▸ hrel.tgt_bounded.regs_fits (rMultiSizeReg r (3 * C))⟩

/-- Pack single-word source registers in `rBidirRegs r C` back into the multi-word layout via
`packAllRegsCode`, returning a lifted `RDemonicExec` step preserving memory and establishing
`RMultiRel`. -/
private theorem rBidir_packAllRegs_exec {r C base w₁ w₂ Lp : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : RData r} {v : RData (rBidirRegs r C)} (hvb : (v.comap (Fin.castAdd 3)).Bounded w₂)
    (hfr : v.frontier ≤ Lp)
    (hrel : RSingleRel r base w₁ w₂ src (v.comap (rBidirSingleMap r C))) :
    ∃ y : RData (rBidirRegs r C),
      RDemonicExec w₂ Lp ((RCode.ofCode (packAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) v
        (r * (3 * (3 * C) + 8)) (· = y) ∧
      y.mem = v.mem ∧
      RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)) := by
  have hdm : (v.comap (rBidirSingleMap r C)).toData.comap (Fin.castAdd 3) =
      (v.comap (Fin.castAdd 3)).toData.comap (bidirSingleMap r C) :=
    Data.ext (funext fun k => by simp [rBidirSingleMap, k.isLt]) rfl
  obtain ⟨pk, hpk, hpkb, hpkm, hpkrel⟩ :=
    packAllRegsCode_exec hw₂ hC hvb.1 (hdm ▸ hrel.data_rel)
  obtain ⟨hrpk, hyb, hysz⟩ :=
    rBidir_lift_regOnly (packAllRegsCode_isRegOnlyCode r (3 * C)) hfr hvb.frontier_fits
      (fun _ => hvb.zero_above) hpk hpkb hpkm
  set y := RData.extend (Fin.castAdd 3) ⟨pk.regs, pk.mem, v.frontier⟩ v
  have hpk_data : pk.comap (Fin.castAdd r) =
      (y.comap (rBidirMultiMap r C)).toData.comap (Fin.castAdd 1) :=
    Data.ext (funext fun k => ((congrArg y.regs (Fin.ext (by simp [rBidirMultiMap, k.isLt]))).trans
      (RData.extend_regs_apply (Fin.castAdd_injective (bidirRegs r C) 3) _ _ _)).symm) rfl
  have hsz : (y.comap (rBidirMultiMap r C)).regs (rMultiSizeReg r (3 * C)) =
      (v.comap (rBidirSingleMap r C)).regs (rSingleSizeReg r) :=
    (congrArg y.regs (Fin.ext (by simp [rBidirMultiMap, rMultiSizeReg]))).trans <|
      hysz.trans (congrArg v.regs (Fin.ext (by simp [rBidirSingleMap]))).symm
  have hymb : (y.comap (rBidirMultiMap r C)).Bounded w₂ :=
    ⟨⟨fun k => by
        by_cases hk : k.val < multiRegs r (3 * C)
        · simpa [RData.comap, rBidirMultiMap, hk] using hyb.regs_fits (Fin.castAdd r ⟨k.val, hk⟩)
        · have hk' : k = rMultiSizeReg r (3 * C) := Fin.ext (by
            have := k.isLt
            dsimp [rMultiRegs, rMultiSizeReg] at *
            omega)
          subst hk'
          change Fits w₂ ((y.comap (rBidirMultiMap r C)).regs (rMultiSizeReg r (3 * C)))
          exact hsz ▸ hrel.tgt_bounded.regs_fits (rSingleSizeReg r),
      hyb.mem_fits⟩, hyb.frontier_fits, fun _ => hyb.zero_above⟩
  exact ⟨y, hrpk, hpkm, hrel.src_bounded, hymb, hpk_data ▸ hpkrel, hrel.frontier_eq,
    hsz.trans hrel.size_eq⟩

/-- Unpack multi-word source registers in `rBidirRegs r C` into the single-word layout via
`unpackAllRegsCode` and clear all twelve single-path scratch registers when `w₁ ≤ w₂`. -/
theorem rBidir_unpackAndClear_exec {r C base w₁ w₂ Lp : ℕ} (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂)
    {src : RData r} {t : RData (rBidirRegs r C)} (hfr : t.frontier ≤ Lp)
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (t.comap (rBidirMultiMap r C))) :
    ∃ u₀ u₁ : RData (rBidirRegs r C),
      RDemonicExec w₂ Lp ((RCode.ofCode (unpackAllRegsCode r (3 * C))).rename (Fin.castAdd 3)) t
        (r * (10 * (3 * C) + 17)) (· = u₀) ∧
      RDemonicExec w₂ Lp ((clearRSingleScratch r).rename (rBidirSingleMap r C)) u₀ 12 (· = u₁) ∧
      (u₁.comap (Fin.castAdd 3)).Bounded w₂ ∧ u₁.mem = t.mem ∧
      RSingleRel r base w₁ w₂ src (u₁.comap (rBidirSingleMap r C)) ∧
      RSingleScratchZero r (u₁.comap (rBidirSingleMap r C)) := by
  obtain ⟨u, hrup, hub, hupm, hufr, hsu, husz, husz_fit⟩ :=
    rBidir_unpackAllRegs_exec hw₂ hle hfr hrel
  obtain ⟨uS, huSc, huSrel, huSscr, huSm⟩ := clearRSingleScratch_exec
    (hufr.trans hrel.frontier_eq.symm ▸ hfr) hrel.src_bounded hsu hufr hub.frontier_fits
    (fun _ => hub.zero_above) husz husz_fit
  refine ⟨u, uS.extend (rBidirSingleMap r C) u, hrup,
    huSc.rename_eq (rBidirSingleMap_injective r C),
    rBidir_extend_single_bounded huSrel.tgt_bounded hub, huSm.trans hupm, ?_, ?_⟩
  · rwa [RData.comap_extend (rBidirSingleMap_injective r C)]
  · rwa [RData.comap_extend (rBidirSingleMap_injective r C)]

/-- Pack single-word source registers in `rBidirRegs r C` back into the multi-word layout via
`packAllRegsCode` and clear all non-persistent bidirectional scratch registers. -/
theorem rBidir_packAndClear_exec {r C base w₁ w₂ Lp : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : RData r} {s : RData (rSingleRegs r)} {u : RData (rBidirRegs r C)}
    (hub : (u.comap (Fin.castAdd 3)).Bounded w₂) (hfr : s.frontier ≤ Lp)
    (hrel : RSingleRel r base w₁ w₂ src s) :
    ∃ y : RData (rBidirRegs r C),
      RDemonicExec w₂ Lp
        (.seq ((RCode.ofCode (packAllRegsCode r (3 * C))).rename (Fin.castAdd 3))
          (clearRBidirScratch r C))
        (s.extend (rBidirSingleMap r C) u)
        (r * (3 * (3 * C) + 8) + (r + 7 * (3 * C) + 18)) (· = y) ∧
      y.Bounded w₂ ∧ y.mem = s.mem ∧
      RMultiRel r (3 * C) base w₁ w₂ src (y.comap (rBidirMultiMap r C)) ∧
      RBidirScratchZero r C y := by
  obtain ⟨yPk, hrpk, hpkm, hyrel⟩ := rBidir_packAllRegs_exec hw₂ hC
    (rBidir_extend_single_bounded hrel.tgt_bounded hub) hfr
    (by rwa [RData.comap_extend (rBidirSingleMap_injective r C)])
  obtain ⟨yClr, hclr, hcb, hcrel, hcscr, hcm⟩ :=
    clearRBidirScratch_exec (hyrel.frontier_eq.trans hrel.frontier_eq.symm ▸ hfr) hyrel
  exact ⟨yClr, hrpk.seq_eq hclr, hcb, hcm.trans hpkm, hcrel, hcscr⟩

/-- Bidirectional demonic frontier-bounded simulation of `compileRCodeWithRand` across both
`w₁ ≤ w₂` and `w₂ < w₁ ≤ C * w₂`, zeroing all non-persistent registers on exit. -/
theorem compileRCodeWithRand_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (randSingle : Fin r → Fin r → RCode .exact (rSingleRegs r))
    (randMulti : Fin r → Fin r → RCode .exact (rMultiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r} {tgt : RData (rBidirRegs r C)}
    {P : RData r → Prop}
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (tgt.comap (rBidirMultiMap r C)))
    (h : RDemonicExec w₁ S_peak c src T P) :
    let cost := (if w₁ ≤ w₂ then rSingleStepFactor else rMultiStepFactor C (rMaxConstBits c)) * T +
      rBidirOverhead r C w₁ w₂
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂)
      (compileRCodeWithRand isExact C randSingle randMulti c) tgt cost
      fun y => ∃ src', P src' ∧ y.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src' (y.comap (rBidirMultiMap r C)) ∧
        RBidirScratchZero r C y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let Lp := base + packedWords S_peak w₁ w₂
  have hfr0 : tgt.frontier ≤ Lp := hrel.frontier_eq ▸
    Nat.add_le_add_left (packedWords_mono h.frontier_le le_rfl) base
  obtain ⟨h1, hrel1, ht1_w, hw_eq⟩ := rBidir_exactWidth_exec hfr0 hrel
  rw [compileRCodeWithRand_def]
  by_cases hle : w₁ ≤ w₂
  · rw [ite_eq_left hle]
    obtain ⟨_, u1, hrup, huSc, hu1b, hu1m, hu1rel, _⟩ :=
      rBidir_unpackAndClear_exec hw₂ hle (t := _) (by exact hfr0) hrel1
    have hsim := (compileRCodeSingleWithRand_exec randSingle (by omega) hle hfitEnd hu1rel
      h.post_frontier_le).rename (rBidirSingleMap_injective r C)
    refine (h1.seq_eq (RDemonicExec.branch_neg (by
        simp only [Cond.Holds, RData.toData_regs]
        rw [ht1_w, hw_eq]
        omega) (hrup.seq_eq (huSc.seq_eq
      (hsim.seq (T₂ := r * (3 * d + 8) + (r + 7 * d + 18))
        fun v ⟨sv, ⟨x', ⟨hp, hx'f⟩, hsvr, _, hsvm⟩, hv⟩ => ?_))))).mono (by
      dsimp only [rBidirOverhead, rSingleStepFactor, d]
      rw [ite_eq_left hle]
      ring_nf
      omega) fun _ h => h
    subst hv
    have hv0fr : sv.frontier ≤ Lp :=
      hsvr.frontier_eq ▸ Nat.add_le_add_left (packedWords_mono hx'f le_rfl) base
    obtain ⟨yClr, hpc, hcb, hcm, hcrel, hcscr⟩ :=
      rBidir_packAndClear_exec hw₂ hC hu1b hv0fr hsvr
    exact hpc.mono le_rfl fun y hy => hy ▸ ⟨x', hp, hcb, hcrel, hcscr,
      fun a ha => (congrFun hcm a).trans ((hsvm a ha).trans (congrFun hu1m a))⟩
  · rw [ite_eq_right hle]
    obtain ⟨t2, hclr, ht2b, hrel2, hscr2, ht2m⟩ :=
      clearRBidirScratch_exec (x := _) (by exact hfr0) hrel1
    have hms2 : RMultiScratchZero r d (t2.comap (rBidirMultiMap r C)) :=
      rBidirScratchZero_multi hscr2
    have hsim := (compileRCodeMultiWithRand_exec randMulti hw₂ hC hfitEnd hrel2
      h).rename (rBidirMultiMap_injective r C)
    refine (h1.seq_eq (RDemonicExec.branch_pos (by
        simp only [Cond.Holds, RData.toData_regs]
        rw [ht1_w, hw_eq]
        omega)
      (hclr.seq_eq (hsim.mono le_rfl fun y ⟨mv, ⟨x', hp, hmvr, hmvs, hmvm⟩, hy⟩ => ?_)))).mono (by
      dsimp only [rBidirOverhead, d]
      rw [ite_eq_right hle]
      omega) fun _ h => h
    subst hy
    exact ⟨x', hp, hmvr.tgt_bounded.extend (rBidirMultiMap_injective r C) ht2b,
      by rwa [RData.comap_extend (rBidirMultiMap_injective r C)],
      rBidirScratchZero_extend_multi (hmvs hms2) hscr2,
      fun a ha => (hmvm a ha).trans (congrFun ht2m a)⟩

/-- Deterministic bidirectional demonic simulation of `compileRCode`, preserving exact live frontier
`base + packedWords src'.frontier w₁ w₂`, peak frontier `base + packedWords S_peak w₁ w₂`, and
zeroing all non-persistent registers on exit. -/
theorem compileRCode_exec {isExact : Bool} {C r base S_peak w₁ w₂ T : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfitEnd : Fits w₂ (base + packedWords S_peak w₁ w₂))
    {c : RCode (wordBasis isExact) r} {src : RData r}
    {tgt : RData (rBidirRegs r C)} {P : RData r → Prop}
    (hrel : RMultiRel r (3 * C) base w₁ w₂ src (tgt.comap (rBidirMultiMap r C)))
    (h : RDemonicExec w₁ S_peak c src T P) :
    let cost := (if w₁ ≤ w₂ then rSingleStepFactor else rMultiStepFactor C (rMaxConstBits c)) * T +
      rBidirOverhead r C w₁ w₂
    RDemonicExec w₂ (base + packedWords S_peak w₁ w₂) (compileRCode isExact C c) tgt cost
      fun y => ∃ src', P src' ∧ y.Bounded w₂ ∧
        RMultiRel r (3 * C) base w₁ w₂ src' (y.comap (rBidirMultiMap r C)) ∧
        RBidirScratchZero r C y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileRCodeWithRand_exec _ _ hw₂ hC hfitEnd hrel h

/-! ## Section 5: Startup wrappers and input/output helpers -/

/-- Compose a 2-register width initializer `initW` (writing `w₁` into register `0` using scratch
register `1`) in front of `compileCode isExact C c`, eliminating the runtime `w₁` startup register
(the caller still supplies `base` in `multiBaseReg`). -/
def compileWithWidthRule (isExact : Bool) (C : ℕ) {r : ℕ} (initW : Code .exact 2)
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  let emb : Fin 2 → Fin (bidirRegs r C)
    | 0 => Fin.castAdd r (multiWidthReg r (3 * C))
    | 1 => Fin.castAdd r (multiScratch r (3 * C) ⟨0, by dsimp [multiScratchCount]; omega⟩)
  .seq (initW.rename emb) (compileCode isExact C c)

/-- Simulation of `compileWithWidthRule` for any register-only width initializer writing `w₁`. -/
theorem compileWithWidthRule_execBounded {isExact : Bool} {C r base S w₁ w₂ T_init n : ℕ}
    {initW : Code .exact 2} (hreg : IsRegOnlyCode initW) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ →
      ∃ y, ExecWithin w₂ initW x y T_init ∧ y.regs 0 = w₁)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := T_init + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileWithWidthRule isExact C initW c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  have hne : Fin.castAdd r (multiWidthReg r (3 * C)) ≠
      Fin.castAdd r (multiScratch r (3 * C) ⟨0, by wram_omega⟩) := by
    fin_index [multiWidthReg, multiScratch]
  obtain ⟨u, h1, hub, hzm, hu0, hout⟩ := runWidthRule_execBounded
    (L := base + packedWords S w₁ w₂) hne hreg hinit htb
  have hnot (j : Fin (multiRegs r (3 * C)))
      (hj : j.val ≠ r * (3 * C) + 1 ∧ j.val ≠ r * (3 * C) + 4) :
      u.regs (Fin.castAdd r j) = tgt.regs (Fin.castAdd r j) :=
    hout (Fin.castAdd r j)
      (fun h => hj.1 (by simpa [multiWidthReg] using congrArg Fin.val h))
      (fun h => hj.2 (by simpa [multiScratch] using congrArg Fin.val h))
  have hrel := rMultiRel_of_limbs (x := tgt.comap (Fin.castAdd r)) (hub.comap (Fin.castAdd r))
    hsrc_lt ((hnot _ (by simp)).trans hbase) hu0
    (fun k hk => hnot k (by omega)) hlimb_b hlimb_v (by simpa [hzm] using hpack)
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit hub hrel h
  exact ⟨y, h1.seq hy, hyb, hry, fun a ha => (hym a ha).trans (congrFun hzm a)⟩

/-- Width-initializing wrapper baking a fixed logical width `w₁` into target code (the caller still
supplies `base` in `multiBaseReg`). -/
def compileBakeWidthCode (isExact : Bool) (C w₁ : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileWithWidthRule isExact C (loadWordConstCode 0 1 w₁) c

/-- Simulation of `compileBakeWidthCode` for any fixed logical width `w₁` fitting in `w₂` bits. -/
theorem compileBakeWidthCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hw₁_fit : Fits w₂ w₁)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r (3 * C))) = base)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 3 * (Nat.log 2 w₁ + 1) +
      if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBakeWidthCode isExact C w₁ c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileWithWidthRule_execBounded (loadWordConstCode_isRegOnlyCode 0 1 w₁) hw₂ hC hfit htb
    (fun x _ => let ⟨y, hy, hy0, _, _⟩ := loadWordConstCode_exec (by decide) w₁ hw₁_fit x
      ⟨y, hy, hy0⟩) hbase hsrc_lt hlimb_b hlimb_v hpack h

/-- Width-initializing doubling wrapper setting `w₁ = 2 * w₂` on target width `w₂` (`C = 2`,
valid for all `3 ≤ w₂`; the caller still supplies `base` in `multiBaseReg`). -/
def compileDoubleCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r 2) :=
  compileWithWidthRule isExact 2 doubleWidthInit c

/-- Simulation of `compileDoubleCode` (`w₁ = 2 * w₂`, valid for all `3 ≤ w₂`). -/
theorem compileDoubleCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 3 ≤ w₂) (hfit : base + packedWords S (2 * w₂) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r 2)}
    (htb : tgt.Bounded w₂)
    (hbase : tgt.regs (Fin.castAdd r (multiBaseReg r 6)) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (2 * w₂) (src.regs i))
    (hlimb_b : ∀ i : Fin r, Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i))
    (hlimb_v : ∀ i : Fin r, value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r 6 i) =
      src.regs i)
    (hpack : PackedMem base S (2 * w₂) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (2 * w₂) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (2 * w₂) w₂) (compileDoubleCode isExact c) tgt y
        (multiStepFactor 2 (maxConstBits c) * n + 4) ∧
      y.Bounded w₂ ∧ MultiRel r 6 base S (2 * w₂) w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileWithWidthRule_execBounded (C := 2) (w₁ := 2 * w₂)
    doubleWidthInit_isRegOnlyCode (by omega) le_rfl hfit htb
    (fun x _ => let ⟨y, hy, _, hy0⟩ := doubleWidthInit_exec hw₂ x; ⟨y, hy, hy0⟩)
    hbase hsrc_lt hlimb_b hlimb_v hpack h
  rw [ite_eq_right (show ¬(2 * w₂ ≤ w₂) by omega)] at hy
  exact ⟨y, hy.mono (by omega), hyb, hry, hym⟩

/-- Width-initializing halving wrapper setting `w₁ = w₂ / 2` directly on the single-register layout
(`singleRegs r`, valid for all `2 ≤ w₂`; the caller still supplies `base` in `singleBaseReg`). -/
def compileHalveCode (isExact : Bool) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (singleRegs r) :=
  .seq (.op (.exactWidth (singleWidthReg r))) <|
  .seq (.op (.const (singleScratch r 0) 2)) <|
  .seq (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) <|
  compileCodeSingle isExact c

/-- Simulation of `compileHalveCode` (`w₁ = w₂ / 2`, fast single-register path, `2 ≤ w₂`). -/
theorem compileHalveCode_execBounded {isExact : Bool} {r base S w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hfit : base + packedWords S (w₂ / 2) w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (htb : tgt.Bounded w₂) (hbase : tgt.regs (singleBaseReg r) = base)
    (hsrc_lt : ∀ i : Fin r, Fits (w₂ / 2) (src.regs i))
    (hregs : ∀ i : Fin r, tgt.regs (singleReg r i) = src.regs i)
    (hpack : PackedMem base S (w₂ / 2) w₂ src.mem tgt.mem)
    (h : ExecBoundedExact (w₂ / 2) S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S (w₂ / 2) w₂) (compileHalveCode isExact c) tgt y
        (singleStepFactor * n + 3) ∧
      SingleRel r base S (w₂ / 2) w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S (w₂ / 2) w₂
  let t1 := tgt.set (singleWidthReg r) w₂
  let t2 := t1.set (singleScratch r 0) 2
  let t3 := t2.set (singleWidthReg r) (w₂ / 2)
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth (singleWidthReg r))) tgt t1 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.const (singleScratch r 0) 2)) t1 t2 1 :=
    ExecBounded.const (lt_of_lt_of_le (by decide : 2 <
      2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
  have h3 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .div (singleWidthReg r) (singleWidthReg r) (singleScratch r 0))) t2 t3 1 :=
    ExecBounded.alu (by
      have hne : singleWidthReg r ≠ singleScratch r 0 := fun h => by
        have : r + 1 = r + 2 := congrArg Fin.val h; omega
      have htw : t2.regs (singleWidthReg r) = w₂ := by simp [t2, t1, hne]
      have ht2 : t2.regs (singleScratch r 0) = 2 := by simp [t2]
      simp only [Basis.exact, StandardOp.evalExact, BinOp.evalExact]
      change (if t2.regs (singleScratch r 0) = 0 then none
        else some (t2.regs (singleWidthReg r) / t2.regs (singleScratch r 0))) = some (w₂ / 2)
      rw [htw, ht2]
      rfl)
      ((fits_self w₂).of_le (Nat.div_le_self _ _))
  have hneBW : ∀ j : Fin (singleRegs r), j.val ≤ r → t3.regs j = tgt.regs j := fun j hj => by
    have ha : j ≠ singleWidthReg r := fun h => by have : j.val = r + 1 := congrArg Fin.val h; omega
    have hb : j ≠ singleScratch r 0 := fun h => by have : j.val = r + 2 := congrArg Fin.val h; omega
    simp only [t3, t2, t1, Data.set_regs, Function.update_of_ne ha, Function.update_of_ne hb]
  have hrel : SingleRel r base S (w₂ / 2) w₂ src t3 :=
    ⟨(h1.seq (h2.seq h3)).bounded htb, hsrc_lt, (hneBW _ (by simp)).trans hbase,
      by simp [t3], fun i => (hneBW _ (Nat.le_of_lt i.isLt)).trans (hregs i), hpack⟩
  obtain ⟨y, hy, hry, hym⟩ :=
    compileCodeSingle_execBounded (by omega) (Nat.div_le_self _ _) hfit hrel h
  exact ⟨y, (h1.seq (h2.seq (h3.seq hy))).mono (by omega), hry, hym⟩

/-- Standalone packed-input wrapper setting `base = 1` with zero input scan (preserving sublinear
time and leaving `mem 0`, typically the input length `n`, untouched; the caller still supplies `w₁`
in `multiWidthReg`). -/
def standalonePackedCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  .seq (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) (compileCode isExact C c)

/-- Simulation of `standalonePackedCode` starting at `base = 1` with no startup memory scan,
preserving `mem 0`. -/
theorem standalonePackedCode_execBounded {isExact : Bool} {C r S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : 1 + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hw : tgt.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁)
    (hsrc_lt : ∀ i : Fin r, Fits w₁ (src.regs i))
    (hlimb_b : ∀ i : Fin r,
      Bounded (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i))
    (hlimb_v : ∀ i : Fin r,
      value (radix w₂) (tgt.comap (Fin.castAdd r)) (multiLimbList r (3 * C) i) =
      src.regs i)
    (hpack : PackedMem 1 S w₁ w₂ src.mem tgt.mem)
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := 1 + if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (1 + packedWords S w₁ w₂) (standalonePackedCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) 1 S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      y.mem 0 = tgt.mem 0 := by
  let t1 := tgt.set (Fin.castAdd r (multiBaseReg r (3 * C))) 1
  have h1 : ExecBounded (B := .exact) w₂ (1 + packedWords S w₁ w₂)
      (.op (.const (Fin.castAdd r (multiBaseReg r (3 * C))) 1)) tgt t1 1 :=
    ExecBounded.const (fits_one (by omega))
  have ht1b := h1.bounded htb
  have hrel := rMultiRel_of_limbs (x := tgt.comap (Fin.castAdd r)) (ht1b.comap (Fin.castAdd r))
    hsrc_lt (by simp [t1])
    ((Function.update_of_ne (by fin_index [multiBaseReg, multiWidthReg]) _ _).trans hw)
    (fun k hk => Function.update_of_ne (by fin_index [multiBaseReg]) _ _) hlimb_b hlimb_v hpack
  obtain ⟨y, hy, hyb, hry, hym⟩ := compileCode_execBounded hw₂ hC hfit ht1b hrel h
  exact ⟨y, h1.seq hy, hyb, hry, hym 0 Nat.zero_lt_one⟩

/-- Extract logical register `out` from the multi-limb layout into `flatOutReg r C`, yielding
`min (src.regs out) (2 ^ w₂ - 1)` (which equals `src.regs out` whenever `src.regs out < 2 ^ w₂`). -/
def extractOutputCode (r C : ℕ) (out : Fin r) : Code .exact (multiRegs r (3 * C)) :=
  .seq (copyToScratch r (3 * C) out 9 (by omega)) (flatHaltEpilogue r (3 * C))

/-- `extractOutputCode` executes using only register instructions (no memory accesses). -/
theorem extractOutputCode_isRegOnlyCode (r C : ℕ) (out : Fin r) :
    IsRegOnlyCode (extractOutputCode r C out) :=
  ⟨copyToScratch_isRegOnlyCode r (3 * C) out 9 (by omega),
    isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode (3 * C))⟩

/-- `extractOutputCode` executes in `30 * C + 16` instructions, preserves memory verbatim, and
writes `min (src.regs out) (2 ^ w₂ - 1)` into `flatOutReg r C`. -/
theorem extractOutputCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (out : Fin r)
    {src : Data r} {x : Data (multiRegs r (3 * C))} (hrel : MultiRel r (3 * C) base S w₁ w₂ src x) :
    ∃ y, ExecWithin w₂ (extractOutputCode r C out) x y (30 * C + 16) ∧
      y.regs (flatOutReg r C) = min (src.regs out) (2 ^ w₂ - 1) ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hum, huout, _⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := 0) (by omega : 9 + 3 * C ≤ _) out x
  obtain ⟨y, hy, hyout, _, _, hym⟩ := flatHaltEpilogue_exec hw₂ out hrel huout
  exact ⟨y, (hu.toExecWithin.seq hy).mono (by omega), hyout, hym.trans hum⟩

/-- Register count of the linear-time input packer `packInputCode C`. -/
abbrev packRegs (C : ℕ) : ℕ := 14 + 3 * C + 5

/-- Source array base register (`srcBase`) for `packInputCode C`. -/
abbrev packSrcBaseReg (C : ℕ) : Fin (packRegs C) := ⟨14 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Destination packed-region base register (`dstBase`) for `packInputCode C`. -/
abbrev packDstBaseReg (C : ℕ) : Fin (packRegs C) := ⟨15 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Logical word-width register (`w₁`) for `packInputCode C`. -/
abbrev packWidthReg (C : ℕ) : Fin (packRegs C) := ⟨16 + 3 * C, by dsimp [packRegs]; omega⟩
/-- Input element-count register (`n`) for `packInputCode C`. -/
abbrev packCountReg (C : ℕ) : Fin (packRegs C) := ⟨17 + 3 * C, by dsimp [packRegs]; omega⟩

private abbrev packIdxReg (C : ℕ) : Fin (packRegs C) := ⟨18 + 3 * C, by dsimp [packRegs]; omega⟩

private def packSplitMap (C : ℕ) (k : Fin (3 * C + 5)) : Fin (packRegs C) :=
  if hk : k.val < 5 then ⟨k.val, by dsimp [packRegs]; omega⟩
  else ⟨14 + (k.val - 5), by have := k.isLt; dsimp only [packRegs] at ⊢; omega⟩

private theorem packSplitMap_injective (C : ℕ) : Function.Injective (packSplitMap C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold packSplitMap at hv
  have ha := a.isLt; have hb := b.isLt
  split_ifs at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)

private def packInputBody (C : ℕ) : Code .exact (packRegs C) :=
  let d := 3 * C
  .seq (.op (.exactBin .add ⟨0, by dsimp [packRegs]; omega⟩ (packSrcBaseReg C) (packIdxReg C))) <|
  .seq (.op (.load ⟨4, by dsimp [packRegs]; omega⟩ ⟨0, by dsimp [packRegs]; omega⟩)) <|
  .seq ((splitWordCode d).rename (packSplitMap C)) <|
  .seq (.op (.copy ⟨0, by dsimp [packRegs]; omega⟩ (packDstBaseReg C))) <|
  .seq (.op (.copy ⟨1, by dsimp [packRegs]; omega⟩ (packIdxReg C))) <|
  .seq (.op (.copy ⟨10, by dsimp [packRegs]; omega⟩ (packWidthReg C))) <|
  .seq ((writeWordLimbsCode d).rename (Fin.castAdd 5)) <|
  .seq (.op (.const ⟨0, by dsimp [packRegs]; omega⟩ 1)) <|
  .op (.exactBin .add (packIdxReg C) (packIdxReg C) ⟨0, by dsimp [packRegs]; omega⟩)

/-- Linear-time packer reading `n` ordinary word-by-word entries starting at `packSrcBaseReg C`
(each fitting in `w₁` bits, and in `w₂` bits via state boundedness) and writing them into the
disjoint, zero-initialized packed bit-stream region starting at `packDstBaseReg C`. -/
def packInputCode (C : ℕ) : Code .exact (packRegs C) :=
  .seq (.op (.const (packIdxReg C) 0)) <|
  .loop (.lt (packIdxReg C) (packCountReg C)) (packInputBody C)

private abbrev packInputInv (C srcBase dstBase w₁ w₂ n : ℕ) (x : Data (packRegs C)) (i : ℕ)
    (z : Data (packRegs C)) : Prop :=
  z.Bounded w₂ ∧
    (∀ j : Fin (packRegs C), 14 + 3 * C ≤ j.val → j ≠ packIdxReg C → z.regs j = x.regs j) ∧
    z.regs (packIdxReg C) = i ∧
    PackedMem dstBase n w₁ w₂ (fun j => if j < i then x.mem (srcBase + j) else 0) z.mem ∧
    ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → z.mem a = x.mem a

private theorem packInputBody_execBounded {C srcBase dstBase w₁ w₂ n L i : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hL : L ≤ 2 ^ w₂) (hsrcL : srcBase + n ≤ L)
    (hdstL : dstBase + packedWords n w₁ w₂ ≤ L)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ srcBase) (hi : i < n)
    {x z : Data (packRegs C)} (hxb : x.Bounded w₂) (hsrc : x.regs (packSrcBaseReg C) = srcBase)
    (hdst : x.regs (packDstBaseReg C) = dstBase) (hw₁ : x.regs (packWidthReg C) = w₁)
    (hn : x.regs (packCountReg C) = n) (hv1 : Fits w₁ (x.mem (srcBase + i)))
    (hiz : packInputInv C srcBase dstBase w₁ w₂ n x i z) :
    ∃ z', ExecBounded w₂ L (packInputBody C) z z' (63 * (3 * C) + 31) ∧
      packInputInv C srcBase dstBase w₁ w₂ n x (i + 1) z' := by
  let d := 3 * C
  have hcap := width_le_three_mul_half hw₂ hC
  obtain ⟨hzb, hkr, hzi, hzpack, hzout⟩ := hiz
  let v := x.mem (srcBase + i)
  let r (k : Fin 14) : Fin (packRegs C) := ⟨k.val, by dsimp [packRegs]; omega⟩
  let z1 := z.set (r 0) (srcBase + i)
  let z2 := z1.set (r 4) v
  have h1 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .add (r 0) (packSrcBaseReg C) (packIdxReg C))) z z1 1 :=
    .alu (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact,
      (hkr _ (by simp) (by fin_index)).trans hsrc, hzi]) (by fits)
  have h2 : ExecBounded (B := .exact) w₂ L (.op (.load (r 4) (r 0))) z1 z2 1 := by
    simpa [z2, z1, hzout _ (by omega : srcBase + i < dstBase ∨ _)] using
      ExecBounded.load (B := .exact) (w := w₂) (L := L) (d := r 4) (a := r 0) (x := z1)
        (by simp [z1]; omega)
  obtain ⟨sp, hsp, hspb, hspval, hspm, _⟩ := splitWordCode_exec hw₂ d (z2.comap (packSplitMap C))
    (by simpa [packSplitMap, z2, r] using hxb.2 (srcBase + i))
  have h3 := (ExecBounded.of_execWithin_regOnly (L := L)
    (splitWordCode_isRegOnlyCode d) hsp).rename (packSplitMap_injective C)
  let z3 := sp.extend (packSplitMap C) z2
  have hhi (j : Fin (packRegs C)) (hj : 14 + d ≤ j.val) : z3.regs j = z.regs j :=
    (Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by fin_index [packSplitMap]).trans
      (by wram_simp [z2, z1, r])
  let cp {d' s' : Fin (packRegs C)} {st : Data (packRegs C)} {u : ℕ} (h : st.regs s' = u) :
      ExecBounded (B := .exact) w₂ L (.op (.copy d' s')) st (st.set d' u) 1 := h ▸ .copy
  let z6 := ((z3.set (r 0) dstBase).set (r 1) i).set (r 10) w₁
  have h4 := cp (d' := r 0) ((hhi (packDstBaseReg C) (by simp [d])).trans
    ((hkr _ (by simp) (by fin_index)).trans hdst))
  have h5 := cp (d' := r 1) (s' := packIdxReg C) (st := z3.set (r 0) dstBase) (u := i)
    (by wram_simp [r, hhi (packIdxReg C) (by simp [d]), hzi])
  have h6 := cp (d' := r 10) (s' := packWidthReg C) (st := (z3.set (r 0) dstBase).set (r 1) i)
    (u := w₁) (by wram_simp [r, hhi (packWidthReg C) (by simp [d]),
      (hkr _ (by simp) (by fin_index)).trans hw₁])
  have hz6b := (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq h6).bounded hzb
  have hmap : (limbRegs d).map (z6.comap (Fin.castAdd 5)).regs =
      (splitWordOut d).map sp.regs := by
    refine List.ext_getElem (by simp [limbRegs, splitWordOut, registers]) fun k hk _ => ?_
    have hk' : k < d := by simpa [limbRegs] using hk
    have hidx : (Fin.castAdd 5 (Fin.natAdd 14 ⟨k, hk'⟩) : Fin (packRegs C)) =
        packSplitMap C ⟨4 + 1 + k, by omega⟩ := Fin.ext (by simp [packSplitMap])
    simp only [limbRegs, splitWordOut, registers, List.getElem_map, List.getElem_ofFn,
      Data.comap_regs, z6, Data.set_regs]
    rw [Function.update_of_ne (by fin_index [r]), Function.update_of_ne (by fin_index [r]),
      Function.update_of_ne (by fin_index [r]), hidx]
    exact (packSplitMap_injective C).extend_apply sp.regs z2.regs ⟨4 + 1 + k, by omega⟩
  obtain ⟨w, hw, hwm, _⟩ := writeWordLimbsCode_execBounded (d := d)
    (x := z6.comap (Fin.castAdd 5)) hw₂ hcap hi (le_trans hdstL hL) (hz6b.comap _)
    (bounded_of_map_eq hmap hspb) (by change z6.regs (r 0) = dstBase; wram_simp [z6, r])
    (by change z6.regs (r 1) = i; wram_simp [z6, r]) (by change z6.regs (r 10) = w₁; simp [z6])
  have h7 := (hw.rename (Fin.castAdd_injective (14 + d) 5)).mono_bound hdstL
  let z7 := w.extend (Fin.castAdd 5) z6
  have hhi7 (j : Fin (packRegs C)) (hj : 14 + d ≤ j.val) : z7.regs j = z.regs j :=
    (Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => by fin_index).trans
      (by wram_simp [z6, r, hhi j hj])
  let z9 := (z7.set (r 0) 1).set (packIdxReg C) (i + 1)
  have h8 : ExecBounded (B := .exact) w₂ L (.op (.const (r 0) 1)) z7 _ 1 := .const (by fits)
  have h9 : ExecBounded (B := .exact) w₂ L
      (.op (.exactBin .add (packIdxReg C) (packIdxReg C) (r 0))) (z7.set (r 0) 1) z9 1 := .alu
    (by simp [Basis.exact, StandardOp.evalExact, BinOp.evalExact, r, packIdxReg, Fin.ext_iff,
      hhi7 (packIdxReg C) (by simp [d]), hzi])
    (by have : Fits w₂ n := hn ▸ hxb.1 (packCountReg C); fits)
  have hall : ExecBounded w₂ L (packInputBody C) z z9 (63 * d + 31) :=
    (h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq <| h6.seq <| h7.seq <| h8.seq h9).mono
      (by omega)
  have hwm' : w.mem = writeWord dstBase w₁ w₂ z.mem i v := by
    have hmod : v % radix w₂ ^ d = v :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hv1 (two_pow_le_radix_pow hcap))
    rw [hwm, Data.comap_mem, value, hmap,
      show Nat.ofDigits (radix w₂) ((splitWordOut d).map sp.regs) = v by
        simpa [value, packSplitMap, z2, r, hmod] using hspval]
    exact congrArg (writeWord dstBase w₁ w₂ · i v) hspm
  have hupd : Function.update (fun j => if j < i then x.mem (srcBase + j) else 0) i v =
      fun j => if j < i + 1 then x.mem (srcBase + j) else 0 := funext fun j => by
    by_cases hj : j = i <;> simp [hj, v, show j ≠ i → (j < i + 1 ↔ j < i) by omega]
  exact ⟨z9, hall, hall.bounded hzb, fun j hj hne => by
      rw [show z9.regs j = z7.regs j by wram_simp [z9, r, hne], hhi7 j hj, hkr j hj hne],
    by simp [z9], hupd ▸ hwm' ▸ hzpack.write (by omega) hi hv1,
    fun a ha => (hwm' ▸ writeWord_outside (by omega) z.mem hi v ha).trans (hzout a ha)⟩

/-- `packInputCode C` packs `n` disjoint word-by-word inputs fitting in `w₁` bits into tight packed
bit-stream layout `[dstBase, dstBase + packedWords n w₁ w₂)` in at most `n * (189 * C + 33) + 3`
instructions while accessing only addresses `< L`. -/
theorem packInputCode_execBounded {C srcBase dstBase w₁ w₂ n L : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hL : L ≤ 2 ^ w₂)
    (hsrcL : srcBase + n ≤ L) (hdstL : dstBase + packedWords n w₁ w₂ ≤ L)
    (hdisj : srcBase + n ≤ dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ srcBase)
    {x : Data (packRegs C)} (hxb : x.Bounded w₂)
    (hsrc : x.regs (packSrcBaseReg C) = srcBase) (hdst : x.regs (packDstBaseReg C) = dstBase)
    (hw₁ : x.regs (packWidthReg C) = w₁) (hn : x.regs (packCountReg C) = n)
    (hin : ∀ i < n, Fits w₁ (x.mem (srcBase + i)))
    (hzero : ∀ k < packedWords n w₁ w₂, x.mem (dstBase + k) = 0) :
    ∃ y, ExecBounded w₂ L (packInputCode C) x y (n * (189 * C + 33) + 3) ∧
      y.Bounded w₂ ∧ PackedMem dstBase n w₁ w₂ (fun i => x.mem (srcBase + i)) y.mem ∧
      ∀ a, (a < dstBase ∨ dstBase + packedWords n w₁ w₂ ≤ a) → y.mem a = x.mem a := by
  have h0 : ExecBounded (B := .exact) w₂ L (.op (.const (packIdxReg C) 0)) x
      (x.set (packIdxReg C) 0) 1 := .const (fits_zero w₂)
  let I rem i z := rem + i = n ∧ packInputInv C srcBase dstBase w₁ w₂ n x i z
  have hinv0 : I n 0 (x.set (packIdxReg C) 0) := ⟨Nat.add_zero n, h0.bounded hxb,
    fun _ _ hne => Function.update_of_ne hne _ _, by simp,
    packedMem_congr_src (packedMem_zero (by omega) fun a ha1 ha2 => by
      simpa [Nat.add_sub_cancel' ha1] using hzero (a - dstBase) (by omega)) fun _ _ => rfl,
    fun _ _ => rfl⟩
  obtain ⟨y, hy, _, hiy⟩ := ExecBounded.loop_invariant_state_additive
    (cond := .lt (packIdxReg C) (packCountReg C)) (C := 0) (D := 63 * (3 * C) + 31)
    I (· + 1) (fun _ => 0)
    (fun s z ⟨hs, h⟩ => by simp [Cond.Holds, (h.2.1 _ (by simp) (by fin_index)).trans hn, h.2.2.1,
      show s = n by omega])
    (fun rem i z ⟨hs, h⟩ =>
      let ⟨z', hz', h'⟩ := packInputBody_execBounded hw₂ hC hL hsrcL hdstL hdisj (by omega) hxb
        hsrc hdst hw₁ hn (hin i (by omega)) h
      ⟨by simp [Cond.Holds, (h.2.1 _ (by simp) (by fin_index)).trans hn, h.2.2.1]; omega,
        z', hz'.mono (by omega), by omega, h'⟩) hinv0
  exact ⟨y, (h0.seq hy).mono (by ring_nf; omega), hiy.1,
    packedMem_congr_src hiy.2.2.2.1 fun i hi => by simp [hi], hiy.2.2.2.2⟩

end Cslib.WordRAM.WordSize

end
