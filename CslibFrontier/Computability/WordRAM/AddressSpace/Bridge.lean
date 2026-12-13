/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.Basic
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Flat and resizable single-address-space bridges

This module connects `Cslib.WordRAM.AddressSpace` to the repository's two single-memory word-RAM
models:

1. **Single-word growth equivalence**: `Cslib.WordRAM.AddressSpace.push?_iff_demonicGrow` matches
   existential `AddressSpace.push?` against `Cslib.WordRAM.Resizable.DemonicGrow` of size `1` under
   the sharp precondition that backing cells at indices `≥ frontier + 1` hold `0`.
2. **Flat single-memory bridge**: `Cslib.WordRAM.AddressSpace.compileFlat` compiles any flat
   `Cslib.WordRAM.Program B r` into a fixed-stride (`2` instructions per flat instruction) program
   over `Cslib.WordRAM.AddressSpace.flatSig`, using a length-`2 ^ w` fixed main address space
   `.mem`, a single-cell canonical fixed output address space `.out`, and an extra zero register
   `Fin.last r`. Forward simulation holds on register- and active-memory-bounded states with exact
   budget `2 * n` and no fit requirement on the initial output slot `outVal`; reverse simulation
   requires no boundedness assumption at all.
3. **Single-address-space resizable bridge**: `Cslib.WordRAM.AddressSpace.liftRCode` maps structured
   `Cslib.WordRAM.Resizable.RCode` programs with unchanged instruction count onto
   `Cslib.WordRAM.AddressSpace.singleResizableSig`.
   `Cslib.WordRAM.AddressSpace.rDemonicExec_to_codeExecPeak` transports `RDemonicExec`
   derivations (assuming `Data.Bounded w (ofRData w x)`, without requiring `Fits w x.frontier`)
   directly into `CodeExecPeak` at the identical step bound and peak frontier bound while preserving
   `Data.Bounded w`; `Cslib.WordRAM.AddressSpace.codeExecPeak_to_rDemonicExec` translates in reverse
   assuming address space cell width `w`, zeroed cells at or above the initial frontier, and a
   peak-frontier bound `L_peak` on the postcondition, preserving zeroed cells at or above the final
   frontier.

## Main definitions

* `Cslib.WordRAM.AddressSpace.liftSingleOp`: lift a single-memory `Cslib.WordRAM.Op` onto one
  writable address space of an arbitrary address space signature.
* `Cslib.WordRAM.AddressSpace.FlatPort`, `Cslib.WordRAM.AddressSpace.flatSig`,
  `Cslib.WordRAM.AddressSpace.flatStore`: two-port fixed read-write signature and canonical
  length-`2 ^ w` main / single-cell output address-space-store layout for flat word-RAM execution.
* `Cslib.WordRAM.AddressSpace.liftFlatData`, `Cslib.WordRAM.AddressSpace.liftFlatState`,
  `Cslib.WordRAM.AddressSpace.liftFlatOp`, `Cslib.WordRAM.AddressSpace.compileFlatInstr`,
  `Cslib.WordRAM.AddressSpace.compileFlat`: fixed-stride flat word-RAM translation into `flatSig`.
* `Cslib.WordRAM.AddressSpace.singleResizableSig`, `Cslib.WordRAM.AddressSpace.ofRData`,
  `Cslib.WordRAM.AddressSpace.toRData`, `Cslib.WordRAM.AddressSpace.liftResizableOp`,
  `Cslib.WordRAM.AddressSpace.liftRCode`: single-address-space resizable signature, state
  conversions, and program translation.

## Main results

* `Cslib.WordRAM.AddressSpace.push?_iff_demonicGrow`: sharp equivalence between `AddressSpace.push?`
  and single-word `Cslib.WordRAM.Resizable.DemonicGrow`.
* `Cslib.WordRAM.AddressSpace.liftFlatOp_eval`: exact single-operation evaluation agreement for
  `liftFlatOp` under minimal per-constructor fit preconditions.
* `Cslib.WordRAM.AddressSpace.executes_to_demonicHalts`,
  `Cslib.WordRAM.AddressSpace.demonicHalts_to_executes`,
  `Cslib.WordRAM.AddressSpace.executes_iff_demonicHalts`: two-way simulation between flat
  `Cslib.WordRAM.Executes` and `DemonicHalts` on `compileFlat`.
* `Cslib.WordRAM.AddressSpace.size_liftRCode`, `Cslib.WordRAM.AddressSpace.liftResizableOp_eval`,
  `Cslib.WordRAM.AddressSpace.rDemonicExec_to_codeExecPeak`,
  `Cslib.WordRAM.AddressSpace.codeExecPeak_to_rDemonicExec`: compiled-size preservation, sharp
  data-op agreement, and two-way peak-bounded structured simulation with `Cslib.WordRAM.Resizable`.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

namespace AddressSpace

/-! ## Single-word growth equivalence -/

/-- Pushing some fitting word onto `t` matches a single-word `Resizable.DemonicGrow` transition
whenever all backing cells at or above `t.frontier + 1` already hold `0`. -/
theorem push?_iff_demonicGrow {t t' : AddressSpace}
    (hz : ∀ a, t.frontier + 1 ≤ a → t.mem a = 0) :
    (∃ v, t.push? v = some t') ↔
      t'.width = t.width ∧ t'.frontier = t.frontier + 1 ∧
        Resizable.DemonicGrow t.width t.frontier 1 t.mem t'.mem := by
  constructor
  · rintro ⟨v, hpush⟩
    obtain ⟨hv, rfl⟩ := AddressSpace.push?_eq_some.mp hpush
    refine ⟨rfl, rfl, fun a ha => Function.update_of_ne ha.ne v t.mem, fun a hlo hhi => ?_,
      fun a ha => ?_⟩
    · obtain rfl : a = t.frontier := by omega
      simpa using hv
    · dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hz a ha
  · rintro ⟨hw, hf, hlt, hmid, hhi⟩
    refine ⟨t'.mem t.frontier, AddressSpace.push?_eq_some.mpr
      ⟨hmid t.frontier le_rfl (Nat.lt_succ_self _), ?_⟩⟩
    ext a
    · exact hw.symm
    · exact hf.symm
    · dsimp only
      rcases lt_trichotomy a t.frontier with h | rfl | h
      · simpa [Function.update_of_ne h.ne] using (hlt a h).symm
      · simp
      · rw [Function.update_of_ne h.ne', hz a h, hhi a h]

/-- Lift a single-memory `Cslib.WordRAM.Op` onto a writable address space `t` of signature `σ`. -/
@[expose] def liftSingleOp {ι : Type*} {σ : AddressSpaceSig ι} (t : ι)
    (ht : (σ t).canWrite = true) :
    WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d t a
  | .store a s => .store t ht a s

/-- Register-only `Cond.Holds` evaluation is independent of the backing memory function. -/
theorem cond_holds_congr_mem (c : Cond r) (regs : Fin r → ℕ) (mem : ℕ → ℕ) :
    c.Holds ⟨regs, fun _ => 0⟩ ↔ c.Holds ⟨regs, mem⟩ := by
  cases c <;> rfl

/-! ## Two-way bridge with flat `Cslib.WordRAM` -/

/-- Address space ports used to embed flat single-memory `Cslib.WordRAM` into
`Cslib.WordRAM.AddressSpace`. -/
inductive FlatPort where
  /-- Fixed-length random-access main memory bank. -/
  | mem
  /-- Single-cell fixed scalar output bank written immediately before halting. -/
  | out
  deriving DecidableEq

/-- Address space capability signature for the flat word-RAM bridge: fixed read-write main memory
and scalar output address spaces. -/
@[expose] def flatSig : AddressSpaceSig FlatPort
  | .mem => .readWrite .fixed
  | .out => .readWrite .fixed

/-- Build a `FlatPort` address space store holding backing memory `mem` of frontier `2 ^ w` on
`.mem` and a single canonical cell initialized to `outVal` on `.out` (zero-filled at indices `≥ 1`),
both with cell width `w`. -/
@[expose] def flatStore (w : ℕ) (mem : ℕ → ℕ) (outVal : ℕ) : AddressSpaceStore FlatPort
  | .mem => ⟨w, 2 ^ w, mem⟩
  | .out => AddressSpace.ofList w [outVal]

/-- Embed flat machine data into `flatSig` with a length-`2 ^ w` main address space, initial output
cell `outVal`, and trailing zero register `Fin.last r`. -/
@[expose] def liftFlatData (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) : Data FlatPort (r + 1) :=
  ⟨Fin.snoc x.regs 0, flatStore w x.mem outVal⟩

/-- Embed a flat execution state for `compileFlat`, doubling `pc` to match the two-instruction
stride per flat instruction. -/
@[expose] def liftFlatState (w : ℕ) (s : WordRAM.State r) (outVal : ℕ) : State FlatPort (r + 1) :=
  ⟨2 * s.pc, liftFlatData w s.data outVal⟩

/-- Lift a flat data instruction onto `.mem` of `flatSig`, leaving `Fin.last r` untouched. -/
@[expose] def liftFlatOp (o : WordRAM.Op B r) : Op flatSig B (r + 1) :=
  liftSingleOp .mem rfl (o.rename Fin.castSucc)

/-- Compile one flat instruction into a two-instruction `flatSig` block so every continuing and
halting step takes exactly two address-space-machine instructions and jump targets simply double. -/
@[expose] def compileFlatInstr : WordRAM.Instr B r → Program flatSig B (r + 1)
  | .op o => [.op (liftFlatOp o), .op (.copy (Fin.last r) (Fin.last r))]
  | .jump t => [.op (.copy (Fin.last r) (Fin.last r)), .jump (2 * t)]
  | .branch c t => [.op (.copy (Fin.last r) (Fin.last r)), .branch (c.rename Fin.castSucc) (2 * t)]
  | .halt i => [.op (.store .out rfl (Fin.last r) i.castSucc), .halt]
  | .rand dst src => [.rand dst.castSucc src.castSucc, .op (.copy (Fin.last r) (Fin.last r))]

/-- Compile a flat `Cslib.WordRAM.Program` into `flatSig` by concatenating two-instruction
blocks from `compileFlatInstr`. -/
@[expose] def compileFlat (p : WordRAM.Program B r) : Program flatSig B (r + 1) :=
  p.flatMap compileFlatInstr

private theorem compileFlat_getElem? (p : WordRAM.Program B r) (k j : ℕ) (hj : j < 2) :
    (compileFlat p)[2 * k + j]? = p[k]?.bind fun instr => (compileFlatInstr instr)[j]? := by
  have hlen : ∀ instr ∈ p, (compileFlatInstr instr).length = 2 := fun instr _ => by
    cases instr <;> rfl
  by_cases hk : k < p.length
  · rw [compileFlat, Nat.mul_comm 2 k,
      List.getElem?_flatMap_mul_add p compileFlatInstr 2 hlen hk hj,
      List.getElem?_eq_getElem hk, Option.bind_some]
  · have hge : (compileFlat p).length ≤ 2 * k + j := by
      simp only [compileFlat, List.length_flatMap]
      have hsum : (p.map fun instr => (compileFlatInstr instr).length).sum = 2 * p.length := by
        rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
          Nat.mul_comm]
      omega
    rw [List.getElem?_eq_none hge, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.bind_none]

private theorem liftFlatData_set (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) (d : Fin r) (v : ℕ) :
    (liftFlatData w x outVal).set d.castSucc v = liftFlatData w (x.set d v) outVal := by
  refine Data.ext (funext fun i => ?_) rfl
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [liftFlatData, Data.set, Function.update_of_ne (Fin.castSucc_ne_last d).symm]
  · rcases eq_or_ne j d with rfl | hjd
    · simp [liftFlatData, Data.set]
    · simp [liftFlatData, Data.set, Function.update_of_ne, hjd]

private theorem liftFlatData_write (w : ℕ) (x : WordRAM.Data r) (outVal a v : ℕ) :
    (liftFlatData w x outVal).setAddressSpace .mem ⟨w, 2 ^ w, Function.update x.mem a v⟩ =
      liftFlatData w (x.write a v) outVal :=
  Data.ext rfl (funext fun p => by cases p <;> rfl)

private theorem liftFlatData_nop (w : ℕ) (x : WordRAM.Data r) (outVal : ℕ) :
    (liftFlatData w x outVal).set (Fin.last r) ((liftFlatData w x outVal).regs (Fin.last r)) =
      liftFlatData w x outVal :=
  Data.ext (Function.update_eq_self _ _) rfl

private theorem flat_op_fits {w : ℕ} {o : WordRAM.Op B r} {x y : WordRAM.Data r}
    (hregs : ∀ i, Fits w (x.regs i)) (hmem : ∀ a < 2 ^ w, Fits w (x.mem a))
    (h : o.eval w x = some y) :
    (∀ i, Fits w (y.regs i)) ∧ ∀ a < 2 ^ w, Fits w (y.mem a) := by
  have set_ok {d : Fin r} {v : ℕ} (hv : Fits w v) :
      (∀ i, Fits w ((x.set d v).regs i)) ∧ ∀ a < 2 ^ w, Fits w ((x.set d v).mem a) :=
    ⟨fun i => by
      by_cases hid : i = d
      · simpa [hid] using hv
      · simpa [Function.update_of_ne hid] using hregs i, hmem⟩
  match o, h with
  | .const d v, h =>
    obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp h
    exact set_ok hv
  | .copy d s, rfl => exact set_ok (hregs s)
  | .alu f d args, h =>
    obtain ⟨_, -, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp h
    exact set_ok hv
  | .load d a, rfl => exact set_ok (hmem _ (hregs a))
  | .store a s, rfl =>
    exact ⟨hregs, fun b hb => by
      by_cases hba : b = x.regs a
      · simpa [hba] using hregs s
      · simpa [Function.update_of_ne hba] using hmem b hb⟩

/-- Exact single-operation agreement between `liftFlatOp` and `Cslib.WordRAM.Op.eval` under the
minimal per-constructor `w`-bit fit condition on the operand registers and accessed memory cell. -/
theorem liftFlatOp_eval {w outVal : ℕ} {o : WordRAM.Op B r} {x : WordRAM.Data r}
    (hfit : match o with
      | .load _ a => Fits w (x.regs a) ∧ Fits w (x.mem (x.regs a))
      | .store a s => Fits w (x.regs a) ∧ Fits w (x.regs s)
      | _ => True) :
    (liftFlatOp o).eval w (liftFlatData w x outVal) =
      (o.eval w x).map fun y => liftFlatData w y outVal := by
  have put_eq (d : Fin r) (v : ℕ) :
      (liftFlatData w x outVal).put w d.castSucc v =
        (x.put w d v).map fun y => liftFlatData w y outVal := by
    unfold Data.put WordRAM.Data.put
    split_ifs <;> simp [liftFlatData_set]
  cases o with
  | const d v => exact put_eq d v
  | copy d s =>
    simpa [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatData,
      Fin.snoc_castSucc] using congrArg some (liftFlatData_set w x outVal d (x.regs s))
  | alu f d args =>
    simp only [Op.eval, WordRAM.Op.eval_alu, liftFlatOp, liftSingleOp, WordRAM.Op.rename]
    have hargs : (liftFlatData w x outVal).regs ∘ (Fin.castSucc ∘ args) = x.regs ∘ args := by
      funext k
      simp [liftFlatData]
    rw [hargs]
    cases B.interp w f (x.regs ∘ args) with
    | none => rfl
    | some v => exact put_eq d v
  | load d a =>
    have ha : x.regs a < 2 ^ w := hfit.1
    have hr : ((liftFlatData w x outVal).addressSpaces .mem).read?
        ((liftFlatData w x outVal).regs a.castSucc) = some (x.mem (x.regs a)) := by
      simp [liftFlatData, flatStore, AddressSpace.read?, ha]
    dsimp only [liftFlatOp, liftSingleOp, WordRAM.Op.rename, Op.eval]
    rw [hr, Option.bind_some, put_eq, WordRAM.Op.eval_load,
      WordRAM.Data.put_of_fits hfit.2]
  | store a s =>
    have ha : x.regs a < 2 ^ w := hfit.1
    have hs : Fits w (x.regs s) := hfit.2
    simpa [Op.eval, liftFlatOp, liftSingleOp, WordRAM.Op.rename, liftFlatData, flatStore,
      AddressSpace.write?, ha, hs] using liftFlatData_write w x outVal (x.regs a) (x.regs s)

private theorem liftFlatOp_eval_eq_some {w outVal : ℕ} {o : WordRAM.Op B r} {x : WordRAM.Data r}
    {y' : Data FlatPort (r + 1)}
    (h : (liftFlatOp o).eval w (liftFlatData w x outVal) = some y') :
    ∃ y, o.eval w x = some y ∧ y' = liftFlatData w y outVal := by
  have hev := liftFlatOp_eval (w := w) (outVal := outVal) (o := o) (x := x) <| by
    match o, h with
    | .const .., _ | .copy .., _ | .alu .., _ => trivial
    | .load _ _, h =>
      obtain ⟨_, hr, hput⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, rfl⟩ := AddressSpace.read?_eq_some.mp hr
      simpa [Fits, liftFlatData, flatStore] using And.intro ha (Data.put_eq_some.mp hput).1
    | .store _ _, h =>
      obtain ⟨_, hw, -⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ha, hv, -⟩ := AddressSpace.write?_eq_some.mp hw
      simpa [Fits, liftFlatData, flatStore] using And.intro ha hv
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp (hev.symm.trans h)
  exact ⟨y, hy, rfl⟩

private theorem compileFlat_next_sound {w outVal : ℕ} {p : WordRAM.Program B r}
    {s s' : WordRAM.State r}
    (hregs : ∀ i, Fits w (s.data.regs i)) (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a))
    (hstep : WordRAM.Next w p s s') :
    (∀ {post b}, DemonicHalts w (compileFlat p) (liftFlatState w s' outVal) post b →
      DemonicHalts w (compileFlat p) (liftFlatState w s outVal) post (b + 2)) ∧
    (∀ i, Fits w (s'.data.regs i)) ∧ ∀ a < 2 ^ w, Fits w (s'.data.mem a) := by
  have heven := compileFlat_getElem? p s.pc 0 (by decide)
  have hodd := compileFlat_getElem? p s.pc 1 (by decide)
  cases hi : p[s.pc]? with
  | none => simp [WordRAM.Next, WordRAM.step, hi] at hstep
  | some instr =>
    simp only [Nat.add_zero, hi] at heven
    rw [hi] at hodd
    cases instr with
    | op o =>
      cases ho : o.eval w s.data with
      | none => simp [WordRAM.Next, WordRAM.step, hi, ho] at hstep
      | some y =>
        simp only [WordRAM.Next, WordRAM.step, hi, ho, WordRAM.Outcome.next.injEq] at hstep
        subst hstep
        have ho' := liftFlatOp_eval (w := w) (o := o) (x := s.data) (outVal := outVal)
          (match o with
          | .load _ a => ⟨hregs a, hmem _ (hregs a)⟩
          | .store a s => ⟨hregs a, hregs s⟩
          | .const .. | .copy .. | .alu .. => trivial)
        rw [ho, Option.map_some] at ho'
        exact ⟨fun hcont => .op heven ho' (.op hodd rfl (by
          simpa [liftFlatState, liftFlatData_nop, Nat.mul_add] using hcont)),
          flat_op_fits hregs hmem ho⟩
    | jump t =>
      simp only [WordRAM.Next, WordRAM.step, hi, WordRAM.Outcome.next.injEq] at hstep
      subst hstep
      exact ⟨fun hcont => .op heven rfl (.jump hodd (by
        simpa [liftFlatState, liftFlatData_nop] using hcont)), hregs, hmem⟩
    | branch c t =>
      simp only [WordRAM.Next, WordRAM.step, hi, WordRAM.Outcome.next.injEq] at hstep
      subst hstep
      refine ⟨fun hcont => .op heven rfl (.branch hodd ?_), hregs, hmem⟩
      simp only [liftFlatState, liftFlatData_nop]
      by_cases hc : c.Holds s.data <;>
        simpa [liftFlatState, liftFlatData, Cond.holds_rename, WordRAM.Data.comap,
          Function.comp_def, cond_holds_congr_mem (mem := s.data.mem), hc, Nat.mul_add] using hcont
    | halt _ | rand _ _ => simp [WordRAM.Next, WordRAM.step, hi] at hstep

private theorem compileFlat_halt_sound {w v outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hhalt : WordRAM.step w p s = .halt v) :
    DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) 2 := by
  cases hi : p[s.pc]? with
  | none => simp [WordRAM.step, hi] at hhalt
  | some instr =>
    cases instr with
    | halt i =>
      obtain rfl : s.data.regs i = v := by simpa [WordRAM.step, hi] using hhalt
      have heven := compileFlat_getElem? p s.pc 0 (by decide)
      have hodd := compileFlat_getElem? p s.pc 1 (by decide)
      simp only [Nat.add_zero, hi] at heven
      rw [hi] at hodd
      exact .op (x := (liftFlatData w s.data outVal).setAddressSpace .out
        ⟨w, 1, Function.update (AddressSpace.ofList w [outVal]).mem 0 (s.data.regs i)⟩) heven
        (by simp [Op.eval, liftFlatState, liftFlatData, flatStore, AddressSpace.ofList,
          AddressSpace.write?, hregs i])
        (.halt hodd (by simp [Data.setAddressSpace, AddressSpace.read?]))
    | op o =>
      cases ho : o.eval w s.data <;> simp [WordRAM.step, hi, ho] at hhalt
    | jump _ | branch _ _ | rand _ _ => simp [WordRAM.step, hi] at hhalt

/-- Forward simulation from flat `Cslib.WordRAM.Executes` to `DemonicHalts` on `compileFlat` with
exact step budget `2 * n`. Requires registers and memory cells at addresses below `2 ^ w` to fit
in `w` bits, with no fit requirement on `outVal` or cells at or above `2 ^ w`. -/
theorem executes_to_demonicHalts {w v n outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a)) (h : WordRAM.Executes w p s v n) :
    DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) (2 * n) := by
  obtain ⟨t, m, hr, hhalt, rfl⟩ := h
  have aux : ∀ {m : ℕ} {t : WordRAM.State r}, WordRAM.Runs w p s t m →
      (∀ {post b}, DemonicHalts w (compileFlat p) (liftFlatState w t outVal) post b →
        DemonicHalts w (compileFlat p) (liftFlatState w s outVal) post (b + 2 * m)) ∧
      (∀ i, Fits w (t.data.regs i)) ∧ ∀ a < 2 ^ w, Fits w (t.data.mem a) := by
    intro m t hr
    induction hr with
    | refl => exact ⟨fun hc => hc, hregs, hmem⟩
    | tail _ _ _ _ hstep ih =>
      obtain ⟨hlift, hr', hm'⟩ := ih
      obtain ⟨hnext, hr'', hm''⟩ := compileFlat_next_sound hr' hm' hstep
      exact ⟨fun hc => (hlift (hnext hc)).mono (fun _ _ h => h) (by omega), hr'', hm''⟩
  obtain ⟨hlift, hrt, _⟩ := aux hr
  simpa [Nat.mul_add, Nat.add_comm] using hlift (compileFlat_halt_sound hrt hhalt)

private theorem compileFlat_second_inv {w b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} {instr : WordRAM.Instr B r} {o : Op flatSig B (r + 1)}
    {x₁ : Data FlatPort (r + 1)} {post : AddressSpaceStore FlatPort → Prop}
    (hi : p[s.pc]? = some instr) (hpc : (compileFlatInstr instr)[0]? = some (.op o))
    (heval : o.eval w (liftFlatData w s.data outVal) = some x₁)
    (h1 : DemonicHalts w (compileFlat p) ⟨2 * s.pc + 1, x₁⟩ post b) :
    (∃ v, 1 ≤ b ∧ WordRAM.step w p s = .halt v ∧ Fits w v ∧
      post (Function.update (flatStore w s.data.mem outVal) .out
        ⟨w, 1, Function.update (AddressSpace.ofList w [outVal]).mem 0 v⟩)) ∨
    ∃ s' b', b = b' + 1 ∧ WordRAM.Next w p s s' ∧
      DemonicHalts w (compileFlat p) (liftFlatState w s' outVal) post b' := by
  have hodd := compileFlat_getElem? p s.pc 1 (by decide)
  rw [hi] at hodd
  cases instr <;> cases h1 <;>
    simp only [hodd, compileFlatInstr, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some, Option.some.injEq, Instr.op.injEq, Instr.jump.injEq, Instr.branch.injEq,
      reduceCtorEq] at hpc ‹(compileFlat p)[2 * s.pc + 1]? = _›
  · rename_i o₀ _ _ _ heval2 h2 hpc2
    subst hpc hpc2
    obtain ⟨y, hy, rfl⟩ := liftFlatOp_eval_eq_some heval
    cases heval2
    exact Or.inr ⟨⟨s.pc + 1, y⟩, _, rfl, WordRAM.step_op hi hy,
      by simpa [liftFlatState, liftFlatData_nop, Nat.mul_add] using h2⟩
  · rename_i t _ _ h2 hpc2
    subst hpc hpc2
    cases heval
    exact Or.inr ⟨⟨t, s.data⟩, _, rfl, WordRAM.step_jump hi,
      by simpa [liftFlatState, liftFlatData_nop] using h2⟩
  · rename_i c t _ _ _ h2 hpc2
    obtain ⟨rfl, rfl, rfl⟩ := And.intro hpc hpc2
    cases heval
    exact Or.inr ⟨⟨if c.Holds s.data then t else s.pc + 1, s.data⟩, _, rfl,
      WordRAM.step_branch hi, by
        rw [liftFlatData_nop] at h2
        by_cases hc : c.Holds s.data <;>
          simpa [liftFlatState, liftFlatData, Cond.holds_rename, WordRAM.Data.comap,
            Function.comp_def, cond_holds_congr_mem (mem := s.data.mem), hc, Nat.mul_add] using h2⟩
  · rename_i i _ hp _
    subst hpc
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    obtain ⟨-, hfit, rfl⟩ := AddressSpace.write?_eq_some.mp hw
    exact Or.inl ⟨s.data.regs i, Nat.succ_pos _, WordRAM.step_halt hi,
      by simpa [liftFlatData, flatStore, AddressSpace.ofList] using hfit,
      by simpa [liftFlatData, flatStore, AddressSpace.ofList, Data.setAddressSpace] using hp⟩

/-- Reverse simulation from `DemonicHalts` on `compileFlat` back to flat `Cslib.WordRAM.Executes`.
Requires no boundedness assumption on the initial state and also certifies that the output fits in
`w` bits. -/
theorem demonicHalts_to_executes {w v b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r}
    (h : DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
      (fun fin => (fin .out).read? 0 = some v) b) :
    ∃ n, 2 * n ≤ b ∧ WordRAM.Executes w p s v n ∧ Fits w v := by
  induction b using Nat.strong_induction_on generalizing s with
  | _ b ih =>
    have heven := compileFlat_getElem? p s.pc 0 (by decide)
    cases h with
    | halt hpc | grow hpc | jump hpc | branch hpc =>
      cases hi : p[s.pc]? with
      | none => simp_all [liftFlatState]
      | some instr => cases instr <;> simp_all [liftFlatState, compileFlatInstr]
    | op hpc heval h1 =>
      cases hi : p[s.pc]? with
      | none => simp_all [liftFlatState]
      | some instr =>
        simp only [Nat.add_zero, hi, Option.bind_some] at heven
        rw [liftFlatState, heven] at hpc
        rcases compileFlat_second_inv hi hpc heval h1 with
          ⟨u, hb, hhalt, hfit, hp⟩ | ⟨s', b', rfl, hstep, hnext⟩
        · obtain rfl : u = v := by simpa [AddressSpace.read?] using hp
          exact ⟨1, by omega, .halt hhalt, hfit⟩
        · obtain ⟨n, hn, hex, hfit⟩ := ih b' (by omega) hnext
          exact ⟨n + 1, by omega, hex.head hstep, hfit⟩

/-- Exact two-way halting equivalence between flat `Cslib.WordRAM.Executes` within `b / 2` steps
and `DemonicHalts` on `compileFlat` within budget `b`. -/
theorem executes_iff_demonicHalts {w v b outVal : ℕ} {p : WordRAM.Program B r}
    {s : WordRAM.State r} (hregs : ∀ i, Fits w (s.data.regs i))
    (hmem : ∀ a < 2 ^ w, Fits w (s.data.mem a)) :
    (∃ n, 2 * n ≤ b ∧ WordRAM.Executes w p s v n) ↔
      DemonicHalts w (compileFlat p) (liftFlatState w s outVal)
        (fun fin => (fin .out).read? 0 = some v) b :=
  ⟨fun ⟨_, hle, hex⟩ => (executes_to_demonicHalts hregs hmem hex).mono (fun _ _ h => h) hle,
    fun h =>
      let ⟨n, hle, hex, _⟩ := demonicHalts_to_executes h
      ⟨n, hle, hex⟩⟩

/-! ## Two-way bridge with `Cslib.WordRAM.Resizable` -/

/-- Single-address-space full-resizability signature hosting `Cslib.WordRAM.Resizable`. -/
@[expose] def singleResizableSig : AddressSpaceSig Unit := fun _ => .readWrite .full

/-- Embed `Cslib.WordRAM.Resizable.RData r` into `Data Unit r` with address space cell width `w`. -/
@[expose] def ofRData (w : ℕ) (x : Resizable.RData r) : Data Unit r :=
  ⟨x.regs, fun _ => ⟨w, x.frontier, x.mem⟩⟩

/-- Transport `Resizable.RData.Bounded w` across the single-address-space embedding `ofRData`. -/
theorem ofRData_bounded {w : ℕ} {x : Resizable.RData r} (hx : x.Bounded w) :
    (ofRData w x).Bounded w :=
  ⟨hx.regs_fits, fun () => ⟨fun a _ => hx.mem_fits a, fun _ => hx.zero_above⟩⟩

/-- Project `Data Unit r` back to `Cslib.WordRAM.Resizable.RData r`, dropping the address space
width. -/
@[expose] def toRData (x : Data Unit r) : Resizable.RData r :=
  ⟨x.regs, (x.addressSpaces ()).mem, (x.addressSpaces ()).frontier⟩

/-- Lift a `Cslib.WordRAM.Op` onto the sole address space of `singleResizableSig`. -/
@[expose] def liftResizableOp : WordRAM.Op B r → Op singleResizableSig B r :=
  liftSingleOp () rfl

/-- Translate structured `Cslib.WordRAM.Resizable.RCode` into `Code singleResizableSig B r`. -/
@[expose] def liftRCode : Resizable.RCode B r → Code singleResizableSig B r
  | .skip => .skip
  | .op o => .op (liftResizableOp o)
  | .seq c₁ c₂ => .seq (liftRCode c₁) (liftRCode c₂)
  | .branch c pos neg => .branch c (liftRCode pos) (liftRCode neg)
  | .loop c body => .loop c (liftRCode body)
  | .loopUntil c body => .loopUntil c (liftRCode body)
  | .rand dst src => .rand dst src
  | .grow dst => .grow dst () rfl
  | .shrink => .op (.shrink () rfl)

/-- Translating a structured resizable program preserves its compiled instruction count. -/
@[simp]
theorem size_liftRCode (c : Resizable.RCode B r) : (liftRCode c).size = c.size := by
  induction c <;> simp_all [liftRCode, Cslib.Program.Code.size]

/-- Translating a structured resizable program preserves whether it reads the CPU register width. -/
@[simp]
theorem readsWidth_liftRCode (c : Resizable.RCode B r) :
    (liftRCode c).ReadsWidth ↔ c.ReadsWidth := by
  induction c with
  | op o =>
    cases o <;> simp [liftRCode, liftResizableOp, liftSingleOp, Code.ReadsWidth, Atom.ReadsWidth,
      Op.ReadsWidth, Resizable.RCode.ReadsWidth, WordRAM.Op.ReadsWidth]
  | _ => simp_all [liftRCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth,
      Resizable.RCode.ReadsWidth, or_and_right, exists_or]

private theorem ofRData_setAddressSpace (w : ℕ) (x : Resizable.RData r) (f : ℕ) (m : ℕ → ℕ) :
    (ofRData w x).setAddressSpace () ⟨w, f, m⟩ = ofRData w ⟨x.regs, m, f⟩ :=
  Data.ext rfl (funext fun () => rfl)

/-- Embedding `toRData x` back at width `w` recovers `x` whenever its address space has width `w`.
-/
theorem ofRData_toRData {w : ℕ} {x : Data Unit r} (hw : (x.addressSpaces ()).width = w) :
    ofRData w (toRData x) = x :=
  Data.ext rfl (funext fun () => AddressSpace.ext hw.symm rfl rfl)

/-- Exact data-instruction agreement between `liftResizableOp` and `Resizable.evalResizable` under
the minimal per-constructor `w`-bit fit condition for in-bounds memory accesses. -/
theorem liftResizableOp_eval {w : ℕ} {o : WordRAM.Op B r} {x : Resizable.RData r}
    (hfit : match o with
      | .load _ a => x.regs a < x.frontier → Fits w (x.mem (x.regs a))
      | .store a s => x.regs a < x.frontier → Fits w (x.regs s)
      | _ => True) :
    (liftResizableOp o).eval w (ofRData w x) =
      (Resizable.evalResizable w o x).map (ofRData w) := by
  have put_eq (d : Fin r) (v : ℕ) :
      (ofRData w x).put w d v = (x.put w d v).map (ofRData w) := by
    unfold Data.put Resizable.RData.put
    split_ifs <;> rfl
  cases o with
  | const d v => exact put_eq d v
  | copy d s => rfl
  | alu f d args =>
    simp only [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, bind, ofRData]
    cases B.interp w f (x.regs ∘ args) with
    | none => rfl
    | some v => exact put_eq d v
  | load d a =>
    by_cases ha : x.regs a < x.frontier <;>
      simp [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        AddressSpace.read?, ha, Data.put, hfit, Resizable.RData.set, Data.set]
  | store a s =>
    by_cases ha : x.regs a < x.frontier
    · simpa [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        AddressSpace.write?, ha, hfit ha, Resizable.RData.write] using
        ofRData_setAddressSpace w x x.frontier _
    · simp [Op.eval, liftResizableOp, liftSingleOp, Resizable.evalResizable, ofRData,
        AddressSpace.write?, ha]

/-- Specialization of `liftResizableOp_eval` for `w`-bounded embedded states `ofRData w x`. -/
theorem liftResizableOp_eval_bounded {w : ℕ} {o : WordRAM.Op B r} {x : Resizable.RData r}
    (hx : (ofRData w x).Bounded w) :
    (liftResizableOp o).eval w (ofRData w x) =
      (Resizable.evalResizable w o x).map (ofRData w) :=
  liftResizableOp_eval (match o with
    | .load _ _ => fun ha => (hx.2 ()).1 _ ha
    | .store _ s => fun _ => hx.1 s
    | .const .. | .copy .. | .alu .. => trivial)

/-- Evaluating `Op.shrink` on `ofRData w x` clears and drops the top word when `1 ≤ x.frontier`. -/
theorem eval_shrink_ofRData {w : ℕ} {x : Resizable.RData r} (hpos : 1 ≤ x.frontier) :
    (Op.shrink (σ := singleResizableSig) (B := B) (r := r) () rfl).eval w (ofRData w x) =
      some (ofRData w ⟨x.regs, clear x.mem (x.frontier - 1) 1, x.frontier - 1⟩) := by
  simpa [Op.eval, ofRData, AddressSpace.pop?, hpos, clear_succ, clear_zero] using
    ofRData_setAddressSpace w x (x.frontier - 1) (Function.update x.mem (x.frontier - 1) 0)

private theorem liftResizableOp_eval_eq_some {w : ℕ} {o : WordRAM.Op B r} {x y : Data Unit r}
    (hz : ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0)
    (h : (liftResizableOp o).eval w x = some y) :
    Resizable.evalResizable w o (toRData x) = some (toRData y) ∧
      (y.addressSpaces ()).width = (x.addressSpaces ()).width ∧
      ∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0 := by
  match o, h with
  | .const d v, h =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp h
    exact ⟨Resizable.RData.put_of_fits hv, rfl, hz⟩
  | .copy _ _, rfl => exact ⟨rfl, rfl, hz⟩
  | .alu f d args, h =>
    obtain ⟨v, hv, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hput
    exact ⟨Option.bind_eq_some_iff.mpr ⟨v, hv, Resizable.RData.put_of_fits hf⟩, rfl, hz⟩
  | .load _ _, h =>
    obtain ⟨_, hr, hput⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ha, rfl⟩ := AddressSpace.read?_eq_some.mp hr
    obtain ⟨-, rfl⟩ := Data.put_eq_some.mp hput
    exact ⟨by simp [Resizable.evalResizable, toRData, ha, Resizable.RData.set, Data.set], rfl, hz⟩
  | .store _ _, h =>
    obtain ⟨_, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha, -, rfl⟩ := AddressSpace.write?_eq_some.mp hw
    refine ⟨by simp [Resizable.evalResizable, toRData, ha, Resizable.RData.write,
        Data.setAddressSpace],
      by simp [Data.setAddressSpace], fun b hb => ?_⟩
    simp only [Data.setAddressSpace, Function.update_self] at hb ⊢
    rw [Function.update_of_ne (by omega), hz b hb]

private theorem rDemonicExec_join {w L_peak n₂ : ℕ} {c₂ : Resizable.RCode B r}
    {Q P : Resizable.RData r → Prop}
    (ih₂ : ∀ y, Q y → (ofRData w y).Bounded w → CodeExecPeak w (liftRCode c₂) (ofRData w y)
      (fun z peak₂ =>
        P (toRData z) ∧ (z.addressSpaces ()).width = w ∧ peak₂ () ≤ L_peak ∧ z.Bounded w) n₂)
    (y : Data Unit r) (peak₁ : Unit → ℕ)
    (hy : Q (toRData y) ∧ (y.addressSpaces ()).width = w ∧ peak₁ () ≤ L_peak ∧ y.Bounded w) :
    CodeExecPeak w (liftRCode c₂) y (fun z peak₂ => P (toRData z) ∧ (z.addressSpaces ()).width = w ∧
      max (peak₁ ()) (peak₂ ()) ≤ L_peak ∧ z.Bounded w) n₂ := by
  obtain ⟨hq, hw, hp₁, hby⟩ := hy
  rw [← ofRData_toRData hw] at hby ⊢
  exact (ih₂ _ hq hby).mono
    (fun _ _ ⟨hz, hzw, hp₂, hbz⟩ => ⟨hz, hzw, Nat.max_le.mpr ⟨hp₁, hp₂⟩, hbz⟩) le_rfl

/-- Transport any `Cslib.WordRAM.Resizable.RDemonicExec` derivation into `CodeExecPeak`
on `singleResizableSig` with the identical step bound and peak frontier bound, preserving
`y.Bounded w`. Compose with `CodeExecPeak.program_halts` to obtain `DemonicHaltsPeak`. Requires
`(ofRData w x).Bounded w`, without assuming `Fits w x.frontier`. -/
theorem rDemonicExec_to_codeExecPeak {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x : Resizable.RData r} {post : Resizable.RData r → Prop}
    (hx : (ofRData w x).Bounded w)
    (h : Resizable.RDemonicExec w L_peak c x n post) :
    CodeExecPeak w (liftRCode c) (ofRData w x)
      (fun y peak =>
        post (toRData y) ∧ (y.addressSpaces ()).width = w ∧ peak () ≤ L_peak ∧ y.Bounded w)
      n := by
  induction h with
  | skip hL hp => exact .skip ⟨hp, rfl, hL, hx⟩
  | @op o x y _ hL he hp =>
    have he' := (liftResizableOp_eval_bounded hx).trans (congrArg (Option.map (ofRData w)) he)
    exact .op he' ⟨hp, rfl, hL, Op.eval_bounded hx he'⟩
  | @grow dst x _ hL hfit hp =>
    refine .grow hfit fun v t' hpush => ?_
    obtain ⟨hwt, hft, hgrow⟩ :=
      (push?_iff_demonicGrow (fun a ha => (hx.2 ()).2 a (by omega))).mp ⟨v, hpush⟩
    have hbt := (hx.2 ()).push? hpush
    refine ⟨by simpa [toRData, ofRData, Data.set, Data.setAddressSpace, hft] using hp t'.mem hgrow,
      by simpa [ofRData, Data.set, Data.setAddressSpace] using hwt,
      by simpa [ofRData, Data.set, Data.setAddressSpace, hft] using hL, fun i => ?_, fun () => ?_⟩
    · rcases eq_or_ne i dst with rfl | hid
      · simpa [ofRData, Data.set] using hfit.of_le (Nat.le_succ _)
      · simpa [ofRData, Data.set, Data.setAddressSpace, Function.update_of_ne hid] using hx.1 i
    · simpa [Data.set, Data.setAddressSpace] using hbt
  | @shrink x _ hL hpos hp =>
    have he' := eval_shrink_ofRData (B := B) (w := w) hpos
    exact .op he' ⟨hp, rfl, hL, Op.eval_bounded hx he'⟩
  | seq _ _ ih₁ ih₂ =>
    exact (ih₁ hx).seq (rDemonicExec_join fun y hy hby => ih₂ y hy hby)
  | branch_pos hc _ ih =>
    exact .branch_pos ((cond_holds_congr_mem ..).mpr hc) (ih hx)
  | branch_neg hc _ ih =>
    exact .branch_neg (mt (cond_holds_congr_mem ..).mp hc) (ih hx)
  | loop_exit hL hc hp =>
    exact .loop_exit (mt (cond_holds_congr_mem ..).mp hc) ⟨hp, rfl, hL, hx⟩
  | @loop_iter cond body _ _ _ _ P hc _ _ ihb ihl =>
    refine (CodeExecPeak.loop_iter
      (post := fun y peak => P (toRData y) ∧ (y.addressSpaces ()).width = w ∧ peak () ≤ L_peak ∧
        y.Bounded w)
      ((cond_holds_congr_mem cond _ _).mpr hc) (ihb hx)
      (rDemonicExec_join (c₂ := .loop cond body) fun y hy hby => ihl y hy hby)).mono
      (fun _ _ h => h) (by omega)
  | loopUntil_exit hL hc hp =>
    exact .loopUntil_exit ((cond_holds_congr_mem ..).mpr hc) ⟨hp, rfl, hL, hx⟩
  | @loopUntil_iter cond body _ _ _ _ P hc _ _ ihb ihl =>
    refine (CodeExecPeak.loopUntil_iter
      (post := fun y peak => P (toRData y) ∧ (y.addressSpaces ()).width = w ∧ peak () ≤ L_peak ∧
        y.Bounded w)
      (mt (cond_holds_congr_mem cond _ _).mp hc) (ihb hx)
      (rDemonicExec_join (c₂ := .loopUntil cond body) fun y hy hby => ihl y hy hby)).mono
      (fun _ _ h => h) (by omega)
  | mono _ hT hPQ ih =>
    exact (ih hx).mono (fun _ _ ⟨hp, hw, hpk, hby⟩ => ⟨hPQ _ hp, hw, hpk, hby⟩) hT

private theorem codeExecPeak_join {w L_peak n₂ : ℕ} {c₂ : Resizable.RCode B r}
    {mid post : Data Unit r → (Unit → ℕ) → Prop}
    (hpeak : ∀ y peak, post y peak → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) → peak () ≤ L_peak)
    (ih₂ : ∀ (y : Data Unit r) (peak₁ : Unit → ℕ), mid y peak₁ → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) →
      (∀ (z : Data Unit r) (peak₂ : Unit → ℕ),
        post z (fun t => max (peak₁ t) (peak₂ t)) → (z.addressSpaces ()).width = w →
        (∀ a, (z.addressSpaces ()).frontier ≤ a → (z.addressSpaces ()).mem a = 0) →
        peak₂ () ≤ L_peak) →
      Resizable.RDemonicExec w L_peak c₂ (toRData y) n₂ fun z =>
        (∃ peak₂ : Unit → ℕ, post (ofRData w z) (fun t => max (peak₁ t) (peak₂ t))) ∧
          ∀ a, z.frontier ≤ a → z.mem a = 0) :
    (∀ y peak₁, mid y peak₁ → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) →
      peak₁ () ≤ L_peak) ∧
      ∀ y, (∃ peak₁, mid (ofRData w y) peak₁) ∧ (∀ a, y.frontier ≤ a → y.mem a = 0) →
        Resizable.RDemonicExec w L_peak c₂ y n₂ fun z =>
          (∃ peak, post (ofRData w z) peak) ∧ ∀ a, z.frontier ≤ a → z.mem a = 0 := by
  have step (y : Data Unit r) (peak₁ : Unit → ℕ) (hy : mid y peak₁)
      (hwy : (y.addressSpaces ()).width = w)
      (hzy : ∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) :=
    ih₂ y peak₁ hy hwy hzy fun z peak₂ hz' hwz hzz => (Nat.max_le.mp (hpeak z _ hz' hwz hzz)).2
  refine ⟨fun y peak₁ hy hwy hzy => ?_, fun y ⟨⟨peak₁, hy⟩, hzy⟩ => ?_⟩
  · obtain ⟨z, ⟨⟨peak₂, hz'⟩, hzz⟩, _⟩ := (step y peak₁ hy hwy hzy).exists_post_frontier_le
    exact (Nat.max_le.mp (hpeak (ofRData w z) _ hz' rfl hzz)).1
  · exact (step (ofRData w y) peak₁ hy rfl hzy).mono le_rfl fun _ ⟨⟨_, hp⟩, hzz⟩ => ⟨⟨_, hp⟩, hzz⟩

private theorem codeExecPeak_grow_inv {w L_peak : ℕ} {dst : Fin r} {x : Data Unit r}
    {post : Data Unit r → (Unit → ℕ) → Prop} (hw : (x.addressSpaces ()).width = w)
    (hz : ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0)
    (hpeak : ∀ y peak, post y peak → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) → peak () ≤ L_peak)
    (hfit : Fits w ((x.addressSpaces ()).frontier + 1))
    (hp : ∀ v t', (x.addressSpaces ()).push? v = some t' →
      let y := (x.setAddressSpace () t').set dst (x.addressSpaces ()).frontier
      post y (fun i => (y.addressSpaces i).frontier)) :
    Resizable.RDemonicExec (B := B) w L_peak (.grow dst) (toRData x) 1 fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 := by
  have hL : (x.addressSpaces ()).frontier + 1 ≤ L_peak := by
    refine hpeak _ _ (hp 0 _ (AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩))
      (by simpa [Data.set, Data.setAddressSpace] using hw) fun a ha => ?_
    simp only [Data.set, Data.setAddressSpace, Function.update_self] at ha ⊢
    rw [Function.update_of_ne (by omega), hz a (by omega)]
  refine .grow hL hfit fun mem' hgrow =>
    ⟨⟨fun _ => (x.addressSpaces ()).frontier + 1, ?_⟩, hgrow.2.2⟩
  let t' : AddressSpace := ⟨w, (x.addressSpaces ()).frontier + 1, mem'⟩
  obtain ⟨v, hpush⟩ := (push?_iff_demonicGrow (t := x.addressSpaces ()) (t' := t')
    fun a ha => hz a (by omega)).mpr ⟨hw.symm, rfl, hw.symm ▸ hgrow⟩
  have hy := ofRData_toRData (w := w)
    (x := (x.setAddressSpace () t').set dst (x.addressSpaces ()).frontier)
    (by simp [Data.set, Data.setAddressSpace, t'])
  simpa only [toRData, Data.set, Data.setAddressSpace, t', Function.update_self] using
    hy ▸ hp v t' hpush

private theorem codeExecPeak_to_rDemonicExec_aux {w L_peak n : ℕ} {c₀ : Code singleResizableSig B r}
    {x : Data Unit r} {post : Data Unit r → (Unit → ℕ) → Prop}
    (h : CodeExecPeak w c₀ x post n) {c : Resizable.RCode B r} (hc : c₀ = liftRCode c)
    (hw : (x.addressSpaces ()).width = w)
    (hz : ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0)
    (hpeak : ∀ y peak, post y peak → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) →
      peak () ≤ L_peak) :
    Resizable.RDemonicExec w L_peak c (toRData x) n fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 := by
  induction h generalizing c with
  | skip hp =>
    cases c <;> cases hc
    exact .skip (hpeak _ _ hp hw hz) ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | @op _ x₁ _ _ heval hp =>
    cases c <;> cases hc
    · obtain ⟨he', hwy, hzy⟩ := liftResizableOp_eval_eq_some hz heval
      have hwy' := hwy.trans hw
      exact .op (hpeak _ _ hp hwy' hzy) he' ⟨⟨_, by rwa [ofRData_toRData hwy']⟩, hzy⟩
    · obtain ⟨t', hpop, rfl⟩ := Option.map_eq_some_iff.mp heval
      obtain ⟨hpos, ht'⟩ := AddressSpace.pop?_eq_some.mp hpop
      have hwy : ((x₁.setAddressSpace () t').addressSpaces ()).width = w := by
        simpa [Data.setAddressSpace, ← ht'] using hw
      have hzy : ∀ a, (x₁.addressSpaces ()).frontier - 1 ≤ a →
          Function.update (x₁.addressSpaces ()).mem ((x₁.addressSpaces ()).frontier - 1) 0 a = 0 :=
        fun a ha => by
          rw [Function.update_apply]
          exact ite_eq_left_iff.mpr fun hne => hz a (by omega)
      rw [← ofRData_toRData hwy] at hp
      exact .shrink
        (hpeak _ _ hp rfl (by simpa [ofRData, toRData, Data.setAddressSpace, ← ht'] using hzy))
        hpos ⟨⟨_, by simpa [toRData, Data.setAddressSpace, ← ht', clear_succ, clear_zero] using hp⟩,
          by simpa [toRData, clear_succ, clear_zero] using hzy⟩
  | grow hfit hp =>
    cases c <;> cases hc
    exact codeExecPeak_grow_inv hw hz hpeak hfit hp
  | seq _ _ ih₁ ih₂ =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ := codeExecPeak_join hpeak fun y p₁ hy => ih₂ y p₁ hy rfl
    exact .seq (ih₁ rfl hw hz hpk₁) hcont
  | branch_pos hcond _ ih =>
    cases c <;> cases hc
    exact .branch_pos ((cond_holds_congr_mem ..).mp hcond) (ih rfl hw hz hpeak)
  | branch_neg hcond _ ih =>
    cases c <;> cases hc
    exact .branch_neg (mt (cond_holds_congr_mem ..).mpr hcond) (ih rfl hw hz hpeak)
  | loop_exit hcond hp =>
    cases c <;> cases hc
    exact .loop_exit (hpeak _ _ hp hw hz) (mt (cond_holds_congr_mem ..).mpr hcond)
      ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | loop_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ :=
      codeExecPeak_join (c₂ := .loop _ _) hpeak fun y p₁ hy => ihl y p₁ hy rfl
    exact (Resizable.RDemonicExec.loop_iter ((cond_holds_congr_mem ..).mp hcond)
      (ihb rfl hw hz hpk₁) hcont).mono (by omega) fun _ h => h
  | loopUntil_exit hcond hp =>
    cases c <;> cases hc
    exact .loopUntil_exit (hpeak _ _ hp hw hz) ((cond_holds_congr_mem ..).mp hcond)
      ⟨⟨_, by rwa [ofRData_toRData hw]⟩, hz⟩
  | loopUntil_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    obtain ⟨hpk₁, hcont⟩ := codeExecPeak_join (c₂ := .loopUntil _ _) hpeak
      fun y p₁ hy => ihl y p₁ hy rfl
    exact (Resizable.RDemonicExec.loopUntil_iter (mt (cond_holds_congr_mem ..).mpr hcond)
      (ihb rfl hw hz hpk₁) hcont).mono (by omega) fun _ h => h
  | mono _ hsub hb ih =>
    exact (ih hc hw hz fun y peak hy => hpeak y peak (hsub y peak hy)).mono hb
      fun _ ⟨⟨peak, hp⟩, hzy⟩ => ⟨⟨peak, hsub _ peak hp⟩, hzy⟩

/-- Reverse transport from `CodeExecPeak` on `liftRCode c` back to
`Cslib.WordRAM.Resizable.RDemonicExec` with identical step bound and peak frontier bound `L_peak`,
preserving zeroed cells at or above the final frontier. Requires address space cell width `w`,
zeroed cells at or above the initial frontier, and the peak bound `hpeak` (which may assume width
`w` and zeroed cells at or above the post-state frontier), with no `Fits` hypothesis. -/
theorem codeExecPeak_to_rDemonicExec {w L_peak n : ℕ} {c : Resizable.RCode B r}
    {x : Data Unit r} {post : Data Unit r → (Unit → ℕ) → Prop}
    (hw : (x.addressSpaces ()).width = w)
    (hz : ∀ a, (x.addressSpaces ()).frontier ≤ a → (x.addressSpaces ()).mem a = 0)
    (h : CodeExecPeak w (liftRCode c) x post n)
    (hpeak : ∀ y peak, post y peak → (y.addressSpaces ()).width = w →
      (∀ a, (y.addressSpaces ()).frontier ≤ a → (y.addressSpaces ()).mem a = 0) →
      peak () ≤ L_peak) :
    Resizable.RDemonicExec w L_peak c (toRData x) n fun y =>
      (∃ peak, post (ofRData w y) peak) ∧ ∀ a, y.frontier ≤ a → y.mem a = 0 :=
  codeExecPeak_to_rDemonicExec_aux h rfl hw hz hpeak

end AddressSpace

end Cslib.WordRAM

end
