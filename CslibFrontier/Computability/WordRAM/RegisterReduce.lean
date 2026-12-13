/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterReduce.Basis
public import CslibFrontier.Computability.WordRAM.RegisterReduce.Code
public import CslibFrontier.Computability.WordRAM.RegisterReduce.Structured

/-!
# Constant-factor register-count reduction for the word RAM

Compiles any `r`-register word-RAM program over a basis `B` of maximum operation arity at most `2`
that simulates `exactAdditive` (covering `Basis.additive`, `Basis.arithmetic`, `Basis.standard`,
and `Basis.exact`) down to `3` physical registers (`r0`, `r1`, `rBase`).

This umbrella module re-exports:
* `CslibFrontier.Computability.WordRAM.RegisterReduce.Basis`: arithmetic sub-basis simulations
  and the `3`-register memory-parked layout (`emb`, `decode`, `FitsLayout`, `targetBound`).
* `CslibFrontier.Computability.WordRAM.RegisterReduce.Code`: `3`-register micro-operations, the
  structured compiler (`compileCode`, `reduceCode`), and static size/width/randomness bounds.
* `CslibFrontier.Computability.WordRAM.RegisterReduce.Structured`: deterministic structured
  simulation (`compileCode_execBoundedExact`, `compileCode_execBounded`, `reduceCode_execBounded`,
  `reduceCode_executes`, and no-headroom corollaries).

It directly implements the per-instruction flat `Program B r → Program B 3` compiler
(`programOffset`, `compileProgramAt`, `compileProgram`, `reduceProgram`), its linear length
bounds (`compileProgramAt_length_le`, `reduceProgram_length_le`), and deterministic flat
execution lifting (`reduceProgram_executes`, `reduceProgram_executes_of_bitSpace`,
`reduceProgram_executes_succ_width`).

## Main definitions

* `Cslib.WordRAM.RegisterReduce.exactAdditive`: sub-basis of `Basis.exact` containing addition and
  non-underflowing subtraction, with simulations into `additive`, `arithmetic`, `standard`, and
  `exact`.
* `Cslib.WordRAM.RegisterReduce.dilation`: uniform per-step and code-size overhead factor (`14`).
* `Cslib.WordRAM.RegisterReduce.emb`, `Cslib.WordRAM.RegisterReduce.decode`: injective `3`-register
  memory-parked embedding and its left inverse.
* `Cslib.WordRAM.RegisterReduce.FitsLayout`: word-fit and headroom conditions for `[base, base +
  slots)` and shifted addresses below `L`, with `FitsLayout.of_bitSpace` and
  `FitsLayout.of_succWidth`.
* `Cslib.WordRAM.RegisterReduce.compileCode`, `Cslib.WordRAM.RegisterReduce.reduceCode`:
  structured `Code B r → Code B 3` compiler and standalone `State.init` wrapper.
* `Cslib.WordRAM.RegisterReduce.compileProgram`, `Cslib.WordRAM.RegisterReduce.reduceProgram`:
  direct per-instruction flat `Program B r → Program B 3` compiler (with dilation independent of
  program length) and standalone wrapper.

## Main results

* `Cslib.WordRAM.RegisterReduce.compileCode_size_le`,
  `Cslib.WordRAM.RegisterReduce.compileProgramAt_length_le`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_length_le`: linear code-size bounds.
* `Cslib.WordRAM.RegisterReduce.compileCode_execBoundedExact`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_execBounded`,
  `Cslib.WordRAM.RegisterReduce.compileCode_execWithin_succ_width`: deterministic structured
  simulation (with explicit `targetBound` certificate).
* `Cslib.WordRAM.RegisterReduce.reduceProgram_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceProgram_executes_succ_width`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_of_bitSpace`,
  `Cslib.WordRAM.RegisterReduce.reduceCode_executes_succ_width`: deterministic standalone theorems
  and both no-headroom corollaries.

This reduction is original library engineering formalizing textbook register spilling into memory.
-/

public section

namespace Cslib.WordRAM.RegisterReduce

open Cslib.WordRAM

section Compile

variable {B : Basis} {r : ℕ} (φ : exactAdditive.Simulates B)

/-! ## §6. Direct per-instruction flat `Program` compiler -/

private def instrLen (subWidth : Bool) (off slots : ℕ) : Instr B r → ℕ
  | .op o => (compileOp φ subWidth off slots o).size
  | .jump _ => 1
  | .branch _ _ => 13
  | .halt _ => 4
  | .rand _ _ => 9

/-- Starting target program counter for source instruction index `k` (shifted by `basePC`). -/
def programOffset (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) (k : ℕ) : ℕ :=
  basePC + ((p.take k).map (instrLen φ subWidth off slots)).sum

/-- Source instruction `0` starts at `basePC`. -/
@[simp] theorem programOffset_zero (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) :
    programOffset φ subWidth off slots basePC p 0 = basePC := by
  simp [programOffset]

private def emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ) :
    Instr B r → Program B 3
  | .op o => (compileOp φ subWidth off slots o).assemble pc
  | .jump t => [.jump (offs t)]
  | .branch t target =>
    (loadCond φ off t).assemble pc ++
      ([.branch (condOp t) (pc + 10)] ++
        ((clearScratch.assemble (pc + 7) ++ [.jump (pc + 13)]) ++
          (clearScratch.assemble (pc + 10) ++ [.jump (offs target)])))
  | .halt i => (loadReg φ off i r0).assemble pc ++ [.halt r0]
  | .rand dst src => (compileRand φ off dst src).assemble pc

private def compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ) :
    Program B r → Program B 3
  | [] => []
  | instr :: rest =>
    emitInstr φ subWidth off slots (offs k) offs instr ++
      compileProgramAux subWidth off slots offs (k + 1) rest

/-- Compile a flat `Program B r` directly into `Program B 3` assembled starting at `basePC`. -/
def compileProgramAt (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAux φ subWidth off slots (programOffset φ subWidth off slots basePC p) 0 p

/-- Compile a flat `Program B r` starting at instruction `0`. -/
abbrev compileProgram (subWidth : Bool) (off slots : ℕ) (p : Program B r) : Program B 3 :=
  compileProgramAt φ subWidth off slots 0 p

/-- Standalone `3`-register flat program wrapping `compileProgramAt` with `initBase`. -/
def reduceProgram (subWidth : Bool) (p : Program B r) : Program B 3 :=
  (initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p

private theorem length_emitInstr (subWidth : Bool) (off slots pc : ℕ) (offs : ℕ → ℕ)
    (instr : Instr B r) :
    (emitInstr φ subWidth off slots pc offs instr).length =
      instrLen φ subWidth off slots instr := by
  cases instr <;> simp [emitInstr, instrLen, Code.length_assemble, loadCond, loadReg,
    compileRand, storeReg, clearScratch, Code.size, Cslib.Program.Code.size]

private theorem instrLen_le (subWidth : Bool) (off slots : ℕ) (instr : Instr B r) :
    instrLen φ subWidth off slots instr ≤ dilation := by
  cases instr with
  | op o => exact size_compileOp φ subWidth off slots o
  | jump | branch | halt | rand => simp [instrLen, dilation]

private theorem length_compileProgramAux (subWidth : Bool) (off slots : ℕ) (offs : ℕ → ℕ) (k : ℕ)
    (q : Program B r) :
    (compileProgramAux φ subWidth off slots offs k q).length =
      (q.map (instrLen φ subWidth off slots)).sum := by
  induction q generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [compileProgramAux, length_emitInstr, ih]

theorem compileProgramAt_length_le (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r) :
    (compileProgramAt φ subWidth off slots basePC p).length ≤ dilation * p.length := by
  rw [compileProgramAt, length_compileProgramAux]
  induction p with
  | nil => simp
  | cons instr _ ih =>
    have hle := instrLen_le φ subWidth off slots instr
    simp only [List.map_cons, List.sum_cons, List.length_cons, dilation] at *
    omega

theorem reduceProgram_length_le (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).length ≤ dilation * p.length + initBaseSteps := by
  have h1 : ((initBase φ).assemble 0).length = initBaseSteps := by
    rw [Code.length_assemble, size_initBase]
  have h2 := compileProgramAt_length_le φ subWidth 0 r initBaseSteps p
  simp only [reduceProgram, List.length_append, h1]
  omega

private theorem programOffset_succ (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    programOffset φ subWidth off slots basePC p (k + 1) =
      programOffset φ subWidth off slots basePC p k + instrLen φ subWidth off slots instr := by
  simp only [programOffset, List.take_add_one, hk, Option.toList_some, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]

/-- `reduceProgram` contains its compiled body starting at `initBaseSteps`. -/
theorem reduceProgram_contains (subWidth : Bool) (p : Program B r) :
    (reduceProgram φ subWidth p).Contains initBaseSteps
      (compileProgramAt φ subWidth 0 r initBaseSteps p) := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [Code.length_assemble, size_initBase] using hself.append_right

/-- Startup segment of `reduceProgram` enters `initBaseSteps` with embedded initial state. -/
theorem reduceProgram_init_runs (subWidth : Bool) {w' : ℕ} {input : List ℕ}
    (hfit : Fits w' (input.length + 1)) (p : Program B r) :
    Runs w' (reduceProgram φ subWidth p) (.init input)
      ⟨initBaseSteps, emb (r := r) (input.length + 1) 0 r 0 (.init input)⟩ initBaseSteps := by
  have hself : (reduceProgram φ subWidth p).Contains 0
      ((initBase φ).assemble 0 ++ compileProgramAt φ subWidth 0 r initBaseSteps p) :=
    Program.Contains.self _
  simpa [State.init, size_initBase] using
    (initBase_execBoundedExact φ input r hfit (L' := 0)).toExec.runs hself.append_left

private theorem contains_emitInstr (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {instr : Instr B r} (hk : p[k]? = some instr) :
    prog.Contains (programOffset φ subWidth off slots basePC p k)
      (emitInstr φ subWidth off slots (programOffset φ subWidth off slots basePC p k)
        (programOffset φ subWidth off slots basePC p) instr) := by
  let offs := programOffset φ subWidth off slots basePC p
  suffices ∀ (i : ℕ) (q : Program B r), p.drop i = q →
      prog.Contains (offs i) (compileProgramAux φ subWidth off slots offs i q) →
      ∀ {j : ℕ}, i ≤ j → p[j]? = some instr →
        prog.Contains (offs j) (emitInstr φ subWidth off slots (offs j) offs instr) from
    this 0 p rfl hprog (Nat.zero_le k) hk
  intro i q hdrop hcont
  induction q generalizing i with
  | nil =>
    intro j hij hj
    have : p.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  | cons hd tl ih =>
    intro j hij hj
    have hlt : i < p.length := Nat.lt_of_not_ge fun hge => by
      rw [List.drop_eq_nil_of_le hge] at hdrop
      cases hdrop
    have hi : p[i]? = some hd := by
      have := congrArg List.head? hdrop
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.head?_cons] at this
      rw [List.getElem?_eq_getElem hlt]
      exact this
    rcases Nat.eq_or_lt_of_le hij with rfl | hltj
    · rw [hi] at hj
      cases hj
      exact hcont.append_left
    · have hright := hcont.append_right
      rw [length_emitInstr, ← programOffset_succ φ subWidth off slots basePC p hi] at hright
      exact ih (i + 1) (by simpa [List.tail_drop] using congrArg List.tail hdrop) hright hltj hj

/-- Slice witness for a compiled `.halt` instruction inside `compileProgramAt`. -/
theorem contains_emitHalt (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {i : Fin r} (hk : p[k]? = some (.halt i)) :
    let pc := programOffset φ subWidth off slots basePC p k
    prog.Contains pc ((loadReg φ off i r0).assemble pc ++ [.halt r0]) :=
  contains_emitInstr φ subWidth off slots basePC p hprog hk

/-- Slice and offset witness for a compiled `.rand` instruction inside `compileProgramAt`. -/
theorem contains_emitRand (subWidth : Bool) (off slots basePC : ℕ) (p : Program B r)
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {k : ℕ} {dst src : Fin r} (hk : p[k]? = some (.rand dst src)) :
    let pc := programOffset φ subWidth off slots basePC p k
    prog.Contains pc ((compileRand φ off dst src).assemble pc) ∧
      programOffset φ subWidth off slots basePC p (k + 1) = pc + 9 :=
  ⟨contains_emitInstr φ subWidth off slots basePC p hprog hk,
    programOffset_succ φ subWidth off slots basePC p hk⟩

/-- Every `op` executed during the first `n` steps of a flat `Program` run accesses addresses
strictly below `L`. -/
@[expose] def RunsAccessBounded (w L : ℕ) (p : Program B r) (s : State r) (n : ℕ) : Prop :=
  ∀ u m o, m < n → Runs w p s u m → p[u.pc]? = some (.op o) → o.BoundedAccess L u.data

/-- Single deterministic flat-program step simulation within `1` to `dilation = 14` steps. -/
theorem next_step_sim (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hst : Next w p s t)
    (hb : ∀ o, p[s.pc]? = some (.op o) → o.BoundedAccess L s.data) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ d, 1 ≤ d ∧ d ≤ dilation ∧
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ d := by
  let w' := targetWidth subWidth w
  let offs := programOffset φ subWidth off slots basePC p
  rcases hpc : p[s.pc]? with _ | instr
  · simp [Next, step, hpc] at hst
  have hc := contains_emitInstr φ subWidth off slots basePC p hprog hpc
  have hsucc := programOffset_succ φ subWidth off slots basePC p hpc
  cases instr with
  | op o =>
    simp only [Next, step, hpc] at hst
    rcases ho : o.eval w s.data with _ | y
    · simp [ho] at hst
    simp only [ho, Outcome.next.injEq] at hst
    subst hst
    obtain ⟨d, hd, he⟩ := compileOp_execBoundedExact φ hArity hw hlay (door := door) (hb o hpc) ho
    have hrun := he.toExec.runs hc
    have hpos : 0 < (compileOp φ subWidth off slots o).size := by
      cases o with
      | const | copy | load | store => simp [compileOp, Code.size, Cslib.Program.Code.size]
      | alu =>
        unfold compileOp compileAlu
        dsimp only
        split_ifs <;> simp [storeReg, clearScratch, Code.size, Cslib.Program.Code.size]
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => by
      subst hd0
      have := congrArg State.pc (Relation.RelatesInSteps.zero_iff.mp hrun)
      dsimp only at this
      omega
    exact ⟨d, hd1, hd, by simpa only [offs, hsucc, instrLen] using hrun⟩
  | jump target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    exact ⟨1, le_rfl, by decide, .single (by simp [Next, step, hc.head])⟩
  | branch cond target =>
    simp only [Next, step, hpc, Outcome.next.injEq] at hst
    subst hst
    have hlc : Runs w' prog ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩ 6 := by
      simpa only [size_loadCond] using
        (loadCond_execBoundedExact φ hlay cond s.data (door := door)).toExec.runs hc.append_left
    have htail := hc.append_right
    rw [Code.length_assemble, size_loadCond] at htail
    have harms := htail.append_right
    simp only [List.length_singleton] at harms
    have hclearJump {pc dst : ℕ}
        (hblk : prog.Contains pc (clearScratch.assemble pc ++ [.jump dst])) :
        Runs w' prog ⟨pc, embCond base off slots door cond s.data⟩
          ⟨dst, emb base off slots door s.data⟩ 3 :=
      (clearScratch_execBoundedExact (B := B) (w' := w') (L' := 0) s.data).toExec.runs
        hblk.append_left |>.trans (.single (by
          have hj := hblk.append_right.head
          rw [Code.length_assemble, size_clearScratch] at hj
          simp [Next, step, hj]))
    by_cases hcond : cond.Holds s.data
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 10, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, (condOp_holds _ _ _ _ cond s.data).mpr hcond]
      have hblk : prog.Contains (offs s.pc + 10)
          (clearScratch.assemble (offs s.pc + 10) ++ [.jump (offs target)]) := by
        simpa [offs, Code.length_assemble, size_clearScratch] using harms.append_right
      exact ⟨10, by decide, by decide,
        hlc.trans ((Relation.RelatesInSteps.single s1).trans (hclearJump hblk))⟩
    · simp only [hcond, ↓reduceIte]
      have s1 : Next w' prog ⟨offs s.pc + 6, embCond base off slots door cond s.data⟩
          ⟨offs s.pc + 7, embCond base off slots door cond s.data⟩ := by
        dsimp only [offs]
        simp [Next, step, htail.head, mt (condOp_holds _ _ _ _ cond s.data).mp hcond]
      exact ⟨10, by decide, by decide, by
        rw [hsucc]
        exact hlc.trans ((Relation.RelatesInSteps.single s1).trans
          (hclearJump harms.append_left))⟩
  | halt _ | rand _ _ => simp [Next, step, hpc] at hst

/-- Lift an `L`-bounded flat multi-step run to `compileProgramAt`. -/
theorem compileProgramAt_runs (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w base off slots door L basePC n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    (hlay : FitsLayout r (targetWidth subWidth w) base off slots L) {p : Program B r}
    {prog : Program B 3}
    (hprog : prog.Contains basePC (compileProgramAt φ subWidth off slots basePC p))
    {s t : State r} (hr : Runs w p s t n) (hb : RunsAccessBounded w L p s n) :
    let offs := programOffset φ subWidth off slots basePC p
    ∃ n' ≤ dilation * n,
      Runs (targetWidth subWidth w) prog
        ⟨offs s.pc, emb base off slots door s.data⟩
        ⟨offs t.pc, emb base off slots door t.data⟩ n' := by
  induction hr with
  | refl => exact ⟨0, le_rfl, .refl _⟩
  | @tail u _ m hpre hst ih =>
    obtain ⟨n1, hn1, hr1⟩ := ih fun a k o hk ha hop => hb a k o (Nat.lt_succ_of_lt hk) ha hop
    obtain ⟨d, _, hd, hr2⟩ := next_step_sim φ hArity hw hlay (door := door) hprog hst
      fun o hop => hb u m o (Nat.lt_succ_self m) hpre hop
    refine ⟨n1 + d, ?_, hr1.trans hr2⟩
    simp only [dilation] at hn1 hd ⊢
    omega

private theorem step_eq_halt_iff {w v : ℕ} {p : Program B r} {t : State r} :
    step w p t = .halt v ↔ ∃ i, p[t.pc]? = some (.halt i) ∧ t.data.regs i = v := by
  refine ⟨fun hhalt => ?_, fun ⟨i, hpc, hr⟩ => hr ▸ step_halt hpc⟩
  rcases hpc : p[t.pc]? with _ | instr
  · simp [step, hpc] at hhalt
  cases instr with
  | op o =>
    simp only [step, hpc] at hhalt
    cases ho : o.eval w t.data <;> simp [ho] at hhalt
  | jump | branch | rand => simp [step, hpc] at hhalt
  | halt i =>
    simp only [step, hpc, Outcome.halt.injEq] at hhalt
    exact ⟨i, rfl, hhalt⟩

/-- Standalone flat-program reduction from `State.init input` on an `L`-bounded execution
(certifies step bound and output preservation given source-headroom `hlay`). -/
theorem reduceProgram_executes (hArity : ∀ f : B.Op, B.Arity f ≤ 2) {subWidth : Bool}
    {w L v n : ℕ} (hw : subWidth = true → WidthSuccSpec B w)
    {input : List ℕ} (hlay : FitsLayout r (targetWidth subWidth w) (input.length + 1) 0 r L)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w L p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (targetWidth subWidth w) (reduceProgram φ subWidth p) (.init input) v n' := by
  obtain ⟨t, m, hrun, hhalt, rfl⟩ := he
  simp only [Nat.add_sub_cancel] at hb
  have hprog := reduceProgram_contains φ subWidth p
  have hinit := reduceProgram_init_runs φ subWidth
    (hlay.base_add_fits.of_le (Nat.le_add_right _ _)) p
  obtain ⟨n1, hn1, hbody⟩ := compileProgramAt_runs φ hArity hw hlay (door := 0) hprog hrun hb
  obtain ⟨i, hpc, hreg⟩ := step_eq_halt_iff.mp hhalt
  subst hreg
  have hc := contains_emitInstr φ subWidth 0 r initBaseSteps p hprog hpc
  have hld := (loadReg_r0_execBoundedExact φ hlay t.data i (door := 0) (v0 := 0)
    (v1 := 0)).toExec.runs hc.append_left
  have htail := hc.append_right
  rw [size_loadReg] at hld
  rw [Code.length_assemble, size_loadReg] at htail
  rw [State.init, show programOffset φ subWidth 0 r initBaseSteps p 0 = initBaseSteps by
    simp [programOffset]] at hbody
  have hsteps : initBaseSteps + n1 + 3 + 1 ≤ dilation * (m + 1) + initBaseSteps := by
    simp only [dilation, initBaseSteps] at hn1 ⊢
    omega
  refine ⟨initBaseSteps + n1 + 3 + 1, hsteps,
    ⟨_, initBaseSteps + n1 + 3, (hinit.trans hbody).trans hld, ?_, rfl⟩⟩
  simp [step, htail.head, embWith]

/-- No-headroom standalone flat-program corollary under contiguous `S`-word memory
(`S * w ≤ 2 ^ w`) and `2 * r < 2 ^ w` (`2 ≤ w` follows from the halting register index in `he` and
`hrw`; certifies source headroom, time, and output). -/
theorem reduceProgram_executes_of_bitSpace (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w S v n : ℕ} {input : List ℕ} (hin : input.length + 1 ≤ S)
    (hSw : S * w ≤ 2 ^ w) (hrw : 2 * r < 2 ^ w)
    {p : Program B r} (he : Executes w p (.init input) v n)
    (hb : RunsAccessBounded w S p (.init input) (n - 1)) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes w (reduceProgram φ false p) (.init input) v n' := by
  have hw2 : 2 ≤ w := by
    obtain ⟨t, _, _, hhalt, _⟩ := he
    obtain ⟨i, _, _⟩ := step_eq_halt_iff.mp hhalt
    have := i.isLt
    match w, hrw with
    | 0, _ | 1, _ | _ + 2, _ => omega
  exact reduceProgram_executes φ hArity (subWidth := false) (fun hc => by cases hc)
    (FitsLayout.of_bitSpace (Nat.zero_add r).le hin hSw hw2 hrw) he hb

/-- No-headroom standalone flat-program corollary at word width `w + 1`, assuming
`WidthSuccSpec B w`, `InputFits w input`, and `r < 2 ^ w` (certifies time and output). -/
theorem reduceProgram_executes_succ_width (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    {w v n : ℕ} (hw : WidthSuccSpec B w) (hrw : r < 2 ^ w)
    {input : List ℕ} (hfit : InputFits w input) {p : Program B r}
    (he : Executes w p (.init input) v n) :
    ∃ n' ≤ dilation * n + initBaseSteps,
      Executes (w + 1) (reduceProgram φ true p) (.init input) v n' :=
  reduceProgram_executes φ hArity (subWidth := true) (fun _ => hw)
    (FitsLayout.of_succWidth (Nat.zero_add r).le hfit.1 hrw) he fun _ _ _ _ hru _ =>
      Op.BoundedAccess.of_bounded (Runs.bounded hru (Data.Bounded.init hfit))

end Compile

end Cslib.WordRAM.RegisterReduce
end
