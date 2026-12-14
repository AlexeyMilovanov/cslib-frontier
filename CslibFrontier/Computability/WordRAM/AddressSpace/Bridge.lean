/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Flat single-memory bridge for address-space word RAMs

This module connects `Cslib.WordRAM.AddressSpace` to the flat single-memory word-RAM model.
`Cslib.WordRAM.AddressSpace.compileFlat` compiles any flat `Cslib.WordRAM.Program B r` into a
fixed-stride (`2` instructions per flat instruction) program over
`Cslib.WordRAM.AddressSpace.flatSig`, using a length-`2 ^ w` fixed main address space `.mem`, a
single-cell canonical fixed output address space `.out`, and an extra zero register `Fin.last r`.
Forward simulation holds on register- and active-memory-bounded states with exact budget `2 * n` and
no fit requirement on the initial output slot `outVal`; reverse simulation requires no boundedness
assumption at all.

## Main definitions

* `Cslib.WordRAM.AddressSpace.FlatPort`, `Cslib.WordRAM.AddressSpace.flatSig`,
  `Cslib.WordRAM.AddressSpace.flatStore`: two-port fixed read-write signature and canonical
  length-`2 ^ w` main and single-cell output address-space-store layout for flat word-RAM execution.
* `Cslib.WordRAM.AddressSpace.liftFlatData`, `Cslib.WordRAM.AddressSpace.liftFlatState`,
  `Cslib.WordRAM.AddressSpace.liftFlatOp`, `Cslib.WordRAM.AddressSpace.compileFlatInstr`,
  `Cslib.WordRAM.AddressSpace.compileFlat`: fixed-stride flat word-RAM translation into `flatSig`.

## Main results

* `Cslib.WordRAM.AddressSpace.liftFlatOp_eval`: exact single-operation evaluation agreement for
  `liftFlatOp` under minimal per-constructor fit preconditions.
* `Cslib.WordRAM.AddressSpace.executes_to_demonicHalts`,
  `Cslib.WordRAM.AddressSpace.demonicHalts_to_executes`,
  `Cslib.WordRAM.AddressSpace.executes_iff_demonicHalts`: two-way simulation between flat
  `Cslib.WordRAM.Executes` and `DemonicHalts` on `compileFlat`.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

namespace AddressSpace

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
  refine eval_fits_of_boundedAccess hregs hmem ?_ h
  cases o with
  | load _ a | store a _ => exact hregs a
  | const | copy | alu => trivial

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

end AddressSpace

end Cslib.WordRAM

end
