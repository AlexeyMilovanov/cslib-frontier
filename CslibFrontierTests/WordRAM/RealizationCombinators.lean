/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.Bind
import CslibFrontier.Computability.WordRAM.Realization.Branch
import CslibFrontier.Computability.WordRAM.Realization.Glue
import CslibFrontier.Computability.WordRAM.Realization.Primitive
import CslibFrontier.Computability.WordRAM.Realization.Reindex
import Mathlib.Tactic.FinCases

set_option linter.privateModule false
/-! ## WordRAMRealizationPrimitive -/

section WordRAMRealizationPrimitiveSection

/-!
# Concrete clients of native memory-query realization

The clients instantiate the emitted native code on dirty memory, retain an unrelated live word,
and inspect the returned word, frontier and entire resulting memory. Empty zeroed allocation is
also instantiated at word width zero, where the constant `1` cannot be written.
-/

namespace CslibFrontierTests.WordRAMRealizationPrimitive

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure

private abbrev wordWords : ℕ ↪ (Fin 1 → ℕ) :=
  Equiv.toEmbedding (Equiv.symm (Equiv.funUnique (Fin 1) ℕ))

private def initial {r : ℕ} (frontier arg marker : ℕ) (mem : ℕ → ℕ) : Data r :=
  ⟨fun j => if j.val = 0 then frontier else if j.val = 1 then arg
    else if j.val = 2 then marker else 0, mem⟩

/-- A canonical layout keeps the frontier, argument and a live marker before the fresh bank. -/
private theorem word_query {B : Basis} (p : ℕ → Memory.Prog ℕ)
    (h : Realizes B p wordWords wordWords (fun _ _ _ => True) (fun _ _ => 0))
    (w frontier arg marker : ℕ) (mem : ℕ → ℕ)
    (hf : Fits w frontier) (ha : Fits w arg) (hm : ∀ a, Fits w (mem a))
    (hmarker : Fits w marker)
    (hv : (Memory.spec w).ValidHistory ⟨mem, frontier⟩
      ((Memory.spec w).clientHistory ⟨mem, frontier⟩ (p arg))) :
    ∃ n C, ∃ code : Code B (3 + (1 + n + 1)), ∃ y : Data (3 + (1 + n + 1)),
      ExecWithin w code (initial frontier arg marker mem) y
        (C * (memoryCost (p arg) ⟨mem, frontier⟩ + 1)) ∧
      memoryState ⟨0, by omega⟩ y = (Memory.spec w).clientState ⟨mem, frontier⟩ (p arg) ∧
      y.regs ⟨3, by omega⟩ = (Memory.spec w).clientResult ⟨mem, frontier⟩ (p arg) ∧
      y.regs ⟨1, by omega⟩ = arg ∧ y.regs ⟨2, by omega⟩ = marker := by
  obtain ⟨n, C, emit, he⟩ := h
  let f : Fin (3 + (1 + n + 1)) := ⟨0, by omega⟩
  let src : Fin 1 → Fin (3 + (1 + n + 1)) := fun _ => ⟨1, by omega⟩
  let tmp : Fin (1 + n + 1) → Fin (3 + (1 + n + 1)) := Fin.natAdd 3
  have hi : Function.Injective tmp := by
    intro a b hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    change 3 + a.val = 3 + b.val at hval
    omega
  have hd (i : Fin 1) (j : Fin (1 + n + 1)) : src i ≠ tmp j := by
    intro hij
    have hval := congrArg Fin.val hij
    change 1 = 3 + j.val at hval
    omega
  have htf (j : Fin (1 + n + 1)) : tmp j ≠ f := by
    intro hj
    have hval := congrArg Fin.val hj
    change 3 + j.val = 0 at hval
    omega
  have hsf (i : Fin 1) : src i ≠ f := by
    intro hi
    have hval := congrArg Fin.val hi
    change 1 = 0 at hval
    omega
  let x : Data (3 + (1 + n + 1)) := initial frontier arg marker mem
  have hx : x.Bounded w := by
    refine ⟨fun j => ?_, hm⟩
    change Fits w (if j.val = 0 then frontier else if j.val = 1 then arg
      else if j.val = 2 then marker else 0)
    split_ifs <;> first | exact hf | exact ha | exact hmarker | exact fits_zero w
  have hin : x.regs ∘ src = wordWords arg := by
    funext i
    rfl
  obtain ⟨y, hy, hstate, hout, hframe⟩ := (he f src tmp hi hd htf hsf).2 w arg x hx hin
    trivial hv
  have hxs : memoryState f x = ⟨mem, frontier⟩ := rfl
  rw [hxs] at hy hstate hout
  have ho := hout 0
  change y.regs ⟨3, by omega⟩ = (Memory.spec w).clientResult ⟨mem, frontier⟩ (p arg) at ho
  have harg := hframe ⟨1, by omega⟩
    (by intro h; have hval := congrArg Fin.val h; change 1 = 0 at hval; omega)
    (fun j h => by have hval := congrArg Fin.val h; change 3 + j.val = 1 at hval; omega)
  have hmark := hframe ⟨2, by omega⟩
    (by intro h; have hval := congrArg Fin.val h; change 2 = 0 at hval; omega)
    (fun j h => by have hval := congrArg Fin.val h; change 3 + j.val = 2 at hval; omega)
  refine ⟨n, C, emit f src tmp, y, ?_, hstate, ho, harg, hmark⟩
  simpa only [Nat.add_zero] using hy

-- Clearing a dirty block preserves both the allocated prefix and inaccessible high cells.
example :
    ∃ n C, ∃ code : Code .exact (3 + (1 + n + 1)), ∃ y : Data (3 + (1 + n + 1)),
      ExecWithin 4 code (initial 3 2 9 (fun _ => 7)) y (C * 4) ∧
      y.regs ⟨0, by omega⟩ = 5 ∧ y.regs ⟨3, by omega⟩ = 3 ∧
      y.regs ⟨1, by omega⟩ = 2 ∧ y.regs ⟨2, by omega⟩ = 9 ∧
      y.mem 3 = 0 ∧ y.mem 4 = 0 ∧ y.mem 2 = 7 ∧ y.mem 100 = 7 := by
  obtain ⟨n, C, code, y, he, hs, ho, ha, hl⟩ :=
    word_query Memory.alloc (Realizes.alloc wordWords 0) 4 3 2 9 (fun _ => 7)
      (by norm_num [Fits]) (by norm_num [Fits]) (fun _ => by norm_num [Fits])
      (by norm_num [Fits]) (by change Fits 4 (3 + 2) ∧ True; norm_num [Fits])
  have hf := congrArg Memory.State.frontier hs
  have hm := congrArg Memory.State.mem hs
  change y.mem = clear (fun _ => 7) 3 2 at hm
  refine ⟨n, C, code, y, he, hf, ho, ha, hl, ?_⟩
  rw [hm]
  norm_num [clear]

-- At width zero only zero fits, but allocating an empty block still has a native realization.
example :
    ∃ n C, ∃ code : Code .exact (3 + (1 + n + 1)), ∃ y : Data (3 + (1 + n + 1)),
      ExecWithin 0 code (initial 0 0 0 (fun _ => 0)) y (C * 2) ∧
      y.regs ⟨0, by omega⟩ = 0 ∧ y.regs ⟨3, by omega⟩ = 0 ∧
      y.mem = (fun _ => 0) ∧ y.regs ⟨2, by omega⟩ = 0 := by
  obtain ⟨n, C, code, y, he, hs, ho, _, hl⟩ :=
    word_query Memory.alloc (Realizes.alloc wordWords 0) 0 0 0 0 (fun _ => 0)
      (fits_zero 0) (fits_zero 0) (fun _ => fits_zero 0) (fits_zero 0)
      (by change Fits 0 (0 + 0) ∧ True; exact ⟨fits_zero 0, trivial⟩)
  have hf := congrArg Memory.State.frontier hs
  have hm := congrArg Memory.State.mem hs
  change y.mem = clear (fun _ => 0) 0 0 at hm
  rw [clear_zero] at hm
  exact ⟨n, C, code, y, he, hf, ho, hm, hl⟩

-- Dirty allocation retains every old memory value while returning the old frontier.
example :
    ∃ n C, ∃ code : Code .exact (3 + (1 + n + 1)), ∃ y : Data (3 + (1 + n + 1)),
      ExecWithin 4 code (initial 3 2 9 (fun _ => 7)) y (C * 2) ∧
      y.regs ⟨0, by omega⟩ = 5 ∧ y.regs ⟨3, by omega⟩ = 3 ∧
      y.mem = (fun _ => 7) ∧ y.regs ⟨2, by omega⟩ = 9 := by
  obtain ⟨n, C, code, y, he, hs, ho, _, hl⟩ :=
    word_query Memory.allocDirty (Realizes.allocDirty wordWords 0) 4 3 2 9 (fun _ => 7)
      (by norm_num [Fits]) (by norm_num [Fits]) (fun _ => by norm_num [Fits])
      (by norm_num [Fits]) (by change Fits 4 (3 + 2) ∧ True; norm_num [Fits])
  exact ⟨n, C, code, y, he, congrArg Memory.State.frontier hs, ho,
    congrArg Memory.State.mem hs, hl⟩

-- Reading an allocated word keeps the entire dirty memory and an unrelated live register.
example :
    ∃ n C, ∃ code : Code .exact (3 + (1 + n + 1)), ∃ y : Data (3 + (1 + n + 1)),
      ExecWithin 4 code (initial 3 2 9 (fun _ => 7)) y (C * 2) ∧
      y.regs ⟨0, by omega⟩ = 3 ∧ y.regs ⟨3, by omega⟩ = 7 ∧
      y.mem = (fun _ => 7) ∧ y.regs ⟨2, by omega⟩ = 9 := by
  obtain ⟨n, C, code, y, he, hs, ho, _, hl⟩ :=
    word_query Memory.read (Realizes.read (B := .exact) wordWords 0) 4 3 2 9 (fun _ => 7)
      (by norm_num [Fits]) (by norm_num [Fits]) (fun _ => by norm_num [Fits])
      (by norm_num [Fits]) (by change 2 < 3 ∧ True; norm_num)
  exact ⟨n, C, code, y, he, congrArg Memory.State.frontier hs, ho,
    congrArg Memory.State.mem hs, hl⟩

private def pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) where
  toFun x := ![x.1, x.2]
  inj' := by
    intro a b h
    apply Prod.ext
    · exact congrFun h 0
    · exact congrFun h 1

private def writeInitial {r : ℕ} : Data r :=
  ⟨fun j => if j.val = 0 then 3 else if j.val = 1 then 2 else if j.val = 2 then 12 else 9,
    fun _ => 7⟩

-- A store changes its allocated cell while preserving low/high memory and a live register.
example :
    ∃ n C, ∃ code : Code .exact (4 + (0 + n + 1)), ∃ y : Data (4 + (0 + n + 1)),
      ExecWithin 4 code writeInitial y (C * 2) ∧
      y.regs ⟨0, by omega⟩ = 3 ∧ y.mem 2 = 12 ∧ y.mem 0 = 7 ∧ y.mem 100 = 7 ∧
      y.regs ⟨3, by omega⟩ = 9 := by
  obtain ⟨n, C, emit, he⟩ := Realizes.write (B := .exact) pairWords 0 1
  let f : Fin (4 + (0 + n + 1)) := ⟨0, by omega⟩
  let src : Fin 2 → Fin (4 + (0 + n + 1)) := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (0 + n + 1) → Fin (4 + (0 + n + 1)) := Fin.natAdd 4
  have hi : Function.Injective tmp := by
    intro a b hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    change 4 + a.val = 4 + b.val at hval
    omega
  have hd (i : Fin 2) (j : Fin (0 + n + 1)) : src i ≠ tmp j := by
    intro hij
    have hval := congrArg Fin.val hij
    change 1 + i.val = 4 + j.val at hval
    omega
  have htf (j : Fin (0 + n + 1)) : tmp j ≠ f := by
    intro hj
    have hval := congrArg Fin.val hj
    change 4 + j.val = 0 at hval
    omega
  have hsf (i : Fin 2) : src i ≠ f := by
    intro hi
    have hval := congrArg Fin.val hi
    change 1 + i.val = 0 at hval
    omega
  let x : Data (4 + (0 + n + 1)) := writeInitial
  have hx : x.Bounded 4 := by
    refine ⟨fun j => ?_, fun _ => by change Fits 4 7; norm_num [Fits]⟩
    change Fits 4 (if j.val = 0 then 3 else if j.val = 1 then 2 else if j.val = 2 then 12 else 9)
    split_ifs <;> norm_num [Fits]
  have hin : x.regs ∘ src = pairWords (2, 12) := by
    funext i
    fin_cases i <;> rfl
  have hv : (Memory.spec 4).ValidHistory (memoryState f x)
      ((Memory.spec 4).clientHistory (memoryState f x) (Memory.write 2 12)) := by
    change (2 < 3 ∧ Fits 4 12) ∧ True
    norm_num [Fits]
  obtain ⟨y, hy, hs, _, hframe⟩ := (he f src tmp hi hd htf hsf).2 4 (2, 12) x hx hin trivial hv
  have hm := congrArg Memory.State.mem hs
  change y.mem = Function.update (fun _ => 7) 2 12 at hm
  have hf := congrArg Memory.State.frontier hs
  have hl := hframe ⟨3, by omega⟩
    (by intro h; have hval := congrArg Fin.val h; change 3 = 0 at hval; omega)
    (fun j h => by have hval := congrArg Fin.val h; change 4 + j.val = 3 at hval; omega)
  refine ⟨n, C, emit f src tmp, y, hy, hf, ?_, ?_, ?_, hl⟩ <;> rw [hm] <;> norm_num

end CslibFrontierTests.WordRAMRealizationPrimitive

end WordRAMRealizationPrimitiveSection

/-! ## WordRAMRealizationBind -/

section WordRAMRealizationBindSection

/-! A uniform continuation reads the address returned by allocation, not a statically fixed cell. -/

namespace CslibFrontierTests.WordRAMRealizationBind

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private def word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private def environment : ℕ × ℕ ↪ (Fin 2 → ℕ) :=
  (word.prodMap word).trans (Fin.appendEquiv 1 1).toEmbedding

private def allocatedRead (count : ℕ) : Memory.Prog ℕ :=
  (Memory.alloc count).bind Memory.read

-- The two source emitters are uniform over all initial counts and all returned addresses.
-- Only their existing primitive certificates are supplied: no intermediate assertion or
-- manually chosen register layout is needed by the bind client.
example : Realizes .exact allocatedRead word word
    (fun _ _ _ => True) (fun _ _ => 1) := by
  have hp : Realizes .exact (fun count => Memory.alloc count) word word
      (fun _ _ _ => True) (fun _ _ => 0) := Realizes.alloc word 0
  have hq : Realizes .exact (fun da : ℕ × ℕ => Memory.read da.2) environment word
      (fun _ _ _ => True) (fun _ _ => 0) := Realizes.read environment 1
  have h := Realizes.bind hp hq
  exact h.consequence (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

private def initial : Memory.State := ⟨fun _ => 7, 3⟩

-- This is a nonempty admissible instance; the allocated base is 3 while the input count is 2.
example : Memory.WellFormed 4 initial := by
  constructor
  · decide
  · intro address
    change Fits 4 7
    decide

example : (Memory.spec 4).ValidHistory initial
    ((Memory.spec 4).clientHistory initial (allocatedRead 2)) := by decide

example : (Memory.spec 4).clientResult initial (allocatedRead 2) = 0 := by decide

example : ((Memory.spec 4).clientState initial (allocatedRead 2)).frontier = 5 := by decide

-- The abstraction retains cells outside the allocated block, including inaccessible cells.
example : ((Memory.spec 4).clientState initial (allocatedRead 2)).mem 10 = 7 := by decide

-- Empty allocation cannot justify reading its returned frontier: the existing memory domain
-- remains a genuine obligation of the composed realization.
example : ¬(Memory.spec 4).ValidHistory initial
    ((Memory.spec 4).clientHistory initial (allocatedRead 0)) := by decide

end CslibFrontierTests.WordRAMRealizationBind

end WordRAMRealizationBindSection

/-! ## WordRAMRealizationBindScratch -/

section WordRAMRealizationBindScratchSection

/-!
A pointer read supplies the continuation's address at runtime. The supplied deterministic
witness uses five backend registers, including frontier, input and result, instead of the
old disjoint construction's six. These are body guarantees: installation and halt are separate.
The same code is checked on maximum-word, zero-pointer and invalid-history boundaries, and
on aliased original source registers. Empty result vectors share the mandatory extra word.
-/

namespace CslibFrontierTests.WordRAMRealizationBindScratch

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private def word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private def pointerRead (a : ℕ) : Memory.Prog ℕ := do
  let b ← Memory.read a
  Memory.read b

private def supplied :=
  (Realizes.readWitness (B := .exact) word 0).bind
    (Realizes.readWitness (appendWords word word) 1)

private def certificates : Unit → Certificate .exact := fun _ => ⟨supplied⟩

-- The Backend consumes the supplied data, not a classically chosen proof witness.
example : Backend.registers certificates = 5 := by
  simp [Backend.registers, Backend.argWords, Backend.scratchWords, certificates,
    supplied, Realizes.Witness.bind, Realizes.readWitness]

example : Backend.factor certificates = 1 := by
  simp [Backend.factor, certificates, supplied, Realizes.Witness.bind, Realizes.readWitness]

-- The emitted Backend body is exactly the two dependent loads, with no result copies.
example : Backend.code certificates () =
    .seq (.op (.load (Backend.tmp certificates () ⟨2, by decide⟩)
        (Backend.src certificates () ⟨0, by decide⟩)))
      (.op (.load (Backend.tmp certificates () ⟨0, by decide⟩)
        (Backend.tmp certificates () ⟨2, by decide⟩))) := rfl

-- The old two zero-scratch read certificates needed two auxiliary words; packing needs one.
example : supplied.scratchSize = 1 ∧ 0 + 1 + 0 + 1 = 2 := by decide

private def fr : Fin 6 := 0
private def src : Fin 1 → Fin 6 := fun _ => 1
private def tmp : Fin 3 → Fin 6 := fun i => ⟨2 + i.val, by omega⟩

private def initial (frontier address marker : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  ⟨fun i => if i = fr then frontier else if i = 1 then address
    else if i = 5 then marker else 0, mem⟩

-- Tightening a load never changes its endpoint: native execution is deterministic.
private theorem tighten_load {w r T : ℕ} {d a : Fin r} {x y : Data r}
    (h : ExecWithin (B := .exact) w (.op (.load d a)) x y T) :
    ExecWithin (B := .exact) w (.op (.load d a)) x y 1 := by
  obtain ⟨n, _, he⟩ := h
  obtain ⟨n', hn', he'⟩ := ExecWithin.load (B := .exact) (w := w) (d := d) (a := a) (x := x)
  obtain ⟨rfl, _⟩ := he.unique he'
  exact ⟨n', hn', he'⟩

-- Exact same-emitter additive bound: two loads, with the actual first reply kept live.
private theorem pointer_run (w frontier address marker : ℕ) (mem : ℕ → ℕ)
    (hb : (initial frontier address marker mem).Bounded w)
    (hv : (Memory.spec w).ValidHistory ⟨mem, frontier⟩
      ((Memory.spec w).clientHistory ⟨mem, frontier⟩ (pointerRead address))) :
    ∃ y, ExecWithin w (supplied.code fr src tmp) (initial frontier address marker mem) y 2 ∧
      memoryState fr y = ⟨mem, frontier⟩ ∧ y.regs 2 = mem (mem address) ∧
      y.regs 1 = address ∧ y.regs 5 = marker := by
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 2 + a.val = 2 + b.val at h'
    omega
  have hd (i : Fin 1) (j : Fin 3) : src i ≠ tmp j := by
    intro h
    have h' := congrArg Fin.val h
    change 1 = 2 + j.val at h'
    omega
  have hf (j : Fin 3) : tmp j ≠ fr := by
    intro h
    have h' := congrArg Fin.val h
    change 2 + j.val = 0 at h'
    omega
  have hs (i : Fin 1) : src i ≠ fr := by
    change (1 : Fin 6) ≠ 0
    decide
  have h := (Realizes.Witness.bind_execWithin
    (Realizes.readWitness (B := .exact) word 0)
    (Realizes.readWitness (appendWords word word) 1) fr src tmp hi hd hf hs).2
  obtain ⟨y, he, hm, hout, hframe⟩ := h w address (initial frontier address marker mem)
    hb rfl ⟨trivial, trivial⟩ hv 1 1
    (fun _ _ _ _ _ _ he => tighten_load he)
    (fun _ _ _ _ _ _ _ _ _ _ _ he => tighten_load he)
  change ∀ i : Fin 6, i ≠ fr → (∀ j : Fin 3, tmp j ≠ i) →
    y.regs i = (initial frontier address marker mem).regs i at hframe
  refine ⟨y, he, hm, hout 0, ?_, ?_⟩
  · exact hframe 1 (by decide) (fun j h => by
      have h' := congrArg Fin.val h
      change 2 + j.val = 1 at h'
      omega)
  · exact hframe 5 (by decide) (fun j h => by
      have h' := congrArg Fin.val h
      change 2 + j.val = 5 at h'
      have := j.isLt
      omega)

private def maxMemory : ℕ → ℕ := fun a => if a = 0 then 1 else 3

-- Width two admits the largest word 3. The intermediate reply 1 is a valid next address.
example : ∃ y, ExecWithin 2 (supplied.code fr src tmp) (initial 2 0 3 maxMemory) y 2 ∧
    memoryState fr y = ⟨maxMemory, 2⟩ ∧ y.regs 2 = 3 ∧ y.regs 1 = 0 ∧ y.regs 5 = 3 := by
  apply pointer_run 2 2 0 3 maxMemory
  · constructor
    · intro i
      fin_cases i <;> decide
    · intro a
      change Fits 2 (if a = 0 then 1 else 3)
      split_ifs <;> decide
  · decide

private noncomputable def backendInitial : Data (Backend.registers certificates) :=
  ⟨fun i => if i.val = 0 then 2 else 0, maxMemory⟩

-- The generic backend runs the supplied five-register body with its unchanged Spec budget.
example : ∃ y n, Exec 2 (Backend.code certificates ()) backendInitial y n ∧ n ≤ 4 ∧
    y.mem = maxMemory ∧ y.regs (Backend.frontier certificates) = 2 ∧
    y.regs (Backend.tmp certificates () ⟨0, by decide⟩) = 3 ∧
    y.regs (Backend.src certificates () ⟨0, by decide⟩) = 0 := by
  have hx : backendInitial.Bounded 2 := by
    constructor
    · intro i
      change Fits 2 (if i.val = 0 then 2 else 0)
      split_ifs <;> decide
    · intro a
      change Fits 2 (if a = 0 then 1 else 3)
      split_ifs <;> decide
  obtain ⟨y, n, he, hn, hm, ho, _, hr⟩ := Backend.exists_exec_live certificates () (0 : ℕ) hx
    (by funext i; fin_cases i; rfl) ⟨trivial, trivial⟩ (by decide)
  have hanswer := ho ⟨0, by decide⟩
  change y.regs (Backend.tmp certificates () ⟨0, by decide⟩) =
    maxMemory (maxMemory 0) at hanswer
  exact ⟨y, n, he, hn, congrArg Memory.State.mem hm, congrArg Memory.State.frontier hm,
    hanswer,
    hr _ (Backend.src_ne_frontier certificates () _) (fun j =>
      (Backend.src_ne_tmp certificates () () _ j).symm)⟩

-- The identical emitted body follows a zero pointer and reads zero again.
example : ∃ y, ExecWithin 1 (supplied.code fr src tmp) (initial 1 0 1 (fun _ => 0)) y 2 ∧
    memoryState fr y = ⟨fun _ => 0, 1⟩ ∧ y.regs 2 = 0 ∧ y.regs 1 = 0 ∧ y.regs 5 = 1 := by
  apply pointer_run 1 1 0 1 (fun _ => 0)
  · constructor
    · intro i
      fin_cases i <;> decide
    · exact fun _ => fits_zero 1
  · decide

-- A fitting pointer equal to the frontier fails the *oracle history* domain. This is not a
-- claim that the RAM load itself faults or an extra premise invented for the composite.
example : ¬(Memory.spec 2).ValidHistory ⟨fun _ => 2, 2⟩
    ((Memory.spec 2).clientHistory ⟨fun _ => 2, 2⟩ (pointerRead 0)) := by decide

private def pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := appendWords word word

private def aliased :=
  (Realizes.readWitness (B := .exact) pairWords 0).bind
    (Realizes.readWitness (appendWords pairWords word) 2)

-- The two original environment coordinates may physically alias when their encoded values
-- agree. No injectivity of the input wiring is needed by either retained bind or its Spec.
example : ∃ y, ExecWithin 1 (aliased.code fr (fun _ => 1) tmp)
    (initial 1 0 1 (fun _ => 0)) y 4 ∧ memoryState fr y = ⟨fun _ => 0, 1⟩ ∧
    y.regs 2 = 0 ∧ y.regs 1 = 0 := by
  have hi : Function.Injective tmp := by
    intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 2 + a.val = 2 + b.val at h'
    omega
  have hd (i : Fin 2) (j : Fin 3) : (1 : Fin 6) ≠ tmp j := by
    intro h
    have h' := congrArg Fin.val h
    change 1 = 2 + j.val at h'
    omega
  have hf (j : Fin 3) : tmp j ≠ fr := by
    intro h
    have h' := congrArg Fin.val h
    change 2 + j.val = 0 at h'
    omega
  obtain ⟨y, he, hm, ho, hr⟩ := (aliased.code_spec fr (fun _ => 1) tmp hi hd hf
    (fun _ => by decide)).2 1 (0, 0) (initial 1 0 1 (fun _ => 0))
      (by
        constructor
        · intro i
          fin_cases i <;> decide
        · exact fun _ => fits_zero 1)
      (by funext i; fin_cases i <;> rfl) ⟨trivial, trivial⟩ (by decide)
  change ∀ i : Fin 6, i ≠ fr → (∀ j : Fin 3, tmp j ≠ i) →
    y.regs i = (initial 1 0 1 (fun _ => 0)).regs i at hr
  exact ⟨y, he, hm, ho 0, hr 1 (by decide) (fun j h => by
    have h' := congrArg Fin.val h
    change 2 + j.val = 1 at h'
    omega)⟩

-- Both outputs may be empty: two writes share their one mandatory extra word.
private def emptyResults :=
  (Realizes.writeWitness (B := .exact) pairWords 0 1).bind
    (Realizes.writeWitness (appendWords pairWords
      (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding) 0 1)

private def writeInitial : Data 6 := ⟨![2, 1, 3, 1, 1, 1], fun _ => 1⟩

example : ∃ y, ExecWithin 2 (emptyResults.code 0 ![1, 2] (fun _ => 3))
    writeInitial y 4 ∧ y.mem = Function.update (fun _ => 1) 1 3 ∧
    y.regs 0 = 2 ∧ y.regs 1 = 1 ∧ y.regs 2 = 3 ∧ y.regs 5 = 1 := by
  obtain ⟨y, he, hm, _, hr⟩ := (emptyResults.code_spec 0 ![1, 2] (fun _ => 3)
    (by
      change Function.Injective (fun _ : Fin 1 => (3 : Fin 6))
      exact fun _ _ _ => Subsingleton.elim _ _)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (fun _ => by decide) (by intro i; fin_cases i <;> decide)).2 2 (1, 3) writeInitial
      (by
        constructor
        · intro i
          fin_cases i <;> decide
        · intro a
          change Fits 2 1
          decide)
      (by funext i; fin_cases i <;> rfl) ⟨trivial, trivial⟩ (by decide)
  have hmem := congrArg Memory.State.mem hm
  have hfront := congrArg Memory.State.frontier hm
  refine ⟨y, he, ?_, hfront, hr 1 (by decide) (fun _ => by decide),
    hr 2 (by decide) (fun _ => by decide), hr 5 (by decide) (fun _ => by decide)⟩
  change y.mem = Function.update (Function.update (fun _ => 1) 1 3) 1 3 at hmem
  simpa only [Function.update_idem] using hmem

end CslibFrontierTests.WordRAMRealizationBindScratch

end WordRAMRealizationBindScratchSection

/-! ## WordRAMRealizationBranch -/

section WordRAMRealizationBranchSection

/-! The branch that needs `1` is taken only when an input word is positive. Thus the same fixed
program also works at width zero on two zero inputs, without requiring `Fits 0 1`. -/


open Cslib.WordRAM Cslib.WordRAM.Realization

namespace WordRAMRealizationBranchTests

def input : (Fin 2 → ℕ) ↪ (Fin 2 → ℕ) := Function.Embedding.refl _

def output : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

theorem branch_fits_on_selected_path : Realizes .exact
    (fun v => if v 0 < v 1 then pure 1 else pure 0) input output
    (fun _ _ _ => True) (fun _ _ => 3) := by
  have hp := Realizes.glue input
    (GlueComputes.const (B := .exact) (P := fun _ : Fin 2 → ℕ => True)
      (bound := fun _ => 1) 1 (fun _ _ => le_rfl))
  have hn := Realizes.glue input
    (GlueComputes.const (B := .exact) (P := fun _ : Fin 2 → ℕ => True)
      (bound := fun _ => 0) 0 (fun _ _ => le_rfl))
  have h := Realizes.branch (.lt 0 1) hp hn
  apply h.consequence
  · intro w d s hwords hmem hs
    by_cases hd : d 0 < d 1
    · simp only [test, Cond.Holds, input, Function.Embedding.refl_apply,
        ite_eq_left hd]
      exact ⟨trivial, (hwords 1).of_le (by change 1 ≤ d 1; omega)⟩
    · simp only [test, Cond.Holds, input, Function.Embedding.refl_apply,
        ite_eq_right hd]
      exact ⟨trivial, fits_zero w⟩
  · intro d s
    split <;> exact le_rfl

example : ¬ Fits 0 1 := by decide

example : ¬ test (.lt 0 1) (fun _ : Fin 2 => 0) := by decide

end WordRAMRealizationBranchTests

end WordRAMRealizationBranchSection

/-! ## WordRAMRealizationBranchWitness -/

section WordRAMRealizationBranchWitnessSection

/-! One fixed native conditional selects between two allocating arms. The shared Backend keeps
the supplied two-word scratch bank and factor six. Both paths retain the complete dirty memory
update, frontier and live arguments; their admission is only that of the selected allocation.
These are body executions: argument delivery, host observation and halt are not charged. -/


namespace CslibFrontierTests.WordRAMRealizationBranchWitness

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

abbrev Input := Fin 3 → ℕ
abbrev input : Input ↪ Input := .refl _
abbrev word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

def allocatingBranch := Realizes.Witness.branch (.eq 0 1)
  (Realizes.allocWitness input 1) (Realizes.allocWitness input 2)

def certificates (_ : Unit) : Certificate .exact := ⟨allocatingBranch⟩

-- Each arm needs two auxiliary words, but only their maximum is reserved.
example : allocatingBranch.scratchSize = 2 := rfl
example : allocatingBranch.factor = 6 := rfl
example (d : Input) (s : Memory.State) : (certificates ()).work d s = 2 := by
  change (if test (.eq 0 1) d then 0 else 0) + 2 = 2
  split <;> rfl

/-- The supplied branch packs into eight registers through the existing Backend. -/
theorem registers_eq : Backend.registers certificates = 8 := by decide
private theorem factor_eq : Backend.factor certificates = 6 := by decide

-- The previous sum reservation would use ten registers in this same Backend layout:
-- three inputs, one result, four auxiliary words, one extra word and the frontier.
example : Backend.registers certificates + 2 = 3 + (1 + (2 + 2) + 1) + 1 := by
  rw [registers_eq]

-- The constructor also handles a zero-scratch alternative without adding its scratch twice.
example : (Realizes.Witness.branch (.eq 0 1)
    (Realizes.allocWitness input 1) (Realizes.readWitness (B := .exact) input 2)).scratchSize = 2 :=
  rfl

private def count (d : Input) : ℕ := if d 0 = d 1 then d 1 else d 2

private theorem program_eq (d : Input) : (certificates ()).prog d = Memory.alloc (count d) := by
  change (if d 0 = d 1 then Memory.alloc (d 1) else Memory.alloc (d 2)) = _
  unfold count
  split <;> rfl

private noncomputable abbrev frontier := Backend.frontier certificates
private noncomputable abbrev outputReg := Backend.tmp certificates () 0

-- This uses the same fixed body and generic execution theorem at every width and runtime input.
private theorem runs {w : ℕ} (d : Input) (x : Data (Backend.registers certificates))
    (hx : x.Bounded w) (hin : ∀ i, Fits w (d i))
    (hv : Fits w (x.regs frontier + count d)) :
    ∃ y n, Exec w (Backend.code certificates ()) (Backend.install certificates () d x) y n ∧
      n ≤ 6 * (count d + 4) ∧
      y.mem = clear x.mem (x.regs frontier) (count d) ∧
      y.regs frontier = x.regs frontier + count d ∧
      y.regs outputReg = x.regs frontier ∧ y.Bounded w ∧
      (∀ i, y.regs (Backend.src certificates () i) =
        (Backend.install certificates () d x).regs (Backend.src certificates () i)) := by
  have hvalid : (Memory.spec w).ValidHistory (memoryState frontier x)
      ((Memory.spec w).clientHistory (memoryState frontier x) ((certificates ()).prog d)) := by
    rw [program_eq]
    exact ⟨hv, trivial⟩
  have hsafe : (certificates ()).safe w d (memoryState frontier x) := by
    change if test (.eq 0 1) d then True else True
    split <;> trivial
  obtain ⟨y, n, he, hn, hm, hout, hy, hframe⟩ :=
    Backend.exists_exec_frame certificates () d hx hin hsafe hvalid
  rw [program_eq] at hn hm hout
  have hwork : (certificates ()).work d (memoryState frontier x) = 2 := by
    change (if test (.eq 0 1) d then 0 else 0) + 2 = 2
    split <;> rfl
  rw [factor_eq, hwork] at hn
  change n ≤ 6 * ((count d + 1) + 2 + 1) at hn
  change memoryState frontier y =
    ⟨clear x.mem (x.regs frontier) (count d), x.regs frontier + count d⟩ at hm
  have ho := hout (0 : Fin 1)
  change y.regs outputReg = x.regs frontier at ho
  refine ⟨y, n, he, by omega, congrArg Memory.State.mem hm,
    congrArg Memory.State.frontier hm, ho, hy, ?_⟩
  intro i
  exact hframe _ (Backend.src_ne_frontier certificates () i)
    (fun j => (Backend.src_ne_tmp certificates () () i j).symm)

private noncomputable def dirty : Data (Backend.registers certificates) :=
  ⟨fun _ => 1, fun _ => 3⟩

private theorem dirty_bounded : dirty.Bounded 2 := by
  constructor
  · intro i; change Fits 2 1; decide
  · intro a; change Fits 2 3; decide

-- Equal selector/left count: allocate one cell, retaining the next dirty cell and all others.
example : ∃ y n, Exec 2 (Backend.code certificates ())
      (Backend.install certificates () ![1, 1, 2] dirty) y n ∧ n ≤ 30 ∧
      y.mem = clear dirty.mem 1 1 ∧ y.regs frontier = 2 ∧ y.regs outputReg = 1 ∧
      y.mem 1 = 0 ∧ y.mem 2 = 3 ∧ y.mem 9 = 3 := by
  obtain ⟨y, n, he, hn, hm, hf, ho, -, -⟩ :=
    runs ![1, 1, 2] dirty dirty_bounded (by intro i; fin_cases i <;> decide) (by decide)
  exact ⟨y, n, he, hn, hm, hf, ho, by rw [hm]; decide,
    by rw [hm]; decide, by rw [hm]; decide⟩

-- Unequal selector/left count: the SAME body allocates two cells instead.
example : ∃ y n, Exec 2 (Backend.code certificates ())
      (Backend.install certificates () ![0, 1, 2] dirty) y n ∧ n ≤ 36 ∧
      y.mem = clear dirty.mem 1 2 ∧ y.regs frontier = 3 ∧ y.regs outputReg = 1 ∧
      y.mem 1 = 0 ∧ y.mem 2 = 0 ∧ y.mem 9 = 3 := by
  obtain ⟨y, n, he, hn, hm, hf, ho, -, -⟩ :=
    runs ![0, 1, 2] dirty dirty_bounded (by intro i; fin_cases i <;> decide) (by decide)
  exact ⟨y, n, he, hn, hm, hf, ho, by rw [hm]; decide,
    by rw [hm]; decide, by rw [hm]; decide⟩

-- The unused allocation count fits as an input word, but its end address does not fit.
example : ¬ Fits 2 (1 + 3) := by decide

example : ∃ y n, Exec 2 (Backend.code certificates ())
      (Backend.install certificates () ![1, 1, 3] dirty) y n ∧
      y.mem = clear dirty.mem 1 1 ∧ y.regs frontier = 2 := by
  obtain ⟨y, n, he, -, hm, hf, -, -, -⟩ :=
    runs ![1, 1, 3] dirty dirty_bounded (by intro i; fin_cases i <;> decide) (by decide)
  exact ⟨y, n, he, hm, hf⟩

example : ∃ y n, Exec 2 (Backend.code certificates ())
      (Backend.install certificates () ![0, 3, 1] dirty) y n ∧
      y.mem = clear dirty.mem 1 1 ∧ y.regs frontier = 2 := by
  obtain ⟨y, n, he, -, hm, hf, -, -, -⟩ :=
    runs ![0, 3, 1] dirty dirty_bounded (by intro i; fin_cases i <;> decide) (by decide)
  exact ⟨y, n, he, hm, hf⟩

-- The selected allocator does not materialize one on its empty-allocation path at width zero.
example : ∃ y n, Exec 0 (Backend.code certificates ())
      (Backend.install certificates () (fun _ => 0)
        ⟨fun _ => 0, fun _ => 0⟩) y n ∧ n ≤ 24 ∧
      y.mem = (fun _ => 0) ∧ y.regs frontier = 0 ∧ y.regs outputReg = 0 := by
  obtain ⟨y, n, he, hn, hm, hf, ho, -, -⟩ :=
    runs (fun _ => 0) ⟨fun _ => 0, fun _ => 0⟩
      ⟨fun _ => fits_zero _, fun _ => fits_zero _⟩ (fun _ => fits_zero _) (fits_zero _)
  refine ⟨y, n, he, hn, ?_, hf, ho⟩
  simpa [count, clear, Block.Owns] using hm

-- The negative path also handles an empty allocation, retaining arbitrary fitting dirty cells.
example : ∃ y n, Exec 1 (Backend.code certificates ())
      (Backend.install certificates () ![1, 0, 0]
        ⟨fun _ => 0, fun _ => 1⟩) y n ∧ n ≤ 24 ∧
      y.mem = (fun _ => 1) ∧ y.regs frontier = 0 := by
  obtain ⟨y, n, he, hn, hm, hf, -, -, -⟩ :=
    runs (w := 1) ![1, 0, 0] ⟨fun _ => 0, fun _ => 1⟩
      ⟨fun _ => fits_zero _, fun _ => by change Fits 1 1; decide⟩
      (by intro i; fin_cases i <;> decide) (by decide)
  refine ⟨y, n, he, hn, ?_, hf⟩
  simpa [count, clear, Block.Owns] using hm

-- An arm may even have an impossible explicit domain; the other domain still suffices.
private def forbiddenArm : Realizes.Witness .exact (fun d : Input => Memory.alloc (d 2))
    input word (fun _ _ _ => False) (fun _ _ => 0) where
  scratchSize := 2
  factor := 4
  code := (Realizes.allocWitness input 2).code
  code_spec := by
    intro r f src tmp hi hd hf hs
    refine ⟨((Realizes.allocWitness input 2).code_spec f src tmp hi hd hf hs).1, ?_⟩
    intro w d x hx hin hsafe
    exact hsafe.elim

private def restrictedCertificates (_ : Unit) : Certificate .exact :=
  ⟨Realizes.Witness.branch (.eq 0 1) (Realizes.allocWitness input 1) forbiddenArm⟩

example : Backend.code restrictedCertificates () = Backend.code certificates () := rfl

example : ∃ y n, Exec 2 (Backend.code restrictedCertificates ())
    (Backend.install restrictedCertificates () ![1, 1, 3] dirty) y n := by
  obtain ⟨y, n, he, -⟩ := Backend.exists_exec restrictedCertificates () ![1, 1, 3]
    dirty_bounded (by intro i; fin_cases i <;> decide) (by
      change if (1 : ℕ) = 1 then True else False
      decide) (by
      change Fits 2 (1 + 1) ∧ True
      decide)
  exact ⟨y, n, he⟩

end CslibFrontierTests.WordRAMRealizationBranchWitness

end WordRAMRealizationBranchWitnessSection

/-! ## WordRAMRealizationReindex -/

section WordRAMRealizationReindexSection

/-!
# Re-layout a memory read without runtime computation

The original one-word read certificate selects the second word of a larger faithful
environment. Native execution returns the maximal four-bit word, retains the unused first
input and the entire memory/frontier, and pays the unchanged memory-query charge.
-/


namespace Cslib.WordRAM.Realization.Tests.Reindex

open Cslib.DataStructure

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
private abbrev environment : ℕ × ℕ ↪ (Fin 2 → ℕ) := appendWords word word

private theorem readSecond :
    Realizes .exact (fun d : ℕ × ℕ => Memory.read d.2) environment word
      (fun _ _ _ => True) (fun _ _ => 0) :=
  (Realizes.read word 0).reindex Prod.snd environment ![1]
    (by intro d i; fin_cases i; rfl)

/-- Reindexing preserves the unused input word and the inaccessible memory tail. -/
theorem readSecond_native : ∃ r C, ∃ code : Code .exact r, ∃ x y : Data r,
    ∃ result tag frontier : Fin r,
      x.Bounded 4 ∧ x.regs tag = 7 ∧
      ExecWithin 4 code x y (C * 2) ∧ y.regs result = 15 ∧ y.regs tag = 7 ∧
      y.mem 100 = 5 ∧ y.regs frontier = 4 ∧ ¬code.ReadsWidth := by
  obtain ⟨n, C, emit, he⟩ := readSecond
  let r := 3 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 2 → Fin r := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨3 + i.val, by omega⟩
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [tmp] at this
    omega
  have hd (i : Fin 2) (j : Fin (1 + n + 1)) : src i ≠ tmp j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, tmp] at this
    have := i.isLt
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [tmp, frontier] at this
    omega
  have hs (i : Fin 2) : src i ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, frontier] at this
    omega
  let x : Data r := ⟨fun i => if i = src 0 then 7 else if i = src 1 then 2 else
    if i = frontier then 4 else 0, fun a => if a = 2 then 15 else 5⟩
  have hx : x.Bounded 4 := by
    constructor
    · intro i
      change Fits 4 (if i = src 0 then 7 else if i = src 1 then 2 else
        if i = frontier then 4 else 0)
      split_ifs <;> decide
    · intro a
      change Fits 4 (if a = 2 then 15 else 5)
      split_ifs <;> decide
  have hin : x.regs ∘ src = environment (7, 2) := by
    funext i
    fin_cases i <;> rfl
  have hm : memoryState frontier x =
      (⟨fun a => if a = 2 then 15 else 5, 4⟩ : Memory.State) := rfl
  have hv : (Memory.spec 4).ValidHistory (memoryState frontier x)
      ((Memory.spec 4).clientHistory (memoryState frontier x) (Memory.read 2)) := by
    rw [hm]
    decide
  obtain ⟨hnw, hrun⟩ := he frontier src tmp hi hd hf hs
  obtain ⟨y, hy, hmem, hout, hframe⟩ := hrun 4 (7, 2) x hx hin trivial hv
  rw [hm] at hy hmem hout
  have htag := hframe (src 0) (hs 0) (fun j => (hd 0 j).symm)
  refine ⟨r, C, emit frontier src tmp, x, y, tmp 0, src 0, frontier, hx, ?_, hy,
    hout 0, ?_, congrArg (fun s : Memory.State => s.mem 100) hmem,
    congrArg Memory.State.frontier hmem, hnw⟩
  · simp [x]
  · simpa [x] using htag

end Cslib.WordRAM.Realization.Tests.Reindex

end WordRAMRealizationReindexSection
