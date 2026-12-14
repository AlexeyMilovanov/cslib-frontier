/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.Recursive.Fibonacci
import CslibFrontier.Algorithms.WordRAM.Recursive.Reverse
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CopySum
import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.Procedure.Compile
import CslibFrontier.Computability.WordRAM.Procedure.Notation
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMCall -/

section WordRAMCallSection

/-!
# A framed call with argument delivery and a memory write

The callee increments its argument and writes the result to memory address one. The caller
delivers the argument, retrieves the result, and retains its unrelated control register and
all other memory cells. Unused registers and memory may exceed the word bound. All five actual
instructions are included in the budget.
-/

namespace CslibFrontierTests.WordRAMCall

open Cslib.WordRAM

private def bank : Fin 2 → Fin 4 := ![1, 2]

private def increment : Code .standard 2 :=
  .seq (.op (.const 1 1)) (.seq (.op (.bin .add 0 0 1)) (.op (.store 1 0)))

private theorem exec_increment {w : ℕ} (x : Data 2) (hfit : Fits w (x.regs 0 + 1)) :
    ∃ y, ExecWithin w increment x y 3 ∧
      y.regs 0 = x.regs 0 + 1 ∧ y.mem 1 = x.regs 0 + 1 ∧
      ∀ p ≠ 1, y.mem p = x.mem p := by
  let y := x.set 1 1 |>.set 0 (x.regs 0 + 1) |>.write 1 (x.regs 0 + 1)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · have h1 : Fits w 1 := hfit.of_le (by omega)
    ram_eval [increment, y, h1, hfit]
  · simp [y]
  · simp [y]
  · intro p hp
    simp [y, hp]

private def caller : Code .standard 4 :=
  .seq (.op (.copy 1 0)) (.seq (increment.rename bank) (.op (.copy 0 1)))

private theorem exec_caller {w : ℕ} (x : Data 4) (hfit : Fits w (x.regs 0 + 1)) :
    ∃ y, ExecWithin w caller x y 5 ∧
      y.regs 0 = x.regs 0 + 1 ∧ y.regs 3 = x.regs 3 ∧
      y.mem 1 = x.regs 0 + 1 ∧ ∀ p ≠ 1, y.mem p = x.mem p := by
  have hcall := exec_increment ((x.set 1 (x.regs 0)).comap bank)
    (by simpa [bank] using hfit)
  unfold caller
  apply ExecWithin.call (tCont := 1) (show bank.Injective by decide) ExecWithin.copy hcall
  intro y ⟨hy, hm, hframe⟩ hregs
  have hresult : y.regs 1 = x.regs 0 + 1 := by simpa [bank] using hy
  have hcontrol : y.regs 3 = x.regs 3 := by
    simpa using hregs 3 (by decide)
  refine ⟨y.set 0 (y.regs 1), ExecWithin.copy, ?_, ?_, ?_, ?_⟩
  · simpa using hresult
  · simpa using hcontrol
  · simpa [bank] using hm
  · simpa using hframe

-- The call succeeds although the untouched register and the unused memory do not fit width four.
example :
    let x : Data 4 := ⟨![5, 99, 99, 99], fun p => 16 + p⟩
    ¬x.Bounded 4 ∧ ∃ y, ExecWithin 4 caller x y 5 ∧
      y.regs 0 = 6 ∧ y.regs 3 = 99 ∧ y.mem 1 = 6 ∧ y.mem 2 = 18 := by
  dsimp only
  constructor
  · intro hx
    exact (by decide : ¬Fits 4 99) (hx.1 3)
  · obtain ⟨y, hy, hr, hc, hm, hframe⟩ :=
      exec_caller (w := 4) ⟨![5, 99, 99, 99], fun p => 16 + p⟩ (by decide)
    exact ⟨y, hy, hr, hc, hm, hframe 2 (by decide)⟩

end CslibFrontierTests.WordRAMCall

end WordRAMCallSection

/-! ## WordRAMCallAutomation -/

section WordRAMCallAutomationSection

/-!
# Contract calls inside symbolic execution

An actual read-only routine is called in a proper register bank from an arbitrary dirty caller.
The continuation writes the returned word to memory and preserves the outside register frame.
The call charges its own instructions; neither a wrong routine nor a smaller total is accepted.
The same calls with exact-count contracts (`Exec` and `WP.Exact`) charge exactly the callee's
instructions, and a wrong total count is not accepted. A failed call names the goal and the
contracts accepted there.
-/

namespace CslibFrontierTests.WordRAMCallAutomation

open Cslib.WordRAM

private abbrev a : Fin 2 := 0
private abbrev b : Fin 2 := 1
private abbrev out : Fin 4 := 0
private abbrev result : Fin 4 := 2
private abbrev dest : Fin 4 := 3

private def readThird : Code .standard 2 := ram[ a ← #3; b ← *a ]

private theorem readThird_spec {w : ℕ} (x : Data 2) (h3 : Fits w 3)
    :
    ∃ y, ExecWithin w readThird x y 2 ∧ y.mem = x.mem ∧ y.regs 1 = x.mem 3 := by
  wram_exec [readThird, h3]
  wram_simp

private def bank (i : Fin 2) : Fin 4 := ⟨i.val + 1, by omega⟩

private theorem bank_injective : bank.Injective := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp only [bank] at this
  omega

private def caller : Code .standard 4 :=
  .seq (ram[ dest ← #9 ]) (.seq (readThird.rename bank) (ram[ out ← result; *dest ← out ]))

/-- All five actual instructions are charged; arbitrary unused registers/memory need not fit. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) :
    ∃ y, ExecWithin w caller x y 5 ∧ y.mem 9 = x.mem 3 ∧
      y.regs 3 = 9 ∧ ∀ a, a ≠ 9 → y.mem a = x.mem a := by
  wram_exec [caller, h9]
  wram_call (readThird_spec _ (h9.of_le (by omega))) renamed bank_injective with
    y ⟨⟨hm, hv⟩, hf⟩
  have h3 : y.regs 3 = 9 := hf 3 (by
    intro j hj
    have := congrArg Fin.val hj
    dsimp only [bank] at this
    omega)
  change y.regs result = x.mem 3 at hv
  wram_exec [hv, h3]
  wram_simp [hm, h3]
  intro a ha
  wram_simp [ha, hm]

/-- Existing time-indexed specifications retain their returned charge in the continuation. -/
example {w k : ℕ} {c : Code .standard 4} {x : Data 4}
    (h : WP w c x (fun y t => t ≤ k ∧ y.mem = x.mem)) :
    WP w (.seq c (.op (.copy 0 0))) x (fun y t => t ≤ k + 1 ∧ y.mem = x.mem) := by
  apply WP.seq
  wram_call h with y t ⟨ht, hm⟩
  wram_exec
  wram_simp [ht, hm]

/-- A different routine's theorem cannot cross the named call. -/
example {w : ℕ} (x : Data 2)
    (_h : ∃ y, ExecWithin w (.op (.copy 0 0) : Code .standard 2) x y 1 ∧ True)
    (h3 : Fits w 3) :
    WP w readThird x (fun y t => t = 2 ∧ y.regs 1 = x.mem 3) := by
  fail_if_success wram_call _h with y _
  wram_call (readThird_spec x h3) with y ⟨_, hy⟩
  exact ⟨trivial, hy⟩

/-- The callee's two-instruction allowance cannot be discarded by its continuation. -/
example {w : ℕ} (x : Data 2) (h3 : Fits w 3) :
    WP w readThird x (fun _ t => t ≤ 2) := by
  fail_if_success
    have : WP w readThird x (fun _ t => t ≤ 1) := by
      wram_call (readThird_spec x h3) with y _
      decide
  wram_call (readThird_spec x h3) with y _
  trivial

/-- A real instruction cannot be assigned zero allowance, even with valid word fits. -/
example (x : Data 4) :
    ∃ y, ExecWithin (B := .standard) 8 (ram[ out ← #3 ]) x y 1 ∧ y.regs 0 = 3 := by
  fail_if_success
    have : ∃ y, ExecWithin (B := .standard) 8 (ram[ out ← #3 ]) x y 0 ∧ y.regs 0 = 3 := by
      wram_exec
      wram_simp
  wram_exec
  wram_simp

/-- Polynomial envelopes and calling conventions do not supply missing exact word fits. -/
example : ¬ Fits 2 4 := by decide

/-! ## Exact instruction counts -/

private theorem readThird_exact {w : ℕ} (x : Data 2) (h3 : Fits w 3) :
    ∃ y, Exec w readThird x y 2 ∧ y.mem = x.mem ∧ y.regs 1 = x.mem 3 := by
  wram_exec [readThird, h3]
  wram_simp

/-- An exact contract called in a renamed bank: the call contributes exactly its two instructions
to the total of five, and the continuation keeps the outside register frame. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) :
    ∃ y, Exec w caller x y 5 ∧ y.mem 9 = x.mem 3 ∧
      y.regs 3 = 9 ∧ ∀ a, a ≠ 9 → y.mem a = x.mem a := by
  wram_exec [caller, h9]
  wram_call (readThird_exact _ (h9.of_le (by omega))) renamed bank_injective with
    y ⟨⟨hm, hv⟩, hf⟩
  have h3 : y.regs 3 = 9 := hf 3 (by
    intro j hj
    have := congrArg Fin.val hj
    dsimp only [bank] at this
    omega)
  change y.regs result = x.mem 3 at hv
  wram_exec [hv, h3]
  wram_simp [hm, h3]
  intro a ha
  wram_simp [ha, hm]

/-- A wrong total count is not accepted: after the exact call, the claim of four instructions
remains as the false goal `1 + 1 + 2 + 1 = 4`, the call charging exactly its two instructions. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) (h : (5 : ℕ) = 4) :
    ∃ y, Exec w caller x y 4 ∧ y.mem 9 = x.mem 3 := by
  wram_exec [caller, h9]
  wram_call (readThird_exact _ (h9.of_le (by omega))) renamed bank_injective with
    y ⟨⟨hm, hv⟩, hf⟩
  have h3 : y.regs 3 = 9 := hf 3 (by
    intro j hj
    have := congrArg Fin.val hj
    dsimp only [bank] at this
    omega)
  change y.regs result = x.mem 3 at hv
  wram_exec [hv, h3]
  refine ⟨?_, by wram_simp [hm, h3]⟩
  show 1 + 1 + 2 + 1 = 4
  exact h

/-- Time-indexed `WP.Exact` specifications retain their exact returned count in the
continuation. -/
example {w k : ℕ} {c : Code .standard 4} {x : Data 4}
    (h : WP.Exact w c x (fun y t => t = k ∧ y.mem = x.mem)) :
    WP.Exact w (.seq c (.op (.copy 0 0))) x (fun y t => t = k + 1 ∧ y.mem = x.mem) := by
  apply WP.Exact.seq
  wram_call h with y t ⟨ht, hm⟩
  wram_exec
  wram_simp [ht, hm]

/-- A contract stated in the generic framework composes directly with Word-RAM notation. -/
example {w k : ℕ} {c : Code .standard 4} (x : Data 4)
    (h : ∀ x, Cslib.Program.WP (instructionSet w .standard 4) c x (fun _ t => t = k)) :
    Cslib.Program.WP (instructionSet w .standard 4) (.seq c (ram[out ← out])) x
      (fun _ t => t = k + 1) := by
  wram_call h with y t ht
  wram_exec
  omega

/-- The exact count of a time-indexed specification cannot be replaced by a different one. -/
example {w k : ℕ} {c : Code .standard 4} {x : Data 4}
    (h : WP.Exact w c x (fun _ t => t = k)) :
    WP.Exact w (.seq c (.op (.copy 0 0))) x (fun _ t => t = k + 1) := by
  fail_if_success
    have : WP.Exact w (.seq c (.op (.copy 0 0))) x (fun _ t => t = k) := by
      apply WP.Exact.seq
      wram_call h with y t ht
      wram_exec
      omega
  apply WP.Exact.seq
  wram_call h with y t ht
  wram_exec
  omega

/-! ## Auto-discharge, witness retention, direct contracts, and seq peeling -/

private def bumpParam (k : ℕ) : Code .standard 4 := ram[ out ← #k ]

private theorem bumpParam_spec {w : ℕ} (k : ℕ) (x : Data 4) (hk : Fits w k) :
    ∃ y, ExecWithin w (bumpParam k) x y 1 ∧ y.regs out = k := by
  wram_exec [bumpParam, hk]
  wram_simp

/-- Witness-preserving `wram_call` supplies `ExecWithin` to `regs_frame` automatically,
including for a parameterized callee with a free `ℕ` constant. -/
example {w : ℕ} (k v : ℕ) (x : Data 4) (hk : Fits w k) (hdest : x.regs dest = v) :
    ∃ y, ExecWithin w (.seq (bumpParam k) (.op (.copy 2 3))) x y 2 ∧
      y.regs out = k ∧ y.regs result = v := by
  refine WP.exists_execWithin ?_
  wram_call (bumpParam_spec k) [hk] with y hy
  have hd : y.regs dest = v := by regs_frame
  wram_exec *
  wram_simp [hy, hd]

/-- Direct `ExecWithin` contract without `with`, and `renamed` omitting explicit `hf`. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) :
    ∃ y, ExecWithin w caller x y 5 ∧ y.mem 9 = x.mem 3 ∧ y.regs dest = 9 := by
  wram_exec [caller, h9]
  have h3 : Fits w 3 := h9.of_le (by omega)
  wram_call readThird_spec renamed with y ⟨⟨hm, hv⟩, _⟩
  wram_exec * [hv]
  wram_simp * [hm]

example {w : ℕ} (x : Data 4) (h3 : Fits w 3) (hv : x.regs dest = 42) :
    WP w (.seq (bumpParam 3) (.op (.copy 0 3))) x (fun y t => t ≤ 2 ∧ y.regs 0 = 42) := by
  have he : ExecWithin w (bumpParam 3) x (x.set out 3) 1 := by
    unfold bumpParam; wram_exec [h3]
  wram_call he
  wram_exec *
  wram_simp [hv]

/-! ## Failure messages

When no rule applies, `wram_call` names the goal and the contracts it accepts there, followed by
Lean's error for the rule that matches the contract or by the contract's type. -/

/--
error: wram_call: the contract does not apply to the goal
  WP w readThird x fun x t => t = 2
The contract must have type `∃ y, ExecWithin w c x y T ∧ P y` or `WP w c x Q'`.
-/
#guard_msgs (substring := true) in
example {w : ℕ} (x : Data 2)
    (h : ∃ y, ExecWithin w (.op (.copy 0 0) : Code .standard 2) x y 1 ∧ True) :
    WP w readThird x (fun _ t => t = 2) := by
  wram_call h with y _

/--
error: wram_call: the contract does not apply to the goal
  WP w readThird x fun x t => t = 2
The contract must have type `∃ y, ExecWithin w c x y T ∧ P y` or `WP w c x Q'`.
The contract has type
  WP.Exact w readThird x fun x t => t = 2
-/
#guard_msgs in
example {w : ℕ} (x : Data 2) (h : WP.Exact w readThird x (fun _ t => t = 2)) :
    WP w readThird x (fun _ t => t = 2) := by
  wram_call h with y _

/--
error: wram_call: expected a goal `WP w c x Q` or `WP.Exact w c x Q`, which `wram_exec` leaves
at a routine, got
  ∃ y, ExecWithin w readThird x y 2
-/
#guard_msgs (whitespace := lax) in
example {w : ℕ} (x : Data 2) (h : ∃ y, ExecWithin w readThird x y 2 ∧ True) :
    ∃ y, ExecWithin w readThird x y 2 := by
  wram_call h with y _

/--
error: wram_call: the contract does not apply to the goal
  WP w (Code.rename bank readThird) x fun x t => t = 2
For the goal `WP w (c.rename f) x Q`, the contract must have type
`∃ y, ExecWithin w c (x.comap f) y T ∧ P y`, with `hf : f.Injective`.
-/
#guard_msgs (whitespace := lax, substring := true) in
example {w : ℕ} (x : Data 4) (h : ∃ y, ExecWithin w readThird (Data.init []) y 2 ∧ True) :
    WP w (readThird.rename bank) x (fun _ t => t = 2) := by
  wram_call h renamed bank_injective with y _

end CslibFrontierTests.WordRAMCallAutomation

end WordRAMCallAutomationSection

/-! ## WordRAMCanonicalCall -/

section WordRAMCanonicalCallSection

/-!
# Canonical register-bank continuations

A permuted finite bank writes memory before returning. The caller continues with that actual
memory, using its preserved destination register. Unused caller words may be arbitrarily dirty.
A failed call names the goal and the contracts accepted there, and the words `renamed` and
`canonical` of the call forms remain identifiers.
-/

namespace CslibFrontierTests.WordRAMCanonicalCall

open Cslib.WordRAM

private abbrev a : Fin 2 := 0
private abbrev b : Fin 2 := 1
private abbrev dest : Fin 4 := 3
private abbrev out : Fin 4 := 0

private def bank : Fin 2 → Fin 4 := ![2, 0]
private def writeSeven : Code .standard 2 := ram[ a ← #3; b ← #7; *a ← b ]

private theorem writeSeven_spec {w : ℕ} (x : Data 2) (h7 : Fits w 7) :
    ∃ y, ExecWithin w writeSeven x y 3 ∧
      y.mem = Function.update x.mem 3 7 ∧ y.regs 1 = 7 ∧ y.regs 0 = 3 := by
  wram_exec [writeSeven, h7, h7.of_le (show 3 ≤ 7 by decide)]
  wram_simp [Data.write_mem]

private def caller : Code .standard 4 :=
  .seq (ram[ dest ← #9 ]) (.seq (writeSeven.rename bank) (ram[ *dest ← out ]))

/-- Both stores are visible; outside registers survive without a global bounded-state premise. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) :
    ∃ y, ExecWithin w caller x y 5 ∧ y.mem 3 = 7 ∧ y.mem 9 = 7 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 3 = 9 ∧ y.regs 2 = 3 ∧
      ∀ a, a ≠ 3 → a ≠ 9 → y.mem a = x.mem a := by
  wram_exec [caller, h9]
  wram_call (writeSeven_spec _ (h9.of_le (by omega))) canonical
    (by decide : bank.Injective) with y ⟨hm, hv, ha⟩
  wram_exec [hv]
  wram_simp [hm, hv, ha, Function.update_apply]
  intro a ha hb
  wram_simp [ha, hb, hm, Function.update_apply]

/-- Canonical calls retain the routine's full allowance. -/
example (x : Data 4) :
    WP 8 (writeSeven.rename bank) x (fun y t => t ≤ 3 ∧ y.mem 3 = 7) := by
  fail_if_success
    have : WP 8 (writeSeven.rename bank) x (fun _ t => t ≤ 2) := by
      wram_call (writeSeven_spec _ (by decide)) canonical
        (by decide : bank.Injective) with y _
      decide
  wram_call (writeSeven_spec _ (by decide)) canonical
    (by decide : bank.Injective) with y ⟨hm, _, _⟩
  wram_simp [hm, Function.update_apply]

/-- An inside-bank register uses the actual returned value, even when it was an input. -/
example (x : Data 4) (y : Data 2) (h : y.regs 0 = 23) :
    (y.extend bank x).regs 2 = 23 := by
  wram_simp [h]

/-- The empty bank preserves every register and still takes the returned memory. -/
example (x : Data 4) (y : Data 0) (i : Fin 4) :
    (y.extend Fin.elim0 x).regs i = x.regs i ∧ (y.extend Fin.elim0 x).mem = y.mem := by
  exact ⟨Data.extend_regs_of_forall_ne _ _ _ (fun j => j.elim0), rfl⟩

/-- Symbolic banks can use the explicit equations without finite-bank evaluation. -/
example {r s : ℕ} (f : Fin r → Fin s) (hf : f.Injective)
    (x : Data s) (y : Data r) (i : Fin r) :
    ((y.set i 23).extend f (x.set (f i) 99)).regs (f i) = 23 := by
  rw [Data.extend_regs_of_eq hf _ _ i (f i) rfl]
  exact Data.set_regs_self y i 23

/-- Colliding bank entries cannot satisfy the canonical call rule's injection premise. -/
example : ¬ Function.Injective (fun _ : Fin 2 => (0 : Fin 4)) := by decide

/-- A register frame alone supplies no memory frame. -/
example : ∃ x : Data 4, ∃ y : Data 2,
    (y.extend bank x).regs 1 = x.regs 1 ∧ (y.extend bank x).mem 8 ≠ x.mem 8 := by
  refine ⟨⟨fun _ => 1000, fun _ => 17⟩, ⟨fun _ => 3, fun _ => 29⟩, ?_, by decide⟩
  wram_simp

/-! ## Failure messages -/

/--
error: wram_call: the contract does not apply to the goal
  WP 8 (Code.rename bank writeSeven) x fun x t => t ≤ 3
For the goal `WP w (c.rename f) x Q`, the contract must have type
`∃ y, ExecWithin w c (x.comap f) y T ∧ P y`, with `hf : f.Injective`.
-/
#guard_msgs (whitespace := lax, substring := true) in
example (x : Data 4) (h : ∃ y, ExecWithin 8 writeSeven (Data.init []) y 3 ∧ True) :
    WP 8 (writeSeven.rename bank) x (fun _ t => t ≤ 3) := by
  wram_call h canonical (by decide : bank.Injective) with y _

/-- Auto-proved `Injective` proof for `canonical` on both `WP` and `WP.Exact`,
including direct `Exec` contracts without `with`. -/
example {w : ℕ} (x : Data 4) (h9 : Fits w 9) :
    WP w (.seq (writeSeven.rename bank) (ram[ dest ← out ])) x
      (fun y t => t ≤ 4 ∧ y.regs dest = 7 ∧ y.mem 3 = 7) := by
  have h7 : Fits w 7 := h9.of_le (by omega)
  wram_call writeSeven_spec canonical with y ⟨hm, hv, _⟩
  wram_exec [hv]
  wram_simp [hm, Function.update_apply]

example {w : ℕ} (x : Data 4) (h7 : Fits w 7) :
    WP.Exact w (writeSeven.rename bank) x (fun y t => t = 3 ∧ y.regs 1 = x.regs 1) := by
  have he : Exec w writeSeven (x.comap bank)
      ((((x.comap bank).set a 3).set b 7).write 3 7) 3 := by
    wram_exec [writeSeven, h7, h7.of_le (show 3 ≤ 7 by decide)]
  wram_call he canonical
  exact ⟨trivial, by wram_simp⟩

/-- Symbolic `Fin.castLE` embedding in `Data.reduceExtendRegs`. -/
example (x : Data 4) (y : Data 2) (h : y.regs 1 = 17) :
    (y.extend (Fin.castLE (by omega)) x).regs 1 = 17 ∧
    (y.extend (Fin.castLE (by omega)) x).regs 3 = x.regs 3 := by
  exact ⟨by wram_simp [h], by wram_simp⟩

/-- Canonical calls also support exact instruction counts (`WP.Exact` / `Exec`). -/
example (x : Data 4) (h : ∃ y, Exec 8 writeSeven (x.comap bank) y 3 ∧ True) :
    WP.Exact 8 (writeSeven.rename bank) x (fun _ t => t = 3) := by
  wram_call h canonical (by decide : bank.Injective) with y _

/--
error: wram_call: the contract does not apply to the goal
  WP.Exact 8 (Code.rename bank writeSeven) x fun x t => t = 3
For the goal `WP.Exact w (c.rename f) x Q`, the contract must have type
`∃ y, Exec w c (x.comap f) y T ∧ P y`, with `hf : f.Injective`.
-/
#guard_msgs (whitespace := lax, substring := true) in
example (x : Data 4) (h : ∃ y, Exec 8 writeSeven (Data.init []) y 3 ∧ True) :
    WP.Exact 8 (writeSeven.rename bank) x (fun _ t => t = 3) := by
  wram_call h canonical (by decide : bank.Injective) with y _

end CslibFrontierTests.WordRAMCanonicalCall

end WordRAMCanonicalCallSection

/-! ## WordRAMFramedCall -/

section WordRAMFramedCallSection

/-!
# Framed calls and list loops in symbolic execution

A loop sums the cells of an array (`wram_fold`), and a caller adds a register the loop never
writes to the sum. The loop's contract says nothing about that register: the framed call keeps
it, because the loop's code does not write it. The call leaves out the contract's hypotheses; a
hypothesis that is not among the caller's facts follows the continuation as a goal. `wram_fold`
leaves the goals after the loop's alone, and the words `framed`, `over` and `cost` remain
identifiers.
-/


namespace CslibFrontierTests.WordRAMFramedCall

open Cslib.WordRAM Cslib.WordRAM.Block

abbrev acc : Fin 6 := 0
abbrev ptr : Fin 6 := 1
abbrev stop : Fin 6 := 2
abbrev one : Fin 6 := 3
abbrev tmp : Fin 6 := 4
abbrev keep : Fin 6 := 5

/-- Add the cell at `ptr` to `acc`, and move `ptr` to the next cell. -/
def addCell : Code .standard 6 := ram[ tmp ← *ptr; acc ← acc + tmp; ptr ← ptr + one ]

/-- Add the cells in `[ptr, stop)` to `acc`. -/
def sumLoop : Code .standard 6 := .loop (.lt ptr stop) addCell

/-- Add the cells, then the register `keep`. -/
def sumPlus : Code .standard 6 := ram[ ⟪sumLoop⟫; acc ← acc + keep ]

/-- The loop adds the list at `ptr`. Its invariant states the registers the body writes; the
constant `one` and the bound `stop` are read in the entry data `x`. -/
private theorem sumLoop_spec {w : ℕ} (l : List ℕ) (x : Data 6) (hone : x.regs one = 1)
    (hl : HoldsList (x.regs ptr) l x.mem) (hstop : x.regs ptr + l.length = x.regs stop)
    (hfit : Fits w (x.regs acc + l.sum)) (hfitp : Fits w (x.regs stop)) :
    ∃ y, ExecWithin w sumLoop x y (5 * l.length + 2) ∧ y.mem = x.mem ∧
      y.regs acc = x.regs acc + l.sum := by
  wram_fold (fun rest y => y.mem = x.mem ∧ y.regs ptr + rest.length = x.regs stop ∧
      HoldsList (y.regs ptr) rest x.mem ∧ y.regs acc + rest.sum = x.regs acc + l.sum)
    over l cost (fun _ => 3)
  case init => exact ⟨rfl, hstop, hl, rfl⟩
  case exit => rintro v m ⟨-, he, -⟩; omega
  case step =>
    rintro a rest v m ⟨rfl, he, hl', hs⟩
    obtain ⟨ha, hrest⟩ := holdsList_cons_iff.mp hl'
    simp only [List.sum_cons] at hs
    refine ⟨by omega, ?_⟩
    wram_exec [addCell, ha, hone]
    wram_simp
    exact ⟨by omega, hrest, by omega⟩
  case post =>
    rintro v m ⟨rfl, he, -, hs⟩
    exact ⟨by simp; omega, rfl, by simpa using hs⟩

/-- The contract of the loop does not mention `keep`, and its hypotheses are left out of the call.
`wram_call … framed` peels the leading `Code.seq` automatically and reads `keep` in `x`. -/
example {w : ℕ} (l : List ℕ) (x : Data 6) (hone : x.regs one = 1)
    (hl : HoldsList (x.regs ptr) l x.mem) (hstop : x.regs ptr + l.length = x.regs stop)
    (hfit : Fits w (x.regs acc + l.sum + x.regs keep)) (hfitp : Fits w (x.regs stop)) :
    ∃ y, ExecWithin w sumPlus x y (5 * l.length + 3) ∧ y.mem = x.mem ∧
      y.regs acc = x.regs acc + l.sum + x.regs keep := by
  refine WP.exists_execWithin ?_
  unfold sumPlus
  wram_call (sumLoop_spec l _ ..) framed with v m ⟨rfl, hacc⟩
  wram_exec [hacc]
  wram_simp

/-- A hypothesis of the contract that is not among the caller's facts is not dropped: it follows
the continuation as a goal. -/
example {w : ℕ} (l : List ℕ) (x : Data 6) (hone : x.regs one = 1)
    (hl : HoldsList (x.regs ptr) (l ++ []) x.mem) (hstop : x.regs ptr + l.length = x.regs stop)
    (hfit : Fits w (x.regs acc + l.sum)) (hfitp : Fits w (x.regs stop)) :
    ∃ y, ExecWithin w sumLoop x y (5 * l.length + 2) ∧ y.regs acc = x.regs acc + l.sum := by
  refine WP.exists_execWithin ?_
  wram_call (sumLoop_spec l _ ..) framed with v m ⟨-, hacc⟩
  · exact ⟨le_rfl, hacc⟩
  · simpa using hl

/-- A contract of another program does not apply. -/
example {w : ℕ} (x : Data 6) (Q : Data 6 → ℕ → Prop) (h : WP w addCell x Q) :
    WP w addCell x Q := by
  fail_if_success wram_call (sumLoop_spec (w := w) [] x ..) framed with v m ⟨hm, -⟩
  exact h

set_option linter.style.multiGoal false in
/-- `wram_fold` works on the first goal only: `init`, `exit`, `step` and `post` come in this order,
and then the goal that followed the loop's, which is not simplified (that would close it). -/
example {w : ℕ} (x : Data 6) (hstop : ¬x.regs ptr < x.regs stop) :
    WP w sumLoop x (fun _ _ => True) ∧ x.regs keep = x.regs keep := by
  refine ⟨?_, ?_⟩
  wram_fold (fun rest y => rest = [] ∧ ¬y.regs ptr < x.regs stop) over ([] : List Unit)
    cost (fun _ => 0)
  · exact ⟨rfl, hstop⟩
  · exact fun _ _ h => h
  · rintro a as v m ⟨⟨⟩, -⟩
  · exact fun _ _ _ => trivial
  · rfl

/-- A contract of another program does not apply, even behind a leading `Code.seq`. -/
example {w : ℕ} (x : Data 6) (Q : Data 6 → ℕ → Prop) (h : WP w (.seq addCell sumLoop) x Q) :
    WP w (.seq addCell sumLoop) x Q := by
  fail_if_success wram_call (sumLoop_spec (w := w) [] x ..) framed with v m ⟨hm, -⟩
  exact h

set_option linter.style.multiGoal false in
/-- `wram_loop_count` auto-discharges `pres`/`lim`/`le`, peels `.seq`, and simplifies havoc reads
and `Data.havoc_mem` in `step` and `post`, without touching trailing goals. -/
example {w n : ℕ} (x : Data 6) (hone : x.regs one = 1) (hstop : x.regs stop = n)
    (hptr : x.regs ptr = 0) (hfit : Fits w n) :
    (∃ y, ExecWithin w (.seq (.loop (.lt ptr stop) ram[ ptr ← ptr + one ]) ram[ acc ← ptr ])
      x y (3 * n + 3) ∧ y.mem = x.mem ∧ y.regs acc = n) ∧ x.regs keep = x.regs keep := by
  let I (_ : ℕ) (y : Data 6) : Prop := y.mem = x.mem
  refine ⟨?_, ?_⟩
  wram_loop_count I limit n cost 1 [hptr]
  · intro k hk v m hidx hm
    wram_exec * [hidx]
    exact ⟨by wram_simp [hidx], by wram_simp [hm]⟩
  · intro v m hidx hm
    wram_exec * [hidx]
    exact ⟨by wram_simp [hm], by wram_simp [hidx]⟩
  · rfl

/-- `wram_loop_invariant` and `wram_loop_potential` simplify `Cond.Holds` and havoc reads. -/
example {w n : ℕ} (x : Data 6) (hone : x.regs one = 1) (hstop : x.regs stop = n)
    (hptr : x.regs ptr = 0) (hfit : Fits w n) :
    (∃ y, ExecWithin w (.loop (.lt ptr stop) ram[ ptr ← ptr + one ]) x y (3 * n + 2) ∧
      y.regs ptr = n) ∧
    (∃ y, ExecWithin w (.loop (.lt ptr stop) ram[ ptr ← ptr + one ]) x y (3 * n + 2) ∧
      y.regs ptr = n) := by
  refine ⟨?_, ?_⟩
  · wram_loop_invariant (fun y => y.regs ptr ≤ n) measure (fun y => n - y.regs ptr)
      cost 1 [hptr, hstop]
    · intro v m hle hc
      wram_exec *
      wram_simp
      omega
    · intro v m hle hstop'
      exact ⟨by omega, by omega⟩
  · wram_loop_potential (fun y => y.regs ptr ≤ n) potential (fun y => 3 * (n - y.regs ptr))
      [hptr, hstop]
    · intro v m hle hc
      wram_exec *
      wram_simp
      omega
    · intro v m hle hstop'
      exact ⟨by omega, by omega⟩

/-- The tactic keywords remain usable as identifiers for importers. -/
example (framed over cost limit measure potential : ℕ) :
    framed + over + cost + limit + measure + potential =
      potential + measure + limit + cost + over + framed := by omega

end CslibFrontierTests.WordRAMFramedCall

end WordRAMFramedCallSection

/-! ## WordRAMProcedure -/

section WordRAMProcedureSection

/-!
# Saved registers and shared memory across recursive calls

Compute inclusive prefix sums during return from a recursive descent. Memory address zero
holds the input length. Array cells start at one. The frame stack begins immediately after
the array and can start dirty. A non-tail caller must recover its index and see its child's
updates. This exercises the interaction between effects and nested returns.
-/


namespace CslibFrontierTests.WordRAMProcedure

open Cslib.WordRAM Cslib.WordRAM.Procedure

private abbrev idx : Fin 5 := 0
private abbrev sum : Fin 5 := 1
private abbrev tmp : Fin 5 := 2
private abbrev one : Fin 5 := 3
private abbrev stackBase : Fin 5 := 4

private def prefixSums : Body 5 := proc[
  if idx < one then [ return ] else [
    call [ idx ← idx - one ];
    tmp ← *idx; sum ← sum + tmp; *idx ← sum; return ] ]

private def prefixCode : Code .standard 13 :=
  let init : Code .standard 5 := ram[
    idx ← #0; idx ← *idx; sum ← #0; one ← #1; stackBase ← idx + one ]
  .seq (init.rename userReg) (prefixSums.compile (Fin.castAddEmb 4) stackBase)

/-- Execute the assembled code, observing the total and the halt-inclusive clock. -/
private def runPrefix (w : ℕ) (input : List ℕ) :=
  run w (prefixCode.program (userReg sum)) 256 (.init input)

example : (runPrefix 4 [1, 1, 1]).map Prod.fst = some 3 := by decide +kernel
example : runPrefix 3 [1, 1, 1] = none := by decide +kernel

private def dirtyInput : Data 13 where
  regs _ := 15
  mem a := if a < 4 then (Data.init (r := 13) [2, 3, 5]).mem a else 15

example : ((prefixCode.eval 4 20 dirtyInput).map fun (z, _) =>
    ([z.mem 1, z.mem 2, z.mem 3], z.regs topReg, z.mem 10)) = some ([2, 5, 10], 0, 15) := by
  decide +kernel

open Cslib.Algorithms.WordRAM

-- The same input and clock succeed with three bits. With two bits, the frame reaches address 4.
example : run 3 RecursiveFibonacci.program 100 (.init [2]) = some (1, 93) := by decide +kernel
example : run 2 RecursiveFibonacci.program 100 (.init [2]) = none := by decide +kernel

-- `RecursiveFibonacci.eval` requires both `Fits w 2` and `Fits w n`: at `n = 4, w = 2`,
-- `Nat.fib 4 = 3 < 4` fits while `n = 4` overflows; at `n = 0, w = 1`, `2` overflows.
example : Fits 2 (Nat.fib 4) ∧ ¬ Fits 2 4 ∧ Fits 1 (Nat.fib 0) ∧ ¬ Fits 1 2 := by decide

example :
    let x₀ : Data 5 :=
      (((⟨fun _ => 0, fun _ => 0⟩ : Data 5).set RecursiveFibonacci.arg 4).set
        RecursiveFibonacci.one 1).set RecursiveFibonacci.two 2
    ∃ y t, RecursiveFibonacci.body.Eval 3 0 RecursiveFibonacci.saved RecursiveFibonacci.body
        x₀ y t 3 ∧
      y.regs RecursiveFibonacci.result = 3 ∧
      ∀ r ≠ RecursiveFibonacci.first, Fits 3 (y.regs r) := by
  intro x₀
  obtain ⟨y, t, he, -, hres, -, -, hfits, -⟩ :=
    RecursiveFibonacci.eval (w := 3) (base := 0) 4 x₀ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨y, t, he, hres, hfits⟩

-- An empty array returns its original header without entering the swap code.
example : run 4 RecursiveReverse.program 21 (.init []) = some (0, 21) := by decide +kernel

-- Admissible inputs (`InputFits 4` and `Fits 4 (length + 1)`) satisfy `executesList`.
example := RecursiveReverse.executesList (w := 4) [3, 1, 4] (by decide) (by decide)

end CslibFrontierTests.WordRAMProcedure

end WordRAMProcedureSection

/-! ## WordRAMProcedureContracts -/

section WordRAMProcedureContractsSection

/-!
# Named copy postconditions across an ordinary register-bank call

The source values include dirty destination memory and a nonzero accumulator. The caller reads
only the named memory and total fields, while the outside-bank register keeps its original word.
-/

namespace CslibFrontierTests.WordRAMProcedureContracts

open Cslib.WordRAM

private def input : Data 9 :=
  ⟨![1, 10, 2, 99, 99, 99, 99, 5, 777], fun q =>
    if q = 1 then 3 else if q = 2 then 4 else 99⟩

private def bank : Fin 8 → Fin 9 := Fin.castLE (by decide)

example : ∃ y, ExecWithin 8 (ArrayCopySum.program.rename bank) input y 20 ∧
    y.regs (bank ArrayCopySum.Reg.total) = 12 ∧ y.mem 10 = 3 ∧ y.mem 11 = 4 ∧
    y.mem 12 = 99 ∧ y.regs 8 = 777 := by
  obtain ⟨y, hy, post, hframe⟩ := ExecWithin.rename_post (Fin.castLE_injective _)
    (ArrayCopySum.exec (w := 8) (input.comap bank) (by decide) (by decide) (by decide)
      (by decide) (by decide))
  have post := post.of_comap
  refine ⟨y, hy, ?_, ?_, ?_, ?_, ?_⟩
  · exact post.total.trans (by decide)
  · simpa +decide [input, bank, ArrayCopy.copyPrefix, Function.update_apply] using
      congrFun post.memory 10
  · simpa +decide [input, bank, ArrayCopy.copyPrefix, Function.update_apply] using
      congrFun post.memory 11
  · simpa +decide [input, bank, ArrayCopy.copyPrefix, Function.update_apply] using
      congrFun post.memory 12
  · exact hframe 8 (by decide)

end CslibFrontierTests.WordRAMProcedureContracts

end WordRAMProcedureContractsSection

/-! ## WordRAMCallHardening -/

section WordRAMCallHardeningSection

namespace CslibFrontierTests.WordRAMCallHardening

open Cslib.WordRAM Cslib.WordRAM.Block

private abbrev r0 : Fin 2 := 0
private def bank24 (i : Fin 2) : Fin 4 := ⟨i.val + 1, by omega⟩
private abbrev view24 (x : Data 4) : Data 2 := x.comap bank24
private abbrev updMem (x : Data 4) (mb : ℕ → ℕ) : Data 4 := { x with mem := mb }
private abbrev reg0 (x : Data 4) : ℕ := (x.comap bank24).regs r0
private abbrev reg0Eq (x : Data 4) (n : ℕ) : Prop := x.regs 0 = n
private abbrev MyWP (w : ℕ) (c : Code .standard 4) (x : Data 4) (Q : Data 4 → ℕ → Prop) : Prop :=
  WP w c x Q

private def noop2 : Code .standard 2 := .op (.copy r0 r0)
private def noop4 : Code .standard 4 := .op (.copy 0 0)

private theorem noop2_spec {w : ℕ} (x : Data 2) :
    ∃ y, ExecWithin w noop2 x y 1 ∧ y.regs r0 = x.regs r0 ∧ y.mem = x.mem := by
  wram_exec [noop2]
  wram_simp

private theorem noop4_arith_spec {w : ℕ} (x : Data 4) (n m : ℕ)
    (hn : n < 10) (hm : m ≤ 20) :
    ∃ y, ExecWithin w noop4 x y 1 ∧ y.regs 0 = x.regs 0 ∧ y.mem = x.mem ∧ n < 10 ∧ m ≤ 20 := by
  wram_exec [noop4]
  exact ⟨rfl, rfl, hn, hm⟩

private theorem noop4_mem_spec {w : ℕ} (x : Data 4) (a : ℕ) (l : List ℕ)
    (hl : HoldsList a l x.mem) :
    ∃ y, ExecWithin w noop4 x y 1 ∧ HoldsList a l y.mem := by
  wram_exec [noop4]
  exact hl

private theorem noop2_mem_spec {w : ℕ} (y : Data 2) (a : ℕ) (l : List ℕ)
    (hl : HoldsList a l y.mem) :
    ∃ z, ExecWithin w noop2 y z 1 ∧ HoldsList a l z.mem := by
  wram_exec [noop2]
  exact hl

private theorem noop4_prop_spec {w : ℕ} (x : Data 4) {P : Prop} (hp : P) :
    ∃ y, ExecWithin w noop4 x y 1 ∧ P := by
  wram_exec [noop4]
  exact hp

private theorem noop4_two_reg_spec {w : ℕ} (x : Data 4) (a b : ℕ)
    (h0 : x.regs 0 = a + 1) (h1 : x.regs 1 = b) :
    ∃ y, ExecWithin w noop4 x y 1 ∧ y.regs 0 = a + 1 ∧ y.regs 1 = b := by
  wram_exec [noop4]
  exact ⟨h0, h1⟩

private structure PropBox where
  prop : Prop

/-- `simpComapScoped` normalizes `Data.comap` in newly introduced hyps, older hyps (including
through reducible `abbrev` wrappers), and `WP` postconditions / `{ y with mem := mb }` updates,
without breaking dependent `Prop` hypotheses in context. -/
example {w : ℕ} (x : Data 4) (mb : ℕ → ℕ)
    (hk : (view24 x).regs r0 < 10) (_hdep : hk = hk)
    (hold : (view24 x).regs r0 = 7) :
    WP w (.seq (noop2.rename bank24) noop4) x
      (fun y t => t ≤ 2 ∧ ({ y with mem := mb }).regs 1 = 7 ∧ (view24 y).mem = y.mem) := by
  wram_call noop2_spec renamed with y ⟨⟨hy0, _hym⟩, _⟩
  -- `hold` (old hyp through reducible `view24`) and `hy0` (new hyp) are both normalized.
  have h1 : x.regs (bank24 r0) = 7 := hold
  have hy1 : y.regs (bank24 r0) = 7 := hy0.trans h1
  wram_exec [noop4]
  exact ⟨by wram_simp; exact hy1, trivial⟩

/-- `simpComapScoped` also simplifies non-`WP` continuation targets containing `Data.comap` and
`{ y with mem := mb }` constructor projections. -/
example {w : ℕ} (x : Data 4) (mb : ℕ → ℕ) (hold : (view24 x).regs r0 = 7) :
    WP w (noop2.rename bank24) x
      (fun y _ => ({ y with mem := mb }).regs 1 = 7 ∧ (view24 y).mem = x.mem) := by
  wram_call noop2_spec renamed with y ⟨⟨hy0, hym⟩, _⟩
  exact ⟨hy0.trans hold, hym⟩

/-- `withSeqPeelHinted` hits deep `.seq` hints (`d = 2`) and also falls back cleanly to sequential
peeling when the contract's head identifier does not match the goal's program head (e.g. a local
opaque alias or a `WP` behind a reducible `abbrev`). -/
example {w : ℕ} (x : Data 4) (n m : ℕ) (hn : n < 10) (hm : m ≤ 20) :
    MyWP w (.seq (.seq noop4 noop4) noop4) x (fun _ t => t ≤ 3) := by
  -- Hinted depth hit (`d = 2`) through reducible `MyWP`:
  wram_call (noop4_arith_spec _ n m) with y ⟨_, _, _, _⟩
  -- Hinted depth miss (`id aliasSpec` hides the contract head from `peekContractShape`) falls back:
  have aliasSpec : ∀ s : Data 4, ∃ y, ExecWithin w noop4 s y 1 ∧ y.mem = s.mem :=
    fun s => by wram_exec [noop4]; rfl
  wram_call (id aliasSpec) with z _
  wram_exec [noop4]
  omega

/-- `tryMetaOmega` discharges side premises needing a `Data.regs` equality bridge (`x.regs 0 = n`,
`x.regs 0 < 10` ⊢ `n < 10`), a non-dependent arithmetic implication (`a < b → m ≤ 20`), and a
constructor-projection hypothesis (`PropBox.prop { prop := ... }`) in `closeByAssumeOrHint`. -/
example {w : ℕ} (x : Data 4) (a b n m : ℕ)
    (hreg : x.regs 0 = n) (hrlt : x.regs 0 < 10)
    (hab : a < b) (himp : a < b → m ≤ 20) :
    WP w noop4 x (fun _ t => t ≤ 1 ∧ n < 10 ∧ m ≤ 20) := by
  wram_call (noop4_arith_spec x n m) with y ⟨_, _, hn', hm'⟩
  exact ⟨le_rfl, hn', hm'⟩

example {w : ℕ} (x : Data 4) (n m : ℕ)
    (hproj : ({ prop := n < 10 } : PropBox).prop) (hm : m ≤ 20) :
    WP w noop4 x (fun _ t => t ≤ 1 ∧ n < 10 ∧ m ≤ 20) := by
  wram_call (noop4_arith_spec x n m) with y ⟨_, _, hn', hm'⟩
  exact ⟨le_rfl, hn', hm'⟩

/-- `rewriteMemTarget` reduces `{ x with mem := mb }.mem` (`Data.mk`) when discharging memory
premises of `wram_call`. -/
example {w : ℕ} (x : Data 4) (mb : ℕ → ℕ) (a : ℕ) (l : List ℕ) (hl : HoldsList a l mb) :
    WP w noop4 { x with mem := mb } (fun y t => t ≤ 1 ∧ HoldsList a l y.mem) := by
  wram_call (noop4_mem_spec _ a l) with y hy
  exact ⟨le_rfl, hy⟩

/-- `rewriteMemTarget` transports `y.mem = x.mem` across distinct register counts (`Data 2` vs
`Data 4`) without building an ill-typed `Data.mem` application. -/
example {w : ℕ} (y : Data 2) (x : Data 4) (a : ℕ) (l : List ℕ)
    (hmem : y.mem = x.mem) (hl : HoldsList a l x.mem) :
    WP w noop2 y (fun z t => t ≤ 1 ∧ HoldsList a l z.mem) := by
  wram_call (noop2_mem_spec y a l) with z hz
  exact ⟨le_rfl, hz⟩

/-- `mkLazyCallSimp` builds user-hint `Simp.Context` outside speculative `saveState`/`restore`
blocks so `(by omega)` auxiliary theorems survive a backtracked Phase-1 `runSimp` call and
discharge a subsequent premise without `(kernel) unknown constant`. -/
example {w : ℕ} (x : Data 4) (a b k : ℕ)
    (hx0 : x.regs 0 = k) (hk : k = a + 1)
    (hx1 : x.regs 1 = a) (hab : a ≤ b) (hba : b ≤ a) :
    WP w noop4 x (fun y t => t ≤ 1 ∧ y.regs 0 = a + 1 ∧ y.regs 1 = b) := by
  wram_call (noop4_two_reg_spec x a b) [show a = b by omega] with y ⟨hy0, hy1⟩
  exact ⟨le_rfl, hy0, hy1⟩

/-- `simpComapScoped` exits cleanly when `rintro` closes an empty/`False` postcondition. -/
example {w : ℕ} (x : Data 4) (h : ∃ y, ExecWithin w noop4 x y 1 ∧ False) :
    WP w noop4 x (fun _ _ => False) := by
  wram_call h with y ⟨⟩

/-- `hasComapOrCtorProj` detects parameterized constructor `abbrev`s (`updMem`) and non-`Prop`
reducible `abbrev`s wrapping `Data.comap` (`reg0`) in both hypotheses and `WP` postconditions. -/
example {w : ℕ} (x : Data 4) (mb : ℕ → ℕ) (hold : reg0 x = 7) :
    WP w (.seq (noop2.rename bank24) noop4) x
      (fun y t => t ≤ 2 ∧ (updMem y mb).regs 1 = 7 ∧ reg0 y = 7) := by
  wram_call noop2_spec renamed with y ⟨⟨hy0, _hym⟩, _⟩
  guard_hyp hold :ₛ x.regs (bank24 r0) = 7
  have hy1 : y.regs (bank24 r0) = 7 := hy0.trans hold
  wram_exec [noop4]
  exact ⟨by wram_simp; exact hy1, hy1⟩

/-- `tryMetaOmega` preserves completeness on negated/implication/reducible register equalities,
`Bool` facts, `False` goals after `intros`, and contradictory register equalities on non-arithmetic
targets. -/
example {w : ℕ} (x : Data 4) (n : ℕ)
    (hneg : ¬(x.regs 0 = n)) (h5 : x.regs 0 = 5) :
    WP w noop4 x (fun _ _ => n ≠ 5) := by
  wram_call (noop4_prop_spec x (P := n ≠ 5)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (a b n : ℕ)
    (hab : a < b) (himp : a < b → x.regs 0 = n) (hrlt : x.regs 0 < 10) :
    WP w noop4 x (fun _ _ => n < 10) := by
  wram_call (noop4_prop_spec x (P := n < 10)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (n : ℕ) (hreg : reg0Eq x n) (hrlt : x.regs 0 < 10) :
    WP w noop4 x (fun _ _ => n < 10) := by
  wram_call (noop4_prop_spec x (P := n < 10)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (a : { n : ℕ // n < 10 }) :
    WP w noop4 x (fun _ _ => a.val < 10) := by
  wram_call (noop4_prop_spec x (P := a.val < 10)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (h : ∃ k : ℕ, k < 5 ∧ 5 < k) (P : Prop) :
    WP w noop4 x (fun _ _ => P) := by
  wram_call (noop4_prop_spec x (P := P)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (b : Bool) (h : b.toNat = 0) :
    WP w noop4 x (fun _ _ => b.toNat < 1) := by
  wram_call (noop4_prop_spec x (P := b.toNat < 1)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (a b : ℕ) (hba : b ≤ a) :
    WP w noop4 x (fun _ _ => a < b → ∀ _ : ℕ, False) := by
  wram_call (noop4_prop_spec x (P := a < b → ∀ _ : ℕ, False)) with _ hp
  exact hp

example {w : ℕ} (x : Data 4) (P : Prop) (h1 : x.regs 0 = 5) (h2 : x.regs 0 = 6) :
    WP w noop4 x (fun _ _ => P) := by
  wram_call (noop4_prop_spec x (P := P)) with _ hp
  exact hp

end CslibFrontierTests.WordRAMCallHardening

end WordRAMCallHardeningSection
