/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Realization.Backend
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.Glue
import CslibFrontier.Computability.WordRAM.Realization.GlueVector
import CslibFrontier.Computability.WordRAM.Realization.Loop
import CslibFrontier.Computability.WordRAM.Realization.Primitive
import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-! ## WordRAMRealizationLoop -/

section WordRAMRealizationLoopSection

/-!
# Runtime-loop regression clients

A query-free identity loop has zero memory charge but a local-work charge growing with runtime
fuel. Its uniform native witness also executes at zero word width when the state and fuel are
zero, so materializing the decrement constant in the positive body cannot break the empty case.
-/


namespace Cslib.WordRAM.Realization.Tests

open Cslib.DataStructure

private def unitInput : Unit ↪ (Fin 0 → ℕ) :=
  (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding

private def wordOutput : ℕ ↪ (Fin 1 → ℕ) :=
  (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

private def bodyInput : Unit × ℕ ↪ (Fin (0 + 1) → ℕ) :=
  (unitInput.prodMap wordOutput).trans (Fin.appendEquiv 0 1).toEmbedding

/-- A certified word copy performs local work without any memory query. -/
private def identityBody (d : Unit × ℕ) : Memory.Prog ℕ := pure d.2

private theorem identityBody_realizes :
    Realizes .exact identityBody bodyInput wordOutput
      (fun w d _ => Fits w d.2) (fun _ _ => 1) := by
  unfold identityBody
  have h : GlueComputes .exact (fun _ : Fin 1 → ℕ => True)
      (fun v => v 0) (fun v => v 0) 1 := GlueComputes.proj 0 (fun _ _ => le_rfl)
  simpa [identityBody, bodyInput, unitInput, wordOutput, Fin.appendEquiv,
    Fin.append, Fin.addCases] using Realizes.glue bodyInput h

/-- A single body certificate is reused before all runtime fuel and data choices. -/
private theorem identityLoop_realizes :
    Realizes .exact (fun d : (Unit × ℕ) × ℕ => iterate identityBody d.1.1 d.2 d.1.2)
      ((bodyInput.prodMap wordOutput).trans (Fin.appendEquiv (0 + 1) 1).toEmbedding)
      wordOutput (fun w d s => iterationSafe identityBody (fun w d _ => Fits w d.2)
        w d.1.1 d.2 d.1.2 s)
      (fun d s => iterationWork identityBody (fun _ _ => 1) d.1.1 d.2 d.1.2 s) :=
  Realizes.iterateRuntime unitInput wordOutput identityBody_realizes

/-- Iterating the existing query-free identity source retains its value. -/
private theorem identity_iterate (n a : ℕ) : iterate identityBody () n a = pure a := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate, identityBody, pure_bind] using ih

example (n a : ℕ) (s : Memory.State) : memoryCost (iterate identityBody () n a) s = 0 := by
  rw [identity_iterate]
  rfl

private theorem identity_work (n a : ℕ) (s : Memory.State) :
    iterationWork identityBody (fun _ _ => 1) () n a s = 2 * n := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [iterationWork, ih]
    omega

/-- Query-free iteration still has increasing certified local work. -/
private theorem queryFree_work_grows (n m a : ℕ) (s : Memory.State) (h : n < m) :
    iterationWork identityBody (fun _ _ => 1) () n a s <
      iterationWork identityBody (fun _ _ => 1) () m a s := by
  rw [identity_work, identity_work]
  omega

/-- Data-bearing body witness for `identityBody` (zero classical choice). -/
private def identityBodyWitness :
    Realizes.Witness .exact identityBody bodyInput wordOutput
      (fun w d _ => Fits w d.2) (fun _ _ => 2) :=
  let h := Realizes.Witness.glueVectorOfScalars bodyInput wordOutput
    (fun d : Unit × ℕ => d.2) (fun _ v => v 0) (fun _ v => v 0) (fun _ => 1)
    (P := fun _ => True) (fun d i => by
      fin_cases i
      rfl)
    (fun _ => GlueComputes.Witness.proj 0 (fun _ _ => le_rfl))
  h.consequence (fun _ _ _ _ _ hs => ⟨trivial, fun _ => hs⟩) (fun _ _ => le_rfl)

/-- Data-bearing runtime loop witness (`loopEmit`) for `identityBodyWitness`. -/
private noncomputable def identityLoopWitness :=
  Realizes.Witness.iterateRuntime unitInput wordOutput identityBodyWitness

/-- The data-bearing `Realizes.Witness.iterateRuntime` (`loopEmit`) witness has a genuine
zero-width, zero-fuel flat execution. -/
example :
    let n := identityLoopWitness.scratchSize
    let r := 2 + (1 + n + 1) + 1
    let frontier : Fin r := ⟨r - 1, by omega⟩
    let src : Fin 2 → Fin r := fun i => ⟨i.val, by omega⟩
    let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨2 + i.val, by omega⟩
    let p := (identityLoopWitness.code frontier src tmp).program (tmp 0)
    ∃ steps, Executes 0 p ⟨0, ⟨fun _ => 0, fun _ => 0⟩⟩ 0 steps := by
  intro n r frontier src tmp p
  let x : Data r := ⟨fun _ => 0, fun _ => 0⟩
  have hx : x.Bounded 0 := ⟨fun _ => fits_zero 0, fun _ => fits_zero 0⟩
  have hin : x.regs ∘ src =
      ((bodyInput.prodMap wordOutput).trans (Fin.appendEquiv (0 + 1) 1).toEmbedding)
        (((), 0), 0) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨y, ⟨steps, _, hy⟩, _, hout, _⟩ :=
    (identityLoopWitness.code_spec frontier src tmp (by fin_index [tmp])
      (by fin_index [src, tmp]) (by fin_index [tmp, frontier])
      (by fin_index [src, frontier])).2 0 (((), 0), 0) x hx hin trivial trivial
  have ho : y.regs (tmp 0) = 0 := hout 0
  refine ⟨steps + 1, ?_⟩
  simpa only [ho] using hy.executes (tmp 0)

private def decrementBody (d : Unit × ℕ) : Memory.Prog ℕ := pure (d.2 - 1)

private theorem decrementBody_realizes :
    Realizes .exact decrementBody bodyInput wordOutput
      (fun w d _ => 1 ≤ d.2 ∧ Fits w d.2) (fun _ _ => 3) := by
  unfold decrementBody
  have hp : GlueComputes .exact (fun v : Fin 1 → ℕ => 1 ≤ v 0)
      (fun v => v 0) (fun v => v 0) 1 := GlueComputes.proj 0 (fun _ _ => le_rfl)
  have hc : GlueComputes .exact (fun v : Fin 1 → ℕ => 1 ≤ v 0)
      (fun _ => 1) (fun v => v 0) 1 := GlueComputes.const 1 (fun _ h => h)
  have h := GlueComputes.bin_exact hp hc .sub
    (fun v hv => by simp [BinOp.evalExact, hv, BinOp.eval])
    (fun v _ => Nat.sub_le (v 0) 1)
  simpa [bodyInput, unitInput, wordOutput, Fin.appendEquiv,
    Fin.append, Fin.addCases, BinOp.eval] using Realizes.glue bodyInput h

private theorem decrementLoop_realizes :
    Realizes .exact (fun d : (Unit × ℕ) × ℕ => iterate decrementBody d.1.1 d.2 d.1.2)
      ((bodyInput.prodMap wordOutput).trans (Fin.appendEquiv (0 + 1) 1).toEmbedding)
      wordOutput (fun w d s => iterationSafe decrementBody
        (fun w d _ => 1 ≤ d.2 ∧ Fits w d.2) w d.1.1 d.2 d.1.2 s)
      (fun d s => iterationWork decrementBody (fun _ _ => 3) d.1.1 d.2 d.1.2 s) :=
  Realizes.iterateRuntime unitInput wordOutput decrementBody_realizes

example (s : Memory.State) : (Memory.spec 4).clientResult s
    (iterate decrementBody () 3 7) = 4 := rfl

example (s : Memory.State) : iterationSafe decrementBody
    (fun w d _ => 1 ≤ d.2 ∧ Fits w d.2) 4 () 3 7 s := by
  change (1 ≤ 7 ∧ Fits 4 7) ∧ (1 ≤ 6 ∧ Fits 4 6) ∧ (1 ≤ 5 ∧ Fits 4 5) ∧ True
  decide

example (s : Memory.State) : iterationSafe decrementBody
    (fun w d _ => 1 ≤ d.2 ∧ Fits w d.2) 0 () 0 0 s := trivial

private def pointerBody (d : Unit × ℕ) : Memory.Prog ℕ := Memory.read d.2

private theorem pointerBody_realizes :
    Realizes .exact pointerBody bodyInput wordOutput
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold pointerBody
  simpa [bodyInput, unitInput, wordOutput, Fin.appendEquiv, Fin.append, Fin.addCases] using
    Realizes.read (B := .exact) bodyInput (0 : Fin 1)

/-- The mutable state supplies each next address; the loop is not repeated at its first address. -/
private theorem pointerLoop_realizes :
    Realizes .exact (fun d : (Unit × ℕ) × ℕ => iterate pointerBody d.1.1 d.2 d.1.2)
      ((bodyInput.prodMap wordOutput).trans (Fin.appendEquiv (0 + 1) 1).toEmbedding)
      wordOutput (fun w d s => iterationSafe pointerBody (fun _ _ _ => True)
        w d.1.1 d.2 d.1.2 s)
      (fun d s => iterationWork pointerBody (fun _ _ => 0) d.1.1 d.2 d.1.2 s) :=
  Realizes.iterateRuntime unitInput wordOutput pointerBody_realizes

private def linkedMemory : Memory.State :=
  ⟨fun a => if a = 0 then 1 else if a = 1 then 2 else 0, 3⟩

example : (Memory.spec 2).clientResult linkedMemory (iterate pointerBody () 2 0) = 2 := rfl

example : (Memory.spec 2).clientHistory linkedMemory (iterate pointerBody () 2 0) =
    [.read 0, .read 1] := rfl

example : (Memory.spec 2).ValidHistory linkedMemory
    ((Memory.spec 2).clientHistory linkedMemory (iterate pointerBody () 2 0)) := by decide

example : Memory.WellFormed 2 linkedMemory := by
  refine ⟨by decide, fun a => ?_⟩
  change Fits 2 (if a = 0 then 1 else if a = 1 then 2 else 0)
  split_ifs <;> decide

/-- Direct native register-bank copy at zero length and width zero charges one instruction. -/
example (x : Data 3) :
    ∃ y, ExecWithin 0
      (Cslib.WordRAM.copyBank (B := .exact) (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 0) x y 1 ∧
      y.mem = x.mem ∧ ∀ j, y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, _, hf⟩ := Cslib.WordRAM.copyBank_exec (B := .exact)
    (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) 0 x
  exact ⟨y, hy, hm, fun j => hf j (fun i => Fin.elim0 i)⟩

/-- Direct two-register copy charges `k + 1 = 3` instructions, copies both slots, and frames memory
and outside registers without reading the word width. -/
example (x : Data 5) :
    ¬(Cslib.WordRAM.copyBank (B := .exact) ![0, 1] ![2, 3] (4 : Fin 5)).ReadsWidth ∧
    ∃ y, ExecWithin 0 (Cslib.WordRAM.copyBank (B := .exact) ![0, 1] ![2, 3] (4 : Fin 5)) x y 3 ∧
      y.mem = x.mem ∧ y.regs 2 = x.regs 0 ∧ y.regs 3 = x.regs 1 ∧ y.regs 4 = x.regs 4 := by
  refine ⟨Cslib.WordRAM.copyBank_not_readsWidth ![0, 1] ![2, 3] 4, ?_⟩
  have hdst : Function.Injective (![2, 3] : Fin 2 → Fin 5) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hdis : ∀ i j : Fin 2, (![0, 1] : Fin 2 → Fin 5) i ≠ (![2, 3] : Fin 2 → Fin 5) j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨y, hy, hm, hout, hf⟩ :=
    Cslib.WordRAM.copyBank_exec (B := .exact) ![0, 1] ![2, 3] 4 hdst hdis 0 x
  exact ⟨y, hy, hm, hout 0, hout 1, hf 4 (by intro i; fin_cases i <;> decide)⟩

/-- Direct ghost-state varying-charge loop rule sums state-dependent charges along transitions. -/
example : Cslib.WordRAM.iterationSum (fun s : ℕ => s + 2) (fun s => 3 * s) 3 1 = 27 := rfl

example (x : Data 2) (hx0 : x.regs 0 = 0) (hx1 : x.regs 1 = 0) :
    ∃ y, ExecWithin 0 (.loop (.lt 0 1) (.op (.copy (B := .exact) 0 0))) x y 4 ∧
      y.regs 0 = 0 ∧ y.regs 1 = 0 := by
  let I : ℕ → ℕ → Data 2 → Prop := fun n s z => n = 0 ∧ z.regs 0 = 0 ∧ z.regs 1 = 0 ∧ s = 5
  obtain ⟨y, hy, hIy⟩ := Cslib.WordRAM.ExecWithin.loop_invariant_state_charged
    (B := .exact) (cond := .lt 0 1) (code := .op (.copy (B := .exact) 0 0))
    (w := 0) (C := 1) (D := 1) I (fun s => s + 1) (fun s => s)
    (fun _ z hI => by simp [Cond.Holds, hI.2.1, hI.2.2.1])
    (fun n _ _ hI => absurd hI.1 (Nat.succ_ne_zero n))
    (n := 0) (s := 5) (x := x) ⟨rfl, hx0, hx1, rfl⟩
  exact ⟨y, hy, hIy.2.1, hIy.2.2.1⟩

/-- Positive-fuel execution of `ExecWithin.loop_invariant_state_charged` with a state-varying
charge and semantic ghost-state transition `(· + 2)^[n]`. -/
example (w n s₀ : ℕ) (x : Data 3) (hfit : Fits w n)
    (hx0 : x.regs 0 = 0) (hx1 : x.regs 1 = n) (hx2 : x.regs 2 = 1) :
    ∃ y, ExecWithin w (.loop (.lt 0 1) (.op (.exactBin .sub 1 1 2))) x y
        (3 * (Cslib.WordRAM.iterationSum (fun s => s + 2) (fun s => s) n s₀ + n + 1)) ∧
      y.regs 0 = 0 ∧ y.regs 1 = 0 ∧ y.regs 2 = 1 ∧
      ((fun s => s + 2)^[n]) s₀ = s₀ + 2 * n := by
  let I : ℕ → ℕ → Data 3 → Prop := fun k s z =>
    Fits w k ∧ z.regs 0 = 0 ∧ z.regs 1 = k ∧ z.regs 2 = 1 ∧
      s + 2 * k = s₀ + 2 * n
  obtain ⟨y, hy, hIy⟩ := Cslib.WordRAM.ExecWithin.loop_invariant_state_charged
    (B := .exact) (cond := .lt 0 1) (code := .op (.exactBin .sub 1 1 2))
    (w := w) (C := 1) (D := 0) I (fun s => s + 2) (fun s => s)
    (fun _ z hI => by simp [Cond.Holds, hI.2.1, hI.2.2.1])
    (fun k s z ⟨hfk, hz0, hz1, hz2, hinv⟩ => by
      refine ⟨by simp [Cond.Holds, hz0, hz1], z.set 1 k, ?_, ?_⟩
      · have hstep : ExecWithin w (.op (.exactBin .sub 1 1 2)) z (z.set 1 k) 1 := by
          apply ExecWithin.op
          rw [Op.eval_exactBin, hz1, hz2]
          simp only [BinOp.evalExact, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
            Option.bind_some]
          exact Data.put_of_fits (hfk.of_le (by omega))
        exact hstep.mono (by omega)
      · refine ⟨hfk.of_le (by omega), ?_, by simp [Data.set], ?_, by omega⟩
        · simpa [Data.set] using hz0
        · simpa [Data.set] using hz2)
    (n := n) (s := s₀) (x := x) ⟨hfit, hx0, hx1, hx2, rfl⟩
  exact ⟨y, hy, hIy.2.1, hIy.2.2.1, hIy.2.2.2.1, by simpa using hIy.2.2.2.2⟩

end Cslib.WordRAM.Realization.Tests

end WordRAMRealizationLoopSection

/-! ## WordRAMRealizationAdditiveLoop -/

section WordRAMRealizationAdditiveLoopSection

/-!
The existing query-free identity body is realized by fixed-time vector glue and retained through
the same Backend. Actual loop overhead is additive: `9*q+6`, instead of using the loop's coarse
factor again. Scratch selected from scalar `GlueComputes` remains symbolic. Installation and
halt are separate; both the full memory/frontier and the live-register frame are retained.
-/


namespace CslibFrontierTests.WordRAMRealizationAdditiveLoop

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
  Cslib.WordRAM.Realization.Tests

/-- The existing source's one coordinate has a one-instruction scalar allowance, with its
result and neutral copies paid by vector glue. -/
noncomputable def bodyWitness :
    Realizes.Witness .exact identityBody WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w d.2) (fun _ _ => 2) :=
  let g : Fin 1 → (Fin 1 → ℕ) → ℕ := fun _ v => v 0
  let h := Realizes.Witness.glueVector WordEncoding.encode WordEncoding.encode
    (fun d : Unit × ℕ => d.2) g g (fun _ => 1) (P := fun _ => True)
    (by intro d i; fin_cases i; rfl) (fun _ => GlueComputes.proj 0 (fun _ _ => le_rfl))
  h.consequence (by intro w d s _ _ hsafe; exact ⟨trivial, fun _ => hsafe⟩)
    (by intros; rfl)

noncomputable def loopWitness :=
  Realizes.Witness.iterateRuntime (WordEncoding.encode (α := Unit)) WordEncoding.encode
    bodyWitness

noncomputable def certificates : Unit → Certificate .exact := fun _ => ⟨loopWitness⟩

noncomputable def initial (s : Memory.State) (a q : ℕ) :=
  Backend.install certificates () (((), a), q) (Backend.data certificates s)

-- The retained code and factor, rather than a reselected existential witness, reach Backend.
example : Backend.code certificates () = loopEmit bodyWitness.code
    (Backend.frontier certificates) (Backend.src certificates ())
    (Backend.tmp certificates ()) := rfl

example : bodyWitness.factor = 1 ∧ loopWitness.factor = 11 := ⟨rfl, rfl⟩

-- The bank formula is concrete in the supplied data; scalar scratch is not assigned a numeral.
example : loopWitness.scratchSize = 1 + bodyWitness.scratchSize + 3 := rfl

-- The data adapters keep the supplied scratch, factor and emitter rather than reselecting them.
example {r : ℕ} (frontier : Fin r) src tmp :
    let h := bodyWitness.consequenceValid (safe' := fun w d _ => Fits w d.2 ∧ d.1 = ())
      (fun _ _ _ _ _ _ hs => hs.1)
    h.scratchSize = bodyWitness.scratchSize ∧ h.factor = 1 ∧
      h.code frontier src tmp = bodyWitness.code frontier src tmp :=
  ⟨rfl, rfl, rfl⟩

example {r : ℕ} (frontier : Fin r) src tmp :
    let h := bodyWitness.congr (p' := fun d => pure d.2) (fun _ => rfl)
    h.scratchSize = bodyWitness.scratchSize ∧ h.factor = 1 ∧
      h.code frontier src tmp = bodyWitness.code frontier src tmp :=
  ⟨rfl, rfl, rfl⟩

example {r : ℕ} (frontier : Fin r) src tmp :
    let h := bodyWitness.reindex id WordEncoding.encode id (fun _ _ => rfl)
    h.scratchSize = bodyWitness.scratchSize ∧ h.factor = 1 ∧
      h.code frontier src tmp = bodyWitness.code frontier src tmp :=
  ⟨rfl, rfl, rfl⟩

/-- A uniform native body with its tighter clock and full original semantic/frame result. -/
theorem identity_native {w : ℕ} (a q : ℕ) (s : Memory.State)
    (hs : Memory.WellFormed w s) (ha : Fits w a) (hq : Fits w q) :
    ∃ y, ExecWithin w (Backend.code certificates ()) (initial s a q) y (9 * q + 6) ∧
      memoryState (Backend.frontier certificates) y = s ∧
      y.regs (Backend.tmp certificates () 0) = a ∧
      ∀ i, i ≠ Backend.frontier certificates →
        (∀ j, Backend.tmp certificates () j ≠ i) → y.regs i = (initial s a q).regs i := by
  have harg (i : Fin 2) : Fits w (WordEncoding.encode (((), a), q) i) := by
    fin_cases i
    · exact ha
    · exact hq
  have hx : (initial s a q).Bounded w :=
    Backend.install_bounded certificates () (((), a), q)
      (Backend.bounded_data certificates hs) harg
  have hin := Backend.install_src certificates () (((), a), q) (Backend.data certificates s)
  have hm : memoryState (Backend.frontier certificates) (initial s a q) = s :=
    (Backend.memoryState_install certificates () (((), a), q) (Backend.data certificates s)).trans
      (Backend.memoryState_data certificates s)
  have hsafe : ∀ n, iterationSafe identityBody (fun w d _ => Fits w d.2) w () n a s := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨ha, ih⟩
  have hcharge : ∀ n, memoryCost (iterate identityBody () n a) s +
      iterationWork identityBody (fun _ _ => 2) () n a s = 3 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change memoryCost (iterate identityBody () n a) s +
        (2 + iterationWork identityBody (fun _ _ => 2) () n a s + 1) = 3 * (n + 1)
      omega
  obtain ⟨y, hy, hmem, hout, hframe⟩ :=
    (bodyWitness.loopEmit_spec (WordEncoding.encode (α := Unit)) WordEncoding.encode
      (Backend.frontier certificates) (Backend.src certificates ())
      (Backend.tmp certificates ()) (Backend.tmp_injective certificates ())
      (Backend.src_ne_tmp certificates () ()) (Backend.tmp_ne_frontier certificates ())
      (Backend.src_ne_frontier certificates ())).2 w (((), a), q) (initial s a q) hx hin
        (by rw [hm]; exact hsafe q) (by rw [hm, identity_iterate]; trivial)
  rw [hm, hcharge] at hy
  refine ⟨y, hy.mono ?_, ?_, ?_, hframe⟩
  · change 1 * (3 * q) + 6 * (q + 1) ≤ 9 * q + 6
    omega
  · rw [hm, identity_iterate] at hmem
    exact hmem
  · have hr := hout 0
    rw [hm, identity_iterate] at hr
    exact hr

def dirty : Memory.State := ⟨fun _ => 7, 3⟩

-- Same selected code, nonzero runtime fuel, maximum width-three value and dirty whole memory.
example : ∃ y, ExecWithin 3 (Backend.code certificates ()) (initial dirty 7 2) y 24 ∧
    memoryState (Backend.frontier certificates) y = dirty ∧
    y.regs (Backend.tmp certificates () 0) = 7 ∧
    ∀ i, i ≠ Backend.frontier certificates →
      (∀ j, Backend.tmp certificates () j ≠ i) → y.regs i = (initial dirty 7 2).regs i :=
  identity_native 7 2 dirty ⟨by decide, fun _ => by change Fits 3 7; decide⟩
    (by decide) (by decide)

def zero : Memory.State := ⟨fun _ => 0, 0⟩

-- Zero width/fuel does not execute the decrement-constant body or assume Fits0 1.
example : ∃ y, ExecWithin 0 (Backend.code certificates ()) (initial zero 0 0) y 6 ∧
    memoryState (Backend.frontier certificates) y = zero ∧
    y.regs (Backend.tmp certificates () 0) = 0 ∧
    ∀ i, i ≠ Backend.frontier certificates →
      (∀ j, Backend.tmp certificates () j ≠ i) → y.regs i = (initial zero 0 0).regs i :=
  identity_native 0 0 zero ⟨fits_zero 0, fun _ => fits_zero 0⟩ (fits_zero 0) (fits_zero 0)

end CslibFrontierTests.WordRAMRealizationAdditiveLoop

end WordRAMRealizationAdditiveLoopSection

/-! ## WordRAMRealizationWhile -/

section WordRAMRealizationWhileSection

/-!
# Query-free halving with genuine native early exit

One fixed emitter handles all input words and widths. Its source cutoff is deliberately eight
larger than the logarithmic rank, while its work charges only the actual halving iterations.
Initially zero input also executes at zero word width; no positive constant is installed before
the false guard. Arbitrary bounded old memory and an unrelated caller register are retained.
-/


namespace CslibFrontierTests.WordRAMRealizationWhile

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private def zeroInput : Unit ↪ (Fin 1 → ℕ) where
  toFun _ := fun _ => 0
  inj' := by intro a b _; cases a; cases b; rfl

private def word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
private def words := appendWords zeroInput word
private def half (p : Unit × ℕ) : Memory.Prog ℕ := pure (p.2 >>> 1)
private def guard (_ : Unit) (a : ℕ) : Prop := 0 < a
private instance (d : Unit) (a : ℕ) : Decidable (guard d a) := inferInstanceAs (Decidable (0 < a))

private theorem half_realizes (u : Unit ↪ (Fin 1 → ℕ)) :
    Realizes .exact half (appendWords u word) word
    (fun w (_, a) _ => 0 < a ∧ Fits w a) (fun _ _ => 3) := by
  unfold half
  have hp : GlueComputes .exact (fun v : Fin 2 → ℕ => 0 < v 1)
      (fun v => v 1) (fun v => v 1) 1 := GlueComputes.proj 1 (fun _ _ => le_rfl)
  have hc : GlueComputes .exact (fun v : Fin 2 → ℕ => 0 < v 1)
      (fun _ => 1) (fun v => v 1) 1 := GlueComputes.const 1 (fun _ h => h)
  have h := GlueComputes.bin_exact hp hc .shiftRight (fun _ _ => rfl)
    (fun v _ => Nat.shiftRight_le (v 1) 1)
  simpa [appendWords, word, Fin.appendEquiv,
    Fin.append, Fin.addCases, BinOp.eval] using Realizes.glue (appendWords u word) h

private def rank (a : ℕ) : ℕ := if a = 0 then 0 else a.log2 + 1

private theorem rank_eq_zero {a : ℕ} (h : rank a = 0) : a = 0 := by
  by_contra ha
  simp [rank, ha] at h

private theorem rank_half {a : ℕ} (ha : 0 < a) : rank a = rank (a >>> 1) + 1 := by
  by_cases hh : a >>> 1 = 0
  · have ha1 : a = 1 := by
      rw [Nat.shiftRight_eq_div_pow] at hh
      norm_num at hh
      omega
    simp [ha1, rank]
  · have h := Nat.log2_eq_succ_log2_shiftRight hh
    simp only [rank, Nat.ne_of_gt ha, ↓reduceIte, hh] at *
    omega

private theorem rank_le_self (a : ℕ) : rank a ≤ a := by
  by_cases ha : a = 0
  · simp [ha, rank]
  · by_cases ha1 : a = 1
    · simp [ha1, rank]
    · have ha0 : 0 < a := by omega
      have hm := rank_half ha0
      have hdiv : a >>> 1 = a / 2 := Nat.shiftRight_eq_div_pow a 1
      have ih := rank_le_self (a >>> 1)
      omega
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private def rankStep (p : Unit × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  pure (p.2.1 >>> 1, p.2.2 + 1)

private def halvingRankProg (d : Unit × ℕ) : Memory.Prog ℕ := do
  let p ← boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep () (rank d.2 + 8) (d.2, 0)
  pure p.2

private theorem halvingRank_loop (d : Unit) (n a b : ℕ) (hr : rank a ≤ n) :
    boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep d n (a, b) = pure (0, b + rank a) := by
  induction n generalizing a b with
  | zero =>
    have ha := rank_eq_zero (a := a) (by omega)
    subst a
    rfl
  | succ n ih =>
    by_cases ha : 0 < a
    · have hm := rank_half ha
      simpa only [boundedWhile, ha, ↓reduceIte, rankStep, pure_bind,
        ih (a >>> 1) (b + 1) (by omega), Nat.add_assoc, Nat.add_comm 1 (rank (a >>> 1))] using
        congrArg (fun k => pure (0, b + k)) hm.symm
    · have : a = 0 := by omega
      subst a
      simp [boundedWhile, rank]

private theorem halvingRank_work_le (n a b : ℕ) (hr : rank a ≤ n) (s : Memory.State) :
    whileWork (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep (fun _ _ => 0) () n (a, b) s ≤
      rank a := by
  induction n generalizing a b s with
  | zero =>
    have ha := rank_eq_zero (a := a) (by omega)
    subst a
    simp [whileWork, rank]
  | succ n ih =>
    by_cases ha : 0 < a
    · have hm := rank_half ha
      change (if 0 < a then 0 + whileWork (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep (fun _ _ => 0)
        () n (a >>> 1, b + 1) s + 1 else 0) ≤ _
      rw [ite_eq_left ha]
      have := ih (a >>> 1) (b + 1) (by omega) s
      omega
    · have : a = 0 := by omega
      subst a
      simp [whileWork, rank]

private theorem halvingRank_realizes :
    Realizes .exact halvingRankProg words word
      (fun w (_, a) _ => Fits w a)
      (fun (_, a) _ => rank a + 1) := by
  have hraw : Realizes .exact halvingRankProg words word
      (fun w (_, a) s =>
        Fits w a ∧
        whileSafe (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep
          (fun w p _ => Fits w 1 ∧ Fits w (p.2.2 + 1)) w () (rank a + 8) (a, 0) s)
      (fun (_, a) s =>
        whileWork (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep (fun _ _ => 0) () (rank a + 8)
          (a, 0) s + 1) := by
    unfold halvingRankProg rankStep
    realize
    · exact fun _ => h.2
    · exact Nat.le_succ _
  refine hraw.consequence_work (fun w ⟨_, a⟩ s _ _ hv ha => ?_) (fun _ ⟨_, a⟩ s _ _ _ _ => ?_)
  · refine ⟨ha, ?_⟩
    refine whileSafe_of_measure (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep
      (fun w p _ => Fits w 1 ∧ Fits w (p.2.2 + 1)) w ()
      (fun p _ => p.2 + rank p.1 = rank a ∧ p.1 ≤ a) (fun p _ => rank p.1)
      (fun p _ _ hr hg => by
        have hp := rank_eq_zero hr
        omega)
      (fun p _ hI hg _ => by
        have hm := rank_half hg
        have hle := rank_le_self a
        have hshr : p.1 >>> 1 ≤ p.1 := Nat.shiftRight_le p.1 1
        simp only [rankStep, StateTransitionSpec.clientResult, StateTransitionSpec.runClient_pure']
        refine ⟨⟨ha.of_le (by omega), ha.of_le (by omega)⟩, ⟨by omega, by omega⟩, by omega⟩)
      ⟨Nat.zero_add _, le_rfl⟩ (Nat.le_add_right _ _) ((validHistory_bind' w _ _ s).mp hv).1
  · have hle := halvingRank_work_le (rank a + 8) a 0 (by omega) s
    dsimp only
    omega

private theorem loop_zero (d : Unit) (n a : ℕ) (hr : rank a ≤ n) :
    boundedWhile guard half d n a = pure 0 := by
  induction n generalizing a with
  | zero =>
    have ha := rank_eq_zero (a := a) (by omega)
    subst a
    rfl
  | succ n ih =>
    by_cases ha : 0 < a
    · have hm := rank_half ha
      simpa only [boundedWhile, guard, ha, ↓reduceIte, half, pure_bind] using
        ih (a >>> 1) (by omega)
    · have : a = 0 := by omega
      subst a
      simp [boundedWhile, guard]

private theorem loop_work (d : Unit) (n a : ℕ) (hr : rank a ≤ n) (s : Memory.State) :
    whileWork guard half (fun _ _ => 3) d n a s = 4 * rank a := by
  induction n generalizing a s with
  | zero =>
    have ha := rank_eq_zero (a := a) (by omega)
    subst a
    rfl
  | succ n ih =>
    by_cases ha : 0 < a
    · have hm := rank_half ha
      change (if 0 < a then 3 + whileWork guard half (fun _ _ => 3) d n (a >>> 1) s + 1
        else 0) = _
      rw [ite_eq_left ha, ih (a >>> 1) (by omega) s]
      omega
    · have : a = 0 := by omega
      subst a
      simp [whileWork, guard, rank]

/-- The actual query-free work is logarithmic, independent of the eight unused source steps. -/
private theorem halving_work (d : Unit) (a : ℕ) (s : Memory.State) :
    whileWork guard half (fun _ _ => 3) d (rank a + 8) a s = 4 * rank a :=
  loop_work d (rank a + 8) a (by omega) s

-- Nontrivial early exit: four halvings; eight extra cutoff steps do not add work.
example (s : Memory.State) :
    memoryCost (boundedWhile guard half () 12 15) s = 0 ∧
    whileWork guard half (fun _ _ => 3) () 12 15 s = 16 := by
  rw [loop_zero () 12 15 (by decide)]
  exact ⟨rfl, loop_work () 12 15 (by decide) s⟩

-- A source cutoff cannot truncate a still-positive native guard.
example (s : Memory.State) :
    ¬whileSafe guard half (fun _ _ _ => True) 4 () 0 1 s := by
  change ¬¬(0 < 1)
  decide

private def oneInput : Unit ↪ (Fin 1 → ℕ) where
  toFun _ := fun _ => 1
  inj' := by intro a b _; cases a; cases b; rfl

-- A changed native guard can stop with positive rank: 15 -> 7 -> 3 -> 1, then exit.
example : Realizes .exact
    (fun (d, a) => boundedWhile (fun _ a => 1 < a) half d (rank a + 8) a)
    (appendWords oneInput word) word
    (fun w (_, a) _ => Fits w a ∧ rank a ≤ rank a + 8)
    (fun (d, a) s => whileWork (fun _ a => 1 < a) half (fun _ _ => 3) d (rank a + 8) a s) := by
  apply Realizes.whileMeasure oneInput word (.lt 0 1) (fun (_, a) => rank a + 8)
    (half_realizes oneInput) (fun w _ a _ => Fits w a) (fun _ a _ => rank a)
  · intro w d a s hi hr
    have ha := rank_eq_zero hr
    subst a
    change ¬(1 < 0)
    omega
  · intro w d a s hi hg _
    change 1 < a at hg
    refine ⟨⟨by omega, hi⟩, hi.of_le (Nat.shiftRight_le a 1), ?_⟩
    change rank (a >>> 1) < rank a
    have := rank_half (show 0 < a by omega)
    omega

example (s : Memory.State) :
    (Memory.spec 4).clientResult s (boundedWhile (fun _ : Unit => fun a => 1 < a) half () 12 15)
        = 1 ∧
      whileWork (fun _ : Unit => fun a => 1 < a) half (fun _ _ => 3) () 12 15 s = 12 ∧
      whileSafe (fun _ : Unit => fun a => 1 < a) half
        (fun w (_, a) _ => 0 < a ∧ Fits w a) 4 () 12 15 s := by
  norm_num [boundedWhile, half, whileWork, whileSafe, StateTransitionSpec.clientResult,
    StateTransitionSpec.clientState, ← PFunctor.FreeM.bind_eq_bind,
    StateTransitionSpec.runClient_bind, Fits]

-- The source potential pays every query-free iteration and retains seven unused exit credits.
example (w n a : ℕ) (s : Memory.State) (hr : rank a ≤ n) :
    memoryCost (boundedWhile guard half () n a) s +
      whileWork guard half (fun _ _ => 3) () n a s + 7 ≤ 4 * rank a + 7 := by
  have hsource := loop_zero () n a hr
  have hv : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile guard half () n a)) := by
    rw [hsource]
    trivial
  have h := while_charge_le_potential guard half (fun _ _ => 3) w ()
    (fun _ _ => True) (fun a _ => 4 * rank a + 7)
    (fun a s _ hg _ => by
      have hp := rank_half hg
      refine ⟨trivial, ?_⟩
      change 0 + 3 + 1 + (4 * rank (a >>> 1) + 7) ≤ 4 * rank a + 7
      omega) trivial hv
  simpa [hsource, StateTransitionSpec.clientResult, StateTransitionSpec.clientState, rank] using h

/-- Scratch size selected from `Prop`-valued `halvingRank_realizes`. -/
private noncomputable def halvingScratch : ℕ := halvingRank_realizes.scratchSize

/-- Uniform register count for `halvingCode`. -/
private noncomputable abbrev halvingRegs : ℕ := 2 + (1 + halvingScratch + 1) + 2

private theorem halvingRegs_ge : 6 ≤ halvingRegs := by
  dsimp only [halvingRegs]
  omega

/-- Uniform exchange factor selected from `Prop`-valued `halvingRank_realizes`. -/
private noncomputable def halvingFactor : ℕ := halvingRank_realizes.factor

/-- Allocation frontier register for `halvingCode`. -/
private noncomputable def halvingFrontier : Fin halvingRegs :=
  ⟨2 + (1 + halvingScratch + 1) + 1, by
    dsimp only [halvingRegs]
    omega⟩

/-- Argument registers for `halvingCode`. -/
private noncomputable def halvingSrc (i : Fin 2) : Fin halvingRegs :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (by decide) halvingRegs_ge)⟩

/-- Result and scratch registers for `halvingCode`. -/
private noncomputable def halvingTmp (i : Fin (1 + halvingScratch + 1)) : Fin halvingRegs :=
  ⟨2 + i.val, by
    dsimp only [halvingRegs]
    omega⟩

/-- Result register of `halvingCode`. -/
private noncomputable def halvingOut : Fin halvingRegs :=
  halvingTmp (Fin.castAdd (halvingScratch + 1) 0)

/-- Disjoint caller register preserved by `halvingCode`. -/
private noncomputable def halvingControl : Fin halvingRegs :=
  ⟨2 + (1 + halvingScratch + 1), by
    dsimp only [halvingRegs]
    omega⟩

/-- Selected native code witness from `Prop`-valued `halvingRank_realizes` (`Classical.choose`);
because the target returns `rank a`, no loop-free constant emitter can witness the `Prop`. -/
private noncomputable def halvingCode : Code .exact halvingRegs :=
  halvingRank_realizes.code halvingFrontier halvingSrc halvingTmp

/-- One selected witness from `halvingRank_realizes` works at every width (including zero),
overwrites `halvingOut = keep` with `rank a`, and preserves memory and `halvingControl`. -/
theorem uniform_halving :
    ∀ w a keep mem, Fits w a → Fits w keep → (∀ i, Fits w (mem i)) →
      let x : Data halvingRegs :=
        ⟨fun i => if i.val = 1 then a else if i.val = 0 then 0 else keep, mem⟩
      x.regs ⟨1, Nat.lt_of_lt_of_le (by decide) halvingRegs_ge⟩ = a ∧
        x.regs halvingOut = keep ∧ x.regs halvingControl = keep ∧
        ∃ y, ExecWithin w halvingCode x y
            (halvingFactor * ((if a = 0 then 0 else a.log2 + 1) + 2)) ∧
          y.regs halvingOut = (if a = 0 then 0 else a.log2 + 1) ∧ y.mem = mem ∧
          y.regs halvingControl = keep := by
  intro w a keep mem ha hk hm x
  have hi : Function.Injective halvingTmp := by fin_index [halvingTmp]
  have hd (i : Fin 2) (j : Fin (1 + halvingScratch + 1)) : halvingSrc i ≠ halvingTmp j := by
    fin_index [halvingSrc, halvingTmp]
  have hf (j : Fin (1 + halvingScratch + 1)) : halvingTmp j ≠ halvingFrontier := by
    fin_index [halvingTmp, halvingFrontier]
  have hs (i : Fin 2) : halvingSrc i ≠ halvingFrontier := by
    fin_index [halvingSrc, halvingFrontier]
  have hx : x.Bounded w := by
    refine ⟨fun i => ?_, hm⟩
    change Fits w (if i.val = 1 then a else if i.val = 0 then 0 else keep)
    split_ifs <;> first | exact ha | exact fits_zero w | exact hk
  have hin : x.regs ∘ halvingSrc = words ((), a) := by
    funext i
    fin_cases i <;> rfl
  have hsource : halvingRankProg ((), a) = pure (rank a) := by
    change (boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) rankStep () (rank a + 8) (a, 0) >>=
      fun p => pure p.2) = pure (rank a)
    rw [halvingRank_loop () (rank a + 8) a 0 (by omega), pure_bind, Nat.zero_add]
  have hvalid : (Memory.spec w).ValidHistory (memoryState halvingFrontier x)
      ((Memory.spec w).clientHistory (memoryState halvingFrontier x)
        (halvingRankProg ((), a))) := by
    rw [hsource]
    trivial
  obtain ⟨y, hy, hmy, hout, hframe⟩ :=
    (halvingRank_realizes.code_spec halvingFrontier halvingSrc halvingTmp hi hd hf hs).2
      w ((), a) x hx hin ha hvalid
  dsimp only at hy hmy hout
  rw [hsource, memoryCost_pure] at hy
  have hyout : y.regs halvingOut = rank a := by
    dsimp only [halvingOut]
    change y.regs (halvingTmp (Fin.castAdd (halvingRank_realizes.scratchSize + 1) 0)) = rank a
    simpa [hsource, word, StateTransitionSpec.clientResult] using hout 0
  have hxctrl : x.regs halvingControl = keep := by
    change (if halvingControl.val = 1 then a
      else if halvingControl.val = 0 then 0 else keep) = keep
    split_ifs with h1 h0
    · exact absurd h1 (by
        change 2 + (1 + halvingScratch + 1) ≠ 1
        omega)
    · exact absurd h0 (by
        change 2 + (1 + halvingScratch + 1) ≠ 0
        omega)
    · rfl
  have hctrl : y.regs halvingControl = keep := by
    rw [hframe halvingControl (by fin_index [halvingControl, halvingFrontier])
      (by fin_index [halvingTmp, halvingControl])]
    exact hxctrl
  refine ⟨rfl, rfl, hxctrl, y, ?_, hyout, ?_, hctrl⟩
  · simpa only [halvingCode, halvingFactor, Nat.zero_add, rank, Nat.add_assoc] using hy
  · rw [hsource] at hmy
    exact congrArg Memory.State.mem hmy

-- The SAME selected witness runs with false guard at width zero (`0 ↦ 0`) and computes non-trivial
-- logarithmic rank `4` at width four (`15 ↦ 4`), overwriting `halvingOut = 9` while preserving
-- caller register and dirty memory.
example :
    (∃ y, ExecWithin 0 halvingCode ⟨fun _ => 0, fun _ => 0⟩ y (halvingFactor * 2) ∧
        y.regs halvingOut = 0) ∧
    (let x : Data halvingRegs :=
        ⟨fun i => if i.val = 1 then 15 else if i.val = 0 then 0 else 9, fun _ => 9⟩;
      x.regs ⟨1, Nat.lt_of_lt_of_le (by decide) halvingRegs_ge⟩ = 15 ∧ x.regs halvingOut = 9 ∧
        ∃ y, ExecWithin 4 halvingCode x y (halvingFactor * 6) ∧
          y.regs halvingOut = 4 ∧ y.mem 100 = 9 ∧ y.regs halvingControl = 9) := by
  have h₀ := uniform_halving 0 0 0 (fun _ => 0) (by decide) (by decide) (fun _ => by decide)
  obtain ⟨-, -, -, y₀, hy₀, ho₀, -, -⟩ := h₀
  have hx₀ : (⟨fun i => if i.val = 1 then 0 else if i.val = 0 then 0 else 0, fun _ => 0⟩ :
      Data halvingRegs) = ⟨fun _ => 0, fun _ => 0⟩ := by
    ext i <;> simp
  rw [hx₀] at hy₀
  have h₁₅ := uniform_halving 4 15 9 (fun _ => 9) (by decide) (by decide) (fun _ => by decide)
  obtain ⟨hin, hxout, -, y₁₅, hy₁₅, ho₁₅, hm₁₅, hc₁₅⟩ := h₁₅
  refine ⟨⟨y₀, by simpa using hy₀, ho₀⟩, hin, hxout, y₁₅, ?_, ?_, congrFun hm₁₅ 100, hc₁₅⟩
  · simpa using hy₁₅
  · simpa using ho₁₅

end CslibFrontierTests.WordRAMRealizationWhile

end WordRAMRealizationWhileSection

/-! ## WordRAMRealizationCall -/

section WordRAMRealizationCallSection

/-!
# Calls to separately certified memory methods

The methods are parameters, so their implementations cannot be unfolded. Calls select existing
live words, may alias inputs, and carry their method domain to the reached memory. Computed
arguments are automatically staged with charged glue in the callee's input encoding.
-/


namespace Cslib.WordRAM.Realization.Tests.Call

open Cslib.DataStructure

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := appendWords word word
private abbrev unitWords : Unit ↪ (Fin 0 → ℕ) := (Equiv.ofUnique Unit (Fin 0 → ℕ)).toEmbedding

-- This encoding has an unsupported glue coordinate, while its second word retains injectivity.
private def squaredWords : ℕ ↪ (Fin 2 → ℕ) where
  toFun n := ![n ^ 2, n]
  inj' := fun _ _ h => congrFun h 1

-- A separately certified method consumes a projection of a larger live environment.
theorem projection_call (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => m d.2) (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w d s => P w d.2 s) (fun _ _ => 0) := by
  realize
  exact h

-- A tuple-argument certificate can certify a curried method without unfolding its body.
example (m : ℕ → ℕ → Memory.Prog ℕ) (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : Realizes .exact (fun d : ℕ × ℕ => m d.1 d.2) pairWords word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => m d.2 d.1) pairWords word
      (fun w d s => P w (d.2, d.1) s) (fun _ _ => 0) := by
  realize
  exact h

-- A curried opaque extraction feeds the canonical three-word optional-pair continuation.
example (extract : ℕ → ℕ → Memory.Prog (Option (ℕ × ℕ)))
    (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : Realizes .exact (fun d : ℕ × ℕ => extract d.1 d.2) pairWords
      (WordEncoding.encode (α := Option (ℕ × ℕ))) P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
      match ← extract d.2 d.1 with
      | none => pure (0, 0)
      | some (v, k) => pure (v, k)) pairWords pairWords
      (fun w d s => P w (d.2, d.1) s) (fun _ _ => 0) := by
  realize
  exact h

-- A small faithful dependent-index fixture pins the actual staged-call failure.
private def indexedWords : (Σ n : ℕ, Fin n) ↪ (Fin 2 → ℕ) where
  toFun d := ![d.1, d.2.val]
  inj' := by
    rintro ⟨n, i⟩ ⟨m, j⟩ h
    have hn : n = m := congrFun h 0
    subst m
    have hi : i = j := Fin.ext (congrFun h 1)
    cases hi
    rfl

private abbrev IndexedArgument := ((Σ n : ℕ, Fin n) × ℕ) × ℕ
private abbrev indexedInput : IndexedArgument ↪ (Fin 4 → ℕ) :=
  appendWords (appendWords indexedWords word) word

-- The implicit index must be solved before its dependent argument after charged pair staging.
example (m : {n : ℕ} → Fin n → ℕ → ℕ → Memory.Prog Unit)
    (P : ℕ → IndexedArgument → Memory.State → Prop)
    (hm : Realizes .exact (fun d : IndexedArgument => m d.1.1.2 d.1.2 d.2)
      indexedInput unitWords P (fun _ _ => 0)) :
    Realizes .exact (fun d : IndexedArgument => do
      let a ← pure (d.1.2, d.2)
      m d.1.1.2 a.1 a.2) indexedInput unitWords P (fun _ _ => 0) := by
  realize
  exact h

-- Scalar staging also charges the subtraction and constant before entering the method domain.
example (m : {n : ℕ} → Fin n → ℕ → ℕ → Memory.Prog Unit)
    (P : ℕ → IndexedArgument → Memory.State → Prop)
    (hm : Realizes .exact (fun d : IndexedArgument => m d.1.1.2 d.1.2 d.2)
      indexedInput unitWords P (fun _ _ => 0)) :
    Realizes .exact (fun d : IndexedArgument => do
      let size ← pure (d.1.2 - 1)
      let start ← pure 1
      m d.1.1.2 size start) indexedInput unitWords
      (fun w d s => 1 ≤ d.1.2 ∧ P w ((d.1.1, d.1.2 - 1), 1) s)
      (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2 | exact (hwords 2).of_le h.1

-- Input registers need not be distinct: the existing reindex rule permits aliasing.
example (m : ℕ × ℕ → Memory.Prog ℕ) (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : Realizes .exact m pairWords word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ => m (d, d)) word word
      (fun w d s => P w (d, d) s) (fun _ _ => 0) := by
  realize
  exact h

-- The returned word is live in the continuation, without revealing the method body.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
      let a ← m d.1
      Memory.write d.2 a) pairWords unitWords
      (fun w d s => P w d.1 s) (fun _ _ => 0) := by
  realize
  exact h

-- A call's domain is required at the actual state reached after a write.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
      Memory.write d.1 d.2
      m d.2) pairWords word
      (fun w d s => P w d.2 ⟨Function.update s.mem d.1 d.2, s.frontier⟩)
      (fun _ _ => 0) := by
  realize
  exact h

-- Automatic staging still requires the arithmetic result to fit; it is not free rewiring.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (fun d : ℕ => m (d + 1)) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

-- A computed scalar argument needs no handwritten `pure` stage.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ => m (d + 1)) word word
      (fun w d s => Fits w (d + 1) ∧ P w (d + 1) s) (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2

-- Its explicit pure step is certified glue; the fitting arithmetic result stays visible.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ => do
      let a ← pure (d + 1)
      m a) word word
      (fun w d s => Fits w (d + 1) ∧ P w (d + 1) s) (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2

-- Curried methods can combine computed coordinates, including repeated arguments.
example (m : ℕ → ℕ → Memory.Prog ℕ) (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : Realizes .exact (fun d : ℕ × ℕ => m d.1 d.2) pairWords word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ => m (d + 1) (d + 1)) word word
      (fun w d s => Fits w (d + 1) ∧ P w (d + 1, d + 1) s) (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2

-- The whole dependent argument uses its supplied encoding; no `WordEncoding` is inferred.
example (m : {n : ℕ} → Fin n → ℕ → ℕ → Memory.Prog Unit)
    (P : ℕ → IndexedArgument → Memory.State → Prop)
    (hm : Realizes .exact (fun d : IndexedArgument => m d.1.1.2 d.1.2 d.2)
      indexedInput unitWords P (fun _ _ => 0)) :
    Realizes .exact (fun d : IndexedArgument => m d.1.1.2 (d.1.2 - 1) 1)
      indexedInput unitWords
      (fun w d s => 1 ≤ d.1.2 ∧ P w ((d.1.1, d.1.2 - 1), 1) s)
      (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2 | exact (hwords 2).of_le h.1

-- Staging preserves the callee's obligation at the memory reached after an earlier write.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : Realizes .exact m word word P (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
      Memory.write d.1 d.2
      m (d.2 + 1)) pairWords word
      (fun w d s => Fits w (d.2 + 1) ∧
        P w (d.2 + 1) ⟨Function.update s.mem d.1 d.2, s.frontier⟩)
      (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2

-- Standard-basis truncated subtraction has no exact-subtraction domain obligation.
example (m : ℕ → Memory.Prog ℕ)
    (hm : Realizes .standard m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .standard (fun d : ℕ × ℕ => m (d.1 - d.2)) pairWords word
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Exact subtraction still requires definedness, even when its truncated result fits.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (fun d : ℕ × ℕ => m (d.1 - d.2)) pairWords word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

-- A fitting quotient does not grant exact division by zero.
example (m : ℕ → Memory.Prog ℕ)
    (_hm : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) : True := by
  fail_if_success
    have _ : Realizes .exact (fun d : ℕ × ℕ => m (d.1 / d.2)) pairWords word
        (fun _ _ _ => True) (fun _ _ => 0) := by realize
  trivial

example (m : ℕ → Memory.Prog ℕ)
    (hm : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => m (d.1 / d.2)) pairWords word
      (fun _ d _ => d.2 ≠ 0) (fun _ _ => 0) := by
  realize
  exact h

-- Frontier-bounded certificates use the same staging path and preserve their stronger contract.
example (m : ℕ → Memory.Prog ℕ) (P : ℕ → ℕ → Memory.State → Prop)
    (hm : RealizesBounded .exact m word word P (fun _ _ => 0)) :
    RealizesBounded .exact (fun d : ℕ => m (d + 1)) word word
      (fun w d s => Fits w (d + 1) ∧ P w (d + 1) s) (fun _ _ => 0) := by
  realize <;> first | exact h.1 | exact h.2

-- Failed staging of the first candidate's unsupported power must roll back its argument
-- unification before trying a later certificate for the same method and basis.
example (m : ℕ → Memory.Prog ℕ)
    (_wrong : Realizes .exact m squaredWords word (fun _ _ _ => True) (fun _ _ => 0))
    (hm : Realizes .exact m word word (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ => m (d + 1)) word word
      (fun w d _ => Fits w (d + 1)) (fun _ _ => 0) := by
  realize
  exact h

end Cslib.WordRAM.Realization.Tests.Call

end WordRAMRealizationCallSection
