/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.PointerMachine.Tarjan
public import CslibFrontier.Computability.PointerMachine.WordRAM.NaturalSimulation
import CslibFrontier.Computability.PointerMachine.SymbolicExec
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Compiled Standard Word-RAM Union–Find from Pointer-Machine Programs

This module is an unregistered compiled standard word-RAM formalization step toward `#10382` and
`#5441` (not yet a registered cited endpoint of `[Tarjan1975]`, `[Tarjan1979]`, or `[CLRS2009]`
§21.4 Theorem 21.14). It compiles `makeSetCode.program` and `disjointSetCode.program` to finite
standard word-RAM programs (`makeSetProgram`, `disjointSetProgram`) via
`Cslib.PointerMachine.WordRAM.Natural.scalars`.

Because `disjointSetCode` allocates zero records (`mem_disjointSetCode_program`), tests only `<`
(`Natural.Test.lt`), and only applies `Natural.Operation.maxSucc` either to `0` (producing Boolean
`1`) or to equal-rank distinct roots `rx ≠ ry` (producing `rank[ry] + 1 < n ≤ heap.length <
nodeAddr L heap.length` under `UnionFind.ValidRank`):

* the compiler overhead for `disjointSetProgram` is at most `7` word-RAM instructions per
  pointer-machine instruction, independent of `extra` and `regs`
  (`Natural.overhead_le_of_no_create`);
* `Fits` is an **exact step invariant** of `disjointSetCode.program` under `UnionFind.ValidRank`,
  so the required word width `w` depends only on the static heap frontier `nodeAddr L heap.length`
  and stored client payloads/registers — **never** on the operation sequence length `ops.length`;
* sequential operations execute directly on the same persistent word-RAM memory
  (`WordRAMOpSeq`), writing only `ptrReg L argX`, `ptrReg L argY`, and `dataReg L tagAns` and
  restarting at `pc = 0` without re-encoding the heap.

Furthermore, `makeSetProgram` and `disjointSetProgram` share the exact same `layout extra regs`,
so `WordRAMMakeSetSeq` allocates `n` singletons in at most `(20 * extra + 70) * n` standard
word-RAM instructions (`≤ 70 * n` when `extra = 0`) and hands the resulting persistent word-RAM
memory directly to `WordRAMOpSeq`, yielding an end-to-end standard word-RAM bound of
`(20 * extra + 70) * n + m * (315 * Nat.inverseAckermannTwo m n + 133)` under a purely static word
width `Fits w (nodeAddr L (s₀.heap.length + n))`.

## Scope and convention notes

* `PMOp n` covers `same` and `union`; dynamic singleton creation runs via `makeSetProgram`
  (`WordRAMMakeSetSeq`), bounded separately by `(20 * extra + 70) * n`.
* `Nat.inverseAckermannTwo m n` uses `d = m / n + 1` for `m ≥ n` and `Nat.inverseAckermann n`
  for `m < n`, matching `Cslib.DataStructure.DisjointSet.Tarjan`.
* Primary-source bibliographic status of `[Tarjan1975]` and `[Tarjan1979]` is tracked in
  `manual/sources.md`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.PointerMachine.makeSetProgram`, `disjointSetProgram`: compiled
  standard word-RAM programs for dynamic `makeSet` and unified `{same, union}`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.WordRAMMakeSetSeq`: persistent-memory sequential
  standard word-RAM execution of `makeSetProgram`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.WordRAMOpSeq`: persistent-memory sequential
  standard word-RAM execution of `disjointSetProgram` over `List (PMOp n)`.

## Main results

* `makeSet_wordRAM_correct`: compiled single `makeSet` correctness in at most `20 * extra + 70`
  standard word-RAM instructions.
* `disjointSet_wordRAM_correct`: compiled single `{same, union}` correctness in at most
  `63 * trace + 7` standard word-RAM instructions with exact `Fits` preservation.
* `disjointSetSeq_wordRAM_correct`: persistent-memory multi-operation compiled word-RAM
  correctness and `63 * totalTrace + 7 * ops.length` instruction bound.
* `disjointSetSeq_wordRAM_tarjan_two_param`: compiled standard word-RAM two-parameter bound
  `totalSteps ≤ ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133)` under static
  word-fit assumptions.
* `disjointSetSeq_wordRAM_linear_of_dense`: linear `448 * ops.length` compiled standard word-RAM
  corollary whenever `n * Nat.log 2 n ≤ ops.length`.
* `makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param`: end-to-end dynamic `makeSet` and binary
  sequence compiled word-RAM theorem under static `Fits w (nodeAddr L (s₀.heap.length + n))`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapter 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
* [R. E. Tarjan, *A class of algorithms which require nonlinear time to maintain disjoint sets*,
  JCSS 18(2), pp. 110–127, 1979][Tarjan1979].
-/

public section

namespace Cslib.DataStructure.DisjointSet.PointerMachine

open Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.PointerMachine
open Cslib.PointerMachine.WordRAM
  (nodeAddr regCount Repr Fits ptrReg dataReg ptrWord stride)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)
open Cslib.PointerMachine.WordRAM.Natural.Operation (zero maxSucc)
open Cslib.PointerMachine.WordRAM.Natural.Test (lt)
open DisjointSet.PointerMachine.Field PtrReg DataReg

variable {extra regs : ℕ}

/-! ## Compiled programs and persistent-memory execution relations -/

/-- Standard word-RAM program compiled from `makeSetCode.program` over `layout extra regs`. -/
@[expose] def makeSetProgram :
    Cslib.WordRAM.Program .standard (regCount (layout extra regs)) :=
  (scalars (layout extra regs)).compile (makeSetCode (extra := extra) (regs := regs)).program

/-- Standard word-RAM program compiled from `disjointSetCode.program` over `layout extra regs`. -/
@[expose] def disjointSetProgram :
    Cslib.WordRAM.Program .standard (regCount (layout extra regs)) :=
  (scalars (layout extra regs)).compile (disjointSetCode (extra := extra) (regs := regs)).program

/-- Persistent-memory sequential execution of `prog` (`makeSetProgram`) `k` times on standard
word-RAM memory, restarting at `pc = 0` for each allocation and summing total instructions
(including each halt). -/
inductive WordRAMMakeSetSeq {r : ℕ} (w : ℕ) (prog : Cslib.WordRAM.Program .standard r) :
    ℕ → Cslib.WordRAM.Data r → Cslib.WordRAM.Data r → ℕ → Prop
  | zero (z : Cslib.WordRAM.Data r) : WordRAMMakeSetSeq w prog 0 z z 0
  | succ {k : ℕ} {z z₁ z₂ : Cslib.WordRAM.Data r} {pc₁ s₁ s₂ : ℕ}
      (run : Cslib.WordRAM.Runs w prog ⟨0, z⟩ ⟨pc₁, z₁⟩ s₁)
      (halt : Cslib.WordRAM.step w prog ⟨pc₁, z₁⟩ = .halt 0)
      (tail : WordRAMMakeSetSeq w prog k z₁ z₂ s₂) :
      WordRAMMakeSetSeq w prog (k + 1) z z₂ ((s₁ + 1) + s₂)

/-- Persistent-memory sequential execution of `prog` (`disjointSetProgram`) across `ops :
List (PMOp n)` on standard word-RAM memory at heap addresses `addr : Fin n → ℕ`: before each
operation, only `ptrReg L argX`, `ptrReg L argY`, and `dataReg L tagAns` are updated and `prog`
restarts at `pc = 0`, returning each Boolean answer in `dataReg L tagAns` without re-encoding
the heap. -/
inductive WordRAMOpSeq {n : ℕ} (w : ℕ) (addr : Fin n → ℕ)
    (prog : Cslib.WordRAM.Program .standard (regCount (layout extra regs))) :
    List (PMOp n) → Cslib.WordRAM.Data (regCount (layout extra regs)) →
    Cslib.WordRAM.Data (regCount (layout extra regs)) → List Bool → ℕ → Prop
  | nil (z : Cslib.WordRAM.Data (regCount (layout extra regs))) :
      WordRAMOpSeq w addr prog [] z z [] 0
  | cons {op : PMOp n} {ops : List (PMOp n)}
      {z z₁ z₂ : Cslib.WordRAM.Data (regCount (layout extra regs))}
      {ans : Bool} {answers : List Bool} {pc₁ s₁ s₂ : ℕ}
      (run : Cslib.WordRAM.Runs w prog
        ⟨0, ((z.set (ptrReg (layout extra regs) argX)
              (ptrWord (layout extra regs) (some (addr op.argX)))).set
            (ptrReg (layout extra regs) argY)
              (ptrWord (layout extra regs) (some (addr op.argY)))).set
            (dataReg (layout extra regs) tagAns) op.tag⟩
        ⟨pc₁, z₁⟩ s₁)
      (halt : Cslib.WordRAM.step w prog ⟨pc₁, z₁⟩ = .halt 0)
      (hans : z₁.regs (dataReg (layout extra regs) tagAns) = if ans then 1 else 0)
      (tail : WordRAMOpSeq w addr prog ops z₁ z₂ answers s₂) :
      WordRAMOpSeq w addr prog (op :: ops) z z₂ (ans :: answers) ((s₁ + 1) + s₂)

/-! ## Private `Fits` step-invariance machinery -/

/-- Every state reachable within the first `n` steps of `Runs code x _ n` satisfies `P`. -/
private def RunsAll (code : List (Instr model (layout extra regs)))
    (x : State model (layout extra regs)) (n : ℕ)
    (P : State model (layout extra regs) → Prop) : Prop :=
  ∀ z k, Runs code x z k → k ≤ n → P z

private theorem runs_single {code : List (Instr model (layout extra regs))}
    {x y : State model (layout extra regs)} (h : step code x = some y) : Runs code x y 1 :=
  Relation.RelatesInSteps.single h

private theorem exec_runs_contains {p : List (Instr model (layout extra regs))}
    {c : Code model (layout extra regs)} {x y : State model (layout extra regs)} {m pc : ℕ}
    (he : Cslib.PointerMachine.Exec c x y m) (hp : Program.Contains p pc (c.assemble pc)) :
    Runs p { x with pc := pc } { y with pc := pc + c.size } m := by
  obtain ⟨pre, post, rfl, hpre⟩ := hp
  rw [← hpre]
  exact he.runs pre post

private theorem runs_take {code : List (Instr model (layout extra regs))}
    {x z : State model (layout extra regs)} {m k : ℕ}
    (hz : Runs code x z k) (hm : m ≤ k) :
    ∃ y, Runs code x y m ∧ Runs code y z (k - m) := by
  induction k generalizing z with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨x, .refl _, hz⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨z, hz, by rw [Nat.sub_self]; exact .refl z⟩
    · obtain ⟨w, hw, hstep⟩ := hz.succ
      obtain ⟨y, hy₁, hy₂⟩ := ih hw (by omega)
      refine ⟨y, hy₁, ?_⟩
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub]
      exact hy₂.tail _ _ _ _ hstep

private theorem runsAll_trans {code : List (Instr model (layout extra regs))}
    {x y : State model (layout extra regs)} {n₁ n₂ : ℕ}
    {P : State model (layout extra regs) → Prop}
    (h₁ : Runs code x y n₁) (hp₁ : RunsAll code x n₁ P) (hp₂ : RunsAll code y n₂ P) :
    RunsAll code x (n₁ + n₂) P := by
  intro z k hz hk
  rcases Nat.le_total k n₁ with hle | hge
  · exact hp₁ z k hz hle
  · obtain ⟨y', hy₁, hy₂⟩ := runs_take hz hge
    obtain rfl : y' = y := Runs.deterministic hy₁ h₁
    exact hp₂ z (k - n₁) hy₂ (by omega)

private theorem runsAll_zero {code : List (Instr model (layout extra regs))}
    {x : State model (layout extra regs)} {P : State model (layout extra regs) → Prop}
    (hx : P x) : RunsAll code x 0 P := by
  intro z k hz hk
  obtain rfl : k = 0 := by omega
  exact hz.zero ▸ hx

private theorem runsAll_one {code : List (Instr model (layout extra regs))}
    {x y : State model (layout extra regs)} {P : State model (layout extra regs) → Prop}
    (hs : step code x = some y) (hx : P x) (hy : P y) : RunsAll code x 1 P := by
  intro z k hz hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact hz.zero ▸ hx
  · obtain rfl : k = 1 := by omega
    exact Runs.deterministic (runs_single hs) hz ▸ hy

private theorem runsAll_loop_step {p : List (Instr model (layout extra regs))}
    {x x' y y' : State model (layout extra regs)} {m₁ m₂ : ℕ}
    {P : State model (layout extra regs) → Prop}
    (h1 : step p x = some x') (hx : P x) (hx' : P x')
    (hb : Runs p x' y m₁) (hrab : RunsAll p x' m₁ P)
    (h2 : step p y = some y') (hy : P y) (hy' : P y')
    (hral : RunsAll p y' m₂ P) :
    RunsAll p x (m₁ + m₂ + 2) P := by
  have hrun1 := (runs_single h1).trans hb
  have hrun12 := hrun1.trans (runs_single h2)
  have hra1 := runsAll_trans (runs_single h1) (runsAll_one h1 hx hx') hrab
  have hra12 := runsAll_trans hrun1 hra1 (runsAll_one h2 hy hy')
  simpa only [show 1 + m₁ + 1 + m₂ = m₁ + m₂ + 2 by omega] using
    runsAll_trans hrun12 hra12 hral

/-- Structured execution witnessing that every state along the execution satisfies `P`. -/
private inductive SafeExec (P : State model (layout extra regs) → Prop) :
    Code model (layout extra regs) →
    State model (layout extra regs) → State model (layout extra regs) → ℕ → Prop
  | skip {x} (hx : P x) : SafeExec P .skip x x 0
  | op {o x y} (ho : o.effect x = y) (hx : P x) (hy : P y) : SafeExec P (.op o) x y 1
  | seq {c₁ c₂ x y z m₁ m₂} (h₁ : SafeExec P c₁ x y m₁) (h₂ : SafeExec P c₂ y z m₂) :
      SafeExec P (.seq c₁ c₂) x z (m₁ + m₂)
  | branch_pos {t pos neg x y m} (ht : t.Holds x) (h : SafeExec P pos x y m) :
      SafeExec P (.branch t pos neg) x y (m + 1)
  | branch_neg {t pos neg x y m} (ht : ¬t.Holds x) (h : SafeExec P neg x y m) :
      SafeExec P (.branch t pos neg) x y (m + 2)
  | loop_exit {t body x} (ht : ¬t.Holds x) (hx : P x) :
      SafeExec P (.loop t body) x x 2
  | loop_iter {t body x y z m₁ m₂} (ht : t.Holds x)
      (hb : SafeExec P body x y m₁) (hl : SafeExec P (.loop t body) y z m₂) :
      SafeExec P (.loop t body) x z (m₁ + m₂ + 2)
  | loopUntil_exit {t body x} (ht : t.Holds x) (hx : P x) :
      SafeExec P (.loopUntil t body) x x 1
  | loopUntil_iter {t body x y z m₁ m₂} (ht : ¬t.Holds x)
      (hb : SafeExec P body x y m₁) (hl : SafeExec P (.loopUntil t body) y z m₂) :
      SafeExec P (.loopUntil t body) x z (m₁ + m₂ + 2)

private theorem SafeExec.toExec {P} {c x y m}
    (h : SafeExec (extra := extra) (regs := regs) P c x y m) :
    Cslib.PointerMachine.Exec c x y m := by
  induction h with
  | skip _ => exact .skip
  | op ho _ _ => exact ho ▸ Cslib.PointerMachine.Exec.op
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos ht _ ih => exact .branch_pos ht ih
  | branch_neg ht _ ih => exact .branch_neg ht ih
  | loop_exit ht _ => exact .loop_exit ht
  | loop_iter ht _ _ ihb ihl => exact .loop_iter ht ihb ihl
  | loopUntil_exit ht _ => exact .loopUntil_exit ht
  | loopUntil_iter ht _ _ ihb ihl => exact .loopUntil_iter ht ihb ihl

private theorem SafeExec.start_holds {P} {c x y m}
    (h : SafeExec (extra := extra) (regs := regs) P c x y m) : P x := by
  induction h with
  | skip hx | op _ hx _ | loop_exit _ hx | loopUntil_exit _ hx => exact hx
  | seq _ _ ih _ | branch_pos _ _ ih | branch_neg _ _ ih
  | loop_iter _ _ _ ih _ | loopUntil_iter _ _ _ ih _ => exact ih

private theorem SafeExec.end_holds {P} {c x y m}
    (h : SafeExec (extra := extra) (regs := regs) P c x y m) : P y := by
  induction h with
  | skip hx | op _ _ hx | loop_exit _ hx | loopUntil_exit _ hx => exact hx
  | seq _ _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih
  | loop_iter _ _ _ _ ih | loopUntil_iter _ _ _ _ ih => exact ih

private theorem SafeExec.runsAll {P : State model (layout extra regs) → Prop}
    {p : List (Instr model (layout extra regs))} {c : Code model (layout extra regs)}
    {x y : State model (layout extra regs)} {m pc : ℕ}
    (hP : ∀ s pc', P s → P { s with pc := pc' })
    (h : SafeExec P c x y m) (hp : Program.Contains p pc (c.assemble pc)) :
    RunsAll p { x with pc := pc } m P := by
  induction h generalizing pc with
  | skip hx => exact runsAll_zero (hP _ _ hx)
  | op ho hx hy => exact runsAll_one (ho ▸ step_op hp.head) (hP _ _ hx) (hP _ _ hy)
  | @seq c₁ c₂ _ _ _ _ _ h₁ _ ih₁ ih₂ =>
    have hp₂ : Program.Contains p (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
      simpa only [Code.length_assemble] using hp.append_right
    exact runsAll_trans (exec_runs_contains h₁.toExec hp.append_left) (ih₁ hp.append_left) (ih₂ hp₂)
  | @branch_pos _ pos neg _ _ m ht h ih =>
    have hstep := step_test_pos hp.head ht
    have hpos_c : Program.Contains p (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
      have h' := (hp.cons_tail.append_right (q₁ := Code.assemble neg (pc + 1))).cons_tail
      rw [Code.length_assemble, show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at h'
      exact h'
    simpa only [Nat.add_comm 1 m] using runsAll_trans (runs_single hstep)
      (runsAll_one hstep (hP _ _ h.start_holds) (hP _ _ h.start_holds)) (ih hpos_c)
  | @branch_neg _ _ neg _ y m ht h ih =>
    have hstep := step_test_neg hp.head ht
    have hneg_c := hp.cons_tail.append_left
    have hgoto := step_goto (x := y) (by
      simpa only [Code.length_assemble] using
        (hp.cons_tail.append_right (q₁ := Code.assemble neg (pc + 1))).head)
    have hrun1 := (runs_single hstep).trans (exec_runs_contains h.toExec hneg_c)
    have hra1 := runsAll_trans (runs_single hstep)
      (runsAll_one hstep (hP _ _ h.start_holds) (hP _ _ h.start_holds)) (ih hneg_c)
    simpa only [Nat.add_comm 1 m, Nat.add_assoc] using
      runsAll_trans hrun1 hra1 (runsAll_one hgoto (hP _ _ h.end_holds) (hP _ _ h.end_holds))
  | @loop_exit _ _ x ht hx =>
    have h1 := step_test_neg hp.head ht
    have h2 := step_goto (x := x) hp.cons_tail.head
    exact runsAll_trans (runs_single h1) (runsAll_one h1 (hP _ _ hx) (hP _ _ hx))
      (runsAll_one h2 (hP _ _ hx) (hP _ _ hx))
  | @loop_iter _ body _ y _ _ _ ht hb _ ihb ihl =>
    have hbc : Program.Contains p (pc + 2) (body.assemble (pc + 2)) := by
      simpa only [Nat.add_assoc] using hp.cons_tail.cons_tail.append_left
    have h2 := step_goto (x := y) (by
      have h' := hp.cons_tail.cons_tail.append_right.head
      rw [Code.length_assemble, show pc + 1 + 1 + body.size = pc + 2 + body.size by omega] at h'
      exact h')
    exact runsAll_loop_step (step_test_pos hp.head ht) (hP _ _ hb.start_holds)
      (hP _ _ hb.start_holds) (exec_runs_contains hb.toExec hbc) (ihb hbc) h2
      (hP _ _ hb.end_holds) (hP _ _ hb.end_holds) (ihl hp)
  | @loopUntil_exit _ _ _ ht hx =>
    exact runsAll_one (step_test_pos hp.head ht) (hP _ _ hx) (hP _ _ hx)
  | @loopUntil_iter _ body _ y _ _ _ ht hb _ ihb ihl =>
    have hbc := hp.cons_tail.append_left
    have h2 := step_goto (x := y) (by
      simpa only [Code.length_assemble] using
        (hp.cons_tail.append_right (q₁ := Code.assemble body (pc + 1))).head)
    exact runsAll_loop_step (step_test_neg hp.head ht) (hP _ _ hb.start_holds)
      (hP _ _ hb.start_holds) (exec_runs_contains hb.toExec hbc) (ihb hbc) h2
      (hP _ _ hb.end_holds) (hP _ _ hb.end_holds) (ihl hp)

private theorem fits_withPc {w : ℕ} {x : State model (layout extra regs)} {pc : ℕ}
    (h : Fits (scalars (layout extra regs)).encode w x) :
    Fits (scalars (layout extra regs)).encode w { x with pc := pc } :=
  ⟨h.free, h.data, h.heapData⟩

private theorem fits_runs_of_safeExec {w : ℕ} {c : Code model (layout extra regs)}
    {s t t' : State model (layout extra regs)} {m time : ℕ}
    (hsafe : SafeExec (Fits (scalars (layout extra regs)).encode w) c s t m)
    (hexec : Cslib.PointerMachine.Executes c.program s t' time) (hpc : s.pc = 0) :
    (∀ z k, Runs c.program s z k → k < time → Fits (scalars (layout extra regs)).encode w z) ∧
      Fits (scalars (layout extra regs)).encode w t' := by
  have ⟨ht, htime⟩ := (hsafe.toExec.executes hpc).unique hexec
  have hra := hsafe.runsAll (p := c.program) (pc := 0) (fun _ _ h => fits_withPc h)
    ⟨[], [.halt], rfl, rfl⟩
  have hsp : { s with pc := 0 } = s := by cases s; simp_all
  rw [hsp] at hra
  exact ⟨fun z k hz hk => hra z k hz (by omega), ht ▸ fits_withPc hsafe.end_holds⟩

private theorem fits_of_op_noMaxSucc {w : ℕ}
    {o : Cslib.PointerMachine.Op model (layout extra regs)}
    (hnc : o.creates = false) (hnm : ∀ d a b, o ≠ .op maxSucc d a b)
    {x : State model (layout extra regs)}
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    Fits (scalars (layout extra regs)).encode w (o.effect x) := by
  have hlen : (o.effect x).heap.length = x.heap.length :=
    Cslib.PointerMachine.Op.length_effect hnc x
  have hdata := o.instr.effect_dataValid_of_instr (P := Cslib.WordRAM.Fits w)
    (Q := Cslib.WordRAM.Fits w) (fun _ h => h)
    (fun r hr => by cases o <;> simp_all [Cslib.PointerMachine.Op.instr,
      Cslib.PointerMachine.Op.creates])
    (fun op d a b hop _ _ => by
      cases o with
      | op op' d' a' b' =>
        simp only [Cslib.PointerMachine.Op.instr, Instr.op.injEq] at hop
        rcases hop with ⟨rfl, rfl, rfl, rfl⟩
        cases op' with
        | zero => exact Cslib.WordRAM.fits_zero w
        | maxSucc => exact (hnm d' a' b' rfl).elim
      | _ => simp [Cslib.PointerMachine.Op.instr] at hop)
    ⟨hfit.data, hfit.heapData⟩
  have heff : o.instr.effect x = o.effect x := by cases o <;> rfl
  rw [heff] at hdata
  exact ⟨by simpa only [hlen] using hfit.free, hdata.1, hdata.2⟩

private theorem SafeExec.of_noMaxSucc {w : ℕ} {c : Code model (layout extra regs)}
    {x y : State model (layout extra regs)} {m : ℕ}
    (hc : ∀ o ∈ Program.Code.ops c, o.creates = false ∧ ∀ d a b, o ≠ .op maxSucc d a b)
    (he : Cslib.PointerMachine.Exec c x y m)
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    SafeExec (Fits (scalars (layout extra regs)).encode w) c x y m :=
  match he with
  | Program.Exec.skip => .skip hfit
  | Program.Exec.op ho =>
    let hs := hc _ (List.mem_singleton_self _)
    .op (Option.some.inj ho) hfit (Option.some.inj ho ▸ fits_of_op_noMaxSucc hs.1 hs.2 hfit)
  | Program.Exec.seq h₁ h₂ =>
    let s₁ := SafeExec.of_noMaxSucc (fun o ho => hc o (List.mem_append_left _ ho)) h₁ hfit
    .seq s₁ (SafeExec.of_noMaxSucc (fun o ho => hc o (List.mem_append_right _ ho)) h₂ s₁.end_holds)
  | Program.Exec.branch_pos ht h =>
    .branch_pos ht (SafeExec.of_noMaxSucc (fun o ho => hc o (List.mem_append_left _ ho)) h hfit)
  | Program.Exec.branch_neg ht h =>
    .branch_neg ht (SafeExec.of_noMaxSucc (fun o ho => hc o (List.mem_append_right _ ho)) h hfit)
  | Program.Exec.loop_exit ht => .loop_exit ht hfit
  | @Program.Exec.loop_iter _ _ body _ _ _ _ _ ht hb hl =>
    let sb := SafeExec.of_noMaxSucc (c := body) hc hb hfit
    .loop_iter ht sb (SafeExec.of_noMaxSucc hc hl sb.end_holds)
  | Program.Exec.loopUntil_exit ht => .loopUntil_exit ht hfit
  | @Program.Exec.loopUntil_iter _ _ body _ _ _ _ _ ht hb hl =>
    let sb := SafeExec.of_noMaxSucc (c := body) hc hb hfit
    .loopUntil_iter ht sb (SafeExec.of_noMaxSucc hc hl sb.end_holds)

private theorem findCode_noMaxSucc (src dst : Fin (layout extra regs).ptrRegs) :
    ∀ o ∈ Program.Code.ops (findCode (extra := extra) (regs := regs) src dst),
      o.creates = false ∧ ∀ d a b, o ≠ .op maxSucc d a b := by
  intro o ho
  simp only [findCode, findRootLoop, compressLoop, Program.Code.ops, List.mem_append,
    List.mem_singleton] at ho
  rcases ho with rfl | rfl | (rfl | rfl) | rfl | rfl | (rfl | rfl | rfl) <;>
    simp [Cslib.PointerMachine.Op.creates]

private theorem fits_val_of_lt_len {w len v : ℕ}
    (hfree : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) len)) (hv : v < len) :
    Cslib.WordRAM.Fits w v := by
  have hstr : 1 ≤ stride (layout extra regs) := le_max_left _ _
  exact hfree.of_le (by unfold nodeAddr; stride_omega)

private theorem fits_one_of_free {w len : ℕ}
    (hfree : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) len)) :
    Cslib.WordRAM.Fits w 1 :=
  hfree.of_le (by unfold nodeAddr; omega)

private theorem fits_setData_val {w : ℕ} {x : State model (layout extra regs)}
    {r : Fin (layout extra regs).dataRegs} {v : ℕ}
    (hfit : Fits (scalars (layout extra regs)).encode w x) (hv : Cslib.WordRAM.Fits w v) :
    Fits (scalars (layout extra regs)).encode w (x.setData r v) where
  free := hfit.free
  data s := by
    simp only [State.data_setData, Function.update_apply]
    split_ifs
    · exact hv
    · exact hfit.data s
  heapData := hfit.heapData

private theorem SafeExec.op_noMaxSucc {w : ℕ}
    {o : Cslib.PointerMachine.Op model (layout extra regs)}
    (hnc : o.creates = false) (hnm : ∀ d a b, o ≠ .op maxSucc d a b)
    {x : State model (layout extra regs)}
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    SafeExec (Fits (scalars (layout extra regs)).encode w) (.op o) x (o.effect x) 1 :=
  .op rfl hfit (fits_of_op_noMaxSucc hnc hnm hfit)

private theorem SafeExec.op_maxSucc_zero {w : ℕ} {r : Fin (layout extra regs).dataRegs}
    {x : State model (layout extra regs)} (hr : x.data r = 0)
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    SafeExec (Fits (scalars (layout extra regs)).encode w)
      (.op (.op maxSucc r r r)) x (x.setData r 1) 1 := by
  have heff : (Cslib.PointerMachine.Op.op maxSucc r r r).effect x = x.setData r 1 := by
    simp [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect, model, hr]
  exact .op heff hfit (fits_setData_val hfit (fits_one_of_free hfit.free))

private theorem SafeExec.op_maxSucc_lt_len {w : ℕ} {r : Fin (layout extra regs).dataRegs}
    {x : State model (layout extra regs)} (hlt : x.data r + 1 < x.heap.length)
    (hfit : Fits (scalars (layout extra regs)).encode w x) :
    SafeExec (Fits (scalars (layout extra regs)).encode w)
      (.op (.op maxSucc r r r)) x (x.setData r (x.data r + 1)) 1 := by
  have heff : (Cslib.PointerMachine.Op.op maxSucc r r r).effect x =
      x.setData r (x.data r + 1) := by
    simp [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect, model]
  exact .op heff hfit (fits_setData_val hfit (fits_val_of_lt_len hfit.free hlt))

private theorem safeExec_makeSetCode {w : ℕ} {s : State model (layout extra regs)}
    (hfit : Fits (scalars (layout extra regs)).encode w s)
    (hnext : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) (s.heap.length + 1))) :
    ∃ t, SafeExec (Fits (scalars (layout extra regs)).encode w) makeSetCode s t 4 := by
  let s1 := (Cslib.PointerMachine.Op.create argX).effect s
  have hf1 : Fits (scalars (layout extra regs)).encode w s1 := by
    refine ⟨by simpa [s1, Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr,
      Instr.effect] using hnext, hfit.data, fun rec hrec f => ?_⟩
    simp only [s1, Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect,
      List.mem_append, List.mem_singleton] at hrec
    rcases hrec with hrec | rfl
    · exact hfit.heapData rec hrec f
    · exact Cslib.WordRAM.fits_zero w
  have h1 : SafeExec (Fits (scalars (layout extra regs)).encode w) (.op (.create argX)) s s1 1 :=
    .op rfl hfit hf1
  have h2 := SafeExec.op_noMaxSucc (o := .storePtr Field.parent argX argX) rfl (by simp) hf1
  have h3 := SafeExec.op_noMaxSucc (o := .op zero rk1 rk1 rk1) rfl (by simp) h2.end_holds
  have h4 := SafeExec.op_noMaxSucc (o := .storeData Field.rank argX rk1) rfl (by simp) h3.end_holds
  exact ⟨_, .seq h1 (.seq h2 (.seq h3 h4))⟩

private theorem storePtr_data (f : Fin (layout extra regs).ptrFields)
    (base r : Fin (layout extra regs).ptrRegs) (s : State model (layout extra regs)) :
    ((Cslib.PointerMachine.Op.storePtr f base r).effect s).data = s.data := by
  simp only [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect,
    State.modify]
  split <;> rfl

private theorem storeData_data (f : Fin (layout extra regs).dataFields)
    (base : Fin (layout extra regs).ptrRegs) (r : Fin (layout extra regs).dataRegs)
    (s : State model (layout extra regs)) :
    ((Cslib.PointerMachine.Op.storeData f base r).effect s).data = s.data := by
  simp only [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect,
    State.modify]
  split <;> rfl

private theorem loadData_effect_eq {s : State model (layout extra regs)}
    {dst : Fin (layout extra regs).dataRegs} {f : Fin (layout extra regs).dataFields}
    {base : Fin (layout extra regs).ptrRegs} {a : ℕ} {rec : Record model (layout extra regs)}
    (hptr : s.ptr base = some a) (hrec : s.heap[a]? = some rec) :
    (Cslib.PointerMachine.Op.loadData dst f base).effect s = s.setData dst (rec.data f) := by
  simp [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect,
    State.deref_of_ptr hptr, hrec]

private theorem safeExec_linkCode_ge {w n : ℕ} {s2 : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf : Batteries.UnionFind}
    (rep : RepresentsForest s2.heap addr uf) (hvalid : UnionFind.ValidRank uf)
    {rx ry : Fin n} (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val)
    (hne : rx.val ≠ ry.val) (hge : ¬uf.rank ry.val < uf.rank rx.val)
    (htag0 : s2.data tagAns = 0) (hrk1 : s2.data rk1 = uf.rank rx.val)
    (hrk2 : s2.data rk2 = uf.rank ry.val)
    (hfit2 : Fits (scalars (layout extra regs)).encode w s2) :
    ∃ t m, SafeExec (Fits (scalars (layout extra regs)).encode w)
      (pm[ root1[parent] ← root2;
           if ¬lt rk1 rk2 then [ rk2 := maxSucc rk2 rk2; root2[rank] := rk2 ] ] :
        Code model (layout extra regs)) s2 t m ∧ t.data tagAns = 0 := by
  have h02 : tagAns (extra := extra) (regs := regs) ≠ rk2 := Fin.ne_of_val_ne (by simp)
  have hst := SafeExec.op_noMaxSucc (o := .storePtr Field.parent root1 root2) rfl (by simp) hfit2
  have hst_data := storePtr_data Field.parent root1 root2 s2
  have hst_len :
      ((Cslib.PointerMachine.Op.storePtr Field.parent root1 root2).effect s2).heap.length =
      s2.heap.length := Cslib.PointerMachine.Op.length_effect rfl s2
  by_cases hlt2 : uf.rank rx.val < uf.rank ry.val
  · have ht2 : (Test.data lt rk1 rk2 : Test model (layout extra regs)).Holds
        ((Cslib.PointerMachine.Op.storePtr Field.parent root1 root2).effect s2) := by
      rw [Test.Holds, hst_data, hrk1, hrk2]; simpa [model] using hlt2
    exact ⟨_, _, .seq hst (.branch_pos ht2 (.skip hst.end_holds)), by rw [hst_data, htag0]⟩
  · have ht2 : ¬(Test.data lt rk1 rk2 : Test model (layout extra regs)).Holds
        ((Cslib.PointerMachine.Op.storePtr Field.parent root1 root2).effect s2) := by
      rw [Test.Holds, hst_data, hrk1, hrk2]; simpa [model] using hlt2
    have hlt_sz : uf.rank ry.val + 1 < s2.heap.length :=
      lt_of_lt_of_le
        (hvalid.rank_succ_lt_of_ne_roots (rep.size_eq.symm ▸ rx.isLt) (rep.size_eq.symm ▸ ry.isLt)
          hrx hry hne (by omega))
        (rep.size_eq.symm ▸ rep.size_le_length)
    have hinc := SafeExec.op_maxSucc_lt_len (r := rk2)
      (by rw [hst_data, hrk2, hst_len]; exact hlt_sz) hst.end_holds
    have hst2 := SafeExec.op_noMaxSucc (o := .storeData Field.rank root2 rk2) rfl (by simp)
      hinc.end_holds
    exact ⟨_, _, .seq hst (.branch_neg ht2 (.seq hinc hst2)), by
      rw [storeData_data, State.data_setData, Function.update_of_ne h02, hst_data, htag0]⟩

private theorem safeExec_linkCode_ne {w n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf : Batteries.UnionFind}
    (rep : RepresentsForest s.heap addr uf) (hvalid : UnionFind.ValidRank uf)
    {rx ry : Fin n} (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val)
    (hne : rx.val ≠ ry.val)
    (hr1 : s.ptr root1 = some (addr rx)) (hr2 : s.ptr root2 = some (addr ry))
    (hfit : Fits (scalars (layout extra regs)).encode w s) :
    ∃ t m, SafeExec (Fits (scalars (layout extra regs)).encode w)
      (pm[ rk1 := root1[rank]; rk2 := root2[rank];
           if lt rk2 rk1 then [ root2[parent] ← root1 ]
           else [ root1[parent] ← root2;
                  if ¬lt rk1 rk2 then [ rk2 := maxSucc rk2 rk2; root2[rank] := rk2 ] ];
           tagAns := maxSucc tagAns tagAns ] :
        Code model (layout extra regs)) (s.setData tagAns 0) t m := by
  have hs0 : Fits (scalars (layout extra regs)).encode w (s.setData tagAns 0) :=
    fits_setData_val hfit (Cslib.WordRAM.fits_zero w)
  have hld1 := SafeExec.op_noMaxSucc (o := .loadData rk1 Field.rank root1) rfl (by simp) hs0
  have hld2 := SafeExec.op_noMaxSucc (o := .loadData rk2 Field.rank root2) rfl (by simp)
    hld1.end_holds
  let s2 := (Cslib.PointerMachine.Op.loadData rk2 Field.rank root2).effect
    ((Cslib.PointerMachine.Op.loadData rk1 Field.rank root1).effect (s.setData tagAns 0))
  obtain ⟨rec1, hrec1, _, hrec1_rk⟩ := rep.node rx
  obtain ⟨rec2, hrec2, _, hrec2_rk⟩ := rep.node ry
  have hs2_eq : s2 = ((s.setData tagAns 0).setData rk1 (uf.rank rx.val)).setData rk2
      (uf.rank ry.val) := by
    dsimp only [s2]
    rw [loadData_effect_eq (s := s.setData tagAns 0) (by simpa using hr1) hrec1,
      loadData_effect_eq (s := (s.setData tagAns 0).setData rk1 (rec1.data Field.rank))
        (by simpa using hr2) hrec2, hrec1_rk, hrec2_rk]
  have hs2_tag : s2.data tagAns = 0 := by rw [hs2_eq]; simp [State.data_setData]
  have hs2_rk1 : s2.data rk1 = uf.rank rx.val := by rw [hs2_eq]; simp [State.data_setData]
  have hs2_rk2 : s2.data rk2 = uf.rank ry.val := by rw [hs2_eq]; simp
  by_cases hlt1 : uf.rank ry.val < uf.rank rx.val
  · have ht1 : (Test.data lt rk2 rk1 : Test model (layout extra regs)).Holds s2 := by
      rw [Test.Holds, hs2_rk1, hs2_rk2]; simpa [model] using hlt1
    have hst := SafeExec.op_noMaxSucc (o := .storePtr Field.parent root2 root1) rfl (by simp)
      hld2.end_holds
    have htag := SafeExec.op_maxSucc_zero (r := tagAns)
      (by rw [storePtr_data, hs2_tag]) hst.end_holds
    exact ⟨_, _, .seq hld1 (.seq hld2 (.seq (.branch_pos ht1 hst) htag))⟩
  · have ht1 : ¬(Test.data lt rk2 rk1 : Test model (layout extra regs)).Holds s2 := by
      rw [Test.Holds, hs2_rk1, hs2_rk2]; simpa [model] using hlt1
    have hrep2 : RepresentsForest s2.heap addr uf := by rw [hs2_eq]; exact rep
    obtain ⟨t, m, hge, ht_tag⟩ := safeExec_linkCode_ge hrep2 hvalid hrx hry hne hlt1
      hs2_tag hs2_rk1 hs2_rk2 hld2.end_holds
    have htag := SafeExec.op_maxSucc_zero (r := tagAns) ht_tag hge.end_holds
    exact ⟨_, _, .seq hld1 (.seq hld2 (.seq (.branch_neg ht1 hge) htag))⟩

private theorem safeExec_linkCode {w n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf : Batteries.UnionFind}
    (rep : RepresentsForest s.heap addr uf) (hvalid : UnionFind.ValidRank uf)
    {rx ry : Fin n} (hrx : uf.parent rx.val = rx.val) (hry : uf.parent ry.val = ry.val)
    (hr1 : s.ptr root1 = some (addr rx)) (hr2 : s.ptr root2 = some (addr ry))
    (hfit : Fits (scalars (layout extra regs)).encode w s) :
    ∃ t m, SafeExec (Fits (scalars (layout extra regs)).encode w) linkCode s t m := by
  have hz := SafeExec.op_noMaxSucc (o := .op zero tagAns tagAns tagAns) rfl (by simp) hfit
  by_cases heq : rx.val = ry.val
  · have ht : (Test.ptrEq root1 root2 : Test model (layout extra regs)).Holds
        (s.setData tagAns 0) := by simp [Test.Holds, hr1, hr2, Fin.ext heq]
    exact ⟨_, _, .seq hz (.branch_pos ht (.skip hz.end_holds))⟩
  · have ht : ¬(Test.ptrEq root1 root2 : Test model (layout extra regs)).Holds
        (s.setData tagAns 0) := by
      simp only [Test.Holds, State.ptr_setData, hr1, hr2, Option.some.injEq]
      exact fun h => heq (congrArg Fin.val (rep.injective h))
    obtain ⟨t, m, hne⟩ := safeExec_linkCode_ne rep hvalid hrx hry heq hr1 hr2 hfit
    exact ⟨t, _, .seq hz (.branch_neg ht hne)⟩

private theorem safeExec_findPair {w n : ℕ} {s1 : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf : Batteries.UnionFind}
    (rep : RepresentsForest s1.heap addr uf)
    (x y : Fin n) (hx : s1.ptr argX = some (addr x)) (hy : s1.ptr argY = some (addr y))
    (hfit : Fits (scalars (layout extra regs)).encode w s1) :
    let x' : Fin uf.size := ⟨x.val, rep.size_eq.symm ▸ x.isLt⟩
    let c₁ := UnionFind.compressWithSteps uf x'
    let y' : Fin c₁.forest.size :=
      ⟨y.val, ((UnionFind.compressWithSteps_size uf x').trans rep.size_eq).symm ▸ y.isLt⟩
    let rxFin : Fin n := ⟨uf.rootD x.val, by
      have : uf.rootD x.val < uf.size := Batteries.UnionFind.rootD_lt.mpr x'.isLt
      have := rep.size_eq; omega⟩
    let ryFin : Fin n := ⟨c₁.forest.rootD y.val, by
      have : c₁.forest.rootD y.val < c₁.forest.size := Batteries.UnionFind.rootD_lt.mpr y'.isLt
      have : c₁.forest.size = n := (UnionFind.compressWithSteps_size uf x').trans rep.size_eq
      omega⟩
    ∃ sf1 sf2 m1 m2,
      SafeExec (Fits (scalars (layout extra regs)).encode w) (findCode argX root1) s1 sf1 m1 ∧
      SafeExec (Fits (scalars (layout extra regs)).encode w) (findCode argY root2) sf1 sf2 m2 ∧
      RepresentsForest sf2.heap addr (UnionFind.compressWithSteps c₁.forest y').forest ∧
      sf2.ptr root1 = some (addr rxFin) ∧ sf2.ptr root2 = some (addr ryFin) := by
  intro x' c₁ y' rxFin ryFin
  obtain ⟨sf1, ⟨mf1, _, hef1⟩, hrepf1, hr1, _, _, _, hkeep1, _⟩ :=
    findCode_exec s1 addr uf rep x argX root1
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) hx
  have hsf1 := SafeExec.of_noMaxSucc (findCode_noMaxSucc argX root1) hef1 hfit
  have hy1 : sf1.ptr argY = some (addr y) :=
    (hkeep1 argY (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp))).trans hy
  obtain ⟨sf2, ⟨mf2, _, hef2⟩, hrepf2, hr2, _, _, _, hkeep2, _⟩ :=
    findCode_exec sf1 addr c₁.forest hrepf1 y argY root2
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) hy1
  have hsf2 := SafeExec.of_noMaxSucc (findCode_noMaxSucc argY root2) hef2 hsf1.end_holds
  have hr1' : sf2.ptr root1 = some (addr rxFin) :=
    (hkeep2 root1 (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp))).trans hr1
  exact ⟨sf1, sf2, mf1, mf2, hsf1, hsf2, hrepf2, hr1', hr2⟩

private theorem safeExec_disjointSetCode {w n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {ufs : UnionFind.State n}
    (rep : RepresentsForest s.heap addr ufs.uf) (hvalid : UnionFind.ValidRank ufs.uf)
    (op : PMOp n) (hx : s.ptr argX = some (addr op.argX))
    (hy : s.ptr argY = some (addr op.argY)) (htag : s.data tagAns = op.tag)
    (hfit : Fits (scalars (layout extra regs)).encode w s) :
    ∃ t m, SafeExec (Fits (scalars (layout extra regs)).encode w) disjointSetCode s t m := by
  have h01 : tagAns (extra := extra) (regs := regs) ≠ rk1 := Fin.ne_of_val_ne (by simp)
  have hrk := SafeExec.op_noMaxSucc (o := .op zero rk1 rk1 rk1) rfl (by simp) hfit
  let s1 := s.setData rk1 0
  have hs1_rk : s1.data rk1 = 0 := by simp [s1]
  have hs1_tag : s1.data tagAns = op.tag := by
    rw [show s1.data tagAns = s.data tagAns from by
      simp only [s1, State.data_setData, Function.update_of_ne h01], htag]
  cases op with
  | same x y =>
    have ht : ¬(Test.data lt rk1 tagAns : Test model (layout extra regs)).Holds s1 := by
      rw [Test.Holds, hs1_rk, hs1_tag]; simp [PMOp.tag]
    obtain ⟨sf1, sf2, _, _, hsf1, hsf2, _, _, _⟩ :=
      safeExec_findPair (s1 := s1) rep x y (by simpa [s1, PMOp.argX] using hx)
        (by simpa [s1, PMOp.argY] using hy) hrk.end_holds
    have hzero := SafeExec.op_noMaxSucc (o := .op zero tagAns tagAns tagAns) rfl (by simp)
      hsf2.end_holds
    by_cases hpeq : sf2.ptr root1 = sf2.ptr root2
    · have hteq : (Test.ptrEq root1 root2 : Test model (layout extra regs)).Holds
          (sf2.setData tagAns 0) := by simpa [Test.Holds] using hpeq
      have hinc := SafeExec.op_maxSucc_zero (r := tagAns)
        (by simp [Cslib.PointerMachine.Op.effect, Cslib.PointerMachine.Op.instr, Instr.effect,
          model]) hzero.end_holds
      exact ⟨_, _, .seq hrk (.branch_neg ht (.seq hsf1 (.seq hsf2
        (.seq hzero (.branch_pos hteq hinc)))))⟩
    · have hteq : ¬(Test.ptrEq root1 root2 : Test model (layout extra regs)).Holds
          (sf2.setData tagAns 0) := by simpa [Test.Holds] using hpeq
      exact ⟨_, _, .seq hrk (.branch_neg ht (.seq hsf1 (.seq hsf2
        (.seq hzero (.branch_neg hteq (.skip hzero.end_holds))))))⟩
  | union x y =>
    have ht : (Test.data lt rk1 tagAns : Test model (layout extra regs)).Holds s1 := by
      rw [Test.Holds, hs1_rk, hs1_tag]; simp [PMOp.tag]
    obtain ⟨sf1, sf2, _, _, hsf1, hsf2, hrepf2, hr1, hr2⟩ :=
      safeExec_findPair (s1 := s1) rep x y (by simpa [s1, PMOp.argX] using hx)
        (by simpa [s1, PMOp.argY] using hy) hrk.end_holds
    let x' : Fin ufs.uf.size := ⟨x.val, rep.size_eq.symm ▸ x.isLt⟩
    let c₁ := UnionFind.compressWithSteps ufs.uf x'
    let y' : Fin c₁.forest.size :=
      ⟨y.val, ((UnionFind.compressWithSteps_size ufs.uf x').trans rep.size_eq).symm ▸ y.isLt⟩
    have hvalid2 := (hvalid.compressWithSteps x').compressWithSteps y'
    have hrx : (UnionFind.compressWithSteps c₁.forest y').forest.parent (ufs.uf.rootD x.val) =
        ufs.uf.rootD x.val := by
      rw [← Batteries.UnionFind.rootD_eq_self, UnionFind.rootD_compressWithSteps,
        UnionFind.rootD_compressWithSteps]; exact Batteries.UnionFind.rootD_rootD
    have hry : (UnionFind.compressWithSteps c₁.forest y').forest.parent (c₁.forest.rootD y.val) =
        c₁.forest.rootD y.val := by
      rw [← Batteries.UnionFind.rootD_eq_self, UnionFind.rootD_compressWithSteps]
      exact Batteries.UnionFind.rootD_rootD
    obtain ⟨t, m, hlink⟩ := safeExec_linkCode hrepf2 hvalid2 hrx hry hr1 hr2 hsf2.end_holds
    exact ⟨t, _, .seq hrk (.branch_pos ht (.seq hsf1 (.seq hsf2 hlink)))⟩

/-! ## Compiled single-operation and multi-operation word-RAM theorems -/

private theorem disjointSet_overhead_le :
    (scalars (layout extra regs)).overhead
      (disjointSetCode (extra := extra) (regs := regs)).program ≤ 7 :=
  Cslib.PointerMachine.WordRAM.Natural.overhead_le_of_no_create _
    (fun r h => (mem_disjointSetCode_program h).1 r rfl)

private theorem makeSet_overhead_le :
    (scalars (layout extra regs)).overhead
      (makeSetCode (extra := extra) (regs := regs)).program ≤ 4 * extra + 14 :=
  (Cslib.PointerMachine.WordRAM.Natural.overhead_le _).trans (by simp; omega)

/-- **Compiled single `makeSet` on standard word-RAM**: executes `makeSetProgram` from any valid
word-RAM representation `Repr S.encode s y` with `Fits S.encode w s` and next-free fit
`Fits w (nodeAddr L (s.heap.length + 1))`, extending `RepresentsForest` to `uf.push` in at most
`20 * extra + 70` standard word-RAM instructions (`≤ 70` when `extra = 0`). -/
theorem makeSet_wordRAM_correct {w n : ℕ}
    (s : State model (layout extra regs)) (addr : Fin n → ℕ) (uf : Batteries.UnionFind)
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (nextFit : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) (s.heap.length + 1)))
    (rep : RepresentsForest s.heap addr uf) (hpc : s.pc = 0) :
    let S := scalars (layout extra regs)
    ∃ (t : State model (layout extra regs))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (k : ℕ),
      k + 1 ≤ 20 * extra + 70 ∧
      Cslib.WordRAM.Runs w (makeSetProgram (extra := extra) (regs := regs))
        ⟨0, y⟩ ⟨S.blockSize makeSetCode.program * t.pc, z⟩ k ∧
      Cslib.WordRAM.step w (makeSetProgram (extra := extra) (regs := regs))
        ⟨S.blockSize makeSetCode.program * t.pc, z⟩ = .halt 0 ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t ∧
      RepresentsForest t.heap (Fin.snoc addr s.heap.length) uf.push ∧
      t.ptr argX = some s.heap.length ∧
      t.heap.length = s.heap.length + 1 ∧
      (∀ a < s.heap.length, t.heap[a]? = s.heap[a]?) ∧
      (∀ r ≠ DataReg.rk1, t.data r = s.data r) := by
  let S := scalars (layout extra regs)
  obtain ⟨t, exec, hrep', harg, hlen, hprior, hdata⟩ := makeSetCode_executes s addr uf rep hpc
  obtain ⟨_, hsafe⟩ := safeExec_makeSetCode fit nextFit
  obtain ⟨hfit_all, htfit⟩ := fits_runs_of_safeExec hsafe exec hpc
  obtain ⟨z, k, hk, hrun, hzr, hhalt⟩ := S.executes_compile_of_repr valid repr exec hfit_all
    (fun _ _ _ _ i hi => by
      have hclean := mem_makeSetCode_program (List.mem_of_getElem? hi)
      cases i with
      | ifTest p a b l => exact (hclean.1 p a b l rfl).elim
      | _ => trivial)
  obtain ⟨_, hr, _, _⟩ := exec
  have hmul : S.overhead makeSetCode.program * 5 ≤ (4 * extra + 14) * 5 :=
    Nat.mul_le_mul_right 5 (makeSet_overhead_le (extra := extra) (regs := regs))
  refine ⟨t, z, k, hk.trans (by omega), ?_, ?_, hzr, hr.valid valid,
    htfit, hrep', harg, hlen, hprior, hdata⟩
  · simpa only [makeSetProgram, S, hpc, Nat.mul_zero] using hrun
  · simpa only [makeSetProgram, S] using hhalt

/-- **Compiled single `{same, union}` on standard word-RAM**: executes `disjointSetProgram` from
any valid word-RAM representation `Repr S.encode s y` with `Fits S.encode w s` and
`UnionFind.ValidRank ufs.uf`, matching `UnionFind.step` identically and halting in at most
`63 * (UnionFind.step ufs op.toOp).trace + 7` standard word-RAM instructions while preserving
`Fits S.encode w` identically. -/
theorem disjointSet_wordRAM_correct {w n : ℕ}
    (s : State model (layout extra regs)) (addr : Fin n → ℕ) (ufs : UnionFind.State n)
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : RepresentsForest s.heap addr ufs.uf) (hvalid : UnionFind.ValidRank ufs.uf)
    (op : PMOp n) (hx : s.ptr argX = some (addr op.argX))
    (hy : s.ptr argY = some (addr op.argY)) (htag : s.data tagAns = op.tag) (hpc : s.pc = 0) :
    let S := scalars (layout extra regs)
    ∃ (t : State model (layout extra regs))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (k : ℕ),
      DisjointSetOpResult addr s t (UnionFind.step ufs op.toOp).state.uf (op.answer ufs) ∧
      k + 1 ≤ 63 * (UnionFind.step ufs op.toOp).trace + 7 ∧
      Cslib.WordRAM.Runs w (disjointSetProgram (extra := extra) (regs := regs))
        ⟨0, y⟩ ⟨S.blockSize disjointSetCode.program * t.pc, z⟩ k ∧
      Cslib.WordRAM.step w (disjointSetProgram (extra := extra) (regs := regs))
        ⟨S.blockSize disjointSetCode.program * t.pc, z⟩ = .halt 0 ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  let S := scalars (layout extra regs)
  obtain ⟨t, time, htime, exec, hres⟩ :=
    disjointSetCode_executes s addr ufs rep op hx hy htag hpc
  obtain ⟨_, _, hsafe⟩ := safeExec_disjointSetCode rep hvalid op hx hy htag fit
  obtain ⟨hfit_all, htfit⟩ := fits_runs_of_safeExec hsafe exec hpc
  obtain ⟨z, k, hk, hrun, hzr, hhalt⟩ := S.executes_compile_of_repr valid repr exec hfit_all
    (fun _ _ _ _ i hi => by
      have hclean := mem_disjointSetCode_program (List.mem_of_getElem? hi)
      cases i with
      | ifTest p a b l =>
        obtain rfl := hclean.2 p a b l rfl
        trivial
      | _ => trivial)
  have hov := disjointSet_overhead_le (extra := extra) (regs := regs)
  obtain ⟨_, hr, _, _⟩ := exec
  refine ⟨t, z, k, hres, ?_, ?_, ?_, hzr, hr.valid valid, htfit⟩
  · stride_omega [show 7 * time ≤ 63 * (UnionFind.step ufs op.toOp).trace + 7 by omega]
  · simpa only [disjointSetProgram, S, hpc, Nat.mul_zero] using hrun
  · simpa only [disjointSetProgram, S] using hhalt

private theorem valid_setInput {s : State model (layout extra regs)} (valid : s.Valid)
    {a b t : ℕ} (ha : a < s.heap.length) (hb : b < s.heap.length) :
    ({ ((s.setPtr argX (some a)).setPtr argY (some b)).setData tagAns t with pc := 0 } :
      State model (layout extra regs)).Valid := by
  refine ⟨fun r c hc => ?_, valid.2⟩
  simp only [State.ptr_setData, State.ptr_setPtr, Function.update_apply] at hc
  split_ifs at hc
  · cases Option.some.inj hc; exact hb
  · cases Option.some.inj hc; exact ha
  · exact valid.1 r c hc

private theorem validRank_step {n : ℕ} {ufs : UnionFind.State n} (h : UnionFind.ValidRank ufs.uf)
    (op : PMOp n) : UnionFind.ValidRank (UnionFind.step ufs op.toOp).state.uf := by
  cases op with
  | same x y => exact (h.compressWithSteps _).compressWithSteps _
  | union x y =>
    dsimp only [PMOp.toOp, UnionFind.step]
    refine ((h.compressWithSteps _).compressWithSteps _).link ?_ _
    rw [← Batteries.UnionFind.rootD_eq_self, UnionFind.rootD_compressWithSteps,
      UnionFind.rootD_compressWithSteps, UnionFind.compressWithSteps_root ufs.uf _]
    exact Batteries.UnionFind.rootD_rootD

/-- **Multi-operation persistent-memory compiled standard word-RAM correctness**: executing
`disjointSetProgram` sequentially over `ops : List (PMOp n)` on the same persistent word-RAM
memory matches `UnionFind.run ufs (PMOp.toClient ops)` identically and runs in at most
`63 * total id (UnionFind.run ufs (PMOp.toClient ops)).traces + 7 * ops.length` standard word-RAM
instructions, preserving `Fits` throughout with zero dependence of `w` on `ops.length`. -/
theorem disjointSetSeq_wordRAM_correct {w n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ) (ufs : UnionFind.State n)
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : RepresentsForest s.heap addr ufs.uf) (hvalid : UnionFind.ValidRank ufs.uf) :
    let S := scalars (layout extra regs)
    ∃ (t : State model (layout extra regs))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs)))
      (answers : List Bool) (totalSteps : ℕ),
      WordRAMOpSeq w addr (disjointSetProgram (extra := extra) (regs := regs))
        ops y z answers totalSteps ∧
      totalSteps ≤ 63 * total id (UnionFind.run ufs (PMOp.toClient ops)).traces + 7 * ops.length ∧
      DisjointSetSeqResult addr ufs ops s t answers ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  induction ops generalizing s ufs y with
  | nil =>
    exact ⟨s, y, [], 0, .nil y, by simp [PMOp.toClient, UnionFind.run],
      ⟨rep, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, repr, valid, fit⟩
  | cons op ops ih =>
    let sIn : State model (layout extra regs) :=
      { ((s.setPtr argX (some (addr op.argX))).setPtr argY
          (some (addr op.argY))).setData tagAns op.tag with pc := 0 }
    let yIn :=
      (((y.set (ptrReg (layout extra regs) argX)
          (ptrWord (layout extra regs) (some (addr op.argX)))).set
        (ptrReg (layout extra regs) argY)
          (ptrWord (layout extra regs) (some (addr op.argY)))).set
        (dataReg (layout extra regs) tagAns) op.tag)
    have htag_fit : Cslib.WordRAM.Fits w op.tag := by
      cases op with
      | same _ _ => exact Cslib.WordRAM.fits_zero w
      | union _ _ => exact fits_one_of_free fit.free
    have hfitIn : Fits (scalars (layout extra regs)).encode w sIn :=
      fits_withPc (fits_setData_val ⟨fit.free, fit.data, fit.heapData⟩ htag_fit)
    have hreprIn : Repr (scalars (layout extra regs)).encode sIn yIn :=
      (((repr.setPtr argX (some (addr op.argX))).setPtr argY (some (addr op.argY))).setData
        tagAns op.tag).with_pc 0
    obtain ⟨s₁, z₁, k₁, hres₁, hk₁, hrun₁, hhalt₁, hzr₁, hval₁, hfit₁⟩ :=
      disjointSet_wordRAM_correct sIn addr ufs yIn
        (valid_setInput valid (rep.addr_lt op.argX) (rep.addr_lt op.argY))
        hreprIn hfitIn rep hvalid op
        (by simp [sIn, State.ptr_setData, State.ptr_setPtr])
        (by simp [sIn, State.ptr_setData, State.ptr_setPtr])
        (by simp [sIn, State.data_setData]) rfl
    obtain ⟨t, z, answers, k₂, htail, hk₂, hres₂, hzr₂, hval₂, hfit₂⟩ :=
      ih s₁ (UnionFind.step ufs op.toOp).state z₁ hval₁ hzr₁ hfit₁ hres₁.rep
        (validRank_step hvalid op)
    have hcons := run_toClient_cons op ops ufs
    refine ⟨t, z, op.answer ufs :: answers, (k₁ + 1) + k₂,
      .cons hrun₁ hhalt₁ (by rw [hzr₁.data tagAns, hres₁.answer]; rfl) htail, ?_, ?_,
      hzr₂, hval₂, hfit₂⟩
    · rw [hcons.2.2, total_cons, id_eq, List.length_cons]; omega
    · refine ⟨hcons.2.1.symm ▸ hres₂.rep,
        hcons.1.symm ▸ congrArg (op.answer ufs :: ·) hres₂.answers_eq,
        hres₂.size.trans hres₁.size, fun j => ?_,
        fun a j => (hres₂.payload a j).trans (hres₁.payload a j),
        fun a ha => (hres₂.external a ha).trans (hres₁.external a ha)⟩
      exact (hres₂.clientData j).trans ((hres₁.clientData j).trans
        (by simp [sIn, State.data_setData]))

/-- **Compiled standard word-RAM two-parameter Tarjan bound** (unregistered step toward `#10382`
and `#5441`; see module docstring for scope and `Nat.inverseAckermannTwo` conventions): executing
`disjointSetProgram` sequentially on persistent word-RAM memory from a represented singleton
forest `(UnionFind.init n).uf` matches `(DisjointSet.spec n).runClient` identically and halts in
at most `ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133)` standard word-RAM
instructions under purely static word-fit assumptions (independent of `ops.length`). -/
theorem disjointSetSeq_wordRAM_tarjan_two_param {w n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ)
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : RepresentsForest s.heap addr (UnionFind.init n).uf) :
    let S := scalars (layout extra regs)
    let (specAnswers, finalPartition, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ (t : State model (layout extra regs))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs)))
      (answers : List Bool) (totalSteps : ℕ),
      WordRAMOpSeq w addr (disjointSetProgram (extra := extra) (regs := regs))
        ops y z answers totalSteps ∧
      answers = specAnswers ∧
      UnionFind.Rep finalPartition (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state ∧
      totalSteps ≤ ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133) ∧
      DisjointSetSeqResult addr (UnionFind.init n) ops s t answers ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  dsimp only
  obtain ⟨t, z, answers, totalSteps, hseq, hsteps, hres, hzr, hval, hfit⟩ :=
    disjointSetSeq_wordRAM_correct ops s addr (UnionFind.init n) y valid repr fit rep
      (UnionFind.ValidRank.ofSize n)
  have htarjan := UnionFind.tarjan_run_two_param (PMOp.toClient ops)
  dsimp only at htarjan
  have hlen : ((DisjointSet.spec n).runClient (Partition.discrete n)
      (PMOp.toClient ops)).2.2.length = ops.length := by
    change ((DisjointSet.spec n).clientHistory (Partition.discrete n)
      (PMOp.toClient ops)).length = _
    rw [clientHistory_toClient, List.length_map]
  rw [hlen] at htarjan
  refine ⟨t, z, answers, totalSteps, hseq, hres.answers_eq.trans htarjan.1, htarjan.2.1, ?_,
    hres, hzr, hval, hfit⟩
  have hmul : 63 * total id (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).traces ≤
      63 * (ops.length * (5 * Nat.inverseAckermannTwo ops.length n + 2)) :=
    Nat.mul_le_mul_left 63 htarjan.2.2
  have hring :
      63 * (ops.length * (5 * Nat.inverseAckermannTwo ops.length n + 2)) + 7 * ops.length =
      ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133) := by ring
  omega

/-- **Linear-time dense compiled standard word-RAM corollary**: whenever
`n * Nat.log 2 n ≤ ops.length`, executing `disjointSetProgram` over `ops` from a represented
singleton forest runs in at most `448 * ops.length` standard word-RAM instructions under static
word-fit assumptions. -/
theorem disjointSetSeq_wordRAM_linear_of_dense {w n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ)
    (y : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s.Valid) (repr : Repr (scalars (layout extra regs)).encode s y)
    (fit : Fits (scalars (layout extra regs)).encode w s)
    (rep : RepresentsForest s.heap addr (UnionFind.init n).uf)
    (hdense : n * Nat.log 2 n ≤ ops.length) :
    let S := scalars (layout extra regs)
    let (specAnswers, _, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ (t : State model (layout extra regs))
      (z : Cslib.WordRAM.Data (regCount (layout extra regs)))
      (answers : List Bool) (totalSteps : ℕ),
      WordRAMOpSeq w addr (disjointSetProgram (extra := extra) (regs := regs))
        ops y z answers totalSteps ∧
      answers = specAnswers ∧
      totalSteps ≤ 448 * ops.length ∧
      DisjointSetSeqResult addr (UnionFind.init n) ops s t answers ∧
      Repr S.encode t z ∧ t.Valid ∧ Fits S.encode w t := by
  dsimp only
  obtain ⟨t, z, answers, totalSteps, hseq, hans, _, hsteps, hres, hzr, hval, hfit⟩ :=
    disjointSetSeq_wordRAM_tarjan_two_param ops s addr y valid repr fit rep
  rw [Nat.inverseAckermannTwo_eq_one_of_mul_log_le hdense] at hsteps
  exact ⟨t, z, answers, totalSteps, hseq, hans, by omega, hres, hzr, hval, hfit⟩

private theorem makeSetSeq_wordRAM_aux {w : ℕ} (k : ℕ) :
    ∀ {m : ℕ} (s : State model (layout extra regs)) (base : ℕ)
      (y : Cslib.WordRAM.Data (regCount (layout extra regs))),
      s.Valid → Repr (scalars (layout extra regs)).encode s y →
      Fits (scalars (layout extra regs)).encode w s →
      Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) (base + (m + k))) →
      s.heap.length = base + m →
      RepresentsForest s.heap (fun i : Fin m => base + i.val) (UnionFind.ofSize m) →
      ∃ (t : State model (layout extra regs))
        (z : Cslib.WordRAM.Data (regCount (layout extra regs))) (steps : ℕ),
        WordRAMMakeSetSeq w (makeSetProgram (extra := extra) (regs := regs)) k y z steps ∧
        steps ≤ (20 * extra + 70) * k ∧
        Repr (scalars (layout extra regs)).encode t z ∧ t.Valid ∧
        Fits (scalars (layout extra regs)).encode w t ∧
        RepresentsForest t.heap (fun i : Fin (m + k) => base + i.val) (UnionFind.ofSize (m + k)) ∧
        t.heap.length = base + (m + k) ∧
        (∀ a < base, t.heap[a]? = s.heap[a]?) ∧
        (∀ j : Fin regs, t.data (DataReg.clientData j) = s.data (DataReg.clientData j)) := by
  induction k with
  | zero =>
    intro m s base y hv hr hf _ hlen hrep
    exact ⟨s, y, 0, .zero y, by simp, hr, hv, hf, hrep, hlen, fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro m s base y hv hr hf hfinal hlen hrep
    have hnext : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) (s.heap.length + 1)) :=
      hfinal.of_le (by unfold nodeAddr; stride_omega)
    obtain ⟨s₁, z₁, k₁, hk₁, hrun₁, hhalt₁, hzr₁, hval₁, hfit₁, hrep₁, _, hlen₁, hprior₁, hdata₁⟩ :=
      makeSet_wordRAM_correct { s with pc := 0 } (fun i : Fin m => base + i.val)
        (UnionFind.ofSize m) y hv (hr.with_pc 0) (fits_withPc hf) hnext hrep rfl
    dsimp only at hrep₁ hlen₁ hprior₁ hdata₁
    have hrep₁' := RepresentsForest.snoc_ofSize_add (hlen ▸ hrep₁)
    obtain ⟨t, z, k₂, htail, hk₂, hzr₂, hval₂, hfit₂, hrep₂, hlen₂, hprior₂, hdata₂⟩ :=
      ih s₁ base z₁ hval₁ hzr₁ hfit₁ (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hfinal)
        (by omega) hrep₁'
    refine ⟨t, z, (k₁ + 1) + k₂, .succ hrun₁ hhalt₁ htail, ?_, hzr₂, hval₂, hfit₂,
      RepresentsForest.cast_ofSize_add (by omega) hrep₂, by omega,
      fun a ha => (hprior₂ a ha).trans (hprior₁ a (by omega)),
      fun j => (hdata₂ j).trans (hdata₁ _ (Fin.ne_of_val_ne (by simp)))⟩
    rw [Nat.mul_succ]; omega

/-- **End-to-end dynamic compiled standard word-RAM union-find theorem** (unregistered step toward
`#10382` and `#5441`): starting from any valid represented word-RAM state `s₀` with `Fits S.encode
w s₀` and static final-heap fit `Fits w (nodeAddr L (s₀.heap.length + n))` (completely independent
of `ops.length`), dynamically allocating `n` singletons via `makeSetProgram` takes at most
`(20 * extra + 70) * n` instructions and serving `ops : List (PMOp n)` on the same persistent
word-RAM memory via `disjointSetProgram` takes at most
`ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133)` standard word-RAM instructions,
matching `(DisjointSet.spec n).runClient` identically while preserving `Repr`, `Valid`, `Fits`,
all pre-existing heap records, and all client scalar registers on the final state `(s₂, y₂)`. -/
theorem makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param {w n : ℕ} (ops : List (PMOp n))
    (s₀ : State model (layout extra regs))
    (y₀ : Cslib.WordRAM.Data (regCount (layout extra regs)))
    (valid : s₀.Valid) (repr : Repr (scalars (layout extra regs)).encode s₀ y₀)
    (fit : Fits (scalars (layout extra regs)).encode w s₀)
    (finalFit : Cslib.WordRAM.Fits w (nodeAddr (layout extra regs) (s₀.heap.length + n))) :
    let S := scalars (layout extra regs)
    let addr : Fin n → ℕ := fun i => s₀.heap.length + i.val
    let (specAnswers, finalPartition, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ (s₂ : State model (layout extra regs))
      (y₁ y₂ : Cslib.WordRAM.Data (regCount (layout extra regs)))
      (answers : List Bool) (mkSteps opSteps : ℕ),
      WordRAMMakeSetSeq w (makeSetProgram (extra := extra) (regs := regs)) n y₀ y₁ mkSteps ∧
      WordRAMOpSeq w addr (disjointSetProgram (extra := extra) (regs := regs))
        ops y₁ y₂ answers opSteps ∧
      answers = specAnswers ∧
      UnionFind.Rep finalPartition (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state ∧
      mkSteps ≤ (20 * extra + 70) * n ∧
      opSteps ≤ ops.length * (315 * Nat.inverseAckermannTwo ops.length n + 133) ∧
      RepresentsForest s₂.heap addr
        (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state.uf ∧
      s₂.heap.length = s₀.heap.length + n ∧
      (∀ a < s₀.heap.length, s₂.heap[a]? = s₀.heap[a]?) ∧
      (∀ j : Fin regs, s₂.data (DataReg.clientData j) = s₀.data (DataReg.clientData j)) ∧
      Repr S.encode s₂ y₂ ∧ s₂.Valid ∧ Fits S.encode w s₂ := by
  dsimp only
  obtain ⟨s₁, y₁, mkSteps, hmk, hmkSteps, hzr₁, hval₁, hfit₁, hrep₁, hlen₁, hprior₁, hdata₁⟩ :=
    makeSetSeq_wordRAM_aux n (m := 0) s₀ s₀.heap.length y₀ valid repr fit
      (by simpa only [Nat.zero_add] using finalFit) (Nat.add_zero _).symm
      (RepresentsForest.empty s₀.heap (fun i : Fin 0 => s₀.heap.length + i.val))
  obtain ⟨s₂, y₂, answers, opSteps, hseq, hans, hrepP, hopSteps, hres, hzr₂, hval₂, hfit₂⟩ :=
    disjointSetSeq_wordRAM_tarjan_two_param ops s₁ (fun i : Fin n => s₀.heap.length + i.val) y₁
      hval₁ hzr₁ hfit₁ (RepresentsForest.cast_ofSize_add (Nat.zero_add n) hrep₁)
  refine ⟨s₂, y₁, y₂, answers, mkSteps, opSteps, hmk, hseq, hans, hrepP, hmkSteps, hopSteps,
    hres.rep, hres.size.trans (by omega), fun a ha => ?_,
    fun j => (hres.clientData j).trans (hdata₁ j), hzr₂, hval₂, hfit₂⟩
  exact (hres.external a (fun i => by omega)).trans (hprior₁ a ha)

end Cslib.DataStructure.DisjointSet.PointerMachine
