/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.PointerMachine.Spec
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
import Mathlib.Tactic.Ring

/-!
# Native Pointer-Machine Tarjan Amortized Bounds for Disjoint Sets

This module is an unregistered pointer-machine formalization step toward `#10382` and `#5441`
(not yet a registered cited endpoint of `[Tarjan1975]`, `[Tarjan1979]`, or `[CLRS2009]` §21.4
Theorem 21.14). It lifts the single-operation correctness and exact instruction bounds of
`Cslib.DataStructure.DisjointSet.PointerMachine.Spec` across:

* `MakeSetSeqExec`: `n` sequential halting executions of `makeSetCode.program` dynamically
  allocating `n` singleton nodes on top of any pre-existing heap `s₀` in exact `5 * n`
  pointer-machine instructions;
* `OpSeqExec`: sequential halting executions of `disjointSetCode.program` across arbitrary
  operation lists `ops : List (PMOp n)` on a persistent heap, writing only `PtrReg.argX`,
  `PtrReg.argY`, and `DataReg.tagAns` and resetting `pc := 0` between operations.

Combining `disjointSetCode_executes` (`≤ 9 * trace + 1` instructions per operation) with the
abstract Tarjan potential analysis in `Cslib.DataStructure.DisjointSet.Tarjan` yields:

* worst-case per-operation bound `≤ 18 * Nat.log 2 n + 28` under `UnionFind.ValidRank`;
* native two-parameter inverse-Ackermann bound
  `totalTime ≤ ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19)` from a singleton
  forest (`UnionFind.init n`);
* linear-time dense corollary `totalTime ≤ 64 * ops.length` whenever `n * Nat.log 2 n ≤ ops.length`;
* end-to-end dynamic `n` × `makeSet` (`5 * n` instructions) followed by `m` × `{same, union}`
  (`≤ m * (45 * Nat.inverseAckermannTwo m n + 19)` instructions) on any initial heap `s₀`.

## Scope and convention notes

* `PMOp n` covers binary `same` and `union` operations (not `numComponents`); dynamic singleton
  creation is executed separately via `makeSetCode.program` (`5 * n` instructions for `n` nodes).
* `Nat.inverseAckermannTwo m n` uses `d = m / n + 1` for `m ≥ n` and falls back to
  `Nat.inverseAckermann n` for `m < n`, matching `Cslib.DataStructure.DisjointSet.Tarjan`.
* Primary-source bibliographic status of `[Tarjan1975]` and `[Tarjan1979]` is tracked in
  `manual/sources.md`.

## Main definitions

* `Cslib.DataStructure.DisjointSet.PointerMachine.MakeSetSeqExec`: iterated halting execution of
  `makeSetCode.program` allocating `k` fresh singleton nodes.
* `Cslib.DataStructure.DisjointSet.PointerMachine.OpSeqExec`: persistent-heap sequential halting
  execution of `disjointSetCode.program` over `List (PMOp n)`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.PMOp.toClient`: embed `List (PMOp n)` as a
  `(DisjointSet.spec n).Client (List Bool)`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.DisjointSetSeqResult`: named whole-sequence
  postcondition bundling `RepresentsForest`, exact answer list agreement, zero allocation, client
  register preservation, extra payload preservation, and external-heap preservation.

## Main results

* `makeSetSeq_correct`: `n` dynamic `makeSet` calls execute in exact `5 * n` pointer-machine
  instructions and produce `RepresentsForest` for `(UnionFind.init n).uf`.
* `disjointSetSeq_correct`: whole-sequence correctness and exact instruction bound
  `totalTime ≤ 9 * total id (UnionFind.run ufs (PMOp.toClient ops)).traces + ops.length`.
* `disjointSet_worstCase_bound`: per-operation `O(log n)` pointer-machine bound
  `time ≤ 18 * Nat.log 2 n + 28` under `UnionFind.ValidRank`.
* `disjointSetSeq_tarjan_two_param`: native pointer-machine two-parameter bound
  `totalTime ≤ ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19)` from `UnionFind.init`.
* `disjointSetSeq_linear_of_dense`: linear `64 * ops.length` bound for `n * Nat.log 2 n ≤ m`.
* `makeSet_then_disjointSetSeq_tarjan_two_param`: end-to-end dynamic `makeSet` + binary sequence
  theorem from any initial pointer-machine heap.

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
open Cslib.PointerMachine.WordRAM.Natural (model)
open DisjointSet.PointerMachine.Field PtrReg DataReg

variable {extra regs : ℕ}

/-! ## Sequential execution relations and client embedding -/

/-- Sequential halting execution of `code` (`makeSetCode.program`) `k` times on a persistent heap,
resetting `pc := 0` before each allocation and summing exact instruction counts. -/
inductive MakeSetSeqExec (code : List (Instr model (layout extra regs))) :
    ℕ → State model (layout extra regs) → State model (layout extra regs) → ℕ → Prop
  | zero (s : State model (layout extra regs)) : MakeSetSeqExec code 0 s s 0
  | succ {k : ℕ} {s s₁ s₂ : State model (layout extra regs)} {t₁ t₂ : ℕ}
      (head : Cslib.PointerMachine.Executes code { s with pc := 0 } s₁ t₁)
      (tail : MakeSetSeqExec code k s₁ s₂ t₂) :
      MakeSetSeqExec code (k + 1) s s₂ (t₁ + t₂)

/-- Sequential halting execution of `code` (`disjointSetCode.program`) over `ops : List (PMOp n)`
on a persistent heap at addresses `addr : Fin n → ℕ`: before each operation, only `PtrReg.argX`,
`PtrReg.argY`, `DataReg.tagAns`, and `pc := 0` are set, `code` runs to halt, its Boolean output is
read from `DataReg.tagAns`, and instruction counts are summed across the sequence. -/
inductive OpSeqExec {n : ℕ} (addr : Fin n → ℕ)
    (code : List (Instr model (layout extra regs))) :
    List (PMOp n) → State model (layout extra regs) → State model (layout extra regs) →
    List Bool → ℕ → Prop
  | nil (s : State model (layout extra regs)) : OpSeqExec addr code [] s s [] 0
  | cons {op : PMOp n} {ops : List (PMOp n)}
      {s s₁ s₂ : State model (layout extra regs)} {ans : Bool} {answers : List Bool} {t₁ t₂ : ℕ}
      (head : Cslib.PointerMachine.Executes code
        { ((s.setPtr argX (some (addr op.argX))).setPtr argY
            (some (addr op.argY))).setData tagAns op.tag with pc := 0 } s₁ t₁)
      (hans : s₁.data tagAns = if ans then 1 else 0)
      (tail : OpSeqExec addr code ops s₁ s₂ answers t₂) :
      OpSeqExec addr code (op :: ops) s s₂ (ans :: answers) (t₁ + t₂)

/-- Embed a list of binary pointer-machine operations as a `(DisjointSet.spec n).Client` returning
the list of Boolean operation answers in call order. -/
@[expose] def PMOp.toClient {n : ℕ} :
    List (PMOp n) → (DisjointSet.spec n).Client (List Bool)
  | [] => pure []
  | .same x y :: ops => do
    let b ← DisjointSet.same x y
    let rest ← PMOp.toClient ops
    pure (b :: rest)
  | .union x y :: ops => do
    let b ← DisjointSet.union x y
    let rest ← PMOp.toClient ops
    pure (b :: rest)

/-- The abstract operation history of `PMOp.toClient ops` is `ops.map PMOp.toOp`. -/
theorem clientHistory_toClient {n : ℕ} (ops : List (PMOp n)) (p : Partition n) :
    (DisjointSet.spec n).clientHistory p (PMOp.toClient ops) = ops.map PMOp.toOp := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | same x y =>
      rw [PMOp.toClient, StateTransitionSpec.clientHistory_bind,
        StateTransitionSpec.clientHistory_bind, ih, StateTransitionSpec.clientHistory_pure,
        List.append_nil]
      rfl
    | union x y =>
      rw [PMOp.toClient, StateTransitionSpec.clientHistory_bind,
        StateTransitionSpec.clientHistory_bind, ih, StateTransitionSpec.clientHistory_pure,
        List.append_nil]
      rfl

/-- Whole-sequence functional, representation, and framing postcondition after running
`disjointSetCode.program` over `ops : List (PMOp n)`. -/
structure DisjointSetSeqResult {n : ℕ} (addr : Fin n → ℕ) (ufs : UnionFind.State n)
    (ops : List (PMOp n)) (s t : State model (layout extra regs)) (answers : List Bool) : Prop where
  /-- The final heap represents the exact `Batteries.UnionFind` reached by `UnionFind.run`. -/
  rep : RepresentsForest t.heap addr (UnionFind.run ufs (PMOp.toClient ops)).state.uf
  /-- The observed Boolean answers agree identically with `UnionFind.run`. -/
  answers_eq : answers = (UnionFind.run ufs (PMOp.toClient ops)).value
  /-- Zero heap records are allocated across the entire sequence. -/
  size : t.heap.length = s.heap.length
  /-- Every client scalar register (`j + 3`) is preserved across the entire sequence. -/
  clientData : ∀ j : Fin regs,
    t.data (DataReg.clientData j) = s.data (DataReg.clientData j)
  /-- Every extra payload field (`j + 1`) at every heap address is preserved across the sequence. -/
  payload : ∀ (a : ℕ) (j : Fin extra),
    (t.heap[a]?).map (fun r => r.data (Field.extraField j)) =
      (s.heap[a]?).map (fun r => r.data (Field.extraField j))
  /-- Every external heap record outside `Set.range addr` is preserved across the sequence. -/
  external : ∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → t.heap[a]? = s.heap[a]?

/-! ## Dynamic `makeSet` sequence -/

private theorem makeSetSeq_aux (k : ℕ) :
    ∀ {m : ℕ} (s : State model (layout extra regs)) (base : ℕ),
      s.heap.length = base + m →
      RepresentsForest s.heap (fun i : Fin m => base + i.val) (UnionFind.ofSize m) →
      ∃ t : State model (layout extra regs),
        MakeSetSeqExec (makeSetCode (extra := extra) (regs := regs)).program k s t (5 * k) ∧
        RepresentsForest t.heap (fun i : Fin (m + k) => base + i.val) (UnionFind.ofSize (m + k)) ∧
        t.heap.length = base + (m + k) ∧
        (∀ a < base, t.heap[a]? = s.heap[a]?) ∧
        (∀ j : Fin regs, t.data (DataReg.clientData j) = s.data (DataReg.clientData j)) := by
  induction k with
  | zero =>
    intro m s base hlen hrep
    exact ⟨s, .zero s, hrep, hlen, fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro m s base hlen hrep
    obtain ⟨s₁, hexec₁, hrep₁, _, hlen₁, hprior₁, hdata₁⟩ :=
      makeSetCode_executes { s with pc := 0 } (fun i : Fin m => base + i.val)
        (UnionFind.ofSize m) hrep rfl
    dsimp only at hrep₁ hlen₁ hprior₁ hdata₁
    have hrep₁' := RepresentsForest.snoc_ofSize_add (hlen ▸ hrep₁)
    obtain ⟨t, htail, hrep₂, hlen₂, hprior₂, hdata₂⟩ :=
      ih s₁ base (by omega) hrep₁'
    refine ⟨t, ?_, RepresentsForest.cast_ofSize_add (by omega) hrep₂, by omega,
      fun a ha => (hprior₂ a ha).trans (hprior₁ a (by omega)),
      fun j => (hdata₂ j).trans (hdata₁ _ (Fin.ne_of_val_ne (by simp)))⟩
    simpa only [Nat.mul_succ, Nat.add_comm] using MakeSetSeqExec.succ hexec₁ htail

/-- **Dynamic singleton initialization on the pointer machine**: executing `makeSetCode.program`
`n` times from any initial state `s₀` allocates `n` fresh singleton nodes at addresses
`s₀.heap.length, …, s₀.heap.length + n - 1` in exact `5 * n` pointer-machine instructions,
realizing `(UnionFind.init n).uf` while preserving all pre-existing records (`a < s₀.heap.length`)
and all client scalar registers. -/
theorem makeSetSeq_correct (n : ℕ) (s₀ : State model (layout extra regs)) :
    ∃ s₁ : State model (layout extra regs),
      MakeSetSeqExec (makeSetCode (extra := extra) (regs := regs)).program n s₀ s₁ (5 * n) ∧
      RepresentsForest s₁.heap (fun i : Fin n => s₀.heap.length + i.val) (UnionFind.init n).uf ∧
      s₁.heap.length = s₀.heap.length + n ∧
      (∀ a < s₀.heap.length, s₁.heap[a]? = s₀.heap[a]?) ∧
      (∀ j : Fin regs, s₁.data (DataReg.clientData j) = s₀.data (DataReg.clientData j)) := by
  obtain ⟨s₁, hseq, hrep, hlen, hprior, hdata⟩ :=
    makeSetSeq_aux n (m := 0) s₀ s₀.heap.length (Nat.add_zero _).symm
      (RepresentsForest.empty s₀.heap (fun i : Fin 0 => s₀.heap.length + i.val))
  exact ⟨s₁, hseq, RepresentsForest.cast_ofSize_add (Nat.zero_add n) hrep, by omega, hprior, hdata⟩

/-! ## Whole-sequence correctness and Tarjan amortized pointer-machine bounds -/

private theorem run_bind {n : ℕ} {α β : Type} (ufs : UnionFind.State n)
    (p : (DisjointSet.spec n).Client α) (k : α → (DisjointSet.spec n).Client β) :
    let r₁ := UnionFind.run ufs p
    let r₂ := UnionFind.run r₁.state (k r₁.value)
    UnionFind.run ufs (p >>= k) = ⟨r₂.value, r₂.state, r₁.traces ++ r₂.traces⟩ := by
  induction p using PFunctor.FreeM.recOn generalizing ufs with
  | pure a => rfl
  | liftBind o f ih =>
    change UnionFind.run ufs (PFunctor.FreeM.liftBind o fun x => PFunctor.FreeM.bind (f x) k) = _
    dsimp only [UnionFind.run, Execution.run]
    have h := ih (UnionFind.step ufs o).answer (UnionFind.step ufs o).state
    rw [← PFunctor.FreeM.bind_eq_bind] at h
    dsimp only [UnionFind.run] at h
    rw [h]
    rfl

private theorem run_pure {n : ℕ} {α : Type} (ufs : UnionFind.State n) (a : α) :
    Execution.run UnionFind.step ufs (pure a : (DisjointSet.spec n).Client α) = ⟨a, ufs, []⟩ :=
  rfl

/-- Step decomposition of `UnionFind.run` on `PMOp.toClient (op :: ops)`. -/
theorem run_toClient_cons {n : ℕ} (op : PMOp n) (ops : List (PMOp n))
    (ufs : UnionFind.State n) :
    (UnionFind.run ufs (PMOp.toClient (op :: ops))).value =
      op.answer ufs ::
        (UnionFind.run (UnionFind.step ufs op.toOp).state (PMOp.toClient ops)).value ∧
    (UnionFind.run ufs (PMOp.toClient (op :: ops))).state =
      (UnionFind.run (UnionFind.step ufs op.toOp).state (PMOp.toClient ops)).state ∧
    (UnionFind.run ufs (PMOp.toClient (op :: ops))).traces =
      (UnionFind.step ufs op.toOp).trace ::
        (UnionFind.run (UnionFind.step ufs op.toOp).state (PMOp.toClient ops)).traces := by
  cases op with
  | same x y =>
    simp only [PMOp.toClient, PMOp.toOp, PMOp.answer, DisjointSet.same, run_bind]
    unfold PFunctor.FreeM.lift
    simp [UnionFind.run, Execution.run, run_pure]
  | union x y =>
    simp only [PMOp.toClient, PMOp.toOp, PMOp.answer, DisjointSet.union, run_bind]
    unfold PFunctor.FreeM.lift
    simp [UnionFind.run, Execution.run, run_pure]

/-- **Multi-operation pointer-machine correctness and exact trace domination**: executing
`disjointSetCode.program` sequentially over `ops : List (PMOp n)` on a persistent heap agrees
identically with `UnionFind.run ufs (PMOp.toClient ops)`, allocates zero records, preserves all
extra payloads, client registers, and external heap records, and executes in at most
`9 * total id (UnionFind.run ufs (PMOp.toClient ops)).traces + ops.length` pointer-machine
instructions. -/
theorem disjointSetSeq_correct {n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ) (ufs : UnionFind.State n)
    (rep : RepresentsForest s.heap addr ufs.uf) :
    ∃ t answers totalTime,
      OpSeqExec addr (disjointSetCode (extra := extra) (regs := regs)).program
        ops s t answers totalTime ∧
      totalTime ≤ 9 * total id (UnionFind.run ufs (PMOp.toClient ops)).traces + ops.length ∧
      DisjointSetSeqResult addr ufs ops s t answers := by
  induction ops generalizing s ufs with
  | nil =>
    exact ⟨s, [], 0, .nil s, by simp [PMOp.toClient, UnionFind.run],
      ⟨rep, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons op ops ih =>
    let sIn : State model (layout extra regs) :=
      { ((s.setPtr argX (some (addr op.argX))).setPtr argY
          (some (addr op.argY))).setData tagAns op.tag with pc := 0 }
    obtain ⟨s₁, t₁, ht₁, hexec₁, hres₁⟩ := disjointSetCode_executes sIn addr ufs rep op
      (by simp [sIn, State.setPtr, State.setData])
      (by simp [sIn, State.setPtr, State.setData])
      (by simp [sIn, State.setData]) rfl
    obtain ⟨t, answers, t₂, htail, ht₂, hres₂⟩ := ih s₁ (UnionFind.step ufs op.toOp).state hres₁.rep
    have hcons := run_toClient_cons op ops ufs
    refine ⟨t, op.answer ufs :: answers, t₁ + t₂, .cons hexec₁ hres₁.answer htail, ?_, ?_⟩
    · rw [hcons.2.2, total_cons, id_eq, List.length_cons]
      omega
    · refine ⟨hcons.2.1.symm ▸ hres₂.rep,
        hcons.1.symm ▸ congrArg (op.answer ufs :: ·) hres₂.answers_eq,
        hres₂.size.trans hres₁.size, fun j => ?_,
        fun a j => (hres₂.payload a j).trans (hres₁.payload a j),
        fun a ha => (hres₂.external a ha).trans (hres₁.external a ha)⟩
      exact (hres₂.clientData j).trans ((hres₁.clientData j).trans (by simp [sIn, State.setData]))

/-- **Per-operation worst-case logarithmic pointer-machine bound**: under `UnionFind.ValidRank`,
any single `PMOp n` halts in at most `18 * Nat.log 2 n + 28` pointer-machine instructions. -/
theorem disjointSet_worstCase_bound {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (hvalid : UnionFind.ValidRank ufs.uf) (op : PMOp n)
    (hx : s.ptr argX = some (addr op.argX)) (hy : s.ptr argY = some (addr op.argY))
    (htag : s.data tagAns = op.tag) (hpc : s.pc = 0) :
    ∃ (t : State model (layout extra regs)) (time : ℕ),
      time ≤ 18 * Nat.log 2 n + 28 ∧
      Cslib.PointerMachine.Executes (disjointSetCode (extra := extra) (regs := regs)).program
        s t time ∧
      DisjointSetOpResult addr s t
        (UnionFind.step ufs op.toOp).state.uf (op.answer ufs) := by
  obtain ⟨t, time, htime, hexec, hres⟩ :=
    disjointSetCode_executes s addr ufs rep op hx hy htag hpc
  have hpair (x y : Fin n) :
      let x' : Fin ufs.uf.size := ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩
      let c₁ := UnionFind.compressWithSteps ufs.uf x'
      let y' : Fin c₁.forest.size :=
        ⟨y.val, ((UnionFind.compressWithSteps_size ufs.uf x').trans ufs.size_eq).symm ▸ y.isLt⟩
      UnionFind.findSteps ufs.uf x' + UnionFind.findSteps c₁.forest y' ≤ 2 * (Nat.log 2 n + 1) := by
    intro x' c₁ y'
    have h1 := hvalid.findSteps_le_log_add_one x'
    have h2 := (hvalid.compressWithSteps x').findSteps_le_log_add_one y'
    have hlog1 : Nat.log 2 ufs.uf.size = Nat.log 2 n := congrArg (Nat.log 2) ufs.size_eq
    have hlog2 : Nat.log 2 c₁.forest.size = Nat.log 2 n :=
      congrArg (Nat.log 2) ((UnionFind.compressWithSteps_size ufs.uf x').trans ufs.size_eq)
    dsimp only [c₁] at hlog2 ⊢
    omega
  have htrace : (UnionFind.step ufs op.toOp).trace ≤ 2 * Nat.log 2 n + 3 := by
    cases op with
    | same x y => exact (hpair x y).trans (by omega)
    | union x y => exact (Nat.add_le_add_right (hpair x y) 1).trans (by omega)
  exact ⟨t, time, by omega, hexec, hres⟩

/-- **Native pointer-machine two-parameter Tarjan bound** (unregistered step toward `#10382` and
`#5441`; see module docstring for scope and `Nat.inverseAckermannTwo` conventions): starting from
any heap representing the discrete singleton forest `(UnionFind.init n).uf` at injective addresses
`addr : Fin n → ℕ`, executing `disjointSetCode.program` over `ops : List (PMOp n)` matches the
abstract specification `(DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)`
and executes in at most `ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19)` total
pointer-machine instructions (excluding singleton allocation). -/
theorem disjointSetSeq_tarjan_two_param {n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ)
    (rep : RepresentsForest s.heap addr (UnionFind.init n).uf) :
    let (specAnswers, finalPartition, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ t answers totalTime,
      OpSeqExec addr (disjointSetCode (extra := extra) (regs := regs)).program
        ops s t answers totalTime ∧
      answers = specAnswers ∧
      UnionFind.Rep finalPartition (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state ∧
      totalTime ≤ ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19) ∧
      DisjointSetSeqResult addr (UnionFind.init n) ops s t answers := by
  dsimp only
  obtain ⟨t, answers, totalTime, hseq, htime, hres⟩ :=
    disjointSetSeq_correct ops s addr (UnionFind.init n) rep
  have htarjan := UnionFind.tarjan_run_two_param (PMOp.toClient ops)
  dsimp only at htarjan
  have hlen : ((DisjointSet.spec n).runClient (Partition.discrete n)
      (PMOp.toClient ops)).2.2.length = ops.length := by
    change ((DisjointSet.spec n).clientHistory (Partition.discrete n)
      (PMOp.toClient ops)).length = _
    rw [clientHistory_toClient, List.length_map]
  rw [hlen] at htarjan
  refine ⟨t, answers, totalTime, hseq, hres.answers_eq.trans htarjan.1, htarjan.2.1, ?_, hres⟩
  have hmul : 9 * total id (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).traces ≤
      9 * (ops.length * (5 * Nat.inverseAckermannTwo ops.length n + 2)) :=
    Nat.mul_le_mul_left 9 htarjan.2.2
  have hring : 9 * (ops.length * (5 * Nat.inverseAckermannTwo ops.length n + 2)) + ops.length =
      ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19) := by ring
  omega

/-- **Linear-time dense pointer-machine corollary**: whenever `n * Nat.log 2 n ≤ ops.length`,
executing `disjointSetCode.program` over `ops` from a represented singleton forest uses at most
`64 * ops.length` total pointer-machine instructions. -/
theorem disjointSetSeq_linear_of_dense {n : ℕ} (ops : List (PMOp n))
    (s : State model (layout extra regs)) (addr : Fin n → ℕ)
    (rep : RepresentsForest s.heap addr (UnionFind.init n).uf)
    (hdense : n * Nat.log 2 n ≤ ops.length) :
    let (specAnswers, _, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ t answers totalTime,
      OpSeqExec addr (disjointSetCode (extra := extra) (regs := regs)).program
        ops s t answers totalTime ∧
      answers = specAnswers ∧
      totalTime ≤ 64 * ops.length ∧
      DisjointSetSeqResult addr (UnionFind.init n) ops s t answers := by
  dsimp only
  obtain ⟨t, answers, totalTime, hseq, hans, _, htime, hres⟩ :=
    disjointSetSeq_tarjan_two_param ops s addr rep
  rw [Nat.inverseAckermannTwo_eq_one_of_mul_log_le hdense] at htime
  exact ⟨t, answers, totalTime, hseq, hans, by omega, hres⟩

/-- **End-to-end dynamic pointer-machine union-find bound** (unregistered step toward `#10382` and
`#5441`): starting from any initial pointer-machine state `s₀` (including arbitrary pre-existing
external heap records), dynamically creating `n` singletons via `makeSetCode.program` takes exact
`5 * n` instructions, and serving any `ops : List (PMOp n)` via `disjointSetCode.program` on the
resulting heap takes at most `ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19)`
instructions, matching `(DisjointSet.spec n).runClient` identically while preserving all
pre-existing heap records (`a < s₀.heap.length`) and client scalar registers. -/
theorem makeSet_then_disjointSetSeq_tarjan_two_param {n : ℕ} (ops : List (PMOp n))
    (s₀ : State model (layout extra regs)) :
    let addr : Fin n → ℕ := fun i => s₀.heap.length + i.val
    let (specAnswers, finalPartition, _) :=
      (DisjointSet.spec n).runClient (Partition.discrete n) (PMOp.toClient ops)
    ∃ s₁ s₂ answers opTime,
      MakeSetSeqExec (makeSetCode (extra := extra) (regs := regs)).program n s₀ s₁ (5 * n) ∧
      OpSeqExec addr (disjointSetCode (extra := extra) (regs := regs)).program
        ops s₁ s₂ answers opTime ∧
      answers = specAnswers ∧
      UnionFind.Rep finalPartition (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state ∧
      5 * n + opTime ≤ 5 * n + ops.length * (45 * Nat.inverseAckermannTwo ops.length n + 19) ∧
      RepresentsForest s₂.heap addr
        (UnionFind.run (UnionFind.init n) (PMOp.toClient ops)).state.uf ∧
      s₂.heap.length = s₀.heap.length + n ∧
      (∀ a < s₀.heap.length, s₂.heap[a]? = s₀.heap[a]?) ∧
      (∀ j : Fin regs, s₂.data (DataReg.clientData j) = s₀.data (DataReg.clientData j)) := by
  dsimp only
  obtain ⟨s₁, hmk, hrep₁, hlen₁, hprior₁, hdata₁⟩ := makeSetSeq_correct n s₀
  obtain ⟨s₂, answers, opTime, hseq, hans, hrepP, htime, hres⟩ :=
    disjointSetSeq_tarjan_two_param ops s₁ (fun i : Fin n => s₀.heap.length + i.val) hrep₁
  refine ⟨s₁, s₂, answers, opTime, hmk, hseq, hans, hrepP, by omega, hres.rep,
    hres.size.trans hlen₁, fun a ha => ?_, fun j => (hres.clientData j).trans (hdata₁ j)⟩
  exact (hres.external a (fun i => by omega)).trans (hprior₁ a ha)

end Cslib.DataStructure.DisjointSet.PointerMachine
