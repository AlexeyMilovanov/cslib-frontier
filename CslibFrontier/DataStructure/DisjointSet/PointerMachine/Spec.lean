/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.PointerMachine.Program
import CslibFrontier.Computability.PointerMachine.SymbolicExec
import Mathlib.Tactic.SplitIfs

/-!
# Single-Operation Correctness and Exact Step Bounds for Pointer-Machine Union–Find

This module proves functional correctness, framing guarantees, and exact instruction-count bounds
for the structured pointer-machine union-find programs in
`Cslib.DataStructure.DisjointSet.PointerMachine.Program`:

* `makeSetCode` (`4` structured / `5` halting instructions) allocates a fresh singleton node in
  `PtrReg.argX`, extends `RepresentsForest s.heap addr uf` to `uf.push` at
  `Fin.snoc addr s.heap.length`, and leaves all prior heap records and non-`rk1` data registers
  untouched.
* `findCode` executes two-pass full path compression in at most `9 * UnionFind.findSteps uf x - 3`
  instructions, matching `(UnionFind.compressWithSteps uf x).forest` cell for cell while allocating
  zero records and preserving all ranks, extra payloads, data registers, and external heap records.
* `disjointSetCode` (`disjointSetCode.program`) dispatches `PMOp.same` (`tagAns = 0`) and
  `PMOp.union` (`tagAns = 1`) in at most `9 * (UnionFind.step ufs op.toOp).trace` structured
  instructions (`≤ 9 * trace + 1` halting instructions), matching `UnionFind.step` identically and
  preserving heap size, client data registers, extra payload fields, and external heap records.

## Main definitions

* `Cslib.DataStructure.DisjointSet.PointerMachine.PMOp`: binary pointer-machine operations
  (`same`, `union`) handled by `disjointSetCode`, together with `PMOp.toOp`, `PMOp.argX`,
  `PMOp.argY`, `PMOp.tag`, and `PMOp.answer`.
* `Cslib.DataStructure.DisjointSet.PointerMachine.DisjointSetOpResult`: named postcondition
  bundling `RepresentsForest`, Boolean answer encoding in `DataReg.tagAns`, zero heap allocation,
  client data-register preservation, extra payload preservation, and external-heap preservation.

## Main results

* `makeSetCode_exec`, `makeSetCode_executes`: `O(1)` dynamic singleton creation extending
  `RepresentsForest` to `Batteries.UnionFind.push`.
* `findCode_exec`: two-pass full path-compressing `find` matching `UnionFind.compressWithSteps`
  in at most `9 * findSteps - 3` instructions.
* `sameCode_exec`, `linkCode_exec`, `unionCode_exec`: exact structured specifications for `same`,
  union-by-rank `link`, and `union`.
* `disjointSetCode_exec`, `disjointSetCode_executes`: unified halting specification and exact
  `9 * trace + 1` instruction-count bound for `disjointSetCode.program`.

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

open Cslib.PointerMachine
open Cslib.PointerMachine.WordRAM.Natural (model)
open Cslib.Program (WP)
open DisjointSet.PointerMachine.Field PtrReg DataReg

variable {extra regs : ℕ}

/-! ## Binary operation type and result bundle -/

/-- Binary pointer-machine disjoint-set operations served by `disjointSetCode`. -/
inductive PMOp (n : ℕ) where
  /-- Test whether `x` and `y` belong to the same set (with full path compression). -/
  | same (x y : Fin n)
  /-- Merge the sets containing `x` and `y` by rank with full path compression, returning `true`
  iff two distinct sets were merged. -/
  | union (x y : Fin n)
  deriving DecidableEq

namespace PMOp

/-- Embed a binary pointer-machine operation into `DisjointSet.Op n`. -/
@[expose] def toOp {n : ℕ} : PMOp n → DisjointSet.Op n
  | .same x y => .same x y
  | .union x y => .union x y

/-- First element handle argument placed in `PtrReg.argX`. -/
@[expose] def argX {n : ℕ} : PMOp n → Fin n
  | .same x _ | .union x _ => x

/-- Second element handle argument placed in `PtrReg.argY`. -/
@[expose] def argY {n : ℕ} : PMOp n → Fin n
  | .same _ y | .union _ y => y

/-- Dispatch tag placed in `DataReg.tagAns` (`0` for `same`, `1` for `union`). -/
@[expose] def tag {n : ℕ} : PMOp n → ℕ
  | .same _ _ => 0
  | .union _ _ => 1

/-- Boolean answer produced by `UnionFind.step` on `op.toOp`. -/
@[expose] def answer {n : ℕ} (ufs : UnionFind.State n) : PMOp n → Bool
  | .same x y => (UnionFind.step ufs (.same x y)).answer
  | .union x y => (UnionFind.step ufs (.union x y)).answer

end PMOp

/-- Functional, representation, and framing postcondition for a single execution of
`disjointSetCode` from `s` to `t`. -/
structure DisjointSetOpResult {n : ℕ} (addr : Fin n → ℕ)
    (s t : State model (layout extra regs)) (uf' : Batteries.UnionFind) (ans : Bool) : Prop where
  /-- The updated heap represents the exact `Batteries.UnionFind` forest `uf'`. -/
  rep : RepresentsForest t.heap addr uf'
  /-- `DataReg.tagAns` holds `1` iff `ans = true` and `0` otherwise. -/
  answer : t.data DataReg.tagAns = if ans then 1 else 0
  /-- Zero heap records are allocated. -/
  size : t.heap.length = s.heap.length
  /-- Every client scalar register (`j + 3`) is preserved untouched. -/
  clientData : ∀ j : Fin regs,
    t.data (DataReg.clientData j) = s.data (DataReg.clientData j)
  /-- Every extra payload field (`j + 1`) at every heap address is preserved untouched. -/
  payload : ∀ (a : ℕ) (j : Fin extra),
    (t.heap[a]?).map (fun r => r.data (Field.extraField j)) =
      (s.heap[a]?).map (fun r => r.data (Field.extraField j))
  /-- Every heap record outside `Set.range addr` is completely untouched. -/
  external : ∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → t.heap[a]? = s.heap[a]?

/-! ## Private index, heap, and `Batteries.UnionFind` helpers -/

private theorem parent_lt_n {n : ℕ} {uf : Batteries.UnionFind} (hsz : uf.size = n) (i : Fin n) :
    uf.parent i.val < n := by
  have hi : i.val < uf.size := by omega
  have hp := (uf.parent_lt i.val).mpr hi
  omega

private theorem rootD_lt_n {n : ℕ} {uf : Batteries.UnionFind} (hsz : uf.size = n) (i : Fin n) :
    uf.rootD i.val < n := by
  have hi : i.val < uf.size := by omega
  have hr := Batteries.UnionFind.rootD_lt.mpr hi
  omega

private theorem tagAns_ne_rk1 :
    DataReg.tagAns (extra := extra) (regs := regs) ≠ DataReg.rk1 :=
  Fin.ne_of_val_ne (by simp)

private theorem tagAns_ne_rk2 :
    DataReg.tagAns (extra := extra) (regs := regs) ≠ DataReg.rk2 :=
  Fin.ne_of_val_ne (by simp)

private theorem rk1_ne_rk2 :
    DataReg.rk1 (extra := extra) (regs := regs) ≠ DataReg.rk2 :=
  Fin.ne_of_val_ne (by simp)

private theorem clientData_ne_rk2 (j : Fin regs) :
    DataReg.clientData (extra := extra) j ≠ DataReg.rk2 :=
  Fin.ne_of_val_ne (by simp)

private theorem getElem?_modify_eq {α : Type} {l : List α} {a b : ℕ} {f : α → α} :
    (l.modify a f)[b]? = if a = b then (l[b]?).map f else l[b]? := by
  rw [List.modify_eq_set_getElem?]
  cases h : l[a]? with
  | none =>
    by_cases hab : a = b
    · subst hab; simp [h]
    · simp [hab]
  | some v =>
    by_cases hab : a = b
    · subst hab
      have hlt : a < l.length := (List.getElem?_eq_some_iff.mp h).1
      simp [List.getElem?_set_self hlt, h]
    · simp [hab]

private theorem findSteps_step_eq {n : ℕ} {uf : Batteries.UnionFind} (hsz : uf.size = n)
    (u : Fin n) (hpne : uf.parent u.val ≠ u.val) :
    UnionFind.findSteps uf ⟨u.val, hsz.symm ▸ u.isLt⟩ =
      UnionFind.findSteps uf ⟨uf.parent u.val, (uf.parent_lt u.val).mpr (hsz.symm ▸ u.isLt)⟩ +
        1 := by
  rw [UnionFind.findSteps_eq]
  have hu : u.val < uf.size := hsz.symm ▸ u.isLt
  have hpar : (uf.arr[u.val]'hu).parent = uf.parent u.val :=
    (Batteries.UnionFind.parentD_eq hu).symm
  have hcond : (uf.arr[u.val]'hu).parent ≠ u.val := by rwa [hpar]
  dsimp only
  rw [ite_eq_right hcond]
  congr 2
  exact Fin.ext hpar

/-! ## Dynamic `makeSet` specification -/

/-- Structured execution of `makeSetCode`: allocates one fresh singleton record in `PtrReg.argX`,
extending `RepresentsForest s.heap addr uf` to `uf.push` at `Fin.snoc addr s.heap.length` in exact
`4` pointer-machine instructions while preserving all prior heap records and all non-`rk1` data
registers. -/
theorem makeSetCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf) :
    ∃ y, Cslib.PointerMachine.Exec (makeSetCode (extra := extra) (regs := regs)) s y 4 ∧
      RepresentsForest y.heap (Fin.snoc addr s.heap.length) uf.push ∧
      y.ptr argX = some s.heap.length ∧
      y.heap.length = s.heap.length + 1 ∧
      (∀ a < s.heap.length, y.heap[a]? = s.heap[a]?) ∧
      (∀ r ≠ DataReg.rk1, y.data r = s.data r) := by
  let blank : Record model (layout extra regs) := Record.blank
  let rNew : Record model (layout extra regs) :=
    { ptr := Function.update blank.ptr Field.parent (some s.heap.length)
      data := Function.update blank.data Field.rank 0 }
  suffices h : WP (instructionSet model (layout extra regs)) makeSetCode s fun y m =>
      m = 4 ∧ RepresentsForest y.heap (Fin.snoc addr s.heap.length) uf.push ∧
      y.ptr argX = some s.heap.length ∧ y.heap.length = s.heap.length + 1 ∧
      (∀ a < s.heap.length, y.heap[a]? = s.heap[a]?) ∧
      (∀ r ≠ DataReg.rk1, y.data r = s.data r) by
    rcases h with ⟨y, m, hexec, rfl, hrest⟩
    exact ⟨y, hexec, hrest⟩
  pm_exec [makeSetCode]
  have hheap : (State.modify (State.setData (State.modify
      { pc := s.pc, ptr := Function.update s.ptr argX (some s.heap.length),
        data := s.data, heap := s.heap ++ [Record.blank] }
      argX fun r => { r with ptr := Function.update r.ptr Field.parent (some s.heap.length) })
      rk1 0) argX fun r => { r with data := Function.update r.data Field.rank 0 }).heap =
      s.heap ++ [rNew] := by
    rw [State.heap_modify (a := s.heap.length) _ (by simp [State.ptr_setData, State.ptr_modify]),
      State.heap_setData, State.heap_modify (a := s.heap.length) _ (by simp)]
    apply List.ext_getElem?
    intro a
    simp only [getElem?_modify_eq]
    by_cases ha : s.heap.length = a
    · subst ha; simp [rNew, blank]
    · simp only [ha, ↓reduceIte]
      by_cases hlt : a < s.heap.length
      · simp [List.getElem?_append_left hlt]
      · simp [List.getElem?_eq_none (show (s.heap ++ [Record.blank]).length ≤ a by simp; omega),
          List.getElem?_eq_none (show (s.heap ++ [rNew]).length ≤ a by simp; omega)]
  refine ⟨trivial, ?_, trivial, by rw [hheap]; simp,
    fun a ha => by rw [hheap, List.getElem?_append_left ha],
    fun r hr => Function.update_of_ne hr _ _⟩
  rw [hheap]
  exact rep.push (by simp [rNew]) (by simp [rNew])

/-- Assembled halting execution of `makeSetCode.program` in exact `5` pointer-machine
instructions. -/
theorem makeSetCode_executes {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf)
    (hpc : s.pc = 0) :
    ∃ y : State model (layout extra regs),
      Cslib.PointerMachine.Executes (makeSetCode (extra := extra) (regs := regs)).program s y 5 ∧
      RepresentsForest y.heap (Fin.snoc addr s.heap.length) uf.push ∧
      y.ptr argX = some s.heap.length ∧
      y.heap.length = s.heap.length + 1 ∧
      (∀ a < s.heap.length, y.heap[a]? = s.heap[a]?) ∧
      (∀ r ≠ DataReg.rk1, y.data r = s.data r) := by
  obtain ⟨y, hexec, hrep, harg, hlen, hprior, hdata⟩ := makeSetCode_exec s addr uf rep
  exact ⟨{ y with pc := makeSetCode.size }, Cslib.PointerMachine.Exec.executes hexec hpc,
    hrep, harg, hlen, hprior, hdata⟩

/-! ## Two-pass path-compressing `find` specification -/

/-- Pass 1 (`findRootLoop`): follows `Field.parent` pointers to the canonical root of `start`
without modifying the heap, in at most `4 * (findSteps uf start' - 1) + 1` instructions. -/
private theorem findRootLoop_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf)
    (start : Fin n) (hcur : s.ptr cur = some (addr start))
    (hnext : s.ptr next = some (addr ⟨uf.parent start.val, parent_lt_n rep.size_eq start⟩)) :
    let start' : Fin uf.size := ⟨start.val, rep.size_eq.symm ▸ start.isLt⟩
    let rootFin : Fin n := ⟨uf.rootD start.val, rootD_lt_n rep.size_eq start⟩
    ∃ y, ExecWithin (findRootLoop (extra := extra) (regs := regs)) s y
        (4 * (UnionFind.findSteps uf start' - 1) + 1) ∧
      y.heap = s.heap ∧ y.ptr cur = some (addr rootFin) ∧
      (∀ r, r ≠ cur → r ≠ next → y.ptr r = s.ptr r) ∧ y.data = s.data := by
  intro start' rootFin
  let P (k : ℕ) (x : State model (layout extra regs)) : Prop :=
    ∃ u : Fin n,
      UnionFind.findSteps uf ⟨u.val, rep.size_eq.symm ▸ u.isLt⟩ - 1 = k ∧
      uf.rootD u.val = uf.rootD start.val ∧
      x.heap = s.heap ∧ x.data = s.data ∧
      (∀ r, r ≠ cur → r ≠ next → x.ptr r = s.ptr r) ∧
      x.ptr cur = some (addr u) ∧
      x.ptr next = some (addr ⟨uf.parent u.val, parent_lt_n rep.size_eq u⟩)
  refine WP.exists_execWithin (c := findRootLoop) (x := s) ?_
  refine WP.loopUntil_indexed P 2 (fun k x hx hne => ?_)
    ⟨start, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hcur, hnext⟩ (fun j y _ hy heq m hm => ?_)
  · obtain ⟨u, hk, hroot, hheap, hdata, hkeep, hxcur, hxnext⟩ := hx
    let p : Fin n := ⟨uf.parent u.val, parent_lt_n rep.size_eq u⟩
    have hpne : uf.parent u.val ≠ u.val := fun heq => by
      apply hne; simp only [pm_simps, hxcur, hxnext]
      exact congrArg (some ∘ addr) (Fin.ext heq.symm)
    have hstep_eq := findSteps_step_eq rep.size_eq u hpne
    have hpos := UnionFind.findSteps_pos uf ⟨p.val, rep.size_eq.symm ▸ p.isLt⟩
    obtain ⟨recP, hrecP, hrecP_par, _⟩ := (hheap ▸ rep).node p
    change x.heap[addr ⟨uf.parent u.val, parent_lt_n rep.size_eq u⟩]? = some recP at hrecP
    pm_exec [hxnext, hrecP, hrecP_par]
    refine ⟨by omega, UnionFind.findSteps uf ⟨p.val, rep.size_eq.symm ▸ p.isLt⟩ - 1,
      by dsimp only [p] at hpos ⊢; omega,
      p, rfl, (Batteries.UnionFind.rootD_parent uf u.val).trans hroot, hheap, hdata,
      fun r hrc hrn => by simp [State.setPtr, hrc, hrn, hkeep r hrc hrn],
      rfl, rfl⟩
  · obtain ⟨u, _, hroot, hheap, hdata, hkeep, hycur, hynext⟩ := hy
    have hself : uf.parent u.val = u.val := by
      simp only [pm_simps, hycur, hynext, Option.some.injEq] at heq
      exact (congrArg Fin.val (rep.injective heq)).symm
    have huroot : u = rootFin := Fin.ext <| by
      rw [← Batteries.UnionFind.rootD_eq_self.mpr hself, hroot]
    dsimp only [start'] at hm ⊢
    refine ⟨by omega, hheap, huroot ▸ hycur, hkeep, hdata⟩

/-- One pointer-redirection step of Pass 2 (`compressLoop`) advances the rank-threshold node
invariant from `u` to its parent `p = uf.parent u`. -/
private theorem compress_step_nodes {n : ℕ} {heap : List (Record model (layout extra regs))}
    {addr : Fin n → ℕ} {uf ufFinal : Batteries.UnionFind}
    (hinj : Function.Injective addr) (hsz : uf.size = n) (hfsz : ufFinal.size = n)
    {u rootFin : Fin n} (hroot : uf.rootD u.val = rootFin.val) (hpne : uf.parent u.val ≠ u.val)
    (hagree : ∀ j, uf.rank u.val ≤ uf.rank j →
      ufFinal.parent j =
        (UnionFind.compressWithSteps uf ⟨u.val, hsz.symm ▸ u.isLt⟩).forest.parent j)
    (hnodes : ∀ i : Fin n, ∃ rec, heap[addr i]? = some rec ∧
      rec.ptr Field.parent = some (addr ⟨if uf.rank i.val < uf.rank u.val
        then ufFinal.parent i.val else uf.parent i.val, by
          split_ifs
          · exact parent_lt_n hfsz i
          · exact parent_lt_n hsz i⟩) ∧
      rec.data Field.rank = uf.rank i.val) :
    let p : Fin n := ⟨uf.parent u.val, parent_lt_n hsz u⟩
    ∀ i : Fin n, ∃ rec,
      (heap.modify (addr u) fun r =>
        { r with ptr := Function.update r.ptr Field.parent (some (addr rootFin)) })[addr i]? =
        some rec ∧
      rec.ptr Field.parent = some (addr ⟨if uf.rank i.val < uf.rank p.val
        then ufFinal.parent i.val else uf.parent i.val, by
          split_ifs
          · exact parent_lt_n hfsz i
          · exact parent_lt_n hsz i⟩) ∧
      rec.data Field.rank = uf.rank i.val := by
  intro p i
  have hu_lt : u.val < uf.size := hsz.symm ▸ u.isLt
  have hpar_u : uf.arr[u.val].parent = uf.parent u.val :=
    (Batteries.UnionFind.parentD_eq hu_lt).symm
  have hr_up : uf.rank u.val < uf.rank p.val := uf.rank_lt hpne
  rw [getElem?_modify_eq]
  by_cases hiu : u = i
  · subst hiu
    obtain ⟨recU, hrecU, _, hrecU_rk⟩ := hnodes u
    refine ⟨{ recU with ptr := Function.update recU.ptr Field.parent (some (addr rootFin)) },
      by simp [hrecU], ?_, hrecU_rk⟩
    simp only [Function.update_self, hr_up, ↓reduceIte]
    congr 2; apply Fin.ext; dsimp only
    rw [hagree u.val le_rfl, UnionFind.compressWithSteps_forest, UnionFind.find_parent_eq]
    simp [hroot]
  · obtain ⟨recI, hrecI, hrecI_par, hrecI_rk⟩ := hnodes i
    have hne_addr : addr u ≠ addr i := fun h => hiu (hinj h)
    refine ⟨recI, by simp [hne_addr, hrecI], ?_, hrecI_rk⟩
    rw [hrecI_par]; congr 2; apply Fin.ext
    by_cases h1 : uf.rank i.val < uf.rank u.val <;> by_cases h2 : uf.rank i.val < uf.rank p.val <;>
      simp only [h1, h2, ↓reduceIte]
    · exact (h2 (lt_trans h1 hr_up)).elim
    · have hne : i.val ≠ u.val := fun h => hiu (Fin.ext h.symm)
      have h1' := hagree i.val (not_lt.mp h1)
      rw [UnionFind.compressWithSteps_forest, UnionFind.find_parent_eq] at h1'
      simp only [hne, hpar_u, hpne, ↓reduceIte] at h1'
      rw [UnionFind.find_parent_of_rank_lt uf _ h2] at h1'
      exact h1'.symm

/-- When Pass 2 (`compressLoop`) reaches the root `rootFin`, the rank-threshold node invariant
collapses to full `RepresentsForest` of `ufFinal`. -/
private theorem compress_exit_rep {n : ℕ} {heap : List (Record model (layout extra regs))}
    {addr : Fin n → ℕ} {uf ufFinal : Batteries.UnionFind}
    (hinj : Function.Injective addr) (hsz : uf.size = n) (hfsz : ufFinal.size = n)
    (rootFin : Fin n) (hself : uf.parent rootFin.val = rootFin.val)
    (hagree : ∀ j, uf.rank rootFin.val ≤ uf.rank j →
      ufFinal.parent j =
        (UnionFind.compressWithSteps uf ⟨rootFin.val, hsz.symm ▸ rootFin.isLt⟩).forest.parent j)
    (hranks : ∀ i : Fin n, ufFinal.rank i.val = uf.rank i.val)
    (hnodes : ∀ i : Fin n, ∃ rec, heap[addr i]? = some rec ∧
      rec.ptr Field.parent = some (addr ⟨if uf.rank i.val < uf.rank rootFin.val
        then ufFinal.parent i.val else uf.parent i.val, by
          split_ifs
          · exact parent_lt_n hfsz i
          · exact parent_lt_n hsz i⟩) ∧
      rec.data Field.rank = uf.rank i.val) :
    RepresentsForest heap addr ufFinal := by
  have hr_lt : rootFin.val < uf.size := hsz.symm ▸ rootFin.isLt
  have hpar_r : uf.arr[rootFin.val].parent = rootFin.val :=
    (Batteries.UnionFind.parentD_eq hr_lt).symm.trans hself
  refine ⟨hfsz, hinj, fun i => ?_⟩
  obtain ⟨recI, hrecI, hrecI_par, hrecI_rk⟩ := hnodes i
  refine ⟨recI, hrecI, ?_, by rw [hrecI_rk, hranks i]⟩
  rw [hrecI_par]; congr 2; apply Fin.ext
  by_cases hlt : uf.rank i.val < uf.rank rootFin.val
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have h1 := hagree i.val (not_lt.mp hlt)
    rw [UnionFind.compressWithSteps_forest, UnionFind.find_parent_eq] at h1
    by_cases hir : i.val = rootFin.val
    · rw [hir]; simp only [hir, ↓reduceIte] at h1
      rw [h1, Batteries.UnionFind.rootD_eq_self.mpr hself, hself]
    · simp only [hir, hpar_r, ↓reduceIte] at h1
      exact h1.symm

/-- Pass-2 (`compressLoop`) invariant at node `u` descending from `start` toward `rootD start`. -/
private structure CompressInv {n : ℕ} (s : State model (layout extra regs)) (addr : Fin n → ℕ)
    (uf ufFinal : Batteries.UnionFind) (hsz : uf.size = n) (hszF : ufFinal.size = n)
    (start u : Fin n) (k : ℕ) (x : State model (layout extra regs)) : Prop where
  hk : UnionFind.findSteps uf ⟨u.val, hsz.symm ▸ u.isLt⟩ - 1 = k
  hroot : uf.rootD u.val = uf.rootD start.val
  hagree : ∀ j, uf.rank u.val ≤ uf.rank j →
    ufFinal.parent j = (UnionFind.compressWithSteps uf ⟨u.val, hsz.symm ▸ u.isLt⟩).forest.parent j
  hlen : x.heap.length = s.heap.length
  hdata : x.data = s.data
  hkeep : ∀ r, r ≠ cur → r ≠ next → x.ptr r = s.ptr r
  hxcur : x.ptr cur = some (addr u)
  hext : ∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → x.heap[a]? = s.heap[a]?
  hfield : ∀ (a : ℕ) (f : Fin (layout extra regs).dataFields),
    (x.heap[a]?).map (fun r => r.data f) = (s.heap[a]?).map (fun r => r.data f)
  hnodes : ∀ i : Fin n, ∃ rec, x.heap[addr i]? = some rec ∧
    rec.ptr Field.parent = some (addr ⟨if uf.rank i.val < uf.rank u.val
      then ufFinal.parent i.val else uf.parent i.val, by
        split_ifs
        · exact parent_lt_n hszF i
        · exact parent_lt_n hsz i⟩) ∧
    rec.data Field.rank = uf.rank i.val

private theorem compressInv_init {n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf : Batteries.UnionFind} (rep : RepresentsForest s.heap addr uf)
    (start : Fin n) (hcur : s.ptr cur = some (addr start)) :
    let start' : Fin uf.size := ⟨start.val, rep.size_eq.symm ▸ start.isLt⟩
    ∃ u : Fin n, CompressInv s addr uf (UnionFind.compressWithSteps uf start').forest rep.size_eq
      ((UnionFind.compressWithSteps_size uf start').trans rep.size_eq) start u
      (UnionFind.findSteps uf start' - 1) s := by
  intro start'
  refine ⟨start, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ _ => rfl, hcur, fun _ _ => rfl,
    fun _ _ => rfl, fun i => ?_⟩
  obtain ⟨rec, hrec, hpar, hrk⟩ := rep.node i
  refine ⟨rec, hrec, ?_, hrk⟩
  rw [hpar]; congr 2; apply Fin.ext; dsimp only
  split_ifs with hlt
  · rw [UnionFind.compressWithSteps_forest, UnionFind.find_parent_of_rank_lt uf start' hlt]
  · rfl

private theorem compress_step_agree {n : ℕ} {uf ufFinal : Batteries.UnionFind}
    (hsz : uf.size = n) {u : Fin n} (hpne : uf.parent u.val ≠ u.val)
    (hagree : ∀ j, uf.rank u.val ≤ uf.rank j →
      ufFinal.parent j =
        (UnionFind.compressWithSteps uf ⟨u.val, hsz.symm ▸ u.isLt⟩).forest.parent j)
    {j : ℕ} (hj : uf.rank (uf.parent u.val) ≤ uf.rank j) :
    ufFinal.parent j =
      (UnionFind.compressWithSteps uf
        ⟨uf.parent u.val, hsz.symm ▸ parent_lt_n hsz u⟩).forest.parent j := by
  have hu_lt : u.val < uf.size := hsz.symm ▸ u.isLt
  have hpar_u : uf.arr[u.val].parent = uf.parent u.val :=
    (Batteries.UnionFind.parentD_eq hu_lt).symm
  have hr_up : uf.rank u.val < uf.rank (uf.parent u.val) := uf.rank_lt hpne
  have hne_j : j ≠ u.val := fun heq => by subst heq; omega
  have h1 := hagree j (le_trans (le_of_lt hr_up) hj)
  rw [UnionFind.compressWithSteps_forest, UnionFind.find_parent_eq] at h1
  simp only [hne_j, hpar_u, hpne, ↓reduceIte] at h1
  rw [h1, UnionFind.compressWithSteps_forest]

/-- Pass 2 (`compressLoop dst`): walks from `start` to `dst = addr (rootD start)`, redirecting
every traversed node's `Field.parent` directly to `dst` to realize
`(compressWithSteps uf start').forest` in at most `5 * (findSteps uf start' - 1) + 1`
instructions. -/
private theorem compressLoop_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf)
    (start : Fin n) (dst : Fin (layout extra regs).ptrRegs)
    (hdst_cur : dst ≠ cur) (hdst_next : dst ≠ next)
    (hcur : s.ptr cur = some (addr start))
    (hdst : s.ptr dst = some (addr ⟨uf.rootD start.val, rootD_lt_n rep.size_eq start⟩)) :
    let start' : Fin uf.size := ⟨start.val, rep.size_eq.symm ▸ start.isLt⟩
    let ufFinal := (UnionFind.compressWithSteps uf start').forest
    ∃ y, ExecWithin (compressLoop (extra := extra) (regs := regs) dst) s y
        (5 * (UnionFind.findSteps uf start' - 1) + 1) ∧
      RepresentsForest y.heap addr ufFinal ∧
      y.heap.length = s.heap.length ∧
      (∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → y.heap[a]? = s.heap[a]?) ∧
      (∀ (a : ℕ) (f : Fin (layout extra regs).dataFields),
        (y.heap[a]?).map (fun r => r.data f) = (s.heap[a]?).map (fun r => r.data f)) ∧
      (∀ r, r ≠ cur → r ≠ next → y.ptr r = s.ptr r) ∧ y.data = s.data := by
  intro start' ufFinal
  have hufFinal_sz : ufFinal.size = n :=
    (UnionFind.compressWithSteps_size uf start').trans rep.size_eq
  let rootFin : Fin n := ⟨uf.rootD start.val, rootD_lt_n rep.size_eq start⟩
  let P (k : ℕ) (x : State model (layout extra regs)) : Prop :=
    ∃ u : Fin n, CompressInv s addr uf ufFinal rep.size_eq hufFinal_sz start u k x
  refine WP.exists_execWithin (c := compressLoop dst) (x := s) ?_
  refine WP.loopUntil_indexed P 3 (fun k x hx hne => ?_) (compressInv_init rep start hcur)
    (fun j y _ hy heq m hm => ?_)
  · obtain ⟨u, ⟨hk, hroot, hagree, hlen, hdata, hkeep, hxcur, hext, hfield, hnodes⟩⟩ := hx
    have hdst_x : x.ptr dst = some (addr rootFin) := (hkeep dst hdst_cur hdst_next).trans hdst
    have hpne : uf.parent u.val ≠ u.val := fun hself => by
      apply hne; simp only [pm_simps, hxcur, hdst_x]
      exact congrArg (some ∘ addr)
        (Fin.ext ((Batteries.UnionFind.rootD_eq_self.mpr hself).symm.trans hroot))
    let p : Fin n := ⟨uf.parent u.val, parent_lt_n rep.size_eq u⟩
    have hstep_eq := findSteps_step_eq rep.size_eq u hpne
    have hpos := UnionFind.findSteps_pos uf ⟨p.val, rep.size_eq.symm ▸ p.isLt⟩
    obtain ⟨recU, hrecU, hrecU_par, _⟩ := hnodes u
    have hrecU_par' : recU.ptr Field.parent = some (addr p) := by
      simpa only [lt_irrefl, ↓reduceIte] using hrecU_par
    have hderef : x.deref cur = some recU := by rw [State.deref_of_ptr hxcur, hrecU]
    pm_exec [hderef, hrecU_par', hdst_x, Function.update_of_ne hdst_next]
    have hmod_heap : (((x.setPtr next (some (addr p))).modify cur fun r =>
        { r with ptr := Function.update r.ptr Field.parent (some (addr rootFin)) }).setPtr
        cur (some (addr p))).heap =
        x.heap.modify (addr u) fun r =>
          { r with ptr := Function.update r.ptr Field.parent (some (addr rootFin)) } := by
      rw [State.heap_setPtr, State.heap_modify (a := addr u) _ (by simp [State.ptr_setPtr, hxcur]),
        State.heap_setPtr]
    refine ⟨by omega, UnionFind.findSteps uf ⟨p.val, rep.size_eq.symm ▸ p.isLt⟩ - 1,
      by dsimp only [p] at hpos ⊢; omega,
      p, ⟨rfl, (Batteries.UnionFind.rootD_parent uf u.val).trans hroot,
      fun _ hj => compress_step_agree rep.size_eq hpne hagree hj,
      by rw [hmod_heap]; simp [hlen], by simp [State.data_setPtr, State.data_modify, hdata],
      fun r hrc hrn => by simp [State.ptr_setPtr, State.ptr_modify, hrc, hrn, hkeep r hrc hrn],
      by simp [State.ptr_setPtr], fun a ha => ?_, fun a f => ?_, ?_⟩⟩
    · rw [hmod_heap, getElem?_modify_eq, ite_eq_right (fun h => ha u h)]; exact hext a ha
    · rw [hmod_heap, getElem?_modify_eq]
      split_ifs <;> simp [Option.map_map, Function.comp_def, hfield a f]
    · rw [hmod_heap]
      exact compress_step_nodes rep.injective rep.size_eq hufFinal_sz hroot hpne hagree hnodes
  · obtain ⟨u, ⟨_, _, hagree, hlen, hdata, hkeep, hycur, hext, hfield, hnodes⟩⟩ := hy
    have hdst_y : y.ptr dst = some (addr rootFin) := (hkeep dst hdst_cur hdst_next).trans hdst
    simp only [pm_simps, hycur, hdst_y, Option.some.injEq] at heq
    obtain rfl : u = rootFin := rep.injective heq
    have hrep' := compress_exit_rep rep.injective rep.size_eq hufFinal_sz rootFin
      (Batteries.UnionFind.parent_rootD uf start.val) hagree
      (fun i => by simp only [ufFinal, UnionFind.compressWithSteps_forest, UnionFind.find_rank])
      hnodes
    dsimp only [start'] at hm ⊢
    exact ⟨by omega, hrep', hlen, hext, hfield, hkeep, hdata⟩

/-- Two-pass full path-compressing `findCode src dst`: finds the root of `start` (`s.ptr src =
some (addr start)`), writes it to `dst`, compresses the entire path identically to
`UnionFind.compressWithSteps uf start'`, allocates zero records, and preserves all ranks, payloads,
data registers, external heap records, and pointer registers outside `{cur, next, dst}` in at most
`9 * UnionFind.findSteps uf start' - 3` instructions. -/
theorem findCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf)
    (start : Fin n) (src dst : Fin (layout extra regs).ptrRegs)
    (hsrc_cur : src ≠ cur) (hsrc_next : src ≠ next)
    (hdst_cur : dst ≠ cur) (hdst_next : dst ≠ next) (hdst_src : dst ≠ src)
    (hsrc : s.ptr src = some (addr start)) :
    let start' : Fin uf.size := ⟨start.val, rep.size_eq.symm ▸ start.isLt⟩
    let rootFin : Fin n := ⟨uf.rootD start.val, by
      have hsz := rep.size_eq
      have := Batteries.UnionFind.rootD_lt.mpr (show start.val < uf.size by omega)
      omega⟩
    ∃ y, ExecWithin (findCode (extra := extra) (regs := regs) src dst) s y
        (9 * UnionFind.findSteps uf start' - 3) ∧
      RepresentsForest y.heap addr (UnionFind.compressWithSteps uf start').forest ∧
      y.ptr dst = some (addr rootFin) ∧
      y.heap.length = s.heap.length ∧
      (∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → y.heap[a]? = s.heap[a]?) ∧
      (∀ (a : ℕ) (f : Fin (layout extra regs).dataFields),
        (y.heap[a]?).map (fun r => r.data f) = (s.heap[a]?).map (fun r => r.data f)) ∧
      (∀ r, r ≠ cur → r ≠ next → r ≠ dst → y.ptr r = s.ptr r) ∧
      y.data = s.data := by
  intro start' rootFin
  have hpos := UnionFind.findSteps_pos uf start'
  obtain ⟨recS, hrecS, hrecS_par, _⟩ := rep.node start
  refine WP.exists_execWithin (c := findCode src dst) (x := s) ?_
  pm_exec [findCode, hsrc, hrecS, hrecS_par]
  refine WP.call (findRootLoop_exec ((s.setPtr cur (some (addr start))).setPtr next
    (some (addr ⟨uf.parent start.val, parent_lt_n rep.size_eq start⟩))) addr uf rep start
    (by simp [State.ptr_setPtr]) (by simp [State.ptr_setPtr])) ?_
  intro s₁ ⟨hheap₁, hcur₁, hkeep₁, hdata₁⟩ m₁ hm₁
  have hheap₁' : s₁.heap = s.heap := hheap₁
  have hsrc₁ : s₁.ptr src = some (addr start) := by
    rw [hkeep₁ src hsrc_cur hsrc_next]
    simp [State.ptr_setPtr, hsrc_cur, hsrc_next, hsrc]
  pm_exec [hcur₁, hsrc₁, Function.update_of_ne hdst_src.symm]
  refine WP.call (compressLoop_exec ((s₁.setPtr dst (some (addr ⟨uf.rootD start.val,
    rootD_lt_n rep.size_eq start⟩))).setPtr cur (some (addr start))) addr uf (hheap₁'.symm ▸ rep)
    start dst hdst_cur hdst_next (by simp [State.ptr_setPtr])
    (by simp [State.ptr_setPtr, hdst_cur])) ?_
  intro y ⟨hrep₂, hlen₂, hext₂, hfield₂, hkeep₂, hdata₂⟩ m₂ hm₂
  dsimp only [start'] at hpos hm₁ hm₂ ⊢
  refine ⟨by omega, hrep₂,
    by rw [hkeep₂ dst hdst_cur hdst_next]; simp [State.ptr_setPtr, hdst_cur, rootFin],
    by rw [hlen₂]; simp only [State.heap_setPtr, hheap₁'],
    fun a ha => (hext₂ a ha).trans (by simp only [State.heap_setPtr, hheap₁']),
    fun a f => (hfield₂ a f).trans (by simp only [State.heap_setPtr, hheap₁']),
    fun r hrc hrn hrd => ?_, hdata₂.trans hdata₁⟩
  rw [hkeep₂ r hrc hrn]
  simp only [State.ptr_setPtr, Function.update_of_ne hrc, Function.update_of_ne hrd]
  rw [hkeep₁ r hrc hrn]
  simp [State.ptr_setPtr, hrc, hrn]

/-! ## `same`, `link`, `union`, and unified `disjointSetCode` specifications -/

/-- Shared two-find prefix (`findCode argX root1` followed by `findCode argY root2`) used by both
`sameCode_exec` and `unionCode_exec`. -/
private theorem findPair_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (x y : Fin n) (hx : s.ptr argX = some (addr x)) (hy : s.ptr argY = some (addr y)) :
    let x' : Fin ufs.uf.size := ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩
    let c₁ := UnionFind.compressWithSteps ufs.uf x'
    let hsz₁ : c₁.forest.size = n := (UnionFind.compressWithSteps_size ufs.uf x').trans ufs.size_eq
    let y' : Fin c₁.forest.size := ⟨y.val, hsz₁.symm ▸ y.isLt⟩
    let c₂ := UnionFind.compressWithSteps c₁.forest y'
    ∃ s₁ s₂,
      ExecWithin (findCode (extra := extra) (regs := regs) argX root1) s s₁
        (9 * UnionFind.findSteps ufs.uf x' - 3) ∧
      ExecWithin (findCode (extra := extra) (regs := regs) argY root2) s₁ s₂
        (9 * UnionFind.findSteps c₁.forest y' - 3) ∧
      RepresentsForest s₂.heap addr c₂.forest ∧
      s₂.ptr root1 = some (addr ⟨ufs.uf.rootD x.val, rootD_lt_n ufs.size_eq x⟩) ∧
      s₂.ptr root2 = some (addr ⟨c₁.forest.rootD y.val, rootD_lt_n hsz₁ y⟩) ∧
      s₂.heap.length = s.heap.length ∧
      (∀ a : ℕ, (∀ i : Fin n, addr i ≠ a) → s₂.heap[a]? = s.heap[a]?) ∧
      (∀ (a : ℕ) (f : Fin (layout extra regs).dataFields),
        (s₂.heap[a]?).map (fun r => r.data f) = (s.heap[a]?).map (fun r => r.data f)) ∧
      s₂.data = s.data := by
  intro x' c₁ hsz₁ y' c₂
  obtain ⟨s₁, he₁, hrep₁, hr1₁, hlen₁, hext₁, hfield₁, hkeep₁, hdata₁⟩ :=
    findCode_exec s addr ufs.uf rep x argX root1
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) hx
  have hy₁ : s₁.ptr argY = some (addr y) :=
    (hkeep₁ argY (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp))).trans hy
  obtain ⟨s₂, he₂, hrep₂, hr2₂, hlen₂, hext₂, hfield₂, hkeep₂, hdata₂⟩ :=
    findCode_exec s₁ addr c₁.forest hrep₁ y argY root2
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp)) hy₁
  have hr1₂ : s₂.ptr root1 = some (addr ⟨ufs.uf.rootD x.val, rootD_lt_n ufs.size_eq x⟩) :=
    (hkeep₂ root1 (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp))).trans hr1₁
  exact ⟨s₁, s₂, he₁, he₂, hrep₂, hr1₂, hr2₂, hlen₂.trans hlen₁,
    fun a ha => (hext₂ a ha).trans (hext₁ a ha),
    fun a f => (hfield₂ a f).trans (hfield₁ a f), hdata₂.trans hdata₁⟩

/-- Structured execution of `sameCode`: compresses paths from `argX` and `argY`, writes `1` to
`tagAns` iff their canonical roots coincide and `0` otherwise, in at most
`9 * (UnionFind.step ufs (.same x y)).trace - 3` instructions. -/
theorem sameCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (x y : Fin n) (hx : s.ptr argX = some (addr x)) (hy : s.ptr argY = some (addr y)) :
    ∃ t, ExecWithin (sameCode (extra := extra) (regs := regs)) s t
        (9 * (UnionFind.step ufs (.same x y)).trace - 3) ∧
      DisjointSetOpResult addr s t
        (UnionFind.step ufs (.same x y)).state.uf
        (UnionFind.step ufs (.same x y)).answer := by
  let x' : Fin ufs.uf.size := ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩
  let c₁ := UnionFind.compressWithSteps ufs.uf x'
  have hsz₁ : c₁.forest.size = n := (UnionFind.compressWithSteps_size ufs.uf x').trans ufs.size_eq
  let y' : Fin c₁.forest.size := ⟨y.val, hsz₁.symm ▸ y.isLt⟩
  let c₂ := UnionFind.compressWithSteps c₁.forest y'
  have hpos₁ := UnionFind.findSteps_pos ufs.uf x'
  have hpos₂ := UnionFind.findSteps_pos c₁.forest y'
  have htrace : (UnionFind.step ufs (.same x y)).trace =
      UnionFind.findSteps ufs.uf x' + UnionFind.findSteps c₁.forest y' := rfl
  obtain ⟨s₁, s₂, ⟨m₁, hm₁, he₁⟩, ⟨m₂, hm₂, he₂⟩, hrep₂, hr1₂, hr2₂, hlen, hext, hfield, hdata⟩ :=
    findPair_exec s addr ufs rep x y hx hy
  have hroots_iff : s₂.ptr root1 = s₂.ptr root2 ↔ (c₁.root.val == c₂.root.val) = true := by
    rw [hr1₂, hr2₂, Option.some.injEq, rep.injective.eq_iff, Fin.ext_iff, beq_iff_eq,
      UnionFind.compressWithSteps_root ufs.uf x', UnionFind.compressWithSteps_root c₁.forest y']
  have htail : ∃ t, ExecWithin (pm[
      tagAns := WordRAM.Natural.Operation.zero tagAns tagAns;
      if root1 = root2 then [
        tagAns := WordRAM.Natural.Operation.maxSucc tagAns tagAns ] ] :
        Code model (layout extra regs)) s₂ t 3 ∧
      DisjointSetOpResult addr s t (UnionFind.step ufs (.same x y)).state.uf
        (UnionFind.step ufs (.same x y)).answer := by
    refine WP.exists_execWithin (x := s₂) ?_
    pm_exec [model]
    · rename_i heq
      have hans : (UnionFind.step ufs (.same x y)).answer = true := hroots_iff.mp heq
      exact ⟨by omega, hrep₂, by simp [hans], hlen,
        fun j => by simp [State.data_setData, hdata],
        fun a j => hfield a (Field.extraField j), hext⟩
    · rename_i hneq
      have hans : (UnionFind.step ufs (.same x y)).answer = false :=
        Bool.eq_false_iff.mpr (mt hroots_iff.mpr hneq)
      exact ⟨by omega, hrep₂, by simp [hans], hlen,
        fun j => by simp [State.data_setData, hdata],
        fun a j => hfield a (Field.extraField j), hext⟩
  obtain ⟨t, ⟨m₃, hm₃, he₃⟩, hres⟩ := htail
  dsimp only [x', y', c₁] at hpos₁ hpos₂ htrace hm₁ hm₂ ⊢
  exact ⟨t, ⟨m₁ + (m₂ + m₃), by omega, .seq he₁ (.seq he₂ he₃)⟩, hres⟩

private theorem rep_after_store_parent {n : ℕ} {heap : List (Record model (layout extra regs))}
    {addr : Fin n → ℕ} {uf uf' : Batteries.UnionFind}
    (rep : RepresentsForest heap addr uf) (hsz' : uf'.size = n) (child winner : Fin n)
    (hpar : ∀ i : Fin n, uf'.parent i.val = if i = child then winner.val else uf.parent i.val)
    (hrk : ∀ i : Fin n, uf'.rank i.val = uf.rank i.val) :
    RepresentsForest (heap.modify (addr child)
      (fun r => { r with ptr := Function.update r.ptr Field.parent (some (addr winner)) }))
      addr uf' := by
  refine ⟨hsz', rep.injective, fun i => ?_⟩
  obtain ⟨recI, hrecI, hrecI_par, hrecI_rk⟩ := rep.node i
  rw [getElem?_modify_eq]
  by_cases h : child = i
  · subst h
    refine ⟨{ recI with ptr := Function.update recI.ptr Field.parent (some (addr winner)) },
      by simp [hrecI], ?_, by rw [hrk child]; exact hrecI_rk⟩
    simp only [Function.update_self]
    congr 2; exact Fin.ext ((hpar child).trans (ite_eq_left rfl)).symm
  · have hne : addr child ≠ addr i := fun heq => h (rep.injective heq)
    refine ⟨recI, by simp [hne, hrecI], ?_, by rw [hrk i, hrecI_rk]⟩
    rw [hrecI_par]; congr 2; exact Fin.ext ((hpar i).trans (ite_eq_right (Ne.symm h))).symm

private theorem rep_after_tie_link {n : ℕ} {heap : List (Record model (layout extra regs))}
    {addr : Fin n → ℕ} {uf uf' : Batteries.UnionFind}
    (rep : RepresentsForest heap addr uf) (hsz' : uf'.size = n)
    (child winner : Fin n) (hne : child ≠ winner)
    (hpar : ∀ i : Fin n, uf'.parent i.val = if i = child then winner.val else uf.parent i.val)
    (hrk : ∀ i : Fin n, uf'.rank i.val =
      if i = winner then uf.rank winner.val + 1 else uf.rank i.val) :
    RepresentsForest ((heap.modify (addr child)
      (fun r => { r with ptr := Function.update r.ptr Field.parent (some (addr winner)) })).modify
      (addr winner) (fun r =>
        { r with data := Function.update r.data Field.rank (uf.rank winner.val + 1) }))
      addr uf' := by
  refine ⟨hsz', rep.injective, fun i => ?_⟩
  obtain ⟨recI, hrecI, hrecI_par, hrecI_rk⟩ := rep.node i
  rw [getElem?_modify_eq, getElem?_modify_eq]
  by_cases hiw : winner = i
  · subst hiw
    have hcw : addr child ≠ addr winner := fun h => hne (rep.injective h)
    refine ⟨{ recI with data := Function.update recI.data Field.rank (uf.rank winner.val + 1) },
      by simp [hcw, hrecI], ?_, by simp [hrk winner]⟩
    rw [hrecI_par]; congr 2; exact Fin.ext ((hpar winner).trans (ite_eq_right hne.symm)).symm
  · have hwi : addr winner ≠ addr i := fun h => hiw (rep.injective h)
    rw [ite_eq_right hwi]
    by_cases hic : child = i
    · subst hic
      refine ⟨{ recI with ptr := Function.update recI.ptr Field.parent (some (addr winner)) },
        by simp [hrecI], ?_, by rw [hrk child, ite_eq_right hne]; exact hrecI_rk⟩
      simp only [Function.update_self]
      congr 2; exact Fin.ext ((hpar child).trans (ite_eq_left rfl)).symm
    · have hci : addr child ≠ addr i := fun h => hic (rep.injective h)
      refine ⟨recI, by simp [hci, hrecI], ?_,
        by rw [hrk i, ite_eq_right (Ne.symm hiw), hrecI_rk]⟩
      rw [hrecI_par]; congr 2; exact Fin.ext ((hpar i).trans (ite_eq_right (Ne.symm hic))).symm

/-- Shared `DisjointSetOpResult` assembly for the two asymmetric branches of `linkCode`
(`rank[ry] < rank[rx]` and `rank[rx] < rank[ry]`), which both modify one parent pointer and write
`tagAns := 1`. -/
private theorem link_storeParent_res {n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf uf' : Batteries.UnionFind}
    (rep : RepresentsForest s.heap addr uf) (hsz' : uf'.size = n)
    {child parent : Fin n} {rChild : Fin (layout extra regs).ptrRegs}
    (hrChild : s.ptr rChild = some (addr child)) {v1 v2 : ℕ} {ans : Bool} (hans : ans = true)
    (hpar : ∀ i : Fin n, uf'.parent i.val = if i = child then parent.val else uf.parent i.val)
    (hrk : ∀ i : Fin n, uf'.rank i.val = uf.rank i.val) :
    let t := ((((s.setData tagAns 0).setData rk1 v1).setData rk2 v2).modify rChild fun r =>
      { r with ptr := Function.update r.ptr Field.parent (some (addr parent)) }).setData tagAns
        (max 0 0 + 1)
    DisjointSetOpResult addr s t uf' ans := by
  intro t
  have hhm : t.heap = s.heap.modify (addr child) fun r =>
      { r with ptr := Function.update r.ptr Field.parent (some (addr parent)) } := by
    dsimp only [t]
    rw [State.heap_setData,
      State.heap_modify (a := addr child) _ (by simp [State.ptr_setData, hrChild])]
    rfl
  refine ⟨by rw [hhm]; exact rep_after_store_parent rep hsz' child parent hpar hrk,
    by simp [t, hans], by rw [hhm]; simp,
    fun j => by simp [t, State.data_setData, clientData_ne_rk2 j],
    fun a j => by rw [hhm, getElem?_modify_eq]; split_ifs <;>
      simp [Option.map_map, Function.comp_def],
    fun a ha => by rw [hhm, getElem?_modify_eq, ite_eq_right (fun h => ha child h)]⟩

/-- `DisjointSetOpResult` assembly for the rank-tie branch of `linkCode` (`rank[rx] = rank[ry]`),
which redirects `rx.parent ← ry`, increments `ry.rank`, and writes `tagAns := 1`. -/
private theorem link_tie_res {n : ℕ} {s : State model (layout extra regs)}
    {addr : Fin n → ℕ} {uf uf' : Batteries.UnionFind}
    (rep : RepresentsForest s.heap addr uf) (hsz' : uf'.size = n)
    {rx ry : Fin n} (hxy : rx ≠ ry)
    (hr1 : s.ptr root1 = some (addr rx)) (hr2 : s.ptr root2 = some (addr ry))
    {ans : Bool} (hans : ans = true)
    (hpar : ∀ i : Fin n, uf'.parent i.val = if i = rx then ry.val else uf.parent i.val)
    (hrk : ∀ i : Fin n, uf'.rank i.val = if i = ry then uf.rank ry.val + 1 else uf.rank i.val) :
    let t := ((((((s.setData tagAns 0).setData rk1 (uf.rank rx.val)).setData rk2
      (uf.rank ry.val)).modify root1 fun r =>
        { r with ptr := Function.update r.ptr Field.parent (some (addr ry)) }).setData rk2
      (max (uf.rank ry.val) (uf.rank ry.val) + 1)).modify root2 fun r =>
        { r with data := (Function.update r.data Field.rank
            (max (uf.rank ry.val) (uf.rank ry.val) + 1)) }).setData tagAns (max 0 0 + 1)
    DisjointSetOpResult addr s t uf' ans := by
  intro t
  have hhm : t.heap = (s.heap.modify (addr rx) fun r =>
      { r with ptr := Function.update r.ptr Field.parent (some (addr ry)) }).modify (addr ry)
      fun r => { r with data := Function.update r.data Field.rank (uf.rank ry.val + 1) } := by
    dsimp only [t]
    rw [State.heap_setData,
      State.heap_modify (a := addr ry) _ (by simp [State.ptr_setData, State.ptr_modify, hr2]),
      State.heap_setData, State.heap_modify (a := addr rx) _ (by simp [State.ptr_setData, hr1]),
      max_self]
    rfl
  refine ⟨by rw [hhm]; exact rep_after_tie_link rep hsz' rx ry hxy hpar hrk,
    by simp [t, hans], by rw [hhm]; simp,
    fun j => by simp [t, State.data_setData, clientData_ne_rk2 j],
    fun a j => by simp only [hhm, getElem?_modify_eq]; split_ifs <;>
      simp [Option.map_map, Function.comp_def],
    fun a ha => by simp only [hhm, getElem?_modify_eq, ite_eq_right (fun h => ha ry h),
      ite_eq_right (fun h => ha rx h)]⟩

/-- Structured execution of `linkCode`: merges two root handles `root1` (`rx`) and `root2` (`ry`)
matching `Batteries.UnionFind.link` identically, setting `tagAns := 1` iff `rx ≠ ry`, in at most
`13` instructions. -/
theorem linkCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (uf : Batteries.UnionFind) (rep : RepresentsForest s.heap addr uf)
    (rx ry : Fin n) (hry_root : uf.parent ry.val = ry.val)
    (hr1 : s.ptr root1 = some (addr rx)) (hr2 : s.ptr root2 = some (addr ry)) :
    let rx' : Fin uf.size := ⟨rx.val, rep.size_eq.symm ▸ rx.isLt⟩
    let ry' : Fin uf.size := ⟨ry.val, rep.size_eq.symm ▸ ry.isLt⟩
    ∃ t, ExecWithin (linkCode (extra := extra) (regs := regs)) s t 13 ∧
      DisjointSetOpResult addr s t (uf.link rx' ry' hry_root) (rx.val != ry.val) := by
  intro rx' ry'
  have hsz' : (uf.link rx' ry' hry_root).size = n :=
    Batteries.UnionFind.linkAux_size.trans rep.size_eq
  obtain ⟨rec1, hrec1, _, hrec1_rk⟩ := rep.node rx
  obtain ⟨rec2, hrec2, _, hrec2_rk⟩ := rep.node ry
  have hderef1 : s.deref root1 = some rec1 := by rw [State.deref_of_ptr hr1, hrec1]
  have hderef2 : s.deref root2 = some rec2 := by rw [State.deref_of_ptr hr2, hrec2]
  have h01 : tagAns (extra := extra) (regs := regs) ≠ rk1 := tagAns_ne_rk1
  have h02 : tagAns (extra := extra) (regs := regs) ≠ rk2 := tagAns_ne_rk2
  have h12 : rk1 (extra := extra) (regs := regs) ≠ rk2 := rk1_ne_rk2
  refine WP.exists_execWithin (c := linkCode) (x := s) (T := 13) ?_
  pm_exec [linkCode, hr1, hr2, hderef1, hderef2, hrec1_rk, hrec2_rk, model, h01, h02, h12]
  · rename_i heq
    have hxy : rx.val = ry.val := congrArg Fin.val (rep.injective (Option.some.inj heq))
    exact ⟨by omega, by rw [UnionFind.link_self uf hry_root hxy]; exact rep, by simp [hxy], rfl,
      fun j => by simp [State.data_setData], fun _ _ => rfl, fun _ _ => rfl⟩
  · rename_i hneq hlt_dec
    have hne : rx.val ≠ ry.val := fun h => hneq (congrArg (some ∘ addr) (Fin.ext h))
    have hlt : uf.rank ry.val < uf.rank rx.val := of_decide_eq_true hlt_dec
    exact ⟨by omega, link_storeParent_res rep hsz' hr2 (by simp [hne])
      (fun i => by rw [Batteries.UnionFind.parent_link hry_root]; dsimp only [rx', ry']
                   simp [hne, hlt, Fin.ext_iff, eq_comm])
      (fun i => by rw [UnionFind.rank_link]; dsimp only [rx', ry']; simp [Nat.ne_of_gt hlt])⟩
  · rename_i hneq _ hlt_dec
    have hne : rx.val ≠ ry.val := fun h => hneq (congrArg (some ∘ addr) (Fin.ext h))
    have hlt : uf.rank rx.val < uf.rank ry.val := of_decide_eq_true hlt_dec
    exact ⟨by omega, link_storeParent_res rep hsz' hr1 (by simp [hne])
      (fun i => by rw [Batteries.UnionFind.parent_link hry_root]; dsimp only [rx', ry']
                   simp [hne, Nat.not_lt_of_gt hlt, Fin.ext_iff, eq_comm])
      (fun i => by rw [UnionFind.rank_link]; dsimp only [rx', ry']; simp [Nat.ne_of_lt hlt])⟩
  · rename_i hneq hge1_dec hge2_dec
    have hxy : rx ≠ ry := fun h => hneq (congrArg (some ∘ addr) h)
    have hne : rx.val ≠ ry.val := fun h => hxy (Fin.ext h)
    have hge1 : ¬uf.rank ry.val < uf.rank rx.val := by simpa using hge1_dec
    have hge2 : ¬uf.rank rx.val < uf.rank ry.val := by simpa using hge2_dec
    have hreq : uf.rank rx.val = uf.rank ry.val := by omega
    exact ⟨by omega, link_tie_res rep hsz' hxy hr1 hr2 (by simp [hne])
      (fun i => by rw [Batteries.UnionFind.parent_link hry_root]; dsimp only [rx', ry']
                   simp [hne, hge1, Fin.ext_iff, eq_comm])
      (fun i => by rw [UnionFind.rank_link]; dsimp only [rx', ry']
                   simp [hne, hreq, Fin.ext_iff, eq_comm])⟩

/-- Structured execution of `unionCode`: runs two-pass path compression on `argX` and `argY` and
links their roots by rank matching `UnionFind.step ufs (.union x y)` identically, in at most
`9 * (UnionFind.step ufs (.union x y)).trace - 2` instructions. -/
theorem unionCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (x y : Fin n) (hx : s.ptr argX = some (addr x)) (hy : s.ptr argY = some (addr y)) :
    ∃ t, ExecWithin (unionCode (extra := extra) (regs := regs)) s t
        (9 * (UnionFind.step ufs (.union x y)).trace - 2) ∧
      DisjointSetOpResult addr s t
        (UnionFind.step ufs (.union x y)).state.uf
        (UnionFind.step ufs (.union x y)).answer := by
  let x' : Fin ufs.uf.size := ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩
  let c₁ := UnionFind.compressWithSteps ufs.uf x'
  have hsz₁ : c₁.forest.size = n := (UnionFind.compressWithSteps_size ufs.uf x').trans ufs.size_eq
  let y' : Fin c₁.forest.size := ⟨y.val, hsz₁.symm ▸ y.isLt⟩
  let c₂ := UnionFind.compressWithSteps c₁.forest y'
  have hpos₁ := UnionFind.findSteps_pos ufs.uf x'
  have hpos₂ := UnionFind.findSteps_pos c₁.forest y'
  have htrace : (UnionFind.step ufs (.union x y)).trace =
      UnionFind.findSteps ufs.uf x' + UnionFind.findSteps c₁.forest y' + 1 := rfl
  obtain ⟨s₁, s₂, ⟨m₁, hm₁, he₁⟩, ⟨m₂, hm₂, he₂⟩, hrep₂, hr1₂, hr2₂, hlen, hext, hfield, hdata⟩ :=
    findPair_exec s addr ufs rep x y hx hy
  let rxFin : Fin n := ⟨ufs.uf.rootD x.val, rootD_lt_n ufs.size_eq x⟩
  let ryFin : Fin n := ⟨c₁.forest.rootD y.val, rootD_lt_n hsz₁ y⟩
  have hry_root : c₂.forest.parent ryFin.val = ryFin.val := by
    rw [← Batteries.UnionFind.rootD_eq_self, UnionFind.rootD_compressWithSteps]
    exact Batteries.UnionFind.rootD_rootD
  obtain ⟨t, ⟨m₃, hm₃, he₃⟩, hres₃⟩ :=
    linkCode_exec s₂ addr c₂.forest hrep₂ rxFin ryFin hry_root hr1₂ hr2₂
  have hrx_eq : c₁.root.val = rxFin.val := UnionFind.compressWithSteps_root ufs.uf x'
  have hry_eq : c₂.root.val = ryFin.val := UnionFind.compressWithSteps_root c₁.forest y'
  have huf_eq : (UnionFind.step ufs (.union x y)).state.uf =
      c₂.forest.link ⟨rxFin.val, hrep₂.size_eq.symm ▸ rxFin.isLt⟩
        ⟨ryFin.val, hrep₂.size_eq.symm ▸ ryFin.isLt⟩ hry_root := by
    unfold UnionFind.step; dsimp only; congr 1
    · exact Fin.ext hrx_eq
    · exact Fin.ext hry_eq
  have hans_eq : (UnionFind.step ufs (.union x y)).answer = (rxFin.val != ryFin.val) := by
    change (c₁.root.val != c₂.root.val) = (rxFin.val != ryFin.val)
    rw [hrx_eq, hry_eq]
  dsimp only [x', y', c₁] at hpos₁ hpos₂ htrace hm₁ hm₂ ⊢
  exact ⟨t, ⟨m₁ + (m₂ + m₃), by omega, .seq he₁ (.seq he₂ he₃)⟩,
    huf_eq ▸ hres₃.rep, hans_eq ▸ hres₃.answer, hres₃.size.trans hlen,
    fun j => (hres₃.clientData j).trans (by rw [hdata]),
    fun a j => (hres₃.payload a j).trans (hfield a _),
    fun a ha => (hres₃.external a ha).trans (hext a ha)⟩

/-- Structured execution of the unified dispatcher `disjointSetCode` for any `op : PMOp n`,
taking at most `9 * (UnionFind.step ufs op.toOp).trace` instructions with zero additive overhead. -/
theorem disjointSetCode_exec {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (op : PMOp n) (hx : s.ptr argX = some (addr op.argX))
    (hy : s.ptr argY = some (addr op.argY)) (htag : s.data tagAns = op.tag) :
    ∃ t, ExecWithin (disjointSetCode (extra := extra) (regs := regs)) s t
        (9 * (UnionFind.step ufs op.toOp).trace) ∧
      DisjointSetOpResult addr s t
        (UnionFind.step ufs op.toOp).state.uf (op.answer ufs) := by
  cases op with
  | same x y =>
    have hpos : 0 < (UnionFind.step ufs (.same x y)).trace := by
      have h1 := UnionFind.findSteps_pos ufs.uf ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩
      change 0 < UnionFind.findSteps ufs.uf ⟨x.val, ufs.size_eq.symm ▸ x.isLt⟩ + _
      omega
    refine WP.exists_execWithin (c := disjointSetCode) (x := s) ?_
    refine WP.seq (Cslib.PointerMachine.WP.op ?_)
    refine WP.branch_neg (by
      simp only [Test.Holds, model, Op.effect, Op.instr, Instr.effect,
        State.data_setData, Function.update_of_ne tagAns_ne_rk1, Function.update_self,
        decide_eq_true_eq, not_lt, Nat.le_zero]
      exact htag) ?_
    refine WP.call (sameCode_exec (s.setData rk1 0) addr ufs rep x y hx hy) ?_
    intro t hres m hm
    exact ⟨by change m + 2 + 1 ≤ 9 * (UnionFind.step ufs (.same x y)).trace; omega,
      hres.rep, hres.answer, hres.size,
      fun j => (hres.clientData j).trans (by simp [State.data_setData]),
      hres.payload, hres.external⟩
  | union x y =>
    have hpos : 0 < (UnionFind.step ufs (.union x y)).trace := Nat.succ_pos _
    refine WP.exists_execWithin (c := disjointSetCode) (x := s) ?_
    refine WP.seq (Cslib.PointerMachine.WP.op ?_)
    refine WP.branch_pos (by
      simp only [Test.Holds, model, Op.effect, Op.instr, Instr.effect,
        State.data_setData, Function.update_of_ne tagAns_ne_rk1, Function.update_self,
        decide_eq_true_eq]
      rw [htag]; exact Nat.zero_lt_one) ?_
    refine WP.call (unionCode_exec (s.setData rk1 0) addr ufs rep x y hx hy) ?_
    intro t hres m hm
    exact ⟨by change m + 1 + 1 ≤ 9 * (UnionFind.step ufs (.union x y)).trace; omega,
      hres.rep, hres.answer, hres.size,
      fun j => (hres.clientData j).trans (by simp [State.data_setData]),
      hres.payload, hres.external⟩

/-- Assembled halting execution of `disjointSetCode.program` for any `op : PMOp n`, halting in at
most `9 * (UnionFind.step ufs op.toOp).trace + 1` flat pointer-machine instructions. -/
theorem disjointSetCode_executes {n : ℕ} (s : State model (layout extra regs))
    (addr : Fin n → ℕ) (ufs : UnionFind.State n) (rep : RepresentsForest s.heap addr ufs.uf)
    (op : PMOp n) (hx : s.ptr argX = some (addr op.argX))
    (hy : s.ptr argY = some (addr op.argY)) (htag : s.data tagAns = op.tag) (hpc : s.pc = 0) :
    ∃ (t : State model (layout extra regs)) (time : ℕ),
      time ≤ 9 * (UnionFind.step ufs op.toOp).trace + 1 ∧
      Cslib.PointerMachine.Executes (disjointSetCode (extra := extra) (regs := regs)).program
        s t time ∧
      DisjointSetOpResult addr s t
        (UnionFind.step ufs op.toOp).state.uf (op.answer ufs) := by
  obtain ⟨y, hexec, hres⟩ := disjointSetCode_exec s addr ufs rep op hx hy htag
  obtain ⟨time, htime, hhalt⟩ := Cslib.PointerMachine.ExecWithin.executes hexec hpc
  exact ⟨{ y with pc := disjointSetCode.size }, time, htime, hhalt,
    ⟨hres.rep, hres.answer, hres.size, hres.clientData, hres.payload, hres.external⟩⟩

end Cslib.DataStructure.DisjointSet.PointerMachine
