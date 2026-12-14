/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PointerMachine.Assemble
public import CslibFrontier.Computability.PointerMachine.WordRAM.NaturalSimulation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.PointerMachine.SymbolicExec
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# Natural merge sort on the pointer machine

The input is a null-terminated singly linked list with one key per record. Each pass
cuts consecutive nondecreasing runs and merges adjacent pairs by relinking their nodes.
When one run is exhausted, the remaining suffix is spliced in one operation on the output link.
The first pair starts the output list, so later appends can write directly to its tail.
Ties go to the earlier run. The program stops after a pass finds only one run, and
returns the head in the original register. It uses no allocation or scalar arithmetic.

## Main definitions

* `layout`, `head`: the fixed list layout and input and output register.
* `code`: the sorter, parameterized by a key comparison supplied by the machine model.
* `Segment`: the representation of an allocated linked list segment.
* `instructionBound`: the instruction budget including the final halt.

## Main results

* `executes_sort`: any prepared null-terminated chain with distinct addresses sorts
  stably within the instruction budget and retains its keys and allocated records.
* `wordRAM_executes_sort`: the compiled natural-key sorter has the same output and
  a sevenfold instruction bound.
* `heap_length_eq`: structured executions preserve the number of allocated records.

The proof counts maximal nondecreasing runs. A pass produces at most half as many
runs, rounded up. Its time bound charges separately for scanning the input and for
joining consecutive sorted runs.
-/

public section

namespace Cslib.Algorithms.PointerMachine.MergeSort

open Cslib.PointerMachine

/-- Pointer registers, two key registers, and one successor and key field per record. -/
@[expose, reducible] def layout : Layout := ⟨12, 2, 1, 1⟩

/-- The list head at entry and after sorting. -/
abbrev head : Fin layout.ptrRegs := 0

private abbrev nil : Fin 12 := 1
private abbrev pending : Fin 12 := 2
private abbrev left : Fin 12 := 3
private abbrev right : Fin 12 := 4
private abbrev result : Fin 12 := 5
private abbrev tail : Fin 12 := 6
private abbrev last : Fin 12 := 7
private abbrev probe : Fin 12 := 8
private abbrev merged : Fin 12 := 9
private abbrev leftLast : Fin 12 := 10
private abbrev rightLast : Fin 12 := 11

attribute [local pm_simps] layout head nil pending left right result tail last probe merged
  leftLast rightLast

variable {M : Model}

local infixr:70 " ▷ " => Program.Code.seq

private def move (dst src : Fin layout.ptrRegs) : Code M layout :=
  .op (.movePtr dst src)

private def clear (r : Fin layout.ptrRegs) : Code M layout := .op (.null r)

private def readNext (dst src : Fin layout.ptrRegs) : Code M layout :=
  .op (.loadPtr dst 0 src)

private def writeNext (dst src : Fin layout.ptrRegs) : Code M layout :=
  .op (.storePtr 0 dst src)

private def compareHeads (leftPtr rightPtr : Fin layout.ptrRegs) : Code M layout :=
  .op (.loadData 0 0 rightPtr) ▷ .op (.loadData 1 0 leftPtr)

private def scanBody (lt : M.Test) (runTail : Fin layout.ptrRegs) : Code M layout :=
  compareHeads runTail probe ▷ .branch (.data lt 0 1) (clear probe)
      (move runTail probe ▷ readNext pending runTail ▷ move probe pending)

private def runScan (lt : M.Test) (runTail : Fin layout.ptrRegs) : Code M layout :=
  .loopUntil (.ptrEq probe nil) (scanBody lt runTail)

-- Isolate the run starting at pending, saving its tail and advancing pending past it.
private def cutRun (lt : M.Test) (runTail : Fin layout.ptrRegs) : Code M layout :=
  move runTail pending ▷ readNext pending runTail ▷ move probe pending ▷
  runScan lt runTail ▷ writeNext runTail nil

private def startOutput (first final : Fin layout.ptrRegs) : Code M layout :=
  move result first ▷ move tail final

private def appendRun (first final : Fin layout.ptrRegs) : Code M layout :=
  writeNext tail first ▷ move tail final

private def takeHead (src : Fin layout.ptrRegs) : Code M layout :=
  move last src ▷ readNext src src

-- Save the successor before attaching the chosen node to the output.
private def emit (attach : Fin layout.ptrRegs → Fin layout.ptrRegs → Code M layout)
    (src : Fin layout.ptrRegs) : Code M layout :=
  takeHead src ▷ attach last last

private def emitLeast (lt : M.Test)
    (attach : Fin layout.ptrRegs → Fin layout.ptrRegs → Code M layout) : Code M layout :=
  compareHeads left right ▷ .branch (.data lt 0 1) (emit attach right) (emit attach left)

private def mergeRuns (lt : M.Test) : Code M layout :=
  .loopUntil (.ptrEq left nil)
    (.branch (.ptrEq right nil)
      (appendRun left leftLast ▷ clear left)
      (emitLeast lt appendRun)) ▷
  .branch (.ptrEq right nil) .skip (appendRun right rightLast)

private def finishPair (lt : M.Test) (first : Bool) : Code M layout :=
  (if first then emitLeast lt startOutput else .skip) ▷ mergeRuns lt

-- The first pair starts an output list. Later pairs use its existing tail.
private def mergePair (lt : M.Test) (first : Bool) : Code M layout :=
  move left pending ▷ cutRun lt leftLast ▷ move right pending ▷
  .branch (.ptrEq right nil)
    ((if first then startOutput else appendRun) left leftLast)
    (move merged right ▷ cutRun lt rightLast ▷ finishPair lt first)

private def mergeTail (lt : M.Test) : Code M layout :=
  .loopUntil (.ptrEq pending nil) (mergePair lt false)

private def mergePass (lt : M.Test) : Code M layout :=
  move pending head ▷ clear merged ▷ mergePair lt true ▷
  mergeTail lt ▷ move head result

/-- Stably sort a singly linked list in place. The predicate `lt` tests strict key order. -/
def code (lt : M.Test) : Code M layout :=
  clear nil ▷ move merged head ▷ .loopUntil (.ptrEq merged nil) (mergePass lt)

/-- Every execution keeps the original number of records. -/
theorem heap_length_eq {lt : M.Test} {x y : State M layout} {t : ℕ}
    (h : Exec (code lt) x y t) : y.heap.length = x.heap.length :=
  ExecWithin.length_eq h.within (by pm_frame)

private theorem runScan_keepsHeap (lt : M.Test) (runTail : Fin layout.ptrRegs) :
    (runScan (M := M) lt runTail).KeepsHeap := by
  simp [runScan, scanBody, compareHeads, clear, move, readNext, Op.writesHeap]

private theorem runScan_ptrDests (lt : M.Test) (runTail : Fin layout.ptrRegs) :
    (runScan (M := M) lt runTail).ptrDests ⊆ [runTail, pending, probe] := by
  simp [runScan, scanBody, compareHeads, clear, move, readNext, Op.ptrDest, List.subset_def]

private theorem cutRun_ptrDests (lt : M.Test) (runTail : Fin layout.ptrRegs) :
    (cutRun (M := M) lt runTail).ptrDests ⊆ [runTail, pending, probe] := by
  simpa only [cutRun, Code.ptrDests_seq, move, readNext, writeNext, Code.ptrDests_op, Op.ptrDest,
    Option.toList_some, Option.toList_none, List.append_nil, List.cons_append, List.nil_append,
    List.cons_subset, List.mem_cons, true_or, or_true, true_and] using runScan_ptrDests lt runTail

private abbrev SortState (M : Model) := State M layout

/-- The key stored at an allocated list address. Outside the heap this returns the
model's undefined value. -/
@[expose] def key (x : State M layout) (a : ℕ) : M.Value :=
  ((x.heap[a]?).map (fun node => node.data 0)).getD M.undefined

private def next (x : SortState M) (a : ℕ) : Pointer :=
  (x.heap[a]?).bind (fun node => node.ptr 0)

private def front (xs : List ℕ) (endPtr : Pointer) : Pointer :=
  match xs with
  | [] => endPtr
  | a :: _ => some a

/-- Every node of the segment is allocated, and its link points to the next node or to
`endPtr` at the end. Pairwise distinct addresses are an independent input requirement. -/
def Segment (x : State M layout) : List ℕ → Pointer → Prop
  | [], _ => True
  | a :: xs, endPtr =>
      a < x.heap.length ∧ next x a = front xs endPtr ∧ Segment x xs endPtr

private theorem front_append (xs ys : List ℕ) (endPtr : Pointer) :
    front (xs ++ ys) endPtr = front xs (front ys endPtr) := by
  cases xs <;> rfl

private theorem front_null (xs : List ℕ) : front xs none = xs.head? := by
  cases xs <;> rfl

private theorem getLast_some {xs : List ℕ} (hn : xs ≠ []) : ∃ a, xs.getLast? = some a :=
  Option.ne_none_iff_exists'.mp (fun h => hn (List.getLast?_eq_none_iff.mp h))

private theorem last_mem {xs : List ℕ} {a : ℕ} (ha : xs.getLast? = some a) : a ∈ xs := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  simp

private theorem getElem?_of_lt {x : SortState M} {a : ℕ} (ha : a < x.heap.length) :
    x.heap[a]? = some ⟨fun _ => next x a, fun _ => key x a⟩ := by
  rw [List.getElem?_eq_getElem ha]
  congr 1
  rcases h : x.heap[a] with ⟨p, d⟩
  congr 1 <;> funext i <;> fin_cases i <;> simp [next, key, List.getElem?_eq_getElem ha, h]

private theorem segment_append {x : SortState M} {xs ys : List ℕ} {endPtr : Pointer} :
    Segment x (xs ++ ys) endPtr ↔ Segment x xs (front ys endPtr) ∧ Segment x ys endPtr := by
  induction xs with
  | nil => simp [Segment]
  | cons a xs ih =>
    simp only [List.cons_append, Segment, front_append, ih, and_assoc]

private theorem segment_congr {x y : SortState M} {xs : List ℕ} {endPtr : Pointer}
    (h : Segment x xs endPtr) (hlen : x.heap.length = y.heap.length)
    (hnext : ∀ a ∈ xs, next x a = next y a) : Segment y xs endPtr := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ha, hhead, htail⟩ := h
    exact ⟨hlen ▸ ha, (hnext a (by simp)).symm.trans hhead,
      ih htail (fun b hb => hnext b (by simp [hb]))⟩

private theorem segment_heap {x y : SortState M} {xs : List ℕ} {endPtr : Pointer}
    (h : Segment x xs endPtr) (hheap : x.heap = y.heap) : Segment y xs endPtr :=
  segment_congr h (congrArg List.length hheap) fun _ _ => by simp only [next, hheap]

@[local pm_simps] private theorem key_setPtr (x : SortState M) (r : Fin 12) (p : Pointer) :
    key (x.setPtr r p) = key x := rfl

@[local pm_simps] private theorem key_setData (x : SortState M) (s : Fin 2) (v : M.Value) :
    key (x.setData s v) = key x := rfl

@[local pm_simps] private theorem segment_setPtr (x : SortState M) (r : Fin 12) (p : Pointer)
    (xs : List ℕ) (q : Pointer) : Segment (x.setPtr r p) xs q ↔ Segment x xs q :=
  ⟨fun h => segment_heap h rfl, fun h => segment_heap h rfl⟩

@[local pm_simps] private theorem segment_setData (x : SortState M) (s : Fin 2) (v : M.Value)
    (xs : List ℕ) (q : Pointer) : Segment (x.setData s v) xs q ↔ Segment x xs q :=
  ⟨fun h => segment_heap h rfl, fun h => segment_heap h rfl⟩

private structure HeapFrame (x y : SortState M) (written : List ℕ) : Prop where
  length_eq : y.heap.length = x.heap.length
  key_eq : ∀ a, key y a = key x a
  next_eq : ∀ a, a ∉ written → next y a = next x a

private theorem HeapFrame.segment {x y : SortState M} {written xs : List ℕ} {p : Pointer}
    (h : HeapFrame x y written) (hx : Segment x xs p) (hdisj : ∀ a ∈ xs, a ∉ written) :
    Segment y xs p :=
  segment_congr hx h.length_eq.symm fun a ha => (h.next_eq a (hdisj a ha)).symm

private theorem HeapFrame.trans {x y z : SortState M} {a b c : List ℕ}
    (h₁ : HeapFrame x y a) (h₂ : HeapFrame y z b)
    (ha : ∀ i ∈ a, i ∈ c) (hb : ∀ i ∈ b, i ∈ c) : HeapFrame x z c :=
  ⟨h₂.length_eq.trans h₁.length_eq, fun i => (h₂.key_eq i).trans (h₁.key_eq i),
    fun i hi => (h₂.next_eq i fun h => hi (hb i h)).trans (h₁.next_eq i fun h => hi (ha i h))⟩

private theorem HeapFrame.mono {x y : SortState M} {a b : List ℕ} (h : HeapFrame x y a)
    (hab : ∀ i ∈ a, i ∈ b) : HeapFrame x y b :=
  ⟨h.length_eq, h.key_eq, fun i hi => h.next_eq i fun ha => hi (hab i ha)⟩

private theorem HeapFrame.of_heap {x y : SortState M} {written : List ℕ}
    (h : y.heap = x.heap) : HeapFrame x y written :=
  ⟨congrArg List.length h, fun _ => by simp only [key, h], fun _ _ => by simp only [next, h]⟩

private theorem HeapFrame.heap_congr {x y x' y' : SortState M} {written : List ℕ}
    (h : HeapFrame x y written) (hx : x.heap = x'.heap) (hy : y.heap = y'.heap) :
    HeapFrame x' y' written :=
  ⟨by simpa only [hx, hy] using h.length_eq,
    fun a => by simpa only [key, hx, hy] using h.key_eq a,
    fun a ha => by simpa only [next, hx, hy] using h.next_eq a ha⟩

private theorem heapFrame_of_modify {x y : SortState M} {a : ℕ} {p : Pointer}
    (h : y.heap = x.heap.modify a fun n => { n with ptr := Function.update n.ptr 0 p }) :
    HeapFrame x y [a] := by
  refine ⟨by simp [h], fun b => ?_, fun b hb => ?_⟩
  · by_cases hab : a = b <;> simp [key, h, hab, Option.map_map, Function.comp_def]
  · simp [next, h, show a ≠ b from fun e => hb (by simp [e])]

private theorem segment_of_modify_last {x y : SortState M} {run : List ℕ} {a : ℕ} {old p : Pointer}
    (h : Segment x run old) (hn : run.Nodup) (hLast : run.getLast? = some a)
    (hheap : y.heap = x.heap.modify a fun n => { n with ptr := Function.update n.ptr 0 p }) :
    Segment y run p := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hLast
  have hnd := List.nodup_append.mp hn
  obtain ⟨hp, ha⟩ := segment_append.mp h
  refine segment_append.mpr ⟨(heapFrame_of_modify hheap).segment hp fun b hb hba =>
    hnd.2.2 b hb a (by simp) (List.mem_singleton.mp hba),
    ⟨by simp [hheap, ha.1], ?_, trivial⟩⟩
  simp [next, front, hheap, List.getElem?_eq_getElem ha.1]

private theorem segment_append_of_modify {x y : SortState M} {pre xs : List ℕ}
    {old endPtr : Pointer} {a : ℕ}
    (hp : Segment x pre old) (hx : Segment x xs endPtr) (hn : (pre ++ xs).Nodup)
    (ha : pre.getLast? = some a)
    (hheap : y.heap = x.heap.modify a fun n =>
      { n with ptr := Function.update n.ptr 0 (front xs endPtr) }) :
    Segment y (pre ++ xs) endPtr := by
  have huniq := List.nodup_append.mp hn
  exact segment_append.mpr ⟨segment_of_modify_last hp huniq.1 ha hheap,
    (heapFrame_of_modify hheap).segment hx fun b hb hab =>
      huniq.2.2 a (last_mem ha) b hb (List.mem_singleton.mp hab).symm⟩

private structure ScanResult [LinearOrder M.Value] (x y : SortState M)
    (runTail : Fin layout.ptrRegs) (a : ℕ) (rest : List ℕ) where
  used : List ℕ
  remaining : List ℕ
  split : rest = used ++ remaining
  ordered : (a :: used).Pairwise (fun i j => key x i ≤ key x j)
  tail_eq : y.ptr runTail = (a :: used).getLast?
  pending_eq : y.ptr pending = remaining.head?
  descends : ∀ i j, (a :: used).getLast? = some i → remaining.head? = some j →
    key x j < key x i

private theorem exec_scan [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b)) (runTail : Fin layout.ptrRegs)
    (htp : runTail ≠ pending) (htq : runTail ≠ probe) (htn : runTail ≠ nil)
    (x : SortState M) (a : ℕ) (rest : List ℕ) (hseg : Segment x (a :: rest) none)
    (htail : x.ptr runTail = some a) (hp : x.ptr pending = rest.head?)
    (hq : x.ptr probe = rest.head?) (hn : x.ptr nil = none) :
    ∃ (y : SortState M) (out : ScanResult x y runTail a rest),
      ExecWithin (runScan lt runTail) x y
        (9 * out.used.length + if out.remaining = [] then 1 else 7) := by
  suffices WP (runScan lt runTail) x fun y n =>
      ∃ out : ScanResult x y runTail a rest,
        n ≤ 9 * out.used.length + if out.remaining = [] then 1 else 7 by
    let ⟨y, n, he, out, hn⟩ := this
    exact ⟨y, out, ⟨n, hn, he⟩⟩
  induction rest generalizing x a with
  | nil =>
    refine Program.WP.loopUntil_exit (by simp [pm_simps, hq, hn]) ?_
    exact ⟨⟨[], [], rfl, by simp, by simpa using htail, hp, by simp⟩, le_rfl⟩
  | cons b rest ih =>
    have hqb : x.ptr probe = some b := hq
    refine Program.WP.loopUntil_iter (by simp [pm_simps, hqb, hn]) ?_
    pm_exec [scanBody, compareHeads, clear, move, readNext, htail, hqb,
      State.deref_of_ptr htail, State.deref_of_ptr hqb,
      getElem?_of_lt hseg.1, getElem?_of_lt hseg.2.2.1,
      hcmp, decide_eq_true_eq, Fin.isValue, Fin.reduceEq]
    · rename_i ht
      refine Program.WP.loopUntil_exit (by simp [pm_simps, hn]) ?_
      refine ⟨⟨[], b :: rest, rfl, by simp, by simpa [pm_simps, htq] using htail,
        by simpa [pm_simps] using hp, fun i j hi hj => ?_⟩, by simp⟩
      cases Option.some.inj hi
      cases Option.some.inj hj
      exact ht
    · rename_i ht
      have hnext : next x b = rest.head? := hseg.2.2.2.1.trans (front_null rest)
      refine (ih _ b (by simpa [pm_simps] using hseg.2.2)
        (by simp [pm_simps, htp, htq]) (by simp [pm_simps, hnext])
        (by simp [pm_simps, hnext]) (by simp [pm_simps, htn.symm, hn])).mono
        fun y _ ⟨out, hle⟩ => ⟨⟨b :: out.used, out.remaining,
        congrArg (b :: ·) out.split, ?_,
        by simpa only [List.getLast?_cons_cons] using out.tail_eq, out.pending_eq,
        fun i j hi hj => by
          simpa [pm_simps] using out.descends i j
            (by simpa only [List.getLast?_cons_cons] using hi) hj⟩,
        by simp only [List.length_cons]; omega⟩
      have hsort : (b :: out.used).Pairwise (fun i j => key x i ≤ key x j) := by
        simpa [pm_simps] using out.ordered
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hsort⟩
      have hab : key x a ≤ key x b := le_of_not_gt ht
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact hab.trans (List.rel_of_pairwise_cons hsort hc)

private structure CutResult [LinearOrder M.Value] (x y : SortState M)
    (runTail : Fin layout.ptrRegs) (input : List ℕ) where
  run : List ℕ
  suffix : List ℕ
  split : input = run ++ suffix
  nonempty : run ≠ []
  ordered : run.Pairwise (fun i j => key x i ≤ key x j)
  tail_eq : y.ptr runTail = run.getLast?
  pending_eq : y.ptr pending = suffix.head?
  descends : ∀ i j, run.getLast? = some i → suffix.head? = some j → key x j < key x i
  chain : Segment y run none
  rest : Segment y suffix none
  frame : HeapFrame x y run

private theorem exec_cutRun [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b)) (runTail : Fin layout.ptrRegs)
    (htp : runTail ≠ pending) (htq : runTail ≠ probe) (htn : runTail ≠ nil)
    (x : SortState M) (a : ℕ) (xs : List ℕ) (hseg : Segment x (a :: xs) none)
    (huniq : (a :: xs).Nodup) (hp : x.ptr pending = some a) (hn : x.ptr nil = none) :
    ∃ (y : SortState M) (out : CutResult x y runTail (a :: xs)),
      ExecWithin (cutRun lt runTail) x y
        (9 * out.run.length + 2 - if out.suffix = [] then 6 else 0) := by
  refine WP.exists_of (c := cutRun lt runTail) (x := x) ?_
  pm_exec [cutRun, move, readNext, hp, getElem?_of_lt hseg.1]
  have hnext : next x a = xs.head? := hseg.2.1.trans (front_null xs)
  obtain ⟨s, scan, hscan⟩ := exec_scan lt hcmp runTail htp htq htn
    (((x.setPtr runTail (some a)).setPtr pending (next x a)).setPtr probe (next x a)) a xs
    (segment_heap hseg rfl) (by simp [pm_simps, htp, htq]) (by simp [pm_simps, hnext])
    (by simp [pm_simps, hnext]) (by simp [pm_simps, htn.symm, hn])
  refine WP.of_execWithin hscan fun _ hsm => ?_
  have hshe : s.heap = x.heap := hscan.heap_eq (runScan_keepsHeap lt runTail)
  have hn' : s.ptr 1 = none :=
    (hscan.ptr_keep [runTail, pending, probe] (runScan_ptrDests lt runTail)
      (by simp [pm_simps, htn.symm])).trans (by simp [pm_simps, htn.symm, hn])
  let first := a :: scan.used
  obtain ⟨aLast, hLast⟩ := getLast_some (show first ≠ [] by simp [first])
  have ht' : s.ptr runTail = some aLast := scan.tail_eq.trans hLast
  pm_exec [writeNext, hn']
  intro run
  have hsplit : a :: xs = first ++ scan.remaining := congrArg (a :: ·) scan.split
  have hnd := List.nodup_append.mp (hsplit ▸ huniq)
  obtain ⟨hfirst, hrest⟩ := segment_append.mp (hsplit ▸ hseg)
  have hheap : (s.modify runTail fun n =>
      { n with ptr := Function.update n.ptr 0 (s.ptr 1) }).heap =
      x.heap.modify aLast fun n => { n with ptr := Function.update n.ptr 0 none } := by
    simp [pm_simps, State.modify, ht', hn', hshe]
  have hframe : HeapFrame x (s.modify runTail fun n =>
      { n with ptr := Function.update n.ptr 0 (s.ptr 1) }) first :=
    (heapFrame_of_modify hheap).mono fun i hi => (List.mem_singleton.mp hi) ▸ last_mem hLast
  refine ⟨⟨first, scan.remaining, hsplit, by simp [first], scan.ordered,
    by simpa [pm_simps] using scan.tail_eq, by simpa [pm_simps] using scan.pending_eq,
    scan.descends, segment_of_modify_last hfirst hnd.1 hLast hheap,
    hframe.segment hrest fun b hb ha => hnd.2.2 b ha b hb rfl, hframe⟩, run.mono ?_⟩
  simp only [first, List.length_cons] at hsm ⊢
  split at hsm <;> simp_all <;> omega

private def mergedList [LinearOrder M.Value] (x : SortState M) (xs ys : List ℕ) : List ℕ :=
  xs.merge ys (fun a b => decide (key x a ≤ key x b))

private theorem mergedList_congr [LinearOrder M.Value] {x y : SortState M}
    (h : ∀ a, key y a = key x a) (xs ys : List ℕ) :
    mergedList y xs ys = mergedList x xs ys := by
  simp [mergedList, h]

private theorem mergedList_cons_cons [LinearOrder M.Value] (x : SortState M)
    (a b : ℕ) (as bs : List ℕ) :
    mergedList x (a :: as) (b :: bs) =
      if key x b < key x a then b :: mergedList x (a :: as) bs
      else a :: mergedList x as (b :: bs) := by
  by_cases h : key x b < key x a
  · simp [mergedList, h, not_le.mpr h]
  · simp [mergedList, h, le_of_not_gt h]

private structure MergeState (x : SortState M) (pre xs ys : List ℕ) : Prop where
  nodup : (pre ++ xs ++ ys).Nodup
  nonempty : pre ≠ []
  output : ∃ p, Segment x pre p
  chainLeft : Segment x xs none
  chainRight : Segment x ys none
  outputTail : x.ptr tail = pre.getLast?
  leftHead : x.ptr left = xs.head?
  rightHead : x.ptr right = ys.head?
  leftTail : xs ≠ [] → x.ptr leftLast = xs.getLast?
  rightTail : ys ≠ [] → x.ptr rightLast = ys.getLast?
  nil_eq : x.ptr nil = none

private structure MergeResult [LinearOrder M.Value]
    (x y : SortState M) (pre xs ys : List ℕ) : Prop where
  output : Segment y (pre ++ mergedList x xs ys) none
  tail_eq : y.ptr tail = (pre ++ mergedList x xs ys).getLast?
  frame : HeapFrame x y (pre ++ xs ++ ys)

private theorem wp_mergeRuns_step {lt : M.Test} {x : SortState M} {Q : SortState M → ℕ → Prop}
    (hLeft : x.ptr left ≠ x.ptr nil) (hRight : x.ptr right ≠ x.ptr nil)
    (h : WP (emitLeast lt appendRun) x fun z m =>
      WP (mergeRuns lt) z fun y n => Q y (n + m + 4)) :
    WP (mergeRuns lt) x Q := by
  obtain ⟨z, m, hm, y, n, hn, hq⟩ := h
  match hn with
  | .seq hLoop hEnd =>
    refine ⟨y, _, .seq (.loopUntil_iter hLeft (.branch_neg hRight hm) hLoop) hEnd, ?_⟩
    convert hq using 1
    omega

private theorem exec_mergeRuns [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b))
    (x : SortState M) (pre xs ys : List ℕ) (s : MergeState x pre xs ys)
    (hpos : 0 < xs.length + ys.length) :
    ∃ y, ExecWithin (mergeRuns lt) x y (12 * (xs.length + ys.length - 1) + 8) ∧
      MergeResult x y pre xs ys := by
  apply WP.exists_execWithin
  induction hn : xs.length + ys.length using Nat.strong_induction_on generalizing x pre xs ys with
  | ind n ih =>
    obtain ⟨endPtr, hpre⟩ := s.output
    obtain ⟨t, hlast⟩ := getLast_some s.nonempty
    have htail := s.outputTail.trans hlast
    have htmem := last_mem hlast
    have base {y : SortState M} {zs : List ℕ} {k : ℕ}
        (hk : k ≤ 12 * (n - 1) + 8) (hz : zs ≠ []) (hchain : Segment x zs none)
        (hmerge : mergedList x xs ys = zs) (hnd' : (pre ++ zs).Nodup)
        (hheap : y.heap = x.heap.modify t fun n =>
          { n with ptr := Function.update n.ptr 0 (front zs none) })
        (htail' : y.ptr tail = zs.getLast?) :
        k ≤ 12 * (n - 1) + 8 ∧ MergeResult x y pre xs ys :=
      ⟨hk, hmerge ▸ segment_append_of_modify hpre hchain hnd' hlast hheap,
        by
          rw [hmerge, List.getLast?_append_of_ne_nil pre hz]
          exact htail',
        (heapFrame_of_modify hheap).mono fun i hi => by
          simp [List.mem_singleton.mp hi, htmem]⟩
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at hpos
      | cons b bs =>
        refine Program.WP.seq
          (Program.WP.loopUntil_exit (by simp [pm_simps, s.leftHead, s.nil_eq]) ?_)
        pm_exec [appendRun, writeNext, move, s.rightHead, s.nil_eq, htail]
        exact base (by omega) (by simp) s.chainRight (List.nil_merge _)
          (by simpa only [List.append_nil] using s.nodup)
          (by simp [pm_simps, State.modify, htail, front]) (s.rightTail (by simp))
    | cons a as =>
      cases ys with
      | nil =>
        refine Program.WP.seq
          (Program.WP.loopUntil_iter (by simp [pm_simps, s.leftHead, s.nil_eq]) ?_)
        pm_exec [appendRun, writeNext, move, clear, s.rightHead, s.nil_eq, htail]
        refine Program.WP.loopUntil_exit (by simp [pm_simps, s.nil_eq]) ?_
        pm_exec [s.rightHead, s.nil_eq]
        exact base (by omega) (by simp) s.chainLeft (List.merge_right _)
          (by simpa only [List.append_nil] using s.nodup)
          (by simp [pm_simps, State.modify, htail, s.leftHead, front])
          (by simpa [pm_simps] using s.leftTail (by simp))
      | cons b bs =>
        have finish {z : SortState M} {c : ℕ} {xs' ys' : List ℕ} {f : ℕ → ℕ}
            (hbound : ∀ k, f k ≤ k + 12)
            (hheap : z.heap = x.heap.modify t fun n =>
              { n with ptr := Function.update n.ptr 0 (some c) })
            (hc : c < x.heap.length) (hxs' : Segment x xs' none) (hys' : Segment x ys' none)
            (hperm : (pre ++ (a :: as) ++ b :: bs).Perm (pre ++ [c] ++ xs' ++ ys'))
            (hptrs : z.ptr tail = (pre ++ [c]).getLast? ∧ z.ptr left = xs'.head? ∧
              z.ptr right = ys'.head? ∧ (xs' ≠ [] → z.ptr leftLast = xs'.getLast?) ∧
              (ys' ≠ [] → z.ptr rightLast = ys'.getLast?) ∧ z.ptr nil = none)
            (hlist : pre ++ mergedList x (a :: as) (b :: bs) =
              (pre ++ [c]) ++ mergedList x xs' ys')
            (hlen : xs'.length + ys'.length + 1 = n) :
            WP (mergeRuns lt) z fun y k =>
              f k ≤ 12 * (n - 1) + 8 ∧ MergeResult x y pre (a :: as) (b :: bs) := by
          let hf := heapFrame_of_modify hheap
          have hnd' : (pre ++ [c] ++ xs' ++ ys').Nodup := hperm.nodup_iff.mp s.nodup
          have ht_ne : ∀ i ∈ xs' ++ ys', i ≠ t := fun i hi hit =>
            (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd')).2.2
              t (List.mem_append_left [c] htmem) i hi hit.symm
          have hst : MergeState z (pre ++ [c]) xs' ys' :=
            ⟨hnd', by simp,
              ⟨next x c, segment_append_of_modify hpre ⟨hc, rfl, trivial⟩
                (List.nodup_append.mp (List.nodup_append.mp hnd').1).1 hlast hheap⟩,
              hf.segment hxs' fun i hi hit =>
                ht_ne i (List.mem_append_left _ hi) (List.mem_singleton.mp hit),
              hf.segment hys' fun i hi hit =>
                ht_ne i (List.mem_append_right _ hi) (List.mem_singleton.mp hit),
              hptrs.1, hptrs.2.1, hptrs.2.2.1, hptrs.2.2.2.1, hptrs.2.2.2.2.1, hptrs.2.2.2.2.2⟩
          have hlist' :=
            hlist.trans (congrArg ((pre ++ [c]) ++ ·) (mergedList_congr hf.key_eq _ _).symm)
          have hpos' : 0 < xs'.length + ys'.length := by
            simp only [List.length_cons] at hn
            omega
          exact (ih (xs'.length + ys'.length) (by omega) z (pre ++ [c]) xs' ys' hst hpos'
            rfl).mono fun y k ⟨hk, hout⟩ => ⟨Nat.le_trans (hbound k) (by omega),
              hlist'.symm ▸ hout.output, hlist'.symm ▸ hout.tail_eq,
              hf.trans hout.frame (fun i hi => by simp [List.mem_singleton.mp hi, htmem])
                (fun i hi => hperm.mem_iff.mpr (by simpa only [List.append_assoc] using hi))⟩
        refine wp_mergeRuns_step (by simp [s.leftHead, s.nil_eq])
          (by simp [s.rightHead, s.nil_eq]) ?_
        pm_exec [emitLeast, compareHeads, emit, takeHead, appendRun, writeNext, move, readNext,
          s.leftHead, s.rightHead, State.deref_of_ptr s.leftHead, State.deref_of_ptr s.rightHead,
          htail, getElem?_of_lt s.chainLeft.1, getElem?_of_lt s.chainRight.1,
          hcmp, decide_eq_true_eq, List.head?_cons, Fin.isValue, Fin.reduceEq]
        · rename_i ht
          refine finish (fun _ => by omega) (by simp [pm_simps, State.modify, htail])
            s.chainRight.1 s.chainLeft s.chainRight.2.2
            (by simpa only [List.append_assoc, List.singleton_append, List.cons_append,
              List.nil_append] using
              (List.perm_middle (a := b) (l₁ := a :: as) (l₂ := bs)).append_left pre)
            ⟨by simp [pm_simps], by simpa [pm_simps] using s.leftHead,
              by simpa [pm_simps] using s.chainRight.2.1.trans (front_null bs),
              fun h => by simpa [pm_simps] using s.leftTail h,
              fun h => by
                simpa [pm_simps] using (s.rightTail (by simp)).trans
                  (List.getLast?_cons_of_ne_nil h),
              by simpa [pm_simps] using s.nil_eq⟩
            (by simp only [mergedList_cons_cons, ite_eq_left ht, List.append_assoc,
              List.singleton_append])
            (by simpa [Nat.add_assoc] using hn)
        · rename_i ht
          refine finish (fun _ => by omega) (by simp [pm_simps, State.modify, htail])
            s.chainLeft.1 s.chainLeft.2.2 s.chainRight
            (by simpa only [List.append_assoc, List.singleton_append] using List.Perm.refl _)
            ⟨by simp [pm_simps],
              by simpa [pm_simps] using s.chainLeft.2.1.trans (front_null as),
              by simpa [pm_simps] using s.rightHead,
              fun h => by
                simpa [pm_simps] using (s.leftTail (by simp)).trans
                  (List.getLast?_cons_of_ne_nil h),
              fun h => by simpa [pm_simps] using s.rightTail h,
              by simpa [pm_simps] using s.nil_eq⟩
            (by simp only [mergedList_cons_cons, ite_eq_right ht, List.append_assoc,
              List.singleton_append])
            (by simpa [Nat.add_right_comm, Nat.add_assoc] using hn)

private structure PairMergeResult [LinearOrder M.Value]
    (x y : SortState M) (pre xs ys : List ℕ) : Prop where
  output : Segment y (pre ++ mergedList x xs ys) none
  head_eq : y.ptr result = (pre ++ mergedList x xs ys).head?
  tail_eq : y.ptr tail = (pre ++ mergedList x xs ys).getLast?
  frame : HeapFrame x y (pre ++ xs ++ ys)

private theorem exec_finishPair [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b)) (first : Bool)
    (x : SortState M) (pre xs ys : List ℕ) (hxs : xs ≠ []) (hys : ys ≠ [])
    (hfirst : first = true ↔ pre = []) (hnd : (pre ++ xs ++ ys).Nodup)
    (hpre : Segment x pre none) (hhead : pre ≠ [] → x.ptr result = pre.head?)
    (htail : pre ≠ [] → x.ptr tail = pre.getLast?)
    (hleft : Segment x xs none) (hright : Segment x ys none)
    (ha : x.ptr left = xs.head?) (hb : x.ptr right = ys.head?)
    (hta : x.ptr leftLast = xs.getLast?) (htb : x.ptr rightLast = ys.getLast?)
    (hnil : x.ptr nil = none) :
    ∃ y, ExecWithin (finishPair lt first) x y (12 * (xs.length + ys.length - 1) + 8) ∧
      PairMergeResult x y pre xs ys := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hxs
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hys
  apply WP.exists_execWithin
  cases first with
  | true =>
    have hp := hfirst.mp rfl
    subst pre
    have finish {z : SortState M} {c : ℕ} {xs' ys' : List ℕ} {m : ℕ}
        (hm : m ≤ 8) (hz : z.heap = x.heap) (hres : z.ptr result = some c)
        (hs : MergeState z [c] xs' ys')
        (hperm : ((a :: as) ++ b :: bs).Perm (c :: xs' ++ ys'))
        (hlist : mergedList x (a :: as) (b :: bs) = c :: mergedList x xs' ys')
        (hlen : xs'.length + ys'.length + 1 = (a :: as).length + (b :: bs).length)
        (hpos : 0 < xs'.length + ys'.length) :
        WP (mergeRuns lt) z fun y k =>
          k + m ≤ 12 * ((a :: as).length + (b :: bs).length - 1) + 8 ∧
            PairMergeResult x y [] (a :: as) (b :: bs) := by
      have hlist' : mergedList x (a :: as) (b :: bs) = c :: mergedList z xs' ys' :=
        hlist.trans (congrArg (c :: ·)
          (mergedList_congr (fun _ => by simp only [key, hz]) _ _).symm)
      obtain ⟨y, he, hout⟩ := exec_mergeRuns lt hcmp z [c] xs' ys' hs hpos
      refine WP.of_execWithin he fun _ _ => ⟨by omega,
        by simpa only [List.nil_append, List.singleton_append, hlist'] using hout.output,
        by simp only [List.nil_append, hlist', List.head?_cons]
           exact (he.ptr_keep [tail, left, right, last] (by pm_frame) (by decide)).trans hres,
        by simpa only [List.nil_append, List.singleton_append, hlist'] using hout.tail_eq,
        (HeapFrame.of_heap (written := []) hz).trans hout.frame (by simp) fun i hi => by
          simpa only [List.nil_append] using hperm.mem_iff.mpr (by simpa using hi)⟩
    pm_exec [finishPair, ↓reduceIte, emitLeast, compareHeads, emit, takeHead, startOutput, move,
      readNext, ha, hb, State.deref_of_ptr ha, State.deref_of_ptr hb,
      getElem?_of_lt hleft.1, getElem?_of_lt hright.1,
      hcmp, decide_eq_true_eq, List.head?_cons, Fin.isValue, Fin.reduceEq]
    · rename_i ht
      refine finish (by omega) rfl (by simp [pm_simps])
        ⟨List.perm_middle.nodup_iff.mp hnd, by simp, ⟨front bs none, hright.1, hright.2.1, trivial⟩,
          segment_heap hleft rfl, segment_heap hright.2.2 rfl, by simp [pm_simps],
          by simpa [pm_simps] using ha, by simpa [pm_simps] using hright.2.1.trans (front_null bs),
          fun _ => by simpa [pm_simps] using hta,
          fun hbs => by simpa [pm_simps] using htb.trans (List.getLast?_cons_of_ne_nil hbs),
          by simpa [pm_simps] using hnil⟩
        List.perm_middle (by simp only [mergedList_cons_cons, ite_eq_left ht])
        (by simp [Nat.add_assoc]) (by simp)
    · rename_i ht
      refine finish (by omega) rfl (by simp [pm_simps])
        ⟨hnd, by simp, ⟨front as none, hleft.1, hleft.2.1, trivial⟩,
          segment_heap hleft.2.2 rfl, segment_heap hright rfl, by simp [pm_simps],
          by simpa [pm_simps] using hleft.2.1.trans (front_null as), by simpa [pm_simps] using hb,
          fun has => by simpa [pm_simps] using hta.trans (List.getLast?_cons_of_ne_nil has),
          fun _ => by simpa [pm_simps] using htb, by simpa [pm_simps] using hnil⟩
        (List.Perm.refl _) (by simp only [mergedList_cons_cons, ite_eq_right ht])
        (by simp [Nat.add_right_comm, Nat.add_assoc]) (by simp)
  | false =>
    pm_exec [finishPair, ↓reduceIte, Bool.false_eq_true]
    have hne : pre ≠ [] := fun h => by simp [h] at hfirst
    obtain ⟨y, he, hout⟩ := exec_mergeRuns lt hcmp x pre (a :: as) (b :: bs)
      ⟨hnd, hne, ⟨none, hpre⟩, hleft, hright, htail hne, ha, hb, fun _ => hta, fun _ => htb, hnil⟩
      (by simp)
    refine WP.of_execWithin he fun _ _ => ⟨by omega, hout.output, ?_, hout.tail_eq, hout.frame⟩
    rw [he.ptr_keep [tail, left, right, last] (by pm_frame) (by decide), hhead hne,
      List.head?_append_of_ne_nil _ hne]

private theorem exec_singleRun [LinearOrder M.Value] (first : Bool)
    (x : SortState M) (pre run : List ℕ) (hfirst : first = true ↔ pre = [])
    (hnd : (pre ++ run).Nodup) (hpre : Segment x pre none)
    (hhead : pre ≠ [] → x.ptr result = pre.head?)
    (htail : pre ≠ [] → x.ptr tail = pre.getLast?)
    (hchain : Segment x run none) (hrun : run ≠ [])
    (hleft : x.ptr left = run.head?) (hlast : x.ptr leftLast = run.getLast?) :
    ∃ y, ExecWithin ((if first then startOutput else appendRun) left leftLast) x y 2 ∧
      PairMergeResult x y pre run [] := by
  apply WP.exists_execWithin
  cases first with
  | true =>
    have hp := hfirst.mp rfl
    subst pre
    pm_exec [↓reduceIte, startOutput, move]
    refine ⟨by omega,
      (by simpa [pm_simps, mergedList, List.merge_right] using hchain),
      (by simpa [pm_simps, mergedList, List.merge_right] using hleft),
      (by simpa [pm_simps, mergedList, List.merge_right] using hlast),
      HeapFrame.of_heap rfl⟩
  | false =>
    have hne : pre ≠ [] := fun h => by simp [h] at hfirst
    obtain ⟨a, ha⟩ := getLast_some hne
    have ht : x.ptr tail = some a := (htail hne).trans ha
    pm_exec [↓reduceIte, Bool.false_eq_true, appendRun, writeNext, move, ht]
    have hheap : ((x.modify tail fun n =>
        { n with ptr := Function.update n.ptr 0 (x.ptr left) }).setPtr tail (x.ptr leftLast)).heap =
        x.heap.modify a fun n =>
          { n with ptr := Function.update n.ptr 0 (front run none) } := by
      simp [pm_simps, State.modify, ht, hleft, front_null]
    refine ⟨by omega,
      (by simpa only [mergedList, List.merge_right] using
        segment_append_of_modify hpre hchain hnd ha hheap),
      (by simp only [pm_simps, mergedList, List.merge_right, List.head?_append_of_ne_nil _ hne]
          exact hhead hne),
      (by simp only [pm_simps, mergedList, List.merge_right, List.getLast?_append_of_ne_nil _ hrun]
          exact hlast),
      (heapFrame_of_modify hheap).mono fun i hi => by
        rw [List.mem_singleton.mp hi]
        exact List.mem_append_left [] (List.mem_append_left run (last_mem ha))⟩

private def runCount {α : Type*} [LinearOrder α] (key : ℕ → α) : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: xs => runCount key (b :: xs) + if key b < key a then 1 else 0

private theorem runCount_append_of_descends {α : Type*} [LinearOrder α] (key : ℕ → α)
    {xs ys : List ℕ} (hne : xs ≠ [])
    (hord : xs.Pairwise (fun i j => key i ≤ key j))
    (hdesc : ∀ i j, xs.getLast? = some i → ys.head? = some j → key j < key i) :
    runCount key (xs ++ ys) = 1 + runCount key ys := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons b ys => simp [runCount, hdesc a b rfl rfl, Nat.add_comm]
    | cons b xs =>
      have hab := (List.pairwise_cons.mp hord).1 b List.mem_cons_self
      simpa only [List.cons_append, runCount, ite_eq_right (not_lt_of_ge hab), Nat.add_zero]
        using ih (by simp) (List.pairwise_cons.mp hord).2 hdesc

private theorem runCount_of_sorted {α : Type*} [LinearOrder α] (key : ℕ → α)
    {xs : List ℕ} (hne : xs ≠ []) (hord : xs.Pairwise (fun i j => key i ≤ key j)) :
    runCount key xs = 1 := by
  simpa [runCount] using runCount_append_of_descends key (ys := []) hne hord (by simp)

private theorem runCount_append_le {α : Type*} [LinearOrder α] (key : ℕ → α)
    (xs ys : List ℕ) : runCount key (xs ++ ys) ≤ runCount key xs + runCount key ys := by
  induction xs with
  | nil => simp [runCount]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [runCount]
      | cons b ys =>
        simp only [List.cons_append, List.nil_append, runCount]
        split <;> omega
    | cons b xs =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, runCount]
      omega

private theorem runCount_pos {α : Type*} [LinearOrder α] (key : ℕ → α)
    {xs : List ℕ} (h : xs ≠ []) : 0 < runCount key xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [runCount]
    | cons b xs =>
      have hpos := ih (by simp)
      rw [runCount]
      omega

private theorem runCount_le_length {α : Type*} [LinearOrder α] (key : ℕ → α)
    (xs : List ℕ) : runCount key xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons b xs =>
      rw [runCount, List.length_cons]
      split <;> omega

private theorem clog_half_succ_le {r : ℕ} (hr : 1 < r) :
    Nat.clog 2 ((r + 1) / 2) + 1 ≤ Nat.clog 2 r := by
  have he := Nat.clog_of_one_lt Nat.one_lt_two hr
  rw [show r + 2 - 1 = r + 1 by omega] at he
  exact he.ge

private def sortBudget (n runs : ℕ) : ℕ :=
  (21 * n + 4) * Nat.clog 2 runs + 14 * (runs - 1) + 9 * n + 8

private theorem sortBudget_step {n runs next : ℕ} (hr : 1 < runs) (hn : next ≤ (runs + 1) / 2) :
    21 * n + 7 * ((runs + 1) / 2) + 4 + sortBudget n next ≤ sortBudget n runs := by
  have hlog : Nat.clog 2 next + 1 ≤ Nat.clog 2 runs :=
    (Nat.add_le_add_right (Nat.clog_mono_right (b := 2) hn) 1).trans (clog_half_succ_le hr)
  have hscan := Nat.mul_le_mul_left (21 * n + 4) hlog
  rw [Nat.mul_add, Nat.mul_one] at hscan
  have hpairs : 7 * ((runs + 1) / 2) + 14 * (next - 1) ≤ 14 * (runs - 1) := by omega
  unfold sortBudget
  omega

private theorem sortBudget_initial {n runs : ℕ} (hn : 0 < n) (hr : runs ≤ n) :
    3 + sortBudget n runs ≤ 21 * n * Nat.clog 2 n + 34 * n + 5 * Nat.clog 2 n - 4 := by
  have hlog := Nat.mul_le_mul_left (21 * n + 4) (Nat.clog_mono_right (b := 2) hr)
  simp only [Nat.add_mul] at hlog
  unfold sortBudget
  simp only [Nat.add_mul]
  omega

private theorem mergedList_perm [LinearOrder M.Value] (x : SortState M) (xs ys : List ℕ) :
    (mergedList x xs ys).Perm (xs ++ ys) :=
  List.merge_perm_append _

/-- A left-biased merge preserves each key's subsequence when the left run is sorted. -/
private theorem mergedList_stable [LinearOrder M.Value] (x : SortState M) (k : M.Value)
    (xs ys : List ℕ) (hx : xs.Pairwise fun a b => key x a ≤ key x b) :
    (mergedList x xs ys).filter (fun a => decide (key x a = k)) =
      (xs ++ ys).filter (fun a => decide (key x a = k)) := by
  induction xs generalizing ys with
  | nil => simp [mergedList]
  | cons a as ihLeft =>
    induction ys with
    | nil => simp [mergedList]
    | cons b bs ihRight =>
      rw [mergedList_cons_cons]
      by_cases hab : key x b < key x a
      · rw [ite_eq_left hab, List.filter_cons, ihRight, List.filter_append, List.filter_append]
        by_cases hb : key x b = k
        · have hleft : (a :: as).filter (fun i => decide (key x i = k)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro i hi
            have hai : key x a ≤ key x i := by
              rcases List.mem_cons.mp hi with rfl | hi
              · exact le_rfl
              · exact (List.pairwise_cons.mp hx).1 i hi
            exact fun he => hab.not_ge (hai.trans_eq ((of_decide_eq_true he).trans hb.symm))
          simp [hleft, hb]
        · simp [hb]
      · rw [ite_eq_right hab, List.cons_append, List.filter_cons, List.filter_cons,
          ihLeft _ hx.tail]

private theorem mergedList_ordered [LinearOrder M.Value] (x : SortState M) {xs ys : List ℕ}
    (hx : xs.Pairwise fun i j => key x i ≤ key x j)
    (hy : ys.Pairwise fun i j => key x i ≤ key x j) :
    (mergedList x xs ys).Pairwise fun i j => key x i ≤ key x j := by
  have htrans (a b c : ℕ) (hab : decide (key x a ≤ key x b) = true)
      (hbc : decide (key x b ≤ key x c) = true) : decide (key x a ≤ key x c) = true :=
    decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal (a b : ℕ) : (decide (key x a ≤ key x b) || decide (key x b ≤ key x a)) = true := by
    simpa using le_total (key x a) (key x b)
  simpa only [mergedList, decide_eq_true_eq] using
    List.pairwise_merge htrans htotal xs ys (by simpa using hx) (by simpa using hy)

private structure PairInput (x : SortState M) (first : Bool) (pre input : List ℕ) : Prop where
  nodup : (pre ++ input).Nodup
  output : Segment x pre none
  remaining : Segment x input none
  first_eq : first = true ↔ pre = []
  head_eq : pre ≠ [] → x.ptr result = pre.head?
  tail_eq : pre ≠ [] → x.ptr tail = pre.getLast?
  pending_eq : x.ptr pending = input.head?
  nil_eq : x.ptr nil = none

private structure PairResult [LinearOrder M.Value]
    (x y : SortState M) (pre input : List ℕ) where
  chunk : List ℕ
  rest : List ℕ
  mergedTwo : Bool
  nonempty : chunk ≠ []
  permutation : (chunk ++ rest).Perm input
  stable : ∀ k, (chunk ++ rest).filter (fun a => decide (key x a = k)) =
    input.filter (fun a => decide (key x a = k))
  ordered : chunk.Pairwise (fun i j => key x i ≤ key x j)
  output : Segment y (pre ++ chunk) none
  remaining : Segment y rest none
  head_eq : y.ptr result = (pre ++ chunk).head?
  tail_eq : y.ptr tail = (pre ++ chunk).getLast?
  pending_eq : y.ptr pending = rest.head?
  nil_eq : y.ptr nil = none
  frame : HeapFrame x y (pre ++ chunk)
  runCount_eq : runCount (key x) input = (if mergedTwo then 2 else 1) + runCount (key x) rest
  exhausted : mergedTwo = false → rest = []
  merged_eq : if mergedTwo then y.ptr merged ≠ none else y.ptr merged = x.ptr merged

private theorem cut_head {x y : SortState M} [LinearOrder M.Value] {r : Fin layout.ptrRegs}
    {a : ℕ} {xs : List ℕ} (cut : CutResult x y r (a :: xs)) : cut.run.head? = some a := by
  have he := congrArg List.head? cut.split
  rw [List.head?_append_of_ne_nil _ cut.nonempty] at he
  exact he.symm

private theorem exec_mergePair [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b)) (first : Bool)
    (x : SortState M) (pre : List ℕ) (a : ℕ) (as : List ℕ)
    (s : PairInput x first pre (a :: as)) :
    ∃ (y : SortState M) (out : PairResult x y pre (a :: as)),
      ExecWithin (mergePair lt first) x y
        (if out.mergedTwo then 21 * out.chunk.length + 5 else 9 * out.chunk.length + 1) := by
  refine WP.exists_of (c := mergePair lt first) (x := x) ?_
  pm_exec [mergePair, move, s.pending_eq]
  obtain ⟨u, lcut, hcut⟩ := exec_cutRun lt hcmp leftLast (by decide) (by decide) (by decide)
    (x.setPtr left (some a)) a as (segment_heap s.remaining rfl) (List.nodup_append.mp s.nodup).2.1
    (by simp [pm_simps, s.pending_eq]) (by simp [pm_simps, s.nil_eq])
  refine WP.of_execWithin hcut fun _ _ => ?_
  have keepL {r : Fin layout.ptrRegs} (hr : r ∉ [leftLast, pending, probe]) :
      u.ptr r = (x.setPtr left (some a)).ptr r :=
    hcut.ptr_keep [leftLast, pending, probe] (cutRun_ptrDests lt leftLast) hr
  have hleft : u.ptr left = lcut.run.head? :=
    (keepL (by decide)).trans (by simp [pm_simps, cut_head lcut])
  have hnil : u.ptr nil = none := (keepL (by decide)).trans (by simp [pm_simps, s.nil_eq])
  have hnd : (pre ++ lcut.run ++ lcut.suffix).Nodup := by
    rw [List.append_assoc, ← lcut.split]
    exact s.nodup
  have hpre : Segment u pre none :=
    lcut.frame.segment (segment_heap s.output rfl) fun i hi hirun =>
      (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 i hi i hirun rfl
  have hhead : pre ≠ [] → u.ptr result = pre.head? := fun hn =>
    (keepL (by decide)).trans (by simpa [pm_simps] using s.head_eq hn)
  have htail : pre ≠ [] → u.ptr tail = pre.getLast? := fun hn =>
    (keepL (by decide)).trans (by simpa [pm_simps] using s.tail_eq hn)
  have huMerged : u.ptr merged = x.ptr merged := (keepL (by decide)).trans (by simp [pm_simps])
  have hlCount : runCount (key x) (a :: as) = 1 + runCount (key x) lcut.suffix :=
    (congrArg (runCount (key x)) lcut.split).trans
      (runCount_append_of_descends (key x) lcut.nonempty lcut.ordered lcut.descends)
  pm_exec [move, lcut.pending_eq, hnil, Fin.isValue, Fin.reduceEq]
  · rename_i ht
    have hs : lcut.suffix = [] := List.head?_eq_none_iff.mp ht
    rw [hs, List.head?_nil]
    obtain ⟨y, he, out⟩ := exec_singleRun first (u.setPtr right none) pre lcut.run s.first_eq
      (List.nodup_append.mp hnd).1 (segment_heap hpre rfl)
      (fun hn => by simpa [pm_simps] using hhead hn)
      (fun hn => by simpa [pm_simps] using htail hn)
      (segment_heap lcut.chain rfl) lcut.nonempty
      (by simpa [pm_simps] using hleft) (by simpa [pm_simps] using lcut.tail_eq)
    refine WP.of_execWithin he fun _ _ run => ?_
    have keepS {r : Fin layout.ptrRegs} (hr : r ∉ [result, tail]) :
        y.ptr r = (u.setPtr right none).ptr r :=
      he.ptr_keep [result, tail] (by cases first <;> pm_frame) hr
    refine ⟨⟨lcut.run, [], false, lcut.nonempty, List.Perm.of_eq (hs ▸ lcut.split.symm),
      fun k => congrArg (List.filter fun i => decide (key x i = k)) (hs ▸ lcut.split.symm),
      lcut.ordered, by simpa only [mergedList, List.merge_right] using out.output, trivial,
      by simpa only [mergedList, List.merge_right] using out.head_eq,
      by simpa only [mergedList, List.merge_right] using out.tail_eq,
      (keepS (by decide)).trans (by simp [pm_simps, lcut.pending_eq, hs]),
      (keepS (by decide)).trans (by simp [pm_simps, hnil]),
      (lcut.frame.heap_congr (x' := x) (y' := u.setPtr right none) rfl rfl).trans out.frame
        (fun i hi => List.mem_append_right pre hi)
        (fun i hi => by simpa only [List.append_nil] using hi),
      hs ▸ hlCount, fun _ => rfl,
      (keepS (by decide)).trans (by simp [pm_simps, huMerged])⟩, run.mono ?_⟩
    have := List.length_pos_iff.mpr lcut.nonempty
    simp only [hs, ↓reduceIte, Bool.false_eq_true] at *
    omega
  · rename_i ht
    obtain ⟨b, bs, hs⟩ := List.exists_cons_of_ne_nil (mt List.head?_eq_none_iff.mpr ht)
    rw [hs, List.head?_cons]
    obtain ⟨w, rcut, hrCut⟩ := exec_cutRun lt hcmp rightLast (by decide) (by decide) (by decide)
      ((u.setPtr right (some b)).setPtr merged (some b)) b bs
      (hs ▸ segment_heap lcut.rest rfl) (hs ▸ (List.nodup_append.mp hnd).2.1)
      (by simp [pm_simps, lcut.pending_eq, hs]) (by simp [pm_simps, hnil])
    refine WP.of_execWithin hrCut fun _ _ => ?_
    have keepR {r : Fin layout.ptrRegs} (hr : r ∉ [rightLast, pending, probe]) :
        w.ptr r = ((u.setPtr right (some b)).setPtr merged (some b)).ptr r :=
      hrCut.ptr_keep [rightLast, pending, probe] (cutRun_ptrDests lt rightLast) hr
    have hsplit : lcut.suffix = rcut.run ++ rcut.suffix := hs.trans rcut.split
    have hnd' : (pre ++ lcut.run ++ rcut.run ++ rcut.suffix).Nodup := by
      rw [List.append_assoc (pre ++ lcut.run), ← hsplit]
      exact hnd
    have hframeR : HeapFrame u w rcut.run := rcut.frame.heap_congr rfl rfl
    have hndDisj := (List.nodup_append.mp (List.nodup_append.mp hnd').1).2.2
    obtain ⟨y, he, out⟩ := exec_finishPair lt hcmp first w pre lcut.run rcut.run
      lcut.nonempty rcut.nonempty s.first_eq (List.nodup_append.mp hnd').1
      (hframeR.segment hpre fun i hi hj => hndDisj i (List.mem_append_left _ hi) i hj rfl)
      (fun hn => (keepR (by decide)).trans (by simpa [pm_simps] using hhead hn))
      (fun hn => (keepR (by decide)).trans (by simpa [pm_simps] using htail hn))
      (hframeR.segment lcut.chain fun i hi hj => hndDisj i (List.mem_append_right _ hi) i hj rfl)
      rcut.chain
      ((keepR (by decide)).trans (by simp [pm_simps, hleft]))
      ((keepR (by decide)).trans (by simp [pm_simps, cut_head rcut]))
      ((keepR (by decide)).trans (by simp [pm_simps, lcut.tail_eq]))
      rcut.tail_eq ((keepR (by decide)).trans (by simp [pm_simps, hnil]))
    refine WP.of_execWithin he fun _ _ run => ?_
    have keepF {r : Fin layout.ptrRegs} (hr : r ∉ [result, tail, left, right, last]) :
        y.ptr r = w.ptr r :=
      he.ptr_keep [result, tail, left, right, last] (by cases first <;> pm_frame) hr
    let chunk := mergedList w lcut.run rcut.run
    have hperm : chunk.Perm (lcut.run ++ rcut.run) := mergedList_perm w lcut.run rcut.run
    have hlen : chunk.length = lcut.run.length + rcut.run.length := by
      simpa only [List.length_append] using hperm.length_eq
    have hleftFrame : HeapFrame x w (pre ++ lcut.run ++ rcut.run) :=
      (lcut.frame.heap_congr (x' := x) (y' := u) rfl rfl).trans hframeR
        (fun i hi => List.mem_append_left _ (List.mem_append_right pre hi))
        (fun i hi => List.mem_append_right _ hi)
    have hprePerm : (pre ++ chunk).Perm (pre ++ lcut.run ++ rcut.run) := by
      rw [List.append_assoc]
      exact hperm.append_left _
    have hwhole : a :: as = (lcut.run ++ rcut.run) ++ rcut.suffix :=
      (lcut.split.trans (congrArg (lcut.run ++ ·) hsplit)).trans (List.append_assoc _ _ _).symm
    have hkeyW : key w = key x := funext hleftFrame.key_eq
    have hkeyR : key w = key ((u.setPtr right (some b)).setPtr merged (some b)) :=
      funext rcut.frame.key_eq
    have hrCount : runCount (key x) lcut.suffix = 1 + runCount (key x) rcut.suffix := by
      rw [← hkeyW, hkeyR, hsplit]
      exact runCount_append_of_descends _ rcut.nonempty rcut.ordered rcut.descends
    refine ⟨⟨chunk, rcut.suffix, true,
      fun h => List.append_ne_nil_of_left_ne_nil lcut.nonempty _ (h ▸ hperm.symm).eq_nil,
      (hperm.append_right _).trans (List.Perm.of_eq hwhole.symm),
      fun k => by
        have hm := mergedList_stable w k lcut.run rcut.run (hkeyW.symm ▸ lcut.ordered)
        rw [hkeyW] at hm
        rw [hwhole, List.filter_append, List.filter_append, hm],
      hkeyW ▸ mergedList_ordered w (hkeyW.symm ▸ lcut.ordered) (hkeyR.symm ▸ rcut.ordered),
      out.output,
      out.frame.segment rcut.rest fun i hi hj => (List.nodup_append.mp hnd').2.2 i hj i hi rfl,
      out.head_eq, out.tail_eq, (keepF (by decide)).trans rcut.pending_eq,
      (keepF (by decide)).trans ((keepR (by decide)).trans (by simp [pm_simps, hnil])),
      hleftFrame.trans out.frame (fun i hi => hprePerm.mem_iff.mpr hi)
        (fun i hi => hprePerm.mem_iff.mpr hi),
      by simp only [hlCount, hrCount, ↓reduceIte, ← Nat.add_assoc],
      by simp,
      by simp [keepF (r := merged) (by decide), keepR (r := merged) (by decide), pm_simps]⟩,
      run.mono ?_⟩
    have := List.length_pos_iff.mpr lcut.nonempty
    have := List.length_pos_iff.mpr rcut.nonempty
    simp only [hs, reduceCtorEq, ↓reduceIte, Nat.sub_zero] at *
    split at * <;> omega

private structure PassTailResult [LinearOrder M.Value]
    (x y : SortState M) (pre input : List ℕ) where
  output : List ℕ
  permutation : output.Perm (pre ++ input)
  stable : ∀ k, output.filter (fun a => decide (key x a = k)) =
    (pre ++ input).filter (fun a => decide (key x a = k))
  chain : Segment y output none
  result_eq : y.ptr result = output.head?
  nil_eq : y.ptr nil = none
  merged_nonempty : x.ptr merged ≠ none → y.ptr merged ≠ none
  eq_of_nil : input = [] → output = pre ∧ y.ptr merged = x.ptr merged
  frame : HeapFrame x y (pre ++ input)
  runs_le : runCount (key x) output ≤
    runCount (key x) pre + (runCount (key x) input + 1) / 2

private theorem exec_mergeTail [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b))
    (x : SortState M) (pre input : List ℕ) (s : PairInput x false pre input) :
    ∃ (y : SortState M) (_out : PassTailResult x y pre input),
      ExecWithin (mergeTail lt) x y
        (21 * input.length + 7 * ((runCount (key x) input + 1) / 2) + 1) := by
  induction hn : runCount (key x) input using Nat.strong_induction_on generalizing x pre input with
  | ind n ih =>
    refine WP.exists_of (c := mergeTail lt) (x := x) ?_
    cases input with
    | nil =>
      have hpre : pre ≠ [] := fun h => by simpa [h] using s.first_eq
      refine Program.WP.loopUntil_exit (by simp [pm_simps, s.pending_eq, s.nil_eq]) fun run =>
        ⟨⟨pre, by simp, by simp, s.output, s.head_eq hpre, s.nil_eq, id, fun _ => ⟨rfl, rfl⟩,
          HeapFrame.of_heap rfl, by simp [runCount]⟩, run.mono (by omega)⟩
    | cons a as =>
      refine Program.WP.loopUntil_iter (by simp [pm_simps, s.pending_eq, s.nil_eq]) ?_
      obtain ⟨z, pair, hz⟩ := exec_mergePair lt hcmp false x pre a as s
      refine WP.of_execWithin hz fun _ hzm => ?_
      have hperm : (pre ++ pair.chunk ++ pair.rest).Perm (pre ++ a :: as) :=
        List.append_assoc pre pair.chunk pair.rest ▸ pair.permutation.append_left pre
      have hkey : key z = key x := funext pair.frame.key_eq
      have hstep : runCount (key z) pair.rest < n := by
        have he := pair.runCount_eq
        rw [hkey, ← hn]
        split at he <;> omega
      obtain ⟨y, out, hy⟩ := ih (runCount (key z) pair.rest) hstep z (pre ++ pair.chunk) pair.rest
        ⟨hperm.nodup_iff.mpr s.nodup, pair.output, pair.remaining, by simp [pair.nonempty],
          fun _ => pair.head_eq, fun _ => pair.tail_eq, pair.pending_eq, pair.nil_eq⟩ rfl
      refine WP.of_execWithin hy fun _ hle run => ?_
      have hpieces : runCount (key x) (pre ++ pair.chunk) ≤ runCount (key x) pre + 1 :=
        (runCount_append_le (key x) pre pair.chunk).trans_eq
          (congrArg (runCount (key x) pre + ·)
            (runCount_of_sorted (key x) pair.nonempty pair.ordered))
      have hpairs : (runCount (key x) pair.rest + 1) / 2 + 1 ≤
          (runCount (key x) (a :: as) + 1) / 2 := by
        have he := pair.runCount_eq
        cases hc : pair.mergedTwo
        · simp [hc, pair.exhausted hc, runCount] at he ⊢
          omega
        · simp only [hc, ite_true] at he
          omega
      have hkeeps : x.ptr merged ≠ none → z.ptr merged ≠ none := by
        have he := pair.merged_eq
        cases hc : pair.mergedTwo <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at he
        · exact fun h => he ▸ h
        · exact fun _ => he
      have hsize := pair.permutation.length_eq
      simp only [List.length_append, List.length_cons] at hsize
      refine ⟨⟨out.output, out.permutation.trans hperm, fun k => by
          have ho := hkey ▸ out.stable k
          rw [List.append_assoc, List.filter_append, pair.stable k, ← List.filter_append] at ho
          exact ho,
        out.chain, out.result_eq, out.nil_eq, out.merged_nonempty ∘ hkeeps, by simp,
        pair.frame.trans out.frame
          (fun i hi => hperm.mem_iff.mp (List.mem_append_left pair.rest hi))
          (fun i hi => hperm.mem_iff.mp hi),
        by
          have ho := hkey ▸ out.runs_le
          omega⟩, run.mono ?_⟩
      rw [hkey] at hle
      simp only [List.length_cons]
      split at hzm <;> omega

private structure PassResult [LinearOrder M.Value] (x y : SortState M) (input : List ℕ) where
  output : List ℕ
  permutation : output.Perm input
  stable : ∀ k, output.filter (fun a => decide (key x a = k)) =
    input.filter (fun a => decide (key x a = k))
  chain : Segment y output none
  head_eq : y.ptr head = output.head?
  nil_eq : y.ptr nil = none
  frame : HeapFrame x y input
  runs_le : runCount (key x) output ≤ (runCount (key x) input + 1) / 2
  stop_iff : y.ptr merged = none ↔ runCount (key x) input = 1
  sorted_if_stop : y.ptr merged = none → output.Pairwise (fun a b => key x a ≤ key x b)

private def passBudget (n runs : ℕ) : ℕ :=
  if runs = 1 then 9 * n + 5 else 21 * n + 7 * ((runs + 1) / 2) + 2

private theorem exec_mergePass [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b))
    (x : SortState M) (a : ℕ) (as : List ℕ)
    (hSeg : Segment x (a :: as) none) (hNd : (a :: as).Nodup)
    (hhead : x.ptr head = some a) (hnil : x.ptr nil = none) :
    ∃ (y : SortState M) (_out : PassResult x y (a :: as)),
      ExecWithin (mergePass lt) x y (passBudget (a :: as).length (runCount (key x) (a :: as))) := by
  refine WP.exists_of (c := mergePass lt) (x := x) ?_
  pm_exec [mergePass, move, clear, hhead]
  obtain ⟨u, p, hp⟩ := exec_mergePair lt hcmp true
    ((x.setPtr pending (some a)).setPtr merged none) [] a as
    ⟨hNd, trivial, segment_heap hSeg rfl, by simp, fun h => False.elim (h rfl),
      fun h => False.elim (h rfl), by simp [pm_simps], by simp [pm_simps, hnil]⟩
  refine WP.of_execWithin hp fun _ hpm => ?_
  have hkeysU : key u = key x := funext p.frame.key_eq
  have hpLen := p.permutation.length_eq
  simp only [List.length_append, List.length_cons] at hpLen
  pm_exec
  obtain ⟨v, tailRes, hv⟩ := exec_mergeTail lt hcmp u p.chunk p.rest
    ⟨p.permutation.nodup_iff.mpr hNd, by simpa only [List.nil_append] using p.output,
      p.remaining, by simp [p.nonempty], fun _ => by simpa only [List.nil_append] using p.head_eq,
      fun _ => by simpa only [List.nil_append] using p.tail_eq, p.pending_eq, p.nil_eq⟩
  refine WP.of_execWithin hv fun _ hvm => ?_
  pm_exec [move]
  intro run
  have hcount : runCount (key x) (a :: as) =
      (if p.mergedTwo then 2 else 1) + runCount (key x) p.rest := by
    simpa [pm_simps] using p.runCount_eq
  have hstop : v.ptr merged = none ↔ p.mergedTwo = false := by
    cases ht : p.mergedTwo
    · simp [(tailRes.eq_of_nil (p.exhausted ht)).2,
        show u.ptr merged = none by simpa [ht, pm_simps] using p.merged_eq]
    · exact iff_of_false
        (tailRes.merged_nonempty (by simpa only [ht, ite_true] using p.merged_eq)) Bool.noConfusion
  have hcases :
      (p.mergedTwo = false → p.rest = [] ∧ runCount (key x) (a :: as) = 1) ∧
      (p.mergedTwo = true → runCount (key x) (a :: as) = 2 + runCount (key x) p.rest) :=
    ⟨fun ht => ⟨p.exhausted ht, by simpa [ht, p.exhausted ht, runCount] using hcount⟩,
      fun ht => by simpa [ht] using hcount⟩
  refine ⟨⟨tailRes.output, tailRes.permutation.trans p.permutation,
    fun k => (hkeysU ▸ tailRes.stable k).trans (p.stable k),
    by simpa [pm_simps] using tailRes.chain,
    by simpa [pm_simps] using tailRes.result_eq, by simpa [pm_simps] using tailRes.nil_eq,
    (p.frame.heap_congr (x' := x) (y' := u) rfl rfl).trans
      (tailRes.frame.heap_congr (x' := u) (y' := v.setPtr head (v.ptr result)) rfl rfl)
      (by simpa only [List.nil_append] using
        fun i hi => p.permutation.mem_iff.mp (List.mem_append_left p.rest hi))
      (fun i hi => p.permutation.mem_iff.mp hi),
    ?_, ?_, fun h => by
      rw [(tailRes.eq_of_nil (p.exhausted (hstop.mp (by simpa [pm_simps] using h)))).1]
      exact p.ordered⟩, run.mono ?_⟩
  · have ht' := tailRes.runs_le
    rw [hkeysU, runCount_of_sorted (key x) p.nonempty p.ordered] at ht'
    cases ht : p.mergedTwo
    · simp only [(hcases.1 ht).1, (hcases.1 ht).2, runCount] at ht' ⊢
      omega
    · rw [hcases.2 ht]
      omega
  · simp only [pm_simps, Fin.isValue, Fin.reduceEq, hstop]
    cases ht : p.mergedTwo
    · simp [(hcases.1 ht).2]
    · have := hcases.2 ht
      simp only [Bool.true_eq_false, false_iff]
      omega
  · cases ht : p.mergedTwo
    · obtain ⟨hrest, h1⟩ := hcases.1 ht
      simp only [passBudget, hkeysU, ht, hrest, h1, runCount, List.length_nil, List.length_cons,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpLen hpm hvm ⊢
      omega
    · have h2 := hcases.2 ht
      simp only [passBudget, ite_eq_right (show runCount (key x) (a :: as) ≠ 1 by omega),
        hkeysU, ht, ↓reduceIte, List.length_cons] at hpm hvm ⊢
      omega

/-- The empty segment requires no records. -/
@[simp] theorem segment_nil (x : State M layout) (p : Pointer) : Segment x [] p := by
  simp [Segment]

/-- A segment starting at an address requires an allocated node whose link reaches the following
node or the terminal pointer. -/
theorem segment_cons_iff (x : State M layout) (a : ℕ) (xs : List ℕ) (p : Pointer) :
    Segment x (a :: xs) p ↔ a < x.heap.length ∧
      (x.heap[a]?).bind (fun node => node.ptr 0) = xs.head?.or p ∧ Segment x xs p := by
  have hfront : front xs p = xs.head?.or p := by cases xs <;> rfl
  simp only [Segment, next, hfront]

/-- The final head and linked order, with stability, payload and space guarantees. -/
structure SortedOutput [LinearOrder M.Value] (x y : State M layout)
    (input output : List ℕ) : Prop where
  /-- The program returns the sorted list in its head register. -/
  head_eq : y.ptr head = output.head?
  /-- The sorted list is a null-terminated chain. -/
  chain : Segment y output none
  /-- Sorting retains exactly the original addresses. -/
  permutation : output.Perm input
  /-- The keys are nondecreasing along the output chain. -/
  ordered : output.Pairwise (fun a b => key x a ≤ key x b)
  /-- Records with the same key occur in their original input-chain order. -/
  stable : ∀ k, output.filter (fun a => decide (key x a = k)) =
    input.filter (fun a => decide (key x a = k))
  /-- Sorting preserves the payload of each record. -/
  key_eq : ∀ a, key y a = key x a
  /-- The heap has the same number of records after sorting. -/
  heap_length_eq : y.heap.length = x.heap.length

/-- Reading the keys along the final chain gives the reference list sort. -/
theorem SortedOutput.payloads_eq [LinearOrder M.Value] {x y : State M layout}
    {input output : List ℕ} (h : SortedOutput x y input output) :
    output.map (key y) = (input.map (key x)).mergeSort := by
  rw [show key y = key x from funext h.key_eq]
  exact ((h.permutation.map (key x)).trans (List.mergeSort_perm _ _).symm).eq_of_pairwise'
    (List.pairwise_map.mpr h.ordered) (List.pairwise_mergeSort' _ _)

private theorem exec_sortLoop [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b))
    (x : SortState M) (input : List ℕ) (hchain : Segment x input none)
    (hnd : input.Nodup) (hhead : x.ptr head = input.head?)
    (hinput : input ≠ []) (hnil : x.ptr nil = none) (hactive : x.ptr merged ≠ none) :
    ∃ y output, ExecWithin (.loopUntil (.ptrEq merged nil) (mergePass lt)) x y
        (sortBudget input.length (runCount (key x) input)) ∧ SortedOutput x y input output := by
  induction hn : runCount (key x) input using Nat.strong_induction_on generalizing x input with
  | ind r ih =>
    refine WP.exists_of (c := .loopUntil (.ptrEq merged nil) (mergePass lt)) (x := x) ?_
    cases input with
    | nil => contradiction
    | cons a as =>
      refine Program.WP.loopUntil_iter (by simp [pm_simps, hnil, hactive]) ?_
      obtain ⟨z, pass, hz⟩ := exec_mergePass lt hcmp x a as hchain hnd hhead hnil
      refine WP.of_execWithin hz fun _ hzm => ?_
      have hkeys : key z = key x := funext pass.frame.key_eq
      have hOutputSize := pass.permutation.length_eq
      by_cases hstop : z.ptr merged = none
      · have hr : r = 1 := hn ▸ pass.stop_iff.mp hstop
        refine Program.WP.loopUntil_exit (by simp [pm_simps, hstop, pass.nil_eq]) fun run =>
          ⟨pass.output, run.mono (by simp [sortBudget, passBudget, hn, hr] at hzm ⊢; omega),
            pass.head_eq, pass.chain, pass.permutation, pass.sorted_if_stop hstop,
            pass.stable, pass.frame.key_eq, pass.frame.length_eq⟩
      · have hr : 1 < r := by
          have hpos := runCount_pos (key x) (by simp : a :: as ≠ [])
          have hne : r ≠ 1 := hn ▸ fun he => hstop (pass.stop_iff.mpr he)
          omega
        have hR : runCount (key z) pass.output ≤ (r + 1) / 2 := by
          rw [hkeys]
          exact hn ▸ pass.runs_le
        obtain ⟨y, out, hy, hafter⟩ := ih (runCount (key z) pass.output) (by omega) z pass.output
          pass.chain (pass.permutation.nodup_iff.mpr hnd) pass.head_eq
          (fun he => by simp [he] at hOutputSize) pass.nil_eq hstop rfl
        refine WP.of_execWithin hy fun _ hle run => ⟨out, run.mono ?_, hafter.head_eq,
          hafter.chain, hafter.permutation.trans pass.permutation,
          by simpa only [hkeys] using hafter.ordered,
          fun k => (by simpa only [hkeys] using hafter.stable k :
            out.filter (fun i => decide (key x i = k)) =
              pass.output.filter (fun i => decide (key x i = k))).trans (pass.stable k),
          fun i => (hafter.key_eq i).trans (pass.frame.key_eq i),
          hafter.heap_length_eq.trans pass.frame.length_eq⟩
        have hbudget := sortBudget_step (n := (a :: as).length) hr hR
        rw [hOutputSize] at hle
        simp only [passBudget, hn, ite_eq_right (show r ≠ 1 by omega)] at hzm
        omega

/-- An upper bound on the number of flat instructions, including the halt, on a list of
length `n`. -/
@[expose] def instructionBound (n : ℕ) : ℕ :=
  if n = 0 then 4 else 21 * n * Nat.clog 2 n + 34 * n + 5 * Nat.clog 2 n - 4

/-- With a supplied strict key comparison, the native pointer program stably sorts any prepared
null-terminated list with distinct node addresses. The timed execution includes the halt and
initializer, and starts with the input records and head register supplied. -/
theorem executes_sort [LinearOrder M.Value] (lt : M.Test)
    (hcmp : ∀ a b, M.evalTest lt a b = decide (a < b))
    (x : State M layout) (input : List ℕ) (hchain : Segment x input none)
    (hnd : input.Nodup) (hhead : x.ptr head = input.head?) (hpc : x.pc = 0) :
    ∃ y t output, Executes (code lt).program x y t ∧
      t ≤ instructionBound input.length ∧ SortedOutput x y input output := by
  obtain ⟨z, t, output, he, hbound, hsort⟩ :
      ∃ (z : State M layout) (t : ℕ) (output : List ℕ),
        Executes (code lt).program x { z with pc := (code lt).size } t ∧
        t ≤ instructionBound input.length ∧
        SortedOutput x { z with pc := (code lt).size } input output := by
    refine WP.exists_of (c := code lt) (x := x) ?_
    pm_exec [code, clear, move, hhead]
    cases input with
    | nil =>
      refine Program.WP.loopUntil_exit (by simp [pm_simps]) fun run => ?_
      obtain ⟨time, htime, he⟩ := run.executes hpc
      exact ⟨time, [], he, by simp [instructionBound]; omega,
        by simpa [pm_simps] using hhead, segment_nil .., List.Perm.nil, List.Pairwise.nil,
        fun _ => rfl, fun _ => rfl, rfl⟩
    | cons a as =>
      obtain ⟨z, out, hz, ho⟩ := exec_sortLoop lt hcmp
        ((x.setPtr nil none).setPtr merged (some a)) (a :: as)
        (segment_heap hchain rfl) hnd (by simp [pm_simps, hhead]) (by simp)
        (by simp [pm_simps]) (by simp [pm_simps])
      refine WP.of_execWithin hz fun _ hzm run => ?_
      obtain ⟨time, htime, he⟩ := run.executes hpc
      have hb := sortBudget_initial (n := (a :: as).length)
        (by simp) (runCount_le_length (key x) (a :: as))
      simp only [instructionBound, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, key_setPtr]
        at hzm hb ⊢
      exact ⟨time, out, he, by omega, ho.head_eq, segment_heap ho.chain rfl,
        ho.permutation, ho.ordered, ho.stable, ho.key_eq, ho.heap_length_eq⟩
  exact ⟨_, t, output, he, hbound, hsort⟩

section WordRAM

open Cslib.PointerMachine.WordRAM

private theorem naturalProgram_no_create (r : Fin layout.ptrRegs) :
    Instr.create r ∉ (code (M := Natural.model) Natural.Test.lt).program := by
  let allocates : Instr Natural.model layout → Bool
    | .create _ => true
    | _ => false
  have h : ((code (M := Natural.model) Natural.Test.lt).program).any allocates = false := by decide
  intro hr
  exact (List.any_eq_false.mp h _ hr) rfl

/-- Compiling the natural-key sorter costs at most seven word-RAM instructions per pointer
instruction, including the halt, when the prepared state and execution bound fit the word size. -/
theorem wordRAM_executes_of_executes {w time limit b : ℕ} {x y : State Natural.model layout}
    (valid : x.Valid) (execution : Executes (code Natural.Test.lt).program x y time)
    (bound : time ≤ limit) (initial : x.DataValid (· ≤ b))
    (memory : Cslib.WordRAM.Fits w (nodeAddr layout (x.heap.length + limit)))
    (values : Cslib.WordRAM.Fits w (b + limit)) :
    let program := (code (M := Natural.model) Natural.Test.lt).program
    let compiler := Natural.scalars layout
    ∃ z k, k + 1 ≤ 7 * time ∧
      Cslib.WordRAM.Runs w (compiler.compile program)
        ⟨compiler.blockSize program * x.pc, encodeState compiler.encode x⟩
        ⟨compiler.blockSize program * y.pc, z⟩ k ∧ Repr compiler.encode y z ∧
      Cslib.WordRAM.step w (compiler.compile program)
        ⟨compiler.blockSize program * y.pc, z⟩ = .halt 0 := by
  obtain ⟨z, k, hcost, hruns, hrepr, hhalt⟩ :=
    Natural.executes_compile valid execution bound initial memory values
  have overhead := Natural.overhead_le_of_no_create _ naturalProgram_no_create
  exact ⟨z, k, hcost.trans (Nat.mul_le_mul_right _ overhead), hruns, hrepr, hhalt⟩

/-- From the encoded prepared list, the compiled natural-key sorter produces the same stable
linked order and payloads as the pointer sorter. For a nonempty input the bound is
`147 * N * L + 238 * N + 35 * L - 28`, where `L = Nat.clog 2 N`. The count includes halt. -/
theorem wordRAM_executes_sort {w b : ℕ} (x : State Natural.model layout)
    (input : List ℕ) (valid : x.Valid) (chain : Segment x input none) (distinct : input.Nodup)
    (head_eq : x.ptr head = input.head?) (pc : x.pc = 0) (initial : x.DataValid (· ≤ b))
    (memory : Cslib.WordRAM.Fits w
      (nodeAddr layout (x.heap.length + instructionBound input.length)))
    (values : Cslib.WordRAM.Fits w (b + instructionBound input.length)) :
    let n := input.length
    let L := Nat.clog 2 n
    let program := (code (M := Natural.model) Natural.Test.lt).program
    let compiler := Natural.scalars layout
    ∃ y output z k, SortedOutput x y input output ∧
      k + 1 ≤ (if n = 0 then 28 else 147 * n * L + 238 * n + 35 * L - 28) ∧
      Cslib.WordRAM.Runs w (compiler.compile program) ⟨0, encodeState compiler.encode x⟩
        ⟨compiler.blockSize program * y.pc, z⟩ k ∧ Repr compiler.encode y z ∧
      Cslib.WordRAM.step w (compiler.compile program)
        ⟨compiler.blockSize program * y.pc, z⟩ = .halt 0 := by
  obtain ⟨y, t, output, hrun, htime, hsorted⟩ :=
    executes_sort Natural.Test.lt (fun _ _ => rfl) x input chain distinct head_eq pc
  obtain ⟨z, k, hcost, hruns, hrepr, hhalt⟩ :=
    wordRAM_executes_of_executes valid hrun htime initial memory values
  refine ⟨y, output, z, k, hsorted, ?_, ?_, hrepr, hhalt⟩
  · refine hcost.trans ((Nat.mul_le_mul_left 7 htime).trans ?_)
    change 7 * instructionBound input.length ≤ _
    by_cases hn : input.length = 0 <;>
      simp [instructionBound, hn, Nat.mul_sub, Nat.mul_add, ← Nat.mul_assoc]
  · simpa only [pc, Nat.mul_zero] using hruns

end WordRAM

end Cslib.Algorithms.PointerMachine.MergeSort
