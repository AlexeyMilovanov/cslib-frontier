/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.SolveInput
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Data.Fin.Embedding
import CslibFrontier.Algorithms.Lean.MaxFlow.LevelGraph
import Mathlib.Tactic.FinCases

/-! # Word-RAM matroid intersection end-to-end and stage regression tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionSolve

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private abbrev b : Block := ⟨0, 1⟩
private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def ask : Code .standard 9 := .op (.const 8 1)
private def M : Matroid (Fin 1) := Matroid.freeOn Set.univ

private theorem routine : IndepRoutine g 6 32 1 b (fun _ => true) ask := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

example : ∃ (s C : ℕ) (code : Code .standard (4 + ((13 + searchRegisters s 9) +
    (13 + searchRegisters s 9)))) (d z : Data (4 + ((13 + searchRegisters s 9) +
    (13 + searchRegisters s 9)))),
    (∀ j, d.mem j = 57) ∧ ExecWithin 6 code d z (9 + 2 * (4 + C * 16 +
      (13 + searchRegisters s 9) + 3)) ∧ z.mem 0 = 1 ∧
      CertifiedOutput M M Finset.univ 1 10 z.mem := by
  obtain ⟨s, C, fr, args, _, dis, solvers⟩ := exists_solver_code
  obtain ⟨code, run⟩ := solvers g ask ask
  obtain ⟨d, dm, hb, p, setup⟩ := exists_solver_input (w := 6) fr args dis g b 1 10
    (fun _ => 57) (fun _ => by decide) (by decide) (by decide)
  have correct (S : Finset (Fin b.length)) : true = true ↔ M.Indep (S : Set (Fin b.length)) := by
    simp [M, Matroid.freeOn_indep_iff]
  obtain ⟨z, I, hz, bits, cert⟩ := run b (fun _ => true) (fun _ => true) 1 10 d correct correct hb
    p setup routine routine (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U, mask, hmax, rank⟩ := cert
  have both : IsCommonIndep M M (Finset.univ : Finset (Fin 1)) := ⟨(correct _).mp rfl,
    (correct _).mp rfl⟩
  have hall := Finset.eq_of_subset_of_card_le (Finset.subset_univ I) (hmax.2.2 _ (by rfl) both)
  subst I
  exact ⟨s, C, code, d, z, fun j => congrFun dm j, hz, by
    simpa [Block.read, b, membership] using bits (0 : Fin 1), U, mask, hmax, rank⟩

end CslibFrontierTests.MatroidIntersectionSolve

namespace CslibFrontierTests.MatroidIntersectionAugment

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def initial (p : List ℕ) : Data 6 := ⟨![4, 0, p.length, 1, 0, 0], fun a =>
    if a < 3 then p.getD a 0 else if a = 3 then 7 else if a = 4 then 1 else 0⟩

private def run (p : List ℕ) : Option (List ℕ) :=
  (augment.eval 4 p.length (initial p)).map fun (d, t) =>
    [t, d.regs 1, d.mem 3, d.mem 4, d.mem 5, d.mem 6]

/-- The three-word walk, the three-bit initial set and every bounded address in this
fixture satisfy the exact hypotheses used by the augmentation theorem. -/
example : AugmentInput 4 ⟨4, 3⟩ ([1, 0, 2] : List (Fin 3)) {0} (initial [1, 0, 2]) := by
  constructor
  all_goals first
    | decide
    | unfold Block.HoldsList Block.Realizes; decide
    | unfold Block.Realizes; decide
    | intro a ha hl ho; change 4 ≤ a ∧ a < 4 + 3 at ho; change a < 3 at hl; omega

/-- A phase caller obtains its preserved registers from the public static frame. -/
example : augment.size = 9 ∧ augment.Preserves 0 ∧ augment.Preserves 2 ∧ augment.Preserves 3 :=
  ⟨by decide, augment_preserves (by decide), augment_preserves (by decide),
    augment_preserves (by decide)⟩

/-- The exchange search supplies three vertices. The RAM removes the middle edge, adds the
two outside edges, advances the cursor, and preserves the adjacent sentinel. -/
example :
    (match exchSearch [0, 1, 2] (exchTables (α := Fin 3)
        (fun S => decide (¬(0 ∈ S ∧ 2 ∈ S))) (fun S => decide (¬(0 ∈ S ∧ 1 ∈ S)))
        [0, 1, 2] {0}) with
      | .inl p => run (p.map Fin.val)
      | .inr _ => none) = some [26, 3, 7, 0, 1, 1] := by decide

/-- The empty path does not write any membership word. -/
example : run [] = some [2, 0, 7, 1, 0, 0] := by decide

/-- Visiting the same vertex twice cancels both toggles. This distinguishes the hardware
operation from symmetric difference with the set of a walk that has repeated vertices. -/
example : run [1, 1] = some [18, 2, 7, 1, 0, 0] := by decide

end CslibFrontierTests.MatroidIntersectionAugment

namespace CslibFrontierTests.MatroidIntersectionCandidate

open Cslib.WordRAM Cslib.Algorithms.WordRAM.MatroidIntersection

private def sample : Data 9 where
  regs := ![3, 0, 2, 0, 1, 0, 0, 0, 8]
  mem := fun a => if a = 3 ∨ a = 4 then 1 else 0

private def observe : Code .standard 9 :=
  .seq (readAt 5 6 0 1) (.seq (readAt 5 7 0 2) (.op (.store 8 7)))

private def results (exchange : Bool) : Option (List ℕ) :=
  let code := withCandidate (Fin.castAddEmb 3) exchange observe
  (code.eval 4 0 sample).map fun (d, t) =>
    [t, d.regs 6, d.regs 7, d.mem 3, d.mem 4, d.mem 5, d.mem 8]

/-- The insertion exposes (one, one) to the callee, then restores (one, one, zero). -/
example : results false = some [9, 1, 1, 1, 1, 0, 1] := by decide

/-- An exchange clears the erased index temporarily and preserves both callee outputs. -/
example : results true = some [13, 0, 1, 1, 1, 0, 1] := by decide

/-- At two bits the addition computing address five faults before the callee is run. -/
example : ((withCandidate (Fin.castAddEmb 3) false observe).eval 2 0
    (sample.set 8 3)).isNone = true := by decide

end CslibFrontierTests.MatroidIntersectionCandidate

namespace CslibFrontierTests.MatroidIntersectionMatrix

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def input {n : ℕ} (T : ExchTables (Fin n)) : Data 12 :=
  let N := 2 + n
  let start := 2 + N * N
  let a := start + T.sources.length
  let b := a + T.sinks.length
  let c := b + 2 * T.arcs₁.length
  let endPos := c + 2 * T.arcs₂.length
  let raw := T.sources.map Fin.val ++ T.sinks.map Fin.val ++
    (T.arcs₁ ++ T.arcs₂).flatMap fun e => [e.1.val, e.2.val]
  ⟨![1, start, a, b, c, endPos, N, 1, 2, 0, 0, 0], fun j =>
    if j < start then 7 else raw.getD (j - start) 0⟩

private def run {n : ℕ} (T : ExchTables (Fin n)) : Option (ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  let N := 2 + n
  let start := 2 + N * N
  (buildMatrix.eval 8 (N * N + (input T).regs 5) (input T)).map fun (z, t) =>
    (t, (List.range (N * N)).map fun j => z.mem (1 + j), z.mem 0, z.mem (start - 1), z.regs 1)

private def table : ExchTables (Fin 3) := ⟨[2], [0], [(1, 0)], [(1, 2)]⟩

/-- The concrete evaluator fixture meets the input layout of the matrix and search theorems. -/
example : MatrixInput 8 1 table (input table) := by
  constructor <;> first | decide | unfold Block.HoldsList Block.Realizes; decide

/-- The generated edges are precisely source → 2 → 1 → 0 → sink. All other matrix words
are cleared even when the initial buffer is dirty. -/
example : run table = some (157,
    [0, 0, 0, 0, 1,
     0, 0, 0, 0, 0,
     0, 1, 0, 0, 0,
     0, 0, 1, 0, 0,
     0, 0, 0, 1, 0], 7, 7, 33) := by decide

/-- A phase produced by the verified solver has two endpoints and four exchange pairs. -/
example : (run (exchTables (α := Fin 3)
    (fun S => decide (¬(0 ∈ S ∧ 2 ∈ S))) (fun S => decide (¬(0 ∈ S ∧ 1 ∈ S)))
    (List.finRange 3) {0})).map Prod.fst = some 181 := by decide

/-- With no candidates the two virtual vertices still require a cleared 2 × 2 matrix. -/
example : run (⟨[], [], [], []⟩ : ExchTables (Fin 0)) = some (29, [0, 0, 0, 0], 7, 7, 6) := by
  decide

end CslibFrontierTests.MatroidIntersectionMatrix

namespace CslibFrontierTests.MatroidIntersectionOracleSearch

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection
open Cslib.Algorithms.WordRAM.EdmondsKarp

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def ask : Code .standard 9 := .op (.const 8 1)
private def b : Block := ⟨0, 1⟩
private def c : Ctx := ⟨3, 1, 10, 1⟩
private def mat : Fin 16 → ℕ := ![1, 57, 57, 57, 57, 57, 3, 1, 2, 57, 57, 0, 10, 19, 0, 1]
private def oracle : Fin 14 → ℕ := ![57, 57, 57, 57, 57, 0, 57, 57, 0, 1, 57, 1, 10, 57]

private theorem routine : IndepRoutine g 6 32 1 b (fun _ => true) ask := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

/-- The exported program has a real, bounded successful execution starting from a dirty matrix
and empty membership bitmap. The single original vertex is still absent from that bitmap. -/
example : ∃ (s C : ℕ) (code : Code .standard ((16 + s) + 14)) (d z : Data ((16 + s) + 14)),
    d.mem 10 = 57 ∧ ExecWithin 6 code d z (2 + C * 16) ∧ z.mem 0 = 0 ∧
      z.mem (distAddr c 1) < 3 := by
  obtain ⟨s, C, fr, args, _, hdis, run⟩ := exists_oracleSearch_code
  obtain ⟨code, run⟩ := run g ask ask
  let bfsRegs : Fin s → ℕ := Function.extend args (WordEncoding.encode (c, 0))
    (fun i => if i = fr then 25 else 57)
  let d : Data ((16 + s) + 14) :=
    ⟨Fin.addCases (Fin.addCases mat bfsRegs) oracle, fun i => if i = 0 then 0 else 57⟩
  have ha (i : Fin 5) : bfsRegs (args i) = WordEncoding.encode (c, 0) i :=
    args.injective.extend_apply _ _ i
  have hf : bfsRegs fr = 25 := by
    simp [bfsRegs, Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hdis i hi)]
  have hb : d.Bounded 6 := by
    constructor
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa [d] using (show ∀ i, Fits 6 (mat i) by decide) j
        · change Fits 6 (Fin.addCases (Fin.addCases mat bfsRegs) oracle _)
          rw [Fin.addCases_left, Fin.addCases_right]
          by_cases hj : ∃ i, args i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [ha]
            exact (show ∀ i : Fin 5, Fits 6 (WordEncoding.encode (c, 0) i) by decide) i
          · rw [show bfsRegs j = (if j = fr then 25 else 57) from
                Function.extend_apply' _ _ _ hj]
            split <;> decide
      · simpa [d] using (show ∀ i, Fits 6 (oracle i) by decide) j
    · intro j
      change Fits 6 (if j = 0 then 0 else 57)
      split <;> decide
  have hrow : RowRegisters g b none ((d.comap (Fin.natAdd (16 + s))).comap (Fin.natAdd 5)) := by
    refine ⟨?_, fun i hi => False.elim (Option.not_mem_none i hi), ?_, ?_, ?_⟩ <;>
      simp only [Data.comap_regs, d, Fin.addCases_right] <;> decide
  have hregs : OracleSearchRegisters fr args 1 1 10 (d.comap (Fin.castAdd 14)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [d, mat, Data.comap]
    · funext i
      fin_cases i <;> simp [d, mat, Data.comap]
    · funext i
      simpa [d, Data.comap, c] using ha i
    · simpa [d, Data.comap, hf] using (show 10 + ekScratch 3 ≤ 25 by decide)
  have mem : b.Realizes d.mem (membership (∅ : Finset (Fin 1))) := by
    change (Block.mk 0 1).Realizes (fun i => if i = 0 then 0 else 57) (membership ∅)
    unfold Block.Realizes
    decide
  obtain ⟨z, hz, hbitmap, _, _, hreach, _⟩ := run b (fun _ => true) (fun _ => true) ∅ 1 10 d hb
    mem hrow hregs routine routine (by decide) (by decide) (by decide)
    (by simp only [d, Fin.addCases_right]; decide) (by simp only [d, Fin.addCases_right]; decide)
  refine ⟨s, C, code, d, z, by rfl, ?_, ?_, hreach.mpr (by decide)⟩
  · convert hz using 1
    change 2 + C * 16 = 2 * (1 - (∅ : Finset (Fin 1)).card) *
      (1 + (∅ : Finset (Fin 1)).card) + C * 16
    rfl
  · exact hbitmap (0 : Fin 1)

end CslibFrontierTests.MatroidIntersectionOracleSearch

namespace CslibFrontierTests.MatroidIntersectionOracleTables

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def bitmap : Block := ⟨2, 4⟩
private def readZero : Code .standard 9 := .op (.load 8 0)
private def accepts (S : Finset (Fin 4)) : Bool := decide (0 ∈ S)

private def initial (x : ℕ) : Data 9 :=
  ⟨![2, x, 0, 0, 1, 0, 4, 7, 0], fun a =>
    if 2 ≤ a ∧ a < 6 then (if a = 2 ∨ a = 4 then 1 else 0) else 15⟩

private def run (x : Option (Fin 4)) : Option (ℕ × List ℕ × List ℕ) :=
  ((scanOutside g x.isSome readZero).eval 4 4 (initial (x.elim 0 Fin.val))).map fun (d, t) =>
    (t, (List.range (d.regs 7 - 7)).map fun k => d.mem (7 + k),
      [d.mem 1, d.mem 2, d.mem 3, d.mem 4, d.mem 5, d.mem 6, d.mem (d.regs 7)])

/-- The loaded word supplies the correct answer for every represented candidate, and the supplied
routine leaves all caller memory and the seven protected control registers intact. -/
example : IndepRoutine g 4 15 1 bitmap accepts readZero := by
  constructor
  intro S d _ hbase hm
  change Finset (Fin 4) at S
  refine ⟨d.set 8 (d.mem (d.regs 0)), 1, Exec.load, le_rfl, ?_, ?_, fun _ _ => rfl⟩
  · change (d.set 8 (d.mem (d.regs 0))).regs 8 = (decide ((0 : Fin 4) ∈ S)).toNat
    have hz := hm (0 : Fin 4)
    change d.regs 0 = 2 at hbase
    change d.mem 2 = (if (0 : Fin 4) ∈ S then 1 else 0) at hz
    by_cases h : (0 : Fin 4) ∈ S <;> simp [hbase, hz, h]
  · exact fun i _ hi => Function.update_of_ne hi _ _

private def tables := exchTables accepts accepts (List.finRange 4) ({0, 2} : Finset (Fin 4))

/-- The two accepted source labels match the actual solver. The bitmap and both adjacent
sentinels retain their original values. -/
example : run none = some (48, tables.sources.map Fin.val, [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- Removing vertex zero makes both exchange candidates fail the actual routine. -/
example : run (some 0) = some (52, [], [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- The other inside vertex yields both pairs in the order of the solver's first arc table. -/
example : run (some 2) = some (60, tables.arcs₁.flatMap (fun e => [e.1.val, e.2.val]),
    [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- A zero-length scan exits immediately. -/
example : ((scanOutside g false readZero).eval 4 0 ((initial 0).set 6 0)).map Prod.snd =
    some 2 := by decide

end CslibFrontierTests.MatroidIntersectionOracleTables

namespace CslibFrontierTests.MatroidIntersectionSearch

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection
open Cslib.Algorithms.Lean.MaxFlow

private def table : ExchTables (Fin 3) := ⟨[2], [0], [(1, 0)], [(1, 2)]⟩

/-- Source → 2 → 1 → 0 → sink. Reversing the second-matroid pair creates the arc 2 → 1. -/
example : let A := (searchNetwork table).cap
    [A 0 4, A 4 3, A 3 2, A 2 1, A 3 4, A 1 2, A 4 0] = [1, 1, 1, 1, 0, 0, 0] := by decide

example : (Network.Flow.zero (searchNetwork table)).resDist (searchNetwork table).t < 5 :=
  (searchNetwork_dist_lt_iff table).mpr (by decide)

/-- Removing the only arc into the target disconnects the sink. -/
example : let T := { table with arcs₁ := [] }
    ¬(Network.Flow.zero (searchNetwork T)).resDist (searchNetwork T).t < 5 := by
  intro T
  exact fun h => (by decide : ¬(exchSearch (List.finRange 3) T).isLeft)
    ((searchNetwork_dist_lt_iff T).mp h)

/-- One vertex accepted by both tests gives a path of two virtual edges. -/
example : let T : ExchTables (Fin 1) := ⟨[0], [0], [], []⟩
    (searchNetwork T).cap 0 2 = 1 ∧ (searchNetwork T).cap 2 1 = 1 := by decide

private def tied : ExchTables (Fin 2) := ⟨[0, 1], [0, 1], [], []⟩

private def predMem (a : ℕ) : ℕ := if a = 8 then 77 else if a = 9 then 3 else 0

/-- Either candidate is a one-vertex shortest walk. The physical predecessor of the sink at
address nine is the second candidate, and the pure search chooses the first. The source
predecessor at address eight holds an arbitrary word. -/
example : ∃ p, Cslib.Reachability.IsShortestSrcTgtWalk (List.finRange 2) tied.arc tied.src
    tied.tgt p ∧ exchSearch (List.finRange 2) tied ≠ .inl p := by
  obtain ⟨p, hp, -, hc⟩ := exists_shortestWalk_of_predecessors tied predMem 8
    (by rw [← Network.Flow.bfsDist_eq_resDist]; decide)
    (by simp only [← Network.Flow.bfsDist_eq_resDist]; decide)
  refine ⟨p, hp, fun he => ?_⟩
  have hp₀ : exchSearch (List.finRange 2) tied = .inl [0] := by decide
  obtain rfl : p = [0] := Sum.inl.inj (he.symm.trans hp₀)
  exact (by decide : ¬[1, 2, 0].IsChain (fun a b => predMem (8 + a) = b)) hc

end CslibFrontierTests.MatroidIntersectionSearch

namespace CslibFrontierTests.MatroidIntersectionSeparator

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def result (sink : ℕ) (dist : List ℕ) : Option (ℕ × List ℕ) :=
  let data : Data 5 := ⟨![2, 2 + dist.length, 2 + dist.length, 1, 0], fun j =>
    if j = 0 then 9 else if j = 1 then sink else dist.getD (j - 2) 7⟩
  (finishSearch.eval 4 dist.length data).map fun (z, t) =>
    (t, z.regs 4 :: (List.range (dist.length + 3)).map z.mem)

/-- Vertex zero is the only source, vertex one is the only target, and no exchange pairs
exist at the empty set. The search returns exactly the reachable original vertex. The RAM
selects its stopping branch and writes the complement next to the virtual sink distance. -/
example : exchSearch (List.finRange 2) (exchTables (α := Fin 2)
      (fun S => decide (1 ∉ S)) (fun S => decide (0 ∉ S)) (List.finRange 2) ∅) = .inr [0] ∧
    result 4 [1, 4] = some (19, [0, 9, 4, 0, 1, 7]) := by decide

/-- Finite sink distance leaves even the non-Boolean distance words untouched and returns one. -/
example : result 3 [1, 2] = some (4, [1, 9, 3, 1, 2, 7]) := by decide

/-- A graph with only the virtual endpoints takes the stopping branch and writes no bitmap cell. -/
example : result 2 [] = some (7, [0, 9, 2, 7]) := by decide

end CslibFrontierTests.MatroidIntersectionSeparator

namespace CslibFrontierTests.MatroidIntersectionTables

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def noLoop : Code .standard 9 :=
  .seq (.op (.const 5 1)) (.seq (.op (.load 8 0)) (.op (.bin .sub 8 5 8)))
private def free : Code .standard 9 := .op (.const 8 1)
private def accepts (S : Finset (Fin 3)) : Bool := decide (0 ∉ S)
private def start : Data (5 + 9) :=
  ⟨![27, 27, 27, 27, 27, 2, 27, 27, 0, 1, 27, 3, 7, 27],
    fun a => if 2 ≤ a ∧ a < 5 then (if a = 3 then 1 else 0) else 27⟩
private def tables := exchTables accepts (fun _ => true) (List.finRange 3) ({1} : Finset (Fin 3))

private def b : Block := ⟨2, 3⟩

private theorem loopRoutine : IndepRoutine g 5 24 3 b accepts noLoop := by
  constructor
  intro S d _ hbase hm
  change Finset (Fin 3) at S
  let a := d.set 5 1
  let a' := a.set 8 (a.mem (a.regs 0))
  have h₁ : Exec 5 (Code.op (B := .standard) (.const 5 1)) d a 1 := Exec.const (by decide)
  have h₂ : Exec 5 (Code.op (B := .standard) (.load 8 0)) a a' 1 := Exec.load
  have hone : a'.regs 5 = 1 := by simp [a', a]
  have fit : Fits 5 (a'.regs 5 - a'.regs 8) := by
    rw [hone]
    exact (show Fits 5 1 by decide).of_le (Nat.sub_le ..)
  have h₃ := Exec.bin (x := a') (f := .sub) (d := (8 : Fin 9)) fit
  refine ⟨_, 3, h₁.seq (h₂.seq h₃), le_rfl, ?_, ?_, fun _ _ => rfl⟩
  · have hz := hm (0 : Fin 3)
    change d.regs 0 = 2 at hbase
    change d.mem 2 = (if (0 : Fin 3) ∈ S then 1 else 0) at hz
    change (a'.set 8 (a'.regs 5 - a'.regs 8)).regs 8 = (accepts S).toNat
    have val : a'.regs 8 = d.mem 2 := by simp [a', a, hbase]
    by_cases hI : (0 : Fin 3) ∈ S <;> simp [hone, val, hz, hI, accepts]
  · intro i h₅ h₈
    change (a'.set 8 (a'.regs 5 - a'.regs 8)).regs i = d.regs i
    simp [a', a, Function.update_of_ne h₈, Function.update_of_ne h₅]

private theorem freeRoutine : IndepRoutine g 5 24 1 b (fun _ => true) free := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

/-- The explicit bitmap and both callback contracts instantiate the full theorem. Its instruction
budget is 16 callback instructions plus 307 host instructions on this three-vertex example. -/
example : ∃ z, ExecWithin 5 (buildExchangeTables g noLoop free) start z 323 ∧ z.regs 4 = 16 := by
  have hb : start.Bounded 5 := by
    refine ⟨by decide, fun j => ?_⟩
    simp only [start]
    split <;> first | split <;> decide | decide
  obtain ⟨z, run, _, ends⟩ :=
    buildExchangeTables_exec g b accepts _ noLoop free loopRoutine freeRoutine
      ({1} : Finset (Fin 3)) start hb (by constructor <;> decide)
      (by unfold Block.Realizes; decide) (by decide) (by decide) (by decide)
  exact ⟨z, run.mono (by decide), congrFun ends 4⟩

private def result (n : ℕ) :=
  ((buildExchangeTables g noLoop free).eval 5 n (start.set 11 n)).map fun (z, t) =>
    (t, (List.finRange 5).map fun i => z.regs (Fin.castAdd 9 i),
      (List.range (z.regs 4 - z.regs 0)).map fun j => z.mem (z.regs 0 + j),
      [z.mem 1, z.mem 2, z.mem 3, z.mem 4, z.mem 6, z.mem (z.regs 4)])

/-- The four computed segments equal the solver's filtered arrays, all five boundary words
are written, and the bitmap and adjacent cells retain their initial values. -/
example : result 3 = some (245, [7, 8, 10, 12, 16],
    tables.sources.map Fin.val ++ tables.sinks.map Fin.val ++
      tables.arcs₁.flatMap (fun e => [e.1.val, e.2.val]) ++
      tables.arcs₂.flatMap (fun e => [e.1.val, e.2.val]), [27, 0, 1, 0, 27, 27]) := by
  decide +kernel

/-- All four empty loops terminate and write coincident delimiters without changing memory. -/
example : result 0 = some (17, [7, 7, 7, 7, 7], [], [27, 0, 1, 0, 27, 27]) := by decide +kernel

end CslibFrontierTests.MatroidIntersectionTables

namespace CslibFrontierTests.MatroidIntersectionTraceback

open Cslib.WordRAM Cslib.Algorithms.WordRAM.MatroidIntersection

private def data (last : ℕ) : Data 8 :=
  ⟨![0, 25, 9, 9, 9, 9, 8, 12], fun i =>
    if i = 1 then last else if i = 4 then 2 else if i = 2 then 3 else if i = 8 then 1
    else if i = 11 then 27 else if i = 15 then 29 else 0⟩

private def run (last : ℕ) : Option (List ℕ) :=
  (tracebackAugment.eval 5 4 (data last)).map fun (d, t) =>
    [t, d.mem 1, d.mem 2, d.mem 4, d.mem 8, d.mem 9, d.mem 10,
      d.mem 11, d.mem 12, d.mem 13, d.mem 14, d.mem 15]

example : run 4 = some [54, 4, 3, 2, 0, 1, 1, 27, 2, 0, 1, 29] := by decide +kernel

-- A direct link between the two sentinel vertices emits no label and performs no toggle.
example : run 0 = some [9, 0, 3, 2, 1, 0, 0, 27, 0, 0, 0, 29] := by decide +kernel

open Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.Lean.MaxFlow

private def tiedData (i : Fin 2) : Data 8 :=
  ⟨![8, 0, 0, 0, 0, 0, 4, 12], fun a => if a = 9 then i.val + 2 else 0⟩

/-- Both free matroids accept either candidate. For each possible predecessor at the sink,
the combined theorem identifies the selected singleton walk, its emitted label and its bitmap. -/
example (i : Fin 2) :
    let M := Matroid.freeOn (Set.univ : Set (Fin 2))
    IsShortestExchAugWalk M M Finset.univ ∅ [i] ∧
      ∃ z, Exec 4 tracebackAugment (tiedData i) z 24 ∧ z.mem 12 = i.val ∧
        ∀ j : Fin 2, z.mem (4 + j.val) = if j = i then 1 else 0 := by
  intro M
  let b : Block := ⟨4, 2⟩
  have hind (S : Finset (Fin 2)) : true = true ↔ M.Indep (S : Set (Fin 2)) := by simp [M]
  obtain ⟨p, z, short, -, chain, stored, run, bits, -⟩ :=
    tracebackAugment_exec_of_predecessors (w := 4) b (indep₁ := fun _ => true)
      (indep₂ := fun _ => true) hind hind ∅ (tiedData i) rfl
      (by unfold Block.Realizes; decide +revert)
      (by decide +revert) (by decide) (by decide +revert)
      (by
        intro a ha _ ho
        change 12 ≤ a at ha
        change 4 ≤ a ∧ a < 6 at ho
        omega)
      (by rw [← Network.Flow.bfsDist_eq_resDist]; decide)
      (by simp only [← Network.Flow.bfsDist_eq_resDist]; revert i; decide)
  have hle := short.2 [i] (by
    simp [M, b, IsExchAugWalk, IsExchSource, IsExchSink, IsExchWalk])
  have hpos := List.length_pos_iff_ne_nil.mpr short.1.choose
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (le_antisymm hle hpos)
  have hji : i = j := Fin.ext (Nat.add_right_cancel (show i.val + 2 = j.val + 2 from chain.rel))
  subst j
  refine ⟨by simpa [b] using short, z, run, (Block.holdsList_cons_iff.mp stored).1, fun j => ?_⟩
  simpa [b, membership, Block.read, Finset.symmDiff_def] using bits j

/-- The evaluator also returns the selected label and exactly one set bit in 24 instructions. -/
example : ∀ i : Fin 2,
    (tracebackAugment.eval 4 2 (tiedData i)).map (fun (z, t) => [t, z.mem 12, z.mem 4, z.mem 5]) =
      some [24, i.val, if i = 0 then 1 else 0, if i = 1 then 1 else 0] := by decide +kernel

end CslibFrontierTests.MatroidIntersectionTraceback
