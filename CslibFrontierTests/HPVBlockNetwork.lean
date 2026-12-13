/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.BlockNetworks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.BlockNetwork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.GraphPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.TablePolyTime
import CslibFrontier.Foundations.Data.Nat.Log

/-! Block-counting networks of concrete fair-coin machines: summed over schedules, their
contractions are accepting counts computed directly. -/

set_option linter.privateModule false

namespace CslibFrontierTests.HPVBlockNetwork

open Turing MultiTapeMachine

/-- Emit the first coin and halt. No work tapes; the input head stays. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

-- One interval of two bits: the strings starting with `true` accept.
example : ∑ σ : MultiTapePTM.Schedule 0 1, (emitCoin.blockNetwork [] 2 σ).contraction = 2 := by
  rw [MultiTapePTM.sum_contraction_blockNetwork _ _ _ one_pos,
    show emitCoin.acceptCount [] (1 * 2) = 2 by decide]

/-- On one work tape, write every coin and move right. The first step emits its coin; then the
machine keeps walking without output. -/
private def walk : MultiTapePTM 1 Bool Bool where
  initial := false
  tr state _ _ _ bit := .step
    { inputTape := 1,
      workTapes := fun _ => (some (some bit), 1),
      output := if state then none else some bit, state := some true }
    Empty.elim Empty.elim

-- Two intervals of two bits, with windows on the work tape: half of the `16` strings accept.
example :
    ∑ σ : MultiTapePTM.Schedule 1 2, (walk.blockNetwork [true] 2 σ).contraction = 8 := by
  rw [MultiTapePTM.sum_contraction_blockNetwork _ _ _ two_pos,
    show walk.acceptCount [true] (2 * 2) = 8 by decide]

-- Each network has `2 * (3 + 1) = 8` edges and `2 * (3 + 2) = 10` vertices, degree at most `8`,
-- no loops, and entries at most `2 ^ 2`.
example (σ : MultiTapePTM.Schedule 1 2) :
    Fintype.card (MultiTapePTM.BlockEdge 1 2) = 8 ∧
      Fintype.card (Fin 2 ⊕ MultiTapePTM.BlockEdge 1 2) = 10 ∧
      (walk.blockNetwork [true] 2 σ).MaxDegreeLE 8 ∧ (walk.blockNetwork [true] 2 σ).Loopless ∧
      ∀ v x, (walk.blockNetwork [true] 2 σ).tensor v x ≤ 4 :=
  ⟨MultiTapePTM.card_blockEdge, MultiTapePTM.card_blockVertex,
    walk.maxDegreeLE_blockNetwork _ _ σ, walk.loopless_blockNetwork _ _ σ,
    walk.tensor_blockNetwork_le _ _ σ⟩

-- Executable checks under strict `module` opacity: `Fintype.card`, computable `DecidableEq`
-- separation across `control` vs `window` and all fields (`interval`, `tape`, `entry`),
-- `blockEdgeEquiv`, and `edgeTarget` on concrete control edges.
example :
    Fintype.card (MultiTapePTM.BlockEdge 2 3) = 21 ∧
      (MultiTapePTM.BlockEdge.control (k := 2) (q := 3) 0 ≠ .window 0 0 0) ∧
      (MultiTapePTM.BlockEdge.control (k := 2) (q := 3) 0 ≠ .control 1) ∧
      (MultiTapePTM.BlockEdge.window (k := 2) (q := 3) 0 0 0 ≠ .window 1 0 0) ∧
      (MultiTapePTM.BlockEdge.window (k := 2) (q := 3) 0 0 0 ≠ .window 0 1 0) ∧
      (MultiTapePTM.BlockEdge.window (k := 2) (q := 3) 0 0 0 ≠ .window 0 0 1) ∧
      (MultiTapePTM.blockEdgeEquiv 2 3 (.control 2) : ℕ) = 2 ∧
      (MultiTapePTM.blockEdgeEquiv 2 3 (.window 1 1 2) : ℕ) = 14 ∧
      MultiTapePTM.edgeTarget (fun _ _ => 0) (.control (k := 2) (q := 3) 0) = .inl 1 ∧
      MultiTapePTM.edgeTarget (fun _ _ => 0) (.control (k := 2) (q := 3) 2) =
        .inr (.control 2) := by
  decide

-- Concrete `edgeTarget` checks on `window` edges (schedule `43` moves the single work head right
-- in interval `0`, so window entry `2` reaches interval `1` while window entry `0` terminates at
-- its sink).
example :
    MultiTapePTM.edgeTarget (MultiTapePTM.scheduleOfNat 1 2 43) (.window 0 0 2) = .inl 1 ∧
      MultiTapePTM.edgeTarget (MultiTapePTM.scheduleOfNat 1 2 43) (.window 0 0 0) =
        .inr (.window 0 0 0) := by
  have h1 : MultiTapePTM.firstAfter
      (MultiTapePTM.InWindow (MultiTapePTM.scheduleOfNat 1 2 43) 0
        (MultiTapePTM.portBlock (MultiTapePTM.scheduleOfNat 1 2 43) 0 0 2)) 0 = some 1 := by
    rw [MultiTapePTM.firstAfter_eq_some_iff]
    refine ⟨by decide, ?_, fun j h0 h1 => by omega⟩
    rw [← MultiTapePTM.inWindowNum_iff]
    decide
  have h0 : MultiTapePTM.firstAfter
      (MultiTapePTM.InWindow (MultiTapePTM.scheduleOfNat 1 2 43) 0
        (MultiTapePTM.portBlock (MultiTapePTM.scheduleOfNat 1 2 43) 0 0 0)) 0 = none := by
    rw [MultiTapePTM.firstAfter_eq_none_iff]
    intro j hj
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    rw [← MultiTapePTM.inWindowNum_iff]
    decide
  exact ⟨by simp only [MultiTapePTM.edgeTarget, h1, Option.elim_some],
    by simp only [MultiTapePTM.edgeTarget, h0, Option.elim_none]⟩

end CslibFrontierTests.HPVBlockNetwork

/-! Explicit block-counting networks of concrete fair-coin machines: the letter numbering on
concrete letters, the counting identity, and the size, degree and bipartition of the networks. -/

namespace CslibFrontierTests.HPVExplicitBlockNetwork

open Turing MultiTapeMachine MultiTapePTM Cslib.Circuits.Frontier

/-- Emit the first coin and halt. No work tapes; the input head stays. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

/-- On one work tape, write every coin and move right. The first step emits its coin; then the
machine keeps walking without output. -/
private def walk : MultiTapePTM 1 Bool Bool where
  initial := false
  tr state _ _ _ bit := .step
    { inputTape := 1,
      workTapes := fun _ => (some (some bit), 1),
      output := if state then none else some bit, state := some true }
    Empty.elim Empty.elim

/-! ### The letter numbering -/

/-- With two states, one work tape and blocks of two cells, there are
`3 * (2 ^ 2 * 3) = 36` control records, numbered first. The block holding `true` twice is
contents number `2 + 2 * 3 = 8`, so letter number `44`. -/
example : (letterEquiv (k := 1) (b := 2) finTwoEquiv.symm (.inr fun _ => some true) : ℕ) = 44 :=
  by decide

/-- `controlEquiv` preserves the exact numbering of the former nested tuple equivalence. -/
example {k s b : ℕ} {State : Type} [NeZero b] (e : State ≃ Fin s)
    (c : BlockControl k State b) :
    controlEquiv e c =
      ((Equiv.prodCongr ((Equiv.optionCongr e).trans (finSuccEquiv s).symm)
        ((Equiv.prodCongr
          ((Equiv.arrowCongr (finSuccEquiv k).symm (zmodEquiv b)).trans finFunctionFinEquiv)
          OutputSummary.equivFin).trans finProdFinEquiv)).trans finProdFinEquiv)
        (c.state, c.offsets, c.track) := rfl

/-- The record of state `true` with both offsets `1` and output track `accept`: state digit `2`,
offset digits `1 + 1 * 2 = 3`, track digit `1`, so number `2 * 12 + (3 * 3 + 1) = 34`. -/
example : (letterEquiv (k := 1) (b := 2) finTwoEquiv.symm
    (.inl ⟨some true, fun _ => 1, .accept⟩) : ℕ) = 34 := by decide

/-- The code of letter `44 = 0b101100` in `(2 + 1 + 4) * 2 = 14` bits, least significant first. -/
example : List.ofFn (letterCode (k := 1) (b := 2) finTwoEquiv.symm (.inr fun _ => some true)) =
    [false, false, true, true, false, true, false, false, false, false, false, false, false,
      false] := by decide

/-! ### The counting identity -/

-- One interval of two bits: the strings starting with `true` accept.
example : ∑ σ : Schedule 0 1,
    (emitCoin.explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1))).contraction = 2 := by
  rw [sum_contraction_explicitBlockNetwork _ _ _ _ one_pos,
    show emitCoin.acceptCount [] (1 * 2) = 2 by decide]

-- Two intervals of two bits, with windows on the work tape: half of the `16` strings accept.
example : ∑ σ : Schedule 1 2,
    (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).contraction = 8 := by
  rw [sum_contraction_explicitBlockNetwork _ _ _ _ two_pos,
    show walk.acceptCount [true] (2 * 2) = 8 by decide]

/-! ### Size, degree and bipartition -/

-- Letters of `14` bits; `2 * (2 * 4 * 14) = 224` edges; `10` old vertices and `112` subdivision
-- vertices; degree at most `2 * 4 * 14 = 112`; the `10` old vertices are the rows; every table has
-- an entry for each list of bits on its ports, and every entry is at most `2 ^ 2`.
example (σ : Schedule 1 2) :
    letterBits 1 2 2 = 14 ∧
      (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).numEdges = 224 ∧
      (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).vertices.length = 122 ∧
      (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).maxDegree ≤ 112 ∧
      (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).IsRowsFirstBipartite 10 ∧
      ∀ p ∈ (walk.explicitBlockNetwork [true] 2 σ finTwoEquiv.symm).vertices,
        p.2.length = 2 ^ p.1.length ∧ ∀ a ∈ p.2, a ≤ 4 :=
  ⟨rfl, numEdges_explicitBlockNetwork .., length_vertices_explicitBlockNetwork ..,
    maxDegree_explicitBlockNetwork_le .., isRowsFirstBipartite_explicitBlockNetwork ..,
    fun _ hp => ⟨length_table_explicitBlockNetwork _ _ _ _ _ hp,
      fun _ ha => entry_le_explicitBlockNetwork _ _ _ _ _ hp ha⟩⟩

-- At the clock `t = 2`, blocks of `⌈log₂ 4⌉ = 2` steps and one interval: the network of
-- `emitCoin` is rows-first bipartite with at most `6 * 1 * 5 * 2 = 60` edges (it has
-- `2 * (1 * 1 * 10) = 20`) and degree at most `6 * 1 * 5 * ⌊log₂ 2⌋ = 30`.
example (σ : Schedule 0 1) :
    (emitCoin.explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1))).IsRowsFirstBipartite 2 ∧
      (emitCoin.explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1))).numEdges ≤ 60 ∧
      (emitCoin.explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1))).maxDegree ≤ 30 := by
  have hb : 2 ≤ 3 * Nat.log 2 2 := by
    simpa [show Nat.clog 2 (2 + 2) = 2 by decide] using
      Nat.clog_two_add_two_le_three_mul_log_two (le_refl 2)
  have h := emitCoin.admissible_explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1)) hb
    (by norm_num)
  rw [show Nat.log 2 2 = 1 by decide] at h
  simpa using h

-- Boundary checks: `card_letter_le_two_pow` holds at `b = 0`,
-- `sum_contraction_explicitBlockNetwork` requires only `e : S ≃ Fin 1` without `[Finite S]`,
-- and `admissible_explicitBlockNetwork` holds at tight `q * b = 3 * t`
-- (`t = 2, b = 2, q = 3`, `¬ (6 ≤ 2 * 2)`).
example {S : Type} (M : MultiTapePTM 0 Bool S) (e : S ≃ Fin 1) (σ : Schedule 0 3) :
    (1 + 1) * (0 ^ (0 + 1) * 3) + 3 ^ 0 ≤ 2 ^ letterBits 0 1 0 ∧
    ∑ τ : Schedule 0 1, (M.explicitBlockNetwork [] 2 τ e).contraction = M.acceptCount [] (1 * 2) ∧
    (emitCoin.explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1))).numEdges ≤
      6 * (3 * 0 + 1) * (1 + 0 + 4) * 2 := by
  have hb : 2 ≤ 3 * Nat.log 2 2 := by
    simpa [show Nat.clog 2 (2 + 2) = 2 by decide] using
      Nat.clog_two_add_two_le_three_mul_log_two (le_refl 2)
  refine ⟨card_letter_le_two_pow (k := 0) (s := 1) (b := 0),
    M.sum_contraction_explicitBlockNetwork [] 2 e one_pos, ?_⟩
  exact (emitCoin.admissible_explicitBlockNetwork [] 2 σ (Equiv.ofUnique Unit (Fin 1)) hb
    (by decide)).2.1

end CslibFrontierTests.HPVExplicitBlockNetwork

/-! The graph of the explicit block-counting networks on numbers: schedule numbers, edge targets
and ports for concrete machines, compared with the explicit networks, and the polynomial-time
certificate. -/

namespace CslibFrontierTests.HPVExplicitGraph

open Turing MultiTapeMachine MultiTapePTM Cslib.Circuits.Frontier

/-- Emit the first coin and halt. No work tapes; the input head stays. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

/-- On one work tape, write every coin and move right. The first step emits its coin; then the
machine keeps walking without output. -/
private def walk : MultiTapePTM 1 Bool Bool where
  initial := false
  tr state _ _ _ bit := .step
    { inputTape := 1,
      workTapes := fun _ => (some (some bit), 1),
      output := if state then none else some bit, state := some true }
    Empty.elim Empty.elim

/-! ### Schedule numbers -/

-- With one work tape and two intervals, the digits of `σ = 2 + 1 * 3 + 0 * 9 + 2 * 27 = 59` are
-- `2, 1` for interval `0` (input head up, work head stays) and `0, 2` for interval `1`.
example : scheduleOfNat 1 2 59 0 none = 1 ∧ scheduleOfNat 1 2 59 0 (some 0) = 0 ∧
    scheduleOfNat 1 2 59 1 none = -1 ∧ scheduleOfNat 1 2 59 1 (some 0) = 1 := by decide

-- So at the start of interval `2` the input head is back in block `0` and the work head in
-- block `1`, counted by its digits `2` and `0`.
example : scheduleBlock (scheduleOfNat 1 2 59) 2 none = 0 ∧
    scheduleBlock (scheduleOfNat 1 2 59) 2 (some 0) = 1 := by
  rw [scheduleBlock_scheduleOfNat 59 le_rfl, scheduleBlock_scheduleOfNat 59 le_rfl]
  decide

-- Summing over the `3` schedule numbers of one interval without work tapes is summing over the
-- schedules: the strings of two bits starting with `true` accept.
example : ∑ σ ∈ Finset.range (3 ^ ((0 + 1) * 1)),
    (emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 σ)
      (Equiv.ofUnique Unit (Fin 1))).contraction = 2 := by
  rw [sum_range_scheduleOfNat (fun σ => (emitCoin.explicitBlockNetwork [] 2 σ
      (Equiv.ofUnique Unit (Fin 1))).contraction),
    sum_contraction_explicitBlockNetwork _ _ _ _ one_pos,
    show emitCoin.acceptCount [] (1 * 2) = 2 by decide]

/-! ### Edge targets and ports -/

-- `emitCoin` with one interval of two steps: letters of `(1 + 0 + 4) * 2 = 10` bits. The control
-- edge `0` ends at its sink, vertex `1`. The interval has the `10` source halves as ports, the
-- sink the `10` target halves, and subdivision vertex `2 + r` the two halves of copy `r`.
example : (emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 0)
    (Equiv.ofUnique Unit (Fin 1))).vertices.map Prod.fst =
      List.range 10 :: (List.range 10).map (· + 10) ::
        (List.range 10).map fun r => [r, r + 10] := by
  rw [map_fst_vertices_explicitBlockNetwork]
  decide

-- `walk` with two intervals, every head staying except the work head, which moves right in
-- interval `0`: digits `1, 2, 1, 1`, so `σ = 1 + 2 * 3 + 9 + 27 = 43`. The block edge `(0, 0, 2)`,
-- number `2 + 2 = 4`, carries block `1`, which is in the window of interval `1`. The block edge
-- `(0, 0, 0)`, number `2`, carries block `-1`, which is not: it ends at its sink `2 + 2`.
example : edgeTargetNum 1 2 43 4 = 1 ∧ edgeTargetNum 1 2 43 2 = 4 := by decide

-- With every head staying (all digits `1`, `σ = 40`), all three block edges of interval `0` end at
-- interval `1`, and the control edge of interval `1` ends at its sink `2 + 1`.
example : edgeTargetNum 1 2 40 2 = 1 ∧ edgeTargetNum 1 2 40 3 = 1 ∧ edgeTargetNum 1 2 40 4 = 1 ∧
    edgeTargetNum 1 2 40 1 = 3 := by decide

-- So in the network of `σ = 43`, with letters of `(2 + 1 + 4) * 2 = 14` bits, interval `1` has
-- the `4 * 14` source halves of its edges and the target halves of the control edge `0` and of
-- the block edges `3` and `4`: `56 + 42 = 98` ports.
example : ((walk.explicitBlockNetwork [true] 2 (scheduleOfNat 1 2 43)
    finTwoEquiv.symm).vertices.map Prod.fst)[1]!.length = 98 := by
  rw [map_fst_vertices_explicitBlockNetwork]
  decide

/-! ### Polynomial time -/

-- The ports are polynomial-time in the schedule number (binary) and the vertex (unary).
example : MultiTapeTM.ComputableInPolyTime (fun p : ℕ × ℕ => explicitPortsNum 1 2 14 p.1 p.2)
    (MultiTapeTM.encProd MultiTapeTM.encNat MultiTapeTM.encUnary)
    (MultiTapeTM.encList MultiTapeTM.encNat) :=
  computableInPolyTime_explicitPortsNum (.const _) (.const _)
    (MultiTapeTM.ComputableInPolyTime.fst _ _) (MultiTapeTM.ComputableInPolyTime.snd _ _)

end CslibFrontierTests.HPVExplicitGraph

/-! The tables of the explicit block-counting networks on numbers: decoded letters, table entries
of a concrete machine read off the explicit network, and the polynomial-time certificate. -/

namespace CslibFrontierTests.HPVExplicitTables

open Turing MultiTapeMachine MultiTapePTM Cslib.Circuits.Frontier

/-- Emit the first coin and halt. No work tapes; the input head stays. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

/-! ### Decoding letters -/

-- With two states, one work tape and blocks of two cells there are `3 * (2 ^ 2 * 3) = 36`
-- control records. Letter `34` is the record of state `true`, both offsets `1` and output track
-- `accept` (compare the explicit block network section above), and letter `44` holds `true` twice.
example : decodeControlData (k := 1) finTwoEquiv.symm 2 34 =
    controlData ⟨some true, (fun _ => 1 : Option (Fin 1) → ZMod 2), OutputSummary.accept⟩ := by
  rw [show (34 : ℕ) = letterEquiv (k := 1) (b := 2) finTwoEquiv.symm
    (.inl ⟨some true, fun _ => 1, .accept⟩) by decide]
  simp only [letterEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd, decodeControlData_controlEquiv]

example : contentsCellNum 1 2 2 44 0 = some true ∧ contentsCellNum 1 2 2 44 1 = some true ∧
    acceptNum 1 2 2 34 = 1 ∧ acceptNum 1 2 2 44 = 0 := by decide

/-! ### Table entries of `emitCoin` -/

-- One interval of two steps; letters of `10` bits. The interval (vertex `0`) has the source
-- halves of its control edge as ports. At index `1` its leaving letter is number `1`: halted,
-- offsets `0`, output track `accept`, reached by the two coin strings starting with `true`.
example : ((emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 1)
    (Equiv.ofUnique Unit (Fin 1))).vertices[0]!.2)[1]! = 2 := by
  rw [explicitBlockNetwork_eq_explicitNetworkNum]
  decide +kernel

-- The sink of the control edge (vertex `1`) accepts letter `1` and rejects letter `0`, whose
-- output track is empty.
example : ((emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 1)
      (Equiv.ofUnique Unit (Fin 1))).vertices[1]!.2)[1]! = 1 ∧
    ((emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 1)
      (Equiv.ofUnique Unit (Fin 1))).vertices[1]!.2)[0]! = 0 := by
  rw [explicitBlockNetwork_eq_explicitNetworkNum]
  decide +kernel

-- A subdivision vertex (vertex `2`) is the equality of the bits on its two ports.
example : (emitCoin.explicitBlockNetwork [] 2 (scheduleOfNat 0 1 1)
    (Equiv.ofUnique Unit (Fin 1))).vertices[2]!.2 = [1, 0, 0, 1] := by
  rw [explicitBlockNetwork_eq_explicitNetworkNum]
  decide +kernel

/-! ### Polynomial time -/

-- The network of `emitCoin` with blocks of two steps and one interval is polynomial-time in the
-- schedule number, with `2 ^ 2 ≤ 4`.
example : MultiTapeTM.ComputableInPolyTime (fun σ : ℕ =>
    ((explicitNetworkNum (Equiv.ofUnique Unit (Fin 1)) 2 emitCoin [] 1 σ).numEdges,
      (explicitNetworkNum (Equiv.ofUnique Unit (Fin 1)) 2 emitCoin [] 1 σ).vertices))
    MultiTapeTM.encNat (MultiTapeTM.encProd MultiTapeTM.encUnary
      (MultiTapeTM.encList (MultiTapeTM.encProd (MultiTapeTM.encList MultiTapeTM.encNat)
        (MultiTapeTM.encList MultiTapeTM.encNat)))) :=
  computableInPolyTime_explicitNetworkNum (Equiv.ofUnique Unit (Fin 1)) emitCoin (.const _)
    (.const _) (fun _ => two_pos) (.const _) MultiTapeTM.ComputableInPolyTime.id' (.const 4)
    (fun _ => le_refl 4)

end CslibFrontierTests.HPVExplicitTables

/-! The block-counting network families of #1833: the networks of a concrete machine at a small
clock, their counting identity and admissibility, and the class containments conditional only
on a contraction algorithm. -/

namespace CslibFrontierTests.HPVNetworkFamilies

open Turing MultiTapeMachine MultiTapeTM Cslib.Complexity Cslib.Complexity.CountingSimulation
  Cslib.Circuits.Frontier

/-- Emit the first coin and halt. No work tapes; the input head stays. -/
private def emitCoin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

-- At the clock `t = 2`: blocks of `⌈log₂ 4⌉ = 2` steps, one interval, three schedule numbers.
example : blockLength 2 = 2 ∧ numBlocks 2 = 1 ∧ scheduleCount 1 2 = 3 ∧ paddedTime 2 = 2 := by
  decide

-- The networks of the three schedule numbers count the two accepting choice strings of two bits.
example : ∑ σ ∈ Finset.range (scheduleCount 1 2),
    (blockNetworkOf emitCoin (Equiv.ofUnique Unit (Fin 1)) ([], 2, σ)).2.contraction = 2 := by
  rw [sum_contraction_blockNetworkOf _ _ _ le_rfl, show paddedTime 2 = 2 by decide]
  decide

-- Each network is admissible at size `2` with constant `6 * 1 * 5 = 30`; it has the two old
-- vertices of its one interval as rows.
example (σ : ℕ) : ExplicitAdmissible 30 2
    (blockNetworkOf emitCoin (Equiv.ofUnique Unit (Fin 1)) ([], 2, σ)) ∧
    (blockNetworkOf emitCoin (Equiv.ofUnique Unit (Fin 1)) ([], 2, σ)).1 = 2 :=
  ⟨explicitAdmissible_blockNetworkOf _ _ _ σ le_rfl,
    show numBlocks 2 * (3 * 0 + 2) = 2 by decide⟩

-- The family of `emitCoin` blocks one head, the input head.
example : (blockNetworkFamily emitCoin (Equiv.ofUnique Unit (Fin 1))).heads = 1 := rfl

-- The class containments assume only a contraction algorithm.
example {α : Type} {enc : α ↪ List Bool} {T : ℕ → ℕ}
    (A : ContractionAlgorithm (encProd encNat ExplicitTensorNetwork.encExplicitNetwork)
      (fun G => G.2.contraction) ExplicitAdmissible)
    (hT : TimeConstructible T) (hTn : ∀ n, max n 2 ≤ T n) :
    NTIME enc T ⊆ ⋃ C, DTIME enc fun n => 2 ^ (C * T n / Nat.sqrt (Nat.log 2 (T n))) :=
  NTIME_subset_iUnion_DTIME_of_contractionAlgorithm A hT hTn

end CslibFrontierTests.HPVNetworkFamilies
