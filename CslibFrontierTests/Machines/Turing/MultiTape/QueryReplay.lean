/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NodeReplyCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayLoadCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierChunkTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierTotal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.InputLength
import CslibFrontierTests.Machines.Turing.MultiTape.NativeBlockCodec
import CslibFrontierTests.Machines.Turing.MultiTape.QueryReplayGate
import Mathlib.Tactic.FinCases

/-!
# Local input-query replay, access, loading, providers, supplier, chunk and node-reply regressions
-/

set_option linter.privateModule false

namespace CslibFrontierTests.QueryReplay

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay

/-- Read once, write the symbol, emit an accepting bit and halt. -/
private def reader : MultiTapeTM 1 Bool Unit := MultiTapeTM.ofTr () fun _ input _ =>
    { inputTape := .zero, workTapes := fun _ => (some input, .zero),
      output := some true, state := none }

private def state (pos : ℕ) : Config 1 Unit :=
  ⟨1, 1, 1, pos, some (), fun _ => 1, fun _ => [0, 1, 0], .empty⟩

example : (tick reader (state 0) (some true)).cells 0 = [0, 0, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide
example : (tick reader (state 1) (some true)).cells 0 = [0, 2, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide
example : (tick reader (state 2) (some true)).cells 0 = [0, 0, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide
example : (tick reader (state 1) (some true)).track = .accept := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide
example : (tick reader { state 1 with track := .accept } (some true)).track = .other := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide

example : (applyAction (state 1)
    { inputTape := .neg, workTapes := fun _ => (none, .zero), output := none,
      state := none }).cells 0 = [0, 1, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
example : (applyAction (state 1)
    { inputTape := .neg, workTapes := fun _ => (some none, .zero), output := none,
      state := none }).cells 0 = [0, 0, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  decide

example : (tick reader { state 1 with control := none, remaining := 2 } (some true)).remaining
    = 1 := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
example : (tick reader { state 1 with control := none, remaining := 2 } (some true)).cells 0
    = [0, 1, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
example : ((machine reader).runFrom [true] (state 1) 1).cells 0 = [0, 2, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide
example : ((machine reader).runFrom [true] (state 0) 1).cells 0 = [0, 0, 0] := by
  dsimp [tick, reader, state, applyAction,
    MultiTapeNTM.ConfigurationGraph.inputSymbol, MultiTapeNTM.ConfigurationGraph.inputMove,
    machine, QueryMachine.runFrom, QueryMachine.step]
  simp only [MultiTapeTM.tr_ofTr]
  decide

example : (encConfig (state 1)).length ≤ 1024 * (1 + 1) *
    (1 + Nat.log2 1 + Nat.card (Option Unit) +
      Nat.card OutputSummary + 1) := by
  apply length_encConfig_le <;> decide

-- `encConfig` preserves the exact encoded words of the former `Config.equivProd` tuple encoding.
example {k : ℕ} {Q : Type} [Finite Q] (s : Config k Q) :
    encConfig s =
      encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd (encFinite (Option Q)) (encProd (encPi encNat)
          (encProd (encPi (encList encNat)) (encFinite OutputSummary)))))))
        (s.inputLength, s.width, s.remaining, s.inputPos, s.control, s.heads, s.cells, s.track) :=
  rfl

/-! ## Access, input-length scanner, and bounds -/

example : QueryMachine.InputLength.machine.run [] 1 = ⟨0, true⟩ := rfl
example : QueryMachine.InputLength.machine.run [false, true, false] 4 = ⟨3, true⟩ := rfl
example : QueryMachine.InputLength.machine.run [false, true, false] 10 = ⟨3, true⟩ := rfl
example (s : QueryMachine.InputLength.State) :
    QueryMachine.InputLength.encState s = encProd encNat encBool (s.index, s.halted) := rfl

example : inputResidue 4 0 = 3 := rfl
example : inputResidue 4 1 = 0 := rfl
example : inputResidue 4 6 = 1 := rfl
example : inputResidue 0 100 = 0 := rfl
example : workResidue 4 9 = 1 := rfl

example : (rawResult { state 0 with width := 4 }).2.1 none = 3 := rfl
example : (rawResult { state 1 with width := 4, heads := fun _ => 9 }).2.1 (some 0) = 1 := rfl
example : (rawResult { state 0 with width := 0 }).2.1 none = 0 := rfl

example : (loadView (k := 0) (Q := Unit) 3 1 (fun _ => -100)
    ⟨⟨some (), fun _ => 0, .empty⟩, Fin.elim0⟩).inputPos = 0 := by decide

private def view : View 1 Unit 2 :=
  ⟨⟨some (), fun _ => 1, .empty⟩, fun _ port residue =>
    if port = 0 then none else some (residue = 0)⟩

private def origin : Option (Fin 1) → ℤ := fun _ => -1

example : (loadView 3 2 origin view).inputPos = 0 := by decide
example : ((machine reader).runFrom [true] (loadView 1 2 origin view) 2).remaining = 0 := by
  rw [remaining_runFrom]; rfl

end CslibFrontierTests.QueryReplay

namespace CslibFrontierTests.QueryReplayLoad

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay QueryReplay.Load

private def raw : RawResult 1 (Fin 1) :=
  (some 0, fun head => head.elim 5 (fun _ => 7), .empty, fun _ => [0, 1, 2, 0, 1, 2])

example : inputPos 3 2 0 0 5 = 2 := rfl
example : inputPos 3 2 0 1 5 = 0 := rfl
example : inputPos 3 2 100 0 5 = 0 := rfl
example : inputPos 3 2 0 100 5 = 0 := rfl
example : inputPos 3 2 1 0 5 = 4 := rfl
example : (load ⟨3, 2, ⟨0, 1⟩, raw⟩).heads 0 = 3 := rfl
example : (load ⟨3, 1000000000, ⟨0, 1⟩, raw⟩).cells 0 = [0, 1, 2, 0, 1, 2] := rfl
example : CanonicalWindows 2 raw := by simp [CanonicalWindows, raw]

example : load ⟨3, 2, ⟨0, 1⟩, raw⟩ = loadView 3 2 (fun _ => -1) (raw.toView 2) :=
  load_eq_loadView 3 2 0 1 raw (by simp [CanonicalWindows, raw]) (fun _ => -1) rfl

-- `Load.encOrigin`, `Load.encArgs`, and `Label.encArgs` preserve the former tuple encodings.
example (o : Origin) :
    encOrigin o = encProd encNat encNat (o.positive, o.negative) :=
  rfl

example {k : ℕ} {Q : Type} [Finite Q] (a : Load.Args k Q) :
    Load.encArgs a =
      encProd encNat (encProd encNat (encProd (encProd encNat encNat) encRawResult))
        (a.inputLength, a.width, (a.origin.positive, a.origin.negative), a.raw) :=
  rfl

example (a : Label.Args) :
    Label.encArgs a =
      encProd encNat (encProd encNat (encProd (encProd encNat encNat) encBits))
        (a.inputLength, a.blockWidth, a.origins, a.word) :=
  rfl

example : Label.load NativeBlockCodec.code ⟨3, 1, (0, 0), NativeBlockCodec.good⟩ =
    some (load ⟨3, 1, ⟨0, 0⟩, NativeBlockCodec.raw⟩) := by
  have hp : Encoding.NativeChecked.parse (k := 1) NativeBlockCodec.code
      (1, NativeBlockCodec.good) = some NativeBlockCodec.raw := by decide
  simp only [Label.load, hp, Option.map_some]
example : Label.load (k := 1) NativeBlockCodec.code
    ⟨3, 1, (0, 0), NativeBlockCodec.fail⟩ = none := by decide
example : Label.load (k := 1) NativeBlockCodec.code
    ⟨3, 1, (0, 0), NativeBlockCodec.noncanonicalBlank⟩ = none := by decide
example : Label.load (k := 1) NativeBlockCodec.code
    ⟨3, 1000000000, (0, 0), NativeBlockCodec.good⟩ = none := by decide

end CslibFrontierTests.QueryReplayLoad

namespace CslibFrontierTests.QueryReplayProviders

open Turing.MultiTapeTM
open Turing.MultiTapePTM.BlockComputation.QueryReplay
open Providers NativeBlockCodec

-- Named records retain the former binary field order and all framing exactly.
example {k : ℕ} {Q : Type} [Finite Q] (a : Providers.Args k Q) : Providers.encArgs a =
    encProd encNat (encProd encPortMap (encProd encRawResult encProviderValues))
      (a.width, a.ports, a.previous, a.providers) := rfl

example {k : ℕ} (a : Labels.Args k) : Labels.encArgs a =
    encProd encNat (encProd encPortMap (encProd encBits Labels.encProviderWords))
      (a.width, a.ports, a.previousWord, a.providerWords) := rfl

private def ports : PortMap 1 :=
  fun _ d => if d = 0 then some 2 else if d = 2 then some 0 else none

private def previous : RawResult 1 (Fin 1) :=
  (some 0, fun _ => 1, .accept, fun _ => [2, 1, 1, 2, 0, 0])

private def providers : ProviderValues 1 (Fin 1) :=
  fun _ _ => (none, fun _ => 0, .empty, fun _ => [1, 2, 0, 0, 2, 1])

example : (let (_, _, _, cells) := combine ⟨2, ports, previous, providers⟩; cells 0) =
    [2, 1, 0, 0, 1, 2] := by decide

example : (let (control, _, _, _) := combine ⟨2, ports, previous, providers⟩; control) =
    some 0 := by decide

-- A huge binary width cannot allocate windows from a short malformed buffer.
private def malformed := combine
  ⟨1000000000, ((fun _ _ => none) : PortMap 1), raw, fun _ _ => raw⟩

example : (let (_, _, _, cells) := malformed; cells 0).length = 9 := by decide

private def absent : PortMap 1 := fun _ _ => none

example : (Labels.combine code ⟨1, absent, good, fun _ _ => good⟩).isSome = true := by decide
example : Labels.combine code ⟨1, absent, fail, fun _ _ => good⟩ = none := by decide
example : Labels.combine code ⟨1, absent, good,
    fun _ d => if d = 2 then fail else good⟩ = none := by decide
example : Labels.combine code ⟨1, absent, good,
    fun _ d => if d = 1 then noncanonicalBlank else good⟩ = none := by decide

end CslibFrontierTests.QueryReplayProviders

namespace CslibFrontierTests.QueryReplaySupplier

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay
open NativeBlockCodec

-- Named records retain the former binary field order and all framing exactly.
example (a : Supplier.Args) : Supplier.encArgs a =
    encProd encNat (encProd encNat (encProd encNat (encProd encNat
      (encProd encNat (encProd encNat encNat)))))
      (a.inputLength, a.blockWidth, a.schedule, a.interval, a.limit, a.counter, a.stride) := rfl

example {k : ℕ} (a : Supplier.WordArgs k) : Supplier.encWordArgs a =
    encProd encNat (encProd encNat (encProd encNat (encProd encNat
      (Assignments.encWords (k := k)))))
      (a.inputLength, a.blockWidth, a.schedule, a.interval, a.words) := rfl

-- `Encoding.NativeEncode.encArgs` and `Gate.encState` preserve the former tuple encodings.
example {k : ℕ} {Q : Type} [Finite Q] (a : Encoding.NativeEncode.Args k Q) :
    Encoding.NativeEncode.encArgs a =
      encProd encNat (encProd encBool (encRawResult (k := k) (Q := Q)))
        (a.width, a.success, a.raw) :=
  rfl

example {k : ℕ} {Q : Type} [Finite Q] (s : Gate.State k Q) :
    Gate.encState s = encProd Gate.encContext encConfig (s.context, s.config) :=
  rfl

private def word := Encoding.NativeEncode.serialize code ⟨1, true, QueryReplayGate.raw⟩
private def counter := ofBits ((List.replicate 4 (word ++ [false])).flatten)
private noncomputable def prepared (σ : ℕ) : CheckedGate.State 1 (Fin 1) :=
  Supplier.prepare code ⟨1, 1, σ, 0, 2 ^ 56, counter, 14⟩
private noncomputable def supplier := CheckedGate.machine QueryReplayGate.reader code

private def active (expected : Option (Fin 1) → SignType) : Gate.State 1 (Fin 1) :=
  ⟨⟨0, 0, expected⟩, Load.load ⟨1, 1, ⟨0, 0⟩,
    (some 0, fun _ => 0, .empty, fun _ => [0, 0, 0])⟩⟩

private def done (expected : Option (Fin 1) → SignType) : Gate.State 1 (Fin 1) :=
  ⟨⟨0, 0, expected⟩, ⟨1, 1, 0, 2, none, fun _ => 0, fun _ => [0, 2, 0], .accept⟩⟩

private theorem prepared_eq (σ : ℕ) :
    prepared σ = .inr (active (ScheduleRead.fullrow 1 (σ, 0))) := by
  refine congrArg Sum.inr (congrArg (Gate.State.mk _) ?_)
  apply Config.ext <;> first | rfl | (funext h; fin_cases h; rfl)

private theorem run_one (expected : Option (Fin 1) → SignType) :
    (Gate.machine QueryReplayGate.reader code).runFrom [true] (active expected) 1 =
      done expected := by
  unfold active
  rw [Gate.runFrom_eq]
  simp only [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step,
    QueryReplay.machine, QueryMachine.read, tick, QueryReplayGate.reader, MultiTapeTM.tr_ofTr]
  rfl

example : (prepared 2).isRight = true := by decide
example : supplier.halted (prepared 2) = false := by decide
example : supplier.halted (supplier.runFrom [true] (prepared 2) 1) = true := by decide
example : Encoding.NativeDecode.parse (k := 1) code
    (1, supplier.finish (supplier.runFrom [true] (prepared 2) 1)) =
      some (none, fun _ => 0, .accept, fun _ => [0, 2, 0]) := by
  unfold supplier
  rw [prepared_eq, CheckedGate.runFrom_inr, run_one]
  decide
example : supplier.finish (supplier.runFrom [true] (prepared 1) 1) =
    List.replicate (Encoding.width 1 1 1) false := by
  unfold supplier
  rw [prepared_eq, CheckedGate.runFrom_inr, run_one]
  decide

private def badCounter := ofBits
  ([word ++ [false], fail ++ [false], word ++ [false], word ++ [false]].flatten)
private noncomputable def rejected : CheckedGate.State 1 (Fin 1) :=
  Supplier.prepare code ⟨1, 1, 2, 0, 2 ^ 56, badCounter, 14⟩

example : rejected.isLeft = true := by decide
example : supplier.halted rejected = true := by decide
example : supplier.finish rejected = List.replicate 13 false := by decide
example : (Supplier.prepare (k := 1) code ⟨0, 1000000000, 0, 0, 1, 0, 14⟩).elim
    id (fun _ => []) = [false] := by decide
example (σ : ℕ) : prepared σ = Supplier.prepareWords code ⟨1, 1, σ, 0,
    Assignments.labels 1 ⟨2 ^ 56, counter, 14, Encoding.width 1 1 1⟩⟩ := rfl

example (input : List Bool) (providers : Fin 1 → Fin 3 → Option (View 1 (Fin 1) 1)) :
    supplier.finish (supplier.runFrom input (Supplier.prepareWords code
      ⟨input.length, 1, 0, ((0 : Fin 1) : ℕ),
        ⟨List.ofFn (Encoding.encode (k := 1) (b := 1) code none),
        fun h δ => List.ofFn (Encoding.encode code (providers h δ))⟩⟩) 1) =
      List.replicate (Encoding.width 1 1 1) false := by
  rw [supplier, Supplier.finish_prepareWords_encode]
  simp [gate, Supplier.ofFn_encode_none]

end CslibFrontierTests.QueryReplaySupplier

namespace CslibFrontierTests.QueryReplaySupplierChunk

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay
open NativeBlockCodec

private theorem run_one (context : SupplierChunk.Context)
    (expected : Option (Fin 1) → SignType) :
    (SupplierChunk.machine QueryReplayGate.reader code).runFrom [true]
      ⟨context, .inr (QueryReplayGate.start expected)⟩ 1 =
        ⟨context, .inr (QueryReplayGate.done expected)⟩ := by
  rw [SupplierChunk.runFrom_eq, CheckedGate.runFrom_inr]
  apply congrArg (fun q => (⟨context, Sum.inr q⟩ : SupplierChunk.State 1 (Fin 1)))
  unfold QueryReplayGate.start QueryReplayGate.done
  rw [Gate.runFrom_eq]
  simp only [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step,
    QueryReplay.machine, QueryMachine.read, tick, QueryReplayGate.reader, MultiTapeTM.tr_ofTr]
  rfl

private def allFive : Fin 5 → Bool := fun _ => true

example : Encoding.NativeDecode.readNat [true, true, true, true, true] 3 3 = 3 := by decide
example : (Cslib.TreeEval.Ary.Packed.packBits (by decide : 5 ≤ 2 * 3)
    allFive (1 : Fin 2)).val = 3 := by decide

example : SupplierChunk.answer QueryReplayGate.reader code
    ((SupplierChunk.machine QueryReplayGate.reader code).runFrom [true]
      ⟨⟨2, 6⟩, .inr (QueryReplayGate.start (QueryReplayGate.row .pos .neg))⟩ 1) = 1 := by
  rw [run_one]
  decide
example : SupplierChunk.answer QueryReplayGate.reader code
    ((SupplierChunk.machine QueryReplayGate.reader code).runFrom [true]
      ⟨⟨2, 0⟩, .inr (QueryReplayGate.start (QueryReplayGate.row .zero .neg))⟩ 1) = 0 := by
  rw [run_one]
  decide
example : SupplierChunk.answer QueryReplayGate.reader code
    ⟨⟨2, 6⟩, .inl [true, true, true]⟩ = 0 := by decide
example : SupplierChunk.answer QueryReplayGate.reader code
    ⟨⟨0, 1000000000⟩, .inr (QueryReplayGate.done (QueryReplayGate.row .pos .neg))⟩ = 0 := by decide
example : SupplierChunk.answer QueryReplayGate.reader code
    ⟨⟨1000000000, 1⟩, .inr (QueryReplayGate.done (QueryReplayGate.row .pos .neg))⟩ = 0 := by decide

-- `SupplierChunk.encContext`, `encState`, and `encArgs` preserve the former tuple encodings.
example (c : SupplierChunk.Context) :
    SupplierChunk.encContext c = encProd encNat encNat (c.chunkWidth, c.chunk) :=
  rfl

example {k : ℕ} {Q : Type} [Finite Q] (s : SupplierChunk.State k Q) :
    SupplierChunk.encState s =
      encProd SupplierChunk.encContext CheckedGate.encState (s.context, s.gate) :=
  rfl

example (a : SupplierChunk.Args) :
    SupplierChunk.encArgs a =
      encProd SupplierChunk.encContext Supplier.encArgs (a.context, a.supplier) :=
  rfl

end CslibFrontierTests.QueryReplaySupplierChunk

namespace CslibFrontierTests.NodeReply

open Turing MultiTapeTM MultiTapePTM.BlockComputation NativeBlockCodec

-- `InitialVector.encArgs` and `NodeReply.encArgs` preserve the exact former tuple encodings.
example (a : InitialVector.Args) :
    InitialVector.encArgs a =
      encProd encNat (encProd encNat encNat) (a.limit, a.chunkWidth, a.length) :=
  rfl

example (a : NodeReply.Args) :
    NodeReply.encArgs a =
      encProd ImplicitPath.encWalkArgs InitialVector.encArgs (a.address, a.vector) :=
  rfl

private def leafArgs : NodeReply.Args := ⟨⟨0, 0, []⟩, ⟨2 ^ 14, 2, 7⟩⟩

example : InitialVector.values QueryReplayGate.reader code ⟨2 ^ 14, 2, 7⟩ =
    [3, 0, 0, 0, 0, 0, 0] := by decide
example : InitialVector.values QueryReplayGate.reader code ⟨1, 2, 1000000000⟩ = [3] := by decide
example : InitialVector.values QueryReplayGate.reader code ⟨0, 2, 1000000000⟩ = [] := by decide
example : NodeReply.reply QueryReplayGate.reader code leafArgs =
    ⟨1, [3, 0, 0, 0, 0, 0, 0]⟩ := by decide
example : NodeReply.reply QueryReplayGate.reader code ⟨⟨0, 1, []⟩, ⟨0, 2, 7⟩⟩ =
    ⟨2, []⟩ := by decide
example : NodeReply.reply QueryReplayGate.reader code ⟨⟨0, 1, [0]⟩, ⟨2 ^ 14, 2, 7⟩⟩ =
    ⟨1, [3, 0, 0, 0, 0, 0, 0]⟩ := by decide
example : NodeReply.reply QueryReplayGate.reader code ⟨⟨0, 1, [4]⟩, ⟨2 ^ 14, 2, 7⟩⟩ =
    ⟨0, []⟩ := by decide
example : NodeReply.reply QueryReplayGate.reader code ⟨⟨0, 1, [0, 0]⟩, ⟨2 ^ 14, 2, 7⟩⟩ =
    ⟨0, []⟩ := by decide
example : NodeReply.reply QueryReplayGate.reader code ⟨⟨0, 0, []⟩, ⟨1, 2, 1000000000⟩⟩ =
    ⟨0, []⟩ := by decide

end CslibFrontierTests.NodeReply
