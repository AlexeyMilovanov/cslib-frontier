/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Probabilistic.Oracle.Guard

/-!
# Moving quantum programs between wire layouts

When linking two quantum machines, we may have to change the addresses of their wires.
We rewrite the targets and controls of elementary gates, measurement addresses and lent wire
lists. The result concerns the word program produced by lowering. As in `lowerOp`, a unitary
outside the elementary gate set lowers to a no-op.

## Main definitions

* `remapWord`, `remapQuery`: rewrite the wire positions of a device word request.

## Main results

* `IsOraclePPTOn.simulate_remapQuery`, `simulate_remapQuery_qLowerWith`,
  `IsOraclePPTOn.qLowerWith_changePos`: changing the positions of a lowered program by a map
  computed in polynomial time keeps strict oracle PPT.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Gate codes under a change of positions -/

section GateCode

/-- Relabelling the code of an elementary gate at `p` by `φ` gives its code at `φ ∘ p`. -/
theorem relabel_gateCodeAt {k : ℕ} {U : Gate k} (hU : Elementary U) (φ : ℕ → ℕ)
    (p : Fin k → ℕ) :
    (gateCodeAt U p).relabel φ = gateCodeAt U (fun i => φ (p i)) := by
  obtain ⟨g, hg, -⟩ := (codeDenotes_refGateCode hU).exists_toPlacedGate? (m := k) fun i => i.isLt
  have hw : (refGateCode U).WellFormed k :=
    PhaseGateCode.isSome_toPlacedGate?_iff.mp (by rw [hg]; rfl)
  have h (x : ℕ) (hx : x ∈ (refGateCode U).qubits) :
      φ (if h : x < k then p ⟨x, h⟩ else 0) =
        (if h : x < k then φ (p ⟨x, h⟩) else 0) := by
    simp only [hw.qubits_lt x hx, dite_true]
  simp only [gateCodeAt, PhaseGateCode.relabel, GateCode.relabel, List.map_map,
    PhaseGateCode.mk.injEq, GateCode.mk.injEq, true_and]
  exact ⟨h _ List.mem_cons_self, List.map_congr_left fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

end GateCode

/-! ### Change of positions -/

section ChangePos

/-- Decode a port payload into its framed request word and the ordered list of unary wire
addresses. Malformed inputs use the total pair and list decoders' defaults. -/
noncomputable abbrev callDecoder : Decoder (encProd encBits (encList encUnary)) :=
  Decoder.pair Decoder.bits Decoder.unary.list

/-- Rewrite every wire position of one word request along `φ`: the wires of a gate code
(`PhaseGateCode.relabel`), the wire of a measure request, and the lent positions of a port call.
The device's oracle query carries no position. Decoding is total, using the decoders' defaults
on malformed gate, measurement and port payloads. The commutation law below concerns the
canonical requests emitted by `qLowerWith`. -/
@[expose]
noncomputable def remapWord {Ch : Type} (φ : ℕ → ℕ) :
    (DeviceOperation ⊕ Ch) × List Bool → List Bool
  | (.inl .gate, w) => encPhaseGateCode ((decPhaseGateCode.decode w).relabel φ)
  | (.inl .query, w) => w
  | (.inl .measure, w) => encUnary (φ (Decoder.unary.decode w))
  | (.inr _, w) =>
      let call := callDecoder.decode w
      encProd encBits (encList encUnary) (call.1, call.2.map φ)

-- Relocate two lent wires to odd addresses, keeping the lending order and request word.
private example (request : List Bool) :
    remapWord (Ch := Unit) (fun n => 2 * n + 1)
      (.inr (), encProd encBits (encList encUnary) (request, [3, 1])) =
      encProd encBits (encList encUnary) (request, [7, 3]) := by
  rw [remapWord, Decoder.decode_enc]
  rfl

/-- Forward a word request with every wire position renamed. -/
@[expose]
noncomputable def remapQuery {Ch : Type} (φ : ℕ → ℕ) (r : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  ProbOracleComp.query (r.1, remapWord φ r)

/-- Rewriting the positions of a word request is computed in polynomial time, for a map computed
in polynomial time from the input. -/
theorem computable_remapWord {α Ch : Type} [Finite Ch]
    {input : α ↪ List Bool} {φ : α → ℕ → ℕ}
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime
      (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => remapWord (φ pair.1) pair.2)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) encBits := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.1)
    (branch := fun (choice : DeviceOperation ⊕ Ch)
      (pair : α × ((DeviceOperation ⊕ Ch) × List Bool)) =>
        remapWord (φ pair.1) (choice, pair.2.2)) (by fun_prop) ?_
  rintro ((_ | _ | _) | c)
  · have _ := decPhaseGateCode.computableInPolyTime
    polytime [remapWord, PhaseGateCode.relabel, GateCode.relabel]
  · polytime [remapWord]
  · have _ := Decoder.unary.computableInPolyTime
    polytime [remapWord]
  · have _ := callDecoder.computableInPolyTime
    polytime [remapWord]

section Device

variable {Ch Ch' : Type}
  (g : (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
  (φ : ℕ → ℕ) (read : List Bool → List Bool)
  (hg : ∀ d w, g (.inl d, w) = read <$> remapQuery (Ch := Ch') φ (.inl d, w))
include hg

/-- A gate request, its positions rewritten, is the gate request of the moved code. -/
private theorem simulate_gate_of_remap (c : PhaseGateCode) :
    ProbOracleComp.simulate g (DeviceProgram.gate (Operation := Ch) c) =
      DeviceProgram.gate (Operation := Ch') (c.relabel φ) := by
  simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, hg, remapQuery, remapWord, decPhaseGateCode.decode_enc]
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- Measure requests, their positions rewritten, are the measure requests at the moved
positions. -/
private theorem simulate_measureBits_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      ProbOracleComp.simulate g (measureBits (Ch := Ch) k p) =
        measureBits (Ch := Ch') k (fun i => φ (p i))
  | 0, _ => rfl
  | k + 1, p => by
    have ih := simulate_measureBits_of_remap hread k (fun i => p i.succ)
    simp only [measureBits, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ih,
      DeviceProgram.requestBit, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      hg, remapQuery, remapWord, Decoder.unary.decode_enc]
    have heq : (fun a => List.take 1 (read a)) = List.take 1 := funext hread
    rw [Functor.map_map read (List.take 1), heq]

/-- **Change of positions, one device operation.** -/
theorem simulate_lowerOp_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) {V : Type}
    (pos pos' : WirePos V)
    (hpos : ∀ v, pos' v = φ (pos v)) (op : QOp V) :
    ProbOracleComp.simulate g (lowerOp (Ch := Ch) pos op) = lowerOp (Ch := Ch') pos' op := by
  obtain ⟨k, w, U | _⟩ := op
  · by_cases hU : Elementary U
    · rw [lowerOp_unitary pos w hU, lowerOp_unitary pos' w hU, simulate_gate_of_remap g φ read hg,
        relabel_gateCodeAt hU]
      simp only [hpos]
    · have h1 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      have h2 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos' (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      simp only [lowerOp, h1, h2, ite_false]
      rfl
  · simp only [lowerOp]
    rw [simulate_measureBits_of_remap g φ read hg hread]
    simp only [hpos]

end Device

/-- Rewriting requests of a strict oracle-PPT word program preserves strict oracle PPT.
The original clock bounds the reply prefix the caller can inspect. -/
theorem IsOraclePPTOn.simulate_remapQuery {α β Ch : Type} [DecidableEq Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp (DeviceOperation ⊕ Ch) β} {φ : α → ℕ → ℕ}
    (hprogram : IsOraclePPTOn input output program)
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.simulate (remapQuery (φ a)) (program a)) := by
  let _ := hprogram.finite_operations
  let _ : Finite Ch := Finite.of_injective (Sum.inr : Ch → DeviceOperation ⊕ Ch) Sum.inr_injective
  have _ := computable_remapWord (Ch := Ch) hφ
  exact hprogram.simulate_guardedQueries (valid := fun _ => true)
    (encode := fun x => (x.2.1, remapWord (φ x.1) x.2))
    (operationEncoding := encFinite _) (by polytime) (by polytime)

/-- Lowering after a change of wire positions is the same program as forwarding the
renamed word requests. -/
theorem simulate_remapQuery_qLowerWith {ιI V α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit : ℕ)
    (program : ProbOracleComp (QPorts V LI I) α) :
    ProbOracleComp.simulate (remapQuery φ) (qLowerWith iI lend pos limit program) =
      qLowerWith iI lend pos' limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩
  · exact simulate_lowerOp_of_remap (remapQuery φ) φ id (fun _ _ => (id_map _).symm)
      (fun _ => rfl) pos pos' hpos op
  · simp only [qLowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      remapQuery, remapWord, Decoder.decode_enc, lentPositions, List.map_ofFn, hpos]
    rfl

/-- **Change of positions keeps strict oracle QPT**: a family of lowered programs that is strict
oracle PPT at the positions `pos` is strict oracle PPT at any positions `pos'` obtained from `pos`
by a map computed in polynomial time (in unary, from the input and the position). For the link
(frame to interleaved positions) and for `pair` (`own` to `2 * own`). -/
theorem IsOraclePPTOn.qLowerWith_changePos {ιI α β : Type} {V : α → Type} {LI : α → ιI → Type}
    {I : ιI → Type} {iI : WordInterface I} {card : α → ιI → ℕ}
    {lend : ∀ a i, LI a i ≃ Fin (card a i)} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {pos pos' : ∀ a, WirePos (V a)} {limit : α → ℕ}
    {program : ∀ a, ProbOracleComp (QPorts (V a) (LI a) I) β} (φ : α → ℕ → ℕ)
    (h : IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos a) (limit a) (program a)))
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary)
    (hpos : ∀ a v, pos' a v = φ a (pos a v)) :
    IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos' a) (limit a) (program a)) := by
  refine _root_.Cslib.Probability.IsOraclePPTOn.of_eq
    (IsOraclePPTOn.simulate_remapQuery h hφ) fun a => ?_
  exact simulate_remapQuery_qLowerWith iI (lend a) (pos a) (pos' a) (φ a) (hpos a) (limit a)
    (program a)

end ChangePos

end Cslib.Crypto.Protocols.UC.Quantum
