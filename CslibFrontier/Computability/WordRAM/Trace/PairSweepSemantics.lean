/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# The native graph pairs and literal tables evaluate the original circuit

The two emitted pairs for each consumer carry the source bit through its junction
to the receiving argument or designated output. The local gate truth tables then
force the original circuit's unique evaluation on its pinned inputs.

This proves soundness. Constructing a satisfying labelling is a separate step.

## Main definitions

* `PairRelations` and `JunctionRelations` express local bit equalities.
* `CircuitChecks` bundles the local checks and input pins.

## Main results

* `junctions_of_checker` recovers the junction equalities from the literal table.
* `receiving_value` and `circuit_receiving_value` identify the source of each received bit.
* `CircuitChecks.wire_eq` and `CircuitChecks.output_eq` recover the trace and outputs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

/-- The bit at either end of each emitted pair is the same. -/
@[expose] def PairRelations (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool) : Prop :=
  ∀ i : Fin L.count, bits (pairWords L m i.val 0) = bits (pairWords L m i.val 1) ∧
    bits (pairWords L m i.val 2) = bits (pairWords L m i.val 3)

/-- The three incidence bits at every native fan-out junction agree. -/
@[expose] def JunctionRelations (L : Layout) (bits : ℕ → Bool) : Prop :=
  ∀ i : Fin L.count,
    let a := 3 * (L.wireCount + i.val)
    bits a = bits (a + 1) ∧ bits a = bits (a + 2)

/-- At any sweep prefix, the current upstream port still carries the original wire bit. -/
theorem junctions_copy (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (wire k : ℕ)
    (hk : k ≤ L.count) : bits (upstream L m wire k) = bits (3 * wire + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : m (L.useBase + 2 * k) = wire
    · let i : Fin L.count := ⟨k, by omega⟩
      have hf := (hp i).1
      have hg := (hj i).2
      change bits (upstream L m (m (L.useBase + 2 * k)) k) =
        bits (3 * (L.wireCount + k)) at hf
      change bits (3 * (L.wireCount + k)) = bits (3 * (L.wireCount + k) + 2) at hg
      rw [h] at hf
      rw [upstream, ite_eq_left h]
      exact hg.symm.trans (hf.symm.trans (ih (by omega)))
    · rw [upstream, ite_eq_right h]
      exact ih (by omega)

/-- The two pairs of every consumer, together with the local junction check, carry exactly
the original source bit all the way to the actual receiving port. -/
theorem receiving_value (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (i : Fin L.count) :
    bits (m (L.useBase + 2 * i.val + 1)) =
      bits (3 * m (L.useBase + 2 * i.val) + 2) := by
  let a := 3 * (L.wireCount + i.val)
  have hf : bits (upstream L m (m (L.useBase + 2 * i.val)) i.val) = bits a := (hp i).1
  have hg : bits a = bits (a + 1) := (hj i).1
  have hd : bits (a + 1) = bits (m (L.useBase + 2 * i.val + 1)) := (hp i).2
  exact hd.symm.trans (hg.symm.trans (hf.symm.trans (junctions_copy L m bits hp hj _ _ i.isLt.le)))

/-- The literal packed checker table for a junction enforces the feed, deliver and
onward equalities needed by the emitted graph. -/
theorem junctions_of_checker (L : Layout) (bits : ℕ → Bool)
    (h : ∀ i : Fin L.count,
      Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) = true) :
    JunctionRelations L bits := by
  intro i
  have hi := h i
  change ((bits (3 * (L.wireCount + i.val)) == bits (3 * (L.wireCount + i.val) + 1)) &&
    (bits (3 * (L.wireCount + i.val)) == bits (3 * (L.wireCount + i.val) + 2))) = true at hi
  simpa using hi

/-- The physical graph delivers every actual argument and public output wire to its designated
receiving vertex. This statement is independent of the ordering of consumers. -/
theorem circuit_receiving_value {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (bits : ℕ → Bool)
    (hp : PairRelations L (circuitConsumerMemory c L order rest) bits)
    (hj : JunctionRelations L bits) (a : CircuitConsumer c) :
    bits (circuitOwner c a) = bits (3 * circuitWire c a + 2) := by
  have h := receiving_value L _ bits hp hj (order.symm a)
  obtain ⟨hs, ht⟩ := circuitConsumerMemory_pair c L order rest (order.symm a)
  simpa only [hs, ht, Equiv.apply_symm_apply] using h

/-- The matched pairs and local checks force every source wire to carry its circuit trace bit. -/
private theorem circuit_wire_value {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (bits : ℕ → Bool)
    (hp : PairRelations L (circuitConsumerMemory c L order rest) bits)
    (hj : JunctionRelations L bits)
    (hin : ∀ i : Fin n, Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) = true)
    (hgate : ∀ g : Fin c.size, (Kind.gate (c.program.lines g).op).test
      (fun j => bits (3 * (n + g.val) + j.val)) = true)
    (wire : Wire n c.size) :
    bits (3 * wire.toNat + 2) =
      c.program.trace interpretation (fun i => bits (3 * i.val)) wire := by
  let x (i : Fin n) : Bool := bits (3 * i.val)
  let v (wire : Wire n c.size) : Bool := bits (3 * wire.toNat + 2)
  have hinput (i : Fin n) : v (.input i) = x i := by
    have h := hin i
    change (bits (3 * i.val) == bits (3 * i.val + 2)) = true at h
    exact (beq_iff_eq.mp h).symm
  have hline (g : Fin c.size) :
      v (.gate g) = interpretation (c.program.lines g).op
        (fun a => v ((c.program.lines g).wires a)) := by
    let f (a : Fin (signature.Arity (c.program.lines g).op)) : Bool :=
      bits (3 * (n + g.val) + a.val)
    have h := hgate g
    rw [test_gate] at h
    change (interpretation (c.program.lines g).op f == v (.gate g)) = true at h
    have hf (a : Fin (signature.Arity (c.program.lines g).op)) :
        f a = v ((c.program.lines g).wires a) :=
      circuit_receiving_value c L order rest bits hp hj (.inl ⟨g, a⟩)
    exact (beq_iff_eq.mp h).symm.trans
      (congrArg (interpretation (c.program.lines g).op) (funext hf))
  have htrace : v = c.program.trace interpretation x := Program.eq_trace_of_forall_gate hinput hline
  exact congrFun htrace wire

/-- The selected graph checks for a fixed input include the emitted matching, the expected
external pins, copies through input and junction vertices, and every gate's literal table. -/
structure CircuitChecks {n o : ℕ} (c : Circuit signature n o) (L : Layout)
    (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (input : BitString n) (bits : ℕ → Bool) : Prop where
  /-- Both endpoints of each emitted pair receive a common bit. -/
  pairs : PairRelations L (circuitConsumerMemory c L order rest) bits
  /-- Each graph junction enforces its three-port equality. -/
  junctions : JunctionRelations L bits
  /-- The externally imposed inputs are the circuit's input bits. -/
  pinned : ∀ i : Fin n, bits (3 * i.val) = input i
  /-- The input record copies its exterior pin to its outgoing slot. -/
  inputs : ∀ i : Fin n, Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) = true
  /-- Every gate record consults its De Morgan truth table. -/
  gates : ∀ g : Fin c.size, (Kind.gate (c.program.lines g).op).test
    (fun j => bits (3 * (n + g.val) + j.val)) = true

/-- Any accepted labelling places the exact circuit trace on the original wire output ports. -/
theorem CircuitChecks.wire_eq {n o : ℕ} {c : Circuit signature n o} {L : Layout}
    {order : Fin L.count ≃ CircuitConsumer c} {rest : ℕ → ℕ}
    {input : BitString n} {bits : ℕ → Bool} (h : CircuitChecks c L order rest input bits)
    (wire : Wire n c.size) :
    bits (3 * wire.toNat + 2) = c.program.trace interpretation input wire := by
  rw [circuit_wire_value c L order rest bits h.pairs h.junctions h.inputs h.gates,
    funext h.pinned]

/-- Any accepted labelling supplies exactly the evaluated circuit's physical output bits. -/
theorem CircuitChecks.output_eq {n o : ℕ} {c : Circuit signature n o} {L : Layout}
    {order : Fin L.count ≃ CircuitConsumer c} {rest : ℕ → ℕ}
    {input : BitString n} {bits : ℕ → Bool} (h : CircuitChecks c L order rest input bits)
    (out : Fin o) :
    bits (circuitOwner c (.inr out)) = c.eval interpretation input out := by
  have got := circuit_receiving_value c L order rest bits h.pairs h.junctions (.inr out)
  exact got.trans (h.wire_eq (c.outputs out))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
