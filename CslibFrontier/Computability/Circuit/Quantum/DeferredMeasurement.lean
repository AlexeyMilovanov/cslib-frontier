/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.ChannelCode
public import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import Mathlib.Tactic.Ring

/-!
# Exact deferred measurement principle over `PhaseGateCode`

This module proves the **exact deferred measurement principle** for general quantum circuits
(`Cslib.Quantum.ChannelOpCode`) over `Cslib.Quantum.PhaseGateCode` (`{H, NOT, CNOT, Toffoli, S, S†,
Λ(S), Λ(S†)}`). Every list `ops` of `T` well-formed general channel operations on `w` qubits—mixing
unitary gates, mid-circuit computational-basis measurements, mid-circuit resets to `|0⟩`, and
classically controlled unitary gates—compiles into a purely unitary `PhaseGateCode` circuit
`Cslib.Quantum.DeferredMeasurement.deferOps w ops` on `w + deferAncillas ops` qubits with:

* at most `4 * T` fresh ancilla qubits initialized in `|0⟩`
  (`Cslib.Quantum.DeferredMeasurement.deferAncillas_le`),
* at most `20 * T` unitary `PhaseGateCode` gates
  (`Cslib.Quantum.DeferredMeasurement.length_deferOps_le`),
* preservation of well-formedness (`Cslib.Quantum.DeferredMeasurement.wellFormed_deferOps`), and
* exact preservation of all final measurement and acceptance probabilities on the original `w`
  qubits (`Cslib.Quantum.DeferredMeasurement.onesProb_deferOps`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps`).

## Main definitions

* `Cslib.Quantum.DeferredMeasurement.deferOpAncillas`,
  `Cslib.Quantum.DeferredMeasurement.deferOpGates`: per-operation ancilla count and emitted
  `PhaseGateCode` gates.
* `Cslib.Quantum.DeferredMeasurement.deferAncillas`, `Cslib.Quantum.DeferredMeasurement.deferOps`:
  deferred-measurement compiler and ancilla count.

## Main results

* `Cslib.Quantum.DeferredMeasurement.deferAncillas_le`,
  `Cslib.Quantum.DeferredMeasurement.length_deferOps_le`: linear ancilla (`≤ 4 T`) and gate
  (`≤ 20 T`) overhead bounds.
* `Cslib.Quantum.DeferredMeasurement.deferOps_map_unitary`,
  `Cslib.Quantum.DeferredMeasurement.deferAncillas_map_unitary`: purely unitary circuits are
  unchanged.
* `Cslib.Quantum.DeferredMeasurement.wellFormed_deferOps`: well-formedness on
  `w + deferAncillas ops` qubits.
* `Cslib.Quantum.DeferredMeasurement.onesProb_deferOps_input`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps_input`,
  `Cslib.Quantum.DeferredMeasurement.onesProb_deferOps`,
  `Cslib.Quantum.DeferredMeasurement.acceptProb_deferOps`: exact measurement and acceptance
  probability equivalence on arbitrary computational-basis inputs and on `|0^w⟩`.
-/

public section

namespace Cslib.Quantum.DeferredMeasurement

open Cslib.Quantum Matrix Finset

/-! ### Reversible routing gadgets and deferred-measurement compiler -/

/-- A CNOT gate in `PhaseGateCode`: flips target `t` controlled on `c`. -/
private def cnotCode (t c : ℕ) : PhaseGateCode :=
  ⟨false, ⟨false, t, [c]⟩⟩

/-- A Toffoli gate in `PhaseGateCode`: flips target `t` controlled on `c0` and `c1`. -/
private def toffoliCode (t c0 c1 : ℕ) : PhaseGateCode :=
  ⟨false, ⟨false, t, [c0, c1]⟩⟩

/-- A 3-CNOT SWAP gadget exchanging wires `a` and `b`, reusing `GateCode.swapWireCodes`. -/
private def swapCodes (a b : ℕ) : List PhaseGateCode :=
  (GateCode.swapWireCodes b a).map (⟨false, ·⟩)

/-- A 3-gate controlled-SWAP (Fredkin) gadget exchanging `a` and `b` when control `c` is `1`,
reusing `GateCode.fredkinCodes`. -/
private def cswapCodes (c a b : ℕ) : List PhaseGateCode :=
  (GateCode.fredkinCodes c a b).map (⟨false, ·⟩)

/-- Replace the `1` to `3` wires of a `PhaseGateCode` with fresh ancillas `a0, a1, a2`, keeping
the gate kind, phase-inversion flag, and arity unchanged. -/
private def replaceWires : PhaseGateCode → ℕ → ℕ → ℕ → PhaseGateCode
  | ⟨isP, ⟨inv, _, []⟩⟩, a0, _, _ => ⟨isP, ⟨inv, a0, []⟩⟩
  | ⟨isP, ⟨inv, _, [_]⟩⟩, a0, a1, _ => ⟨isP, ⟨inv, a0, [a1]⟩⟩
  | ⟨isP, ⟨inv, _, [_, _]⟩⟩, a0, a1, a2 => ⟨isP, ⟨inv, a0, [a1, a2]⟩⟩
  | ⟨isP, ⟨inv, _, _ :: _ :: _ :: _⟩⟩, a0, a1, a2 => ⟨isP, ⟨inv, a0, [a1, a2]⟩⟩

/-- Number of fresh ancilla qubits consumed by a single `ChannelOpCode` during deferral. -/
@[expose] def deferOpAncillas : ChannelOpCode → ℕ
  | .unitary _ => 0
  | .measure _ => 1
  | .reset _ => 1
  | .condGate _ g =>
    if g.gate.controls.length == 0 then 2
    else if g.gate.controls.length == 1 then 3
    else if g.gate.controls.length == 2 then 4
    else 0

/-- Unitary `PhaseGateCode` gates emitted for a single `ChannelOpCode` using fresh ancillas
starting at `nextAnc`. -/
@[expose] def deferOpGates (nextAnc : ℕ) : ChannelOpCode → List PhaseGateCode
  | .unitary g => [g]
  | .measure t => [⟨false, ⟨false, nextAnc, [t]⟩⟩]
  | .reset t => (GateCode.swapWireCodes nextAnc t).map (⟨false, ·⟩)
  | .condGate c g =>
    let a0 := nextAnc + 1
    let a1 := nextAnc + 2
    let a2 := nextAnc + 3
    let t := g.gate.target
    let cs := g.gate.controls
    let c0 := cs.getD 0 0
    let c1 := cs.getD 1 0
    let csw (a b : ℕ) : List PhaseGateCode := (GateCode.fredkinCodes c a b).map (⟨false, ·⟩)
    if cs.length == 0 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, []⟩⟩] ++ csw t a0
    else if cs.length == 1 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++ csw c0 a1 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, [a1]⟩⟩] ++ csw c0 a1 ++ csw t a0
    else if cs.length == 2 then
      [⟨false, ⟨false, nextAnc, [c]⟩⟩] ++ csw t a0 ++ csw c0 a1 ++ csw c1 a2 ++
        [⟨g.isPhase, ⟨g.gate.isHadamard, a0, [a1, a2]⟩⟩] ++
        csw c1 a2 ++ csw c0 a1 ++ csw t a0
    else
      []

/-- Total number of fresh ancilla qubits allocated when deferring `ops`. -/
def deferAncillas : List ChannelOpCode → ℕ
  | [] => 0
  | op :: ops => deferOpAncillas op + deferAncillas ops

/-- Purely unitary `PhaseGateCode` circuit on `w + deferAncillas ops` qubits obtained by deferring
all mid-circuit measurements, resets, and classically controlled gates in `ops`. -/
def deferOps (w : ℕ) : List ChannelOpCode → List PhaseGateCode
  | [] => []
  | op :: ops => deferOpGates w op ++ deferOps (w + deferOpAncillas op) ops

/-! ### Structural size bounds and unitary identity -/

/-- Each operation consumes at most `4` fresh ancillas during deferral. -/
theorem deferOpAncillas_le (op : ChannelOpCode) : deferOpAncillas op ≤ 4 := by
  cases op with
  | unitary _ | measure _ | reset _ => simp [deferOpAncillas]
  | condGate _ g =>
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp [deferOpAncillas]

private theorem length_deferOpGates_le (a : ℕ) (op : ChannelOpCode) :
    (deferOpGates a op).length ≤ 20 := by
  cases op with
  | unitary _ | measure _ | reset _ => simp [deferOpGates]
  | condGate _ g =>
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp [deferOpGates]

@[simp] theorem deferAncillas_nil : deferAncillas [] = 0 := by rfl

theorem deferAncillas_cons (op : ChannelOpCode) (ops : List ChannelOpCode) :
    deferAncillas (op :: ops) = deferOpAncillas op + deferAncillas ops := by rfl

@[simp] theorem deferOps_nil (w : ℕ) : deferOps w [] = [] := by rfl

theorem deferOps_cons (w : ℕ) (op : ChannelOpCode) (ops : List ChannelOpCode) :
    deferOps w (op :: ops) = deferOpGates w op ++ deferOps (w + deferOpAncillas op) ops := by rfl

/-- Deferring `ops` allocates at most `4` ancillas per operation. -/
theorem deferAncillas_le (ops : List ChannelOpCode) : deferAncillas ops ≤ 4 * ops.length := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [deferAncillas_cons, List.length_cons]
    have h1 := deferOpAncillas_le op
    omega

/-- Deferring `ops` emits at most `20` `PhaseGateCode` gates per operation. -/
theorem length_deferOps_le (w : ℕ) (ops : List ChannelOpCode) :
    (deferOps w ops).length ≤ 20 * ops.length := by
  induction ops generalizing w with
  | nil => simp
  | cons op ops ih =>
    simp only [deferOps_cons, List.length_append, List.length_cons]
    have h1 := length_deferOpGates_le w op
    have h2 := ih (w + deferOpAncillas op)
    omega

/-- Deferring a purely unitary list of `PhaseGateCode`s returns it unchanged. -/
theorem deferOps_map_unitary (w : ℕ) (gs : List PhaseGateCode) :
    deferOps w (gs.map ChannelOpCode.unitary) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, deferOps_cons, deferOpGates, deferOpAncillas, Nat.add_zero, ih,
      List.singleton_append]

/-- Deferring a purely unitary list of `PhaseGateCode`s allocates zero ancillas. -/
theorem deferAncillas_map_unitary (gs : List PhaseGateCode) :
    deferAncillas (gs.map ChannelOpCode.unitary) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, deferAncillas_cons, deferOpAncillas, Nat.zero_add, ih]

/-! ### Well-formedness of deferred circuits -/

private theorem phaseGateCode_wires_lt_of_wf {m : ℕ} {g : PhaseGateCode} (hg : g.WellFormed m) :
    ∀ q ∈ g.qubits, q < m := by
  rcases g with ⟨isP, gc⟩
  cases isP with
  | false => exact fun q hq => hg.lt_of_mem_qubits hq
  | true => exact hg.2.2

private theorem phaseGateCode_wellFormed_mono {m n : ℕ} {g : PhaseGateCode}
    (hg : g.WellFormed m) (hmn : m ≤ n) : g.WellFormed n := by
  rcases g with ⟨isP, gc⟩
  cases isP with
  | false => exact hg.mono hmn
  | true => exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hmn⟩

private theorem wellFormed_cnotCode {n t c : ℕ} (ht : t < n) (hc : c < n) (hne : t ≠ c) :
    (cnotCode t c).WellFormed n :=
  GateCode.wellFormed_cnot ht hc hne

private theorem wellFormed_toffoliCode {n t c0 c1 : ℕ} (ht : t < n) (hc0 : c0 < n) (hc1 : c1 < n)
    (ht0 : t ≠ c0) (ht1 : t ≠ c1) (h01 : c0 ≠ c1) :
    (toffoliCode t c0 c1).WellFormed n :=
  GateCode.wellFormed_toffoli ht hc0 hc1 ht0 ht1 h01

private theorem wellFormed_swapCodes {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    ∀ g ∈ swapCodes a b, g.WellFormed n := by
  intro g hg
  simp only [swapCodes, GateCode.swapWireCodes, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact wellFormed_cnotCode hb ha hne.symm
  · exact wellFormed_cnotCode ha hb hne
  · exact wellFormed_cnotCode hb ha hne.symm

private theorem wellFormed_cswapCodes {n c a b : ℕ} (hc : c < n) (ha : a < n) (hb : b < n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    ∀ g ∈ cswapCodes c a b, g.WellFormed n := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact (GateCode.isClassical_fredkinCodes hc ha hb hca hcb hab g' hg').2

private theorem wellFormed_replaceWires {w n a0 a1 a2 : ℕ} {g : PhaseGateCode}
    (hg : g.WellFormed w) (h0 : a0 < n) (h1 : a1 < n) (h2 : a2 < n)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    (replaceWires g a0 a1 a2).WellFormed n := by
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  · cases isP with
    | false =>
      cases inv with
      | true => exact ⟨h0, rfl⟩
      | false => exact ⟨by simp, by simp, fun i hi => by simp at hi; omega⟩
    | true => exact ⟨by simp, by simp, fun i hi => by simp at hi; omega⟩
  · cases isP with
    | false =>
      cases inv with
      | false => exact wellFormed_cnotCode h0 h1 h01
      | true => exact absurd hg.2 (List.cons_ne_nil _ _)
    | true =>
      refine ⟨by simp, by simp [h01], fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> assumption
  · cases isP with
    | false =>
      cases inv with
      | false => exact wellFormed_toffoliCode h0 h1 h2 h01 h02 h12
      | true => exact absurd hg.2 (List.cons_ne_nil _ _)
    | true => have := hg.1; simp at this
  · cases isP with
    | false =>
      cases inv with
      | false => have := hg.1; simp at this
      | true => exact absurd hg.2 (List.cons_ne_nil _ _)
    | true => have := hg.1; simp at this

private theorem wellFormed_deferOp {w a n : ℕ} {op : ChannelOpCode}
    (hwf : op.WellFormed w) (hwa : w ≤ a) (han : a + deferOpAncillas op ≤ n) :
    ∀ g ∈ deferOpGates a op, g.WellFormed n := by
  cases op with
  | unitary g =>
    intro g' hg'
    simp only [deferOpGates, List.mem_singleton] at hg'
    subst hg'
    exact phaseGateCode_wellFormed_mono hwf (by omega)
  | measure t =>
    dsimp only [ChannelOpCode.WellFormed] at hwf
    simp only [deferOpAncillas, deferOpGates] at han ⊢
    intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact wellFormed_cnotCode (by omega) (by omega) (by omega)
  | reset t =>
    dsimp only [ChannelOpCode.WellFormed] at hwf
    simp only [deferOpAncillas, deferOpGates] at han ⊢
    exact wellFormed_swapCodes (by omega) (by omega) (by omega)
  | condGate c g =>
    obtain ⟨hc, hg, hnot⟩ := hwf
    have hlt := phaseGateCode_wires_lt_of_wf hg
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
    · simp only [deferOpAncillas, deferOpGates, List.length_nil, beq_self_eq_true, ↓reduceIte]
        at han ⊢
      have ht : t < w := hlt t List.mem_cons_self
      have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with ((rfl | hcs) | rfl) | hcs
      · exact wellFormed_cnotCode (by omega) (by omega) (by omega)
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
      · cases isP with
        | false =>
          cases inv with
          | true => exact ⟨by omega, rfl⟩
          | false => exact ⟨by simp, by simp, fun i hi => by simp at hi; omega⟩
        | true => exact ⟨by simp, by simp, fun i hi => by simp at hi; omega⟩
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
    · simp only [deferOpAncillas, deferOpGates, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_zero] at han ⊢
      have ht : t < w := hlt t (by simp [PhaseGateCode.qubits, GateCode.qubits])
      have hc0 : c0 < w := hlt c0 (by simp [PhaseGateCode.qubits, GateCode.qubits])
      have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      have hcc0 : c ≠ c0 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with ((((rfl | hcs) | hcs) | rfl) | hcs) | hcs
      · exact wellFormed_cnotCode (by omega) (by omega) (by omega)
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc0 (by omega) (by omega) _ hcs
      · cases isP with
        | false =>
          cases inv with
          | false => exact wellFormed_cnotCode (by omega) (by omega) (by omega)
          | true => exact absurd hg.2 (List.cons_ne_nil _ _)
        | true =>
          refine ⟨by simp, by simp, fun i hi => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> omega
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc0 (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
    · simp only [deferOpAncillas, deferOpGates, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ] at han ⊢
      have ht : t < w := hlt t (by simp [PhaseGateCode.qubits, GateCode.qubits])
      have hc0 : c0 < w := hlt c0 (by simp [PhaseGateCode.qubits, GateCode.qubits])
      have hc1 : c1 < w := hlt c1 (by simp [PhaseGateCode.qubits, GateCode.qubits])
      have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      have hcc0 : c ≠ c0 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      have hcc1 : c ≠ c1 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
      intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with ((((((rfl | hcs) | hcs) | hcs) | rfl) | hcs) | hcs) | hcs
      · exact wellFormed_cnotCode (by omega) (by omega) (by omega)
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc0 (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc1 (by omega) (by omega) _ hcs
      · exact wellFormed_replaceWires hg (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc1 (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hcc0 (by omega) (by omega) _ hcs
      · exact wellFormed_cswapCodes (by omega) (by omega) (by omega)
          hct (by omega) (by omega) _ hcs
    · intro g' hg'
      simp [deferOpGates] at hg'

private theorem wellFormed_deferOpsAux {w a n : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hwa : w ≤ a) (han : a + deferAncillas ops ≤ n) :
    ∀ g ∈ deferOps a ops, g.WellFormed n := by
  induction ops generalizing a with
  | nil => intro g hg; simp at hg
  | cons op ops ih =>
    intro g hg
    simp only [deferAncillas_cons] at han
    simp only [deferOps_cons, List.mem_append] at hg
    rcases hg with hg | hg
    · exact wellFormed_deferOp (hwf op List.mem_cons_self) hwa (by omega) g hg
    · exact ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)) (by omega) (by omega) g hg

/-- Every gate in `deferOps w ops` is well formed on `w + deferAncillas ops` qubits. -/
theorem wellFormed_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) :
    ∀ g ∈ deferOps w ops, g.WellFormed (w + deferAncillas ops) :=
  wellFormed_deferOpsAux hwf (le_refl w) (le_refl _)

/-! ### Register splitting, partial trace over ancillas, and clean-ancilla invariant -/

private def combine {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) : Fin (w + m) → Bool :=
  fun i => if h : i.val < w then x ⟨i.val, h⟩ else anc ⟨i.val - w, by omega⟩

private theorem combine_lt {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) {j : ℕ}
    (hj : j < w) : combine x anc ⟨j, by omega⟩ = x ⟨j, hj⟩ := by
  simp only [combine, hj, ↓reduceDIte]

private theorem combine_ge {w m : ℕ} (x : Fin w → Bool) (anc : Fin m → Bool) {j : ℕ}
    (hj₁ : w ≤ j) (hj₂ : j < w + m) :
    combine x anc ⟨j, hj₂⟩ = anc ⟨j - w, by omega⟩ := by
  have hnot : ¬ j < w := by omega
  simp only [combine, hnot, ↓reduceDIte]

private theorem combine_eq_iff {w m : ℕ} (x₁ x₂ : Fin w → Bool) (a₁ a₂ : Fin m → Bool) :
    combine x₁ a₁ = combine x₂ a₂ ↔ x₁ = x₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun k => ?_⟩
    · have hi := congrFun h ⟨i.val, by omega⟩
      rwa [combine_lt x₁ a₁ i.isLt, combine_lt x₂ a₂ i.isLt] at hi
    · have hk := congrFun h ⟨w + k.val, by omega⟩
      rw [combine_ge x₁ a₁ (by omega) (by omega), combine_ge x₂ a₂ (by omega) (by omega)] at hk
      have heq : (⟨w + k.val - w, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
      rwa [heq] at hk
  · rintro ⟨rfl, rfl⟩; rfl

private def splitCombineEquiv (w m : ℕ) :
    (Fin (w + m) → Bool) ≃ (Fin w → Bool) × (Fin m → Bool) where
  toFun z := (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨w + j.val, by omega⟩)
  invFun p := combine p.1 p.2
  left_inv z := by
    funext i
    by_cases h : i.val < w
    · simp only [combine, h, ↓reduceDIte]
    · simp only [combine, h, ↓reduceDIte]
      have heq : (⟨w + (i.val - w), by omega⟩ : Fin (w + m)) = i := Fin.ext (by dsimp only; omega)
      rw [heq]
  right_inv p := by
    rcases p with ⟨x, anc⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · exact combine_lt x anc i.isLt
    · dsimp only
      rw [combine_ge x anc (by omega) (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)

private theorem sum_combine {w m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (w + m) → Bool) → M) :
    ∑ z : Fin (w + m) → Bool, f z =
      ∑ x : Fin w → Bool, ∑ anc : Fin m → Bool, f (combine x anc) := by
  rw [← (splitCombineEquiv w m).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private def traceAnc (w m : ℕ)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  fun x₁ x₂ => ∑ anc : Fin m → Bool, σ (combine x₁ anc) (combine x₂ anc)

private def ZeroAbove (a : ℕ) {n : ℕ} (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∀ z₁ z₂ : Fin n → Bool,
    (∃ j : Fin n, a ≤ j.val ∧ (z₁ j = true ∨ z₂ j = true)) → σ z₁ z₂ = 0

private noncomputable def phaseMat (n : ℕ) (gs : List PhaseGateCode) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Circuit.matrix (Circuit.ofPhaseCodes n gs)).val

private theorem phaseMat_append (n : ℕ) (gs₁ gs₂ : List PhaseGateCode) :
    phaseMat n (gs₁ ++ gs₂) = phaseMat n gs₂ * phaseMat n gs₁ := by
  have hof : Circuit.ofPhaseCodes n (gs₁ ++ gs₂) =
      Circuit.ofPhaseCodes n gs₁ ++ Circuit.ofPhaseCodes n gs₂ := List.filterMap_append
  simp only [phaseMat, hof, Circuit.matrix_append, Submonoid.coe_mul]

private noncomputable def conjCircuit (n : ℕ) (gs : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  phaseMat n gs * σ * (phaseMat n gs)ᴴ

private theorem conjCircuit_append (n : ℕ) (gs₁ gs₂ : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    conjCircuit n (gs₁ ++ gs₂) σ = conjCircuit n gs₂ (conjCircuit n gs₁ σ) := by
  simp only [conjCircuit, phaseMat_append, conjTranspose_mul, Matrix.mul_assoc]

private theorem runDM_map_unitary_eq_conjCircuit (n : ℕ) (gs : List PhaseGateCode)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ChannelOpCode.runDM n (gs.map ChannelOpCode.unitary) σ = conjCircuit n gs σ := by
  induction gs generalizing σ with
  | nil => simp [conjCircuit, phaseMat, Circuit.ofPhaseCodes]
  | cons g gs ih =>
    rw [List.map_cons, ChannelOpCode.runDM_cons, ih, show g :: gs = [g] ++ gs from rfl,
      conjCircuit_append]
    rfl

/-! ### Untouched wires, `ZeroAbove` preservation, and classical permutations -/

private theorem phaseMat_singleton_eq_zero_of_ne {n : ℕ} {g : PhaseGateCode} {j : Fin n}
    (hj : j.val ∉ g.qubits) {y x : Fin n → Bool} (hne : y j ≠ x j) :
    phaseMat n [g] y x = 0 := by
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  cases isP with
  | false =>
    refine Circuit.matrix_eq_zero_of_ne (j := j) (fun pg hpg i hi => ?_) hne
    obtain ⟨q, hq, hpg⟩ := List.mem_filterMap.mp hpg
    simp only [List.mem_singleton] at hq; subst hq
    exact hj (hi ▸ GateCode.mem_qubits_toPlacedGate? hpg i)
  | true =>
    have hyx : y ≠ x := fun h => hne (congrFun h j)
    simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil]
    rcases cs with _ | ⟨c0, _ | _⟩
    · simp only [PhaseGateCode.toPlacedGate?]
      split_ifs
      · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.ctrlPhase_matrix_apply, hyx]
      · simp [hyx]
    · simp only [PhaseGateCode.toPlacedGate?]
      split_ifs
      · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.ctrlPhase_matrix_apply, hyx]
      · simp [hyx]
    · simp [PhaseGateCode.toPlacedGate?, hyx]

private theorem phaseMat_eq_zero_of_ne {n : ℕ} {gs : List PhaseGateCode} {j : Fin n}
    (hgs : ∀ g ∈ gs, j.val ∉ g.qubits) {y x : Fin n → Bool} (hne : y j ≠ x j) :
    phaseMat n gs y x = 0 := by
  induction gs generalizing y x with
  | nil =>
    have hyx : y ≠ x := fun h => hne (congrFun h j)
    simp [phaseMat, Circuit.ofPhaseCodes, hyx]
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, phaseMat_append, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : y j = z j
    · rw [phaseMat_singleton_eq_zero_of_ne (hgs g List.mem_cons_self) (hz ▸ hne), mul_zero]
    · rw [ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) hz, zero_mul]

private theorem zeroAbove_conjCircuit {n a b : ℕ} {gs : List PhaseGateCode}
    (hab : a ≤ b) (hgs : ∀ g ∈ gs, g.WellFormed b)
    {σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove b (conjCircuit n gs σ) := by
  intro z₁ z₂ ⟨j, hj, hbit⟩
  have hnot : ∀ g ∈ gs, j.val ∉ g.qubits := fun g hg hm =>
    absurd (phaseGateCode_wires_lt_of_wf (hgs g hg) _ hm) (not_lt.mpr hj)
  simp only [conjCircuit, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_eq_zero fun u₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun u₁ _ => ?_
  rcases hbit with h1 | h2
  · by_cases hu : z₁ j = u₁ j
    · rw [hσ u₁ u₂ ⟨j, le_trans hab hj, Or.inl (hu.symm.trans h1)⟩, mul_zero, zero_mul]
    · rw [phaseMat_eq_zero_of_ne hnot hu, zero_mul, zero_mul]
  · by_cases hu : z₂ j = u₂ j
    · rw [hσ u₁ u₂ ⟨j, le_trans hab hj, Or.inr (hu.symm.trans h2)⟩, mul_zero, zero_mul]
    · rw [phaseMat_eq_zero_of_ne hnot hu, star_zero, mul_zero]

private theorem phaseMat_classical {n : ℕ} {gs : List GateCode}
    (hcl : GateCode.IsClassical n gs) (y x : Fin n → Bool) :
    phaseMat n (gs.map (fun g => ⟨false, g⟩)) y x =
      if y = GateCode.classicalRun gs x then 1 else 0 := by
  simp only [phaseMat, Circuit.ofPhaseCodes_map]
  rw [← Circuit.eval_ket_apply]
  change (Circuit.run (Circuit.ofCodes n gs) x).ofLp y = _
  rw [Circuit.run_ofCodes hcl, ket_apply]

private theorem conjCircuit_classical_apply {n : ℕ} {gs : List GateCode}
    (hcl : GateCode.IsClassical n gs)
    (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y₁ y₂ : Fin n → Bool) :
    conjCircuit n (gs.map (fun g => ⟨false, g⟩)) σ y₁ y₂ =
      σ (GateCode.classicalUnrun gs y₁) (GateCode.classicalUnrun gs y₂) := by
  have hiff (y z : Fin n → Bool) : y = GateCode.classicalRun gs z ↔
      z = GateCode.classicalUnrun gs y :=
    ⟨fun h => by rw [h, GateCode.classicalUnrun_classicalRun hcl],
     fun h => by rw [h, GateCode.classicalRun_classicalUnrun hcl]⟩
  simp only [conjCircuit, Matrix.mul_apply, conjTranspose_apply, phaseMat_classical hcl]
  rw [Finset.sum_eq_single (GateCode.classicalUnrun gs y₂)]
  · rw [Finset.sum_eq_single (GateCode.classicalUnrun gs y₁)]
    · rw [ite_eq_left ((hiff y₁ _).mpr rfl), ite_eq_left ((hiff y₂ _).mpr rfl),
        one_mul, star_one, mul_one]
    · intro z₁ _ hz₁
      rw [ite_eq_right (fun h => hz₁ ((hiff y₁ z₁).mp h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z₂ _ hz₂
    rw [ite_eq_right (fun h => hz₂ ((hiff y₂ z₂).mp h)), star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Local unitaries on system wires or ancilla wires -/

private theorem phaseMat_sysUnitary_combine {w m : ℕ} {g : PhaseGateCode} (hg : g.WellFormed w)
    (y x : Fin w → Bool) (anc_y anc_x : Fin m → Bool) :
    phaseMat (w + m) [g] (combine y anc_y) (combine x anc_x) =
      if anc_y = anc_x then phaseMat w [g] y x else 0 := by
  have hrel : PhaseGateCode.toPlacedGate? (w + m) g =
      (PhaseGateCode.toPlacedGate? w g).map (PlacedGate.mapWires (Fin.castAddEmb m)) := by
    have hrid : g.relabel id = g := by
      rcases g with ⟨_, ⟨_, _, _⟩⟩
      simp [PhaseGateCode.relabel, GateCode.relabel]
    simpa only [hrid] using
      PhaseGateCode.toPlacedGate?_relabel (Fin.castAddEmb m) id (fun _ => rfl) hg
  rcases hpg : PhaseGateCode.toPlacedGate? w g with _ | pg
  · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      hrel, hpg, Option.map_none, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
      combine_eq_iff]
    by_cases hanc : anc_y = anc_x <;> simp [hanc]
  · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      hrel, hpg, Option.map_some, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply, PlacedGate.mapWires]
    have hcomp (u : Fin w → Bool) (a : Fin m → Bool) :
        combine u a ∘ pg.wires.trans (Fin.castAddEmb m) = u ∘ pg.wires := by
      funext i; exact combine_lt u a (pg.wires i).isLt
    have hoff : (∀ j : Fin (w + m), (¬∃ i, (pg.wires.trans (Fin.castAddEmb m)) i = j) →
          combine y anc_y j = combine x anc_x j) ↔
        (anc_y = anc_x ∧ ∀ j : Fin w, (¬∃ i, pg.wires i = j) → y j = x j) := by
      constructor
      · intro hall
        refine ⟨funext fun k => ?_, fun j hj => ?_⟩
        · have hnot : ¬∃ i, (pg.wires.trans (Fin.castAddEmb m)) i = ⟨w + k.val, by omega⟩ := by
            rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; simp at hv; omega
          have h := hall ⟨w + k.val, by omega⟩ hnot
          rw [combine_ge y anc_y (by omega) (by omega),
            combine_ge x anc_x (by omega) (by omega)] at h
          have hk : (⟨w + k.val - w, by omega⟩ : Fin m) = k := Fin.ext (by dsimp only; omega)
          rwa [hk] at h
        · have hnot : ¬∃ i, (pg.wires.trans (Fin.castAddEmb m)) i = ⟨j.val, by omega⟩ := by
            rintro ⟨i, hi⟩; exact hj ⟨i, Fin.ext (by simpa using congrArg Fin.val hi)⟩
          have h := hall ⟨j.val, by omega⟩ hnot
          rwa [combine_lt y anc_y j.isLt, combine_lt x anc_x j.isLt] at h
      · rintro ⟨rfl, hsys⟩ j hj
        by_cases hlt : j.val < w
        · have hj' : ¬∃ i, pg.wires i = ⟨j.val, hlt⟩ := by
            rintro ⟨i, hi⟩; exact hj ⟨i, Fin.ext (by simpa using congrArg Fin.val hi)⟩
          have h := hsys ⟨j.val, hlt⟩ hj'
          simpa only [combine, hlt, ↓reduceDIte] using h
        · simp only [combine, hlt, ↓reduceDIte]
    by_cases hanc : anc_y = anc_x
    · rw [ite_eq_left hanc]
      by_cases hsys : ∀ j : Fin w, (¬∃ i, pg.wires i = j) → y j = x j
      · rw [ite_eq_left (hoff.mpr ⟨hanc, hsys⟩), ite_eq_left hsys, hcomp y anc_y, hcomp x anc_x]
      · rw [ite_eq_right (fun h => hsys (hoff.mp h).2), ite_eq_right hsys]
    · rw [ite_eq_right (fun h => hanc (hoff.mp h).1), ite_eq_right hanc]

private theorem traceAnc_conj_sysUnitary {w m : ℕ} {g : PhaseGateCode} (hg : g.WellFormed w)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    traceAnc w m (conjCircuit (w + m) [g] σ) =
      phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ := by
  ext x₁ x₂
  simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply, sum_combine,
    phaseMat_sysUnitary_combine hg]
  have hinner (anc : Fin m → Bool) :
      ∑ y₂ : Fin w → Bool, ∑ a₂ : Fin m → Bool,
        (∑ y₁ : Fin w → Bool, ∑ a₁ : Fin m → Bool,
          (if anc = a₁ then phaseMat w [g] x₁ y₁ else 0) * σ (combine y₁ a₁) (combine y₂ a₂)) *
        star (if anc = a₂ then phaseMat w [g] x₂ y₂ else 0) =
      ∑ y₂ : Fin w → Bool,
        (∑ y₁ : Fin w → Bool, phaseMat w [g] x₁ y₁ * σ (combine y₁ anc) (combine y₂ anc)) *
          star (phaseMat w [g] x₂ y₂) := by
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_eq_single anc]
    · simp only [↓reduceIte]
      refine congrArg (· * _) (Finset.sum_congr rfl fun y₁ _ => ?_)
      rw [Finset.sum_eq_single anc]
      · simp only [↓reduceIte]
      · intro a₁ _ ha₁; simp only [Ne.symm ha₁, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a₂ _ ha₂; simp only [Ne.symm ha₂, ↓reduceIte, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [← Finset.mul_sum]

private theorem traceAnc_conj_ancUnitary {w m : ℕ} {g : PhaseGateCode}
    (hge : ∀ q ∈ g.qubits, w ≤ q)
    (σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ) :
    traceAnc w m (conjCircuit (w + m) [g] σ) = traceAnc w m σ := by
  have hunit : (phaseMat (w + m) [g])ᴴ * phaseMat (w + m) [g] = 1 := by
    simpa only [phaseMat, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp (Circuit.matrix (Circuit.ofPhaseCodes (w + m) [g])).property
  have hzero_sys (y x : Fin w → Bool) (a₁ a₂ : Fin m → Bool) (hyx : y ≠ x) :
      phaseMat (w + m) [g] (combine y a₁) (combine x a₂) = 0 := by
    have ⟨j, hj⟩ : ∃ j : Fin w, y j ≠ x j := by
      by_contra hall; push Not at hall; exact hyx (funext hall)
    exact phaseMat_singleton_eq_zero_of_ne (n := w + m) (j := ⟨j.val, by omega⟩)
      (fun hm => absurd (hge _ hm) (not_le.mpr j.isLt))
      (by simpa only [combine_lt y a₁ j.isLt, combine_lt x a₂ j.isLt] using hj)
  have hindep (x₁ x₂ : Fin w → Bool) (a₁ a₂ : Fin m → Bool) :
      phaseMat (w + m) [g] (combine x₁ a₁) (combine x₁ a₂) =
        phaseMat (w + m) [g] (combine x₂ a₁) (combine x₂ a₂) := by
    by_cases hwf : g.WellFormed (w + m)
    · let g₀ := g.relabel (· - w)
      have hsub_add : ∀ q ∈ g.qubits, w + (q - w) = q := fun q hq => by
        have := hge q hq; omega
      have hrelabel : g₀.relabel (w + ·) = g := by
        rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
        simp only [g₀, PhaseGateCode.relabel, GateCode.relabel, List.map_map,
          PhaseGateCode.mk.injEq, GateCode.mk.injEq, true_and]
        refine ⟨hsub_add t (by simp [PhaseGateCode.qubits, GateCode.qubits]), ?_⟩
        refine (List.map_congr_left fun c hc => ?_).trans (List.map_id cs)
        exact hsub_add c (by simp [PhaseGateCode.qubits, GateCode.qubits, hc])
      have hg₀ : g₀.WellFormed m := by
        have hlt := phaseGateCode_wires_lt_of_wf hwf
        rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
        have hnd_map : ∀ {l : List ℕ}, l.Nodup → (∀ q ∈ l, w ≤ q) →
            (l.map (· - w)).Nodup := by
          intro l hnd hl
          induction l with
          | nil => exact List.nodup_nil
          | cons u us ih =>
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd.2 fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩
            obtain ⟨v, hv, huv⟩ := List.mem_map.mp hm
            have hu := hl u List.mem_cons_self
            have hv' := hl v (List.mem_cons_of_mem _ hv)
            have : v = u := by omega
            exact hnd.1 (this ▸ hv)
        have hwf_of_noninv (h1 : isP = false → inv = false) :
            g₀.WellFormed m := by
          have hwf1 : (isP = false ∧ inv = false) ∨ isP = true := by
            cases isP with
            | false => exact Or.inl ⟨rfl, h1 rfl⟩
            | true => exact Or.inr rfl
          rcases hwf1 with ⟨rfl, rfl⟩ | rfl <;>
          · refine ⟨by simpa [g₀, PhaseGateCode.relabel, GateCode.relabel] using hwf.1, ?_,
              fun q hq => ?_⟩
            · simpa [g₀, PhaseGateCode.relabel, GateCode.relabel] using hnd_map hwf.2.1 hge
            · simp only [List.mem_cons, List.mem_map] at hq
              rcases hq with rfl | ⟨c, hc, rfl⟩
              · have := hlt t (by simp [PhaseGateCode.qubits, GateCode.qubits])
                have := hge t (by simp [PhaseGateCode.qubits, GateCode.qubits]); omega
              · have := hlt c (by simp [PhaseGateCode.qubits, GateCode.qubits, hc])
                have := hge c (by simp [PhaseGateCode.qubits, GateCode.qubits, hc]); omega
        cases isP with
        | false =>
          cases inv with
          | true =>
            rcases hwf with ⟨ht, rfl⟩
            refine ⟨?_, rfl⟩
            have := hge t (by simp [PhaseGateCode.qubits, GateCode.qubits])
            dsimp only [g₀, PhaseGateCode.relabel, GateCode.relabel]
            omega
          | false => exact hwf_of_noninv fun _ => rfl
        | true => exact hwf_of_noninv fun h => Bool.noConfusion h
      have hrel : PhaseGateCode.toPlacedGate? (w + m) g =
          (PhaseGateCode.toPlacedGate? m g₀).map (PlacedGate.mapWires (Fin.natAddEmb w)) := by
        simpa only [hrelabel] using
          PhaseGateCode.toPlacedGate?_relabel (Fin.natAddEmb w) (w + ·) (fun _ => rfl) hg₀
      rcases hp : PhaseGateCode.toPlacedGate? m g₀ with _ | pg₀
      · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
          hrel, hp, Option.map_none, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
          combine_eq_iff, true_and]
      · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
          hrel, hp, Option.map_some, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          PlacedGate.matrix_apply, PlacedGate.mapWires]
        have hcomp (x : Fin w → Bool) (a : Fin m → Bool) :
            combine x a ∘ pg₀.wires.trans (Fin.natAddEmb w) = a ∘ pg₀.wires := by
          funext i
          simpa only [Function.comp_apply, Function.Embedding.trans_apply, Fin.natAddEmb_apply,
            Fin.natAdd, Nat.add_sub_cancel_left] using
            combine_ge x a (Nat.le_add_right w (pg₀.wires i).val) (by omega)
        have hoff (x : Fin w → Bool) :
            (∀ j : Fin (w + m), (¬∃ i, (pg₀.wires.trans (Fin.natAddEmb w)) i = j) →
              combine x a₁ j = combine x a₂ j) ↔
            (∀ k : Fin m, (¬∃ i, pg₀.wires i = k) → a₁ k = a₂ k) := by
          constructor
          · intro hall k hk
            have h := hall (Fin.natAdd w k) fun ⟨i, hi⟩ =>
              hk ⟨i, Fin.ext (Nat.add_left_cancel (congrArg Fin.val hi))⟩
            simpa only [Fin.natAdd, Nat.add_sub_cancel_left] using
              (combine_ge x a₁ (Nat.le_add_right w k.val) (by omega)).symm.trans
                (h.trans (combine_ge x a₂ (Nat.le_add_right w k.val) (by omega)))
          · intro hall j hj
            by_cases hlt : j.val < w
            · simp only [combine, hlt, ↓reduceDIte]
            · simp only [combine, hlt, ↓reduceDIte]
              exact hall ⟨j.val - w, by omega⟩ fun ⟨i, hi⟩ =>
                hj ⟨i, Fin.ext (by
                  simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.val_natAdd]
                  have := congrArg Fin.val hi; dsimp only at this; omega)⟩
        by_cases hcond : ∀ k : Fin m, (¬∃ i, pg₀.wires i = k) → a₁ k = a₂ k
        · rw [ite_eq_left ((hoff x₁).mpr hcond), ite_eq_left ((hoff x₂).mpr hcond),
            hcomp x₁ a₁, hcomp x₁ a₂, hcomp x₂ a₁, hcomp x₂ a₂]
        · rw [ite_eq_right (fun h => hcond ((hoff x₁).mp h)),
            ite_eq_right (fun h => hcond ((hoff x₂).mp h))]
    · have hnone : PhaseGateCode.toPlacedGate? (w + m) g = none :=
        Option.not_isSome_iff_eq_none.mp fun hs =>
          hwf (PhaseGateCode.isSome_toPlacedGate?_iff.mp hs)
      simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
        hnone, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, combine_eq_iff, true_and]
  ext x₁ x₂
  simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply, sum_combine]
  have hstep (anc : Fin m → Bool) :
      ∑ y₂ : Fin w → Bool, ∑ a₂ : Fin m → Bool,
        (∑ y₁ : Fin w → Bool, ∑ a₁ : Fin m → Bool,
          phaseMat (w + m) [g] (combine x₁ anc) (combine y₁ a₁) *
            σ (combine y₁ a₁) (combine y₂ a₂)) *
        star (phaseMat (w + m) [g] (combine x₂ anc) (combine y₂ a₂)) =
      ∑ a₂ : Fin m → Bool, ∑ a₁ : Fin m → Bool,
        (star (phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₂)) *
          phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₁)) *
          σ (combine x₁ a₁) (combine x₂ a₂) := by
    rw [Finset.sum_eq_single x₂]
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [hindep x₂ x₁ anc a₂]; ring
      · intro y₁ _ hy₁
        have h0 : ∑ a₁ : Fin m → Bool,
            phaseMat (w + m) [g] (combine x₁ anc) (combine y₁ a₁) *
              σ (combine y₁ a₁) (combine x₂ a₂) = 0 :=
          Finset.sum_eq_zero fun a₁ _ => by rw [hzero_sys x₁ y₁ anc a₁ hy₁.symm, zero_mul]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₂ _ hy₂
      exact Finset.sum_eq_zero fun a₂ _ => by
        rw [hzero_sys x₂ y₂ anc a₂ hy₂.symm, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hsum_a2 (a₂ : Fin m → Bool) :
      ∑ anc : Fin m → Bool, ∑ a₁ : Fin m → Bool,
        (star (phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₂)) *
          phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₁)) *
          σ (combine x₁ a₁) (combine x₂ a₂) =
      σ (combine x₁ a₂) (combine x₂ a₂) := by
    rw [Finset.sum_comm]
    have horth (a₁ : Fin m → Bool) :
        ∑ anc : Fin m → Bool,
          star (phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₂)) *
            phaseMat (w + m) [g] (combine x₁ anc) (combine x₁ a₁) =
        if a₂ = a₁ then 1 else 0 := by
      have h := congrFun (congrFun hunit (combine x₁ a₂)) (combine x₁ a₁)
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, sum_combine,
        combine_eq_iff, true_and] at h
      rw [Finset.sum_eq_single x₁] at h
      · exact h
      · intro y _ hy
        exact Finset.sum_eq_zero fun anc _ => by rw [hzero_sys y x₁ anc a₁ hy, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_eq_single a₂]
    · rw [← Finset.sum_mul, horth a₂, ite_eq_left rfl, one_mul]
    · intro a₁ _ ha₁
      rw [← Finset.sum_mul, horth a₁, ite_eq_right ha₁.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum_a2]

/-! ### Single-operation exactness: measure and reset -/

private theorem measure_step {w m a t : ℕ} (ht : t < w) (hwa : w ≤ a) (ha : a + 1 ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) [cnotCode a t] σ) =
      (ChannelOpCode.measure t).applyDM w (traceAnc w m σ) := by
  have hcl : GateCode.IsClassical (w + m) [⟨false, a, [t]⟩] := fun g hg => by
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨rfl, wellFormed_cnotCode (by omega) (by omega) (by omega)⟩
  set k : Fin m := ⟨a - w, by omega⟩
  have hunrun (x : Fin w → Bool) (anc : Fin m → Bool) :
      GateCode.classicalUnrun [⟨false, a, [t]⟩] (combine x anc) =
        combine x (Function.update anc k (anc k ^^ x ⟨t, ht⟩)) := by
    refine funext_readBit fun c => ?_
    simp only [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_nil,
      GateCode.readBit_classicalStep, List.all_cons,
      List.all_nil, Bool.and_true]
    by_cases hca : c = a
    · rw [hca, readBit_of_lt _ (by omega : a < w + m), readBit_of_lt _ (by omega : t < w + m),
        readBit_of_lt _ (by omega : a < w + m), combine_ge x anc hwa (by omega),
        combine_lt x anc ht, combine_ge x _ hwa (by omega)]
      simp only [show a < w + m by omega, and_self, decide_true, Bool.true_and, k,
        Function.update_self]
    · by_cases hcm : c < w + m
      · rw [readBit_of_lt _ hcm, readBit_of_lt _ hcm]
        by_cases hcw : c < w
        · simp [combine_lt x anc hcw, combine_lt x _ hcw, hca]
        · rw [combine_ge x anc (by omega) hcm, combine_ge x _ (by omega) hcm]
          have hne : (⟨c - w, by omega⟩ : Fin m) ≠ k := fun heq => by
            have := congrArg Fin.val heq
            dsimp only [k] at this
            exact hca (by omega)
          simp [hca, Function.update_of_ne hne]
      · rw [readBit_of_le _ (not_lt.mp hcm), readBit_of_le _ (not_lt.mp hcm)]
        simp [hca]
  ext x₁ x₂
  have hcnot_eq : [cnotCode a t] = [⟨false, a, [t]⟩].map (fun g => ⟨false, g⟩) := rfl
  simp only [traceAnc, hcnot_eq, conjCircuit_classical_apply hcl, hunrun, ChannelOpCode.applyDM,
    Matrix.add_apply, projBitMat_conjTranspose]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases hbit : x₁ ⟨t, ht⟩ = x₂ ⟨t, ht⟩
  · have hbij : ∑ anc : Fin m → Bool,
        σ (combine x₁ (Function.update anc k (anc k ^^ x₁ ⟨t, ht⟩)))
          (combine x₂ (Function.update anc k (anc k ^^ x₂ ⟨t, ht⟩))) =
        ∑ anc : Fin m → Bool, σ (combine x₁ anc) (combine x₂ anc) := by
      rw [← hbit]
      let f : (Fin m → Bool) → (Fin m → Bool) :=
        fun anc => Function.update anc k (anc k ^^ x₁ ⟨t, ht⟩)
      have hf_inv : Function.Involutive f := fun anc => funext fun j => by
        by_cases hj : j = k <;> simp [f, hj]
      exact Fintype.sum_equiv (hf_inv.toPerm f) _ _ fun _ => rfl
    rw [hbij, ← hbit]
    cases x₁ ⟨t, ht⟩ <;> simp [traceAnc]
  · have hzero : ∑ anc : Fin m → Bool,
        σ (combine x₁ (Function.update anc k (anc k ^^ x₁ ⟨t, ht⟩)))
          (combine x₂ (Function.update anc k (anc k ^^ x₂ ⟨t, ht⟩))) = 0 := by
      refine Finset.sum_eq_zero fun anc _ => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
      rw [combine_ge x₁ _ hwa (by omega), combine_ge x₂ _ hwa (by omega)]
      simp only [k, Function.update_self]
      cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> cases anc k <;>
        first | exact absurd (hx1.trans hx2.symm) hbit | exact Or.inl rfl | exact Or.inr rfl
    rw [hzero]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;>
      first | exact absurd (hx1.trans hx2.symm) hbit |
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero, add_zero]

private theorem reset_step {w m a t : ℕ} (ht : t < w) (hwa : w ≤ a) (ha : a + 1 ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) (swapCodes t a) σ) =
      (ChannelOpCode.reset t).applyDM w (traceAnc w m σ) := by
  have hcl : GateCode.IsClassical (w + m) (GateCode.swapWireCodes a t) :=
    GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
  set k : Fin m := ⟨a - w, by omega⟩
  have hswap_eq : swapCodes t a = (GateCode.swapWireCodes a t).map (fun g => ⟨false, g⟩) := rfl
  have hunrun (x : Fin w → Bool) (anc : Fin m → Bool) :
      GateCode.classicalUnrun (GateCode.swapWireCodes a t) (combine x anc) =
        combine (Function.update x ⟨t, ht⟩ (anc k)) (Function.update anc k (x ⟨t, ht⟩)) := by
    refine funext_readBit fun c => ?_
    rw [GateCode.classicalUnrun_eq_classicalRun_reverse]
    have hrev : (GateCode.swapWireCodes a t).reverse = GateCode.swapWireCodes a t := rfl
    rw [hrev]
    by_cases hca : c = a
    · rw [hca, GateCode.readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),
        readBit_of_lt _ (by omega : t < w + m), readBit_of_lt _ (by omega : a < w + m),
        combine_lt x anc ht, combine_ge _ _ hwa (by omega)]
      simp [k]
    · by_cases hct : c = t
      · rw [hct]
        have hbit : readBit (GateCode.classicalRun (GateCode.swapWireCodes a t) (combine x anc)) t =
            readBit (combine x anc) a := by
          simp only [GateCode.swapWireCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
            GateCode.readBit_classicalStep,
            List.all_cons, List.all_nil, Bool.and_true,
            show a < w + m by omega, show t < w + m by omega, show t ≠ a by omega,
            decide_true, decide_false, and_self, false_and, Bool.false_and,
            Bool.true_and, Bool.xor_false]
          cases readBit (combine x anc) t <;> cases readBit (combine x anc) a <;> rfl
        rw [hbit, readBit_of_lt _ (by omega : a < w + m), readBit_of_lt _ (by omega : t < w + m),
          combine_ge x anc hwa (by omega), combine_lt _ _ ht]
        simp [k]
      · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne hca hct]
        by_cases hcm : c < w + m
        · rw [readBit_of_lt _ hcm, readBit_of_lt _ hcm]
          by_cases hcw : c < w
          · rw [combine_lt x anc hcw, combine_lt _ _ hcw]
            have hne : (⟨c, hcw⟩ : Fin w) ≠ ⟨t, ht⟩ := fun h => hct (congrArg Fin.val h)
            simp [Function.update_of_ne hne]
          · rw [combine_ge x anc (by omega) hcm, combine_ge _ _ (by omega) hcm]
            have hne : (⟨c - w, by omega⟩ : Fin m) ≠ k := fun h => by
              apply hca; have := congrArg Fin.val h; dsimp only [k] at this; omega
            simp [Function.update_of_ne hne]
        · rw [readBit_of_le _ (not_lt.mp hcm), readBit_of_le _ (not_lt.mp hcm)]
  have hK (x z : Fin w → Bool) :
      (flipBitMat w t * projBitMat w t true) x z =
        if x ⟨t, ht⟩ = false ∧ z = Function.update x ⟨t, ht⟩ true then 1 else 0 := by
    simp only [flipBitMat, projBitMat, ht, ↓reduceDIte, mul_diagonal, of_apply]
    by_cases hx : x ⟨t, ht⟩ = false
    · by_cases hz : z ⟨t, ht⟩ = true
      · have hiff : x = Function.update z ⟨t, ht⟩ (!(z ⟨t, ht⟩)) ↔
            z = Function.update x ⟨t, ht⟩ true := by
          constructor
          · intro h; funext j; by_cases hj : j = ⟨t, ht⟩
            · subst hj; simp [hz]
            · have := congrFun h j
              simp only [Function.update_of_ne hj] at this ⊢; exact this.symm
          · intro h; funext j; by_cases hj : j = ⟨t, ht⟩
            · subst hj; simp [hx, hz]
            · have := congrFun h j
              simp only [Function.update_of_ne hj] at this ⊢; exact this.symm
        by_cases hxz : z = Function.update x ⟨t, ht⟩ true
        · rw [ite_eq_left (hiff.mpr hxz), ite_eq_left hz, ite_eq_left ⟨hx, hxz⟩, mul_one]
        · rw [ite_eq_right (mt hiff.mp hxz), ite_eq_left hz, ite_eq_right (fun h => hxz h.2),
            zero_mul]
      · have hne : z ≠ Function.update x ⟨t, ht⟩ true := fun h => by
          rw [h, Function.update_self] at hz; exact hz rfl
        rw [ite_eq_right hz, mul_zero, ite_eq_right (fun h => hne h.2)]
    · have hxt : x ⟨t, ht⟩ = true := Bool.eq_true_of_not_eq_false hx
      by_cases hz : z ⟨t, ht⟩ = true
      · have hne : x ≠ Function.update z ⟨t, ht⟩ (!(z ⟨t, ht⟩)) := fun h => by
          have := congrFun h ⟨t, ht⟩; simp [hxt, hz] at this
        rw [ite_eq_right hne, ite_eq_left hz, zero_mul, ite_eq_right (fun h => hx h.1)]
      · rw [ite_eq_right hz, mul_zero, ite_eq_right (fun h => hx h.1)]
  ext x₁ x₂
  simp only [traceAnc, hswap_eq, conjCircuit_classical_apply hcl, hunrun, ChannelOpCode.applyDM,
    Matrix.add_apply]
  have hP0 : (projBitMat w t false * traceAnc w m σ * (projBitMat w t false)ᴴ) x₁ x₂ =
      if x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false then traceAnc w m σ x₁ x₂ else 0 := by
    rw [projBitMat_conjTranspose]
    simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;> simp
  have hK1 : ((flipBitMat w t * projBitMat w t true) * traceAnc w m σ *
        (flipBitMat w t * projBitMat w t true)ᴴ) x₁ x₂ =
      if x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false then
        traceAnc w m σ (Function.update x₁ ⟨t, ht⟩ true) (Function.update x₂ ⟨t, ht⟩ true)
      else 0 := by
    simp only [Matrix.mul_apply, conjTranspose_apply, hK]
    by_cases h12 : x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false
    · rcases h12 with ⟨h1, h2⟩
      simp only [h1, h2, true_and, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (Function.update x₂ ⟨t, ht⟩ true)]
      · rw [Finset.sum_eq_single (Function.update x₁ ⟨t, ht⟩ true)]
        · simp
        · intro u₁ _ hu₁; simp [hu₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u₂ _ hu₂; simp [hu₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun u₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun u₁ _ => ?_
      by_cases h1 : x₁ ⟨t, ht⟩ = false
      · have h2 : x₂ ⟨t, ht⟩ ≠ false := fun h => h12 ⟨h1, h⟩
        simp [h2]
      · simp [h1]
  rw [hP0, hK1]
  by_cases h12 : x₁ ⟨t, ht⟩ = false ∧ x₂ ⟨t, ht⟩ = false
  · rcases h12 with ⟨h1, h2⟩
    simp only [h1, h2, and_self, ↓reduceIte, traceAnc]
    have hzero_true (y₁ y₂ : Fin w → Bool) :
        ∑ anc ∈ Finset.univ.filter (fun anc : Fin m → Bool => anc k = false),
          σ (combine y₁ anc) (combine y₂ anc) =
        ∑ anc : Fin m → Bool, σ (combine y₁ anc) (combine y₂ anc) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun anc : Fin m → Bool => anc k = false)]
      have h0 : ∑ anc ∈ Finset.univ.filter (fun anc : Fin m → Bool => ¬anc k = false),
          σ (combine y₁ anc) (combine y₂ anc) = 0 := by
        refine Finset.sum_eq_zero fun anc hanc => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, Or.inl ?_⟩
        rw [combine_ge y₁ anc hwa (by omega)]
        simpa [k] using (Finset.mem_filter.mp hanc).2
      rw [h0, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun anc : Fin m → Bool => anc k = false)]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← hzero_true x₁ x₂]
      refine Finset.sum_congr rfl fun anc hanc => ?_
      have hk0 : anc k = false := (Finset.mem_filter.mp hanc).2
      have hx1 : Function.update x₁ ⟨t, ht⟩ false = x₁ := Function.update_eq_self_iff.mpr h1.symm
      have hx2 : Function.update x₂ ⟨t, ht⟩ false = x₂ := Function.update_eq_self_iff.mpr h2.symm
      have ha0 : Function.update anc k false = anc := Function.update_eq_self_iff.mpr hk0.symm
      rw [hk0, hx1, hx2, ha0]
    · rw [← hzero_true]
      refine Finset.sum_nbij' (fun anc => Function.update anc k false)
        (fun anc => Function.update anc k true)
        (fun _ _ => by simp) (fun _ _ => by simp)
        (fun anc hanc => by
          have hk1 : anc k = true := by simpa using (Finset.mem_filter.mp hanc).2
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hk1.symm])
        (fun anc hanc => by
          have hk0 : anc k = false := (Finset.mem_filter.mp hanc).2
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hk0.symm])
        (fun anc hanc => by
          have hk1 : anc k = true := by simpa using (Finset.mem_filter.mp hanc).2
          rw [hk1])
  · rw [ite_eq_right h12, ite_eq_right h12, add_zero]
    refine Finset.sum_eq_zero fun anc _ => hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
    rw [combine_ge _ _ hwa (by omega), combine_ge _ _ hwa (by omega)]
    simp only [k, Function.update_self]
    cases hx1 : x₁ ⟨t, ht⟩ <;> cases hx2 : x₂ ⟨t, ht⟩ <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd ⟨hx1, hx2⟩ h12

/-! ### Disjoint Fredkin (CSWAP) layers and `condGate` step -/

private def cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n)) : List GateCode :=
  ps.flatMap fun p => GateCode.fredkinCodes c.val p.1.val p.2.val

private def permOfPairs {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | p :: ps => Equiv.swap p.1 p.2 * permOfPairs ps

private def pairElems {n : ℕ} (ps : List (Fin n × Fin n)) : List (Fin n) :=
  ps.flatMap fun p => [p.1, p.2]

private theorem permOfPairs_apply_of_not_mem {n : ℕ} {ps : List (Fin n × Fin n)} {q : Fin n}
    (hq : q ∉ pairElems ps) : permOfPairs ps q = q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hq
    simp only [permOfPairs, Equiv.Perm.mul_apply, ih hq.2]
    exact Equiv.swap_apply_of_ne_of_ne hq.1.1 hq.1.2

private theorem permOfPairs_comm_swap {n : ℕ} {ps : List (Fin n × Fin n)} {a b : Fin n}
    (ha : a ∉ pairElems ps) (hb : b ∉ pairElems ps) :
    Equiv.swap a b * permOfPairs ps = permOfPairs ps * Equiv.swap a b := by
  apply Equiv.Perm.Disjoint.commute
  intro q
  by_cases h1 : q = a
  · subst h1; right; exact permOfPairs_apply_of_not_mem ha
  · by_cases h2 : q = b
    · subst h2; right; exact permOfPairs_apply_of_not_mem hb
    · left; exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem permOfPairs_mul_self {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) : permOfPairs ps * permOfPairs ps = 1 := by
  induction ps with
  | nil => simp [permOfPairs]
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    have hcomm := permOfPairs_comm_swap hnd.1.2 hnd.2.1
    have hih := ih hnd.2.2
    simp only [permOfPairs]
    calc (Equiv.swap p.1 p.2 * permOfPairs ps) * (Equiv.swap p.1 p.2 * permOfPairs ps)
        = Equiv.swap p.1 p.2 * (permOfPairs ps * Equiv.swap p.1 p.2) * permOfPairs ps := by
          simp only [mul_assoc]
      _ = Equiv.swap p.1 p.2 * (Equiv.swap p.1 p.2 * permOfPairs ps) * permOfPairs ps := by
          rw [← hcomm]
      _ = (Equiv.swap p.1 p.2 * Equiv.swap p.1 p.2) * (permOfPairs ps * permOfPairs ps) := by
          simp only [mul_assoc]
      _ = 1 := by rw [Equiv.swap_mul_self, hih, mul_one]

private theorem permOfPairs_append {n : ℕ} (ps₁ ps₂ : List (Fin n × Fin n)) :
    permOfPairs (ps₁ ++ ps₂) = permOfPairs ps₁ * permOfPairs ps₂ := by
  induction ps₁ with
  | nil => simp [permOfPairs]
  | cons p ps₁ ih => simp [permOfPairs, ih, mul_assoc]

private theorem permOfPairs_reverse {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) : permOfPairs ps.reverse = permOfPairs ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rw [List.reverse_cons, permOfPairs_append, ih hnd.2.2]
    simp only [permOfPairs, mul_one]
    exact (permOfPairs_comm_swap hnd.1.2 hnd.2.1).symm

private theorem permOfPairs_apply_snd {n : ℕ} {ps : List (Fin n × Fin n)}
    (hnd : (pairElems ps).Nodup) {p : Fin n × Fin n} (hp : p ∈ ps) :
    permOfPairs ps p.2 = p.1 := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [permOfPairs, Equiv.Perm.mul_apply, permOfPairs_apply_of_not_mem hnd.2.1,
        Equiv.swap_apply_right]
    · have hmem : p.1 ∈ pairElems ps := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hne1 : p.1 ≠ q.1 := fun h => hnd.1.2 (h ▸ hmem)
      have hne2 : p.1 ≠ q.2 := fun h => hnd.2.1 (h ▸ hmem)
      simp only [permOfPairs, Equiv.Perm.mul_apply, ih hnd.2.2 hp,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem isClassical_cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) : GateCode.IsClassical n (cswapRawList c ps) := by
  refine GateCode.IsClassical.flatMap fun p hp => ?_
  have h1 : p.1 ∈ pairElems ps := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have h2 : p.2 ∈ pairElems ps := List.mem_flatMap.mpr ⟨p, hp, by simp⟩
  have hcnot : c ∉ pairElems ps := (List.nodup_cons.mp hnd).1
  have hca : c.val ≠ p.1.val := fun h => hcnot (Fin.ext h ▸ h1)
  have hcb : c.val ≠ p.2.val := fun h => hcnot (Fin.ext h ▸ h2)
  have hab : p.1.val ≠ p.2.val := by
    have hndp := (List.nodup_cons.mp hnd).2
    have hsub : ∀ {l : List (Fin n × Fin n)}, (pairElems l).Nodup → p ∈ l → p.1 ≠ p.2 := by
      intro l hl hpl
      induction l with
      | nil => simp at hpl
      | cons q l ih =>
        simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, not_or] at hl
        rcases List.mem_cons.mp hpl with rfl | hpl
        · exact hl.1.1
        · exact ih hl.2.2 hpl
    exact fun h => hsub hndp hp (Fin.ext h)
  exact GateCode.isClassical_fredkinCodes c.isLt p.1.isLt p.2.isLt hca hcb hab

private theorem classicalRun_cswapRawList {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) (z : Fin n → Bool) :
    GateCode.classicalRun (cswapRawList c ps) z = if z c then z ∘ permOfPairs ps else z := by
  induction ps generalizing z with
  | nil => simp [cswapRawList, permOfPairs]
  | cons p ps ih =>
    simp only [pairElems, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    have hca : c ≠ p.1 := hnd.1.1
    have hcb : c ≠ p.2 := hnd.1.2.1
    have hab : p.1 ≠ p.2 := hnd.2.1.1
    have hnd' : (c :: pairElems ps).Nodup :=
      List.nodup_cons.mpr ⟨hnd.1.2.2, hnd.2.2.2⟩
    rw [show cswapRawList c (p :: ps) =
        GateCode.fredkinCodes c.val p.1.val p.2.val ++ cswapRawList c ps from rfl,
      GateCode.classicalRun_append, GateCode.classicalRun_fredkinCodes hcb hab, ih hnd']
    cases hzc : z c with
    | true =>
      have hsc : Equiv.swap p.1 p.2 c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
      simp only [hzc, ↓reduceIte, Function.comp_apply, hsc]
      funext i
      have hcomm := permOfPairs_comm_swap hnd.2.1.2 hnd.2.2.1
      have hi := congrArg (fun π : Equiv.Perm (Fin n) => z (π i)) hcomm
      simp only [permOfPairs, Equiv.Perm.mul_apply, Function.comp_apply] at hi ⊢
    | false =>
      simp only [hzc, Bool.false_eq_true, ↓reduceIte]

private theorem phaseMat_singleton_comp_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ_inv : ∀ i, π (π i) = i) {g g' : PhaseGateCode}
    {a0 a1 a2 : Fin n} (hg : g.WellFormed n)
    (hg'_eq : g' = replaceWires g a0.val a1.val a2.val)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (hπ_wires : match g with
      | ⟨_, ⟨_, t, []⟩⟩ => π a0 = ⟨t, phaseGateCode_wires_lt_of_wf hg t List.mem_cons_self⟩
      | ⟨_, ⟨_, t, [c0]⟩⟩ =>
        π a0 = ⟨t, phaseGateCode_wires_lt_of_wf hg t
          (by simp [PhaseGateCode.qubits, GateCode.qubits])⟩ ∧
        π a1 = ⟨c0, phaseGateCode_wires_lt_of_wf hg c0
          (by simp [PhaseGateCode.qubits, GateCode.qubits])⟩
      | ⟨_, ⟨_, t, [c0, c1]⟩⟩ =>
        π a0 = ⟨t, phaseGateCode_wires_lt_of_wf hg t
          (by simp [PhaseGateCode.qubits, GateCode.qubits])⟩ ∧
        π a1 = ⟨c0, phaseGateCode_wires_lt_of_wf hg c0
          (by simp [PhaseGateCode.qubits, GateCode.qubits])⟩ ∧
        π a2 = ⟨c1, phaseGateCode_wires_lt_of_wf hg c1
          (by simp [PhaseGateCode.qubits, GateCode.qubits])⟩
      | ⟨_, ⟨_, _, _ :: _ :: _ :: _⟩⟩ => True)
    (y x : Fin n → Bool) :
    phaseMat n [g'] (y ∘ π) (x ∘ π) = phaseMat n [g] y x := by
  have hcomp_eq : (y ∘ π = x ∘ π) ↔ y = x :=
    ⟨fun h => funext fun i => by simpa only [Function.comp_apply, hπ_inv] using congrFun h (π i),
     fun h => h ▸ rfl⟩
  let ρ (k : ℕ) : ℕ := if h : k < n then (π ⟨k, h⟩ : ℕ) else k
  have hρ (i : Fin n) : ρ i = (π.toEmbedding i : ℕ) := by simp [ρ]
  have hrelabel : g'.relabel ρ = g := by
    subst hg'_eq
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
    · dsimp only at hπ_wires
      simp only [replaceWires, PhaseGateCode.relabel, GateCode.relabel, List.map_nil, hρ a0,
        Equiv.coe_toEmbedding, hπ_wires]
    · dsimp only at hπ_wires
      simp only [replaceWires, PhaseGateCode.relabel, GateCode.relabel, List.map_cons, List.map_nil,
        hρ a0, hρ a1, Equiv.coe_toEmbedding, hπ_wires.1, hπ_wires.2]
    · dsimp only at hπ_wires
      simp only [replaceWires, PhaseGateCode.relabel, GateCode.relabel, List.map_cons, List.map_nil,
        hρ a0, hρ a1, hρ a2, Equiv.coe_toEmbedding, hπ_wires.1, hπ_wires.2.1, hπ_wires.2.2]
    · cases isP with
      | false =>
        cases inv with
        | true => exact absurd hg.2 (List.cons_ne_nil _ _)
        | false => have := hg.1; simp at this
      | true => have := hg.1; simp at this
  have hg' : g'.WellFormed n := hg'_eq ▸ wellFormed_replaceWires hg a0.isLt a1.isLt a2.isLt
    (Fin.val_ne_of_ne h01) (Fin.val_ne_of_ne h02) (Fin.val_ne_of_ne h12)
  have hrel : PhaseGateCode.toPlacedGate? n g =
      (PhaseGateCode.toPlacedGate? n g').map (PlacedGate.mapWires π.toEmbedding) := by
    simpa only [hrelabel] using PhaseGateCode.toPlacedGate?_relabel π.toEmbedding ρ hρ hg'
  rcases hpg' : PhaseGateCode.toPlacedGate? n g' with _ | pg'
  · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      hrel, hpg', Option.map_none, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
      hcomp_eq]
  · simp only [phaseMat, Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      hrel, hpg', Option.map_some, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix_apply, PlacedGate.mapWires, Function.comp_apply]
    have hcomp (u : Fin n → Bool) : (u ∘ π) ∘ pg'.wires = u ∘ pg'.wires.trans π.toEmbedding := rfl
    have hoff : (∀ j : Fin n, (¬∃ i, pg'.wires i = j) → y (π j) = x (π j)) ↔
        (∀ j : Fin n, (¬∃ i, (pg'.wires.trans π.toEmbedding) i = j) → y j = x j) := by
      constructor
      · intro h j hj
        have hnot : ¬∃ i, pg'.wires i = π j := fun ⟨i, hi⟩ => hj ⟨i, by
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hi, hπ_inv]⟩
        simpa only [hπ_inv] using h (π j) hnot
      · intro h j hj
        exact h (π j) fun ⟨i, hi⟩ => hj ⟨i, π.injective (by simpa using hi)⟩
    by_cases h : ∀ j : Fin n, (¬∃ i, (pg'.wires.trans π.toEmbedding) i = j) → y j = x j
    · rw [ite_eq_left (hoff.mpr h), ite_eq_left h, hcomp y, hcomp x]
    · rw [ite_eq_right (fun h' => h (hoff.mp h')), ite_eq_right h]

private theorem phaseMat_cswap_conj {n : ℕ} (c : Fin n) (ps : List (Fin n × Fin n))
    (hnd : (c :: pairElems ps).Nodup) {g g' : PhaseGateCode}
    (hc_g : c.val ∉ g.qubits) (hc_g' : c.val ∉ g'.qubits)
    (hconj : ∀ y x, phaseMat n [g'] (y ∘ permOfPairs ps) (x ∘ permOfPairs ps) =
      phaseMat n [g] y x) :
    phaseMat n ((cswapRawList c ps).map (fun q => ⟨false, q⟩) ++ [g'] ++
        (cswapRawList c ps.reverse).map (fun q => ⟨false, q⟩)) =
      projBitMat n c.val false * phaseMat n [g'] + projBitMat n c.val true * phaseMat n [g] := by
  have hndp : (pairElems ps).Nodup := (List.nodup_cons.mp hnd).2
  have hnd_rev : (c :: pairElems ps.reverse).Nodup := by
    have hperm_all : ∀ l : List (Fin n × Fin n), List.Perm (pairElems l.reverse) (pairElems l) := by
      intro l
      induction l with
      | nil => exact List.Perm.refl _
      | cons p l ih =>
        simp only [pairElems, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact (List.perm_append_comm).trans (List.Perm.append_left _ ih)
    have hperm := hperm_all ps
    exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (hperm.subset h),
      (hperm.nodup_iff).mpr hndp⟩
  set π := permOfPairs ps
  have hπ_inv : ∀ i, π (π i) = i := fun i => by
    have h := congrArg (fun p : Equiv.Perm (Fin n) => p i) (permOfPairs_mul_self hndp)
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  have hπc : π c = c := permOfPairs_apply_of_not_mem (List.nodup_cons.mp hnd).1
  set f : (Fin n → Bool) → (Fin n → Bool) := fun z => if z c then z ∘ π else z
  have hf_inv : Function.Involutive f := fun z => by
    dsimp only [f]
    cases hzc : z c with
    | true =>
      simp only [hzc, ↓reduceIte, Function.comp_apply, hπc]
      funext i; exact congrArg z (hπ_inv i)
    | false =>
      simp only [hzc, Bool.false_eq_true, ↓reduceIte]
  have hS1 : phaseMat n ((cswapRawList c ps).map (fun q => ⟨false, q⟩)) =
      Matrix.of fun y x => if y = f x then 1 else 0 := by
    ext y x
    rw [phaseMat_classical (isClassical_cswapRawList c ps hnd), classicalRun_cswapRawList c ps hnd]
    rfl
  have hS2 : phaseMat n ((cswapRawList c ps.reverse).map (fun q => ⟨false, q⟩)) =
      Matrix.of fun y x => if y = f x then 1 else 0 := by
    ext y x
    rw [phaseMat_classical (isClassical_cswapRawList c ps.reverse hnd_rev),
      classicalRun_cswapRawList c ps.reverse hnd_rev, permOfPairs_reverse hndp]
    rfl
  rw [phaseMat_append, phaseMat_append, hS1, hS2]
  ext y x
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun u v => if u = f v then 1 else 0
  have hV : (P * (phaseMat n [g'] * P)) y x = phaseMat n [g'] (f y) (f x) := by
    simp only [P, Matrix.mul_apply, of_apply]
    rw [Finset.sum_eq_single (f y)]
    · rw [ite_eq_left (hf_inv y).symm, one_mul, Finset.sum_eq_single (f x)]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      rw [ite_eq_right (fun h => hu (by rw [h, hf_inv])), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (P * (phaseMat n [g'] * P)) y x = _
  rw [hV]
  simp only [Matrix.add_apply, projBitMat, diagonal_mul, c.isLt, ↓reduceDIte]
  cases hyc : y c <;> cases hxc : x c
  · simp only [f, hyc, hxc, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
  · simp only [f, hyc, hxc, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
    rw [phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc, hπc]),
      phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc])]
  · simp only [f, hyc, hxc, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add]
    rw [phaseMat_singleton_eq_zero_of_ne hc_g' (by simp [hyc, hxc, hπc]),
      phaseMat_singleton_eq_zero_of_ne hc_g (by simp [hyc, hxc])]
  · simp only [f, hyc, hxc, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add, hconj]

private theorem condGate_traceAnc_of_matrix {w m a c : ℕ} (hc : c < w) (hwa : w ≤ a)
    (ha : a + 1 ≤ w + m) {g g' : PhaseGateCode} (hg : g.WellFormed w) (hnot : c ∉ g.qubits)
    (hg'_anc : ∀ q ∈ g'.qubits, w ≤ q) (hga : a ∉ g'.qubits)
    {Sgs : List PhaseGateCode}
    (hV : phaseMat (w + m) Sgs =
      projBitMat (w + m) c false * phaseMat (w + m) [g'] +
      projBitMat (w + m) c true * phaseMat (w + m) [g])
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) ([cnotCode a c] ++ Sgs) σ) =
      (ChannelOpCode.condGate c g).applyDM w (traceAnc w m σ) := by
  rw [conjCircuit_append]
  set σ₁ := conjCircuit (w + m) [cnotCode a c] σ
  have htr1 : traceAnc w m σ₁ = (ChannelOpCode.measure c).applyDM w (traceAnc w m σ) :=
    measure_step hc hwa ha hσ
  have hcl_cnot : GateCode.IsClassical (w + m) [⟨false, a, [c]⟩] := fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨rfl, wellFormed_cnotCode (by omega) (by omega) (by omega)⟩
  have hσ₁_zero (u₁ u₂ : Fin (w + m) → Bool)
      (hne : u₁ ⟨a, by omega⟩ ≠ u₁ ⟨c, by omega⟩ ∨ u₂ ⟨a, by omega⟩ ≠ u₂ ⟨c, by omega⟩) :
      σ₁ u₁ u₂ = 0 := by
    rw [show σ₁ u₁ u₂ = conjCircuit (w + m) ([⟨false, a, [c]⟩].map (fun q => ⟨false, q⟩)) σ u₁ u₂
      from rfl, conjCircuit_classical_apply hcl_cnot]
    refine hσ _ _ ⟨⟨a, by omega⟩, le_refl a, ?_⟩
    have hbit (u : Fin (w + m) → Bool) :
        GateCode.classicalUnrun [⟨false, a, [c]⟩] u ⟨a, by omega⟩ =
          (u ⟨a, by omega⟩ ^^ u ⟨c, by omega⟩) := by
      have h := GateCode.readBit_classicalStep (m := w + m) ⟨false, a, [c]⟩ u a
      simp only [GateCode.classicalUnrun_cons, GateCode.classicalUnrun_nil]
      rw [← readBit_of_lt (GateCode.classicalStep ⟨false, a, [c]⟩ u) (by omega : a < w + m)]
      simpa [readBit_of_lt _ (by omega : a < w + m),
        readBit_of_lt _ (by omega : c < w + m), show a < w + m by omega] using h
    rw [hbit u₁, hbit u₂]
    have hxor {b₁ b₂ : Bool} (h : b₁ ≠ b₂) : (b₁ ^^ b₂) = true := by
      cases b₁ <;> cases b₂ <;> first | rfl | exact absurd rfl h
    exact hne.imp hxor hxor
  have hV_row (y x : Fin (w + m) → Bool) :
      phaseMat (w + m) Sgs y x =
        if y ⟨c, by omega⟩ then phaseMat (w + m) [g] y x else phaseMat (w + m) [g'] y x := by
    rw [congrFun (congrFun hV y) x]
    simp only [Matrix.add_apply, projBitMat, diagonal_mul, show c < w + m by omega, ↓reduceDIte]
    cases y ⟨c, by omega⟩ <;> simp
  have hV_zero_c (y x : Fin (w + m) → Bool) (h : y ⟨c, by omega⟩ ≠ x ⟨c, by omega⟩) :
      phaseMat (w + m) Sgs y x = 0 := by
    rw [hV_row]
    split_ifs
    · exact phaseMat_singleton_eq_zero_of_ne hnot h
    · exact phaseMat_singleton_eq_zero_of_ne (fun hm => absurd (hg'_anc c hm) (not_le.mpr hc)) h
  have hV_zero_a (y x : Fin (w + m) → Bool) (h : y ⟨a, by omega⟩ ≠ x ⟨a, by omega⟩) :
      phaseMat (w + m) Sgs y x = 0 := by
    rw [hV_row]
    split_ifs
    · exact phaseMat_singleton_eq_zero_of_ne
        (fun hm => absurd (phaseGateCode_wires_lt_of_wf hg a hm) (not_lt.mpr hwa)) h
    · exact phaseMat_singleton_eq_zero_of_ne hga h
  ext x₁ x₂
  by_cases hneq : x₁ ⟨c, hc⟩ ≠ x₂ ⟨c, hc⟩
  · have hL : traceAnc w m (conjCircuit (w + m) Sgs σ₁) x₁ x₂ = 0 := by
      simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_eq_zero fun anc _ => Finset.sum_eq_zero fun u₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun u₁ _ => ?_
      by_cases h1c : (combine x₁ anc) ⟨c, by omega⟩ = u₁ ⟨c, by omega⟩
      · by_cases h2c : (combine x₂ anc) ⟨c, by omega⟩ = u₂ ⟨c, by omega⟩
        · by_cases h1a : (combine x₁ anc) ⟨a, by omega⟩ = u₁ ⟨a, by omega⟩
          · by_cases h2a : (combine x₂ anc) ⟨a, by omega⟩ = u₂ ⟨a, by omega⟩
            · have haeq : u₁ ⟨a, by omega⟩ = u₂ ⟨a, by omega⟩ := by
                rw [← h1a, ← h2a, combine_ge x₁ anc hwa (by omega),
                  combine_ge x₂ anc hwa (by omega)]
              have hceq : u₁ ⟨c, by omega⟩ ≠ u₂ ⟨c, by omega⟩ := by
                rw [← h1c, ← h2c, combine_lt x₁ anc hc, combine_lt x₂ anc hc]; exact hneq
              have hne : u₁ ⟨a, by omega⟩ ≠ u₁ ⟨c, by omega⟩ ∨
                  u₂ ⟨a, by omega⟩ ≠ u₂ ⟨c, by omega⟩ := by
                by_cases h : u₁ ⟨a, by omega⟩ = u₁ ⟨c, by omega⟩
                · exact Or.inr (by rw [← haeq, h]; exact hceq)
                · exact Or.inl h
              rw [hσ₁_zero u₁ u₂ hne, mul_zero, zero_mul]
            · rw [hV_zero_a _ _ h2a, star_zero, mul_zero]
          · rw [hV_zero_a _ _ h1a, zero_mul, zero_mul]
        · rw [hV_zero_c _ _ h2c, star_zero, mul_zero]
      · rw [hV_zero_c _ _ h1c, zero_mul, zero_mul]
    rw [hL]
    dsimp only [ChannelOpCode.applyDM]
    simp only [Matrix.add_apply, conjTranspose_mul, projBitMat_conjTranspose]
    have hdiag (b : Bool) (M : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
        (projBitMat w c b * M * projBitMat w c b) x₁ x₂ =
          (if x₁ ⟨c, hc⟩ = b then 1 else 0) * M x₁ x₂ * (if x₂ ⟨c, hc⟩ = b then 1 else 0) := by
      simp only [projBitMat, mul_diagonal, diagonal_mul, hc, ↓reduceDIte]
    rw [hdiag false, show projBitMat w c true * (Circuit.matrix (Circuit.ofPhaseCodes w [g]) :
        Matrix _ _ ℂ) * traceAnc w m σ * ((Circuit.matrix (Circuit.ofPhaseCodes w [g]) :
        Matrix _ _ ℂ)ᴴ * projBitMat w c true) =
        projBitMat w c true * ((Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ) *
          traceAnc w m σ * (Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ)ᴴ) *
        projBitMat w c true by simp only [Matrix.mul_assoc], hdiag true]
    cases hx1 : x₁ ⟨c, hc⟩ <;> cases hx2 : x₂ ⟨c, hc⟩ <;>
      first | exact absurd (hx1.trans hx2.symm) hneq |
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero, add_zero]
  · have hsame : x₁ ⟨c, hc⟩ = x₂ ⟨c, hc⟩ := not_ne_iff.mp hneq
    have hL (b : Bool) (hx1 : x₁ ⟨c, hc⟩ = b) (hx2 : x₂ ⟨c, hc⟩ = b) :
        traceAnc w m (conjCircuit (w + m) Sgs σ₁) x₁ x₂ =
          traceAnc w m (conjCircuit (w + m) [if b then g else g'] σ₁) x₁ x₂ := by
      simp only [traceAnc, conjCircuit, Matrix.mul_apply, conjTranspose_apply]
      refine Finset.sum_congr rfl fun anc _ => Finset.sum_congr rfl fun u₂ _ => ?_
      cases b <;>
        (rw [hV_row, combine_lt x₂ anc hc, hx2]
         simp only [Bool.false_eq_true, ↓reduceIte]
         refine congrArg (· * _) (Finset.sum_congr rfl fun u₁ _ => ?_)
         rw [hV_row, combine_lt x₁ anc hc, hx1]; rfl)
    cases hx1 : x₁ ⟨c, hc⟩ with
    | false =>
      have hx2 : x₂ ⟨c, hc⟩ = false := hsame.symm.trans hx1
      rw [hL false hx1 hx2, ite_eq_right Bool.false_ne_true, traceAnc_conj_ancUnitary hg'_anc, htr1]
      dsimp only [ChannelOpCode.applyDM]
      simp only [Matrix.add_apply, conjTranspose_mul, projBitMat_conjTranspose, Matrix.mul_assoc]
      simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte, hx1, hx2,
        Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
    | true =>
      have hx2 : x₂ ⟨c, hc⟩ = true := hsame.symm.trans hx1
      rw [hL true hx1 hx2, ite_eq_left rfl, traceAnc_conj_sysUnitary hg, htr1]
      have hcomm (b : Bool) :
          projBitMat w c b * phaseMat w [g] = phaseMat w [g] * projBitMat w c b :=
        commute_projBitMat_ofPhaseCodes_singleton hc hnot b
      have hcomm_h (b : Bool) :
          (phaseMat w [g])ᴴ * projBitMat w c b = projBitMat w c b * (phaseMat w [g])ᴴ := by
        have h := congrArg Matrix.conjTranspose (hcomm b)
        simpa only [conjTranspose_mul, projBitMat_conjTranspose] using h
      have hterm (b : Bool) :
          phaseMat w [g] * (projBitMat w c b * traceAnc w m σ * projBitMat w c b) *
            (phaseMat w [g])ᴴ =
          projBitMat w c b * (phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ) *
            projBitMat w c b := by
        calc phaseMat w [g] * (projBitMat w c b * traceAnc w m σ * projBitMat w c b) *
              (phaseMat w [g])ᴴ
            = (phaseMat w [g] * projBitMat w c b) * traceAnc w m σ *
              (projBitMat w c b * (phaseMat w [g])ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (projBitMat w c b * phaseMat w [g]) * traceAnc w m σ *
              ((phaseMat w [g])ᴴ * projBitMat w c b) := by rw [← hcomm b, ← hcomm_h b]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hrew : phaseMat w [g] * (ChannelOpCode.measure c).applyDM w (traceAnc w m σ) *
            (phaseMat w [g])ᴴ =
          projBitMat w c false * (phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ) *
            projBitMat w c false +
          projBitMat w c true * (phaseMat w [g] * traceAnc w m σ * (phaseMat w [g])ᴴ) *
            projBitMat w c true := by
        simp only [ChannelOpCode.applyDM, projBitMat_conjTranspose, Matrix.mul_add, Matrix.add_mul]
        exact congrArg₂ (· + ·) (hterm false) (hterm true)
      rw [hrew]
      dsimp only [ChannelOpCode.applyDM, phaseMat]
      simp only [Matrix.add_apply, conjTranspose_mul, projBitMat_conjTranspose, Matrix.mul_assoc]
      simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte, hx1, hx2,
        Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add]

private theorem condGate_step {w m a c : ℕ} {g : PhaseGateCode}
    (hc : c < w) (hg : g.WellFormed w) (hnot : c ∉ g.qubits)
    (hwa : w ≤ a) (ha : a + deferOpAncillas (.condGate c g) ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    traceAnc w m (conjCircuit (w + m) (deferOpGates a (.condGate c g)) σ) =
      (ChannelOpCode.condGate c g).applyDM w (traceAnc w m σ) := by
  have hwfN : g.WellFormed (w + m) := phaseGateCode_wellFormed_mono hg (by omega)
  have hlt := phaseGateCode_wires_lt_of_wf hg
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  let cf : Fin (w + m) := ⟨c, by omega⟩
  have hπ_inv {ps : List (Fin (w + m) × Fin (w + m))} (hndp : (pairElems ps).Nodup) :
      ∀ i, permOfPairs ps (permOfPairs ps i) = i := fun i => by
    have h := congrArg (fun p : Equiv.Perm (Fin (w + m)) => p i) (permOfPairs_mul_self hndp)
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  have hfinish (g' : PhaseGateCode) (ps : List (Fin (w + m) × Fin (w + m))) (ha' : a + 1 ≤ w + m)
      (hnd : (cf :: pairElems ps).Nodup)
      (hg' : ∀ q ∈ g'.qubits, a + 1 ≤ q ∧ q < w + m)
      (hmap : ∀ y x, phaseMat (w + m) [g'] (y ∘ permOfPairs ps) (x ∘ permOfPairs ps) =
        phaseMat (w + m) [⟨isP, ⟨inv, t, cs⟩⟩] y x)
      (hrew : deferOpGates a (.condGate c ⟨isP, ⟨inv, t, cs⟩⟩) =
        [cnotCode a c] ++ ((cswapRawList cf ps).map (fun q => ⟨false, q⟩) ++ [g'] ++
          (cswapRawList cf ps.reverse).map (fun q => ⟨false, q⟩))) :
      traceAnc w m (conjCircuit (w + m) (deferOpGates a (.condGate c ⟨isP, ⟨inv, t, cs⟩⟩)) σ) =
        (ChannelOpCode.condGate c ⟨isP, ⟨inv, t, cs⟩⟩).applyDM w (traceAnc w m σ) := by
    rw [hrew]
    exact condGate_traceAnc_of_matrix hc hwa ha' hg hnot
      (fun q hq => hwa.trans ((Nat.le_succ a).trans (hg' q hq).1))
      (fun h => by have := (hg' a h).1; omega)
      (phaseMat_cswap_conj cf ps hnd hnot (fun h => by have := (hg' c h).1; omega) hmap) hσ
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  · have ha : a + 2 ≤ w + m := by simpa [deferOpAncillas] using ha
    have ht : t < w := hlt t List.mem_cons_self
    have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    let tf : Fin (w + m) := ⟨t, by omega⟩
    let a0f : Fin (w + m) := ⟨a + 1, by omega⟩
    let ps : List (Fin (w + m) × Fin (w + m)) := [(tf, a0f)]
    have hnd : (cf :: pairElems ps).Nodup := by
      simp [ps, pairElems, Fin.ext_iff, cf, tf, a0f, hct]; omega
    have hndp := (List.nodup_cons.mp hnd).2
    exact hfinish (replaceWires ⟨isP, ⟨inv, t, []⟩⟩ a0f.val tf.val cf.val) ps (by omega) hnd
      (fun q hq => by
        simp only [replaceWires, PhaseGateCode.qubits, GateCode.qubits, List.mem_singleton] at hq
        dsimp only [a0f] at hq; omega)
      (fun y x => phaseMat_singleton_comp_perm (permOfPairs ps) (hπ_inv hndp) (a0 := a0f) (a1 := tf)
        (a2 := cf) hwfN rfl
        (Fin.ne_of_val_ne (show a + 1 ≠ t by omega))
        (Fin.ne_of_val_ne (show a + 1 ≠ c by omega))
        (Fin.ne_of_val_ne (show t ≠ c by omega))
        (permOfPairs_apply_snd (p := (tf, a0f)) hndp List.mem_cons_self) y x)
      (by simp [deferOpGates, replaceWires, ps, cswapRawList, GateCode.fredkinCodes,
        cnotCode, cf, tf, a0f])
  · have ha : a + 3 ≤ w + m := by simpa [deferOpAncillas] using ha
    have ht : t < w := hlt t (by simp [PhaseGateCode.qubits, GateCode.qubits])
    have hc0 : c0 < w := hlt c0 (by simp [PhaseGateCode.qubits, GateCode.qubits])
    have htc0 : t ≠ c0 := by
      cases isP with
      | false =>
        cases inv with
        | false => exact fun h => (List.nodup_cons.mp hg.2.1).1 (by simp [h])
        | true => exact absurd hg.2 (List.cons_ne_nil _ _)
      | true => exact fun h => (List.nodup_cons.mp hg.2.1).1 (by simp [h])
    have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    have hcc0 : c ≠ c0 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    let tf : Fin (w + m) := ⟨t, by omega⟩
    let c0f : Fin (w + m) := ⟨c0, by omega⟩
    let a0f : Fin (w + m) := ⟨a + 1, by omega⟩
    let a1f : Fin (w + m) := ⟨a + 2, by omega⟩
    let ps : List (Fin (w + m) × Fin (w + m)) := [(tf, a0f), (c0f, a1f)]
    have hnd : (cf :: pairElems ps).Nodup := by
      simp only [ps, pairElems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, Fin.ext_iff, cf, tf, c0f,
        a0f, a1f]
      refine ⟨⟨hct, by omega, hcc0, by omega⟩, ⟨by omega, htc0, by omega⟩,
        ⟨by omega, by omega⟩, by omega⟩
    have hndp := (List.nodup_cons.mp hnd).2
    exact hfinish (replaceWires ⟨isP, ⟨inv, t, [c0]⟩⟩ a0f.val a1f.val cf.val) ps (by omega) hnd
      (fun q hq => by
        simp only [replaceWires, PhaseGateCode.qubits, GateCode.qubits, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        dsimp only [a0f, a1f] at hq
        rcases hq with rfl | rfl <;> omega)
      (fun y x => phaseMat_singleton_comp_perm (permOfPairs ps) (hπ_inv hndp)
        (a0 := a0f) (a1 := a1f) (a2 := cf) hwfN rfl
        (Fin.ne_of_val_ne (show a + 1 ≠ a + 2 by omega))
        (Fin.ne_of_val_ne (show a + 1 ≠ c by omega))
        (Fin.ne_of_val_ne (show a + 2 ≠ c by omega))
        ⟨permOfPairs_apply_snd (p := (tf, a0f)) hndp List.mem_cons_self,
         permOfPairs_apply_snd (p := (c0f, a1f)) hndp (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        y x)
      (by simp [deferOpGates, replaceWires, ps, cswapRawList, GateCode.fredkinCodes,
        cnotCode, cf, tf, c0f, a0f, a1f])
  · have ha : a + 4 ≤ w + m := by simpa [deferOpAncillas] using ha
    have ht : t < w := hlt t (by simp [PhaseGateCode.qubits, GateCode.qubits])
    have hc0 : c0 < w := hlt c0 (by simp [PhaseGateCode.qubits, GateCode.qubits])
    have hc1 : c1 < w := hlt c1 (by simp [PhaseGateCode.qubits, GateCode.qubits])
    have hndg : ([t, c0, c1] : List ℕ).Nodup := by
      cases isP with
      | false =>
        cases inv with
        | false => exact hg.2.1
        | true => exact absurd hg.2 (List.cons_ne_nil _ _)
      | true => have := hg.1; simp at this
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndg
    have hct : c ≠ t := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    have hcc0 : c ≠ c0 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    have hcc1 : c ≠ c1 := fun h => hnot (by simp [PhaseGateCode.qubits, GateCode.qubits, h])
    let tf : Fin (w + m) := ⟨t, by omega⟩
    let c0f : Fin (w + m) := ⟨c0, by omega⟩
    let c1f : Fin (w + m) := ⟨c1, by omega⟩
    let a0f : Fin (w + m) := ⟨a + 1, by omega⟩
    let a1f : Fin (w + m) := ⟨a + 2, by omega⟩
    let a2f : Fin (w + m) := ⟨a + 3, by omega⟩
    let ps : List (Fin (w + m) × Fin (w + m)) := [(tf, a0f), (c0f, a1f), (c1f, a2f)]
    have hnd : (cf :: pairElems ps).Nodup := by
      simp only [ps, pairElems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, Fin.ext_iff, cf, tf, c0f,
        c1f, a0f, a1f, a2f]
      refine ⟨⟨hct, by omega, hcc0, by omega, hcc1, by omega⟩,
        ⟨by omega, hndg.1.1, by omega, hndg.1.2, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, hndg.2.1, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have hndp := (List.nodup_cons.mp hnd).2
    exact hfinish (replaceWires ⟨isP, ⟨inv, t, [c0, c1]⟩⟩ a0f.val a1f.val a2f.val) ps (by omega) hnd
      (fun q hq => by
        simp only [replaceWires, PhaseGateCode.qubits, GateCode.qubits, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        dsimp only [a0f, a1f, a2f] at hq
        rcases hq with rfl | rfl | rfl <;> omega)
      (fun y x => phaseMat_singleton_comp_perm (permOfPairs ps) (hπ_inv hndp)
        (a0 := a0f) (a1 := a1f) (a2 := a2f) hwfN rfl
        (Fin.ne_of_val_ne (show a + 1 ≠ a + 2 by omega))
        (Fin.ne_of_val_ne (show a + 1 ≠ a + 3 by omega))
        (Fin.ne_of_val_ne (show a + 2 ≠ a + 3 by omega))
        ⟨permOfPairs_apply_snd (p := (tf, a0f)) hndp List.mem_cons_self,
         permOfPairs_apply_snd (p := (c0f, a1f)) hndp (List.mem_cons_of_mem _ List.mem_cons_self),
         permOfPairs_apply_snd (p := (c1f, a2f)) hndp
           (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩ y x)
      (by simp [deferOpGates, replaceWires, ps, cswapRawList, GateCode.fredkinCodes,
        cnotCode, cf, tf, c0f, c1f, a0f, a1f, a2f])
  · cases isP with
    | false =>
      cases inv with
      | true => exact absurd hg.2 (List.cons_ne_nil _ _)
      | false => have := hg.1; simp at this
    | true => have := hg.1; simp at this

/-! ### Main invariant induction and exact probability theorems -/

private theorem conjCircuit_deferOp {w m a : ℕ} {op : ChannelOpCode}
    (hwf : op.WellFormed w) (hwa : w ≤ a) (ha : a + deferOpAncillas op ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove (a + deferOpAncillas op) (conjCircuit (w + m) (deferOpGates a op) σ) ∧
      traceAnc w m (conjCircuit (w + m) (deferOpGates a op) σ) =
        op.applyDM w (traceAnc w m σ) := by
  refine ⟨zeroAbove_conjCircuit (Nat.le_add_right a _)
    (wellFormed_deferOp hwf hwa (le_refl _)) hσ, ?_⟩
  cases op with
  | unitary g => exact traceAnc_conj_sysUnitary hwf σ
  | measure t => exact measure_step hwf hwa ha hσ
  | reset t => exact reset_step hwf hwa ha hσ
  | condGate c g => exact condGate_step hwf.1 hwf.2.1 hwf.2.2 hwa ha hσ

private theorem conjCircuit_deferOpsAux {w m a : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hwa : w ≤ a) (ha : a + deferAncillas ops ≤ w + m)
    {σ : Matrix (Fin (w + m) → Bool) (Fin (w + m) → Bool) ℂ} (hσ : ZeroAbove a σ) :
    ZeroAbove (a + deferAncillas ops) (conjCircuit (w + m) (deferOps a ops) σ) ∧
      traceAnc w m (conjCircuit (w + m) (deferOps a ops) σ) =
        ChannelOpCode.runDM w ops (traceAnc w m σ) := by
  induction ops generalizing a σ with
  | nil =>
    refine ⟨by simpa [deferAncillas_nil, deferOps_nil, conjCircuit, phaseMat, Circuit.ofPhaseCodes]
      using hσ, ?_⟩
    simp [deferOps_nil, conjCircuit, phaseMat, Circuit.ofPhaseCodes]
  | cons op ops ih =>
    simp only [deferAncillas_cons] at ha ⊢
    have hstep := conjCircuit_deferOp (hwf op List.mem_cons_self) hwa (by omega) hσ
    have hrest := ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)) (by omega) (by omega) hstep.1
    rw [← Nat.add_assoc]
    simp only [deferOps_cons, conjCircuit_append, ChannelOpCode.runDM_cons]
    exact ⟨hrest.1, by rw [hrest.2, hstep.2]⟩

private theorem zeroAbove_initial (w m : ℕ) {x : List Bool} (hx : x.length ≤ w) :
    ZeroAbove w (pureState (ket (inputState (w + m) x))) := by
  intro z₁ z₂ ⟨j, hj, hbit⟩
  simp only [pureState_apply, ket_apply]
  have h0 (z : Fin (w + m) → Bool) (hz : z j = true) : z ≠ inputState (w + m) x := fun h => by
    have := congrFun h j
    simp only [inputState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : x.length ≤ j.val), Option.getD_none] at this
    rw [hz] at this
    cases this
  rcases hbit with h1 | h2
  · simp [h0 z₁ h1]
  · simp [h0 z₂ h2]

private theorem traceAnc_initial (w m : ℕ) {x : List Bool} (hx : x.length ≤ w) :
    traceAnc w m (pureState (ket (inputState (w + m) x))) =
      pureState (ket (inputState w x)) := by
  ext x₁ x₂
  simp only [traceAnc, pureState_apply, ket_apply]
  have hinput : inputState (w + m) x = combine (inputState w x) (fun _ => false) := by
    funext i
    by_cases h : i.val < w
    · simp [combine, h, inputState]
    · simp only [combine, h, ↓reduceDIte, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : x.length ≤ i.val), Option.getD_none]
  rw [hinput]
  simp only [combine_eq_iff]
  rw [Finset.sum_eq_single (fun _ : Fin m => false)]
  · simp
  · intro anc _ hanc; simp [hanc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact deferred measurement principle on arbitrary computational-basis inputs**: for any input
word `x` fitting into `w` qubits, deferring all mid-circuit measurements, resets, and classically
controlled gates in a well-formed `ChannelOpCode` circuit preserves all measurement probabilities
on the original `w` qubits identically. -/
theorem onesProb_deferOps_input {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) {S : List ℕ} (hS : ∀ j ∈ S, j < w)
    {x : List Bool} (hx : x.length ≤ w) :
    PhaseGateCode.onesProb (w + deferAncillas ops) (deferOps w ops) S x =
      ChannelOpCode.onesProbOn w ops S x := by
  set m := deferAncillas ops
  set gs := deferOps w ops
  set σ := conjCircuit (w + m) gs (pureState (ket (inputState (w + m) x)))
  have hinv : traceAnc w m σ = ChannelOpCode.evalDMOn w ops x := by
    have h := (conjCircuit_deferOpsAux (w := w) (m := m) (a := w) hwf (le_refl w) (le_refl _)
      (zeroAbove_initial w m hx)).2
    rwa [traceAnc_initial w m hx] at h
  have heval : ChannelOpCode.evalDMOn (w + m) (gs.map ChannelOpCode.unitary) x = σ :=
    runDM_map_unitary_eq_conjCircuit (w + m) gs _
  rw [← ChannelOpCode.onesProbOn_map_unitary, ChannelOpCode.onesProbOn, ChannelOpCode.onesProbOn,
    heval, ← hinv]
  have hones_iff (u : Fin w → Bool) (anc : Fin m → Bool) :
      combine u anc ∈ onesAt (w + m) S ↔ u ∈ onesAt w S := by
    simp only [onesAt, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun j hj => ?_
    have hjw : j < w := hS j hj
    exact ⟨fun ⟨_, h⟩ => ⟨hjw, by simpa only [combine_lt u anc hjw] using h⟩,
      fun ⟨_, h⟩ => ⟨by omega, by simpa only [combine_lt u anc hjw] using h⟩⟩
  have hfiltN : onesAt (w + m) S = Finset.univ.filter (fun y => y ∈ onesAt (w + m) S) := by
    ext y; simp
  have hfiltW : Finset.univ.filter (fun u : Fin w → Bool => u ∈ onesAt w S) = onesAt w S := by
    ext u; simp
  congr 1
  rw [hfiltN, Finset.sum_filter, sum_combine]
  simp_rw [hones_iff]
  rw [← hfiltW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ onesAt w S
  · simp [hu, traceAnc, σ]
  · simp [hu]

/-- **Exact deferred measurement principle**: deferring all mid-circuit measurements, resets, and
classically controlled gates in a well-formed `ChannelOpCode` circuit preserves all measurement
probabilities on the original `w` qubits identically. -/
theorem onesProb_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) {S : List ℕ} (hS : ∀ j ∈ S, j < w) :
    PhaseGateCode.onesProb (w + deferAncillas ops) (deferOps w ops) S [] =
      ChannelOpCode.onesProb w ops S :=
  onesProb_deferOps_input hwf hS (Nat.zero_le w)

/-- **Exact deferred measurement for acceptance probability on arbitrary inputs**: deferring all
mid-circuit operations preserves the acceptance probability on qubit `0` identically. -/
theorem acceptProb_deferOps_input {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hw : 0 < w) {x : List Bool} (hx : x.length ≤ w) :
    PhaseGateCode.acceptProb (w + deferAncillas ops) (deferOps w ops) x =
      ChannelOpCode.acceptProbOn w ops x := by
  rw [PhaseGateCode.acceptProb_eq_onesProb]
  exact onesProb_deferOps_input hwf (by simpa using hw) hx

/-- **Exact deferred measurement for acceptance probability**: deferring all mid-circuit operations
preserves the acceptance probability on qubit `0` identically. -/
theorem acceptProb_deferOps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hw : 0 < w) :
    PhaseGateCode.acceptProb (w + deferAncillas ops) (deferOps w ops) [] =
      ChannelOpCode.acceptProb w ops :=
  acceptProb_deferOps_input hwf hw (Nat.zero_le w)

end Cslib.Quantum.DeferredMeasurement
