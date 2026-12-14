/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPorts
public import CslibFrontier.Computability.PCP.WrappedDeBruijnTableRoute

/-!
# Placing copy-chain wires on a wrapped de Bruijn graph

The completed copy-chain port table determines the routing switches, and its
source column selects exactly the routes needed by occupied input pins. These
wires run from layer zero to layer `m - 1`, leaving the last layer for gates.

## Main result

* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainWires`: arbitrary colors on
  occupied input pins extend along compiled wires to their supplying ports.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits.Boolean

/-- Compile the routing segment of the copy-chain circuit. At each occupied pin,
the color at its input port on layer zero equals the color at its supplier's
output port on layer `m - 1`. The selected wire constraints permit any assignment
of colors to the occupied pins. The gate constraints belong to the last layer. -/
theorem exists_color_wrappedDeBruijnCopyChainWires {A : Type*} [Inhabited A] {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hclock : (wrappedDeBruijnCopyChainWidth inputs gates.length + 2) ^ 2 + 1 ≤ m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let index := BitString.zmodEquivFin width
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs
      (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
    let sources := wrappedDeBruijnCopyChainSources width inputs rows
    let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
    let switches := wrappedDeBruijnRoutingTables (width + 2) (m - 1) table
    let wire := wrappedDeBruijnSelectedWire switches sources (0 : Fin (m + 1)) (m - 1)
    ∀ val : ({g // (gate g).isSome} × ZMod 2) → A,
      ∃ color : WrappedDeBruijnVertex (width + 1) m → A,
        (∀ v, (wrappedDeBruijnWireInstance A (width + 1) m wire).Valid color v) ∧
        ∀ p : {g // (gate g).isSome} × ZMod 2,
          color ⟨wrappedDeBruijnGateInputWord width (p.1.val, p.2), 0⟩ = val p ∧
            color ⟨wrappedDeBruijnGateOutputWord width (supply p), Fin.ofNat _ (m - 1)⟩ =
              val p := by
  intro width index rows gate supply sources table switches wire val
  let Port := {g // (gate g).isSome} × ZMod 2
  let src : Port ↪ (Fin (width + 2) → ZMod 2) :=
    ((Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)).trans
      (wrappedDeBruijnGateInputWord width)
  have hroom := (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
  have hmin : (width + 2) ^ 2 ≤ m - 1 := by
    change (width + 2) ^ 2 + 1 ≤ m at hclock
    omega
  obtain ⟨π, hlen, hlookup, hports⟩ :=
    wrappedDeBruijnCopyChainTable_spec inputs gates hargs hroom
  have hsrc (p : Port) : src p ∈ sources :=
    (mem_wrappedDeBruijnCopyChainSources inputs gates hargs hroom (src p)).mpr
      ⟨p.1.val, p.1.property, p.2, rfl⟩
  let values := Function.extend src val (fun _ => default)
  have hvalues (p : Port) : values (src p) = val p := src.injective.extend_apply _ _ p
  obtain ⟨color, hstart, hvalid, hfinish⟩ :=
    exists_color_wrappedDeBruijnSelectedWire table π sources (0 : Fin (m + 1)) (m - 1)
      hmin (Nat.sub_le _ _) hlen hlookup (fun w => values w.val)
  refine ⟨color, hvalid, fun p => ⟨(hstart ⟨src p, hsrc p⟩).trans (hvalues p), ?_⟩⟩
  have h := (hfinish ⟨src p, hsrc p⟩).trans (hvalues p)
  change color ⟨π (src p), (0 : Fin (m + 1)) + Fin.ofNat _ (m - 1)⟩ = val p at h
  rw [show π (src p) = wrappedDeBruijnGateOutputWord width (supply p) from
    hports p.1.val p.1.property p.2, zero_add] at h
  exact h

end Cslib.PCP
