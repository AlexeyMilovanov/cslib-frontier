/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode

/-!
# Relabelling phase-gate-code wires

`PhaseGateCode.relabel` applies a total map of natural-numbered wire labels to the target and
controls of a phase gate code. When that map agrees on the source register with an embedding into
a larger register, decoding the relabelled codes gives exactly the original circuit mapped along
the embedding (`Circuit.ofPhaseCodes_map_relabel`), delegating ordinary gate codes to
`GateCode.toPlacedGate?_relabel`. This permits non-contiguous register layouts.

## Main definitions

* `Cslib.Quantum.PhaseGateCode.relabel`: relabel every wire named by a phase gate code.

## Main results

* `Cslib.Quantum.PhaseGateCode.toPlacedGate?_relabel`: decoding one well-formed relabelled code
  maps its placed gate along the embedding.
* `Cslib.Quantum.Circuit.ofPhaseCodes_map_relabel`: decoding a well-formed relabelled code list
  maps the decoded circuit along the embedding.
-/

public section

namespace Cslib.Quantum

variable {m N : ℕ}

namespace PhaseGateCode

/-- Relabel every target and control wire of a phase gate code by the total map `ρ`. -/
@[expose] def relabel (ρ : ℕ → ℕ) (c : PhaseGateCode) : PhaseGateCode :=
  ⟨c.isPhase, c.gate.relabel ρ⟩

@[simp] theorem relabel_id (c : PhaseGateCode) : c.relabel id = c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp [relabel, GateCode.relabel]

/-- Relabelling preserves the decoded gate when the new labels agree with an embedding of
just its occupied wires. Other labels may coincide or lie outside the destination register. -/
theorem toPlacedGate?_relabel_of_eq_some {c : PhaseGateCode} {g : PlacedGate m}
    (hg : toPlacedGate? m c = some g) (ρ : ℕ → ℕ) (w : Fin g.arity ↪ Fin N)
    (hw : ∀ i, ρ (g.wires i) = (w i : ℕ)) :
    toPlacedGate? N (c.relabel ρ) = some ⟨g.arity, g.gate, w⟩ := by
  obtain ⟨b, h, t, cs⟩ := c
  cases b with
  | false => exact GateCode.toPlacedGate?_relabel_of_eq_some hg ρ w hw
  | true =>
    match cs, hg with
    | [], hg =>
      simp only [toPlacedGate?] at hg
      split_ifs at hg
      obtain rfl := Option.some.inj hg
      change Fin 1 ↪ Fin N at w
      have h0 : ρ t = (w ⟨0, by decide⟩ : ℕ) := hw (0 : Fin 1)
      have fit : ρ t < N := by
        rw [h0]
        exact (w _).isLt
      simp only [relabel, GateCode.relabel, toPlacedGate?, List.map_nil,
        dite_eq_left fit, Option.some.injEq]
      simp only [PlacedGate.ctrlPhase, PlacedGate.mk.injEq, heq_eq_eq, true_and]
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact Fin.ext h0
    | [c], hg =>
      simp only [toPlacedGate?] at hg
      split_ifs at hg
      obtain rfl := Option.some.inj hg
      change Fin 2 ↪ Fin N at w
      have h0 : ρ c = (w ⟨0, by decide⟩ : ℕ) := hw (0 : Fin 2)
      have h1 : ρ t = (w ⟨1, by decide⟩ : ℕ) := hw (1 : Fin 2)
      have fit : ρ c < N ∧ ρ t < N ∧ ρ c ≠ ρ t := by
        rw [h0, h1]
        simp [Fin.val_inj, w.injective.eq_iff]
      simp only [relabel, GateCode.relabel, toPlacedGate?, List.map_cons, List.map_nil,
        dite_eq_left fit, Option.some.injEq]
      simp only [PlacedGate.ctrlPhase, PlacedGate.mk.injEq, heq_eq_eq, true_and]
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact Fin.ext h0
      · exact Fin.ext h1
    | _ :: _ :: _, hg => simp [toPlacedGate?] at hg

/-- Decoding a well-formed relabelled phase gate code maps the original placed gate along the
embedding with which the total relabelling agrees on the source register. -/
theorem toPlacedGate?_relabel (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {c : PhaseGateCode} (hc : c.WellFormed m) :
    toPlacedGate? N (c.relabel ρ) = (toPlacedGate? m c).map (PlacedGate.mapWires e) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr hc)
  rw [hp, Option.map_some]
  exact toPlacedGate?_relabel_of_eq_some hp ρ (p.wires.trans e) fun i => hρ (p.wires i)

end PhaseGateCode

/-- Decoding well-formed phase gate codes after relabelling their wire numbers maps the decoded
circuit along the embedding with which the total relabelling agrees on the source register. -/
theorem Circuit.ofPhaseCodes_map_relabel (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {codes : List PhaseGateCode}
    (hcodes : ∀ c ∈ codes, c.WellFormed m) :
    Circuit.ofPhaseCodes N (codes.map (PhaseGateCode.relabel ρ)) =
      (Circuit.ofPhaseCodes m codes).mapWires e := by
  simp only [Circuit.ofPhaseCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr rfl fun c hc =>
    PhaseGateCode.toPlacedGate?_relabel e ρ hρ (hcodes c hc)

end Cslib.Quantum
