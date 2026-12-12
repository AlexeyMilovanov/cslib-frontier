/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit
public import CslibFrontier.Languages.Electrical.DeviceModels

/-!
# Circuits with nonlinear devices: branch laws and DC operating points

A netlist's linear elements (`Cslib.Electrical.Netlist`) together with **nonlinear branches**
(`Cslib.Electrical.NonlinearBranch`): a branch from `pos` to `neg` whose current is a function
`i = g(v₁, …, v_k)` of `k` branch voltages `vⱼ = φ_{pⱼ} - φ_{qⱼ}` of the circuit. A semiconductor
device contributes one or more such branches (`Cslib.Electrical.Device.branches`):

* a **diode** (`Device.diode`), one branch from anode to cathode with ngspice's diode law
  `Cslib.Electrical.Device.diodeCurrent` of its own voltage;
* a **level-1 MOSFET** (`Device.mos1`), three branches, as in ngspice's `MOS1load`: the channel
  from drain to source, controlled by `v_GS` and `v_DS`
  (`Cslib.Electrical.Device.mos1Channel`), and the bulk–drain and bulk–source junctions
  (`Cslib.Electrical.Device.mos1Junction`); the gate draws no current.

Every law is at ngspice's nominal temperature with its default `GMIN` (see
`CslibFrontier.Languages.Electrical.DeviceModels`). The device menu is meant to grow: a bipolar
transistor or a behavioural current source is one more constructor whose branches are
voltage-controlled in the same way.

**DC operating points** (`Cslib.Electrical.NonlinearNetlist.IsOperatingPoint`). For a constant
input `u`, node potentials `φ` and linear branch currents `i` form an operating point if KCL
holds at every non-ground node, counting the currents of the nonlinear branches, and every
linear branch obeys its DC law: a capacitor carries no current, an inductor has no voltage, and
the other elements obey their laws (`Cslib.Electrical.Element.DCLaw`). These are the equations
that ngspice's operating-point analysis solves. Without nonlinear branches an operating point
is a constant trajectory of the linear Kirchhoff semantics
(`Cslib.Electrical.NonlinearNetlist.IsOperatingPoint.isTrajectoryOn`).

The descriptor-system solution concept for the dynamics of such circuits, and its existence and
uniqueness theory, are not part of this module.
-/

public section

open Cslib.Electrical.Device

namespace Cslib.Electrical

/-- **A nonlinear branch**: the current from `pos` through the branch to `neg` is
`law (fun j => φ_{(ctrl j).1} - φ_{(ctrl j).2})`, a function of `arity` branch voltages. -/
structure NonlinearBranch where
  /-- The positive terminal. -/
  pos : ℕ
  /-- The negative terminal. -/
  neg : ℕ
  /-- The number of controlling voltages. -/
  arity : ℕ
  /-- The node pairs `(p, q)` of the controlling voltages `φ_p - φ_q`. -/
  ctrl : Fin arity → ℕ × ℕ
  /-- The current as a function of the controlling voltages. -/
  law : (Fin arity → ℝ) → ℝ

namespace NonlinearBranch

/-- The controlling voltages of a nonlinear branch at the potentials `φ`. -/
@[expose] noncomputable def voltages {n : ℕ} (b : NonlinearBranch) (φ : Fin n → ℝ) :
    Fin b.arity → ℝ :=
  fun j => potential φ (b.ctrl j).1 - potential φ (b.ctrl j).2

/-- The current of a nonlinear branch at the potentials `φ`. -/
@[expose] noncomputable def current {n : ℕ} (b : NonlinearBranch) (φ : Fin n → ℝ) : ℝ :=
  b.law (b.voltages φ)

/-- `1` if the branch leaves node `k`, `-1` if it enters it, `0` otherwise. -/
@[expose] def incidence (b : NonlinearBranch) (k : ℕ) : ℚ :=
  (if b.pos = k then 1 else 0) - (if b.neg = k then 1 else 0)

end NonlinearBranch

/-! ### Devices -/

/-- The polarity of a MOSFET: `nmos` (`type = 1`) or `pmos` (`type = -1`). -/
inductive Polarity where
  /-- An n-channel device. -/
  | nmos
  /-- A p-channel device. -/
  | pmos
  deriving @[expose] DecidableEq, Inhabited

/-- ngspice's `type`: `1` for NMOS, `-1` for PMOS. -/
@[expose] def Polarity.sign : Polarity → ℚ
  | .nmos => 1
  | .pmos => -1

/-- A semiconductor device with its parameters resolved (model card, instance parameters and
defaults), and the node numbers of its terminals. -/
inductive Device where
  /-- A diode from `anode` to `cathode`, with saturation current `is` (already scaled by the
  area and multiplier, `IS · AREA · M`) and emission coefficient `n`. -/
  | diode (anode cathode : ℕ) (is n : ℚ)
  /-- A level-1 MOSFET with drain, gate, source and bulk nodes, polarity, `β = KP · M · W / L`,
  `LAMBDA`, `VTO` and the bulk-junction saturation current `IS · M`. -/
  | mos1 (d g s b : ℕ) (pol : Polarity) (beta lambda vto is : ℚ)
  deriving @[expose] DecidableEq, Inhabited

/-- **The nonlinear branches of a device**, with ngspice's laws at the nominal temperature and
the default `GMIN`. For a p-channel MOSFET every law is evaluated at the negated voltages and its
current negated, as ngspice does with `type = -1`; the threshold is `type · VTO`. -/
@[expose] noncomputable def Device.branches : Device → List NonlinearBranch
  | .diode a c is n =>
    [⟨a, c, 1, fun _ => (a, c), fun v => diodeCurrent is (n * vtNominal) gminDefault (v 0)⟩]
  | .mos1 d g s b pol beta lambda vto is =>
    let σ : ℝ := pol.sign
    [⟨d, s, 2, ![(g, s), (d, s)],
        fun v => σ * mos1Channel beta lambda (σ * vto) (σ * v 0) (σ * v 1)⟩,
      ⟨b, d, 1, fun _ => (b, d), fun v => σ * mos1Junction is vtNominal gminDefault (σ * v 0)⟩,
      ⟨b, s, 1, fun _ => (b, s), fun v => σ * mos1Junction is vtNominal gminDefault (σ * v 0)⟩]

/-! ### Circuits and operating points -/

/-- **A circuit with nonlinear devices**: a netlist of linear elements over all the circuit's
nodes, and the nonlinear branches of its devices. -/
structure NonlinearNetlist where
  /-- The linear elements, the nodes and the input ports. -/
  linear : Netlist
  /-- The nonlinear branches. -/
  nonlinear : List NonlinearBranch

/-- The DC law of a linear element, for its branch voltage `v`, its current `i`, the node
potentials `φ` and the input `w`: a capacitor is open (`i = 0`), an inductor is a short
(`v = 0`), and every other element obeys its law. -/
@[expose] def Element.DCLaw {n m : ℕ} (v i : ℝ) (φ : Fin n → ℝ) (w : Fin m → ℝ) : Element → Prop
  | .resistor R => v = R * i
  | .capacitor _ => i = 0
  | .inductor _ => v = 0
  | .voltageSource E input => v = E + inputValue w input
  | .currentSource J input => i = J + inputValue w input
  | .vccs g cp cn => i = g * (potential φ cp - potential φ cn)
  | .vcvs μ cp cn => v = μ * (potential φ cp - potential φ cn)

namespace NonlinearNetlist

variable (N : NonlinearNetlist)

/-- **A DC operating point** for the constant input `u`: potentials `φ` and linear branch
currents `i` with KCL at every non-ground node, counting the nonlinear branch currents, and the
DC law of every linear branch. -/
structure IsOperatingPoint (u : Fin N.linear.inputs → ℝ) (φ : Fin N.linear.nodes → ℝ)
    (i : Fin N.linear.branches.length → ℝ) : Prop where
  /-- Kirchhoff's current law at node `k + 1`. -/
  kcl : ∀ k : Fin N.linear.nodes,
    ∑ b, ((N.linear.branches.get b).incidence (k + 1) : ℝ) * i b +
      (N.nonlinear.map fun d => (d.incidence (k + 1) : ℝ) * d.current φ).sum = 0
  /-- The DC law of each linear branch. -/
  law : ∀ b, (N.linear.branches.get b).elem.DCLaw
    (potential φ (N.linear.branches.get b).pos - potential φ (N.linear.branches.get b).neg)
    (i b) φ u

/-- **Agreement with the linear semantics**: without nonlinear branches, an operating point is
a constant trajectory of `Netlist.IsTrajectoryOn` on every time set. -/
theorem IsOperatingPoint.isTrajectoryOn {N : NonlinearNetlist} {u φ i}
    (h : N.IsOperatingPoint u φ i) (hN : N.nonlinear = []) (s : Set ℝ) :
    N.linear.IsTrajectoryOn (fun _ => u) (fun _ => φ) (fun _ => i) s where
  kcl t _ k := by simpa [hN] using h.kcl k
  law t _ b := by
    have hb := h.law b
    revert hb
    cases (N.linear.branches.get b).elem with
    | capacitor C =>
      intro hb
      simp only [Element.DCLaw] at hb
      simp only [Element.Law, hb, zero_div]
      exact hasDerivWithinAt_const _ _ _
    | inductor L =>
      intro hb
      simp only [Element.DCLaw] at hb
      simp only [Element.Law, hb, zero_div]
      exact hasDerivWithinAt_const _ _ _
    | _ => exact id

end NonlinearNetlist

end Cslib.Electrical
