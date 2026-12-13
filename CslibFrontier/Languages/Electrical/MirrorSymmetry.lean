/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.MirrorSymmetry.Basic
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Mirror symmetries of a netlist and the differential half circuit

A fully differential circuit is built as two mirror-image halves. This file checks such a
symmetry exactly, splits every trajectory into its even (common-mode) and odd (differential)
parts, and maps the odd part to a trajectory of a smaller circuit that keeps one node of each
pair the symmetry exchanges, the *differential half circuit*, so that a certificate for the half
circuit is a statement about the full one.

## Mirror symmetries

A candidate symmetry (`Cslib.Electrical.Mirror`) lists a node map `σ` (`Mirror.node`, with the
ground `0` first), a branch map `π` (`Mirror.branch`), for each branch whether it is mapped with
its terminals exchanged (`Mirror.flip`), and an input map `τ` (`Mirror.input`). `Mirror.check`
accepts it for a netlist when `σ`, `π` and `τ` are involutions of the nodes `0, …, nodes`, of the
branches and of the input ports, `σ` fixes the ground, and every branch `b` is mapped to an
identical element: branch `π b` is `b` with its terminals and control nodes renamed by `σ` and
its input port by `τ`, or, for a flipped branch, which must be a resistor, capacitor or inductor,
with its terminals renamed by `σ` and exchanged (`Mirror.image`). A flipped branch with `π b = b`
crosses the symmetry axis, such as a capacitor between the two outputs of a differential stage.
`Mirror.ofNodes` computes `π` and the flips from `σ` and `τ` by search; its result is only a
candidate, and the check decides it.

Under an accepted symmetry the circuit maps trajectories to trajectories
(`Cslib.Electrical.Netlist.IsTrajectoryOn.mirror`): if `(φ, i)` is a trajectory with input `u`,
so is `(φ ∘ σ, ε · i ∘ π)` with input `u ∘ τ`, where `ε b = -1` for a flipped branch
(`Mirror.mapPotential`, `Mirror.mapCurrent`, `Mirror.mapInput`; each is an involution).

## Mode decomposition

`Cslib.Electrical.Netlist.IsTrajectoryOn.modes` states the decomposition on the modified nodal
equations `E ż = F z + G u + b` (`Cslib.Electrical.Netlist.mna`) of a well-formed netlist: for
every trajectory `z = (φ, i)` with input `u`, the even part `(z + P z) / 2` solves the equations
with the symmetric part of the input, `(u + u ∘ τ) / 2`, and the odd part `(z - P z) / 2` solves
the deviation equations `E ż = F z + G u` (the constant sources removed, which are symmetric)
with the antisymmetric part `(u - u ∘ τ) / 2`; here `P` is the mirror action. The statement
holds on every time set (it uses only the forward direction
`Cslib.Electrical.Netlist.IsTrajectoryOn.isSolutionOn` of the bridge to the modified nodal
equations). So the equations the odd part solves are driven only by the antisymmetric input,
and those of the even part only by the symmetric input and the constant sources. This does not
say that the odd part is *determined* by the antisymmetric input and its initial value: that
needs the equations to have unique solutions, which this file does not prove. A branchless
netlist with two exchanged nodes admits distinct odd trajectories with the same zero input and
the same initial potentials (the test file checks this). Since `P` is an involution, the even part
is fixed by it and the odd part is negated: an antisymmetric output such as `φ k - φ (σ k)`
vanishes on the even part, and a symmetric one on the odd part.

## The differential half circuit

Nodes split into the *axis* (`σ k = k`, with the ground), side `A` (`k < σ k`) and side `B`
(`σ k < k`). In the odd part every axis node has potential `0` and every node of `B` the
negated potential of its mirror image in `A`. The differential half circuit
(`Mirror.diffHalf`) keeps the nodes of `A`, in increasing order (`Mirror.sideNodes`, renumbered
by `Mirror.halfNode`), and grounds the axis; its input ports are those of the full circuit. It
has one branch for each branch kept by `Mirror.keepsBranch`, in order (`Mirror.sideBranches`):

* of a pair `b ≠ π b` with no terminal in `B`, the branch with a terminal in `A` (or the smaller
  index if both lie on the axis): the same element, with its terminals renamed, its constant
  source value set to `0`, and its control nodes renamed; a controlled source whose control
  nodes are a mirror pair `cp ≠ cn = σ cp` has its gain doubled, since its control voltage is
  twice the potential of the one in `A` (`Mirror.halfElement`);
* each flipped branch with `π b = b` between a node of `A` and its mirror image: the element
  from the node in `A` to the ground with half the voltage, so `R / 2`, `2 C` or `L / 2`
  (`Cslib.Electrical.Element.halve`).

Every other branch carries no odd current or touches no node of `A`, and is dropped.
`Mirror.halfCheck` accepts the symmetry when no branch of a pair has terminals in both `A` and
`B` (a cross-coupled element), and the control nodes of every kept controlled source are outside
`B` or form a mirror pair.

`Cslib.Electrical.Netlist.IsTrajectoryOn.diffHalf` is the reduction: for every trajectory
`(φ, i)` of the full circuit with input `u`, the half circuit has the trajectory with input
`(u - u ∘ τ) / 2` whose potentials are `(φ k - φ (σ k)) / 2` at the nodes `k` of `A`
(`Mirror.halfPotential`) and whose currents are the odd parts of the kept branch currents, with
the sign of a flipped branch whose node in `A` is its negative terminal reversed
(`Mirror.halfCurrent`). In particular a certificate for the half circuit applies to the differential
output `φ k - φ (σ k) = 2 ψ (halfNode k)` of a trajectory of the full circuit under the
certificate's own conditions on the half trajectory: the stability statement when the antisymmetric
input is zero, and the response kernel (hence the gain bands of the realization) for a trajectory
whose projection starts at the certificate's operating point. With the zero operating point, a full
trajectory that starts mirror-symmetric (for instance at rest) qualifies
(`Cslib.Electrical.Netlist.halfPotential_eq_zero`, `Cslib.Electrical.Netlist.halfCurrent_eq_zero`).

## Main definitions

* `Cslib.Electrical.Mirror`, `Cslib.Electrical.Mirror.check`, `Cslib.Electrical.Mirror.ofNodes`.
* `Cslib.Electrical.Mirror.mapPotential`, `mapCurrent`, `mapInput`: the action on trajectories.
* `Cslib.Electrical.Mirror.diffHalf`, `Cslib.Electrical.Mirror.halfCheck`: the differential half
  circuit and the conditions under which it is exact.

## Main results

* `Cslib.Electrical.Netlist.IsTrajectoryOn.mirror`: a symmetry maps trajectories to
  trajectories.
* `Cslib.Electrical.Netlist.IsTrajectoryOn.modes`: the even and odd parts of a trajectory solve
  the modified nodal equations with the symmetric and the antisymmetric input. No uniqueness of
  solutions is claimed.
* `Cslib.Electrical.Netlist.IsTrajectoryOn.diffHalf`: the odd part of every trajectory is a
  trajectory of the differential half circuit.
-/

public section

open Finset

namespace Cslib.Electrical

/-- The element seen from the midpoint of a branch that the symmetry axis cuts in half: a
resistor `R / 2`, a capacitor `2 C` or an inductor `L / 2` carries the same current at half the
voltage. Other elements are unchanged (they are never cut). -/
@[expose] def Element.halve : Element → Element
  | .resistor R => .resistor (R / 2)
  | .capacitor C => .capacitor (2 * C)
  | .inductor L => .inductor (L / 2)
  | e => e

namespace Mirror

variable (S : Mirror)

/-! ### The differential half circuit -/

/-- The nodes of side `A`, those with `k < σ k`, in increasing order: the nodes of the
differential half circuit. -/
@[expose] def sideNodes (c : Netlist) : List ℕ :=
  (List.range (c.nodes + 1)).filter fun k => k < S.node k

/-- The node of the differential half circuit for node `k` of the full circuit: its position in
`sideNodes` plus one for a node of side `A`, and the ground otherwise. -/
@[expose] def halfNode (c : Netlist) (k : ℕ) : ℕ :=
  if k < S.node k then (S.sideNodes c).idxOf k + 1 else 0

/-- Whether branch `b` has a branch in the differential half circuit: a flipped branch with
`π b = b` that is not a self-loop, or a branch `b ≠ π b` with no terminal in side `B` that has a
terminal in side `A` or, if both lie on the axis, the smaller index of the pair. -/
@[expose] def keepsBranch (c : Netlist) (b : ℕ) : Bool :=
  if S.branch b = b then S.flip b && (c.branch b).pos != (c.branch b).neg
  else decide ((c.branch b).pos ≤ S.node (c.branch b).pos) &&
    decide ((c.branch b).neg ≤ S.node (c.branch b).neg) &&
    (decide (b < S.branch b) || decide ((c.branch b).pos < S.node (c.branch b).pos) ||
      decide ((c.branch b).neg < S.node (c.branch b).neg))

/-- The branches kept in the differential half circuit, in increasing order. -/
@[expose] def sideBranches (c : Netlist) : List ℕ :=
  (List.range c.branches.length).filter (S.keepsBranch c)

/-- The gain of a controlled source in the differential half circuit: doubled if its control
nodes are a mirror pair `cp ≠ cn = σ cp`. -/
@[expose] def halfGain (g : ℚ) (cp cn : ℕ) : ℚ := if cp ≠ cn ∧ S.node cp = cn then 2 * g else g

/-- The element of a kept branch `b ≠ π b` in the differential half circuit: constant source
values `0`, control nodes renamed by `halfNode` and the gain of a controlled source by
`halfGain`. -/
@[expose] def halfElement (c : Netlist) : Element → Element
  | .resistor R => .resistor R
  | .capacitor C => .capacitor C
  | .inductor L => .inductor L
  | .voltageSource _ o => .voltageSource 0 o
  | .currentSource _ o => .currentSource 0 o
  | .vccs g cp cn => .vccs (S.halfGain g cp cn) (S.halfNode c cp) (S.halfNode c cn)
  | .vcvs μ cp cn => .vcvs (S.halfGain μ cp cn) (S.halfNode c cp) (S.halfNode c cn)

/-- The branch of the differential half circuit for a kept branch `b`: for `π b = b`, the halved
element from its terminal in side `A` to the ground; otherwise the half element between the
renamed terminals. -/
@[expose] def halfBranch (c : Netlist) (b : ℕ) : Branch :=
  if S.branch b = b then
    ⟨S.halfNode c (if (c.branch b).pos < S.node (c.branch b).pos then (c.branch b).pos
      else (c.branch b).neg), 0, (c.branch b).elem.halve⟩
  else ⟨S.halfNode c (c.branch b).pos, S.halfNode c (c.branch b).neg,
    S.halfElement c (c.branch b).elem⟩

/-- **The differential half circuit**: the nodes of side `A`, the input ports of `c`, and the half
branches of the kept branches. -/
@[expose] def diffHalf (c : Netlist) : Netlist where
  nodes := (S.sideNodes c).length
  inputs := c.inputs
  branches := (S.sideBranches c).map (S.halfBranch c)

/-- Whether the control nodes of a controlled source lie outside side `B` or form a mirror
pair `cp ≠ cn = σ cp`. -/
@[expose] def controlOk : Element → Bool
  | .vccs _ cp cn | .vcvs _ cp cn =>
    (decide (cp ≤ S.node cp) && decide (cn ≤ S.node cn)) || (cp != cn && S.node cp == cn)
  | _ => true

/-- **The conditions of the differential half circuit**: no branch `b ≠ π b` has terminals in
both sides, and every kept controlled source has its control nodes outside side `B` or as a
mirror pair. -/
@[expose] def halfCheck (c : Netlist) : Bool :=
  (List.range c.branches.length).all fun b =>
    (S.branch b == b ||
      !(decide ((c.branch b).pos < S.node (c.branch b).pos) ||
        decide ((c.branch b).neg < S.node (c.branch b).neg)) ||
      !(decide (S.node (c.branch b).pos < (c.branch b).pos) ||
        decide (S.node (c.branch b).neg < (c.branch b).neg))) &&
    (!S.keepsBranch c b || S.controlOk (c.branch b).elem)

/-- The potentials of the differential half circuit: the odd parts at the nodes of side `A`. -/
@[expose] noncomputable def halfPotential (c : Netlist) (φ : Fin c.nodes → ℝ) :
    Fin (S.diffHalf c).nodes → ℝ :=
  fun j => S.oddPotential φ ((S.sideNodes c).getD j 0)

/-- The sign of the half branch of `b`: `-1` for `π b = b` with its terminal in side `A` the
negative one. -/
@[expose] def halfSign (c : Netlist) (b : ℕ) : ℝ :=
  if S.branch b = b ∧ ¬ (c.branch b).pos < S.node (c.branch b).pos then -1 else 1

/-- The currents of the differential half circuit: the odd parts of the kept branch currents,
with the sign `halfSign`. -/
@[expose] noncomputable def halfCurrent (c : Netlist) (i : Fin c.branches.length → ℝ) :
    Fin (S.diffHalf c).branches.length → ℝ :=
  fun r => S.halfSign c ((S.sideBranches c).getD r 0) *
    S.oddCurrent i ((S.sideBranches c).getD r 0)

end Mirror

namespace Netlist

open Mirror

variable {c : Netlist} {S : Mirror}

/-! ### The differential half circuit -/

section Half

variable (hS : S.check c = true)
include hS

private theorem lt_node_of_lt_node {k : ℕ} (hk : k < S.node k) : k ≤ c.nodes := by
  by_contra h
  rw [node_of_lt hS (by omega)] at hk
  omega

private theorem mem_sideNodes {k : ℕ} (hk : k < S.node k) : k ∈ S.sideNodes c := by
  simp [sideNodes, hk, Nat.lt_succ_of_le (lt_node_of_lt_node hS hk)]

omit hS in
private theorem halfNode_of_not_lt {k : ℕ} (hk : ¬ k < S.node k) : S.halfNode c k = 0 := by
  simp [halfNode, hk]

omit hS in
/-- The potential of the half circuit at the renamed node `halfNode k` of a node outside side
`B` is the odd part `(φ k - φ (σ k)) / 2` of the potential of `k`. This holds for every
`S`; nodes beyond `c.nodes` have potential `0` on both sides. -/
theorem potential_halfPotential (φ : Fin c.nodes → ℝ) {k : ℕ} (hk : k ≤ S.node k) :
    potential (S.halfPotential c φ) (S.halfNode c k) = S.oddPotential φ k := by
  rcases hk.lt_or_eq with hk | hk
  · by_cases hkn : k ≤ c.nodes
    · have hm : k ∈ S.sideNodes c := by simp [sideNodes, hk, Nat.lt_succ_of_le hkn]
      have hl := List.idxOf_lt_length_of_mem hm
      simp only [halfNode, hk, ↓reduceIte, potential]
      rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by simpa [diffHalf] using hl⟩)]
      simp [halfPotential, List.getD_eq_getElem?_getD, hl, List.getElem_idxOf]
    · have hm : k ∉ S.sideNodes c := fun h =>
        hkn (Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_filter.1 h).1))
      simp [halfNode, hk, List.idxOf_eq_length hm, potential, diffHalf, oddPotential,
        show ¬ k - 1 < c.nodes by omega, show ¬ S.node k - 1 < c.nodes by omega]
  · rw [halfNode_of_not_lt (by omega), oddPotential_of_eq φ hk.symm]
    simp [potential]

private theorem halfNode_eq_iff {x k : ℕ} (hk : k < S.node k) :
    S.halfNode c x = S.halfNode c k ↔ x = k := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_cases hx : x < S.node x
  · simp only [halfNode, hx, hk, ↓reduceIte, add_left_inj] at h
    have e1 := List.getElem?_idxOf (mem_sideNodes hS hx)
    rw [h, List.getElem?_idxOf (mem_sideNodes hS hk)] at e1
    exact (Option.some.inj e1).symm
  · simp [halfNode, hx, hk] at h

/-- The control voltage of a half controlled source, with its gain, is the odd part of the
control voltage of the full one, with the full gain. -/
private theorem halfGain_mul (φ : Fin c.nodes → ℝ) {g : ℚ} {cp cn : ℕ}
    (hok : (decide (cp ≤ S.node cp) && decide (cn ≤ S.node cn)) ||
      (cp != cn && S.node cp == cn) = true) :
    (S.halfGain g cp cn : ℝ) * (potential (S.halfPotential c φ) (S.halfNode c cp) -
        potential (S.halfPotential c φ) (S.halfNode c cn)) =
      g * (S.oddPotential φ cp - S.oddPotential φ cn) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hok
  rcases hok with ⟨hp, hn⟩ | ⟨hne, he⟩
  · have hg : S.halfGain g cp cn = g := by
      simp only [halfGain, ite_eq_right_iff, and_imp]
      intro hne he
      exfalso
      have := node_node hS cp
      rw [he] at hp this
      omega
    rw [hg, potential_halfPotential φ hp, potential_halfPotential φ hn]
  · have hg : S.halfGain g cp cn = 2 * g := by simp [halfGain, hne, he]
    have hodd : S.oddPotential φ cn = -S.oddPotential φ cp := by
      rw [← he, oddPotential_node hS]
    rw [hg, hodd]
    have hσ : S.node cn = cp := by rw [← he, node_node hS]
    -- `cp` lies in side `A` or in side `B`, and `cn` in the other
    by_cases hA : cp < S.node cp
    · rw [potential_halfPotential φ hA.le, halfNode_of_not_lt (k := cn) (by omega)]
      simp [potential]
      ring
    · have hB : cn < S.node cn := by
        have : cp ≠ S.node cp := by
          rw [he]
          exact hne
        omega
      rw [halfNode_of_not_lt hA, potential_halfPotential φ hB.le, hodd]
      simp [potential]
      ring

omit hS in
private theorem diffHalf_length : (S.diffHalf c).branches.length = (S.sideBranches c).length :=
  List.length_map _

omit hS in
/-- A branch of the half circuit is the half branch of the kept branch at its position, and that
kept branch is a branch of `c`. -/
private theorem diffHalf_get (r : Fin (S.diffHalf c).branches.length) :
    (S.sideBranches c).getD r 0 < c.branches.length ∧
      S.keepsBranch c ((S.sideBranches c).getD r 0) = true ∧
      (S.diffHalf c).branches.get r = S.halfBranch c ((S.sideBranches c).getD r 0) := by
  have hr : (r : ℕ) < (S.sideBranches c).length := r.isLt.trans_eq diffHalf_length
  have hin : (S.sideBranches c)[(r : ℕ)] ∈
      (List.range c.branches.length).filter (S.keepsBranch c) := List.getElem_mem hr
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hin
  have hg : (S.sideBranches c).getD r 0 = (S.sideBranches c)[(r : ℕ)] := by
    simp [List.getD_eq_getElem?_getD, hr]
  rw [hg]
  refine ⟨List.mem_range.1 h1, h2, ?_⟩
  simp only [Mirror.diffHalf]
  exact List.getElem_map _

/-- The half-circuit potentials of mirror-symmetric potentials vanish. -/
theorem halfPotential_eq_zero {φ : Fin c.nodes → ℝ} (h : S.mapPotential φ = φ) :
    S.halfPotential c φ = 0 := by
  funext j
  simp only [halfPotential, oddPotential, Pi.zero_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero,
    or_false, sub_eq_zero]
  rw [← potential_mapPotential hS, h]

omit hS in
/-- The half-circuit currents of mirror-symmetric currents vanish. -/
theorem halfCurrent_eq_zero {i : Fin c.branches.length → ℝ} (h : S.mapCurrent i = i) :
    S.halfCurrent c i = 0 := by
  funext r
  have hb := (diffHalf_get (S := S) r).1
  have e := congrFun h ⟨_, hb⟩
  simp only [mapCurrent] at e
  simp only [halfCurrent, oddCurrent, Pi.zero_apply]
  rw [e, current, dite_eq_left_of_eq_true (eq_true hb)]
  simp

/-- A kept branch `b = π b` crosses the axis: it is a flipped resistor, capacitor or inductor
whose terminals `σ` exchanges, and if its positive terminal is not in side `A`, its negative one
is. -/
private theorem crossing {b : ℕ} (hb : b < c.branches.length) (hfix : S.branch b = b)
    (hk : S.keepsBranch c b = true) :
    S.flip b = true ∧ (c.branch b).elem.isPassive = true ∧
      S.node (c.branch b).pos = (c.branch b).neg ∧
      (¬ (c.branch b).pos < S.node (c.branch b).pos →
        (c.branch b).neg < S.node (c.branch b).neg) := by
  have hk' : S.flip b = true ∧ (c.branch b).pos ≠ (c.branch b).neg := by
    simpa [keepsBranch, hfix] using hk
  have himg := branch_branch_eq hS hb
  rw [hfix, hk'.1] at himg
  have hnp : S.node (c.branch b).pos = (c.branch b).neg := by
    have e := congrArg Branch.neg himg
    simp only [Mirror.image, ↓reduceIte] at e
    exact e.symm
  refine ⟨hk'.1, isPassive_of_flip hS hb hk'.1, hnp, fun hpA => ?_⟩
  rw [← hnp, node_node hS]
  rcases lt_trichotomy (c.branch b).pos (S.node (c.branch b).pos) with h' | h' | h'
  · exact absurd h' hpA
  · exact absurd (h'.trans hnp) hk'.2
  · exact h'

/-- At a node `k` of side `A`, the incidence of the half branch of a kept branch, times its sign
`halfSign`, is the incidence of the branch. -/
private theorem incidence_halfBranch {b k : ℕ} (hb : b < c.branches.length)
    (hk : S.keepsBranch c b = true) (hkA : k < S.node k) :
    ((S.halfBranch c b).incidence (S.halfNode c k) : ℝ) * S.halfSign c b =
      (c.branch b).incidence k := by
  have hx : ∀ x, S.halfNode c x = S.halfNode c k ↔ x = k := fun x => halfNode_eq_iff hS hkA
  have hk0 : (0 : ℕ) ≠ S.halfNode c k := by simp [halfNode, hkA]
  by_cases hfix : S.branch b = b
  · obtain ⟨-, -, hnp, hside⟩ := crossing hS hb hfix hk
    rcases hbr : c.branch b with ⟨p, n, e⟩
    rw [hbr] at hnp hside
    dsimp only at hnp hside
    simp only [halfBranch, halfSign, hfix, hbr, true_and]
    by_cases hpA : p < S.node p
    · have hnk : n ≠ k := fun e => by
        rw [← hnp] at e
        rw [← e, node_node hS] at hkA
        omega
      simp [hpA, Branch.incidence, hx, hnk, hk0]
    · have hpk : p ≠ k := fun e => hpA (e ▸ hkA)
      simp [hpA, Branch.incidence, hx, hpk, hk0]
  · rcases hbr : c.branch b with ⟨p, n, e⟩
    simp only [halfBranch, halfSign, hfix, hbr, false_and, ↓reduceIte, mul_one, Branch.incidence,
      hx]

end Half

/-- The law of a halved resistor, capacitor or inductor, at `a / 2` times the voltage and `a`
times the current. -/
private theorem law_halve {n m n' m' : ℕ} {e : Element} (he : e.isPassive = true)
    {v i : ℝ → ℝ} {φ : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {φ' : ℝ → Fin n' → ℝ}
    {w' : ℝ → Fin m' → ℝ} {s : Set ℝ} {t : ℝ} (a : ℝ) (h : e.Law v i φ w s t) :
    e.halve.Law (fun τ => a * v τ / 2) (fun τ => a * i τ) φ' w' s t := by
  cases e with
  | resistor R =>
    simp only [Element.halve, Element.Law, Rat.cast_div, Rat.cast_ofNat] at h ⊢
    rw [h]
    ring
  | capacitor C =>
    simp only [Element.halve, Element.Law, Rat.cast_mul, Rat.cast_ofNat] at h ⊢
    convert (h.const_mul a).div_const 2 using 1
    ring
  | inductor L =>
    simp only [Element.halve, Element.Law, Rat.cast_div, Rat.cast_ofNat] at h ⊢
    convert h.const_mul a using 1
    ring
  | _ => simp [Element.isPassive] at he

private theorem halfCheck_parts (hH : S.halfCheck c = true) {b : ℕ}
    (hb : b < c.branches.length) :
    (S.branch b = b ∨ ¬ ((c.branch b).pos < S.node (c.branch b).pos ∨
        (c.branch b).neg < S.node (c.branch b).neg) ∨
      ¬ (S.node (c.branch b).pos < (c.branch b).pos ∨
        S.node (c.branch b).neg < (c.branch b).neg)) ∧
    (S.keepsBranch c b = true → S.controlOk (c.branch b).elem = true) := by
  have := List.all_eq_true.1 hH b (List.mem_range.2 hb)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  refine ⟨?_, fun hk => ?_⟩
  · rcases this.1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by tauto))
    · exact Or.inr (Or.inr (by tauto))
  · rcases this.2 with h | h
    · simp [hk] at h
    · exact h

private theorem diffHalf_full_kcl_sum (hS : S.check c = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} (h : c.IsTrajectoryOn u φ i s)
    {t : ℝ} (ht : t ∈ s) {k : ℕ} (hk0 : k ≠ 0) (hkn : k ≤ c.nodes) :
    ∑ b ∈ range c.branches.length,
      ((c.branch b).incidence k : ℝ) * S.oddCurrent (i t) b = 0 := by
  have e1 := h.kcl t ht ⟨k - 1, by omega⟩
  have e2 := (h.mirror hS).kcl t ht ⟨k - 1, by omega⟩
  simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at e1 e2
  rw [← Fin.sum_univ_eq_sum_range (fun b => ((c.branch b).incidence k : ℝ) *
    S.oddCurrent (i t) b)]
  have hx : ∀ x a b : ℝ, x * ((a - b) / 2) = (x * a - x * b) / 2 := fun _ _ _ => by ring
  simp only [oddCurrent_eq, branch_eq, hx]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, e1, e2]
  simp

/-- Kirchhoff's current law of the half circuit at node `j + 1`: the odd part of the law of the
full circuit at the node `k` of side `A` that `j + 1` keeps. Each kept branch contributes through
`incidence_halfBranch`, and each dropped branch carries no odd current or does not meet `k`. -/
private theorem IsTrajectoryOn.diffHalf_kcl (hS : S.check c = true) (hH : S.halfCheck c = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} (h : c.IsTrajectoryOn u φ i s) {t : ℝ}
    (ht : t ∈ s) (j : Fin (S.diffHalf c).nodes) :
    ∑ r, (((S.diffHalf c).branches.get r).incidence ((j : ℕ) + 1) : ℝ) *
      S.halfCurrent c (i t) r = 0 := by
  have hmem := diffHalf_get (S := S) (c := c)
  have hj : (j : ℕ) < (S.sideNodes c).length := j.isLt
  set k := (S.sideNodes c).getD j 0 with hkdef
  have hkmem : k ∈ S.sideNodes c := by
    simp [hkdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem_mem]
  have hkA : k < S.node k := of_decide_eq_true (List.mem_filter.1 hkmem).2
  have hkn : k ≤ c.nodes := lt_node_of_lt_node hS hkA
  have hk0 : k ≠ 0 := fun h0 => by
    rw [h0, node_zero hS] at hkA
    omega
  have hhalf : S.halfNode c k = (j : ℕ) + 1 := by
    have hnd : (S.sideNodes c).Nodup := (List.nodup_range).filter _
    have hkget : k = (S.sideNodes c)[(j : ℕ)] := by
      simp [hkdef, List.getD_eq_getElem?_getD, hj]
    rw [halfNode, ite_eq_left_of_eq_true _ _ (eq_true hkA), hkget, List.Nodup.idxOf_getElem hnd]
  rw [← diffHalf_full_kcl_sum hS h ht hk0 hkn]
  rw [Finset.sum_congr rfl fun r _ => by rw [(hmem r).2.2]]
  simp only [halfCurrent]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    ((S.halfBranch c ((S.sideBranches c).getD r 0)).incidence ((j : ℕ) + 1) : ℝ) *
      (S.halfSign c ((S.sideBranches c).getD r 0) *
        S.oddCurrent (i t) ((S.sideBranches c).getD r 0)))]
  rw [diffHalf_length, List.sum_range_getD_eq_sum_map (S.sideBranches c) 0 (fun b =>
    ((S.halfBranch c b).incidence ((j : ℕ) + 1) : ℝ) * (S.halfSign c b * S.oddCurrent (i t) b)),
    Mirror.sideBranches, ← List.sum_toFinset _ (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range, Finset.sum_filter]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  rw [← hhalf]
  by_cases hk : S.keepsBranch c b = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ← mul_assoc, incidence_halfBranch hS hb hk hkA]
  -- a dropped branch carries no odd current or does not meet `k`
  rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
  obtain ⟨hcheck, -⟩ := halfCheck_parts hH hb
  rcases hbr : c.branch b with ⟨p, n, e⟩
  rw [hbr] at hcheck
  dsimp only at hcheck
  by_cases hfix : S.branch b = b
  · have hfp : S.flip b = true → p = n := by simpa [keepsBranch, hfix, hbr] using hk
    by_cases hf : S.flip b = true
    · simp [Branch.incidence, hfp hf]
    · simp [oddCurrent, sign, hf, hfix]
  · simp only [keepsBranch, hfix, hbr, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, not_and_or, not_or, not_le, not_lt] at hk
    have hpk : p ≠ k := by
      rintro rfl
      rcases hcheck with h' | h' | h' <;> [exact hfix h'; exact h' (Or.inl hkA); omega]
    have hnk : n ≠ k := by
      rintro rfl
      rcases hcheck with h' | h' | h' <;> [exact hfix h'; exact h' (Or.inr hkA); omega]
    simp [Branch.incidence, hpk, hnk]

private theorem halfPotential_crossing_eq (hS : S.check c = true) (φ : Fin c.nodes → ℝ)
    {p n : ℕ} (hnp : S.node p = n) (hp_ne : p ≠ n) :
    potential (S.halfPotential c φ)
        (S.halfNode c (if p < S.node p then p else n)) -
        potential (S.halfPotential c φ) 0 =
      (if ¬ p < S.node p then (-1 : ℝ) else 1) * (potential φ p - potential φ n) / 2 := by
  have hσn : S.node n = p := by rw [← hnp, node_node hS]
  by_cases hpA : p < S.node p
  · simp only [hpA, ↓reduceIte, not_true_eq_false]
    rw [potential_halfPotential φ hpA.le]
    simp [oddPotential, hnp, potential]
  · have hnA : n < S.node n := by omega
    simp only [hpA, ↓reduceIte, not_false_eq_true]
    rw [potential_halfPotential φ hnA.le]
    simp [oddPotential, hσn, potential]

private theorem diffHalf_law_crossing (hS : S.check c = true) {b : ℕ}
    (hb : b < c.branches.length) (hfix : S.branch b = b) (hk : S.keepsBranch c b = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} {t : ℝ}
    (h1 : (c.branch b).elem.Law (fun τ => potential (φ τ) (c.branch b).pos -
        potential (φ τ) (c.branch b).neg)
      (fun τ => i τ ⟨b, hb⟩) (fun τ => φ τ) (fun τ => u τ) s t) :
    (S.halfBranch c b).elem.Law
      (fun τ => potential (S.halfPotential c (φ τ)) (S.halfBranch c b).pos -
        potential (S.halfPotential c (φ τ)) (S.halfBranch c b).neg)
      (fun τ => S.halfSign c b * ((i τ ⟨b, hb⟩ - S.mapCurrent (i τ) ⟨b, hb⟩) / 2))
      (fun τ => S.halfPotential c (φ τ))
      (fun τ => S.oddInput (u τ) : ℝ → Fin (S.diffHalf c).inputs → ℝ) s t := by
  obtain ⟨hf, hpass, hnp, -⟩ := crossing hS hb hfix hk
  have hp_ne : (c.branch b).pos ≠ (c.branch b).neg :=
    (show S.flip b = true ∧ (c.branch b).pos ≠ (c.branch b).neg from by
      simpa [keepsBranch, hfix] using hk).2
  have hmc : ∀ τ, S.mapCurrent (i τ) ⟨b, hb⟩ = -i τ ⟨b, hb⟩ :=
    fun τ => by simp [mapCurrent, current, sign, hf, hfix, hb]
  rcases hbr : c.branch b with ⟨p, n, e⟩
  rw [hbr] at h1 hpass hnp hp_ne
  simp only [halfBranch, hfix, hbr, halfSign, true_and, ↓reduceIte, hmc]
  convert law_halve (φ' := fun τ => S.halfPotential c (φ τ))
    (w' := (fun τ => S.oddInput (u τ) : ℝ → Fin (S.diffHalf c).inputs → ℝ))
    hpass (if ¬ p < S.node p then -1 else 1) h1 using 2
  · exact halfPotential_crossing_eq hS (φ _) hnp hp_ne
  · ring

private theorem inputValue_oddInput (w : Fin c.inputs → ℝ) (o : Option ℕ) :
    inputValue (m := (S.diffHalf c).inputs) (S.oddInput w) o =
      (inputValue w o - inputValue (S.mapInput w) o) / 2 := by
  rcases o with _ | q
  · simp [inputValue]
  · by_cases hq : q < c.inputs <;> simp [inputValue, oddInput, hq, Mirror.diffHalf]

private theorem diffHalf_law_pair_v (hS : S.check c = true) (φ : ℝ → Fin c.nodes → ℝ)
    {p n : ℕ} (hp : p ≤ S.node p) (hn : n ≤ S.node n) :
    (fun τ => potential (S.halfPotential c (φ τ)) (S.halfNode c p) -
        potential (S.halfPotential c (φ τ)) (S.halfNode c n)) = fun τ =>
      ((potential (φ τ) p - potential (φ τ) n) -
        (potential (S.mapPotential (φ τ)) p - potential (S.mapPotential (φ τ)) n)) / 2 := by
  funext τ
  rw [potential_halfPotential _ hp, oddPotential_eq hS,
    potential_halfPotential _ hn, oddPotential_eq hS]
  ring

/-- The law of each half branch: for a branch across the axis, the halved element from its
terminal in side `A`; for a branch of a pair, the odd part of the laws of the pair. -/
private theorem IsTrajectoryOn.diffHalf_law (hS : S.check c = true) (hH : S.halfCheck c = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} (h : c.IsTrajectoryOn u φ i s) {t : ℝ}
    (ht : t ∈ s) (r : Fin (S.diffHalf c).branches.length) :
    ((S.diffHalf c).branches.get r).elem.Law
      (fun τ => potential (S.halfPotential c (φ τ)) ((S.diffHalf c).branches.get r).pos -
        potential (S.halfPotential c (φ τ)) ((S.diffHalf c).branches.get r).neg)
      (fun τ => S.halfCurrent c (i τ) r) (fun τ => S.halfPotential c (φ τ))
      (fun τ => S.oddInput (u τ) : ℝ → Fin (S.diffHalf c).inputs → ℝ) s t := by
  obtain ⟨hb, hk, hget⟩ := diffHalf_get (S := S) (c := c) r
  set b := (S.sideBranches c).getD r 0 with hbdef
  have h1 := h.law t ht ⟨b, hb⟩
  have h2 := (h.mirror hS).law t ht ⟨b, hb⟩
  rw [hget]
  rw [← branch_eq] at h1 h2
  have hcur : (fun τ => S.halfCurrent c (i τ) r) = fun τ =>
      S.halfSign c b * ((i τ ⟨b, hb⟩ - S.mapCurrent (i τ) ⟨b, hb⟩) / 2) :=
    funext fun τ => by rw [halfCurrent, ← hbdef, ← oddCurrent_eq (i τ) ⟨b, hb⟩]
  obtain ⟨-, hctl⟩ := halfCheck_parts hH hb
  rw [hcur]
  by_cases hfix : S.branch b = b
  · exact diffHalf_law_crossing hS hb hfix hk h1
  · rcases hbr : c.branch b with ⟨p, n, e⟩
    rw [hbr] at h1 h2 hctl
    have hk' : p ≤ S.node p ∧ n ≤ S.node n := by
      simp only [keepsBranch, hfix, hbr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨hk.1.1, hk.1.2⟩
    simp only [halfBranch, hfix, hbr, halfSign, false_and, ↓reduceIte, one_mul]
    rw [diffHalf_law_pair_v hS φ hk'.1 hk'.2]
    cases e with
    | resistor R =>
      simp only [halfElement, Element.Law] at h1 h2 ⊢
      rw [h1, h2]
      ring
    | capacitor C =>
      simp only [halfElement, Element.Law] at h1 h2 ⊢
      convert (h1.sub h2).div_const 2 using 1
      · ring
    | inductor L =>
      simp only [halfElement, Element.Law] at h1 h2 ⊢
      convert (h1.sub h2).div_const 2 using 1
      · ring
    | voltageSource E o =>
      simp only [halfElement, Element.Law, inputValue_oddInput] at h1 h2 ⊢
      rw [h1, h2]
      push_cast
      ring
    | currentSource J o =>
      simp only [halfElement, Element.Law, inputValue_oddInput] at h1 h2 ⊢
      rw [h1, h2]
      push_cast
      ring
    | vccs g cp cn =>
      have hok := hctl hk
      simp only [halfElement, Element.Law] at h1 h2 ⊢
      rw [halfGain_mul hS (φ t) hok, oddPotential_eq hS, oddPotential_eq hS, h1, h2]
      ring
    | vcvs μ cp cn =>
      have hok := hctl hk
      simp only [halfElement, Element.Law] at h1 h2 ⊢
      rw [halfGain_mul hS (φ t) hok, oddPotential_eq hS, oddPotential_eq hS]
      linear_combination h1 / 2 - h2 / 2

/-- **The differential half circuit.** For an accepted symmetry satisfying the conditions of the
half circuit, every trajectory `(φ, i)` of `c` with input `u` gives a trajectory of the
differential half circuit with the antisymmetric part of the input: its potentials are the odd
parts `(φ k - φ (σ k)) / 2` at the nodes of side `A`, and its currents the odd parts of the kept
branch currents (`Mirror.halfPotential`, `Mirror.halfCurrent`). -/
theorem IsTrajectoryOn.diffHalf (hS : S.check c = true) (hH : S.halfCheck c = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} (h : c.IsTrajectoryOn u φ i s) :
    (S.diffHalf c).IsTrajectoryOn (fun t => S.oddInput (u t))
      (fun t => S.halfPotential c (φ t)) (fun t => S.halfCurrent c (i t)) s :=
  ⟨fun _ ht j => h.diffHalf_kcl hS hH ht j, fun _ ht r => h.diffHalf_law hS hH ht r⟩

end Netlist

end Cslib.Electrical
