/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistJoin

/-!
# Mirror symmetries of a netlist and trajectory mode decomposition

Checks mirror symmetries of a netlist (`Cslib.Electrical.Mirror`, `Mirror.check`,
`Mirror.ofNodes`) and proves the action on trajectories (`Mirror.mapPotential`, `Mirror.mapCurrent`,
`Mirror.mapInput`) together with symmetry preservation
(`Cslib.Electrical.Netlist.IsTrajectoryOn.mirror`) and mode decomposition
(`Cslib.Electrical.Netlist.IsTrajectoryOn.modes`) into even (common-mode) and odd (differential)
parts.

## Main definitions

* `Cslib.Electrical.Mirror`, `Cslib.Electrical.Mirror.check`, `Cslib.Electrical.Mirror.ofNodes`.
* `Cslib.Electrical.Mirror.mapPotential`, `Cslib.Electrical.Mirror.mapCurrent`,
  `Cslib.Electrical.Mirror.mapInput`: the action on trajectories.

## Main results

* `Cslib.Electrical.Netlist.IsTrajectoryOn.mirror`: a symmetry maps trajectories to
  trajectories.
* `Cslib.Electrical.Netlist.IsTrajectoryOn.modes`: the even and odd parts of a trajectory solve
  the modified nodal equations with the symmetric and the antisymmetric input. No uniqueness of
  solutions is claimed.
-/

public section

open Finset

namespace Cslib.Electrical

/-- Whether an element is a resistor, a capacitor or an inductor: an element whose law holds
with its voltage and its current both negated. -/
@[expose] def Element.isPassive : Element → Bool
  | .resistor _ | .capacitor _ | .inductor _ => true
  | _ => false

/-- A candidate mirror symmetry of a netlist: the image of each node `0, …, nodes` (ground
first), of each branch, whether each branch is mapped with its terminals exchanged, and the image
of each input port. Positions beyond the lists are fixed. -/
structure Mirror where
  /-- The image `σ k` of node `k`, for `k = 0, …, nodes`. -/
  nodeImage : List ℕ
  /-- The image `π b` of branch `b` (0-based). -/
  branchImage : List ℕ
  /-- Whether branch `b` is mapped with its terminals exchanged. -/
  flipped : List Bool
  /-- The image `τ q` of input port `q`. -/
  inputImage : List ℕ

namespace Mirror

variable (S : Mirror)

/-- The node map `σ`. -/
@[expose] def node (k : ℕ) : ℕ := S.nodeImage.getD k k

/-- The branch map `π`. -/
@[expose] def branch (b : ℕ) : ℕ := S.branchImage.getD b b

/-- Whether branch `b` is mapped with its terminals exchanged. -/
@[expose] def flip (b : ℕ) : Bool := S.flipped.getD b false

/-- The input map `τ`. -/
@[expose] def input (q : ℕ) : ℕ := S.inputImage.getD q q

/-- The mirror image of a branch: terminals and control nodes renamed by `σ` and the input port
by `τ`, or, flipped, the terminals renamed and exchanged. -/
@[expose] def image (br : Branch) (f : Bool) : Branch :=
  if f then ⟨S.node br.neg, S.node br.pos, br.elem⟩ else br.rename S.node (Option.map S.input)

/-- **The symmetry check.** `σ`, `π` and `τ` are involutions of the nodes `0, …, nodes`, the
branches and the input ports, `σ` fixes the ground, only resistors, capacitors and inductors are
flipped, flips agree along `π`, and branch `π b` is the mirror image of branch `b`. -/
@[expose] def check (c : Netlist) : Bool :=
  S.nodeImage.length == c.nodes + 1 && S.branchImage.length == c.branches.length &&
    S.flipped.length == c.branches.length && S.inputImage.length == c.inputs &&
    S.node 0 == 0 &&
    (List.range (c.nodes + 1)).all (fun k => S.node k ≤ c.nodes && S.node (S.node k) == k) &&
    (List.range c.branches.length).all (fun b => S.branch b < c.branches.length &&
      S.branch (S.branch b) == b && S.flip (S.branch b) == S.flip b &&
      (!S.flip b || (c.branch b).elem.isPassive) &&
      c.branch (S.branch b) == S.image (c.branch b) (S.flip b)) &&
    (List.range c.inputs).all (fun q => S.input q < c.inputs && S.input (S.input q) == q)

/-- A candidate symmetry from the node and input maps alone: each branch is sent to itself if it
is its own mirror image, and otherwise to the first branch that is, unflipped before flipped. The
result is accepted only if `check` accepts it; with identical parallel branches on one side it
may not be, and the branch map must then be given. -/
@[expose] def ofNodes (c : Netlist) (nodeImage inputImage : List ℕ) : Mirror :=
  let S₀ : Mirror := ⟨nodeImage, [], [], inputImage⟩
  let isMatch (b b' : ℕ) (f : Bool) : Bool :=
    (!f || (c.branch b).elem.isPassive) && c.branch b' == S₀.image (c.branch b) f
  let find (b : ℕ) : ℕ × Bool :=
    if isMatch b b false then (b, false) else if isMatch b b true then (b, true) else
    match (List.range c.branches.length).find? (isMatch b · false) with
    | some b' => (b', false)
    | none => match (List.range c.branches.length).find? (isMatch b · true) with
      | some b' => (b', true)
      | none => (b, false)
  let m := (List.range c.branches.length).map find
  ⟨nodeImage, m.map Prod.fst, m.map Prod.snd, inputImage⟩

/-! ### The action on trajectories -/

/-- The mirrored potentials: node `k` gets the potential of `σ k`. -/
@[expose] def mapPotential {n : ℕ} (φ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => potential φ (S.node ((j : ℕ) + 1))

/-- The current of branch `b` (`0` beyond the branches). -/
@[expose] def current {nb : ℕ} (i : Fin nb → ℝ) (b : ℕ) : ℝ :=
  if h : b < nb then i ⟨b, h⟩ else 0

/-- The sign `ε b` of the mirror action on the current of branch `b`: `-1` if it is flipped. -/
@[expose] def sign (b : ℕ) : ℝ := if S.flip b then -1 else 1

/-- The mirrored currents: branch `b` gets `ε b` times the current of `π b`. -/
@[expose] def mapCurrent {nb : ℕ} (i : Fin nb → ℝ) : Fin nb → ℝ :=
  fun b => S.sign b * current i (S.branch b)

/-- The mirrored input: port `q` gets the value of `τ q`. -/
@[expose] def mapInput {m : ℕ} (w : Fin m → ℝ) : Fin m → ℝ :=
  fun q => inputValue w (some (S.input q))

/-! ### Consequences of the check -/

section Check

variable {S} {c : Netlist}

private theorem check_parts (hS : S.check c = true) :
    S.nodeImage.length = c.nodes + 1 ∧ S.branchImage.length = c.branches.length ∧
    S.flipped.length = c.branches.length ∧ S.inputImage.length = c.inputs ∧ S.node 0 = 0 ∧
    (∀ k ≤ c.nodes, S.node k ≤ c.nodes ∧ S.node (S.node k) = k) ∧
    (∀ b < c.branches.length, S.branch b < c.branches.length ∧ S.branch (S.branch b) = b ∧
      S.flip (S.branch b) = S.flip b ∧ (S.flip b = true → (c.branch b).elem.isPassive = true) ∧
      c.branch (S.branch b) = S.image (c.branch b) (S.flip b)) ∧
    (∀ q < c.inputs, S.input q < c.inputs ∧ S.input (S.input q) = q) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hS
  refine ⟨h1, h2, h3, h4, h5, fun k hk => h6 k (by omega), fun b hb => ?_, h8⟩
  obtain ⟨⟨⟨⟨a, b'⟩, c'⟩, d⟩, e⟩ := h7 b hb
  refine ⟨a, b', c', fun hf => ?_, e⟩
  rcases d with d | d
  · simp [d] at hf
  · exact d

/-- `σ` is an involution of all natural numbers (it fixes those above `nodes`). -/
theorem node_node (hS : S.check c = true) (k : ℕ) : S.node (S.node k) = k := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := check_parts hS
  by_cases hk : k ≤ c.nodes
  · exact (h6 k hk).2
  · have : S.node k = k := by simp [node, List.getD_eq_getElem?_getD, h1, show ¬ k < c.nodes + 1
      by omega]
    rw [this, this]

private theorem node_injective (hS : S.check c = true) : Function.Injective S.node :=
  Function.LeftInverse.injective (g := S.node) (node_node hS)

/-- Under an accepted symmetry `S.check c = true`, `σ` fixes the ground node `0`. -/
theorem node_zero (hS : S.check c = true) : S.node 0 = 0 := (check_parts hS).2.2.2.2.1

private theorem node_le (hS : S.check c = true) {k : ℕ} (hk : k ≤ c.nodes) : S.node k ≤ c.nodes :=
  ((check_parts hS).2.2.2.2.2.1 k hk).1

/-- Under an accepted symmetry `S.check c = true`, `σ` fixes every node index beyond `c.nodes`. -/
theorem node_of_lt (hS : S.check c = true) {k : ℕ} (hk : c.nodes < k) : S.node k = k := by
  have h1 := (check_parts hS).1
  simp [node, List.getD_eq_getElem?_getD, h1, show ¬ k < c.nodes + 1 by omega]

private theorem node_eq_zero_iff (hS : S.check c = true) {k : ℕ} : S.node k = 0 ↔ k = 0 := by
  rw [← node_zero hS, (node_injective hS).eq_iff, node_zero hS]

private theorem input_input (hS : S.check c = true) (q : ℕ) : S.input (S.input q) = q := by
  obtain ⟨-, -, -, h4, -, -, -, h8⟩ := check_parts hS
  by_cases hq : q < c.inputs
  · exact (h8 q hq).2
  · have : S.input q = q := by simp [input, List.getD_eq_getElem?_getD, h4, hq]
    rw [this, this]

private theorem input_lt_iff (hS : S.check c = true) {q : ℕ} :
    S.input q < c.inputs ↔ q < c.inputs := by
  obtain ⟨-, -, -, h4, -, -, -, h8⟩ := check_parts hS
  by_cases hq : q < c.inputs
  · exact iff_of_true (h8 q hq).1 hq
  · have : S.input q = q := by simp [input, List.getD_eq_getElem?_getD, h4, hq]
    rw [this]

private theorem branch_lt (hS : S.check c = true) {b : ℕ} (hb : b < c.branches.length) :
    S.branch b < c.branches.length := ((check_parts hS).2.2.2.2.2.2.1 b hb).1

private theorem branch_branch (hS : S.check c = true) {b : ℕ} (hb : b < c.branches.length) :
    S.branch (S.branch b) = b := ((check_parts hS).2.2.2.2.2.2.1 b hb).2.1

private theorem flip_branch (hS : S.check c = true) {b : ℕ} (hb : b < c.branches.length) :
    S.flip (S.branch b) = S.flip b := ((check_parts hS).2.2.2.2.2.2.1 b hb).2.2.1

/-- Under an accepted symmetry `S.check c = true`, every flipped branch has a passive element. -/
theorem isPassive_of_flip (hS : S.check c = true) {b : ℕ} (hb : b < c.branches.length)
    (hf : S.flip b = true) : (c.branch b).elem.isPassive = true :=
  ((check_parts hS).2.2.2.2.2.2.1 b hb).2.2.2.1 hf

/-- Under an accepted symmetry `S.check c = true`, branch `π b` equals the mirror image of `b`. -/
theorem branch_branch_eq (hS : S.check c = true) {b : ℕ} (hb : b < c.branches.length) :
    c.branch (S.branch b) = S.image (c.branch b) (S.flip b) :=
  ((check_parts hS).2.2.2.2.2.2.1 b hb).2.2.2.2

end Check

/-! ### The action on potentials, currents and inputs -/

section Action

variable {S} {c : Netlist}

/-- The potential of every node under the mirrored potentials is that of its image under `σ`,
including the ground and nodes out of range. -/
theorem potential_mapPotential (hS : S.check c = true) (φ : Fin c.nodes → ℝ) (k : ℕ) :
    potential (S.mapPotential φ) k = potential φ (S.node k) := by
  by_cases hk : k ≠ 0 ∧ k ≤ c.nodes
  · have e : (k - 1) + 1 = k := by omega
    simp [potential, show k - 1 < c.nodes by omega, hk.1, mapPotential, e]
  · by_cases h0 : k = 0
    · subst h0
      simp [potential, node_zero hS]
    · have hk' : c.nodes < k := by omega
      simp [potential, node_of_lt hS hk', show ¬ k - 1 < c.nodes by omega]

/-- The value of every input reference under the mirrored input is that of its image under
`τ`. -/
theorem inputValue_mapInput (hS : S.check c = true) (w : Fin c.inputs → ℝ) (o : Option ℕ) :
    inputValue (S.mapInput w) o = inputValue w (o.map S.input) := by
  rcases o with _ | q
  · rfl
  · by_cases hq : q < c.inputs
    · simp [inputValue, hq, mapInput]
    · simp [inputValue, hq, (input_lt_iff hS).not.2 hq]

/-- The action on potentials is an involution. -/
theorem mapPotential_mapPotential (hS : S.check c = true) (φ : Fin c.nodes → ℝ) :
    S.mapPotential (S.mapPotential φ) = φ := by
  funext j
  rw [mapPotential, potential_mapPotential hS, node_node hS]
  simp [potential]

/-- The action on inputs is an involution. -/
theorem mapInput_mapInput (hS : S.check c = true) (w : Fin c.inputs → ℝ) :
    S.mapInput (S.mapInput w) = w := by
  funext q
  rw [mapInput, inputValue_mapInput hS]
  simp [inputValue, input_input hS]

/-- The action on currents is an involution. -/
theorem mapCurrent_mapCurrent (hS : S.check c = true) (i : Fin c.branches.length → ℝ) :
    S.mapCurrent (S.mapCurrent i) = i := by
  funext b
  have hb := branch_lt hS b.isLt
  simp only [mapCurrent, current, hb, ↓reduceDIte, branch_branch hS b.isLt, Fin.eta,
    flip_branch hS b.isLt, sign, ← mul_assoc, b.isLt]
  split_ifs <;> norm_num

/-- The incidence of the mirror image of a branch at `σ k` is `±` that of the branch at `k`. -/
private theorem incidence_image (hS : S.check c = true) (br : Branch) (f : Bool) (k : ℕ) :
    (S.image br f).incidence (S.node k) = (if f then -1 else 1) * br.incidence k := by
  have hi := node_injective hS
  cases f <;> simp [image, Branch.rename, Branch.incidence, hi.eq_iff]

end Action

/-- The odd part `(φ k - φ (σ k)) / 2` of the potential of node `k`. -/
@[expose] noncomputable def oddPotential {n : ℕ} (φ : Fin n → ℝ) (k : ℕ) : ℝ :=
  (potential φ k - potential φ (S.node k)) / 2

/-- The odd part `(i b - ε b i (π b)) / 2` of the current of branch `b`. -/
@[expose] noncomputable def oddCurrent {nb : ℕ} (i : Fin nb → ℝ) (b : ℕ) : ℝ :=
  (current i b - S.sign b * current i (S.branch b)) / 2

/-- The antisymmetric part `(w - w ∘ τ) / 2` of an input value. -/
@[expose] noncomputable def oddInput {m : ℕ} (w : Fin m → ℝ) : Fin m → ℝ :=
  fun q => (w q - S.mapInput w q) / 2

end Mirror

namespace Netlist

open Mirror

variable {c : Netlist} {S : Mirror}

/-- Negating behavior of `oddPotential` under the mirror map `σ`. -/
theorem oddPotential_node {n : ℕ} (hS : S.check c = true) (φ : Fin n → ℝ) (k : ℕ) :
    S.oddPotential φ (S.node k) = -S.oddPotential φ k := by
  simp only [oddPotential, node_node hS]
  ring

/-- `oddPotential` vanishes on any fixed point of `σ`. -/
theorem oddPotential_of_eq {n : ℕ} (φ : Fin n → ℝ) {k : ℕ} (hk : S.node k = k) :
    S.oddPotential φ k = 0 := by
  simp [oddPotential, hk]

/-- Characterization of `oddPotential` in terms of `potential` and `S.mapPotential`. -/
theorem oddPotential_eq (hS : S.check c = true) (φ : Fin c.nodes → ℝ) (k : ℕ) :
    S.oddPotential φ k = (potential φ k - potential (S.mapPotential φ) k) / 2 := by
  rw [oddPotential, potential_mapPotential hS]

/-- Characterization of `oddCurrent` at a branch index in terms of `S.mapCurrent`. -/
theorem oddCurrent_eq {nb : ℕ} (i : Fin nb → ℝ) (b : Fin nb) :
    S.oddCurrent i b = (i b - S.mapCurrent i b) / 2 := by
  simp [oddCurrent, mapCurrent, current]

/-- **A symmetry maps trajectories to trajectories.** If `(φ, i)` is a trajectory of `c` with
input `u` and `S` is an accepted mirror symmetry, then so is the mirrored trajectory
`(φ ∘ σ, ε · i ∘ π)` with the mirrored input `u ∘ τ`. -/
theorem IsTrajectoryOn.mirror (hS : S.check c = true) {u : ℝ → Fin c.inputs → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ}
    (h : c.IsTrajectoryOn u φ i s) :
    c.IsTrajectoryOn (fun t => S.mapInput (u t)) (fun t => S.mapPotential (φ t))
      (fun t => S.mapCurrent (i t)) s := by
  -- the branch map as a permutation of the branches
  let e : Equiv.Perm (Fin c.branches.length) :=
    Function.Involutive.toPerm (fun b => ⟨S.branch b, branch_lt hS b.isLt⟩)
      fun b => Fin.ext (branch_branch hS b.isLt)
  have hcur : ∀ t (b : Fin c.branches.length),
      S.mapCurrent (i t) b = S.sign b * i t (e b) := fun t b => by
    simp only [mapCurrent, current, branch_lt hS b.isLt, ↓reduceDIte]
    rfl
  constructor
  · intro t ht k
    have hne : S.node ((k : ℕ) + 1) ≠ 0 := (node_eq_zero_iff hS).not.2 (by omega)
    have hk : S.node ((k : ℕ) + 1) - 1 < c.nodes :=
      (Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.one_pos).trans_le (node_le hS k.isLt)
    have key := h.kcl t ht ⟨_, hk⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne), ← Equiv.sum_comp e] at key
    rw [← key]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcur, ← branch_eq, ← branch_eq,
      show ((e b : Fin c.branches.length) : ℕ) = S.branch b from rfl,
      branch_branch_eq hS b.isLt, incidence_image hS, Mirror.sign]
    split_ifs <;> push_cast <;> ring
  · intro t ht b
    have hl := h.law t ht (e b)
    rw [← branch_eq, show ((e b : Fin c.branches.length) : ℕ) = S.branch b from rfl,
      branch_branch_eq hS b.isLt] at hl
    rw [← branch_eq]
    have hφ : ∀ τ k, potential (S.mapPotential (φ τ)) k = potential (φ τ) (S.node k) :=
      fun τ => potential_mapPotential hS (φ τ)
    have hw : ∀ τ o, inputValue (S.mapInput (u τ)) o = inputValue (u τ) (o.map S.input) :=
      fun τ => inputValue_mapInput hS (u τ)
    simp only [hcur, sign]
    rcases hf : S.flip b
    · rw [hf] at hl
      simp only [Mirror.image, Bool.false_eq_true, ↓reduceIte, one_mul] at hl ⊢
      rcases hbr : c.branch b with ⟨p, n, el⟩
      rw [hbr] at hl
      cases el <;>
        simpa only [Branch.rename, Element.rename, Element.Law, hφ, hw, Option.map] using hl
    · rw [hf] at hl
      have hp := isPassive_of_flip hS b.isLt hf
      simp only [Mirror.image, ↓reduceIte, neg_mul, one_mul] at hl ⊢
      rcases hbr : c.branch b with ⟨p, n, el⟩
      rw [hbr] at hl hp
      cases el with
      | resistor R =>
        simp only [Element.Law, hφ] at hl ⊢
        linarith
      | capacitor C =>
        simp only [Element.Law, hφ] at hl ⊢
        convert hl.neg using 1
        · funext τ
          simp only [Pi.neg_apply]
          ring
        · ring
      | inductor L =>
        simp only [Element.Law, hφ] at hl ⊢
        convert hl.neg using 1
        · ring
      | _ => simp [Element.isPassive] at hp

/-- **Mode decomposition.** For a trajectory `z = (φ, i)` of a well-formed netlist with input
`u`, on any time set, and an accepted symmetry with action `P`: the even
part `(z + P z) / 2` solves the modified nodal equations with the symmetric part of the input,
and the odd part `(z - P z) / 2` solves the deviation equations (no constant sources) with the
antisymmetric part. -/
theorem IsTrajectoryOn.modes (hc : c.check = true) (hS : S.check c = true) {s : Set ℝ}
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} (h : c.IsTrajectoryOn u φ i s) :
    c.mna.IsSolutionOn (fun t => (2⁻¹ : ℝ) • (u t + S.mapInput (u t)))
        (fun t => (2⁻¹ : ℝ) • (Fin.append (φ t) (i t) +
          Fin.append (S.mapPotential (φ t)) (S.mapCurrent (i t)))) s ∧
      c.mna.deviation.IsSolutionOn (fun t => (2⁻¹ : ℝ) • (u t - S.mapInput (u t)))
        (fun t => (2⁻¹ : ℝ) • (Fin.append (φ t) (i t) -
          Fin.append (S.mapPotential (φ t)) (S.mapCurrent (i t)))) s := by
  have h₁ := h.isSolutionOn hc
  have h₂ := (h.mirror hS).isSolutionOn hc
  exact ⟨h₁.midpoint h₂, h₁.half_sub h₂⟩

end Netlist

end Cslib.Electrical
