/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistJoin
public import CslibFrontier.Languages.Electrical.NetlistText
public import CslibFrontier.Foundations.Data.List.IsSortedLT
public import CslibFrontier.Foundations.Data.List.SortBy

/-!
# Decompositions of a flat netlist into parts, and their checker

A **decomposition** (`Cslib.Electrical.Text.Decomposition`) of a netlist `N` read from text
(`Cslib.Electrical.Text.ParsedNetlist`) splits its branches among parts. Each part
(`Cslib.Electrical.Text.DecompositionPart`) is a `Cslib.Electrical.Part`, that is a netlist in
local names with an ordered list of terminals, a local-to-global node map and an input map, together
with a **branch map** sending each local branch to the position of a branch of `N`. Each probe of
`N` is assigned to a part, with the local probe that it renames to. The decomposition is
untrusted data, for instance from a partitioner; `Cslib.Electrical.Text.Decomposition.check N D`
checks it against `N`:

* **Shapes and renaming.** Each part's node, input and branch maps have one entry per local node,
  input port and branch; each part is well-formed (`Cslib.Electrical.Netlist.check`: its branches
  refer to local nodes `0, …, nodes` and existing local inputs, including the control nodes of
  `E` and `G`); its terminals are local nodes `1, …, nodes`; its node map sends every local node
  to a global node `1, …, N.nodes` (so `0` is sent to `0` and nothing else is), and is injective;
  its input map sends every port to an input of `N`. So no out-of-range local reference is
  silently renamed to the ground or to no input. Element values and kinds are carried unchanged
  by `Cslib.Electrical.Branch.rename`, which renames the terminals, the control nodes of `E` and
  `G` and the input ports.
* **Partition.** The renamed branches of the parts, at the positions given by the branch maps,
  are exactly the branches of `N`: each branch of `N` is the renaming of exactly one local
  branch.
* **Ports.** Every global node that is the image of nodes of two parts (or of two nodes of one
  part) is the image of a terminal in each of them; equivalently, the image of a non-terminal
  local node is the image of no other local node of any part.
* **Probes.** Each probe of `N` is the renaming of a well-formed probe of the part it is assigned
  to; in particular that part contains the probed nodes or branch.

A rejected decomposition is reported with a message: `Cslib.Electrical.Text.Decomposition.validate`
returns the first failure.

**Cost.** The partition and port checks sort, by the merge sort `List.sortBy` that the kernel
evaluates, the list of renamed branches by global position and the list of node uses by global
node, and then scan the sorted lists once; the injectivity check sorts each node map. The node
uses are read along the node maps, with each part's terminals sorted once and consumed in order.
Renaming reads the node and input maps, and the probe check reads the list of parts and the
branch maps (also for the bound on the branch of a current probe), through balanced trees
(`List.IndexTree`) built once, with a logarithmic number of steps per read. Each stage also walks
the list of parts, and the shape checks walk each part's maps and terminals. So the size that
the cost depends on is `s`, the number of parts plus the number of probes plus, summed over the
parts, the lengths of the node, input and branch maps and of the terminal lists. On an accepted
decomposition these lengths are the numbers of local nodes, input ports and branches of each
part, and the branch maps together have one entry per branch of `N`. Parts and input ports count
even when they contribute no branch or node: appending parts with no nodes, branches or terminals
to an accepted decomposition keeps it accepted and adds work to every stage, and so does a long
input map that no branch reads. On an accepted decomposition, `validate` takes `O(s log s)`
structural operations: steps over list and tree constructors, and comparisons and arithmetic on
natural numbers, each counted as one operation. To these add a positivity test of each local
resistance, capacitance and inductance (`Cslib.Electrical.Netlist.check`) and one comparison of
each renamed branch with the branch of `N`, both on rationals. A rejection stops at the first
failure, and then also builds its message, reading names of `N` by position.

This counts operations; it is not a bound on the kernel's running time. The kernel computes on
natural-number literals in binary, so an arithmetic step or comparison costs time growing with
the length of the numbers, and the time of a rational comparison depends on its numerals. The
count also takes each tree as built once, which in the kernel depends on its caching of
reductions, not on these definitions.

Only the fact that the sort returns a permutation of its input is used in the proofs: the scans
check the order they rely on themselves, so a wrong order can only cause a rejection.

**The exact-join theorem.** If `D.check N = true`, then the Kirchhoff trajectories of `N` are
exactly the joins of the parts (`Cslib.Electrical.IsJoinOn`), with the part trajectories the
restrictions of the global ones:

* `Cslib.Electrical.Text.Decomposition.isTrajectoryOn_iff_isJoinOn`: `(Φ, I)` is a trajectory of
  `N` if and only if the restrictions `(D.restrictPot Φ, D.restrictCur I)` form a join with
  global potentials `Φ`;
* `Cslib.Electrical.Text.Decomposition.isJoinOn_iff`: every join of the parts with global
  potentials `Φ` is the restriction of a trajectory `(Φ, I)` of `N`, and the restriction of
  currents is injective (`Cslib.Electrical.Text.Decomposition.restrictCur_injective`), so
  `I ↦ D.restrictCur I` is a bijection from the trajectories of `N` with potentials `Φ` to the
  joins with global potentials `Φ`;
* `Cslib.Electrical.Text.Decomposition.eval_probe`: each probe of `N` reads the same value as
  its local probe on the restriction to its part.

Each part's semantics is open at its terminals (`Cslib.Electrical.Netlist.IsOpenTrajectoryOn`),
its inputs are the global inputs at the images of its input ports, and node `0` is the shared
ground. The check involves no numbers beyond the equality of element values, and no certificate
of the parts: any well-posedness or stability of the parts or of their interconnection is a
separate matter.

## Main definitions

* `Cslib.Electrical.Text.DecompositionPart`, `Cslib.Electrical.Text.ProbeAssignment`,
  `Cslib.Electrical.Text.Decomposition`.
* `Cslib.Electrical.Text.Decomposition.validate`, `Cslib.Electrical.Text.Decomposition.check`.
* `Cslib.Electrical.Text.Decomposition.restrictPot`,
  `Cslib.Electrical.Text.Decomposition.restrictCur`.

## Main results

* `Cslib.Electrical.Text.Decomposition.isTrajectoryOn_iff_isJoinOn`.
* `Cslib.Electrical.Text.Decomposition.isJoinOn_iff`.
* `Cslib.Electrical.Text.Decomposition.restrictCur_injective`.
* `Cslib.Electrical.Text.Decomposition.eval_probe`.
* `Cslib.Electrical.Text.Decomposition.nodup_nodeMap_of_check`,
  `Cslib.Electrical.Text.Decomposition.netlist_check_of_check`,
  `Cslib.Electrical.Text.Decomposition.check_netlist_of_check`.
* The steps of the exact-join theorem, for joins with injected currents:
  `Cslib.Electrical.Text.Decomposition.terminalCurrent_eq_sum`,
  `Cslib.Electrical.Text.Decomposition.forall_law_iff`,
  `Cslib.Electrical.Text.Decomposition.restrictCur_surjective`,
  `Cslib.Electrical.Text.Decomposition.node_ne_zero_of_check`,
  `Cslib.Electrical.Text.Decomposition.node_ne_of_not_mem_terminals`,
  `Cslib.Electrical.Text.Decomposition.node_le_of_check`,
  `Cslib.Electrical.Text.Decomposition.terminal_range_of_check`.
-/

public section

open Finset

namespace Cslib.Electrical.Text

/-- A part of a decomposition: a `Cslib.Electrical.Part` and the position in the decomposed
netlist of the branch that each local branch renames to. -/
structure DecompositionPart extends Part where
  /-- The global position of each local branch, in order. -/
  branchMap : List ℕ

/-- The assignment of a probe of the decomposed netlist to a part: the part's position and the
local probe that renames to the probe. -/
structure ProbeAssignment where
  /-- The position of the part in `Decomposition.parts`. -/
  part : ℕ
  /-- The local probe, in the part's names. -/
  probe : Probe

/-- **A decomposition** of a netlist into parts: the parts, and one probe assignment per probe of
the netlist, in order. -/
structure Decomposition where
  /-- The parts. -/
  parts : List DecompositionPart
  /-- The assignment of each probe of the netlist to a part. -/
  probes : List ProbeAssignment

namespace Decomposition

/-! ### The checks

The helpers of `validate` are in the namespace `Decomposition.validate`. They are public only so
that the kernel can evaluate `validate` in importing modules. -/

namespace validate

/-- The text of a natural number. -/
@[expose] def numName (k : ℕ) : String := String.ofList (Nat.toDecimal k)

/-- The name of global node `g` of `N`. -/
@[expose] def nodeName (N : ParsedNetlist) (g : ℕ) : String :=
  if g = 0 then "0" else String.ofList (N.nodeNames.getD (g - 1) [])

/-- The name of the branch of `N` at position `j`. -/
@[expose] def branchName (N : ParsedNetlist) (j : ℕ) : String :=
  String.ofList (N.branchNames.getD j [])

/-- A part with its node, input and branch maps as trees (`List.IndexTree`), which the checks
read in a logarithmic number of steps. -/
structure Indexed where
  /-- The part. -/
  part : DecompositionPart
  /-- The node map. -/
  nodes : List.IndexTree ℕ
  /-- The input map. -/
  inputs : List.IndexTree ℕ
  /-- The branch map. -/
  branches : List.IndexTree ℕ

/-- The part with the trees of its maps. -/
@[expose] def Indexed.ofPart (P : DecompositionPart) : Indexed :=
  ⟨P, .ofList P.nodeMap, .ofList P.inputMap, .ofList P.branchMap⟩

/-- `Cslib.Electrical.Part.node`, read from the tree of the node map. -/
@[expose] def Indexed.node (x : Indexed) (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ k ≤ x.part.netlist.nodes then (x.nodes.get? (k - 1)).getD 0 else 0

/-- `Cslib.Electrical.Part.input`, read from the tree of the input map. -/
@[expose] def Indexed.input (x : Indexed) (o : Option ℕ) : Option ℕ :=
  o.bind fun k => if k < x.part.netlist.inputs then x.inputs.get? k else none

/-- `Cslib.Electrical.Probe.check` on the part's netlist, with the bound on a current probe's branch
read from the tree of the branch map, in a logarithmic number of steps: the branch map has one
entry per branch of a checked part. -/
@[expose] def Indexed.probeCheck (x : Indexed) : Probe → Bool
  | .voltage a b => a ≤ x.part.netlist.nodes && b ≤ x.part.netlist.nodes
  | .current l => (x.branches.get? l).isSome

private theorem Indexed.node_ofPart (P : DecompositionPart) :
    (Indexed.ofPart P).node = P.toPart.node := by
  funext k
  simp [Indexed.node, Indexed.ofPart, Part.node, List.getD_eq_getElem?_getD]

private theorem Indexed.input_ofPart (P : DecompositionPart) :
    (Indexed.ofPart P).input = P.toPart.input := by
  funext o
  simp [Indexed.input, Indexed.ofPart, Part.input]

private theorem Indexed.probeCheck_ofPart {P : DecompositionPart}
    (h : P.branchMap.length = P.netlist.branches.length) (pr : Probe) :
    (Indexed.ofPart P).probeCheck pr = pr.check P.netlist := by
  cases pr with
  | voltage => rfl
  | current l =>
    rw [Indexed.probeCheck, Indexed.ofPart, Probe.check, List.IndexTree.get?_ofList,
      Bool.eq_iff_iff, isSome_getElem?, decide_eq_true_eq, h]

/-- The shape and renaming checks of the part at position `p`, or the first failure. -/
@[expose] def checkPart (N : ParsedNetlist) (P : DecompositionPart) (p : ℕ) : Option String :=
  let msg := fun s => some ("part " ++ numName p ++ ": " ++ s)
  if P.nodeMap.length ≠ P.netlist.nodes then msg "node map of the wrong length"
  else if P.inputMap.length ≠ P.netlist.inputs then msg "input map of the wrong length"
  else if P.branchMap.length ≠ P.netlist.branches.length then msg "branch map of the wrong length"
  else if !P.netlist.check then
    msg "a branch refers to a missing local node or input, or has a nonpositive value"
  else if !P.terminals.all (fun k => k != 0 && k ≤ P.netlist.nodes) then
    msg "terminal out of range"
  else if !P.nodeMap.all (fun g => g != 0 && g ≤ N.netlist.nodes) then
    msg "node map sends a node to the ground or out of range"
  else if !P.inputMap.all (· < N.netlist.inputs) then
    msg "input map sends a port out of range"
  else if !(List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap).isSortedLT then
    msg "node map is not injective"
  else none

/-- The checks of the parts from position `p` on, or the first failure. -/
@[expose] def checkParts (N : ParsedNetlist) : ℕ → List DecompositionPart → Option String
  | _, [] => none
  | p, P :: Ps => (checkPart N P p).or (checkParts N (p + 1) Ps)

/-- The renamed branches of the parts, each with its global position. -/
@[expose] def branchEntries (D : Decomposition) : List (ℕ × Branch) :=
  D.parts.flatMap fun P =>
    let x := Indexed.ofPart P
    P.branchMap.zip (P.netlist.branches.map (Branch.rename x.node x.input))

private theorem branchEntries_eq (D : Decomposition) : branchEntries D =
    D.parts.flatMap fun P =>
      P.branchMap.zip (P.netlist.branches.map (Branch.rename P.toPart.node P.toPart.input)) := by
  simp only [branchEntries, Indexed.node_ofPart, Indexed.input_ofPart]

/-- Comparing the renamed branches, sorted by global position, with the branches of `N` from
position `j` on. -/
@[expose] def scanBranches (N : ParsedNetlist) :
    ℕ → List (ℕ × Branch) → List Branch → Option String
  | _, [], [] => none
  | j, [], _ :: _ => some ("missing branch " ++ branchName N j)
  | j, e :: es, bs =>
    if e.1 < j then some ("duplicated branch " ++ branchName N e.1)
    else if j < e.1 then some ("missing branch " ++ branchName N j)
    else match bs with
      | [] => some ("branch position out of range: " ++ numName e.1)
      | b :: bs =>
        if e.2 = b then scanBranches N (j + 1) es bs
        else some ("renamed branch differs from the netlist: " ++ branchName N j)

/-- The partition check. -/
@[expose] def checkBranches (N : ParsedNetlist) (D : Decomposition) : Option String :=
  scanBranches N 0 (List.sortBy (fun a b => decide (a.1 ≤ b.1)) (branchEntries D))
    N.netlist.branches

/-- A use of a global node by a part: the global node, the part's position, the local node and
whether it is a terminal of the part. -/
structure NodeUse where
  /-- The global node. -/
  global : ℕ
  /-- The position of the part. -/
  part : ℕ
  /-- The local node. -/
  node : ℕ
  /-- Whether the local node is a terminal of the part. -/
  terminal : Bool
  deriving @[expose] DecidableEq

/-- The uses of the global nodes `gs` by the local nodes `k, k + 1, …` of the part at position
`p`, with the part's terminals `ts` in increasing order: the terminals below `k` are dropped as
`k` grows, so the flags cost one pass over `ts`. -/
@[expose] def usesFrom (p : ℕ) : List ℕ → ℕ → List ℕ → List NodeUse
  | _, _, [] => []
  | ts, k, g :: gs =>
    let ts' := ts.dropWhile fun t => decide (t < k)
    ⟨g, p, k, ts'.head? == some k⟩ :: usesFrom p ts' (k + 1) gs

/-- The uses of global nodes by the local nodes `1, …, nodes` of the parts, read along the node
maps. -/
@[expose] def nodeUses (D : Decomposition) : List NodeUse :=
  D.parts.zipIdx.flatMap fun x =>
    usesFrom x.2 (List.sortBy (fun a b => decide (a ≤ b)) x.1.terminals) 1 x.1.nodeMap

/-- The scan of the node uses sorted by global node: neighbours are in order, and neighbours with
the same global node are terminals. -/
@[expose] def scanPorts (N : ParsedNetlist) : List NodeUse → Option String
  | a :: b :: l =>
    if b.global < a.global then some "node uses out of order"
    else if a.global = b.global then
      if !a.terminal && !b.terminal then
        some ("non-terminal node used by two parts: " ++ nodeName N a.global)
      else if !a.terminal then
        some ("shared node " ++ nodeName N a.global ++ " is not a terminal of part " ++
          numName a.part)
      else if !b.terminal then
        some ("shared node " ++ nodeName N a.global ++ " is not a terminal of part " ++
          numName b.part)
      else scanPorts N (b :: l)
    else scanPorts N (b :: l)
  | _ => none

/-- The port check. -/
@[expose] def checkPorts (N : ParsedNetlist) (D : Decomposition) : Option String :=
  scanPorts N (List.sortBy (fun a b => decide (a.global ≤ b.global)) (nodeUses D))

/-- The probe of a part renamed into global names: its nodes by the node map, its branch by the
branch map. -/
@[expose] def renameProbe (x : Indexed) : Probe → Probe
  | .voltage a b => .voltage (x.node a) (x.node b)
  | .current l => .current ((x.branches.get? l).getD 0)

/-- The probe check, from probe `j` on, with the parts in a tree. -/
@[expose] def scanProbes (parts : List.IndexTree Indexed) : ℕ → List ProbeAssignment →
    List Probe → Option String
  | _, [], [] => none
  | j, a :: as, q :: qs =>
    match parts.get? a.part with
    | none => some ("probe " ++ numName j ++ ": no part " ++ numName a.part)
    | some x =>
      if x.probeCheck a.probe && renameProbe x a.probe == q then
        scanProbes parts (j + 1) as qs
      else some ("probe " ++ numName j ++ " is not in part " ++ numName a.part)
  | _, _, _ => some "one probe assignment per probe is needed"

end validate

open validate in
/-- **The decomposition checker, with messages**: `none` if `D` is accepted for `N`, and otherwise
the first failure, checking the parts' shapes and renamings, the partition of the branches, the
ports and the probes in this order. -/
@[expose] def validate (N : ParsedNetlist) (D : Decomposition) : Option String :=
  (checkParts N 0 D.parts).or <| (checkBranches N D).or <| (checkPorts N D).or <|
    scanProbes (.ofList (D.parts.map Indexed.ofPart)) 0 D.probes N.probes

/-- **The decomposition checker**: whether `validate` accepts `D` for `N`. -/
@[expose] def check (N : ParsedNetlist) (D : Decomposition) : Bool := (validate N D).isNone

/-! ### Restrictions of global trajectories to the parts -/

/-- The part at position `p`. -/
@[expose] def part (D : Decomposition) (p : Fin D.parts.length) : Part := (D.parts.get p).toPart

/-- The potentials of part `p`: the global potentials `Φ` at the images of its nodes. -/
@[expose] noncomputable def restrictPot (D : Decomposition) {n : ℕ} (Φ : ℝ → Fin n → ℝ)
    (p : Fin D.parts.length) (t : ℝ) (k : Fin (D.part p).netlist.nodes) : ℝ :=
  potential (Φ t) ((D.part p).node ((k : ℕ) + 1))

/-- The branch currents of part `p`: the global currents `I` at the positions given by its branch
map (`0` beyond the global branches, which a checked decomposition excludes). -/
@[expose] noncomputable def restrictCur (D : Decomposition) {nb : ℕ} (I : ℝ → Fin nb → ℝ)
    (p : Fin D.parts.length) (t : ℝ) (l : Fin (D.part p).netlist.branches.length) : ℝ :=
  if h : (D.parts.get p).branchMap.getD l 0 < nb then I t ⟨_, h⟩ else 0

/-! ### What the checks establish -/

section Soundness

open validate

variable {N : ParsedNetlist} {D : Decomposition}

private theorem checkPart_eq_none {P : DecompositionPart} {p : ℕ} (h : checkPart N P p = none) :
    P.nodeMap.length = P.netlist.nodes ∧ P.branchMap.length = P.netlist.branches.length ∧
      P.netlist.check = true ∧ (∀ g ∈ P.nodeMap, g ≠ 0 ∧ g ≤ N.netlist.nodes) ∧
      (∀ g ∈ P.inputMap, g < N.netlist.inputs) ∧
      (List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap).isSortedLT = true ∧
      ∀ k ∈ P.terminals, k ≠ 0 ∧ k ≤ P.netlist.nodes := by
  unfold checkPart at h
  simp only at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [not_not, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at h₁ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨h₁, h₃, h₄, h₆, h₇, h₈, h₅⟩

private theorem checkParts_eq_none :
    ∀ {p : ℕ} {Ps : List DecompositionPart}, checkParts N p Ps = none →
      ∀ P ∈ Ps, ∃ q, checkPart N P q = none
  | _, [], _ => by simp
  | p, P :: Ps, h => by
    rw [checkParts, Option.or_eq_none_iff] at h
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨p, h.1⟩
    · exact checkParts_eq_none h.2 Q hQ

private theorem scanBranches_eq_none :
    ∀ {j : ℕ} {es : List (ℕ × Branch)} {bs : List Branch}, scanBranches N j es bs = none →
      es = (List.range' j bs.length).zip bs
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp [scanBranches] at h
  | j, e :: es, bs, h => by
    unfold scanBranches at h
    split_ifs at h with h₁ h₂
    rcases bs with _ | ⟨b, bs⟩
    · simp at h
    · simp only at h
      split_ifs at h with h₃
      rw [scanBranches_eq_none h, List.length_cons, List.range'_succ, List.zip_cons_cons, ← h₃]
      congr
      ext
      · simp only; omega
      · simp

private theorem scanPorts_cons_cons {a b : NodeUse} {l : List NodeUse}
    (h : scanPorts N (a :: b :: l) = none) :
    a.global ≤ b.global ∧ (a.global = b.global → a.terminal = true ∧ b.terminal = true) ∧
      scanPorts N (b :: l) = none := by
  unfold scanPorts at h
  by_cases h₁ : b.global < a.global
  · simp only [h₁, ↓reduceIte, reduceCtorEq] at h
  simp only [h₁, ↓reduceIte] at h
  by_cases h₂ : a.global = b.global
  · simp only [h₂, ↓reduceIte] at h
    cases ha : a.terminal <;> cases hb : b.terminal
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp [ha, hb] at h
    · simp only [ha, hb, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨by omega, fun _ => ⟨rfl, rfl⟩, h⟩
  · simp only [h₂, ↓reduceIte] at h
    exact ⟨by omega, fun h' => absurd h' h₂, h⟩

/-- An accepted port scan: in order, and distinct uses of the same global node are terminals. -/
private theorem scanPorts_sound : ∀ {L : List NodeUse}, scanPorts N L = none →
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x.global = y.global → x.terminal = true) ∧
      ∀ a, L.head? = some a → ∀ y ∈ L, a.global ≤ y.global
  | [], _ => ⟨by simp, by simp⟩
  | [a], _ => ⟨by simp_all, by simp_all⟩
  | a :: b :: l, h => by
    obtain ⟨hab, ht, hr⟩ := scanPorts_cons_cons h
    obtain ⟨ihp, ihh⟩ := scanPorts_sound hr
    have hb := ihh b rfl
    refine ⟨fun x hx y hy hxy hg => ?_, fun a' ha' y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx'
      · have hy' : y ∈ b :: l := (List.mem_cons.1 hy).resolve_left (Ne.symm hxy)
        exact (ht (le_antisymm hab (hg ▸ hb y hy'))).1
      · rcases List.mem_cons.1 hy with rfl | hy'
        · have hab' : y.global = b.global := le_antisymm hab (hg ▸ hb x hx')
          by_cases hxb : x = b
          · exact hxb ▸ (ht hab').2
          · exact ihp x hx' b List.mem_cons_self hxb (by omega)
        · exact ihp x hx' y hy' hxy hg
    · simp only [List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact le_rfl
      · exact hab.trans (hb y hy')

private theorem scanProbes_eq_none {parts : List.IndexTree Indexed} :
    ∀ {j : ℕ} {as : List ProbeAssignment} {qs : List Probe}, scanProbes parts j as qs = none →
      ∀ a q, (a, q) ∈ as.zip qs → ∃ x, parts.get? a.part = some x ∧
        x.probeCheck a.probe = true ∧ renameProbe x a.probe = q
  | _, [], _, _ => by simp
  | _, _ :: _, [], _ => by simp
  | j, a :: as, q :: qs, h => by
    unfold scanProbes at h
    split at h
    · cases h
    · rename_i P hP
      split_ifs at h with hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      intro a' q' hm
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨P, hP, hc⟩
      · exact scanProbes_eq_none h a' q' hm

/-- Each local node has a use, flagged as a terminal only if it is one. -/
private theorem mem_usesFrom (p : ℕ) : ∀ (gs ts : List ℕ) (k i : ℕ) (hi : i < gs.length),
    ∃ b, (⟨gs[i], p, k + i, b⟩ : NodeUse) ∈ usesFrom p ts k gs ∧ (b = true → k + i ∈ ts)
  | [], _, _, _, hi => absurd hi (by simp)
  | g :: gs, ts, k, 0, _ => by
    refine ⟨_, by simp only [usesFrom, List.getElem_cons_zero, Nat.add_zero]; exact
      List.mem_cons_self, fun hb => ?_⟩
    simp only [beq_iff_eq, Nat.add_zero] at hb ⊢
    exact (List.dropWhile_sublist _).subset (List.mem_of_mem_head? hb)
  | g :: gs, ts, k, i + 1, hi => by
    obtain ⟨b, hm, hb⟩ := mem_usesFrom p gs (ts.dropWhile fun t => decide (t < k)) (k + 1) i
      (by simpa using hi)
    have e : k + (i + 1) = k + 1 + i := by omega
    refine ⟨b, ?_, fun h => ?_⟩
    · rw [usesFrom, e]
      exact List.mem_cons_of_mem _ hm
    · rw [e]
      exact (List.dropWhile_sublist _).subset (hb h)

/-- Facts that a checked decomposition establishes. -/
private structure Facts (N : ParsedNetlist) (D : Decomposition) : Prop where
  nodeMap_length : ∀ P ∈ D.parts, P.nodeMap.length = P.netlist.nodes
  branchMap_length : ∀ P ∈ D.parts, P.branchMap.length = P.netlist.branches.length
  netlist_check : ∀ P ∈ D.parts, P.netlist.check = true
  nodeMap_range : ∀ P ∈ D.parts, ∀ g ∈ P.nodeMap, g ≠ 0 ∧ g ≤ N.netlist.nodes
  inputMap_range : ∀ P ∈ D.parts, ∀ g ∈ P.inputMap, g < N.netlist.inputs
  sorted : ∀ P ∈ D.parts, (List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap).isSortedLT = true
  branches : (branchEntries D).Perm
    ((List.range N.netlist.branches.length).zip N.netlist.branches)
  ports : ∀ x ∈ nodeUses D, ∀ y ∈ nodeUses D, x ≠ y → x.global = y.global → x.terminal = true
  probes : ∀ a q, (a, q) ∈ D.probes.zip N.probes → ∃ P, D.parts[a.part]? = some P ∧
    a.probe.check P.netlist = true ∧ renameProbe (Indexed.ofPart P) a.probe = q
  terminals_range : ∀ P ∈ D.parts, ∀ k ∈ P.terminals, k ≠ 0 ∧ k ≤ P.netlist.nodes

private theorem facts (h : D.check N = true) : Facts N D := by
  rw [check, Option.isNone_iff_eq_none, validate] at h
  simp only [Option.or_eq_none_iff] at h
  obtain ⟨hp, hb, hP, hpr⟩ := h
  have hp' := fun P hP => (checkParts_eq_none hp P hP).elim fun _ h => checkPart_eq_none h
  have hports := (scanPorts_sound hP).1
  have hperm := List.perm_sortBy (fun a b : NodeUse => decide (a.global ≤ b.global)) (nodeUses D)
  refine ⟨fun P hP => (hp' P hP).1, fun P hP => (hp' P hP).2.1, fun P hP => (hp' P hP).2.2.1,
    fun P hP => (hp' P hP).2.2.2.1, fun P hP => (hp' P hP).2.2.2.2.1,
    fun P hP => (hp' P hP).2.2.2.2.2.1, ?_,
    fun x hx y hy => hports x (hperm.mem_iff.2 hx) y (hperm.mem_iff.2 hy), fun a q hq => ?_,
    fun P hP => (hp' P hP).2.2.2.2.2.2⟩
  · have := scanBranches_eq_none hb
    rw [← List.range_eq_range'] at this
    exact this ▸ (List.perm_sortBy _ _).symm
  · obtain ⟨x, hx, hc, hr⟩ := scanProbes_eq_none hpr a q hq
    rw [List.IndexTree.get?_ofList, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨P, hP, rfl⟩ := hx
    rw [Indexed.probeCheck_ofPart (hp' P (List.mem_of_getElem? hP)).2.1] at hc
    exact ⟨P, hP, hc, hr⟩

/-- **The node maps of a checked decomposition are injective.** -/
theorem nodup_nodeMap_of_check (h : D.check N = true) : ∀ P ∈ D.parts, P.nodeMap.Nodup :=
  fun P hP => (List.perm_sortBy _ P.nodeMap).nodup_iff.1
    ((List.isSortedLT_iff _).1 ((facts h).sorted P hP)).nodup

/-- **The parts of a checked decomposition are well-formed** (`Cslib.Electrical.Netlist.check`:
their branches refer to existing local nodes and inputs and have supported values), and their
input maps send every input port to an input of the netlist. -/
theorem netlist_check_of_check (h : D.check N = true) :
    ∀ P ∈ D.parts, P.netlist.check = true ∧ ∀ g ∈ P.inputMap, g < N.netlist.inputs :=
  fun P hP => ⟨(facts h).netlist_check P hP, (facts h).inputMap_range P hP⟩

private theorem Facts.branch_eq (hF : Facts N D) (p : Fin D.parts.length)
    (l : Fin (D.part p).netlist.branches.length) :
    ∃ h : (D.parts.get p).branchMap.getD l 0 < N.netlist.branches.length,
      N.netlist.branches.get ⟨_, h⟩ =
        ((D.part p).netlist.branches.get l).rename (D.part p).node (D.part p).input := by
  have hP : D.parts[(p : ℕ)] ∈ D.parts := List.getElem_mem _
  have hl : (l : ℕ) < D.parts[(p : ℕ)].branchMap.length := by
    rw [hF.branchMap_length _ hP]; exact l.isLt
  have hl' : (l : ℕ) < D.parts[(p : ℕ)].netlist.branches.length := l.isLt
  have hm : ((D.parts.get p).branchMap.getD l 0,
      ((D.part p).netlist.branches.get l).rename (D.part p).node (D.part p).input) ∈
        branchEntries D := by
    rw [branchEntries_eq]
    refine List.mem_flatMap.2 ⟨D.parts[(p : ℕ)], hP, ?_⟩
    refine List.mem_iff_getElem.2 ⟨l, by simp [hl, hl'], ?_⟩
    simp only [part, List.get_eq_getElem, List.getElem_zip, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, Prod.mk.injEq,
      true_and]
    rfl
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (hF.branches.mem_iff.1 hm)
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨by simpa using hi, by simpa using he⟩

private theorem Facts.surj (hF : Facts N D) (j : Fin N.netlist.branches.length) :
    ∃ p : Fin D.parts.length, ∃ l : Fin (D.part p).netlist.branches.length,
      (D.parts.get p).branchMap.getD l 0 = j := by
  have hm : ((j : ℕ), N.netlist.branches.get j) ∈
      (List.range N.netlist.branches.length).zip N.netlist.branches :=
    List.mem_iff_getElem.2 ⟨j, by simp, by simp [List.getElem_zip]⟩
  have hm' := hF.branches.mem_iff.2 hm
  rw [branchEntries_eq] at hm'
  obtain ⟨P, hP, hz⟩ := List.mem_flatMap.1 hm'
  obtain ⟨l, hl, hlj⟩ := List.mem_iff_getElem.1 (List.of_mem_zip hz).1
  obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hP
  refine ⟨p, ⟨l, ?_⟩, ?_⟩
  · change l < (D.parts.get p).netlist.branches.length
    rw [← hF.branchMap_length _ (List.get_mem _ _)]; exact hl
  · simp only [List.get_eq_getElem] at hl hlj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, hlj]

private theorem Facts.card (hF : Facts N D) :
    ∑ p : Fin D.parts.length, (D.part p).netlist.branches.length =
      N.netlist.branches.length := by
  have h₁ := hF.branches.length_eq
  rw [List.length_zip, List.length_range, min_self, branchEntries_eq, List.length_flatMap] at h₁
  rw [← h₁, List.map_congr_left (g := fun P => P.netlist.branches.length) fun P hP => by
    simp [hF.branchMap_length P hP]]
  simp only [part, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

private theorem node_eq (p : Fin D.parts.length) (k : Fin (D.part p).netlist.nodes)
    (hk : (k : ℕ) < D.parts[(p : ℕ)].nodeMap.length) :
    (D.part p).node ((k : ℕ) + 1) = D.parts[(p : ℕ)].nodeMap[(k : ℕ)] := by
  unfold Part.node
  split_ifs with hc
  · simp [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  · exact absurd ⟨by omega, by have := k.isLt; omega⟩ hc

private theorem Facts.nodeMap_length' (hF : Facts N D) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) : (k : ℕ) < D.parts[(p : ℕ)].nodeMap.length := by
  rw [hF.nodeMap_length _ (List.getElem_mem _)]; exact k.isLt

private theorem Facts.node_range (hF : Facts N D) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) :
    (D.part p).node ((k : ℕ) + 1) ≠ 0 ∧ (D.part p).node ((k : ℕ) + 1) ≤ N.netlist.nodes := by
  rw [node_eq p k (hF.nodeMap_length' p k)]
  exact hF.nodeMap_range _ (List.getElem_mem _) _ (List.getElem_mem _)

/-- The global position of each local branch. -/
private def Facts.glob (hF : Facts N D)
    (x : Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) :
    Fin N.netlist.branches.length :=
  ⟨_, (hF.branch_eq x.fst x.snd).1⟩

private theorem Facts.get_glob (hF : Facts N D)
    (x : Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) :
    N.netlist.branches.get (hF.glob x) = ((D.part x.1).netlist.branches.get x.2).rename
      (D.part x.1).node (D.part x.1).input :=
  (hF.branch_eq x.fst x.snd).2

/-- The local branches of the parts are in bijection with the branches of the netlist. -/
private noncomputable def Facts.equiv (hF : Facts N D) :
    (Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) ≃
      Fin N.netlist.branches.length :=
  Equiv.ofBijective hF.glob ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun j => (hF.surj j).elim fun p ⟨l, hl⟩ => ⟨⟨p, l⟩, Fin.ext hl⟩,
      by simp [Fintype.card_sigma, hF.card]⟩)

private theorem Facts.restrictCur_eq (hF : Facts N D) (I : ℝ → Fin N.netlist.branches.length → ℝ)
    (p : Fin D.parts.length) (t : ℝ) (l : Fin (D.part p).netlist.branches.length) :
    D.restrictCur I p t l = I t (hF.glob ⟨p, l⟩) := by
  unfold restrictCur Facts.glob
  split_ifs with hc
  · rfl
  · exact absurd (hF.branch_eq p l).1 hc

/-- The KCL sum of the netlist at a non-ground node is the sum of the terminal currents of the
parts at the local nodes sent there. -/
private theorem Facts.kcl_sum (hF : Facts N D) (I : ℝ → Fin N.netlist.branches.length → ℝ) (t : ℝ)
    (g : Fin N.netlist.nodes) :
    ∑ j, ((N.netlist.branches.get j).incidence ((g : ℕ) + 1) : ℝ) * I t j =
      ∑ p, ∑ k ∈ univ.filter (fun k : Fin (D.part p).netlist.nodes =>
          (D.part p).node ((k : ℕ) + 1) = (g : ℕ) + 1),
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) := by
  rw [← hF.equiv.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [← Part.sum_incidence_rename _ _ (Nat.add_one_ne_zero _)]
  refine sum_congr rfl fun l _ => ?_
  rw [hF.restrictCur_eq]
  change ((N.netlist.branches.get (hF.glob ⟨p, l⟩)).incidence _ : ℝ) * _ = _
  rw [hF.get_glob]
  rfl

private theorem Facts.law_iff (hF : Facts N D) {u : ℝ → Fin N.netlist.inputs → ℝ}
    {Φ : ℝ → Fin N.netlist.nodes → ℝ}
    (I : ℝ → Fin N.netlist.branches.length → ℝ) (s : Set ℝ) (t : ℝ) (p : Fin D.parts.length)
    (l : Fin (D.part p).netlist.branches.length) :
    (N.netlist.branches.get (hF.glob ⟨p, l⟩)).elem.Law
        (fun τ => potential (Φ τ) (N.netlist.branches.get (hF.glob ⟨p, l⟩)).pos -
          potential (Φ τ) (N.netlist.branches.get (hF.glob ⟨p, l⟩)).neg)
        (fun τ => I τ (hF.glob ⟨p, l⟩)) Φ u s t ↔
      ((D.part p).netlist.branches.get l).elem.Law
        (fun τ => potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).pos -
          potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).neg)
        (fun τ => D.restrictCur I p τ l) (D.restrictPot Φ p) ((D.part p).inputSignal u) s t := by
  simp only [hF.restrictCur_eq, hF.get_glob]
  exact Part.law_rename_iff _ (fun _ _ => rfl) u _ _ s t

/-- Distinct local nodes of the parts have distinct images, unless both are terminals. -/
private theorem Facts.port (hF : Facts N D) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes}
    {k' : Fin (D.part q).netlist.nodes} (hk : (k : ℕ) + 1 ∉ (D.part p).terminals)
    (hne : ¬ (p = q ∧ (k : ℕ) = k')) :
    (D.part q).node ((k' : ℕ) + 1) ≠ (D.part p).node ((k : ℕ) + 1) := by
  have mem : ∀ (r : Fin D.parts.length) (j : Fin (D.part r).netlist.nodes), ∃ b,
      (⟨(D.part r).node ((j : ℕ) + 1), r, (j : ℕ) + 1, b⟩ : NodeUse) ∈ nodeUses D ∧
        (b = true → (j : ℕ) + 1 ∈ (D.part r).terminals) := by
    intro r j
    obtain ⟨b, hm, hb⟩ := mem_usesFrom r D.parts[(r : ℕ)].nodeMap
      (List.sortBy (fun a b => decide (a ≤ b)) D.parts[(r : ℕ)].terminals) 1 j
      (hF.nodeMap_length' r j)
    refine ⟨b, List.mem_flatMap.2 ⟨(D.parts.get r, r), ?_, ?_⟩, fun h => ?_⟩
    · simp [List.mem_zipIdx_iff_getElem?]
    · rw [node_eq r j (hF.nodeMap_length' r j), Nat.add_comm]
      exact hm
    · rw [Nat.add_comm]
      exact (List.perm_sortBy _ _).mem_iff.1 (hb h)
  intro he
  obtain ⟨b, hmb, hb⟩ := mem p k
  obtain ⟨b', hmb', -⟩ := mem q k'
  have := hF.ports _ hmb _ hmb' (fun h => hne ?_) he.symm
  · exact hk (hb this)
  · simp only [NodeUse.mk.injEq] at h
    obtain ⟨-, hpq, hkk, -⟩ := h
    exact ⟨Fin.ext hpq, by omega⟩


/-! ### The exact-join theorem -/

variable {u : ℝ → Fin N.netlist.inputs → ℝ} {Φ : ℝ → Fin N.netlist.nodes → ℝ} {s : Set ℝ}

/-- **A checked decomposition is a join (restriction form).** If `D.check N = true`, then node
potentials `Φ` and branch currents `I` form a Kirchhoff trajectory of `N` exactly when their
restrictions to the parts form a join of the parts at their terminals, with global potentials
`Φ`. -/
theorem isTrajectoryOn_iff_isJoinOn (h : D.check N = true)
    {I : ℝ → Fin N.netlist.branches.length → ℝ} :
    N.netlist.IsTrajectoryOn u Φ I s ↔
      IsJoinOn D.part N.netlist.nodes u Φ (D.restrictPot Φ) (D.restrictCur I) s := by
  have hF := facts h
  constructor
  · intro hN
    have hkcl : ∀ t ∈ s, ∀ p (k : Fin (D.part p).netlist.nodes),
        (k : ℕ) + 1 ∉ (D.part p).terminals →
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) = 0 := by
      intro t ht p k hk
      obtain ⟨h0, hn⟩ := hF.node_range p k
      have hk0 := hN.kcl t ht ⟨(D.part p).node ((k : ℕ) + 1) - 1, by omega⟩
      have e : (((D.part p).node ((k : ℕ) + 1) - 1 : ℕ) + 1) = (D.part p).node ((k : ℕ) + 1) :=
        by omega
      rw [hF.kcl_sum] at hk0
      simp only [e] at hk0
      rw [sum_eq_single p] at hk0
      · rwa [sum_eq_single_of_mem k (by simp)] at hk0
        intro k' hk' hne
        exact absurd (mem_filter.1 hk').2 (hF.port hk fun h => hne (Fin.ext h.2.symm))
      · intro q _ hq
        refine sum_eq_zero fun k' hk' => absurd (mem_filter.1 hk').2 (hF.port hk ?_)
        exact fun h => hq h.1.symm
      · simp
    have hpart : ∀ p, (D.part p).netlist.IsOpenTrajectoryOn (D.part p).terminals
        ((D.part p).inputSignal u) (D.restrictPot Φ p) (D.restrictCur I p) s :=
      fun p => ⟨fun t ht k hk => hkcl t ht p k hk,
        fun t ht l => (hF.law_iff I s t p l).1 (hN.law t ht _)⟩
    refine ⟨hpart, fun _ _ _ => rfl, fun t ht g => ?_⟩
    have := hN.kcl t ht g
    rw [hF.kcl_sum] at this
    rw [← this]
    exact sum_congr rfl fun p _ => ((hpart p).sum_terminalCurrent_filter ht _).symm
  · intro hJ
    refine ⟨fun t ht g => ?_, fun t ht j => ?_⟩
    · rw [hF.kcl_sum, ← hJ.kcl t ht g]
      exact sum_congr rfl fun p _ => (hJ.part p).sum_terminalCurrent_filter ht _
    · obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
      exact (hF.law_iff I s t p l).2 ((hJ.part p).law t ht l)

/-- **The restriction of currents is injective** for a checked decomposition: every branch of
the netlist is a branch of some part. -/
theorem restrictCur_injective (h : D.check N = true) :
    Function.Injective (D.restrictCur (nb := N.netlist.branches.length)) := by
  have hF := facts h
  intro I J hIJ
  funext t j
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  have := congrFun (congrFun (congrFun hIJ p) t) l
  rwa [hF.restrictCur_eq, hF.restrictCur_eq] at this

/-- **A checked decomposition is a join (exact form).** If `D.check N = true`, then the joins of
the parts at their terminals with global potentials `Φ` are exactly the restrictions of the
Kirchhoff trajectories of `N` with potentials `Φ`. With `restrictCur_injective`, the restriction
is a bijection between the two. -/
theorem isJoinOn_iff (h : D.check N = true)
    {φ : ∀ p, ℝ → Fin (D.part p).netlist.nodes → ℝ}
    {i : ∀ p, ℝ → Fin (D.part p).netlist.branches.length → ℝ} :
    IsJoinOn D.part N.netlist.nodes u Φ φ i s ↔
      ∃ I, N.netlist.IsTrajectoryOn u Φ I s ∧ φ = D.restrictPot Φ ∧ i = D.restrictCur I := by
  have hF := facts h
  constructor
  · intro hJ
    have hφ : φ = D.restrictPot Φ := funext fun p => funext fun t => funext fun k =>
      hJ.potential_eq p t k
    have hi : i = D.restrictCur (fun t j => i (hF.equiv.symm j).1 t (hF.equiv.symm j).2) := by
      funext p t l
      rw [hF.restrictCur_eq, show hF.glob ⟨p, l⟩ = hF.equiv ⟨p, l⟩ from rfl,
        hF.equiv.symm_apply_apply]
    refine ⟨_, (isTrajectoryOn_iff_isJoinOn h).2 ?_, hφ, hi⟩
    rwa [← hφ, ← hi]
  · rintro ⟨I, hI, rfl, rfl⟩
    exact (isTrajectoryOn_iff_isJoinOn h).1 hI

/-- **Probes are read in their parts.** If `D.check N = true`, each probe `q` of `N`, with its
assignment `a`, reads on a global trajectory the value that the local probe `a.probe` reads on
the restriction to part `a.part`. -/
theorem eval_probe (h : D.check N = true) {a : ProbeAssignment} {q : Probe}
    (hq : (a, q) ∈ D.probes.zip N.probes) :
    ∃ hp : a.part < D.parts.length, ∀ (I : ℝ → Fin N.netlist.branches.length → ℝ) (t : ℝ),
      q.eval (Φ t) (I t) =
        a.probe.eval (D.restrictPot Φ ⟨a.part, hp⟩ t) (D.restrictCur I ⟨a.part, hp⟩ t) := by
  obtain ⟨P, hP, hc, rfl⟩ := (facts h).probes a q hq
  obtain ⟨hp, hPe⟩ := List.getElem?_eq_some_iff.1 hP
  refine ⟨hp, fun I t => ?_⟩
  have hpart : D.part ⟨a.part, hp⟩ = P.toPart := by simp [part, hPe]
  rcases a with ⟨r, x | l⟩
  · simp only [renameProbe, Probe.eval, Indexed.node_ofPart]
    have e := fun y => Part.potential_eq (D.part ⟨r, hp⟩) (φ := D.restrictPot Φ ⟨r, hp⟩ t)
      (Φ := Φ t) (fun _ => rfl) y
    rw [e, e, hpart]
  · simp only [Probe.check] at hc
    have hl : l < (D.part ⟨r, hp⟩).netlist.branches.length := by
      rw [hpart]; simpa using hc
    simp only [renameProbe, Probe.eval, hl, restrictCur]
    simp [hPe, Indexed.ofPart, List.getD_eq_getElem?_getD]

/-! ### The pieces of the exact-join theorem

These are the steps of `isTrajectoryOn_iff_isJoinOn`, stated separately so that joins with
currents injected at the global nodes (the ports of `CslibFrontier.Languages.Electrical.PortWiring`)
can use them. -/

/-- **The current leaving a global node is the sum of the parts' terminal currents** at the
local nodes sent there, for a checked decomposition and any global branch currents `I`. -/
theorem terminalCurrent_eq_sum (h : D.check N = true) (I : ℝ → Fin N.netlist.branches.length → ℝ)
    (t : ℝ) (g : Fin N.netlist.nodes) :
    N.netlist.terminalCurrent (I t) ((g : ℕ) + 1) =
      ∑ p, ∑ k ∈ univ.filter (fun k : Fin (D.part p).netlist.nodes =>
          (D.part p).node ((k : ℕ) + 1) = (g : ℕ) + 1),
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) :=
  (facts h).kcl_sum I t g

/-- **Element laws hold globally exactly when they hold in the parts**, for a checked
decomposition, with the parts' potentials and currents the restrictions of the global ones. -/
theorem forall_law_iff (h : D.check N = true) (I : ℝ → Fin N.netlist.branches.length → ℝ)
    (t : ℝ) :
    (∀ j, (N.netlist.branches.get j).elem.Law
        (fun τ => potential (Φ τ) (N.netlist.branches.get j).pos -
          potential (Φ τ) (N.netlist.branches.get j).neg) (fun τ => I τ j) Φ u s t) ↔
      ∀ p l, ((D.part p).netlist.branches.get l).elem.Law
        (fun τ => potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).pos -
          potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).neg)
        (fun τ => D.restrictCur I p τ l) (D.restrictPot Φ p) ((D.part p).inputSignal u) s t := by
  have hF := facts h
  refine ⟨fun hN p l => (hF.law_iff I s t p l).1 (hN _), fun hP j => ?_⟩
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  exact (hF.law_iff I s t p l).2 (hP p l)

/-- **Every family of part currents is a restriction** of global currents, for a checked
decomposition: with `restrictCur_injective`, `restrictCur` is a bijection. -/
theorem restrictCur_surjective (h : D.check N = true) :
    Function.Surjective (D.restrictCur (nb := N.netlist.branches.length)) := by
  have hF := facts h
  intro i
  refine ⟨fun t j => i (hF.equiv.symm j).1 t (hF.equiv.symm j).2, ?_⟩
  funext p t l
  rw [hF.restrictCur_eq, show hF.glob ⟨p, l⟩ = hF.equiv ⟨p, l⟩ from rfl,
    hF.equiv.symm_apply_apply]

/-- In a checked decomposition, every local node of a part is sent to a non-ground node of the
netlist. -/
theorem node_ne_zero_of_check (h : D.check N = true) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) :
    (D.part p).node ((k : ℕ) + 1) ≠ 0 ∧ (D.part p).node ((k : ℕ) + 1) ≤ N.netlist.nodes :=
  (facts h).node_range p k

/-- In a checked decomposition, a local node that is not a terminal shares its global node with
no other local node of any part. -/
theorem node_ne_of_not_mem_terminals (h : D.check N = true) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes} {k' : Fin (D.part q).netlist.nodes}
    (hk : (k : ℕ) + 1 ∉ (D.part p).terminals) (hne : ¬ (p = q ∧ (k : ℕ) = k')) :
    (D.part q).node ((k' : ℕ) + 1) ≠ (D.part p).node ((k : ℕ) + 1) :=
  (facts h).port hk hne

/-- In a checked decomposition, every node of a part (local nodes out of range go to the ground)
is sent to a node of the netlist. -/
theorem node_le_of_check (h : D.check N = true) (p : Fin D.parts.length) (x : ℕ) :
    (D.part p).node x ≤ N.netlist.nodes := by
  by_cases hx : x ≠ 0 ∧ x ≤ (D.part p).netlist.nodes
  · have := (node_ne_zero_of_check h p ⟨x - 1, by omega⟩).2
    rwa [show x - 1 + 1 = x by omega] at this
  · unfold Part.node
    rw [ite_eq_right hx]
    exact Nat.zero_le _

/-- In a checked decomposition, the terminals of every part are local nodes other than the
ground. -/
theorem terminal_range_of_check (h : D.check N = true) (p : Fin D.parts.length) {k : ℕ}
    (hk : k ∈ (D.part p).terminals) : k ≠ 0 ∧ k ≤ (D.part p).netlist.nodes :=
  (facts h).terminals_range _ (List.get_mem _ _) k hk

private theorem input_all_of_check (h : D.check N = true) (p : Fin D.parts.length)
    (o : Option ℕ) : ((D.part p).input o).all (· < N.netlist.inputs) = true := by
  rcases o with _ | k
  · rfl
  · simp only [Part.input, Option.bind_some]
    split_ifs
    · cases hg : (D.part p).inputMap[k]? with
      | none => rfl
      | some g =>
        simpa using (netlist_check_of_check h (D.parts.get p) (List.get_mem _ _)).2 g
          (List.mem_of_getElem? hg)
    · rfl

private theorem check_rename (h : D.check N = true) (p : Fin D.parts.length) {e : Element}
    (he : e.check (D.part p).netlist.nodes (D.part p).netlist.inputs = true) :
    (e.rename (D.part p).node (D.part p).input).check N.netlist.nodes N.netlist.inputs = true := by
  have hi := input_all_of_check h p
  cases e <;> simp_all [Element.rename, Element.check, node_le_of_check h p]

/-- **The joined netlist of a checked decomposition is well-formed**: every branch is a renamed
branch of a well-formed part. -/
theorem check_netlist_of_check (h : D.check N = true) : N.netlist.check = true := by
  have hF := facts h
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  intro br hbr
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hbr
  obtain ⟨⟨p, l⟩, rfl⟩ := hF.equiv.surjective j
  rw [show hF.equiv ⟨p, l⟩ = hF.glob ⟨p, l⟩ from rfl, hF.get_glob]
  have hc := (netlist_check_of_check h (D.parts.get p) (List.get_mem _ _)).1
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨⟨node_le_of_check h p _, node_le_of_check h p _⟩,
    check_rename h p (hc _ (List.get_mem _ l)).2⟩

end Soundness

end Decomposition

end Cslib.Electrical.Text
