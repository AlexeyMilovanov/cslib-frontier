/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Routes and wires on the wrapped de Bruijn graph

A route follows a switch setting through the wrapped de Bruijn graph: at every vertex the bit `dir
v` picks the successor. A wire constraint at a vertex passes its color to the successor along the
wire's edge, so a valid coloring is constant along a wired route, and routes that never share a
vertex carry independent colors. Routes and wires form the wiring layer of the reduction from
circuit satisfiability to de Bruijn coloring ([BenSassonSudan2008], §5.2, Definition 5.7 and
Theorem 5.8; [PolishchukSpielman1994]).

Every permutation of `(k + 1)`-bit words is realized by one static switch setting when the graph
has `(k + 1) ^ 2 ≤ m + 1` layers, from any starting layer
(`WrappedDeBruijnSwitchSchedule`, `exists_wrappedDeBruijnRoute_perm`). The wires along those
routes are colored by `exists_color_wrappedDeBruijnRoute_perm` when `(k + 1) ^ 2 ≤ m`.
`exists_color_wrappedDeBruijnWireGateInstance_iff` puts an optional Boolean gate on the same
local view. Source colors extend to a valid coloring of the wires and the gates if and only if
they extend to an assignment that stays constant on each wired route and equals the gate on the
two successor colors. The vertex color is the output, and the zero-successor and one-successor
colors are the inputs, in that order. `WrappedDeBruijnCopyChainPlacement` constructs these
constraints from a copy-chain circuit and compiles them to local clauses with a designated
true output. Its native encoded compiler uses the same local polarities and clause order.
The gap reduction remains under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnRoute`: the route that follows a switch setting for `t` steps.
* `Cslib.PCP.wrappedDeBruijnRouteBits`: the edge bits read by a route.
* `Cslib.PCP.wrappedDeBruijnWireAccepts`: the wire constraint at one vertex.
* `Cslib.PCP.wrappedDeBruijnWireInstance`: the coloring instance with a wire constraint at every
  vertex.
* `Cslib.PCP.wrappedDeBruijnWireGateInstance`: the wire constraint and an optional Boolean gate
  at every vertex.
* `Cslib.PCP.wrappedDeBruijnClausePolarities`: the polarities that forbid the rejected
  triples of a local color test.
* `Cslib.PCP.wrappedDeBruijnWireGateClauses`: successor-triple clauses for the wires and gates
  at a supplied list of vertices.
* `Cslib.PCP.wrappedDeBruijnWireGateClausesWithOutput`: the same clauses with a designated
  vertex required to be true.

## Main results

* `Cslib.PCP.wrappedDeBruijnWalk_routeBits`: a route is the walk along its own edge bits.
* `Cslib.PCP.val_wrappedDeBruijnRoute_layer`: a route of length `t` advances the layer by `t`,
  cyclically.
* `Cslib.PCP.eq_of_wrappedDeBruijnRoute_eq`: routes that start in one layer and meet within
  `depth` steps meet at the same step.
* `Cslib.PCP.valid_wrappedDeBruijnWireInstance_iff`: a coloring satisfies the wire constraint at
  a vertex exactly when each wire passes its color one step.
* `Cslib.PCP.color_wrappedDeBruijnSuccessor_eq`: a wire passes its color one step.
* `Cslib.PCP.color_wrappedDeBruijnRoute_eq`: a valid coloring is constant along a wired route.
* `Cslib.PCP.exists_color_wrappedDeBruijnWireInstance`: routes from one layer that are injective
  at every step, up to `depth` steps, extend any source colors to a coloring that satisfies
  every wire constraint.
* `Cslib.PCP.exists_color_wrappedDeBruijnWireGateInstance_iff`: source colors extend to a valid
  coloring of the wires and the gates if and only if they extend to an assignment that is
  constant on each wired route and equals each gate on the two successor colors.
* `Cslib.PCP.eval_wrappedDeBruijnWireGateClauses_iff`: the emitted CNF evaluates to true
  exactly on colorings that satisfy every listed vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnClausePolarities`: native compilation of
  the polarities from a polynomial-time color test.
* `Cslib.PCP.eval_wrappedDeBruijnWireGateClausesWithOutput_iff`: the CNF with a designated
  output also requires that vertex to have color `true`.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994].
-/

public section

namespace Cslib.PCP

/-- The route from `v` that follows the switch setting `dir` at every vertex for `t` steps. -/
@[expose]
def wrappedDeBruijnRoute {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) : ℕ → WrappedDeBruijnVertex k m
  | 0 => v
  | t + 1 => wrappedDeBruijnSuccessor (dir (wrappedDeBruijnRoute dir v t))
      (wrappedDeBruijnRoute dir v t)

/-- The edge bits read by the first `t` steps of a route. -/
@[expose]
def wrappedDeBruijnRouteBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) : Fin t → ZMod 2 :=
  fun s => dir (wrappedDeBruijnRoute dir v s)

/-- A route is the walk along its own edge bits. -/
theorem wrappedDeBruijnWalk_routeBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    wrappedDeBruijnWalk v (wrappedDeBruijnRouteBits dir v t) = wrappedDeBruijnRoute dir v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hinit : Fin.init (wrappedDeBruijnRouteBits dir v (t + 1)) =
        wrappedDeBruijnRouteBits dir v t := rfl
    rw [wrappedDeBruijnWalk, hinit, ih]
    rfl

/-- A route of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnRoute_layer {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    ((wrappedDeBruijnRoute dir v t).layer : ℕ) = (v.layer + t) % (m + 1) := by
  rw [← wrappedDeBruijnWalk_routeBits, val_wrappedDeBruijnWalk_layer]

/-- From layer zero, the layer index equals the step number before the route wraps. -/
theorem val_wrappedDeBruijnRoute_layer_of_zero {k m : ℕ}
    (dir : WrappedDeBruijnVertex k m → ZMod 2) (v : WrappedDeBruijnVertex k m)
    (hzero : v.layer = 0) {s : ℕ} (hs : s ≤ m) :
    (wrappedDeBruijnRoute dir v s).layer.val = s := by
  rw [val_wrappedDeBruijnRoute_layer, hzero, Fin.val_zero, Nat.zero_add,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)]

/-- The route adds its length to the starting layer in the cyclic layer type. -/
theorem wrappedDeBruijnRoute_layer {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    (wrappedDeBruijnRoute dir v t).layer = v.layer + Fin.ofNat (m + 1) t := by
  apply Fin.ext
  rw [val_wrappedDeBruijnRoute_layer, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

/-- The layer reached by a route, measured relative to its starting layer. -/
theorem val_wrappedDeBruijnRoute_sub_start {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    ((wrappedDeBruijnRoute dir v t).layer - v.layer).val = t % (m + 1) := by
  rw [wrappedDeBruijnRoute_layer, add_sub_cancel_left, Fin.val_ofNat]

/-- Two routes that start in the same layer and meet within `m` steps meet at the same step. -/
theorem eq_of_wrappedDeBruijnRoute_eq {k m : ℕ} {dir : WrappedDeBruijnVertex k m → ZMod 2}
    {v u : WrappedDeBruijnVertex k m} {s s' : ℕ} (hvu : v.layer = u.layer) (hs : s ≤ m)
    (hs' : s' ≤ m)
    (h : wrappedDeBruijnRoute dir v s = wrappedDeBruijnRoute dir u s') : s = s' := by
  have h2 := congrArg (fun x => (x.layer : ℕ)) h
  simp only [val_wrappedDeBruijnRoute_layer, hvu] at h2
  have h3 : s ≡ s' [MOD m + 1] := Nat.ModEq.add_left_cancel' _ h2
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

/-- Up to one step short of a full cycle, routes starting in the same layer
are jointly injective in source and step if they are injective at each step. -/
theorem wrappedDeBruijnRoute_injective_prod {ι : Type*} {k m t : ℕ}
    {dir : WrappedDeBruijnVertex k m → ZMod 2} {src : ι → WrappedDeBruijnVertex k m}
    (ht : t ≤ m) (hlayer : ∀ a b, (src a).layer = (src b).layer)
    (hinj : ∀ s ≤ t, Function.Injective fun a => wrappedDeBruijnRoute dir (src a) s) :
    Function.Injective fun p : ι × Fin (t + 1) =>
      wrappedDeBruijnRoute dir (src p.1) p.2.val := by
  rintro ⟨a, s⟩ ⟨b, r⟩ h
  have hs := Nat.le_of_lt_succ s.isLt
  have hr := Nat.le_of_lt_succ r.isLt
  obtain rfl : s = r :=
    Fin.ext (eq_of_wrappedDeBruijnRoute_eq (hlayer a b) (hs.trans ht) (hr.trans ht) h)
  exact Prod.ext (hinj _ hs h) rfl

/-- The wire constraint: a vertex whose wire leaves along edge bit `d` passes its color to its
successor along `d`. A vertex with no wire is unconstrained. -/
@[expose]
def wrappedDeBruijnWireAccepts {A : Type*} {k m : ℕ}
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2)) (v : WrappedDeBruijnVertex k m)
    (c : Fin 3 → A) : Prop :=
  ∀ d, wire v = some d → c (if d = 0 then 1 else 2) = c 0

/-- The wire instance: width `k + 1`, `m + 1` layers, and the wire constraint at every vertex. -/
@[expose]
def wrappedDeBruijnWireInstance (A : Type*) (k m : ℕ)
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2)) : WrappedDeBruijnColoringInstance A :=
  ⟨k, m, wrappedDeBruijnWireAccepts wire⟩

/-- The wire constraint at `v` holds for a coloring exactly when every wire leaving `v` along
`d` passes the color of `v` to its successor along `d`. -/
theorem valid_wrappedDeBruijnWireInstance_iff {A : Type*} {k m : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {v : WrappedDeBruijnVertex k m} :
    (wrappedDeBruijnWireInstance A k m wire).Valid color v ↔
      ∀ d, wire v = some d → color (wrappedDeBruijnSuccessor d v) = color v := by
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) d with rfl | rfl <;> rfl

/-- A wire passes the color one step along its direction. -/
theorem color_wrappedDeBruijnSuccessor_eq {A : Type*} {k m : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {v : WrappedDeBruijnVertex k m} {d : ZMod 2}
    (hv : (wrappedDeBruijnWireInstance A k m wire).Valid color v) (hd : wire v = some d) :
    color (wrappedDeBruijnSuccessor d v) = color v :=
  valid_wrappedDeBruijnWireInstance_iff.mp hv d hd

/-- Wire soundness: along a route whose vertices carry wires in the route's direction, a
valid coloring is constant. -/
theorem color_wrappedDeBruijnRoute_eq {A : Type*} {k m t : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {dir : WrappedDeBruijnVertex k m → ZMod 2} {v : WrappedDeBruijnVertex k m}
    (hwire : ∀ s < t,
      wire (wrappedDeBruijnRoute dir v s) = some (dir (wrappedDeBruijnRoute dir v s)))
    (hvalid : ∀ s < t,
      (wrappedDeBruijnWireInstance A k m wire).Valid color (wrappedDeBruijnRoute dir v s)) :
    color (wrappedDeBruijnRoute dir v t) = color v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (color_wrappedDeBruijnSuccessor_eq (hvalid t (by omega)) (hwire t (by omega))).trans
      (ih (fun s hs => hwire s (by omega)) (fun s hs => hvalid s (by omega)))

/-- Wire completeness: if the sources lie in one layer, the routes from them run at most `m`
steps and are injective in the source at every step, and wires sit exactly on the first `t`
steps of those routes, then every choice of source colors extends to a coloring that satisfies
every wire constraint. Injectivity at every step makes the routes vertex-disjoint across steps
too, because routes from one layer meet only at equal steps
(`eq_of_wrappedDeBruijnRoute_eq`). -/
theorem exists_color_wrappedDeBruijnWireInstance {A : Type*} [Inhabited A] {ι : Type*}
    {k m t : ℕ} {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)}
    {dir : WrappedDeBruijnVertex k m → ZMod 2} {src : ι → WrappedDeBruijnVertex k m}
    (ht : t ≤ m) (hlayer : ∀ a b, (src a).layer = (src b).layer)
    (hinj : ∀ s ≤ t, Function.Injective fun a => wrappedDeBruijnRoute dir (src a) s)
    (hon : ∀ a, ∀ s < t, wire (wrappedDeBruijnRoute dir (src a) s) =
      some (dir (wrappedDeBruijnRoute dir (src a) s)))
    (hoff : ∀ u, wire u ≠ none → ∃ a, ∃ s < t, wrappedDeBruijnRoute dir (src a) s = u)
    (val : ι → A) :
    ∃ color : WrappedDeBruijnVertex k m → A, (∀ a, color (src a) = val a) ∧
      ∀ v, (wrappedDeBruijnWireInstance A k m wire).Valid color v := by
  classical
  have hpath := wrappedDeBruijnRoute_injective_prod ht hlayer hinj
  let color : WrappedDeBruijnVertex k m → A := fun u =>
    if h : ∃ a, ∃ s ≤ t, wrappedDeBruijnRoute dir (src a) s = u then val h.choose else default
  have hcolor : ∀ a, ∀ s ≤ t, color (wrappedDeBruijnRoute dir (src a) s) = val a := by
    intro a s hs
    have h : ∃ b, ∃ r ≤ t,
        wrappedDeBruijnRoute dir (src b) r = wrappedDeBruijnRoute dir (src a) s :=
      ⟨a, s, hs, rfl⟩
    obtain ⟨s', hs', he⟩ := Classical.choose_spec h
    have hc : color (wrappedDeBruijnRoute dir (src a) s) = val (Classical.choose h) := by
      simp only [color, h, ↓reduceDIte]
    have hsame : h.choose = a := congrArg Prod.fst
      (@hpath (h.choose, ⟨s', Nat.lt_succ_of_le hs'⟩) (a, ⟨s, Nat.lt_succ_of_le hs⟩) he)
    exact hc.trans (congrArg val hsame)
  refine ⟨color, fun a => hcolor a 0 (Nat.zero_le _), fun u => ?_⟩
  refine valid_wrappedDeBruijnWireInstance_iff.mpr fun d hd => ?_
  obtain ⟨a, s, hs, rfl⟩ := hoff u (by simp [hd])
  rw [hon a s hs, Option.some_inj] at hd
  subst hd
  exact (hcolor a (s + 1) hs).trans (hcolor a s hs.le).symm

/-- Wires together with an optional Boolean gate at every vertex. `k` and `m` are the word-width
and layer parameters, as in `wrappedDeBruijnWireInstance`. The gate reads the same three colors
as the wire constraint. Its output is the vertex color `c 0`, and its inputs are the
zero-successor color `c 1` and the one-successor color `c 2`, in that order. `none` adds no
gate. A unary operation is a function of the zero successor that ignores the one successor. A
vertex may carry both a wire and a gate; the coloring then has to satisfy both, and the two
constraints can disagree. -/
@[expose]
def wrappedDeBruijnWireGateInstance (k m : ℕ)
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)) :
    WrappedDeBruijnColoringInstance Bool :=
  ⟨k, m, fun v c =>
    wrappedDeBruijnWireAccepts wire v c ∧ ∀ f, gate v = some f → c 0 = f (c 1) (c 2)⟩

/-- Source colors extend along the wired routes to a coloring of `wrappedDeBruijnWireGateInstance`
if and only if they extend to an assignment that carries each source color unchanged through
step `t` and, at every gate, equals that gate applied to the zero-successor and one-successor
colors.

`hon` places the wire at each route step `s < t` in the direction `dir` takes there. `hoff`
says every wire lies on one of those steps. The wire constraints are then exactly constancy on
the routes: a valid coloring is constant by `color_wrappedDeBruijnRoute_eq`, and an assignment
that is already constant on the routes satisfies every wire. The gate equations are imposed on
the same assignment, so a gate that disagrees with the color a wire carries makes both sides
false. Routes may share vertices. If they do and the source colors disagree, both sides are
false, with no injectivity or layer hypothesis.

This theorem takes the routes, wires and gates as inputs.
`exists_color_wrappedDeBruijnCopyChainColoring_iff` proves correctness for their compiled
copy-chain placement. The native runtime certificate and composition with the local clauses
and gap reduction remain under #8457. -/
theorem exists_color_wrappedDeBruijnWireGateInstance_iff {k m t : ℕ} {ι : Type*}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)}
    {gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)}
    {dir : WrappedDeBruijnVertex k m → ZMod 2}
    {src : ι → WrappedDeBruijnVertex k m}
    (hon : ∀ a, ∀ s < t,
      wire (wrappedDeBruijnRoute dir (src a) s) =
        some (dir (wrappedDeBruijnRoute dir (src a) s)))
    (hoff : ∀ u, wire u ≠ none →
      ∃ a, ∃ s < t, wrappedDeBruijnRoute dir (src a) s = u)
    (val : ι → Bool) :
    (∃ color : WrappedDeBruijnVertex k m → Bool,
      (∀ a, color (src a) = val a) ∧
        ∀ v, (wrappedDeBruijnWireGateInstance k m wire gate).Valid color v) ↔
      (∃ assign : WrappedDeBruijnVertex k m → Bool,
        (∀ a, ∀ s ≤ t, assign (wrappedDeBruijnRoute dir (src a) s) = val a) ∧
          ∀ v f, gate v = some f →
            assign v = f (assign (wrappedDeBruijnSuccessor 0 v))
              (assign (wrappedDeBruijnSuccessor 1 v))) := by
  constructor
  · rintro ⟨color, hsrc, hvalid⟩
    refine ⟨color, fun a s hs => ?_, fun v f hf => ?_⟩
    · have hconst : color (wrappedDeBruijnRoute dir (src a) s) = color (src a) :=
        color_wrappedDeBruijnRoute_eq (fun r hr => hon a r (Nat.lt_of_lt_of_le hr hs))
          (fun r _ => (hvalid (wrappedDeBruijnRoute dir (src a) r)).1)
      exact hconst.trans (hsrc a)
    · exact (hvalid v).2 f hf
  · rintro ⟨assign, hcarry, hgate⟩
    refine ⟨assign, fun a => hcarry a 0 (Nat.zero_le _), fun v => ?_⟩
    have hwire : (wrappedDeBruijnWireInstance Bool k m wire).Valid assign v :=
      valid_wrappedDeBruijnWireInstance_iff.mpr fun d hd => by
        obtain ⟨a, s, hs, rfl⟩ := hoff v (hd ▸ Option.some_ne_none d)
        rw [hon a s hs, Option.some_inj] at hd
        subst hd
        rw [show wrappedDeBruijnSuccessor (dir (wrappedDeBruijnRoute dir (src a) s))
              (wrappedDeBruijnRoute dir (src a) s) =
              wrappedDeBruijnRoute dir (src a) (s + 1) from rfl,
            hcarry a (s + 1) hs, hcarry a s hs.le]
    dsimp only [WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnWireGateInstance,
      wrappedDeBruijnWireInstance] at hwire ⊢
    exact ⟨hwire, fun f hf => hgate v f hf⟩

/-- Check the optional wire and the optional gate value at a triple of colors.
The supplied gate value is the result on the two successor colors. -/
def wrappedDeBruijnLocalAccepts (wire : Option (ZMod 2)) (gateValue : Option Bool)
    (colors : BitString 3) : Bool :=
  wire.elim true (fun d => colors (if d = 0 then 1 else 2) == colors 0) &&
    gateValue.elim true (fun b => colors 0 == b)

private def wireGateAcceptsBool (wire : Option (ZMod 2)) (gate : Option (Bool → Bool → Bool))
    (colors : BitString 3) : Bool :=
  wrappedDeBruijnLocalAccepts wire (gate.map fun f => f (colors 1) (colors 2)) colors

/-- Checking the wire and the evaluated gate agrees with the local coloring condition. -/
theorem wrappedDeBruijnLocalAccepts_iff {k m : ℕ}
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (v : WrappedDeBruijnVertex k m) (colors : BitString 3) :
    wrappedDeBruijnLocalAccepts (wire v) ((gate v).map fun f => f (colors 1) (colors 2)) colors =
      true ↔
      (wrappedDeBruijnWireGateInstance k m wire gate).accepts v colors := by
  cases hw : wire v <;> cases hg : gate v <;>
    simp [wrappedDeBruijnLocalAccepts, wrappedDeBruijnWireGateInstance,
      wrappedDeBruijnWireAccepts, hw, hg]

/-- Emit the bitwise complement of each rejected triple, in color enumeration order. -/
def wrappedDeBruijnClausePolarities (accepts : BitString 3 → Bool) : List (BitString 3) :=
  ((BitString.enum 3).filter fun colors => !accepts colors).map fun colors i => !colors i

/-- The clause that forbids a color triple is emitted exactly when the test rejects it. -/
theorem mem_wrappedDeBruijnClausePolarities_iff (accepts : BitString 3 → Bool)
    (colors : BitString 3) :
    (fun i => !colors i) ∈ wrappedDeBruijnClausePolarities accepts ↔ accepts colors = false := by
  have hnot : Function.Injective (fun (c : BitString 3) i => !c i) := fun _ _ h =>
    funext fun i => (Function.Involutive.injective Bool.not_not) (congrFun h i)
  simp [wrappedDeBruijnClausePolarities, hnot.eq_iff]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Emit one clause polarity triple for each rejection of a polynomial-time color test. -/
theorem computableInPolyTime_wrappedDeBruijnClausePolarities {α : Type}
    {enc : α ↪ List Bool} {accepts : α → BitString 3 → Bool}
    (haccepts : ComputableInPolyTime (fun x : α × BitString 3 => accepts x.1 x.2)
      (encProd enc (encPi encBool)) encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnClausePolarities (accepts x))
      enc (encList (encPi encBool)) := by
  let encColors := encPi (Index := Fin 3) encBool
  have hcolors : ComputableInPolyTime (fun _ : α => BitString.enum 3)
      enc (encList encColors) := const _
  have hreject := filterWithInput (test := fun x colors => !accepts x colors) hcolors
    (bool_not.comp haccepts)
  have hneg : ComputableInPolyTime (fun (c : BitString 3) i => !c i) encColors encColors :=
    of_finite _
  exact hneg.map.comp hreject

/-- Compile the wire and gate at each listed vertex by emitting one successor-triple clause
for each rejecting color triple. The clause holds when at least one color differs from that
triple. Vertices outside the list emit no clauses. -/
def wrappedDeBruijnWireGateClauses {k m : ℕ} (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)) :
    List (WrappedDeBruijnClause k m) :=
  vertices.flatMap fun v =>
    (wrappedDeBruijnClausePolarities (wireGateAcceptsBool (wire v) (gate v))).map (⟨v, ·⟩)

/-- There are at most eight rejecting triples per listed vertex. -/
theorem length_wrappedDeBruijnWireGateClauses_le {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)) :
    (wrappedDeBruijnWireGateClauses vertices wire gate).length ≤ vertices.length * 8 := by
  unfold wrappedDeBruijnWireGateClauses
  apply List.length_flatMap_le
  intro v _
  simp only [wrappedDeBruijnClausePolarities, List.length_map]
  exact (List.length_filter_le _ _).trans_eq (BitString.length_enum 3)

private theorem exists_eq_not_iff_ne (x y : BitString 3) :
    (∃ i, x i = !y i) ↔ x ≠ y := by
  rw [Ne, funext_iff, not_forall]
  exact exists_congr fun _ => Bool.eq_not_iff

/-- For every coloring, the compiled CNF holds exactly when every listed wire and gate does.
In particular this also applies when two local slots read the same vertex. -/
theorem eval_wrappedDeBruijnWireGateClauses_iff {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (color : WrappedDeBruijnVertex k m → Bool) :
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnWireGateClauses vertices wire gate)).eval color =
        true ↔ ∀ v ∈ vertices, (wrappedDeBruijnWireGateInstance k m wire gate).Valid color v := by
  rw [← eval_wrappedDeBruijnCNFOfClauses_iff]
  constructor
  · intro h v hv
    let colors : BitString 3 :=
      ![color v, color (wrappedDeBruijnSuccessor 0 v), color (wrappedDeBruijnSuccessor 1 v)]
    change (wrappedDeBruijnWireGateInstance k m wire gate).accepts v colors
    rw [← wrappedDeBruijnLocalAccepts_iff wire gate v colors]
    change wireGateAcceptsBool (wire v) (gate v) colors = true
    by_contra hreject
    let clause : WrappedDeBruijnClause k m := ⟨v, fun i => !colors i⟩
    have hmem : clause ∈ wrappedDeBruijnWireGateClauses vertices wire gate := by
      exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨_,
        (mem_wrappedDeBruijnClausePolarities_iff _ colors).mpr (Bool.eq_false_iff.mpr hreject),
        rfl⟩⟩
    exact (exists_eq_not_iff_ne colors colors).mp (h v clause hmem rfl) rfl
  · intro h v clause hmem hanchor
    obtain ⟨u, hu, hcl⟩ := List.mem_flatMap.mp hmem
    obtain ⟨polarity, hpolarity, rfl⟩ := List.mem_map.mp hcl
    change u = v at hanchor
    subst u
    let forbidden : BitString 3 := fun i => !polarity i
    have hcomplement : (fun i => !forbidden i) = polarity := funext fun i => Bool.not_not _
    have hreject : wireGateAcceptsBool (wire v) (gate v) forbidden = false :=
      (mem_wrappedDeBruijnClausePolarities_iff _ forbidden).mp (hcomplement.symm ▸ hpolarity)
    change ∃ i, _ = polarity i
    rw [← hcomplement, exists_eq_not_iff_ne]
    intro hsame
    have hpass : wireGateAcceptsBool (wire v) (gate v)
          ![color v, color (wrappedDeBruijnSuccessor 0 v), color (wrappedDeBruijnSuccessor 1 v)] =
        true := (wrappedDeBruijnLocalAccepts_iff wire gate v _).mpr (h v hu)
    rw [hsame, hreject] at hpass
    exact Bool.false_ne_true hpass

/-- Compile the listed wires and gates, then require the designated vertex to be true. -/
def wrappedDeBruijnWireGateClausesWithOutput {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (output : WrappedDeBruijnVertex k m) : List (WrappedDeBruijnClause k m) :=
  wrappedDeBruijnWireGateClauses vertices wire gate ++
    wrappedDeBruijnWireGateClauses [output] (fun _ => none) (fun _ => some (fun _ _ => true))

/-- Read the emitted clauses as local polarities attached to the listed anchors,
followed by the polarities that require a true output. -/
theorem wrappedDeBruijnWireGateClausesWithOutput_apply {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (output : WrappedDeBruijnVertex k m) :
    wrappedDeBruijnWireGateClausesWithOutput vertices wire gate output =
      (vertices.flatMap fun v =>
        (wrappedDeBruijnClausePolarities fun colors =>
          wrappedDeBruijnLocalAccepts (wire v)
            ((gate v).map fun f => f (colors 1) (colors 2)) colors).map (⟨v, ·⟩)) ++
      (wrappedDeBruijnClausePolarities fun colors => colors 0).map (⟨output, ·⟩) := by
  have hpin : wireGateAcceptsBool none (some fun _ _ => true) = fun colors => colors 0 := by
    funext c
    simp [wireGateAcceptsBool, wrappedDeBruijnLocalAccepts]
  simp only [wrappedDeBruijnWireGateClausesWithOutput, wrappedDeBruijnWireGateClauses,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hpin]
  rfl

/-- A designated output costs at most eight additional clauses. -/
theorem length_wrappedDeBruijnWireGateClausesWithOutput_le {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (output : WrappedDeBruijnVertex k m) :
    (wrappedDeBruijnWireGateClausesWithOutput vertices wire gate output).length ≤
      (vertices.length + 1) * 8 := by
  rw [wrappedDeBruijnWireGateClausesWithOutput, List.length_append, Nat.add_mul]
  exact Nat.add_le_add (length_wrappedDeBruijnWireGateClauses_le vertices wire gate)
    (length_wrappedDeBruijnWireGateClauses_le [output] _ _)

/-- The compiled CNF requires the listed constraints and a true designated output. -/
theorem eval_wrappedDeBruijnWireGateClausesWithOutput_iff {k m : ℕ}
    (vertices : List (WrappedDeBruijnVertex k m))
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool))
    (output : WrappedDeBruijnVertex k m) (color : WrappedDeBruijnVertex k m → Bool) :
    (wrappedDeBruijnCNFOfClauses
      (wrappedDeBruijnWireGateClausesWithOutput vertices wire gate output)).eval color = true ↔
      (∀ v ∈ vertices, (wrappedDeBruijnWireGateInstance k m wire gate).Valid color v) ∧
        color output = true := by
  let gates := wrappedDeBruijnWireGateClauses vertices wire gate
  let pin := wrappedDeBruijnWireGateClauses [output] (fun _ => none)
    (fun _ => some (fun _ _ => true))
  change (wrappedDeBruijnCNFOfClauses (gates ++ pin)).eval color = true ↔ _
  rw [show wrappedDeBruijnCNFOfClauses (gates ++ pin) =
    wrappedDeBruijnCNFOfClauses gates ++ wrappedDeBruijnCNFOfClauses pin from List.map_append,
    Cslib.Logic.PL.CNF.eval_append, Bool.and_eq_true]
  dsimp only [gates, pin]
  rw [eval_wrappedDeBruijnWireGateClauses_iff, eval_wrappedDeBruijnWireGateClauses_iff]
  simp [wrappedDeBruijnWireGateInstance, WrappedDeBruijnColoringInstance.Valid,
    wrappedDeBruijnWireAccepts]

end Cslib.PCP
