/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.TreeEval.Ary.Basic
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD

/-!
# Binary Tree-Evaluation reduction for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module provides the binary Tree Evaluation reduction layer following
[SibgatullinWilliams2026] and [Shalunov2025]. It defines
the canonical unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem
(`UnboundedXorCircuitValue`, on `UnboundedXorCircuitValueInstance`, using `Unbounded.extSignature`,
`Unbounded.extInterpretation (modGate 2)`, and `Unbounded.encExtCircuit 1`) and reduces evaluating
any `g`-gate circuit on `n` inputs with block width `b ≥ 1` to a height-`≤ g / b` **binary
(`d = 2`)** Tree Evaluation instance of value width `b` (`circuitSubtree`).

## Source → Lean mapping

* **Circuit value problem & encoding**: `UnboundedXorCircuitValueInstance`,
  `UnboundedXorCircuitValue`, and `encUnboundedXorCircuitValue` formalize single-output
  unbounded-fan-in `{NOT, AND, OR, XOR}` circuits (`Unbounded.extSignature` under
  `Unbounded.extInterpretation (modGate 2)`, where `modGate 2` is parity and arity-0 `AND`/`OR`
  encode constants `true`/`false`), paired with an input `BitString n`.
* **De Morgan embedding**: `deMorganToUnboundedXor` embeds canonical fan-in-2 De Morgan operations
  (`Boolean.signature`) into `Unbounded.extSignature` while preserving semantics
  (`preserves_deMorganToUnboundedXor`); `Evaluator` lifts this from `CircuitValueInstance` to
  `UnboundedXorCircuitValueInstance` via `embedDeMorganInstance`.
* **Binary Tree Evaluation reduction**: `circuitSubtree`, `evalBlockStep`, and `nodeCoords`
  realize the `b`-gate block-partition reduction to height-`≤ g / b` binary `TreeEval.Ary.Tree`
  without any fan-in or wire-count bound (`eval_circuitSubtree_output`, `nodeAt_circuitSubtree`).
* **Scope**: the explicit 4-operation streaming interface (`opKindOfNat`,
  `opInit`, `opStep`) and binary-tree indexing are formalization choices supporting the reduction.

## Mathematical construction

Partition the gates `0, …, g - 1` into contiguous blocks `B_j = {j * b, …, j * b + b - 1}`.
Because `AND`, `OR`, and `XOR` (`modGate 2`) are associative and commutative on `Bool` (and `NOT`
reads a single wire), the contribution of inputs and earlier blocks `B_0, …, B_{i-1}` to every gate
in `B_j` compresses to a single bit per gate (`b` bits per block). Define the height-`i` binary
subtree `circuitSubtree n gates x b j i` (`0 ≤ i ≤ j`):
* at `i = 0` (leaf): folds input wires `< n` into each gate of `B_j`, and when `j = 0` completes
  intra-block wires of `B_0`;
* at `i > 0` (internal binary gate): child `0` is `(j, i - 1)` (accumulator `acc_{j, i - 1}`) and
  child `1` is `(i - 1, i - 1)` (completed block values `V_{i - 1}`). The local gate folds all
  wires from `B_{i - 1}` into `acc_{j, i - 1}`, and when `i = j` finishes intra-block wires of
  `B_j` in program order to produce `V_j`.

Consequently, rooting the binary tree at `(g_out / b, g_out / b)` yields a perfect binary tree of
height `g_out / b ≤ g / b` and value length `b` whose root bit `g_out % b` equals the circuit's
output (`eval_circuitSubtree_output`), regardless of gate fan-ins or wire count.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.UnboundedXorCircuitValueInstance`,
  `UnboundedXorCircuitValue`, `encUnboundedXorCircuitValue`: the unbounded-fan-in
  `{NOT, AND, OR, XOR}` circuit value instance record, problem set, and binary encoding.
* `Cslib.Complexity.UnboundedCircuitSpace.opKindOfNat`, `opInit`, `opStep`: uniform 4-operation
  streaming accumulator interface for `{NOT, AND, OR, XOR}`.
* `Cslib.Complexity.UnboundedCircuitSpace.evalBlockStepList`, `evalBlockStep`: unified one-pass
  local block transition covering both leaf and internal nodes.
* `Cslib.Complexity.UnboundedCircuitSpace.circuitSubtree`, `nodeCoords`: binary Tree Evaluation
  instance and root-to-node coordinate walk.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.eval_circuitSubtree_output`: exact root-bit agreement
  with `Circuit.eval (Unbounded.extInterpretation (modGate 2))`.
* `Cslib.Complexity.UnboundedCircuitSpace.nodeAt_circuitSubtree`: exact correspondence between
  `Tree.nodeAt` along a binary path and `nodeCoords`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.TreeEval.Ary
open Turing.MultiTapeTM

/-! ### 1. Canonical `{NOT, AND, OR, XOR}` Circuit Value Problem -/

/-- An instance of **unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value**: an input arity,
a single-output circuit over `Unbounded.extSignature` of that arity, and an input bit-string
of length `arity`. -/
@[ext]
structure UnboundedXorCircuitValueInstance where
  /-- The number of input wires. -/
  arity : ℕ
  /-- The single-output `{NOT, AND, OR, XOR}` circuit on `arity` inputs. -/
  circuit : Circuit Unbounded.extSignature arity 1
  /-- The input bit-string of length `arity`. -/
  input : BitString arity

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem**: single-output circuits over
`Unbounded.extSignature` evaluated with `modGate 2` (unbounded-fan-in XOR / parity) paired with an
input of their arity whose output is `true`. -/
@[expose] def UnboundedXorCircuitValue : Set UnboundedXorCircuitValueInstance :=
  {x | x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0 = true}

/-- Canonical binary encoding of `UnboundedXorCircuitValueInstance`: the framed binary circuit
encoding `Unbounded.encExtCircuit 1` followed by the raw input bit string. -/
@[expose] def encUnboundedXorCircuitValue : UnboundedXorCircuitValueInstance ↪ List Bool :=
  ⟨fun x =>
    encProd (Unbounded.encExtCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input), by
    rintro ⟨n, c, x⟩ ⟨n', c', x'⟩ h
    obtain ⟨hc, hx⟩ := Prod.ext_iff.1 ((encProd (Unbounded.encExtCircuit 1) encBits).injective h)
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
    obtain rfl := eq_of_heq hc
    obtain rfl := List.ofFn_injective hx
    rfl⟩

theorem encUnboundedXorCircuitValue_apply (x : UnboundedXorCircuitValueInstance) :
    encUnboundedXorCircuitValue x =
      encProd (Unbounded.encExtCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input) :=
  rfl

/-- Embedding of fan-in-2 De Morgan circuits (`Boolean.signature`) into unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits (`Unbounded.extSignature`), preserving exact gate count. -/
@[expose] def deMorganToUnboundedXor : Boolean.signature.Hom Unbounded.extSignature :=
  Unbounded.toExt.comp Unbounded.deMorganToUnbounded

instance preserves_deMorganToUnboundedXor :
    deMorganToUnboundedXor.Preserves Boolean.interpretation
      (Unbounded.extInterpretation (modGate 2)) :=
  ⟨fun op x => Unbounded.preserves_deMorganToUnbounded.interpret_eq op x⟩

/-! ### 2. Streaming accumulator semantics for `{NOT, AND, OR, XOR}` -/

/-- Classify an `Unbounded.ExtOp.toNat` code into `0 = NOT`, `1 = AND`, `2 = OR`, `3 = XOR`. -/
@[expose] def opKindOfNat (code : ℕ) : ℕ :=
  if code = 0 then 0 else (code - 1) % 3 + 1

/-- Initial accumulator bit for operation kind `k`: `true` for `AND` (`k = 1`), `false` for
`NOT` (`k = 0`), `OR` (`k = 2`), and `XOR` (`k = 3`). -/
@[expose] def opInit (k : ℕ) : Bool :=
  decide (k = 1)

/-- One streaming fold step combining accumulator `acc` with wire value `bit` under kind `k`. -/
@[expose] def opStep (k : ℕ) (acc bit : Bool) : Bool :=
  if k = 0 then !bit
  else if k = 1 then acc && bit
  else if k = 2 then acc || bit
  else xor acc bit

@[simp] theorem opKindOfNat_not : opKindOfNat (Unbounded.ExtOp.ac .not).toNat = 0 := rfl

@[simp] theorem opKindOfNat_and (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat = 1 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_or (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat = 2 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_gate (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.gate m).toNat = 3 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

private theorem opStep_comm {k : ℕ} (hk : k ≠ 0) (a b₁ b₂ : Bool) :
    opStep k (opStep k a b₁) b₂ = opStep k (opStep k a b₂) b₁ := by
  simp only [opStep, hk, ↓reduceIte]
  split_ifs <;> cases a <;> cases b₁ <;> cases b₂ <;> rfl

/-- Fold a gate's wire list over wires satisfying predicate `pred`. -/
private def evalGateRegion (k : ℕ) (ws : List ℕ) (init : Bool)
    (pred : ℕ → Bool) (val : ℕ → Bool) : Bool :=
  ws.foldl (fun acc w => if pred w then opStep k acc (val w) else acc) init

private theorem evalGateRegion_opStep_comm {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init b : Bool) (pred : ℕ → Bool) (val : ℕ → Bool) :
    evalGateRegion k ws (opStep k init b) pred val =
      opStep k (evalGateRegion k ws init pred val) b := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion, List.foldl_cons] at ih ⊢
    cases pred w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih init
    · simp only [↓reduceIte]
      rw [opStep_comm hk]
      exact ih (opStep k init (val w))

private theorem evalGateRegion_union_of_ne_zero {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion k ws (evalGateRegion k ws init p₁ val) p₂ val =
      evalGateRegion k ws init (fun w => p₁ w || p₂ w) val := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    have hw := hdisj w List.mem_cons_self
    have hrest : ∀ u ∈ rest, ¬ (p₁ u = true ∧ p₂ u = true) :=
      fun u hu => hdisj u (List.mem_cons_of_mem w hu)
    simp only [evalGateRegion, List.foldl_cons] at ih ⊢
    by_cases h1 : p₁ w = true <;> by_cases h2 : p₂ w = true
    · exact absurd ⟨h1, h2⟩ hw
    · have h2f : p₂ w = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2f, ↓reduceIte, Bool.false_eq_true, Bool.true_or]
      exact ih (opStep k init (val w)) hrest
    · have h1f : p₁ w = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, h2, ↓reduceIte, Bool.false_eq_true, Bool.false_or]
      change evalGateRegion k rest (opStep k (evalGateRegion k rest init p₁ val) (val w)) p₂ val =
        evalGateRegion k rest (opStep k init (val w)) (fun u => p₁ u || p₂ u) val
      rw [← evalGateRegion_opStep_comm hk rest init (val w) p₁ val]
      exact ih (opStep k init (val w)) hrest
    · have h1f : p₁ w = false := Bool.eq_false_iff.mpr h1
      have h2f : p₂ w = false := Bool.eq_false_iff.mpr h2
      simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih init hrest

/-- Disjoint regions combine cleanly for every `{NOT, AND, OR, XOR}` gate: folding `p₁` then `p₂`
equals a single pass over `p₁ || p₂`. -/
private theorem evalGateRegion_union (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion (opKindOfNat op.toNat) ws
      (evalGateRegion (opKindOfNat op.toNat) ws init p₁ val) p₂ val =
      evalGateRegion (opKindOfNat op.toNat) ws init (fun w => p₁ w || p₂ w) val := by
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · simp at har
      · have hd := hdisj w₀ List.mem_cons_self
        simp only [evalGateRegion, List.foldl_cons, List.foldl_nil]
        by_cases h1 : p₁ w₀ = true <;> by_cases h2 : p₂ w₀ = true
        · exact absurd ⟨h1, h2⟩ hd
        · have h2f : p₂ w₀ = false := Bool.eq_false_iff.mpr h2
          simp [h1, h2f]
        · have h1f : p₁ w₀ = false := Bool.eq_false_iff.mpr h1
          simp [h1f, h2]
        · have h1f : p₁ w₀ = false := Bool.eq_false_iff.mpr h1
          have h2f : p₂ w₀ = false := Bool.eq_false_iff.mpr h2
          simp [h1f, h2f]
      · simp at har
    | and m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj
    | or m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj
  | gate m => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj

private theorem evalGateRegion_congr {k : ℕ} {ws : List ℕ} {init : Bool}
    {p₁ p₂ : ℕ → Bool} {v₁ v₂ : ℕ → Bool}
    (hp : ∀ w ∈ ws, p₁ w = p₂ w)
    (hv : ∀ w ∈ ws, p₁ w = true → v₁ w = v₂ w) :
    evalGateRegion k ws init p₁ v₁ = evalGateRegion k ws init p₂ v₂ := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion, List.foldl_cons]
    have hpw := hp w List.mem_cons_self
    rw [hpw]
    cases h2 : p₂ w
    · exact ih (fun u hu => hp u (List.mem_cons_of_mem w hu))
        (fun u hu => hv u (List.mem_cons_of_mem w hu))
    · have hvw := hv w List.mem_cons_self (hpw.trans h2)
      rw [hvw]
      exact ih (fun u hu => hp u (List.mem_cons_of_mem w hu))
        (fun u hu => hv u (List.mem_cons_of_mem w hu))

private theorem foldl_and_eq_decide (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => acc && val w) true = decide (∀ w ∈ ws, val w = true) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => acc && val w) a = (a && decide (∀ w ∈ l, val w = true)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih]
      cases a <;> cases h : val w <;> simp [h]
  simpa using aux ws true

private theorem foldl_or_eq_decide (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => acc || val w) false = decide (∃ w ∈ ws, val w = true) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => acc || val w) a = (a || decide (∃ w ∈ l, val w = true)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih]
      cases a <;> cases h : val w <;> simp [h]
  simpa using aux ws false

private theorem foldl_xor_eq_countP (ws : List ℕ) (val : ℕ → Bool) :
    ws.foldl (fun acc w => xor acc (val w)) false = decide (ws.countP val % 2 ≠ 0) := by
  have aux : ∀ (l : List ℕ) (a : Bool),
      l.foldl (fun acc w => xor acc (val w)) a = xor a (decide (l.countP val % 2 ≠ 0)) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a
      simp only [List.foldl_cons, ih, List.countP_cons]
      cases a <;> cases val w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rcases Nat.mod_two_eq_zero_or_one (rest.countP val) with h | h <;>
        simp [Nat.add_mod, h]
  simpa using aux ws false

private theorem countP_eq_card_fin (ws : List ℕ) (val : ℕ → Bool) :
    ws.countP val = (Finset.univ.filter fun a : Fin ws.length => val ws[a.val] = true).card := by
  have hmap : ws = List.ofFn fun a : Fin ws.length => ws[a.val] :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp
  conv_lhs => rw [hmap]
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange ws.length).filter _)]
  congr 1
  ext a
  simp

/-- Folding over all wires of a valid `{NOT, AND, OR, XOR}` gate agrees with
`Unbounded.extInterpretation (modGate 2)`. -/
private theorem evalGateRegion_all_eq_interpretation (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (val : ℕ → Bool) :
    evalGateRegion (opKindOfNat op.toNat) ws (opInit (opKindOfNat op.toNat))
      (fun _ => true) val =
      Unbounded.extInterpretation (modGate 2) op
        (fun a => ws[a.val]?.elim false val) := by
  have hget {m : ℕ} (hm : ws.length = m) (a : Fin m) :
      ws[a.val]?.elim false val = val (ws[a.val]'(hm ▸ a.isLt)) := by
    rw [List.getElem?_eq_getElem (hm ▸ a.isLt)]
    rfl
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · simp at har
      · simp [evalGateRegion, opInit, opStep]
      · simp at har
    | and m =>
      change ws.length = m at har
      have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat) ws
          (opInit (opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat)) (fun _ => true) val =
          ws.foldl (fun acc w => acc && val w) true := by
        simp [evalGateRegion, opInit, opStep]
      rw [hbody, foldl_and_eq_decide, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      refine ⟨fun h a => by rw [hget har]; exact h _ (List.getElem_mem _), fun h w hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      exact (hget har ⟨i, har ▸ hi⟩).symm.trans (h ⟨i, har ▸ hi⟩)
    | or m =>
      change ws.length = m at har
      have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat) ws
          (opInit (opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat)) (fun _ => true) val =
          ws.foldl (fun acc w => acc || val w) false := by
        simp [evalGateRegion, opInit, opStep]
      rw [hbody, foldl_or_eq_decide, Unbounded.extInterpretation_ac, Unbounded.interpretation_or,
        Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      refine ⟨fun ⟨w, hw, hvw⟩ => ?_, fun ⟨a, ha⟩ =>
        ⟨ws[a.val]'(har ▸ a.isLt), List.getElem_mem _, (hget har a).symm.trans ha⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      exact ⟨⟨i, har ▸ hi⟩, (hget har ⟨i, har ▸ hi⟩).trans hvw⟩
  | gate m =>
    have hbody : evalGateRegion (opKindOfNat (Unbounded.ExtOp.gate m).toNat) ws
        (opInit (opKindOfNat (Unbounded.ExtOp.gate m).toNat)) (fun _ => true) val =
        ws.foldl (fun acc w => xor acc (val w)) false := by
      simp [evalGateRegion, opInit, opStep]
    rw [hbody, foldl_xor_eq_countP, countP_eq_card_fin, Unbounded.extInterpretation_gate, modGate]
    have hcard : (Finset.univ.filter fun a : Fin ws.length => val ws[a.val] = true).card =
        (Finset.univ.filter fun a : Fin m => ws[a.val]?.elim false val = true).card := by
      refine Finset.card_bij
        (fun (a : Fin ws.length) _ => (⟨a.val, lt_of_lt_of_eq a.isLt har⟩ : Fin m)) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [List.getElem?_eq_getElem a.isLt]
        exact ha
      · intro _ _ _ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro a ha
        have hlt : a.val < ws.length := lt_of_lt_of_eq a.isLt har.symm
        refine ⟨⟨a.val, hlt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [List.getElem?_eq_getElem hlt] at ha
        exact ha
    rw [hcard]

/-! ### 3. Unified one-pass block transition and binary `TreeEval` instance -/

/-- Unified one-pass evaluation of gate `j * b + t` within block transition `(j, i)`. -/
@[expose] def evalBlockGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) : Bool :=
  if h : j * b + t < gates.length then
    let g := gates[j * b + t]
    let k := opKindOfNat g.1.toNat
    let init := if i = 0 then opInit k else acc t
    g.2.foldl (fun cur w =>
      if i = 0 ∧ w < n then
        opStep k cur (x.getD w false)
      else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
        opStep k cur (V (w - (n + (i - 1) * b)))
      else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
        opStep k cur (out.getD (w - (n + j * b)) false)
      else
        cur) init
  else
    false

/-- Prefix of the block output list after computing the first `len` gates of block `j`. -/
@[expose] def evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).foldl (fun out t => out ++ [evalBlockGate n gates x b j i acc V out t]) []

theorem evalBlockPrefix_succ (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    evalBlockPrefix n gates x b j i acc V (len + 1) =
      evalBlockPrefix n gates x b j i acc V len ++
        [evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V len) len] := by
  simp only [evalBlockPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    (evalBlockPrefix n gates x b j i acc V len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [evalBlockPrefix_succ, ih]

private theorem getD_evalBlockPrefix_of_lt (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) {t len : ℕ} (ht : t < len) :
    (evalBlockPrefix n gates x b j i acc V len).getD t false =
      evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V t) t := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [evalBlockPrefix_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
    · rw [List.getD_append _ _ _ _ (by rw [length_evalBlockPrefix]; exact hlt)]
      exact ih hlt
    · rw [List.getD_append_right _ _ _ _ (by rw [length_evalBlockPrefix])]
      simp [length_evalBlockPrefix]

/-- Full `b`-bit list produced by unified block transition `(j, i)`. -/
@[expose] def evalBlockStepList (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : List Bool :=
  evalBlockPrefix n gates x b j i acc V b

/-- Unified `b`-bit block transition function. -/
@[expose] def evalBlockStep (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : Fin b → Bool :=
  fun t => (evalBlockStepList n gates x b j i acc V).getD t.val false

/-- Binary (`d = 2`) gate function at internal node `(j, i)` (`i ≥ 1`). -/
@[expose] def circuitGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) : Cslib.TreeEval.Ary.Gate 2 b :=
  fun children =>
    evalBlockStep n gates x b j i
      (fun t => if h : t < b then children 0 ⟨t, h⟩ else false)
      (fun t => if h : t < b then children 1 ⟨t, h⟩ else false)

/-- Height-`i` binary Tree Evaluation subtree rooted at coordinates `(j, i)` (`i ≤ j`). -/
@[expose] def circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) : (j i : ℕ) → i ≤ j → Tree 2 b i
  | j, 0, _ =>
    .leaf (evalBlockStep n gates x b j 0 (fun _ => false) (fun _ => false))
  | j, i' + 1, hij =>
    .node (circuitGate n gates x b j (i' + 1)) fun a =>
      if a.val = 0 then circuitSubtree n gates x b j i' (by omega)
      else circuitSubtree n gates x b i' i' le_rfl

/-- Walk a binary path from root `(j_out, j_out)`: child `0` keeps `j` and decrements `i`,
child `1` jumps to `(i - 1, i - 1)`. -/
@[expose] def nodeCoords (j_out : ℕ) (path : List ℕ) : ℕ × ℕ :=
  path.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j_out, j_out)

/-- Along any valid binary path `path` of length `≤ j_out`, `nodeAt` of the root subtree lands on
the exact leaf or internal gate indexed by `nodeCoords j_out (path.map Fin.val)`. -/
private theorem nodeAt_circuitSubtree_gen (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) :
    ∀ {j i : ℕ} (hij : i ≤ j) (path : List (Fin 2)),
      let ji := (path.map Fin.val).foldl
        (fun p c => (if c = 0 then p.1 else p.2 - 1, p.2 - 1)) (j, i)
      (circuitSubtree n gates x b j i hij).nodeAt path =
        if path.length < i then
          .gate (circuitGate n gates x b ji.1 ji.2)
        else if path.length = i then
          .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
        else
          .none := by
  intro j i
  induction i generalizing j with
  | zero =>
    intro hij path
    cases path with
    | nil => simp [circuitSubtree]
    | cons a rest => simp [circuitSubtree, Tree.nodeAt]
  | succ i' ih =>
    intro hij path
    cases path with
    | nil => simp [circuitSubtree]
    | cons a rest =>
      simp only [circuitSubtree, Tree.nodeAt_node_cons, List.map_cons, List.foldl_cons,
        List.length_cons]
      have hsub : i' + 1 - 1 = i' := by omega
      rw [hsub]
      by_cases ha : a.val = 0
      · simp only [ha, ↓reduceIte]
        have hih := ih (j := j) (by omega) rest
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using hih
      · simp only [ha, ↓reduceIte]
        have hih := ih (j := i') le_rfl rest
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using hih

theorem nodeAt_circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j_out : ℕ) (path : List (Fin 2)) :
    let ji := nodeCoords j_out (path.map Fin.val)
    (circuitSubtree n gates x b j_out j_out le_rfl).nodeAt path =
      if path.length < j_out then
        .gate (circuitGate n gates x b ji.1 ji.2)
      else if path.length = j_out then
        .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
      else
        .none :=
  nodeAt_circuitSubtree_gen n gates x b le_rfl path

/-- Coordinate invariant along any path: `ji.2 = j_out - path.length` and `ji.2 ≤ ji.1 ≤ j_out`. -/
theorem nodeCoords_bounds (j_out : ℕ) (path : List ℕ) :
    (nodeCoords j_out path).2 = j_out - path.length ∧
      (nodeCoords j_out path).2 ≤ (nodeCoords j_out path).1 ∧
      (nodeCoords j_out path).1 ≤ j_out := by
  have aux : ∀ (l : List ℕ) (j i : ℕ), i ≤ j → j ≤ j_out →
      let p := l.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j, i)
      p.2 = i - l.length ∧ p.2 ≤ p.1 ∧ p.1 ≤ j_out := by
    intro l
    induction l with
    | nil => intro j i hij hj; exact ⟨by simp, hij, hj⟩
    | cons c rest ih =>
      intro j i hij hj
      simp only [List.length_cons, List.foldl_cons]
      have hrec := ih (if c = 0 then j else i - 1) (i - 1)
        (by split_ifs <;> omega) (by split_ifs <;> omega)
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩
  exact aux path j_out j_out le_rfl le_rfl

/-! ### 4. Exact correctness of the binary Tree-Evaluation reduction -/

private theorem evalBlockGate_eq_evalGateRegion (n : ℕ)
    (gates : List (Unbounded.ExtOp × List ℕ)) (x : List Bool) (b j i : ℕ)
    (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) (val : ℕ → Bool)
    (hv : j * b + t < gates.length)
    (hval : ∀ w ∈ gates[j * b + t].2,
      (i = 0 ∧ w < n → x.getD w false = val w) ∧
      (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b → V (w - (n + (i - 1) * b)) = val w) ∧
      (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t → out.getD (w - (n + j * b)) false = val w)) :
    evalBlockGate n gates x b j i acc V out t =
      evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
        (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc t)
        (fun w =>
          decide ((i = 0 ∧ w < n) ∨
            (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
            (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)))
        val := by
  simp only [evalBlockGate, hv, ↓reduceDIte, evalGateRegion]
  set k := opKindOfNat gates[j * b + t].1.toNat
  set init := if i = 0 then opInit k else acc t
  have hfold : ∀ (l : List ℕ) (a : Bool),
      (∀ w ∈ l,
        (i = 0 ∧ w < n → x.getD w false = val w) ∧
        (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b → V (w - (n + (i - 1) * b)) = val w) ∧
        (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t → out.getD (w - (n + j * b)) false = val w)) →
      l.foldl (fun cur w =>
        if i = 0 ∧ w < n then opStep k cur (x.getD w false)
        else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
          opStep k cur (V (w - (n + (i - 1) * b)))
        else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
          opStep k cur (out.getD (w - (n + j * b)) false)
        else cur) a =
      l.foldl (fun cur w =>
        if decide ((i = 0 ∧ w < n) ∨
          (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
          (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)) then opStep k cur (val w) else cur) a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons w rest ih =>
      intro a h
      obtain ⟨h1, h2, h3⟩ := h w List.mem_cons_self
      simp only [List.foldl_cons]
      have hstep : (if i = 0 ∧ w < n then opStep k a (x.getD w false)
          else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
            opStep k a (V (w - (n + (i - 1) * b)))
          else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
            opStep k a (out.getD (w - (n + j * b)) false)
          else a) =
          (if decide ((i = 0 ∧ w < n) ∨
            (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
            (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)) then opStep k a (val w) else a) := by
        by_cases c1 : i = 0 ∧ w < n
        · rw [ite_eq_left c1, ite_eq_left (decide_eq_true (Or.inl c1)), h1 c1]
        · by_cases c2 : 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b
          · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left (decide_eq_true (Or.inr (Or.inl c2))),
              h2 c2]
          · by_cases c3 : i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3,
                ite_eq_left (decide_eq_true (Or.inr (Or.inr c3))), h3 c3]
            · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
                ite_eq_right (by simp only [decide_eq_true_eq, not_or]; exact ⟨c1, c2, c3⟩)]
      rw [hstep]
      exact ih _ fun u hu => h u (List.mem_cons_of_mem w hu)
  exact hfold gates[j * b + t].2 init hval

/-- Unified prefix invariant for `evalBlockPrefix` at any level `i ≤ j`: folds either input wires
(`i = 0`) or block `i - 1` (`0 < i`), and completes intra-block wires whenever `i = j`. -/
private theorem evalBlockPrefix_correct {gates : List (Unbounded.ExtOp × List ℕ)}
    {x : List Bool} {b j i : ℕ} (hij : i ≤ j)
    (hwf : Program.IsCodeFrom Unbounded.extSignature x.length 0 gates)
    (accFn vFn : ℕ → Bool)
    (hacc : 0 < i → ∀ t < b, accFn t =
      if hv : j * b + t < gates.length then
        evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
          (opInit (opKindOfNat gates[j * b + t].1.toNat))
          (fun w => decide (w < x.length + (i - 1) * b))
          (fun w => (evalCode (Unbounded.extInterpretation (modGate 2)) false x gates).getD w false)
      else false)
    (hvFn : 0 < i → ∀ t < b, vFn t =
      if (i - 1) * b + t < gates.length then
        (evalCode (Unbounded.extInterpretation (modGate 2)) false x gates).getD
          (x.length + ((i - 1) * b + t)) false
      else false) :
    let trace := evalCode (Unbounded.extInterpretation (modGate 2)) false x gates
    ∀ (len : ℕ), len ≤ b → ∀ t < len,
      (evalBlockPrefix x.length gates x b j i accFn vFn len).getD t false =
        if hv : j * b + t < gates.length then
          if i < j then
            evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
              (opInit (opKindOfNat gates[j * b + t].1.toNat))
              (fun w => decide (w < x.length + i * b))
              (fun w => trace.getD w false)
          else
            trace.getD (x.length + (j * b + t)) false
        else false := by
  intro trace len hlen
  induction len with
  | zero =>
    intro t ht
    omega
  | succ len ih =>
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | heq
    · rw [evalBlockPrefix_succ,
        List.getD_append _ _ _ _ (by rw [length_evalBlockPrefix]; exact hlt)]
      exact ih (by omega) t hlt
    · subst t
      rw [getD_evalBlockPrefix_of_lt _ _ _ _ _ _ _ _ (Nat.lt_succ_self len)]
      by_cases hv : j * b + len < gates.length
      · simp only [hv, ↓reduceDIte]
        have hgate_wf := hwf.getElem (j * b + len) hv
        have hval : ∀ w ∈ gates[j * b + len].2,
            (i = 0 ∧ w < x.length → x.getD w false = trace.getD w false) ∧
            (0 < i ∧ x.length + (i - 1) * b ≤ w ∧ w < x.length + i * b →
              vFn (w - (x.length + (i - 1) * b)) = trace.getD w false) ∧
            (i = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len →
              (evalBlockPrefix x.length gates x b j i accFn vFn len).getD
                (w - (x.length + j * b)) false = trace.getD w false) := by
          intro w _
          refine ⟨fun h => (getD_evalCode_of_lt _ _ _ _ h.2).symm, fun h => ?_, fun h => ?_⟩
          · have hmul : i * b = (i - 1) * b + b := by
              cases i with | zero => omega | succ i' => simp [Nat.add_mul]
            have hu : w - (x.length + (i - 1) * b) < b := by omega
            rw [hvFn h.1 _ hu]
            have hmul2 : i * b ≤ j * b := Nat.mul_le_mul_right b hij
            have hvi : (i - 1) * b + (w - (x.length + (i - 1) * b)) < gates.length := by omega
            simp only [hvi, ↓reduceIte]
            congr 1
            omega
          · have hu : w - (x.length + j * b) < len := by omega
            rw [ih (by omega) _ hu]
            have hvu : j * b + (w - (x.length + j * b)) < gates.length := by omega
            have hnotlt : ¬ (i < j) := by omega
            simp only [hvu, ↓reduceDIte, hnotlt, ↓reduceIte]
            congr 1
            omega
        rw [evalBlockGate_eq_evalGateRegion x.length gates x b j i accFn vFn _ len
          (fun w => trace.getD w false) hv hval]
        have hcombined :
            evalGateRegion (opKindOfNat gates[j * b + len].1.toNat) gates[j * b + len].2
              (if i = 0 then opInit (opKindOfNat gates[j * b + len].1.toNat) else accFn len)
              (fun w => decide ((i = 0 ∧ w < x.length) ∨
                (0 < i ∧ x.length + (i - 1) * b ≤ w ∧ w < x.length + i * b) ∨
                (i = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len)))
              (fun w => trace.getD w false) =
            evalGateRegion (opKindOfNat gates[j * b + len].1.toNat) gates[j * b + len].2
              (opInit (opKindOfNat gates[j * b + len].1.toNat))
              (fun w => decide (w < x.length + i * b ∨
                (i = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len)))
              (fun w => trace.getD w false) := by
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
            refine evalGateRegion_congr (fun w _ => ?_) (fun _ _ _ => rfl)
            simp only [lt_irrefl, false_and, true_and, false_or]
          · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
            have hmul : i * b = (i - 1) * b + b := by
              cases i with | zero => omega | succ i' => simp [Nat.add_mul]
            have hmul2 : i * b ≤ j * b := Nat.mul_le_mul_right b hij
            simp only [hi0, ↓reduceIte]
            rw [hacc hipos len (by omega)]
            simp only [hv, ↓reduceDIte]
            rw [evalGateRegion_union gates[j * b + len].1 gates[j * b + len].2 hgate_wf.1]
            · refine evalGateRegion_congr (fun w _ => ?_) (fun _ _ _ => rfl)
              rw [Bool.eq_iff_iff]
              simp only [Bool.or_eq_true, decide_eq_true_eq, hipos, false_and, true_and, false_or]
              omega
            · intro w _ hboth
              simp only [decide_eq_true_eq, false_and, false_or] at hboth
              omega
        rw [hcombined]
        by_cases hlt_j : i < j
        · simp only [hlt_j, ↓reduceIte]
          refine evalGateRegion_congr (fun w _ => ?_) (fun _ _ _ => rfl)
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          omega
        · have heq_j : j = i := by omega
          simp only [hlt_j, ↓reduceIte]
          refine (evalGateRegion_congr (p₂ := fun _ => true)
            (fun w hw => ?_) (fun _ _ _ => rfl)).trans ?_
          · have hwlt := hgate_wf.2 w hw
            rw [decide_eq_true_iff]
            subst heq_j
            omega
          · rw [evalGateRegion_all_eq_interpretation _ _ hgate_wf.1,
              getD_evalCode _ _ _ hwf (List.getElem?_eq_getElem hv)]
      · simp only [evalBlockGate, hv, ↓reduceDIte]

/-- **Main algebraic correctness of the binary Tree Evaluation reduction**:
for any well-formed `{NOT, AND, OR, XOR}` gate list `gates` on `x.length` inputs and positive
block width `b`, every subtree `(j, i)` (`i ≤ j`) evaluates to:
* for `i < j`: the partial fold `acc_{j, i}` over wires `< x.length + i * b`;
* for `i = j`: the exact `evalCode` gate values of block `j`. -/
private theorem eval_circuitSubtree {gates : List (Unbounded.ExtOp × List ℕ)}
    {x : List Bool} {b : ℕ}
    (hwf : Program.IsCodeFrom Unbounded.extSignature x.length 0 gates) :
    let trace := evalCode (Unbounded.extInterpretation (modGate 2)) false x gates
    ∀ (j i : ℕ) (hij : i ≤ j) (t : Fin b),
      (circuitSubtree x.length gates x b j i hij).eval t =
        if hv : j * b + t.val < gates.length then
          if i < j then
            evalGateRegion (opKindOfNat gates[j * b + t.val].1.toNat) gates[j * b + t.val].2
              (opInit (opKindOfNat gates[j * b + t.val].1.toNat))
              (fun w => decide (w < x.length + i * b))
              (fun w => trace.getD w false)
          else
            trace.getD (x.length + (j * b + t.val)) false
        else false := by
  intro trace j i
  induction i generalizing j with
  | zero =>
    intro hij t
    simpa only [circuitSubtree, Tree.eval_leaf, evalBlockStep, evalBlockStepList] using
      evalBlockPrefix_correct hij hwf (fun _ => false) (fun _ => false)
        (fun h => by omega) (fun h => by omega) b le_rfl t.val t.isLt
  | succ i' ih =>
    intro hij t
    let accFn : ℕ → Bool := fun u =>
      if h : u < b then (circuitSubtree x.length gates x b j i' (by omega)).eval ⟨u, h⟩ else false
    let vFn : ℕ → Bool := fun u =>
      if h : u < b then (circuitSubtree x.length gates x b i' i' le_rfl).eval ⟨u, h⟩ else false
    have hacc_eq : ∀ u < b, accFn u =
        if hv : j * b + u < gates.length then
          evalGateRegion (opKindOfNat gates[j * b + u].1.toNat) gates[j * b + u].2
            (opInit (opKindOfNat gates[j * b + u].1.toNat))
            (fun w => decide (w < x.length + i' * b))
            (fun w => trace.getD w false)
        else false := fun u hu => by
      have h1 := ih j (by omega) ⟨u, hu⟩
      have hlt_ij : i' < j := by omega
      simp only [accFn, hu, ↓reduceDIte, h1, hlt_ij, ↓reduceIte]
    have hv_eq : ∀ u < b, vFn u =
        if i' * b + u < gates.length then trace.getD (x.length + (i' * b + u)) false
        else false := fun u hu => by
      have h1 := ih i' le_rfl ⟨u, hu⟩
      simp only [vFn, hu, ↓reduceDIte, h1, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> rfl
    have hstep : (circuitSubtree x.length gates x b j (i' + 1) hij).eval t =
        (evalBlockPrefix x.length gates x b j (i' + 1) accFn vFn b).getD t.val false := by
      simp only [circuitSubtree, Tree.eval_node, circuitGate, evalBlockStep, evalBlockStepList,
        accFn, vFn]
      rfl
    rw [hstep]
    exact evalBlockPrefix_correct hij hwf accFn vFn
      (fun _ => hacc_eq) (fun _ => hv_eq) b le_rfl t.val t.isLt

/-- **Exact circuit evaluation via binary Tree Evaluation**: whenever the output wire of `c` is a
gate wire `n + g_out`, evaluating the height-`(g_out / b)` binary tree `circuitSubtree` at bit
`g_out % b` equals `c.eval (Unbounded.extInterpretation (modGate 2)) x 0`. -/
theorem eval_circuitSubtree_output {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {b : ℕ} (hb : 0 < b) {g_out : ℕ}
    (hout : (c.outputs 0).toNat = n + g_out) :
    (circuitSubtree n c.code.1 (List.ofFn x) b (g_out / b) (g_out / b) le_rfl).eval
      ⟨g_out % b, Nat.mod_lt _ hb⟩ =
      c.eval (Unbounded.extInterpretation (modGate 2)) x 0 := by
  have hwf : Program.IsCodeFrom Unbounded.extSignature (List.ofFn x).length 0 c.code.1 := by
    rw [List.length_ofFn, ← Program.isSome_ofCode_iff, Circuit.code, Program.ofCode_code]
    rfl
  have hlen_x : (List.ofFn x).length = n := List.length_ofFn
  have hg_lt : g_out < c.code.1.length := by
    have hlt := (c.outputs 0).toNat_lt
    rw [Circuit.code, Program.length_code]
    omega
  have hdiv_mod : g_out / b * b + g_out % b = g_out := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod g_out b
  have hev := eval_circuitSubtree hwf (g_out / b) (g_out / b) le_rfl ⟨g_out % b, Nat.mod_lt _ hb⟩
  simp only [hlen_x, hdiv_mod, hg_lt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte] at hev
  rw [hev, Circuit.eval_eq_getD, hout]

end Cslib.Complexity.UnboundedCircuitSpace
