/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.MassProduction.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Boolean.Synthesis
import Cslib.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uhlig's mass-production theorem

Every Boolean function on `n` inputs can be evaluated on `2 ^ d(n)` independent inputs with
`(1 + o(1)) 2 ^ n / n` gates, as long as `d(n) log₂ n = o(n)` [Uhlig1992]. This is Lupanov's
worst-case bound for a single copy: up to this many copies of any function fit within the
asymptotic single-copy ceiling `2 ^ n / n`. The theorem does not compare them with the complexity
of the particular function.

This module develops the complete construction in four stages:

1. **Uhlig's recovery code** (`Cslib.BitString.Uhlig`): stores bits `x 0, …, x (M - 1)` as adjacent
   XOR sums (`code`) so that any two requests recover their bits from disjoint code segments
   (`first`, `second`, `sum_first_code_route`, `sum_second_code_route`).
2. **One layer** (`Cslib.Circuits.Boolean.MassProduction.Uhlig`): turns `t` copies of `2 ^ p + 1`
   resource functions on `w` bits into `2 t` copies of `f` on `p + w` bits at overhead linear in `t`
   (`Uhlig.complexity_directProduct_two_mul_le`).
3. **Iterated layers and asymptotics**: `d` layers with prefixes of `2 log₂ n + 2` bits and
   Lupanov's synthesis on the remaining `m` inputs yield Uhlig's theorem for circuit size
   (`eventually_mul_complexity_directProduct_le`) and mass complexity
   (`eventually_mul_massComplexity_le`).
4. **Constant copies and table circuits**: specializing `IsUhligDepth` to constant depth yields
   asymptotic bounds for any constant number `c` of copies and circuits reading a hard-wired table
   at `c` computed addresses (`eventually_mul_complexity_table_le`).

The statements are denominator-free: for every precision `P`, eventually
`P * n * cost ≤ (P + 1) * 2 ^ n`. For `P > 0` this is `cost ≤ (1 + 1 / P) 2 ^ n / n`; the
precision `P = 0` is allowed but says nothing. The copy count may be any number up to
`2 ^ d(n)`, including zero. Sizes count all gates; `massComplexity` charges NOT, AND and OR
once and constants never. These are bounds on circuit size, not on the running time of a circuit
constructor.

## Main definitions

* `Cslib.BitString.Uhlig.code`, `Cslib.BitString.Uhlig.first`, `Cslib.BitString.Uhlig.second`:
  Uhlig's adjacent-sum recovery code and disjoint request selectors.
* `Cslib.Circuits.Boolean.MassProduction.Uhlig.restriction`,
  `Cslib.Circuits.Boolean.MassProduction.Uhlig.resource`,
  `Cslib.Circuits.Boolean.MassProduction.Uhlig.layerOverhead`: prefix restrictions, resource
  functions, and per-pair overhead of one layer.
* `Cslib.Circuits.Boolean.MassProduction.IsUhligDepth`: `d(n) log₂ n = o(n)`, discretely.

## Main results

* `Cslib.BitString.Uhlig.sum_range_code`, `Cslib.BitString.Uhlig.sum_Ico_code`,
  `Cslib.BitString.Uhlig.second_eq_false_of_first`,
  `Cslib.BitString.Uhlig.sum_first_code_route`, `Cslib.BitString.Uhlig.sum_second_code_route`:
  recovery and disjointness of Uhlig's code.
* `Cslib.Circuits.Boolean.MassProduction.Uhlig.complexity_directProduct_two_mul_le`: one layer
  doubles the copy count.
* `Cslib.Circuits.Boolean.MassProduction.complexity_directProduct_two_pow_le`: the finite
  recursion.
* `Cslib.Circuits.Boolean.MassProduction.mul_complexity_directProduct_le`: the finite theorem,
  with every parameter condition explicit.
* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_complexity_directProduct_le`: Uhlig's
  theorem for circuit size.
* `Cslib.Circuits.Boolean.MassProduction.eventually_mul_massComplexity_le`: Uhlig's theorem for
  mass complexity.
* `Cslib.Circuits.Boolean.MassProduction.isUhligDepth_const`,
  `Cslib.Circuits.Boolean.MassProduction.eventually_mul_complexity_directProduct_le_of_le`,
  `Cslib.Circuits.Boolean.MassProduction.complexity_table_le`,
  `Cslib.Circuits.Boolean.MassProduction.eventually_mul_complexity_table_le`: constant-copy and
  hard-wired table circuit bounds.

## References

* [D. Uhlig, *Networks computing Boolean functions for multiple input values*][Uhlig1992].
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987], Theorem 10.2.3.
* [O. B. Lupanov, *On a Method of Circuit Synthesis*][Lupanov1958], for single copies.
* Simplifies MassProduction/Uhlig.lean, MassProduction/UhligRoutingCircuit.lean,
  MassProduction/UhligDecoder.lean, MassProduction/UhligLayer.lean,
  MassProduction/UhligRecursion.lean, MassProduction/UhligParameters.lean,
  MassProduction/UhligAsymptoticBounds.lean, MassProduction/UhligTheorem.lean and
  MassProduction/LupanovSynthesis.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

@[expose] public section

/-! ### Uhlig's recovery code -/

namespace Cslib.BitString.Uhlig

open Finset

/-- Uhlig's code of a bit sequence: position `0` holds `x 0` and position `j + 1` holds
`x j ^^ x (j + 1)`. -/
def code (x : ℕ → Bool) : ℕ → Bool
  | 0 => x 0
  | j + 1 => x j ^^ x (j + 1)

/-- The code positions up to `a` sum to `x a`. -/
theorem sum_range_code (x : ℕ → Bool) (a : ℕ) : ∑ j ∈ range (a + 1), code x j = x a := by
  induction a with
  | zero => simp [code]
  | succ a ih =>
    rw [sum_range_succ, ih, code]
    cases x a <;> cases x (a + 1) <;> rfl

/-- If `x M` vanishes, the code positions after `a`, up to `M`, also sum to `x a`. -/
theorem sum_Ico_code {x : ℕ → Bool} {M a : ℕ} (hx : x M = false) (ha : a ≤ M) :
    ∑ j ∈ Ico (a + 1) (M + 1), code x j = x a := by
  have h := sum_range_add_sum_Ico (code x) (Nat.succ_le_succ ha)
  rw [sum_range_code, sum_range_code, hx] at h
  revert h
  cases x a <;> cases ∑ j ∈ Ico (a + 1) (M + 1), code x j <;> decide

/-- With requests `a` and `b`, the first request uses position `j` when the requests are in
order and `j ≤ a`, or out of order and `a < j`. -/
def first (a b j : ℕ) : Bool :=
  decide (a ≤ b ↔ j ≤ a)

/-- With requests `a` and `b`, the second request uses position `j` when the requests are in
order and `b < j`, or out of order and `j ≤ b`. -/
def second (a b j : ℕ) : Bool :=
  decide (a ≤ b ↔ b < j)

/-- No code position serves both requests, including when `a = b`. -/
theorem second_eq_false_of_first {a b j : ℕ} (h : first a b j = true) : second a b j = false := by
  simp only [first, second, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

private theorem sum_and_eq_sum_filter (s : Finset ℕ) (c v : ℕ → Bool) :
    ∑ j ∈ s, (c j && v j) = ∑ j ∈ s.filter (fun j => c j = true), v j := by
  rw [sum_filter]
  exact sum_congr rfl fun j _ => by cases c j <;> rfl

/-- The first request recovers `x a` from its positions. The other index is arbitrary. -/
theorem sum_first_code {x : ℕ → Bool} {M a : ℕ} (hx : x M = false) (ha : a < M) (b : ℕ) :
    ∑ j ∈ range (M + 1), (first a b j && code x j) = x a := by
  rw [sum_and_eq_sum_filter]
  by_cases hab : a ≤ b
  · rw [show (range (M + 1)).filter (fun j => first a b j = true) = range (a + 1) by
      ext j; simp only [mem_filter, mem_range, first, decide_eq_true_eq]; omega]
    exact sum_range_code x a
  · rw [show (range (M + 1)).filter (fun j => first a b j = true) = Ico (a + 1) (M + 1) by
      ext j; simp only [mem_filter, mem_range, mem_Ico, first, decide_eq_true_eq]; omega]
    exact sum_Ico_code hx ha.le

/-- The second request recovers `x b` from its positions. The other index is arbitrary. -/
theorem sum_second_code {x : ℕ → Bool} {M b : ℕ} (hx : x M = false) (hb : b < M) (a : ℕ) :
    ∑ j ∈ range (M + 1), (second a b j && code x j) = x b := by
  rw [sum_and_eq_sum_filter]
  by_cases hab : a ≤ b
  · rw [show (range (M + 1)).filter (fun j => second a b j = true) = Ico (b + 1) (M + 1) by
      ext j; simp only [mem_filter, mem_range, mem_Ico, second, decide_eq_true_eq]; omega]
    exact sum_Ico_code hx hb.le
  · rw [show (range (M + 1)).filter (fun j => second a b j = true) = range (b + 1) by
      ext j; simp only [mem_filter, mem_range, second, decide_eq_true_eq]; omega]
    exact sum_range_code x b

/-- Route the first input `z` to the first request's positions and `z'` to all others. Then
the first request recovers its bit of `z`. -/
theorem sum_first_code_route {Z : Type*} {h : Z → ℕ → Bool} {M a : ℕ}
    (hM : ∀ z, h z M = false) (ha : a < M) (b : ℕ) (z z' : Z) :
    ∑ j ∈ range (M + 1), (first a b j && code (h (if first a b j then z else z')) j) =
      h z a := by
  rw [← sum_first_code (hM z) ha b]
  exact sum_congr rfl fun j _ => by cases first a b j <;> rfl

/-- With the same routing, the second request recovers its bit of `z'`. -/
theorem sum_second_code_route {Z : Type*} {h : Z → ℕ → Bool} {M b : ℕ}
    (hM : ∀ z, h z M = false) (hb : b < M) (a : ℕ) (z z' : Z) :
    ∑ j ∈ range (M + 1), (second a b j && code (h (if first a b j then z else z')) j) =
      h z' b := by
  rw [← sum_second_code (hM z') hb a]
  refine sum_congr rfl fun j _ => ?_
  cases hf : first a b j
  · rfl
  · simp [second_eq_false_of_first hf]

end Cslib.BitString.Uhlig

/-! ### One layer of Uhlig's construction -/

namespace Cslib.Circuits.Boolean.MassProduction.Uhlig

open Finset BitString.Uhlig

variable {p w t : ℕ}

/-- The restriction of `f` to prefix number `a`, as a function of the suffix `z`. It is false
when `a` numbers no prefix. -/
def restriction (f : BooleanFunction (p + w)) (z : BitString w) (a : ℕ) : Bool :=
  if h : a < 2 ^ p then f (Fin.append ((BitString.equivFin p).symm ⟨a, h⟩) z) else false

/-- Resource `j` of Uhlig's construction: position `j` of the code of the restrictions. -/
def resource (f : BooleanFunction (p + w)) (j : ℕ) : BooleanFunction w :=
  fun z => code (restriction f z) j

/-- At index `2 ^ p`, out of range of `p`-bit prefixes, `restriction f z (2 ^ p)` is `false`. -/
@[simp] theorem restriction_two_pow (f : BooleanFunction (p + w)) (z : BitString w) :
    restriction f z (2 ^ p) = false := by
  simp [restriction]

/-- Restricting to the number of the actual prefix evaluates `f`. -/
theorem restriction_equivFin (f : BooleanFunction (p + w)) (x : BitString (p + w)) :
    restriction f (x ∘ Fin.natAdd p) (BitString.equivFin p (x ∘ Fin.castAdd w)) = f x := by
  simp only [restriction, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  exact congrArg f Fin.append_castAdd_natAdd

/-- The number of the prefix of copy `c`. -/
def rank {k : ℕ} (x : BitString (k * (p + w))) (c : Fin k) : ℕ :=
  BitString.equivFin p (BitString.block x c ∘ Fin.castAdd w)

/-- Copy `s` of pair `i`: pair `i` consists of copies `i` and `t + i`. -/
abbrev pairCopy (s : Fin 2) (i : Fin t) : Fin (2 * t) :=
  finProdFinEquiv (s, i)

/-- The prefix wires of both copies of pair `i`. -/
def pairWires (i : Fin t) : Fin (p + p) → Fin (2 * t * (p + w)) :=
  Fin.append (fun a => finProdFinEquiv (pairCopy 0 i, Fin.castAdd w a))
    (fun a => finProdFinEquiv (pairCopy 1 i, Fin.castAdd w a))

/-- Whether copy `s` of a pair uses code position `j`, read from the pair's two prefixes. -/
def pairSelect (s : Fin 2) (j : ℕ) (q : BitString (p + p)) : Bool :=
  ![first, second] s (BitString.equivFin p (q ∘ Fin.castAdd p))
    (BitString.equivFin p (q ∘ Fin.natAdd p)) j

/-- Composing `pairSelect` with `pairWires i` selects code positions from the prefix ranks of the
two copies in pair `i`. -/
theorem pairSelect_comp_pairWires (s : Fin 2) (j : ℕ) (i : Fin t)
    (x : BitString (2 * t * (p + w))) :
    pairSelect s j (x ∘ pairWires i) =
      ![first, second] s (rank x (pairCopy 0 i)) (rank x (pairCopy 1 i)) j := by
  have h0 : (x ∘ pairWires i) ∘ Fin.castAdd p =
      BitString.block x (pairCopy 0 i) ∘ Fin.castAdd w := by
    funext a
    simp only [pairWires, BitString.block, Function.comp_apply, Fin.append_left]
  have h1 : (x ∘ pairWires i) ∘ Fin.natAdd p =
      BitString.block x (pairCopy 1 i) ∘ Fin.castAdd w := by
    funext a
    simp only [pairWires, BitString.block, Function.comp_apply, Fin.append_right]
  simp only [pairSelect, rank, h0, h1]

/-- The suffix bit `k` routed to resource `j` from pair `i`. -/
def routedBit (j : ℕ) (i : Fin t) (k : Fin w) (x : BitString (2 * t * (p + w))) : Bool :=
  if first (rank x (pairCopy 0 i)) (rank x (pairCopy 1 i)) j then
    x (finProdFinEquiv (pairCopy 0 i, Fin.natAdd p k))
  else x (finProdFinEquiv (pairCopy 1 i, Fin.natAdd p k))

/-- The gate budget of one disjunctive normal form over the two prefixes of a pair. -/
abbrev selectorCost (p : ℕ) : ℕ :=
  2 ^ (p + p) * (2 * (p + p) + 2) + 1

/-- The gates spent on each pair, besides the resource circuits. -/
def layerOverhead (p w : ℕ) : ℕ :=
  (2 ^ p + 1) * (w * (2 * selectorCost p + 4) + 2 * (selectorCost p + 5)) + 2

private theorem synthesis_routedBit (j : ℕ) (i : Fin t) (k : Fin w) :
    Synthesis interpretation (inputs (2 * t * (p + w))) {routedBit j i k}
      (2 * selectorCost p + 4) := by
  have hφ := Synthesis.selected (pairWires (p := p) (w := w) i) (pairSelect 0 j)
  have hy (s : Fin 2) : Synthesis interpretation (inputs (2 * t * (p + w)))
      {fun x => x (finProdFinEquiv (pairCopy s i, Fin.natAdd p k))} 0 :=
    Synthesis.of_mem ⟨_, rfl⟩
  refine ((hφ.and (hy 0)).or (hφ.not.and (hy 1))).congr_iff (fun x => ?_) |>.mono
    Set.Subset.rfl Set.Subset.rfl (by unfold selectorCost; omega)
  simp only [routedBit, pairSelect_comp_pairWires, Matrix.cons_val_zero]
  by_cases h : first (rank x (pairCopy 0 i)) (rank x (pairCopy 1 i)) j = true <;> simp [h]

/-- The decoded output of copy `s` of pair `i`, reading the bank outputs after the inputs. -/
def decoded (s : Fin 2) (i : Fin t) (y : BitString (2 * t * (p + w) + (2 ^ p + 1) * t)) :
    Bool :=
  ∑ j : Fin (2 ^ p + 1), (pairSelect s j (y ∘ Fin.castAdd _ ∘ pairWires i) &&
    y (Fin.natAdd _ (finProdFinEquiv (j, i))))

private theorem synthesis_decoded (s : Fin 2) (i : Fin t) :
    Synthesis interpretation (inputs (2 * t * (p + w) + (2 ^ p + 1) * t)) {decoded s i}
      ((2 ^ p + 1) * (selectorCost p + 5) + 1) := by
  refine (Synthesis.sum (s := inputs (2 * t * (p + w) + (2 ^ p + 1) * t)) univ
    (fun (j : Fin (2 ^ p + 1)) y => pairSelect s j (y ∘ Fin.castAdd _ ∘ pairWires i) &&
      y (Fin.natAdd _ (finProdFinEquiv (j, i)))) (fun _ => selectorCost p + 1)
    fun j _ => (Synthesis.selected _ _).and (Synthesis.of_mem ⟨_, rfl⟩)).mono
    Set.Subset.rfl Set.Subset.rfl (by simp)

/-- If the decoder reads the inputs and, for every resource, its value on the routed
suffixes of pair `i`, then copy `s` of pair `i` decodes to `f` on that copy's input. -/
theorem decoded_eq (f : BooleanFunction (p + w)) (s : Fin 2) (i : Fin t)
    (x : BitString (2 * t * (p + w))) (y : BitString (2 * t * (p + w) + (2 ^ p + 1) * t))
    (hx : y ∘ Fin.castAdd _ = x)
    (hy : ∀ j : Fin (2 ^ p + 1), y (Fin.natAdd _ (finProdFinEquiv (j, i))) =
      resource f j (if first (rank x (pairCopy 0 i)) (rank x (pairCopy 1 i)) j then
        BitString.block x (pairCopy 0 i) ∘ Fin.natAdd p
      else BitString.block x (pairCopy 1 i) ∘ Fin.natAdd p)) :
    decoded s i y = f (BitString.block x (pairCopy s i)) := by
  have hrank (c : Fin (2 * t)) : rank x c < 2 ^ p := Fin.is_lt _
  simp only [decoded] at hy ⊢
  rw [← Function.comp_assoc, hx]
  simp only [pairSelect_comp_pairWires, hy, resource]
  rw [Fin.sum_univ_eq_sum_range fun j => ![first, second] s (rank x (pairCopy 0 i))
    (rank x (pairCopy 1 i)) j && code (restriction f (if first (rank x (pairCopy 0 i))
      (rank x (pairCopy 1 i)) j then BitString.block x (pairCopy 0 i) ∘ Fin.natAdd p
    else BitString.block x (pairCopy 1 i) ∘ Fin.natAdd p)) j]
  match s with
  | 0 =>
    rw [Matrix.cons_val_zero, sum_first_code_route (restriction_two_pow f) (hrank _)]
    exact restriction_equivFin f _
  | 1 =>
    change ∑ j ∈ range _, (second _ _ j && _) = _
    rw [sum_second_code_route (restriction_two_pow f) (hrank _)]
    exact restriction_equivFin f _

/-- **One layer of Uhlig's construction.** If every function on `w` inputs has `t`
independent copies of size at most `B`, then every function on `p + w` inputs has `2 t`
independent copies of size at most `(2 ^ p + 1) * B + t * layerOverhead p w`. -/
theorem complexity_directProduct_two_mul_le {B : ℕ}
    (hB : ∀ g : BooleanFunction w, complexity interpretation (directProduct g t) ≤ B)
    (f : BooleanFunction (p + w)) :
    complexity interpretation (directProduct f (2 * t)) ≤
      (2 ^ p + 1) * B + t * layerOverhead p w := by
  -- The front passes the inputs through and routes suffixes to the resource bank.
  let front : Fin (2 * t * (p + w) + (2 ^ p + 1) * (t * w)) →
      BooleanFunction (2 * t * (p + w)) :=
    Fin.append (fun l x => x l) fun q x =>
      routedBit (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).2 x
  obtain ⟨cFront, hcFront, hsFront⟩ := Synthesis.exists_circuit_outputs
    (Synthesis.family front (Fin.append (fun _ => 0) fun _ => 2 * selectorCost p + 4)
      (Fin.addCases (fun l => by
          simpa [front] using Synthesis.of_mem (I := interpretation)
            (s := inputs (2 * t * (p + w))) (f := fun x => x l) ⟨l, rfl⟩)
        fun q => by simpa [front] using synthesis_routedBit _ _ _))
  -- The bank evaluates `t` copies of every resource.
  choose bank hbank hsBank using fun j : Fin (2 ^ p + 1) =>
    complexity_le_iff.mp (hB (resource f j))
  -- The decoder sums each copy's resources.
  obtain ⟨cDec, hcDec, hsDec⟩ := Synthesis.exists_circuit_outputs
    (Synthesis.family (fun c => decoded (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2)
      (fun _ => (2 ^ p + 1) * (selectorCost p + 5) + 1) fun c => synthesis_decoded _ _)
  let layer := cDec.comp
    (((Circuit.id signature _).parallel (Circuit.parallelFamily bank)).comp cFront)
  refine complexity_le_iff.mpr ⟨layer, fun x => ?_, ?_⟩
  · have hfront : cFront.eval interpretation x = Fin.append x fun q =>
        routedBit (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm q).2).2 x := by
      rw [hcFront x]
      funext l
      refine Fin.addCases (fun l => ?_) (fun q => ?_) l <;> simp [front]
    funext c
    obtain ⟨⟨s, i⟩, rfl⟩ := finProdFinEquiv.surjective c
    simp only [layer, Circuit.eval_comp, hcDec _, hfront, Circuit.eval_parallel,
      Fin.append_comp_castAdd, Fin.append_comp_natAdd, Circuit.eval_wiring, Function.comp_id,
      Equiv.symm_apply_apply]
    refine decoded_eq f s i x _ (by simp) fun j => ?_
    rw [Fin.append_right, Circuit.eval_parallelFamily_apply, hbank j]
    simp only [directProduct, resource]
    congr 2 with k : 1
    simp only [BitString.block, Equiv.symm_apply_apply, routedBit]
    split <;> rfl
  · have hbankSize : ∑ j, (bank j).size ≤ (2 ^ p + 1) * B := by
      simpa using Finset.sum_le_sum fun j (_ : j ∈ univ) => hsBank j
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_zero, zero_add] at hsFront hsDec
    simp only [layer, Circuit.size_comp, Circuit.size_parallel, Circuit.size_parallelFamily,
      Circuit.size_wiring, zero_add]
    refine (Nat.add_le_add (Nat.add_le_add hsFront hbankSize) hsDec).trans (le_of_eq ?_)
    unfold layerOverhead
    ring

end Cslib.Circuits.Boolean.MassProduction.Uhlig

namespace Cslib.Circuits.Boolean.MassProduction

open Filter Uhlig

/-! ### The finite recursion -/

/-- `layerOverhead p w` is monotone in the suffix width `w`. -/
theorem layerOverhead_mono {p w w' : ℕ} (h : w ≤ w') : layerOverhead p w ≤ layerOverhead p w' := by
  unfold layerOverhead
  gcongr

/-- A crude polynomial bound on the overhead of one pair. -/
private theorem layerOverhead_le (p w : ℕ) :
    layerOverhead p w ≤ 32 * 8 ^ p * (p + 1) * (w + 2) := by
  have h8 : 8 ^ p = 2 ^ p * 2 ^ p * 2 ^ p := by rw [← mul_pow, ← mul_pow]; rfl
  unfold layerOverhead selectorCost
  rw [h8, pow_add]
  generalize hA : 2 ^ p = A
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hX : A ≤ A * A * A * (p + 1) := by
    calc A = A * 1 * 1 * 1 := by ring
      _ ≤ A * A * A * (p + 1) := by gcongr; omega
  have f2 : A * (w + 2) ≤ A * A * A * (p + 1) * (w + 2) := Nat.mul_le_mul_right _ hX
  have f3 : 1 ≤ A * A * A * (p + 1) * (w + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : A + 1 ≤ 2 * A := by omega
  calc (A + 1) * (w * (2 * (A * A * (2 * (p + p) + 2) + 1) + 4) +
        2 * (A * A * (2 * (p + p) + 2) + 1 + 5)) + 2
      = (A + 1) * (A * A * (4 * (2 * p + 1)) * (w + 1) + 6 * (w + 2)) + 2 := by ring
    _ ≤ (2 * A) * (A * A * (8 * (p + 1)) * (w + 2) + 6 * (w + 2)) + 2 := by
        gcongr ?_ * (?_ + _) + _
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ ≤ 32 * (A * A * A) * (p + 1) * (w + 2) := by nlinarith

/-- **Iterated Uhlig layers.** If every function on `m` inputs has a single copy of size at
most `L`, then every function on `d * p + m` inputs has `2 ^ d` copies of size at most
`(2 ^ p + 1) ^ d * (L + d * 2 ^ d * H)`, where `H` bounds the overhead of each layer. -/
theorem complexity_directProduct_two_pow_le {p m L H : ℕ}
    (hL : ∀ g : BooleanFunction m, complexity interpretation (directProduct g 1) ≤ L) :
    ∀ (d n : ℕ), n = d * p + m → (∀ e < d, layerOverhead p (e * p + m) ≤ H) →
      ∀ f : BooleanFunction n, complexity interpretation (directProduct f (2 ^ d)) ≤
        (2 ^ p + 1) ^ d * (L + d * 2 ^ d * H) := by
  intro d
  induction d with
  | zero =>
    intro n hn _ f
    obtain rfl : n = m := by simpa using hn
    simpa using hL f
  | succ d ih =>
    intro n hn hH f
    obtain rfl : n = p + (d * p + m) := by rw [hn]; ring
    rw [pow_succ' 2 d, pow_succ' (2 ^ p + 1) d]
    refine (complexity_directProduct_two_mul_le (t := 2 ^ d)
      (ih (d * p + m) rfl fun e he => hH e (Nat.lt_succ_of_lt he)) f).trans ?_
    have hHd := hH d (Nat.lt_succ_self d)
    have hKA : 0 < (2 ^ p + 1) * (2 ^ p + 1) ^ d := by positivity
    generalize (2 ^ p + 1) ^ d = A at *
    generalize 2 ^ d = T, 2 ^ p + 1 = K at *
    calc K * (A * (L + d * T * H)) + T * layerOverhead p (d * p + m)
        ≤ K * (A * (L + d * T * H)) + K * A * (T * H) := by
          refine Nat.add_le_add_left ?_ _
          calc T * layerOverhead p (d * p + m) ≤ 1 * (T * H) := by
                rw [one_mul]; exact Nat.mul_le_mul_left _ hHd
            _ ≤ K * A * (T * H) := Nat.mul_le_mul_right _ hKA
      _ = K * A * (L + (d + 1) * T * H) := by ring
      _ ≤ K * A * (L + (d + 1) * (2 * T) * H) := by gcongr; omega

/-! ### Asymptotics -/

/-- Lupanov's bound for single copies, without denominators: for every precision `Q`,
eventually `Q * m * size ≤ (Q + 1) * 2 ^ m` for every function on `m` inputs. -/
theorem eventually_mul_complexity_single_le (Q : ℕ) :
    ∀ᶠ m in atTop, ∀ g : BooleanFunction m,
      Q * m * complexity interpretation (single g) ≤ (Q + 1) * 2 ^ m := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact Eventually.of_forall fun m g => by simp
  obtain ⟨m₀, hm₀⟩ := Lupanov.complexity_le (1 / Q) (by positivity)
  filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm g
  have h := hm₀ m (le_of_max_le_left hm) g
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [le_div_iff₀ hmpos] at h
  exact_mod_cast
    calc (Q : ℝ) * m * complexity interpretation (single g) =
          Q * (complexity interpretation (single g) * m) := by ring
      _ ≤ Q * ((1 + 1 / Q) * 2 ^ m) := by gcongr
      _ = (Q + 1) * 2 ^ m := by field_simp [Nat.cast_ne_zero.mpr hQ.ne']

/-- The per-layer overhead with prefixes of `2 log₂ n + 2` bits is eventually below
`2 ^ (n / 2)`, even after multiplication by `4 P n`. -/
private theorem eventually_overhead_le (P : ℕ) : ∀ᶠ n in atTop,
    4 * P * n * (32 * 8 ^ (2 * Nat.log 2 n + 2) * (2 * Nat.log 2 n + 3) * (n + 2)) ≤
      2 ^ (n / 2) := by
  have htend : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have h := htend.eventually
    (Nat.eventually_mul_pow_le_pow (73728 * P * 3 ^ 9) 9 (b := 2) (by norm_num))
  filter_upwards [h, eventually_ge_atTop 2] with n hn h2
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog : Nat.log 2 n < n := (Nat.lt_two_pow_self).trans_le hpow
  have h8 : 8 ^ (2 * Nat.log 2 n + 2) ≤ 64 * n ^ 6 := by
    calc 8 ^ (2 * Nat.log 2 n + 2) = 64 * (2 ^ Nat.log 2 n) ^ 6 := by
          rw [pow_add, pow_mul, pow_right_comm 2, mul_comm]; rfl
      _ ≤ 64 * n ^ 6 := by gcongr
  calc 4 * P * n * (32 * 8 ^ (2 * Nat.log 2 n + 2) * (2 * Nat.log 2 n + 3) * (n + 2))
      ≤ 4 * P * n * (32 * (64 * n ^ 6) * (3 * n) * (3 * n)) := by
        gcongr <;> omega
    _ = 73728 * P * n ^ 9 := by ring
    _ ≤ 73728 * P * (3 * (n / 2)) ^ 9 := by gcongr; omega
    _ = 73728 * P * 3 ^ 9 * (n / 2) ^ 9 := by ring
    _ ≤ 2 ^ (n / 2) := hn

/-- The slack `X = 8 (P + 1)` in each of three factors costs less than `1 / (2 P)`. -/
private theorem two_mul_mul_succ_pow_three_le (P : ℕ) :
    2 * P * (8 * (P + 1) + 1) ^ 3 ≤ (2 * P + 1) * (8 * (P + 1)) ^ 3 := by
  nlinarith [Nat.zero_le (P ^ 3), Nat.zero_le (P ^ 2), Nat.zero_le P, Nat.zero_le (P ^ 4)]

/-- Discrete form of `d(n) log₂ n = o(n)`: for every multiplier `c`, eventually
`c * d n * log₂ n ≤ n`. -/
def IsUhligDepth (depth : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∀ᶠ n in atTop, c * depth n * Nat.log 2 n ≤ n

/-- **Finite form of Uhlig's theorem.** Split `n = d * p + m` inputs into `d` prefixes of `p`
bits and `m > 0` remaining inputs, and let `X` be a slack with
`2 P (X + 1) ^ 3 ≤ (2 P + 1) X ^ 3`. Suppose the prefixes use at most a `1 / (X + 1)` fraction
of the input, the `2 ^ p` assignments of one prefix number at least `(X + 1) d`, single copies
on `m` inputs have size at most `(1 + 1 / X) 2 ^ m / m`, and the overhead of all layers is
negligible. Then every function on `n` inputs has `k ≤ 2 ^ d` independent copies of size `s`
with `P * n * s ≤ (P + 1) * 2 ^ n`, that is, at most `(1 + 1 / P) 2 ^ n / n` when `P > 0`. -/
theorem mul_complexity_directProduct_le {P X n d p m : ℕ}
    (hX : 2 * P * (X + 1) ^ 3 ≤ (2 * P + 1) * X ^ 3) (hX0 : 0 < X)
    (hnm : n = d * p + m) (hm : 0 < m)
    (hdp : (X + 1) * (d * p) ≤ n) (hd : (X + 1) * d ≤ 2 ^ p)
    (hL : ∀ g : BooleanFunction m,
      X * m * complexity interpretation (single g) ≤ (X + 1) * 2 ^ m)
    (hH : 4 * P * n * layerOverhead p n * 2 ^ (p * d + (d + d)) ≤ 2 ^ n)
    (f : BooleanFunction n) {k : ℕ} (hk : k ≤ 2 ^ d) :
    P * n * complexity interpretation (directProduct f k) ≤ (P + 1) * 2 ^ n := by
  -- Single copies on `m` inputs.
  set L := (X + 1) * 2 ^ m / (X * m) with hLdef
  have hXm : 0 < X * m := Nat.mul_pos hX0 hm
  have hL' : ∀ g : BooleanFunction m, complexity interpretation (directProduct g 1) ≤ L :=
    fun g => complexity_directProduct_one_le.trans <| (Nat.le_div_iff_mul_le hXm).mpr <|
      (mul_comm _ _).trans_le (hL g)
  have hLspec : X * m * L ≤ (X + 1) * 2 ^ m := (mul_comm _ _).trans_le (Nat.div_mul_le_self _ _)
  -- `d` layers.
  set H := layerOverhead p n with hHdef
  have hH' : ∀ e < d, layerOverhead p (e * p + m) ≤ H := fun e he =>
    layerOverhead_mono (by have := Nat.mul_le_mul_right p he.le; omega)
  have hT := complexity_directProduct_two_pow_le hL' d n hnm hH' f
  have hmono := complexity_directProduct_mono (I := interpretation) (f := f) hk
  set K := 2 ^ p + 1 with hKdef
  have h2n : 2 ^ n = 2 ^ (p * d) * 2 ^ m := by rw [← pow_add, hnm, mul_comm d p]
  have hKX : X * K ^ d ≤ (X + 1) * 2 ^ (p * d) :=
    pow_mul 2 p d ▸ Nat.mul_add_one_pow_le (R := X) (M := 2 ^ p) (d := d) hd
  have hK1 : K ^ d ≤ 2 * 2 ^ (p * d) := by
    simpa only [one_mul, Nat.reduceAdd, ← pow_mul, ← hKdef] using
      Nat.mul_add_one_pow_le (R := 1) (M := 2 ^ p) (d := d)
        (le_trans (Nat.mul_le_mul_right d (by omega : 1 + 1 ≤ X + 1)) hd)
  have hXn : X * n ≤ (X + 1) * m := by nlinarith only [hnm, hdp]
  -- The leading term.
  have main : 2 * P * n * (K ^ d * L) ≤ (2 * P + 1) * 2 ^ n := by
    have h3 : X ^ 3 * (n * K ^ d * L) ≤ (X + 1) ^ 3 * 2 ^ n := by
      refine Nat.le_of_mul_le_mul_right ?_ hm
      calc X ^ 3 * (n * K ^ d * L) * m = (X * n) * (X * K ^ d) * (X * m * L) := by ring
        _ ≤ ((X + 1) * m) * ((X + 1) * 2 ^ (p * d)) * ((X + 1) * 2 ^ m) := by gcongr
        _ = (X + 1) ^ 3 * 2 ^ n * m := by rw [h2n]; ring
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < X ^ 3 by positivity)
    calc X ^ 3 * (2 * P * n * (K ^ d * L)) = 2 * P * (X ^ 3 * (n * K ^ d * L)) := by ring
      _ ≤ 2 * P * ((X + 1) ^ 3 * 2 ^ n) := Nat.mul_le_mul_left _ h3
      _ = 2 * P * (X + 1) ^ 3 * 2 ^ n := by ring
      _ ≤ (2 * P + 1) * X ^ 3 * 2 ^ n := Nat.mul_le_mul_right _ hX
      _ = X ^ 3 * ((2 * P + 1) * 2 ^ n) := by ring
  -- The overhead.
  have over : 2 * P * n * (K ^ d * (d * 2 ^ d * H)) ≤ 2 ^ n := by
    have hd2 : d * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    calc 2 * P * n * (K ^ d * (d * 2 ^ d * H))
        ≤ 2 * P * n * ((2 * 2 ^ (p * d)) * (2 ^ d * 2 ^ d * H)) := by gcongr
      _ = 4 * P * n * H * 2 ^ (p * d + (d + d)) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ n := hH
  calc P * n * complexity interpretation (directProduct f k)
      ≤ P * n * (K ^ d * (L + d * 2 ^ d * H)) := Nat.mul_le_mul_left _ (hmono.trans hT)
    _ ≤ (P + 1) * 2 ^ n := by nlinarith only [main, over]

/-- **Uhlig's theorem** for circuit size. If `d(n) log₂ n = o(n)`, then for every precision `P`,
eventually every function on `n` inputs has `k ≤ 2 ^ d(n)` independent copies of size `s` with
`P * n * s ≤ (P + 1) * 2 ^ n`: for `P > 0`, at most `(1 + 1 / P) 2 ^ n / n`. The case `P = 0`
holds trivially. Prefixes have `2 log₂ n + 2` bits. -/
theorem eventually_mul_complexity_directProduct_le {depth : ℕ → ℕ}
    (hdepth : IsUhligDepth depth) (P : ℕ) :
    ∀ᶠ n in atTop, ∀ (f : BooleanFunction n) (k : ℕ), k ≤ 2 ^ depth n →
      P * n * complexity interpretation (directProduct f k) ≤ (P + 1) * 2 ^ n := by
  set X := 8 * (P + 1) with hXdef
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (eventually_mul_complexity_single_le X)
  filter_upwards [hdepth (4 * (X + 1)), eventually_overhead_le P,
    eventually_ge_atTop (2 * m₀ + X + 2)] with n hD hpoly hn f k hk
  set ℓ := Nat.log 2 n with hℓdef
  set d := depth n with hddef
  set p := 2 * ℓ + 2 with hpdef
  have hℓ : 1 ≤ ℓ := Nat.log_pos (by norm_num) (by omega)
  have hltℓ : n < 2 * 2 ^ ℓ := by
    simpa only [← hℓdef, pow_succ, mul_comm _ 2] using Nat.lt_pow_succ_log_self one_lt_two n
  have hdp : (X + 1) * (d * p) ≤ n :=
    calc (X + 1) * (d * p) ≤ (X + 1) * (d * (4 * ℓ)) := by gcongr; omega
      _ = 4 * (X + 1) * d * ℓ := by ring
      _ ≤ n := hD
  have h9 : 9 * (d * p) ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hdp
  have hdn : d ≤ n := by grind
  refine mul_complexity_directProduct_le (X := X) (d := d) (p := p) (m := n - d * p)
    (hXdef ▸ two_mul_mul_succ_pow_three_le P) (by omega) (by omega) (by omega) hdp ?_
    (hm₀ _ (by omega)) ?_ f hk
  · calc (X + 1) * d ≤ n * n := Nat.mul_le_mul (by omega) hdn
      _ ≤ (2 * 2 ^ ℓ) * (2 * 2 ^ ℓ) := Nat.mul_le_mul hltℓ.le hltℓ.le
      _ = 2 ^ p := by rw [hpdef]; ring
  · have hexp : n / 2 + (p * d + (d + d)) ≤ n := by grind
    calc 4 * P * n * layerOverhead p n * 2 ^ (p * d + (d + d))
        ≤ 2 ^ (n / 2) * 2 ^ (p * d + (d + d)) :=
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (layerOverhead_le p n)).trans hpoly)
      _ = 2 ^ (n / 2 + (p * d + (d + d))) := by rw [← pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hexp

/-- **Uhlig's theorem** for mass complexity, which charges NOT, AND and OR once and constants
never. If `d(n) log₂ n = o(n)`, then for every precision `P`, eventually
`P * n * massComplexity f k ≤ (P + 1) * 2 ^ n` for every function `f` on `n` inputs and every
number of copies `k ≤ 2 ^ d(n)`. For `P > 0` the bound is `(1 + 1 / P) 2 ^ n / n`; the case
`P = 0` holds trivially. -/
theorem eventually_mul_massComplexity_le {depth : ℕ → ℕ} (hdepth : IsUhligDepth depth)
    (P : ℕ) :
    ∀ᶠ n in atTop, ∀ (f : BooleanFunction n) (k : ℕ), k ≤ 2 ^ depth n →
      (P * n : ℕ∞) * massComplexity f k ≤ ((P + 1) * 2 ^ n : ℕ) := by
  filter_upwards [eventually_mul_complexity_directProduct_le hdepth P] with n h f k hk
  calc (P * n : ℕ∞) * massComplexity f k
      ≤ (P * n : ℕ∞) * (complexity interpretation (directProduct f k) : ℕ) :=
        mul_le_mul_of_nonneg_left massComplexity_le_complexity zero_le
    _ = ((P * n * complexity interpretation (directProduct f k) : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ ((P + 1) * 2 ^ n : ℕ) := by exact_mod_cast h f k hk


/-! ### Constant copies and table circuits -/

/-- A constant depth satisfies Uhlig's depth condition `d(n) log₂ n = o(n)`. -/
theorem isUhligDepth_const (d : ℕ) : IsUhligDepth fun _ => d := fun c => by
  simpa only [mul_assoc] using Nat.eventually_mul_log_le (c * d) one_lt_two

/-- **Uhlig's theorem for a constant number of copies.** For every precision `P` and copy bound
`c`, eventually every function `F` on `L` inputs has `k ≤ c` independent copies of size `s` with
`P * L * s ≤ (P + 1) * 2 ^ L`: for `P > 0`, at most `(1 + 1 / P) 2 ^ L / L`.

The threshold `L₀` beyond which this holds is existential (it comes from Lupanov's bound); a
client that needs it as a number obtains it with `Filter.eventually_atTop`. -/
theorem eventually_mul_complexity_directProduct_le_of_le (P c : ℕ) :
    ∀ᶠ L in atTop, ∀ (F : BooleanFunction L) (k : ℕ), k ≤ c →
      P * L * complexity interpretation (directProduct F k) ≤ (P + 1) * 2 ^ L := by
  filter_upwards [eventually_mul_complexity_directProduct_le (isUhligDepth_const c) P]
    with L hL F k hk
  exact hL F k (hk.trans Nat.lt_two_pow_self.le)

/-- **Table circuits.** Reading a table `F` on `L` inputs at `c` addresses computed from the input
`x`, and combining `x` with the `c` table values by `G`, costs at most the complexity of the
addresses, plus that of `c` copies of `F`, plus that of `G`. -/
theorem complexity_table_le {n L c p : ℕ} (F : BooleanFunction L)
    (addr : (Fin n → Bool) → Fin (c * L) → Bool) (G : (Fin (n + c) → Bool) → Fin p → Bool) :
    complexity interpretation (fun x => G (Fin.append x (directProduct F c (addr x)))) ≤
      complexity interpretation addr + complexity interpretation (directProduct F c) +
        complexity interpretation G := by
  refine (complexity_comp_append_le (fun x => directProduct F c (addr x)) G).trans ?_
  gcongr
  exact complexity_comp_le addr (directProduct F c)

/-- **Table circuits, eventually.** For every precision `P` and constant copy count `c`,
eventually in `L`, reading any table `F` on `L` inputs at `c` computed addresses and combining the
input with the values costs at most `(1 + 1 / P) 2 ^ L / L` gates plus the cost of the addresses
and of the combining map: `P * L * s ≤ (P + 1) * 2 ^ L + P * L * (s_addr + s_G)`.

The threshold `L₀` beyond which this holds is existential, as in
`eventually_mul_complexity_directProduct_le_of_le`; a client obtains it with
`Filter.eventually_atTop`. -/
theorem eventually_mul_complexity_table_le (P c : ℕ) :
    ∀ᶠ L in atTop, ∀ {n p : ℕ} (F : BooleanFunction L)
      (addr : (Fin n → Bool) → Fin (c * L) → Bool) (G : (Fin (n + c) → Bool) → Fin p → Bool),
      P * L * complexity interpretation
          (fun x => G (Fin.append x (directProduct F c (addr x)))) ≤
        (P + 1) * 2 ^ L +
          P * L * (complexity interpretation addr + complexity interpretation G) := by
  filter_upwards [eventually_mul_complexity_directProduct_le_of_le P c] with L hL n p F addr G
  have h := Nat.mul_le_mul_left (P * L) (complexity_table_le F addr G)
  have hF := hL F c le_rfl
  calc _ ≤ P * L * (complexity interpretation addr +
        complexity interpretation (directProduct F c) + complexity interpretation G) := h
    _ = P * L * complexity interpretation (directProduct F c) +
        P * L * (complexity interpretation addr + complexity interpretation G) := by ring
    _ ≤ _ := Nat.add_le_add_right hF _


end Cslib.Circuits.Boolean.MassProduction
