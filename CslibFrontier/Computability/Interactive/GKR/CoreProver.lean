/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Deterministic honest prover for the core GKR rounds

This module replaces the `noncomputable` core GKR honest prover with explicit, division-free
modular algorithms and a deterministic `Prover.ofHistoryFun` prover
(`Cslib.Interactive.GKR.coreHistoryProver`):

1. **Bottom-up layer evaluation** (`evalLayerTable`): computes the layer value table `W_m` modulo
   `max p 1` from `input` and a Boolean wiring recognizer `wiring : WiringQuery I → Bool` by
   folding modular gate sums layer by layer.
2. **Sumcheck round polynomial** (`sumcheckRoundCoeffs`): computes the 3 coefficients (degree
   `≤ 2`) of `Sumcheck.roundPoly (C.summand i W_i z) r` modulo `max p 1` without division,
   summing over the `2 ^ (width (i + 1) + 2 * width i)` Boolean wiring triples.
3. **Line-restriction polynomial** (`linePolyCoeffs`): computes the `width i + 1` coefficients of
   `restrictLine y w W_i` modulo `max p 1` without division by multiplying `width i` linear factors
   for each gate address in `{0, 1} ^ (width i)`.
4. **Core GKR prover, completeness, and total runtime bounds** (`coreHistoryReply`,
   `coreHistoryProver`, `length_coreHistoryReply_le`,
   `support_run_verifierWithLineCheck_coreHistoryProver_bounds`,
   `acceptProb_verifierWithLineCheck_coreHistoryProver`,
   `exists_polyTimeCoreProver_of_paddedWiring`,
   `exists_polyTimeCoreProver_of_isLogSpaceUniform`): achieves exact `acceptProb = 1` against
   `verifierWithLineCheck C (fun q => pure (check q)) inst` whenever `inst.modulus.Prime`,
   `minModulus (C inst.index) ≤ inst.modulus`, `inst.CorrectOutputFor C`, and `check` accepts all
   correct line equations, with native multi-tape `ComputableInO` time and space polynomial in
   `S + |encReplyInput|` per message and total prover time polynomial in `S + |encInstance|` across
   all rounds of the core interaction. The delegated line-equation subprotocol prover remains open
   under #892.

## Main definitions

* `Cslib.Interactive.GKR.LayeredCircuit.sizeBound`: uniform size parameter
  `max depth (max_{i ≤ depth} 2 ^ width i)` (at least `1`).
* `Cslib.Interactive.GKR.evalLayerTable`: bottom-up modular evaluation of layer `m`.
* `Cslib.Interactive.GKR.sumcheckRoundCoeffs`: 3-coefficient honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.linePolyCoeffs`: `(width i + 1)`-coefficient honest line-restriction
  polynomial.
* `Cslib.Interactive.GKR.coreHistoryReply`, `Cslib.Interactive.GKR.coreHistoryProver`:
  `Prover.ofHistoryFun` deterministic core GKR honest prover.

## Main results

* `Cslib.Interactive.GKR.tableFn_evalLayerTable`: `evalLayerTable` computes `LayeredCircuit.value`.
* `Cslib.Interactive.GKR.ofNatCoeffList_sumcheckRoundCoeffs`: `sumcheckRoundCoeffs` computes the
  exact honest GKR sumcheck round polynomial.
* `Cslib.Interactive.GKR.ofNatCoeffList_linePolyCoeffs`: `linePolyCoeffs` computes `restrictLine`.
* `Cslib.Interactive.GKR.length_coreHistoryReply_le`: unconditional reply-length bound
  `≤ (sizeBound + 3) * elemWidth p`.
* `Cslib.Interactive.GKR.support_run_verifierWithLineCheck_coreHistoryProver_bounds`: transcript
  length and message/reply length bounds on every core GKR execution.
* `Cslib.Interactive.GKR.acceptProb_verifierWithLineCheck_coreHistoryProver`: exact completeness
  `acceptProb = 1` against `verifierWithLineCheck` whenever `check` accepts correct line equations.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_paddedWiring`,
  `Cslib.Interactive.GKR.exists_polyTimeCoreProver_of_paddedWiring`: native multi-tape
  `ComputableInO` per-message and total-interaction `poly(S, log p, |encInstance|)` runtime
  certificates with completeness `acceptProb = 1` under polynomial-time padded wiring.
* `Cslib.Interactive.GKR.exists_computableInO_coreHistoryReply_of_isLogSpaceUniform`,
  `Cslib.Interactive.GKR.exists_polyTimeCoreProver_of_isLogSpaceUniform`: matching per-message and
  total-interaction `poly(sizeBound, log p, |encInstance|)` certificates for any
  `LayeredCircuit.IsLogSpaceUniform` circuit family.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### Uniform circuit size bound -/

/-- Uniform size parameter `max C.depth (max_{i ≤ C.depth} 2 ^ C.width i)` (at least `1`). -/
@[expose] def LayeredCircuit.sizeBound (C : LayeredCircuit) : ℕ :=
  max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1)

theorem LayeredCircuit.one_le_sizeBound (C : LayeredCircuit) : 1 ≤ C.sizeBound :=
  (List.le_foldl_max_self _ 1).trans (le_max_right _ _)

theorem LayeredCircuit.depth_le_sizeBound (C : LayeredCircuit) : C.depth ≤ C.sizeBound :=
  le_max_left _ _

theorem LayeredCircuit.two_pow_width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : 2 ^ C.width i ≤ C.sizeBound := by
  have hmem : 2 ^ C.width i ∈ (List.range (C.depth + 1)).map fun j => 2 ^ C.width j :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  exact (List.mem_le_foldl_max hmem).trans (le_max_right _ _)

theorem LayeredCircuit.width_le_sizeBound (C : LayeredCircuit) {i : ℕ}
    (hi : i ≤ C.depth) : C.width i ≤ C.sizeBound :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (C.two_pow_width_le_sizeBound hi)

theorem LayeredCircuit.sizeBound_le (C : LayeredCircuit) {S : ℕ} (hd : C.depth ≤ S)
    (hw : ∀ i ≤ C.depth, 2 ^ C.width i ≤ S) : C.sizeBound ≤ S := by
  have h1 : 1 ≤ S := Nat.one_le_two_pow.trans (hw 0 (Nat.zero_le _))
  refine max_le hd (List.foldl_max_le h1 ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hw i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))

/-! ### Shared enumeration and modular-sum helpers -/

private def rangeModSum (f : ℕ → ℕ) (m n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc t => (acc + f t) % m) 0

private theorem rangeModSum_eq_sum_mod (f : ℕ → ℕ) (m n : ℕ) :
    rangeModSum f m n = (∑ t ∈ Finset.range n, f t) % m := by
  induction n with
  | zero => simp [rangeModSum]
  | succ n ih =>
    simp only [rangeModSum, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [ih, Finset.sum_range_succ, Nat.mod_add_mod]

private theorem rangeModSum_lt (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    rangeModSum f m n < m :=
  (rangeModSum_eq_sum_mod f m n) ▸ Nat.mod_lt _ hm

private theorem sum_range_pair {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    (∑ t ∈ Finset.range (a * b), f (t / b) (t % b)) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact (finProdFinEquiv.symm.sum_comp (fun t : Fin a × Fin b => f t.1.val t.2.val)).trans
    (Fintype.sum_prod_type _)

private theorem foldl_congr_mem {α β : Type} {l : List α} {f g : β → α → β} {init : β}
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h init a List.mem_cons_self]
    exact ih fun acc x hx => h acc x (List.mem_cons_of_mem a hx)

private theorem aeval_C_comp {R : Type*} [CommRing R] {σ : Type*}
    (f : σ → R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval (Polynomial.C ∘ f) P = Polynomial.C (MvPolynomial.eval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### Bottom-up layer value table evaluation -/

/-- Query parameters for evaluating a single gate of layer `layer + 1` from layer `layer`'s table
`prevTable` modulo `max modulus 1`. -/
private structure GateEvalQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  modulus : ℕ
  prevTable : List ℕ
  outGate : List Bool

/-- Tuple encoding of `GateEvalQuery I`. -/
private enc_structure encGateEvalQuery (I : Type) (encI : I ↪ List Bool) : GateEvalQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  modulus : encNat,
  prevTable : encNatList,
  outGate : encBits

/-- Contribution of in-neighbour index pair `t` to gate `q.outGate` modulo `max q.modulus 1`. -/
private def gatePairTerm {I : Type} (wiring : WiringQuery I → Bool)
    (q : GateEvalQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  let m := max q.modulus 1
  let bIdx := t / n
  let cIdx := t % n
  let bBits := binaryWord q.kIn bIdx
  let cBits := binaryWord q.kIn cIdx
  let wb := q.prevTable.getD bIdx 0
  let wc := q.prevTable.getD cIdx 0
  let addVal :=
    if wiring ⟨q.index, .add, q.layer, q.outGate, bBits, cBits⟩ then (wb + wc) % m else 0
  let mulVal :=
    if wiring ⟨q.index, .mul, q.layer, q.outGate, bBits, cBits⟩ then (wb * wc) % m else 0
  (addVal + mulVal) % m

/-- Evaluate a single gate modulo `max q.modulus 1` by streaming over all in-neighbour pairs. -/
private def evalGateMod {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) : ℕ :=
  rangeModSum (gatePairTerm wiring q) (max q.modulus 1) (2 ^ q.kIn * 2 ^ q.kIn)

private theorem evalGateMod_lt {I : Type} (wiring : WiringQuery I → Bool) (q : GateEvalQuery I) :
    evalGateMod wiring q < max q.modulus 1 :=
  rangeModSum_lt _ (by omega) _

private theorem natCast_evalGateMod {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p]
    (W : List ℕ) (a : Fin ((C ι).width (r + 1)) → Bool)
    (hw : ∀ g (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ((evalGateMod wiring ⟨ι, r, (C ι).width r, p, W, List.ofFn a⟩ : ℕ) : ZMod p) =
      (C ι).step r (tableFn p ((C ι).width r) W) a := by
  classical
  set kIn := (C ι).width r
  set n := 2 ^ kIn
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [evalGateMod, rangeModSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum]
  let term (bBits cBits : List Bool) : ZMod p :=
    (if wiring ⟨ι, .add, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) + (W.getD (binaryValue cBits) 0 : ℕ)
      else 0) +
    (if wiring ⟨ι, .mul, r, List.ofFn a, bBits, cBits⟩ then
        ((W.getD (binaryValue bBits) 0 : ℕ) : ZMod p) * (W.getD (binaryValue cBits) 0 : ℕ)
      else 0)
  have hcast (t : ℕ) :
      ((gatePairTerm wiring ⟨ι, r, kIn, p, W, List.ofFn a⟩ t : ℕ) : ZMod p) =
        term (binaryWord kIn (t / n)) (binaryWord kIn (t % n)) := by
    simp only [gatePairTerm, n, hm, term, ZMod.natCast_mod, Nat.cast_add, binaryValue_binaryWord]
    congr 1 <;> split_ifs <;> simp [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [Finset.sum_congr rfl fun t _ => hcast t,
    sum_range_pair n n (fun b c => term (binaryWord kIn b) (binaryWord kIn c)),
    sum_binaryWord kIn (fun bBits => ∑ c ∈ Finset.range n, term bBits (binaryWord kIn c))]
  conv_lhs => arg 2; ext b; rw [sum_binaryWord kIn (fun cBits => term (List.ofFn b) cBits)]
  rw [Finset.sum_eq_single ((C ι).left r a)]
  · rw [Finset.sum_eq_single ((C ι).right r a)]
    · simp only [term, hw, LayeredCircuit.isWiring, tableFn, LayeredCircuit.step]
      cases (C ι).gate r a <;> simp
    · intro c _ hc; simp [term, hw, LayeredCircuit.isWiring, hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [term, hw, LayeredCircuit.isWiring, hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Layer-`0` value table of length `2 ^ k0`, reducing entries of `input` modulo `max p 1`. -/
private def initLayerTable (p k0 : ℕ) (input : List ℕ) : List ℕ :=
  (List.range (2 ^ k0)).map fun idx => input.getD idx 0 % max p 1

/-- Advance one layer from `W` (layer `r`) to layer `r + 1` modulo `max p 1`. -/
private def stepLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (r p : ℕ) (W : List ℕ) : List ℕ :=
  let kIn := (C ι).width r
  let kOut := (C ι).width (r + 1)
  (List.range (2 ^ kOut)).map fun aIdx =>
    evalGateMod wiring ⟨ι, r, kIn, p, W, binaryWord kOut aIdx⟩

/-- Evaluate layer `m` of `C ι` bottom-up from `input` modulo `max p 1` using `wiring`. -/
def evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).foldl (fun W r => stepLayerTable C wiring ι r p W)
    (initLayerTable p ((C ι).width 0) input)

private theorem length_initLayerTable (p k0 : ℕ) (input : List ℕ) :
    (initLayerTable p k0 input).length = 2 ^ k0 := by
  simp [initLayerTable]

private theorem mem_initLayerTable_lt (p k0 : ℕ) (input : List ℕ) {v : ℕ}
    (hv : v ∈ initLayerTable p k0 input) : v < max p 1 := by
  rw [initLayerTable, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem tableFn_initLayerTable {p : ℕ} [NeZero p] (k0 : ℕ) (input : List ℕ) :
    tableFn p k0 (initLayerTable p k0 input) = tableFn p k0 input := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ k0 := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  rw [tableFn, tableFn, initLayerTable, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hlt]
  simp [hm, ZMod.natCast_mod]

private theorem length_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) :
    (stepLayerTable C wiring ι r p W).length = 2 ^ (C ι).width (r + 1) := by
  simp [stepLayerTable]

private theorem mem_stepLayerTable_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) (W : List ℕ) {v : ℕ}
    (hv : v ∈ stepLayerTable C wiring ι r p W) : v < max p 1 := by
  rw [stepLayerTable, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact evalGateMod_lt wiring _

private theorem tableFn_stepLayerTable {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (r p : ℕ) [NeZero p] (W : List ℕ)
    (hw : ∀ g (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
      wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    tableFn p ((C ι).width (r + 1)) (stepLayerTable C wiring ι r p W) =
      (C ι).step r (tableFn p ((C ι).width r) W) := by
  funext a
  have hlt : binaryValue (List.ofFn a) < 2 ^ (C ι).width (r + 1) := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
  have hbw : binaryWord ((C ι).width (r + 1)) (binaryValue (List.ofFn a)) = List.ofFn a := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn a)
  rw [tableFn, stepLayerTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, hbw]
  exact natCast_evalGateMod C wiring ι r p W a (fun g b c => hw g a b c)

private theorem evalLayerTable_succ {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    evalLayerTable C wiring ι p input (m + 1) =
      stepLayerTable C wiring ι m p (evalLayerTable C wiring ι p input m) := by
  simp only [evalLayerTable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) :
    (evalLayerTable C wiring ι p input m).length = 2 ^ (C ι).width m := by
  cases m with
  | zero => exact length_initLayerTable p _ input
  | succ m => rw [evalLayerTable_succ]; exact length_stepLayerTable C wiring ι m p _

theorem mem_evalLayerTable_lt {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) (input : List ℕ) (m : ℕ) {v : ℕ}
    (hv : v ∈ evalLayerTable C wiring ι p input m) : v < max p 1 := by
  cases m with
  | zero => exact mem_initLayerTable_lt p _ input hv
  | succ m => rw [evalLayerTable_succ] at hv; exact mem_stepLayerTable_lt C wiring ι m p _ hv

/-- Bottom-up modular table evaluation computes `LayeredCircuit.value` on
`tableFn p (width 0) input` for every layer `m ≤ (C ι).depth`. -/
theorem tableFn_evalLayerTable {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (p : ℕ) [NeZero p] (input : List ℕ)
    (hw : ∀ g r, r < (C ι).depth →
      ∀ (a : Fin ((C ι).width (r + 1)) → Bool) (b c : Fin ((C ι).width r) → Bool),
        wiring ⟨ι, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g r a b c) :
    ∀ m, m ≤ (C ι).depth →
      tableFn p ((C ι).width m) (evalLayerTable C wiring ι p input m) =
        (C ι).value (tableFn p ((C ι).width 0) input) m
  | 0, _ => tableFn_initLayerTable _ input
  | m + 1, hm => by
    rw [evalLayerTable_succ, LayeredCircuit.value,
      tableFn_stepLayerTable C wiring ι m p _ (fun g => hw g m (by omega)),
      tableFn_evalLayerTable C wiring ι p input hw m (by omega)]

/-! ### Division-free honest GKR sumcheck round polynomial -/

/-- Query parameters for computing one coefficient (`coeffIdx ∈ {0, 1, 2}`) of a GKR sumcheck
round polynomial modulo `max modulus 1`. -/
private structure SumcheckRoundQuery (I : Type) where
  index : I
  layer : ℕ
  kIn : ℕ
  kOut : ℕ
  modulus : ℕ
  table : List ℕ
  point : List ℕ
  challenges : List ℕ
  coeffIdx : ℕ

/-- Tuple encoding of `SumcheckRoundQuery I`. -/
private enc_structure encSumcheckRoundQuery (I : Type) (encI : I ↪ List Bool) :
    SumcheckRoundQuery I where
  index : encI,
  layer : encNat,
  kIn : encUnary,
  kOut : encUnary,
  modulus : encNat,
  table : encNatList,
  point : encNatList,
  challenges : encNatList,
  coeffIdx : encUnary

/-- Linear evaluations `((L0, L1), (R0, R1))` of the two `valuePoly` halves for a wiring triple
`(uBits, vBits)` at challenges `ch` modulo `max p 1`. -/
private def sumcheckLinearCoeffs (p kIn : ℕ) (tbl ch : List ℕ) (uBits vBits : List Bool)
    (vIdx : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let m := max p 1
  let j := ch.length
  let L0 :=
    if j < kIn then
      evalTableMLEMod p kIn tbl (ch ++ 0 :: (uBits.drop (j + 1)).map Bool.toNat)
    else evalTableMLEMod p kIn tbl (ch.take kIn)
  let L1 :=
    if j < kIn then
      subModNat p (evalTableMLEMod p kIn tbl (ch ++ 1 :: (uBits.drop (j + 1)).map Bool.toNat)) L0
    else 0
  let R0 :=
    if j < kIn then tbl.getD vIdx 0 % m
    else
      let j' := j - kIn
      evalTableMLEMod p kIn tbl (ch.drop kIn ++ 0 :: (vBits.drop (j' + 1)).map Bool.toNat)
  let R1 :=
    if j < kIn then 0
    else
      let j' := j - kIn
      subModNat p
        (evalTableMLEMod p kIn tbl (ch.drop kIn ++ 1 :: (vBits.drop (j' + 1)).map Bool.toNat)) R0
  ((L0, L1), (R0, R1))

/-- Combine the gate flags, linear half-evaluations, indicator weight, and current bit into
coefficient `coeffIdx ∈ {0, 1, 2}` modulo `max p 1`. -/
private def sumcheckCombineCoeff (p : ℕ) (isAdd isMul uvBit : Bool)
    (coeffIdx weight L0 L1 R0 R1 : ℕ) : ℕ :=
  let m := max p 1
  let add0 := if isAdd then (L0 + R0) % m else 0
  let add1 := if isAdd then (L1 + R1) % m else 0
  let mul0 := if isMul then (L0 * R0) % m else 0
  let mul1 := if isMul then (L0 * R1 + L1 * R0) % m else 0
  let A0 := (add0 + mul0) % m
  let A1 := (add1 + mul1) % m
  if uvBit then
    match coeffIdx with
    | 0 => 0
    | 1 => (weight * A0) % m
    | _ => (weight * A1) % m
  else
    match coeffIdx with
    | 0 => (weight * A0) % m
    | 1 => (weight * subModNat p A1 A0) % m
    | _ => (weight * subModNat p 0 A1) % m

/-- Coefficient `q.coeffIdx` (`0`, `1`, or `2`) of the contribution of bit-label triple
`(aBits, uBits, vBits)` to the GKR sumcheck round polynomial modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeffBits {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (aBits uBits vBits : List Bool) (vIdx : ℕ) : ℕ :=
  let m := max q.modulus 1
  let isAdd := wiring ⟨q.index, .add, q.layer, aBits, uBits, vBits⟩
  let isMul := wiring ⟨q.index, .mul, q.layer, aBits, uBits, vBits⟩
  if !(isAdd || isMul) then 0
  else
    let uvBits := uBits ++ vBits
    let j := q.challenges.length
    let zWeight := evalIndicatorMod q.modulus aBits q.point
    let chWeight := evalIndicatorMod q.modulus (uvBits.take j) q.challenges
    let weight := (zWeight * chWeight) % m
    let lr := sumcheckLinearCoeffs q.modulus q.kIn q.table q.challenges uBits vBits vIdx
    sumcheckCombineCoeff q.modulus isAdd isMul (uvBits.getD j false) q.coeffIdx weight
      lr.1.1 lr.1.2 lr.2.1 lr.2.2

/-- Coefficient `q.coeffIdx` of wiring triple `t` modulo `max q.modulus 1`. -/
private def sumcheckTripleCoeff {I : Type} (wiring : WiringQuery I → Bool)
    (q : SumcheckRoundQuery I) (t : ℕ) : ℕ :=
  let n := 2 ^ q.kIn
  sumcheckTripleCoeffBits wiring q
    (binaryWord q.kOut (t / n / n)) (binaryWord q.kIn (t / n % n)) (binaryWord q.kIn (t % n))
    (t % n)

/-- Single coefficient `d ∈ {0, 1, 2}` of the honest GKR sumcheck round polynomial. -/
private def sumcheckRoundCoeff {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) (d : ℕ) : ℕ :=
  let kIn := (C ι).width i
  let kOut := (C ι).width (i + 1)
  rangeModSum (sumcheckTripleCoeff wiring ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩)
    (max p 1) (2 ^ kOut * 2 ^ kIn * 2 ^ kIn)

/-- Compute the 3 coefficients `[c₀, c₁, c₂]` (modulo `max p 1`) of the honest GKR sumcheck round
polynomial for layer `i`, table `W`, layer-`i + 1` point `z`, and challenges `ch`. -/
def sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (ι : I) (i p : ℕ) (W z ch : List ℕ) : List ℕ :=
  [0, 1, 2].map fun d => sumcheckRoundCoeff C wiring ι i p W z ch d

theorem length_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) :
    (sumcheckRoundCoeffs C wiring ι i p W z ch).length = 3 := by
  simp [sumcheckRoundCoeffs]

theorem mem_sumcheckRoundCoeffs_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) (W z ch : List ℕ) {c : ℕ}
    (hc : c ∈ sumcheckRoundCoeffs C wiring ι i p W z ch) : c < max p 1 := by
  simp only [sumcheckRoundCoeffs, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact rangeModSum_lt _ (by omega) _

private theorem poly_eq_eval_zero_add_sub_mul_X {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.eval 0) + Polynomial.C (f.eval 1 - f.eval 0) * Polynomial.X := by
  ext d
  have hev0 : f.eval 0 = f.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero f).symm
  have hev1 : f.eval 1 = f.coeff 0 + f.coeff 1 := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 2), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  cases d with
  | zero => simp [hev0]
  | succ d =>
    cases d with
    | zero => simp [hev0, hev1]
    | succ d =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        show d + 1 + 1 ≠ 0 by omega, show d + 1 + 1 ≠ 1 by omega, ↓reduceIte, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hf (by omega : 1 < d + 2))

private theorem natDegree_aeval_multilinearExtension_le_one {R : Type*} [CommRing R]
    {k : ℕ} (W : (Fin k → Bool) → R) (φ : Fin k → Polynomial R) (pos : Fin k)
    (hother : ∀ m, m ≠ pos → (φ m).natDegree = 0) (hpos : (φ pos).natDegree ≤ 1) :
    (MvPolynomial.aeval φ (multilinearExtension W)).natDegree ≤ 1 := by
  rw [multilinearExtension, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a _ => ?_)
  simp only [Function.comp_apply, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [indicatorPoly, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.sum_eq_single pos]
  · cases a pos with
    | true => simpa using hpos
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, MvPolynomial.aeval_X]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hpos)
  · intro m _ hm
    have h0 := hother m hm
    cases a m with
    | true => simpa using h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, MvPolynomial.aeval_X]
      exact Nat.le_zero.mp ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) h0.le))
  · simp

private theorem aeval_indicatorAt_mul_eq_prod {R : Type*} [CommRing R] {kIn : ℕ}
    (φ : Fin (kIn + kIn) → Polynomial R) (u v : Fin kIn → Bool) :
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      ∏ l : Fin (kIn + kIn), if Fin.append u v l then φ l else 1 - φ l := by
  rw [map_mul, indicatorAt, indicatorAt, map_prod, map_prod, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_left]; cases u m <;> simp
  · refine Finset.prod_congr rfl fun m _ => ?_
    simp only [Fin.append_right]; cases v m <;> simp

private theorem prod_litFactor_phi_match {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (uv : Fin (kIn + kIn) → Bool) :
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if uv ⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ then 1 else 0)
    (∏ l : Fin (kIn + kIn), if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
        (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
  intro φ
  have hsplit : (Finset.univ : Finset (Fin (kIn + kIn))) =
      Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j) ∪
        ({⟨j, hj⟩} ∪ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val)) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.ext_iff]
    omega
  rw [hsplit, Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_union (by
      rw [Finset.disjoint_left]; intro l hl hr
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hl hr
      omega),
    Finset.prod_singleton]
  have hgt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => j < l.val),
      (if uv l then φ l else 1 - φ l) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hlj : j < l.val := (Finset.mem_filter.mp hl).2
    have hidx : (⟨j + 1 + (l.val - (j + 1)), by have := l.isLt; omega⟩ : Fin (kIn + kIn)) = l :=
      Fin.ext (by simp; omega)
    simp only [φ, show ¬ l.val < j by omega, ↓reduceDIte, show ¬ l.val = j by omega, hidx]
    cases uv l <;> simp
  have hlt : ∏ l ∈ Finset.univ.filter (fun l : Fin (kIn + kIn) => l.val < j),
      (if uv l then φ l else 1 - φ l) =
      Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) := by
    rw [map_prod]
    refine Finset.prod_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ _ l₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, by omega⟩, by simp [m.isLt], rfl⟩)
      (fun l hl => ?_)
    have hlj : l.val < j := (Finset.mem_filter.mp hl).2
    simp only [φ, hlj, ↓reduceDIte, WireLit.litFactor]
    cases uv l <;> simp
  have heq : (if uv ⟨j, hj⟩ then φ ⟨j, hj⟩ else 1 - φ ⟨j, hj⟩) =
      (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) := by
    simp [φ]
  rw [hgt, mul_one, hlt, heq]

private theorem aeval_indicatorAt_mul_phi {R : Type*} [CommRing R] {kIn j : ℕ}
    (hj : j < kIn + kIn) (r : Fin j → R) (u v : Fin kIn → Bool)
    (b : Fin (kIn + kIn - (j + 1)) → Bool) :
    let uv : Fin (kIn + kIn) → Bool := Fin.append u v
    let φ : Fin (kIn + kIn) → Polynomial R := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    MvPolynomial.aeval φ
        (indicatorAt (R := R) (Fin.castAdd kIn) u * indicatorAt (R := R) (Fin.natAdd kIn) v) =
      if b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ then
        Polynomial.C (∏ l : Fin j, WireLit.litFactor (uv ⟨l.val, by omega⟩) (r l)) *
          (if uv ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X)
      else 0 := by
  intro uv φ
  rw [aeval_indicatorAt_mul_eq_prod]
  by_cases hb : b = fun m => uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩
  · subst hb
    simpa only [↓reduceIte, φ] using prod_litFactor_phi_match hj r uv
  · simp only [hb, ↓reduceIte]
    have hex : ∃ m : Fin (kIn + kIn - (j + 1)),
        b m ≠ uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ := by
      by_contra hall; push Not at hall; exact hb (funext hall)
    obtain ⟨m, hm⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j + 1 + m.val, by have := m.isLt; omega⟩) ?_
    have hsub : (⟨j + 1 + m.val - (j + 1), by have := m.isLt; omega⟩ :
        Fin (kIn + kIn - (j + 1))) = m := Fin.ext (by simp)
    simp only [φ, show ¬ j + 1 + m.val < j by omega, ↓reduceDIte,
      show ¬ j + 1 + m.val = j by omega, hsub]
    cases hb' : b m <;> cases huv : uv ⟨j + 1 + m.val, by have := m.isLt; omega⟩ <;>
      simp_all [uv]

private theorem evalIndicatorMod_take_append {p kIn j : ℕ} [NeZero p] (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) (ch : List ℕ) :
    ((evalIndicatorMod p ((List.ofFn u ++ List.ofFn v).take j) ch : ℕ) : ZMod p) =
      ∏ l : Fin j, WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p j ch l) := by
  let pref : Fin j → Bool := fun l => Fin.append u v ⟨l.val, by omega⟩
  have htake : (List.ofFn u ++ List.ofFn v).take j = List.ofFn pref := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_append, List.length_ofFn, Nat.min_eq_left hj.le]
    · intro idx h1 h2
      have hidx : idx < j := by simpa only [List.length_ofFn] using h2
      rw [List.getElem_take, List.getElem_ofFn]
      by_cases hlt : idx < kIn
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
        simpa [pref] using (Fin.append_left u v ⟨idx, hlt⟩).symm
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        have h' : (⟨idx, by omega⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨idx - kIn, by omega⟩ :=
          Fin.ext (by simp; omega)
        dsimp only [pref]
        rw [h', Fin.append_right]
        congr 1; exact Fin.ext (by simp)
  rw [htake, natCast_evalIndicatorMod, eval_indicatorPoly_apply]
  rfl

/-- Unified coordinate-slice evaluation of `multilinearExtension (tableFn p k W)` at a vector that
is `pref` below `pref.length`, `X` at `pref.length`, and Boolean bits `bits` above `pref.length`. -/
private theorem aeval_multilinearExtension_slice {p k : ℕ} [Fact p.Prime] (W pref : List ℕ)
    (hpref : pref.length < k) (bits : Fin k → Bool) :
    let ψ : Fin k → Polynomial (ZMod p) := fun m =>
      if h : m.val < pref.length then Polynomial.C (vecOfList p pref.length pref ⟨m.val, h⟩)
      else if m.val = pref.length then Polynomial.X
      else Polynomial.C (if bits m then 1 else 0)
    let c0 := evalTableMLEMod p k W
      (pref ++ 0 :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat)
    let c1 := subModNat p (evalTableMLEMod p k W
      (pref ++ 1 :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat)) c0
    MvPolynomial.aeval ψ (multilinearExtension (tableFn p k W)) =
      Polynomial.C (c0 : ZMod p) + Polynomial.C (c1 : ZMod p) * Polynomial.X := by
  intro ψ c0 c1
  have hdeg := natDegree_aeval_multilinearExtension_le_one (tableFn p k W) ψ ⟨pref.length, hpref⟩
    (fun m hm => by
      have hne : m.val ≠ pref.length := fun h => hm (Fin.ext h)
      simp only [ψ, hne, ↓reduceIte]
      split_ifs <;> exact Polynomial.natDegree_C _)
    (by simp [ψ])
  rw [poly_eq_eval_zero_add_sub_mul_X hdeg]
  have hev (t : ℕ) :
      (MvPolynomial.aeval ψ (multilinearExtension (tableFn p k W))).eval (t : ZMod p) =
        (evalTableMLEMod p k W
          (pref ++ t :: ((List.ofFn bits).drop (pref.length + 1)).map Bool.toNat) : ZMod p) := by
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval,
      natCast_evalTableMLEMod]
    refine congrArg (MvPolynomial.eval · (multilinearExtension (tableFn p k W)))
      (funext fun m => ?_)
    simp only [ψ, vecOfList, List.getD_eq_getElem?_getD, Polynomial.coe_aeval_eq_eval]
    by_cases h1 : m.val < pref.length
    · simp [h1, List.getElem?_append_left h1]
    · by_cases h2 : m.val = pref.length
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Polynomial.eval_C]
        rw [List.getElem?_append_right (by omega),
          show m.val - pref.length = (m.val - (pref.length + 1)) + 1 by omega,
          List.getElem?_cons_succ, List.getElem?_map, List.getElem?_drop,
          show pref.length + 1 + (m.val - (pref.length + 1)) = m.val by omega,
          List.getElem?_ofFn]
        simp only [m.isLt, ↓reduceDIte, Option.map_some, Option.getD_some]
        cases bits m <;> simp
  have h0 := hev 0
  have h1 := hev 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
  simp only [c0, c1, h0, h1, natCast_subModNat]

private theorem aeval_valuePoly_linear {p kIn : ℕ} [Fact p.Prime] (W ch : List ℕ)
    (hj : ch.length < kIn + kIn) (u v : Fin kIn → Bool) :
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let L0 : ℕ := if ch.length < kIn then
      evalTableMLEMod p kIn W (ch ++ 0 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat)
      else evalTableMLEMod p kIn W (ch.take kIn)
    let L1 : ℕ := if ch.length < kIn then subModNat p
      (evalTableMLEMod p kIn W (ch ++ 1 :: ((List.ofFn u).drop (ch.length + 1)).map Bool.toNat))
      L0 else 0
    let R0 : ℕ := if ch.length < kIn then W.getD (binaryValue (List.ofFn v)) 0 % p
      else evalTableMLEMod p kIn W
        (ch.drop kIn ++ 0 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)
    let R1 : ℕ := if ch.length < kIn then 0 else subModNat p (evalTableMLEMod p kIn W
      (ch.drop kIn ++ 1 :: ((List.ofFn v).drop (ch.length - kIn + 1)).map Bool.toNat)) R0
    MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (L0 : ZMod p) + Polynomial.C (L1 : ZMod p) * Polynomial.X ∧
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) (tableFn p kIn W)) =
        Polynomial.C (R0 : ZMod p) + Polynomial.C (R1 : ZMod p) * Polynomial.X ∧
      (L1 : ZMod p) * (R1 : ZMod p) = 0 := by
  intro b φ L0 L1 R0 R1
  have hvp {e : Fin kIn → Fin (kIn + kIn)} :
      MvPolynomial.aeval φ (LayeredCircuit.valuePoly e (tableFn p kIn W)) =
        MvPolynomial.aeval (φ ∘ e) (multilinearExtension (tableFn p kIn W)) := by
    simp [LayeredCircuit.valuePoly, multilinearExtension, indicatorAt, indicatorPoly,
      map_sum, map_mul, map_prod, apply_ite]
  rw [hvp, hvp]
  by_cases hlt : ch.length < kIn
  · have hφL : φ ∘ Fin.castAdd kIn = fun m =>
        if h : m.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨m.val, h⟩)
        else if m.val = ch.length then Polynomial.X
        else Polynomial.C (if u m then 1 else 0) := by
      funext m
      simp only [Function.comp_apply, φ, Fin.val_castAdd]
      by_cases h1 : m.val < ch.length
      · simp [h1]
      · by_cases h2 : m.val = ch.length
        · simp [h2]
        · have hidx : (⟨ch.length + 1 + (m.val - (ch.length + 1)), by omega⟩ :
              Fin (kIn + kIn)) = Fin.castAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp [h1, h2, b, hidx, Fin.append_left]
    have hφR : φ ∘ Fin.natAdd kIn = Polynomial.C ∘ (bitPoint v : Fin kIn → ZMod p) := by
      funext m
      have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
          Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
      simp only [Function.comp_apply, φ, Fin.val_natAdd, show ¬ kIn + m.val < ch.length by omega,
        ↓reduceDIte, show ¬ kIn + m.val = ch.length by omega, b, hidx, Fin.append_right,
        bitPoint, bitVal]
    refine ⟨?_, ?_, by simp [R1, hlt]⟩
    · simpa only [hφL, L0, L1, hlt, ↓reduceIte] using aeval_multilinearExtension_slice W ch hlt u
    · rw [hφR, aeval_C_comp, eval_multilinearExtension]
      simp [R0, R1, hlt, tableFn, ZMod.natCast_mod]
  · have hdropLen : (ch.drop kIn).length = ch.length - kIn := by simp
    have hφL : φ ∘ Fin.castAdd kIn = Polynomial.C ∘ vecOfList p kIn (ch.take kIn) := by
      funext m
      simp [φ, vecOfList, List.getD_eq_getElem?_getD, show m.val < ch.length by omega]
    have hφR : φ ∘ Fin.natAdd kIn = fun m =>
        if h : m.val < (ch.drop kIn).length then
          Polynomial.C (vecOfList p (ch.drop kIn).length (ch.drop kIn) ⟨m.val, h⟩)
        else if m.val = (ch.drop kIn).length then Polynomial.X
        else Polynomial.C (if v m then 1 else 0) := by
      funext m
      simp only [Function.comp_apply, φ, Fin.val_natAdd]
      by_cases h1 : kIn + m.val < ch.length
      · simp only [h1, show m.val < (ch.drop kIn).length by omega, ↓reduceDIte,
          vecOfList, List.getD_eq_getElem?_getD, List.getElem?_drop]
      · by_cases h2 : kIn + m.val = ch.length
        · simp only [h1, show ¬ m.val < (ch.drop kIn).length by omega, eq_true h2,
            eq_true (show m.val = (ch.drop kIn).length by omega), ↓reduceDIte, ↓reduceIte]
        · have hidx : (⟨ch.length + 1 + (kIn + m.val - (ch.length + 1)), by omega⟩ :
              Fin (kIn + kIn)) = Fin.natAdd kIn m := Fin.ext (Nat.add_sub_of_le (by omega))
          simp only [h1, h2, show ¬ m.val < (ch.drop kIn).length by omega,
            show m.val ≠ (ch.drop kIn).length by omega, ↓reduceDIte, ↓reduceIte, b, hidx,
            Fin.append_right]
    refine ⟨?_, ?_, by simp [L1, hlt]⟩
    · rw [hφL, aeval_C_comp, ← natCast_evalTableMLEMod]
      simp [L0, L1, hlt]
    · simpa only [hφR, R0, R1, hlt, ↓reduceIte, hdropLen] using
        aeval_multilinearExtension_slice W (ch.drop kIn) (by omega) v

private theorem ofNatCoeffList_three {p : ℕ} (a b c : ℕ) :
    Polynomial.ofNatCoeffList p [a, b, c] =
      Polynomial.C (a : ZMod p) + Polynomial.C (b : ZMod p) * Polynomial.X +
        Polynomial.C (c : ZMod p) * Polynomial.X ^ 2 := by
  simp only [Polynomial.ofNatCoeffList, List.map_cons, List.map_nil, Polynomial.ofCoeffList_cons,
    Polynomial.ofCoeffList_nil, mul_zero, add_zero]
  ring

private theorem getD_append_ofFn_eq {kIn j : ℕ} (hj : j < kIn + kIn)
    (u v : Fin kIn → Bool) :
    (List.ofFn u ++ List.ofFn v).getD j false = Fin.append u v ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : j < kIn
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_ofFn]
    simpa [hlt] using (Fin.append_left u v ⟨j, hlt⟩).symm
  · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn]
    have h' : (⟨j, hj⟩ : Fin (kIn + kIn)) = Fin.natAdd kIn ⟨j - kIn, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h', Fin.append_right]
    simp [show j - kIn < kIn by omega]

private theorem linear_mul_linear_of_mul_eq_zero {R : Type*} [CommRing R] {a₀ a₁ b₀ b₁ : R}
    (h0 : a₁ * b₁ = 0) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X := by
  have hX2 : (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) = 0 := by
    rw [show (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 by rw [map_mul]; ring, h0, map_zero, zero_mul]
  calc _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
        (Polynomial.C a₁ * Polynomial.X) * (Polynomial.C b₁ * Polynomial.X) := by
          simp only [map_add, map_mul]; ring
    _ = _ := by rw [hX2, add_zero]

private theorem sumcheckTripleCoeffBits_poly {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool)
    (hw : ∀ g, wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ =
      (C ι).isWiring g i a u v) :
    let kIn := (C ι).width i
    let kOut := (C ι).width (i + 1)
    let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
    let b : Fin (kIn + kIn - (ch.length + 1)) → Bool :=
      fun m => Fin.append u v ⟨ch.length + 1 + m.val, by have := m.isLt; omega⟩
    let φ : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < ch.length then Polynomial.C (vecOfList p ch.length ch ⟨l.val, h⟩)
      else if h' : l.val = ch.length then Polynomial.X
      else Polynomial.C (if b ⟨l.val - (ch.length + 1), by have := l.isLt; omega⟩ then 1 else 0)
    let Wf := tableFn p kIn W
    let zf := vecOfList p kOut z
    Polynomial.ofNatCoeffList p
        ([0, 1, 2].map fun d =>
          sumcheckTripleCoeffBits wiring (q d) (List.ofFn a) (List.ofFn u) (List.ofFn v)
            (binaryValue (List.ofFn v))) =
      Polynomial.C (MvPolynomial.eval zf (indicatorPoly a)) *
        Polynomial.C (∏ l : Fin ch.length,
          WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (vecOfList p ch.length ch l)) *
        (if Fin.append u v ⟨ch.length, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
        ((if (C ι).isWiring .add i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) +
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0) +
         (if (C ι).isWiring .mul i a u v then
            MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.castAdd kIn) Wf) *
              MvPolynomial.aeval φ (LayeredCircuit.valuePoly (Fin.natAdd kIn) Wf)
          else 0)) := by
  intro kIn kOut q b φ Wf zf
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hbit : (List.ofFn u ++ List.ofFn v).getD ch.length false = Fin.append u v ⟨ch.length, hj⟩ :=
    getD_append_ofFn_eq hj u v
  have hadd := hw .add
  have hmul := hw .mul
  simp only [List.map_cons, List.map_nil, ofNatCoeffList_three]
  by_cases hact : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = false
  · have h1 : (C ι).isWiring .add i a u v = false := by
      cases h : (C ι).isWiring .add i a u v <;> simp_all
    have h2 : (C ι).isWiring .mul i a u v = false := by
      cases h : (C ι).isWiring .mul i a u v <;> simp_all
    simp [sumcheckTripleCoeffBits, q, hadd, hmul, h1, h2]
  · have hact' : ((C ι).isWiring .add i a u v || (C ι).isWiring .mul i a u v) = true :=
      Bool.eq_true_of_not_eq_false hact
    obtain ⟨hL, hR, hLR0⟩ := aeval_valuePoly_linear (p := p) W ch hj u v
    rw [hL, hR, linear_mul_linear_of_mul_eq_zero hLR0]
    dsimp only [sumcheckTripleCoeffBits, sumcheckLinearCoeffs, sumcheckCombineCoeff, q]
    rw [hadd, hmul, hact', hm, hbit]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← natCast_evalIndicatorMod a z, ← evalIndicatorMod_take_append hj u v ch]
    cases hA : (C ι).isWiring .add i a u v <;> cases hM : (C ι).isWiring .mul i a u v
    · simp [hA, hM] at hact'
    all_goals
      cases (Fin.append u v ⟨ch.length, hj⟩) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add,
          Nat.cast_mul, Nat.cast_zero, natCast_subModNat, map_mul, map_add, map_sub, map_zero,
          add_zero, zero_add] <;> ring

private theorem wiringPoly_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (g : Gate) (i p : ℕ) [Fact p.Prime] (z : Fin ((C ι).width (i + 1)) → ZMod p) :
    let kIn := (C ι).width i
    (C ι).wiringPoly g i z =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        if (C ι).isWiring g i a u v then
          MvPolynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            (indicatorAt (Fin.castAdd kIn) u * indicatorAt (Fin.natAdd kIn) v)
        else 0 := by
  intro kIn
  rw [LayeredCircuit.wiringPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ((C ι).left i a)]
  · rw [Finset.sum_eq_single ((C ι).right i a)]
    · by_cases hg : (C ι).gate i a = g <;> simp [kIn, LayeredCircuit.isWiring, hg]
    · intro v _ hv; simp [LayeredCircuit.isWiring, hv.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by simp [LayeredCircuit.isWiring, hu.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem roundPoly_summand_eq_sum_triples {I : Type} (C : I → LayeredCircuit) (ι : I)
    (i p : ℕ) [Fact p.Prime] (W : (Fin ((C ι).width i) → Bool) → ZMod p)
    (z : Fin ((C ι).width (i + 1)) → ZMod p) {j : ℕ} (hj : j < (C ι).width i + (C ι).width i)
    (r : Fin j → ZMod p) :
    let kIn := (C ι).width i
    let b (u v : Fin kIn → Bool) : Fin (kIn + kIn - (j + 1)) → Bool :=
      fun m => Fin.append u v ⟨j + 1 + m.val, by have := m.isLt; omega⟩
    let φ (u v : Fin kIn → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
      if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
      else if h' : l.val = j then Polynomial.X
      else Polynomial.C (if b u v ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
    Sumcheck.roundPoly ((C ι).summand i W z) r =
      ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
        Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
          Polynomial.C (∏ l : Fin j,
            WireLit.litFactor (Fin.append u v ⟨l.val, by omega⟩) (r l)) *
          (if Fin.append u v ⟨j, hj⟩ then Polynomial.X else 1 - Polynomial.X) *
          ((if (C ι).isWiring .add i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0) +
           (if (C ι).isWiring .mul i a u v then
              MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                MvPolynomial.aeval (φ u v) (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
            else 0)) := by
  classical
  intro kIn b φ
  let φb (b' : Fin (kIn + kIn - (j + 1)) → Bool) : Fin (kIn + kIn) → Polynomial (ZMod p) := fun l =>
    if h : l.val < j then Polynomial.C (r ⟨l.val, h⟩)
    else if h' : l.val = j then Polynomial.X
    else Polynomial.C (if b' ⟨l.val - (j + 1), by have := l.isLt; omega⟩ then 1 else 0)
  have hterm (b' : Fin (kIn + kIn - (j + 1)) → Bool) :
      MvPolynomial.aeval (φb b') ((C ι).summand i W z) =
        ∑ a : Fin ((C ι).width (i + 1)) → Bool, ∑ u : Fin kIn → Bool, ∑ v : Fin kIn → Bool,
          Polynomial.C (MvPolynomial.eval z (indicatorPoly a)) *
            MvPolynomial.aeval (φb b')
              (indicatorAt (R := ZMod p) (Fin.castAdd kIn) u *
                indicatorAt (R := ZMod p) (Fin.natAdd kIn) v) *
            ((if (C ι).isWiring .add i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) +
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0) +
             (if (C ι).isWiring .mul i a u v then
                MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.castAdd kIn) W) *
                  MvPolynomial.aeval (φb b') (LayeredCircuit.valuePoly (Fin.natAdd kIn) W)
              else 0)) := by
    simp only [LayeredCircuit.summand, wiringPoly_eq_sum_triples, map_add, map_mul, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    cases (C ι).isWiring .add i a u v <;> cases (C ι).isWiring .mul i a u v <;>
      simp [kIn, Polynomial.algebraMap_eq]
    ring
  rw [Sumcheck.roundPoly]
  change (∑ b', MvPolynomial.aeval (φb b') ((C ι).summand i W z)) = _
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (b u v)]
  · rw [aeval_indicatorAt_mul_phi hj r u v (b u v),
      ite_eq_left_iff.mpr fun h => absurd rfl h]
    simp only [φ, φb, mul_assoc]
  · intro b' _ hb'
    rw [aeval_indicatorAt_mul_phi hj r u v b', ite_eq_right_iff.mpr fun h => absurd h hb']
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `sumcheckRoundCoeffs` computes the exact honest GKR sumcheck round polynomial for layer `i`. -/
theorem ofNatCoeffList_sumcheckRoundCoeffs {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (ι : I) (i p : ℕ) [Fact p.Prime]
    (W z ch : List ℕ) (hj : ch.length < (C ι).width i + (C ι).width i)
    (hw : ∀ g (a : Fin ((C ι).width (i + 1)) → Bool) (u v : Fin ((C ι).width i) → Bool),
      wiring ⟨ι, g, i, List.ofFn a, List.ofFn u, List.ofFn v⟩ = (C ι).isWiring g i a u v) :
    Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      Sumcheck.roundPoly
        ((C ι).summand i (tableFn p ((C ι).width i) W) (vecOfList p ((C ι).width (i + 1)) z))
        (vecOfList p ch.length ch) := by
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  set kIn := (C ι).width i
  set kOut := (C ι).width (i + 1)
  set n := 2 ^ kIn
  set m := 2 ^ kOut
  let q d : SumcheckRoundQuery I := ⟨ι, i, kIn, kOut, p, W, z, ch, d⟩
  let termPoly (aBits uBits vBits : List Bool) : Polynomial (ZMod p) :=
    Polynomial.ofNatCoeffList p ([0, 1, 2].map fun d =>
      sumcheckTripleCoeffBits wiring (q d) aBits uBits vBits (binaryValue vBits))
  have hlhs : Polynomial.ofNatCoeffList p (sumcheckRoundCoeffs C wiring ι i p W z ch) =
      ∑ t ∈ Finset.range (m * n * n),
        termPoly (binaryWord kOut (t / n / n)) (binaryWord kIn (t / n % n))
          (binaryWord kIn (t % n)) := by
    simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil, ofNatCoeffList_three,
      sumcheckRoundCoeff, rangeModSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum, map_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [termPoly, List.map_cons, List.map_nil, ofNatCoeffList_three, sumcheckTripleCoeff,
      q, n, kIn, kOut, binaryValue_binaryWord]
  rw [hlhs, roundPoly_summand_eq_sum_triples C ι i p _ _ hj]
  rw [sum_range_pair (m * n) n (fun au vIdx =>
      termPoly (binaryWord kOut (au / n)) (binaryWord kIn (au % n)) (binaryWord kIn vIdx)),
    sum_range_pair m n (fun aIdx uIdx => ∑ vIdx ∈ Finset.range n,
      termPoly (binaryWord kOut aIdx) (binaryWord kIn uIdx) (binaryWord kIn vIdx)),
    sum_binaryWord kOut (fun aBits => ∑ uIdx ∈ Finset.range n, ∑ vIdx ∈ Finset.range n,
      termPoly aBits (binaryWord kIn uIdx) (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_binaryWord kIn (fun uBits => ∑ vIdx ∈ Finset.range n,
    termPoly (List.ofFn a) uBits (binaryWord kIn vIdx))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_binaryWord kIn (fun vBits => termPoly (List.ofFn a) (List.ofFn u) vBits)]
  exact Finset.sum_congr rfl fun v _ =>
    sumcheckTripleCoeffBits_poly C wiring ι i p W z ch hj a u v (fun g => hw g a u v)

/-! ### Division-free honest GKR line-restriction polynomial -/

/-- Multiply a polynomial coefficient list `cs` by linear polynomial `α + β * X` modulo
`max p 1`. -/
private def mulLinearMod (p α β : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).map fun d =>
    (α * cs.getD d 0 + if d = 0 then 0 else β * cs.getD (d - 1) 0) % max p 1

private theorem length_mulLinearMod (p α β : ℕ) (cs : List ℕ) :
    (mulLinearMod p α β cs).length = cs.length + 1 := by
  simp [mulLinearMod]

private theorem mem_mulLinearMod_lt (p α β : ℕ) (cs : List ℕ) {v : ℕ}
    (hv : v ∈ mulLinearMod p α β cs) : v < max p 1 := by
  simp only [mulLinearMod, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ (by omega)

private theorem ofNatCoeffList_mulLinearMod {p : ℕ} [NeZero p] (α β : ℕ) (cs : List ℕ) :
    Polynomial.ofNatCoeffList p (mulLinearMod p α β cs) =
      (Polynomial.C (α : ZMod p) + Polynomial.C (β : ZMod p) * Polynomial.X) *
        Polynomial.ofNatCoeffList p cs := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  have hgetD (d : ℕ) : (cs.map (Nat.cast : ℕ → ZMod p)).getD d 0 = (cs.getD d 0 : ZMod p) := by
    simpa only [Nat.cast_zero] using
      List.getD_map (l := cs) (n := d) (d := 0) (Nat.cast : ℕ → ZMod p)
  ext d
  simp only [Polynomial.ofNatCoeffList, mulLinearMod, hm, Polynomial.coeff_ofCoeffList,
    add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hgetD, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_map, List.getElem?_range (Nat.succ_pos _)]
    simp [ZMod.natCast_mod]
  | succ d =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_ofCoeffList, hgetD, hgetD,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    by_cases hd : d < cs.length
    · rw [List.getElem?_range (Nat.succ_lt_succ hd)]
      simp [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.map_none,
        Option.getD_none]
      have h1 : cs.getD (d + 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
      have h2 : cs.getD d 0 = 0 := List.getD_eq_default _ _ (by omega)
      simp only [h1, h2, Nat.cast_zero, mul_zero, add_zero]

/-- Query parameters for computing one coefficient (`coeffIdx ≤ width`) of `restrictLine` modulo
`max modulus 1`. -/
private structure LinePolyQuery where
  modulus : ℕ
  width : ℕ
  table : List ℕ
  leftPt : List ℕ
  rightPt : List ℕ
  coeffIdx : ℕ

/-- Tuple encoding of `LinePolyQuery`. -/
private enc_structure encLinePolyQuery : LinePolyQuery where
  modulus : encNat,
  width : encUnary,
  table : encNatList,
  leftPt : encNatList,
  rightPt : encNatList,
  coeffIdx : encUnary

/-- Coefficient list (length `q.width + 1`) of the `aIdx`-th basis term of `restrictLine`. -/
private def lineTermPoly (q : LinePolyQuery) (aIdx : ℕ) : List ℕ :=
  let aBits := binaryWord q.width aIdx
  let init := [q.table.getD aIdx 0 % max q.modulus 1]
  (List.range q.width).foldl (fun cs j =>
    let yj := q.leftPt.getD j 0
    let wj := q.rightPt.getD j 0
    let α := if aBits.getD j false then yj % max q.modulus 1 else subModNat q.modulus 1 yj
    let β := if aBits.getD j false then subModNat q.modulus wj yj else subModNat q.modulus yj wj
    mulLinearMod q.modulus α β cs) init

private theorem ofNatCoeffList_lineTermPoly {p : ℕ} [NeZero p] (k : ℕ) (W y w : List ℕ)
    (a : Fin k → Bool) (d : ℕ) :
    Polynomial.ofNatCoeffList p (lineTermPoly ⟨p, k, W, y, w, d⟩ (binaryValue (List.ofFn a))) =
      Polynomial.C (tableFn p k W a) *
        ∏ j : Fin k,
          (if a j then
              Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
                Polynomial.C (vecOfList p k y j)
            else
              1 - (Polynomial.C (vecOfList p k w j - vecOfList p k y j) * Polynomial.X +
                Polynomial.C (vecOfList p k y j))) := by
  have hm : max p 1 = p := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne p))
  have hbw : binaryWord k (binaryValue (List.ofFn a)) = List.ofFn a := by
    simpa only [List.length_ofFn] using binaryWord_binaryValue (List.ofFn a)
  let factor (j : ℕ) : Polynomial (ZMod p) :=
    let yj := y.getD j 0
    let wj := w.getD j 0
    if (List.ofFn a).getD j false then
      Polynomial.C ((yj : ZMod p)) + Polynomial.C ((wj : ZMod p) - (yj : ZMod p)) * Polynomial.X
    else
      Polynomial.C (1 - (yj : ZMod p)) + Polynomial.C ((yj : ZMod p) - (wj : ZMod p)) * Polynomial.X
  have hfold : ∀ m, m ≤ k →
      Polynomial.ofNatCoeffList p
        ((List.range m).foldl (fun cs j =>
          let yj := y.getD j 0
          let wj := w.getD j 0
          let α := if (List.ofFn a).getD j false then yj % max p 1 else subModNat p 1 yj
          let β := if (List.ofFn a).getD j false then subModNat p wj yj else subModNat p yj wj
          mulLinearMod p α β cs) [W.getD (binaryValue (List.ofFn a)) 0 % max p 1]) =
      Polynomial.C (tableFn p k W a) * ∏ j ∈ Finset.range m, factor j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_singleton, hm, tableFn,
        ZMod.natCast_mod]
    | succ m ih =>
      intro hm_le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ofNatCoeffList_mulLinearMod, ih (by omega), Finset.prod_range_succ]
      have hf : Polynomial.C ((if (List.ofFn a).getD m false then y.getD m 0 % max p 1
            else subModNat p 1 (y.getD m 0) : ℕ) : ZMod p) +
          Polynomial.C ((if (List.ofFn a).getD m false then subModNat p (w.getD m 0) (y.getD m 0)
            else subModNat p (y.getD m 0) (w.getD m 0) : ℕ) : ZMod p) * Polynomial.X =
          factor m := by
        dsimp only [factor]
        cases (List.ofFn a).getD m false <;> simp [hm, natCast_subModNat, ZMod.natCast_mod]
      rw [hf]; ring
  rw [lineTermPoly, hbw, hfold k le_rfl, Finset.prod_range]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : (List.ofFn a).getD j.val false = a j := by simp [List.getD_eq_getElem?_getD]
  simp only [factor, hbit, vecOfList]
  cases a j <;> simp <;> ring

/-- Single coefficient `d ≤ k` of `restrictLine y w W` modulo `max p 1`. -/
private def lineCoeff (p k : ℕ) (W y w : List ℕ) (d : ℕ) : ℕ :=
  rangeModSum (fun aIdx => (lineTermPoly ⟨p, k, W, y, w, d⟩ aIdx).getD d 0) (max p 1) (2 ^ k)

/-- Compute the `k + 1` coefficients (modulo `max p 1`) of `restrictLine y w W`. -/
def linePolyCoeffs (p k : ℕ) (W y w : List ℕ) : List ℕ :=
  (List.range (k + 1)).map fun d => lineCoeff p k W y w d

theorem length_linePolyCoeffs (p k : ℕ) (W y w : List ℕ) :
    (linePolyCoeffs p k W y w).length = k + 1 := by
  simp [linePolyCoeffs]

theorem mem_linePolyCoeffs_lt (p k : ℕ) (W y w : List ℕ) {c : ℕ}
    (hc : c ∈ linePolyCoeffs p k W y w) : c < max p 1 := by
  simp only [linePolyCoeffs, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact rangeModSum_lt _ (by omega) _

/-- `linePolyCoeffs` computes the exact line-restriction polynomial `restrictLine` over `ZMod p`. -/
theorem ofNatCoeffList_linePolyCoeffs {p : ℕ} [Fact p.Prime] (k : ℕ) (W y w : List ℕ) :
    Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w) =
      restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) := by
  have hm : max p 1 = p := max_eq_left (Nat.Prime.pos Fact.out)
  have hr : restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) =
      ∑ a : Fin k → Bool,
        Polynomial.ofNatCoeffList p
          (lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a))) := by
    rw [restrictLine, multilinearExtension, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ofNatCoeffList_lineTermPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      indicatorPoly, MvPolynomial.eval₂_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases a j <;> simp
  rw [hr]
  ext d
  by_cases hd : d < k + 1
  · rw [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList, linePolyCoeffs,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hd,
      Option.map_some, Option.map_some, Option.getD_some, lineCoeff, rangeModSum_eq_sum_mod, hm,
      ZMod.natCast_mod, Nat.cast_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [← sum_binaryValue_lt (n := k) le_rfl
      (fun idx => ((lineTermPoly ⟨p, k, W, y, w, d⟩ idx).getD d 0 : ZMod p))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlt : binaryValue (List.ofFn a) < 2 ^ k := by
      simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn a)
    simp only [hlt, ↓reduceIte]
    have hsame : lineTermPoly ⟨p, k, W, y, w, d⟩ (binaryValue (List.ofFn a)) =
        lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a)) := rfl
    rw [hsame, Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList]
    simpa only [Nat.cast_zero] using
      (List.getD_map (l := lineTermPoly ⟨p, k, W, y, w, 0⟩ (binaryValue (List.ofFn a)))
        (n := d) (d := 0) (Nat.cast : ℕ → ZMod p)).symm
  · have hdeg1 : (Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w)).natDegree ≤ k := by
      refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
      simp [length_linePolyCoeffs]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), ← hr,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_restrictLine_le _ _ _).trans_lt (by omega))]

/-! ### Explicit deterministic core GKR honest prover -/

/-- Internal state tracked by the deterministic core GKR honest prover across the output challenge,
sumcheck rounds, and line-restriction steps. -/
private structure CoreState where
  started : Bool
  remaining : ℕ
  point : List ℕ
  challenges : List ℕ
  awaitingChallenge : Bool

/-- Tuple encoding of `CoreState`. -/
private enc_structure encCoreState : CoreState where
  started : encBool,
  remaining : encNat,
  point : encNatList,
  challenges : encNatList,
  awaitingChallenge : encBool

private def coreInit : CoreState := ⟨false, 0, [], [], false⟩

private def coreStep {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (s : CoreState) (msg : List Bool) : CoreState :=
  if !s.started then
    ⟨true, (C inst.index).depth, (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

private def coreReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (s : CoreState) : List Bool :=
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := (C inst.index).width i
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    if s.challenges.length < 2 * kIn then
      encodeResidues inst.modulus
        (sumcheckRoundCoeffs C wiring inst.index i inst.modulus W s.point s.challenges)
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (linePolyCoeffs inst.modulus kIn W y w)

private noncomputable def coreProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) : Complexity.Prover Unit where
  State := CoreState
  init := coreInit
  respond q s := PMF.pure (coreReply C wiring inst s, coreStep C inst s q.2)

private def coreStateOfHistory {I : Type} (C : I → LayeredCircuit) (inst : Instance I)
    (h : Interaction.History) : CoreState :=
  h.foldl (fun s pair => coreStep C inst s pair.1) coreInit

/-- History-function reply for `Prover.ofHistoryFun`: reconstructs the core GKR round state from
`h` and computes the honest sumcheck or line-restriction polynomial reply. -/
def coreHistoryReply {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (inst : Instance I) (h : Interaction.History) (_msg : List Bool) : List Bool :=
  coreReply C wiring inst (coreStateOfHistory C inst h)

/-- `Prover.ofHistoryFun` presentation of the deterministic core GKR honest prover. -/
@[expose] noncomputable def coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) : Complexity.Prover Unit :=
  Prover.ofHistoryFun (coreHistoryReply C wiring inst)

@[simp] theorem coreHistoryProver_eq {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) :
    coreHistoryProver C wiring inst = Prover.ofHistoryFun (coreHistoryReply C wiring inst) := rfl

@[simp] theorem coreHistoryReply_nil {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (msg : List Bool) :
    coreHistoryReply C wiring inst [] msg = [] := by
  unfold coreHistoryReply coreStateOfHistory coreReply coreInit
  rfl

private theorem coreStateOfHistory_remaining_le {I : Type} (C : I → LayeredCircuit)
    (inst : Instance I) (h : Interaction.History) :
    (coreStateOfHistory C inst h).remaining ≤ (C inst.index).depth := by
  have hstep (s : CoreState) (msg : List Bool) (hs : s.remaining ≤ (C inst.index).depth) :
      (coreStep C inst s msg).remaining ≤ (C inst.index).depth := by
    dsimp only [coreStep]
    split_ifs <;> (try dsimp only) <;> omega
  have hfold : ∀ (l : Interaction.History) (s : CoreState),
      s.remaining ≤ (C inst.index).depth →
      (l.foldl (fun st p => coreStep C inst st p.1) s).remaining ≤ (C inst.index).depth := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons p l ih => intro s hs; exact ih _ (hstep s p.1 hs)
  exact hfold h coreInit (Nat.zero_le _)

private theorem length_encodeResidues_le {p : ℕ} {l : List ℕ}
    (hl : ∀ c ∈ l, c < max p 1) :
    (encodeResidues p l).length = l.length * elemWidth p := by
  have hlt : ∀ c ∈ l, c < 2 ^ elemWidth p := fun c hc => by
    have h1 := hl c hc
    have h2 : p < 2 ^ elemWidth p := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    have h3 : 1 < 2 ^ elemWidth p := by
      have : 1 ≤ elemWidth p := by simp [elemWidth]
      exact Nat.one_lt_two_pow (by omega)
    omega
  induction l with
  | nil => simp [encodeResidues]
  | cons a l ih =>
    rw [encodeResidues, List.flatMap_cons, List.length_append,
      length_binaryWord (hlt a List.mem_cons_self), ← encodeResidues,
      ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
        (fun c hc => hlt c (List.mem_cons_of_mem a hc)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Every reply produced by `coreHistoryReply` has bit length at most
`((C inst.index).sizeBound + 3) * elemWidth inst.modulus`. -/
theorem length_coreHistoryReply_le {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (inst : Instance I) (h : Interaction.History)
    (msg : List Bool) :
    (coreHistoryReply C wiring inst h msg).length ≤
      ((C inst.index).sizeBound + 3) * elemWidth inst.modulus := by
  have hrem := coreStateOfHistory_remaining_le C inst h
  dsimp only [coreHistoryReply, coreReply]
  set s := coreStateOfHistory C inst h
  split_ifs with hskip hsc
  · simp
  · rw [length_encodeResidues_le (fun _ hc =>
        mem_sumcheckRoundCoeffs_lt C wiring inst.index _ inst.modulus _ _ _ hc),
      length_sumcheckRoundCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hi : s.remaining - 1 ≤ (C inst.index).depth := by omega
    have hw : (C inst.index).width (s.remaining - 1) ≤ (C inst.index).sizeBound :=
      (C inst.index).width_le_sizeBound hi
    rw [length_encodeResidues_le (fun _ hc => mem_linePolyCoeffs_lt inst.modulus _ _ _ _ hc),
      length_linePolyCoeffs]
    exact Nat.mul_le_mul_right _ (by omega)

/-- On every execution of `verifierWithLineCheck` (with a deterministic line checker) against
`coreHistoryProver`, the transcript has at most `1 + depth * (4 * sizeBound + 2)` rounds, every
verifier message has length at most `sizeBound * (2 * (encNat p).length + 1)`, and every prover
reply has length at most `(sizeBound + 3) * elemWidth p`. -/
theorem support_run_verifierWithLineCheck_coreHistoryProver_bounds {I : Type}
    (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (inst : Instance I) {out : Bool × Interaction.History}
    (hout : out ∈ ((coreHistoryProver C wiring inst).run
      (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support) :
    out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
    (∀ e ∈ out.2,
      e.1.length ≤ (C inst.index).sizeBound * (2 * (encNat inst.modulus).length + 1) ∧
      e.2.length ≤ ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) := by
  obtain ⟨hlen, hmsg, hrep⟩ :=
    support_runWith_verifierWithLineCheck_historyReply C check inst
      (coreHistoryReply C wiring inst) hout
  have hsum : ∑ i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).width i + 2) ≤
      (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) := by
    calc _ ≤ ∑ _i ∈ Finset.range (C inst.index).depth, (4 * (C inst.index).sizeBound + 2) :=
          Finset.sum_le_sum fun i hi => by
            have := (C inst.index).width_le_sizeBound (Finset.mem_range.mp hi).le
            omega
      _ = _ := by simp
  have hmax : max 1 ((C inst.index).width (C inst.index).depth) ≤ (C inst.index).sizeBound :=
    max_le (C inst.index).one_le_sizeBound ((C inst.index).width_le_sizeBound le_rfl)
  refine ⟨hlen.trans (Nat.add_le_add_left hsum 1), fun e he => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨(hmsg _ (List.getElem_mem hk)).trans (Nat.mul_le_mul_right _ hmax), ?_⟩
  rw [hrep k hk]
  exact length_coreHistoryReply_le C wiring inst _ _

/-! ### Perfect completeness of `coreHistoryProver` -/

private theorem run_ofHistoryFun_eq_stateful {S α : Type} (init : S)
    (step : S → List Bool → S) (reply : S → List Bool)
    (comp : FunctionOracleComp Unit α) (h : Interaction.History) :
    let P_hist :=
      Prover.ofHistoryFun fun hist _ => reply (hist.foldl (fun s p => step s p.1) init)
    let P_st : Complexity.Prover Unit :=
      { State := S, init := init, respond := fun q s => PMF.pure (reply s, step s q.2) }
    (P_hist.run comp h).map Prod.fst =
      (P_st.run comp (h.foldl (fun s p => step s p.1) init)).map Prod.fst := by
  induction comp generalizing h with
  | pure a => simp [Prover.run_pure]
  | liftBind q next ih =>
    rcases q with n | ⟨⟨⟩, m⟩
    · simp only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        PFunctor.FreeM.foldFreeM, OracleComp.sumHandler, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => ih x h)
    · simp only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        PFunctor.FreeM.foldFreeM, OracleComp.sumHandler, Prover.ofHistoryFun, PMF.pure_bind]
      simpa only [Prover.run_eq_runWith, ProbOracleComp.runWith, OracleComp.runWith,
        OracleComp.sumHandler, Prover.ofHistoryFun, List.foldl_append, List.foldl_cons,
        List.foldl_nil] using
        ih (reply (h.foldl (fun s p => step s p.1) init))
          (h ++ [(m, reply (h.foldl (fun s p => step s p.1) init))])

private theorem acceptProb_verifierWithLineCheck_coreProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.Correct C → check q = true)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreProver C wiring inst) = 1 := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hm : max inst.modulus 1 = inst.modulus := max_eq_left hp.pos
  refine acceptProb_verifierWithLineCheck_of_honestProver C check hcheck inst hmin hcorr
    (coreProver C wiring inst) (fun rem pt ch wait => ⟨true, rem, pt, ch, wait⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro r _ _
    exact ⟨[], by simp [coreProver, coreInit, coreReply, coreStep,
      (Decoder.list Decoder.nat).decode_enc]⟩
  · intro i hi z _ ch hch
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    refine ⟨sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch,
      by simp [length_sumcheckRoundCoeffs],
      fun c hc => hm ▸ mem_sumcheckRoundCoeffs_lt C wiring inst.index i inst.modulus W z ch hc,
      ?_, ?_⟩
    · rw [ofNatCoeffList_sumcheckRoundCoeffs C wiring inst.index i inst.modulus W z ch
        (by omega) (fun g => hw g i hi),
        tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
    · simp [coreProver, coreReply, coreStep, hch, W]
  · intro i hi z _ ch hch r _
    refine ⟨[], ?_⟩
    simp only [coreProver, coreReply, coreStep, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true, ↓reduceIte, Nat.add_sub_cancel,
      hch, Decoder.nat.decode_enc]
  · intro i hi z _ ch hch
    let W := evalLayerTable C wiring inst.index inst.modulus inst.input i
    set kIn := (C inst.index).width i
    let y := ch.take kIn
    let w := (ch.drop kIn).take kIn
    refine ⟨linePolyCoeffs inst.modulus kIn W y w,
      by simp [length_linePolyCoeffs, kIn],
      fun c hc => hm ▸ mem_linePolyCoeffs_lt inst.modulus kIn W y w hc,
      ?_, ?_⟩
    · rw [ofNatCoeffList_linePolyCoeffs,
        tableFn_evalLayerTable C wiring inst.index inst.modulus inst.input hw i (by omega)]
    · simp [coreProver, coreReply, coreStep, hch, W, kIn, y, w]
  · intro i hi z _ ch hch t _
    refine ⟨[], ?_⟩
    simp only [coreProver, coreReply, coreStep, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.or_true, ↓reduceIte, Nat.add_sub_cancel,
      hch, lt_self_iff_false, Decoder.nat.decode_enc]

/-- **Perfect completeness of `coreHistoryProver`**: against `verifierWithLineCheck` with any
line-equation checker accepting all correct equations, `coreHistoryProver C wiring inst` is
accepted with probability `1` whenever `inst.modulus` is prime, meets `minModulus`, and `inst`
carries the true circuit output. -/
theorem acceptProb_verifierWithLineCheck_coreHistoryProver {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.Correct C → check q = true)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (C inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor C)
    (hw : ∀ g r, r < (C inst.index).depth →
      ∀ (a : Fin ((C inst.index).width (r + 1)) → Bool) (b c : Fin ((C inst.index).width r) → Bool),
        wiring ⟨inst.index, g, r, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C inst.index).isWiring g r a b c) :
    acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
      (coreHistoryProver C wiring inst) = 1 := by
  have heq := congrArg (fun μ : PMF Bool => μ true)
    (run_ofHistoryFun_eq_stateful coreInit (coreStep C inst)
      (coreReply C wiring inst) (verifierWithLineCheck C (fun q => pure (check q)) inst) [])
  exact heq.trans (acceptProb_verifierWithLineCheck_coreProver C wiring check hcheck inst hp hmin
    hcorr hw)

/-! ### Native multi-tape runtime certificates via unary size padding -/

section Runtime

open ComputableInPolyTime

private theorem computableInPolyTime_evalTableMLEMod :
    ComputableInPolyTime
      (fun x : TablePoint × List ℕ => evalTableMLEMod x.1.modulus x.1.width x.2 x.1.point)
      (encProd encTablePoint encNatList) encNat := by
  obtain ⟨e, d, h⟩ := exists_computableInO_evalTableMLEMod
  have hw (x : TablePoint × List ℕ) :
      x.1.width ≤ (encProd encTablePoint encNatList x).length := by
    enc_len [encTablePoint_apply, encTablePointFields]
  have hlog (x : TablePoint × List ℕ) :
      Nat.log2 x.1.modulus ≤ (encProd encTablePoint encNatList x).length := by
    have h1 : Nat.log2 x.1.modulus ≤ (encNat x.1.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size x.1.modulus
    enc_len [encTablePoint_apply, encTablePointFields] at h1 ⊢
  exact h.computableInPolyTime (by growth_poly [hw, hlog]) (by growth_poly [hw, hlog])

private theorem computableInPolyTime_elemWidth :
    ComputableInPolyTime elemWidth encNat encUnary := by
  unfold elemWidth; polytime

private theorem computableInPolyTime_encodeResidues :
    ComputableInPolyTime (fun q : ℕ × List ℕ => encodeResidues q.1 q.2)
      (encProd encNat encNatList) encBits := by
  have hew := computableInPolyTime_elemWidth
  have hbw : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => binaryWord (elemWidth q.1.1) q.2)
      (encProd (encProd encNat encNatList) encNat) encBits :=
    binaryWord_polyTime (by polytime) (by polytime)
  exact flatMapToBitsWithInput (by polytime) hbw

private theorem length_encNat_max_one (p : ℕ) :
    (encNat (max p 1)).length ≤ (encNat p).length + 1 := by
  by_cases hp : p = 0
  · subst hp; decide
  · rw [max_eq_left (by omega)]; omega

private theorem length_encNat_lt_max_one {v p : ℕ} (hv : v < max p 1) :
    (encNat v).length ≤ (encNat p).length + 1 :=
  (length_encNat_mono hv.le).trans (length_encNat_max_one p)

private theorem exists_poly_mono {α : Type} {size f : α → ℕ} (h : PolyBounded size f) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧ ∀ a, f a ≤ P (size a) := by
  obtain ⟨c, d, hle⟩ := h.exists_le
  refine ⟨fun n => c * (n + 1) ^ d, by fun_prop, fun _ _ hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d), hle⟩

@[fun_prop]
private theorem computableInPolyTime_max_one {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => max (f x) 1) enc encNat :=
  binary_max' hf (const 1)

private theorem computableInPolyTime_foldl_max_nat {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} (hl : ComputableInPolyTime l enc encNatList) :
    ComputableInPolyTime (fun x => (l x).foldl max 1) enc encNat := by
  refine foldl_inv (encA := encNat) hl (by polytime) (binary_max' (by polytime) (by polytime))
    (fun x acc => acc = 1 ∨ acc ∈ l x) (fun _ => Or.inl rfl)
    (fun x acc a ha hinv => by
      rcases max_choice acc a with h | h <;> rw [h]
      · exact hinv
      · exact Or.inr ha)
    (size := fun x => (encNatList (l x)).length + 1)
    (hl.polyBounded_length.add (.const 1)) fun x acc hinv => ?_
  rcases hinv with rfl | hmem
  · simp [encNat_apply]
  · exact (length_le_encList_of_mem encNat hmem).trans (Nat.le_succ _)

private theorem computableInPolyTime_rangeModSum {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ → ℕ} {modulus count : α → ℕ}
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd enc encNat) encNat)
    (hmod : ComputableInPolyTime modulus enc encNat)
    (hcnt : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => rangeModSum (f x) (max (modulus x) 1) (count x)) enc encNat := by
  have hlist := range_binary' hcnt
  have hmod1 : ComputableInPolyTime (fun x => max (modulus x) 1) enc encNat := by polytime
  have hstep : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => (q.1.2 + f q.1.1 q.2) % max (modulus q.1.1) 1)
      (encProd (encProd enc encNat) encNat) encNat := by polytime
  have hres := foldlWith_nat_le (par := id)
    (step := fun par accV t => (accV + f par t) % max (modulus par) 1)
    id' hlist (const 0) hmod1 hstep (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => (Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)
  unfold rangeModSum
  exact hres

/-- Polynomial-time access to a circuit family's depth, widths, and Boolean wiring once a unary
size pad `pad ≥ W ι + (C ι).sizeBound` is supplied alongside the input. -/
private structure PaddedCoreAccess {I : Type} (encI : I ↪ List Bool) (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (W : I → ℕ) where
  depthP : I × ℕ → ℕ
  widthP : (I × ℕ) × ℕ → ℕ
  wiringP : WiringQuery I × ℕ → Bool
  depthP_polyTime : ComputableInPolyTime depthP (encProd encI encUnary) encUnary
  widthP_polyTime : ComputableInPolyTime widthP (encProd (encProd encI encUnary) encNat) encUnary
  wiringP_polyTime :
    ComputableInPolyTime wiringP (encProd (encWiringQuery I encI encNat) encUnary) encBool
  depthP_le : ∀ ι pad, depthP (ι, pad) ≤ pad
  widthP_le : ∀ ι pad i, widthP ((ι, pad), i) ≤ pad
  depthP_eq : ∀ ι pad, W ι + (C ι).sizeBound ≤ pad → depthP (ι, pad) = (C ι).depth
  widthP_eq : ∀ ι pad i, W ι + (C ι).sizeBound ≤ pad → i ≤ (C ι).depth →
    widthP ((ι, pad), i) = (C ι).width i
  wiringP_eq : ∀ q pad, W q.index + (C q.index).sizeBound ≤ pad → q.layer < (C q.index).depth →
    wiringP (q, pad) = wiring q

private def PaddedCoreAccess.powWidthP {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (u : (I × ℕ) × ℕ) : ℕ :=
  min u.1.2 (2 ^ acc.widthP u)

private theorem PaddedCoreAccess.powWidthP_polyTime {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime acc.powWidthP (encProd (encProd encI encUnary) encNat) encUnary := by
  have hw := acc.widthP_polyTime
  unfold PaddedCoreAccess.powWidthP
  polytime

private theorem PaddedCoreAccess.powWidthP_eq_two_pow {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) {ι : I} {pad i : ℕ}
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hi : i ≤ (C ι).depth) :
    acc.powWidthP ((ι, pad), i) = 2 ^ (C ι).width i := by
  dsimp only [PaddedCoreAccess.powWidthP]
  rw [acc.widthP_eq ι pad i hpad hi]
  exact Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi).trans (by omega))

private def paddedEvalGateMod {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : GateEvalQuery I) (pad : ℕ) : ℕ :=
  let n := min pad (2 ^ q.kIn)
  rangeModSum (gatePairTerm (fun wq => acc.wiringP (wq, pad)) q) (max q.modulus 1) (n * n)

private theorem paddedEvalGateMod_eq {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : GateEvalQuery I) (pad : ℕ)
    (hpad : W q.index + (C q.index).sizeBound ≤ pad) (hqk : q.kIn = (C q.index).width q.layer)
    (hql : q.layer < (C q.index).depth) :
    paddedEvalGateMod acc q pad = evalGateMod wiring q := by
  have hpow : 2 ^ q.kIn ≤ pad := by
    rw [hqk]; exact ((C q.index).two_pow_width_le_sizeBound hql.le).trans (by omega)
  have hmin : min pad (2 ^ q.kIn) = 2 ^ q.kIn := Nat.min_eq_right hpow
  simp only [paddedEvalGateMod, evalGateMod, hmin, rangeModSum]
  refine foldl_congr_mem fun accV t _ => ?_
  dsimp only [gatePairTerm]
  have hA := acc.wiringP_eq ⟨q.index, .add, q.layer, q.outGate, binaryWord q.kIn (t / 2 ^ q.kIn),
    binaryWord q.kIn (t % 2 ^ q.kIn)⟩ pad hpad hql
  have hM := acc.wiringP_eq ⟨q.index, .mul, q.layer, q.outGate, binaryWord q.kIn (t / 2 ^ q.kIn),
    binaryWord q.kIn (t % 2 ^ q.kIn)⟩ pad hpad hql
  simp only [hA, hM]

private theorem computableInPolyTime_paddedEvalGateMod {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime (fun u : GateEvalQuery I × ℕ => paddedEvalGateMod acc u.1 u.2)
      (encProd (encGateEvalQuery I encI) encUnary) encNat := by
  let encU := encProd (encGateEvalQuery I encI) encUnary
  let encP := encProd encU encNat
  have hwp := acc.wiringP_polyTime
  have hterm : ComputableInPolyTime
      (fun p : (GateEvalQuery I × ℕ) × ℕ =>
        gatePairTerm (fun wq => acc.wiringP (wq, p.1.2)) p.1.1 p.2) encP encNat := by
    have hk : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.kIn) encP encUnary :=
      by polytime
    have hprev : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.prevTable)
        encP encNatList := by polytime
    have hdiv : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.2 / 2 ^ p.1.1.kIn)
        encP encNat := by polytime
    have hmod : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.2 % 2 ^ p.1.1.kIn)
        encP encNat := by polytime
    have hbw1 := binaryWord_polyTime hk hdiv
    have hbw2 := binaryWord_polyTime hk hmod
    have hgb := listGetD_binary (encA := encNat) 0 hprev hdiv
    have hgc := listGetD_binary (encA := encNat) 0 hprev hmod
    have hidx : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.index)
        encP encI := by polytime
    have hlay : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.layer)
        encP encNat := by polytime
    have hout : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.1.outGate)
        encP encBits := by polytime
    have hpad : ComputableInPolyTime (fun p : (GateEvalQuery I × ℕ) × ℕ => p.1.2)
        encP encUnary := by polytime
    have hwA := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.add)
      hlay hout hbw1 hbw2).prod hpad)
    have hwM := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.mul)
      hlay hout hbw1 hbw2).prod hpad)
    unfold gatePairTerm
    polytime
  unfold paddedEvalGateMod
  exact computableInPolyTime_rangeModSum hterm (by polytime) (by polytime)

private def paddedStepLayerTable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p pad : ℕ) (tbl : List ℕ) (r : ℕ) :
    List ℕ :=
  let kIn := acc.widthP ((ι, pad), r)
  let kOut := acc.widthP ((ι, pad), r + 1)
  let nOut := acc.powWidthP ((ι, pad), r + 1)
  (List.range nOut).map fun aIdx =>
    paddedEvalGateMod acc ⟨ι, r, kIn, p, tbl, binaryWord kOut aIdx⟩ pad

private def paddedEvalLayerTable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ) :
    List ℕ :=
  let n0 := acc.powWidthP ((ι, pad), 0)
  let init := (List.range n0).map fun idx => input.getD idx 0 % max p 1
  (List.range (min pad m)).foldl (paddedStepLayerTable acc ι p pad) init

private theorem paddedEvalLayerTable_eq {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (p : ℕ) (input : List ℕ) (m pad : ℕ)
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hm : m ≤ (C ι).depth) :
    paddedEvalLayerTable acc ι p input m pad = evalLayerTable C wiring ι p input m := by
  have hmin : min pad m = m :=
    Nat.min_eq_right (hm.trans ((C ι).depth_le_sizeBound.trans (by omega)))
  have hinit : (List.range (acc.powWidthP ((ι, pad), 0))).map
      (fun idx => input.getD idx 0 % max p 1) = initLayerTable p ((C ι).width 0) input := by
    rw [acc.powWidthP_eq_two_pow hpad (Nat.zero_le _), initLayerTable]
  simp only [paddedEvalLayerTable, evalLayerTable, hmin, hinit]
  refine foldl_congr_mem fun tbl r hr => ?_
  have hrlt : r < (C ι).depth := (List.mem_range.mp hr).trans_le hm
  simp only [paddedStepLayerTable, stepLayerTable, acc.widthP_eq ι pad r hpad hrlt.le,
    acc.widthP_eq ι pad (r + 1) hpad hrlt, acc.powWidthP_eq_two_pow hpad hrlt]
  refine List.map_congr_left fun aIdx _ => ?_
  exact paddedEvalGateMod_eq acc _ pad hpad rfl hrlt

private theorem computableInPolyTime_paddedStepLayerTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun q : (((I × ℕ) × ℕ) × List ℕ) × ℕ =>
        paddedStepLayerTable acc q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encI encNat) encUnary) encNatList) encNat)
      encNatList := by
  let Z := ((((I × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ
  let encP := encProd (encProd encI encNat) encUnary
  let encS := encProd (encProd encP encNatList) encNat
  let encZ := encProd encS encNat
  have hwP := acc.widthP_polyTime
  have hpowP := acc.powWidthP_polyTime
  have hgate := computableInPolyTime_paddedEvalGateMod acc
  have hrg : ComputableInPolyTime
      (fun q : (((I × ℕ) × ℕ) × List ℕ) × ℕ =>
        List.range (acc.powWidthP ((q.1.1.1.1, q.1.1.2), q.2 + 1))) encS encNatList :=
    range_binary' (by polytime)
  have hidx : ComputableInPolyTime (fun z : Z => z.1.1.1.1.1) encZ encI := by polytime
  have hlay : ComputableInPolyTime (fun z : Z => z.1.2) encZ encNat := by polytime
  have hkIn : ComputableInPolyTime (fun z : Z => acc.widthP ((z.1.1.1.1.1, z.1.1.1.2), z.1.2))
      encZ encUnary := by polytime
  have hkOut : ComputableInPolyTime
      (fun z : Z => acc.widthP ((z.1.1.1.1.1, z.1.1.1.2), z.1.2 + 1)) encZ encUnary := by polytime
  have hmod : ComputableInPolyTime (fun z : Z => z.1.1.1.1.2) encZ encNat := by polytime
  have htbl : ComputableInPolyTime (fun z : Z => z.1.1.2) encZ encNatList := by polytime
  have hpad : ComputableInPolyTime (fun z : Z => z.1.1.1.2) encZ encUnary := by polytime
  have hgq := encGateEvalQuery_mk_polyTime I encI hidx hlay hkIn hmod htbl
    (binaryWord_polyTime hkOut (snd encS encNat))
  unfold paddedStepLayerTable
  exact mapWithInput hrg (hgate.comp (hgq.prod hpad))

private theorem computableInPolyTime_paddedEvalLayerTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        paddedEvalLayerTable acc u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2 u.2)
      (encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary)
      encNatList := by
  let encIn := encProd (encProd (encProd (encProd encI encNat) encNatList) encNat) encUnary
  let encP := encProd (encProd encI encNat) encUnary
  have hpowP := acc.powWidthP_polyTime
  have hinit : ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range (acc.powWidthP ((u.1.1.1.1, u.2), 0))).map fun idx =>
          u.1.1.2.getD idx 0 % max u.1.1.1.2 1) encIn encNatList := by
    have hrg : ComputableInPolyTime
        (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => List.range (acc.powWidthP ((u.1.1.1.1, u.2), 0)))
        encIn encNatList := range_binary' (by polytime)
    have hget := listGetD_binary (encA := encNat) 0
      (by polytime : ComputableInPolyTime
        (fun q : ((((I × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
        (encProd encIn encNat) encNatList)
      (snd encIn encNat)
    exact mapWithInput hrg (by polytime)
  have hlist := range_binary'
    (by polytime : ComputableInPolyTime (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => min u.2 u.1.2)
      encIn encUnary)
  have hpar : ComputableInPolyTime
      (fun u : (((I × ℕ) × List ℕ) × ℕ) × ℕ => ((u.1.1.1.1, u.1.1.1.2), u.2)) encIn encP := by
    polytime
  have hres := foldlWith_inv (encP := encP)
    (par := fun u => ((u.1.1.1.1, u.1.1.1.2), u.2))
    (step := fun par tbl r => paddedStepLayerTable acc par.1.1 par.1.2 par.2 tbl r)
    hpar hlist hinit (computableInPolyTime_paddedStepLayerTable acc)
    (fun u tbl => tbl.length ≤ u.2 ∧ ∀ v ∈ tbl, v < max u.1.1.1.2 1)
    (fun u => ⟨by simp [PaddedCoreAccess.powWidthP], fun v hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact Nat.mod_lt _ (by omega)⟩)
    (fun u _ _ _ _ => ⟨by simp [paddedStepLayerTable, PaddedCoreAccess.powWidthP], fun v hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact rangeModSum_lt _ (by omega) _⟩)
    (size := fun u => u.2 * (2 * ((encNat u.1.1.1.2).length + 1) + 1))
    (by
      have h1 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : (((I × ℕ) × List ℕ) × ℕ) × ℕ) :
          (encNat u.1.1.1.2).length ≤ (encIn u).length := by enc_len [encIn]
      growth_poly [h1, h2])
    fun u tbl ⟨hlen, hlt⟩ =>
      length_encList_le_mul encNat hlen fun v hv => length_encNat_lt_max_one (hlt v hv)
  exact hres

private def paddedSumcheckRoundCoeff {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (q : SumcheckRoundQuery I) (pad : ℕ) : ℕ :=
  let nIn := min pad (2 ^ q.kIn)
  let nOut := min pad (2 ^ q.kOut)
  rangeModSum (sumcheckTripleCoeff (fun wq => acc.wiringP (wq, pad)) q)
    (max q.modulus 1) (nOut * nIn * nIn)

private theorem paddedSumcheckRoundCoeff_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (ι : I) (i p : ℕ) (tbl z ch : List ℕ) (d pad : ℕ)
    (hpad : W ι + (C ι).sizeBound ≤ pad) (hi : i < (C ι).depth) :
    paddedSumcheckRoundCoeff acc
        ⟨ι, i, (C ι).width i, (C ι).width (i + 1), p, tbl, z, ch, d⟩ pad =
      sumcheckRoundCoeff C wiring ι i p tbl z ch d := by
  have h1 : min pad (2 ^ (C ι).width i) = 2 ^ (C ι).width i :=
    Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi.le).trans (by omega))
  have h2 : min pad (2 ^ (C ι).width (i + 1)) = 2 ^ (C ι).width (i + 1) :=
    Nat.min_eq_right (((C ι).two_pow_width_le_sizeBound hi).trans (by omega))
  simp only [paddedSumcheckRoundCoeff, sumcheckRoundCoeff, h1, h2, rangeModSum]
  refine foldl_congr_mem fun accV t _ => ?_
  dsimp only [sumcheckTripleCoeff, sumcheckTripleCoeffBits]
  have hA := acc.wiringP_eq ⟨ι, .add, i,
    binaryWord ((C ι).width (i + 1)) (t / 2 ^ (C ι).width i / 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t / 2 ^ (C ι).width i % 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t % 2 ^ (C ι).width i)⟩ pad hpad hi
  have hM := acc.wiringP_eq ⟨ι, .mul, i,
    binaryWord ((C ι).width (i + 1)) (t / 2 ^ (C ι).width i / 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t / 2 ^ (C ι).width i % 2 ^ (C ι).width i),
    binaryWord ((C ι).width i) (t % 2 ^ (C ι).width i)⟩ pad hpad hi
  simp only [hA, hM]

private structure SumcheckLinArgs where
  modulus : ℕ
  kIn : ℕ
  table : List ℕ
  challenges : List ℕ
  uBits : List Bool
  vBits : List Bool
  vIdx : ℕ

private enc_structure encSumcheckLinArgs : SumcheckLinArgs where
  modulus : encNat,
  kIn : encUnary,
  table : encNatList,
  challenges : encNatList,
  uBits : encBits,
  vBits : encBits,
  vIdx : encNat

private theorem computableInPolyTime_sumcheckLinearCoeffs :
    ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        sumcheckLinearCoeffs a.modulus a.kIn a.table a.challenges a.uBits a.vBits a.vIdx)
      encSumcheckLinArgs (encProd (encProd encNat encNat) (encProd encNat encNat)) := by
  have hmle := computableInPolyTime_evalTableMLEMod
  have hbToNat : ComputableInPolyTime Bool.toNat encBool encNat := of_finite Bool.toNat
  have htbl : ComputableInPolyTime SumcheckLinArgs.table encSumcheckLinArgs encNatList := by
    polytime
  have hvIdx : ComputableInPolyTime SumcheckLinArgs.vIdx encSumcheckLinArgs encNat := by polytime
  have hgv := listGetD_binary (encA := encNat) 0 htbl hvIdx
  have hu : ComputableInPolyTime SumcheckLinArgs.uBits encSumcheckLinArgs encBits := by polytime
  have hv : ComputableInPolyTime SumcheckLinArgs.vBits encSumcheckLinArgs encBits := by polytime
  have hch : ComputableInPolyTime SumcheckLinArgs.challenges encSumcheckLinArgs encNatList := by
    polytime
  have hk : ComputableInPolyTime SumcheckLinArgs.kIn encSumcheckLinArgs encUnary := by polytime
  have hp : ComputableInPolyTime SumcheckLinArgs.modulus encSumcheckLinArgs encNat := by polytime
  have hbToNat2 : ComputableInPolyTime (fun p : SumcheckLinArgs × Bool => p.2.toNat)
      (encProd encSumcheckLinArgs encBool) encNat := hbToNat.comp (snd encSumcheckLinArgs encBool)
  have huDrop : ComputableInPolyTime
      (fun a : SumcheckLinArgs => (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat)
      encSumcheckLinArgs encNatList :=
    mapWithInput (bitsToList.comp (bitsDropWithInput hu (by polytime))) hbToNat2
  have hvDrop : ComputableInPolyTime
      (fun a : SumcheckLinArgs => (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
      encSumcheckLinArgs encNatList :=
    mapWithInput (bitsToList.comp (bitsDropWithInput hv (by polytime))) hbToNat2
  have hchT := listTakeWithInput hch hk
  have hchD := listDropWithInput hch hk
  have hmkMle : ∀ {pt : SumcheckLinArgs → List ℕ},
      ComputableInPolyTime pt encSumcheckLinArgs encNatList →
      ComputableInPolyTime
        (fun a : SumcheckLinArgs => evalTableMLEMod a.modulus a.kIn a.table (pt a))
        encSumcheckLinArgs encNat := fun hpt =>
    hmle.comp ((encTablePoint_mk_polyTime hp hk hpt).prod htbl)
  have hL0a := hmkMle (pt := fun a =>
    a.challenges ++ 0 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat) (by polytime)
  have hL0b := hmkMle hchT
  have hL1a := hmkMle (pt := fun a =>
    a.challenges ++ 1 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat) (by polytime)
  have hR0b := hmkMle (pt := fun a =>
    a.challenges.drop a.kIn ++ 0 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
    (by polytime)
  have hR1b := hmkMle (pt := fun a =>
    a.challenges.drop a.kIn ++ 1 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat)
    (by polytime)
  have hL0 : ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        if a.challenges.length < a.kIn then
          evalTableMLEMod a.modulus a.kIn a.table
            (a.challenges ++ 0 :: (a.uBits.drop (a.challenges.length + 1)).map Bool.toNat)
        else evalTableMLEMod a.modulus a.kIn a.table (a.challenges.take a.kIn))
      encSumcheckLinArgs encNat := by polytime
  have hR0 : ComputableInPolyTime
      (fun a : SumcheckLinArgs =>
        if a.challenges.length < a.kIn then a.table.getD a.vIdx 0 % max a.modulus 1
        else evalTableMLEMod a.modulus a.kIn a.table
          (a.challenges.drop a.kIn ++
            0 :: (a.vBits.drop (a.challenges.length - a.kIn + 1)).map Bool.toNat))
      encSumcheckLinArgs encNat := by polytime
  have hsubL := computableInPolyTime_subModNat (by polytime) hL1a hL0
  have hsubR := computableInPolyTime_subModNat (by polytime) hR1b hR0
  unfold sumcheckLinearCoeffs
  polytime

private structure SumcheckCombArgs where
  modulus : ℕ
  isAdd : Bool
  isMul : Bool
  uvBit : Bool
  coeffIdx : ℕ
  weight : ℕ
  L0 : ℕ
  L1 : ℕ
  R0 : ℕ
  R1 : ℕ

private enc_structure encSumcheckCombArgs : SumcheckCombArgs where
  modulus : encNat,
  isAdd : encBool,
  isMul : encBool,
  uvBit : encBool,
  coeffIdx : encUnary,
  weight : encNat,
  L0 : encNat,
  L1 : encNat,
  R0 : encNat,
  R1 : encNat

private def sumcheckCombA0 (a : SumcheckCombArgs) : ℕ :=
  ((if a.isAdd then (a.L0 + a.R0) % max a.modulus 1 else 0) +
    (if a.isMul then (a.L0 * a.R0) % max a.modulus 1 else 0)) % max a.modulus 1

private def sumcheckCombA1 (a : SumcheckCombArgs) : ℕ :=
  ((if a.isAdd then (a.L1 + a.R1) % max a.modulus 1 else 0) +
    (if a.isMul then (a.L0 * a.R1 + a.L1 * a.R0) % max a.modulus 1 else 0)) % max a.modulus 1

private theorem computableInPolyTime_sumcheckCombineCoeff :
    ComputableInPolyTime
      (fun a : SumcheckCombArgs =>
        sumcheckCombineCoeff a.modulus a.isAdd a.isMul a.uvBit a.coeffIdx a.weight
          a.L0 a.L1 a.R0 a.R1)
      encSumcheckCombArgs encNat := by
  have hmatch : ∀ {f0 f1 f2 : SumcheckCombArgs → ℕ},
      ComputableInPolyTime f0 encSumcheckCombArgs encNat →
      ComputableInPolyTime f1 encSumcheckCombArgs encNat →
      ComputableInPolyTime f2 encSumcheckCombArgs encNat →
      ComputableInPolyTime (fun a => match a.coeffIdx with | 0 => f0 a | 1 => f1 a | _ => f2 a)
        encSumcheckCombArgs encNat := fun h0 h1 h2 =>
    (ite_decide
      (by polytime : ComputableInPolyTime (fun a : SumcheckCombArgs => decide (a.coeffIdx = 0))
        encSumcheckCombArgs encBool) h0
      (ite_decide
        (by polytime : ComputableInPolyTime (fun a : SumcheckCombArgs => decide (a.coeffIdx = 1))
          encSumcheckCombArgs encBool) h1 h2)).of_enc_eq fun a => by
      cases a.coeffIdx with
      | zero => rfl
      | succ d => cases d <;> rfl
  have hA0 : ComputableInPolyTime sumcheckCombA0 encSumcheckCombArgs encNat := by
    unfold sumcheckCombA0; polytime
  have hA1 : ComputableInPolyTime sumcheckCombA1 encSumcheckCombArgs encNat := by
    unfold sumcheckCombA1; polytime
  have hsub1 := computableInPolyTime_subModNat (by polytime) hA1 hA0
  have hsub2 := computableInPolyTime_subModNat (by polytime) (const 0) hA1
  have hbr1 : ComputableInPolyTime
      (fun a : SumcheckCombArgs => match a.coeffIdx with
        | 0 => 0
        | 1 => (a.weight * sumcheckCombA0 a) % max a.modulus 1
        | _ => (a.weight * sumcheckCombA1 a) % max a.modulus 1)
      encSumcheckCombArgs encNat := hmatch (const 0) (by polytime) (by polytime)
  have hbr2 : ComputableInPolyTime
      (fun a : SumcheckCombArgs => match a.coeffIdx with
        | 0 => (a.weight * sumcheckCombA0 a) % max a.modulus 1
        | 1 => (a.weight * subModNat a.modulus (sumcheckCombA1 a) (sumcheckCombA0 a)) %
            max a.modulus 1
        | _ => (a.weight * subModNat a.modulus 0 (sumcheckCombA1 a)) % max a.modulus 1)
      encSumcheckCombArgs encNat := hmatch (by polytime) (by polytime) (by polytime)
  have huv : ComputableInPolyTime SumcheckCombArgs.uvBit encSumcheckCombArgs encBool := by polytime
  exact ite' huv hbr1 hbr2

private theorem computableInPolyTime_paddedSumcheckTriple {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun p : (SumcheckRoundQuery I × ℕ) × ℕ =>
        sumcheckTripleCoeff (fun wq => acc.wiringP (wq, p.1.2)) p.1.1 p.2)
      (encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat) encNat := by
  let P := (SumcheckRoundQuery I × ℕ) × ℕ
  let encP := encProd (encProd (encSumcheckRoundQuery I encI) encUnary) encNat
  have hwp := acc.wiringP_polyTime
  have hkIn : ComputableInPolyTime (fun p : P => p.1.1.kIn) encP encUnary := by polytime
  have hkOut : ComputableInPolyTime (fun p : P => p.1.1.kOut) encP encUnary := by polytime
  have hvIdx : ComputableInPolyTime (fun p : P => p.2 % 2 ^ p.1.1.kIn) encP encNat := by polytime
  have haBits := binaryWord_polyTime hkOut
    (by polytime : ComputableInPolyTime (fun p : P => p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn)
      encP encNat)
  have huBits := binaryWord_polyTime hkIn
    (by polytime : ComputableInPolyTime (fun p : P => p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn)
      encP encNat)
  have hvBits := binaryWord_polyTime hkIn hvIdx
  have hidx : ComputableInPolyTime (fun p : P => p.1.1.index) encP encI := by polytime
  have hlay : ComputableInPolyTime (fun p : P => p.1.1.layer) encP encNat := by polytime
  have hmod : ComputableInPolyTime (fun p : P => p.1.1.modulus) encP encNat := by polytime
  have htbl : ComputableInPolyTime (fun p : P => p.1.1.table) encP encNatList := by polytime
  have hpt : ComputableInPolyTime (fun p : P => p.1.1.point) encP encNatList := by polytime
  have hch : ComputableInPolyTime (fun p : P => p.1.1.challenges) encP encNatList := by polytime
  have hci : ComputableInPolyTime (fun p : P => p.1.1.coeffIdx) encP encUnary := by polytime
  have hpad : ComputableInPolyTime (fun p : P => p.1.2) encP encUnary := by polytime
  have hisAdd := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.add)
    hlay haBits huBits hvBits).prod hpad)
  have hisMul := hwp.comp ((encWiringQuery_mk_polyTime I encI encNat hidx (const Gate.mul)
    hlay haBits huBits hvBits).prod hpad)
  have huvBits : ComputableInPolyTime
      (fun p : P => binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
        binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)) encP encBits := by polytime
  have hchLen : ComputableInPolyTime (fun p : P => p.1.1.challenges.length) encP encUnary := by
    polytime
  have htakeBits := bitsTakeWithInput huvBits hchLen
  have huvBit := bitsGetDWithInput huvBits hchLen false
  have hzW := computableInPolyTime_evalIndicatorMod hmod haBits hpt
  have hchW := computableInPolyTime_evalIndicatorMod hmod htakeBits hch
  have hwt : ComputableInPolyTime
      (fun p : P => (evalIndicatorMod p.1.1.modulus
          (binaryWord p.1.1.kOut (p.2 / 2 ^ p.1.1.kIn / 2 ^ p.1.1.kIn)) p.1.1.point *
          evalIndicatorMod p.1.1.modulus
            ((binaryWord p.1.1.kIn (p.2 / 2 ^ p.1.1.kIn % 2 ^ p.1.1.kIn) ++
              binaryWord p.1.1.kIn (p.2 % 2 ^ p.1.1.kIn)).take p.1.1.challenges.length)
            p.1.1.challenges) % max p.1.1.modulus 1) encP encNat := by polytime
  have hlr := computableInPolyTime_sumcheckLinearCoeffs.comp
    (encSumcheckLinArgs_mk_polyTime hmod hkIn htbl hch huBits hvBits hvIdx)
  have hcomb := computableInPolyTime_sumcheckCombineCoeff.comp
    (encSumcheckCombArgs_mk_polyTime hmod hisAdd hisMul huvBit hci hwt
      ((fst encNat encNat).comp ((fst (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((snd encNat encNat).comp ((fst (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((fst encNat encNat).comp ((snd (encProd encNat encNat) (encProd encNat encNat)).comp hlr))
      ((snd encNat encNat).comp ((snd (encProd encNat encNat) (encProd encNat encNat)).comp hlr)))
  unfold sumcheckTripleCoeff sumcheckTripleCoeffBits
  polytime

private theorem computableInPolyTime_paddedSumcheckRoundCoeff {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime (fun u : SumcheckRoundQuery I × ℕ => paddedSumcheckRoundCoeff acc u.1 u.2)
      (encProd (encSumcheckRoundQuery I encI) encUnary) encNat := by
  unfold paddedSumcheckRoundCoeff
  exact computableInPolyTime_rangeModSum (computableInPolyTime_paddedSumcheckTriple acc)
    (by polytime) (by polytime)

private structure MulLinearArgs where
  modulus : ℕ
  alpha : ℕ
  beta : ℕ
  coeffs : List ℕ

private enc_structure encMulLinearArgs : MulLinearArgs where
  modulus : encNat,
  alpha : encNat,
  beta : encNat,
  coeffs : encNatList

private theorem computableInPolyTime_mulLinearMod :
    ComputableInPolyTime (fun q : MulLinearArgs => mulLinearMod q.modulus q.alpha q.beta q.coeffs)
      encMulLinearArgs encNatList := by
  let encP := encProd encMulLinearArgs encUnary
  have hcs : ComputableInPolyTime (fun p : MulLinearArgs × ℕ => p.1.coeffs) encP encNatList := by
    polytime
  have hg1 : ComputableInPolyTime (fun p : MulLinearArgs × ℕ => p.1.coeffs.getD p.2 0)
      encP encNat := listGetDWithInput hcs (by polytime) 0
  have hg2 : ComputableInPolyTime (fun p : MulLinearArgs × ℕ => p.1.coeffs.getD (p.2 - 1) 0)
      encP encNat :=
    listGetDWithInput hcs (unary_sub' (snd encMulLinearArgs encUnary) (const 1)) 0
  have hterm : ComputableInPolyTime
      (fun p : MulLinearArgs × ℕ =>
        (p.1.alpha * p.1.coeffs.getD p.2 0 +
          if p.2 = 0 then 0 else p.1.beta * p.1.coeffs.getD (p.2 - 1) 0) % max p.1.modulus 1)
      encP encNat := by polytime
  have hlen : ComputableInPolyTime (fun q : MulLinearArgs => q.coeffs.length + 1)
      encMulLinearArgs encUnary := by polytime
  unfold mulLinearMod
  exact listTabulate hlen hterm

private def lineTermPolyStep (par : LinePolyQuery × List Bool) (cs : List ℕ) (j : ℕ) : List ℕ :=
  let q := par.1
  let bits := par.2
  let yj := q.leftPt.getD j 0
  let wj := q.rightPt.getD j 0
  let α := if bits.getD j false then yj % max q.modulus 1 else subModNat q.modulus 1 yj
  let β := if bits.getD j false then subModNat q.modulus wj yj else subModNat q.modulus yj wj
  mulLinearMod q.modulus α β cs

private theorem computableInPolyTime_lineTermPolyStep :
    ComputableInPolyTime
      (fun p : ((LinePolyQuery × List Bool) × List ℕ) × ℕ => lineTermPolyStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encLinePolyQuery encBits) encNatList) encUnary) encNatList := by
  let S := ((LinePolyQuery × List Bool) × List ℕ) × ℕ
  let encS := encProd (encProd (encProd encLinePolyQuery encBits) encNatList) encUnary
  have hml := computableInPolyTime_mulLinearMod
  have hmodS : ComputableInPolyTime (fun p : S => p.1.1.1.modulus) encS encNat := by polytime
  have hlp : ComputableInPolyTime (fun p : S => p.1.1.1.leftPt) encS encNatList := by polytime
  have hrp : ComputableInPolyTime (fun p : S => p.1.1.1.rightPt) encS encNatList := by polytime
  have hbits : ComputableInPolyTime (fun p : S => p.1.1.2) encS encBits := by polytime
  have hcsS : ComputableInPolyTime (fun p : S => p.1.2) encS encNatList := by polytime
  have hjS : ComputableInPolyTime (fun p : S => p.2) encS encUnary := by polytime
  have hyj := listGetDWithInput hlp hjS 0
  have hwj := listGetDWithInput hrp hjS 0
  have hbit := bitsGetDWithInput hbits hjS false
  have hα1 := computableInPolyTime_subModNat hmodS (const 1) hyj
  have hβ1 := computableInPolyTime_subModNat hmodS hwj hyj
  have hβ2 := computableInPolyTime_subModNat hmodS hyj hwj
  have hα : ComputableInPolyTime
      (fun p : S => if p.1.1.2.getD p.2 false then p.1.1.1.leftPt.getD p.2 0 % max p.1.1.1.modulus 1
        else subModNat p.1.1.1.modulus 1 (p.1.1.1.leftPt.getD p.2 0)) encS encNat := by polytime
  have hβ : ComputableInPolyTime
      (fun p : S => if p.1.1.2.getD p.2 false then
          subModNat p.1.1.1.modulus (p.1.1.1.rightPt.getD p.2 0) (p.1.1.1.leftPt.getD p.2 0)
        else subModNat p.1.1.1.modulus (p.1.1.1.leftPt.getD p.2 0) (p.1.1.1.rightPt.getD p.2 0))
      encS encNat := by polytime
  unfold lineTermPolyStep
  exact hml.comp (encMulLinearArgs_mk_polyTime hmodS hα hβ hcsS)

private theorem computableInPolyTime_lineTermPoly :
    ComputableInPolyTime (fun u : LinePolyQuery × ℕ => lineTermPoly u.1 u.2)
      (encProd encLinePolyQuery encNat) encNatList := by
  let encIn := encProd encLinePolyQuery encNat
  let encPar := encProd encLinePolyQuery encBits
  have htblIn : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => u.1.table)
      encIn encNatList := by polytime
  have hidxIn : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => u.2) encIn encNat := by
    polytime
  have hwidIn : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => u.1.width) encIn encUnary := by
    polytime
  have hinit : ComputableInPolyTime
      (fun u : LinePolyQuery × ℕ => [u.1.table.getD u.2 0 % max u.1.modulus 1])
      encIn encNatList := by
    have hget := listGetD_binary (encA := encNat) 0 htblIn hidxIn
    polytime
  have hparIn : ComputableInPolyTime
      (fun u : LinePolyQuery × ℕ => (u.1, binaryWord u.1.width u.2)) encIn encPar :=
    (fst encLinePolyQuery encNat).prod (binaryWord_polyTime hwidIn hidxIn)
  have hrgIn : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => List.range u.1.width)
      encIn (encList encUnary) := range.comp hwidIn
  unfold lineTermPoly
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (step := lineTermPolyStep)
    hparIn hrgIn hinit computableInPolyTime_lineTermPolyStep
    (fun u pre cs => cs.length ≤ pre.length + 1 ∧ ∀ c ∈ cs, c < max u.1.modulus 1)
    (fun u => ⟨by simp, fun c hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact Nat.mod_lt _ (by omega)⟩)
    (fun u pre cs j _ ⟨hlen, _⟩ => ⟨by
      simp only [lineTermPolyStep, length_mulLinearMod, List.length_append, List.length_singleton]
      omega, fun c hc => mem_mulLinearMod_lt _ _ _ _ hc⟩)
    (size := fun u => (u.1.width + 1) * (2 * ((encNat u.1.modulus).length + 1) + 1))
    (by
      have hk (u : LinePolyQuery × ℕ) : u.1.width ≤ (encIn u).length := by
        enc_len [encIn, encLinePolyQuery_apply, encLinePolyQueryFields]
      have hm (u : LinePolyQuery × ℕ) : (encNat u.1.modulus).length ≤ (encIn u).length := by
        enc_len [encIn, encLinePolyQuery_apply, encLinePolyQueryFields]
      growth_poly [hk, hm])
    fun u pre cs hpre ⟨hlen, hlt⟩ => by
      have hpre_le : pre.length ≤ u.1.width := by
        simpa only [Function.comp_apply, List.length_range] using hpre.length_le
      exact length_encList_le_mul encNat (hlen.trans (by omega)) fun c hc =>
        length_encNat_lt_max_one (hlt c hc)).1

private def paddedLinePolyCoeffs (p k : ℕ) (tbl y w : List ℕ) (pad : ℕ) : List ℕ :=
  (List.range (k + 1)).map fun d =>
    rangeModSum (fun aIdx => (lineTermPoly ⟨p, k, tbl, y, w, d⟩ aIdx).getD d 0)
      (max p 1) (min pad (2 ^ k))

private theorem paddedLinePolyCoeffs_eq (p k : ℕ) (tbl y w : List ℕ) (pad : ℕ)
    (hpow : 2 ^ k ≤ pad) :
    paddedLinePolyCoeffs p k tbl y w pad = linePolyCoeffs p k tbl y w := by
  simp [paddedLinePolyCoeffs, linePolyCoeffs, lineCoeff, Nat.min_eq_right hpow]

private structure LinePolyPaddedArgs where
  modulus : ℕ
  width : ℕ
  table : List ℕ
  leftPt : List ℕ
  rightPt : List ℕ
  pad : ℕ

private enc_structure encLinePolyPaddedArgs : LinePolyPaddedArgs where
  modulus : encNat,
  width : encUnary,
  table : encNatList,
  leftPt : encNatList,
  rightPt : encNatList,
  pad : encUnary

private def paddedLinePolyStep (q : LinePolyQuery) (accV aIdx : ℕ) : ℕ :=
  (accV + (lineTermPoly q aIdx).getD q.coeffIdx 0) % max q.modulus 1

private theorem computableInPolyTime_paddedLinePolyStep :
    ComputableInPolyTime
      (fun q : (LinePolyQuery × ℕ) × ℕ => paddedLinePolyStep q.1.1 q.1.2 q.2)
      (encProd (encProd encLinePolyQuery encNat) encNat) encNat := by
  let encS := encProd (encProd encLinePolyQuery encNat) encNat
  have hterm := computableInPolyTime_lineTermPoly
  have hget := listGetDWithInput
    (by polytime : ComputableInPolyTime
      (fun q : (LinePolyQuery × ℕ) × ℕ => lineTermPoly q.1.1 q.2) encS encNatList)
    (by polytime : ComputableInPolyTime
      (fun q : (LinePolyQuery × ℕ) × ℕ => q.1.1.coeffIdx) encS encUnary) 0
  unfold paddedLinePolyStep
  polytime

private theorem computableInPolyTime_paddedLinePolyCoeff :
    ComputableInPolyTime
      (fun u : LinePolyQuery × ℕ =>
        rangeModSum (fun aIdx => (lineTermPoly u.1 aIdx).getD u.1.coeffIdx 0)
          (max u.1.modulus 1) (min u.2 (2 ^ u.1.width)))
      (encProd encLinePolyQuery encUnary) encNat := by
  let encQ := encProd encLinePolyQuery encUnary
  have hlist := range_binary'
    (by polytime : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => min u.2 (2 ^ u.1.width))
      encQ encUnary)
  have hmodQ : ComputableInPolyTime (fun u : LinePolyQuery × ℕ => max u.1.modulus 1)
      encQ encNat := by polytime
  have hres := foldlWith_nat_le (encA := encNat) (encL := encList encNat)
    (par := Prod.fst) (step := paddedLinePolyStep)
    (fst encLinePolyQuery encUnary) hlist (const 0) hmodQ computableInPolyTime_paddedLinePolyStep
    (fun _ => Nat.zero_le _)
    (fun u _ _ _ _ => (Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le)
  unfold rangeModSum
  exact hres

private theorem computableInPolyTime_paddedLinePolyCoeffs :
    ComputableInPolyTime
      (fun u : LinePolyPaddedArgs =>
        paddedLinePolyCoeffs u.modulus u.width u.table u.leftPt u.rightPt u.pad)
      encLinePolyPaddedArgs encNatList := by
  let T := LinePolyPaddedArgs × ℕ
  let encT := encProd encLinePolyPaddedArgs encUnary
  have hpT : ComputableInPolyTime (fun p : T => p.1.modulus) encT encNat := by polytime
  have hkT : ComputableInPolyTime (fun p : T => p.1.width) encT encUnary := by polytime
  have htblT : ComputableInPolyTime (fun p : T => p.1.table) encT encNatList := by polytime
  have hyT : ComputableInPolyTime (fun p : T => p.1.leftPt) encT encNatList := by polytime
  have hwT : ComputableInPolyTime (fun p : T => p.1.rightPt) encT encNatList := by polytime
  have hpadT : ComputableInPolyTime (fun p : T => p.1.pad) encT encUnary := by polytime
  have htab := computableInPolyTime_paddedLinePolyCoeff.comp
    ((encLinePolyQuery_mk_polyTime hpT hkT htblT hyT hwT
      (snd encLinePolyPaddedArgs encUnary)).prod hpadT)
  unfold paddedLinePolyCoeffs
  exact listTabulate (by polytime) htab

private def paddedCoreStep {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (par : Instance I × ℕ)
    (s : CoreState) (msg : List Bool) : CoreState :=
  let inst := par.1
  let pad := par.2
  if !s.started then
    ⟨true, acc.depthP (inst.index, pad), (Decoder.list Decoder.nat).decode msg, [], false⟩
  else if s.remaining = 0 then
    s
  else if !s.awaitingChallenge then
    { s with awaitingChallenge := true }
  else
    let r := Decoder.nat.decode msg
    let i := s.remaining - 1
    let kIn := acc.widthP ((inst.index, pad), i)
    if s.challenges.length < 2 * kIn then
      { s with challenges := s.challenges ++ [r], awaitingChallenge := false }
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      ⟨true, i, lineMod inst.modulus kIn y w r, [], false⟩

private def paddedCoreStateOfHistory {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (inst : Instance I) (h : Interaction.History)
    (pad : ℕ) : CoreState :=
  h.foldl (fun s pair => paddedCoreStep acc (inst, pad) s pair.1) coreInit

private theorem paddedCoreStateOfHistory_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) (inst : Instance I) (h : Interaction.History)
    (pad : ℕ) (hpad : W inst.index + (C inst.index).sizeBound ≤ pad) :
    paddedCoreStateOfHistory acc inst h pad = coreStateOfHistory C inst h := by
  have hstep (s : CoreState) (msg : List Bool) (hs : s.remaining ≤ (C inst.index).depth) :
      paddedCoreStep acc (inst, pad) s msg = coreStep C inst s msg ∧
      (coreStep C inst s msg).remaining ≤ (C inst.index).depth := by
    unfold paddedCoreStep coreStep
    cases hst : s.started
    · simp [acc.depthP_eq inst.index pad hpad]
    · by_cases hr0 : s.remaining = 0
      · simp [hr0]
      · cases haw : s.awaitingChallenge
        · simp [hr0, hs]
        · have hi : s.remaining - 1 ≤ (C inst.index).depth := by omega
          simp only [Bool.not_true, Bool.false_eq_true, hr0, ↓reduceIte,
            acc.widthP_eq inst.index pad _ hpad hi]
          split_ifs <;> exact ⟨trivial, by dsimp only; omega⟩
  have hfold : ∀ (l : Interaction.History) (s : CoreState),
      s.remaining ≤ (C inst.index).depth →
      l.foldl (fun st p => paddedCoreStep acc (inst, pad) st p.1) s =
        l.foldl (fun st p => coreStep C inst st p.1) s := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p l ih =>
      intro s hs
      obtain ⟨heq, hle⟩ := hstep s p.1 hs
      simp only [List.foldl_cons, heq]
      exact ih _ hle
  exact hfold h coreInit (Nat.zero_le _)

private theorem computableInPolyTime_paddedCoreStep {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        paddedCoreStep acc q.1.1 q.1.2 q.2.1)
      (encProd (encProd (encProd (encInstance I encI) encUnary) encCoreState)
        (encProd encBits encBits)) encCoreState := by
  let encS := encProd (encProd (encProd (encInstance I encI) encUnary) encCoreState)
    (encProd encBits encBits)
  have hdP := acc.depthP_polyTime
  have hwP := acc.widthP_polyTime
  have hdecL := (Decoder.list Decoder.nat).computableInPolyTime
  have hdecN := Decoder.nat.computableInPolyTime
  have hchS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) => q.1.2.challenges)
      encS encNatList := by polytime
  have hkInS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)) encS encUnary := by polytime
  have hmodS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) => q.1.1.1.modulus)
      encS encNat := by polytime
  have hrS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        Decoder.nat.decode q.2.1) encS encNat := by polytime
  have htake := listTakeWithInput hchS hkInS
  have hdrop := listTakeWithInput (listDropWithInput hchS hkInS) hkInS
  have hline := lineMod_pt hmodS hkInS htake hdrop hrS
  have hdS : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        acc.depthP (q.1.1.1.index, q.1.1.2)) encS encNat :=
    unary_to_binary.comp (by polytime)
  have hbr1 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨true, acc.depthP (q.1.1.1.index, q.1.1.2), (Decoder.list Decoder.nat).decode q.2.1, [],
          false⟩ : CoreState)) encS encCoreState :=
    encCoreState_mk_polyTime (const true) hdS (by polytime) (const []) (const false)
  have hbr2 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        { q.1.2 with awaitingChallenge := true }) encS encCoreState :=
    encCoreState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (const true)
  have hbr3 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨q.1.2.started, q.1.2.remaining, q.1.2.point,
          q.1.2.challenges ++ [Decoder.nat.decode q.2.1], false⟩ : CoreState))
      encS encCoreState :=
    encCoreState_mk_polyTime (by polytime) (by polytime) (by polytime) (by polytime) (const false)
  have hbr4 : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × CoreState) × (List Bool × List Bool) =>
        (⟨true, q.1.2.remaining - 1,
          lineMod q.1.1.1.modulus (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1))
            (q.1.2.challenges.take (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)))
            ((q.1.2.challenges.drop
              (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1))).take
              (acc.widthP ((q.1.1.1.index, q.1.1.2), q.1.2.remaining - 1)))
            (Decoder.nat.decode q.2.1), [], false⟩ : CoreState)) encS encCoreState :=
    encCoreState_mk_polyTime (const true) (by polytime) hline (const []) (const false)
  unfold paddedCoreStep
  polytime

private theorem length_encNatList_lineMod_le (p k pad : ℕ) (y w : List ℕ) (t : ℕ) (hk : k ≤ pad) :
    (encNatList (lineMod p k y w t)).length ≤ pad * (2 * ((encNat p).length + 1) + 1) := by
  refine length_encList_le_mul encNat (by rw [length_lineMod]; exact hk) fun v hv => ?_
  by_cases hp0 : p = 0
  · simp only [lineMod, hp0, ↓reduceIte, List.mem_replicate] at hv
    rw [hv.2]; simp [encNat_apply]
  · exact length_encNat_lt_max_one
      ((mem_lineMod_lt (Nat.pos_of_ne_zero hp0) _ _ _ v hv).trans_le (le_max_left _ _))

private theorem computableInPolyTime_paddedCoreStateOfHistory {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (Instance I × Interaction.History) × ℕ =>
        paddedCoreStateOfHistory acc u.1.1 u.1.2 u.2)
      (encProd (encProd (encInstance I encI) (encList (encProd encBits encBits))) encUnary)
      encCoreState := by
  let U := (Instance I × Interaction.History) × ℕ
  let encHist := encList (encProd encBits encBits)
  let encIn := encProd (encProd (encInstance I encI) encHist) encUnary
  obtain ⟨pL, hpL, hmL, hbL⟩ :=
    exists_poly_mono (Decoder.list Decoder.nat).computableInPolyTime.polyBounded_length
  obtain ⟨pN, hpN, hmN, hbN⟩ :=
    exists_poly_mono Decoder.nat.computableInPolyTime.polyBounded_length
  let ptCap (u : U) : ℕ :=
    max (pL (encHist u.1.2).length) (u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1))
  let inv (u : U) (pre : Interaction.History) (s : CoreState) : Prop :=
    s.remaining ≤ u.2 ∧ (encNatList s.point).length ≤ ptCap u ∧ s.challenges.length ≤ pre.length ∧
      ∀ v ∈ s.challenges, (encNat v).length ≤ pN (encHist u.1.2).length
  have hstep_inv (u : U) (pre : Interaction.History) (s : CoreState) (a : List Bool × List Bool)
      (hpre : pre ++ [a] <+: u.1.2) (hinv : inv u pre s) :
      inv u (pre ++ [a]) (paddedCoreStep acc (u.1.1, u.2) s a.1) := by
    obtain ⟨hrem, hpt, hclen, hcmem⟩ := hinv
    have hmlen : a.1.length ≤ (encHist u.1.2).length := by
      have h1 := length_le_encList_of_mem (encProd encBits encBits)
        (hpre.subset (List.mem_append_right _ (List.mem_singleton_self a)))
      enc_len [encHist] at h1 ⊢
    dsimp only [paddedCoreStep]
    split_ifs with h1 h2 h3 h4
    · exact ⟨acc.depthP_le _ _, ((hbL a.1).trans (hmL hmlen)).trans (le_max_left _ _),
        Nat.zero_le _, by simp⟩
    · exact ⟨hrem, hpt, hclen.trans (by simp), hcmem⟩
    · exact ⟨hrem, hpt, hclen.trans (by simp), hcmem⟩
    · exact ⟨hrem, hpt, by simp; omega, fun v hv => (List.mem_append.mp hv).elim (hcmem v)
        (fun heq => (List.mem_singleton.mp heq) ▸ (hbN a.1).trans (hmN hmlen))⟩
    · exact ⟨by dsimp only; omega,
        (length_encNatList_lineMod_le _ _ _ _ _ _ (acc.widthP_le _ _ _)).trans (le_max_right _ _),
        Nat.zero_le _, by simp⟩
  unfold paddedCoreStateOfHistory
  refine (foldlWith_spec (encP := encProd (encInstance I encI) encUnary)
    (par := fun u => (u.1.1, u.2)) (list := fun u => u.1.2)
    (step := fun par s a => paddedCoreStep acc par s a.1)
    (by polytime) (by polytime) (by polytime) (computableInPolyTime_paddedCoreStep acc) inv
    (fun _ => ⟨Nat.zero_le _, by simp [coreInit], le_rfl, by simp [coreInit]⟩) hstep_inv
    (size := fun u => 2 * (u.2 + 1) + 2 * (pL (encHist u.1.2).length +
      u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1)) +
      2 * ((encHist u.1.2).length * (2 * pN (encHist u.1.2).length + 1)) + 16)
    (by
      have h1 (u : _) : u.2 ≤ (encIn u).length := by enc_len [encIn]
      have h2 (u : _) : (encHist u.1.2).length ≤ (encIn u).length := by enc_len [encIn, encHist]
      have h3 (u : _) : (encNat u.1.1.modulus).length ≤ (encIn u).length := by
        enc_len [encIn, encInstance_apply, encInstanceFields]
      growth_poly [h1, h2, h3])
    fun u pre s hpre ⟨hrem, hpt, hclen, hcmem⟩ => ?_).1
  have hremLen : (encNat s.remaining).length ≤ u.2 + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (hrem.trans_lt Nat.lt_two_pow_self)).trans (Nat.le_succ _)
  have hchLen : (encNatList s.challenges).length ≤
      (encHist u.1.2).length * (2 * pN (encHist u.1.2).length + 1) :=
    length_encList_le_mul encNat (hclen.trans (hpre.length_le.trans
      (SizedListEncoding.length_le (encA := encProd encBits encBits) (encL := encHist) u.1.2)))
      hcmem
  have hpt' : (encNatList s.point).length ≤
      pL (encHist u.1.2).length + u.2 * (2 * ((encNat u.1.1.modulus).length + 1) + 1) :=
    hpt.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  enc_len [encCoreState_apply, encCoreStateFields]

private def paddedCoreHistoryReply {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (x : Instance I × (Interaction.History × List Bool)) (pad : ℕ) : List Bool :=
  let inst := x.1
  let s := paddedCoreStateOfHistory acc inst x.2.1 pad
  if !s.started || s.remaining = 0 || s.awaitingChallenge then
    []
  else
    let i := s.remaining - 1
    let kIn := acc.widthP ((inst.index, pad), i)
    let kOut := acc.widthP ((inst.index, pad), i + 1)
    let tbl := paddedEvalLayerTable acc inst.index inst.modulus inst.input i pad
    if s.challenges.length < 2 * kIn then
      let c0 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 0⟩ pad
      let c1 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 1⟩ pad
      let c2 := paddedSumcheckRoundCoeff acc ⟨inst.index, i, kIn, kOut, inst.modulus, tbl, s.point,
        s.challenges, 2⟩ pad
      encodeResidues inst.modulus [c0, c1, c2]
    else
      let y := s.challenges.take kIn
      let w := (s.challenges.drop kIn).take kIn
      encodeResidues inst.modulus (paddedLinePolyCoeffs inst.modulus kIn tbl y w pad)

private theorem paddedCoreHistoryReply_eq {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (x : Instance I × (Interaction.History × List Bool)) (pad : ℕ)
    (hpad : W x.1.index + (C x.1.index).sizeBound ≤ pad) :
    paddedCoreHistoryReply acc x pad = coreHistoryReply C wiring x.1 x.2.1 x.2.2 := by
  have hst := paddedCoreStateOfHistory_eq acc x.1 x.2.1 pad hpad
  have hrem := coreStateOfHistory_remaining_le C x.1 x.2.1
  dsimp only [paddedCoreHistoryReply, coreHistoryReply, coreReply]
  rw [hst]
  set s := coreStateOfHistory C x.1 x.2.1
  by_cases hskip : !s.started || s.remaining = 0 || s.awaitingChallenge
  · simp [hskip]
  · have hr0 : s.remaining ≠ 0 := by intro h; simp [h] at hskip
    have hi : s.remaining - 1 < (C x.1.index).depth := by omega
    simp only [hskip, Bool.false_eq_true, ↓reduceIte,
      acc.widthP_eq x.1.index pad _ hpad hi.le,
      acc.widthP_eq x.1.index pad (s.remaining - 1 + 1) hpad hi,
      paddedEvalLayerTable_eq acc x.1.index x.1.modulus x.1.input (s.remaining - 1) pad hpad hi.le]
    split_ifs with hsc
    · simp only [sumcheckRoundCoeffs, List.map_cons, List.map_nil,
        paddedSumcheckRoundCoeff_eq acc x.1.index (s.remaining - 1) x.1.modulus _ s.point
          s.challenges _ pad hpad hi]
    · rw [paddedLinePolyCoeffs_eq x.1.modulus _ _ _ _ pad
        (((C x.1.index).two_pow_width_le_sizeBound hi.le).trans (by omega))]

private theorem computableInPolyTime_paddedCoreHistoryReply {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W) :
    ComputableInPolyTime
      (fun u : (Instance I × (Interaction.History × List Bool)) × ℕ =>
        paddedCoreHistoryReply acc u.1 u.2)
      (encProd (Interaction.encReplyInput (encInstance I encI)) encUnary) encBits := by
  let encIn := encProd (Interaction.encReplyInput (encInstance I encI)) encUnary
  let s (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : CoreState :=
    paddedCoreStateOfHistory acc u.1.1 u.1.2.1 u.2
  let kIn (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : ℕ :=
    acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1)
  let tbl (u : (Instance I × (Interaction.History × List Bool)) × ℕ) : List ℕ :=
    paddedEvalLayerTable acc u.1.1.index u.1.1.modulus u.1.1.input ((s u).remaining - 1) u.2
  have hwP := acc.widthP_polyTime
  have hst := computableInPolyTime_paddedCoreStateOfHistory acc
  have htbl := computableInPolyTime_paddedEvalLayerTable acc
  have hsc := computableInPolyTime_paddedSumcheckRoundCoeff acc
  have hln := computableInPolyTime_paddedLinePolyCoeffs
  have hres := computableInPolyTime_encodeResidues
  have hstate : ComputableInPolyTime s encIn encCoreState := by polytime
  have hkIn : ComputableInPolyTime kIn encIn encUnary := by polytime
  have hkOut : ComputableInPolyTime
      (fun u => acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1 + 1)) encIn encUnary := by
    polytime
  have htblU : ComputableInPolyTime tbl encIn encNatList := by polytime
  have hqSc : ∀ d : ℕ, ComputableInPolyTime
      (fun u => paddedSumcheckRoundCoeff acc ⟨u.1.1.index, (s u).remaining - 1, kIn u,
        acc.widthP ((u.1.1.index, u.2), (s u).remaining - 1 + 1), u.1.1.modulus, tbl u,
        (s u).point, (s u).challenges, d⟩ u.2) encIn encNat := fun d =>
    hsc.comp ((encSumcheckRoundQuery_mk_polyTime I encI (by polytime) (by polytime) hkIn hkOut
      (by polytime) htblU (by polytime) (by polytime) (const d)).prod (by polytime))
  have hc0 := hqSc 0
  have hc1 := hqSc 1
  have hc2 := hqSc 2
  have htake : ComputableInPolyTime (fun u => (s u).challenges.take (kIn u)) encIn encNatList :=
    listTakeWithInput (by polytime) hkIn
  have hdrop : ComputableInPolyTime
      (fun u => ((s u).challenges.drop (kIn u)).take (kIn u)) encIn encNatList :=
    listTakeWithInput (listDropWithInput (by polytime) hkIn) hkIn
  have hlnCoeffs : ComputableInPolyTime
      (fun u => paddedLinePolyCoeffs u.1.1.modulus (kIn u) (tbl u) ((s u).challenges.take (kIn u))
        (((s u).challenges.drop (kIn u)).take (kIn u)) u.2) encIn encNatList := by
    simpa only [Function.comp_def] using
      hln.comp (encLinePolyPaddedArgs_mk_polyTime (by polytime) hkIn htblU htake hdrop
        (by polytime))
  unfold paddedCoreHistoryReply
  polytime

private theorem exists_computableInO_of_paddedAccess {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    (acc : PaddedCoreAccess encI C wiring W)
    (pad : I → ℕ) (hpad_ge : ∀ ι, W ι + (C ι).sizeBound ≤ pad ι)
    (hpad_le : ∀ ι, pad ι ≤ W ι + (C ι).sizeBound)
    (hpad_comp : ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInO pad encI encUnary
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))
        (fun ι => P₀ (W ι + (C ι).sizeBound + (encI ι).length))) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun x : Instance I × (Interaction.History × List Bool) =>
          coreHistoryReply C wiring x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P (W x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  let encIn := Interaction.encReplyInput (encInstance I encI)
  obtain ⟨P₀, hP₀, hmP₀, hpadO⟩ := hpad_comp
  obtain ⟨Tidx, Sidx, hTidx, hSidx, hidxO⟩ :=
    (by polytime : ComputableInPolyTime
      (fun x : Instance I × (Interaction.History × List Bool) => x.1.index)
      encIn encI).exists_computableInO
  have hidO : ComputableInO id encIn encIn (fun x => (encIn x).length)
      (fun x => (encIn x).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ :=
    (computableInPolyTime_paddedCoreHistoryReply acc).exists_computableInO
  have hcomp := hfO.comp (hidO.prod (hpadO.comp hidxO))
  let sz (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    W x.1.index + (C x.1.index).sizeBound + (encIn x).length
  have hW : PolyBounded sz (fun x => W x.1.index) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun x => (C x.1.index).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun x => (encIn x).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hidxL : PolyBounded sz (fun x => (encI x.1.index).length) :=
    hL.mono fun x => by
      enc_len [encIn, Interaction.encReplyInput, encInstance_apply, encInstanceFields]
  have hmidL : PolyBounded sz (fun x => (encProd encIn encUnary (x, pad x.1.index)).length) := by
    have hpadB : PolyBounded sz (fun x => pad x.1.index) :=
      (hW.add hS).mono fun x => hpad_le x.1.index
    exact (by growth_poly [hL, hpadB] :
      PolyBounded sz (fun x => 2 * (encIn x).length + pad x.1.index + 2)).mono
      fun x => by enc_len [encUnary_apply]
  have hP0B : PolyBounded sz (fun x =>
      P₀ (W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length)) :=
    (PolyBounded.of_polynomiallyBounded
      (fun x : Instance I × (Interaction.History × List Bool) =>
        W x.1.index + (C x.1.index).sizeBound + (encI x.1.index).length) hP₀).comp
      (by growth_poly [hW, hS, hidxL])
  have hTB : PolyBounded sz (fun x =>
      ((encIn x).length + (Tidx x + P₀ (W x.1.index + (C x.1.index).sizeBound +
        (encI x.1.index).length))) + Tf (x, pad x.1.index)) := by
    have hT1 := hTidx.comp hL
    have hT2 := hTf.comp hmidL
    growth_poly [hL, hT1, hP0B, hT2]
  have hSB : PolyBounded sz (fun x =>
      ((encIn x).length + (Sidx x + P₀ (W x.1.index + (C x.1.index).sizeBound +
        (encI x.1.index).length))) + Sf (x, pad x.1.index)) := by
    have hS1 := hSidx.comp hL
    have hS2 := hSf.comp hmidL
    growth_poly [hL, hS1, hP0B, hS2]
  obtain ⟨P, hP, hmP, hPle⟩ := exists_poly_mono (hTB.add hSB)
  refine ⟨P, hP, hmP, ?_⟩
  have hEq : (fun x : Instance I × (Interaction.History × List Bool) =>
      paddedCoreHistoryReply acc x (pad x.1.index)) =
      fun x => coreHistoryReply C wiring x.1 x.2.1 x.2.2 :=
    funext fun x => paddedCoreHistoryReply_eq acc x (pad x.1.index) (hpad_ge x.1.index)
  rw [← hEq]
  exact hcomp.mono_le (fun x => (Nat.le_add_right _ _).trans (hPle x))
    (fun x => (Nat.le_add_left _ _).trans (hPle x))

/-- Lift a per-message `poly(W + sizeBound + |encReplyInput|)` runtime bound to a total
`poly(W + sizeBound + |encInstance|)` prover-time bound across all rounds of every execution
against `verifierWithLineCheck`. -/
private theorem exists_totalTime_of_perMessage {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {wiring : WiringQuery I → Bool} {W : I → ℕ}
    {time : Instance I × (Interaction.History × List Bool) → ℕ} {P : ℕ → ℕ}
    (hP : Cslib.PolynomiallyBounded P) (hmP : Monotone P)
    (htime : ∀ x, time x ≤ P (W x.1.index + (C x.1.index).sizeBound +
      (Interaction.encReplyInput (encInstance I encI) x).length)) :
    ∃ P_tot : ℕ → ℕ, Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ∀ (check : LineEquation I → Bool) (inst : Instance I)
        {out : Bool × Interaction.History},
        out ∈ ((coreHistoryProver C wiring inst).run
          (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
        (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot (W inst.index + (C inst.index).sizeBound + (encInstance I encI inst).length) := by
  let Q₀ (M : ℕ) : ℕ :=
    2 * M + 2 * ((1 + M * (4 * M + 2)) *
      (2 * (2 * (M * (2 * M + 1)) + (M + 3) * (M + 1) + 2) + 1)) + M * (2 * M + 1) + 4
  let P_tot (M : ℕ) : ℕ := (1 + M * (4 * M + 2)) * P (M + Q₀ M)
  have hQ₀_mono : Monotone Q₀ := fun _ _ _ => by dsimp only [Q₀]; gcongr
  refine ⟨P_tot, by dsimp only [P_tot, Q₀]; fun_prop,
    fun _ _ hab => Nat.mul_le_mul (by gcongr) (hmP (Nat.add_le_add hab (hQ₀_mono hab))),
    fun check inst out hout => ?_⟩
  obtain ⟨hlen, hentry⟩ :=
    support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout
  set S := (C inst.index).sizeBound
  set L := (encInstance I encI inst).length
  set M := W inst.index + S + L
  have hd : (C inst.index).depth ≤ M := (C inst.index).depth_le_sizeBound.trans (by omega)
  have hpL : (encNat inst.modulus).length ≤ L := by
    enc_len [L, encInstance_apply, encInstanceFields]
  have hewL : elemWidth inst.modulus ≤ L + 1 := by
    have hlog : Nat.log 2 inst.modulus ≤ (encNat inst.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len, Nat.log2_eq_log_two] using
        Nat.log2_le_size inst.modulus
    dsimp only [elemWidth]; omega
  have hround (k : Fin out.2.length) :
      time (inst, out.2.take k.val, (out.2[k.val]).1) ≤ P (M + Q₀ M) := by
    have hpre_len : (out.2.take k.val).length ≤ 1 + M * (4 * M + 2) :=
      (by simp [List.length_take] : (out.2.take k.val).length ≤ out.2.length).trans
        (hlen.trans (by gcongr; omega))
    have hpre_el : ∀ e ∈ out.2.take k.val,
        (encProd encBits encBits e).length ≤
          2 * (M * (2 * M + 1)) + (M + 3) * (M + 1) + 2 := fun e he => by
      obtain ⟨h1, h2⟩ := hentry e (List.mem_of_mem_take he)
      have h1' : e.1.length ≤ M * (2 * M + 1) := h1.trans (by gcongr <;> omega)
      have h2' : e.2.length ≤ (M + 3) * (M + 1) := h2.trans (by gcongr <;> omega)
      enc_len
    have hhist_len := length_encList_le_mul (encProd encBits encBits) hpre_len hpre_el
    have hmsg_len : (out.2[k.val]).1.length ≤ M * (2 * M + 1) :=
      (hentry _ (List.getElem_mem k.isLt)).1.trans (by gcongr <;> omega)
    have hin_len : (Interaction.encReplyInput (encInstance I encI)
        (inst, out.2.take k.val, (out.2[k.val]).1)).length ≤ Q₀ M := by
      dsimp only [Interaction.encReplyInput, Q₀]
      enc_len
    exact (htime _).trans (hmP (by dsimp only [M, S] at *; omega))
  calc (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1))
      ≤ ∑ _k : Fin out.2.length, P (M + Q₀ M) := Finset.sum_le_sum fun k _ => hround k
    _ = out.2.length * P (M + Q₀ M) := by simp
    _ ≤ P_tot M := Nat.mul_le_mul_right _ (hlen.trans (by gcongr; omega))

private theorem sizeBound_def (C : LayeredCircuit) :
    C.sizeBound =
      max C.depth (((List.range (C.depth + 1)).map fun i => 2 ^ C.width i).foldl max 1) :=
  rfl

private theorem exists_computableInO_paddedSizeBound (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary) :
    ∃ P₀ : ℕ → ℕ, Cslib.PolynomiallyBounded P₀ ∧ Monotone P₀ ∧
      ComputableInO (fun n => n + (C n).sizeBound) encNat encUnary
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length))
        (fun n => P₀ (n + (C n).sizeBound + (encNat n).length)) := by
  obtain ⟨Td, Sd, hTd, hSd, hdO⟩ := hd.exists_computableInO
  have hidN : ComputableInO id encNat encNat (fun n => (encNat n).length)
      (fun n => (encNat n).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_eq fun _ => rfl)
  have hpadBin_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        p.1 + max p.2 (((List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i).foldl max 1))
      (encProd encNat encUnary) encNat := by
    have hrg : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.2 + 1))
        (encProd encNat encUnary) encNatList := range_binary' (by polytime)
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (p.2 + 1)).map fun i => 2 ^ (C p.1).width i)
        (encProd encNat encUnary) encNatList :=
      mapWithInput hrg (binary_two_pow.comp
        (hw.comp (((fst encNat encUnary).comp (fst (encProd encNat encUnary) encNat)).prod
          (snd (encProd encNat encUnary) encNat))))
    exact binary_add' (fst encNat encUnary)
      (binary_max' (unary_to_binary.comp (snd encNat encUnary))
        (computableInPolyTime_foldl_max_nat hmap))
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := hpadBin_pt.exists_computableInO
  have hpadO :=
    ComputableInO.natToUnary.comp (hpO.comp (hidN.prod (ComputableInO.natToUnary.comp hdO)))
  let sz (n : ℕ) : ℕ := n + (C n).sizeBound + (encNat n).length
  have hN : PolyBounded sz (fun n => n) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hS : PolyBounded sz (fun n => (C n).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun n => (encNat n).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hD : PolyBounded sz (fun n => (C n).depth) := hS.mono fun n => (C n).depth_le_sizeBound
  have hmidL : PolyBounded sz (fun n => (encProd encNat encUnary (n, (C n).depth)).length) :=
    (by growth_poly [hL, hD] :
      PolyBounded sz (fun n => 2 * (encNat n).length + (C n).depth + 2)).mono
      fun n => by enc_len [encUnary_apply]
  have hTbd : PolyBounded sz (fun n =>
      (((encNat n).length + (Td n + (C n).depth)) + Tp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    have h1 := hTd.comp hL
    have h2 := hTp.comp hmidL
    growth_poly [hL, h1, hD, h2, hN, hS]
  have hSbd : PolyBounded sz (fun n =>
      (((encNat n).length + (Sd n + (C n).depth)) + Sp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    have h1 := hSd.comp hL
    have h2 := hSp.comp hmidL
    growth_poly [hL, h1, hD, h2, hN, hS]
  obtain ⟨P₀, hP₀, hmP₀, hP₀le⟩ := exists_poly_mono (hTbd.add hSbd)
  have hpadO' : ComputableInO (fun n => n + (C n).sizeBound) encNat encUnary
      (fun n => (((encNat n).length + (Td n + (C n).depth)) + Tp (n, (C n).depth)) +
        (n + (C n).sizeBound))
      (fun n => (((encNat n).length + (Sd n + (C n).depth)) + Sp (n, (C n).depth)) +
        (n + (C n).sizeBound)) := by
    dsimp only [Function.comp_def, id_eq] at hpadO
    simpa only [← sizeBound_def] using hpadO
  exact ⟨P₀, hP₀, hmP₀, hpadO'.mono_le (fun n => (Nat.le_add_right _ _).trans (hP₀le n))
    (fun n => (Nat.le_add_left _ _).trans (hP₀le n))⟩

private theorem computableInPolyTime_paddedWiring_lookup {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ComputableInPolyTime
      (fun p : WiringQuery ℕ × ℕ => wiring { p.1 with index := min p.2 p.1.index })
      (encProd (encWiringQuery ℕ encNat encNat) encUnary) encBool := by
  have hmin : ComputableInPolyTime
      (fun p : WiringQuery ℕ × ℕ => min p.2 p.1.index)
      (encProd (encWiringQuery ℕ encNat encNat) encUnary) encUnary :=
    binary_min_unary' (snd _ encUnary) (by polytime)
  polytime

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for the core GKR honest prover**
under polynomial-time binary-layer / unary-index wiring. Each message of
`coreHistoryProver C wiring inst` is computed deterministically in time and space polynomial in
`inst.index + (C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length))
        (fun x => P (x.1.index + (C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance ℕ encNat) x).length)) := by
  let acc : PaddedCoreAccess encNat C wiring id := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width u.2)
    wiringP := fun p => wiring { p.1 with index := min p.2 p.1.index }
    depthP_polyTime := binary_min_unary' (snd encNat encUnary) (hd.comp (fst encNat encUnary))
    widthP_polyTime := by polytime
    wiringP_polyTime := computableInPolyTime_paddedWiring_lookup hlookup
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun n pad hpad =>
      Nat.min_eq_right ((C n).depth_le_sizeBound.trans (by dsimp only [id] at hpad; omega))
    widthP_eq := fun n pad i hpad hi => by
      dsimp only
      exact Nat.min_eq_right (((C n).width_le_sizeBound hi).trans
        (by dsimp only [id] at hpad; omega))
    wiringP_eq := fun q pad hpad _ => by
      have : min pad q.index = q.index := Nat.min_eq_right (by dsimp only [id] at hpad; omega)
      simp [this]
  }
  have hres := exists_computableInO_of_paddedAccess acc (fun n => n + (C n).sizeBound)
    (fun _ => le_rfl) (fun _ => le_rfl) (exists_computableInO_paddedSizeBound C hd hw)
  exact hres

/-- **Complete `poly(S, log p, |encInstance|)` core GKR honest prover** under polynomial-time
padded wiring: combines perfect completeness (`acceptProb = 1` against `verifierWithLineCheck`
whenever `check` accepts all correct line equations), the native multi-tape `ComputableInO`
per-message runtime bound `≤ P (2 * S + |encReplyInput|)`, the reply-length bound
`≤ (S + 3) * elemWidth p`, and the total prover-time bound `≤ P_tot (2 * S + |encInstance|)`
across all rounds of every execution. The delegated line-equation subprotocol prover remains open
under #892. -/
theorem exists_polyTimeCoreProver_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInPolyTime wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    ∃ (time : Instance ℕ × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInO
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits time time ∧
      (∀ (inst : Instance ℕ) (h : Interaction.History) (msg : List Bool) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        time (inst, h, msg) ≤
            P (2 * S + (Interaction.encReplyInput (encInstance ℕ encNat) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤ (S + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation ℕ → Bool) (inst : Instance ℕ) (S : ℕ),
        inst.index ≤ S → (C inst.index).depth ≤ S →
        (∀ i ≤ (C inst.index).depth, 2 ^ (C inst.index).width i ≤ S) →
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + S * (4 * S + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot (2 * S + (encInstance ℕ encNat inst).length)) ∧
      (∀ (check : LineEquation ℕ → Bool),
        (∀ q : LineEquation ℕ, q.Correct C → check q = true) →
        ∀ (inst : Instance ℕ), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ :=
    exists_computableInO_coreHistoryReply_of_paddedWiring C hd hw hlookup
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (W := id) hP hmP (fun _ => le_rfl)
  refine ⟨_, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp, fun inst h msg S hS1 hS2 hS3 => ?_,
    fun check inst S hS1 hS2 hS3 out hout => ?_,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    exact ⟨hmP (by dsimp only; omega),
      (length_coreHistoryReply_le C wiring inst h msg).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · have hsb : (C inst.index).sizeBound ≤ S := LayeredCircuit.sizeBound_le _ hS2 hS3
    have hlen := (support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst
      hout).1
    refine ⟨hlen.trans (by gcongr), (htot check inst hout).trans (hmP_tot (by dsimp [id]; omega))⟩

/-- **Native `poly(S, log p, |encReplyInput|)` runtime certificate for `IsLogSpaceUniform` circuit
families**: for any index type `I` with encoding `encI`, log-space uniform `C : I → LayeredCircuit`,
and polynomial-time Boolean wiring recognizer `wiring`, `coreHistoryReply C wiring` runs in time
and space polynomial in `(C inst.index).sizeBound + |encReplyInput|`. -/
theorem exists_computableInO_coreHistoryReply_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      ComputableInO
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length))
        (fun x => P ((C x.1.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) x).length)) := by
  have hdU : ComputableInPolyTime (fun ι => (C ι).depth) encI encUnary :=
    hu.depth.computableInPolyTime
  have hwU : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encUnary) encUnary := hu.width.computableInPolyTime
  let acc : PaddedCoreAccess encI C wiring (fun _ => 0) := {
    depthP := fun p => min p.2 (C p.1).depth
    widthP := fun u => min u.1.2 ((C u.1.1).width (min u.1.2 u.2))
    wiringP := fun p => wiring { p.1 with layer := min p.2 p.1.layer }
    depthP_polyTime := by polytime
    widthP_polyTime := by polytime
    wiringP_polyTime := by polytime
    depthP_le := fun _ _ => Nat.min_le_left _ _
    widthP_le := fun _ _ _ => Nat.min_le_left _ _
    depthP_eq := fun ι pad hpad => Nat.min_eq_right ((C ι).depth_le_sizeBound.trans (by omega))
    widthP_eq := fun ι pad i hpad hi => by
      have hmi : min pad i = i :=
        Nat.min_eq_right (hi.trans ((C ι).depth_le_sizeBound.trans (by omega)))
      dsimp only
      rw [hmi]
      exact Nat.min_eq_right (((C ι).width_le_sizeBound hi).trans (by omega))
    wiringP_eq := fun q pad hpad hql => by
      have : min pad q.layer = q.layer :=
        Nat.min_eq_right (hql.le.trans ((C q.index).depth_le_sizeBound.trans (by omega)))
      simp [this]
  }
  have hsb_pt : ComputableInPolyTime (fun ι => (C ι).sizeBound) encI encNat := by
    have hmap : ComputableInPolyTime
        (fun ι => (List.range ((C ι).depth + 1)).map fun i => 2 ^ (C ι).width i)
        encI encNatList := mapWithInput (by polytime) (by polytime)
    have hmax := computableInPolyTime_foldl_max_nat hmap
    unfold LayeredCircuit.sizeBound
    exact binary_max' (unary_to_binary.comp hdU) hmax
  obtain ⟨Ts, Ss, hTs, hSs, hsO⟩ := hsb_pt.exists_computableInO
  have hpadO := ComputableInO.natToUnary.comp hsO
  let sz (ι : I) : ℕ := 0 + (C ι).sizeBound + (encI ι).length
  have hS : PolyBounded sz (fun ι => (C ι).sizeBound) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hL : PolyBounded sz (fun ι => (encI ι).length) :=
    PolyBounded.self.mono fun _ => by dsimp only [sz]; omega
  have hTbd : PolyBounded sz (fun ι => Ts ι + (C ι).sizeBound) := (hTs.comp hL).add hS
  have hSbd : PolyBounded sz (fun ι => Ss ι + (C ι).sizeBound) := (hSs.comp hL).add hS
  obtain ⟨P₀, hP₀, hmP₀, hP₀le⟩ := exists_poly_mono (hTbd.add hSbd)
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_of_paddedAccess acc
    (fun ι => (C ι).sizeBound) (fun _ => by omega) (fun _ => by omega)
    ⟨P₀, hP₀, hmP₀, hpadO.mono_le (fun ι => (Nat.le_add_right _ _).trans (hP₀le ι))
      (fun ι => (Nat.le_add_left _ _).trans (hP₀le ι))⟩
  exact ⟨P, hP, hmP, by simpa only [zero_add] using hcomp⟩

/-- **Complete `poly(sizeBound, log p, |encInstance|)` core GKR honest prover** for any
`IsLogSpaceUniform` circuit family: combines perfect completeness, per-message `ComputableInO`
runtime, reply-length bound, and total prover-time bound across all rounds of every execution. -/
theorem exists_polyTimeCoreProver_of_isLogSpaceUniform {I : Type}
    {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) {wiring : WiringQuery I → Bool}
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI encUnary) encBool)
    (hcorrect : ∀ ι g i, i < (C ι).depth →
      ∀ (a : Fin ((C ι).width (i + 1)) → Bool) (b c : Fin ((C ι).width i) → Bool),
        wiring ⟨ι, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C ι).isWiring g i a b c) :
    ∃ (time : Instance I × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      Cslib.PolynomiallyBounded P ∧ Monotone P ∧
      Cslib.PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInO
        (fun ⟨inst, h, msg⟩ => coreHistoryReply C wiring inst h msg)
        (Interaction.encReplyInput (encInstance I encI)) encBits time time ∧
      (∀ (inst : Instance I) (h : Interaction.History) (msg : List Bool),
        time (inst, h, msg) ≤ P ((C inst.index).sizeBound +
          (Interaction.encReplyInput (encInstance I encI) (inst, h, msg)).length) ∧
        (coreHistoryReply C wiring inst h msg).length ≤
          ((C inst.index).sizeBound + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation I → Bool) (inst : Instance I),
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver C wiring inst).run
            (verifierWithLineCheck C (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + (C inst.index).depth * (4 * (C inst.index).sizeBound + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot ((C inst.index).sizeBound + (encInstance I encI inst).length)) ∧
      (∀ (check : LineEquation I → Bool),
        (∀ q : LineEquation I, q.Correct C → check q = true) →
        ∀ (inst : Instance I), inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
          inst.CorrectOutputFor C →
          acceptProb (verifierWithLineCheck C (fun q => pure (check q)) inst)
            (coreHistoryProver C wiring inst) = 1) := by
  obtain ⟨P, hP, hmP, hcomp⟩ := exists_computableInO_coreHistoryReply_of_isLogSpaceUniform hu hw
  let time (x : Instance I × (Interaction.History × List Bool)) : ℕ :=
    P ((C x.1.index).sizeBound + (Interaction.encReplyInput (encInstance I encI) x).length)
  obtain ⟨P_tot, hP_tot, hmP_tot, htot⟩ :=
    exists_totalTime_of_perMessage (W := fun _ => 0) (time := time) hP hmP
      (fun x => by dsimp only [time]; rw [zero_add])
  exact ⟨time, P, P_tot, hP, hmP, hP_tot, hmP_tot, hcomp,
    fun inst h msg => ⟨le_rfl, length_coreHistoryReply_le C wiring inst h msg⟩,
    fun check inst out hout =>
      ⟨(support_run_verifierWithLineCheck_coreHistoryProver_bounds C wiring check inst hout).1,
        by simpa only [zero_add] using htot check inst hout⟩,
    fun check hcheck inst hp hmin hcorr =>
      acceptProb_verifierWithLineCheck_coreHistoryProver C wiring check hcheck inst hp hmin hcorr
        (fun g r hr a b c => hcorrect inst.index g r hr a b c)⟩

end Runtime

end Cslib.Interactive.GKR
