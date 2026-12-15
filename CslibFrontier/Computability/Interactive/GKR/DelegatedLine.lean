/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.WiringDelegation
public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Complexity.Classes.IP.Shamir
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# An interactive check for the GKR line equation

After sumcheck, the verifier has a point, a scalar claim, and a univariate polynomial sent by the
prover. At a layer of the circuit the line test uses the polynomial at zero and one. This module
verifies its arithmetic equality by delegating the entire right-hand side. The prover never has to
send the two wiring residues separately. The boolean-cube sum from
`evalWiringByEnumeration` supplies both residues from the circuit's uniform Boolean wiring.

The statement checks the actual `LayeredCircuit.lineAccepts` predicate for the degree-bounded
messages of the GKR word verifier. The per-layer soundness budget follows
[Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015], §4.2. The subprotocol here uses
the perfectly complete TQBF verifier for its polynomial-space computation. The strict time
bound is polynomial in the compact query length of `LineEquation.length_ofSumcheckEnd_le`.
GKR's small-space verifier and efficient honest prover require a separate machine simulation.
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Complexity Cslib.Probability Turing.MultiTapeTM Cslib.BitString MvPolynomial
open scoped ENNReal

/-- The public data available for the wiring-dependent equation after one layer of sumcheck. -/
structure LineEquation (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Layer of the two in-neighbours. -/
  layer : ℕ
  /-- Modulus for all scalar operations. -/
  modulus : ℕ
  /-- Claim point of the output layer. -/
  point : List ℕ
  /-- First half of the final sumcheck challenge vector. -/
  left : List ℕ
  /-- Second half of the final sumcheck challenge vector. -/
  right : List ℕ
  /-- Value claimed at the end of sumcheck. -/
  claim : ℕ
  /-- Value of the line polynomial at zero. -/
  atZero : ℕ
  /-- Value of the line polynomial at one. -/
  atOne : ℕ

/-- Encode the layer, scalars and coordinate entries in binary. -/
enc_structure encLineEquation (I : Type) (encI : I ↪ List Bool) : LineEquation I logspace where
  index : encI,
  layer : encNat,
  modulus : encNat,
  point : encNatList,
  left : encNatList,
  right : encNatList,
  claim : encNat,
  atZero : encNat,
  atOne : encNat

private def LineEquation.wiring {I : Type} (q : LineEquation I) (g : Gate) (layer : ℕ) :
    WiringMLEQuery I :=
  ⟨q.index, g, layer, q.modulus, q.point, q.left, q.right⟩

/-- Holds when the positive-modulus line equation is satisfied at a valid circuit layer. -/
@[expose] def LineEquation.Correct {I : Type} (q : LineEquation I)
    (C : I → LayeredCircuit) : Prop :=
  let L := C q.index
  q.layer < L.depth ∧ 0 < q.modulus ∧ (q.claim : ZMod q.modulus) =
    L.combine q.layer (vecOfList q.modulus (L.width (q.layer + 1)) q.point)
      (vecOfList q.modulus (L.width q.layer) q.left) (vecOfList q.modulus (L.width q.layer) q.right)
      q.atZero q.atOne

/-- Extract the scalar equality in the line step from the actual sumcheck transcript and
the prover's line polynomial. -/
@[expose] def LineEquation.ofSumcheckEnd {I : Type} (C : I → LayeredCircuit) (index : I)
    (i p : ℕ) [Fact p.Prime] (x : SumcheckEnd (C index) (ZMod p) i)
    (linePoly : Polynomial (ZMod p)) : LineEquation I :=
  ⟨index, i, p, List.ofFn fun j => (x.point j).val, List.ofFn fun j => (x.left j).val,
    List.ofFn fun j => (x.right j).val, x.claim.value.val,
    (linePoly.eval 0).val, (linePoly.eval 1).val⟩

/-- Bit budget of the delegated query from one layer. It depends on the bit length of the
layer and on the three point vectors, with one field element per coordinate. -/
theorem LineEquation.length_ofSumcheckEnd_le {I : Type} (encI : I ↪ List Bool)
    (C : I → LayeredCircuit) (index : I) (i p : ℕ) [Fact p.Prime]
    (x : SumcheckEnd (C index) (ZMod p) i) (linePoly : Polynomial (ZMod p)) :
    (encLineEquation I encI (ofSumcheckEnd C index i p x linePoly)).length ≤
      2 * ((encI index).length + i.size) + 7 * p.size + 8 +
        2 * ((C index).width (i + 1) + 2 * (C index).width i) * (2 * p.size + 1) := by
  have hscalar (v : ZMod p) : (encNat v.val).length ≤ p.size := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size v.val_lt.le
  have hpoint {k : ℕ} (v : Fin k → ZMod p) :
      (encNatList (List.ofFn fun j => (v j).val)).length ≤ k * (2 * p.size + 1) := by
    have h := length_encList_le encNat (List.ofFn fun j => (v j).val) (b := p.size) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hscalar _)
    simpa only [List.length_ofFn, Nat.mul_comm] using h
  have hz := hpoint x.point
  have hl := hpoint x.left
  have hr := hpoint x.right
  have hc := hscalar x.claim.value
  have h0 := hscalar (linePoly.eval 0)
  have h1 := hscalar (linePoly.eval 1)
  simp only [ofSumcheckEnd, encLineEquation_apply, encLineEquationFields, length_encProd,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc, encNat_apply, ← Nat.size_eq_bits_len] at *
  omega

/-- The semantic predicate certified by the delegated verifier is exactly the wiring-dependent
test in `lineAccepts` for a line message of the allowed degree. -/
theorem LineEquation.correct_ofSumcheckEnd_iff {I : Type} (C : I → LayeredCircuit) (index : I)
    {i p : ℕ} [Fact p.Prime] (hi : i < (C index).depth)
    (x : SumcheckEnd (C index) (ZMod p) i) (linePoly : Polynomial (ZMod p))
    (hdeg : linePoly.natDegree ≤ (C index).width i) :
    (ofSumcheckEnd C index i p x linePoly).Correct C ↔ (C index).lineAccepts i x linePoly := by
  simp only [Correct, ofSumcheckEnd, LayeredCircuit.lineAccepts, LayeredCircuit.combine,
    vecOfList_ofFn, hdeg, hi, (Fact.out : Nat.Prime p).pos, true_and]
  erw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  with_unfolding_all rfl

/-- A line equation holds exactly when the layer is in range, the modulus is positive, and the
claimed residue matches the enumerated wiring combination modulo `q.modulus`. -/
theorem LineEquation.correct_iff_evalWiringByEnumeration {I : Type} {C : I → LayeredCircuit}
    {wiring : WiringQuery I → Bool} (q : LineEquation I)
    (hc : ∀ g, q.layer < (C q.index).depth →
      ∀ (a : Fin ((C q.index).width (q.layer + 1)) → Bool)
        (b c : Fin ((C q.index).width q.layer) → Bool),
        wiring ⟨q.index, g, q.layer, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (C q.index).isWiring g q.layer a b c) :
    q.Correct C ↔ q.layer < (C q.index).depth ∧ 0 < q.modulus ∧
      q.claim % q.modulus =
        (evalWiringByEnumeration C wiring
            ⟨q.index, .add, q.layer, q.modulus, q.point, q.left, q.right⟩ *
            (q.atZero + q.atOne) +
          evalWiringByEnumeration C wiring
            ⟨q.index, .mul, q.layer, q.modulus, q.point, q.left, q.right⟩ *
            (q.atZero * q.atOne)) % q.modulus := by
  by_cases hi : q.layer < (C q.index).depth
  · by_cases hm : 0 < q.modulus
    · let : NeZero q.modulus := ⟨hm.ne'⟩
      let inst (g : Gate) : NeZero (q.wiring g q.layer).modulus := ⟨hm.ne'⟩
      have hcast (g : Gate) := natCast_evalWiringByEnumeration C wiring (q.wiring g q.layer)
        (hc g hi)
      simp only [LineEquation.wiring] at hcast
      simp only [LineEquation.Correct, hi, hm, true_and]
      rw [← ZMod.natCast_eq_natCast_iff']
      simp only [Nat.cast_add, Nat.cast_mul]
      erw [hcast .add, hcast .mul]
      with_unfolding_all rfl
    · simp [LineEquation.Correct, hm]
  · simp [LineEquation.Correct, hi]

variable {I : Type} {C : I → LayeredCircuit} {encI : I ↪ List Bool}

attribute [local fun_prop] ComputableInPolyTime.binary_mod' in
private theorem lineEquation_mem_PSPACE_of_evaluator {wiring : WiringQuery I → Bool}
    {encLayer : ℕ ↪ List Bool}
    (hs : ComputableInPolySpace (evalWiringByEnumeration C wiring)
      (encWiringMLEQuery I encI encLayer) encNat)
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    (hdepth : ComputableInPolyTime (fun n => (C n).depth) encI encNat)
    (hclamp : ComputableInPolyTime (fun q : LineEquation I => min (C q.index).depth q.layer)
      (encLineEquation I encI) encLayer) :
    {q : LineEquation I | q.Correct C} ∈ PSPACE (encLineEquation I encI) := by
  open ComputableInPolyTime in
  let enc := encLineEquation I encI
  have hmod := encLineEquation_modulus_polyTime I encI id'
  have _ : ComputableInPolyTime (fun q : LineEquation I => (C q.index).depth) enc encNat :=
    hdepth.comp (encLineEquation_index_polyTime I encI id')
  have hW (g : Gate) : ComputableInPolySpace (fun q => evalWiringByEnumeration C wiring
      (q.wiring g (min (C q.index).depth q.layer))) enc encNat :=
    hs.comp (.of_polyTime (by polytime [LineEquation.wiring]))
  have hmul := ComputableInPolySpace.of_polyTime binary_mul
  have hadd := ComputableInPolySpace.of_polyTime binary_add
  have hrem := ComputableInPolySpace.of_polyTime binary_mod
  have hrhs := hrem.comp ((hadd.comp
    ((hmul.comp ((hW .add).prod (.of_polyTime (by polytime : ComputableInPolyTime
        (fun q : LineEquation I => q.atZero + q.atOne) enc encNat)))).prod
      (hmul.comp ((hW .mul).prod (.of_polyTime (by polytime : ComputableInPolyTime
        (fun q : LineEquation I => q.atZero * q.atOne) enc encNat)))))).prod (.of_polyTime hmod))
  have heq := (ComputableInPolySpace.of_polyTime (by polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encProd encNat encNat) encBool)).comp
    ((ComputableInPolySpace.of_polyTime (by polytime : ComputableInPolyTime
      (fun q : LineEquation I => q.claim % q.modulus) enc encNat)).prod hrhs)
  refine ⟨_, (ComputableInPolySpace.of_polyTime bool_and).comp
    ((ComputableInPolySpace.of_polyTime (by polytime : ComputableInPolyTime
      (fun q : LineEquation I => decide (q.layer < (C q.index).depth) && decide (0 < q.modulus))
      enc encBool)).prod heq), ?_⟩
  intro q
  let layer := min (C q.index).depth q.layer
  let rhs := evalWiringByEnumeration C wiring (q.wiring .add layer) * (q.atZero + q.atOne) +
    evalWiringByEnumeration C wiring (q.wiring .mul layer) * (q.atZero * q.atOne)
  change q.Correct C ↔ (decide (q.layer < (C q.index).depth) && decide (0 < q.modulus) &&
    decide (q.claim % q.modulus = rhs % q.modulus)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rw [LineEquation.correct_iff_evalWiringByEnumeration q (fun g hi => hc q.index g q.layer hi)]
  by_cases hi : q.layer < (C q.index).depth
  · simp only [rhs, layer, LineEquation.wiring, min_eq_right hi.le, hi, true_and]
  · simp [hi]

/-- The line predicate of a family with unary depth and log-space wiring is in PSPACE. -/
theorem lineEquation_mem_PSPACE (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    {q : LineEquation I | q.Correct C} ∈ PSPACE (encLineEquation I encI) := by
  obtain ⟨wiring, hw, hc⟩ := hu.wiring
  have _ := hu.depth_polyTime.comp (encLineEquation_index_polyTime I encI ComputableInPolyTime.id')
  exact lineEquation_mem_PSPACE_of_evaluator (computableInPolySpace_evalWiringByEnumeration hu hw)
    hc (ComputableInPolyTime.unary_to_binary.comp hu.depth_polyTime) (by polytime)

/-- For a circuit family indexed by the input length, a Boolean wiring decider on the unary
length and binary layer suffices to decide each delegated line equation in polynomial space
on its binary index and layer. The public depth is computed in binary and layer address widths
in unary on the compact parameters. These are the arithmetic dimensions needed to enumerate
the three gate labels in the Boolean-grid version of [GoldwasserKalaiRothblum2015]. See Claim 4.6
in the [authors' ECCC revision](https://eccc.weizmann.ac.il/report/2017/108/revision/1/download/#page=45).
-/
theorem lineEquation_mem_PSPACE_of_unaryWiring {C : ℕ → LayeredCircuit}
    (hdepth : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hwidth : ComputableInPolyTime (fun p : ℕ × ℕ => (C p.1).width p.2)
      (encProd encNat encNat) encUnary)
    {wiring : WiringQuery ℕ → Bool}
    (hw : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hc : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c) :
    {q : LineEquation ℕ | q.Correct C} ∈ PSPACE (encLineEquation ℕ encNat) := by
  open ComputableInPolyTime in
  let payload := encProd encGate (encProd encNat (encProd encBits (encProd encBits encBits)))
  let pack : ℕ × Gate × ℕ × List Bool × List Bool × List Bool → WiringQuery ℕ
    | (n, g, i, a, b, c) => ⟨n, g, i, a, b, c⟩
  let fields (q : WiringQuery ℕ) := (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate)
  have hpack : ComputableInLogSpace pack (encProd encUnary payload)
      (encWiringQuery ℕ encUnary encNat) := ComputableInLogSpace.of_eq fun ⟨_, _, _, _, _, _⟩ => rfl
  have hfields : ComputableInPolyTime fields (encWiringQuery ℕ encNat encNat)
      (encProd encNat payload) := of_eq (encWiringQuery_apply ℕ encNat encNat)
  have hbinary : ComputableInPolySpace wiring (encWiringQuery ℕ encNat encNat) encBool :=
    (hw.comp hpack).binaryParameter.comp (.of_polyTime hfields)
  exact lineEquation_mem_PSPACE_of_evaluator
    (computableInPolySpace_evalWiringByEnumeration_binaryLayer hwidth hbinary) hc hdepth
    (binary_min' (hdepth.comp (encLineEquation_index_polyTime ℕ encNat id'))
      (encLineEquation_layer_polyTime ℕ encNat id'))

/-- Repetition count `5 + d.size` with base `1 / 3` achieves per-layer soundness error at most
`(100 * max 1 d)⁻¹`. -/
theorem one_third_pow_five_add_size_le (d : ℕ) :
    (1 / 3 : ℝ≥0∞) ^ (5 + d.size) ≤ (100 * max 1 d : ℝ≥0∞)⁻¹ := by
  have hmax : max 1 d ≤ 2 ^ d.size := max_le Nat.one_le_two_pow (Nat.lt_size_self d).le
  have hnum : 100 * max 1 d ≤ 3 ^ (5 + d.size) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) (hmax.trans (Nat.pow_le_pow_left (by decide) _))
  rw [one_div, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
  exact_mod_cast hnum

/-- The amplified line verifier and a deterministic honest responder with a polynomial-time
computable bound on its word lengths. Each reply depends only on the public equation and the
current request. -/
theorem exists_statelessLineVerifier
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hline : {q : LineEquation I | q.Correct C} ∈ PSPACE (encLineEquation I encI)) :
    ∃ (V : LineEquation I → FunctionOracleComp Unit Bool)
        (answer : LineEquation I → List Bool → List Bool)
        (limit : LineEquation I → ℕ),
      IsOraclePPTOn (encLineEquation I encI) encBool V ∧
      ComputableInPolyTime limit (encLineEquation I encI) encUnary ∧
      (∀ q msg, (answer q msg).length ≤ limit q) ∧
      (∀ q, q.Correct C → acceptProb (V q) (Prover.stateless fun r => answer q r.2) = 1) ∧
      ∀ q, ¬ q.Correct C → ∀ P, acceptProb (V q) P ≤
        (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹ := by
  have _ := hd.comp (encLineEquation_index_polyTime I encI ComputableInPolyTime.id')
  obtain ⟨V, answer, lim, hV, hl, hb, hcomplete, hsound⟩ :=
    exists_statelessInteractiveProof_one_pow_of_mem_PSPACE _ hline
      (by polytime : ComputableInPolyTime (fun q : LineEquation I => 5 + ((C q.index).depth).size)
        (encLineEquation I encI) encUnary)
  exact ⟨V, answer, lim, hV, hl, hb, hcomplete, fun q hq P =>
    (hsound q hq P).trans (one_third_pow_five_add_size_le _)⟩

/-- For any uniform circuit family a strict polynomial-time verifier checks a GKR line equation.
The per-layer error is at most `1 / (100 * max 1 depth)`. -/
theorem exists_delegatedLineVerifier (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ V : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encLineEquation I encI) encBool V ∧
      (∀ q, q.Correct C → ∃ P, acceptProb (V q) P = 1) ∧
      ∀ q, ¬ q.Correct C → ∀ P, acceptProb (V q) P ≤
        (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹ := by
  obtain ⟨V, answer, _, hV, _, _, hc, hs⟩ := exists_statelessLineVerifier
    (ComputableInPolyTime.unary_to_binary.comp hu.depth_polyTime) (lineEquation_mem_PSPACE hu)
  exact ⟨V, hV, fun q hq => ⟨Prover.stateless fun r => answer q r.2, hc q hq⟩, hs⟩

end Cslib.Interactive.GKR
