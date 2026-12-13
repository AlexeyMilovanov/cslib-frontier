/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
import CslibFrontier.Computability.Circuit.Boolean.Tseitin
import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Sampling.F4

/-!
# Tests for circuits as data, code checking, prefix substitution, and Tseitin encoding

Concrete codes, decoding boundaries, evaluation, certificates, CircuitValue, CircuitSAT, MCSP,
generic binary-arity code checking, prefix-hardwiring, and Tseitin CNF satisfiability, plus the
restricted-axiom guard for `Circuit.ofCode_code`, and integer arithmetic circuit codes: checking
and decoding with constants of unbounded length, `IntPIT` membership, evaluation modulo a runtime
modulus, and a family without circuits of polynomial bit size.
-/

namespace Cslib.Complexity.Tests.CircuitCode

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Codes and decoding -/

/-- The circuit `x₀ ∧ ¬x₁` on two inputs. -/
def andNot : Circuit signature 2 1 :=
  ⟨(Program.empty.gate ⟨Op.not, ![Wire.input 1]⟩).gate ⟨Op.and, ![Wire.input 0, Wire.gate 0]⟩,
    fun _ => Wire.gate 1⟩

example :
    andNot.code = ([(.not, [1]), (.and, [0, 2])], [3]) ∧
      (Circuit.ofCode 2 1 andNot.code : Option (Circuit signature 2 1)) = some andNot ∧
      (Circuit.ofCode 2 1 ([(.not, [2])], [2]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [1])], [3]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [0, 1])], [2]) : Option (Circuit signature 2 1)) = none ∧
      (Circuit.ofCode 2 1 ([(.not, [1])], []) : Option (Circuit signature 2 1)) = none ∧
      Program.IsCodeFrom signature 2 0 andNot.code.1 ∧
      ¬Program.IsCodeFrom signature 2 0 [(Op.and, [0, 3])] ∧
      (encCircuit 1 ⟨2, andNot⟩).take 5 = [true, true, true, true, false] :=
  ⟨by decide, Circuit.ofCode_code andNot, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ### Evaluation -/

example :
    evalCode interpretation false [true, false] andNot.code.1 = [true, false, true, true] ∧
      andNot.eval interpretation ![true, false] 0 = true ∧
      andNot.eval interpretation ![true, true] 0 = false ∧
      evalCode interpretation false [true] [(.and, [0]), (.or, [5, 0])] = [true, false, true] ∧
      evalCode interpretation true [false] [(.and, [7, 7])] = [false, true] :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ### Certificates -/

example :
    readCertificate 2 3 (certificate 2 3 andNot.code.1 3 ++ [true, true]) = (andNot.code.1, 3) ∧
      (certificate 2 3 andNot.code.1 3).length = certLength 2 3 ∧
      readCertificate 2 0 [true, true, true] = ([], 2) :=
  ⟨readCertificate_certificate_append (by decide) (by decide) (by decide) _,
    by decide, by decide⟩

/-! ### The circuit value problem -/

example :
    (⟨2, andNot, ![true, false]⟩ : Σ n, Circuit signature n 1 × BitString n) ∈ CircuitValue ∧
      (⟨2, andNot, ![false, false]⟩ : Σ n, Circuit signature n 1 × BitString n) ∉ CircuitValue :=
  ⟨mem_CircuitValue.2 (by decide), fun h => absurd (mem_CircuitValue.1 h) (by decide)⟩

/-! ### Circuit satisfiability -/

example : (⟨2, andNot⟩ : Σ n, Circuit signature n 1) ∈ CircuitSAT := ⟨![true, false], by decide⟩

/-- The unsatisfiable circuit `x₀ ∧ ¬x₀`. -/
def contradiction : Circuit signature 1 1 :=
  ⟨(Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩).gate ⟨Op.and, ![Wire.input 0, Wire.gate 0]⟩,
    fun _ => Wire.gate 1⟩

example : (⟨1, contradiction⟩ : Σ n, Circuit signature n 1) ∉ CircuitSAT := by
  rintro ⟨x, hx⟩
  have : ∀ y : BitString 1, contradiction.eval interpretation y 0 = false := by decide
  exact absurd hx (by rw [this x]; decide)

-- A circuit with no inputs is satisfiable exactly when it outputs true.
example : (⟨0, ⟨Program.empty.gate ⟨Op.const true, ![]⟩, fun _ => Wire.gate 0⟩⟩ :
    Σ n, Circuit signature n 1) ∈ CircuitSAT := ⟨![], rfl⟩

/-! ### The circuit of a formula -/

open Cslib.Logic.PL in
/-- `(x₃ ∨ ¬x₇) ∧ x₇`, with arbitrary variable numbers. -/
def φ : CNF ℕ := [[(3, true), (7, false)], [(7, true)]]

example :
    (SAT.toCircuit φ).1 = 3 ∧
      (SAT.circuitGates φ).length = 18 ∧
      (SAT.toCircuit φ).2.eval interpretation (fun i => [true, true, false].getD i false) 0 =
        true ∧
      (SAT.toCircuit φ).2.eval interpretation (fun i => [false, true, true].getD i false) 0 =
        false ∧
      (SAT.toCircuit []).2.eval interpretation (fun _ => false) 0 = true ∧
      (SAT.toCircuit [[]]).2.eval interpretation (fun _ => false) 0 = false :=
  ⟨rfl, by decide,
    by rw [SAT.eval_toCircuit]; decide,
    by rw [SAT.eval_toCircuit]; decide,
    by rw [SAT.eval_toCircuit]; rfl,
    by rw [SAT.eval_toCircuit]; rfl⟩

/-! ### MCSP -/

-- Verifier evaluations and positive MCSP instances for the zero-gate identity and one-gate
-- negation circuits on one input.
example :
    MCSP.verifier (⟨1, ![false, true], 0⟩, certificate 1 0 [] 0) = true ∧
      MCSP.verifier (⟨1, ![true, false], 0⟩, certificate 1 0 [] 0) = false ∧
      MCSP.verifier (⟨1, ![true, false], 1⟩, certificate 1 1 [(.not, [0])] 1) = true ∧
      MCSP.verifier (⟨1, ![true, false], 1⟩, certificate 1 1 [(.not, [1])] 1) = false ∧
      (⟨1, ![false, true], 0⟩ : MCSP.Instance) ∈ MCSP ∧
      (⟨1, ![true, false], 1⟩ : MCSP.Instance) ∈ MCSP :=
  ⟨by decide, by decide, by decide, by decide,
    MCSP.mem_of_verifier_eq_true (w := certificate 1 0 [] 0) (by decide),
    MCSP.mem_of_verifier_eq_true (w := certificate 1 1 [(.not, [0])] 1) (by decide)⟩

example : (⟨1, ![true, false], 0⟩ : MCSP.Instance) ∉ MCSP := by
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := MCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

example : [false, true] ∈ (GapMCSP (fun _ => 0) (fun _ => 0) fun _ => le_rfl).yes :=
  (GapMCSP.ofFn_mem_yesSet_iff_mem_MCSP (n := 1) (T := ![false, true])).mpr
    (MCSP.mem_of_verifier_eq_true (x := ⟨1, ![false, true], 0⟩) (w := certificate 1 0 [] 0)
      (by decide))

example : [true, false] ∈ (GapMCSP (fun _ => 0) (fun _ => 0) fun _ => le_rfl).no := by
  refine (GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP (n := 1) (T := ![true, false])).mpr ?_
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := MCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

/-! ### Axioms -/

/--
info: 'Cslib.Circuits.Circuit.ofCode_code' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cslib.Circuits.Circuit.ofCode_code

end Cslib.Complexity.Tests.CircuitCode

namespace CslibFrontierTests.CircuitCodeCheck

open Cslib Cslib.Circuits Turing.MultiTapeTM

private abbrev F := QuadraticAlgebra (ZMod 2) 1 1

-- A varying number of repeated multiplication gates remains valid.
example (k : ℕ) : codeCheck (arithSignature F) 1
    (List.replicate k (.mul, [0, 0])) = true := by
  apply codeCheck_eq_true_iff.mpr
  apply Program.isCodeFrom_of_getElem
  intro j hj
  simp [arithSignature]

example : codeCheck (arithSignature F) 1
    [(.mul, [0, 0]), (.add, [1, 0]), (.const 1, []), (.mul, [2, 3])] = true := by decide
example : codeCheck (arithSignature F) 1 [(.mul, [0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.mul, [0, 0, 0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.add, [1, 0])] = false := by decide
example : codeCheck (arithSignature F) 1 [(.add, [2 ^ 100, 0])] = false := by decide
example : codeCheck (arithSignature F) 0 [(.const 1, [])] = true := by decide

-- Every canonical typed program passes the same generic checker.
example {σ : Signature} {n k : ℕ} (p : Program σ n k) :
    codeCheck σ n p.code = true := by
  apply codeCheck_eq_true_iff.mpr
  rw [← Program.isSome_ofCode_iff, Program.ofCode_code]
  rfl

-- Operators can themselves be binary arities: no finite carrier or unary-arity assumption.
private abbrev variableArity : Signature where
  Op := ℕ
  Arity := id

example : codeCheck variableArity 0 [(2 ^ 100, [])] = false := by decide
example : codeCheck variableArity 1 [(3, [0, 0, 0])] = true := by decide
example : codeCheck variableArity 1 [(2, [0, 0, 0])] = false := by decide
example : codeCheck variableArity 1 [(2, [0])] = false := by decide
example : codeCheck variableArity 1 [(0, []), (2, [0, 1])] = true := by decide

end CslibFrontierTests.CircuitCodeCheck

namespace CslibFrontierTests.CodeSubstitution

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private def exampleCode : List (Op × List ℕ) × List ℕ :=
  ([(.and, [0, 2]), (.or, [3, 1])], [4, 0, 2, 4])

private def exampleCircuit : Circuit signature 3 4 :=
  (Circuit.ofCode 3 4 exampleCode).get (by decide +kernel)

example : exampleCircuit.code = exampleCode := by decide +kernel

example : prefixCode [true, false] 1 exampleCode =
    ([(.const false, []), (.const true, []), (.and, [2, 0]), (.or, [3, 1])],
      [4, 2, 0, 4]) := by decide +kernel

example : (prefixCircuit (n := 1) [true, false] exampleCircuit).size = 4 := by decide +kernel

example : List.ofFn
    ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation ![false]) =
    [false, true, false, false] := by decide +kernel

example : List.ofFn
    ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation ![true]) =
    [true, true, true, true] := by decide +kernel

example (x : Fin 1 → Bool) :
    (prefixCode [true, false] 1 exampleCircuit.code).2.map
        (evalOutput (List.ofFn x) (prefixCode [true, false] 1 exampleCircuit.code).1) =
      List.ofFn
        ((prefixCircuit (n := 1) [true, false] exampleCircuit).eval interpretation x) := by
  rw [evalOutputs_prefixCode, eval_prefixCircuit]

example : prefixCode [false, true] 0 ([], [0, 1, 0]) =
    ([(.const false, []), (.const true, [])], [0, 1, 0]) := by decide +kernel

-- Input counts use binary encodings; the certificate does not enumerate all input wires.
example : ComputableInPolyTime
    (fun p : (List Bool × ℕ) × (List (Op × List ℕ) × List ℕ) => prefixCode p.1.1 p.1.2 p.2)
    (encProd (encProd encBits encNat) encCode) encCode := by fun_prop

end CslibFrontierTests.CodeSubstitution

namespace CslibFrontierTests.CircuitTseitin

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL

/-- `x₀ ∧ ¬x₁`: the negation at wire `2`, the conjunction at wire `3`. -/
private def gates : List (Op × List ℕ) := [(.not, [1]), (.and, [0, 2])]

private theorem isCodeFrom_gates : Program.IsCodeFrom signature 2 0 gates := by decide

example : (tseitinSatCNF [false] 2 gates 3).length = 8 := by
  rw [length_tseitinSatCNF]; rfl

-- With the output fixed to `true`, the formula is satisfiable: the input `[true, false]`.
example : (tseitinSatCNF [] 2 gates 3).Satisfiable :=
  (satisfiable_tseitinSatCNF_iff isCodeFrom_gates (by simp) (by decide)).2
    ⟨[true, false], rfl, List.nil_prefix, by decide⟩

-- Fixing the first input to `false` leaves no satisfying input, so no satisfying assignment.
example : ¬ (tseitinSatCNF [false] 2 gates 3).Satisfiable := by
  rw [satisfiable_tseitinSatCNF_iff isCodeFrom_gates (by simp) (by decide)]
  rintro ⟨y, hy, ⟨r, rfl⟩, hout⟩
  rcases r with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hy
  cases b <;> revert hout <;> decide

-- The assignment that evaluates the gates on `[true, false]` satisfies the Tseitin formula.
example : (tseitinCNF 2 gates).eval (fun w => [true, false, true, true].getD w false) = true := by
  decide

-- An assignment that is not consistent with the negation gate does not.
example :
    (tseitinCNF 2 gates).eval (fun w => [true, false, false, false].getD w false) = false := by
  decide

end CslibFrontierTests.CircuitTseitin

namespace CslibFrontierTests.IntArithCircuitCode

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Turing.MultiTapeTM

/-! ### Integer arithmetic circuit codes -/

-- Integer constants of any bit length pass the gate check; the carrier is not finite.
example : codeCheck (arithSignature ℤ) 1 [(.const (-2 ^ 100), []), (.mul, [0, 1])] = true := by
  decide
example : ComputableInPolyTime
    (fun p : ℕ × List (ArithOp ℤ × List ℕ) => codeCheck (arithSignature ℤ) p.1 p.2)
    (encProd encUnary (encList (Circuit.encGate (ArithOp.encoding encIntBin)))) encBool :=
  Arithmetic.computableInPolyTime_codeCheck (.fst _ _) (.snd _ _)

-- A complete raw code decodes exactly when its outputs are `m` wires of the program.
example :
    (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [2])).isSome = true ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [3])).isSome = false ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), []), (.mul, [0, 1])], [])).isSome = false ∧
      (Circuit.ofCode (σ := arithSignature ℤ) 1 1
        ([(.const (-3), [0]), (.mul, [0, 1])], [2])).isSome = false :=
  ⟨by decide, by decide, by decide, by decide⟩

-- The strict decoder recovers a concrete encoded raw code and rejects the empty malformed word.
example :
    let sampleCode : List (ArithOp ℤ × List ℕ) × List ℕ :=
      ([(.const (-3), []), (.mul, [0, 1])], [2])
    partialDecoderIntCode.decode (encIntArithCode sampleCode) = some sampleCode ∧
      partialDecoderIntCode.decode [] = none := by
  intro sampleCode
  refine ⟨partialDecoderIntCode.decode_enc sampleCode, ?_⟩
  rw [PartialDecoder.decode_eq_none_iff]
  rintro ⟨c, hc⟩
  have hlen := congrArg List.length hc
  rw [encIntArithCode, Circuit.encCode, length_encProd] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The circuit `x₀ + x₀ * (-1)` on one input: three gates computing the zero polynomial. -/
private def cancel : Circuit (arithSignature ℤ) 1 1 :=
  (Circuit.oneGate (σ := arithSignature ℤ) .add ![0, 1]).comp
    (Circuit.pi ![Circuit.wiring _ fun _ => 0,
      (Circuit.oneGate (σ := arithSignature ℤ) .mul ![0, 1]).comp
        (Circuit.pi ![Circuit.wiring _ fun _ => 0, Circuit.oneGate (.const (-1)) Fin.elim0])])

private theorem eval_cancel (x : Fin 1 → ℤ) (j : Fin 1) :
    cancel.eval (arithInterpretation ℤ) x j = 0 := by
  simp [cancel, arithInterpretation, arithInterpretationWith]

-- `IntPIT` holds for a circuit with gates that computes zero, and fails for the identity wiring.
example : (⟨1, cancel⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT :=
  (mem_IntPIT_iff_forall_eval_zero cancel).mpr fun x => eval_cancel x 0
example : (⟨1, Circuit.wiring _ id⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∉ IntPIT := fun h =>
  one_ne_zero ((mem_IntPIT_iff_forall_eval_zero _).mp h fun _ => 1)

-- Negative and long constants are reduced before evaluation: `5 * (-3) + 2 ^ 70 ≡ 1 (mod 7)`.
example : intModularOutputs 7 [5]
    ([(.const (-3), []), (.mul, [0, 1]), (.const (2 ^ 70), []), (.add, [2, 3])], [4]) = [1] := by
  decide
-- Modulus zero uses modulus one, and an output index beyond the trace reads zero.
example : intModularOutputs 0 [5] ([(.const (-3), []), (.mul, [0, 1])], [2]) = [0] := by decide
example : intModularOutputs 7 [5] ([(.const (-3), []), (.mul, [0, 1])], [2, 9]) = [6, 0] := by
  decide

-- On the code of a typed circuit the evaluator returns the residues of its integer outputs.
example (x : Fin 1 → ℤ) :
    intModularOutputs 7 (List.ofFn fun i => ((x i : ℤ) : ZMod 7).val) cancel.code = [0] := by
  rw [intModularOutputs_code]
  simp [eval_cancel]

-- A family in exponentially many variables has no circuits of polynomial bit size.
example : ¬ (⟨fun n => 2 ^ n, fun _ => 0⟩ : PolynomialFamily ℤ).HasPolyBitSizeIntCircuits :=
  fun h => by
    obtain ⟨n, hn⟩ := h.polynomiallyBounded_vars.eventually_lt_two_pow.exists
    exact lt_irrefl _ hn

end CslibFrontierTests.IntArithCircuitCode
