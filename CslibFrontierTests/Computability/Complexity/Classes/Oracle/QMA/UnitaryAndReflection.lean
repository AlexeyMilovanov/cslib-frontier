/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PhaseConcentration
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.Reflection
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Unitary Oracle QMA, Reflection, Trace, and Polynomial-Barrier Witnesses

Consolidated concrete unitary-oracle, reflection, marked-verifier, phase-concentration,
realified-trace, and polynomial-barrier witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.OracleQMAUnitaryOracle

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

example : UnitaryOracleQueryCode.WellFormed 3 ⟨false, some 0, [1, 2]⟩ := by
  refine ⟨by decide, by decide, fun c hc => ?_⟩
  cases hc
  decide

-- Boundary checks: malformed queries (control colliding with target wires; duplicate target wires)
-- are rejected by `WellFormed` and dropped by `toPlacedGate?`.
example : ¬UnitaryOracleQueryCode.WellFormed 3 ⟨false, some 1, [1, 2]⟩ := by
  intro h
  exact (h.2.2 1 rfl).2 (by decide)

example : ¬UnitaryOracleQueryCode.WellFormed 3 ⟨false, none, [1, 1]⟩ := by
  intro h
  exact absurd h.1 (by decide)

example (U : UnitaryOracle) :
    (UnitaryOracleGateCode.query ⟨false, some 1, [1, 2]⟩).toPlacedGate? 3 U = none := by
  simp only [UnitaryOracleGateCode.toPlacedGate?]
  exact dite_eq_right fun h => (h.2.2 1 rfl).2 (by decide)

-- Concrete `languageUnitaryPerm` action: flips the response bit on a member query `[true, true]`
-- (which decodes to `[true]`) and fixes it on a non-member query `[false, true]` (`[false]`).
example :
    (languageUnitaryPerm {[true]} 3 ![true, true, false]) 2 = true ∧
      (languageUnitaryPerm {[true]} 3 ![false, true, false]) 2 = false := by
  have h1 : decodeQueryWord (List.ofFn (Fin.init ![true, true, false])) = some [true] := by
    decide
  have h2 : decodeQueryWord (List.ofFn (Fin.init ![false, true, false])) = some [false] := by
    decide
  constructor
  · change (Function.update ![true, true, false] (Fin.last 2)
      ((![true, true, false] (Fin.last 2)) ^^
        languageOracleBit {[true]} (Fin.init ![true, true, false]))) (Fin.last 2) = true
    rw [Function.update_self, languageOracleBit_eq_of_decodeQueryWord h1]
    simp
  · change (Function.update ![false, true, false] (Fin.last 2)
      ((![false, true, false] (Fin.last 2)) ^^
        languageOracleBit {[true]} (Fin.init ![false, true, false]))) (Fin.last 2) = false
    rw [Function.update_self, languageOracleBit_eq_of_decodeQueryWord h2]
    simp

example :
    UnitaryOracleCircuit.queryCount
      [.gate ⟨false, ⟨false, 0, []⟩⟩, .query ⟨false, none, [0, 1]⟩] = 1 := by
  decide

example :
    UnitaryOracleCircuit.maxQueryArity
      [.gate ⟨false, ⟨false, 0, []⟩⟩, .query ⟨true, some 2, [0, 1]⟩] = 2 := by
  decide

/-- Minimal witness-free unitary-oracle verifier that measures qubit `0` directly. -/
def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

example : (trivialVerifier.description 3).width = 4 := rfl

-- Ordinary-import `decide` checks for `Decidable` well-formedness instances and
-- `decohereWitness` width / query-count preservation `@[simp]` lemmas.
example :
    (⟨false, none, [0, 1]⟩ : UnitaryOracleQueryCode).WellFormed 2 ∧
    (⟨true, some 2, [0, 1]⟩ : UnitaryOracleQueryCode).WellFormed 3 ∧
    ¬(⟨false, some 0, [0, 1]⟩ : UnitaryOracleQueryCode).WellFormed 3 ∧
    (UnitaryOracleGateCode.query ⟨false, none, [0, 1]⟩).WellFormed 2 ∧
    ¬(UnitaryOracleGateCode.query ⟨false, none, [0, 0]⟩).WellFormed 2 ∧
    (UnitaryOracleGateCode.gate ⟨false, ⟨false, 0, []⟩⟩).WellFormed 2 ∧
    ¬(UnitaryOracleGateCode.gate ⟨false, ⟨false, 2, []⟩⟩).WellFormed 2 := by
  decide

example (n ℓ : ℕ) :
    (trivialVerifier.decohereWitness.description ℓ).width = ℓ + 1 ∧
    (trivialVerifier.decohereWitness.description ℓ).instructions.queryCount = 0 ∧
    (trivialVerifier.decohereWitness.description ℓ).instructions.queryCountAt n = 0 := by
  simp
  simp [trivialVerifier, UnitaryOracleCircuit.queryCount, UnitaryOracleCircuit.queryCountAt]

end CslibFrontierTests.OracleQMAUnitaryOracle

namespace CslibFrontierTests.OracleQMAReflection

open Cslib.Quantum

/-- Constant `0` 1-qubit phase state `|+⟩`. -/
noncomputable def constPhase : Qubits 1 := phaseState (fun _ => false)

/-- Parity 1-qubit phase state `|-⟩`. -/
noncomputable def parityPhase : Qubits 1 := phaseState (fun x => x 0)

private theorem inner_constPhase_parityPhase : inner ℂ constPhase parityPhase = 0 := by
  simp only [constPhase, parityPhase, PiLp.inner_apply, RCLike.inner_apply', phaseState_apply,
    Bool.false_eq_true, ↓reduceIte, mul_one]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_one, true_iff]
    cases f 0 <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [↓reduceIte, Bool.false_eq_true, mul_neg, mul_one]
  ring

example : unitaryEquiv (reflectGate constPhase (norm_phaseState _)) parityPhase = parityPhase :=
  unitaryEquiv_reflectGate_of_inner_eq_zero (norm_phaseState _) inner_constPhase_parityPhase

example : IsReflectionOracle (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Or.inr ⟨constPhase, norm_phaseState _, plantReflection_self _ _ _ _⟩
  · exact Or.inl (plantReflection_ne _ _ _ hn)

example : [true] ∈
    unitaryMarkedLanguage (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) :=
  ⟨1, le_rfl, rfl, by
    rw [plantReflection_self (fun _ => 1) 1 constPhase (norm_phaseState _)]
    exact reflectGate_ne_one _ _⟩

example : [true, true] ∉
    unitaryMarkedLanguage (plantReflection (fun _ => 1) 1 constPhase (norm_phaseState _)) := by
  rintro ⟨n, _, hx, hne⟩
  have hn : n = 2 := by simpa using (congrArg List.length hx).symm
  subst hn
  exact hne (plantReflection_ne _ _ _ (by decide))

end CslibFrontierTests.OracleQMAReflection

namespace CslibFrontierTests.OracleQMAMarkedVerifier

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete reflection oracle planting a 1-qubit `|+⟩` reflection at arity `1`. -/
noncomputable def oneQubitReflectionOracle : UnitaryOracle :=
  plantReflection (fun _ => 1) 1 (phaseState fun _ => false) (norm_phaseState _)

private theorem isReflectionOracle_oneQubit : IsReflectionOracle oneQubitReflectionOracle := by
  intro n
  by_cases hn : n = 1
  · subst hn
    exact Or.inr ⟨phaseState fun _ => false, norm_phaseState _, plantReflection_self _ _ _ _⟩
  · exact Or.inl (plantReflection_ne _ _ _ hn)

example : (markedStateVerifier.description 0).instructions.queryCount = 0 :=
  markedStateVerifier_queryCount 0

example : (markedStateVerifier.description 3).instructions.queryCount = 1 :=
  markedStateVerifier_queryCount 3

example :
    ∃ w : Qubits (markedStateVerifier.description [true].length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb oneQubitReflectionOracle [true] w = 1 :=
  markedStateVerifier_acceptProb_yes (n := 1) le_rfl (norm_phaseState _)
    (plantReflection_self _ _ _ _)

example (w : Qubits (markedStateVerifier.description [true, true].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [true, true] w = 0 :=
  markedStateVerifier_acceptProb_no_of_one [true, true]
    (plantReflection_ne _ _ _ (by decide)) w

example (w : Qubits (markedStateVerifier.description [true, false].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [true, false] w = 0 :=
  markedStateVerifier_acceptProb_no_of_not_all_true oneQubitReflectionOracle [true, false]
    (Or.inr rfl) w

example (w : Qubits (markedStateVerifier.description [].length).witnessLength) :
    markedStateVerifier.acceptProb oneQubitReflectionOracle [] w = 0 :=
  markedStateVerifier_acceptProb_no_of_not_all_true oneQubitReflectionOracle [] (Or.inl rfl) w

example :
    unitaryMarkedLanguage oneQubitReflectionOracle ∈
      QMAWithUnitaryOracle oneQubitReflectionOracle encBits :=
  unitaryMarkedLanguage_mem_QMAWithUnitaryOracle isReflectionOracle_oneQubit

-- Ordinary-import client witness (#14272): casts a concrete `ψ : Qubits 2` via
-- `markedStateVerifier_witnessLength 2` to supply to `markedStateVerifier_acceptProb_no_of_one`,
-- alongside boundary `width`/`queryCountAt` (`ℓ = 0`, `ℓ = 2`) and forward-only checks.
example :
    (markedStateVerifier.description 0).width = 1 ∧
    (markedStateVerifier.description 2).width = 9 ∧
    (markedStateVerifier.description 0).instructions.queryCountAt 0 = 0 ∧
    (markedStateVerifier.description 2).instructions.queryCountAt 2 = 1 ∧
    (markedStateVerifier.description 2).instructions.queryCountAt 1 = 0 ∧
    (∀ q, UnitaryOracleGateCode.query q ∈ (markedStateVerifier.description 2).instructions →
      q.inv = false) ∧
    (let ψ : Qubits 2 := phaseState fun _ => false
    let w : Qubits (markedStateVerifier.description 2).witnessLength :=
      WithLp.toLp 2 fun z => ψ.ofLp (z ∘ Fin.cast (markedStateVerifier_witnessLength 2).symm)
    markedStateVerifier.acceptProb oneQubitReflectionOracle [true, true] w = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ hq => markedStateVerifier_query_inv hq, ?_⟩
  · simp only [markedStateVerifier_width]; decide
  · simp only [markedStateVerifier_width]; decide
  · simp only [markedStateVerifier_queryCountAt]; decide
  · simp only [markedStateVerifier_queryCountAt]; decide
  · simp only [markedStateVerifier_queryCountAt]; decide
  · exact markedStateVerifier_acceptProb_no_of_one [true, true]
      (plantReflection_ne _ _ _ (by decide)) _

end CslibFrontierTests.OracleQMAMarkedVerifier

namespace CslibTests.Complexity.QMA.Separation

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete reflection oracle planting a single rank-1 phase-state reflection at arity `1`. -/
noncomputable def plantedOracle : UnitaryOracle :=
  plantReflection (fun _ => 1) 1 (phaseState fun _ => false) (norm_phaseState _)

private theorem isReflectionOracle_plantedOracle : IsReflectionOracle plantedOracle := by
  intro n
  by_cases h : n = 1
  · subst h
    exact Or.inr ⟨phaseState fun _ => false, norm_phaseState _, plantReflection_self ..⟩
  · exact Or.inl (plantReflection_ne (fun _ => 1) _ _ h)

example : [true] ∈ unitaryMarkedLanguage plantedOracle :=
  ⟨1, le_rfl, rfl, by
    rw [plantedOracle, plantReflection_self]
    exact reflectGate_ne_one _ _⟩

example : [false] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, hn, hxeq, _⟩
  cases n with
  | zero => omega
  | succ k =>
    rw [List.replicate_succ] at hxeq
    exact Bool.false_ne_true (List.cons.inj hxeq).1

example : [] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, hn, hxeq, _⟩
  have hlen := congrArg List.length hxeq
  simp only [List.length_nil, List.length_replicate] at hlen
  omega

example : [true, true] ∉ unitaryMarkedLanguage plantedOracle := by
  rintro ⟨n, _, hxeq, hne⟩
  have hlen := congrArg List.length hxeq
  simp only [List.length_cons, List.length_nil, List.length_replicate] at hlen
  subst hlen
  exact hne (plantReflection_ne (fun _ => 1) _ _ (by omega))

example : unitaryMarkedLanguage plantedOracle ∈ QMAWithUnitaryOracle plantedOracle encBits :=
  unitaryMarkedLanguage_mem_QMAWithUnitaryOracle isReflectionOracle_plantedOracle

end CslibTests.Complexity.QMA.Separation

namespace CslibFrontierTests.OracleQMAPhaseConcentration

open Cslib.Quantum

/-- Non-vacuous witness of `exists_phaseState_forall_witness_acceptProb_close` at `n = 9`, `m = 0`,
`T = 1`, `ε = 1 / 3` (`32 * 1^2 * 1 = 32 < (1 / 9) * 512`): a 1-query 9-qubit circuit cannot
distinguish all 9-qubit Boolean phase-state reflections from the identity oracle by `1 / 3`. -/
example :
    let qCircuit : UnitaryOracleCircuit := [.query ⟨false, none, List.range 9⟩]
    ∃ f : (Fin 9 → Bool) → Bool,
      ∀ _ : Fin 0 → Bool,
        |measureProb ((UnitaryOracleCircuit.toCircuit 9
              (plantReflection (fun _ => 1) 9 (phaseState f) (norm_phaseState f)) qCircuit).eval
              (ket (fun _ => false))) (accepting 9) -
          measureProb ((UnitaryOracleCircuit.toCircuit 9 (fun _ => 1) qCircuit).eval
              (ket (fun _ => false))) (accepting 9)| < (1 / 3 : ℝ) := by
  intro qCircuit
  have hwf : ∀ g ∈ qCircuit, g.WellFormed 9 := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨List.nodup_range, fun w hw => List.mem_range.mp hw, fun _ h => by cases h⟩
  have hcnt : qCircuit.queryCountAt 9 = 1 := by decide
  refine exists_phaseState_forall_witness_acceptProb_close (V := fun _ => 1) rfl qCircuit hwf
    (fun _ => ket (fun _ => false)) (fun _ => norm_ket _) (by norm_num) ?_
  rw [hcnt]
  norm_num

end CslibFrontierTests.OracleQMAPhaseConcentration

namespace CslibFrontierTests.OracleQMARealifiedTrace

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

example : realHadamardCount [] = 0 := rfl

example :
    realHadamardCount
      [.gate ⟨true, ⟨false, 0, []⟩⟩, .gate ⟨false, ⟨true, 0, []⟩⟩,
       .gate ⟨false, ⟨false, 0, []⟩⟩, .query ⟨false, none, [0]⟩] = 3 := by
  decide

/-- Minimal witness-free unitary-oracle verifier that measures qubit `0` directly. -/
def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

private noncomputable def idOracle : UnitaryOracle := fun _ => 1

private theorem idOracle_im_eq_zero (k : ℕ) (y x : Fin k → Bool) :
    ((idOracle k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  change ((1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem eval_ket_of_gate_eq_one {k : ℕ} (g : PlacedGate k) (hg : g.gate = 1)
    (z : Fin k → Bool) : g.eval (ket z) = ket z := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, hg, ket_apply]
  change (if ∀ j, (¬∃ i, g.wires i = j) → y j = z j then
    (1 : Matrix _ _ ℂ) (y ∘ g.wires) (z ∘ g.wires) else 0) = _
  rw [Matrix.one_apply]
  by_cases h : y = z
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext j
      by_cases hj : ∃ i, g.wires i = j
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun h2 i
      · exact h1 j hj
    · rfl
    · rfl

private theorem idOracle_eval {k : ℕ} (q : UnitaryOracleQueryCode) (hq : q.WellFormed k)
    (z : Fin k → Bool) :
    ∃ z' : Fin k → Bool, List.ofFn z' = List.ofFn z ∧
      (q.toPlacedGate idOracle hq).eval (ket z) =
        (if false then (-1 : ℂ) else 1) • ket z' := by
  refine ⟨z, rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  refine eval_ket_of_gate_eq_one _ ?_ z
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl <;> cases inv <;>
    simp [UnitaryOracleQueryCode.toPlacedGate, idOracle, Gate.controlledGate_one] <;> rfl

example (x : List Bool) : (realAcceptOp trivialVerifier idOracle x).IsPositive :=
  isPositive_realAcceptOp trivialVerifier idOracle x

example (x : List Bool) (ψ : Qubits 0) :
    RCLike.re (inner ℂ (realEncode ψ) (realAcceptOp trivialVerifier idOracle x (realEncode ψ))) =
      trivialVerifier.acceptProb idOracle x ψ :=
  re_inner_realAcceptOp_realEncode trivialVerifier idOracle idOracle_im_eq_zero x ψ

example (x : List Bool) (d : ℕ) :
    0 ≤ realTraceGap (fun _ s => (s, false)) trivialVerifier x d :=
  realTraceGap_nonneg trivialVerifier idOracle idOracle_im_eq_zero
    (fun _ s => (s, false)) (fun _ _ => rfl) idOracle_eval x d

example :
    realHadamardCount [.query ⟨true, some 1, [0]⟩, .gate ⟨true, ⟨true, 0, [1]⟩⟩] = 2 := by
  decide

example (A : Set (List Bool)) (enc : ℕ ↪ List Bool) :
    QMAWithUnitaryOracle idOracle enc ⊆ A0PPWithOracle A enc := by
  refine QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial A idOracle idOracle_im_eq_zero
    (fun _ s => (s, false)) (fun _ _ => rfl) idOracle_eval
    (fun p => pure (p.2, false)) ?_ ?_ (fun _ _ => rfl) enc
  · have hpt : ComputableInPolyTime (fun p : UnitaryOracleQueryCode × List Bool => (p.2, false))
        (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool) := by fun_prop
    simpa only [OracleComp.interpret_pure] using hpt.isOraclePPTOn
  · intro _ _ res hres
    rw [OracleComp.interpret_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact le_rfl

end CslibFrontierTests.OracleQMARealifiedTrace

namespace CslibFrontierTests.OracleQMAClassicalPolynomialBarrier

open Cslib Cslib.BitString Cslib.Quantum Cslib.Complexity Cslib.QueryComplexity Turing.MultiTapeTM
open scoped NNReal

private def andTable : (Fin 2 → Bool) → Bool := fun q => q 0 && q 1

/-- Concrete action of `bitTablePerm` on the 2-input AND truth table (flips on `(1, 1)`, fixes on
`(1, 0)`). -/
example :
    bitTablePerm 2 andTable ![true, true, false] = ![true, true, true] ∧
    bitTablePerm 2 andTable ![true, false, false] = ![true, false, false] ∧
    bitTablePerm 2 andTable (bitTablePerm 2 andTable ![true, true, false]) = ![true, true, false] :=
  ⟨by decide, by decide, bitTablePerm_involutive 2 andTable _⟩

/-- Concrete off-arity identity and language-oracle agreement for `bitTableUnitaryOracle`. -/
example (A : Set (List Bool)) :
    bitTableUnitaryOracle 1 (fun q => q 0) 0 = 1 ∧
    bitTableUnitaryOracle 1 (fun q => languageOracleBit A q) 2 = languageUnitaryOracle A 2 :=
  ⟨bitTableUnitaryOracle_ne 1 (fun q => q 0) (by decide),
    bitTableUnitaryOracle_eq_languageUnitaryOracle (n := 1) Nat.one_pos A (fun _ => rfl)⟩

/-- Concrete degree-2 bound for a single controlled inverse query against
`bitTableUnitaryOracle`. -/
example :
    (fun f : (Fin 1 → Bool) → Bool =>
      measureProb
        ((UnitaryOracleCircuit.toCircuit 3 (bitTableUnitaryOracle 1 f)
          [.query ⟨true, some 2, [0, 1]⟩]).eval (ket fun _ => false))
        (accepting 3)) ∈
      lowDegree ℝ (Fin 1 → Bool) 2 := by
  simpa [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt] using
    bitTableUnitaryOracle_measureProb_mem_lowDegree 1 3
      [.query ⟨true, some 2, [0, 1]⟩] (ket fun _ => false) (accepting 3)

/-- Minimal witness-free verifier that performs no queries and measures qubit `0`. -/
def trivialVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

example (x : List Bool) (ψ : Qubits 0) :
    (fun f : (Fin 2 → Bool) → Bool =>
      trivialVerifier.acceptProb (bitTableUnitaryOracle 2 f) x ψ) ∈
      lowDegree ℝ (Fin 2 → Bool) 0 := by
  simpa [trivialVerifier, UnitaryOracleCircuit.queryCountAt] using
    bitTableUnitaryOracle_qma_witness_poly_degree_le trivialVerifier 2 x ψ

/-- Concrete zero-query approximate-degree bound using `BitString.equivFin`. -/
example : approxDegree (0 : ℝ≥0) (fun _ : BitString 2 => false) ≤ 0 := by
  have h0 :
      ∀ x : BitString 2,
        |measureProb
            ((UnitaryOracleCircuit.toCircuit 1
              (bitTableUnitaryOracle 1 (x ∘ BitString.equivFin 1)) []).eval
              (ket fun _ => false))
            (accepting 1) -
          bitVal ℝ false| ≤ (0 : ℝ≥0) := by
    intro x
    have hprob : measureProb (ket (fun _ : Fin 1 => false)) (accepting 1) = 0 := by
      rw [measureProb]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy0 : y 0 = true := by simpa [accepting, onesAt] using hy
      have hne : y ≠ fun _ => false := fun h => by rw [h] at hy0; cases hy0
      simp [ket_apply, hne]
    simp [UnitaryOracleCircuit.toCircuit, Circuit.eval_nil, hprob, bitVal]
  simpa [UnitaryOracleCircuit.queryCountAt] using
    bitTableUnitaryOracle_approxDegree_le_two_mul (n := 1) (W := 1)
      (F := fun _ => false) (ε := 0) [] (ket fun _ => false) h0

end CslibFrontierTests.OracleQMAClassicalPolynomialBarrier
