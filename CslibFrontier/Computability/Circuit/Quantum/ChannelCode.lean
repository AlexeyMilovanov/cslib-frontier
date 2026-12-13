/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Tactic.SumRing

/-!
# General quantum circuit operations with mid-circuit measurements, resets, and classical control

This module extends the measurement-free unitary gate set `Cslib.Quantum.PhaseGateCode`
(`{H, NOT, CNOT, Toffoli, S, S†, Λ(S), Λ(S†)}`) to general space-bounded quantum operations acting
on density matrices (`Cslib.Quantum.IsDensityMatrix`):

* `Cslib.Quantum.ChannelOpCode.unitary`: an elementary unitary gate from `PhaseGateCode`.
* `Cslib.Quantum.ChannelOpCode.measure`: mid-circuit computational-basis projective measurement
  (dephasing channel `ρ ↦ P₀ ρ P₀ + P₁ ρ P₁`).
* `Cslib.Quantum.ChannelOpCode.reset`: mid-circuit qubit reset to `|0⟩`
  (`ρ ↦ P₀ ρ P₀ + X P₁ ρ P₁ X`), allowing workspace qubits to be recycled.
* `Cslib.Quantum.ChannelOpCode.condGate`: classically controlled unitary gate — measures a control
  qubit `c` in the computational basis and applies a unitary `g` (on wires disjoint from `c`) when
  outcome `1` is observed (`ρ ↦ P₀ ρ P₀ + P₁ U ρ Uᴴ P₁`).

Every well-formed operation is completely positive and trace-preserving (CPTP) in Kraus form and
therefore preserves `Cslib.Quantum.IsDensityMatrix`
(`Cslib.Quantum.ChannelOpCode.isDensityMatrix_evalDM`). Purely unitary operation lists recover
`Cslib.Quantum.PhaseGateCode.onesProb` identically
(`Cslib.Quantum.ChannelOpCode.onesProb_map_unitary`).

**Real-encoding channel lowering.** Extending Aharonov's real encoding
(`CslibFrontier/Computability/Circuit/Quantum/PhaseCode.lean`) to mixed states via the complex
projection `σ ↦ L σ Lᴴ` with `L = [I, i I]`, every `ChannelOpCode` on `w` qubits compiles into
`1` to `4` real-valued channel steps `Cslib.Quantum.RealChannelStep` on `w + 1` qubits
(`Cslib.Quantum.ChannelOpCode.toRealSteps`) whose measurement probabilities match identically on all
original qubits (`Cslib.Quantum.ChannelOpCode.onesProb_toRealSteps`).

## Main definitions

* `Cslib.Quantum.ChannelOpCode`, `Cslib.Quantum.encChannelOpCode`: general channel operation codes
  and their tagged binary encoding.
* `Cslib.Quantum.RealChannelStep`: real-valued channel steps over `GateCode`.
* `Cslib.Quantum.ChannelOpCode.WellFormed`, `Cslib.Quantum.RealChannelStep.WellFormed`:
  wire-validity predicates.
* `Cslib.Quantum.ChannelOpCode.applyDM`, `Cslib.Quantum.ChannelOpCode.runDM`,
  `Cslib.Quantum.ChannelOpCode.evalDMOn`, `Cslib.Quantum.ChannelOpCode.onesProbOn`,
  `Cslib.Quantum.ChannelOpCode.acceptProbOn`, `Cslib.Quantum.ChannelOpCode.evalDM`,
  `Cslib.Quantum.ChannelOpCode.onesProb`, `Cslib.Quantum.ChannelOpCode.acceptProb`:
  density-matrix channel semantics and measurement probabilities on arbitrary computational-basis
  inputs and on `|0^w⟩`.
* `Cslib.Quantum.RealChannelStep.applyDM`, `Cslib.Quantum.RealChannelStep.runDM`,
  `Cslib.Quantum.RealChannelStep.evalDM`, `Cslib.Quantum.RealChannelStep.onesProb`,
  `Cslib.Quantum.RealChannelStep.acceptProb`: real-channel density-matrix semantics.
* `Cslib.Quantum.ChannelOpCode.realSteps`, `Cslib.Quantum.ChannelOpCode.toRealSteps`: stride-4
  real-encoding translation of general channel operations.

## Main results

* `Cslib.Quantum.ChannelOpCode.isDensityMatrix_evalDMOn`,
  `Cslib.Quantum.ChannelOpCode.isDensityMatrix_evalDM`: well-formed general channel circuits
  produce valid density matrices.
* `Cslib.Quantum.ChannelOpCode.onesProbOn_map_unitary`,
  `Cslib.Quantum.ChannelOpCode.onesProb_map_unitary`,
  `Cslib.Quantum.ChannelOpCode.acceptProb_map_unitary`: exact compatibility with
  `PhaseGateCode.onesProb` and `PhaseGateCode.acceptProb`.
* `Cslib.Quantum.ChannelOpCode.wellFormed_toRealSteps`: real translation preserves well-formedness.
* `Cslib.Quantum.ChannelOpCode.onesProb_toRealSteps`,
  `Cslib.Quantum.ChannelOpCode.acceptProb_toRealSteps`: exact preservation of measurement and
  acceptance probabilities under real-encoding lowering.

## References

* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
* [B. Fefferman, Z. Remscrim, *Eliminating intermediate measurements in space-bounded quantum
  computation*][FeffermanRemscrim2021]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Turing.MultiTapeTM
open scoped ComplexOrder

/-! ### Wire lists for gate codes -/

/-- The list of qubit wires touched by a phase gate code. -/
@[expose] def PhaseGateCode.qubits (g : PhaseGateCode) : List ℕ :=
  g.gate.qubits

/-! ### General channel operations and real channel steps -/

/-- A general elementary operation in a mid-circuit-measurement quantum circuit over
`PhaseGateCode`: an elementary unitary gate, a mid-circuit computational-basis projective
measurement, a mid-circuit qubit reset to `|0⟩`, or a classically controlled unitary gate. -/
inductive ChannelOpCode where
  /-- Apply an elementary unitary gate from `PhaseGateCode`. -/
  | unitary (gate : PhaseGateCode)
  /-- Projectively measure `target` in the computational basis (dephasing `target`). -/
  | measure (target : ℕ)
  /-- Measure `target` in the computational basis and reset it unconditionally to `|0⟩`. -/
  | reset (target : ℕ)
  /-- Measure `control` in the computational basis; if outcome `1`, apply `gate` (disjoint from
  `control`). -/
  | condGate (control : ℕ) (gate : PhaseGateCode)
  deriving DecidableEq

/-- A real-valued elementary channel step over `GateCode`, used as the target of Aharonov's
real-encoding translation on `w + 1` qubits. -/
inductive RealChannelStep where
  /-- Apply a real elementary unitary gate from `GateCode`. -/
  | gate (code : GateCode)
  /-- Projectively measure `target` in the computational basis. -/
  | measure (target : ℕ)
  /-- Measure `target` and reset it unconditionally to `|0⟩`. -/
  | reset (target : ℕ)
  /-- Measure `control`; if outcome `1`, apply the real gate `code` (disjoint from `control`). -/
  | condGate (control : ℕ) (code : GateCode)
  deriving DecidableEq

/-- Equivalence unpacking `ChannelOpCode` into a nested binary sum for tagged encoding. -/
@[expose] def ChannelOpCode.toSumEquiv :
    ChannelOpCode ≃ (PhaseGateCode ⊕ ℕ) ⊕ (ℕ ⊕ (ℕ × PhaseGateCode)) where
  toFun
    | .unitary g => .inl (.inl g)
    | .measure t => .inl (.inr t)
    | .reset t => .inr (.inl t)
    | .condGate c g => .inr (.inr (c, g))
  invFun
    | .inl (.inl g) => .unitary g
    | .inl (.inr t) => .measure t
    | .inr (.inl t) => .reset t
    | .inr (.inr (c, g)) => .condGate c g
  left_inv op := by cases op <;> rfl
  right_inv s := by rcases s with (g | t) | (t | ⟨c, g⟩) <;> rfl

/-- Tagged binary encoding of `ChannelOpCode` using unary wire indices (matching
`encPhaseGateCode`): two tag bits select `unitary` (`00`), `measure` (`01`), `reset` (`10`), or
`condGate` (`11`), followed by the corresponding unary-encoded payload. -/
def encChannelOpCode : ChannelOpCode ↪ List Bool :=
  ChannelOpCode.toSumEquiv.toEmbedding.trans
    (encSum (encSum encPhaseGateCode encUnary)
      (encSum encUnary (encProd encUnary encPhaseGateCode)))

@[simp] theorem encChannelOpCode_unitary (g : PhaseGateCode) :
    encChannelOpCode (.unitary g) = false :: false :: encPhaseGateCode g := by
  rfl

@[simp] theorem encChannelOpCode_measure (t : ℕ) :
    encChannelOpCode (.measure t) = false :: true :: encUnary t := by
  rfl

@[simp] theorem encChannelOpCode_reset (t : ℕ) :
    encChannelOpCode (.reset t) = true :: false :: encUnary t := by
  rfl

@[simp] theorem encChannelOpCode_condGate (c : ℕ) (g : PhaseGateCode) :
    encChannelOpCode (.condGate c g) =
      true :: true :: encProd encUnary encPhaseGateCode (c, g) := by
  rfl

/-- Equivalence unpacking `RealChannelStep` into a nested binary sum. -/
@[expose] def RealChannelStep.toSumEquiv :
    RealChannelStep ≃ (GateCode ⊕ ℕ) ⊕ (ℕ ⊕ (ℕ × GateCode)) where
  toFun
    | .gate g => .inl (.inl g)
    | .measure t => .inl (.inr t)
    | .reset t => .inr (.inl t)
    | .condGate c g => .inr (.inr (c, g))
  invFun
    | .inl (.inl g) => .gate g
    | .inl (.inr t) => .measure t
    | .inr (.inl t) => .reset t
    | .inr (.inr (c, g)) => .condGate c g
  left_inv op := by cases op <;> rfl
  right_inv s := by rcases s with (g | t) | (t | ⟨c, g⟩) <;> rfl

/-! ### Well-formedness predicates -/

/-- A `ChannelOpCode` is **well formed** on `w` qubits when all referenced wires lie below `w`,
embedded phase gates are well formed, and in `condGate c g` the classical control wire `c` is
disjoint from the wires of `g`. -/
@[expose] def ChannelOpCode.WellFormed (w : ℕ) : ChannelOpCode → Prop
  | .unitary g => g.WellFormed w
  | .measure t => t < w
  | .reset t => t < w
  | .condGate c g => c < w ∧ g.WellFormed w ∧ c ∉ g.qubits

instance (w : ℕ) : DecidablePred (ChannelOpCode.WellFormed w)
  | .unitary g => inferInstanceAs (Decidable (g.WellFormed w))
  | .measure t => inferInstanceAs (Decidable (t < w))
  | .reset t => inferInstanceAs (Decidable (t < w))
  | .condGate c g => inferInstanceAs (Decidable (c < w ∧ g.WellFormed w ∧ c ∉ g.qubits))

/-- A `RealChannelStep` is **well formed** on `q` qubits when all referenced wires lie below `q`,
embedded real gates are well formed, and in `condGate c g` the control wire `c` is disjoint from
the wires of `g`. -/
@[expose] def RealChannelStep.WellFormed (q : ℕ) : RealChannelStep → Prop
  | .gate g => g.WellFormed q
  | .measure t => t < q
  | .reset t => t < q
  | .condGate c g => c < q ∧ g.WellFormed q ∧ c ∉ g.qubits

instance (q : ℕ) : DecidablePred (RealChannelStep.WellFormed q)
  | .gate g => inferInstanceAs (Decidable (g.WellFormed q))
  | .measure t => inferInstanceAs (Decidable (t < q))
  | .reset t => inferInstanceAs (Decidable (t < q))
  | .condGate c g => inferInstanceAs (Decidable (c < q ∧ g.WellFormed q ∧ c ∉ g.qubits))

/-! ### Elementary projector and bit-flip matrices -/

/-- Computational-basis projector onto qubit `t` taking value `b` on a `w`-qubit register.
If `w ≤ t`, acts as `1` for `b = false` and `0` for `b = true` so `P₀ + P₁ = 1` unconditionally. -/
@[expose] noncomputable def projBitMat (w t : ℕ) (b : Bool) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  Matrix.diagonal fun x =>
    if h : t < w then (if x ⟨t, h⟩ = b then 1 else 0) else if b then 0 else 1

/-- Single-qubit Pauli-`X` bit-flip matrix on wire `t` of a `w`-qubit register (identity if
`w ≤ t`). -/
@[expose] noncomputable def flipBitMat (w t : ℕ) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  if h : t < w then
    Matrix.of fun y x => if y = Function.update x ⟨t, h⟩ (!(x ⟨t, h⟩)) then 1 else 0
  else 1

theorem projBitMat_conjTranspose (w t : ℕ) (b : Bool) :
    (projBitMat w t b)ᴴ = projBitMat w t b := by
  ext y x
  simp only [conjTranspose_apply, projBitMat, diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    split_ifs <;> simp
  · have hxy : x ≠ y := Ne.symm hyx
    simp [hyx, hxy]

theorem projBitMat_mul_self (w t : ℕ) (b : Bool) :
    projBitMat w t b * projBitMat w t b = projBitMat w t b := by
  ext y x
  simp only [projBitMat, diagonal_mul_diagonal, diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    split_ifs <;> simp
  · simp [hyx]

theorem projBitMat_mul_ne (w t : ℕ) {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    projBitMat w t b₁ * projBitMat w t b₂ = 0 := by
  ext y x
  simp only [projBitMat, diagonal_mul_diagonal, diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases ht : t < w
    · simp only [ht, ↓reduceDIte]
      cases b₁ <;> cases b₂ <;> cases y ⟨t, ht⟩ <;> simp_all
    · simp only [ht, ↓reduceDIte]
      cases b₁ <;> cases b₂ <;> simp_all
  · simp [hyx]

theorem projBitMat_false_add_true (w t : ℕ) :
    projBitMat w t false + projBitMat w t true = 1 := by
  ext y x
  simp only [projBitMat, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases ht : t < w
    · cases hyt : y ⟨t, ht⟩ <;> simp [ht, hyt]
    · simp [ht]
  · simp [hyx]

theorem flipBitMat_conjTranspose (w t : ℕ) :
    (flipBitMat w t)ᴴ = flipBitMat w t := by
  by_cases ht : t < w
  · ext y x
    simp only [flipBitMat, ht, ↓reduceDIte, conjTranspose_apply, of_apply]
    have hiff : x = Function.update y ⟨t, ht⟩ (!(y ⟨t, ht⟩)) ↔
        y = Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩)) := by
      constructor <;> intro heq <;> subst heq
      · funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    by_cases h : y = Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩))
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]
  · simp only [flipBitMat, ht, ↓reduceDIte, conjTranspose_one]

theorem flipBitMat_mul_self (w t : ℕ) :
    flipBitMat w t * flipBitMat w t = 1 := by
  by_cases ht : t < w
  · ext y x
    simp only [flipBitMat, ht, ↓reduceDIte, Matrix.mul_apply, of_apply]
    set x' := Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩))
    have hsum : ∑ z : Fin w → Bool,
        (if y = Function.update z ⟨t, ht⟩ (!(z ⟨t, ht⟩)) then (1 : ℂ) else 0) *
          (if z = x' then 1 else 0) =
        if y = Function.update x' ⟨t, ht⟩ (!(x' ⟨t, ht⟩)) then 1 else 0 := by
      rw [Finset.sum_eq_single x']
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ x') h
    have hinv : Function.update x' ⟨t, ht⟩ (!(x' ⟨t, ht⟩)) = x := by
      funext j
      by_cases hj : j = ⟨t, ht⟩
      · subst hj; simp [x']
      · simp [x', Function.update_of_ne hj]
    change ∑ z : Fin w → Bool,
        (if y = Function.update z ⟨t, ht⟩ (!(z ⟨t, ht⟩)) then (1 : ℂ) else 0) *
          (if z = x' then 1 else 0) = (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) y x
    rw [hsum, hinv, Matrix.one_apply]
  · simp only [flipBitMat, ht, ↓reduceDIte, Matrix.mul_one]

/-! ### Commutation with projectors on untouched wires -/

private theorem gateCode_disjoint_wires {q c : ℕ} {g : GateCode} {pg : PlacedGate q}
    (hp : GateCode.toPlacedGate? q g = some pg) (hc : c < q) (hnot : c ∉ g.qubits)
    (i : Fin pg.arity) : pg.wires i ≠ ⟨c, hc⟩ :=
  fun h => hnot ((show (pg.wires i : ℕ) = c from congrArg Fin.val h) ▸
    GateCode.mem_qubits_toPlacedGate? hp i)

private theorem commute_projBitMat_of_matrix_zero {w c : ℕ} (hc : c < w)
    (U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (hzero : ∀ y x, y ⟨c, hc⟩ ≠ x ⟨c, hc⟩ → U y x = 0) (b : Bool) :
    projBitMat w c b * U = U * projBitMat w c b := by
  ext y x
  simp only [projBitMat, diagonal_mul, mul_diagonal, hc, ↓reduceDIte]
  by_cases h : y ⟨c, hc⟩ = x ⟨c, hc⟩
  · rw [h]
    split_ifs <;> simp
  · rw [hzero y x h]
    split_ifs <;> simp

theorem commute_projBitMat_ofCodes_singleton {q c : ℕ} {g : GateCode}
    (hc : c < q) (hnot : c ∉ g.qubits) (b : Bool) :
    projBitMat q c b * (Circuit.matrix (Circuit.ofCodes q [g]) : Matrix _ _ ℂ) =
      (Circuit.matrix (Circuit.ofCodes q [g]) : Matrix _ _ ℂ) * projBitMat q c b := by
  refine commute_projBitMat_of_matrix_zero hc _ (fun y x hne => ?_) b
  refine Circuit.matrix_eq_zero_of_ne (C := Circuit.ofCodes q [g]) (j := ⟨c, hc⟩)
    (fun pg hpg i => ?_) hne
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil] at hpg
  rcases hp : GateCode.toPlacedGate? q g with _ | pg'
  · simp [hp] at hpg
  · simp only [hp, List.mem_singleton] at hpg
    subst hpg
    exact gateCode_disjoint_wires hp hc hnot i

theorem commute_projBitMat_ofPhaseCodes_singleton {w c : ℕ} {g : PhaseGateCode}
    (hc : c < w) (hnot : c ∉ g.qubits) (b : Bool) :
    projBitMat w c b * (Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ) =
      (Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ) * projBitMat w c b := by
  rcases g with ⟨isP, gc⟩
  cases isP with
  | false =>
    exact commute_projBitMat_ofCodes_singleton hc hnot b
  | true =>
    refine commute_projBitMat_of_matrix_zero hc _ (fun y x hne => ?_) b
    have hyx : y ≠ x := fun h => hne (congrFun h ⟨c, hc⟩)
    simp only [Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil]
    rcases gc with ⟨inv, t, cs⟩
    rcases cs with _ | ⟨c0, _ | ⟨c1, cs'⟩⟩
    · simp only [PhaseGateCode.toPlacedGate?]
      split_ifs with ht
      · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.ctrlPhase_matrix_apply, hyx]
      · simp [hyx]
    · simp only [PhaseGateCode.toPlacedGate?]
      split_ifs with h
      · simp [Circuit.matrix_cons, Circuit.matrix_nil, PlacedGate.ctrlPhase_matrix_apply, hyx]
      · simp [hyx]
    · simp [PhaseGateCode.toPlacedGate?, hyx]

/-! ### Density-matrix semantics for `ChannelOpCode` and `RealChannelStep` -/

/-- Apply a single general channel operation to a `w`-qubit density matrix. -/
@[expose] noncomputable def ChannelOpCode.applyDM (w : ℕ) :
    ChannelOpCode → Matrix (Fin w → Bool) (Fin w → Bool) ℂ →
      Matrix (Fin w → Bool) (Fin w → Bool) ℂ
  | .unitary g, ρ =>
    let U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ)
    U * ρ * Uᴴ
  | .measure t, ρ =>
    let P0 := projBitMat w t false
    let P1 := projBitMat w t true
    P0 * ρ * P0ᴴ + P1 * ρ * P1ᴴ
  | .reset t, ρ =>
    let P0 := projBitMat w t false
    let K1 := flipBitMat w t * projBitMat w t true
    P0 * ρ * P0ᴴ + K1 * ρ * K1ᴴ
  | .condGate c g, ρ =>
    let P0 := projBitMat w c false
    let U : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofPhaseCodes w [g]) : Matrix _ _ ℂ)
    let K1 := projBitMat w c true * U
    P0 * ρ * P0ᴴ + K1 * ρ * K1ᴴ

/-- Run a sequence of general channel operations in list order on an initial density matrix `ρ`. -/
@[expose] noncomputable def ChannelOpCode.runDM (w : ℕ) (ops : List ChannelOpCode)
    (ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  ops.foldl (fun σ op => op.applyDM w σ) ρ

/-- Final density matrix of a general channel circuit on `w` qubits started from the
computational-basis input state `|x 0^{w - |x|}⟩⟨x 0^{w - |x|}|`. -/
@[expose] noncomputable def ChannelOpCode.evalDMOn (w : ℕ) (ops : List ChannelOpCode)
    (x : List Bool) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  runDM w ops (pureState (ket (inputState w x)))

/-- Probability that measuring the final density matrix of `ops` on `w` qubits, started from
`|x 0^{w - |x|}⟩`, finds every qubit in `S` in state `1`. -/
@[expose] noncomputable def ChannelOpCode.onesProbOn (w : ℕ) (ops : List ChannelOpCode)
    (S : List ℕ) (x : List Bool) : ℝ :=
  (∑ y ∈ onesAt w S, evalDMOn w ops x y y).re

/-- Acceptance probability of `ops` on `w` qubits started from `|x 0^{w - |x|}⟩`: probability that
qubit `0` reads `1` at the end of the computation. -/
@[expose] noncomputable def ChannelOpCode.acceptProbOn (w : ℕ) (ops : List ChannelOpCode)
    (x : List Bool) : ℝ :=
  onesProbOn w ops [0] x

/-- Final density matrix of a general channel circuit started from `|0^w⟩⟨0^w|`. -/
@[expose] noncomputable def ChannelOpCode.evalDM (w : ℕ) (ops : List ChannelOpCode) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  evalDMOn w ops []

/-- Probability that measuring the final density matrix of `ops` finds every qubit in `S` in
state `1`. -/
@[expose] noncomputable def ChannelOpCode.onesProb (w : ℕ) (ops : List ChannelOpCode)
    (S : List ℕ) : ℝ :=
  (∑ y ∈ onesAt w S, evalDM w ops y y).re

/-- Acceptance probability of a general channel circuit: probability that qubit `0` reads `1` at
the end of the computation. -/
@[expose] noncomputable def ChannelOpCode.acceptProb (w : ℕ) (ops : List ChannelOpCode) : ℝ :=
  onesProb w ops [0]

@[simp] theorem ChannelOpCode.evalDMOn_nil (w : ℕ) (ops : List ChannelOpCode) :
    ChannelOpCode.evalDMOn w ops [] = ChannelOpCode.evalDM w ops := rfl

@[simp] theorem ChannelOpCode.onesProbOn_nil (w : ℕ) (ops : List ChannelOpCode) (S : List ℕ) :
    ChannelOpCode.onesProbOn w ops S [] = ChannelOpCode.onesProb w ops S := rfl

@[simp] theorem ChannelOpCode.acceptProbOn_nil (w : ℕ) (ops : List ChannelOpCode) :
    ChannelOpCode.acceptProbOn w ops [] = ChannelOpCode.acceptProb w ops := rfl

@[simp] theorem ChannelOpCode.runDM_nil (w : ℕ) (ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    ChannelOpCode.runDM w [] ρ = ρ := rfl

@[simp] theorem ChannelOpCode.runDM_cons (w : ℕ) (op : ChannelOpCode) (ops : List ChannelOpCode)
    (ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    ChannelOpCode.runDM w (op :: ops) ρ = ChannelOpCode.runDM w ops (op.applyDM w ρ) := rfl

theorem ChannelOpCode.runDM_append (w : ℕ) (ops₁ ops₂ : List ChannelOpCode)
    (ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    ChannelOpCode.runDM w (ops₁ ++ ops₂) ρ =
      ChannelOpCode.runDM w ops₂ (ChannelOpCode.runDM w ops₁ ρ) :=
  List.foldl_append

/-- Apply a single real channel step to a `q`-qubit density matrix. -/
@[expose] noncomputable def RealChannelStep.applyDM (q : ℕ) :
    RealChannelStep → Matrix (Fin q → Bool) (Fin q → Bool) ℂ →
      Matrix (Fin q → Bool) (Fin q → Bool) ℂ
  | .gate g, ρ =>
    let U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofCodes q [g]) : Matrix _ _ ℂ)
    U * ρ * Uᴴ
  | .measure t, ρ =>
    let P0 := projBitMat q t false
    let P1 := projBitMat q t true
    P0 * ρ * P0ᴴ + P1 * ρ * P1ᴴ
  | .reset t, ρ =>
    let P0 := projBitMat q t false
    let K1 := flipBitMat q t * projBitMat q t true
    P0 * ρ * P0ᴴ + K1 * ρ * K1ᴴ
  | .condGate c g, ρ =>
    let P0 := projBitMat q c false
    let U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
      (Circuit.matrix (Circuit.ofCodes q [g]) : Matrix _ _ ℂ)
    let K1 := projBitMat q c true * U
    P0 * ρ * P0ᴴ + K1 * ρ * K1ᴴ

/-- Run a sequence of real channel steps in list order on an initial density matrix `ρ`. -/
@[expose] noncomputable def RealChannelStep.runDM (q : ℕ) (steps : List RealChannelStep)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  steps.foldl (fun σ s => s.applyDM q σ) ρ

/-- Final density matrix of a real channel step sequence started from `|0^q⟩⟨0^q|`. -/
@[expose] noncomputable def RealChannelStep.evalDM (q : ℕ) (steps : List RealChannelStep) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  runDM q steps (pureState (ket (inputState q [])))

/-- Probability that measuring the final density matrix of `steps` finds every qubit in `S` in
state `1`. -/
@[expose] noncomputable def RealChannelStep.onesProb (q : ℕ) (steps : List RealChannelStep)
    (S : List ℕ) : ℝ :=
  (∑ y ∈ onesAt q S, evalDM q steps y y).re

/-- Acceptance probability of a real channel step sequence (qubit `0` reads `1`). -/
@[expose] noncomputable def RealChannelStep.acceptProb (q : ℕ) (steps : List RealChannelStep) : ℝ :=
  onesProb q steps [0]

@[simp] theorem RealChannelStep.runDM_nil (q : ℕ) (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    RealChannelStep.runDM q [] ρ = ρ := rfl

@[simp] theorem RealChannelStep.runDM_cons (q : ℕ) (s : RealChannelStep)
    (steps : List RealChannelStep) (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    RealChannelStep.runDM q (s :: steps) ρ = RealChannelStep.runDM q steps (s.applyDM q ρ) := rfl

theorem RealChannelStep.runDM_append (q : ℕ) (s₁ s₂ : List RealChannelStep)
    (ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    RealChannelStep.runDM q (s₁ ++ s₂) ρ =
      RealChannelStep.runDM q s₂ (RealChannelStep.runDM q s₁ ρ) :=
  List.foldl_append

/-! ### CPTP / `IsDensityMatrix` preservation and probability bounds -/

private theorem isDensityMatrix_twoKraus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ K₀ K₁ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hK : K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1) :
    IsDensityMatrix (K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ) := by
  refine ⟨(hρ.posSemidef.mul_mul_conjTranspose_same K₀).add
    (hρ.posSemidef.mul_mul_conjTranspose_same K₁), ?_⟩
  rw [trace_add, trace_mul_cycle K₀ ρ K₀ᴴ, trace_mul_cycle K₁ ρ K₁ᴴ,
    ← trace_add, ← add_mul, hK, one_mul, hρ.trace_eq_one]

/-- Every well-formed `ChannelOpCode` preserves density matrices. -/
theorem ChannelOpCode.isDensityMatrix_applyDM {w : ℕ} {op : ChannelOpCode} (hwf : op.WellFormed w)
    {ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (op.applyDM w ρ) := by
  cases op with
  | unitary g =>
    exact hρ.conj_unitary (Circuit.matrix (Circuit.ofPhaseCodes w [g])).property
  | measure t =>
    refine isDensityMatrix_twoKraus hρ ?_
    rw [projBitMat_conjTranspose, projBitMat_conjTranspose,
      projBitMat_mul_self, projBitMat_mul_self, projBitMat_false_add_true]
  | reset t =>
    refine isDensityMatrix_twoKraus hρ ?_
    rw [projBitMat_conjTranspose, projBitMat_mul_self, conjTranspose_mul,
      flipBitMat_conjTranspose, projBitMat_conjTranspose]
    calc projBitMat w t false +
            projBitMat w t true * flipBitMat w t * (flipBitMat w t * projBitMat w t true)
        = projBitMat w t false +
            projBitMat w t true * (flipBitMat w t * flipBitMat w t) * projBitMat w t true := by
          simp only [Matrix.mul_assoc]
      _ = projBitMat w t false + projBitMat w t true := by
          rw [flipBitMat_mul_self, Matrix.mul_one, projBitMat_mul_self]
      _ = 1 := projBitMat_false_add_true w t
  | condGate c g =>
    obtain ⟨hc, _, hnot⟩ := hwf
    refine isDensityMatrix_twoKraus hρ ?_
    set U := (Circuit.matrix (Circuit.ofPhaseCodes w [g])).val
    have hU : Uᴴ * U = 1 := by
      simpa only [U, star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (Circuit.matrix (Circuit.ofPhaseCodes w [g])).property
    have hcomm : projBitMat w c true * U = U * projBitMat w c true :=
      commute_projBitMat_ofPhaseCodes_singleton hc hnot true
    rw [projBitMat_conjTranspose, projBitMat_mul_self, conjTranspose_mul, projBitMat_conjTranspose]
    calc projBitMat w c false + Uᴴ * projBitMat w c true * (projBitMat w c true * U)
        = projBitMat w c false + Uᴴ * (projBitMat w c true * projBitMat w c true) * U := by
          simp only [Matrix.mul_assoc]
      _ = projBitMat w c false + Uᴴ * (projBitMat w c true * U) := by
          rw [projBitMat_mul_self, Matrix.mul_assoc]
      _ = projBitMat w c false + (Uᴴ * U) * projBitMat w c true := by
          rw [hcomm, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.one_mul, projBitMat_false_add_true]

/-- Running any well-formed list of `ChannelOpCode`s preserves `IsDensityMatrix`. -/
theorem ChannelOpCode.isDensityMatrix_runDM {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w)
    {ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (ChannelOpCode.runDM w ops ρ) := by
  induction ops generalizing ρ with
  | nil => exact hρ
  | cons op ops ih =>
    exact ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h))
      (op.isDensityMatrix_applyDM (hwf op List.mem_cons_self) hρ)

/-- The final state of any well-formed general channel circuit on an arbitrary basis input `x` is
a valid density matrix. -/
theorem ChannelOpCode.isDensityMatrix_evalDMOn {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (x : List Bool) :
    IsDensityMatrix (ChannelOpCode.evalDMOn w ops x) :=
  isDensityMatrix_runDM hwf (isDensityMatrix_pureState (norm_ket _))

/-- The final state of any well-formed general channel circuit is a valid density matrix. -/
theorem ChannelOpCode.isDensityMatrix_evalDM {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) :
    IsDensityMatrix (ChannelOpCode.evalDM w ops) :=
  isDensityMatrix_evalDMOn hwf []

/-- Diagonal entries of a positive semidefinite matrix have nonnegative real part. -/
private theorem diag_re_nonneg_of_posSemidef {ι : Type*}
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (y : ι) : 0 ≤ (ρ y y).re :=
  (Complex.nonneg_iff.mp hρ.diag_nonneg).1

/-- Every `ChannelOpCode` preserves positive semidefiniteness unconditionally (each branch is a
sum of Kraus conjugations `K * ρ * Kᴴ`). -/
private theorem posSemidef_applyDM {w : ℕ} (op : ChannelOpCode)
    {ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (op.applyDM w ρ).PosSemidef := by
  cases op with
  | unitary g => exact hρ.mul_mul_conjTranspose_same _
  | measure t | reset t | condGate c g =>
    exact (hρ.mul_mul_conjTranspose_same _).add (hρ.mul_mul_conjTranspose_same _)

/-- Running any list of `ChannelOpCode`s preserves positive semidefiniteness unconditionally. -/
private theorem posSemidef_runDM {w : ℕ} (ops : List ChannelOpCode)
    {ρ : Matrix (Fin w → Bool) (Fin w → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (ChannelOpCode.runDM w ops ρ).PosSemidef := by
  induction ops generalizing ρ with
  | nil => exact hρ
  | cons op ops ih => exact ih (posSemidef_applyDM op hρ)

/-- Measurement probabilities of general channel circuits on any basis input `x` are
nonnegative. -/
theorem ChannelOpCode.onesProbOn_nonneg (w : ℕ) (ops : List ChannelOpCode) (S : List ℕ)
    (x : List Bool) :
    0 ≤ ChannelOpCode.onesProbOn w ops S x := by
  have hpsd : (evalDMOn w ops x).PosSemidef :=
    posSemidef_runDM ops (isDensityMatrix_pureState (norm_ket _)).posSemidef
  rw [onesProbOn, Complex.re_sum]
  exact Finset.sum_nonneg fun y _ => diag_re_nonneg_of_posSemidef hpsd y

/-- Measurement probabilities of well-formed general channel circuits on any basis input `x` are
at most `1`. -/
theorem ChannelOpCode.onesProbOn_le_one {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (S : List ℕ) (x : List Bool) :
    ChannelOpCode.onesProbOn w ops S x ≤ 1 := by
  have hdm := isDensityMatrix_evalDMOn hwf x
  rw [onesProbOn, Complex.re_sum]
  have htr : ∑ y : Fin w → Bool, (evalDMOn w ops x y y).re = 1 := by
    have h := congrArg Complex.re hdm.trace_eq_one
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using h
  rw [← htr]
  exact Finset.sum_le_univ_sum_of_nonneg fun y => diag_re_nonneg_of_posSemidef hdm.posSemidef y

/-- Measurement probabilities of well-formed general channel circuits lie in `[0, 1]`. -/
theorem ChannelOpCode.onesProb_nonneg {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (S : List ℕ) :
    0 ≤ ChannelOpCode.onesProb w ops S := by
  have hdm := isDensityMatrix_evalDM hwf
  rw [onesProb, Complex.re_sum]
  exact Finset.sum_nonneg fun y _ => diag_re_nonneg_of_posSemidef hdm.posSemidef y

theorem ChannelOpCode.onesProb_le_one {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (S : List ℕ) :
    ChannelOpCode.onesProb w ops S ≤ 1 :=
  onesProbOn_le_one hwf S []

/-! ### Compatibility with purely unitary `PhaseGateCode` circuits -/

private theorem pureState_eval_placed (w : ℕ) (U : unitaryGroup (Fin w → Bool) ℂ)
    (ψ : Qubits w) :
    pureState (WithLp.toLp 2 ((U : Matrix _ _ ℂ) *ᵥ ψ.ofLp)) =
      (U : Matrix _ _ ℂ) * pureState ψ * (U : Matrix _ _ ℂ)ᴴ := by
  ext y x
  sum_ring [pureState_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    conjTranspose_apply, star_sum, star_mul']

private theorem runDM_map_unitary (w : ℕ) (gs : List PhaseGateCode) (ψ : Qubits w) :
    ChannelOpCode.runDM w (gs.map ChannelOpCode.unitary) (pureState ψ) =
      pureState (Circuit.eval (Circuit.ofPhaseCodes w gs) ψ) := by
  induction gs generalizing ψ with
  | nil => simp [ChannelOpCode.runDM, Circuit.ofPhaseCodes]
  | cons g gs ih =>
    rw [List.map_cons, ChannelOpCode.runDM_cons, Circuit.ofPhaseCodes_cons, Circuit.eval_append]
    have hstep :
        (ChannelOpCode.unitary g).applyDM w (pureState ψ) =
        pureState (Circuit.eval (Circuit.ofPhaseCodes w [g]) ψ) := by
      dsimp only [ChannelOpCode.applyDM]
      rw [← pureState_eval_placed w (Circuit.matrix (Circuit.ofPhaseCodes w [g])) ψ]
      rfl
    rw [hstep, ih]

/-- Purely unitary channel circuits started from `|x 0^{w - |x|}⟩` recover
`PhaseGateCode.onesProb` identically. -/
theorem ChannelOpCode.onesProbOn_map_unitary (w : ℕ) (gs : List PhaseGateCode) (S : List ℕ)
    (x : List Bool) :
    ChannelOpCode.onesProbOn w (gs.map ChannelOpCode.unitary) S x =
      PhaseGateCode.onesProb w gs S x := by
  rw [ChannelOpCode.onesProbOn, ChannelOpCode.evalDMOn, runDM_map_unitary,
    PhaseGateCode.onesProb_eq, measureProb, Circuit.run, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pureState_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Purely unitary channel circuits recover `PhaseGateCode.onesProb` identically. -/
theorem ChannelOpCode.onesProb_map_unitary (w : ℕ) (gs : List PhaseGateCode) (S : List ℕ) :
    ChannelOpCode.onesProb w (gs.map ChannelOpCode.unitary) S =
      PhaseGateCode.onesProb w gs S [] :=
  ChannelOpCode.onesProbOn_map_unitary w gs S []

/-- Purely unitary channel circuits recover `PhaseGateCode.acceptProb` identically. -/
theorem ChannelOpCode.acceptProb_map_unitary (w : ℕ) (gs : List PhaseGateCode) :
    ChannelOpCode.acceptProb w (gs.map ChannelOpCode.unitary) =
      PhaseGateCode.acceptProb w gs [] := by
  rw [ChannelOpCode.acceptProb, PhaseGateCode.acceptProb_eq_onesProb]
  exact ChannelOpCode.onesProb_map_unitary w gs [0]

/-! ### Stride-4 Aharonov real-encoding lowering of general channel operations -/

/-- Translate a single `ChannelOpCode` on `r` qubits into `1` to `4` real channel steps on
`r + 1` qubits (with the real-encoding qubit at index `r`). -/
@[expose] def ChannelOpCode.realSteps (r : ℕ) : ChannelOpCode → List RealChannelStep
  | .unitary g => (PhaseGateCode.realCodes r g).map RealChannelStep.gate
  | .measure t => [.measure t]
  | .reset t => [.reset t]
  | .condGate c g => (PhaseGateCode.realCodes r g).map (RealChannelStep.condGate c)

/-- Translate a list of `ChannelOpCode`s on `r` qubits into real channel steps on `r + 1` qubits. -/
@[expose] def ChannelOpCode.toRealSteps (r : ℕ) (ops : List ChannelOpCode) :
    List RealChannelStep :=
  ops.flatMap (realSteps r)

theorem ChannelOpCode.length_realSteps_le (r : ℕ) (op : ChannelOpCode) :
    (op.realSteps r).length ≤ 4 := by
  cases op with
  | unitary g =>
    simp only [realSteps, List.length_map]
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    cases isP <;> cases inv <;> simp [PhaseGateCode.realCodes, PhaseGateCode.phaseCodes]
  | measure _ => simp [realSteps]
  | reset _ => simp [realSteps]
  | condGate _ g =>
    simp only [realSteps, List.length_map]
    rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
    cases isP <;> cases inv <;> simp [PhaseGateCode.realCodes, PhaseGateCode.phaseCodes]

private theorem not_mem_wires_realCodes {w c : ℕ} {g : PhaseGateCode}
    (hc : c < w) (hnot : c ∉ g.qubits) :
    ∀ gc ∈ PhaseGateCode.realCodes w g, c ∉ gc.qubits := by
  intro gc hgc
  rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
  cases isP with
  | false =>
    simp only [PhaseGateCode.realCodes, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hgc
    subst hgc
    exact hnot
  | true =>
    simp only [PhaseGateCode.realCodes, ↓reduceIte, PhaseGateCode.phaseCodes] at hgc
    have hcw : c ≠ w := Nat.ne_of_lt hc
    cases inv <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons,
      List.not_mem_nil, or_false] at hgc <;>
      rcases hgc with rfl | rfl | rfl | rfl <;>
      simp only [GateCode.qubits, PhaseGateCode.qubits, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hnot ⊢
    all_goals first | exact hcw | exact ⟨hcw, hnot⟩

/-- Well-formedness is preserved by the real-encoding lowering onto `w + 1` qubits. -/
theorem ChannelOpCode.wellFormed_realSteps {w : ℕ} {op : ChannelOpCode} (hwf : op.WellFormed w) :
    ∀ s ∈ op.realSteps w, s.WellFormed (w + 1) := by
  intro s hs
  cases op with
  | unitary g =>
    simp only [realSteps, List.mem_map] at hs
    obtain ⟨gc, hgc, rfl⟩ := hs
    have hmem : gc ∈ PhaseGateCode.toRealCodes w [g] := by
      simpa [PhaseGateCode.toRealCodes] using hgc
    exact PhaseGateCode.wellFormed_toRealCodes
      (fun g' hg' => by rwa [List.mem_singleton.mp hg']) gc hmem
  | measure t =>
    simp only [realSteps, List.mem_singleton] at hs
    subst hs
    exact Nat.lt_succ_of_lt hwf
  | reset t =>
    simp only [realSteps, List.mem_singleton] at hs
    subst hs
    exact Nat.lt_succ_of_lt hwf
  | condGate c g =>
    obtain ⟨hc, hg, hnot⟩ := hwf
    simp only [realSteps, List.mem_map] at hs
    obtain ⟨gc, hgc, rfl⟩ := hs
    have hmem : gc ∈ PhaseGateCode.toRealCodes w [g] := by
      simpa [PhaseGateCode.toRealCodes] using hgc
    refine ⟨Nat.lt_succ_of_lt hc,
      PhaseGateCode.wellFormed_toRealCodes
        (fun g' hg' => by rwa [List.mem_singleton.mp hg']) gc hmem,
      not_mem_wires_realCodes hc hnot gc hgc⟩

/-- Well-formedness of a list of `ChannelOpCode`s implies well-formedness of `toRealSteps`. -/
theorem ChannelOpCode.wellFormed_toRealSteps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) :
    ∀ s ∈ ChannelOpCode.toRealSteps w ops, s.WellFormed (w + 1) := by
  intro s hs
  obtain ⟨op, hop, hs'⟩ := List.mem_flatMap.mp hs
  exact wellFormed_realSteps (hwf op hop) s hs'

/-! ### Complex projection invariant `L σ Lᴴ` for real-encoding simulation -/

/-- The `2^w × 2^(w + 1)` projection matrix `L = [I, i I]` mapping real-encoded `(w + 1)`-qubit
amplitudes back to `w`-qubit complex amplitudes. -/
private noncomputable def realToComplexMat (w : ℕ) :
    Matrix (Fin w → Bool) (Fin (w + 1) → Bool) ℂ :=
  Matrix.of fun x z =>
    if Fin.init z = x then (if z (Fin.last w) then Complex.I else 1) else 0

/-- Complex projection of a `(w + 1)`-qubit density matrix onto `w` qubits: `σ ↦ L σ Lᴴ`. -/
private noncomputable def complexProjDM (w : ℕ)
    (σ : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  realToComplexMat w * σ * (realToComplexMat w)ᴴ

private theorem realToComplexMat_mulVec_apply (w : ℕ) (v : (Fin (w + 1) → Bool) → ℂ)
    (x : Fin w → Bool) :
    (realToComplexMat w *ᵥ v) x =
      v (Fin.snoc x false) + Complex.I * v (Fin.snoc x true) := by
  simp only [Matrix.mulVec, dotProduct, realToComplexMat, of_apply, sum_bitString_succ,
    Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem realToComplexMat_mulVec_realEncode (w : ℕ) (ψ : Qubits w) :
    realToComplexMat w *ᵥ (realEncode ψ).ofLp = ψ.ofLp := by
  funext x
  rw [realToComplexMat_mulVec_apply, realEncode_apply_snoc, realEncode_apply_snoc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [mul_comm, Complex.re_add_im]

private theorem realToComplexMat_mul_of_realSimulates {w : ℕ}
    {C' : Circuit (w + 1)} {C : Circuit w} (hsim : C'.RealSimulates C) :
    realToComplexMat w * (C'.matrix : Matrix _ _ ℂ) =
      (C.matrix : Matrix _ _ ℂ) * realToComplexMat w := by
  have hstep (ψ : Qubits w) :
      (realToComplexMat w * (C'.matrix : Matrix _ _ ℂ)) *ᵥ (realEncode ψ).ofLp =
        ((C.matrix : Matrix _ _ ℂ) * realToComplexMat w) *ᵥ (realEncode ψ).ofLp := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, realToComplexMat_mulVec_realEncode]
    have heval : (C'.matrix : Matrix _ _ ℂ) *ᵥ (realEncode ψ).ofLp =
        (C'.eval (realEncode ψ)).ofLp := by
      funext y; simp only [Circuit.eval, unitaryEquiv_apply]
    have hevalC : (C.matrix : Matrix _ _ ℂ) *ᵥ ψ.ofLp = (C.eval ψ).ofLp := by
      funext y; simp only [Circuit.eval, unitaryEquiv_apply]
    rw [heval, hevalC, hsim.eval_realEncode ψ, realToComplexMat_mulVec_realEncode]
  have hvec (z : Fin (w + 1) → Bool) :
      (realToComplexMat w * (C'.matrix : Matrix _ _ ℂ)) *ᵥ (ket z).ofLp =
        ((C.matrix : Matrix _ _ ℂ) * realToComplexMat w) *ᵥ (ket z).ofLp := by
    rw [← Fin.snoc_init_self z]
    set x := Fin.init z
    cases z (Fin.last w) with
    | false =>
      rw [← realEncode_ket x]
      exact hstep (ket x)
    | true =>
      have hket : ket (Fin.snoc x true) = realEncode (Complex.I • ket x) := by
        ext u
        rw [← Fin.snoc_init_self u, realEncode_apply_snoc]
        simp only [ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eq_snoc_iff,
          Fin.init_snoc, Fin.snoc_last]
        by_cases hu : Fin.init u = x <;> cases u (Fin.last w) <;> simp [hu]
      rw [hket]
      exact hstep (Complex.I • ket x)
  ext x z
  have h := congrFun (hvec z) x
  simpa only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h

private theorem realToComplexMat_mul_projBitMat {w t : ℕ} (ht : t < w) (b : Bool) :
    realToComplexMat w * projBitMat (w + 1) t b = projBitMat w t b * realToComplexMat w := by
  ext x z
  have ht' : t < w + 1 := Nat.lt_succ_of_lt ht
  simp only [projBitMat, mul_diagonal, diagonal_mul, realToComplexMat, of_apply, ht, ht',
    ↓reduceDIte]
  by_cases hinit : Fin.init z = x
  · subst hinit
    have hbit : z ⟨t, ht'⟩ = Fin.init z ⟨t, ht⟩ := rfl
    rw [hbit]
    split_ifs <;> simp
  · simp [hinit]

private theorem realToComplexMat_mul_flipBitMat {w t : ℕ} (ht : t < w) :
    realToComplexMat w * flipBitMat (w + 1) t = flipBitMat w t * realToComplexMat w := by
  ext x z
  have ht' : t < w + 1 := Nat.lt_succ_of_lt ht
  simp only [flipBitMat, ht, ht', ↓reduceDIte, Matrix.mul_apply, realToComplexMat, of_apply]
  set z' := Function.update z ⟨t, ht'⟩ (!(z ⟨t, ht'⟩))
  have hL : ∑ u : Fin (w + 1) → Bool,
      (if Fin.init u = x then if u (Fin.last w) then Complex.I else 1 else 0) *
        (if u = z' then 1 else 0) =
      if Fin.init z' = x then if z' (Fin.last w) then Complex.I else 1 else 0 := by
    rw [Finset.sum_eq_single z']
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ z') h
  have hR : ∑ y : Fin w → Bool,
      (if x = Function.update y ⟨t, ht⟩ (!(y ⟨t, ht⟩)) then (1 : ℂ) else 0) *
        (if Fin.init z = y then if z (Fin.last w) then Complex.I else 1 else 0) =
      if x = Function.update (Fin.init z) ⟨t, ht⟩ (!(Fin.init z ⟨t, ht⟩)) then
        if z (Fin.last w) then Complex.I else 1 else 0 := by
    rw [Finset.sum_eq_single (Fin.init z)]
    · by_cases h : x = Function.update (Fin.init z) ⟨t, ht⟩ (!(Fin.init z ⟨t, ht⟩)) <;>
        cases z (Fin.last w) <;> simp [h]
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  have hlast : z' (Fin.last w) = z (Fin.last w) := by
    simp only [z', Function.update_of_ne (show Fin.last w ≠ ⟨t, ht'⟩ by
      intro h; have := congrArg Fin.val h; simp at this; omega)]
  have hinit : Fin.init z' = Function.update (Fin.init z) ⟨t, ht⟩ (!(Fin.init z ⟨t, ht⟩)) := by
    funext j
    simp only [Fin.init, z']
    by_cases hj : j = ⟨t, ht⟩
    · subst hj
      have hcast : (⟨t, ht⟩ : Fin w).castSucc = (⟨t, ht'⟩ : Fin (w + 1)) := rfl
      simp [hcast]
    · have hj' : j.castSucc ≠ ⟨t, ht'⟩ := fun h =>
        hj (Fin.ext (by simpa [Fin.ext_iff] using h))
      rw [Function.update_of_ne hj', Function.update_of_ne hj]
      rfl
  rw [hlast, hinit]
  by_cases h : Function.update (Fin.init z) ⟨t, ht⟩ (!(Fin.init z ⟨t, ht⟩)) = x
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem complexProjDM_pureState_ket_snoc_false (w : ℕ) (x : Fin w → Bool) :
    complexProjDM w (pureState (ket (Fin.snoc x false))) = pureState (ket x) := by
  ext y₁ y₂
  simp only [complexProjDM, Matrix.mul_apply, conjTranspose_apply, realToComplexMat, of_apply,
    pureState_apply, ket_apply]
  have h1 : ∀ z : Fin (w + 1) → Bool, (∑ u : Fin (w + 1) → Bool,
      (if Fin.init u = y₁ then if u (Fin.last w) then Complex.I else 1 else 0) *
        ((if u = Fin.snoc x false then 1 else 0) *
          star (if z = Fin.snoc x false then 1 else 0))) =
      (if x = y₁ then 1 else 0) * star (if z = Fin.snoc x false then 1 else 0) := fun z => by
    rw [Finset.sum_eq_single (Fin.snoc x false)]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (Fin.snoc x false)]
  · by_cases h₁ : y₁ = x <;> by_cases h₂ : y₂ = x
    · subst h₁; subst h₂; simp
    · subst h₁; simp [h₂, Ne.symm h₂]
    · subst h₂; simp [h₁, Ne.symm h₁]
    · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ofCodes_cons_eq (q : ℕ) (g : GateCode) (gs : List GateCode) :
    Circuit.ofCodes q (g :: gs) = Circuit.ofCodes q [g] ++ Circuit.ofCodes q gs :=
  Circuit.ofCodes_append [g] gs

private theorem runDM_map_gate {q : ℕ} (gs : List GateCode)
    (σ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    RealChannelStep.runDM q (gs.map RealChannelStep.gate) σ =
      (Circuit.matrix (Circuit.ofCodes q gs) : Matrix _ _ ℂ) * σ *
        (Circuit.matrix (Circuit.ofCodes q gs) : Matrix _ _ ℂ)ᴴ := by
  induction gs generalizing σ with
  | nil => simp [RealChannelStep.runDM, Circuit.ofCodes]
  | cons g gs ih =>
    rw [List.map_cons, RealChannelStep.runDM_cons, ih, ofCodes_cons_eq,
      Circuit.matrix_append, Submonoid.coe_mul, conjTranspose_mul]
    dsimp only [RealChannelStep.applyDM]
    simp only [Matrix.mul_assoc]

private theorem runDM_map_condGate {q c : ℕ} (hc : c < q) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, c ∉ g.qubits) (hcons : gs ≠ [])
    (σ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    RealChannelStep.runDM q (gs.map (RealChannelStep.condGate c)) σ =
      projBitMat q c false * σ * (projBitMat q c false)ᴴ +
        (projBitMat q c true * (Circuit.matrix (Circuit.ofCodes q gs) : Matrix _ _ ℂ)) * σ *
          (projBitMat q c true * (Circuit.matrix (Circuit.ofCodes q gs) : Matrix _ _ ℂ))ᴴ := by
  induction gs generalizing σ with
  | nil => exact absurd rfl hcons
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp [RealChannelStep.runDM, RealChannelStep.applyDM]
    | cons g₂ gs' =>
      have hne : g₂ :: gs' ≠ [] := List.cons_ne_nil _ _
      rw [List.map_cons, RealChannelStep.runDM_cons,
        ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) hne]
      dsimp only [RealChannelStep.applyDM]
      set P0 := projBitMat q c false
      set P1 := projBitMat q c true
      set U1 := (Circuit.matrix (Circuit.ofCodes q [g])).val
      set U2 := (Circuit.matrix (Circuit.ofCodes q (g₂ :: gs'))).val
      have hU12 : (Circuit.matrix (Circuit.ofCodes q (g :: g₂ :: gs'))).val = U2 * U1 := by
        rw [ofCodes_cons_eq, Circuit.matrix_append, Submonoid.coe_mul]
      rw [hU12]
      have hP0_h : P0ᴴ = P0 := projBitMat_conjTranspose q c false
      have hP1_h : P1ᴴ = P1 := projBitMat_conjTranspose q c true
      have hP00 : P0 * P0 = P0 := projBitMat_mul_self q c false
      have hP11 : P1 * P1 = P1 := projBitMat_mul_self q c true
      have hP01 : P0 * P1 = 0 := projBitMat_mul_ne q c (by decide)
      have hP10 : P1 * P0 = 0 := projBitMat_mul_ne q c (by decide)
      have hcomm2 : P1 * U2 = U2 * P1 := by
        refine commute_projBitMat_of_matrix_zero hc _ (fun y x hne' => ?_) true
        refine Circuit.matrix_eq_zero_of_ne (C := Circuit.ofCodes q (g₂ :: gs')) (j := ⟨c, hc⟩)
          (fun pg hpg i => ?_) hne'
        obtain ⟨g', hg', hpg'⟩ := List.mem_filterMap.mp hpg
        exact gateCode_disjoint_wires hpg' hc (hgs g' (List.mem_cons_of_mem _ hg')) i
      have hterm0 : P0 * (P0 * σ * P0ᴴ + P1 * U1 * σ * (P1 * U1)ᴴ) * P0ᴴ = P0 * σ * P0ᴴ := by
        rw [hP0_h, Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, hP1_h]
        have h1 : P0 * (P0 * σ * P0) * P0 = P0 * σ * P0 := by
          simp only [← Matrix.mul_assoc, hP00]; simp only [Matrix.mul_assoc, hP00]
        have h2 : P0 * (P1 * U1 * σ * (U1ᴴ * P1)) * P0 = 0 := by
          simp only [← Matrix.mul_assoc, hP01, Matrix.zero_mul]
        rw [h1, h2, add_zero]
      have hterm1 : (P1 * U2) * (P0 * σ * P0ᴴ + P1 * U1 * σ * (P1 * U1)ᴴ) * (P1 * U2)ᴴ =
          (P1 * (U2 * U1)) * σ * (P1 * (U2 * U1))ᴴ := by
        rw [hP0_h, Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_mul, conjTranspose_mul, hP1_h]
        have h1 : P1 * U2 * (P0 * σ * P0) * (U2ᴴ * P1) = 0 := by
          calc P1 * U2 * (P0 * σ * P0) * (U2ᴴ * P1)
              = U2 * (P1 * P0) * σ * P0 * U2ᴴ * P1 := by
                rw [hcomm2]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hP10, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                Matrix.zero_mul, Matrix.zero_mul]
        have h2 : P1 * U2 * (P1 * U1 * σ * (U1ᴴ * P1)) * (U2ᴴ * P1) =
            P1 * (U2 * U1) * σ * ((U1ᴴ * U2ᴴ) * P1) := by
          have hL : P1 * U2 * (P1 * U1) = P1 * (U2 * U1) := by
            calc P1 * U2 * (P1 * U1) = (P1 * (U2 * P1)) * U1 := by simp only [Matrix.mul_assoc]
              _ = ((P1 * P1) * U2) * U1 := by rw [← hcomm2]; simp only [Matrix.mul_assoc]
              _ = P1 * (U2 * U1) := by rw [hP11]; simp only [Matrix.mul_assoc]
          have hR : (U1ᴴ * P1) * (U2ᴴ * P1) = (U1ᴴ * U2ᴴ) * P1 := by
            have hcomm2_h : P1 * U2ᴴ = U2ᴴ * P1 := by
              have h := congrArg Matrix.conjTranspose hcomm2
              simpa only [conjTranspose_mul, hP1_h] using h.symm
            calc (U1ᴴ * P1) * (U2ᴴ * P1) = U1ᴴ * (P1 * U2ᴴ) * P1 := by
                  simp only [Matrix.mul_assoc]
              _ = U1ᴴ * U2ᴴ * (P1 * P1) := by rw [hcomm2_h]; simp only [Matrix.mul_assoc]
              _ = (U1ᴴ * U2ᴴ) * P1 := by rw [hP11]
          calc P1 * U2 * (P1 * U1 * σ * (U1ᴴ * P1)) * (U2ᴴ * P1)
              = (P1 * U2 * (P1 * U1)) * σ * ((U1ᴴ * P1) * (U2ᴴ * P1)) := by
                simp only [Matrix.mul_assoc]
            _ = P1 * (U2 * U1) * σ * ((U1ᴴ * U2ᴴ) * P1) := by rw [hL, hR]
        rw [h1, zero_add, h2]
      rw [hterm0, hterm1]

private theorem complexProjDM_realSteps {w : ℕ} {op : ChannelOpCode} (hwf : op.WellFormed w)
    (σ : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ) :
    complexProjDM w (RealChannelStep.runDM (w + 1) (op.realSteps w) σ) =
      op.applyDM w (complexProjDM w σ) := by
  set L := realToComplexMat w
  have hconj (K' : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ)
      (K : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (hLK : L * K' = K * L) :
      complexProjDM w (K' * σ * K'ᴴ) = K * complexProjDM w σ * Kᴴ := by
    have hK'h : K'ᴴ * Lᴴ = Lᴴ * Kᴴ := by
      have h := congrArg Matrix.conjTranspose hLK
      simpa only [conjTranspose_mul] using h
    dsimp only [complexProjDM]
    calc L * (K' * σ * K'ᴴ) * Lᴴ
        = (L * K') * σ * (K'ᴴ * Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = (K * L) * σ * (Lᴴ * Kᴴ) := by rw [hLK, hK'h]
      _ = K * (L * σ * Lᴴ) * Kᴴ := by simp only [Matrix.mul_assoc]
  have hadd (σ₁ σ₂ : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ) :
      complexProjDM w (σ₁ + σ₂) = complexProjDM w σ₁ + complexProjDM w σ₂ := by
    simp only [complexProjDM, Matrix.mul_add, Matrix.add_mul]
  cases op with
  | unitary g =>
    simp only [ChannelOpCode.realSteps, runDM_map_gate, ChannelOpCode.applyDM]
    have hsim : (Circuit.ofCodes (w + 1) (PhaseGateCode.realCodes w g)).RealSimulates
        (Circuit.ofPhaseCodes w [g]) := by
      have h := PhaseGateCode.realSimulates_toRealCodes (gs := [g])
        (fun g' hg' => by rwa [List.mem_singleton.mp hg'])
      simpa only [PhaseGateCode.toRealCodes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using h
    exact hconj _ _ (realToComplexMat_mul_of_realSimulates hsim)
  | measure t =>
    simp only [ChannelOpCode.realSteps, RealChannelStep.runDM_cons, RealChannelStep.runDM_nil,
      RealChannelStep.applyDM, ChannelOpCode.applyDM]
    rw [hadd, hconj _ _ (realToComplexMat_mul_projBitMat hwf false),
      hconj _ _ (realToComplexMat_mul_projBitMat hwf true)]
  | reset t =>
    simp only [ChannelOpCode.realSteps, RealChannelStep.runDM_cons, RealChannelStep.runDM_nil,
      RealChannelStep.applyDM, ChannelOpCode.applyDM]
    have hK1 : L * (flipBitMat (w + 1) t * projBitMat (w + 1) t true) =
        (flipBitMat w t * projBitMat w t true) * L := by
      calc L * (flipBitMat (w + 1) t * projBitMat (w + 1) t true)
          = (L * flipBitMat (w + 1) t) * projBitMat (w + 1) t true := by
            simp only [Matrix.mul_assoc]
        _ = flipBitMat w t * (L * projBitMat (w + 1) t true) := by
            rw [realToComplexMat_mul_flipBitMat hwf, Matrix.mul_assoc]
        _ = (flipBitMat w t * projBitMat w t true) * L := by
            rw [realToComplexMat_mul_projBitMat hwf true, Matrix.mul_assoc]
    rw [hadd, hconj _ _ (realToComplexMat_mul_projBitMat hwf false), hconj _ _ hK1]
  | condGate c g =>
    obtain ⟨hc, hg, hnot⟩ := hwf
    have hne : PhaseGateCode.realCodes w g ≠ [] := by
      rcases g with ⟨isP, ⟨inv, t, cs⟩⟩
      cases isP <;> cases inv <;> simp [PhaseGateCode.realCodes, PhaseGateCode.phaseCodes]
    simp only [ChannelOpCode.realSteps]
    rw [runDM_map_condGate (Nat.lt_succ_of_lt hc) _ (not_mem_wires_realCodes hc hnot) hne,
      ChannelOpCode.applyDM, hadd]
    have hsim : (Circuit.ofCodes (w + 1) (PhaseGateCode.realCodes w g)).RealSimulates
        (Circuit.ofPhaseCodes w [g]) := by
      have h := PhaseGateCode.realSimulates_toRealCodes (gs := [g])
        (fun g' hg' => by rwa [List.mem_singleton.mp hg'])
      simpa only [PhaseGateCode.toRealCodes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using h
    set U' := (Circuit.matrix (Circuit.ofCodes (w + 1) (PhaseGateCode.realCodes w g))).val
    set U := (Circuit.matrix (Circuit.ofPhaseCodes w [g])).val
    have hK1 : L * (projBitMat (w + 1) c true * U') = (projBitMat w c true * U) * L := by
      calc L * (projBitMat (w + 1) c true * U')
          = (L * projBitMat (w + 1) c true) * U' := by simp only [Matrix.mul_assoc]
        _ = projBitMat w c true * (L * U') := by
            rw [realToComplexMat_mul_projBitMat hc true, Matrix.mul_assoc]
        _ = (projBitMat w c true * U) * L := by
            rw [realToComplexMat_mul_of_realSimulates hsim, Matrix.mul_assoc]
    rw [hconj _ _ (realToComplexMat_mul_projBitMat hc false), hconj _ _ hK1]

private theorem complexProjDM_runDM_toRealSteps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w)
    (σ : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ) :
    complexProjDM w (RealChannelStep.runDM (w + 1) (ChannelOpCode.toRealSteps w ops) σ) =
      ChannelOpCode.runDM w ops (complexProjDM w σ) := by
  induction ops generalizing σ with
  | nil => simp [ChannelOpCode.toRealSteps]
  | cons op ops ih =>
    have hflat : ChannelOpCode.toRealSteps w (op :: ops) =
        op.realSteps w ++ ChannelOpCode.toRealSteps w ops := List.flatMap_cons
    rw [hflat, RealChannelStep.runDM_append, ChannelOpCode.runDM_cons,
      ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)),
      complexProjDM_realSteps (hwf op List.mem_cons_self)]

/-! ### Real-symmetric preservation for `RealChannelStep` -/

private def IsRealSym {ι : Type*} (σ : Matrix ι ι ℂ) : Prop :=
  (∀ i j, (σ i j).im = 0) ∧ (∀ i j, σ i j = σ j i)

private theorem isRealSym_add {ι : Type*} {σ₁ σ₂ : Matrix ι ι ℂ}
    (h₁ : IsRealSym σ₁) (h₂ : IsRealSym σ₂) : IsRealSym (σ₁ + σ₂) :=
  ⟨fun i j => by simp [h₁.1 i j, h₂.1 i j], fun i j => by simp [h₁.2 i j, h₂.2 i j]⟩

private theorem isRealSym_conj {ι : Type*} [Fintype ι] {K σ : Matrix ι ι ℂ}
    (hK : ∀ i j, (K i j).im = 0) (hσ : IsRealSym σ) : IsRealSym (K * σ * Kᴴ) := by
  have hre (z : ℂ) (hz : z.im = 0) : star z = z := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]; exact hz
  constructor
  · intro i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hre (K j a) (hK j a)]
    simp [Complex.mul_im, hK i b, hσ.1 b a, hK j a]
  · intro i j
    have hKstar (r c : ι) : star (K r c) = K r c := hre (K r c) (hK r c)
    conv_lhs => rw [show σ = σ.transpose from Matrix.ext hσ.2]
    sum_ring [Matrix.mul_apply, conjTranspose_apply, Matrix.transpose_apply, hKstar]

/-- Every single-gate `GateCode` circuit matrix has real entries (zero imaginary part). -/
theorem im_ofCodes_singleton {q : ℕ} (g : GateCode) (y x : Fin q → Bool) :
    (((Circuit.matrix (Circuit.ofCodes q [g]) : Matrix _ _ ℂ) y x)).im = 0 := by
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil]
  rcases hp : GateCode.toPlacedGate? q g with _ | pg
  · simp only [Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply]
    split_ifs <;> simp
  · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply]
    split_ifs
    · exact GateCode.im_toPlacedGate?_gate hp _ _
    · simp

private theorem im_projBitMat (q t : ℕ) (b : Bool) (y x : Fin q → Bool) :
    (projBitMat q t b y x).im = 0 := by
  simp only [projBitMat, diagonal_apply]
  split_ifs <;> simp

private theorem im_flipBitMat (q t : ℕ) (y x : Fin q → Bool) :
    (flipBitMat q t y x).im = 0 := by
  by_cases ht : t < q
  · simp only [flipBitMat, ht, ↓reduceDIte, of_apply]
    split_ifs <;> simp
  · simp only [flipBitMat, ht, ↓reduceDIte, Matrix.one_apply]
    split_ifs <;> simp

private theorem im_mul_of_im_zero {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : ∀ i j, (A i j).im = 0) (hB : ∀ i j, (B i j).im = 0) (i j : ι) :
    ((A * B) i j).im = 0 := by
  simp only [Matrix.mul_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [Complex.mul_im, hA i k, hB k j]

private theorem isRealSym_applyDM_realStep (q : ℕ) (s : RealChannelStep)
    {σ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hσ : IsRealSym σ) :
    IsRealSym (s.applyDM q σ) := by
  cases s with
  | gate g => exact isRealSym_conj (im_ofCodes_singleton g) hσ
  | measure t =>
    exact isRealSym_add (isRealSym_conj (im_projBitMat q t false) hσ)
      (isRealSym_conj (im_projBitMat q t true) hσ)
  | reset t =>
    exact isRealSym_add (isRealSym_conj (im_projBitMat q t false) hσ)
      (isRealSym_conj (im_mul_of_im_zero (im_flipBitMat q t) (im_projBitMat q t true)) hσ)
  | condGate c g =>
    exact isRealSym_add (isRealSym_conj (im_projBitMat q c false) hσ)
      (isRealSym_conj (im_mul_of_im_zero (im_projBitMat q c true) (im_ofCodes_singleton g)) hσ)

private theorem isRealSym_evalDM_realStep (q : ℕ) (steps : List RealChannelStep) :
    IsRealSym (RealChannelStep.evalDM q steps) := by
  have hinit : IsRealSym (pureState (ket (inputState q []))) := by
    constructor
    · intro i j; simp only [pureState_apply, ket_apply]; split_ifs <;> simp
    · intro i j; simp only [pureState_apply, ket_apply]; split_ifs <;> simp
  have hrun : ∀ σ, IsRealSym σ → IsRealSym (RealChannelStep.runDM q steps σ) := by
    induction steps with
    | nil => exact fun _ h => h
    | cons s steps ih => exact fun σ hσ => ih _ (isRealSym_applyDM_realStep q s hσ)
  exact hrun _ hinit

private theorem complexProjDM_diag_of_isRealSym {w : ℕ}
    {σ : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℂ} (hσ : IsRealSym σ)
    (x : Fin w → Bool) :
    complexProjDM w σ x x = σ (Fin.snoc x false) (Fin.snoc x false) +
      σ (Fin.snoc x true) (Fin.snoc x true) := by
  simp only [complexProjDM, Matrix.mul_apply, conjTranspose_apply, realToComplexMat, of_apply,
    sum_bitString_succ, Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hinner (b : Bool) :
        ∑ y : Fin w → Bool,
          ((if y = x then (1 : ℂ) else 0) * σ (Fin.snoc y false) (Fin.snoc x b) +
            (if y = x then Complex.I else 0) * σ (Fin.snoc y true) (Fin.snoc x b)) =
          σ (Fin.snoc x false) (Fin.snoc x b) +
            Complex.I * σ (Fin.snoc x true) (Fin.snoc x b) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hinner false, hinner true, hσ.2 (Fin.snoc x true) (Fin.snoc x false)]
    simp only [star_one, Complex.star_def, Complex.conj_I]
    linear_combination -σ (Fin.snoc x true) (Fin.snoc x true) * Complex.I_sq
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Real-encoding probability preservation**: lowering a well-formed general channel circuit onto
`w + 1` real qubits preserves all measurement probabilities on the original `w` qubits
identically. -/
theorem ChannelOpCode.onesProb_toRealSteps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) {S : List ℕ} (hS : ∀ j ∈ S, j < w) :
    RealChannelStep.onesProb (w + 1) (ChannelOpCode.toRealSteps w ops) S =
      ChannelOpCode.onesProb w ops S := by
  have heval : complexProjDM w (RealChannelStep.evalDM (w + 1) (ChannelOpCode.toRealSteps w ops)) =
      ChannelOpCode.evalDM w ops := by
    rw [RealChannelStep.evalDM, complexProjDM_runDM_toRealSteps hwf,
      inputState_succ (by simp : ([] : List Bool).length ≤ w),
      complexProjDM_pureState_ket_snoc_false, ChannelOpCode.evalDM, ChannelOpCode.evalDMOn]
  have hsym := isRealSym_evalDM_realStep (w + 1) (ChannelOpCode.toRealSteps w ops)
  rw [RealChannelStep.onesProb, ChannelOpCode.onesProb, ← heval, onesAt_succ hS,
    Finset.sum_filter, sum_bitString_succ]
  congr 1
  simp only [Fin.init_snoc]
  have hrew : ∀ x : Fin w → Bool,
      (if x ∈ onesAt w S then
        RealChannelStep.evalDM (w + 1) (ChannelOpCode.toRealSteps w ops)
          (Fin.snoc x false) (Fin.snoc x false) else 0) +
      (if x ∈ onesAt w S then
        RealChannelStep.evalDM (w + 1) (ChannelOpCode.toRealSteps w ops)
          (Fin.snoc x true) (Fin.snoc x true) else 0) =
      if x ∈ onesAt w S then
        complexProjDM w (RealChannelStep.evalDM (w + 1) (ChannelOpCode.toRealSteps w ops)) x x
      else 0 := fun x => by
    split_ifs with hx
    · exact (complexProjDM_diag_of_isRealSym hsym x).symm
    · simp
  simp_rw [hrew]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Real-encoding acceptance-probability preservation** for general channel circuits. -/
theorem ChannelOpCode.acceptProb_toRealSteps {w : ℕ} {ops : List ChannelOpCode}
    (hwf : ∀ op ∈ ops, op.WellFormed w) (hw : 0 < w) :
    RealChannelStep.acceptProb (w + 1) (ChannelOpCode.toRealSteps w ops) =
      ChannelOpCode.acceptProb w ops :=
  onesProb_toRealSteps hwf (by simpa using hw)

end Cslib.Quantum
