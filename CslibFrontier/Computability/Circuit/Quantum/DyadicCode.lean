/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum circuits with dyadic rotation and controlled-phase gates

This module is an intermediate step toward `#1213` (Regev's quantum lattice-reduction pipeline),
extending `Cslib.Quantum.PhaseGateCode`
(`CslibFrontier/Computability/Circuit/Quantum/PhaseCode.lean`) with single-qubit dyadic axis
rotations `R_z(2π · num / 2^logDen)`, `R_y(2π · num / 2^logDen)` (using
`Cslib.Quantum.Synthesis.rotZ` and `Cslib.Quantum.Synthesis.rotY` from
`CslibFrontier/Computability/Circuit/Quantum/Synthesis/EulerSU2.lean`) and two-qubit controlled
dyadic phase gates `Λ(diag(1, exp(2πi · num / 2^logDen)))` (using `Cslib.Quantum.Gate.controlled`
from `CslibFrontier/Computability/Circuit/Quantum/PhaseGates.lean`).

Dyadic gate codes (`Cslib.Quantum.DyadicGateCode`) provide the unbounded-precision dyadic gate
representation used downstream by exact QFT circuits
(`CslibFrontier/Computability/Circuit/Quantum/QFT.lean`) and state-preparation subroutines toward
`#1213`. Wire indices and precision exponents `logDen` are encoded in unary (`encUnary`), while
rotation numerators `num` are encoded in binary sign-magnitude form (`encIntBin`), so arbitrary
`logDen`-bit dyadic angles have polynomial description length.

**Scope.** This module defines exact unitary semantics, wire shifting, exact circuit inversion, and
polynomial-time code encodings over the unbounded-precision dyadic gate set `DyadicGateCode`. It
does not compile or approximate dyadic rotations into a finite universal gate set (such as
`{H, NOT, CNOT, Toffoli}` or `Clifford + T`), and it is not a registered cited result in
`CslibFrontierResults/`.

## Main definitions

* `Cslib.Quantum.dyadicAngle`: the dyadic angle `2π · num / 2^logDen`.
* `Cslib.Quantum.Gate.phase`: the single-qubit phase gate `P(θ) = diag(1, exp(i θ))`.
* `Cslib.Quantum.DyadicGateCode`: gate codes extending `PhaseGateCode` with `rotZ`, `rotY`, and
  `ctrlPhase`.
* `Cslib.Quantum.encDyadicGateCode`: polynomial-time inductive encoding via `enc_inductive`.
* `Cslib.Quantum.DyadicGateCode.WellFormed`, `Cslib.Quantum.DyadicGateCode.toPlacedGate?`,
  `Cslib.Quantum.DyadicGateCode.toPlacedGate`, `Cslib.Quantum.Circuit.ofDyadicCodes`:
  well-formedness and exact unitary semantics.
* `Cslib.Quantum.DyadicGateCode.shift`: register-block wire shifting.
* `Cslib.Quantum.DyadicGateCode.reverse`: exact circuit reversal and gate inversion.

## Main results

* `Cslib.Quantum.DyadicGateCode.isSome_toPlacedGate?_iff`: well-formedness characterizes valid
  codes.
* `Cslib.Quantum.Circuit.ofDyadicCodes_map_base`: embedding `PhaseGateCode` preserves decoded
  circuits (and hence `Circuit.matrix`).
* `Cslib.Quantum.Circuit.ofDyadicCodes_map_shift`: shifted dyadic codes act on a register block.
* `Cslib.Quantum.Circuit.matrix_ofDyadicCodes_reverse`: reversing and inverting a dyadic gate list
  produces the exact inverse unitary.
* `Cslib.Quantum.DyadicGateCode.computableInPolyTime_shift`,
  `Cslib.Quantum.DyadicGateCode.computableInPolyTime_reverse`: shifting and reversal run in
  polynomial time.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Turing.MultiTapeTM

variable {m N : ℕ}

/-! ### Dyadic angles and parameterized phase gates -/

/-- The dyadic angle `2π · num / 2^logDen` in radians. -/
@[expose] noncomputable def dyadicAngle (num : ℤ) (logDen : ℕ) : ℝ :=
  2 * Real.pi * (num : ℝ) / (2 : ℝ) ^ logDen

@[simp] theorem dyadicAngle_neg (num : ℤ) (logDen : ℕ) :
    dyadicAngle (-num) logDen = -dyadicAngle num logDen := by
  simp only [dyadicAngle, Int.cast_neg]
  ring

namespace Gate

/-- Single-qubit phase gate `P(θ) = diag(1, exp(i θ))`. -/
noncomputable def phase (θ : ℝ) : Gate 1 :=
  ⟨diagonal fun x => if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1 with x : 1
    by_cases h : x 0 = true
    · simp only [Pi.star_apply, h, ↓reduceIte, Complex.star_def, ← Complex.exp_conj,
        ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h0, Complex.exp_zero]
    · simp [h]⟩

@[simp] theorem phase_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phase θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  by_cases h : y = x <;> simp [phase, h]

private theorem star_phase (θ : ℝ) : star (phase θ) = phase (-θ) := by
  apply Subtype.ext
  change star (diagonal _) = diagonal _
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1 with x : 1
  cases hx : x 0
  · simp [hx]
  · simp only [Pi.star_apply, hx, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    congr 1
    ring

private theorem inv_phase (θ : ℝ) : (phase θ)⁻¹ = phase (-θ) := by
  rw [← star_phase]
  exact eq_inv_of_mul_eq_one_left (Unitary.star_mul_self _)

private theorem star_controlled (V : Gate 1) : star (controlled V) = controlled (star V) := by
  apply Subtype.ext
  ext y x
  change star ((controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) x y) =
    (controlled (star V) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x
  rw [controlled_apply, controlled_apply]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0, ite_eq_left h0.symm, h0]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : y 1 = x 1
      · simp [h1]
      · simp [h1, Ne.symm h1]
    · simp only [↓reduceIte]
      rfl
  · simp [h0, Ne.symm h0]

private theorem inv_controlled (V : Gate 1) : (controlled V)⁻¹ = controlled V⁻¹ := by
  have hstar : (controlled V)⁻¹ = star (controlled V) :=
    (eq_inv_of_mul_eq_one_left (Unitary.star_mul_self _)).symm
  have hV : V⁻¹ = star V := (eq_inv_of_mul_eq_one_left (Unitary.star_mul_self _)).symm
  rw [hstar, hV, star_controlled]

private theorem controlled_phase_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (controlled (phase θ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        (if x 0 && x 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1)
      else 0 := by
  have hfin2 : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  have hfin1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [controlled_apply, if_congr hfin2 rfl rfl]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte, true_and]
    cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    · simp only [↓reduceIte, Bool.true_and, phase_apply, if_congr hfin1 rfl rfl]
  · simp [h0]

private theorem inv_controlled_phase (θ : ℝ) :
    (controlled (phase θ))⁻¹ = controlled (phase (-θ)) := by
  rw [inv_controlled, inv_phase]

private theorem inv_ofInvolutive {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) : (ofInvolutive f hf)⁻¹ = ofInvolutive f hf := by
  rw [ofInvolutive, ofPerm_inv, hf.toPerm_symm]

private theorem inv_hadamard : hadamard⁻¹ = hadamard :=
  (eq_inv_of_mul_eq_one_left hadamard_mul_self).symm

end Gate

/-! ### Dyadic gate codes -/

/-- A **dyadic gate code** extending `Cslib.Quantum.PhaseGateCode` with single-qubit dyadic
`Z`/`Y` rotations and two-qubit controlled dyadic phase gates:
* `base c`: an existing `PhaseGateCode` (`H`, `X`, `CNOT`, `Toffoli`, `S`, `Λ(S)`, and inverses);
* `rotZ t num logDen`: `R_z(2π · num / 2^logDen)` on qubit `t`;
* `rotY t num logDen`: `R_y(2π · num / 2^logDen)` on qubit `t`;
* `ctrlPhase c t num logDen`: controlled phase `Λ(diag(1, exp(2πi · num / 2^logDen)))` with
  control qubit `c` and target qubit `t`. -/
inductive DyadicGateCode where
  /-- An ordinary Hadamard, classical reversible, or `±i` controlled phase gate code. -/
  | base (code : PhaseGateCode)
  /-- Single-qubit `Z`-rotation `rotZ (2π · num / 2^logDen)` on qubit `target`. -/
  | rotZ (target : ℕ) (num : ℤ) (logDen : ℕ)
  /-- Single-qubit `Y`-rotation `rotY (2π · num / 2^logDen)` on qubit `target`. -/
  | rotY (target : ℕ) (num : ℤ) (logDen : ℕ)
  /-- Controlled dyadic phase gate `Λ(diag(1, exp(2πi · num / 2^logDen)))` on `control, target`. -/
  | ctrlPhase (control target : ℕ) (num : ℤ) (logDen : ℕ)
  deriving @[expose] DecidableEq

/-- Framing encoding of `DyadicGateCode` via `enc_inductive`.

**Bit layout.** Values are mapped to a right-nested `encSum` constructor tag followed by the
right-nested framed `encProd` of their fields:
* `base code`: tag `[false]`, payload `encPhaseGateCode code`;
* `rotZ target num logDen`: tag `[true, false]`, payload
  `(encUnary target, encIntBin num, encUnary logDen)`;
* `rotY target num logDen`: tag `[true, true, false]`, payload
  `(encUnary target, encIntBin num, encUnary logDen)`;
* `ctrlPhase control target num logDen`: tag `[true, true, true]`, payload
  `(encUnary control, encUnary target, encIntBin num, encUnary logDen)`.

Wire indices and precision exponents `logDen` use `encUnary`, while rotation numerators `num` use
binary sign-magnitude `encIntBin` so arbitrary `logDen`-bit dyadic angles have polynomial
description length. -/
enc_inductive encDyadicGateCode : DyadicGateCode where
  | base : encPhaseGateCode
  | rotZ : encUnary, encIntBin, encUnary
  | rotY : encUnary, encIntBin, encUnary
  | ctrlPhase : encUnary, encUnary, encIntBin, encUnary

attribute [nolint defsWithUnderscore] encDyadicGateCode_toSum encDyadicGateCode_elim

namespace DyadicGateCode

/-- A dyadic gate code is **well formed** on `m` qubits when its wires are distinct and below `m`
(and any embedded `PhaseGateCode` is well formed on `m`). -/
@[expose] def WellFormed (m : ℕ) : DyadicGateCode → Prop
  | .base c => c.WellFormed m
  | .rotZ t _ _ => t < m
  | .rotY t _ _ => t < m
  | .ctrlPhase c t _ _ => c < m ∧ t < m ∧ c ≠ t

instance (m : ℕ) : DecidablePred (WellFormed m)
  | .base c => inferInstanceAs (Decidable (c.WellFormed m))
  | .rotZ t _ _ => inferInstanceAs (Decidable (t < m))
  | .rotY t _ _ => inferInstanceAs (Decidable (t < m))
  | .ctrlPhase c t _ _ => inferInstanceAs (Decidable (c < m ∧ t < m ∧ c ≠ t))

/-- The placed gate denoted by a dyadic gate code on `m` qubits, or `none` if ill formed. -/
@[expose] noncomputable def toPlacedGate? (m : ℕ) : DyadicGateCode → Option (PlacedGate m)
  | .base c => PhaseGateCode.toPlacedGate? m c
  | .rotZ t num logDen =>
    if h : t < m then
      some ⟨1, Synthesis.rotZ (dyadicAngle num logDen), wire1 ⟨t, h⟩⟩
    else none
  | .rotY t num logDen =>
    if h : t < m then
      some ⟨1, Synthesis.rotY (dyadicAngle num logDen), wire1 ⟨t, h⟩⟩
    else none
  | .ctrlPhase c t num logDen =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      some ⟨2, Gate.controlled (Gate.phase (dyadicAngle num logDen)),
        wire2 ⟨c, h.1⟩ ⟨t, h.2.1⟩ (by simp [Fin.ext_iff, h.2.2])⟩
    else none

/-- **Exactly the well-formed dyadic gate codes denote placed gates.** -/
theorem isSome_toPlacedGate?_iff {g : DyadicGateCode} :
    (toPlacedGate? m g).isSome ↔ WellFormed m g := by
  cases g with
  | base c => exact PhaseGateCode.isSome_toPlacedGate?_iff
  | rotZ t num logDen => by_cases h : t < m <;> simp [toPlacedGate?, WellFormed, h]
  | rotY t num logDen => by_cases h : t < m <;> simp [toPlacedGate?, WellFormed, h]
  | ctrlPhase c t num logDen =>
    by_cases h : c < m ∧ t < m ∧ c ≠ t <;> simp [toPlacedGate?, WellFormed, h]

/-- The placed gate denoted by a well-formed dyadic gate code on `m` qubits. -/
@[expose] noncomputable def toPlacedGate (m : ℕ) (g : DyadicGateCode) (hg : g.WellFormed m) :
    PlacedGate m :=
  (toPlacedGate? m g).get (isSome_toPlacedGate?_iff.mpr hg)

theorem toPlacedGate?_eq_some_toPlacedGate {g : DyadicGateCode} (hg : g.WellFormed m) :
    toPlacedGate? m g = some (toPlacedGate m g hg) := by
  simp [toPlacedGate]

/-- Matrix entries of a placed controlled dyadic phase gate: it multiplies `|x⟩` by
`exp(2πi · num / 2^logDen)` when both `control` and `target` qubits are `true`. -/
theorem matrix_toPlacedGate_ctrlPhase {c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hg : WellFormed m (.ctrlPhase c t num logDen)) (y x : Fin m → Bool) :
    ((toPlacedGate m (.ctrlPhase c t num logDen) hg).matrix : Matrix _ _ ℂ) y x =
      if y = x then
        if x ⟨c, hg.1⟩ && x ⟨t, hg.2.1⟩ then
          Complex.exp (Complex.I * (dyadicAngle num logDen : ℂ))
        else 1
      else 0 := by
  have hpg : toPlacedGate m (.ctrlPhase c t num logDen) hg =
      ⟨2, Gate.controlled (Gate.phase (dyadicAngle num logDen)),
        wire2 ⟨c, hg.1⟩ ⟨t, hg.2.1⟩ (by simp [Fin.ext_iff, hg.2.2])⟩ := by
    simp [toPlacedGate, toPlacedGate?]
  rw [hpg, PlacedGate.matrix_apply, Gate.controlled_phase_apply]
  set w : Fin 2 ↪ Fin m := wire2 ⟨c, hg.1⟩ ⟨t, hg.2.1⟩ (by simp [Fin.ext_iff, hg.2.2])
  have hw0 : w 0 = ⟨c, hg.1⟩ := rfl
  have hw1 : w 1 = ⟨t, hg.2.1⟩ := rfl
  by_cases hyx : y = x
  · subst hyx
    simp [hw0, hw1]
  · rw [ite_eq_right hyx]
    by_cases h₁ : ∀ j, (¬∃ i, w i = j) → y j = x j
    · rw [ite_eq_left h₁]
      have hne : y ∘ w ≠ x ∘ w := by
        intro h₂
        apply hyx
        funext j
        by_cases hj : ∃ i, w i = j
        · obtain ⟨i, rfl⟩ := hj
          exact congrFun h₂ i
        · exact h₁ j hj
      exact ite_eq_right hne
    · exact ite_eq_right h₁

/-- A controlled dyadic phase gate acts diagonally on basis states. -/
theorem eval_toPlacedGate_ctrlPhase_ket {c t : ℕ} {num : ℤ} {logDen : ℕ}
    (hg : WellFormed m (.ctrlPhase c t num logDen)) (x : Fin m → Bool) :
    (toPlacedGate m (.ctrlPhase c t num logDen) hg).eval (ket x) =
      (if x ⟨c, hg.1⟩ && x ⟨t, hg.2.1⟩ then
        Complex.exp (Complex.I * (dyadicAngle num logDen : ℂ))
      else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, matrix_toPlacedGate_ctrlPhase hg, WithLp.ofLp_smul,
    Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases h : y = x <;> simp [h]

/-! ### Shifting wires -/

/-- Shift every qubit wire index of a dyadic gate code up by `offset`. -/
@[expose] def shift (offset : ℕ) : DyadicGateCode → DyadicGateCode
  | .base c => .base (c.relabel (· + offset))
  | .rotZ t num logDen => .rotZ (t + offset) num logDen
  | .rotY t num logDen => .rotY (t + offset) num logDen
  | .ctrlPhase c t num logDen => .ctrlPhase (c + offset) (t + offset) num logDen

@[simp] theorem shift_zero (g : DyadicGateCode) : g.shift 0 = g := by
  cases g with
  | base c =>
    rcases c with ⟨p, g'⟩
    simp [shift, PhaseGateCode.relabel, GateCode.relabel]
  | rotZ _ _ _ => rfl
  | rotY _ _ _ => rfl
  | ctrlPhase _ _ _ _ => rfl

/-- Shifting a well-formed dyadic gate code by `offset` stays well formed on any register of width
at least `offset + m`. -/
theorem WellFormed.shift {offset : ℕ} (h : offset + m ≤ N) {g : DyadicGateCode}
    (hg : WellFormed m g) : WellFormed N (g.shift offset) := by
  cases g with
  | base c =>
    rcases c with ⟨_ | _, g'⟩
    · exact GateCode.WellFormed.shift h hg
    · obtain ⟨hlen, hnd, hlt⟩ := hg
      refine ⟨by simpa [DyadicGateCode.shift, PhaseGateCode.relabel,
          GateCode.relabel] using hlen, ?_, ?_⟩
      · simpa [DyadicGateCode.shift, PhaseGateCode.relabel, GateCode.relabel,
          List.map_cons] using hnd.map (f := (· + offset)) fun _ _ hab => Nat.add_right_cancel hab
      · intro i hi
        simp only [List.mem_cons, List.mem_map] at hi
        rcases hi with rfl | ⟨q, hq, rfl⟩
        · have := hlt g'.target List.mem_cons_self
          omega
        · have := hlt q (List.mem_cons_of_mem _ hq)
          omega
  | rotZ t num logDen =>
    dsimp only [WellFormed] at hg
    dsimp only [DyadicGateCode.shift, WellFormed]
    omega
  | rotY t num logDen =>
    dsimp only [WellFormed] at hg
    dsimp only [DyadicGateCode.shift, WellFormed]
    omega
  | ctrlPhase c t num logDen =>
    dsimp only [WellFormed] at hg
    dsimp only [DyadicGateCode.shift, WellFormed]
    omega

private theorem toPlacedGate?_shift {offset : ℕ} (h : offset + m ≤ N) {g : DyadicGateCode}
    (hg : WellFormed m g) :
    toPlacedGate? N (g.shift offset) =
      (toPlacedGate? m g).map (PlacedGate.mapWires (blockEmb offset h)) := by
  cases g with
  | base c =>
    exact PhaseGateCode.toPlacedGate?_relabel (blockEmb offset h) (· + offset) (fun _ => rfl) hg
  | rotZ t num logDen =>
    have ht : t < m := hg
    have ht' : t + offset < N := by omega
    simp only [shift, toPlacedGate?, ht, ht', ↓reduceDIte, Option.map_some, Option.some.injEq,
      PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => rfl
  | rotY t num logDen =>
    have ht : t < m := hg
    have ht' : t + offset < N := by omega
    simp only [shift, toPlacedGate?, ht, ht', ↓reduceDIte, Option.map_some, Option.some.injEq,
      PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun _ => rfl
  | ctrlPhase c t num logDen =>
    obtain ⟨hc, ht, hne⟩ := hg
    have h' : c + offset < N ∧ t + offset < N ∧ c + offset ≠ t + offset := by omega
    simp only [shift, toPlacedGate?, dite_eq_left (⟨hc, ht, hne⟩ : c < m ∧ t < m ∧ c ≠ t),
      dite_eq_left h', Option.map_some, Option.some.injEq, PlacedGate.mapWires, PlacedGate.mk.injEq,
      heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => by fin_cases i <;> rfl

/-! ### Exact circuit inversion -/

private def inv : DyadicGateCode → DyadicGateCode
  | .base c =>
    .base (if c.isPhase then ⟨true, ⟨!c.gate.isHadamard, c.gate.target, c.gate.controls⟩⟩ else c)
  | .rotZ t num logDen => .rotZ t (-num) logDen
  | .rotY t num logDen => .rotY t (-num) logDen
  | .ctrlPhase c t num logDen => .ctrlPhase c t (-num) logDen

private theorem wellFormed_inv_iff {g : DyadicGateCode} :
    WellFormed m g.inv ↔ WellFormed m g := by
  cases g with
  | base c =>
    rcases c with ⟨_ | _, ⟨h, t, cs⟩⟩ <;> simp [inv, WellFormed, PhaseGateCode.WellFormed]
  | rotZ _ _ _ => rfl
  | rotY _ _ _ => rfl
  | ctrlPhase _ _ _ _ => rfl

/-- Reverse a dyadic gate list and invert every gate, yielding the exact inverse circuit. -/
def reverse (gs : List DyadicGateCode) : List DyadicGateCode :=
  gs.reverse.map inv

@[simp] theorem length_reverse (gs : List DyadicGateCode) : (reverse gs).length = gs.length := by
  simp [reverse]

theorem wellFormed_reverse_iff {gs : List DyadicGateCode} :
    (∀ g ∈ reverse gs, g.WellFormed m) ↔ ∀ g ∈ gs, g.WellFormed m := by
  simp [reverse, wellFormed_inv_iff]

end DyadicGateCode

/-! ### Decoding dyadic circuits -/

/-- The circuit on `m` qubits denoted by a list of dyadic gate codes, applied first to last.
Ill-formed codes are skipped. -/
@[expose] noncomputable def Circuit.ofDyadicCodes (m : ℕ) (gs : List DyadicGateCode) : Circuit m :=
  gs.filterMap (DyadicGateCode.toPlacedGate? m)

theorem Circuit.ofDyadicCodes_cons (g : DyadicGateCode) (gs : List DyadicGateCode) :
    Circuit.ofDyadicCodes m (g :: gs) =
      Circuit.ofDyadicCodes m [g] ++ Circuit.ofDyadicCodes m gs :=
  List.filterMap_append (l := [g]) (l' := gs)

@[simp] theorem Circuit.ofDyadicCodes_singleton {g : DyadicGateCode} (hg : g.WellFormed m) :
    Circuit.ofDyadicCodes m [g] = [g.toPlacedGate m hg] := by
  simp [Circuit.ofDyadicCodes, DyadicGateCode.toPlacedGate?_eq_some_toPlacedGate hg]

theorem Circuit.ofDyadicCodes_append (gs hs : List DyadicGateCode) :
    Circuit.ofDyadicCodes m (gs ++ hs) =
      Circuit.ofDyadicCodes m gs ++ Circuit.ofDyadicCodes m hs :=
  List.filterMap_append

theorem Circuit.ofDyadicCodes_flatMap {β : Type*} (l : List β) (f : β → List DyadicGateCode) :
    Circuit.ofDyadicCodes m (l.flatMap f) = l.flatMap fun b => Circuit.ofDyadicCodes m (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.flatMap_cons, Circuit.ofDyadicCodes_append, ih]

/-- Embedding `PhaseGateCode` into `DyadicGateCode` via `.base` yields the identical circuit (and
hence identical `Circuit.matrix`). -/
theorem Circuit.ofDyadicCodes_map_base (gs : List PhaseGateCode) :
    Circuit.ofDyadicCodes m (gs.map DyadicGateCode.base) = Circuit.ofPhaseCodes m gs := by
  simp only [Circuit.ofDyadicCodes, Circuit.ofPhaseCodes, List.filterMap_map]
  rfl

/-- Embedding `GateCode` into `DyadicGateCode` yields the identical circuit. -/
theorem Circuit.ofDyadicCodes_map_gateCode (gs : List GateCode) :
    Circuit.ofDyadicCodes m (gs.map fun g => DyadicGateCode.base ⟨false, g⟩) =
      Circuit.ofCodes m gs := by
  simp only [Circuit.ofDyadicCodes, Circuit.ofCodes, List.filterMap_map]
  rfl

/-- **Shifted dyadic gate codes denote the circuit on a register block**: shifting a well-formed
dyadic circuit by `offset` runs it on qubits `offset, …, offset + m - 1`. -/
theorem Circuit.ofDyadicCodes_map_shift {offset : ℕ} (h : offset + m ≤ N)
    {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m) :
    Circuit.ofDyadicCodes N (gs.map (DyadicGateCode.shift offset)) =
      (Circuit.ofDyadicCodes m gs).mapWires (blockEmb offset h) := by
  simp only [Circuit.ofDyadicCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr rfl fun g hg => DyadicGateCode.toPlacedGate?_shift h (hgs g hg)

private theorem matrix_ctrlPhase_not_inv (inv : Bool) {k : ℕ} (e : Fin k ↪ Fin m) :
    (PlacedGate.ctrlPhase (!inv) e).matrix = ((PlacedGate.ctrlPhase inv e).matrix)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Subtype.ext ?_)
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply]
  simp only [PlacedGate.ctrlPhase_matrix_apply, ite_mul, zero_mul]
  by_cases hyx : y = x
  · subst hyx
    by_cases h : ∀ i, y (e i) = true <;> cases inv <;> simp [h]
  · simp [hyx]

private theorem matrix_toPlacedGate?_gateCode_self_inv (g : GateCode) (p : PlacedGate m)
    (hp : GateCode.toPlacedGate? m g = some p) : p.matrix = p.matrix⁻¹ := by
  have hplace {k : ℕ} {U : Gate k} (hU : U⁻¹ = U) (w : Fin k ↪ Fin m) :
      (⟨k, U, w⟩ : PlacedGate m).matrix = (⟨k, U, w⟩ : PlacedGate m).matrix⁻¹ := by
    rw [PlacedGate.matrix, ← map_inv (place w) U, hU]
  match g, hp with
  | ⟨false, _, []⟩, hp | ⟨false, _, [_]⟩, hp | ⟨false, _, [_, _]⟩, hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact hplace (Gate.inv_ofInvolutive _ _) _
  | ⟨true, _, []⟩, hp =>
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hp
    exact hplace Gate.inv_hadamard _
  | ⟨false, _, _ :: _ :: _ :: _⟩, hp | ⟨true, _, _ :: _⟩, hp =>
    simp [GateCode.toPlacedGate?] at hp

private theorem matrix_ofDyadicCodes_singleton_inv (g : DyadicGateCode) :
    Circuit.matrix (Circuit.ofDyadicCodes m [g.inv]) =
      (Circuit.matrix (Circuit.ofDyadicCodes m [g]))⁻¹ := by
  by_cases hg : g.WellFormed m
  · have hgi : g.inv.WellFormed m := DyadicGateCode.wellFormed_inv_iff.mpr hg
    simp only [Circuit.ofDyadicCodes, List.filterMap_cons, List.filterMap_nil,
      DyadicGateCode.toPlacedGate?_eq_some_toPlacedGate hg,
      DyadicGateCode.toPlacedGate?_eq_some_toPlacedGate hgi,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    cases g with
    | base c =>
      rcases c with ⟨_ | _, g'⟩
      · exact matrix_toPlacedGate?_gateCode_self_inv g' _
          (DyadicGateCode.toPlacedGate?_eq_some_toPlacedGate hg)
      · rcases g' with ⟨inv, t, _ | ⟨c₁, _ | _⟩⟩
        · have ht : t < m := hg.2.2 t List.mem_cons_self
          simp only [DyadicGateCode.inv, ↓reduceIte, DyadicGateCode.toPlacedGate,
            DyadicGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, ht, ↓reduceDIte,
            Option.get_some]
          exact matrix_ctrlPhase_not_inv inv _
        · have hc₁ : c₁ < m := hg.2.2 c₁ (by simp)
          have ht : t < m := hg.2.2 t (by simp)
          have hne : c₁ ≠ t := fun h => (List.nodup_cons.mp hg.2.1).1 (by simp [h])
          simp only [DyadicGateCode.inv, ↓reduceIte, DyadicGateCode.toPlacedGate,
            DyadicGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?,
            dite_eq_left (⟨hc₁, ht, hne⟩ : c₁ < m ∧ t < m ∧ c₁ ≠ t), Option.get_some]
          exact matrix_ctrlPhase_not_inv inv _
        · exact absurd hg.1 (by simp)
    | rotZ t _ _ =>
      simp only [DyadicGateCode.inv, DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?,
        dite_eq_left (show t < m from hg), Option.get_some]
      simp [PlacedGate.matrix, Synthesis.rotZ_eq_rotAxis, Synthesis.rotAxis_neg]
    | rotY t _ _ =>
      simp only [DyadicGateCode.inv, DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?,
        dite_eq_left (show t < m from hg), Option.get_some]
      simp [PlacedGate.matrix, Synthesis.rotY_eq_rotAxis, Synthesis.rotAxis_neg]
    | ctrlPhase c t _ _ =>
      simp only [DyadicGateCode.inv, DyadicGateCode.toPlacedGate, DyadicGateCode.toPlacedGate?,
        dite_eq_left (show c < m ∧ t < m ∧ c ≠ t from hg), Option.get_some]
      simp [PlacedGate.matrix, ← Gate.inv_controlled_phase]
  · have h1 : DyadicGateCode.toPlacedGate? m g = none :=
      Option.not_isSome_iff_eq_none.mp (mt DyadicGateCode.isSome_toPlacedGate?_iff.mp hg)
    have h2 : DyadicGateCode.toPlacedGate? m g.inv = none :=
      Option.not_isSome_iff_eq_none.mp
        (mt DyadicGateCode.isSome_toPlacedGate?_iff.mp (mt DyadicGateCode.wellFormed_inv_iff.mp hg))
    simp [Circuit.ofDyadicCodes, h1, h2]

/-- **Exact circuit inversion**: reversing and inverting a dyadic gate list produces the exact
inverse unitary of the decoded circuit. -/
theorem Circuit.matrix_ofDyadicCodes_reverse (gs : List DyadicGateCode) :
    Circuit.matrix (Circuit.ofDyadicCodes m (DyadicGateCode.reverse gs)) =
      (Circuit.matrix (Circuit.ofDyadicCodes m gs))⁻¹ := by
  induction gs with
  | nil => simp [DyadicGateCode.reverse, Circuit.ofDyadicCodes]
  | cons g gs ih =>
    rw [DyadicGateCode.reverse, List.reverse_cons, List.map_append, List.map_singleton,
      Circuit.ofDyadicCodes_append, Circuit.matrix_append, ← DyadicGateCode.reverse, ih,
      Circuit.ofDyadicCodes_cons g gs, Circuit.matrix_append, _root_.mul_inv_rev,
      matrix_ofDyadicCodes_singleton_inv]

/-! ### Polynomial-time operations on dyadic gate codes -/

namespace DyadicGateCode

private theorem computableInPolyTime_shift_pair :
    ComputableInPolyTime (fun p : ℕ × DyadicGateCode => p.2.shift p.1)
      (encProd encUnary encDyadicGateCode) encDyadicGateCode := by
  have hbase : ComputableInPolyTime
      (fun p : ℕ × PhaseGateCode => DyadicGateCode.base (p.2.relabel (· + p.1)))
      (encProd encUnary encPhaseGateCode) encDyadicGateCode := by
    simp only [PhaseGateCode.relabel, GateCode.relabel]
    fun_prop
  have hrotZ : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℤ × ℕ) => DyadicGateCode.rotZ (p.2.1 + p.1) p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
    fun_prop
  have hrotY : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℤ × ℕ) => DyadicGateCode.rotY (p.2.1 + p.1) p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
    fun_prop
  have hctrl : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ × ℤ × ℕ) =>
        DyadicGateCode.ctrlPhase (p.2.1 + p.1) (p.2.2.1 + p.1) p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      encDyadicGateCode := by
    fun_prop
  have helim := encDyadicGateCode_elim_polyTime hbase hrotZ hrotY hctrl
  refine helim.of_enc_eq fun ⟨o, g⟩ => congrArg encDyadicGateCode ?_
  cases g <;> rfl

/-- Shifting a computed dyadic gate code by a computed unary offset runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shift {γ : Type} {enc : γ ↪ List Bool}
    {offset : γ → ℕ} {g : γ → DyadicGateCode}
    (hoffset : ComputableInPolyTime offset enc encUnary)
    (hg : ComputableInPolyTime g enc encDyadicGateCode) :
    ComputableInPolyTime (fun x => (g x).shift (offset x)) enc encDyadicGateCode :=
  computableInPolyTime_shift_pair.comp (hoffset.prod hg)

private theorem computableInPolyTime_inv :
    ComputableInPolyTime DyadicGateCode.inv encDyadicGateCode encDyadicGateCode := by
  have hbase : ComputableInPolyTime
      (fun p : Unit × PhaseGateCode =>
        DyadicGateCode.base (if p.2.isPhase then
          ⟨true, ⟨!p.2.gate.isHadamard, p.2.gate.target, p.2.gate.controls⟩⟩ else p.2))
      (encProd encUnit encPhaseGateCode) encDyadicGateCode := by
    fun_prop
  have hrotZ : ComputableInPolyTime
      (fun p : Unit × (ℕ × ℤ × ℕ) => DyadicGateCode.rotZ p.2.1 (-p.2.2.1) p.2.2.2)
      (encProd encUnit (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
    fun_prop
  have hrotY : ComputableInPolyTime
      (fun p : Unit × (ℕ × ℤ × ℕ) => DyadicGateCode.rotY p.2.1 (-p.2.2.1) p.2.2.2)
      (encProd encUnit (encProd encUnary (encProd encIntBin encUnary))) encDyadicGateCode := by
    fun_prop
  have hctrl : ComputableInPolyTime
      (fun p : Unit × (ℕ × ℕ × ℤ × ℕ) =>
        DyadicGateCode.ctrlPhase p.2.1 p.2.2.1 (-p.2.2.2.1) p.2.2.2.2)
      (encProd encUnit (encProd encUnary (encProd encUnary (encProd encIntBin encUnary))))
      encDyadicGateCode := by
    fun_prop
  have helim := (encDyadicGateCode_elim_polyTime hbase hrotZ hrotY hctrl).comp
    ((ComputableInPolyTime.const (encIn := encDyadicGateCode) (encOut := encUnit) ()).prod
      ComputableInPolyTime.id')
  refine helim.of_enc_eq fun g => congrArg encDyadicGateCode ?_
  cases g <;> rfl

/-- Reversing and inverting a list of dyadic gate codes runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reverse :
    ComputableInPolyTime DyadicGateCode.reverse
      (encList encDyadicGateCode) (encList encDyadicGateCode) :=
  ((ComputableInPolyTime.map computableInPolyTime_inv).comp
    (ComputableInPolyTime.listReverse encDyadicGateCode)).of_enc_eq fun _ => rfl

end DyadicGateCode

/-! ### Checked examples -/

private example :
    let gs : List DyadicGateCode :=
      [.base ⟨false, ⟨true, 0, []⟩⟩, .ctrlPhase 1 0 1 2, .rotZ 0 3 4, .rotY 1 (-1) 3]
    (∀ g ∈ gs, g.WellFormed 2) ∧
      Circuit.matrix (Circuit.ofDyadicCodes 2 (gs ++ DyadicGateCode.reverse gs)) = 1 :=
  ⟨by decide, by
    rw [Circuit.ofDyadicCodes_append, Circuit.matrix_append, Circuit.matrix_ofDyadicCodes_reverse,
      inv_mul_cancel]⟩

private example (x : Fin 2 → Bool) :
    ((Circuit.ofDyadicCodes 2 [.ctrlPhase 0 1 1 2]).matrix : Matrix _ _ ℂ) x x =
      if x 0 && x 1 then Complex.I else 1 := by
  have hwf : DyadicGateCode.WellFormed 2 (.ctrlPhase 0 1 1 2) := by decide
  rw [Circuit.ofDyadicCodes_singleton hwf, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    DyadicGateCode.matrix_toPlacedGate_ctrlPhase hwf]
  simp only [↓reduceIte, dyadicAngle, Int.cast_one, mul_one]
  have harg : Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 2 : ℝ) : ℂ)) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_div_two_mul_I]
  rfl

end Cslib.Quantum
