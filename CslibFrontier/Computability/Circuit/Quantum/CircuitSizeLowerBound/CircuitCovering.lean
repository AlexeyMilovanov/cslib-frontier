/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Computability.Circuit.Quantum.CircuitSizeLowerBound.StatePacking
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Covering numbers and ancilla approximation for quantum circuits

This module connects metric covering numbers (`Cslib.Metric.coveringNumber`) and circuit hybrid
approximation (`Cslib.Quantum.Circuit.norm_matrix_sub_matrix_le_mul`) to count and cover
`m`-qubit quantum circuits, and defines ancilla-assisted state preparation and unitary synthesis
with arbitrary ancilla count `a`.

## Main definitions

* `Cslib.Quantum.Circuit.HasMaxArity`: every placed gate in a circuit has arity at most `k`.
* `Cslib.Quantum.registerEquiv`: canonical split of `n + a` qubits into `n` system qubits and
  `a` ancilla qubits.
* `Cslib.Quantum.tensorState`: tensor product `ψ ⊗ φ` in `Qubits (n + a)`.
* `Cslib.Quantum.reducedOutputState`: reduced density matrix on the `n` output qubits obtained by
  tracing out the `a` ancillas from `C |0^{n+a}⟩`.
* `Cslib.Quantum.ApproximatesState`: ancilla-assisted state preparation within trace distance `ε`.
* `Cslib.Quantum.ApproximatesUnitary`: ancilla-assisted unitary synthesis within operator norm `ε`
  modulo an arbitrary global phase and constant unit ancilla state `junk`.

## Main results

* `Cslib.Quantum.approximatesState_of_norm_tensor_le`: pure-state approximation
  `‖C |0^{n+a}⟩ - z • (ψ ⊗ junk)‖ ≤ ε` implies trace-distance approximation `ApproximatesState`.
* `Cslib.Quantum.approximatesUnitary_zero_of_norm_sub_le`: without ancillas (`a = 0`),
  operator-norm approximation modulo global phase implies `ApproximatesUnitary`.
* `Cslib.Quantum.traceDistance_reducedOutputState_le`: `reducedOutputState` is `1`-Lipschitz in
  the circuit unitary's operator norm.
* `Cslib.Quantum.approximatesUnitary_of_close_matrix` and
  `Cslib.Quantum.exists_scalar_norm_sub_le_of_approximatesUnitary`: perturbation and
  ancilla-contraction separation bounds for `ApproximatesUnitary`.
* `Cslib.Quantum.exists_circuit_net_arity_le_two`: every continuous arity-`≤ 2` (`U(4)`) circuit
  of length `≤ s` on `m` qubits lies within `η` in operator norm of a finite net of cardinality at
  most `((m + 1) ^ 2 * (1 + 4 * s / η) ^ 32) ^ s`.
* `Cslib.Quantum.exists_circuits_finset_of_finite_basis`: the set of all `m`-qubit circuits of
  length `≤ s` over a finite gate set `B` of maximum arity `k` has cardinality at most
  `(B.card * (m + 1) ^ k + 1) ^ s`.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker

section AncillaDefinitions

/-- Every placed gate in the circuit `C` acts on at most `k` qubits. -/
@[expose] def Circuit.HasMaxArity {m : ℕ} (k : ℕ) (C : Circuit m) : Prop :=
  ∀ g ∈ C, g.arity ≤ k

/-- Canonical register split `(Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool)` separating
the first `n` system qubits from the last `a` ancilla qubits. -/
@[expose] def registerEquiv (n a : ℕ) :
    (Fin (n + a) → Bool) ≃ (Fin n → Bool) × (Fin a → Bool) where
  toFun x := (fun i => x (Fin.castAdd a i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.addCases p.fst p.snd
  left_inv x := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]

/-- The tensor product `ψ ⊗ φ` of an `n`-qubit state and an `a`-qubit state in `Qubits (n + a)`. -/
@[expose] noncomputable def tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    Qubits (n + a) :=
  WithLp.toLp 2 fun x => ψ.ofLp (registerEquiv n a x).fst * φ.ofLp (registerEquiv n a x).snd

/-- The reduced density matrix on the first `n` qubits obtained by running `C` on `|0^{n+a}⟩` and
tracing out the `a` ancilla qubits. -/
@[expose] noncomputable def reducedOutputState (n a : ℕ) (C : Circuit (n + a)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceRight
    ((pureState (C.run (fun _ => false))).submatrix
      (registerEquiv n a).symm (registerEquiv n a).symm)

/-- Circuit `C` on `n + a` qubits prepares the `n`-qubit pure state `ψ` within trace distance `ε`
after tracing out the `a` ancilla qubits. -/
@[expose] def ApproximatesState {n a : ℕ} (C : Circuit (n + a)) (ψ : Qubits n) (ε : ℝ) : Prop :=
  traceDistance (reducedOutputState n a C) (pureState ψ) ≤ ε

/-- Circuit `C` on `n + a` qubits synthesizes the `n`-qubit unitary `U` within operator-norm error
`ε` modulo a global phase `z ∈ S¹` and a constant unit ancilla output state `junk`. -/
@[expose] def ApproximatesUnitary {n a : ℕ} (C : Circuit (n + a)) (U : Gate n) (ε : ℝ) : Prop :=
  ∃ (junk : Qubits a) (z : ℂ), ‖junk‖ = 1 ∧ ‖z‖ = 1 ∧
    ∀ ψ : Qubits n,
      ‖C.eval (tensorState ψ (ket (fun _ : Fin a => false))) -
        z • tensorState (unitaryEquiv U ψ) junk‖ ≤ ε * ‖ψ‖

end AncillaDefinitions

section AncillaProperties

private noncomputable def splitVec {n a : ℕ} (Φ : Qubits (n + a)) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin a → Bool)) :=
  WithLp.toLp 2 fun p => Φ.ofLp ((registerEquiv n a).symm p)

private theorem norm_splitVec {n a : ℕ} (Φ : Qubits (n + a)) : ‖splitVec Φ‖ = ‖Φ‖ := by
  have hsq : ‖splitVec Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (registerEquiv n a).symm _ _ fun _ => rfl
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

private theorem splitVec_sub {n a : ℕ} (Φ Ψ : Qubits (n + a)) :
    splitVec (Φ - Ψ) = splitVec Φ - splitVec Ψ := by
  ext p
  rfl

private theorem pureState_splitVec {n a : ℕ} (Φ : Qubits (n + a)) :
    pureState (splitVec Φ) =
      (pureState Φ).submatrix (registerEquiv n a).symm (registerEquiv n a).symm := by
  ext p q
  simp only [pureState_apply, splitVec, Matrix.submatrix_apply]

private theorem pureState_splitVec_tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    pureState (splitVec (tensorState ψ φ)) = pureState ψ ⊗ₖ pureState φ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [pureState_apply, splitVec, tensorState, Equiv.apply_symm_apply, kroneckerMap_apply,
    star_mul']
  ring

private theorem norm_tensorState {n a : ℕ} (ψ : Qubits n) (φ : Qubits a) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorState ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [← norm_splitVec, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [splitVec, tensorState, Equiv.apply_symm_apply, norm_mul, mul_pow]
  have := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    at this

/-- Pure-state preparation `‖C |0^{n+a}⟩ - z • (ψ ⊗ junk)‖ ≤ ε` with arbitrary unit ancilla state
`junk` and global phase `z ∈ S¹` implies `ApproximatesState C ψ ε`. -/
theorem approximatesState_of_norm_tensor_le {n a : ℕ} {C : Circuit (n + a)} {ψ : Qubits n}
    {junk : Qubits a} {z : ℂ} {ε : ℝ} (hψ : ‖ψ‖ = 1) (hjunk : ‖junk‖ = 1) (hz : ‖z‖ = 1)
    (h : ‖C.run (fun _ => false) - z • tensorState ψ junk‖ ≤ ε) :
    ApproximatesState C ψ ε := by
  unfold ApproximatesState reducedOutputState
  have hred_target : partialTraceRight (pureState (splitVec (tensorState ψ junk))) =
      pureState ψ := by
    rw [pureState_splitVec_tensorState, partialTraceRight_kronecker,
      (isDensityMatrix_pureState hjunk).trace_eq_one, one_smul]
  rw [← pureState_splitVec, ← hred_target]
  have hnorm1 : ‖splitVec (C.run (fun _ => false))‖ = 1 := by
    rw [norm_splitVec, Circuit.norm_run]
  have hnorm2 : ‖splitVec (tensorState ψ junk)‖ = 1 := by
    rw [norm_splitVec, norm_tensorState, hψ, hjunk, mul_one]
  have hsmul : splitVec (C.run (fun _ => false)) - z • splitVec (tensorState ψ junk) =
      splitVec (C.run (fun _ => false) - z • tensorState ψ junk) := by
    ext p
    rfl
  calc traceDistance (partialTraceRight (pureState (splitVec (C.run (fun _ => false)))))
          (partialTraceRight (pureState (splitVec (tensorState ψ junk))))
      ≤ traceDistance (pureState (splitVec (C.run (fun _ => false))))
          (pureState (splitVec (tensorState ψ junk))) :=
        traceDistance_partialTraceRight_le _ _
    _ ≤ ‖splitVec (C.run (fun _ => false)) - z • splitVec (tensorState ψ junk)‖ :=
        traceDistance_pureState_le_norm_sub_smul hnorm1 hnorm2 hz
    _ = ‖C.run (fun _ => false) - z • tensorState ψ junk‖ := by rw [hsmul, norm_splitVec]
    _ ≤ ε := h

/-- The reduced output state of a circuit on `n + a` qubits is `1`-Lipschitz in the circuit
unitary's operator norm. -/
theorem traceDistance_reducedOutputState_le (n a : ℕ) (C D : Circuit (n + a)) :
    traceDistance (reducedOutputState n a C) (reducedOutputState n a D) ≤
      ‖(C.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) - D.matrix‖ := by
  unfold reducedOutputState
  rw [← pureState_splitVec, ← pureState_splitVec]
  have hnormC : ‖splitVec (C.run (fun _ => false))‖ = 1 := by
    rw [norm_splitVec, Circuit.norm_run]
  have hnormD : ‖splitVec (D.run (fun _ => false))‖ = 1 := by
    rw [norm_splitVec, Circuit.norm_run]
  calc traceDistance (partialTraceRight (pureState (splitVec (C.run (fun _ => false)))))
          (partialTraceRight (pureState (splitVec (D.run (fun _ => false)))))
      ≤ traceDistance (pureState (splitVec (C.run (fun _ => false))))
          (pureState (splitVec (D.run (fun _ => false)))) :=
        traceDistance_partialTraceRight_le _ _
    _ ≤ ‖splitVec (C.run (fun _ => false)) - (1 : ℂ) • splitVec (D.run (fun _ => false))‖ :=
        traceDistance_pureState_le_norm_sub_smul hnormC hnormD norm_one
    _ = ‖C.run (fun _ => false) - D.run (fun _ => false)‖ := by
        rw [one_smul, ← splitVec_sub, norm_splitVec]
    _ ≤ ‖C.matrix.val - D.matrix.val‖ := by
        have h := Circuit.norm_eval_sub_eval_le C D (ket (fun _ => false))
        simpa only [Circuit.run, norm_ket, mul_one] using h

/-- Without ancillas (`a = 0`), operator-norm closeness modulo a global phase implies
`ApproximatesUnitary`. -/
theorem approximatesUnitary_zero_of_norm_sub_le {n : ℕ} {C : Circuit (n + 0)} {U : Gate n}
    {z : ℂ} {ε : ℝ} (hz : ‖z‖ = 1)
    (h : ‖(C.matrix : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) -
        z • (U : Matrix _ _ ℂ)‖ ≤ ε) :
    ApproximatesUnitary (a := 0) C U ε := by
  refine ⟨ket (fun _ : Fin 0 => false), z, norm_ket _, hz, fun ψ => ?_⟩
  have htensor (φ : Qubits n) : tensorState φ (ket (fun _ : Fin 0 => false)) = φ := by
    ext x
    have hfst : (registerEquiv n 0 x).fst = x := by
      funext i; rfl
    have hsnd : (registerEquiv n 0 x).snd = fun _ : Fin 0 => false := by
      funext j; exact Fin.elim0 j
    simp only [tensorState, hfst, hsnd, ket_apply, ↓reduceIte, mul_one]
  rw [htensor ψ, htensor (unitaryEquiv U ψ)]
  have heq : C.eval ψ - z • unitaryEquiv U ψ =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((C.matrix : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) - z • (U : Matrix _ _ ℂ))
        ψ := by
    ext x
    change (C.eval ψ).ofLp x - z * (unitaryEquiv U ψ).ofLp x =
      (((C.matrix : Matrix _ _ ℂ) - z • (U : Matrix _ _ ℂ)) *ᵥ ψ.ofLp) x
    simp only [Circuit.eval, unitaryEquiv_apply, sub_mulVec, smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (ContinuousLinearMap.le_opNorm _ ψ).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg ψ))

/-- Replacing a circuit by an `η`-close circuit increases its unitary approximation error by at
most `η`. -/
theorem approximatesUnitary_of_close_matrix {n a : ℕ} {C D : Circuit (n + a)} {U : Gate n}
    {ε η : ℝ} (hC : ApproximatesUnitary C U ε)
    (hCD : ‖(C.matrix : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) - D.matrix‖ ≤ η) :
    ApproximatesUnitary D U (ε + η) := by
  obtain ⟨junk, z, hjunk, hz, happrox⟩ := hC
  refine ⟨junk, z, hjunk, hz, fun ψ => ?_⟩
  set Φ : Qubits (n + a) := tensorState ψ (ket (fun _ : Fin a => false))
  have hΦ : ‖Φ‖ = ‖ψ‖ := by
    rw [norm_tensorState, norm_ket, mul_one]
  have hstep : ‖D.eval Φ - C.eval Φ‖ ≤ η * ‖ψ‖ := by
    rw [norm_sub_rev]
    calc ‖C.eval Φ - D.eval Φ‖
        ≤ ‖C.matrix.val - D.matrix.val‖ * ‖Φ‖ := Circuit.norm_eval_sub_eval_le C D Φ
      _ ≤ η * ‖ψ‖ := by rw [hΦ]; exact mul_le_mul_of_nonneg_right hCD (norm_nonneg ψ)
  calc ‖D.eval Φ - z • tensorState (unitaryEquiv U ψ) junk‖
      = ‖(D.eval Φ - C.eval Φ) + (C.eval Φ - z • tensorState (unitaryEquiv U ψ) junk)‖ := by
          congr 1; abel
    _ ≤ ‖D.eval Φ - C.eval Φ‖ + ‖C.eval Φ - z • tensorState (unitaryEquiv U ψ) junk‖ :=
          norm_add_le _ _
    _ ≤ η * ‖ψ‖ + ε * ‖ψ‖ := add_le_add hstep (happrox ψ)
    _ = (ε + η) * ‖ψ‖ := by ring

/-- Contracting the ancilla register against `⟨junk|` is a linear contraction
`Qubits (n + a) → Qubits n`. -/
private noncomputable def contractAncilla {n a : ℕ} (junk : Qubits a) (Φ : Qubits (n + a)) :
    Qubits n :=
  WithLp.toLp 2 fun x =>
    ∑ y : Fin a → Bool, star (junk.ofLp y) * Φ.ofLp ((registerEquiv n a).symm (x, y))

private theorem norm_contractAncilla_le {n a : ℕ} {junk : Qubits a} (hjunk : ‖junk‖ = 1)
    (Φ : Qubits (n + a)) : ‖contractAncilla junk Φ‖ ≤ ‖Φ‖ := by
  have hsq : ‖contractAncilla junk Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
    rw [← norm_splitVec Φ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    have hcs :
        ‖∑ y : Fin a → Bool, star (junk.ofLp y) * Φ.ofLp ((registerEquiv n a).symm (x, y))‖ ≤
          Real.sqrt (∑ y : Fin a → Bool, ‖junk.ofLp y‖ ^ 2) *
            Real.sqrt (∑ y : Fin a → Bool, ‖Φ.ofLp ((registerEquiv n a).symm (x, y))‖ ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_star]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hj : ∑ y : Fin a → Bool, ‖junk.ofLp y‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hjunk, one_pow]
    rw [hj, Real.sqrt_one, one_mul] at hcs
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hpow
    exact hpow
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _)))

private theorem contractAncilla_tensorState {n a : ℕ} (junk φ : Qubits a) (ψ : Qubits n) :
    contractAncilla junk (tensorState ψ φ) = inner ℂ junk φ • ψ := by
  ext x
  simp only [contractAncilla, tensorState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Equiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply', Complex.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private theorem contractAncilla_sub_smul {n a : ℕ} (junk : Qubits a) (z₁ z₂ : ℂ)
    (Φ₁ Φ₂ : Qubits (n + a)) :
    contractAncilla junk (z₁ • Φ₁ - z₂ • Φ₂) =
      z₁ • contractAncilla junk Φ₁ - z₂ • contractAncilla junk Φ₂ := by
  ext x
  simp only [contractAncilla, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring

/-- If a single circuit `D` simultaneously approximates two `n`-qubit unitaries `U` and `V` (with
possibly different junk states and global phases) to errors `δ₁` and `δ₂`, then `U` and `V` are
within `δ₁ + δ₂` in operator norm up to a complex scalar `w : ℂ`. -/
theorem exists_scalar_norm_sub_le_of_approximatesUnitary {n a : ℕ} {D : Circuit (n + a)}
    {U V : Gate n} {δ₁ δ₂ : ℝ} (hU : ApproximatesUnitary D U δ₁)
    (hV : ApproximatesUnitary D V δ₂) :
    ∃ w : ℂ, ‖(U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      w • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤ δ₁ + δ₂ := by
  obtain ⟨junkU, zU, hjU, hzU, happroxU⟩ := hU
  obtain ⟨junkV, zV, hjV, hzV, happroxV⟩ := hV
  let w : ℂ := zU⁻¹ * zV * inner ℂ junkU junkV
  refine ⟨w, ?_⟩
  have hδ_nonneg : 0 ≤ δ₁ + δ₂ := by
    have h0 := happroxU (ket (fun _ => false))
    have h1 := happroxV (ket (fun _ => false))
    rw [norm_ket, mul_one] at h0 h1
    linarith [norm_nonneg (D.eval (tensorState (ket (fun _ => false)) (ket (fun _ => false))) -
      zU • tensorState (unitaryEquiv U (ket (fun _ => false))) junkU),
      norm_nonneg (D.eval (tensorState (ket (fun _ => false)) (ket (fun _ => false))) -
      zV • tensorState (unitaryEquiv V (ket (fun _ => false))) junkV)]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U.val - w • V.val)‖ ≤ δ₁ + δ₂
  refine ContinuousLinearMap.opNorm_le_bound _ hδ_nonneg fun ψ => ?_
  set Φ₀ : Qubits (n + a) := tensorState ψ (ket (fun _ : Fin a => false))
  have hdiff_big :
      ‖zU • tensorState (unitaryEquiv U ψ) junkU - zV • tensorState (unitaryEquiv V ψ) junkV‖ ≤
        (δ₁ + δ₂) * ‖ψ‖ := by
    have heq :
        zU • tensorState (unitaryEquiv U ψ) junkU - zV • tensorState (unitaryEquiv V ψ) junkV =
          (D.eval Φ₀ - zV • tensorState (unitaryEquiv V ψ) junkV) -
            (D.eval Φ₀ - zU • tensorState (unitaryEquiv U ψ) junkU) := by abel
    rw [heq]
    calc ‖(D.eval Φ₀ - zV • tensorState (unitaryEquiv V ψ) junkV) -
            (D.eval Φ₀ - zU • tensorState (unitaryEquiv U ψ) junkU)‖
        ≤ ‖D.eval Φ₀ - zV • tensorState (unitaryEquiv V ψ) junkV‖ +
            ‖D.eval Φ₀ - zU • tensorState (unitaryEquiv U ψ) junkU‖ := norm_sub_le _ _
      _ ≤ δ₂ * ‖ψ‖ + δ₁ * ‖ψ‖ := add_le_add (happroxV ψ) (happroxU ψ)
      _ = (δ₁ + δ₂) * ‖ψ‖ := by ring
  have hcontract := (norm_contractAncilla_le hjU _).trans hdiff_big
  rw [contractAncilla_sub_smul, contractAncilla_tensorState,
    contractAncilla_tensorState] at hcontract
  have hinner_self : inner ℂ junkU junkU = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hjU]; norm_num
  rw [hinner_self, one_smul] at hcontract
  have hzU_ne : zU ≠ 0 := fun h => by rw [h, norm_zero] at hzU; norm_num at hzU
  have hmul :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U.val - w • V.val) ψ =
        zU⁻¹ • (zU • unitaryEquiv U ψ - zV • (inner ℂ junkU junkV • unitaryEquiv V ψ)) := by
    ext x
    change ((U.val - w • V.val) *ᵥ ψ.ofLp) x =
      zU⁻¹ * (zU * (unitaryEquiv U ψ).ofLp x -
        zV * (inner ℂ junkU junkV * (unitaryEquiv V ψ).ofLp x))
    simp only [sub_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      unitaryEquiv_apply, w]
    rw [mul_sub, ← mul_assoc zU⁻¹ zU, inv_mul_cancel₀ hzU_ne, one_mul]
    ring
  rw [hmul, norm_smul, norm_inv, hzU, inv_one, one_mul]
  exact hcontract

end AncillaProperties

section CircuitNetConstruction

private theorem exists_gate_internal_net (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (Gate k),
      (T.card : ℝ) ≤ (1 + 4 / δ) ^ (2 * 4 ^ k) ∧
      ∀ U : Gate k, ∃ V ∈ T,
        ‖(U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) - V‖ ≤ δ := by
  classical
  let S : Set (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :=
    {M | M ∈ unitaryGroup (Fin k → Bool) ℂ}
  have hSsub : S ⊆ Metric.closedBall (0 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) 1 := by
    intro M hM
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have hmap : Matrix.toEuclideanCLM (𝕜 := ℂ) M v = unitaryEquiv ⟨M, hM⟩ v := rfl
    rw [hmap, (unitaryEquiv ⟨M, hM⟩).norm_map, one_mul]
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hlt : Cslib.Metric.internalCoveringNumber S δ < ⊤ := by
    calc Cslib.Metric.internalCoveringNumber S δ
        ≤ Cslib.Metric.coveringNumber S (δ / 2) :=
          Cslib.Metric.internalCoveringNumber_le_coveringNumber_half S hδ.le
      _ ≤ Cslib.Metric.coveringNumber (Metric.closedBall 0 1) (δ / 2) :=
          Cslib.Metric.coveringNumber_mono hSsub (δ / 2)
      _ ≤ Cslib.Metric.internalCoveringNumber (Metric.closedBall 0 1) (δ / 2) :=
          Cslib.Metric.coveringNumber_le_internalCoveringNumber _ _
      _ ≤ Cslib.Metric.packingNumber (Metric.closedBall 0 1) (δ / 2) :=
          Cslib.Metric.internalCoveringNumber_le_packingNumber _ hhalf.le
      _ < ⊤ := Cslib.Metric.packingNumber_closedBall_lt_top 0 zero_le_one hhalf
  obtain ⟨Tmat, hTcard, hTS, hTcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  have hdim : Module.finrank ℝ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 2 * 4 ^ k := by
    have hC : Module.finrank ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
        Fintype.card (Fin k → Bool) * Fintype.card (Fin k → Bool) := by
      simpa only [Module.finrank_self, mul_one] using
        Module.finrank_matrix ℂ ℂ (Fin k → Bool) (Fin k → Bool)
    have hmul := Module.finrank_mul_finrank ℝ ℂ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    rw [Complex.finrank_real_complex, hC, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hmul
    rw [← hmul, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hcard_le : (Tmat.card : ℝ) ≤ (1 + 4 / δ) ^ (2 * 4 ^ k) := by
    let B₁ : Set (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := Metric.closedBall 0 1
    have hle : Cslib.Metric.internalCoveringNumber S δ ≤
        Cslib.Metric.internalCoveringNumber B₁ (δ / 2) :=
      (Cslib.Metric.internalCoveringNumber_le_coveringNumber_half S hδ.le).trans
        ((Cslib.Metric.coveringNumber_mono hSsub (δ / 2)).trans
          (Cslib.Metric.coveringNumber_le_internalCoveringNumber B₁ (δ / 2)))
    have hlt_ball : Cslib.Metric.internalCoveringNumber B₁ (δ / 2) < ⊤ :=
      (Cslib.Metric.internalCoveringNumber_le_packingNumber B₁ hhalf.le).trans_lt
        (Cslib.Metric.packingNumber_closedBall_lt_top 0 zero_le_one hhalf)
    have hnat : Tmat.card ≤ (Cslib.Metric.internalCoveringNumber B₁ (δ / 2)).toNat := by
      have h1 : (Cslib.Metric.internalCoveringNumber S δ).toNat = Tmat.card := by
        rw [← hTcard, ENat.toNat_natCast]
      rw [← h1]
      exact ENat.toNat_le_toNat hle hlt_ball.ne
    have hvol := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
      (0 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) zero_le_one hhalf
    rw [hdim] at hvol
    have hratio : 1 + 2 * 1 / (δ / 2) = 1 + 4 / δ := by ring
    rw [hratio] at hvol
    exact (Nat.cast_le.2 hnat).trans hvol
  let T : Finset (Gate k) := Tmat.attach.image fun M => ⟨M.val, hTS M.val M.property⟩
  refine ⟨T, ?_, ?_⟩
  · have hcard : T.card ≤ Tmat.card :=
      Finset.card_image_le.trans (by rw [Finset.card_attach])
    exact (Nat.cast_le.2 hcard).trans hcard_le
  · intro U
    obtain ⟨M, hM, hdist⟩ := hTcov U.val U.property
    refine ⟨⟨M, hTS M hM⟩, Finset.mem_image.2 ⟨⟨M, hM⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    simpa only [dist_eq_norm] using hdist

private theorem card_fin_embedding_le (k m : ℕ) [Fintype (Fin k ↪ Fin m)] :
    Fintype.card (Fin k ↪ Fin m) ≤ m ^ k := by
  calc Fintype.card (Fin k ↪ Fin m)
      ≤ Fintype.card (Fin k → Fin m) :=
        Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
    _ = m ^ k := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem exists_placedGate_net_arity_le_two (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (PlacedGate m),
      (G.card : ℝ) ≤ ((m + 1 : ℝ) ^ 2) * (1 + 4 / δ) ^ 32 ∧
      ∀ g : PlacedGate m, g.arity ≤ 2 →
        ∃ g' ∈ G,
          ‖(g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - g'.matrix‖ ≤ δ := by
  classical
  have (k : ℕ) : Fintype (Fin k ↪ Fin m) :=
    Fintype.ofFinite (Fin k ↪ Fin m)
  obtain ⟨T₀, hT₀card, hT₀cov⟩ := exists_gate_internal_net 0 hδ
  obtain ⟨T₁, hT₁card, hT₁cov⟩ := exists_gate_internal_net 1 hδ
  obtain ⟨T₂, hT₂card, hT₂cov⟩ := exists_gate_internal_net 2 hδ
  let mkPlaced (k : ℕ) (T : Finset (Gate k)) : Finset (PlacedGate m) :=
    (T ×ˢ (Finset.univ : Finset (Fin k ↪ Fin m))).image fun p => ⟨k, p.fst, p.snd⟩
  let G : Finset (PlacedGate m) := mkPlaced 0 T₀ ∪ mkPlaced 1 T₁ ∪ mkPlaced 2 T₂
  have hbase : (1 : ℝ) ≤ 1 + 4 / δ := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ]
  have hmk_card (k : ℕ) (T : Finset (Gate k)) :
      ((mkPlaced k T).card : ℝ) ≤ (m : ℝ) ^ k * (T.card : ℝ) := by
    have h1 : (mkPlaced k T).card ≤ T.card * Fintype.card (Fin k ↪ Fin m) := by
      calc (mkPlaced k T).card
          ≤ (T ×ˢ (Finset.univ : Finset (Fin k ↪ Fin m))).card := Finset.card_image_le
        _ = T.card * Fintype.card (Fin k ↪ Fin m) := by rw [Finset.card_product, Finset.card_univ]
    have h2 : (mkPlaced k T).card ≤ m ^ k * T.card := by
      rw [mul_comm]
      exact h1.trans (Nat.mul_le_mul_left _ (card_fin_embedding_le k m))
    exact_mod_cast h2
  have hGcard : (G.card : ℝ) ≤ ((m + 1 : ℝ) ^ 2) * (1 + 4 / δ) ^ 32 := by
    have hu : G.card ≤ (mkPlaced 0 T₀).card + (mkPlaced 1 T₁).card + (mkPlaced 2 T₂).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h0 : ((mkPlaced 0 T₀).card : ℝ) ≤ 1 * (1 + 4 / δ) ^ 32 := by
      calc ((mkPlaced 0 T₀).card : ℝ)
          ≤ (m : ℝ) ^ 0 * (T₀.card : ℝ) := hmk_card 0 T₀
        _ = (T₀.card : ℝ) := by rw [pow_zero, one_mul]
        _ ≤ (1 + 4 / δ) ^ 2 := by simpa only [pow_zero, mul_one] using hT₀card
        _ ≤ 1 * (1 + 4 / δ) ^ 32 := by rw [one_mul]; exact pow_le_pow_right₀ hbase (by omega)
    have h1 : ((mkPlaced 1 T₁).card : ℝ) ≤ (m : ℝ) * (1 + 4 / δ) ^ 32 := by
      calc ((mkPlaced 1 T₁).card : ℝ)
          ≤ (m : ℝ) ^ 1 * (T₁.card : ℝ) := hmk_card 1 T₁
        _ ≤ (m : ℝ) * (1 + 4 / δ) ^ 8 := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hT₁card)
              (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * (1 + 4 / δ) ^ 32 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) (Nat.cast_nonneg m)
    have h2 : ((mkPlaced 2 T₂).card : ℝ) ≤ (m : ℝ) ^ 2 * (1 + 4 / δ) ^ 32 := by
      calc ((mkPlaced 2 T₂).card : ℝ)
          ≤ (m : ℝ) ^ 2 * (T₂.card : ℝ) := hmk_card 2 T₂
        _ ≤ (m : ℝ) ^ 2 * (1 + 4 / δ) ^ 32 := by
            have hT₂' : (T₂.card : ℝ) ≤ (1 + 4 / δ) ^ 32 := by
              simpa only [show 2 * 4 ^ 2 = 32 by norm_num] using hT₂card
            exact mul_le_mul_of_nonneg_left hT₂' (sq_nonneg _)
    have hcast : (G.card : ℝ) ≤
        ((mkPlaced 0 T₀).card : ℝ) + ((mkPlaced 1 T₁).card : ℝ) + ((mkPlaced 2 T₂).card : ℝ) := by
      exact_mod_cast hu
    have hm_le : (1 + (m : ℝ) + (m : ℝ) ^ 2) ≤ (m + 1 : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc (G.card : ℝ)
        ≤ (1 + (m : ℝ) + (m : ℝ) ^ 2) * (1 + 4 / δ) ^ 32 := by linarith
      _ ≤ ((m + 1 : ℝ) ^ 2) * (1 + 4 / δ) ^ 32 :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
  refine ⟨G, hGcard, fun g hg => ?_⟩
  rcases g with ⟨arity, gate, wires⟩
  dsimp only at hg
  have hcases : arity = 0 ∨ arity = 1 ∨ arity = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨V, hV, hdist⟩ := hT₀cov gate
    refine ⟨⟨0, V, wires⟩, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(V, wires), Finset.mem_product.2 ⟨hV, Finset.mem_univ _⟩, rfl⟩)), ?_⟩
    have hle := norm_place_sub_smul_le wires gate V 1
    simp only [one_smul] at hle
    exact hle.trans hdist
  · obtain ⟨V, hV, hdist⟩ := hT₁cov gate
    refine ⟨⟨1, V, wires⟩, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(V, wires), Finset.mem_product.2 ⟨hV, Finset.mem_univ _⟩, rfl⟩)), ?_⟩
    have hle := norm_place_sub_smul_le wires gate V 1
    simp only [one_smul] at hle
    exact hle.trans hdist
  · obtain ⟨V, hV, hdist⟩ := hT₂cov gate
    refine ⟨⟨2, V, wires⟩, Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(V, wires), Finset.mem_product.2 ⟨hV, Finset.mem_univ _⟩, rfl⟩), ?_⟩
    have hle := norm_place_sub_smul_le wires gate V 1
    simp only [one_smul] at hle
    exact hle.trans hdist

/-- A `0`-qubit identity gate on `m` qubits, used to pad shorter circuits to exact length `s`
without changing their unitary matrix. -/
private noncomputable def idPlacedGate (m : ℕ) : PlacedGate m :=
  ⟨0, 1, ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩

private theorem matrix_idPlacedGate (m : ℕ) : (idPlacedGate m).matrix = 1 :=
  map_one (place _)

private theorem exists_pad_circuit {m s : ℕ} (C : Circuit m) (hlen : C.length ≤ s)
    (harity : C.HasMaxArity 2) :
    ∃ C' : Circuit m, C'.length = s ∧ C'.HasMaxArity 2 ∧ C'.matrix = C.matrix := by
  refine ⟨C ++ List.replicate (s - C.length) (idPlacedGate m), ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]; omega
  · intro g hg
    rcases List.mem_append.1 hg with hgC | hgR
    · exact harity g hgC
    · rw [List.eq_of_mem_replicate hgR]; simp only [idPlacedGate]; omega
  · rw [Circuit.matrix_append]
    have hrep : ∀ k : ℕ, Circuit.matrix (List.replicate k (idPlacedGate m)) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, Circuit.matrix_cons, ih, matrix_idPlacedGate, mul_one]
    rw [hrep, one_mul]

private theorem forall₂_of_length_eq_of_getElem {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      exact List.Forall₂.cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (ih (Nat.succ.inj hlen) fun i h₁ h₂ =>
          h (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

/-- **Continuous arity-`≤ 2` (`U(4)`) circuit `η`-net upper bound**: for all `m s : ℕ` and
`η > 0`, there is a finite set `Net : Finset (Circuit m)` of cardinality at most
`((m + 1) ^ 2 * (1 + 4 * s / η) ^ 32) ^ s` covering every arity-`≤ 2` circuit of length `≤ s`
within operator norm `η`. -/
theorem exists_circuit_net_arity_le_two (m s : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Net : Finset (Circuit m),
      (Net.card : ℝ) ≤ (((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / η) ^ 32) ^ s ∧
      ∀ C : Circuit m, C.length ≤ s → C.HasMaxArity 2 →
        ∃ D ∈ Net,
          ‖(C.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - D.matrix‖ ≤ η := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨{[]}, by simp only [Finset.card_singleton, Nat.cast_one, pow_zero, le_refl],
      fun C hlen _ => ?_⟩
    have hnil : C = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    refine ⟨[], Finset.mem_singleton_self _, ?_⟩
    rw [hnil, sub_self, norm_zero]
    exact hη.le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hδ : 0 < η / (s : ℝ) := div_pos hη hs_pos
  obtain ⟨G, hGcard, hGcov⟩ := exists_placedGate_net_arity_le_two m hδ
  let Net : Finset (Circuit m) :=
    (Fintype.piFinset fun _ : Fin s => G).image List.ofFn
  have hNet_card : (Net.card : ℝ) ≤ (((m + 1 : ℝ) ^ 2) * (1 + 4 * (s : ℝ) / η) ^ 32) ^ s := by
    have h1 : Net.card ≤ G.card ^ s := by
      calc Net.card
          ≤ (Fintype.piFinset fun _ : Fin s => G).card := Finset.card_image_le
        _ = ∏ _i : Fin s, G.card := Fintype.card_piFinset _
        _ = G.card ^ s := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (Net.card : ℝ) ≤ (G.card : ℝ) ^ s := by exact_mod_cast h1
    have hratio : 4 / (η / (s : ℝ)) = 4 * (s : ℝ) / η := by
      field_simp [hs_pos.ne', hη.ne']
    rw [hratio] at hGcard
    exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hGcard s)
  refine ⟨Net, hNet_card, fun C hlen harity => ?_⟩
  obtain ⟨C', hC'len, hC'arity, hC'mat⟩ := exists_pad_circuit C hlen harity
  have hex (i : Fin s) : ∃ g' ∈ G,
      ‖((C'[i.val]'(by omega)).matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - g'.matrix‖ ≤
        η / (s : ℝ) :=
    hGcov (C'[i.val]'(by omega)) (hC'arity _ (List.getElem_mem _))
  choose f hfG hfdist using hex
  refine ⟨List.ofFn f,
    Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hfG, rfl⟩, ?_⟩
  rw [← hC'mat]
  have hforall₂ : List.Forall₂
      (fun g g' => ‖(g.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) - g'.matrix‖ ≤ η / (s : ℝ))
      C' (List.ofFn f) := by
    refine forall₂_of_length_eq_of_getElem (by rw [List.length_ofFn, hC'len]) fun i hi₁ hi₂ => ?_
    rw [List.getElem_ofFn]
    exact hfdist ⟨i, by omega⟩
  have hbound := Circuit.norm_matrix_sub_matrix_le_mul hforall₂
  rw [hC'len, mul_div_cancel₀ _ hs_pos.ne'] at hbound
  exact hbound

end CircuitNetConstruction

section FiniteBasisCounting

/-- **Finite gate-set circuit counting upper bound**: for any finite gate set `B` whose gates all
have arity at most `k_max`, all `m`-qubit circuits of length at most `s` over `B` lie in a finite
set of cardinality at most `(B.card * (m + 1) ^ k_max + 1) ^ s`. -/
theorem exists_circuits_finset_of_finite_basis (m s k_max : ℕ)
    (B : Finset (Σ k, Gate k)) (hB : ∀ bg ∈ B, bg.fst ≤ k_max) :
    ∃ Net : Finset (Circuit m),
      Net.card ≤ (B.card * (m + 1) ^ k_max + 1) ^ s ∧
      ∀ C : Circuit m, C.length ≤ s → C.IsOver (B : Set (Σ k, Gate k)) → C ∈ Net := by
  classical
  have (k : ℕ) : Fintype (Fin k ↪ Fin m) := Fintype.ofFinite (Fin k ↪ Fin m)
  let G : Finset (PlacedGate m) :=
    B.biUnion fun bg =>
      (Finset.univ : Finset (Fin bg.fst ↪ Fin m)).image fun w => ⟨bg.fst, bg.snd, w⟩
  have hGcard : G.card ≤ B.card * (m + 1) ^ k_max := by
    calc G.card
        ≤ ∑ bg ∈ B, ((Finset.univ : Finset (Fin bg.fst ↪ Fin m)).image
            fun w => (⟨bg.fst, bg.snd, w⟩ : PlacedGate m)).card := Finset.card_biUnion_le
      _ ≤ ∑ bg ∈ B, (m + 1) ^ k_max := by
          refine Finset.sum_le_sum fun bg hbg => ?_
          calc ((Finset.univ : Finset (Fin bg.fst ↪ Fin m)).image _).card
              ≤ (Finset.univ : Finset (Fin bg.fst ↪ Fin m)).card := Finset.card_image_le
            _ = Fintype.card (Fin bg.fst ↪ Fin m) := Finset.card_univ
            _ ≤ m ^ bg.fst := card_fin_embedding_le bg.fst m
            _ ≤ (m + 1) ^ bg.fst := Nat.pow_le_pow_left (Nat.le_succ m) _
            _ ≤ (m + 1) ^ k_max := Nat.pow_le_pow_right (Nat.succ_pos m) (hB bg hbg)
      _ = B.card * (m + 1) ^ k_max := by rw [Finset.sum_const, smul_eq_mul]
  let Net : Finset (Circuit m) :=
    (Finset.range (s + 1)).biUnion fun k =>
      (Fintype.piFinset fun _ : Fin k => G).image List.ofFn
  have hNet_card : Net.card ≤ (B.card * (m + 1) ^ k_max + 1) ^ s := by
    calc Net.card
        ≤ ∑ k ∈ Finset.range (s + 1),
            ((Fintype.piFinset fun _ : Fin k => G).image List.ofFn).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (s + 1), G.card ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ((Fintype.piFinset fun _ : Fin k => G).image List.ofFn).card
              ≤ (Fintype.piFinset fun _ : Fin k => G).card := Finset.card_image_le
            _ = G.card ^ k := by
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (G.card + 1) ^ s := Cslib.sum_range_pow_le_add_one_pow G.card s
      _ ≤ (B.card * (m + 1) ^ k_max + 1) ^ s :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hGcard 1) s
  refine ⟨Net, hNet_card, fun C hlen hover => ?_⟩
  refine Finset.mem_biUnion.2 ⟨C.length, Finset.mem_range.2 (Nat.lt_succ_of_le hlen), ?_⟩
  refine Finset.mem_image.2
    ⟨fun i : Fin C.length => C[i.val], Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have hmem : C[i.val] ∈ C := List.getElem_mem _
    have hbg : ⟨C[i.val].arity, C[i.val].gate⟩ ∈ B := Finset.mem_coe.1 (hover _ hmem)
    exact Finset.mem_biUnion.2 ⟨⟨C[i.val].arity, C[i.val].gate⟩, hbg,
      Finset.mem_image.2 ⟨C[i.val].wires, Finset.mem_univ _, rfl⟩⟩
  · exact List.ofFn_getElem

end FiniteBasisCounting

end Cslib.Quantum
