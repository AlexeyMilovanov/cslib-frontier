/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.LocalHamiltonian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer Nullity, Adaptive Clifford + `T` Lower Bounds, and Non-Robustness of `M₂`

This module formalizes the symplectic Pauli algebra, stabilizer nullity
([BeverlandCampbellHowardKliuchnikov2020]), adaptive Clifford + `T` circuits with mid-circuit
Pauli measurements and classical feed-forward, linear `T`-gate energy lower bounds on `T`-twisted
local check Hamiltonians (including Kitaev's `T`-twisted 2D toric code and the magic product
Hamiltonian), and the sharp contrast with the energy non-robustness of the stabilizer 2-Rényi
entropy `M₂` ([LeoneOlivieroHamma2022]):

1. **Symplectic Pauli algebra & stabilizer nullity (`PauliVec`, `pauliSymp`, `hermPauliOp`,
   `pauliMulPhase`, `pauliListProd`, `stabilizerSubspace`, `stabilizerNullity`):**
   Hermitian unsigned `N`-qubit Pauli operators indexed by `PauliVec N = (Fin N → ZMod 2)²`
   with the standard symplectic form `pauliSymp`, exact multiplication phase `pauliMulPhase`,
   and masked ordered generator products `pauliListProd`. For any nonzero pure state `ψ`,
   `stabilizerSubspace ψ` is an isotropic `ZMod 2`-subspace of dimension at most `N`, defining
   `stabilizerNullity ψ = N - finrank (stabilizerSubspace ψ)`.
2. **Isotropic centralizer dimension bound (`isotropic_centralizer_dim_le`):**
   For `K` anticommuting pairs `(P₁ i, P₂ i)` with `P₁ i` commuting with `P₁ j` and `P₂ j` for
   `i ≠ j` and any isotropic subspace `S`, `finrank S + |B| ≤ N` where `B` indexes pairs commuting
   with all of `S`.
3. **Adaptive Clifford + `T` circuits (`IsCliffordUnitary`, `AdaptiveCliffordT`,
   `stabilizerNullity_adaptive_le`):**
   Starting from `|0^N⟩`, every positive-probability trajectory of an adaptive circuit with
   arbitrary Clifford unitaries, projective Pauli measurements with classical feed-forward, and
   at most `t` `T`-gates per path produces a unit state of stabilizer nullity at most `t`.
4. **Energy lower bounds (`stabilizerNullity_energy_lb`, `adaptive_tGate_energy_lb`,
   `toricTwisted_adaptive_tGate_lb`, `magicLocalHamiltonian`,
   `magicLocalHamiltonian_adaptive_tGate_lb`):**
   Any check Hamiltonian with `K` distinct checks of the form `(P₁ i + P₂ i) / √2` where `P₁ i`
   commutes with `P₁ j` and `P₂ j` for `i ≠ j` (with `ω(P₁ i, P₂ i) = 1` forced by `H.sq_eq_one`)
   obeys `Tr(H ρ) ≥ (max 0 (K - t) / m) * ((2 - √2) / 4)` for every adaptive
   Clifford + `T` circuit using at most `t` `T`-gates and arbitrary ancillas, yielding an
   unconditional linear lower bound `t ≥ (L / 3)² / 2` on `toricTwistedHamiltonian L` (`L ≥ 1`,
   nontrivial for `L ≥ 3`).
5. **Energy non-robustness of `M₂` (`stabilizerRenyi2Xi`, `stabilizerRenyi2`,
   `stabilizerRenyi2_energy_nonRobust`, `psiK_nullity_vs_renyi2`):**
   Every frustration-free check Hamiltonian admits unit states of energy `≤ ε` with
   `M₂(ψ) ≤ 4 log₂(1 / ε) + 4` independent of `n`. On `magicLocalHamiltonian K`, the explicit
   state `psiK K ∝ (12 / 13) |T⟩^{⊗K} + (5 / 13) |0^K⟩` has energy `< 1 / 10`, maximal
   stabilizer nullity `K`, and constant 2-Rényi entropy `M₂(psiK K) < 16` for all `K : ℕ`.

## Main definitions

* `Cslib.Quantum.PauliVec`, `Cslib.Quantum.pauliSymp`, `Cslib.Quantum.hermPauliOp`,
  `Cslib.Quantum.pauliMulPhase`, `Cslib.Quantum.pauliListProd`:
  symplectic `N`-qubit Pauli vectors, symplectic form, Hermitian Pauli operators, exact
  multiplication phase, and masked ordered products.
* `Cslib.Quantum.stabilizerSubspace`, `Cslib.Quantum.stabilizerNullity`:
  unsigned stabilizer subspace and stabilizer nullity of a pure state.
* `Cslib.Quantum.IsCliffordUnitary`, `Cslib.Quantum.AdaptiveCliffordT`:
  Clifford unitaries and adaptive Clifford + `T` + Pauli-measurement circuits with feed-forward.
* `Cslib.Quantum.systemReducedState`, `Cslib.Quantum.magicLocalHamiltonian`,
  `Cslib.Quantum.magicProductState`, `Cslib.Quantum.psiK`:
  reduced system states, magic local Hamiltonian, magic product state, and separation witness.
* `Cslib.Quantum.stabilizerRenyi2Xi`, `Cslib.Quantum.stabilizerRenyi2`:
  stabilizer 2-Rényi purity `Ξ₂` and entropy `M₂ = -log₂ Ξ₂`.

## Main results

* `Cslib.Quantum.stabilizerSubspace_zero`, `Cslib.Quantum.isotropic_centralizer_dim_le`:
  trivial stabilizer subspace on the zero vector and isotropic centralizer dimension bound
  `finrank S + |B| ≤ N`.
* `Cslib.Quantum.stabilizerNullity_adaptive_le`:
  subadditivity of stabilizer nullity under adaptive Clifford + `T` circuits.
* `Cslib.Quantum.stabilizerNullity_energy_lb`, `Cslib.Quantum.adaptive_tGate_energy_lb`:
  general stabilizer-nullity and adaptive `T`-gate energy lower bounds.
* `Cslib.Quantum.toricTwisted_adaptive_tGate_lb`,
  `Cslib.Quantum.magicLocalHamiltonian_adaptive_tGate_lb`:
  unconditional linear adaptive `T`-gate lower bounds on `toricTwistedHamiltonian` and
  `magicLocalHamiltonian`.
* `Cslib.Quantum.stabilizerRenyi2_energy_nonRobust`, `Cslib.Quantum.psiK_nullity_vs_renyi2`:
  universal `O(log(1 / ε))` upper bound on `M₂` for low-energy states and explicit `K` vs `< 16`
  separation between stabilizer nullity and `M₂`.

## References

* [M. Beverland, E. Campbell, M. Howard, and V. Kliuchnikov, *Lower bounds on the non-Clifford
  resources for quantum computations*][BeverlandCampbellHowardKliuchnikov2020]
* [L. Leone, S. F. E. Oliviero, and A. Hamma, *Stabilizer Rényi entropy*][LeoneOlivieroHamma2022]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped Kronecker ComplexOrder

/-! ### 1. Symplectic Pauli algebra and stabilizer nullity -/

/-- Symplectic representation `(x, z) ∈ (𝔽₂)^N × (𝔽₂)^N` of an unsigned `N`-qubit Pauli. -/
abbrev PauliVec (N : ℕ) := (Fin N → ZMod 2) × (Fin N → ZMod 2)

/-- The standard symplectic form `ω(p, q) = ∑ᵢ (p_X(i) q_Z(i) + p_Z(i) q_X(i))` on `PauliVec N`. -/
@[expose] def pauliSymp {N : ℕ} (p q : PauliVec N) : ZMod 2 :=
  ∑ i : Fin N, (p.1 i * q.2 i + p.2 i * q.1 i)

/-- Adding a symplectic Pauli vector to itself yields `0`. -/
theorem pauliVec_add_self {N : ℕ} (p : PauliVec N) : p + p = 0 :=
  Prod.ext (funext fun i => CharTwo.add_self_eq_zero (p.1 i))
    (funext fun i => CharTwo.add_self_eq_zero (p.2 i))

/-- Right cancellation in `PauliVec N` (`p + q + q = p`). -/
theorem pauliVec_add_cancel_right {N : ℕ} (p q : PauliVec N) : p + q + q = p := by
  rw [add_assoc, pauliVec_add_self, add_zero]

/-- The symplectic form on `PauliVec N` is alternating: `pauliSymp p p = 0`. -/
theorem pauliSymp_self {N : ℕ} (p : PauliVec N) : pauliSymp p p = 0 := by
  unfold pauliSymp
  exact Finset.sum_eq_zero fun i _ => by rw [mul_comm (p.2 i), CharTwo.add_self_eq_zero]

/-- Symmetry of the `𝔽₂`-symplectic form `pauliSymp`. -/
theorem pauliSymp_comm {N : ℕ} (p q : PauliVec N) : pauliSymp p q = pauliSymp q p := by
  unfold pauliSymp
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Left additivity of `pauliSymp`. -/
theorem pauliSymp_add_left {N : ℕ} (p₁ p₂ q : PauliVec N) :
    pauliSymp (p₁ + p₂) q = pauliSymp p₁ q + pauliSymp p₂ q := by
  sum_ring [pauliSymp, Prod.fst_add, Prod.snd_add, Pi.add_apply]

/-- Right additivity of `pauliSymp`. -/
theorem pauliSymp_add_right {N : ℕ} (p q₁ q₂ : PauliVec N) :
    pauliSymp p (q₁ + q₂) = pauliSymp p q₁ + pauliSymp p q₂ := by
  rw [pauliSymp_comm, pauliSymp_add_left, pauliSymp_comm, pauliSymp_comm q₂]

/-- Left `ZMod 2`-linearity of `pauliSymp`. -/
theorem pauliSymp_smul_left {N : ℕ} (c : ZMod 2) (p q : PauliVec N) :
    pauliSymp (c • p) q = c * pauliSymp p q := by
  sum_ring [pauliSymp, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]

/-- Right `ZMod 2`-linearity of `pauliSymp`. -/
theorem pauliSymp_smul_right {N : ℕ} (c : ZMod 2) (p q : PauliVec N) :
    pauliSymp p (c • q) = c * pauliSymp p q := by
  rw [pauliSymp_comm, pauliSymp_smul_left, pauliSymp_comm]

/-- `pauliSymp 0 q = 0`. -/
@[simp] theorem pauliSymp_zero_left {N : ℕ} (q : PauliVec N) : pauliSymp 0 q = 0 := by
  unfold pauliSymp
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]

/-- `pauliSymp p 0 = 0`. -/
@[simp] theorem pauliSymp_zero_right {N : ℕ} (p : PauliVec N) : pauliSymp p 0 = 0 := by
  rw [pauliSymp_comm, pauliSymp_zero_left]

/-- Left-linearity of `pauliSymp` over finite sums. -/
theorem pauliSymp_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PauliVec N)
    (q : PauliVec N) : pauliSymp (∑ i ∈ s, f i) q = ∑ i ∈ s, pauliSymp (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, pauliSymp_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliSymp_add_left, ih]

/-- Nondegeneracy of the symplectic form `pauliSymp`: if `pauliSymp p q = 0` for all `q`, then
`p = 0`. -/
theorem pauliSymp_nondeg {N : ℕ} {p : PauliVec N}
    (h : ∀ q : PauliVec N, pauliSymp p q = 0) : p = 0 := by
  have h1 : ∀ i : Fin N, p.1 i = 0 := fun i => by
    have hi := h (0, Pi.single i 1)
    unfold pauliSymp at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, add_zero] using hi
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have h2 : ∀ i : Fin N, p.2 i = 0 := fun i => by
    have hi := h (Pi.single i 1, 0)
    unfold pauliSymp at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, zero_add] using hi
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  exact Prod.ext (funext h1) (funext h2)

private lemma signVal_toZModSpace_symm_dot_eq_neg_one_pow {N : ℕ} (u v : Fin N → ZMod 2) :
    (signVal ((toZModSpace (Fin N)).symm u ⬝ᵥ (toZModSpace (Fin N)).symm v) : ℂ) =
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin N => u i = 1 ∧ v i = 1).card := by
  have haux : ∀ s : Finset (Fin N),
      (signVal (∑ i ∈ s, (toZModSpace (Fin N)).symm u i * (toZModSpace (Fin N)).symm v i) : ℂ) =
        (-1 : ℂ) ^ (s.filter fun i : Fin N => u i = 1 ∧ v i = 1).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, pow_zero]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      have hxor :
          (signVal ((toZModSpace (Fin N)).symm u a * (toZModSpace (Fin N)).symm v a +
            ∑ i ∈ s, (toZModSpace (Fin N)).symm u i * (toZModSpace (Fin N)).symm v i) : ℂ) =
          (signVal ((toZModSpace (Fin N)).symm u a * (toZModSpace (Fin N)).symm v a) : ℂ) *
            (signVal (∑ i ∈ s,
              (toZModSpace (Fin N)).symm u i * (toZModSpace (Fin N)).symm v i) : ℂ) := by
        exact_mod_cast signVal_xor _ _
      rw [hxor, ih]
      have hna : a ∉ s.filter (fun i => u i = 1 ∧ v i = 1) := fun h =>
        ha (Finset.mem_filter.mp h).1
      split_ifs with h1
      · rw [Finset.card_insert_of_notMem hna, pow_succ']
        have hmul : (toZModSpace (Fin N)).symm u a * (toZModSpace (Fin N)).symm v a = true := by
          simp only [toZModSpace_symm_apply, h1.1, h1.2]; decide
        rw [hmul, signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
      · have hmul : (toZModSpace (Fin N)).symm u a * (toZModSpace (Fin N)).symm v a = false := by
          change (bitEquiv (u a) && bitEquiv (v a)) = false
          generalize hu : u a = x; generalize hv : v a = y
          rw [hu, hv] at h1
          fin_cases x <;> fin_cases y
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨rfl, rfl⟩ h1
        rw [hmul, signVal_false, Complex.ofReal_one, one_mul]
  exact haux Finset.univ

/-- Number of qubit positions where `p` has a `Y` factor (`p.1 i = 1 ∧ p.2 i = 1`). -/
@[expose] def yCount {N : ℕ} (p : PauliVec N) : ℕ :=
  (Finset.univ.filter fun i : Fin N => p.1 i = 1 ∧ p.2 i = 1).card

/-- The Hermitian `N`-qubit Pauli operator `i^{yCount p} X^{p_X} Z^{p_Z}`. -/
@[expose] noncomputable def hermPauliOp {N : ℕ} (p : PauliVec N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Complex.I ^ yCount p •
    (pauliXPow ((toZModSpace (Fin N)).symm p.1) * pauliZPow ((toZModSpace (Fin N)).symm p.2))

private lemma yCount_eq_zero {N : ℕ} {p : PauliVec N} (h : ∀ i, p.1 i = 0 ∨ p.2 i = 0) :
    yCount p = 0 := by
  unfold yCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rcases h i with h1 | h2
  · simp only [h1, zero_ne_one, false_and, not_false_eq_true]
  · simp only [h2, zero_ne_one, and_false, not_false_eq_true]

/-- The Hermitian Pauli operator for the zero symplectic vector is the identity matrix. -/
@[simp] theorem hermPauliOp_zero {N : ℕ} : hermPauliOp (0 : PauliVec N) = 1 := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul, Prod.fst_zero,
    Prod.snd_zero, map_zero, pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]

theorem hermPauliOp_isHermitian {N : ℕ} (p : PauliVec N) : (hermPauliOp p).IsHermitian := by
  rw [IsHermitian, hermPauliOp, conjTranspose_smul, conjTranspose_mul,
    (pauliXPow_isHermitian _).eq, (pauliZPow_isHermitian _).eq, pauliZPow_mul_pauliXPow,
    signVal_toZModSpace_symm_dot_eq_neg_one_pow, smul_smul, star_pow, Complex.star_def,
    Complex.conj_I]
  change ((-Complex.I) ^ yCount p * (-1 : ℂ) ^ yCount p) • _ = _
  rw [← mul_pow]
  have h : (-Complex.I) * (-1 : ℂ) = Complex.I := by ring
  rw [h]

/-- Exact complex phase `β(p, q) ∈ {±1, ±i}` satisfying
`hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q)`. -/
@[expose] noncomputable def pauliMulPhase {N : ℕ} (p q : PauliVec N) : ℂ :=
  Complex.I ^ yCount p * Complex.I ^ yCount q *
    (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) *
    (-Complex.I) ^ yCount (p + q)

/-- Exact multiplication law
`hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q)`. -/
theorem hermPauliOp_mul {N : ℕ} (p q : PauliVec N) :
    hermPauliOp p * hermPauliOp q = pauliMulPhase p q • hermPauliOp (p + q) := by
  have hI : (-Complex.I) ^ yCount (p + q) * Complex.I ^ yCount (p + q) = 1 := by
    rw [← mul_pow]
    simp only [neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  rw [hermPauliOp, hermPauliOp, hermPauliOp, pauliMulPhase, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul]
  have hcore : pauliXPow ((toZModSpace (Fin N)).symm p.1) *
      pauliZPow ((toZModSpace (Fin N)).symm p.2) *
      (pauliXPow ((toZModSpace (Fin N)).symm q.1) *
        pauliZPow ((toZModSpace (Fin N)).symm q.2)) =
      (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) •
        (pauliXPow ((toZModSpace (Fin N)).symm (p + q).1) *
          pauliZPow ((toZModSpace (Fin N)).symm (p + q).2)) := by
    calc pauliXPow ((toZModSpace (Fin N)).symm p.1) *
            pauliZPow ((toZModSpace (Fin N)).symm p.2) *
            (pauliXPow ((toZModSpace (Fin N)).symm q.1) *
              pauliZPow ((toZModSpace (Fin N)).symm q.2))
        = pauliXPow ((toZModSpace (Fin N)).symm p.1) *
            (pauliZPow ((toZModSpace (Fin N)).symm p.2) *
              pauliXPow ((toZModSpace (Fin N)).symm q.1)) *
            pauliZPow ((toZModSpace (Fin N)).symm q.2) := by noncomm_ring
      _ = (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) •
            ((pauliXPow ((toZModSpace (Fin N)).symm p.1) *
                pauliXPow ((toZModSpace (Fin N)).symm q.1)) *
             (pauliZPow ((toZModSpace (Fin N)).symm p.2) *
                pauliZPow ((toZModSpace (Fin N)).symm q.2))) := by
          rw [pauliZPow_mul_pauliXPow, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          noncomm_ring
      _ = _ := by
          rw [pauliXPow_mul, pauliZPow_mul, ← map_add, ← map_add]
          rfl
  rw [hcore, smul_smul]
  congr 1
  calc Complex.I ^ yCount p * Complex.I ^ yCount q *
          (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ)
      = Complex.I ^ yCount p * Complex.I ^ yCount q *
          (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) *
          ((-Complex.I) ^ yCount (p + q) * Complex.I ^ yCount (p + q)) := by rw [hI, mul_one]
    _ = _ := by ring

theorem hermPauliOp_mul_self {N : ℕ} (p : PauliVec N) : hermPauliOp p * hermPauliOp p = 1 := by
  rw [hermPauliOp_mul p p, pauliMulPhase, pauliVec_add_self, hermPauliOp_zero,
    yCount_eq_zero (p := 0) (fun _ => Or.inl rfl), pow_zero, mul_one,
    signVal_toZModSpace_symm_dot_eq_neg_one_pow]
  have hI : Complex.I ^ yCount p * Complex.I ^ yCount p * (-1 : ℂ) ^ yCount p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq, ← mul_pow]
    norm_num
  change (Complex.I ^ yCount p * Complex.I ^ yCount p * (-1 : ℂ) ^ yCount p) •
    (1 : Matrix _ _ ℂ) = 1
  rw [hI, one_smul]

/-- Commutation/anticommutation of `hermPauliOp p` and `hermPauliOp q` is governed by
`pauliSymp`. -/
theorem hermPauliOp_mul_comm_iff {N : ℕ} (p q : PauliVec N) :
    hermPauliOp p * hermPauliOp q =
      (if pauliSymp p q = 0 then (1 : ℂ) else -1) • (hermPauliOp q * hermPauliOp p) := by
  rw [hermPauliOp_mul p q, hermPauliOp_mul q p, pauliMulPhase, pauliMulPhase, add_comm q p,
    smul_smul]
  congr 1
  have hdot (u v : Fin N → ZMod 2) :
      (toZModSpace (Fin N)).symm u ⬝ᵥ (toZModSpace (Fin N)).symm v = bitEquiv (u ⬝ᵥ v) := by
    have h := congrArg bitEquiv
      (toZModSpace_dotProduct ((toZModSpace (Fin N)).symm u) ((toZModSpace (Fin N)).symm v))
    simpa only [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] using h.symm
  have hsign : (signVal ((toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2) : ℂ) =
      (if pauliSymp p q = 0 then (1 : ℂ) else -1) *
        (signVal ((toZModSpace (Fin N)).symm p.1 ⬝ᵥ (toZModSpace (Fin N)).symm q.2) : ℂ) := by
    rw [hdot, hdot]
    have hsum : pauliSymp p q = (p.1 ⬝ᵥ q.2) + (q.1 ⬝ᵥ p.2) := by
      sum_ring [pauliSymp, dotProduct]
    rw [hsum]
    rcases ZMod.eq_zero_or_one (p.1 ⬝ᵥ q.2) with ha | ha <;>
      rcases ZMod.eq_zero_or_one (q.1 ⬝ᵥ p.2) with hb | hb <;>
      rw [ha, hb]
    · rw [zero_add, ite_eq_left rfl, show bitEquiv 0 = false from rfl, signVal_false]; norm_num
    · rw [zero_add, ite_eq_right one_ne_zero, show bitEquiv 1 = true from rfl,
        show bitEquiv 0 = false from rfl, signVal_true, signVal_false]; norm_num
    · rw [add_zero, ite_eq_right one_ne_zero, show bitEquiv 0 = false from rfl,
        show bitEquiv 1 = true from rfl, signVal_false, signVal_true]; norm_num
    · rw [CharTwo.add_self_eq_zero, ite_eq_left rfl, show bitEquiv 1 = true from rfl,
        signVal_true]; norm_num
  rw [hsign]; ring

/-- Every Hermitian `N`-qubit Pauli operator is nonzero. -/
theorem hermPauliOp_ne_zero {N : ℕ} (p : PauliVec N) : hermPauliOp p ≠ 0 := by
  intro h0
  have h1 := hermPauliOp_mul_self p
  rw [h0, Matrix.zero_mul] at h1
  have hdiag := congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at hdiag
  exact zero_ne_one hdiag

/-- Scalar multiplication on `hermPauliOp p` is injective. -/
theorem smul_hermPauliOp_inj {N : ℕ} {p : PauliVec N} {c d : ℂ}
    (h : c • hermPauliOp p = d • hermPauliOp p) : c = d :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right
    (hermPauliOp_ne_zero p))

/-- Trace of `hermPauliOp p`: equals `2^N` for `p = 0` and `0` for `p ≠ 0`. -/
theorem trace_hermPauliOp {N : ℕ} (p : PauliVec N) :
    (hermPauliOp p).trace = if p = 0 then (2 ^ N : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst hp
    rw [ite_eq_left rfl, hermPauliOp_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hp]
    obtain ⟨q, hq⟩ : ∃ q : PauliVec N, pauliSymp p q ≠ 0 := by
      by_contra hall; push Not at hall; exact hp (pauliSymp_nondeg hall)
    have hanti := hermPauliOp_mul_comm_iff p q
    rw [ite_eq_right hq] at hanti
    have hneg : (hermPauliOp p).trace = -(hermPauliOp p).trace := by
      calc (hermPauliOp p).trace
          = ((hermPauliOp p * hermPauliOp q) * hermPauliOp q).trace := by
              rw [Matrix.mul_assoc, hermPauliOp_mul_self, Matrix.mul_one]
        _ = ((-1 : ℂ) • (hermPauliOp q * hermPauliOp p * hermPauliOp q)).trace := by
              rw [hanti, Matrix.smul_mul]
        _ = -(hermPauliOp q * hermPauliOp q * hermPauliOp p).trace := by
              rw [Matrix.trace_smul, smul_eq_mul, neg_one_mul, Matrix.trace_mul_cycle,
                Matrix.mul_assoc]
        _ = -(hermPauliOp p).trace := by rw [hermPauliOp_mul_self, Matrix.one_mul]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * (hermPauliOp p).trace = 0)).resolve_left (by norm_num)

private lemma complex_I_pow_mem (k : ℕ) :
    Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 ∨ Complex.I ^ k = Complex.I ∨
      Complex.I ^ k = -Complex.I := by
  induction k with
  | zero => exact Or.inl (pow_zero _)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inl (one_mul _)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exact Or.inr (Or.inl Complex.I_mul_I)
    · exact Or.inl (by rw [neg_mul, Complex.I_mul_I, neg_neg])

/-- `pauliMulPhase p q` always lies in `{1, -1, i, -i}`. -/
theorem pauliMulPhase_mem {N : ℕ} (p q : PauliVec N) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 ∨ pauliMulPhase p q = Complex.I ∨
      pauliMulPhase p q = -Complex.I := by
  have hpow : ∃ k : ℕ,
      pauliMulPhase p q = Complex.I ^ k ∨ pauliMulPhase p q = -(Complex.I ^ k) := by
    have hnegI : (-Complex.I) ^ yCount (p + q) = Complex.I ^ (3 * yCount (p + q)) := by
      rw [pow_mul, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    rw [pauliMulPhase, hnegI]
    cases hdot : (toZModSpace (Fin N)).symm q.1 ⬝ᵥ (toZModSpace (Fin N)).symm p.2
    · refine ⟨yCount p + yCount q + 3 * yCount (p + q), Or.inl ?_⟩
      simp only [signVal_false, Complex.ofReal_one, mul_one, pow_add]
    · refine ⟨yCount p + yCount q + 3 * yCount (p + q), Or.inr ?_⟩
      simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, pow_add]; ring
  rcases hpow with ⟨k, hc_eq | hc_eq⟩
  · rw [hc_eq]; exact complex_I_pow_mem k
  · rw [hc_eq]
    rcases complex_I_pow_mem k with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg 1)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (neg_neg Complex.I)))

/-- For commuting Paulis, `pauliMulPhase p q ∈ {1, -1}`. -/
theorem pauliMulPhase_eq_one_or_neg_one {N : ℕ} {p q : PauliVec N} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q = 1 ∨ pauliMulPhase p q = -1 := by
  have hH : (hermPauliOp p * hermPauliOp q)ᴴ = hermPauliOp p * hermPauliOp q := by
    rw [conjTranspose_mul, (hermPauliOp_isHermitian p).eq, (hermPauliOp_isHermitian q).eq,
      hermPauliOp_mul_comm_iff q p, pauliSymp_comm, hcomm, ite_eq_left rfl, one_smul]
  rw [hermPauliOp_mul p q, conjTranspose_smul, (hermPauliOp_isHermitian (p + q)).eq] at hH
  have hsc : star (pauliMulPhase p q) = pauliMulPhase p q := smul_hermPauliOp_inj hH
  rcases pauliMulPhase_mem p q with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h, Complex.star_def, Complex.conj_I] at hsc
    have := congrArg Complex.im hsc; norm_num at this
  · exfalso; rw [h, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at hsc
    have := congrArg Complex.im hsc; norm_num at this

/-- For commuting Paulis, `pauliMulPhase p q * pauliMulPhase p q = 1`. -/
theorem pauliMulPhase_mul_self {N : ℕ} {p q : PauliVec N} (hcomm : pauliSymp p q = 0) :
    pauliMulPhase p q * pauliMulPhase p q = 1 := by
  rcases pauliMulPhase_eq_one_or_neg_one hcomm with h | h <;> rw [h] <;> norm_num

/-- `pauliMulPhase 0 p = 1`. -/
@[simp] theorem pauliMulPhase_zero_left {N : ℕ} (p : PauliVec N) : pauliMulPhase 0 p = 1 := by
  apply smul_hermPauliOp_inj (p := 0 + p)
  rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.one_mul, zero_add, one_smul]

/-- `pauliMulPhase p 0 = 1`. -/
@[simp] theorem pauliMulPhase_zero_right {N : ℕ} (p : PauliVec N) : pauliMulPhase p 0 = 1 := by
  apply smul_hermPauliOp_inj (p := p + 0)
  rw [← hermPauliOp_mul, hermPauliOp_zero, Matrix.mul_one, add_zero, one_smul]

/-- `pauliMulPhase p p = 1`. -/
@[simp] theorem pauliMulPhase_self {N : ℕ} (p : PauliVec N) : pauliMulPhase p p = 1 := by
  apply smul_hermPauliOp_inj (p := p + p)
  rw [← hermPauliOp_mul, hermPauliOp_mul_self, pauliVec_add_self, hermPauliOp_zero, one_smul]

/-- Commutativity / anti-commutativity of `pauliMulPhase`. -/
theorem pauliMulPhase_comm {N : ℕ} (p q : PauliVec N) :
    pauliMulPhase p q = (if pauliSymp p q = 0 then (1 : ℂ) else -1) * pauliMulPhase q p := by
  apply smul_hermPauliOp_inj (p := p + q)
  rw [← hermPauliOp_mul, hermPauliOp_mul_comm_iff, hermPauliOp_mul, add_comm q p, smul_smul]

/-- Product of two Hermitian Paulis equals `c • hermPauliOp (p + q)` with `c ∈ {±1, ±i}`
(and `c ∈ {±1}` whenever `pauliSymp p q = 0`). -/
theorem hermPauliOp_mul_exists_phase {N : ℕ} (p q : PauliVec N) :
    ∃ c : ℂ, (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
      (pauliSymp p q = 0 → c = 1 ∨ c = -1) ∧
      hermPauliOp p * hermPauliOp q = c • hermPauliOp (p + q) :=
  ⟨pauliMulPhase p q, pauliMulPhase_mem p q, pauliMulPhase_eq_one_or_neg_one, hermPauliOp_mul p q⟩

/-- Ordered product `∏_{i ∈ l} (if a i then M i else 1)` in any monoid, selected by a Boolean mask
`a : ι → Bool`. -/
@[expose] def pauliListProd {α : Type*} [Monoid α] {ι : Type*} (M : ι → α) (a : ι → Bool) :
    List ι → α
  | [] => 1
  | i :: is => (if a i then M i else 1) * pauliListProd M a is

/-- If `K` commutes with `M i` for all `i ∈ l`, then `K` commutes with `pauliListProd M a l`. -/
theorem pauliListProd_comm {α : Type*} [Monoid α] {ι : Type*} {M : ι → α} {K : α}
    (a : ι → Bool) (l : List ι) (hcomm : ∀ i ∈ l, K * M i = M i * K) :
    K * pauliListProd M a l = pauliListProd M a l * K := by
  induction l with
  | nil => simp only [pauliListProd, mul_one, one_mul]
  | cons i is ih =>
    simp only [pauliListProd]
    have hi : K * (if a i then M i else 1) = (if a i then M i else 1) * K := by
      cases a i
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
      · simp only [↓reduceIte]; exact hcomm i List.mem_cons_self
    rw [← mul_assoc, hi, mul_assoc,
      ih fun j hj => hcomm j (List.mem_cons_of_mem i hj), ← mul_assoc]

/-- Product law for generators that pairwise commute and square to `1` on `l`:
`pauliListProd M a l * pauliListProd M b l = pauliListProd M (fun i => xor (a i) (b i)) l`. -/
theorem pauliListProd_mul {α : Type*} [Monoid α] {ι : Type*} {M : ι → α}
    (a b : ι → Bool) (l : List ι)
    (hC : ∀ i ∈ l, ∀ j ∈ l, M i * M j = M j * M i) (hsq : ∀ i ∈ l, M i * M i = 1) :
    pauliListProd M a l * pauliListProd M b l =
      pauliListProd M (fun i => xor (a i) (b i)) l := by
  induction l with
  | nil => simp only [pauliListProd, mul_one]
  | cons i is ih =>
    simp only [pauliListProd]
    have hsw : pauliListProd M a is * (if b i then M i else 1) =
        (if b i then M i else 1) * pauliListProd M a is :=
      (pauliListProd_comm a is fun j hj => by
        cases b i
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
        · simp only [↓reduceIte]; exact hC i List.mem_cons_self j (List.mem_cons_of_mem i hj)).symm
    have hstep : (if a i then M i else 1) * (if b i then M i else 1) =
        if xor (a i) (b i) then M i else 1 := by
      cases a i <;> cases b i <;>
        simp only [Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_true,
          Bool.not_false, ↓reduceIte, one_mul, mul_one, hsq i List.mem_cons_self]
    rw [mul_assoc, ← mul_assoc (pauliListProd M a is), hsw, mul_assoc, ← mul_assoc, hstep,
      ih (fun j hj k hk => hC j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
        (fun j hj => hsq j (List.mem_cons_of_mem i hj))]

/-- Distinct Hermitian Pauli operators cannot be scalar multiples of one another. -/
theorem hermPauliOp_eq_smul_iff {N : ℕ} {p q : PauliVec N} {c : ℂ}
    (h : hermPauliOp p = c • hermPauliOp q) : p = q := by
  have hp1 : p.1 = q.1 := by
    have h1 : (toZModSpace (Fin N)).symm p.1 = (toZModSpace (Fin N)).symm q.1 := by
      have hcol := congrFun (congrFun h (0 : Fin N → Bool)) ((toZModSpace (Fin N)).symm p.1)
      rw [hermPauliOp, hermPauliOp, ← pauliString, ← pauliString] at hcol
      simp only [Matrix.smul_apply, pauliString_apply, zero_add, ↓reduceIte, smul_eq_mul] at hcol
      by_contra hne
      rw [ite_eq_right hne, mul_zero, mul_zero] at hcol
      have hs :
          (signVal ((toZModSpace (Fin N)).symm p.2 ⬝ᵥ (toZModSpace (Fin N)).symm p.1) : ℂ) ≠ 0 := by
        cases (toZModSpace (Fin N)).symm p.2 ⬝ᵥ (toZModSpace (Fin N)).symm p.1 <;> simp [signVal]
      exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hs hcol
    exact (toZModSpace (Fin N)).symm.injective h1
  have hp2 : p.2 = q.2 := by
    have hZ : pauliZPow ((toZModSpace (Fin N)).symm (p.2 + q.2)) =
        (c * Complex.I ^ yCount q * (-Complex.I) ^ yCount p) •
          (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      have hmul := congrArg (fun M =>
        ((-Complex.I) ^ yCount p • pauliXPow ((toZModSpace (Fin N)).symm q.1)) *
          M * pauliZPow ((toZModSpace (Fin N)).symm q.2)) h
      simp only [hermPauliOp, hp1, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
      have hL : Complex.I ^ yCount p * (-Complex.I) ^ yCount p = 1 := by
        rw [← mul_pow]
        simp only [mul_neg, Complex.I_mul_I, neg_neg, one_pow]
      have hmatL : pauliXPow ((toZModSpace (Fin N)).symm q.1) *
          (pauliXPow ((toZModSpace (Fin N)).symm q.1) *
            pauliZPow ((toZModSpace (Fin N)).symm p.2)) *
          pauliZPow ((toZModSpace (Fin N)).symm q.2) =
          pauliZPow ((toZModSpace (Fin N)).symm (p.2 + q.2)) := by
        rw [← Matrix.mul_assoc, pauliXPow_mul_self, Matrix.one_mul, pauliZPow_mul, ← map_add]
      have hmatR : pauliXPow ((toZModSpace (Fin N)).symm q.1) *
          (pauliXPow ((toZModSpace (Fin N)).symm q.1) *
            pauliZPow ((toZModSpace (Fin N)).symm q.2)) *
          pauliZPow ((toZModSpace (Fin N)).symm q.2) = 1 := by
        rw [← Matrix.mul_assoc, pauliXPow_mul_self, Matrix.one_mul, pauliZPow_mul_self]
      rw [hL, one_smul, hmatL, hmatR] at hmul
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
    have h0 := congrFun (congrFun hZ 0) 0
    simp only [pauliZPow_apply, ↓reduceIte, dotProduct_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h0
    funext i
    have hi := congrFun (congrFun hZ (Pi.single i true)) (Pi.single i true)
    simp only [pauliZPow_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, ← h0, dotProduct_single, Bool.mul_eq_and, Bool.and_true] at hi
    have hfalse : (toZModSpace (Fin N)).symm (p.2 + q.2) i = false := by
      cases hval : (toZModSpace (Fin N)).symm (p.2 + q.2) i
      · rfl
      · rw [hval, signVal_true, show (0 : Bool) = false from rfl, signVal_false,
          Complex.ofReal_neg, Complex.ofReal_one] at hi
        norm_num at hi
    have h0' : p.2 i + q.2 i = 0 := by
      rw [toZModSpace_symm_apply] at hfalse
      exact bitEquiv.injective (hfalse.trans rfl)
    have hadd := congrArg (· + q.2 i) h0'
    simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using hadd
  exact Prod.ext hp1 hp2

/-- Bridge to `LocalHamiltonian.pauliXPow`. -/
theorem hermPauliOp_of_X {N : ℕ} (a : Fin N → Bool) :
    hermPauliOp (toZModSpace (Fin N) a, 0) = pauliXPow a := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inr rfl), pow_zero, one_smul,
    LinearEquiv.symm_apply_apply, map_zero, pauliZPow_zero, Matrix.mul_one]

/-- Bridge to `LocalHamiltonian.pauliZPow`. -/
theorem hermPauliOp_of_Z {N : ℕ} (b : Fin N → Bool) :
    hermPauliOp (0, toZModSpace (Fin N) b) = pauliZPow b := by
  rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul,
    map_zero, LinearEquiv.symm_apply_apply, pauliXPow_zero, Matrix.one_mul]

/-- Bridge to `LocalHamiltonian.pauliXWithY`. -/
theorem hermPauliOp_eq_pauliXWithY {N : ℕ} {a : Fin N → Bool} {v : Fin N} (hv : a v = true) :
    hermPauliOp (toZModSpace (Fin N) a, Pi.single v 1) = pauliXWithY a v := by
  have hy : yCount (toZModSpace (Fin N) a, Pi.single v (1 : ZMod 2)) = 1 := by
    unfold yCount
    have hfilt : (Finset.univ.filter fun i : Fin N =>
        toZModSpace (Fin N) a i = 1 ∧ (Pi.single v (1 : ZMod 2) : Fin N → ZMod 2) i = 1) =
        {v} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h2⟩
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at h2; exact zero_ne_one h2
      · rintro rfl
        exact ⟨by simp only [toZModSpace_apply, hv, bitEquiv_symm_true],
          by simp only [Pi.single_eq_same]⟩
    rw [hfilt, Finset.card_singleton]
  rw [hermPauliOp, hy, pow_one, LinearEquiv.symm_apply_apply, ← bitEquiv_symm_true,
    ← toZModSpace_single, LinearEquiv.symm_apply_apply, pauliXWithY]

/-- `IsPauliStabilizer ψ p` holds when `hermPauliOp p` fixes `ψ` up to sign `±1`. -/
@[expose] def IsPauliStabilizer {N : ℕ} (ψ : Qubits N) (p : PauliVec N) : Prop :=
  ∃ s : Bool, hermPauliOp p *ᵥ ψ.ofLp = (if s then (-1 : ℂ) else 1) • ψ.ofLp

private lemma isPauliStabilizer_symp_zero {N : ℕ} {ψ : Qubits N} (hψ : ψ ≠ 0)
    {p q : PauliVec N} (hp : IsPauliStabilizer ψ p) (hq : IsPauliStabilizer ψ q) :
    pauliSymp p q = 0 := by
  rcases hp with ⟨sp, hsp⟩; rcases hq with ⟨sq, hsq⟩
  by_contra hne
  have hanti := hermPauliOp_mul_comm_iff p q
  rw [ite_eq_right hne] at hanti
  have h1 : (hermPauliOp p * hermPauliOp q) *ᵥ ψ.ofLp =
      ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp := by
    rw [← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_smul, hsp, smul_smul, mul_comm]
  have h2 : (hermPauliOp p * hermPauliOp q) *ᵥ ψ.ofLp =
      -(((if sq then (-1 : ℂ) else 1) * (if sp then (-1 : ℂ) else 1)) • ψ.ofLp) := by
    rw [hanti, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hsp, Matrix.mulVec_smul, hsq,
      smul_smul, smul_smul, mul_comm (if sq then (-1 : ℂ) else 1)]
    rw [neg_one_mul, neg_mul, neg_smul]
  rw [h1, mul_comm (if sq then (-1 : ℂ) else 1)] at h2
  have hzero :
      (2 * ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1))) • ψ.ofLp = 0 := by
    have hadd : ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp +
        ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp = 0 := by
      nth_rw 1 [h2]; exact neg_add_cancel _
    rw [← add_smul] at hadd
    simpa only [two_mul] using hadd
  have hcoeff : (2 * ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1))) ≠ 0 := by
    cases sp <;> cases sq <;> norm_num
  have hψ0 : ψ.ofLp = 0 := (smul_eq_zero.mp hzero).resolve_left hcoeff
  exact hψ (by ext z; exact congrFun hψ0 z)

/-- The identity Pauli `0` stabilizes every `N`-qubit state `ψ`. -/
theorem isPauliStabilizer_zero {N : ℕ} (ψ : Qubits N) : IsPauliStabilizer ψ 0 :=
  ⟨false, by
    rw [hermPauliOp_zero, Matrix.one_mulVec]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]⟩

/-- Pauli stabilizers of a state `ψ` are closed under addition in `PauliVec N`. -/
theorem isPauliStabilizer_add {N : ℕ} {ψ : Qubits N} {p q : PauliVec N}
    (hp : IsPauliStabilizer ψ p) (hq : IsPauliStabilizer ψ q) : IsPauliStabilizer ψ (p + q) := by
  by_cases hψ : ψ = 0
  · subst hψ
    exact ⟨false, by simp [Matrix.mulVec_zero, smul_zero]⟩
  have hcomm := isPauliStabilizer_symp_zero hψ hp hq
  rcases hp with ⟨sp, hsp⟩
  rcases hq with ⟨sq, hsq⟩
  obtain ⟨c, _, hc, hmul⟩ := hermPauliOp_mul_exists_phase p q
  have hc2 := hc hcomm
  have hact : c • (hermPauliOp (p + q) *ᵥ ψ.ofLp) =
      ((if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp := by
    rw [← Matrix.smul_mulVec, ← hmul, ← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_smul,
      hsp, smul_smul, mul_comm]
  have hcsq : c * c = 1 := by rcases hc2 with rfl | rfl <;> norm_num
  have hact' : hermPauliOp (p + q) *ᵥ ψ.ofLp =
      (c * (if sp then (-1 : ℂ) else 1) * (if sq then (-1 : ℂ) else 1)) • ψ.ofLp := by
    have := congrArg (fun v => c • v) hact
    simp only [smul_smul, hcsq, one_smul] at this
    simpa only [mul_assoc] using this
  rcases hc2 with rfl | rfl
  · exact ⟨sp ^^ sq, by cases sp <;> cases sq <;> simpa using hact'⟩
  · exact ⟨!(sp ^^ sq), by cases sp <;> cases sq <;> simpa using hact'⟩

/-- Pauli stabilizers of a state `ψ` are closed under `ZMod 2`-scalar multiplication. -/
theorem isPauliStabilizer_smul {N : ℕ} {ψ : Qubits N} (r : ZMod 2) {p : PauliVec N}
    (hp : IsPauliStabilizer ψ p) : IsPauliStabilizer ψ (r • p) := by
  fin_cases r
  · change IsPauliStabilizer ψ ((0 : ZMod 2) • p)
    rw [zero_smul]
    exact isPauliStabilizer_zero ψ
  · change IsPauliStabilizer ψ ((1 : ZMod 2) • p)
    rwa [one_smul]

/-- The unsigned stabilizer subspace `Stab(|ψ⟩) ≤ PauliVec N` (equal to `⊥` if `ψ = 0`). -/
@[expose] noncomputable def stabilizerSubspace {N : ℕ} (ψ : Qubits N) :
    Submodule (ZMod 2) (PauliVec N) :=
  if ψ = 0 then ⊥
  else
    { carrier := {p | IsPauliStabilizer ψ p}
      zero_mem' := isPauliStabilizer_zero ψ
      add_mem' := fun hp hq => isPauliStabilizer_add hp hq
      smul_mem' := fun r _ hp => isPauliStabilizer_smul r hp }

/-- For the zero vector `0 : Qubits N`, `stabilizerSubspace 0 = ⊥`. -/
@[simp] theorem stabilizerSubspace_zero {N : ℕ} :
    stabilizerSubspace (0 : Qubits N) = ⊥ := by
  unfold stabilizerSubspace
  exact ite_eq_left rfl

/-- For a nonzero state `ψ`, membership in `stabilizerSubspace ψ` is `IsPauliStabilizer ψ p`. -/
theorem mem_stabilizerSubspace_iff {N : ℕ} {ψ : Qubits N} (hψ : ψ ≠ 0) (p : PauliVec N) :
    p ∈ stabilizerSubspace ψ ↔ IsPauliStabilizer ψ p := by
  unfold stabilizerSubspace
  rw [ite_eq_right hψ]
  rfl

/-- The stabilizer subspace of any state is isotropic under `pauliSymp`. -/
theorem stabilizerSubspace_isotropic {N : ℕ} (ψ : Qubits N) :
    ∀ p ∈ stabilizerSubspace ψ, ∀ q ∈ stabilizerSubspace ψ, pauliSymp p q = 0 := by
  by_cases hψ : ψ = 0
  · intro p hp q _
    unfold stabilizerSubspace at hp
    rw [ite_eq_left hψ, Submodule.mem_bot] at hp
    subst hp
    unfold pauliSymp
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, add_zero,
      Finset.sum_const_zero]
  · intro p hp q hq
    exact isPauliStabilizer_symp_zero hψ ((mem_stabilizerSubspace_iff hψ p).mp hp)
      ((mem_stabilizerSubspace_iff hψ q).mp hq)

/-- The symplectic Pauli space `PauliVec N` has `𝔽₂`-dimension `2 * N`. -/
theorem finrank_pauliVec (N : ℕ) : Module.finrank (ZMod 2) (PauliVec N) = 2 * N := by
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; ring

/-- The canonical `𝔽₂`-linear isomorphism `PauliVec N →ₗ[ZMod 2] Dual (PauliVec N)` induced by the
nondegenerate symplectic form `pauliSymp`. -/
@[expose] def pauliSympToDual (N : ℕ) :
    PauliVec N →ₗ[ZMod 2] Module.Dual (ZMod 2) (PauliVec N) where
  toFun p :=
    { toFun := fun q => pauliSymp p q
      map_add' := pauliSymp_add_right p
      map_smul' := fun c q => pauliSymp_smul_right c p q }
  map_add' p₁ p₂ := LinearMap.ext fun q => pauliSymp_add_left p₁ p₂ q
  map_smul' c p := LinearMap.ext fun q => pauliSymp_smul_left c p q

/-- `pauliSympToDual N` is bijective by nondegeneracy of `pauliSymp`. -/
theorem pauliSympToDual_bijective (N : ℕ) : Function.Bijective (pauliSympToDual N) := by
  have hker : LinearMap.ker (pauliSympToDual N) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    exact pauliSymp_nondeg fun q => congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hp)) q
  have hinj : Function.Injective (pauliSympToDual N) := LinearMap.ker_eq_bot.mp hker
  have hdim : Module.finrank (ZMod 2) (PauliVec N) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (PauliVec N)) :=
    (Subspace.dual_finrank_eq).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Every isotropic subspace of `(PauliVec N, pauliSymp)` has `𝔽₂`-dimension at most `N`. -/
theorem isotropic_finrank_le {N : ℕ} (S : Submodule (ZMod 2) (PauliVec N))
    (hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0) :
    Module.finrank (ZMod 2) S ≤ N := by
  let Ψ : PauliVec N →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    S.subtype.dualMap.comp (pauliSympToDual N)
  have hΨ_surj : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_iff.mpr S.injective_subtype).comp (pauliSympToDual_bijective N).2
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, Subspace.dual_finrank_eq,
    finrank_pauliVec] at hrk
  have hsub : S ≤ LinearMap.ker Ψ := fun p hp =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨q, hq⟩ => hiso p hp q hq)
  have hle : Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (LinearMap.ker Ψ) :=
    Submodule.finrank_mono hsub
  omega

/-- The stabilizer subspace has dimension at most `N`. -/
theorem finrank_stabilizerSubspace_le {N : ℕ} (ψ : Qubits N) :
    Module.finrank (ZMod 2) (stabilizerSubspace ψ) ≤ N :=
  isotropic_finrank_le (stabilizerSubspace ψ) (stabilizerSubspace_isotropic ψ)

/-- The **stabilizer nullity** `ν(|ψ⟩) = N - dim_{𝔽₂} Stab(|ψ⟩) ∈ {0, …, N}`
(Beverland-Campbell-Howard-Kliuchnikov 2020). -/
@[expose] noncomputable def stabilizerNullity {N : ℕ} (ψ : Qubits N) : ℕ :=
  N - Module.finrank (ZMod 2) (stabilizerSubspace ψ)

/-! ### 2. Isotropic centralizer dimension bound -/

/-- **Isotropic Centralizer Dimension Bound:**
For `K` anticommuting pairs `(P₁ i, P₂ i)` in `PauliVec N` with `ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0`
for `i ≠ j` (without requiring `ω(P₂ i, P₂ j) = 0`) and any isotropic subspace `S`, putting
`B = {i | ∀ q ∈ S, ω(q, P₁ i) = ω(q, P₂ i) = 0}`, we have `finrank S + B.card ≤ N`. -/
theorem isotropic_centralizer_dim_le {N K : ℕ}
    (P₁ P₂ : Fin K → PauliVec N)
    (hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (S : Submodule (ZMod 2) (PauliVec N))
    (hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0)
    (B : Finset (Fin K))
    (hB : ∀ i ∈ B, ∀ q ∈ S, pauliSymp q (P₁ i) = 0 ∧ pauliSymp q (P₂ i) = 0) :
    Module.finrank (ZMod 2) S + B.card ≤ N := by
  let f : {i : Fin K // i ∈ B} → PauliVec N := fun i => P₁ i.val
  let T : Submodule (ZMod 2) (PauliVec N) := Submodule.span (ZMod 2) (Set.range f)
  have hrel : ∀ (s : PauliVec N), s ∈ S → ∀ (c : {i : Fin K // i ∈ B} → ZMod 2),
      s + ∑ i : {i : Fin K // i ∈ B}, c i • f i = 0 → ∀ i, c i = 0 := by
    intro s hs c hsum j
    have h0 : pauliSymp (s + ∑ i : {i : Fin K // i ∈ B}, c i • f i) (P₂ j.val) = 0 := by
      rw [hsum, pauliSymp_zero_left]
    rw [pauliSymp_add_left, (hB j.val j.property s hs).2, zero_add, pauliSymp_sum_left,
      Finset.sum_eq_single j] at h0
    · simpa only [f, pauliSymp_smul_left, hpair j.val, mul_one] using h0
    · intro i _ hij
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [pauliSymp_smul_left, show f i = P₁ i.val from rfl, (hcomm i.val j.val hne).2, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  have hli : LinearIndependent (ZMod 2) f :=
    Fintype.linearIndependent_iff.mpr fun c hc => hrel 0 S.zero_mem c (by rwa [zero_add])
  have hdisj : S ⊓ T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxS, hxT⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hxT
    have hc0 := hrel x hxS c (by rw [hc, pauliVec_add_self])
    rw [← hc]
    exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
  have hW_iso : ∀ p ∈ S ⊔ T, ∀ q ∈ S ⊔ T, pauliSymp p q = 0 := by
    have hspan_zero : ∀ p : PauliVec N, (∀ i : {i : Fin K // i ∈ B}, pauliSymp p (f i) = 0) →
        ∀ t ∈ T, pauliSymp p t = 0 := fun p hp t ht =>
      Submodule.span_induction
        (fun _ ⟨i, hi⟩ => hi ▸ hp i) (pauliSymp_zero_right p)
        (fun _ _ _ _ hx hy => by rw [pauliSymp_add_right, hx, hy, add_zero])
        (fun _ _ _ hx => by rw [pauliSymp_smul_right, hx, mul_zero]) ht
    have hST : ∀ p ∈ S, ∀ t ∈ T, pauliSymp p t = 0 := fun p hp =>
      hspan_zero p fun i => (hB i.val i.property p hp).1
    have hTT : ∀ t₁ ∈ T, ∀ t₂ ∈ T, pauliSymp t₁ t₂ = 0 := fun t₁ ht₁ t₂ ht₂ =>
      Submodule.span_induction
        (fun _ ⟨i, hi⟩ => hi ▸ hspan_zero (f i) (fun j => by
          by_cases h : i.val = j.val
          · rw [show f j = f i from congrArg P₁ h.symm]
            exact pauliSymp_self _
          · exact (hcomm i.val j.val h).1) t₂ ht₂)
        (pauliSymp_zero_left t₂)
        (fun _ _ _ _ hx hy => by rw [pauliSymp_add_left, hx, hy, add_zero])
        (fun _ _ _ hx => by rw [pauliSymp_smul_left, hx, mul_zero]) ht₁
    intro p hp q hq
    obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hq
    rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right, hiso s₁ hs₁ s₂ hs₂,
      hST s₁ hs₁ t₂ ht₂, pauliSymp_comm t₁ s₂, hST s₂ hs₂ t₁ ht₁, hTT t₁ ht₁ t₂ ht₂]
    simp only [add_zero]
  have hdimW := isotropic_finrank_le (S ⊔ T) hW_iso
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hdisj, finrank_bot, add_zero] at hsup
  have hdimT : Module.finrank (ZMod 2) T = B.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  omega

/-! ### 3. Adaptive Clifford + `T` circuits and nullity subadditivity -/

/-- A unitary `U` is **Clifford** if it maps every Hermitian Pauli operator to `± hermPauliOp q`. -/
@[expose] def IsCliffordUnitary {N : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ) : Prop :=
  ∀ p : PauliVec N, ∃ (q : PauliVec N) (s : Bool),
    U.val * hermPauliOp p * U.valᴴ = (if s then (-1 : ℂ) else 1) • hermPauliOp q

/-- The identity matrix is a Clifford unitary. -/
theorem isCliffordUnitary_one (N : ℕ) : IsCliffordUnitary (1 : unitaryGroup (Fin N → Bool) ℂ) := by
  intro p
  refine ⟨p, false, ?_⟩
  simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    Bool.false_eq_true, ↓reduceIte, one_smul]

/-- The product of two Clifford unitaries is a Clifford unitary. -/
theorem isCliffordUnitary_mul {N : ℕ} {U V : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) : IsCliffordUnitary (U * V) := by
  intro p
  obtain ⟨q₁, s₁, h1⟩ := hV p
  obtain ⟨q₂, s₂, h2⟩ := hU q₁
  refine ⟨q₂, xor s₁ s₂, ?_⟩
  have hconj : (U * V).val * hermPauliOp p * (U * V).valᴴ =
      U.val * (V.val * hermPauliOp p * V.valᴴ) * U.valᴴ := by
    change (U.val * V.val) * hermPauliOp p * (U.val * V.val)ᴴ = _
    rw [Matrix.conjTranspose_mul]
    noncomm_ring
  rw [hconj, h1, Matrix.mul_smul, Matrix.smul_mul, h2, smul_smul]
  congr 1
  cases s₁ <;> cases s₂ <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte] <;> norm_num

private lemma isCliffordUnitary_conj_inj {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (f : PauliVec N → PauliVec N) (s : PauliVec N → Bool)
    (hfs : ∀ p, U.val * hermPauliOp p * U.valᴴ =
      (if s p then (-1 : ℂ) else 1) • hermPauliOp (f p)) :
    Function.Injective f := by
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  intro p₁ p₂ hfeq
  have hconj : U.val * hermPauliOp p₁ * U.valᴴ =
      ((if s p₁ then (-1 : ℂ) else 1) * (if s p₂ then (-1 : ℂ) else 1)) •
        (U.val * hermPauliOp p₂ * U.valᴴ) := by
    rw [hfs p₁, hfeq, hfs p₂, smul_smul]
    congr 1
    cases s p₁ <;> cases s p₂ <;> norm_num
  have hmul := congrArg (fun M => U.valᴴ * M * U.val) hconj
  have hsimp (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
      U.valᴴ * (U.val * M * U.valᴴ) * U.val = M := by
    calc U.valᴴ * (U.val * M * U.valᴴ) * U.val = (U.valᴴ * U.val) * M * (U.valᴴ * U.val) := by
          noncomm_ring
      _ = M := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_smul, Matrix.smul_mul, hsimp, hsimp] at hmul
  exact hermPauliOp_eq_smul_iff hmul

/-- The adjoint (inverse) of a Clifford unitary is a Clifford unitary. -/
theorem isCliffordUnitary_star {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) : IsCliffordUnitary (star U) := by
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  choose f s hfs using hU
  have hf_surj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp (isCliffordUnitary_conj_inj f s hfs)
  intro p
  obtain ⟨q, hfq⟩ := hf_surj p
  refine ⟨q, s q, ?_⟩
  have hcoe : (star U).val = U.valᴴ := Matrix.star_eq_conjTranspose U.val
  rw [hcoe, Matrix.conjTranspose_conjTranspose]
  have hmul := congrArg (fun M => U.valᴴ * M * U.val) (hfs q)
  rw [hfq] at hmul
  have hsimpL : U.valᴴ * (U.val * hermPauliOp q * U.valᴴ) * U.val = hermPauliOp q := by
    calc U.valᴴ * (U.val * hermPauliOp q * U.valᴴ) * U.val =
          (U.valᴴ * U.val) * hermPauliOp q * (U.valᴴ * U.val) := by noncomm_ring
      _ = hermPauliOp q := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [hsimpL, Matrix.mul_smul, Matrix.smul_mul] at hmul
  have hmul2 := congrArg (fun M => (if s q then (-1 : ℂ) else 1) • M) hmul
  have hsq : (if s q then (-1 : ℂ) else 1) * (if s q then (-1 : ℂ) else 1) = 1 := by
    cases s q <;> norm_num
  rw [smul_smul, hsq, one_smul] at hmul2
  exact hmul2.symm

/-- Every Hermitian Pauli operator `hermPauliOp p` belongs to the unitary group. -/
theorem hermPauliOp_mem_unitaryGroup {N : ℕ} (p : PauliVec N) :
    hermPauliOp p ∈ unitaryGroup (Fin N → Bool) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, (hermPauliOp_isHermitian p).eq, hermPauliOp_mul_self])

/-- A Hermitian Pauli operator `hermPauliOp p` bundled as a unitary matrix. -/
@[expose] noncomputable def hermPauliOpUnitary {N : ℕ} (p : PauliVec N) :
    unitaryGroup (Fin N → Bool) ℂ :=
  ⟨hermPauliOp p, hermPauliOp_mem_unitaryGroup p⟩

/-- Every Hermitian Pauli operator is a Clifford unitary. -/
theorem isCliffordUnitary_hermPauliOpUnitary {N : ℕ} (q : PauliVec N) :
    IsCliffordUnitary (hermPauliOpUnitary q) := by
  intro p
  refine ⟨p, decide (pauliSymp q p ≠ 0), ?_⟩
  change hermPauliOp q * hermPauliOp p * (hermPauliOp q)ᴴ = _
  rw [(hermPauliOp_isHermitian q).eq, hermPauliOp_mul_comm_iff q p, Matrix.smul_mul,
    Matrix.mul_assoc, hermPauliOp_mul_self, Matrix.mul_one]
  by_cases h : pauliSymp q p = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

/-- The `X`-type Pauli string `pauliXPow a` bundled as a unitary matrix. -/
@[expose] def pauliXUnitary {N : ℕ} (a : Fin N → Bool) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨pauliXPow a, pauliXPow_mem_unitaryGroup a⟩

/-- Every `X`-type Pauli string `pauliXUnitary a` is a Clifford unitary. -/
theorem isCliffordUnitary_pauliXUnitary {N : ℕ} (a : Fin N → Bool) :
    IsCliffordUnitary (pauliXUnitary a) := by
  have heq : pauliXUnitary a = hermPauliOpUnitary (toZModSpace (Fin N) a, 0) :=
    Subtype.ext (hermPauliOp_of_X a).symm
  rw [heq]
  exact isCliffordUnitary_hermPauliOpUnitary _

/-- Single-qubit `T` gate `diag(1, ζ₈)` on wire `q` of an `N`-qubit register. -/
@[expose] noncomputable def tGateUnitary {N : ℕ} (q : Fin N) : unitaryGroup (Fin N → Bool) ℂ :=
  tTwistUnitary {q}

/-- An adaptive Clifford + `T` circuit on `N` qubits with at most `t` `T`-gates along every
measurement trajectory and arbitrary mid-circuit Pauli measurements with classical feed-forward. -/
inductive AdaptiveCliffordT (N : ℕ) : ℕ → Type where
  /-- Terminate and output the current state (consuming no further `T`-gates). -/
  | halt {t : ℕ} : AdaptiveCliffordT N t
  /-- Apply a Clifford unitary and continue. -/
  | clifford {t : ℕ} (U : unitaryGroup (Fin N → Bool) ℂ) (hU : IsCliffordUnitary U)
      (next : AdaptiveCliffordT N t) : AdaptiveCliffordT N t
  /-- Apply a single-qubit `T` gate on wire `q`, consuming one `T`-gate budget unit. -/
  | tGate {t : ℕ} (q : Fin N) (next : AdaptiveCliffordT N t) : AdaptiveCliffordT N (t + 1)
  /-- Projectively measure `hermPauliOp p` and branch adaptively on the `±1` outcome. -/
  | pauliMeas {t : ℕ} (p : PauliVec N)
      (onPos onNeg : AdaptiveCliffordT N t) : AdaptiveCliffordT N t

/-- Positive-probability measurement trajectories `(prob, ψ_out)` of an adaptive Clifford + `T`
circuit starting from input state `ψ`. -/
@[expose] noncomputable def AdaptiveCliffordT.branches {N : ℕ} :
    ∀ {t : ℕ}, AdaptiveCliffordT N t → Qubits N → List (ℝ × Qubits N)
  | _, .halt, ψ => [(1, ψ)]
  | _, .clifford U _ next, ψ => next.branches (unitaryEquiv U ψ)
  | _, .tGate q next, ψ => next.branches (unitaryEquiv (tGateUnitary q) ψ)
  | _, .pauliMeas p onPos onNeg, ψ =>
    let φPos : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)
    let φNeg : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)
    let pPos : ℝ := ‖φPos‖ ^ 2
    let pNeg : ℝ := ‖φNeg‖ ^ 2
    (if pPos = 0 then []
      else (onPos.branches (((‖φPos‖⁻¹ : ℝ) : ℂ) • φPos)).map fun b => (pPos * b.1, b.2)) ++
    (if pNeg = 0 then []
      else (onNeg.branches (((‖φNeg‖⁻¹ : ℝ) : ℂ) • φNeg)).map fun b => (pNeg * b.1, b.2))

/-- The output density matrix of an adaptive Clifford + `T` circuit started in `|0^N⟩`. -/
@[expose] noncomputable def AdaptiveCliffordT.outputDensityMatrix {N t : ℕ}
    (C : AdaptiveCliffordT N t) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((C.branches (ket (fun _ => false))).map fun b => (b.1 : ℂ) • pureState b.2).sum

/-- Partial trace over the `a` ancilla qubits of an `(n + a)`-qubit operator. -/
@[expose] def partialTraceAnc (n a : ℕ)
    (ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∑ z : Fin a → Bool, ρ (Fin.append x z) (Fin.append y z)

/-- The reduced `n`-qubit system density matrix `Tr_A(|ψ⟩⟨ψ|)` of a pure state on `n + a` qubits. -/
@[expose] noncomputable def systemReducedState (n a : ℕ) (ψ : Qubits (n + a)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceAnc n a (pureState ψ)

/-- The reduced `n`-qubit system density matrix produced by an adaptive Clifford + `T` circuit
on `n` system qubits and `a` clean ancillas. -/
@[expose] noncomputable def AdaptiveCliffordT.outputSystemState (n a : ℕ) {t : ℕ}
    (C : AdaptiveCliffordT (n + a) t) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  partialTraceAnc n a C.outputDensityMatrix

private lemma isDensityMatrix_partialTraceAnc {n a : ℕ}
    {ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceAnc n a ρ) := by
  let e : (Fin n → Bool) × (Fin a → Bool) ≃ (Fin (n + a) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
      left_inv := fun ⟨_, _⟩ => by
        ext i <;> [exact Fin.append_left _ _ i; exact Fin.append_right _ _ i]
      right_inv := fun z => by
        funext q; exact Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun j => Fin.append_right _ _ j) q }
  let ρ' : Matrix ((Fin n → Bool) × (Fin a → Bool)) ((Fin n → Bool) × (Fin a → Bool)) ℂ :=
    ρ.submatrix e e
  have hρ' : IsDensityMatrix ρ' := by
    refine ⟨hρ.posSemidef.submatrix e, ?_⟩
    rw [Matrix.trace, ← hρ.trace_eq_one, Matrix.trace]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have htr : partialTraceAnc n a ρ = partialTraceRight ρ' := by
    ext x y
    simp only [partialTraceAnc, partialTraceRight_apply, ρ', Matrix.submatrix_apply, e,
      Equiv.coe_fn_mk]
  rw [htr]
  exact hρ'.partialTraceRight

/-- For any unit state `ψ` on `n + a` qubits, `systemReducedState n a ψ` is a density matrix. -/
theorem isDensityMatrix_systemReducedState {n a : ℕ} {ψ : Qubits (n + a)}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (systemReducedState n a ψ) :=
  isDensityMatrix_partialTraceAnc (isDensityMatrix_pureState hψ)

/-- Tracing out `0` ancilla qubits leaves an `(n + 0)`-qubit matrix unchanged. -/
theorem partialTraceAnc_zero (n : ℕ)
    (ρ : Matrix (Fin (n + 0) → Bool) (Fin (n + 0) → Bool) ℂ) :
    partialTraceAnc n 0 ρ = ρ := by
  have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {fun j => Fin.elim0 j} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext j
    exact Fin.elim0 j
  have happ (x : Fin n → Bool) (z : Fin 0 → Bool) : Fin.append x z = x := by
    funext i
    have hi : Fin.castAdd 0 i = i := Fin.ext rfl
    conv_lhs => rw [← hi, Fin.append_left]
  ext x y
  rw [partialTraceAnc, huniv, Finset.sum_singleton, happ, happ]

private lemma stabilizerNullity_ket_zero (N : ℕ) :
    stabilizerNullity (ket (fun _ : Fin N => false)) = 0 := by
  unfold stabilizerNullity
  have hne : (ket (fun _ : Fin N => false) : Qubits N) ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [norm_ket, norm_zero] at this; exact one_ne_zero this
  let emb : (Fin N → ZMod 2) →ₗ[ZMod 2] PauliVec N := LinearMap.inr (ZMod 2) _ _
  have hsub : LinearMap.range emb ≤ stabilizerSubspace (ket (fun _ : Fin N => false)) := by
    rintro _ ⟨b, rfl⟩
    rw [mem_stabilizerSubspace_iff hne]
    refine ⟨false, ?_⟩
    have hZ : hermPauliOp (0, b) = pauliZPow ((toZModSpace (Fin N)).symm b) := by
      rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul, map_zero,
        pauliXPow_zero, Matrix.one_mul]
    change hermPauliOp (0, b) *ᵥ (ket (fun _ => false)).ofLp = _
    rw [hZ]
    ext y
    simp only [Matrix.mulVec, dotProduct, pauliZPow_apply, ket_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Bool.false_eq_true,
      one_mul]
    split_ifs with hy
    · subst hy
      have hdot : (∑ i : Fin N, (toZModSpace (Fin N)).symm b i * false) = false := by
        change (toZModSpace (Fin N)).symm b ⬝ᵥ (0 : Fin N → Bool) = false; exact dotProduct_zero _
      rw [hdot, signVal_false, Complex.ofReal_one, mul_one]
    · simp only [mul_zero]
  have hdim : N ≤ Module.finrank (ZMod 2) (stabilizerSubspace (ket (fun _ : Fin N => false))) := by
    have hinj : Function.Injective emb := fun _ _ h => congrArg Prod.snd h
    have hr : Module.finrank (ZMod 2) (LinearMap.range emb) = N := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have hle := Submodule.finrank_mono hsub
    omega
  omega

/-- Clifford unitaries do not increase stabilizer nullity. -/
theorem stabilizerNullity_clifford_le {N : ℕ} {U : unitaryGroup (Fin N → Bool) ℂ}
    (hU : IsCliffordUnitary U) (ψ : Qubits N) :
    stabilizerNullity (unitaryEquiv U ψ) ≤ stabilizerNullity ψ := by
  by_cases hψ_ne : ψ = 0
  · subst hψ_ne
    simp only [map_zero, le_refl]
  have hUψ_ne : unitaryEquiv U ψ ≠ 0 := fun h => hψ_ne (by
    have hn := congrArg norm h
    rw [(unitaryEquiv U).norm_map, norm_zero, norm_eq_zero] at hn
    exact hn)
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  choose f s hfs using hU
  have hf_mem : ∀ p ∈ stabilizerSubspace ψ, f p ∈ stabilizerSubspace (unitaryEquiv U ψ) := by
    intro p hp
    rw [mem_stabilizerSubspace_iff hUψ_ne]
    rcases (mem_stabilizerSubspace_iff hψ_ne p).mp hp with ⟨sp, hsp⟩
    have hact : (if s p then (-1 : ℂ) else 1) • (hermPauliOp (f p) *ᵥ (unitaryEquiv U ψ).ofLp) =
        (if sp then (-1 : ℂ) else 1) • (unitaryEquiv U ψ).ofLp := by
      rw [← Matrix.smul_mulVec, ← hfs p, unitaryEquiv_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hsp,
        Matrix.mulVec_smul]
    have hact' := congrArg (fun v => (if s p then (-1 : ℂ) else 1) • v) hact
    simp only [smul_smul] at hact'
    refine ⟨s p ^^ sp, ?_⟩
    cases hsp_val : s p <;> cases sp <;> rw [hsp_val] at hact' <;>
      simpa only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
        one_smul] using hact'
  have hf_inj : Function.Injective f := isCliffordUnitary_conj_inj f s hfs
  have hf_add : ∀ p₁ p₂ : PauliVec N, f (p₁ + p₂) = f p₁ + f p₂ := by
    intro p₁ p₂
    obtain ⟨c₁, hc₁4, _, hmul₁⟩ := hermPauliOp_mul_exists_phase p₁ p₂
    obtain ⟨c₂, _, _, hmul₂⟩ := hermPauliOp_mul_exists_phase (f p₁) (f p₂)
    have hLHS : U.val * (hermPauliOp p₁ * hermPauliOp p₂) * U.valᴴ =
        (c₁ * (if s (p₁ + p₂) then (-1 : ℂ) else 1)) • hermPauliOp (f (p₁ + p₂)) := by
      rw [hmul₁, Matrix.mul_smul, Matrix.smul_mul, hfs (p₁ + p₂), smul_smul]
    have hRHS : U.val * (hermPauliOp p₁ * hermPauliOp p₂) * U.valᴴ =
        ((if s p₁ then (-1 : ℂ) else 1) * (if s p₂ then (-1 : ℂ) else 1) * c₂) •
          hermPauliOp (f p₁ + f p₂) := by
      have hsplit : U.val * (hermPauliOp p₁ * hermPauliOp p₂) * U.valᴴ =
          (U.val * hermPauliOp p₁ * U.valᴴ) * (U.val * hermPauliOp p₂ * U.valᴴ) := by
        calc U.val * (hermPauliOp p₁ * hermPauliOp p₂) * U.valᴴ
            = U.val * hermPauliOp p₁ * (U.valᴴ * U.val) * hermPauliOp p₂ * U.valᴴ := by
              rw [hU2, Matrix.mul_one]
              noncomm_ring
          _ = (U.val * hermPauliOp p₁ * U.valᴴ) * (U.val * hermPauliOp p₂ * U.valᴴ) := by
              simp only [Matrix.mul_assoc]
      rw [hsplit, hfs p₁, hfs p₂, Matrix.smul_mul, Matrix.mul_smul, hmul₂, smul_smul, smul_smul]
    have hden_ne : c₁ * (if s (p₁ + p₂) then (-1 : ℂ) else 1) ≠ 0 :=
      mul_ne_zero (by rcases hc₁4 with rfl | rfl | rfl | rfl <;> norm_num [Complex.I_ne_zero])
        (by cases s (p₁ + p₂) <;> norm_num)
    have h' := congrArg (fun M => (c₁ * (if s (p₁ + p₂) then (-1 : ℂ) else 1))⁻¹ • M)
      (hLHS.symm.trans hRHS)
    simp only [smul_smul, inv_mul_cancel₀ hden_ne, one_smul] at h'
    exact hermPauliOp_eq_smul_iff h'
  let L : stabilizerSubspace ψ →ₗ[ZMod 2] stabilizerSubspace (unitaryEquiv U ψ) :=
    { toFun := fun x => ⟨f x.val, hf_mem x.val x.property⟩
      map_add' := fun x y => Subtype.ext (hf_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (by
        fin_cases r
        · change f ((0 : ZMod 2) • x.val) = (0 : ZMod 2) • f x.val
          rw [zero_smul, zero_smul]
          have h0 := hf_add 0 0
          rw [add_zero, pauliVec_add_self] at h0
          exact h0
        · change f ((1 : ZMod 2) • x.val) = (1 : ZMod 2) • f x.val
          rw [one_smul, one_smul]) }
  have hle : Module.finrank (ZMod 2) (stabilizerSubspace ψ) ≤
      Module.finrank (ZMod 2) (stabilizerSubspace (unitaryEquiv U ψ)) := by
    rw [← LinearMap.finrank_range_of_inj (f := L)
      (fun x y h => Subtype.ext (hf_inj (congrArg Subtype.val h)))]
    exact Submodule.finrank_le (LinearMap.range L)
  unfold stabilizerNullity
  omega

private lemma tGateUnitary_comm_of_symp_zero {N : ℕ} (q : Fin N) (p : PauliVec N)
    (hcomm : pauliSymp p (0, Pi.single q 1) = 0) :
    (tGateUnitary q).val * hermPauliOp p = hermPauliOp p * (tGateUnitary q).val := by
  have hp1 : p.1 q = 0 := by
    unfold pauliSymp at hcomm
    rw [Finset.sum_eq_single q] at hcomm
    · simpa only [Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero, add_zero] using hcomm
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, mul_zero, Pi.zero_apply, add_zero]
    · intro hm; exact absurd (Finset.mem_univ q) hm
  have hxq : (toZModSpace (Fin N)).symm p.1 q = false := by
    simp only [toZModSpace_symm_apply, hp1]; rfl
  ext y z
  dsimp only [tGateUnitary, tTwistUnitary, hermPauliOp]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, ← pauliString, pauliString_apply]
  congr 1
  split_ifs with h
  · subst h
    have hyq : (y + (toZModSpace (Fin N)).symm p.1) q = y q := by
      change (y q ^^ (toZModSpace (Fin N)).symm p.1 q) = y q; rw [hxq, Bool.xor_false]
    have hd : tTwistDiag {q} y = tTwistDiag {q} (y + (toZModSpace (Fin N)).symm p.1) := by
      simp only [tTwistDiag, Finset.prod_singleton, hyq]
    rw [hd]; ring
  · simp only [mul_zero, zero_mul]

private lemma stabilizerNullity_tGate_le {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    stabilizerNullity (unitaryEquiv (tGateUnitary q) ψ) ≤ stabilizerNullity ψ + 1 := by
  by_cases hψ_ne : ψ = 0
  · subst hψ_ne
    simp only [map_zero, Nat.le_add_right]
  have hTψ_ne : unitaryEquiv (tGateUnitary q) ψ ≠ 0 := fun h => hψ_ne (by
    have hn := congrArg norm h
    rw [(unitaryEquiv _).norm_map, norm_zero, norm_eq_zero] at hn
    exact hn)
  let φ : stabilizerSubspace ψ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => pauliSymp x.val (0, Pi.single q 1)
      map_add' := fun x y => pauliSymp_add_left x.val y.val _
      map_smul' := fun c x => pauliSymp_smul_left c x.val _ }
  have hker_sub : (LinearMap.ker φ).map (stabilizerSubspace ψ).subtype ≤
      stabilizerSubspace (unitaryEquiv (tGateUnitary q) ψ) := by
    rintro p ⟨⟨p, hp⟩, hker, rfl⟩
    rw [mem_stabilizerSubspace_iff hTψ_ne]
    rcases (mem_stabilizerSubspace_iff hψ_ne p).mp hp with ⟨sp, hsp⟩
    refine ⟨sp, ?_⟩
    change hermPauliOp p *ᵥ (unitaryEquiv (tGateUnitary q) ψ).ofLp = _
    rw [unitaryEquiv_apply, Matrix.mulVec_mulVec, ← tGateUnitary_comm_of_symp_zero q p hker,
      ← Matrix.mulVec_mulVec, hsp, Matrix.mulVec_smul]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤
      Module.finrank (ZMod 2) (stabilizerSubspace (unitaryEquiv (tGateUnitary q) ψ)) := by
    rw [← Submodule.finrank_map_subtype_eq (stabilizerSubspace ψ) (LinearMap.ker φ)]
    exact Submodule.finrank_mono hker_sub
  unfold stabilizerNullity
  omega

private lemma stabilizerNullity_pauliProj_le {N : ℕ} (p : PauliVec N) (b : Bool)
    {ψ : Qubits N} (hψ : ‖ψ‖ = 1)
    (hφ : WithLp.toLp 2 (((1 / 2 : ℂ) •
      (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp) ≠ 0) :
    let φ : Qubits N := WithLp.toLp 2
      (((1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp)
    stabilizerNullity (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) ≤ stabilizerNullity ψ := by
  intro φ
  have hψ_ne : ψ ≠ 0 := fun h => by
    rw [h, norm_zero] at hψ
    exact zero_ne_one hψ
  have hnorm_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  set ψ' : Qubits N := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
  have hψ'_ne : ψ' ≠ 0 := smul_ne_zero (by exact_mod_cast inv_ne_zero hnorm_pos.ne') hφ
  set s : ℂ := if b then -1 else 1
  have hs2 : s * s = 1 := by cases b <;> norm_num [s]
  let projM : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 + s • hermPauliOp p)
  have hP_proj : hermPauliOp p * projM = s • projM := by
    dsimp only [projM]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hermPauliOp_mul_self,
      smul_add, smul_smul, smul_smul, smul_add, smul_smul]
    have h1 : (1 / 2 : ℂ) = s * (1 / 2 : ℂ) * s := by
      calc (1 / 2 : ℂ) = (s * s) * (1 / 2 : ℂ) := by rw [hs2, one_mul]
        _ = s * (1 / 2 : ℂ) * s := by ring
    rw [mul_comm (1 / 2 : ℂ) s, add_comm]
    congr 1
    rw [← h1]
  have hp_stab : p ∈ stabilizerSubspace ψ' := by
    rw [mem_stabilizerSubspace_iff hψ'_ne]
    refine ⟨b, ?_⟩
    dsimp only [ψ', φ]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
    change (((‖φ‖⁻¹ : ℝ) : ℂ) • (hermPauliOp p *ᵥ (projM *ᵥ ψ.ofLp))) = _
    rw [Matrix.mulVec_mulVec, hP_proj, Matrix.smul_mulVec, smul_comm]
  let χ : stabilizerSubspace ψ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => pauliSymp x.val p
      map_add' := fun x y => pauliSymp_add_left x.val y.val p
      map_smul' := fun c x => pauliSymp_smul_left c x.val p }
  have hker_sub : (LinearMap.ker χ).map (stabilizerSubspace ψ).subtype ≤ stabilizerSubspace ψ' := by
    rintro q ⟨⟨q, hq⟩, hcomm, rfl⟩
    rw [mem_stabilizerSubspace_iff hψ'_ne]
    rcases (mem_stabilizerSubspace_iff hψ_ne q).mp hq with ⟨sq, hsq⟩
    have hQproj : hermPauliOp q * projM = projM * hermPauliOp q := by
      dsimp only [projM]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hermPauliOp_mul_comm_iff q p,
        ite_eq_left (show pauliSymp q p = 0 from hcomm), one_smul]
    refine ⟨sq, ?_⟩
    dsimp only [ψ', φ]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul]
    change (((‖φ‖⁻¹ : ℝ) : ℂ) • (hermPauliOp q *ᵥ (projM *ᵥ ψ.ofLp))) = _
    rw [Matrix.mulVec_mulVec, hQproj, ← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_smul, smul_comm]
  have hrk := LinearMap.finrank_range_add_finrank_ker χ
  have hmap := Submodule.finrank_map_subtype_eq (stabilizerSubspace ψ) (LinearMap.ker χ)
  unfold stabilizerNullity
  by_cases hrange : LinearMap.range χ = ⊥
  · have hr0 : Module.finrank (ZMod 2) (LinearMap.range χ) = 0 := by rw [hrange, finrank_bot]
    have hle := Submodule.finrank_mono hker_sub
    omega
  · obtain ⟨_, ⟨⟨g, hg⟩, rfl⟩, hg_ne⟩ : ∃ y ∈ LinearMap.range χ, y ≠ 0 := by
      by_contra h
      push Not at h
      exact hrange ((Submodule.eq_bot_iff _).mpr h)
    let K' := (LinearMap.ker χ).map (stabilizerSubspace ψ).subtype
    have hp_not : p ∉ K' := by
      rintro ⟨⟨p', hpS⟩, _, hp_eq⟩
      exact hg_ne (stabilizerSubspace_isotropic ψ g hg p (hp_eq ▸ hpS))
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range χ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
    have hK'_sub : K' ⊔ Submodule.span (ZMod 2) {p} ≤ stabilizerSubspace ψ' :=
      sup_le hker_sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp_stab))
    have hdisj : K' ⊓ Submodule.span (ZMod 2) {p} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxK, hxP⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxP
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · exact zero_smul _ _
      · rw [one_smul] at hxK
        exact absurd hxK hp_not
    have hp_ne0 : p ≠ 0 := fun h0 => hp_not (h0 ▸ Submodule.zero_mem _)
    have hK'_eq : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) (LinearMap.ker χ) := hmap
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq K' (Submodule.span (ZMod 2) {p})
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hp_ne0] at hsup
    have h1 := Submodule.finrank_mono hK'_sub
    omega

private lemma pauliProj_norm_sq_sum {N : ℕ} (p : PauliVec N) (ψ : Qubits N) :
    ‖WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)‖ ^ 2 +
      ‖WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)‖ ^ 2 = ‖ψ‖ ^ 2 := by
  set φPos : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)
  set φNeg : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)
  have hadd : φPos + φNeg = ψ := by
    ext x
    have h1 : (1 / 2 : ℂ) • (1 + hermPauliOp p) + (1 / 2 : ℂ) • (1 - hermPauliOp p) = 1 := by
      rw [← smul_add]
      have h2 : (1 + hermPauliOp p) + (1 - hermPauliOp p) = (2 : ℂ) • (1 : Matrix _ _ ℂ) := by
        rw [two_smul]; abel
      rw [h2, smul_smul]; norm_num
    have hvec : (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp) +
        (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp) = ψ.ofLp := by
      rw [← Matrix.add_mulVec, h1, Matrix.one_mulVec]
    exact congrFun hvec x
  have horth : inner ℂ φPos φNeg = 0 := by
    let P1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 + hermPauliOp p)
    let P2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (1 / 2 : ℂ) • (1 - hermPauliOp p)
    have hP1h : P1ᴴ = P1 := by
      dsimp only [P1]
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, (hermPauliOp_isHermitian p).eq]
      congr 1; simp only [one_div, star_inv₀, Complex.star_def, map_ofNat]
    have hP12 : P1 * P2 = 0 := by
      dsimp only [P1, P2]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one, hermPauliOp_mul_self]
      have : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) - hermPauliOp p +
          (hermPauliOp p - 1) = 0 := by abel
      rw [this, smul_zero]
    rw [PiLp.inner_apply]
    have hsum : (∑ x : Fin N → Bool, inner ℂ (φPos.ofLp x) (φNeg.ofLp x)) =
        ∑ y : Fin N → Bool, star (ψ.ofLp y) * ((P1ᴴ * P2) *ᵥ ψ.ofLp) y := by
      have hinner_eq : ∀ x, inner ℂ (φPos.ofLp x) (φNeg.ofLp x) =
          star ((P1 *ᵥ ψ.ofLp) x) * (P2 *ᵥ ψ.ofLp) x := fun x => by
        rw [RCLike.inner_apply', ← Complex.star_def]
      sum_ring [hinner_eq, Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    rw [hsum, hP1h, hP12, Matrix.zero_mulVec]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hnorm_add := @norm_add_sq ℂ _ _ _ _ φPos φNeg
  rw [hadd, horth, map_zero, mul_zero, add_zero] at hnorm_add
  linarith

private lemma branches_invariants {N t : ℕ} (C : AdaptiveCliffordT N t) :
    ∀ {ψ : Qubits N}, ‖ψ‖ = 1 →
      ((C.branches ψ).map Prod.fst).sum = 1 ∧
      ∀ b ∈ C.branches ψ,
        0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ stabilizerNullity ψ + t := by
  induction C with
  | halt =>
    intro ψ hψ
    refine ⟨by simp only [AdaptiveCliffordT.branches, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero], fun b hb => ?_⟩
    simp only [AdaptiveCliffordT.branches, List.mem_singleton] at hb
    subst hb
    exact ⟨zero_lt_one, hψ, Nat.le_add_right _ _⟩
  | clifford U hU next ih =>
    intro ψ hψ
    have hUψ : ‖unitaryEquiv U ψ‖ = 1 := by rw [(unitaryEquiv U).norm_map, hψ]
    obtain ⟨hsum, hmem⟩ := ih hUψ
    refine ⟨hsum, fun b hb => ?_⟩
    obtain ⟨hp, hn, hnu⟩ := hmem b hb
    exact ⟨hp, hn, hnu.trans (Nat.add_le_add_right (stabilizerNullity_clifford_le hU ψ) _)⟩
  | tGate q next ih =>
    intro ψ hψ
    have hTψ : ‖unitaryEquiv (tGateUnitary q) ψ‖ = 1 := by rw [(unitaryEquiv _).norm_map, hψ]
    obtain ⟨hsum, hmem⟩ := ih hTψ
    refine ⟨hsum, fun b hb => ?_⟩
    obtain ⟨hp, hn, hnu⟩ := hmem b hb
    have ht := stabilizerNullity_tGate_le q ψ
    exact ⟨hp, hn, by omega⟩
  | @pauliMeas t' p onPos onNeg ihPos ihNeg =>
    intro ψ hψ
    dsimp only [AdaptiveCliffordT.branches]
    set φPos : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 + hermPauliOp p)) *ᵥ ψ.ofLp)
    set φNeg : Qubits N := WithLp.toLp 2 (((1 / 2 : ℂ) • (1 - hermPauliOp p)) *ᵥ ψ.ofLp)
    have hsum_p : ‖φPos‖ ^ 2 + ‖φNeg‖ ^ 2 = 1 := by
      have := pauliProj_norm_sq_sum p ψ; rwa [hψ, one_pow] at this
    have hbranch : ∀ (b : Bool) (φ : Qubits N) (next : AdaptiveCliffordT N t')
        (hφ_def : φ = WithLp.toLp 2
          (((1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • hermPauliOp p)) *ᵥ ψ.ofLp))
        (ih : ∀ {ψ' : Qubits N}, ‖ψ'‖ = 1 →
          ((next.branches ψ').map Prod.fst).sum = 1 ∧
          ∀ x ∈ next.branches ψ', 0 < x.1 ∧ ‖x.2‖ = 1 ∧
            stabilizerNullity x.2 ≤ stabilizerNullity ψ' + t'),
        ((if ‖φ‖ ^ 2 = 0 then ([] : List (ℝ × Qubits N))
          else (next.branches (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)).map fun x => (‖φ‖ ^ 2 * x.1, x.2)).map
          Prod.fst).sum = ‖φ‖ ^ 2 ∧
        ∀ x ∈ (if ‖φ‖ ^ 2 = 0 then ([] : List (ℝ × Qubits N))
          else (next.branches (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)).map fun x => (‖φ‖ ^ 2 * x.1, x.2)),
          0 < x.1 ∧ ‖x.2‖ = 1 ∧ stabilizerNullity x.2 ≤ stabilizerNullity ψ + t' := by
      intro b φ next hφ_def ih
      by_cases h0 : ‖φ‖ ^ 2 = 0
      · simp only [h0, ↓reduceIte, List.map_nil, List.sum_nil, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_self]
      · simp only [h0, ↓reduceIte]
        have hφ_ne : φ ≠ 0 := fun h => h0 (by rw [h, norm_zero, zero_pow two_ne_zero])
        have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
        have hunit : ‖(((‖φ‖⁻¹ : ℝ) : ℂ) • φ)‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        obtain ⟨hs, hm⟩ := ih hunit
        refine ⟨?_, ?_⟩
        · have hmap : (((next.branches (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)).map fun x =>
              (‖φ‖ ^ 2 * x.1, x.2)).map Prod.fst).sum =
              ‖φ‖ ^ 2 * ((next.branches (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)).map Prod.fst).sum := by
            rw [List.map_map]
            have : ∀ l : List (ℝ × Qubits N), (l.map (fun x => ‖φ‖ ^ 2 * x.1)).sum =
                ‖φ‖ ^ 2 * (l.map Prod.fst).sum := fun l => by
              induction l with
              | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
              | cons a l ihl => simp only [List.map_cons, List.sum_cons, ihl, mul_add]
            exact this _
          rw [hmap, hs, mul_one]
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hy1, hy2, hy3⟩ := hm y hy
          have hnu : stabilizerNullity (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) ≤ stabilizerNullity ψ := by
            subst hφ_def
            exact stabilizerNullity_pauliProj_le p b hψ hφ_ne
          exact ⟨mul_pos (sq_pos_of_pos hpos) hy1, hy2, le_trans hy3 (Nat.add_le_add_right hnu t')⟩
    have hP := hbranch false φPos onPos (by
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; rfl) ihPos
    have hN := hbranch true φNeg onNeg (by
      simp only [↓reduceIte, neg_one_smul, ← sub_eq_add_neg]; rfl) ihNeg
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.sum_append, hP.1, hN.1, hsum_p]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hP.2 b hb
      · exact hN.2 b hb

/-- **Nullity Subadditivity Under Adaptive Clifford + `T` Circuits:**
Every positive-probability trajectory `(prob, ψ)` of an adaptive Clifford + `T` circuit with at
most `t` `T`-gates per path started from `|0^N⟩` outputs a unit state with
`stabilizerNullity ψ ≤ t`. -/
theorem stabilizerNullity_adaptive_le {N t : ℕ} (C : AdaptiveCliffordT N t) :
    ∀ b ∈ C.branches (ket (fun _ => false)),
      0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ t := by
  intro b hb
  obtain ⟨hp, hn, hnu⟩ := (branches_invariants C (norm_ket (fun _ : Fin N => false))).2 b hb
  rw [stabilizerNullity_ket_zero] at hnu
  exact ⟨hp, hn, by omega⟩

/-- The output density matrix of any adaptive Clifford + `T` circuit is a valid density matrix. -/
theorem AdaptiveCliffordT.isDensityMatrix_output {N t : ℕ} (C : AdaptiveCliffordT N t) :
    IsDensityMatrix C.outputDensityMatrix := by
  obtain ⟨hsum, hmem⟩ := branches_invariants C (norm_ket (fun _ : Fin N => false))
  unfold AdaptiveCliffordT.outputDensityMatrix
  have haux : ∀ l : List (ℝ × Qubits N), (∀ b ∈ l, 0 < b.1 ∧ ‖b.2‖ = 1) →
      (l.map fun b => (b.1 : ℂ) • pureState b.2).sum.PosSemidef ∧
      (l.map fun b => (b.1 : ℂ) • pureState b.2).sum.trace = ((l.map Prod.fst).sum : ℂ) := by
    intro l
    induction l with
    | nil =>
      intro _; simp only [List.map_nil, List.sum_nil, Matrix.trace_zero, Complex.ofReal_zero]
      exact ⟨Matrix.PosSemidef.zero, trivial⟩
    | cons a l ih =>
      intro hl
      obtain ⟨ha1, ha2⟩ := hl a List.mem_cons_self
      obtain ⟨hpsd, htr⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_pureState, ha2, one_pow, Complex.ofReal_one, mul_one, htr, Complex.ofReal_add]
      refine ⟨(posSemidef_pureState a.2).smul (Complex.zero_le_real.mpr ha1.le) |>.add hpsd,
        trivial⟩
  obtain ⟨hpsd, htr⟩ := haux _ fun b hb => let h := hmem b hb; ⟨h.1, h.2.1⟩
  exact ⟨hpsd, by rw [htr, hsum, Complex.ofReal_one]⟩

/-- The reduced `n`-qubit system state of an adaptive Clifford + `T` circuit is a density matrix. -/
theorem AdaptiveCliffordT.isDensityMatrix_outputSystemState {n a t : ℕ}
    (C : AdaptiveCliffordT (n + a) t) :
    IsDensityMatrix (C.outputSystemState n a) :=
  isDensityMatrix_partialTraceAnc C.isDensityMatrix_output

/-! ### 4. Stabilizer-nullity & adaptive `T`-gate energy lower bounds -/

/-- Lift an `n`-qubit Pauli vector to `n + a` qubits by padding with identity on ancillas. -/
private def liftPauliVec (n a : ℕ) (p : PauliVec n) : PauliVec (n + a) :=
  (Fin.append p.1 (0 : Fin a → ZMod 2), Fin.append p.2 (0 : Fin a → ZMod 2))

private lemma pauliSymp_liftPauliVec (n a : ℕ) (p q : PauliVec n) :
    pauliSymp (liftPauliVec n a p) (liftPauliVec n a q) = pauliSymp p q := by
  unfold pauliSymp liftPauliVec
  rw [Fin.sum_univ_add]
  have h1 : (∑ i : Fin n,
      (Fin.append p.1 (0 : Fin a → ZMod 2) (Fin.castAdd a i) *
        Fin.append q.2 (0 : Fin a → ZMod 2) (Fin.castAdd a i) +
       Fin.append p.2 (0 : Fin a → ZMod 2) (Fin.castAdd a i) *
        Fin.append q.1 (0 : Fin a → ZMod 2) (Fin.castAdd a i))) =
      ∑ i : Fin n, (p.1 i * q.2 i + p.2 i * q.1 i) :=
    Finset.sum_congr rfl fun i _ => by simp only [Fin.append_left]
  have h2 : (∑ j : Fin a,
      (Fin.append p.1 (0 : Fin a → ZMod 2) (Fin.natAdd n j) *
        Fin.append q.2 (0 : Fin a → ZMod 2) (Fin.natAdd n j) +
       Fin.append p.2 (0 : Fin a → ZMod 2) (Fin.natAdd n j) *
        Fin.append q.1 (0 : Fin a → ZMod 2) (Fin.natAdd n j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp only [Fin.append_right, Pi.zero_apply, mul_zero, add_zero]
  rw [h1, h2, add_zero]

private lemma trace_hermPauliOp_partialTraceAnc {n a : ℕ} (p : PauliVec n)
    (ρ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    (hermPauliOp p * partialTraceAnc n a ρ).trace =
      (hermPauliOp (liftPauliVec n a p) * ρ).trace := by
  have hy : yCount (liftPauliVec n a p) = yCount p := by
    unfold yCount
    have hfilt : (Finset.univ.filter fun q : Fin (n + a) =>
        (liftPauliVec n a p).1 q = 1 ∧ (liftPauliVec n a p).2 q = 1) =
        (Finset.univ.filter fun i : Fin n => p.1 i = 1 ∧ p.2 i = 1).image (Fin.castAdd a) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine Fin.addCases (fun i => ?_) (fun j => ?_) q h1 h2
        · intro h1' h2'
          exact ⟨i, ⟨by simpa only [liftPauliVec, Fin.append_left] using h1',
            by simpa only [liftPauliVec, Fin.append_left] using h2'⟩, rfl⟩
        · intro h1' _
          simp only [liftPauliVec, Fin.append_right, Pi.zero_apply] at h1'
          exact absurd h1' zero_ne_one
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa only [liftPauliVec, Fin.append_left] using h1,
          by simpa only [liftPauliVec, Fin.append_left] using h2⟩
    rw [hfilt, Finset.card_image_of_injective _ (Fin.castAdd_injective n a)]
  have hentry : ∀ (x y : Fin n → Bool) (z₁ z₂ : Fin a → Bool),
      hermPauliOp (liftPauliVec n a p) (Fin.append x z₁) (Fin.append y z₂) =
        if z₁ = z₂ then hermPauliOp p x y else 0 := by
    intro x y z₁ z₂
    rw [hermPauliOp, hermPauliOp, hy, ← pauliString, ← pauliString]
    simp only [Matrix.smul_apply, pauliString_apply, smul_eq_mul]
    have hadd : Fin.append x z₁ + (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1 =
        Fin.append (x + (toZModSpace (Fin n)).symm p.1) z₁ := by
      funext q
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · change (Fin.append x z₁ (Fin.castAdd a i) ^^
          (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1 (Fin.castAdd a i)) = _
        simp only [Fin.append_left, toZModSpace_symm_apply, liftPauliVec]; rfl
      · change (Fin.append x z₁ (Fin.natAdd n j) ^^
          (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1 (Fin.natAdd n j)) = _
        simp only [Fin.append_right, toZModSpace_symm_apply, liftPauliVec, Pi.zero_apply,
          show bitEquiv 0 = false from rfl, Bool.xor_false]
    have hiff :
        (Fin.append y z₂ =
          Fin.append x z₁ + (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).1) ↔
        (y = x + (toZModSpace (Fin n)).symm p.1 ∧ z₁ = z₂) := by
      rw [hadd]
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun j => ?_⟩
        · have hi := congrFun h (Fin.castAdd a i); simpa only [Fin.append_left] using hi
        · have hj := congrFun h (Fin.natAdd n j); simpa only [Fin.append_right] using hj.symm
      · rintro ⟨rfl, rfl⟩; rfl
    have hdot : (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).2 ⬝ᵥ Fin.append y z₂ =
        (toZModSpace (Fin n)).symm p.2 ⬝ᵥ y := by
      rw [dotProduct, Fin.sum_univ_add]
      have h1 : (∑ i : Fin n,
          (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).2 (Fin.castAdd a i) *
          Fin.append y z₂ (Fin.castAdd a i)) = (toZModSpace (Fin n)).symm p.2 ⬝ᵥ y :=
        Finset.sum_congr rfl fun i _ => by
          simp only [toZModSpace_symm_apply, liftPauliVec, Fin.append_left]
      have h2 : (∑ j : Fin a,
          (toZModSpace (Fin (n + a))).symm (liftPauliVec n a p).2 (Fin.natAdd n j) *
          Fin.append y z₂ (Fin.natAdd n j)) = false := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [toZModSpace_symm_apply, liftPauliVec, Fin.append_right, Pi.zero_apply,
          show bitEquiv 0 = false from rfl]; rfl
      rw [h1, h2]; exact Bool.xor_false _
    rw [if_congr hiff rfl rfl, hdot]
    split_ifs <;> simp_all
  let e : (Fin n → Bool) × (Fin a → Bool) ≃ (Fin (n + a) → Bool) :=
    { toFun := fun q => Fin.append q.1 q.2
      invFun := fun z => (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
      left_inv := fun ⟨_, _⟩ => by
        ext i <;> [exact Fin.append_left _ _ i; exact Fin.append_right _ _ i]
      right_inv := fun z => by
        funext q; exact Fin.addCases (fun i => Fin.append_left _ _ i)
          (fun j => Fin.append_right _ _ j) q }
  rw [Matrix.trace, Matrix.trace, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, partialTraceAnc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [e, Equiv.coe_fn_mk, hentry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma trace_anticommute_stabilizer_zero {N : ℕ} {ψ : Qubits N} {q p : PauliVec N}
    (hq : IsPauliStabilizer ψ q) (hanti : pauliSymp q p ≠ 0) :
    (hermPauliOp p * pureState ψ).trace = 0 := by
  rcases hq with ⟨sq, hsq⟩
  have hQψ : hermPauliOp q * pureState ψ * hermPauliOp q = pureState ψ := by
    calc hermPauliOp q * pureState ψ * hermPauliOp q
        = hermPauliOp q * pureState ψ * (hermPauliOp q)ᴴ := by rw [(hermPauliOp_isHermitian q).eq]
      _ = pureState (WithLp.toLp 2 (hermPauliOp q *ᵥ ψ.ofLp)) :=
          mul_pureState_mul_conjTranspose _ ψ
      _ = pureState ((if sq then (-1 : ℂ) else 1) • ψ) := by rw [hsq]; rfl
      _ = pureState ψ := pureState_smul_of_norm_eq_one _ (by cases sq <;> simp) ψ
  have hQP := hermPauliOp_mul_comm_iff q p
  rw [ite_eq_right hanti, neg_one_smul] at hQP
  have hneg : (hermPauliOp p * pureState ψ).trace = -(hermPauliOp p * pureState ψ).trace := by
    calc (hermPauliOp p * pureState ψ).trace
        = (hermPauliOp p * (hermPauliOp q * pureState ψ * hermPauliOp q)).trace := by rw [hQψ]
      _ = (hermPauliOp q * (hermPauliOp p * (hermPauliOp q * pureState ψ))).trace := by
          rw [← Matrix.mul_assoc (hermPauliOp p), Matrix.trace_mul_cycle]; congr 1; noncomm_ring
      _ = (-(hermPauliOp p * hermPauliOp q) * (hermPauliOp q * pureState ψ)).trace := by
          rw [← Matrix.mul_assoc (hermPauliOp q), hQP]
      _ = -(hermPauliOp p * pureState ψ).trace := by
          rw [Matrix.neg_mul, Matrix.trace_neg, ← Matrix.mul_assoc,
            Matrix.mul_assoc (hermPauliOp p), hermPauliOp_mul_self, Matrix.mul_one]
  have h2 : (2 : ℂ) * (hermPauliOp p * pureState ψ).trace = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- If `(hermPauliOp P + hermPauliOp Q) / √2` squares to `1`, then `P` and `Q` anticommute
(`pauliSymp P Q = 1`). -/
theorem pauliSymp_eq_one_of_scaled_sum_sq_eq_one {n : ℕ} {P Q : PauliVec n}
    (hsq : ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) *
      ((1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp P + hermPauliOp Q)) = 1) :
    pauliSymp P Q = 1 := by
  refine (ZMod.eq_zero_or_one (pauliSymp P Q)).resolve_left fun h0 => ?_
  have hcomm : hermPauliOp Q * hermPauliOp P = hermPauliOp P * hermPauliOp Q := by
    have h := hermPauliOp_mul_comm_iff Q P
    rw [pauliSymp_comm, h0, ite_eq_left rfl, one_smul] at h
    exact h
  have hsq2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    have hrt : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    rw [one_div_mul_one_div, hrt]
  have hmul : (hermPauliOp P + hermPauliOp Q) * (hermPauliOp P + hermPauliOp Q) =
      (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
        (2 : ℂ) • (hermPauliOp P * hermPauliOp Q) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hermPauliOp_mul_self, hermPauliOp_mul_self,
      hcomm, two_smul, two_smul]
    abel
  have hhalf : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2, hmul, smul_add, smul_smul, smul_smul,
    hhalf, one_smul, one_smul] at hsq
  have hAB : hermPauliOp P * hermPauliOp Q = 0 := add_left_cancel (hsq.trans (add_zero 1).symm)
  have h10 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
    calc (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        = (hermPauliOp P * hermPauliOp P) * (hermPauliOp Q * hermPauliOp Q) := by
            rw [hermPauliOp_mul_self, hermPauliOp_mul_self, Matrix.mul_one]
      _ = hermPauliOp P * (hermPauliOp P * hermPauliOp Q) * hermPauliOp Q := by noncomm_ring
      _ = 0 := by rw [hAB, Matrix.mul_zero, Matrix.zero_mul]
  have h01 := congrFun (congrFun h10 (fun _ => false)) (fun _ => false)
  simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at h01

/-- **Stabilizer-Nullity Energy Lower Bound (pure-state form):**
If `H : CheckHamiltonian n m` has `K` distinct checks `(P₁ i + P₂ i) / √2` with
`ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0` for `i ≠ j` (anticommutation `ω(P₁ i, P₂ i) = 1` is derived
from `H.sq_eq_one` and `hchk`, and `ω(P₂ i, P₂ j) = 0` is not required), then every unit state `ψ`
on `n + a` qubits satisfies
`H.energy (systemReducedState n a ψ) ≥ (max 0 (K - stabilizerNullity ψ) / m) * ((2 - √2) / 4)`. -/
theorem stabilizerNullity_energy_lb {n m a K : ℕ} (H : CheckHamiltonian n m)
    (chk : Fin K ↪ Fin m) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks (chk i) =
      (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i)))
    {ψ : Qubits (n + a)} (hψ : ‖ψ‖ = 1) :
    (max (0 : ℝ) ((K : ℝ) - (stabilizerNullity ψ : ℝ)) / (m : ℝ)) *
        ((2 - Real.sqrt 2) / 4) ≤
      H.energy (systemReducedState n a ψ) := by
  classical
  have hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1 := fun i =>
    pauliSymp_eq_one_of_scaled_sum_sq_eq_one (by rw [← hchk i]; exact H.sq_eq_one (chk i))
  have hψ_ne : ψ ≠ 0 := by intro h; rw [h, norm_zero] at hψ; exact zero_ne_one hψ
  set ρ := systemReducedState n a ψ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_partialTraceAnc (isDensityMatrix_pureState hψ)
  let Q₁ : Fin K → PauliVec (n + a) := fun i => liftPauliVec n a (P₁ i)
  let Q₂ : Fin K → PauliVec (n + a) := fun i => liftPauliVec n a (P₂ i)
  set B := Finset.univ.filter fun i : Fin K =>
    ∀ q ∈ stabilizerSubspace ψ, pauliSymp q (Q₁ i) = 0 ∧ pauliSymp q (Q₂ i) = 0
  have hB_dim := isotropic_centralizer_dim_le Q₁ Q₂
    (fun i => by dsimp only [Q₁, Q₂]; rw [pauliSymp_liftPauliVec, hpair i])
    (fun i j hne => by
      dsimp only [Q₁, Q₂]
      simp only [pauliSymp_liftPauliVec]
      exact hcomm i j hne)
    (stabilizerSubspace ψ) (stabilizerSubspace_isotropic ψ) B
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hB_le : B.card ≤ stabilizerNullity ψ := by
    unfold stabilizerNullity
    have := finrank_stabilizerSubspace_le ψ
    omega
  have hdef_ge : ∀ i ∈ Bᶜ, (2 - Real.sqrt 2) / 4 ≤ checkDefect (H.checks (chk i)) ρ := by
    intro i hi
    have hnot : ¬∀ q ∈ stabilizerSubspace ψ, pauliSymp q (Q₁ i) = 0 ∧ pauliSymp q (Q₂ i) = 0 := by
      intro h; exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    rcases hnot with ⟨q, hqS, hanti⟩
    have hq_stab := (mem_stabilizerSubspace_iff hψ_ne q).mp hqS
    have htr_eq : (H.checks (chk i) * ρ).trace.re =
        (1 / Real.sqrt 2) *
          ((hermPauliOp (P₁ i) * ρ).trace.re + (hermPauliOp (P₂ i) * ρ).trace.re) := by
      rw [hchk i, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        smul_eq_mul]
      have h1 : (1 / (Real.sqrt 2 : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul, Complex.add_re]
    have hbd_re : (H.checks (chk i) * ρ).trace.re ≤ 1 / Real.sqrt 2 := by
      have hside (P Q : PauliVec n) (hanti : pauliSymp q (liftPauliVec n a P) ≠ 0) :
          (1 / Real.sqrt 2) *
            ((hermPauliOp P * ρ).trace.re + (hermPauliOp Q * ρ).trace.re) ≤
          1 / Real.sqrt 2 := by
        have hz : (hermPauliOp P * ρ).trace = 0 := by
          dsimp only [ρ, systemReducedState]
          rw [trace_hermPauliOp_partialTraceAnc]
          exact trace_anticommute_stabilizer_zero hq_stab hanti
        have hQ := (abs_le.mp (abs_trace_mul_le_one (hermPauliOp_isHermitian Q)
          (hermPauliOp_mul_self Q) hρ)).2
        rw [hz, Complex.zero_re, zero_add]
        exact mul_le_of_le_one_right (by positivity) hQ
      rw [htr_eq]
      by_cases h1 : pauliSymp q (Q₁ i) ≠ 0
      · exact hside (P₁ i) (P₂ i) h1
      · push Not at h1
        rw [add_comm]
        exact hside (P₂ i) (P₁ i) (hanti h1)
    rw [checkDefect_eq hρ]
    have hsq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr two_pos)) two_ne_zero, one_mul,
        Real.mul_self_sqrt zero_le_two]
    linarith
  rw [H.energy_eq_avg_checkDefect]
  have hsum_ge : ((Bᶜ.card : ℕ) : ℝ) * ((2 - Real.sqrt 2) / 4) ≤
      ∑ j : Fin m, checkDefect (H.checks j) ρ := by
    calc ((Bᶜ.card : ℕ) : ℝ) * ((2 - Real.sqrt 2) / 4)
        = ∑ _i ∈ Bᶜ, ((2 - Real.sqrt 2) / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bᶜ, checkDefect (H.checks (chk i)) ρ := Finset.sum_le_sum hdef_ge
      _ = ∑ j ∈ Bᶜ.image chk, checkDefect (H.checks j) ρ :=
          (Finset.sum_image (f := fun j => checkDefect (H.checks j) ρ)
            fun _ _ _ _ h => chk.injective h).symm
      _ ≤ ∑ j : Fin m, checkDefect (H.checks j) ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
            checkDefect_nonneg (H.isHermitian j) (H.sq_eq_one j) hρ
  have hcard_ge : max (0 : ℝ) ((K : ℝ) - (stabilizerNullity ψ : ℝ)) ≤ ((Bᶜ.card : ℕ) : ℝ) := by
    have hcompl : Bᶜ.card + B.card = K := by
      have := Finset.card_add_card_compl B
      rwa [Fintype.card_fin, add_comm] at this
    have hnat : K - stabilizerNullity ψ ≤ Bᶜ.card := by omega
    apply max_le (Nat.cast_nonneg _)
    have hcast : ((Bᶜ.card : ℕ) : ℝ) + (B.card : ℝ) = (K : ℝ) := by exact_mod_cast hcompl
    have hBle_r : (B.card : ℝ) ≤ (stabilizerNullity ψ : ℝ) := Nat.cast_le.mpr hB_le
    linarith
  have hc_nn : 0 ≤ (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hcard_ge hc_nn).trans hsum_ge) (Nat.cast_nonneg m)

/-- **Adaptive Clifford + `T` Energy Lower Bound:**
If `H : CheckHamiltonian n m` has `K` distinct checks `(P₁ i + P₂ i) / √2` with
`ω(P₁ i, P₁ j) = ω(P₁ i, P₂ j) = 0` for `i ≠ j` (anticommutation `ω(P₁ i, P₂ i) = 1` follows from
`H.sq_eq_one` and `hchk`, and `ω(P₂ i, P₂ j) = 0` is not required), then every adaptive
Clifford + `T` circuit on `n + a` qubits using at most `t` `T`-gates per path obeys
`H.energy (C.outputSystemState n a) ≥ (max 0 (K - t) / m) * ((2 - √2) / 4)`. -/
theorem adaptive_tGate_energy_lb {n m a K t : ℕ} (H : CheckHamiltonian n m)
    (chk : Fin K ↪ Fin m) (P₁ P₂ : Fin K → PauliVec n)
    (hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0)
    (hchk : ∀ i, H.checks (chk i) =
      (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i)))
    (C : AdaptiveCliffordT (n + a) t) :
    (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (m : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
      H.energy (C.outputSystemState n a) := by
  set B : ℝ := (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (m : ℝ)) * ((2 - Real.sqrt 2) / 4)
  have hc_nn : 0 ≤ (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hlin : ∀ l : List (ℝ × Qubits (n + a)),
      H.energy (partialTraceAnc n a (l.map fun b => (b.1 : ℂ) • pureState b.2).sum) =
        (l.map fun b => b.1 * H.energy (systemReducedState n a b.2)).sum := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have h0 : partialTraceAnc n a (0 : Matrix _ _ ℂ) = 0 := by
        ext x y; simp only [partialTraceAnc, Matrix.zero_apply, Finset.sum_const_zero]
      rw [h0, CheckHamiltonian.energy, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    | cons a' l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpt : partialTraceAnc n a ((a'.1 : ℂ) • pureState a'.2 +
          (l.map fun b => (b.1 : ℂ) • pureState b.2).sum) =
          (a'.1 : ℂ) • systemReducedState n a a'.2 +
          partialTraceAnc n a (l.map fun b => (b.1 : ℂ) • pureState b.2).sum := by
        ext x y
        simp only [partialTraceAnc, systemReducedState, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hpt, CheckHamiltonian.energy, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      exact congrArg (a'.1 * H.energy (systemReducedState n a a'.2) + ·) ih
  rw [AdaptiveCliffordT.outputSystemState, AdaptiveCliffordT.outputDensityMatrix, hlin]
  obtain ⟨hsum, hmem⟩ := branches_invariants C (norm_ket (fun _ : Fin (n + a) => false))
  have hge_list : ∀ l : List (ℝ × Qubits (n + a)),
      (∀ b ∈ l, 0 ≤ b.1 ∧ B ≤ H.energy (systemReducedState n a b.2)) →
      B * (l.map Prod.fst).sum ≤
        (l.map fun b => b.1 * H.energy (systemReducedState n a b.2)).sum := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.sum_nil, mul_zero, le_refl]
    | cons a' l ih =>
      intro hl
      obtain ⟨ha1, ha2⟩ := hl a' List.mem_cons_self
      have ihl := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, mul_add]
      nlinarith
  have hres := hge_list (C.branches (ket (fun _ => false))) fun b hb => by
    obtain ⟨hp, hn, hnu⟩ := stabilizerNullity_adaptive_le C b hb
    have hlb := stabilizerNullity_energy_lb H chk P₁ P₂ hcomm hchk hn
    have hmax : max (0 : ℝ) ((K : ℝ) - (t : ℝ)) ≤
        max (0 : ℝ) ((K : ℝ) - (stabilizerNullity b.2 : ℝ)) := by
      have hnu_r : (stabilizerNullity b.2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hnu
      exact max_le_max_left 0 (by linarith)
    refine ⟨hp.le, ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmax (Nat.cast_nonneg m)) hc_nn).trans hlb
  rwa [hsum, mul_one] at hres

/-- Disjoint magic check data for `toricTwistedHamiltonian L`: `(L / 3)²` pairs `(P₁ i, P₂ i)`
with `P₁ i` commuting with `P₁ j` and `P₂ j` (`i ≠ j`) whose `(P₁ i + P₂ i) / √2` sums realize the
`T`-twisted star checks indexed by `toricDisjointTriples L`. -/
private theorem toricTwisted_hyperbolic_data (L : ℕ) :
    let K := (L / 3) * (L / 3)
    let chk : Fin K ↪ Fin (2 * L * L) :=
      ⟨(toricDisjointTriples L).a, toricDisjointTriples_a_injective L⟩
    let P₁ : Fin K → PauliVec (2 * L * L) := fun i =>
      (toZModSpace (Fin (2 * L * L)) (supportVec ((toricDisjointTriples L).starSupp i)), 0)
    let P₂ : Fin K → PauliVec (2 * L * L) := fun i =>
      (toZModSpace (Fin (2 * L * L)) (supportVec ((toricDisjointTriples L).starSupp i)),
        Pi.single ((toricDisjointTriples L).sharedEdge i) 1)
    (∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0) ∧
    (∀ i, (toricTwistedHamiltonian L).checks (chk i) =
      (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) := by
  intro K chk P₁ P₂
  have hnot_mem : ∀ i j : Fin K, i ≠ j →
      (toricDisjointTriples L).sharedEdge j ∉ (toricDisjointTriples L).starSupp i :=
    fun i j hne h =>
      Finset.disjoint_left.mp (toricDisjointTriples_totalSupport_disjoint L hne)
        (Finset.mem_union_right _ h)
        (Finset.mem_union_right _ (toricDisjointTriples_sharedEdge_mem_starSupp L j))
  refine ⟨fun i j hne => ?_, fun i => ?_⟩
  · refine ⟨by unfold pauliSymp P₁; simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero,
      Finset.sum_const_zero], ?_⟩
    unfold pauliSymp P₁ P₂
    refine Finset.sum_eq_zero fun e _ => ?_
    change _ * (Pi.single ((toricDisjointTriples L).sharedEdge j) (1 : ZMod 2) :
      Fin (2 * L * L) → ZMod 2) e + (0 : ZMod 2) * _ = 0
    by_cases he : e = (toricDisjointTriples L).sharedEdge j
    · subst he
      simp only [toZModSpace_apply, supportVec, decide_eq_false_iff_not.mpr (hnot_mem i j hne),
        bitEquiv_symm_false, zero_mul, add_zero]
    · simp only [Pi.single_eq_of_ne he, mul_zero, zero_mul, add_zero]
  · change (toricTwistedHamiltonian L).checks ((toricDisjointTriples L).a i) = _
    dsimp only [P₁, P₂]
    rw [toricTwistedHamiltonian_checks_a, hermPauliOp_of_X, hermPauliOp_eq_pauliXWithY]
    simp only [supportVec, decide_eq_true_eq]
    exact toricDisjointTriples_sharedEdge_mem_starSupp L i

/-- **Unconditional Linear Adaptive `T`-Gate Lower Bound on `toricTwistedHamiltonian L`:**
For all `L ≥ 1` (nontrivial for `L ≥ 3`), all ancilla counts `a`, and every adaptive Clifford + `T`
circuit on `2 L² + a` qubits achieving energy `≤ ((L / 3)² / (4 L²)) * ((2 - √2) / 4)`, we have
`((L / 3)² : ℝ) / 2 ≤ t`. -/
theorem toricTwisted_adaptive_tGate_lb {L a t : ℕ} (hL : 1 ≤ L)
    (C : AdaptiveCliffordT (2 * L * L + a) t)
    (henergy : (toricTwistedHamiltonian L).energy (C.outputSystemState (2 * L * L) a) ≤
      ((((L / 3) ^ 2 : ℕ) : ℝ) / (4 * (L : ℝ) * (L : ℝ))) * ((2 - Real.sqrt 2) / 4)) :
    ((((L / 3) ^ 2 : ℕ) : ℝ) / 2) ≤ (t : ℝ) := by
  let K := (L / 3) * (L / 3)
  let chk : Fin K ↪ Fin (2 * L * L) :=
    ⟨(toricDisjointTriples L).a, toricDisjointTriples_a_injective L⟩
  obtain ⟨hcomm, hchk⟩ := toricTwisted_hyperbolic_data L
  have hlb := adaptive_tGate_energy_lb (toricTwistedHamiltonian L) chk _ _ hcomm hchk C
  have hc_pos : 0 < (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    linarith
  have hm_pos : (0 : ℝ) < ((2 * L * L : ℕ) : ℝ) := by
    have : 0 < 2 * L * L := by nlinarith
    exact Nat.cast_pos.mpr this
  have hK_eq : (K : ℝ) = (((L / 3) ^ 2 : ℕ) : ℝ) := by dsimp only [K]; rw [sq]
  have h4L : 4 * (L : ℝ) * (L : ℝ) = 2 * ((2 * L * L : ℕ) : ℝ) := by push_cast; ring
  have hcomb : max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / ((2 * L * L : ℕ) : ℝ) ≤
      (K : ℝ) / (2 * ((2 * L * L : ℕ) : ℝ)) := by
    rw [← hK_eq, h4L] at henergy
    nlinarith [hlb, henergy, hc_pos]
  have hmax : (K : ℝ) - (t : ℝ) ≤ (K : ℝ) / 2 := by
    have h1 : max (0 : ℝ) ((K : ℝ) - (t : ℝ)) ≤ (K : ℝ) / 2 := by
      rw [div_le_iff₀ hm_pos] at hcomb
      have halg : (K : ℝ) / (2 * ((2 * L * L : ℕ) : ℝ)) * ((2 * L * L : ℕ) : ℝ) = (K : ℝ) / 2 := by
        field_simp
      linarith
    exact (le_max_right 0 _).trans h1
  rw [← hK_eq]; linarith

/-- The `K`-qubit magic product state `|T⟩^{⊗K}` where `|T⟩ = (|0⟩ + ζ₈ |1⟩) / √2`. -/
@[expose] noncomputable def magicProductState (K : ℕ) : Qubits K :=
  WithLp.toLp 2 fun x : Fin K → Bool =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * ∏ i : Fin K, if x i then zeta8 else 1

private lemma norm_zeta8 : ‖zeta8‖ = 1 := by
  have h1 : ‖zeta8‖ ^ 2 = 1 := by
    have hc := zeta8_mul_star
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  nlinarith [norm_nonneg zeta8]

private lemma norm_magicProductState_entry (K : ℕ) (x : Fin K → Bool) :
    ‖(magicProductState K).ofLp x‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
  dsimp only [magicProductState]
  have hprod : ‖∏ i : Fin K, if x i then zeta8 else (1 : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [norm_zeta8]
  rw [norm_mul, hprod, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

private lemma norm_magicProductState (K : ℕ) : ‖magicProductState K‖ = 1 := by
  have hsq : ‖magicProductState K‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin K → Bool) : ‖(magicProductState K).ofLp x‖ ^ 2 = (2 : ℝ)⁻¹ ^ K := by
      rw [norm_magicProductState_entry, ← pow_mul, mul_comm K 2, pow_mul, inv_pow,
        Real.sq_sqrt zero_le_two]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  nlinarith [norm_nonneg (magicProductState K)]

/-- The 1-local hyperbolic check `(X_i + Y_i) / √2` on wire `i` is Hermitian. -/
theorem scaled_sum_single_XY_isHermitian {N : ℕ} (i : Fin N) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) +
        hermPauliOp (Pi.single i 1, Pi.single i 1))).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (hermPauliOp_isHermitian _).eq,
    (hermPauliOp_isHermitian _).eq]
  congr 1
  simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The 1-local hyperbolic check `(X_i + Y_i) / √2` on wire `i` squares to `1`. -/
theorem scaled_sum_single_XY_sq_eq_one {N : ℕ} (i : Fin N) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) *
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) = 1 := by
  have hanti : hermPauliOp (Pi.single i 1, 0) * hermPauliOp (Pi.single i 1, Pi.single i 1) +
      hermPauliOp (Pi.single i 1, Pi.single i 1) * hermPauliOp (Pi.single i 1, 0) = 0 := by
    have hsymp : pauliSymp (Pi.single i (1 : ZMod 2), 0) (Pi.single i 1, Pi.single i 1) = 1 := by
      unfold pauliSymp
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, mul_one, Pi.zero_apply, add_zero]
      · intro j _ hj
        simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero]
      · intro hm
        exact absurd (Finset.mem_univ i) hm
    rw [hermPauliOp_mul_comm_iff, hsymp, ite_eq_right one_ne_zero, neg_one_smul, neg_add_cancel]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
    hermPauliOp_mul_self, hermPauliOp_mul_self]
  have hsum : (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) +
      hermPauliOp (Pi.single i 1, 0) * hermPauliOp (Pi.single i 1, Pi.single i 1) +
      (hermPauliOp (Pi.single i 1, Pi.single i 1) * hermPauliOp (Pi.single i 1, 0) + 1) =
      (2 : ℂ) • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    calc _ = ((1 : Matrix _ _ ℂ) + 1) +
          (hermPauliOp (Pi.single i 1, 0) * hermPauliOp (Pi.single i 1, Pi.single i 1) +
           hermPauliOp (Pi.single i 1, Pi.single i 1) * hermPauliOp (Pi.single i 1, 0)) := by
          abel
      _ = (2 : ℂ) • 1 := by rw [hanti, add_zero, two_smul]
  rw [hsum, smul_smul]
  have h2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
    rw [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [h2, one_smul]

/-- The `K`-qubit commuting 1-local magic Hamiltonian `H_T = (1 / K) ∑ᵢ (I - (Xᵢ + Yᵢ)/√2)/2`. -/
@[expose] noncomputable def magicLocalHamiltonian (K : ℕ) : CheckHamiltonian K K where
  checks i :=
    (1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))
  isHermitian := scaled_sum_single_XY_isHermitian
  sq_eq_one := scaled_sum_single_XY_sq_eq_one

/-- `magicLocalHamiltonian K` is commuting. -/
theorem magicLocalHamiltonian_commuting (K : ℕ) : (magicLocalHamiltonian K).IsCommuting := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · have hsymp : ∀ (b₁ b₂ : Fin K → ZMod 2),
        (∀ k, k ≠ i → b₁ k = 0) → (∀ k, k ≠ j → b₂ k = 0) →
        pauliSymp (Pi.single i 1, b₁) (Pi.single j 1, b₂) = 0 := fun b₁ b₂ h1 h2 => by
      unfold pauliSymp
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only
      by_cases hki : k = i
      · subst hki; rw [h2 k h, Pi.single_eq_of_ne h, mul_zero, mul_zero, add_zero]
      · rw [Pi.single_eq_of_ne hki, h1 k hki, zero_mul, zero_mul, add_zero]
    have hcc (b₁ b₂ : Fin K → ZMod 2) (h1 : ∀ k, k ≠ i → b₁ k = 0) (h2 : ∀ k, k ≠ j → b₂ k = 0) :
        hermPauliOp (Pi.single i 1, b₁) * hermPauliOp (Pi.single j 1, b₂) =
        hermPauliOp (Pi.single j 1, b₂) * hermPauliOp (Pi.single i 1, b₁) := by
      rw [hermPauliOp_mul_comm_iff, hsymp b₁ b₂ h1 h2, ite_eq_left rfl, one_smul]
    have hsne (u : Fin K) : ∀ k, k ≠ u → (Pi.single u (1 : ZMod 2) : Fin K → ZMod 2) k = 0 :=
      fun k hk => Pi.single_eq_of_ne (M := fun _ => ZMod 2) hk 1
    dsimp only [magicLocalHamiltonian]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      mul_add, add_mul, mul_add, mul_add,
      hcc 0 0 (fun _ _ => rfl) (fun _ _ => rfl),
      hcc 0 (Pi.single j 1) (fun _ _ => rfl) (hsne j),
      hcc (Pi.single i 1) 0 (hsne i) (fun _ _ => rfl),
      hcc (Pi.single i 1) (Pi.single j 1) (hsne i) (hsne j)]
    congr 2; abel

/-- Any vector `ψ : (Fin N → Bool) → ℂ` satisfying the magic amplitude ratio
`ψ (Function.update x i (!x i)) = (if x i then star zeta8 else zeta8) * ψ x` is a `+1`
eigenvector of `(hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1)) / √2`.
-/
theorem scaled_sum_single_XY_mulVec_eq_self {N : ℕ} (i : Fin N)
    (ψ : (Fin N → Bool) → ℂ)
    (hratio : ∀ x, ψ (Function.update x i (!x i)) = (if x i then star zeta8 else zeta8) * ψ x) :
    ((1 / (Real.sqrt 2 : ℂ)) •
      (hermPauliOp (Pi.single i 1, 0) + hermPauliOp (Pi.single i 1, Pi.single i 1))) *ᵥ ψ =
      ψ := by
  have hsingle : toZModSpace (Fin N) (Pi.single i true) = Pi.single i (1 : ZMod 2) :=
    toZModSpace_single i true
  have hX : hermPauliOp (Pi.single i 1, 0) = pauliXPow (Pi.single i true) := by
    rw [← hsingle, hermPauliOp_of_X]
  have hY : hermPauliOp (Pi.single i 1, Pi.single i 1) = pauliXWithY (Pi.single i true) i := by
    rw [← hermPauliOp_eq_pauliXWithY (Pi.single_eq_same (M := fun _ => Bool) i true), hsingle]
  rw [hX, hY, Matrix.smul_mulVec, Matrix.add_mulVec]
  ext x
  have hflip_eq : x + Pi.single i true = Function.update x i (!x i) := by
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      change (x k ^^ (Pi.single k true : Fin N → Bool) k) = !x k
      rw [Pi.single_eq_same, Bool.xor_true]
    · rw [Function.update_of_ne hk]
      change (x k ^^ (Pi.single i true : Fin N → Bool) k) = x k
      rw [Pi.single_eq_of_ne hk]
      exact Bool.xor_false _
  have hXm : (pauliXPow (Pi.single i true) *ᵥ ψ) x = ψ (Function.update x i (!x i)) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [pauliXPow_apply, hflip_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hYm : (pauliXWithY (Pi.single i true) i *ᵥ ψ) x =
      Complex.I * (signVal (!x i) : ℂ) * ψ (Function.update x i (!x i)) := by
    rw [pauliXWithY, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← pauliString,
      Matrix.mulVec, dotProduct]
    simp only [pauliString_apply, hflip_eq, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, single_dotProduct, Bool.mul_eq_and, Bool.true_and, Function.update_self,
      mul_assoc]
  have hcoef : (1 / (Real.sqrt 2 : ℂ)) * (1 + Complex.I * (signVal (!x i) : ℂ)) *
      (if x i then star zeta8 else zeta8) = 1 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
      norm_num
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
    cases x i
    · simp only [Bool.not_false, signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
        Bool.false_eq_true, ↓reduceIte, zeta8]
      field_simp [hne]
      linear_combination -Complex.I_sq - h2
    · simp only [Bool.not_true, signVal_false, Complex.ofReal_one, ↓reduceIte, zeta8,
        Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
      field_simp [hne]
      linear_combination -Complex.I_sq - h2
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hXm, hYm, hratio x]
  calc (1 / (Real.sqrt 2 : ℂ)) *
          ((if x i then star zeta8 else zeta8) * ψ x +
          Complex.I * (signVal (!x i) : ℂ) * ((if x i then star zeta8 else zeta8) * ψ x))
      = ((1 / (Real.sqrt 2 : ℂ)) * (1 + Complex.I * (signVal (!x i) : ℂ)) *
          (if x i then star zeta8 else zeta8)) * ψ x := by ring
    _ = ψ x := by rw [hcoef, one_mul]

/-- Flipping a bit `i ∈ S` scales `tTwistDiag S x` by `star zeta8` (if `x i`) or `zeta8`
(if `!x i`). -/
theorem tTwistDiag_update {N : ℕ} {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S)
    (x : Fin N → Bool) :
    tTwistDiag S (Function.update x i (!x i)) =
      (if x i then star zeta8 else zeta8) * tTwistDiag S x := by
  dsimp only [tTwistDiag]
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  have hrest : (∏ j ∈ S.erase i, if Function.update x i (!x i) j then zeta8 else 1) =
      ∏ j ∈ S.erase i, if x j then zeta8 else 1 :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self]
  cases x i
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← mul_assoc, mul_comm (star zeta8) zeta8, zeta8_mul_star, one_mul]

private lemma magicLocalHamiltonian_fixes_magicProductState (K : ℕ) (i : Fin K) :
    (magicLocalHamiltonian K).checks i *ᵥ (magicProductState K).ofLp =
      (magicProductState K).ofLp := by
  refine scaled_sum_single_XY_mulVec_eq_self i _ fun x => ?_
  dsimp only [magicProductState]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * tTwistDiag Finset.univ (Function.update x i (!x i)) =
    _ * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * tTwistDiag Finset.univ x)
  rw [tTwistDiag_update (Finset.mem_univ i)]
  ring

/-- `magicLocalHamiltonian K` is frustration-free, with ground state `magicProductState K`. -/
theorem magicLocalHamiltonian_frustrationFree (K : ℕ) :
    (magicLocalHamiltonian K).IsFrustrationFree :=
  ⟨magicProductState K, norm_magicProductState K, magicLocalHamiltonian_fixes_magicProductState K⟩

/-- **Adaptive `T`-Gate Lower Bound on `magicLocalHamiltonian K`:**
Every adaptive Clifford + `T` circuit on `K + a` qubits with at most `t` `T`-gates satisfies
`energy(outputSystemState K a) ≥ (max 0 (K - t) / K) * ((2 - √2) / 4)`. -/
theorem magicLocalHamiltonian_adaptive_tGate_lb {K a t : ℕ} (C : AdaptiveCliffordT (K + a) t) :
    (max (0 : ℝ) ((K : ℝ) - (t : ℝ)) / (K : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
      (magicLocalHamiltonian K).energy (C.outputSystemState K a) := by
  refine adaptive_tGate_energy_lb (magicLocalHamiltonian K) (Function.Embedding.refl (Fin K))
    (fun i => (Pi.single i 1, 0)) (fun i => (Pi.single i 1, Pi.single i 1)) ?_ (fun _ => rfl) C
  intro i j hne
  refine ⟨by unfold pauliSymp; simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero], ?_⟩
  unfold pauliSymp
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki; simp only [Pi.single_eq_of_ne hne, Pi.zero_apply, mul_zero, add_zero]
  · simp only [Pi.single_eq_of_ne hki, Pi.zero_apply, zero_mul, add_zero]

/-! ### 5. Energy non-robustness of stabilizer 2-Rényi entropy `M₂` -/

/-- The stabilizer 2-Rényi purity `Ξ₂(|ψ⟩) = 2^{-N} ∑_{P ∈ 𝒫_N} (Re ⟨ψ | P | ψ⟩)⁴`
(Leone-Oliviero-Hamma 2022). -/
@[expose] noncomputable def stabilizerRenyi2Xi {N : ℕ} (ψ : Qubits N) : ℝ :=
  (2 : ℝ) ^ (-(N : ℤ)) *
    ∑ p : PauliVec N, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4

/-- The stabilizer 2-Rényi entropy `M₂(|ψ⟩) = -log₂ Ξ₂(|ψ⟩)`. -/
@[expose] noncomputable def stabilizerRenyi2 {N : ℕ} (ψ : Qubits N) : ℝ :=
  -Real.logb 2 (stabilizerRenyi2Xi ψ)

private lemma inner_hermPauliOp_Z {N : ℕ} (ψ : Qubits N) (b : Fin N → ZMod 2) :
    (inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re =
      ∑ y : Fin N → Bool, signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2 := by
  have hZ : hermPauliOp (0, b) = pauliZPow ((toZModSpace (Fin N)).symm b) := by
    rw [hermPauliOp, yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul, map_zero,
      pauliXPow_zero, Matrix.one_mul]
  rw [hZ, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RCLike.inner_apply', ← Complex.star_def]
  change (star (ψ.ofLp y) * (pauliZPow ((toZModSpace (Fin N)).symm b) *ᵥ ψ.ofLp) y).re = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y (fun z _ hz => by
    rw [pauliZPow_apply, ite_eq_right hz.symm, zero_mul]) (fun h => absurd (Finset.mem_univ y) h),
    pauliZPow_apply, ite_eq_left rfl]
  have hmul : star (ψ.ofLp y) * ((signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) : ℂ) * ψ.ofLp y) =
      ((signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, RCLike.star_def, ← mul_assoc,
      mul_comm (starRingEnd ℂ (ψ.ofLp y)), mul_assoc, mul_comm (starRingEnd ℂ (ψ.ofLp y)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, Complex.ofReal_re]

private lemma stabilizerRenyi2Xi_ge_basis_overlap_pow_four {N : ℕ} (ψ : Qubits N)
    (x : Fin N → Bool) :
    (‖ψ.ofLp x‖ ^ 2) ^ 4 ≤ stabilizerRenyi2Xi ψ := by
  let a : (Fin N → ZMod 2) → ℝ := fun b =>
    signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
      (inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re
  have havg : (2 : ℝ) ^ (-(N : ℤ)) * ∑ b : Fin N → ZMod 2, a b = ‖ψ.ofLp x‖ ^ 2 := by
    have hsum : ∑ b : Fin N → ZMod 2, a b = (2 : ℝ) ^ N * ‖ψ.ofLp x‖ ^ 2 := by
      simp_rw [a, inner_hermPauliOp_Z, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ y : Fin N → Bool,
          (∑ b : Fin N → ZMod 2, signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
            (signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2)) =
          if y = x then (2 : ℝ) ^ N * ‖ψ.ofLp x‖ ^ 2 else 0 := fun y => by
        have hfac : (∑ b : Fin N → ZMod 2, signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
            (signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2)) =
            (∑ b : Fin N → ZMod 2, signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
              signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y)) *
              ‖ψ.ofLp y‖ ^ 2 := by
          sum_ring
        rw [hfac]
        have heq := Fintype.sum_equiv (toZModSpace (Fin N)).symm.toEquiv
          (fun b => signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
            signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y))
          (fun b => signVal (b ⬝ᵥ x) * signVal (b ⬝ᵥ y)) (fun _ => rfl)
        rw [heq]
        have horth := sum_signVal_dotProduct_mul_signVal_dotProduct x y
        simp only [dotProduct_comm x, dotProduct_comm y] at horth
        rw [horth]
        by_cases hxy : y = x
        · subst hxy
          rw [ite_eq_left rfl, ite_eq_left rfl, Fintype.card_fin]
        · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, zero_mul]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, ← mul_assoc, _root_.zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero N two_ne_zero), one_mul]
  have hcard : ((Finset.univ : Finset (Fin N → ZMod 2)).card : ℝ) = (2 : ℝ) ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_cast
  have hcs1 : (∑ b : Fin N → ZMod 2, a b) ^ 2 ≤ (2 : ℝ) ^ N * ∑ b : Fin N → ZMod 2, (a b) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → ZMod 2))
      (fun _ => (1 : ℝ)) a
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using h
  have hcs2 : (∑ b : Fin N → ZMod 2, (a b) ^ 2) ^ 2 ≤
      (2 : ℝ) ^ N * ∑ b : Fin N → ZMod 2, (a b) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → ZMod 2))
      (fun _ => (1 : ℝ)) (fun b => (a b) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h
    simpa only [← pow_mul] using h
  have hpow4 : (‖ψ.ofLp x‖ ^ 2) ^ 4 ≤ (2 : ℝ) ^ (-(N : ℤ)) * ∑ b : Fin N → ZMod 2, (a b) ^ 4 := by
    rw [← havg, mul_pow, _root_.zpow_neg, zpow_natCast]
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h1 : (∑ b : Fin N → ZMod 2, a b) ^ 4 ≤
        ((2 : ℝ) ^ N) ^ 3 * ∑ b : Fin N → ZMod 2, (a b) ^ 4 := by
      have hsq : ((∑ b : Fin N → ZMod 2, a b) ^ 2) ^ 2 ≤
          ((2 : ℝ) ^ N * ∑ b : Fin N → ZMod 2, (a b) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      calc (∑ b : Fin N → ZMod 2, a b) ^ 4
          = ((∑ b : Fin N → ZMod 2, a b) ^ 2) ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ N) ^ 2 * (∑ b : Fin N → ZMod 2, (a b) ^ 2) ^ 2 := by
            simpa only [mul_pow] using hsq
        _ ≤ ((2 : ℝ) ^ N) ^ 2 * ((2 : ℝ) ^ N * ∑ b : Fin N → ZMod 2, (a b) ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ = ((2 : ℝ) ^ N) ^ 3 * ∑ b : Fin N → ZMod 2, (a b) ^ 4 := by ring
    calc ((2 : ℝ) ^ N)⁻¹ ^ 4 * (∑ b : Fin N → ZMod 2, a b) ^ 4
        ≤ ((2 : ℝ) ^ N)⁻¹ ^ 4 * (((2 : ℝ) ^ N) ^ 3 * ∑ b : Fin N → ZMod 2, (a b) ^ 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ N)⁻¹ * ∑ b : Fin N → ZMod 2, (a b) ^ 4 := by
          field_simp [h2N.ne']
  have hsub : (∑ b : Fin N → ZMod 2, (a b) ^ 4) ≤
      ∑ p : PauliVec N, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4 := by
    have ha4 : ∀ b : Fin N → ZMod 2,
        (a b) ^ 4 = ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re) ^ 4 := by
      intro b
      dsimp only [a]
      rw [mul_pow]
      have hs4 : (signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x)) ^ 4 = 1 := by
        cases (toZModSpace (Fin N)).symm b ⬝ᵥ x <;>
          simp only [signVal_false, signVal_true] <;> norm_num
      rw [hs4, one_mul]
    simp_rw [ha4]
    let S : Finset (PauliVec N) := Finset.univ.image fun b : Fin N → ZMod 2 => (0, b)
    have hinj : Function.Injective (fun b : Fin N → ZMod 2 => ((0 : Fin N → ZMod 2), b)) :=
      fun _ _ h => congrArg Prod.snd h
    calc (∑ b : Fin N → ZMod 2,
            ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re) ^ 4)
        = ∑ p ∈ S, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4 :=
          (Finset.sum_image (f := fun p : PauliVec N =>
            ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4)
            fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑ p : PauliVec N,
            ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity
  exact hpow4.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

private lemma checkHamiltonian_energy_of_linearComb {n m : ℕ} (H : CheckHamiltonian n m)
    {φ ψ : Qubits n} (hgs : ∀ j : Fin m, H.checks j *ᵥ φ.ofLp = φ.ofLp) (a b : ℝ) :
    H.energy (pureState ((a : ℂ) • φ + (b : ℂ) • ψ)) = b ^ 2 * H.energy (pureState ψ) := by
  have hop_phi : H.operator *ᵥ φ.ofLp = 0 := by
    rw [CheckHamiltonian.operator, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hterm : ∀ j : Fin m, ((1 / 2 : ℂ) • (1 - H.checks j)) *ᵥ φ.ofLp = 0 := fun j => by
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hgs j, sub_self, smul_zero]
    simp only [hterm, Finset.sum_const_zero, smul_zero]
  have hop_H : H.operator.IsHermitian := by
    rw [IsHermitian, CheckHamiltonian.operator, conjTranspose_smul, conjTranspose_sum]
    congr 1
    · simp only [one_div, star_inv₀, Complex.star_def, map_natCast]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, (H.isHermitian j).eq]
      congr 1; simp only [one_div, star_inv₀, Complex.star_def, map_ofNat]
  have htr_inner : ∀ v : Qubits n,
      (H.operator * pureState v).trace =
        ∑ x : Fin n → Bool, star (v.ofLp x) * (H.operator *ᵥ v.ofLp) x := fun v =>
    trace_mul_pureState H.operator v
  have hcross : ∑ x : Fin n → Bool, star (φ.ofLp x) * (H.operator *ᵥ ψ.ofLp) x = 0 := by
    have h1 : (∑ x : Fin n → Bool, star (φ.ofLp x) * (H.operator *ᵥ ψ.ofLp) x) =
        ∑ y : Fin n → Bool, star ((H.operator *ᵥ φ.ofLp) y) * ψ.ofLp y := by
      have hH (y x) : star (H.operator y x) = H.operator x y := congrFun (congrFun hop_H.eq x) y
      sum_ring [Matrix.mulVec, dotProduct, star_sum, star_mul, hH]
    rw [h1, hop_phi]
    simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero]
  rw [CheckHamiltonian.energy, CheckHamiltonian.energy, htr_inner, htr_inner]
  have hvec :
      H.operator *ᵥ ((a : ℂ) • φ + (b : ℂ) • ψ).ofLp = (b : ℂ) • (H.operator *ᵥ ψ.ofLp) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hop_phi, smul_zero, zero_add]
  rw [hvec]
  have hexp : (∑ x : Fin n → Bool,
      star (((a : ℂ) • φ + (b : ℂ) • ψ).ofLp x) * ((b : ℂ) • (H.operator *ᵥ ψ.ofLp)) x) =
      ((b ^ 2 : ℝ) : ℂ) * ∑ x : Fin n → Bool, star (ψ.ofLp x) * (H.operator *ᵥ ψ.ofLp) x := by
    have hsplit : (∑ x : Fin n → Bool,
        star (((a : ℂ) • φ + (b : ℂ) • ψ).ofLp x) * ((b : ℂ) • (H.operator *ᵥ ψ.ofLp)) x) =
        ((a : ℂ) * (b : ℂ)) * (∑ x : Fin n → Bool, star (φ.ofLp x) * (H.operator *ᵥ ψ.ofLp) x) +
        ((b : ℂ) * (b : ℂ)) * (∑ x : Fin n → Bool, star (ψ.ofLp x) * (H.operator *ᵥ ψ.ofLp) x) := by
      sum_ring [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [hsplit, hcross, mul_zero, zero_add, sq, Complex.ofReal_mul]
  rw [hexp, Complex.re_ofReal_mul]

private lemma norm_sq_comb_ket {N : ℕ} {φ : Qubits N} {x₀ : Fin N → Bool} {a b r : ℝ}
    (hφ : ‖φ‖ = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : φ.ofLp x₀ = (r : ℂ)) :
    ‖(a : ℂ) • φ + (b : ℂ) • ket x₀‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * r := by
  have hna := @norm_add_sq ℂ _ _ _ _ ((a : ℂ) • φ) ((b : ℂ) • ket x₀)
  have h1 : ‖(a : ℂ) • φ‖ = a := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, hφ, mul_one]
  have h2 : ‖(b : ℂ) • ket x₀‖ = b := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb, norm_ket, mul_one]
  have hφk : inner ℂ φ (ket x₀) = (r : ℂ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single x₀]
    · rw [RCLike.inner_apply', ← Complex.star_def, ket_apply, ite_eq_left rfl, mul_one, hx,
        Complex.star_def, Complex.conj_ofReal]
    · intro z _ hz
      simp only [ket_apply, ite_eq_right hz]
      exact inner_zero_right _
    · intro hm
      exact absurd (Finset.mem_univ x₀) hm
  have hinner : (inner ℂ ((a : ℂ) • φ) ((b : ℂ) • ket x₀)).re = a * b * r := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hφk, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [h1, h2, RCLike.re_eq_complex_re, hinner] at hna
  linarith

/-- **Energy Non-Robustness of `M₂` (universal bound):**
Every frustration-free check Hamiltonian `H : CheckHamiltonian n m` and every `ε ∈ (0, 1]`
admits a unit state `ψ` of energy `≤ ε` with `(ε / 2)⁴ ≤ stabilizerRenyi2Xi ψ` and
`stabilizerRenyi2 ψ ≤ 4 log₂(1 / ε) + 4`. -/
theorem stabilizerRenyi2_energy_nonRobust {n m : ℕ} (H : CheckHamiltonian n m)
    (hFF : H.IsFrustrationFree) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ H.energy (pureState ψ) ≤ ε ∧
      (ε / 2) ^ 4 ≤ stabilizerRenyi2Xi ψ ∧
      stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 (1 / ε) + 4 := by
  rcases hFF with ⟨ψ_gs, hgs_norm, hgs_eig⟩
  let x₀ : Fin n → Bool := fun _ => false
  let c₀ : ℂ := ψ_gs.ofLp x₀
  let phase : ℂ := if c₀ = 0 then 1 else star c₀ / (‖c₀‖ : ℂ)
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp only [phase]
    split_ifs with hc
    · exact norm_one
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c₀),
        div_self (norm_ne_zero_iff.mpr hc)]
  let φ : Qubits n := phase • ψ_gs
  have hφ_norm : ‖φ‖ = 1 := by rw [norm_smul, hphase_norm, hgs_norm, mul_one]
  have hφ_eig : ∀ j : Fin m, H.checks j *ᵥ φ.ofLp = φ.ofLp := fun j => by
    dsimp only [φ]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hgs_eig j]
  have hφ_x0 : φ.ofLp x₀ = (‖c₀‖ : ℂ) := by
    dsimp only [φ, phase]
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with hc
    · change 1 * c₀ = (‖c₀‖ : ℂ)
      rw [hc, norm_zero, Complex.ofReal_zero, mul_zero]
    · change (star c₀ / (‖c₀‖ : ℂ)) * c₀ = (‖c₀‖ : ℂ)
      rw [div_mul_eq_mul_div, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)]
  have hγ_le : ‖c₀‖ ≤ 1 := by
    have h1 := Finset.single_le_sum (f := fun z : Fin n → Bool => ‖ψ_gs.ofLp z‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ x₀)
    rw [← EuclideanSpace.norm_sq_eq, hgs_norm, one_pow] at h1
    nlinarith [norm_nonneg c₀]
  set α : ℝ := Real.sqrt (1 - ε)
  set β : ℝ := Real.sqrt ε
  let raw : Qubits n := (α : ℂ) • φ + (β : ℂ) • ket x₀
  have hraw_sq : ‖raw‖ ^ 2 = 1 + 2 * α * β * ‖c₀‖ := by
    have h := norm_sq_comb_ket (a := α) (b := β) hφ_norm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hφ_x0
    change ‖raw‖ ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β * ‖c₀‖ at h
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hε0.le] at h
    linarith
  have hZ_ge1 : 1 ≤ ‖raw‖ ^ 2 := by
    have : 0 ≤ 2 * α * β * ‖c₀‖ := by positivity
    linarith
  have hZ_le2 : ‖raw‖ ^ 2 ≤ 2 := by
    have hsq : (2 * α * β) ^ 2 = 4 * ((1 - ε) * ε) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hε0.le]
      ring
    have hab : 2 * α * β ≤ 1 := by
      nlinarith [sq_nonneg (1 - 2 * ε), Real.sqrt_nonneg (1 - ε), Real.sqrt_nonneg ε]
    nlinarith [norm_nonneg c₀]
  have hraw_pos : 0 < ‖raw‖ := by nlinarith [norm_nonneg raw]
  let ψ : Qubits n := ((‖raw‖⁻¹ : ℝ) : ℂ) • raw
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hraw_pos.le),
      inv_mul_cancel₀ hraw_pos.ne']
  have hψ_energy : H.energy (pureState ψ) ≤ ε := by
    have hlin : ψ = ((‖raw‖⁻¹ * α : ℝ) : ℂ) • φ + ((‖raw‖⁻¹ * β : ℝ) : ℂ) • ket x₀ := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_smul, mul_smul, ← smul_add]
    rw [hlin, checkHamiltonian_energy_of_linearComb H hφ_eig, mul_pow, inv_pow,
      Real.sq_sqrt hε0.le]
    have hE_le1 := H.energy_le_one (isDensityMatrix_pureState (norm_ket x₀))
    have hinv_le1 : (‖raw‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ_ge1
    calc (‖raw‖ ^ 2)⁻¹ * ε * H.energy (pureState (ket x₀))
        ≤ (‖raw‖ ^ 2)⁻¹ * ε * 1 := mul_le_mul_of_nonneg_left hE_le1 (by positivity)
      _ ≤ 1 * ε := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right hinv_le1 hε0.le
      _ = ε := one_mul ε
  have hoverlap : ε / 2 ≤ ‖ψ.ofLp x₀‖ ^ 2 := by
    have hval : ψ.ofLp x₀ = ((‖raw‖⁻¹ * (α * ‖c₀‖ + β) : ℝ) : ℂ) := by
      dsimp only [ψ, raw]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hφ_x0, ket_apply, ↓reduceIte, mul_one, Complex.ofReal_mul, Complex.ofReal_add]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    have hge_b : ε ≤ (α * ‖c₀‖ + β) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ε)
        (show β ≤ α * ‖c₀‖ + β by linarith [mul_nonneg (Real.sqrt_nonneg (1 - ε)) (norm_nonneg c₀)])
        2
      rwa [Real.sq_sqrt hε0.le] at hsq
    have hinv_ge : (2 : ℝ)⁻¹ ≤ (‖raw‖ ^ 2)⁻¹ := inv_anti₀ (by linarith) hZ_le2
    calc ε / 2 = (2 : ℝ)⁻¹ * ε := by ring
      _ ≤ (‖raw‖ ^ 2)⁻¹ * (α * ‖c₀‖ + β) ^ 2 := mul_le_mul hinv_ge hge_b hε0.le (by positivity)
  have hXi_ge : (ε / 2) ^ 4 ≤ stabilizerRenyi2Xi ψ :=
    (pow_le_pow_left₀ (by positivity) hoverlap 4).trans
      (stabilizerRenyi2Xi_ge_basis_overlap_pow_four ψ x₀)
  have hM2_le : stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 (1 / ε) + 4 := by
    unfold stabilizerRenyi2
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hXi_ge
    have hlog_eq : Real.logb 2 ((ε / 2) ^ 4) = -(4 * Real.logb 2 (1 / ε) + 4) := by
      rw [Real.logb_pow, Real.logb_div hε0.ne' two_ne_zero, Real.logb_self_eq_one (by norm_num),
        Real.logb_div one_ne_zero hε0.ne', Real.logb_one, zero_sub]
      push_cast
      ring
    linarith
  exact ⟨ψ, hψ_norm, hψ_energy, hXi_ge, hM2_le⟩

private noncomputable def psiKRaw (K : ℕ) : Qubits K :=
  ((12 / 13 : ℝ) : ℂ) • magicProductState K + ((5 / 13 : ℝ) : ℂ) • ket (fun _ => false)

/-- Explicit normalized separation state `psiK K ∝ (12 / 13) |T⟩^{⊗K} + (5 / 13) |0^K⟩`. -/
@[expose] noncomputable def psiK (K : ℕ) : Qubits K :=
  let raw : Qubits K :=
    ((12 / 13 : ℝ) : ℂ) • magicProductState K + ((5 / 13 : ℝ) : ℂ) • ket (fun _ => false)
  ((‖raw‖⁻¹ : ℝ) : ℂ) • raw

private lemma magicProductState_entry_zero (K : ℕ) :
    (magicProductState K).ofLp (fun _ => false) = ((((Real.sqrt 2)⁻¹ : ℝ) ^ K : ℝ) : ℂ) := by
  dsimp only [magicProductState]
  have hprod : (∏ _i : Fin K, if (false : Bool) then zeta8 else (1 : ℂ)) = 1 :=
    Finset.prod_eq_one fun _ _ => rfl
  rw [hprod, mul_one, Complex.ofReal_pow]

private lemma psiKRaw_entry_zero (K : ℕ) :
    (psiKRaw K).ofLp (fun _ => false) =
      (((12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13 : ℝ) : ℂ) := by
  dsimp only [psiKRaw]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    magicProductState_entry_zero, ket_apply, ↓reduceIte, mul_one, Complex.ofReal_add,
    Complex.ofReal_mul]

private lemma psiKRaw_norm_entry_of_ne_zero {K : ℕ} {z : Fin K → Bool}
    (hz : z ≠ fun _ => false) :
    ‖(psiKRaw K).ofLp z‖ = (12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
  dsimp only [psiKRaw]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, ite_eq_right hz, mul_zero, add_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 13), norm_magicProductState_entry]

private lemma magicLocalHamiltonian_energy_ket_zero {K : ℕ} (hK : 1 ≤ K) :
    (magicLocalHamiltonian K).energy (pureState (ket (fun _ => false))) = 1 / 2 := by
  let x₀ : Fin K → Bool := fun _ => false
  change (magicLocalHamiltonian K).energy (pureState (ket x₀)) = 1 / 2
  rw [CheckHamiltonian.energy_eq_avg_checkDefect]
  have hdef (i : Fin K) : checkDefect ((magicLocalHamiltonian K).checks i) (pureState (ket x₀)) =
      1 / 2 := by
    rw [checkDefect_eq (isDensityMatrix_pureState (norm_ket x₀))]
    have htr0 (p : PauliVec K) (hp1 : p.1 i = 1) :
        (hermPauliOp p * pureState (ket x₀)).trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply, ket_apply]
      by_cases hy : y = x₀
      · subst hy
        simp only [↓reduceIte, star_one, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
        rw [hermPauliOp, ← pauliString, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
        have hne : x₀ ≠ x₀ + (toZModSpace (Fin K)).symm p.1 := fun h => by
          have hi := congrFun h i
          change false = (false ^^ bitEquiv (p.1 i)) at hi
          rw [hp1] at hi
          simp [bitEquiv] at hi
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hy, star_zero]
        exact Finset.sum_eq_zero fun _ _ => by simp only [mul_zero]
    dsimp only [magicLocalHamiltonian]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      htr0 _ (Pi.single_eq_same i 1), htr0 _ (Pi.single_eq_same i 1), add_zero, smul_zero,
      Complex.zero_re, sub_zero]
  simp_rw [hdef]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hK_ne]

private lemma stabilizerSubspace_psiK_eq_bot {K : ℕ}
    (hpsiK_norm : ‖psiK K‖ = 1) (hraw_pos : 0 < ‖psiKRaw K‖) :
    stabilizerSubspace (psiK K) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  by_contra hp0
  have hpsi_ne : psiK K ≠ 0 := fun h => by
    rw [h, norm_zero] at hpsiK_norm
    exact zero_ne_one hpsiK_norm
  rcases (mem_stabilizerSubspace_iff hpsi_ne p).mp hp with ⟨sp, hsp⟩
  let bx : Fin K → Bool := (toZModSpace (Fin K)).symm p.1
  let bz : Fin K → Bool := (toZModSpace (Fin K)).symm p.2
  have hraw_eig :
      hermPauliOp p *ᵥ (psiKRaw K).ofLp = (if sp then (-1 : ℂ) else 1) • (psiKRaw K).ofLp := by
    have h1 := congrArg (fun v => ((‖psiKRaw K‖ : ℝ) : ℂ) • v) hsp
    change ((‖psiKRaw K‖ : ℝ) : ℂ) •
        (hermPauliOp p *ᵥ (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K).ofLp) =
      ((‖psiKRaw K‖ : ℝ) : ℂ) • ((if sp then (-1 : ℂ) else 1) •
        (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K).ofLp) at h1
    have hinv : ((‖psiKRaw K‖ : ℝ) : ℂ) * ((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hraw_pos.ne', Complex.ofReal_one]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul, hinv, one_smul,
      mul_comm ((‖psiKRaw K‖ : ℝ) : ℂ), mul_assoc, hinv, mul_one] at h1
    exact h1
  have hr_pos : 0 < ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by positivity
  by_cases hp1 : p.1 = 0
  · obtain ⟨r, hr⟩ : ∃ r : Fin K, p.2 r = 1 := by
      by_contra hall
      push Not at hall
      exact hp0 (Prod.ext hp1 (funext fun r =>
        (ZMod.eq_zero_or_one (p.2 r)).resolve_right (hall r)))
    have hZ : hermPauliOp p = pauliZPow bz := by
      rw [show p = (0, p.2) from Prod.ext hp1 rfl, hermPauliOp,
        yCount_eq_zero (fun _ => Or.inl rfl), pow_zero, one_smul, map_zero, pauliXPow_zero,
        Matrix.one_mul]
    have hmul_eval (z : Fin K → Bool) :
        (hermPauliOp p *ᵥ (psiKRaw K).ofLp) z = (signVal (bz ⬝ᵥ z) : ℂ) * (psiKRaw K).ofLp z := by
      rw [hZ, Matrix.mulVec, dotProduct, Finset.sum_eq_single z (fun w _ hw => by
        rw [pauliZPow_apply, ite_eq_right hw.symm, zero_mul])
        (fun h => absurd (Finset.mem_univ z) h), pauliZPow_apply, ite_eq_left rfl]
    have h0 := congrFun hraw_eig (fun _ => false)
    rw [hmul_eval _, show bz ⬝ᵥ (fun _ => false) = false from dotProduct_zero _, signVal_false,
      Complex.ofReal_one, one_mul] at h0
    have hraw0_ne : (psiKRaw K).ofLp (fun _ => false) ≠ 0 := by
      rw [psiKRaw_entry_zero]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith)
    have hsp_false : sp = false := by
      cases sp
      · rfl
      · simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at h0
        have h2 : (2 : ℂ) * (psiKRaw K).ofLp (fun _ => false) = 0 := by linear_combination h0
        exact absurd ((mul_eq_zero.mp h2).resolve_left two_ne_zero) hraw0_ne
    let er : Fin K → Bool := Pi.single r true
    have her := congrFun hraw_eig er
    rw [hmul_eval er, hsp_false, dotProduct_single, Bool.mul_eq_and, Bool.and_true,
      show bz r = true by simp only [bz, toZModSpace_symm_apply, hr]; rfl,
      signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at her
    simp only [Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at her
    have hne0 : er ≠ fun _ => false := fun h => by
      have := congrFun h r
      simp only [er, Pi.single_eq_same, Bool.true_eq_false] at this
    have her_ne : (psiKRaw K).ofLp er ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [psiKRaw_norm_entry_of_ne_zero hne0]; positivity)
    have h2 : (2 : ℂ) * (psiKRaw K).ofLp er = 0 := by linear_combination -her
    exact her_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  · have ha_ne : bx ≠ fun _ => false := fun h =>
      hp1 ((toZModSpace (Fin K)).symm.injective (h.trans (map_zero _).symm))
    have h0 := congrArg norm (congrFun hraw_eig (fun _ => false))
    have hL_norm : ‖(hermPauliOp p *ᵥ (psiKRaw K).ofLp) (fun _ => false)‖ =
        (12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
      rw [Matrix.mulVec, dotProduct]
      have hxp : (fun _ => false) + bx = bx := zero_add _
      have hsum : (∑ z : Fin K → Bool, hermPauliOp p (fun _ => false) z * (psiKRaw K).ofLp z) =
          Complex.I ^ yCount p * (signVal (bz ⬝ᵥ bx) : ℂ) * (psiKRaw K).ofLp bx := by
        rw [Finset.sum_eq_single bx]
        · rw [hermPauliOp, ← pauliString, Matrix.smul_apply, pauliString_apply, smul_eq_mul,
            hxp, ite_eq_left rfl, mul_assoc]
        · intro z _ hz
          rw [hermPauliOp, ← pauliString, Matrix.smul_apply, pauliString_apply, smul_eq_mul,
            hxp, ite_eq_right hz, mul_zero, zero_mul]
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      have hs_norm : ‖signVal (bz ⬝ᵥ bx)‖ = 1 := by cases bz ⬝ᵥ bx <;> simp [signVal]
      rw [hsum, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        Complex.norm_real, hs_norm, one_mul, psiKRaw_norm_entry_of_ne_zero ha_ne]
    have hR_norm : ‖((if sp then (-1 : ℂ) else 1) • (psiKRaw K).ofLp) (fun _ => false)‖ =
        (12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hsp_norm : ‖if sp then (-1 : ℂ) else 1‖ = 1 := by cases sp <;> simp
      rw [hsp_norm, one_mul, psiKRaw_entry_zero, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hL_norm, hR_norm] at h0
    linarith

/-- **Explicit Separation Between Stabilizer Nullity and `M₂`:**
For all `K : ℕ`, the unit state `psiK K` achieves energy `< 1 / 10` on `magicLocalHamiltonian K`,
maximal linear stabilizer nullity `stabilizerNullity (psiK K) = K`, and constant 2-Rényi purity
`1 / 40000 < stabilizerRenyi2Xi (psiK K)` (`stabilizerRenyi2 (psiK K) < 16`). -/
theorem psiK_nullity_vs_renyi2 {K : ℕ} :
    ‖psiK K‖ = 1 ∧
    (magicLocalHamiltonian K).energy (pureState (psiK K)) < 1 / 10 ∧
    stabilizerNullity (psiK K) = K ∧
    (1 / 40000 : ℝ) < stabilizerRenyi2Xi (psiK K) ∧
    stabilizerRenyi2 (psiK K) < 16 := by
  have hr_pos : 0 < ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by positivity
  have hr_le1 : ((Real.sqrt 2)⁻¹ : ℝ) ^ K ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one zero_le_two).2 (by norm_num)))
  have hraw_sq : ‖psiKRaw K‖ ^ 2 = 1 + (120 / 169 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
    have h := norm_sq_comb_ket (norm_magicProductState K) (by norm_num : (0 : ℝ) ≤ 12 / 13)
      (by norm_num : (0 : ℝ) ≤ 5 / 13) (magicProductState_entry_zero K)
    change ‖psiKRaw K‖ ^ 2 = _ at h
    linarith
  have hZ_gt1 : 1 < ‖psiKRaw K‖ ^ 2 := by nlinarith
  have hZ_lt2 : ‖psiKRaw K‖ ^ 2 < 2 := by nlinarith
  have hraw_pos : 0 < ‖psiKRaw K‖ := by nlinarith [norm_nonneg (psiKRaw K)]
  have hpsiK_norm : ‖psiK K‖ = 1 := by
    change ‖((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hraw_pos.le),
      inv_mul_cancel₀ hraw_pos.ne']
  have hE_lt : (magicLocalHamiltonian K).energy (pureState (psiK K)) < 1 / 10 := by
    have hlin : psiK K = ((‖psiKRaw K‖⁻¹ * (12 / 13) : ℝ) : ℂ) • magicProductState K +
        ((‖psiKRaw K‖⁻¹ * (5 / 13) : ℝ) : ℂ) • ket (fun _ => false) := by
      dsimp only [psiK, psiKRaw]
      rw [smul_add, smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
    have hE_ket : (magicLocalHamiltonian K).energy (pureState (ket (fun _ => false))) ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · rw [CheckHamiltonian.energy_eq_avg_checkDefect]
        norm_num
      · exact (magicLocalHamiltonian_energy_ket_zero hK).le
    rw [hlin, checkHamiltonian_energy_of_linearComb (magicLocalHamiltonian K)
      (magicLocalHamiltonian_fixes_magicProductState K), mul_pow, inv_pow]
    nlinarith [inv_lt_one_of_one_lt₀ hZ_gt1, mul_le_mul_of_nonneg_left hE_ket
      (by positivity : 0 ≤ (‖psiKRaw K‖ ^ 2)⁻¹ * (5 / 13 : ℝ) ^ 2)]
  have hXi_gt : (1 / 40000 : ℝ) < stabilizerRenyi2Xi (psiK K) := by
    have hval : (psiK K).ofLp (fun _ => false) =
        ((‖psiKRaw K‖⁻¹ * ((12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13) : ℝ) : ℂ) := by
      change (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K).ofLp (fun _ => false) = _
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, psiKRaw_entry_zero, Complex.ofReal_mul]
    have hov : (25 / 338 : ℝ) < ‖(psiK K).ofLp (fun _ => false)‖ ^ 2 := by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
      have hsq : (5 / 13 : ℝ) ^ 2 <
          ((12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13) ^ 2 := by
        nlinarith
      nlinarith [inv_strictAnti₀ (by linarith) hZ_lt2, hsq]
    exact ((by norm_num : (1 / 40000 : ℝ) < (25 / 338 : ℝ) ^ 4).trans
      (pow_lt_pow_left₀ hov (by norm_num) (by norm_num))).trans_le
      (stabilizerRenyi2Xi_ge_basis_overlap_pow_four (psiK K) (fun _ => false))
  have hM2_lt : stabilizerRenyi2 (psiK K) < 16 := by
    have hpow : (2 : ℝ) ^ (-16 : ℝ) < stabilizerRenyi2Xi (psiK K) := by
      rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      exact lt_trans (by norm_num) hXi_gt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_rpow two_pos (by norm_num)] at hlog
    unfold stabilizerRenyi2
    linarith
  have hnull : stabilizerNullity (psiK K) = K := by
    unfold stabilizerNullity
    rw [stabilizerSubspace_psiK_eq_bot hpsiK_norm hraw_pos, finrank_bot, Nat.sub_zero]
  exact ⟨hpsiK_norm, hE_lt, hnull, hXi_gt, hM2_lt⟩

end Cslib.Quantum

