/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.SymplecticCliffordConsumers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for `StabilizerNullity`

Concrete finite-dimensional witnesses exercising `pauliSymp`, `hermPauliOp`, `IsCliffordUnitary`
(via the non-Pauli Hadamard gate `H^{⊗2}`), `AdaptiveCliffordT` (using `.clifford`, `.pauliMeas`,
`.tGate`, and `.halt` with classical feed-forward), `stabilizerNullity_adaptive_le`,
`magicLocalHamiltonian_adaptive_tGate_lb`, `toricTwisted_adaptive_tGate_lb`,
`stabilizerRenyi2_energy_nonRobust`, and `psiK_nullity_vs_renyi2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.StabilizerNullity

open Cslib.Quantum Cslib.BitString Matrix

private lemma hadamardN2_ne_one : hadamardN 2 ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h (0 : Fin 2 → Bool)) (fun _ => true)
  rw [hadamardN_apply, Matrix.one_apply, ite_eq_right (by decide), zero_dotProduct,
    show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one, mul_one] at h01
  norm_num at h01

/-- A concrete adaptive Clifford + `T` circuit on 2 qubits exercising `.clifford` (`H^{⊗2}`),
`.pauliMeas` (projective `Z₀` measurement), classical feed-forward branching, `.tGate`, and `.halt`.
-/
private noncomputable def adaptiveCliffordTWitnessCircuit : AdaptiveCliffordT (2 + 0) 1 :=
  .clifford (hadamardClifford 2) (isCliffordUnitary_hadamardClifford 2)
    (.pauliMeas (0, Pi.single 0 1)
      (.tGate 0 .halt)
      (.clifford (hadamardClifford 2) (isCliffordUnitary_hadamardClifford 2) (.tGate 1 .halt)))

/-- Single-qubit `X` and `Z` symplectic vectors have `pauliSymp = 1` and anticommute. -/
example :
    let px : PauliVec 1 := (fun _ => 1, 0)
    let pz : PauliVec 1 := (0, fun _ => 1)
    pauliSymp px pz = 1 ∧
      hermPauliOp px * hermPauliOp pz = -(hermPauliOp pz * hermPauliOp px) := by
  intro px pz
  have hsymp : pauliSymp px pz = 1 := rfl
  have hcomm := hermPauliOp_mul_comm_iff px pz
  rw [hsymp] at hcomm
  refine ⟨hsymp, ?_⟩
  simpa only [one_ne_zero, ↓reduceIte, neg_smul, one_smul] using hcomm

/-- Non-degenerate adaptive Clifford + `T` circuit witness on `magicLocalHamiltonian 2` using a
non-identity Clifford unitary (`H^{⊗2}`), mid-circuit Pauli measurement with feed-forward, and one
`T`-gate per branch, verifying `IsDensityMatrix`, `stabilizerNullity ≤ 1`, and the adaptive energy
lower bound `(2 - 1) / 2 * ((2 - √2) / 4)`. -/
example :
    hadamardN 2 ≠ 1 ∧
      IsDensityMatrix (adaptiveCliffordTWitnessCircuit.outputSystemState 2 0) ∧
      (∀ b ∈ adaptiveCliffordTWitnessCircuit.branches (ket (fun _ => false)),
        0 < b.1 ∧ ‖b.2‖ = 1 ∧ stabilizerNullity b.2 ≤ 1) ∧
      (1 / 2 : ℝ) * ((2 - Real.sqrt 2) / 4) ≤
        (magicLocalHamiltonian 2).energy
          (adaptiveCliffordTWitnessCircuit.outputSystemState 2 0) := by
  have hlb := magicLocalHamiltonian_adaptive_tGate_lb adaptiveCliffordTWitnessCircuit
  norm_num at hlb
  exact ⟨hadamardN2_ne_one, adaptiveCliffordTWitnessCircuit.isDensityMatrix_outputSystemState,
    stabilizerNullity_adaptive_le adaptiveCliffordTWitnessCircuit, hlb⟩

/-- Concrete instances of `toricTwisted_adaptive_tGate_lb` (at `L = 3`, `t = 0`),
`magicLocalHamiltonian_frustrationFree`, `stabilizerRenyi2_energy_nonRobust` (at interior point
`ε = 1 / 2` and upper endpoint `ε = 1` of `(0, 1]`), `stabilizerSubspace_zero`, and
`psiK_nullity_vs_renyi2` (at `K = 1` and `K = 0`). -/
example :
    let C : AdaptiveCliffordT (2 * 3 * 3 + 0) 0 := .halt
    ((toricTwistedHamiltonian 3).energy (C.outputSystemState (2 * 3 * 3) 0) >
        ((((3 / 3) ^ 2 : ℕ) : ℝ) / (4 * (3 : ℝ) * (3 : ℝ))) * ((2 - Real.sqrt 2) / 4)) ∧
    (∃ ψ : Qubits 1, ‖ψ‖ = 1 ∧
      (magicLocalHamiltonian 1).energy (pureState ψ) ≤ 1 / 2 ∧
      stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 2 + 4) ∧
    (∃ ψ : Qubits 1, ‖ψ‖ = 1 ∧
      (magicLocalHamiltonian 1).energy (pureState ψ) ≤ 1 ∧
      stabilizerRenyi2 ψ ≤ 4) ∧
    (‖psiK 1‖ = 1 ∧ stabilizerNullity (psiK 1) = 1 ∧ stabilizerRenyi2 (psiK 1) < 16) ∧
    (stabilizerSubspace (0 : Qubits 2) = ⊥ ∧
      (magicLocalHamiltonian 0).energy (pureState (psiK 0)) < 1 / 10 ∧
      stabilizerNullity (psiK 0) = 0 ∧ stabilizerRenyi2 (psiK 0) < 16) := by
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hlb := toricTwisted_adaptive_tGate_lb (by omega) C hle
    norm_num at hlb
  · obtain ⟨ψ, hnorm, he, _, hm2⟩ :=
      stabilizerRenyi2_energy_nonRobust (magicLocalHamiltonian 1)
        (magicLocalHamiltonian_frustrationFree 1) (ε := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨ψ, hnorm, he, ?_⟩
    simpa only [one_div_div, div_one] using hm2
  · obtain ⟨ψ, hnorm, he, _, hm2⟩ :=
      stabilizerRenyi2_energy_nonRobust (magicLocalHamiltonian 1)
        (magicLocalHamiltonian_frustrationFree 1) (ε := 1) (by norm_num) le_rfl
    refine ⟨ψ, hnorm, he, ?_⟩
    simpa only [div_self one_ne_zero, Real.logb_one, mul_zero, zero_add] using hm2
  · obtain ⟨hn, _, hnull, _, hm2⟩ := psiK_nullity_vs_renyi2 (K := 1)
    exact ⟨hn, hnull, hm2⟩
  · obtain ⟨_, hE, hnull, _, hm2⟩ := psiK_nullity_vs_renyi2 (K := 0)
    exact ⟨by simp, hE, hnull, hm2⟩

/-- Cross-`module` unfolding of `@[expose] def stabilizerSubspace` and closure under
`isPauliStabilizer_zero`, `isPauliStabilizer_add` (without `ψ ≠ 0`), and
`isPauliStabilizer_smul`. -/
example :
    IsPauliStabilizer (0 : Qubits 2) ((0 : PauliVec 2) + (1 : ZMod 2) • (0 : PauliVec 2)) ∧
      stabilizerSubspace (0 : Qubits 2) = ⊥ := by
  refine ⟨isPauliStabilizer_add (isPauliStabilizer_zero 0)
    (isPauliStabilizer_smul 1 (isPauliStabilizer_zero 0)), ?_⟩
  unfold stabilizerSubspace
  simp

/-- Exercising `stabilizerNullity_clifford_le` on a non-unit state (`‖2 • |00⟩‖ = 2`) and
`toricTwisted_adaptive_tGate_lb` at the first nontrivial lattice size `L = 3` (`(3 / 3)² = 1`,
forcing `1 ≤ t` for arbitrary ancilla count `a`). -/
example :
    (∃ U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ,
      IsCliffordUnitary U ∧
        ‖(2 : ℂ) • ket (fun _ : Fin 2 => false)‖ = 2 ∧
        stabilizerNullity (unitaryEquiv U ((2 : ℂ) • ket (fun _ : Fin 2 => false))) ≤
          stabilizerNullity ((2 : ℂ) • ket (fun _ : Fin 2 => false))) ∧
    (∀ (a t : ℕ) (C : AdaptiveCliffordT (2 * 3 * 3 + a) t),
      (toricTwistedHamiltonian 3).energy (C.outputSystemState (2 * 3 * 3) a) ≤
        (1 / 36 : ℝ) * ((2 - Real.sqrt 2) / 4) →
      1 ≤ t) := by
  refine ⟨⟨hadamardClifford 2, isCliffordUnitary_hadamardClifford 2, ?_,
      stabilizerNullity_clifford_le (isCliffordUnitary_hadamardClifford 2) _⟩, fun a t C h => ?_⟩
  · rw [norm_smul, norm_ket, mul_one]
    norm_num
  · have hcoeff :
        ((((3 / 3) ^ 2 : ℕ) : ℝ) / (4 * ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))) = (1 / 36 : ℝ) := by
      norm_num
    have hlb := toricTwisted_adaptive_tGate_lb (L := 3) (by omega) C (by rw [hcoeff]; exact h)
    by_contra ht
    have ht0 : t = 0 := by omega
    subst ht0
    norm_num at hlb

/-- Non-commuting-`P₂` witness (`N = 3, K = 2`, `P₁ 0 = Z₀`, `P₂ 0 = X₀ X₂`, `P₁ 1 = Z₁`,
`P₂ 1 = X₁ Z₂`) with `ω(P₂ 0, P₂ 1) = 1` and the tight isotropic centralizer subspace
`S = span {Z₀ Z₂}` (`finrank S = 1`, achieving `1 + 2 ≤ 3`), exercising
`isotropic_centralizer_dim_le`, `stabilizerNullity_energy_lb`, and `adaptive_tGate_energy_lb`
without `ω(P₂ i, P₂ j) = 0` or an explicit `hpair` hypothesis on the energy bounds. -/
example :
    let P₁ : Fin 2 → PauliVec 3 := ![((0 : Fin 3 → ZMod 2), ![1, 0, 0]), (0, ![0, 1, 0])]
    let P₂ : Fin 2 → PauliVec 3 := ![((![1, 0, 1] : Fin 3 → ZMod 2), 0), (![0, 1, 0], ![0, 0, 1])]
    let S : Submodule (ZMod 2) (PauliVec 3) :=
      Submodule.span (ZMod 2) {((0 : Fin 3 → ZMod 2), ![1, 0, 1])}
    pauliSymp (P₂ 0) (P₂ 1) = 1 ∧
      Module.finrank (ZMod 2) S = 1 ∧
      Module.finrank (ZMod 2) S + (Finset.univ : Finset (Fin 2)).card ≤ 3 ∧
      ∃ H : CheckHamiltonian 3 2,
        (∀ i, H.checks i = (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))) ∧
        (max (0 : ℝ) ((2 : ℝ) - (stabilizerNullity (ket (fun _ : Fin (3 + 0) => false)) : ℝ)) /
            (2 : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
          H.energy (systemReducedState 3 0 (ket (fun _ => false))) ∧
        (max (0 : ℝ) ((2 : ℝ) - ((0 : ℕ) : ℝ)) / (2 : ℝ)) * ((2 - Real.sqrt 2) / 4) ≤
          H.energy
            ((AdaptiveCliffordT.halt : AdaptiveCliffordT (3 + 0) 0).outputSystemState 3 0) := by
  intro P₁ P₂ S
  have hpair : ∀ i, pauliSymp (P₁ i) (P₂ i) = 1 := by decide
  have hcomm : ∀ i j, i ≠ j → pauliSymp (P₁ i) (P₁ j) = 0 ∧ pauliSymp (P₁ i) (P₂ j) = 0 := by
    decide
  have hvne : ((0 : Fin 3 → ZMod 2), ![1, 0, 1]) ≠ (0 : PauliVec 3) := by decide
  have hvcomm : ∀ i : Fin 2,
      pauliSymp ((0 : Fin 3 → ZMod 2), ![1, 0, 1]) (P₁ i) = 0 ∧
      pauliSymp ((0 : Fin 3 → ZMod 2), ![1, 0, 1]) (P₂ i) = 0 := by decide
  have hiso : ∀ p ∈ S, ∀ q ∈ S, pauliSymp p q = 0 := by
    intro p hp q hq
    rcases Submodule.mem_span_singleton.mp hp with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hq with ⟨b, rfl⟩
    rw [pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_self, mul_zero, mul_zero]
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ q ∈ S,
      pauliSymp q (P₁ i) = 0 ∧ pauliSymp q (P₂ i) = 0 := by
    intro i _ q hq
    rcases Submodule.mem_span_singleton.mp hq with ⟨a, rfl⟩
    rw [pauliSymp_smul_left, pauliSymp_smul_left, (hvcomm i).1, (hvcomm i).2, mul_zero]
    exact ⟨rfl, rfl⟩
  let H : CheckHamiltonian 3 2 :=
    { checks := fun i => (1 / (Real.sqrt 2 : ℂ)) • (hermPauliOp (P₁ i) + hermPauliOp (P₂ i))
      isHermitian := fun i => by
        rw [IsHermitian, conjTranspose_smul, conjTranspose_add, (hermPauliOp_isHermitian _).eq,
          (hermPauliOp_isHermitian _).eq]
        congr 1
        simp only [one_div, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      sq_eq_one := fun i => by
        have hanti : hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
            hermPauliOp (P₂ i) * hermPauliOp (P₁ i) = 0 := by
          rw [hermPauliOp_mul_comm_iff, hpair i, ite_eq_right one_ne_zero, neg_one_smul,
            neg_add_cancel]
        have hsq2 : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
          rw [one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
          norm_num
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
          hermPauliOp_mul_self, hermPauliOp_mul_self]
        have hadd : (1 : Matrix _ _ ℂ) + hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
            (hermPauliOp (P₂ i) * hermPauliOp (P₁ i) + 1) = (2 : ℂ) • 1 := by
          calc _ = ((1 : Matrix _ _ ℂ) + 1) + (hermPauliOp (P₁ i) * hermPauliOp (P₂ i) +
                hermPauliOp (P₂ i) * hermPauliOp (P₁ i)) := by abel
            _ = (2 : ℂ) • 1 := by rw [hanti, add_zero, two_smul]
        rw [hadd, smul_smul, hsq2, one_smul] }
  refine ⟨by decide, finrank_span_singleton hvne,
    isotropic_centralizer_dim_le P₁ P₂ hpair hcomm S hiso Finset.univ hB,
    H, fun _ => rfl, stabilizerNullity_energy_lb H (Function.Embedding.refl _) P₁ P₂ hcomm
      (fun _ => rfl) (norm_ket _),
    adaptive_tGate_energy_lb H (Function.Embedding.refl _) P₁ P₂ hcomm (fun _ => rfl)
      (.halt : AdaptiveCliffordT (3 + 0) 0)⟩

private theorem non_css_31_clifford_encoder_witness :
    let g₀ : PauliVec 3 := (![1, 1, 0], ![0, 1, 1])
    let g₁ : PauliVec 3 := (![0, 1, 1], ![1, 1, 0])
    let C : StabilizerCode 3 :=
      { stab := Submodule.span (ZMod 2) {g₀, g₁}
        isotropic := fun p hp q hq => by
          rw [Submodule.mem_span_pair] at hp hq
          rcases hp with ⟨a₀, a₁, rfl⟩
          rcases hq with ⟨b₀, b₁, rfl⟩
          have h01 : pauliSymp g₀ g₁ = 0 := by decide
          rw [pauliSymp_add_left, pauliSymp_add_right, pauliSymp_add_right,
            pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
            pauliSymp_smul_left, pauliSymp_smul_right, pauliSymp_smul_left, pauliSymp_smul_right,
            pauliSymp_self, pauliSymp_self, h01, pauliSymp_comm g₁ g₀, h01]
          ring }
    C.logicalDim = 1 ∧
      ∃ E : StabilizerCodeCliffordEncoder C, IsCliffordUnitary E.unitary ∧
        IsCliffordUnitary E.encodeUnitary ∧
        (∀ i, E.logicalX i ∈ C.centralizer ∧ E.logicalZ i ∈ C.centralizer ∧
          E.logicalX i ∉ C.stab) := by
  intro g₀ g₁ C
  have hli : LinearIndependent (ZMod 2) ![g₀, g₁] :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      rw [Fin.sum_univ_two] at hc
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun p => pauliSymp p (0, ![1, 0, 0])) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp g₀ (0, ![1, 0, 0]) = 1 := by decide
        have h1 : pauliSymp g₁ (0, ![1, 0, 0]) = 0 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_one,
          mul_zero, add_zero] at h
        exact h
      have hc1 : c 1 = 0 := by
        have h := congrArg (fun p => pauliSymp p (0, ![0, 0, 1])) hc
        rw [pauliSymp_add_left, pauliSymp_smul_left, pauliSymp_smul_left, pauliSymp_zero_left] at h
        have h0 : pauliSymp g₀ (0, ![0, 0, 1]) = 0 := by decide
        have h1 : pauliSymp g₁ (0, ![0, 0, 1]) = 1 := by decide
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h1, mul_zero,
          mul_one, zero_add] at h
        exact h
      intro i
      refine Fin.cases hc0 (fun j => ?_) i
      rw [Subsingleton.elim j 0]
      exact hc1
  have hrange : Set.range ![g₀, g₁] = {g₀, g₁} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  have hdim_stab : Module.finrank (ZMod 2) C.stab = 2 := by
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g₀, g₁}) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hk : C.logicalDim = 1 := by
    change 3 - Module.finrank (ZMod 2) C.stab = 1
    rw [hdim_stab]
  obtain ⟨E⟩ := exists_stabilizerCode_cliffordEncoder C
  refine ⟨hk, E, E.isClifford, E.encodeUnitary_isClifford, fun i =>
    ⟨E.logicalX_mem_centralizer i, E.logicalZ_mem_centralizer i, fun hmem => by
      have hz : pauliSymp (E.logicalX i) (E.logicalZ i) = 0 := by
        rw [pauliSymp_comm]
        exact (E.logicalZ_mem_centralizer i) _ hmem
      rw [E.logical_symp i] at hz
      exact one_ne_zero hz⟩⟩

private theorem symplectic_consumers_zero_qubit_witness :
    (∃ C : AdaptiveCliffordT (0 + 0) 0,
      (magicLocalHamiltonian 0).energy (C.outputSystemState 0 0) = 0) ∧
    Nonempty (StabilizerCodeCliffordEncoder
      ({ stab := ⊥,
         isotropic := fun _ hp _ _ => by
           rw [Submodule.mem_bot] at hp
           rw [hp, pauliSymp_zero_left] } : StabilizerCode 0)) ∧
    (∀ L₁ L₂ : UnitStabilizerLabel 0,
      ∃ U : unitaryGroup (Fin 0 → Bool) ℂ, IsCliffordUnitary U ∧
        U.val * stabilizerProjector L₁ * U.valᴴ = stabilizerProjector L₂) ∧
    (splitAppendEquiv (le_refl 0) (Fin.elim0, Fin.elim0) = Fin.elim0) := by
  refine ⟨(checkHamiltonian_hyperbolic_tGate_optimal (magicLocalHamiltonian 0)
      (magicLocalHamiltonian_commuting 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).1,
    exists_stabilizerCode_cliffordEncoder _, fun L₁ L₂ => ?_,
    funext fun q => Fin.elim0 q⟩
  obtain ⟨U, hU, _, hconj⟩ := clifford_transitive_stabilizerVec L₁ L₂
  exact ⟨U, hU, hconj⟩

end CslibFrontierTests.Foundations.Quantum.StabilizerNullity
