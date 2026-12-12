/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.VerifierCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.CopySemantics

/-!
# Four-Copy Verifier Analysis for the `QMA` Upper Bound

Develops the four-copy tensor-product witness `fourCopyWitness`, prefix-circuit invariants,
inter-copy witness-slice preservation, final-AND measurement bounds, four-copy product soundness
(`(3 / 4)^4 = 81 / 256`), and malformed-input rejection lemmas backing the headline `QMA` upper
bound theorems in `SubsetVerification.lean` [Fefferman and Kimmel][FeffermanKimmel2018].

## Main definitions

* `Cslib.Quantum.fourCopyWitness`: four-copy tensor-product witness `|S⟩^{⊗ 4} : Qubits (4 * n)`.
* `Cslib.Quantum.evalFourCopies`: sequential evaluation of the four disjoint verifier copies.

## Main results

* `Cslib.Quantum.preimageFinalAnd_measureProb_eq_one`: exact acceptance `= 1` after the final AND
  when all four copy outputs and the all-true flag are supported on `true`.
* `Cslib.Quantum.evalFourCopies_soundness_norm_sq`: four-copy product contraction `≤ 81 / 256` on
  any NO permutation, even on arbitrarily entangled witnesses.
* `Cslib.Quantum.preimageVerifier_acceptProb_nil`, `preimageVerifier_acceptProb_small`,
  `preimageVerifier_acceptProb_not_all_true_ge`: exact rejection (`= 0`) on malformed inputs.

## Implementation notes

This module is imported privately by `SubsetVerification.lean` so internal four-copy invariants and
projection bounds stay encapsulated behind the public verifier family and registered headline
theorems.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Four-copy witness, prefix invariants, and slice preservation -/

/-- 4-copy tensor-product witness state `|S⟩^{⊗ 4} : Qubits (4 * n)`. -/
noncomputable def fourCopyWitness {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits (4 * n) :=
  WithLp.toLp 2 fun z =>
    ∏ r : Fin 4, (subsetState S).ofLp (fun i : Fin n => z ⟨r.val * n + i.val, by
      have : r.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega⟩)

theorem norm_fourCopyWitness {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) :
    ‖fourCopyWitness S‖ = 1 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have hsq : ‖fourCopyWitness S‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ x : Fin 0 → Bool, ‖(subsetState S).ofLp x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, norm_subsetState hS, one_pow]
      have hval : ‖(subsetState S).ofLp Fin.elim0‖ ^ 2 = 1 := by
        rwa [Fintype.sum_eq_single Fin.elim0
          (fun x hx => absurd (funext fun i => i.elim0) hx)] at h1
      have hval' : ∀ z : Fin (4 * 0) → Bool, ‖(fourCopyWitness S).ofLp z‖ ^ 2 = 1 := fun z => by
        rw [fourCopyWitness, WithLp.ofLp_toLp, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_eq_one fun r _ => ?_
        have hfun : (fun i : Fin 0 => z ⟨r.val * 0 + i.val, by omega⟩) = Fin.elim0 :=
          funext fun i => i.elim0
        rw [hfun]
        exact hval
      simp only [hval', Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        mul_zero, pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
    nlinarith [norm_nonneg (fourCopyWitness S)]
  let eqv : (Fin (4 * n) → Bool) ≃ (Fin 4 → Fin n → Bool) :=
    { toFun := fun z r i => z ⟨r.val * n + i.val, by
        have : r.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
        omega⟩
      invFun := fun f j =>
        f ⟨j.val / n, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩
      left_inv := fun z => by
        funext j
        exact congrArg z (Fin.ext (by
          dsimp only
          have := Nat.div_add_mod j.val n
          linarith [mul_comm (j.val / n) n]))
      right_inv := fun f => by
        funext r i
        have hdiv : (r.val * n + i.val) / n = r.val := by
          rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
        have hmod : (r.val * n + i.val) % n = i.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        simp only [hdiv, hmod, Fin.eta] }
  have hsq : ‖fourCopyWitness S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := Fintype.sum_equiv eqv
      (fun z => ‖(fourCopyWitness S).ofLp z‖ ^ 2)
      (fun f : Fin 4 → Fin n → Bool => ∏ r : Fin 4, ‖(subsetState S).ofLp (f r)‖ ^ 2)
      (fun z => by
        simp only [fourCopyWitness, eqv, Equiv.coe_fn_mk, norm_prod, Finset.prod_pow])
    rw [hre,
      ← Fintype.prod_sum (fun (_ : Fin 4) (x : Fin n → Bool) => ‖(subsetState S).ofLp x‖ ^ 2)]
    have h1 : ∑ x : Fin n → Bool, ‖(subsetState S).ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_subsetState hS, one_pow]
    simp only [h1, Finset.prod_const_one]
  nlinarith [norm_nonneg (fourCopyWitness S)]

/-- Embedding of the `4 * n` witness qubits `[n, 5 * n)` into `10 * n + 18`. -/
def verifierWitnessEmb (n : ℕ) : Fin (4 * n) ↪ Fin (10 * n + 18) :=
  blockEmb n (by omega : n + 4 * n ≤ 10 * n + 18)

/-- Classical basis state after running the all-true input prefix `checkAllTrueCodes (5 * n) n`. -/
def verifierPrefixState (n : ℕ) (x : List Bool) : Fin (10 * n + 18) → Bool :=
  GateCode.classicalRun (GateCode.checkAllTrueCodes (5 * n) n) (inputState (10 * n + 18) x)

/-- Sequential evaluation of the four parallel verifier copies on a `10 * n + 18`-qubit state. -/
@[expose] noncomputable def evalFourCopies (n : ℕ) (U : UnitaryOracle)
    (φ : Qubits (10 * n + 18)) : Qubits (10 * n + 18) :=
  (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 3)).eval
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 2)).eval
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 1)).eval
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 0)).eval φ)))

theorem norm_evalFourCopies (n : ℕ) (U : UnitaryOracle) (φ : Qubits (10 * n + 18)) :
    ‖evalFourCopies n U φ‖ = ‖φ‖ := by
  unfold evalFourCopies
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem preimageVerifier_witnessLength_eq {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) {n : ℕ} (hn : 6 ≤ n) :
    (V.description n).witnessLength = 4 * n := by
  rw [hV]
  unfold preimageVerifierDesc
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem preimageVerifier_acceptProb_eq_of_len {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) {n : ℕ} (hn : 6 ≤ n)
    (U : UnitaryOracle) (x : List Bool) (hlen : x.length = n)
    (w : Qubits (V.description x.length).witnessLength)
    (ψ : Qubits (4 * n))
    (hwlen : (V.description x.length).witnessLength = 4 * n)
    (hψ : ∀ z : Fin (4 * n) → Bool, ψ.ofLp z = w.ofLp (z ∘ Fin.cast hwlen)) :
    V.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
          (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ))
        (accepting (10 * n + 18)) := by
  subst hlen
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState UniformUnitaryOracleVerifierFamily.witnessQubits
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription)
        (hD : D = { width := 10 * x.length + 18, witnessLength := 4 * x.length,
                    instructions := preimageVerifierInstructions x.length })
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength)
        (hw' : ∀ z : Fin (4 * x.length) → Bool, ψ.ofLp z = w'.ofLp (z ∘ Fin.cast (by rw [hD]))),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit (10 * x.length + 18) U
              (preimageVerifierInstructions x.length)).eval
            (embedState (verifierWitnessEmb x.length) (inputState (10 * x.length + 18) x) ψ))
          (accepting (10 * x.length + 18)) := by
    intro D hD hwf w' hw'
    subst hD
    have hweq : w' = ψ := by
      ext z
      exact (hw' z).symm
    rw [hweq]
    rfl
  exact haux (V.description x.length)
    (by
      rw [hV]
      unfold preimageVerifierDesc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (V.wellFormed x.length) w hψ

theorem preimagePrefix_bit_false {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (j : Fin (10 * n + 18)) (hj : 6 * n < j.val) :
    ∀ z, z j = true →
      (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ).ofLp z = 0 := by
  intro z hzj
  obtain ⟨_, _, hhigh⟩ := GateCode.classicalRun_checkAllTrueCodes
    (W := 10 * n + 18) (offset := 5 * n) (by omega) (by omega) x hx
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have hnot : ∀ i : Fin (4 * n), verifierWitnessEmb n i ≠ j := fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [verifierWitnessEmb, blockEmb_apply_val] at hv
      omega
    have h1 := hagree j hnot
    have h2 := hhigh j.val (by omega)
    rw [readBit_of_lt _ j.isLt] at h2
    have h2' : verifierPrefixState n x j = false := by
      simpa only [verifierPrefixState, Fin.eta] using h2
    rw [h1, h2'] at hzj
    cases hzj
  · rfl

theorem preimagePrefix_ancZero {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (r : ℕ) :
    AncZero n r (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ) :=
  fun z j hj hzj =>
    preimagePrefix_bit_false hx ψ j (by
      have hj1 := hj.le_wire
      simp only [copyAncBase] at hj1
      omega) z hzj

theorem preimagePrefix_bit_6n {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) {b : Bool} (hb : x.all id = b) :
    ∀ z, z ⟨6 * n, by omega⟩ = !b →
      (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ).ofLp z = 0 := by
  intro z hzj
  obtain ⟨h6n_raw, _, _⟩ := GateCode.classicalRun_checkAllTrueCodes
    (W := 10 * n + 18) (offset := 5 * n) (by omega) (by omega) x hx
  have h56 : 5 * n + n = 6 * n := by omega
  have h6n : readBit (verifierPrefixState n x) (6 * n) = x.all id := by
    simpa only [verifierPrefixState, h56] using h6n_raw
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have hnot : ∀ i : Fin (4 * n), verifierWitnessEmb n i ≠ ⟨6 * n, by omega⟩ := fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [verifierWitnessEmb, blockEmb_apply_val] at hv
      omega
    have h1 := hagree ⟨6 * n, by omega⟩ hnot
    rw [hb, readBit_of_lt _ (by omega : 6 * n < 10 * n + 18)] at h6n
    have h6n' : verifierPrefixState n x ⟨6 * n, by omega⟩ = b := h6n
    rw [h1, h6n'] at hzj
    cases b <;> cases hzj
  · rfl

theorem not_inCopyBlock_out {n r s : ℕ} (hr : r < 4) (hrs : r ≠ s) :
    ¬InCopyBlock n r (copyAncBase n s + 1) :=
  not_inCopyBlock_of_anc_ne hr hrs ⟨by omega, by omega⟩

theorem not_inCopyBlock_6n {n r : ℕ} (hr : r < 4) : ¬InCopyBlock n r (6 * n) := by
  intro hmem
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  rcases hmem with ⟨h1, h2⟩ | hanc
  · omega
  · have h1 := hanc.le_wire
    simp only [copyAncBase] at h1
    omega

theorem not_inCopyBlock_fb {n r j : ℕ} (hr : r < 4) :
    ¬InCopyBlock n r (10 * n + 13 + j) := by
  intro hmem
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  rcases hmem with ⟨h1, h2⟩ | hanc
  · omega
  · have h2 := hanc.wire_lt
    simp only [copyAncBase] at h2
    omega

theorem preimageVerifier_eval_eq_finalAnd {n : ℕ} (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (4 * n)) :
    (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
        (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ) =
      (Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval
        (evalFourCopies n U (embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ)) := by
  have hpref : (Circuit.ofCodes (10 * n + 18) (GateCode.checkAllTrueCodes (5 * n) n)).eval
      (embedState (verifierWitnessEmb n) (inputState (10 * n + 18) x) ψ) =
        embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ :=
    eval_checkAllTrueCodes_embedState (by omega) (by omega) (verifierWitnessEmb n)
      (fun i => by
        simp only [verifierWitnessEmb, blockEmb_apply_val]
        omega)
      (fun i => by
        simp only [verifierWitnessEmb, blockEmb_apply_val]
        omega)
      (inputState (10 * n + 18) x) ψ
  unfold preimageVerifierInstructions evalFourCopies
  simp only [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode, hpref]

theorem evalFourCopies_preserves_bit_false {n : ℕ} (hn : 0 < n) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : ∀ r < 4, ¬InCopyBlock n r j.val)
    {φ : Qubits (10 * n + 18)} (hφ : ∀ z, z j = true → φ.ofLp z = 0) :
    ∀ z, z j = true → (evalFourCopies n U φ).ofLp z = 0 :=
  copyCircuit_preserves_bit_false hn U j (hj 3 (by omega))
    (copyCircuit_preserves_bit_false hn U j (hj 2 (by omega))
      (copyCircuit_preserves_bit_false hn U j (hj 1 (by omega))
        (copyCircuit_preserves_bit_false hn U j (hj 0 (by omega)) hφ)))

theorem copyCircuit_preserves_bitProj_zero {n r : ℕ} (hn : 0 < n)
    (U : UnitaryOracle) (q : Fin (10 * n + 18)) (hq : ¬InCopyBlock n r q.val) (b : Bool)
    {ψ : Qubits (10 * n + 18)} (h0 : bitProj q b ψ = 0) :
    bitProj q b
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval ψ) = 0 := by
  rw [← copyCircuit_comm_bitProj hn U q hq b ψ, h0, map_zero]

/-- Every witness slice of `embedState (verifierWitnessEmb n) s₁ (fourCopyWitness S)` on copy `r`
is a scalar multiple of `preimageState σ` whenever `preimageSet σ = S`. -/
theorem fourCopyWitness_slice_eq_smul {n r : ℕ} (hr : r < 4)
    {S : Finset (Fin n → Bool)} {σ : Equiv.Perm (Fin n → Bool)} (hpre : preimageSet σ = S)
    (s₁ : Fin (10 * n + 18) → Bool) (ext : _) :
    ∃ c : ℂ,
      copyWitnessSlice hr (embedState (verifierWitnessEmb n) s₁ (fourCopyWitness S)) ext =
        c • preimageState σ := by
  let e4 := verifierWitnessEmb n
  have hpre_eq : preimageState σ = subsetState S := by rw [preimageState, hpre]
  rw [hpre_eq]
  have hr_mul (k : ℕ) (hk : k < 4) : k * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  by_cases hag : ∀ j : Fin (10 * n + 18), (¬∃ i : Fin (4 * n), e4 i = j) →
      (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext) j = s₁ j
  · -- Matching external bits: factor out the product of the other three witness copies.
    refine ⟨∏ r' ∈ (univ : Finset (Fin 4)).erase ⟨r, hr⟩,
      (subsetState S).ofLp (fun i : Fin n =>
        (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
          ⟨n + r'.val * n + i.val, by
            have := hr_mul r'.val r'.isLt
            omega⟩), ?_⟩
    ext x'
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply]
    have hagree' : AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := by
      intro j hj
      have hj_not : ¬∃ i : Fin n, copyWitnessEmb n r hr i = j := by
        rintro ⟨i, rfl⟩
        apply hj ⟨r * n + i.val, by
          have := hr_mul r hr
          omega⟩
        apply Fin.ext
        simp only [e4, verifierWitnessEmb, copyWitnessEmb, blockEmb_apply_val]
        omega
      rw [splitEquiv_symm_apply_of_not _ _ _ j hj_not]
      have h := hag j (fun ⟨i, hi⟩ => hj i hi)
      rwa [splitEquiv_symm_apply_of_not _ _ _ j hj_not] at h
    rw [ite_eq_left hagree']
    simp only [fourCopyWitness, Function.comp_apply]
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨r, hr⟩ : Fin 4)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r' hr' => ?_
      have hrne : r'.val ≠ r := fun h => (Finset.mem_erase.mp hr').1 (Fin.ext h)
      refine congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hidx : e4 ⟨r'.val * n + i.val, by
            have := hr_mul r'.val r'.isLt
            omega⟩ =
          ⟨n + r'.val * n + i.val, by
            have := hr_mul r'.val r'.isLt
            omega⟩ := by
        apply Fin.ext
        simp only [e4, verifierWitnessEmb, blockEmb_apply_val]
        omega
      rw [hidx]
      have hnot : ¬∃ k : Fin n, copyWitnessEmb n r hr k =
          ⟨n + r'.val * n + i.val, by
            have := hr_mul r'.val r'.isLt
            omega⟩ := by
        rintro ⟨k, hk⟩
        have hval := congrArg Fin.val hk
        simp only [copyWitnessEmb, blockEmb_apply_val] at hval
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have : (r'.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
          have : r'.val * n + n ≤ r * n := by linarith
          omega
        · have : (r + 1) * n ≤ r'.val * n := Nat.mul_le_mul_right n (by omega)
          have : r * n + n ≤ r'.val * n := by linarith
          omega
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    · refine congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hidx : e4 ⟨r * n + i.val, by
            have := hr_mul r hr
            omega⟩ = copyWitnessEmb n r hr i := by
        apply Fin.ext
        simp only [e4, verifierWitnessEmb, copyWitnessEmb, blockEmb_apply_val]
        omega
      rw [hidx, splitEquiv_symm_apply_wire]
  · -- Mismatched external bits: the entire slice is identically zero.
    refine ⟨0, ?_⟩
    ext x'
    simp only [copyWitnessSlice, zero_smul, WithLp.ofLp_zero, Pi.zero_apply, embedState_apply]
    have hdis' : ¬AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := by
      intro hagree'
      apply hag
      intro j hj
      have hj_not : ¬∃ i : Fin n, copyWitnessEmb n r hr i = j := by
        rintro ⟨i, rfl⟩
        apply hj ⟨⟨r * n + i.val, by
            have := hr_mul r hr
            omega⟩, by
          apply Fin.ext
          simp only [e4, verifierWitnessEmb, copyWitnessEmb, blockEmb_apply_val]
          omega⟩
      rw [splitEquiv_symm_apply_of_not _ _ _ j hj_not]
      have h := hagree' j (fun i hi => hj ⟨i, hi⟩)
      rwa [splitEquiv_symm_apply_of_not _ _ _ j hj_not] at h
    rw [ite_eq_right hdis']

/-- A single placed gate acting disjointly from copy `r`'s witness register preserves the property
that every witness slice on copy `r` is a scalar multiple of a fixed `n`-qubit state `u`. -/
private theorem placedGate_disjoint_preserves_slice {n r : ℕ} (hr : r < 4)
    (u : Qubits n) (g : PlacedGate (10 * n + 18))
    (hg : ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k)
    {φ' : Qubits (10 * n + 18)} (hφ' : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) :
    ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (g.eval φ') ext = c • u := by
  intro ext
  choose coeff hcoeff using hφ'
  let emb := copyWitnessEmb n r hr
  refine ⟨∑ ext', (g.matrix : Matrix _ _ ℂ)
    ((splitEquiv emb).symm (fun _ => false, ext))
    ((splitEquiv emb).symm (fun _ => false, ext')) * coeff ext', ?_⟩
  ext x
  simp only [copyWitnessSlice, PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Fintype.sum_equiv (splitEquiv emb)
    (fun z => (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext)) z * φ'.ofLp z)
    (fun p => (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
        ((splitEquiv emb).symm p) * φ'.ofLp ((splitEquiv emb).symm p))
    (fun z => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext' _ => ?_
  rw [Finset.sum_eq_single x]
  · have hcomp (e : _) : (splitEquiv emb).symm (x, e) ∘ g.wires =
        (splitEquiv emb).symm (fun _ => false, e) ∘ g.wires := by
      funext i
      have hnot : ¬∃ k, emb k = g.wires i := fun ⟨k, hk⟩ => hg i k hk.symm
      rw [Function.comp_apply, Function.comp_apply,
        splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    have hmat :
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
          ((splitEquiv emb).symm (x, ext')) =
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (fun _ => false, ext))
          ((splitEquiv emb).symm (fun _ => false, ext')) := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply, hcomp ext, hcomp ext']
      refine if_congr ⟨fun hall j hj => ?_, fun hall j hj => ?_⟩ rfl rfl
      · by_cases hje : ∃ k, emb k = j
        · obtain ⟨k, rfl⟩ := hje
          rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire]
        · have h := hall j hj
          rw [splitEquiv_symm_apply_of_not _ _ _ j hje,
            splitEquiv_symm_apply_of_not _ _ _ j hje] at h ⊢
          exact h
      · by_cases hje : ∃ k, emb k = j
        · obtain ⟨k, rfl⟩ := hje
          rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire]
        · have h := hall j hj
          rw [splitEquiv_symm_apply_of_not _ _ _ j hje,
            splitEquiv_symm_apply_of_not _ _ _ j hje] at h ⊢
          exact h
    have hval := congrArg (fun v : Qubits n => v.ofLp x) (hcoeff ext')
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
    rw [hmat, hval, mul_assoc]
  · intro x' _ hx'
    rw [PlacedGate.matrix_apply]
    have hne : ¬∀ j, (¬∃ i, g.wires i = j) →
        (splitEquiv emb).symm (x, ext) j = (splitEquiv emb).symm (x', ext') j := by
      intro hall
      apply hx'
      funext k
      have hnot : ¬∃ i, g.wires i = emb k := fun ⟨i, hi⟩ => hg i k hi
      have h := hall (emb k) hnot
      rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire] at h
      exact h.symm
    rw [ite_eq_right hne, zero_mul]
  · intro hm
    exact absurd (mem_univ x) hm

/-- Copy `r'` (`r' ≠ r`) preserves the witness-slice proportionality on copy `r`. -/
theorem copyCircuit_preserves_slice {n r' r : ℕ} (hn : 0 < n) (hr : r < 4)
    (hne : r' ≠ r) (U : UnitaryOracle) (u : Qubits n) {ψ : Qubits (10 * n + 18)}
    (hψ : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr ψ ext = c • u) :
    ∀ ext, ∃ c : ℂ,
      copyWitnessSlice hr
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r')).eval ψ) ext =
      c • u := by
  have hdisj : ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r'),
      ∀ (i : Fin g.arity) (k : Fin n), g.wires i ≠ copyWitnessEmb n r hr k := by
    intro g hg i k heq
    have h1 := copyInstructions_wires_in_block hn U g hg i
    rw [heq] at h1
    have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    rcases h1 with ⟨ha, hb⟩ | hanc
    · simp only [copyWitnessEmb, blockEmb_apply_val] at ha hb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r' + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
        have : r' * n + n ≤ r * n := by linarith
        omega
      · have : (r + 1) * n ≤ r' * n := Nat.mul_le_mul_right n (by omega)
        have : r * n + n ≤ r' * n := by linarith
        omega
    · have ha := hanc.le_wire
      simp only [copyWitnessEmb, blockEmb_apply_val, copyAncBase] at ha
      omega
  suffices hcirc : ∀ (C : Circuit (10 * n + 18)),
      (∀ g ∈ C, ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k) →
      ∀ (φ' : Qubits (10 * n + 18)),
        (∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) →
        ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (C.eval φ') ext = c • u from
    hcirc _ hdisj ψ hψ
  intro C
  induction C with
  | nil =>
    intro _ φ' hφ'
    simpa using hφ'
  | cons g gs ih =>
    intro hC φ' hφ'
    rw [Circuit.eval_cons]
    exact ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')) _
      (placedGate_disjoint_preserves_slice hr u g (hC g (List.mem_cons_self ..)) hφ')

/-! ### Exact 4-copy completeness (`= 1`) -/

/-- When every copy output qubit and the all-true flag are supported on `true` and the four
final-AND scratch ancillas are supported on `false`, `preimageFinalAndCodes` accepts with
probability `1`. -/
theorem preimageFinalAnd_measureProb_eq_one {n : ℕ}
    {φ₄ : Qubits (10 * n + 18)} (hnorm : ‖φ₄‖ = 1)
    (houts : ∀ (r : ℕ) (hr : r < 4), bitProj (copyOutFin n r hr) false φ₄ = 0)
    (h6n : bitProj ⟨6 * n, by omega⟩ false φ₄ = 0)
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
      (accepting (10 * n + 18)) = 1 := by
  let W := 10 * n + 18
  set final := (Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄
  have hnorm_final : ‖final‖ = 1 := by
    simp only [final, LinearIsometryEquiv.norm_map]
    exact hnorm
  have hcl_fin := isClassical_preimageFinalAndCodes n
  have hfrom_proj (q : Fin W) (hq : bitProj q false φ₄ = 0) (z : Fin W → Bool)
      (hzq : z q = false) : φ₄.ofLp z = 0 := by
    have hz := congrArg (fun v : Qubits W => v.ofLp z) hq
    simpa only [bitProj_apply, hzq, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz
  have hvanish : ∀ y ∈ (accepting W)ᶜ, final.ofLp y = 0 := by
    intro y hy
    rw [Finset.mem_compl, mem_accepting (by omega : 0 < W)] at hy
    have hy0 : y ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hy
    simp only [final]
    rw [Circuit.eval_ofCodes_apply hcl_fin]
    set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
    have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
      GateCode.classicalRun_classicalUnrun hcl_fin y
    by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero z hfbz
      rw [hrun, hy0] at h0
      have hread_out (r : ℕ) (hr : r < 4) :
          readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
        simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
      by_cases hb6 : readBit z (6 * n) = true
      · by_cases hb0 : readBit z (copyAncBase n 0 + 1) = true
        · by_cases hb1 : readBit z (copyAncBase n 1 + 1) = true
          · by_cases hb2 : readBit z (copyAncBase n 2 + 1) = true
            · by_cases hb3 : readBit z (copyAncBase n 3 + 1) = true
              · simp [hb6, hb0, hb1, hb2, hb3] at h0
              · exact hfrom_proj (copyOutFin n 3 (by omega)) (houts 3 (by omega)) z
                  ((hread_out 3 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb3))
            · exact hfrom_proj (copyOutFin n 2 (by omega)) (houts 2 (by omega)) z
                ((hread_out 2 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb2))
          · exact hfrom_proj (copyOutFin n 1 (by omega)) (houts 1 (by omega)) z
              ((hread_out 1 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb1))
        · exact hfrom_proj (copyOutFin n 0 (by omega)) (houts 0 (by omega)) z
            ((hread_out 0 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb0))
      · exact hfrom_proj ⟨6 * n, by omega⟩ h6n z
          ((readBit_of_lt z (by omega : 6 * n < W)).symm.trans (Bool.eq_false_iff.mpr hb6))
    · push Not at hfbz
      obtain ⟨j, hj, hzj⟩ := hfbz
      exact hfb j hj z ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
  have hcompl0 : measureProb final (accepting W)ᶜ = 0 := by
    unfold measureProb
    exact Finset.sum_eq_zero fun y hy => by rw [hvanish y hy, norm_zero, zero_pow two_ne_zero]
  have hsum1 : measureProb final (accepting W) + measureProb final (accepting W)ᶜ = 1 := by
    rw [measureProb_compl, hnorm_final, one_pow]
    ring
  linarith

/-! ### Four-copy soundness (`≤ 81 / 256`) and malformed-input rejection (`= 0`) -/

/-- When the four final-AND scratch ancillas are supported on `false`, the acceptance probability
after `preimageFinalAndCodes` is bounded above by the squared norm of the projection onto all four
copy output qubits being `true`. -/
theorem preimageFinalAnd_measureProb_le_proj {n : ℕ}
    (φ₄ : Qubits (10 * n + 18))
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
        (accepting (10 * n + 18)) ≤
      ‖bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true φ₄)))‖ ^ 2 := by
  let W := 10 * n + 18
  have hcl_fin := isClassical_preimageFinalAndCodes n
  unfold measureProb
  rw [EuclideanSpace.norm_sq_eq]
  have hre :
      ∑ y ∈ accepting W, ‖((Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄).ofLp y‖ ^ 2 =
      ∑ z : Fin W → Bool,
        if (GateCode.classicalRun (preimageFinalAndCodes n) z) ⟨0, by omega⟩ = true then
          ‖φ₄.ofLp z‖ ^ 2 else 0 := by
    rw [← Finset.univ_inter (accepting W), ← Finset.sum_ite_mem]
    refine Fintype.sum_equiv
      ⟨GateCode.classicalUnrun (preimageFinalAndCodes n),
       GateCode.classicalRun (preimageFinalAndCodes n),
       GateCode.classicalRun_classicalUnrun hcl_fin,
       GateCode.classicalUnrun_classicalRun hcl_fin⟩ _ _ fun y => ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [Circuit.eval_ofCodes_apply hcl_fin, GateCode.classicalRun_classicalUnrun hcl_fin]
    exact if_congr (mem_accepting (by omega : 0 < W)) rfl rfl
  rw [hre]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
  · rw [readBit_preimageFinalAndCodes_zero z hfbz]
    have hread_out (r : ℕ) (hr : r < 4) :
        readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
      simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
    rw [hread_out 0 (by omega), hread_out 1 (by omega), hread_out 2 (by omega),
      hread_out 3 (by omega)]
    simp only [bitProj_apply]
    by_cases h0 : z (copyOutFin n 0 (by omega)) = true
    · by_cases h1 : z (copyOutFin n 1 (by omega)) = true
      · by_cases h2 : z (copyOutFin n 2 (by omega)) = true
        · by_cases h3 : z (copyOutFin n 3 (by omega)) = true
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            split_ifs <;> linarith [sq_nonneg ‖φ₄.ofLp z‖]
          · simp only [Bool.eq_false_iff.mpr h3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact sq_nonneg _
        · simp only [Bool.eq_false_iff.mpr h2, Bool.and_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          exact sq_nonneg _
      · simp only [Bool.eq_false_iff.mpr h1, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact sq_nonneg _
    · simp only [Bool.eq_false_iff.mpr h0, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact sq_nonneg _
  · push Not at hfbz
    obtain ⟨j, hj, hzj⟩ := hfbz
    have hφ0 : φ₄.ofLp z = 0 := hfb j hj z
      ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
    rw [hφ0]
    simp only [bitProj_apply, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> simp

/-- Four-copy product soundness bound: on a NO permutation `σ`, projecting all four copy output
qubits onto `true` after `evalFourCopies` reduces squared norm by at least `(3 / 4) ^ 4 = 81 / 256`,
even on arbitrarily entangled witnesses. -/
theorem evalFourCopies_soundness_norm_sq {n : ℕ} (hn : 6 ≤ n)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ₀ : Qubits (10 * n + 18)}
    (hanc : ∀ r < 4, AncZero n r φ₀) :
    ‖bitProj (copyOutFin n 3 (by omega)) true
      (bitProj (copyOutFin n 2 (by omega)) true
        (bitProj (copyOutFin n 1 (by omega)) true
          (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀))))‖ ^ 2 ≤
      (81 / 256 : ℝ) * ‖φ₀‖ ^ 2 := by
  let W := 10 * n + 18
  let U0 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 0)).eval
  let U1 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 1)).eval
  let U2 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 2)).eval
  let U3 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 3)).eval
  -- Interleave each copy's output projection right after that copy via disjoint-wire commutation.
  have hcomm_all :
      bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀)))) =
      bitProj (copyOutFin n 3 (by omega)) true
        (U3 (bitProj (copyOutFin n 2 (by omega)) true
          (U2 (bitProj (copyOutFin n 1 (by omega)) true
            (U1 (bitProj (copyOutFin n 0 (by omega)) true (U0 φ₀))))))) := by
    simp only [evalFourCopies, U3, U2, U1, U0]
    have hn0 : 0 < n := by omega
    rw [← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 2 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn0 U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega)) true]
  have hanc_proj (r : ℕ) (q : Fin W) (b : Bool) {φ' : Qubits W} (h : AncZero n r φ') :
      AncZero n r (bitProj q b φ') := fun z j hj hzj => by
    simp only [bitProj_apply]
    split_ifs
    · exact h z j hj hzj
    · rfl
  -- Apply single-copy `3 / 4` contraction four times in sequence.
  set ψ₀ := bitProj (copyOutFin n 0 (by omega)) true (U0 φ₀)
  set ψ₁ := bitProj (copyOutFin n 1 (by omega)) true (U1 ψ₀)
  set ψ₂ := bitProj (copyOutFin n 2 (by omega)) true (U2 ψ₁)
  set ψ₃ := bitProj (copyOutFin n 3 (by omega)) true (U3 ψ₂)
  have hn0 : 0 < n := by omega
  have hanc0_1 := hanc_proj 1 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 1) hn0 (by omega) (by omega) U
      (hanc 1 (by omega)))
  have hanc0_2 := hanc_proj 2 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 2) hn0 (by omega) (by omega) U
      (hanc 2 (by omega)))
  have hanc0_3 := hanc_proj 3 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 3) hn0 (by omega) (by omega) U
      (hanc 3 (by omega)))
  have hanc1_2 := hanc_proj 2 (copyOutFin n 1 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 1) (s := 2) hn0 (by omega) (by omega) U hanc0_2)
  have hanc1_3 := hanc_proj 3 (copyOutFin n 1 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 1) (s := 3) hn0 (by omega) (by omega) U hanc0_3)
  have hanc2_3 := hanc_proj 3 (copyOutFin n 2 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 2) (s := 3) hn0 (by omega) (by omega) U hanc1_3)
  have hb0 : ‖ψ₀‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖φ₀‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno (hanc 0 (by omega))
  have hb1 : ‖ψ₁‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₀‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc0_1
  have hb2 : ‖ψ₂‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₁‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc1_2
  have hb3 : ‖ψ₃‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₂‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc2_3
  rw [hcomm_all]
  change ‖ψ₃‖ ^ 2 ≤ (81 / 256 : ℝ) * ‖φ₀‖ ^ 2
  linarith

/-- Exact rejection on the empty input for any verifier family with `preimageVerifierDesc`. -/
theorem preimageVerifier_acceptProb_nil {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle)
    (w : Qubits (V.description 0).witnessLength) :
    V.acceptProb U [] w = 0 := by
  let nilDesc : UnitaryOracleCircuitDescription :=
    { width := 1, witnessLength := 0, instructions := [] }
  have hdesc : V.description ([] : List Bool).length = nilDesc := by
    rw [List.length_nil, hV]
    rfl
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription) (_hD : D = nilDesc)
        (hwf : D.WellFormed 0) (w' : Qubits D.witnessLength),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb 0 hwf.input_le) (inputState D.width []) w'))
          (accepting D.width) = 0 := by
    intro D hD hwf w'
    subst hD
    unfold measureProb
    dsimp only [nilDesc]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < 1)).mp hy
    change ‖((UnitaryOracleCircuit.toCircuit 1 U []).eval _).ofLp y‖ ^ 2 = 0
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil,
      embedState_apply]
    have hdis : ¬AgreeOff (blockEmb 0 hwf.input_le) y (inputState 1 []) := by
      intro hagree
      have h := hagree ⟨0, by
        dsimp only [nilDesc]
        omega⟩ (fun i => Fin.elim0 i)
      rw [hy0] at h
      simp [inputState] at h
    rw [ite_eq_right hdis, norm_zero, zero_pow two_ne_zero]
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState
    UniformUnitaryOracleVerifierFamily.witnessQubits
  exact haux (V.description ([] : List Bool).length) hdesc (V.wellFormed 0) w

/-- Exact rejection on short inputs `0 < |x| < 6` for any verifier with `preimageVerifierDesc`. -/
theorem preimageVerifier_acceptProb_small {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle) (x : List Bool)
    (h0 : x.length ≠ 0) (hlt6 : x.length < 6)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x w = 0 := by
  let smallDesc : UnitaryOracleCircuitDescription :=
    { width := x.length + 1, witnessLength := 0,
      instructions := (GateCode.swapWireCodes 0 x.length).map fun g =>
        UnitaryOracleGateCode.gate ⟨false, g⟩ }
  have hdesc : V.description x.length = smallDesc := by
    rw [hV]
    unfold preimageVerifierDesc
    rw [ite_eq_right h0, ite_eq_left hlt6]
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription) (_hD : D = smallDesc)
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) = 0 := by
    intro D hD hwf w'
    subst hD
    unfold measureProb
    dsimp only [smallDesc]
    rw [UnitaryOracleCircuit.toCircuit_map_gateCode]
    have hcl : GateCode.IsClassical (x.length + 1) (GateCode.swapWireCodes 0 x.length) :=
      GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Circuit.eval_ofCodes_apply hcl, embedState_apply]
    have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < x.length + 1)).mp hy
    have hdis : ¬AgreeOff (blockEmb x.length hwf.input_le)
        (GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y)
        (inputState (x.length + 1) x) := by
      intro hagree
      set u := GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y
      have hrun : GateCode.classicalRun (GateCode.swapWireCodes 0 x.length) u = y :=
        GateCode.classicalRun_classicalUnrun hcl y
      have hsw := GateCode.readBit_classicalRun_swapWireCodes (width := x.length + 1)
        (by omega : 0 ≠ x.length) (by omega : 0 < x.length + 1)
        (by omega : x.length < x.length + 1) u
      rw [hrun, readBit_of_lt _ (by omega : 0 < x.length + 1), hy0,
        readBit_of_lt _ (by omega : x.length < x.length + 1)] at hsw
      have hxlt : x.length < smallDesc.width := by
        dsimp only [smallDesc]
        omega
      have hu_ell := hagree ⟨x.length, hxlt⟩ (fun i => Fin.elim0 i)
      have hinp_ell : inputState (x.length + 1) x ⟨x.length, by omega⟩ = false := by
        have h := readBit_inputState_of_le (x := x) (m := x.length + 1) le_rfl
        rwa [readBit_of_lt _ (by omega : x.length < x.length + 1)] at h
      rw [hu_ell, hinp_ell] at hsw
      cases hsw
    rw [ite_eq_right hdis, norm_zero, zero_pow two_ne_zero]
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState
    UniformUnitaryOracleVerifierFamily.witnessQubits
  exact haux (V.description x.length) hdesc (V.wellFormed x.length) w

/-- Exact rejection on inputs of length `≥ 6` containing a `false` bit. -/
theorem preimageVerifier_acceptProb_not_all_true_ge {V : UniformUnitaryOracleVerifierFamily}
    (hV : V.description = preimageVerifierDesc) (U : UnitaryOracle)
    (x : List Bool) (hge6 : 6 ≤ x.length) (hfalse : x.all id = false)
    (w : Qubits (V.description x.length).witnessLength) :
    V.acceptProb U x w = 0 := by
  let n := x.length
  let W := 10 * n + 18
  have hwlen : (V.description n).witnessLength = 4 * n := preimageVerifier_witnessLength_eq hV hge6
  let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
  rw [preimageVerifier_acceptProb_eq_of_len hV hge6 U x rfl w ψ hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set φ₀ : Qubits W := embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ
  set φ₄ := evalFourCopies n U φ₀
  have h6n_4 : ∀ z, z ⟨6 * n, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false (by omega) U ⟨6 * n, by omega⟩
      (fun r hr => not_inCopyBlock_6n hr) (preimagePrefix_bit_6n rfl ψ hfalse)
  have hfb_4 (j : ℕ) (hj : j < 4) :
      ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false (by omega) U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr)
      (preimagePrefix_bit_false rfl ψ ⟨10 * n + 13 + j, by omega⟩ (by
        dsimp only
        omega))
  have hcl_fin := isClassical_preimageFinalAndCodes n
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Circuit.eval_ofCodes_apply hcl_fin]
  set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
  have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
    GateCode.classicalRun_classicalUnrun hcl_fin y
  have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < W)).mp hy
  have hφz : φ₄.ofLp z = 0 := by
    by_cases hfb : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero z hfb
      rw [hrun, hy0] at h0
      by_cases hb6 : readBit z (6 * n) = true
      · exact h6n_4 z (by rwa [← readBit_of_lt z (by omega : 6 * n < W)])
      · rw [Bool.eq_false_iff.mpr hb6, Bool.false_and] at h0
        cases h0
    · push Not at hfb
      obtain ⟨j, hj, hzj⟩ := hfb
      exact hfb_4 j hj z (by
        rw [← readBit_of_lt z (by omega : 10 * n + 13 + j < W)]
        exact Bool.eq_true_of_not_eq_false hzj)
  rw [hφz, norm_zero, zero_pow two_ne_zero]

end Cslib.Quantum
