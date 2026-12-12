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
import CslibFrontier.Tactic.SumRing

/-!
# Exact Single-Copy Semantics of the Subset-Preimage Verifier

Establishes the exact action of a single copy `copyInstructions n r` (`r < 4`) of the
forward-only subset-preimage verifier [Fefferman and Kimmel][FeffermanKimmel2018] on an arbitrary
(possibly entangled) `(10 * n + 18)`-qubit state `φ` satisfying `AncZero n r φ`:

* `coin = false` branch (`copyCircuit_branch_false`): squared norm with `out_r = true` equals
  `(1 / 2) ∑ ext, ∑ x ∈ halfZero n, ‖(slice ext)_x‖²`.
* `coin = true` branch (`copyCircuit_branch_true`): squared norm with `out_r = true` equals
  `(1 / 2) ∑ ext, |⟨preimageState σ, slice ext⟩|²`.

Combining the two orthogonal coin branches gives the exact single-copy acceptance norm identity
(`copyCircuit_accept_norm_sq`), yielding single-copy soundness `≤ (3 / 4) ‖φ‖²` on any NO
permutation (`copyCircuit_soundness_norm_sq`) and exact single-copy completeness `bitProj out_r
false = 0` on any YES permutation (`copyCircuit_completeness_bitProj`).

## Main results

* `Cslib.Quantum.copyCircuit_soundness_norm_sq`: single-copy soundness contraction by `3 / 4` on
  any NO permutation.
* `Cslib.Quantum.copyCircuit_completeness_bitProj`: single-copy exact completeness on any YES
  permutation when every witness slice is proportional to `preimageState σ`.

## Implementation notes

We express intermediate subcircuits via `copyStep12Eval`, `copyStep34Circuit`, and `copyTailEmb`,
and bundle the post-query ancilla support invariant into `CopyTrueBranchSupport`, eliminating all
inline `let`-bindings from theorem statements.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### Step 3–4 wire avoidance and step 5 coin/output invariance -/

/-- Embedding of the trailing `n - n / 2` witness qubits of copy `r` for the Hadamard layer. -/
private def copyTailEmb (n r : ℕ) (hn : 6 ≤ n) (hr : r < 4) :
    Fin (n - n / 2) ↪ Fin (10 * n + 18) :=
  blockEmb (n + r * n + n / 2) (by
    have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega)

/-- Steps 3–4 (oracle query `P_σ` + Hadamard tail) of copy `r` avoid every ancilla wire
`j ≥ copyAncBase n r`. -/
private theorem copyStep34_avoid {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : copyAncBase n r ≤ j.val) :
    ∀ g ∈ copyStep34Circuit n r U, ∀ i, g.wires i ≠ j := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  intro g hg i hi
  have hval := congrArg Fin.val hi
  rw [copyStep34Circuit, List.mem_append] at hg
  rcases hg with h3 | h4
  · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?] at h3
    split_ifs at h3 with hwf
    · obtain rfl := List.mem_singleton.mp h3
      have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
      have hi : i.val < (copyWitnessWires n r).length := i.isLt
      have hwi : (((UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).toPlacedGate U
          hwf).wires i).val = (copyWitnessWires n r)[i.val]'hi := rfl
      rw [hwi] at hval
      simp only [copyWitnessWires, List.getElem_map, List.getElem_range] at hval
      simp only [copyAncBase] at hj
      omega
    · cases h3
  · rw [Circuit.ofCodes, List.mem_filterMap] at h4
    obtain ⟨gc, hgc, hpg⟩ := h4
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hgc
    rw [List.mem_range] at hk
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with ht
    · cases hpg
      fin_cases i
      change n + r * n + n / 2 + k = j.val at hval
      simp only [copyAncBase] at hj
      omega

/-- Step 5 (`copyZeroTestToOutCodes n r`) never writes to `coin`. -/
private theorem copyStep5_ne_coin (n r : ℕ) :
    ∀ g ∈ copyZeroTestToOutCodes n r, g.target ≠ copyAncBase n r := by
  intro g hg
  unfold copyZeroTestToOutCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · unfold GateCode.zeroTestCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hj
      have : r * n ≤ r * (n + 3) := Nat.mul_le_mul_left r (by omega)
      simp only [copyAncBase]
      omega
    · rcases g with ⟨hb, t, cs⟩
      have ht := GateCode.target_mem_andCodes hb t cs hg
      simp only [copyAncBase] at ht ⊢
      omega
  · obtain rfl := List.mem_singleton.mp hg
    simp only [copyAncBase]
    omega

private theorem copyStep5_unrun_coin {n r : ℕ} (hr : r < 4)
    (y : Fin (10 * n + 18) → Bool) :
    GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y (copyCoinFin n r hr) =
      y (copyCoinFin n r hr) := by
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  have hcoin_lt : copyAncBase n r < 10 * n + 18 := (copyCoinFin n r hr).isLt
  have hrun := GateCode.readBit_classicalRun_of_forall_ne (copyStep5_ne_coin n r)
    (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y)
  rw [GateCode.classicalRun_classicalUnrun hcl5,
    readBit_of_lt _ hcoin_lt, readBit_of_lt _ hcoin_lt] at hrun
  exact hrun.symm

/-- Split `copyInstructions n r` into steps 1–2 (coin flip + half-zero test), steps 3–4 (oracle
query + Hadamard tail), and step 5 (zero test to output). -/
private theorem copyInstructions_toCircuit_split {n r : ℕ} (hr : r < 4) (U : UnitaryOracle) :
    UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r) =
      (Circuit.ofCodes (10 * n + 18) [⟨true, (copyCoinFin n r hr).val, []⟩] ++
          Circuit.ofCodes (10 * n + 18)
            (copyHalfZeroTestCodes (n + r * n) (copyCoinFin n r hr).val (copyOutFin n r hr).val)) ++
        (copyStep34Circuit n r U ++
          Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)) := by
  unfold copyInstructions copyStep34Circuit
  simp only [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_map_gateCode,
    Circuit.ofCodes_append, List.append_assoc]
  rfl

/-- The zero-test subcircuit of step 5 never writes to `out`. -/
private theorem copyStep5_zeroTest_ne_out {n r : ℕ} (hr : r < 4) :
    ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
      g.target ≠ copyAncBase n r + 1 := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  intro g hg
  unfold GateCode.zeroTestCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    simp only [copyAncBase]
    omega
  · rcases g with ⟨hb, t, cs⟩
    have ht := GateCode.target_mem_andCodes hb t cs hg
    simp only [copyAncBase] at ht ⊢
    omega

/-- When `z coin = false`, step 5 leaves the `out` qubit unchanged. -/
private theorem copyStep5_classicalRun_out_of_coin_false {n r : ℕ} (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool) (hzc : z (copyCoinFin n r hr) = false) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) =
      z (copyOutFin n r hr) := by
  have hcoin_lt : copyAncBase n r < 10 * n + 18 := (copyCoinFin n r hr).isLt
  have hout_lt : copyAncBase n r + 1 < 10 * n + 18 := (copyOutFin n r hr).isLt
  rw [copyZeroTestToOutCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil]
  set u := GateCode.classicalRun
    (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z
  have hu_coin : readBit u (copyAncBase n r) = false := by
    have hne : ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
        g.target ≠ copyAncBase n r := fun g hg =>
      copyStep5_ne_coin n r g (List.mem_append_left _ hg)
    rw [GateCode.readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hcoin_lt]
    exact hzc
  have hu_out : readBit u (copyAncBase n r + 1) = readBit z (copyAncBase n r + 1) :=
    GateCode.readBit_classicalRun_of_forall_ne (copyStep5_zeroTest_ne_out hr) z
  have hstep := readBit_classicalStep_toffoli hout_lt u (copyAncBase n r + 1)
    (c1 := copyAncBase n r) (c2 := copyAncBase n r + 2)
  rw [readBit_of_lt _ hout_lt, ite_eq_left rfl, hu_coin, Bool.false_and, Bool.xor_false,
    hu_out] at hstep
  exact hstep.trans (readBit_of_lt z hout_lt)

/-- Step 5 commutes with projecting onto `coin = false` and `out = true`. -/
private theorem copyStep5_comm_bitProj_coin_false_out_true {n r : ℕ} (hr : r < 4)
    (v : Qubits (10 * n + 18)) :
    bitProj (copyCoinFin n r hr) false
      (bitProj (copyOutFin n r hr) true
        ((Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval v)) =
      (Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval
        (bitProj (copyCoinFin n r hr) false (bitProj (copyOutFin n r hr) true v)) := by
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  ext y
  rw [bitProj_apply, bitProj_apply, Circuit.eval_ofCodes_apply hcl5,
    Circuit.eval_ofCodes_apply hcl5, bitProj_apply, bitProj_apply]
  set u := GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y
  have huc : u (copyCoinFin n r hr) = y (copyCoinFin n r hr) := copyStep5_unrun_coin hr y
  by_cases hyc : y (copyCoinFin n r hr) = false
  · have huc' : u (copyCoinFin n r hr) = false := huc.trans hyc
    have huo : u (copyOutFin n r hr) = y (copyOutFin n r hr) := by
      have hrun := copyStep5_classicalRun_out_of_coin_false hr u huc'
      rw [GateCode.classicalRun_classicalUnrun hcl5] at hrun
      exact hrun.symm
    rw [ite_eq_left hyc, ite_eq_left huc', huo]
  · have huc' : ¬u (copyCoinFin n r hr) = false := huc ▸ hyc
    rw [ite_eq_right hyc, ite_eq_right huc']

/-! ### `coin = false` branch: half-zero test -/

section BranchFalse

variable {n r : ℕ}

/-- Squared amplitude after steps 1–2 on the `coin = false`, `out = true` branch. -/
private theorem copyStep12_norm_sq_false (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (y : Fin (10 * n + 18) → Bool)
    (hyc : y (copyCoinFin n r hr) = false) (hyo : y (copyOutFin n r hr) = true) :
    ‖(copyStep12Eval n r hr φ).ofLp y‖ ^ 2 =
      if y (copyWitnessBaseFin n r hr) = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y (copyOutFin n r hr) false)‖ ^ 2
      else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hco_ne : coin.val ≠ out.val := by
    simp only [coin, out, copyCoinFin, copyOutFin]
    omega
  have hwo_ne : wBaseFin.val ≠ out.val := by
    simp only [wBaseFin, copyWitnessBaseFin, out, copyOutFin, copyAncBase]
    omega
  have hwc_ne : wBaseFin.val ≠ coin.val := by
    simp only [wBaseFin, copyWitnessBaseFin, coin, copyCoinFin, copyAncBase]
    omega
  have hcl2 : GateCode.IsClassical (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) :=
    isClassical_copyHalfZeroTestCodes wBaseFin.isLt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm
  -- Unrun the half-zero classical test and evaluate the preceding coin Hadamard.
  change ‖((Circuit.ofCodes (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val)).eval
        ((Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]).eval φ)).ofLp y‖ ^ 2 = _
  rw [Circuit.eval_ofCodes_apply hcl2]
  set u := GateCode.classicalUnrun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) y
  have hrun_u : GateCode.classicalRun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) u = y :=
    GateCode.classicalRun_classicalUnrun hcl2 y
  obtain ⟨huo, hune⟩ := readBit_classicalRun_copyHalfZeroTestCodes
    wBaseFin.isLt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm u
  rw [hrun_u, readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt,
    readBit_of_lt _ wBaseFin.isLt] at huo
  have hune_fin (q : Fin (10 * n + 18)) (hq : q ≠ out) : y q = u q := by
    have h := hune q.val (fun heq => hq (Fin.ext heq))
    rwa [hrun_u, readBit_of_lt _ q.isLt, readBit_of_lt _ q.isLt] at h
  have huc : u coin = false :=
    (hune_fin coin (fun h => hco_ne (congrArg Fin.val h))).symm.trans hyc
  have huw : u wBaseFin = y wBaseFin :=
    (hune_fin wBaseFin (fun h => hwo_ne (congrArg Fin.val h))).symm
  rw [eval_singleHadamard_apply_false coin φ u huc]
  have hφ_upd : φ.ofLp (Function.update u coin true) = 0 :=
    hφ _ coin (copyCoinFin_inCopyAnc n r hr) (Function.update_self ..)
  rw [hφ_upd, add_zero]
  cases hyw : y wBaseFin
  · simp only [↓reduceIte]
    have huo_f : u out = false := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    have hu_eq : u = Function.update y out false := by
      funext j
      by_cases hjo : j = out
      · subst hjo
        rw [huo_f, Function.update_self]
      · rw [Function.update_of_ne hjo, ← hune_fin j hjo]
    rw [hu_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have huo_t : u out = true := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    have hφ0 : φ.ofLp u = 0 := hφ u out (copyOutFin_inCopyAnc n r hr) huo_t
    rw [hφ0, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- Reindexing the `coin = false, out = true, wBase = false` sum by flipping `out` recovers
`(1 / 2) * ∑ z, if z wBase = false then ‖φ_z‖² else 0` whenever `AncZero n r φ`. -/
private theorem sum_coin_false_out_true_eq_half_sum (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ∑ y : Fin (10 * n + 18) → Bool,
      (if y (copyCoinFin n r hr) = false ∧ y (copyOutFin n r hr) = true ∧
          y (copyWitnessBaseFin n r hr) = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y (copyOutFin n r hr) false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * ∑ z : Fin (10 * n + 18) → Bool,
      if z (copyWitnessBaseFin n r hr) = false then ‖φ.ofLp z‖ ^ 2 else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  rw [Finset.mul_sum]
  have hflip_inv : Function.Involutive
      (fun y : Fin (10 * n + 18) → Bool => Function.update y out (!y out)) := fun y => by
    funext j
    by_cases h : j = out <;> simp [h]
  refine Fintype.sum_equiv (hflip_inv.toPerm _) _ _ fun y => ?_
  change (if y coin = false ∧ y out = true ∧ y wBaseFin = false then
      (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * (if Function.update y out (!y out) wBaseFin = false then
      ‖φ.ofLp (Function.update y out (!y out))‖ ^ 2 else 0)
  have hne_c : coin ≠ out := fun h => by
    have hv := congrArg Fin.val h
    simp only [coin, out, copyCoinFin, copyOutFin] at hv
    omega
  have hne_w : wBaseFin ≠ out := fun h => by
    have hv := congrArg Fin.val h
    simp only [out, copyOutFin, wBaseFin, copyWitnessBaseFin, copyAncBase] at hv
    omega
  by_cases hyo : y out = true
  · have hupd : Function.update y out (!y out) = Function.update y out false := by
      rw [hyo]
      rfl
    rw [hupd, Function.update_of_ne hne_w]
    by_cases hyw : y wBaseFin = false
    · by_cases hyc : y coin = false
      · rw [ite_eq_left ⟨hyc, hyo, hyw⟩, ite_eq_left hyw]
      · have hφ0 : φ.ofLp (Function.update y out false) = 0 :=
          hφ _ coin (copyCoinFin_inCopyAnc n r hr) (by
            rw [Function.update_of_ne hne_c]
            exact Bool.eq_true_of_not_eq_false hyc)
        rw [ite_eq_right (fun ⟨hc, _, _⟩ => hyc hc), ite_eq_left hyw, hφ0, norm_zero,
          zero_pow two_ne_zero, mul_zero]
    · rw [ite_eq_right (fun ⟨_, _, hw⟩ => hyw hw), ite_eq_right hyw, mul_zero]
  · have hyo_f : y out = false := Bool.eq_false_iff.mpr hyo
    have hupd_t : Function.update y out (!y out) out = true := by
      rw [Function.update_self, hyo_f]
      rfl
    have hφ0 : φ.ofLp (Function.update y out (!y out)) = 0 :=
      hφ _ out (copyOutFin_inCopyAnc n r hr) hupd_t
    rw [ite_eq_right (fun ⟨_, ho, _⟩ => hyo ho)]
    by_cases hyw' : Function.update y out (!y out) wBaseFin = false
    · rw [ite_eq_left hyw', hφ0, norm_zero, zero_pow two_ne_zero, mul_zero]
    · rw [ite_eq_right hyw', mul_zero]

/-- `coin = false` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ∑ x ∈ halfZero n, ‖(slice ext)_x‖²`. -/
private theorem copyCircuit_branch_false (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyCoinFin n r hr) false (bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  let cStep34 := copyStep34Circuit n r U
  let cStep5 := Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)
  set ψ₂ := copyStep12Eval n r hr φ
  -- Steps 3–5 preserve the `coin = false, out = true` norm by unitarity and wire commutation.
  have hstep_norm :
      ‖bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      ‖bitProj coin false (bitProj out true ψ₂)‖ ^ 2 := by
    have hrew : bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)) =
        (cStep34 ++ cStep5).eval (bitProj coin false (bitProj out true ψ₂)) := by
      have hψ2_eq :
          (Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩] ++
            Circuit.ofCodes (10 * n + 18)
              (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval φ = ψ₂ := by
        simp only [ψ₂, copyStep12Eval, Circuit.eval_append, coin, out]
      rw [copyInstructions_toCircuit_split hr U, Circuit.eval_append, hψ2_eq, Circuit.eval_append,
        copyStep5_comm_bitProj_coin_false_out_true hr,
        ← circuit_eval_bitProj cStep34 out true
          (copyStep34_avoid hn hr U out (by
            simp only [out, copyOutFin]
            omega)),
        ← circuit_eval_bitProj cStep34 coin false
          (copyStep34_avoid hn hr U coin (by
            simp only [coin, copyCoinFin]
            omega)),
        ← Circuit.eval_append]
    rw [hrew, LinearIsometryEquiv.norm_map]
  -- Evaluate the post-step-2 norm and reindex over witness slices.
  rw [hstep_norm, EuclideanSpace.norm_sq_eq]
  have hrew_sum :
      ∑ y : Fin (10 * n + 18) → Bool, ‖(bitProj coin false (bitProj out true ψ₂)).ofLp y‖ ^ 2 =
        ∑ y : Fin (10 * n + 18) → Bool,
          if y coin = false ∧ y out = true ∧ y wBaseFin = false then
            (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [bitProj_apply]
    by_cases hyc : y coin = false
    · by_cases hyo : y out = true
      · rw [ite_eq_left hyc, ite_eq_left hyo, copyStep12_norm_sq_false hr hφ y hyc hyo]
        by_cases hyw : y wBaseFin = false
        · rw [ite_eq_left hyw, ite_eq_left ⟨hyc, hyo, hyw⟩]
        · rw [ite_eq_right hyw, ite_eq_right (fun ⟨_, _, hw⟩ => hyw hw)]
      · rw [ite_eq_left hyc, ite_eq_right hyo, ite_eq_right (fun ⟨_, ho, _⟩ => hyo ho),
          norm_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right hyc, ite_eq_right (fun ⟨hc, _, _⟩ => hyc hc), norm_zero,
        zero_pow two_ne_zero]
  rw [hrew_sum, sum_coin_false_out_true_eq_half_sum hr hφ]
  congr 1
  rw [← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm
    (fun p : (Fin n → Bool) × _ =>
      if (splitEquiv (copyWitnessEmb n r hr)).symm p wBaseFin = false then
        ‖φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2 else 0)
    (fun z : Fin (10 * n + 18) → Bool => if z wBaseFin = false then ‖φ.ofLp z‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext _ => ?_
  have h0w : copyWitnessEmb n r hr ⟨0, by omega⟩ = wBaseFin :=
    Fin.ext (by simp [copyWitnessEmb, blockEmb_apply_val, wBaseFin, copyWitnessBaseFin])
  have hrew (x : Fin n → Bool) :
      ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext) wBaseFin = false) ↔
        x ∈ halfZero n := by
    rw [← h0w, splitEquiv_symm_apply_wire, halfZero, mem_filter]
    simp only [mem_univ, true_and]
    exact ⟨fun h _ => h, fun h => h (by omega)⟩
  simp_rw [copyWitnessSlice, hrew]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end BranchFalse

/-! ### `coin = true` branch: oracle query, Hadamard tail, and zero test -/

section BranchTrue

variable {n r : ℕ}

/-- `coin = true` evaluation after steps 1–2 (`H` on `coin` and `copyHalfZeroTestCodes`). -/
private theorem copyStep12_apply_true (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hzc : z (copyCoinFin n r hr) = true) :
    (copyStep12Eval n r hr φ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * φ.ofLp (Function.update z (copyCoinFin n r hr) false) := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hco_ne : coin.val ≠ out.val := by
    simp only [coin, out, copyCoinFin, copyOutFin]
    omega
  have hwo_ne : wBaseFin.val ≠ out.val := by
    simp only [wBaseFin, copyWitnessBaseFin, out, copyOutFin, copyAncBase]
    omega
  have hwc_ne : wBaseFin.val ≠ coin.val := by
    simp only [wBaseFin, copyWitnessBaseFin, coin, copyCoinFin, copyAncBase]
    omega
  have hcl2 : GateCode.IsClassical (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) :=
    isClassical_copyHalfZeroTestCodes wBaseFin.isLt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm
  -- When `z coin = true`, `copyHalfZeroTestCodes` acts as the identity on `z`.
  have hfix :
      GateCode.classicalRun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) z = z := by
    obtain ⟨ho, hne⟩ := readBit_classicalRun_copyHalfZeroTestCodes
      wBaseFin.isLt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm z
    funext j
    by_cases hjo : j = out
    · subst hjo
      rw [readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt, hzc] at ho
      simpa only [Bool.not_true, Bool.false_and, Bool.xor_false] using ho
    · have h := hne j.val (fun heq => hjo (Fin.ext heq))
      rwa [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt] at h
  have hunfix :
      GateCode.classicalUnrun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) z = z := by
    conv_lhs => rw [← hfix]
    exact GateCode.classicalUnrun_classicalRun hcl2 z
  change ((Circuit.ofCodes (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val)).eval
        ((Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]).eval φ)).ofLp z = _
  rw [Circuit.eval_ofCodes_apply hcl2, hunfix]
  -- Evaluate the self-adjoint single-qubit Hadamard at `z` via inner product against `H |z⟩`.
  set cStep1 := Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]
  set z0 := Function.update z coin false
  have hz0_c : z0 coin = false := Function.update_self ..
  have hz_eq : z = Function.update z0 coin true := by
    funext j
    by_cases hj : j = coin
    · subst hj
      rw [Function.update_self, hzc]
    · simp only [z0, Function.update_of_ne hj]
  have hwf1 : GateCode.WellFormed (10 * n + 18) ⟨true, coin.val, []⟩ := ⟨coin.isLt, rfl⟩
  have hket_z : (cStep1.eval (ket z)).ofLp z0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 := eval_singleHadamard_apply_false coin (ket z) z0 hz0_c
    have hne : z0 ≠ z := fun h => by
      have hc := congrFun h coin
      rw [hz0_c, hzc] at hc
      cases hc
    rw [ket_apply, ite_eq_right hne, ← hz_eq, ket_apply, ite_eq_left rfl, zero_add, mul_one] at h1
    exact h1
  have hinner_eq : (cStep1.eval φ).ofLp z = inner ℂ (cStep1.eval (ket z)) φ := by
    have hrev := Circuit.eval_ofCodes_reverse (m := 10 * n + 18) (gs := [⟨true, coin.val, []⟩])
      (fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact hwf1) φ
    rw [List.reverse_singleton] at hrev
    calc (cStep1.eval φ).ofLp z = inner ℂ (ket z) (cStep1.eval φ) := by
          simp [ket, EuclideanSpace.inner_single_left]
      _ = inner ℂ (cStep1.eval (ket z)) (cStep1.eval (cStep1.eval φ)) :=
          (LinearIsometryEquiv.inner_map_map _ _ _).symm
      _ = inner ℂ (cStep1.eval (ket z)) φ := by rw [hrev]
  rw [hinner_eq, PiLp.inner_apply, Finset.sum_eq_single z0]
  · simp only [RCLike.inner_apply', hket_z, Complex.conj_ofReal]
  · intro x _ hx
    by_cases hxc : x coin = false
    · have hvan : (cStep1.eval (ket z)).ofLp x = 0 := by
        rw [eval_singleHadamard_apply_false coin (ket z) x hxc, ket_apply, ket_apply]
        have h1 : x ≠ z := fun h => by
          rw [h, hzc] at hxc
          cases hxc
        have h2 : Function.update x coin true ≠ z := fun h => by
          apply hx
          funext j
          by_cases hj : j = coin
          · subst hj
            rw [hxc, hz0_c]
          · have hxj := congrFun h j
            simp only [z0, Function.update_of_ne hj] at hxj ⊢
            exact hxj
        simp [h1, h2]
      simp [hvan]
    · have hφ0 : φ.ofLp x = 0 :=
        hφ x coin (copyCoinFin_inCopyAnc n r hr) (Bool.eq_true_of_not_eq_false hxc)
      simp [hφ0]
  · intro hm
    exact absurd (mem_univ z0) hm

/-- On any basis state with `coin = true` and zero post-coin ancillas, step 5 sets `out` to
`true` iff every witness bit of copy `r` is `false`. -/
private theorem copyStep5_classicalRun_out_iff_witness_zero (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool) (hzc : z (copyCoinFin n r hr) = true)
    (hanc : ∀ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val →
      j.val < copyAncBase n r + n + 3 → z j = false) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) = true ↔
      ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false := by
  let W := 10 * n + 18
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  have hzero_anc (q : ℕ) (hq1 : copyAncBase n r + 2 ≤ q) (hq2 : q ≤ copyAncBase n r + 2 + n) :
      readBit z q = false := by
    have hqlt : q < W := by
      simp only [copyAncBase, W] at hq2 ⊢
      omega
    rw [readBit_of_lt _ hqlt]
    exact hanc ⟨q, hqlt⟩ (by
      dsimp only
      omega) (by
      dsimp only
      omega)
  have hzt := GateCode.readBit_classicalRun_zeroTestCodes
    (m := W) (cs := copyWitnessWires n r) (w := copyAncBase n r + 2)
    (List.nodup_range.map fun _ _ h => by omega)
    (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hc : c ∈ (List.range n).map (fun i => n + r * n + i))
      rw [List.mem_range] at hj
      simp only [copyAncBase]
      omega)
    (by
      simp only [copyWitnessWires, List.length_map, List.length_range]
      unfold copyAncBase
      omega)
    z (by simpa only [copyWitnessWires, List.length_map, List.length_range] using hzero_anc)
  -- Evaluate the final Toffoli XORing `coin && zflag` into `out`.
  have hout_val : GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) =
      (copyWitnessWires n r).all (fun c => !readBit z c) := by
    rw [copyZeroTestToOutCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil]
    set u := GateCode.classicalRun
      (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z
    have hcoin_lt : copyAncBase n r < W := (copyCoinFin n r hr).isLt
    have hout_lt : copyAncBase n r + 1 < W := (copyOutFin n r hr).isLt
    have hu_coin : readBit u (copyAncBase n r) = true := by
      have hne : ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
          g.target ≠ copyAncBase n r := fun g hg =>
        copyStep5_ne_coin n r g (List.mem_append_left _ hg)
      rw [GateCode.readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hcoin_lt]
      exact hzc
    have hu_out : readBit u (copyAncBase n r + 1) = false := by
      rw [GateCode.readBit_classicalRun_of_forall_ne (copyStep5_zeroTest_ne_out hr),
        readBit_of_lt _ hout_lt]
      exact hanc (copyOutFin n r hr)
        (by
          simp only [copyOutFin]
          omega)
        (by
          simp only [copyOutFin]
          omega)
    have hstep := readBit_classicalStep_toffoli hout_lt u (copyAncBase n r + 1)
      (c1 := copyAncBase n r) (c2 := copyAncBase n r + 2)
    rw [readBit_of_lt _ hout_lt, ite_eq_left rfl, hu_coin, hu_out, Bool.true_and,
      Bool.false_xor] at hstep
    exact hstep.trans hzt
  rw [hout_val, List.all_eq_true]
  constructor
  · intro hall i
    have h := hall _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    rw [readBit_of_lt _ (by omega : n + r * n + i.val < W), Bool.not_eq_true'] at h
    have hfin : (⟨n + r * n + i.val, by omega⟩ : Fin W) = copyWitnessEmb n r hr i := by
      apply Fin.ext
      simp only [copyWitnessEmb, blockEmb_apply_val]
      omega
    rwa [← hfin]
  · intro hall c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    rw [readBit_of_lt _ (by omega : n + r * n + j < W), Bool.not_eq_true']
    have hfin : (⟨n + r * n + j, by omega⟩ : Fin W) = copyWitnessEmb n r hr ⟨j, hj⟩ := by
      apply Fin.ext
      simp only [copyWitnessEmb, blockEmb_apply_val]
      omega
    rw [hfin]
    exact hall ⟨j, hj⟩

/-- Step 5 (`copyZeroTestToOutCodes`) projects any state satisfying `CopyTrueBranchSupport`
onto the all-zero witness subspace with `out = true`. -/
private theorem copyStep5_norm_sq_out_true (hr : r < 4)
    {ψ₄ : Qubits (10 * n + 18)} (hsupp : CopyTrueBranchSupport n r hr ψ₄) :
    ‖bitProj (copyOutFin n r hr) true
      ((Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval ψ₄)‖ ^ 2 =
      ∑ z : Fin (10 * n + 18) → Bool,
        if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  rw [EuclideanSpace.norm_sq_eq]
  have hrew_c5 (y : Fin (10 * n + 18) → Bool) :
      (bitProj (copyOutFin n r hr) true
        ((Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval ψ₄)).ofLp y =
        if y (copyOutFin n r hr) = true then
          ψ₄.ofLp (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y)
        else 0 := by
    rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5]
  simp_rw [hrew_c5]
  refine (Fintype.sum_equiv
    ⟨GateCode.classicalRun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun_classicalRun hcl5,
     GateCode.classicalRun_classicalUnrun hcl5⟩
    (fun z => if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
    (fun y => ‖if y out = true then
      ψ₄.ofLp (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y) else 0‖ ^ 2)
    (fun z => ?_)).symm
  simp only [Equiv.coe_fn_mk, GateCode.classicalUnrun_classicalRun hcl5]
  by_cases hcond_z : z coin = true ∧
      ∀ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val →
        j.val < copyAncBase n r + n + 3 → z j = false
  · have hiff := copyStep5_classicalRun_out_iff_witness_zero hr z hcond_z.1 hcond_z.2
    by_cases hcond : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond, norm_zero,
        zero_pow two_ne_zero]
  · have hψ0 : ψ₄.ofLp z = 0 := by
      by_cases hzc : z coin = true
      · push Not at hcond_z
        obtain ⟨j, hj1, hj2, hzj⟩ := hcond_z hzc
        exact hsupp.postCoin_anc_eq_zero z j hj1 hj2 (Bool.eq_true_of_not_eq_false hzj)
      · exact hsupp.coin_false_eq_zero z (Bool.eq_false_iff.mpr hzc)
    rw [hψ0]
    split_ifs <;> simp

/-- Action of copy `r`'s arity-`n` forward permutation oracle query on an arbitrary state `v`. -/
private theorem copyStep3_eval_apply (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (v : Qubits (10 * n + 18)) (y : Fin (10 * n + 18) → Bool) :
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval v).ofLp y =
      v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (y ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hwf3 : (UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).WellFormed
      (10 * n + 18) := by
    refine ⟨List.nodup_range.map (fun _ _ h => by omega), fun w hw => ?_, fun _ h => by cases h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hj
    omega
  have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
  have hstep3 :
      (UnitaryOracleCircuit.toCircuit (10 * n + 18) U
          [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval v =
        unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hwf3)
          (U (copyWitnessWires n r).length)) v := by
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hwf3, Circuit.eval_cons, Circuit.eval_nil]
    rfl
  rw [hstep3]
  have haux : ∀ (m : ℕ) (hm : m = n) (B : Fin m ↪ Fin (10 * n + 18))
      (_hB : B = (Fin.castOrderIso hm).toEmbedding.trans (copyWitnessEmb n r hr)),
      (unitaryEquiv (place B (U m)) v).ofLp y =
        v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
          (σ.symm (y ∘ copyWitnessEmb n r hr), (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
    intro m hm B hB
    subst m
    subst hB
    have hBeq : (Fin.castOrderIso rfl).toEmbedding.trans (copyWitnessEmb n r hr) =
        copyWitnessEmb n r hr := by
      ext i
      rfl
    rw [hBeq, hUn, eval_place_ofPerm_apply]
  exact haux (copyWitnessWires n r).length hlen (UnitaryOracleQueryCode.targetEmb hwf3) (by
    ext i
    have hi : i.val < (copyWitnessWires n r).length := i.isLt
    change (copyWitnessWires n r)[i.val]'hi = i.val + (n + r * n)
    simp only [copyWitnessWires, List.getElem_map, List.getElem_range]
    omega)

/-- Per-tail-index summand identity for steps 3–4 (`P_σ` followed by Hadamard tail) on a basis
state with zero witness block and `coin = true`. -/
private theorem copyStep34_hadamard_term (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) (v : Fin (n - n / 2) → Bool) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U
          [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))).ofLp
          (glue (copyTailEmb n r hn hr) v z) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr)
            (Function.update z (copyCoinFin n r hr) false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) := by
  let coin := copyCoinFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  have hsqrt_pow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) =
      (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) := by
    have hsp (k : ℕ) : Real.sqrt 2 ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    rw [← Complex.ofReal_pow, inv_pow, hsp]
  have hcoin_ne (i : Fin n) : copyWitnessEmb n r hr i ≠ coin := fun h => by
    have hv := congrArg Fin.val h
    simp only [copyWitnessEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
    omega
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin := fun ⟨i, hi⟩ => hcoin_ne i hi
  -- Apply step 3 (`P_σ`) and step 1–2 (`coin = true` branch) to `yv = glue tail v z`.
  set yv := glue (copyTailEmb n r hn hr) v z
  rw [copyStep3_eval_apply hr hUn, bitProj_apply]
  have hyv_coin : yv coin = true := by
    have hnot (i : Fin (n - n / 2)) : copyTailEmb n r hn hr i ≠ coin := fun h => by
      have hv := congrArg Fin.val h
      simp only [copyTailEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
      omega
    dsimp only [yv]
    rw [glue_of_not _ _ _ hnot, hzc]
  have hpre_coin : (splitEquiv (copyWitnessEmb n r hr)).symm
      (σ.symm (yv ∘ copyWitnessEmb n r hr),
        (splitEquiv (copyWitnessEmb n r hr) yv).2) coin = true := by
    rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub]
    exact hyv_coin
  rw [ite_eq_left hpre_coin, copyStep12_apply_true hr hφ _ hpre_coin, hsqrt_pow]
  -- Identify the glued witness coordinates with `(targetPrefixEquiv n).symm v` and match external
  -- bits.
  have hyv_comp : yv ∘ copyWitnessEmb n r hr = ((targetPrefixEquiv n).symm v).val := by
    funext i
    simp only [Function.comp_apply, targetPrefixEquiv, Equiv.coe_fn_symm_mk, yv, copyTailEmb,
      glue_blockEmb_apply]
    have hvi : (copyWitnessEmb n r hr i).val = wBase + i.val := by
      simp only [copyWitnessEmb, blockEmb_apply_val, wBase]
      omega
    by_cases hi : i.val < n / 2
    · rw [dite_eq_right (by omega), dite_eq_left hi]
      exact hz_w i
    · rw [dite_eq_left (by omega), dite_eq_right hi]
      exact congrArg v (Fin.ext (by
        dsimp only
        omega))
  have hupd_eq :
      Function.update ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (yv ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) yv).2)) coin false =
      (splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm ((targetPrefixEquiv n).symm v).val,
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) := by
    apply (splitEquiv (copyWitnessEmb n r hr)).injective
    apply Prod.ext
    · funext i
      rw [splitEquiv_apply_fst, Function.comp_apply, Function.update_of_ne (hcoin_ne i),
        splitEquiv_symm_apply_wire, splitEquiv_apply_fst, Function.comp_apply,
        splitEquiv_symm_apply_wire, hyv_comp]
    · funext j
      simp only [splitEquiv_apply_snd, Equiv.apply_symm_apply]
      by_cases hjc : j.val = coin
      · rw [hjc, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjc, Function.update_of_ne hjc,
          splitEquiv_symm_apply_of_not _ _ _ j.val j.property]
        refine glue_of_not _ _ _ fun i h => j.property ⟨⟨n / 2 + i.val, by omega⟩, ?_⟩
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [copyTailEmb, copyWitnessEmb, blockEmb_apply_val] at hv ⊢
        omega
  rw [hupd_eq]
  change (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) = _
  ring

/-- Exact amplitude after steps 3–4 (`P_σ` + Hadamard tail) on a basis state whose witness block
is all `false` and whose `coin` bit is `true`. -/
private theorem copyStep34_apply_of_witness_zero (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) :
    ((copyStep34Circuit n r U).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        inner ℂ (preimageState σ)
          (copyWitnessSlice hr φ
            (splitEquiv (copyWitnessEmb n r hr)
              (Function.update z (copyCoinFin n r hr) false)).2) := by
  let coin := copyCoinFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  let cStep3 := UnitaryOracleCircuit.toCircuit (10 * n + 18) U
    [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
  have hstep4 := eval_hadamardTail_zero_apply (W := 10 * n + 18) (n := n) (o := wBase)
    (by omega) (cStep3.eval (bitProj coin true (copyStep12Eval n r hr φ))) z (fun i => by
      have hfin : (⟨wBase + i.val, by omega⟩ : Fin (10 * n + 18)) = copyWitnessEmb n r hr i := by
        apply Fin.ext
        simp only [copyWitnessEmb, blockEmb_apply_val, wBase]
        omega
      rw [hfin]
      exact hz_w i)
  rw [copyStep34Circuit, Circuit.eval_append, hstep4]
  have hsum_terms :
      (∑ v : Fin (n - n / 2) → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
            (cStep3.eval (bitProj coin true (copyStep12Eval n r hr φ))).ofLp
              (glue (blockEmb (wBase + n / 2) (by omega)) v z)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ v : Fin (n - n / 2) → Bool,
          (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
            (copyWitnessSlice hr φ
              (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
              (σ.symm ((targetPrefixEquiv n).symm v).val) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => copyStep34_hadamard_term hn hr hUn hφ z hz_w hzc v
  rw [hsum_terms]
  congr 1
  have hsum_pre :
      inner ℂ (preimageState σ)
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) =
      ∑ x ∈ preimageSet σ, (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp x := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ (preimageSet σ))
      (fun x _ hx => by simp [preimageState, subsetState_apply, hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [RCLike.inner_apply', preimageState, subsetState_apply, ite_eq_left hx, card_preimageSet]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Complex.conj_ofReal]
  rw [hsum_pre, preimageSet, Finset.sum_map, ← Finset.sum_coe_sort (targetPrefix n)]
  exact Fintype.sum_equiv (targetPrefixEquiv n).symm _ _ fun _ => rfl

/-- On the `coin = true` branch, steps 3–4 preserve support on `coin = true` and zero post-coin
ancillas. -/
private theorem copyStep34_support_true (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    CopyTrueBranchSupport n r hr
      ((copyStep34Circuit n r U).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))) := by
  let coin := copyCoinFin n r hr
  let cStep34 := copyStep34Circuit n r U
  set ψ₂ := copyStep12Eval n r hr φ
  refine ⟨fun z hzc => ?_, fun z j hj1 hj2 hzj => ?_⟩
  · have hcomm := circuit_eval_bitProj cStep34 coin false
      (copyStep34_avoid hn hr U coin (by
        simp only [coin, copyCoinFin]
        omega))
      (bitProj coin true ψ₂)
    have h0 : bitProj coin false (bitProj coin true ψ₂) = 0 := by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      cases y coin <;> simp
    rw [h0, map_zero] at hcomm
    have hz := congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
    simpa only [cStep34, coin, bitProj_apply, hzc, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      using hz
  · have hproj0 : bitProj j true (bitProj coin true ψ₂) = 0 := by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hyj : y j = true
      · by_cases hyc : y coin = true
        · rw [ite_eq_left hyj, ite_eq_left hyc, copyStep12_apply_true hr hφ y hyc]
          have hne : j ≠ coin := fun h => by
            have hv := congrArg Fin.val h
            simp only [coin, copyCoinFin] at hv
            omega
          have hj_anc : InCopyAnc n r j.val := ⟨by omega, hj2⟩
          have hφ0 : φ.ofLp (Function.update y coin false) = 0 :=
            hφ _ j hj_anc (by
              rw [Function.update_of_ne hne]
              exact hyj)
          rw [hφ0, mul_zero]
        · simp [hyj, hyc]
      · simp [hyj]
    have hcomm := circuit_eval_bitProj cStep34 j true
      (copyStep34_avoid hn hr U j (by omega)) (bitProj coin true ψ₂)
    rw [hproj0, map_zero] at hcomm
    have hz := congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
    simpa only [cStep34, bitProj_apply, hzj, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz

/-- `coin = true` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ‖⟨preimageState σ, slice ext⟩‖²`. -/
private theorem copyCircuit_branch_true (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyCoinFin n r hr) true (bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let cStep34 := copyStep34Circuit n r U
  let cStep5 := Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)
  set ψ₂ := copyStep12Eval n r hr φ
  set ψ₄ := cStep34.eval (bitProj coin true ψ₂)
  have hsupp := copyStep34_support_true hn hr U hφ
  -- Commute the `coin = true` projection past steps 3–5 and apply step 5's zero-witness projection.
  have hψ_end_true :
      bitProj coin true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) =
        cStep5.eval ψ₄ := by
    have hcl5 := isClassical_copyZeroTestToOutCodes n hr
    have hcomm5 : bitProj coin true (cStep5.eval (cStep34.eval ψ₂)) =
        cStep5.eval (bitProj coin true (cStep34.eval ψ₂)) := by
      ext y
      dsimp only [cStep5]
      rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5, Circuit.eval_ofCodes_apply hcl5,
        bitProj_apply, copyStep5_unrun_coin hr y]
    have hψ2_eq :
        (Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩] ++
          Circuit.ofCodes (10 * n + 18)
            (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval φ = ψ₂ := by
      simp only [ψ₂, copyStep12Eval, Circuit.eval_append, coin, out]
    rw [copyInstructions_toCircuit_split hr U, Circuit.eval_append, hψ2_eq, Circuit.eval_append,
      hcomm5, ← circuit_eval_bitProj cStep34 coin true
        (copyStep34_avoid hn hr U coin (by
          simp only [coin, copyCoinFin]
          omega))]
  rw [bitProj_comm, hψ_end_true, copyStep5_norm_sq_out_true hr hsupp]
  -- Split the sum over `(x, ext)` and isolate the unique all-zero witness string `x = 0^n`.
  rw [← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm
    (fun p : (Fin n → Bool) × _ =>
      if ∀ i : Fin n, (splitEquiv (copyWitnessEmb n r hr)).symm p
          (copyWitnessEmb n r hr i) = false then
        ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2 else 0)
    (fun z : Fin (10 * n + 18) → Bool =>
      if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  have hzero_only (ext : _) :
      ∑ x : Fin n → Bool,
        (if ∀ i : Fin n, (splitEquiv (copyWitnessEmb n r hr)).symm (x, ext)
            (copyWitnessEmb n r hr i) = false then
          ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext))‖ ^ 2 else 0) =
      ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [splitEquiv_symm_apply_wire]
    · intro x _ hx
      have hne : ¬∀ i : Fin n, x i = false := fun hall => hx (funext hall)
      simp [splitEquiv_symm_apply_wire, hne]
    · intro hm
      exact absurd (mem_univ _) hm
  simp_rw [hzero_only]
  -- Flip `coin` in `ext` to align each `ext cIdx = true` term with the `ext cIdx = false` slice.
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin := fun ⟨i, hi⟩ => by
    have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    have hv := congrArg Fin.val hi
    simp only [copyWitnessEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
    omega
  let cIdx : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} := ⟨coin, hcoin_sub⟩
  rw [Finset.mul_sum]
  have hflip_inv : Function.Involutive
      (fun ext : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} → Bool =>
        Function.update ext cIdx (!ext cIdx)) := fun ext => by
    funext j
    by_cases h : j = cIdx <;> simp [h]
  refine Fintype.sum_equiv (hflip_inv.toPerm _) _ _ fun ext => ?_
  change ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 =
    (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ)
      (copyWitnessSlice hr φ (Function.update ext cIdx (!ext cIdx)))‖ ^ 2
  set z := (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
  have hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false := fun i =>
    splitEquiv_symm_apply_wire _ _ _ i
  have hzc : z coin = ext cIdx := splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub
  cases hec : ext cIdx
  · rw [hsupp.coin_false_eq_zero z (hzc.trans hec), norm_zero, zero_pow two_ne_zero]
    have hslice0 : copyWitnessSlice hr φ (Function.update ext cIdx true) = 0 := by
      ext x
      simp only [copyWitnessSlice, WithLp.ofLp_zero, Pi.zero_apply]
      exact hφ _ coin (copyCoinFin_inCopyAnc n r hr) (by
        rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub, Function.update_self])
    simp [hslice0]
  · rw [copyStep34_apply_of_witness_zero hn hr hUn hφ z hz_w (hzc.trans hec),
      Bool.not_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hupd : (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2 =
        Function.update ext cIdx false := by
      funext j
      simp only [splitEquiv_apply_snd]
      by_cases hj : j = cIdx
      · subst hj
        simp only [cIdx, Function.update_self]
      · have hjv : j.val ≠ coin := fun h => hj (Subtype.ext h)
        rw [Function.update_of_ne hjv, Function.update_of_ne hj]
        exact splitEquiv_symm_apply_of_not _ _ _ j.val j.property
    rw [hupd]

end BranchTrue

/-! ### Exact single-copy identity, soundness, and completeness -/

section SingleCopyResults

variable {n r : ℕ}

/-- Exact single-copy acceptance norm identity: on any state `φ` with `AncZero n r φ` and any
oracle `U` with `U n = Gate.ofPerm σ`, the squared norm of `bitProj out_r true (copy_r φ)` equals
`∑ ext, (1/2) ∑_{x ∈ halfZero n} ‖(slice ext)_x‖² + (1/2) |⟨preimageState σ, slice ext⟩|²`. -/
private theorem copyCircuit_accept_norm_sq (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)‖ ^ 2 =
      ∑ ext,
        ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
         (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2) := by
  rw [← norm_sq_bitProj_add_compl (copyCoinFin n r hr),
    copyCircuit_branch_true hn hr hUn hφ, copyCircuit_branch_false hn hr U hφ]
  sum_ring

/-- Single-copy soundness on any NO permutation `σ`: applying copy `r` and projecting onto
`out_r = true` shrinks squared norm by at least `3 / 4`, for any `φ` with `AncZero n r φ`. -/
theorem copyCircuit_soundness_norm_sq (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)‖ ^ 2 ≤
      (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by
  rw [copyCircuit_accept_norm_sq hn hr hUn hφ]
  calc ∑ ext,
          ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
           (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2)
      ≤ ∑ ext, (3 / 4 : ℝ) * ‖copyWitnessSlice hr φ ext‖ ^ 2 :=
        Finset.sum_le_sum fun ext _ => singleCopy_soundness_bound hno _
    _ = (3 / 4 : ℝ) * ∑ ext, ‖copyWitnessSlice hr φ ext‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by rw [sum_norm_sq_copyWitnessSlice]

/-- Single-copy completeness on any YES permutation `σ`: if every witness slice of `φ` on copy
`r` is a scalar multiple of `preimageState σ` (and `AncZero n r φ`), then copy `r` sets
`out_r = true` with probability `1`. -/
theorem copyCircuit_completeness_bitProj (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hyes : IsYesPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ)
    (hslice : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ ext = c • preimageState σ) :
    bitProj (copyOutFin n r hr) false
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) = 0 := by
  let out := copyOutFin n r hr
  set ψ := (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ
  have hnorm_eq : ‖bitProj out true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, copyCircuit_accept_norm_sq hn hr hUn hφ,
      ← sum_norm_sq_copyWitnessSlice hr φ]
    refine Finset.sum_congr rfl fun ext _ => ?_
    obtain ⟨c, hc⟩ := hslice ext
    rw [hc]
    have hnorm_c : ‖c • preimageState σ‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_smul, norm_preimageState, mul_one]
    have hinner : ‖inner ℂ (preimageState σ) (c • preimageState σ)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_preimageState]
      simp
    have hhalf : ∑ x ∈ halfZero n, ‖(c • preimageState σ).ofLp x‖ ^ 2 = ‖c‖ ^ 2 := by
      have hcompl0 : ∑ x ∈ (halfZero n)ᶜ, ‖(c • preimageState σ).ofLp x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot : x ∉ preimageSet σ := fun hmem =>
          (Finset.mem_compl.mp hx) (hyes hmem)
        simp [preimageState, subsetState_apply, hnot]
      have htot := Finset.sum_add_sum_compl (halfZero n)
        (fun x => ‖(c • preimageState σ).ofLp x‖ ^ 2)
      rw [hcompl0, add_zero, ← EuclideanSpace.norm_sq_eq, hnorm_c] at htot
      exact htot
    rw [hnorm_c, hinner, hhalf]
    ring
  have hzero_sq : ‖bitProj out false ψ‖ ^ 2 = 0 := by
    have hadd := norm_sq_bitProj_add_compl out ψ
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)

end SingleCopyResults

end Cslib.Quantum
