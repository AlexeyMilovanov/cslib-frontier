/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Buckets
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.BucketPotential

/-!
# Circuit Induction and Variance Bounds for the `QCMA` Lower Bound

Combines the greedy block-fixing lemma (`Buckets.lean`) with the one-step quadratic-potential
drop bound (`BucketPotential.lean`) via induction over a forward-only unitary-oracle circuit,
together with the witness-fiber pigeonhole principle, the variance/Cauchy–Schwarz lower bound,
and the NO-side specification averaging bound needed by the headline `QCMA` lower bound in
`SubsetVerification.lean` [Fefferman and Kimmel][FeffermanKimmel2018].

## Main results

* `Cslib.Quantum.avgQuadPot_circuit_drop_le`: a `T`-query forward-only unitary-oracle circuit
  reduces the pivot-averaged quadratic potential `avgQuadPot` by at most `18 * T / √L`.
* `Cslib.Quantum.avgQuadPot_const_eq_four`: initial potential on a constant unit state is `4`.
* `Cslib.Quantum.exists_dense_witness_fiber`: pigeonhole witness fiber of density `≥ 2 ^ (-m)`.
* `Cslib.Quantum.avg_gap_implies_pot_drop`: expected YES–NO acceptance gap `≥ 1 / 3` forces
  expected quadratic-potential drop `≥ 1 / 36`.
* `Cslib.Quantum.avgPivot_accN_le`: NO-side soundness bounds pivot-averaged acceptance by `1 / 3`.

## Implementation notes

This module is imported privately by `SubsetVerification.lean` so the circuit-induction potential
machinery stays internal to the separation proof while `SubsetVerification.lean` serves as the
defining module for the registered headline theorems.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Circuit induction for the pivot-averaged quadratic potential -/

section CircuitInduction

variable {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
  (F : Finset (BucketMap n))

private theorem avgQuadPot_isometry (M : Qubits W ≃ₗᵢ[ℂ] Qubits W)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) :
    avgQuadPot hn J g F (fun σ => M (ψ σ)) = avgQuadPot hn J g F ψ := by
  unfold avgQuadPot avgPivot quadPot quadMix
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← map_sum M, ← map_sum M, ← map_smul M, ← map_smul M, ← map_add M,
    LinearIsometryEquiv.norm_map]

private theorem eval_single_forward_query_none (U : UnitaryOracle) (qwires : List ℕ)
    (hqwf : (UnitaryOracleQueryCode.mk false none qwires).WellFormed W) (v : Qubits W) :
    (UnitaryOracleCircuit.toCircuit W U
        [UnitaryOracleGateCode.query ⟨false, none, qwires⟩]).eval v =
      unitaryEquiv (place (UnitaryOracleQueryCode.targetEmb hqwf) (U qwires.length)) v := by
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
  rfl

private theorem eval_single_forward_query_some (U : UnitaryOracle) (cIdx : ℕ) (qwires : List ℕ)
    (hqwf : (UnitaryOracleQueryCode.mk false (some cIdx) qwires).WellFormed W) (v : Qubits W) :
    (UnitaryOracleCircuit.toCircuit W U
        [UnitaryOracleGateCode.query ⟨false, some cIdx, qwires⟩]).eval v =
      unitaryEquiv
        (place (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
          (Gate.controlledGate (U qwires.length))) v := by
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons, Circuit.eval_nil]
  rfl

/-- A single forward arity-`n` query instruction (uncontrolled or controlled) drops `avgQuadPot`
by at most `18 / √(2 ^ (n / 2 - 1))`. -/
private theorem avgQuadPot_query_step_drop_le (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (qctrl : Option ℕ) (qwires : List ℕ) (hqlen : qwires.length = n)
    (hqwf : (UnitaryOracleQueryCode.mk false qctrl qwires).WellFormed W)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ)
          [UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩]).eval (ψ σ)) ≤
      18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let A : Fin n ↪ Fin W :=
    (Fin.castOrderIso hqlen.symm).toEmbedding.trans (UnitaryOracleQueryCode.targetEmb hqwf)
  cases qctrl with
  | none =>
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A (fun _ => True)
      fun σ x ext => ?_
    rw [ite_eq_left trivial, eval_single_forward_query_none _ _ hqwf]
    have haux : ∀ (k : ℕ) (hk : k = n) (B : Fin k ↪ Fin W)
        (_hB : B = (Fin.castOrderIso hk).toEmbedding.trans A),
        (unitaryEquiv (place B (plantPerm U n σ k)) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext)) := by
      intro k hk B hB
      subst k
      subst hB
      have hBeq : (Fin.castOrderIso rfl).toEmbedding.trans A = A := by
        ext i
        rfl
      rw [hBeq, plantPerm_self, eval_place_ofPerm_apply]
      simp only [Equiv.apply_symm_apply]
      have hcomp : (splitEquiv A).symm (x, ext) ∘ A = x := by
        funext i
        exact splitEquiv_symm_apply_wire A x ext i
      rw [hcomp]
    exact haux qwires.length hqlen (UnitaryOracleQueryCode.targetEmb hqwf) (by
      ext i
      rfl)
  | some cIdx =>
    have ⟨_, _, hctrl_wf⟩ := hqwf
    obtain ⟨hc_lt, hc_not_mem⟩ := hctrl_wf cIdx rfl
    have hc_not : ¬∃ i : Fin n, A i = ⟨cIdx, hc_lt⟩ := fun ⟨i, hi⟩ => by
      have hmem : (A i).val ∈ qwires := by
        simp only [A, Function.Embedding.trans_apply, UnitaryOracleQueryCode.targetEmb,
          wiresToEmb_apply_val]
        exact List.getElem_mem _
      have hval : (A i).val = cIdx := congrArg Fin.val hi
      exact hc_not_mem (hval ▸ hmem)
    let cExt : {j : Fin W // ¬∃ i, A i = j} := ⟨⟨cIdx, hc_lt⟩, hc_not⟩
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A
      (fun ext => ext cExt = true) fun σ x ext => ?_
    rw [eval_single_forward_query_some _ _ _ hqwf]
    have haux : ∀ (k : ℕ) (hk : k = n) (B' : Fin (k + 1) ↪ Fin W)
        (_h0 : B' 0 = ⟨cIdx, hc_lt⟩)
        (_hsucc : ∀ i : Fin k, B' i.succ = A (Fin.cast hk i)),
        (unitaryEquiv (place B' (Gate.controlledGate (plantPerm U n σ k))) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        if ext cExt = true then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)) := by
      intro k hk B' h0 hsucc
      subst k
      rw [plantPerm_self,
        eval_place_controlled_ofPerm_apply A ⟨cIdx, hc_lt⟩
          (fun i hi => hc_not ⟨i, hi⟩) B' h0 hsucc σ (ψ σ)]
      rw [splitEquiv_symm_apply_of_not A x ext ⟨cIdx, hc_lt⟩ hc_not]
      cases hec : ext cExt
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply]
        have hcomp : (splitEquiv A).symm (x, ext) ∘ A = x := by
          funext i
          exact splitEquiv_symm_apply_wire A x ext i
        rw [hcomp]
    refine haux qwires.length hqlen (UnitaryOracleQueryCode.controlledEmb hqwf rfl) ?_ ?_
    · ext
      rfl
    · intro i
      ext
      rfl

/-- A `T`-query forward-only unitary-oracle circuit reduces `avgQuadPot` by at most
`18 * T / √(2 ^ (n / 2 - 1))`. -/
theorem avgQuadPot_circuit_drop_le (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (codes : UnitaryOracleCircuit)
    (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) codes).eval (ψ σ)) ≤
      18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  induction codes generalizing ψ with
  | nil =>
    simp [UnitaryOracleCircuit.toCircuit, UnitaryOracleCircuit.queryCountAt, Circuit.eval_nil]
  | cons inst rest ih =>
    have hwf_inst : inst.WellFormed W := hwf inst List.mem_cons_self
    have hwf_rest : ∀ i ∈ rest, i.WellFormed W := fun i hi => hwf i (List.mem_cons_of_mem _ hi)
    have hfwd_rest : UnitaryOracleCircuit.IsForwardOnlyAt n rest := fun q hq hlen =>
      hfwd q (List.mem_cons_of_mem _ hq) hlen
    let ψ₁ : Equiv.Perm (Fin n → Bool) → Qubits W := fun σ =>
      (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) [inst]).eval (ψ σ)
    have hψ₁_unit (σ : Equiv.Perm (Fin n → Bool)) : ‖ψ₁ σ‖ = 1 := by
      simp only [ψ₁, LinearIsometryEquiv.norm_map, hψ σ]
    have hsplit_eval (σ : Equiv.Perm (Fin n → Bool)) :
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) (inst :: rest)).eval (ψ σ) =
          (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) rest).eval (ψ₁ σ) := by
      have hcat : inst :: rest = [inst] ++ rest := rfl
      rw [hcat, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append]
    have hih := ih hwf_rest hfwd_rest ψ₁ hψ₁_unit
    simp_rw [hsplit_eval]
    by_cases hq : inst.isQueryAt n = true
    · -- Forward arity-`n` query: charge `18 / √L` and apply the induction hypothesis.
      cases inst with
      | gate c => cases hq
      | query q =>
        rcases q with ⟨qinv, qctrl, qwires⟩
        have hqlen : qwires.length = n := by simpa [UnitaryOracleGateCode.isQueryAt] using hq
        have hqinv : qinv = false := hfwd ⟨qinv, qctrl, qwires⟩ List.mem_cons_self hqlen
        subst hqinv
        have hcount_nat :
            UnitaryOracleCircuit.queryCountAt n
              (UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩ :: rest) =
            UnitaryOracleCircuit.queryCountAt n rest + 1 := by
          simp [UnitaryOracleCircuit.queryCountAt, UnitaryOracleGateCode.isQueryAt, hqlen]
        have hcount :
            (UnitaryOracleCircuit.queryCountAt n
              (UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩ :: rest) : ℝ) =
            1 + (UnitaryOracleCircuit.queryCountAt n rest : ℝ) := by
          rw [hcount_nat, Nat.cast_add, Nat.cast_one, add_comm]
        have hstep_drop := avgQuadPot_query_step_drop_le hn J g F hFne hF_low U qctrl qwires
          hqlen hwf_inst ψ hψ
        rw [hcount]
        have hadd :
            18 * (1 + (UnitaryOracleCircuit.queryCountAt n rest : ℝ)) /
                Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) =
            18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) +
              18 * (UnitaryOracleCircuit.queryCountAt n rest : ℝ) /
                Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by ring
        linarith
    · -- Gate or off-arity query: oracle-independent unitary preserves `avgQuadPot` identically.
      have hcount : UnitaryOracleCircuit.queryCountAt n (inst :: rest) =
          UnitaryOracleCircuit.queryCountAt n rest := by
        simp [UnitaryOracleCircuit.queryCountAt, hq]
      have hsame (σ : Equiv.Perm (Fin n → Bool)) :
          UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) [inst] =
            UnitaryOracleCircuit.toCircuit W U [inst] := by
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil]
        congr 1
        refine UnitaryOracleGateCode.toPlacedGate?_congr inst fun q hinst => ?_
        have hne : q.wires.length ≠ n := by
          subst hinst
          simpa [UnitaryOracleGateCode.isQueryAt] using hq
        exact plantPerm_ne U σ hne
      have hψ₁_eq : ψ₁ = fun σ => (UnitaryOracleCircuit.toCircuit W U [inst]).eval (ψ σ) := by
        funext σ
        simp only [ψ₁, hsame σ]
      have hpres : avgQuadPot hn J g F ψ₁ = avgQuadPot hn J g F ψ := by
        rw [hψ₁_eq]
        exact avgQuadPot_isometry hn J g F (UnitaryOracleCircuit.toCircuit W U [inst]).eval ψ
      rw [hcount, ← hpres]
      exact hih

/-- Initial potential on a constant unit state is identically `4`. -/
theorem avgQuadPot_const_eq_four (hF_ne : F.Nonempty)
    {φ : Qubits W} (hφ : ‖φ‖ = 1) :
    avgQuadPot hn J g F (fun _ => φ) = 4 := by
  have hq4 (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
      quadPot hn J F (fun _ => φ) c π = 4 := by
    unfold quadPot quadMix
    rw [Finset.sum_const, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    have hF1 : ((F.card : ℝ)⁻¹ : ℂ) * (F.card : ℂ) = 1 := by
      have hne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hF_ne.card_pos.ne'
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using inv_mul_cancel₀ hne
    have hBM1 :
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) * (Fintype.card (BucketMap n) : ℂ) = 1 := by
      have hne : (Fintype.card (BucketMap n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using inv_mul_cancel₀ hne
    have h2 : φ + φ = (2 : ℂ) • φ := (two_smul ℂ φ).symm
    rw [hF1, hBM1, one_smul, h2, norm_smul, Complex.norm_ofNat, hφ, mul_one]
    norm_num
  have hfun : quadPot hn J F (fun _ => φ) = fun _ _ => 4 := funext fun c => funext (hq4 c)
  rw [avgQuadPot, hfun, avgPivot_const]

end CircuitInduction

/-! ### Gap-to-potential-drop variance bound and headline `QCMA` lower bound -/

private theorem pointwise_gap_quadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    ∃ x : ℝ, 0 ≤ x ∧
      ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψ (π * yesSwap hn J c h)) (accepting W)) -
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ b : BucketMap n, measureProb (ψ (π * noSwap hn J c b)) (accepting W)) ≤ 4 * x ∧
      4 * x ^ 2 ≤ 4 - quadPot hn J F ψ c π := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_ne.card_pos
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hm_le, hvar, h4⟩ := avg_sq_dist_eq_one_sub_norm_sq hF_ne
    (univ_nonempty : (univ : Finset (BucketMap n)).Nonempty)
    (fun h => ψ (π * yesSwap hn J c h))
    (fun b => ψ (π * noSwap hn J c b))
    (fun h _ => hψ _) (fun b _ => hψ _)
  simp only [card_univ] at hm_le hvar h4
  set mid := midVec F (univ : Finset (BucketMap n))
    (fun h => ψ (π * yesSwap hn J c h)) (fun b => ψ (π * noSwap hn J c b))
  have hmid_le : ‖mid‖ ≤ 1 := hm_le
  let x := (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ +
    (1 / 2 : ℝ) * (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖
  refine ⟨x, add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)), ?_, ?_⟩
  · -- Triangle inequality through the midpoint state bounds the YES–NO acceptance gap by `4 * x`.
    have hY_le :
        (F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψ (π * yesSwap hn J c h)) (accepting W) -
          measureProb mid (accepting W) ≤
        2 * (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ := by
      have hconst : measureProb mid (accepting W) =
          (F.card : ℝ)⁻¹ * ∑ _h ∈ F, measureProb mid (accepting W) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
      rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      have h1 := (abs_le.mp (abs_measureProb_sub_le (hψ (π * yesSwap hn J c h)) hmid_le
        (accepting W))).2
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hF_pos.le)
      have h3 : (F.card : ℝ)⁻¹ * (2 * ‖ψ (π * yesSwap hn J c h) - mid‖) =
          2 * (F.card : ℝ)⁻¹ * ‖ψ (π * yesSwap hn J c h) - mid‖ := by ring
      linarith
    have hN_le :
        measureProb mid (accepting W) -
          (Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ b : BucketMap n, measureProb (ψ (π * noSwap hn J c b)) (accepting W) ≤
        2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖ := by
      have hconst : measureProb mid (accepting W) =
          (Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ _b : BucketMap n, measureProb mid (accepting W) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM_pos.ne']
      rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := (abs_le.mp (abs_measureProb_sub_le (hψ (π * noSwap hn J c b)) hmid_le
        (accepting W))).1
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        measureProb mid (accepting W) - measureProb (ψ (π * noSwap hn J c b)) (accepting W) ≤
          2 * ‖ψ (π * noSwap hn J c b) - mid‖) (inv_nonneg.mpr hBM_pos.le)
      have h3 : (Fintype.card (BucketMap n) : ℝ)⁻¹ * (2 * ‖ψ (π * noSwap hn J c b) - mid‖) =
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * ‖ψ (π * noSwap hn J c b) - mid‖ := by ring
      linarith
    dsimp only [x]
    linarith
  · -- Jensen's inequality and the Hilbert-space variance identity bound `4 * x^2 ≤ 4 - quadPot`.
    let a := (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖
    let b := (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖
    have hx_eq : x = (a + b) / 2 := by
      dsimp only [x, a, b]
      ring
    have ha_sq : a ^ 2 ≤ (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ ^ 2 :=
      real_avg_sq_le hF_ne _
    have hb_sq : b ^ 2 ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖ ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset (BucketMap n)))
        univ_nonempty (fun b => ‖ψ (π * noSwap hn J c b) - mid‖)
    have hab : 4 * ((a + b) / 2) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hquad : quadPot hn J F ψ c π =
        ‖avgVec F (fun h => ψ (π * yesSwap hn J c h)) +
          avgVec (univ : Finset (BucketMap n)) (fun b => ψ (π * noSwap hn J c b))‖ ^ 2 := by
      simp only [quadPot, quadMix, avgVec, card_univ]
    rw [hx_eq, hquad, ← h4, ← hvar]
    linarith

/-- Pigeonhole principle: any map `wit : BucketMap n → (Fin m → Bool)` has a fiber of density
at least `2 ^ (-m)`. -/
theorem exists_dense_witness_fiber {n m : ℕ} (wit : BucketMap n → (Fin m → Bool)) :
    ∃ y₀ : Fin m → Bool,
      Fintype.card (Slot n) ^ Fintype.card (Bucket n) ≤
        2 ^ m * (univ.filter fun h : BucketMap n => wit h = y₀).card := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum : ∑ y : Fin m → Bool, (univ.filter fun h : BucketMap n => wit h = y).card =
      Fintype.card (BucketMap n) := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (BucketMap n)))
      (t := (univ : Finset (Fin m → Bool))) (g := wit) (fun _ _ => mem_univ _) (fun _ => 1)
    simpa using hf
  have hmul : 2 ^ m * ∑ y : Fin m → Bool,
      (univ.filter fun h : BucketMap n => wit h = y).card <
      ∑ _y : Fin m → Bool, Fintype.card (Slot n) ^ Fintype.card (Bucket n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty fun y _ => hnone y
  rw [hsum, Finset.sum_const, card_univ, smul_eq_mul] at hmul
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hmul
  omega

/-- Variance + Cauchy–Schwarz lower bound: an expected YES–NO acceptance gap of at least `1 / 3`
forces an expected quadratic-potential drop `E[4 - Φ_end] ≥ 1 / 36`. -/
theorem avg_gap_implies_pot_drop {n W : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψEnd : ι → Equiv.Perm (Fin n → Bool) → Qubits W) (hψEnd : ∀ i σ, ‖ψEnd i σ‖ = 1)
    (hgap : 1 / 3 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψEnd i (π * yesSwap hn J c h)) (accepting W)) -
          ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ b : BucketMap n, measureProb (ψEnd i (π * noSwap hn J c b)) (accepting W)))) :
    (1 / 36 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  choose xval hx_nn hx_gap hx_sq using
    fun i c π => pointwise_gap_quadPot hn J F hF_ne (ψEnd i) (hψEnd i) c π
  let Ex : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i)
  have hEx_ge : 1 / 3 ≤ 4 * Ex := by
    refine hgap.trans ?_
    have h4Ex : 4 * Ex =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π) := by
      simp only [Ex, avgPivot_mul, ← Finset.mul_sum]
      ring
    rw [h4Ex]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => avgPivot_mono hn J g (hx_gap i))
      (inv_nonneg.mpr hι_pos.le)
  have hEx_sq_le : 4 * Ex ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
    have h1 : Ex ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i) ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset ι)) univ_nonempty
        (fun i => avgPivot hn J g (xval i))
    calc 4 * Ex ^ 2
        ≤ 4 * ((Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => xval i c π ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => avgPivot_sq_le hn J g (xval i))
            (inv_nonneg.mpr hι_pos.le))) (by norm_num)
      _ = (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π ^ 2) := by
          simp only [avgPivot_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr hι_pos.le)
          conv_rhs => rw [avgQuadPot, ← avgPivot_const hn J g 4, ← avgPivot_sub]
          exact avgPivot_mono hn J g (hx_sq i)
  have hEx_nn : 0 ≤ Ex :=
    mul_nonneg (inv_nonneg.mpr hι_pos.le) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (inv_nonneg.mpr hBM_pos.le) (Finset.sum_nonneg fun c _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun π _ => hx_nn i c π)))
  have h1_36 : (1 / 36 : ℝ) ≤ 4 * Ex ^ 2 := by nlinarith
  exact h1_36.trans hEx_sq_le

/-- On any NO-side family obtained by fixing at most `2 ^ (n - n / 2) / 4` buckets in `J`,
soundness `≤ 1 / 3` on every NO specification bounds the pivot-averaged acceptance by `1 / 3`. -/
theorem avgPivot_accN_le {n : ℕ} (hn : 6 ≤ n) {ι : Type*} [Fintype ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (hJ : 4 * J.card ≤ 2 ^ (n - n / 2))
    (P : ι → Equiv.Perm (Fin n → Bool) → ℝ)
    (hNO : ∀ spec : Bucket n → Bool × Slot n,
      4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2) →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((specPermFinset hn spec).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn spec, P i σ ≤ 1 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
      (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ b : BucketMap n, P i (π * noSwap hn J c b)) ≤ 1 / 3 := by
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  have heq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n, P i (π * noSwap hn J c b)) =
      (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ((specPermFinset hn (modSpec J g (fun v => (true, b v)))).card : ℝ)⁻¹ *
            ∑ σ ∈ specPermFinset hn (modSpec J g (fun v => (true, b v))), P i σ := by
    simpa only [card_univ, noSwap] using
      avg_bucketSwap_eq hn J g (univ : Finset (BucketMap n)) (fun b v => (true, b v)) P
  rw [heq]
  calc _ ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ _b : BucketMap n, (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hNO _ ?_)
          (inv_nonneg.mpr hBM_pos.le)
        have hfilt :
            (univ.filter fun v => (modSpec J g (fun v => (true, b v)) v).1 = false) = J := by
          ext v
          simp only [mem_filter, mem_univ, true_and, modSpec]
          by_cases hv : v ∈ J <;> simp [hv]
        rw [hfilt]
        exact hJ
    _ = 1 / 3 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM_pos.ne']

end Cslib.Quantum
