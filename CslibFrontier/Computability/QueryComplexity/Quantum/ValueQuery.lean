/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery.Core
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery.TwoValueSim
public import CslibFrontier.Foundations.Quantum.Measurement.Readout

/-!
# Quantum value-query algorithms

Umbrella module extending the phase-oracle quantum query model (`Cslib.Quantum.run`) to the
quantum value-query model over an arbitrary finite query index type `ι`, finite value/answer
register `V`, and finite workspace `W`:

* `CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery.Core`: defines
  `Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.permStep`,
  `Cslib.Quantum.addStep`, `Cslib.Quantum.diagBool`, `Cslib.Quantum.phaseStep`,
  `Cslib.Quantum.runValue`, `Cslib.Quantum.runValue_phaseStep`, and `Cslib.Quantum.norm_runValue`.
* `CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery.TwoValueSim`: defines
  `Cslib.Quantum.embedOutcome` and simulates two-valued restrictions in the Boolean phase-oracle
  model via `Cslib.Quantum.exists_sim_involution` (`T` queries) and
  `Cslib.Quantum.exists_sim_value` (`2 * T` queries).
* Index-returning `T`-query algorithms that read one value are turned into `(T + 1)`-query
  value-returning algorithms here (`Cslib.Quantum.exists_sim_index_to_value`,
  `Cslib.Quantum.exists_sim_index_to_value_perm`). Multi-outcome computational-basis readouts
  (`Cslib.Quantum.measureOut`) are re-exported from
  `CslibFrontier/Foundations/Quantum/Measurement/Readout.lean`.

## Main definitions

* `Cslib.Quantum.ValueState`: quantum states over `ι × V × W`.
* `Cslib.Quantum.valueOracle`, `Cslib.Quantum.phaseStep`, `Cslib.Quantum.permStep`,
  `Cslib.Quantum.addStep`, `Cslib.Quantum.diagBool`: value-query oracles and canonical steps.
* `Cslib.Quantum.runValue`: final state of a `T`-query value-query algorithm.
* `Cslib.Quantum.embedOutcome`: embedding value-query outcomes into `Fin N × Bool × V × W`.

## Main results

* `Cslib.Quantum.runValue_phaseStep`: `phaseStep` identifies `Cslib.Quantum.run` as a
  specialization of `runValue` on `State N W = ValueState (Fin N) Bool W`.
* `Cslib.Quantum.norm_runValue`: value-query algorithms preserve norms.
* `Cslib.Quantum.exists_sim_involution`: simulating a two-valued restriction with an involutive
  difference by `T` binary phase queries.
* `Cslib.Quantum.exists_sim_value`: simulating an arbitrary two-valued restriction by `2 * T`
  binary phase queries.
* `Cslib.Quantum.exists_sim_index_to_value`, `Cslib.Quantum.exists_sim_index_to_value_perm`:
  simulating a `T`-query index-returning value-query algorithm with `T + 1` value queries.
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Index-returning to value-returning `(T + 1)`-query simulation -/

section IndexToValue

private def indexRouteFun {ι V W : Type*} [DecidableEq ι] [DecidableEq V]
    (idx : ι × V × W → ι) (v₀ : V) (i₀ : ι) :
    ι × V × Bool × V × W × ι → ι × V × Bool × V × W × ι
  | (i, v, false, v', w, i') =>
    if v' = v₀ ∧ i' = i₀ then (idx (i, v, w), v₀, true, v, w, i)
    else (i, v, false, v', w, i')
  | (i, v, true, v', w, i') =>
    if v = v₀ ∧ idx (i', v', w) = i then (i', v', false, v₀, w, i₀)
    else (i, v, true, v', w, i')

private theorem indexRouteFun_involutive {ι V W : Type*} [DecidableEq ι] [DecidableEq V]
    (idx : ι × V × W → ι) (v₀ : V) (i₀ : ι) (q : ι × V × Bool × V × W × ι) :
    indexRouteFun idx v₀ i₀ (indexRouteFun idx v₀ i₀ q) = q := by
  rcases q with ⟨i, v, b, v', w, i'⟩
  cases b <;> dsimp only [indexRouteFun] <;> split_ifs <;> simp_all

private def indexRoutePerm {ι V W : Type*} [DecidableEq ι] [DecidableEq V]
    (idx : ι × V × W → ι) (v₀ : V) (i₀ : ι) :
    Equiv.Perm (ι × V × Bool × V × W × ι) where
  toFun := indexRouteFun idx v₀ i₀
  invFun := indexRouteFun idx v₀ i₀
  left_inv := indexRouteFun_involutive idx v₀ i₀
  right_inv := indexRouteFun_involutive idx v₀ i₀

private def extProdEquiv {ι V W : Type*} :
    (ι × V × Bool × V × W × ι) ≃ ((Bool × V × ι) × (ι × V × W)) where
  toFun | (i, v, b, v', w, i') => ((b, v', i'), (i, v, w))
  invFun | ((b, v', i'), (i, v, w)) => (i, v, b, v', w, i')
  left_inv _ := rfl
  right_inv _ := rfl

private def idxProdEquiv {ι V W : Type*} :
    (ι × V × Bool × V × W × ι) ≃ ((ι × V × W) × Bool × ι × V) where
  toFun | (j, vout, b, v, w, i) => ((i, v, w), b, j, vout)
  invFun | ((i, v, w), b, j, vout) => (j, vout, b, v, w, i)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def embedFalse {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (v₀ : V) (i₀ : ι) :
    ValueState ι V W →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (fiberEmb extProdEquiv (false, v₀, i₀))

@[simp] private theorem embedFalse_apply {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] (v₀ : V) (i₀ : ι) (ψ : ValueState ι V W) (i : ι) (v : V)
    (b : Bool) (v' : V) (w : W) (i' : ι) :
    (embedFalse v₀ i₀ ψ).ofLp (i, v, b, v', w, i') =
      if b = false ∧ v' = v₀ ∧ i' = i₀ then ψ.ofLp (i, v, w) else 0 := by
  rw [embedFalse, piLpExtendByZero_fiberEmb_apply]
  simp [extProdEquiv]

private noncomputable def liftFalse {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] (v₀ : V) (i₀ : ι)
    (U : ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι) :=
  liftFiberIsoAt extProdEquiv (false, v₀, i₀) U

private theorem liftFalse_embedFalse {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] (v₀ : V) (i₀ : ι)
    (U : ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ : ValueState ι V W) :
    liftFalse v₀ i₀ U (embedFalse v₀ i₀ ψ) = embedFalse v₀ i₀ (U ψ) :=
  liftFiberIsoAt_piLpExtendByZero extProdEquiv (false, v₀, i₀) U ψ

private theorem measureProb_filter_comp_eq_ite {V α : Type*} [Fintype V]
    (φ : EuclideanSpace ℂ V) (hφ : ‖φ‖ = 1) (read : V → α) (a : α)
    (hread : (open Classical in measureProb φ (univ.filter fun v => read v = a)) = 1)
    (Pred : α → Prop) [DecidablePred Pred] :
    measureProb φ (univ.filter fun v => Pred (read v)) = if Pred a then 1 else 0 := by
  classical
  have hzero (v : V) (hv : read v ≠ a) : ‖φ.ofLp v‖ ^ 2 = 0 := by
    rw [ofLp_eq_zero_of_measureProb_eq_one hφ hread (by simpa using hv), norm_zero,
      zero_pow two_ne_zero]
  split_ifs with hp
  · rw [← one_pow 2, ← hφ, ← measureProb_univ]
    exact sum_subset (subset_univ _) fun v _ hv =>
      hzero v fun heq => hv (mem_filter.mpr ⟨mem_univ _, heq ▸ hp⟩)
  · exact sum_eq_zero fun v hv => hzero v fun heq => hp (heq ▸ (mem_filter.mp hv).2)

private theorem indexRoute_measureProb_eq {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (i₀ : ι) (read : V → α) (idx : ι × V × W → ι) (X : ι → α)
    (hread : ∀ i : ι, (open Classical in
      measureProb (step (X i) (ket v₀)) (univ.filter fun v => read v = X i)) = 1)
    (ψT : ValueState ι V W) (Pred : α → Prop) [DecidablePred Pred] :
    let route : ValueState ι V (Bool × V × W × ι) ≃ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (indexRoutePerm idx v₀ i₀)
    measureProb (valueOracle step X (route (embedFalse v₀ i₀ ψT)))
        (univ.filter fun q : ι × V × Bool × V × W × ι => Pred (read q.2.1)) =
      measureProb ψT (univ.filter fun p => Pred (X (idx p))) := by
  intro route
  have hslice (j : ι) (b : Bool) (v : V) (w : W) (i : ι) :
      (WithLp.toLp 2 fun v' => (route (embedFalse v₀ i₀ ψT)).ofLp (j, v', b, v, w, i)) =
        if b = true ∧ idx (i, v, w) = j then ψT.ofLp (i, v, w) • ket v₀ else 0 := by
    ext v'
    change (embedFalse v₀ i₀ ψT).ofLp (indexRouteFun idx v₀ i₀ (j, v', b, v, w, i)) = _
    cases b <;> dsimp only [indexRouteFun] <;> split_ifs <;> simp_all [ket_apply]
  have hvo_norm (j : ι) (vout : V) (b : Bool) (p : ι × V × W) :
      ‖(valueOracle step X (route (embedFalse v₀ i₀ ψT))).ofLp
        (j, vout, b, p.2.1, p.2.2, p.1)‖ ^ 2 =
        if b = true ∧ idx p = j then
          ‖ψT.ofLp p‖ ^ 2 * ‖(step (X j) (ket v₀)).ofLp vout‖ ^ 2
        else 0 := by
    rw [valueOracle_apply, hslice]
    split_ifs <;> simp [map_smul, PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [measureProb, measureProb, sum_filter, sum_filter, Fintype.sum_equiv idxProdEquiv
    (fun q => if Pred (read q.2.1) then
      ‖(valueOracle step X (route (embedFalse v₀ i₀ ψT))).ofLp q‖ ^ 2 else 0)
    (fun q => if Pred (read q.2.2.2) then
      ‖(valueOracle step X (route (embedFalse v₀ i₀ ψT))).ofLp
        (q.2.2.1, q.2.2.2, q.2.1, q.1.2.1, q.1.2.2, q.1.1)‖ ^ 2 else 0)
    (fun ⟨_, _, _, _, _, _⟩ => rfl), Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hvo_norm, Bool.false_eq_true, false_and,
    true_and, ↓reduceIte, ite_self, sum_const_zero, add_zero]
  rw [Finset.sum_comm]
  have hsum_v (vout : V) :
      (∑ j : ι, if Pred (read vout) then
        if idx p = j then ‖ψT.ofLp p‖ ^ 2 * ‖(step (X j) (ket v₀)).ofLp vout‖ ^ 2 else 0
        else 0) =
        ‖ψT.ofLp p‖ ^ 2 *
          if Pred (read vout) then ‖(step (X (idx p)) (ket v₀)).ofLp vout‖ ^ 2 else 0 := by
    split_ifs <;> simp
  simp_rw [hsum_v]
  rw [← mul_sum, ← sum_filter, ← measureProb,
    measureProb_filter_comp_eq_ite _ (by rw [(step _).norm_map, norm_ket]) _ _ (hread _)]
  split_ifs <;> ring

/-- **Index-to-value `(T + 1)`-query simulation**: given a `T`-query value-query algorithm
`(U, ψ₀)` returning a query index `idx : ι × V × W → ι`, a basis state `ket v₀` and readout
`read : V → α` such that querying `step (X i)` prepares `read v = X i` with probability `1`,
turn it into a `(T + 1)`-query value-returning algorithm with the exact same outcome
distribution. -/
theorem exists_sim_index_to_value {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (T : ℕ) (idx : ι × V × W → ι) :
    ∃ (U' : ℕ → ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι))
      (ψ₀' : ValueState ι V (Bool × V × W × ι)) (out' : ι × V × Bool × V × W × ι → α),
      ‖ψ₀'‖ = ‖ψ₀‖ ∧
        ∀ (X : ι → α),
          (∀ i : ι, (open Classical in
            measureProb (step (X i) (ket v₀)) (univ.filter fun v => read v = X i)) = 1) →
          ∀ (Pred : α → Prop) [DecidablePred Pred],
          measureProb (runValue step U' ψ₀' X (T + 1)) (univ.filter fun q => Pred (out' q)) =
            measureProb (runValue step U ψ₀ X T) (univ.filter fun p => Pred (X (idx p))) := by
  classical
  by_cases hι : IsEmpty ι
  · have hψ₀ : ψ₀ = 0 := by
      ext ⟨i, _⟩
      exact isEmptyElim i
    refine ⟨fun _ => LinearIsometry.id, 0, fun p => isEmptyElim p.1,
      by rw [hψ₀, norm_zero, norm_zero], fun X _ Pred _ => ?_⟩
    rw [measureProb, measureProb, sum_eq_zero (fun q _ => isEmptyElim q.1),
      sum_eq_zero (fun p _ => isEmptyElim p.1)]
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
  let route : ValueState ι V (Bool × V × W × ι) ≃ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (indexRoutePerm idx v₀ i₀)
  let U' : ℕ → ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι) :=
    fun t =>
      if t < T then liftFalse v₀ i₀ (U t)
      else if t = T then route.toLinearIsometry.comp (liftFalse v₀ i₀ (U T))
      else LinearIsometry.id
  let ψ₀' := embedFalse v₀ i₀ ψ₀
  let out' : ι × V × Bool × V × W × ι → α := fun (_, v, _, _, _, _) => read v
  refine ⟨U', ψ₀', out', (embedFalse v₀ i₀).norm_map ψ₀, fun X hread Pred _ => ?_⟩
  have hz : (WithLp.toLp 2 fun _ : V => (0 : ℂ)) = 0 := rfl
  have hvo (ψ : ValueState ι V W) :
      valueOracle step X (embedFalse v₀ i₀ ψ) = embedFalse v₀ i₀ (valueOracle step X ψ) := by
    ext ⟨i, v, b, v', w, i'⟩
    by_cases h : b = false ∧ v' = v₀ ∧ i' = i₀ <;>
      simp [valueOracle_apply, embedFalse_apply, h, hz]
  have hlt_run (t : ℕ) (ht : t ≤ T) :
      runValue step U' ψ₀' X t =
        if t < T then embedFalse v₀ i₀ (runValue step U ψ₀ X t)
        else route (embedFalse v₀ i₀ (runValue step U ψ₀ X T)) := by
    induction t with
    | zero =>
      rcases Nat.eq_zero_or_pos T with rfl | h0 <;>
        simp [runValue, U', ψ₀', liftFalse_embedFalse, *]
    | succ t ih =>
      have ht' : t < T := by omega
      rw [runValue, ih ht'.le]
      simp only [ht', ite_true, hvo]
      by_cases hlt : t + 1 < T
      · simp only [hlt, ite_true, U', liftFalse_embedFalse, runValue]
      · obtain rfl : t + 1 = T := by omega
        simp [U', liftFalse_embedFalse, runValue]
  have hU_succ : U' (T + 1) = LinearIsometry.id := by simp [U', Nat.not_lt.mpr (Nat.le_succ T)]
  rw [runValue, hU_succ, hlt_run T le_rfl]
  simp only [lt_irrefl, ite_false, LinearIsometry.id_apply]
  exact indexRoute_measureProb_eq step v₀ i₀ read idx X hread (runValue step U ψ₀ X T) Pred

/-- Index-to-value `(T + 1)`-query simulation specialized to a permutation oracle `permStep π` on
two values `a₀, a₁` distinguished at `v₀ : V`. -/
theorem exists_sim_index_to_value_perm {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (π : α → Equiv.Perm V) (v₀ : V) (a₀ a₁ : α) (hne : π a₀ v₀ ≠ π a₁ v₀)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (T : ℕ) (idx : ι × V × W → ι) :
    ∃ (U' : ℕ → ValueState ι V (Bool × V × W × ι) →ₗᵢ[ℂ] ValueState ι V (Bool × V × W × ι))
      (ψ₀' : ValueState ι V (Bool × V × W × ι)) (out' : ι × V × Bool × V × W × ι → α),
      ‖ψ₀'‖ = ‖ψ₀‖ ∧
        ∀ (X : ι → α), (∀ i : ι, X i = a₀ ∨ X i = a₁) →
          ∀ (Pred : α → Prop) [DecidablePred Pred],
          measureProb (runValue (permStep π) U' ψ₀' X (T + 1))
              (univ.filter fun q => Pred (out' q)) =
            measureProb (runValue (permStep π) U ψ₀ X T)
              (univ.filter fun p => Pred (X (idx p))) := by
  classical
  let read : V → α := fun v => if v = π a₀ v₀ then a₀ else a₁
  obtain ⟨U', ψ₀', out', hnorm, hsim⟩ :=
    exists_sim_index_to_value (permStep π) v₀ read U ψ₀ T idx
  refine ⟨U', ψ₀', out', hnorm, fun X hX Pred _ => hsim X (fun i => ?_) Pred⟩
  have hket : permStep π (X i) (ket v₀) = ket (π (X i) v₀) := by
    ext v
    simp [permStep_apply, ket_apply, Equiv.symm_apply_eq]
  rw [hket, measureProb_ket]
  rcases hX i with hi | hi <;> simp [hi, read, hne.symm]

end IndexToValue

end Cslib.Quantum
