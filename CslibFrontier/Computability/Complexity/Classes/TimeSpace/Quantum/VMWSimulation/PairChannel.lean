/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract pair-of-paths quantum channel simulation

This module formalizes the abstract pair-of-paths channel simulator underlying the
van Melkebeek–Watson unbounded-error simulation of bounded-error quantum computation
[vanMelkebeekWatson2012], [FortnowRogers1999], [Watrous2003].

Maintaining two computational-basis configurations `(x, x')` on `q` qubits, a parity sign bit `σ`,
and an active/aborted flag (`PairState q`), every well-formed `ChannelOp` updates `(x, x', σ)` via
at most two fair coins: classical gates act deterministically on both paths, Hadamard gates branch
both paths with phase `(-1)^(x_t b + x'_t b')`, mid-circuit measurements and resets abort
cross-terms with `x_t ≠ x'_t`, and classically controlled Hadamards draw a balancing coin on the
`0`-branch so that every branching operation scales the tracked signed expectation matrix by `1 / 2`
uniformly.

## Main definitions

* `Cslib.Quantum.PairState`: active `(x, x', σ)` or aborted (`dead`) state of the pair-of-paths
  simulator on `q` qubits.
* `Cslib.Quantum.ChannelOp.isBranching`: whether a channel operation consumes a Hadamard branch
  factor of `1 / 2`.
* `Cslib.Quantum.fairCoin`, `Cslib.Quantum.fairCoinPair`: uniform fair coin and fair coin pair.
* `Cslib.Quantum.pairStepPMF`, `Cslib.Quantum.pairInit`, `Cslib.Quantum.pairRunPMF`: single-step
  and multi-step pair-of-paths transition kernels.
* `Cslib.Quantum.signedExpectMat`: signed expectation matrix
  `Pr[alive y y' false] - Pr[alive y y' true]`.
* `Cslib.Quantum.pairReadoutPMF`, `Cslib.Quantum.shiftBranchPMF`, `Cslib.Quantum.vmwAcceptPMF`:
  branch-0 readout, branch-1 threshold shift, and combined two-branch acceptance distribution.

## Main results

* `Cslib.Quantum.signedExpectMat_bind_pairStepPMF`, `Cslib.Quantum.signedExpectMat_pairRunPMF`:
  exact single-step and multi-step matrix invariants
  `signedExpectMat (pairRunPMF q ops (pairInit q)) = (2 ^ ops.branchCount)⁻¹ • evalDM q ops`.
* `Cslib.Quantum.vmwAcceptProb_eq`, `Cslib.Quantum.half_lt_vmwAcceptProb_iff`: exact acceptance
  bias identity `1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)` and
  strict-majority threshold preservation.

## Implementation notes

* The `PairState q` kernel is kept exact over `PMF` with `ℝ≥0∞` weights and transferred to
  `ℂ`-valued density matrices via `signedExpectMat`, avoiding amplitude rounding and ancilla qubits.
* `pairRunPMF` is defined as a left fold over `ops`, with `pairRunPMF_bind` capturing linearity in
  the initial distribution so the Word-RAM compiler correctness proof can compose single steps
  directly.

## References

* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999]
* [J. Watrous, *On the complexity of simulating space-bounded quantum computations*][Watrous2003]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Probability
open scoped ENNReal

/-! ### Pair-of-paths state space and transition kernel -/

/-- State of the pair-of-paths bias simulator on `q` qubits: either aborted (`dead`, contributing
zero acceptance bias) or active with two basis configurations `(x, x')` and parity sign `sign`
(`false` for `+1`, `true` for `-1`). -/
inductive PairState (q : ℕ) where
  /-- Aborted branch (will output a fresh fair coin, contributing zero bias). -/
  | dead
  /-- Active pair of computational-basis states with accumulated parity sign. -/
  | alive (x x' : Fin q → Bool) (sign : Bool)
  deriving DecidableEq

/-- `Fintype` instance for `PairState q`. -/
noncomputable instance (q : ℕ) : Fintype (PairState q) :=
  Fintype.ofEquiv (Option ((Fin q → Bool) × (Fin q → Bool) × Bool))
    { toFun
        | none => .dead
        | some (x, x', σ) => .alive x x' σ
      invFun
        | .dead => none
        | .alive x x' σ => some (x, x', σ)
      left_inv := fun o => by rcases o with _ | ⟨x, x', σ⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Whether a `ChannelOp` performs a Hadamard branch (`hadamard` or `condHadamard`). -/
@[expose] def ChannelOp.isBranching : ChannelOp → Bool
  | .hadamard _ | .condHadamard _ _ => true
  | _ => false

private theorem ChannelOp.branchCount_cons (op : ChannelOp) (ops : List ChannelOp) :
    ChannelOp.branchCount (op :: ops) =
      ChannelOp.branchCount ops + if op.isBranching then 1 else 0 := by
  cases op <;> simp [ChannelOp.branchCount, ChannelOp.isBranching]

/-- Uniform fair coin distribution on `Bool`. -/
@[expose] noncomputable def fairCoin : PMF Bool :=
  PMF.uniformOfFintype Bool

/-- Uniform pair of fair coins on `Bool × Bool`. -/
@[expose] noncomputable def fairCoinPair : PMF (Bool × Bool) :=
  PMF.uniformOfFintype (Bool × Bool)

private theorem fairCoin_apply (b : Bool) : fairCoin b = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairCoin]

private theorem fairCoinPair_apply (p : Bool × Bool) : fairCoinPair p = (4 : ℝ≥0∞)⁻¹ := by
  simp [fairCoinPair]

/-- Drawing two independent `fairCoin`s is equivalent to drawing from `fairCoinPair`. -/
theorem fairCoin_bind_fairCoin {α : Type*} (f : Bool → Bool → α) :
    (fairCoin.bind fun b => fairCoin.map fun b' => f b b') =
      fairCoinPair.map fun bb => f bb.1 bb.2 := by
  ext a
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, fairCoin_apply, fairCoinPair_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  simp only [mul_add, mul_ite, mul_zero, h4]

/-- Single-step pair-of-paths transition kernel for `op : ChannelOp` on `q` qubits. -/
@[expose] noncomputable def pairStepPMF (q : ℕ) (op : ChannelOp) :
    PairState q → PMF (PairState q)
  | .dead => PMF.pure .dead
  | .alive x x' σ =>
    match op with
    | .hadamard t =>
      if ht : t < q then
        fairCoinPair.map fun bb =>
          .alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
            (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))
      else PMF.pure (.alive x x' σ)
    | .not t =>
      if ht : t < q then
        PMF.pure (.alive (Function.update x ⟨t, ht⟩ (!(x ⟨t, ht⟩)))
          (Function.update x' ⟨t, ht⟩ (!(x' ⟨t, ht⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .cnot c t =>
      if h : c < q ∧ t < q then
        PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (x ⟨t, h.2⟩ ^^ x ⟨c, h.1⟩))
          (Function.update x' ⟨t, h.2⟩ (x' ⟨t, h.2⟩ ^^ x' ⟨c, h.1⟩)) σ)
      else PMF.pure (.alive x x' σ)
    | .toffoli c₁ c₂ t =>
      if h : c₁ < q ∧ c₂ < q ∧ t < q then
        let ⟨hc₁, hc₂, ht⟩ := h
        PMF.pure (.alive
          (Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc₁⟩ && x ⟨c₂, hc₂⟩)))
          (Function.update x' ⟨t, ht⟩ (x' ⟨t, ht⟩ ^^ (x' ⟨c₁, hc₁⟩ && x' ⟨c₂, hc₂⟩))) σ)
      else PMF.pure (.alive x x' σ)
    | .measure t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then PMF.pure (.alive x x' σ) else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .reset t =>
      if ht : t < q then
        if x ⟨t, ht⟩ = x' ⟨t, ht⟩ then
          PMF.pure (.alive (Function.update x ⟨t, ht⟩ false)
            (Function.update x' ⟨t, ht⟩ false) σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condNot c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            PMF.pure (.alive (Function.update x ⟨t, h.2⟩ (!(x ⟨t, h.2⟩)))
              (Function.update x' ⟨t, h.2⟩ (!(x' ⟨t, h.2⟩))) σ)
          else PMF.pure (.alive x x' σ)
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)
    | .condHadamard c t =>
      if h : c < q ∧ t < q then
        if x ⟨c, h.1⟩ = x' ⟨c, h.1⟩ then
          if x ⟨c, h.1⟩ then
            fairCoinPair.map fun bb =>
              .alive (Function.update x ⟨t, h.2⟩ bb.1) (Function.update x' ⟨t, h.2⟩ bb.2)
                (σ ^^ (x ⟨t, h.2⟩ && bb.1) ^^ (x' ⟨t, h.2⟩ && bb.2))
          else
            fairCoin.map fun b => if b then .dead else .alive x x' σ
        else PMF.pure .dead
      else PMF.pure (.alive x x' σ)

/-- Initial point-mass pair state `(|0^q⟩, |0^q⟩, +1)`. -/
@[expose] noncomputable def pairInit (q : ℕ) : PMF (PairState q) :=
  PMF.pure (.alive (inputState q []) (inputState q []) false)

/-- Run a sequence of `ChannelOp`s through the pair-of-paths kernel. -/
@[expose] noncomputable def pairRunPMF (q : ℕ) (ops : List ChannelOp)
    (μ : PMF (PairState q)) : PMF (PairState q) :=
  ops.foldl (fun ν op => ν.bind (pairStepPMF q op)) μ

@[simp] theorem pairRunPMF_nil (q : ℕ) (μ : PMF (PairState q)) :
    pairRunPMF q [] μ = μ := rfl

@[simp] theorem pairRunPMF_cons (q : ℕ) (op : ChannelOp) (ops : List ChannelOp)
    (μ : PMF (PairState q)) :
    pairRunPMF q (op :: ops) μ = pairRunPMF q ops (μ.bind (pairStepPMF q op)) := rfl

/-- Linearity of `pairRunPMF` in the initial distribution. -/
theorem pairRunPMF_bind (q : ℕ) (ops : List ChannelOp) (μ : PMF (PairState q)) :
    μ.bind (fun s => pairRunPMF q ops (PMF.pure s)) = pairRunPMF q ops μ := by
  induction ops generalizing μ with
  | nil => simp
  | cons op ops ih =>
    simp only [pairRunPMF_cons, PMF.pure_bind]
    rw [← ih (μ.bind (pairStepPMF q op)), PMF.bind_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun s _ => (ih _).symm

/-- Signed expectation matrix of a `PairState q` distribution: entry `(y, y')` is
`Pr[alive y y' false] - Pr[alive y y' true]`. -/
@[expose] noncomputable def signedExpectMat {q : ℕ} (μ : PMF (PairState q)) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun y y' =>
    ((μ (.alive y y' false)).toReal : ℂ) - ((μ (.alive y y' true)).toReal : ℂ)

/-! ### Signed expectation matrix invariants -/

section SignedExpect

variable {q : ℕ}

private theorem signedExpectMat_pairInit (q : ℕ) :
    signedExpectMat (pairInit q) = pureState (ket (inputState q [])) := by
  ext y y'
  simp only [signedExpectMat, of_apply, pairInit, PMF.pure_apply, pureState_apply, ket_apply]
  by_cases hy : y = inputState q [] <;> by_cases hy' : y' = inputState q [] <;>
    simp [hy, hy']

private theorem sum_pairState (f : PairState q → ℝ) :
    ∑ st : PairState q, f st =
      f .dead + ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        (f (.alive x x' false) + f (.alive x x' true)) := by
  let e : Option ((Fin q → Bool) × (Fin q → Bool) × Bool) ≃ PairState q :=
    { toFun
        | none => .dead
        | some (x, x', σ) => .alive x x' σ
      invFun
        | .dead => none
        | .alive x x' σ => some (x, x', σ)
      left_inv := fun o => by rcases o with _ | ⟨x, x', σ⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_option, e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

private theorem projBitMat_mul_mul_projBitMat {t : ℕ} (ht : t < q) (b : Bool)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q t b * M * (projBitMat q t b)ᴴ) y y' =
      if y ⟨t, ht⟩ = b ∧ y' ⟨t, ht⟩ = b then M y y' else 0 := by
  rw [projBitMat_conjTranspose]
  simp only [projBitMat, diagonal_mul, mul_diagonal, ht, ↓reduceDIte]
  by_cases hy : y ⟨t, ht⟩ = b <;> by_cases hy' : y' ⟨t, ht⟩ = b <;> simp [hy, hy']

private theorem sum_update_pair (idx : Fin q) (y : Fin q → Bool)
    (g : (Fin q → Bool) → ℂ) (hzero : ∀ x, ¬(∀ j, j ≠ idx → y j = x j) → g x = 0) :
    ∑ x : Fin q → Bool, g x = ∑ a : Bool, g (Function.update y idx a) := by
  let S : Finset (Fin q → Bool) := {Function.update y idx false, Function.update y idx true}
  have hmem_iff (x : Fin q → Bool) : x ∈ S ↔ ∀ j, j ≠ idx → y j = x j := by
    constructor
    · intro hx j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Function.update_of_ne hj]
    · intro hx
      have hxeq : x = Function.update y idx (x idx) := by
        funext j
        by_cases hj : j = idx
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hx j hj]
      cases hxi : x idx
      · rw [hxeq, hxi]
        exact Finset.mem_insert_self _ _
      · rw [hxeq, hxi]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hsub : ∑ x : Fin q → Bool, g x = ∑ x ∈ S, g x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hnot => ?_
    exact hzero x (mt (hmem_iff x).mpr hnot)
  have hne : Function.update y idx false ≠ Function.update y idx true := fun h => by
    have hidx := congrFun h idx
    simp at hidx
  rw [hsub, Finset.sum_pair hne, Fintype.sum_bool, add_comm]

private theorem signedExpectMat_bind_apply (μ : PMF (PairState q))
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        (((μ (.alive x x' false)).toReal *
            ((K (.alive x x' false) (.alive y y' false)).toReal -
             (K (.alive x x' false) (.alive y y' true)).toReal) +
          (μ (.alive x x' true)).toReal *
            ((K (.alive x x' true) (.alive y y' false)).toReal -
             (K (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ) := by
  simp only [signedExpectMat, of_apply]
  rw [Cslib.Probability.PMF.bind_apply_toReal, Cslib.Probability.PMF.bind_apply_toReal,
    sum_pairState, sum_pairState]
  simp only [hdead, PMF.pure_apply, reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
    zero_add]
  norm_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

private theorem gateMat_of_involution {g : GateCode}
    {f : (Fin q → Bool) → (Fin q → Bool)}
    (hf : ∀ x, (Circuit.run (Circuit.ofCodes q [g]) x) = ket (f x))
    (hfinv : ∀ x, f (f x) = x) (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (y y' : Fin q → Bool) :
    ((Circuit.matrix (Circuit.ofCodes q [g])).val * M *
      (Circuit.matrix (Circuit.ofCodes q [g])).valᴴ) y y' = M (f y) (f y') := by
  have hcol (a b : Fin q → Bool) :
      (Circuit.matrix (Circuit.ofCodes q [g])).val a b = if a = f b then 1 else 0 := by
    have h1 := congrArg (fun v : Qubits q => v.ofLp a) (hf b)
    simpa only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      h1
  simp only [Matrix.mul_apply, conjTranspose_apply, hcol]
  have h1 : ∀ a : Fin q → Bool,
      (∑ x : Fin q → Bool, (if y = f x then (1 : ℂ) else 0) * M x a) = M (f y) a := by
    intro a
    rw [Finset.sum_eq_single (f y)]
    · simp [hfinv]
    · intro x _ hne
      have hne' : y ≠ f x := fun h => hne (by rw [h, hfinv])
      simp [hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_eq_single (f y')]
  · simp [hfinv]
  · intro a _ hne
    have hne' : y' ≠ f a := fun h => hne (by rw [h, hfinv])
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem signedExpectMat_bind_perm (μ : PMF (PairState q))
    {f : (Fin q → Bool) → (Fin q → Bool)} (hfinv : ∀ x, f (f x) = x)
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (halive : ∀ x x' σ, K (.alive x x' σ) = PMF.pure (.alive (f x) (f x') σ))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' = signedExpectMat μ (f y) (f y') := by
  rw [signedExpectMat_bind_apply μ K hdead y y']
  rw [Finset.sum_eq_single (f y)]
  · rw [Finset.sum_eq_single (f y')]
    · simp only [halive, hfinv, PMF.pure_apply, PairState.alive.injEq, true_and, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero,
        sub_zero, zero_sub, mul_one, mul_neg, signedExpectMat, of_apply]
      push_cast
      ring
    · intro x' _ hne
      have hfx : y' ≠ f x' := fun h => hne (by rw [h, hfinv])
      simp [halive, PMF.pure_apply, hfx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hne
    have hfx : y ≠ f x := fun h => hne (by rw [h, hfinv])
    refine Finset.sum_eq_zero fun x' _ => ?_
    simp [halive, PMF.pure_apply, hfx]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem gateMat_hadamard_apply {t : ℕ} (ht : t < q) (y x : Fin q → Bool) :
    (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val y x =
      if ∀ j, j ≠ ⟨t, ht⟩ → y j = x j then
        (if x ⟨t, ht⟩ && y ⟨t, ht⟩ then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  -- Evaluate the 1-gate Hadamard circuit on basis vector `|x⟩`.
  have hpg : GateCode.toPlacedGate? q ⟨true, t, []⟩ =
      some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
    simp [GateCode.toPlacedGate?, ht]
  have hrun : Circuit.run (Circuit.ofCodes q [⟨true, t, []⟩]) x =
      ∑ c : Bool, ((if x ⟨t, ht⟩ && c then (-1 : ℂ) else 1) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (Function.update x ⟨t, ht⟩ c) := by
    simpa only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons, Circuit.eval_nil] using
      GateCode.eval_toPlacedGate_hadamard_ket hpg ht x
  have heq := congrArg (fun v : Qubits q => v.ofLp y) hrun
  have hlhs : (Circuit.run (Circuit.ofCodes q [⟨true, t, []⟩]) x).ofLp y =
      (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val y x := by
    simp only [Circuit.run, Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs] at heq
  rw [heq]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  -- Collapse the `c : Bool` sum depending on whether `y` and `x` agree away from `t`.
  by_cases hall : ∀ j, j ≠ ⟨t, ht⟩ → y j = x j
  · rw [ite_eq_left hall]
    rw [Finset.sum_eq_single (y ⟨t, ht⟩)]
    · have hy : Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩) = y := by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hall j hj]
      rw [hy]
      simp
    · intro c _ hne
      have hy : y ≠ Function.update x ⟨t, ht⟩ c := fun h => by
        have hidx := congrFun h ⟨t, ht⟩
        simp only [Function.update_self] at hidx
        exact hne hidx.symm
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hy : y ≠ Function.update x ⟨t, ht⟩ c := fun h => hall fun j hj => by
      have hidx := congrFun h j
      simpa [Function.update_of_ne hj] using hidx
    simp [hy]

private theorem hadamard_conj_apply {t : ℕ} (ht : t < q)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    ((Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val * M *
      (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).valᴴ) y y' =
      (1 / 2 : ℂ) * ∑ a : Bool, ∑ a' : Bool,
        (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  -- Restrict the left matrix product to the two basis vectors differing from `y` only at `t`.
  have hinner (x' : Fin q → Bool) :
      (∑ x : Fin q → Bool,
          (Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val y x * M x x') =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ a : Bool,
          (if a && y ⟨t, ht⟩ then (-1 : ℂ) else 1) * M (Function.update y ⟨t, ht⟩ a) x' := by
    rw [sum_update_pair ⟨t, ht⟩ y _ fun x hx => by
      rw [gateMat_hadamard_apply ht, ite_eq_right hx, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : ∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [gateMat_hadamard_apply ht, ite_eq_left ha, Function.update_self]
    ring
  simp only [Matrix.mul_apply, conjTranspose_apply]
  simp_rw [hinner]
  -- Restrict the right matrix product similarly and combine the `1 / √2` phase factors.
  rw [sum_update_pair ⟨t, ht⟩ y' _ fun x' hx' => by
    rw [gateMat_hadamard_apply ht, ite_eq_right hx', star_zero, mul_zero]]
  have hstep :
      (∑ a' : Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ a : Bool,
          (if a && y ⟨t, ht⟩ then (-1 : ℂ) else 1) *
            M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a')) *
        star ((Circuit.matrix (Circuit.ofCodes q [⟨true, t, []⟩])).val y'
          (Function.update y' ⟨t, ht⟩ a'))) =
      (1 / 2 : ℂ) * ∑ a' : Bool, ∑ a : Bool,
        (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have ha' : ∀ j, j ≠ ⟨t, ht⟩ → y' j = Function.update y' ⟨t, ht⟩ a' j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [gateMat_hadamard_apply ht, ite_eq_left ha', Function.update_self, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    set v := M (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a')
    cases a <;> cases a' <;> cases y ⟨t, ht⟩ <;> cases y' ⟨t, ht⟩ <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, map_one, map_neg, one_mul, neg_mul] <;>
      first | linear_combination v * hsqrt | linear_combination -v * hsqrt
  rw [hstep, Finset.sum_comm]

private theorem pairStepPMF_hadamard_apply {t : ℕ} (ht : t < q)
    (x x' y y' : Fin q → Bool) (σ τ : Bool) :
    ((fairCoinPair.map fun bb =>
      PairState.alive (Function.update x ⟨t, ht⟩ bb.1) (Function.update x' ⟨t, ht⟩ bb.2)
        (σ ^^ (x ⟨t, ht⟩ && bb.1) ^^ (x' ⟨t, ht⟩ && bb.2))) (.alive y y' τ)).toReal =
      if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
         ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)
      then (1 / 4 : ℝ) else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun bb _ => by
    split_ifs <;> simp [fairCoinPair_apply]]
  by_cases hcond : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
      ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)
  · rw [ite_eq_left hcond]
    obtain ⟨hy_eq, hy'_eq, hσ_eq⟩ := hcond
    rw [Finset.sum_eq_single (y ⟨t, ht⟩, y' ⟨t, ht⟩)]
    · have hupd : ∀ u v : Fin q → Bool, (∀ j, j ≠ ⟨t, ht⟩ → v j = u j) →
          Function.update u ⟨t, ht⟩ (v ⟨t, ht⟩) = v := fun u v hv => by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hv j hj]
      have heq : PairState.alive y y' τ =
          PairState.alive (Function.update x ⟨t, ht⟩ (y ⟨t, ht⟩))
            (Function.update x' ⟨t, ht⟩ (y' ⟨t, ht⟩))
            (σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) := by
        rw [hupd x y hy_eq, hupd x' y' hy'_eq, hσ_eq]
      rw [ite_eq_left heq, fairCoinPair_apply]
      norm_num
    · intro bb _ hne
      rw [ite_eq_right]
      · simp
      · intro heq
        simp only [PairState.alive.injEq] at heq
        obtain ⟨hx_eq, hx'_eq, _⟩ := heq
        have h1 := congrFun hx_eq ⟨t, ht⟩
        have h2 := congrFun hx'_eq ⟨t, ht⟩
        simp only [Function.update_self] at h1 h2
        exact hne (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun bb _ => ?_
    rw [ite_eq_right]
    · simp
    · intro heq
      simp only [PairState.alive.injEq] at heq
      obtain ⟨hx_eq, hx'_eq, hσ_eq⟩ := heq
      have h1 : ∀ j, j ≠ ⟨t, ht⟩ → y j = x j := fun j hj => by
        simpa [Function.update_of_ne hj] using congrFun hx_eq j
      have h2 : ∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j := fun j hj => by
        simpa [Function.update_of_ne hj] using congrFun hx'_eq j
      have hb1 : y ⟨t, ht⟩ = bb.1 := by simpa using congrFun hx_eq ⟨t, ht⟩
      have hb2 : y' ⟨t, ht⟩ = bb.2 := by simpa using congrFun hx'_eq ⟨t, ht⟩
      exact hcond ⟨h1, h2, by
        rw [hb1, hb2]
        exact hσ_eq.symm⟩

private theorem signedExpectMat_hadamard_core {t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    (∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
      (((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (ChannelOp.applyDM q (.hadamard t) (signedExpectMat μ)) y y' := by
  -- Simplify each `(x, x')` summand via the Hadamard transition formula.
  have hterm (x x' : Fin q → Bool) :
      ((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.hadamard t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) =
      if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
        (1 / 4 : ℝ) * (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then -1 else 1) *
          ((μ (.alive x x' false)).toReal - (μ (.alive x x' true)).toReal)
      else 0 := by
    simp only [pairStepPMF, ht, ↓reduceDIte, pairStepPMF_hadamard_apply ht]
    by_cases hxy : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j)
    · rw [ite_eq_left hxy]
      have ha (σ τ : Bool) :
          ((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
            ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)) ↔
          ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ) :=
        ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hxy.1, hxy.2, h⟩⟩
      simp_rw [ha]
      cases (x ⟨t, ht⟩ && y ⟨t, ht⟩) <;> cases (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) <;> simp <;> ring
    · rw [ite_eq_right hxy]
      have hno (σ τ : Bool) : ¬((∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧
          (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) ∧
          ((σ ^^ (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩)) = τ)) :=
        fun ⟨h1, h2, _⟩ => hxy ⟨h1, h2⟩
      rw [ite_eq_right (hno _ _), ite_eq_right (hno _ _), ite_eq_right (hno _ _),
        ite_eq_right (hno _ _)]
      ring
  simp_rw [hterm]
  rw [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    hadamard_conj_apply ht]
  -- Push the `ℝ → ℂ` coercion inside the indicator and recognize `signedExpectMat μ x x'`.
  have hcast :
      (∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        ((if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
            (1 / 4 : ℝ) *
              (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then -1 else 1) *
              ((μ (.alive x x' false)).toReal - (μ (.alive x x' true)).toReal)
          else 0 : ℝ) : ℂ)) =
      ∑ x : Fin q → Bool, ∑ x' : Fin q → Bool,
        if (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
          (1 / 4 : ℂ) *
            (if (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
            signedExpectMat μ x x'
        else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases h1 : (∀ j, j ≠ ⟨t, ht⟩ → y j = x j) ∧ (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j)
    · rw [ite_eq_left h1, ite_eq_left h1]
      simp only [signedExpectMat, of_apply]
      cases (x ⟨t, ht⟩ && y ⟨t, ht⟩) ^^ (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
    · rw [ite_eq_right h1, ite_eq_right h1, Complex.ofReal_zero]
  rw [hcast]
  -- Collapse the sums over `x` and `x'` to their 2-element fibers at coordinate `t`.
  rw [sum_update_pair ⟨t, ht⟩ y _ fun x hx => Finset.sum_eq_zero fun x' _ =>
    ite_eq_right fun h => hx h.1]
  have hinner_col (a : Bool) :
      (∑ x' : Fin q → Bool,
        if (∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j) ∧
           (∀ j, j ≠ ⟨t, ht⟩ → y' j = x' j) then
          (1 / 4 : ℂ) *
            (if (Function.update y ⟨t, ht⟩ a ⟨t, ht⟩ && y ⟨t, ht⟩) ^^
                (x' ⟨t, ht⟩ && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
            signedExpectMat μ (Function.update y ⟨t, ht⟩ a) x'
        else 0) =
      ∑ a' : Bool,
        (1 / 4 : ℂ) * (if (a && y ⟨t, ht⟩) ^^ (a' && y' ⟨t, ht⟩) then (-1 : ℂ) else 1) *
          signedExpectMat μ (Function.update y ⟨t, ht⟩ a) (Function.update y' ⟨t, ht⟩ a') := by
    rw [sum_update_pair ⟨t, ht⟩ y' _ fun x' hx' => ite_eq_right fun h => hx' h.2]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have ha : ∀ j, j ≠ ⟨t, ht⟩ → y j = Function.update y ⟨t, ht⟩ a j := fun j hj => by
      simp [Function.update_of_ne hj]
    have ha' : ∀ j, j ≠ ⟨t, ht⟩ → y' j = Function.update y' ⟨t, ht⟩ a' j := fun j hj => by
      simp [Function.update_of_ne hj]
    rw [ite_eq_left ⟨ha, ha'⟩, Function.update_self, Function.update_self]
  simp_rw [hinner_col]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  ring

private theorem flipBit_involutive (i : Fin q) (x : Fin q → Bool) :
    Function.update (Function.update x i (!(x i))) i
      (!((Function.update x i (!(x i))) i)) = x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

private theorem reset_indicator_iff {i : Fin q} {z x : Fin q → Bool}
    (hz : z i = false) :
    (z = Function.update x i false ∧ x i = true) ↔ x = Function.update z i true := by
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [h2]
    · have hidx := congrFun h1 j
      simpa [Function.update_of_ne hj] using hidx.symm
  · rintro rfl
    refine ⟨?_, by simp⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hz]
    · simp [Function.update_of_ne hj]

private theorem projBitMat_mul_conj_apply {c : ℕ} (hc : c < q) (b : Bool)
    (U ρ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (y y' : Fin q → Bool) :
    (projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ) y y' =
      if y ⟨c, hc⟩ = b ∧ y' ⟨c, hc⟩ = b then (U * ρ * Uᴴ) y y' else 0 := by
  have hassoc :
      projBitMat q c b * U * ρ * (projBitMat q c b * U)ᴴ =
        projBitMat q c b * (U * ρ * Uᴴ) * (projBitMat q c b)ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, projBitMat_mul_mul_projBitMat hc]

private theorem signedExpectMat_bind_ctrlNot {t : ℕ} (ht : t < q) (cs : List ℕ)
    (hwf : GateCode.WellFormed q ⟨false, t, cs⟩) (μ : PMF (PairState q))
    (K : PairState q → PMF (PairState q)) (hdead : K .dead = PMF.pure .dead)
    (f : (Fin q → Bool) → (Fin q → Bool))
    (hf : ∀ x, f x = Function.update x ⟨t, ht⟩
      (x ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false))
    (hfinv : ∀ x, f (f x) = x)
    (halive : ∀ x x' σ, K (.alive x x' σ) = PMF.pure (.alive (f x) (f x') σ))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      ((Circuit.matrix (Circuit.ofCodes q [⟨false, t, cs⟩])).val * signedExpectMat μ *
        (Circuit.matrix (Circuit.ofCodes q [⟨false, t, cs⟩])).valᴴ) y y' := by
  have hrun : ∀ x, Circuit.run (Circuit.ofCodes q [⟨false, t, cs⟩]) x = ket (f x) := fun x => by
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
    simpa only [Circuit.run, Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hpg,
      Circuit.eval_cons, Circuit.eval_nil, hf] using GateCode.eval_toPlacedGate_ket hpg ht x
  rw [gateMat_of_involution hrun hfinv]
  exact signedExpectMat_bind_perm μ hfinv K hdead halive y y'

private theorem signedExpectMat_bind_controlled (i : Fin q) (μ : PMF (PairState q))
    (K K₀ K₁ : PairState q → PMF (PairState q))
    (hdead : K .dead = PMF.pure .dead) (hdead0 : K₀ .dead = PMF.pure .dead)
    (hdead1 : K₁ .dead = PMF.pure .dead)
    (hsplit : ∀ x x' σ, K (.alive x x' σ) =
      if x i = x' i then if x i = true then K₁ (.alive x x' σ) else K₀ (.alive x x' σ)
      else PMF.pure .dead)
    (hpres0 : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
      K₀ (.alive x x' σ) (.alive y y' τ) = 0)
    (hpres1 : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
      K₁ (.alive x x' σ) (.alive y y' τ) = 0)
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind K) y y' =
      (if y i = false ∧ y' i = false then signedExpectMat (μ.bind K₀) y y' else 0) +
      (if y i = true ∧ y' i = true then signedExpectMat (μ.bind K₁) y y' else 0) := by
  rw [signedExpectMat_bind_apply μ K hdead y y']
  -- On matching output blocks `y i = y' i = b`, `K` agrees with `K_b` on all contributing terms.
  have hmatch (b : Bool) (Kb : PairState q → PMF (PairState q))
      (hdb : Kb .dead = PMF.pure .dead)
      (hpb : ∀ x x' y y' σ τ, (y i ≠ x i ∨ y' i ≠ x' i) →
        Kb (.alive x x' σ) (.alive y y' τ) = 0)
      (hy : y i = b) (hy' : y' i = b)
      (heq : ∀ x x' σ, x i = b → x' i = b → K (.alive x x' σ) = Kb (.alive x x' σ)) :
      (∑ x, ∑ x', (((μ (.alive x x' false)).toReal *
          ((K (.alive x x' false) (.alive y y' false)).toReal -
           (K (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((K (.alive x x' true) (.alive y y' false)).toReal -
           (K (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ)) =
      signedExpectMat (μ.bind Kb) y y' := by
    rw [signedExpectMat_bind_apply μ Kb hdb y y']
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases hx : x i = b ∧ x' i = b
    · rw [heq x x' false hx.1 hx.2, heq x x' true hx.1 hx.2]
    · have hne : y i ≠ x i ∨ y' i ≠ x' i := by
        rw [hy, hy']
        exact not_and_or.mp fun ⟨h1, h2⟩ => hx ⟨h1.symm, h2.symm⟩
      have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
        rw [hsplit]
        split_ifs with h1 h2
        · exact hpres1 x x' y y' σ τ hne
        · exact hpres0 x x' y y' σ τ hne
        · simp [PMF.pure_apply]
      simp [hKzero, hpb x x' y y' _ _ hne]
  -- Case split on the control qubit bits `(y i, y' i)`.
  cases hy : y i <;> cases hy' : y' i
  · simp only [↓reduceIte, Bool.false_eq_true, and_self, add_zero]
    exact hmatch false K₀ hdead0 hpres0 hy hy' fun x x' σ h1 h2 => by
      simp [hsplit, h1, h2]
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
    have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
      rw [hsplit]
      split_ifs with h1 h2
      · exact hpres1 x x' y y' σ τ (Or.inl (by
          rw [hy, h2]
          decide))
      · exact hpres0 x x' y y' σ τ (Or.inr (by
          rw [hy', ← h1]
          exact Ne.symm h2))
      · simp [PMF.pure_apply]
    simp [hKzero]
  · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => ?_
    have hKzero : ∀ σ τ, K (.alive x x' σ) (.alive y y' τ) = 0 := fun σ τ => by
      rw [hsplit]
      split_ifs with h1 h2
      · exact hpres1 x x' y y' σ τ (Or.inr (by
          rw [hy', ← h1, h2]
          decide))
      · exact hpres0 x x' y y' σ τ (Or.inl (by
          rw [hy]
          exact Ne.symm h2))
      · simp [PMF.pure_apply]
    simp [hKzero]
  · simp only [Bool.true_eq_false, and_self, ↓reduceIte, zero_add]
    exact hmatch true K₁ hdead1 hpres1 hy hy' fun x x' σ h1 h2 => by
      simp [hsplit, h1, h2]

private noncomputable def coinKillPMF : PairState q → PMF (PairState q)
  | .dead => PMF.pure .dead
  | .alive x x' σ => fairCoin.map fun b => if b then .dead else .alive x x' σ

private theorem signedExpectMat_bind_coinKill (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind coinKillPMF) y y' = (1 / 2 : ℂ) * signedExpectMat μ y y' := by
  have hcoin (x x' : Fin q → Bool) (σ τ : Bool) :
      (coinKillPMF (.alive x x' σ) (.alive y y' τ)).toReal =
        if x = y ∧ x' = y' ∧ σ = τ then (1 / 2 : ℝ) else 0 := by
    change ((fairCoin.map fun b => if b then PairState.dead else .alive x x' σ)
      (.alive y y' τ)).toReal = _
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, reduceCtorEq, Bool.false_eq_true, PairState.alive.injEq, zero_add]
    by_cases h : x = y ∧ x' = y' ∧ σ = τ
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte, fairCoin_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    · rw [ite_eq_right h, ite_eq_right fun ⟨hx, hx', hσ⟩ => h ⟨hx.symm, hx'.symm, hσ.symm⟩]
      simp
  rw [signedExpectMat_bind_apply μ coinKillPMF rfl y y', Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single y']
    · simp only [hcoin, true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        sub_zero, zero_sub, signedExpectMat, of_apply]
      push_cast
      ring
    · intro x' _ hne
      simp [hcoin, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro x _ hne
    exact Finset.sum_eq_zero fun x' _ => by simp [hcoin, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem signedExpectMat_bind_reset {t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind (pairStepPMF q (.reset t))) y y' =
      (ChannelOp.applyDM q (.reset t) (signedExpectMat μ)) y y' := by
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM]
  rw [signedExpectMat_bind_apply μ (pairStepPMF q (.reset t)) rfl y y']
  -- Evaluate the Kraus `1 → 0` reset branch `(X_t P_{t=1}) ρ (X_t P_{t=1})†`.
  have hK1 :
      (flipBitMat q t * projBitMat q t true * signedExpectMat μ *
        (flipBitMat q t * projBitMat q t true)ᴴ) y y' =
        if y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false then
          signedExpectMat μ (Function.update y ⟨t, ht⟩ true) (Function.update y' ⟨t, ht⟩ true)
        else 0 := by
    have hfp (a b : Fin q → Bool) :
        (flipBitMat q t * projBitMat q t true) a b =
          if a = Function.update b ⟨t, ht⟩ false ∧ b ⟨t, ht⟩ = true then 1 else 0 := by
      simp only [flipBitMat, projBitMat, ht, ↓reduceDIte, mul_diagonal, of_apply]
      by_cases hb : b ⟨t, ht⟩ = true <;> simp [hb]
    simp only [Matrix.mul_apply, conjTranspose_apply, hfp]
    by_cases hy : y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false
    · simp only [hy, and_self, ↓reduceIte, reset_indicator_iff hy.1, reset_indicator_iff hy.2,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, apply_ite, star_one,
        star_zero, mul_one, mul_zero]
    · rw [ite_eq_right hy]
      have hno : ∀ {z w : Fin q → Bool}, z ⟨t, ht⟩ ≠ false →
          ¬(z = Function.update w ⟨t, ht⟩ false ∧ w ⟨t, ht⟩ = true) :=
        fun hz ⟨h1, _⟩ => by simpa [hz] using congrFun h1 ⟨t, ht⟩
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hy1 : y ⟨t, ht⟩ = false
      · simp [hno (fun h => hy ⟨hy1, h⟩)]
      · simp [hno hy1]
  simp only [Matrix.add_apply, projBitMat_mul_mul_projBitMat ht, hK1]
  -- Characterize the preimages `(x, x')` that reset onto `(y, y')`.
  have hpre (x x' : Fin q → Bool) :
      (x ⟨t, ht⟩ = x' ⟨t, ht⟩ ∧
        y = Function.update x ⟨t, ht⟩ false ∧ y' = Function.update x' ⟨t, ht⟩ false) ↔
      (y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false) ∧
        ((x = y ∧ x' = y') ∨
         (x = Function.update y ⟨t, ht⟩ true ∧ x' = Function.update y' ⟨t, ht⟩ true)) := by
    constructor
    · rintro ⟨hxeq, rfl, rfl⟩
      refine ⟨by simp, ?_⟩
      cases hxt : x ⟨t, ht⟩
      · left
        exact ⟨by simp [hxt], by simp [← hxeq, hxt]⟩
      · right
        exact ⟨by rw [Function.update_idem, Function.update_eq_self_iff.mpr hxt.symm],
          by rw [Function.update_idem, Function.update_eq_self_iff.mpr (hxt.symm.trans hxeq)]⟩
    · rintro ⟨⟨hy1, hy2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hy1.trans hy2.symm, (Function.update_eq_self_iff.mpr hy1.symm).symm,
          (Function.update_eq_self_iff.mpr hy2.symm).symm⟩
      · exact ⟨by simp, by rw [Function.update_idem, Function.update_eq_self_iff.mpr hy1.symm],
          by rw [Function.update_idem, Function.update_eq_self_iff.mpr hy2.symm]⟩
  -- Collapse the `(x, x')` sum to the two surviving preimages when `y_t = y'_t = 0`.
  have hterm (x x' : Fin q → Bool) :
      (((μ (.alive x x' false)).toReal *
          ((pairStepPMF q (.reset t) (.alive x x' false) (.alive y y' false)).toReal -
           (pairStepPMF q (.reset t) (.alive x x' false) (.alive y y' true)).toReal) +
        (μ (.alive x x' true)).toReal *
          ((pairStepPMF q (.reset t) (.alive x x' true) (.alive y y' false)).toReal -
           (pairStepPMF q (.reset t) (.alive x x' true) (.alive y y' true)).toReal) : ℝ) : ℂ) =
      if (y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false) ∧
         ((x = y ∧ x' = y') ∨
          (x = Function.update y ⟨t, ht⟩ true ∧ x' = Function.update y' ⟨t, ht⟩ true))
      then signedExpectMat μ x x' else 0 := by
    simp only [pairStepPMF, ht, ↓reduceDIte, ← hpre x x']
    by_cases h : x ⟨t, ht⟩ = x' ⟨t, ht⟩ ∧
        y = Function.update x ⟨t, ht⟩ false ∧ y' = Function.update x' ⟨t, ht⟩ false
    · rw [ite_eq_left h]
      obtain ⟨hxeq, hy_eq, hy'_eq⟩ := h
      simp only [hxeq, ↓reduceIte, PMF.pure_apply, PairState.alive.injEq, hy_eq, hy'_eq, true_and,
        Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero,
        sub_zero, zero_sub, mul_one, mul_neg, signedExpectMat, of_apply]
      push_cast
      ring
    · rw [ite_eq_right h]
      by_cases h1 : x ⟨t, ht⟩ = x' ⟨t, ht⟩
      · rcases not_and_or.mp (fun h2 => h ⟨h1, h2⟩) with h2 | h2 <;>
          simp [h1, PMF.pure_apply, h2]
      · simp [h1, PMF.pure_apply]
  simp_rw [hterm]
  by_cases hy : y ⟨t, ht⟩ = false ∧ y' ⟨t, ht⟩ = false
  · simp only [hy, true_and, ↓reduceIte]
    set y1 := Function.update y ⟨t, ht⟩ true
    set y1' := Function.update y' ⟨t, ht⟩ true
    have hne : y ≠ y1 := fun h => by simpa [y1, hy.1] using congrFun h ⟨t, ht⟩
    have hsplit (x : Fin q → Bool) :
        (∑ x', if (x = y ∧ x' = y') ∨ (x = y1 ∧ x' = y1') then signedExpectMat μ x x' else 0) =
        (if x = y then signedExpectMat μ y y' else 0) +
        (if x = y1 then signedExpectMat μ y1 y1' else 0) := by
      by_cases hxy : x = y <;> by_cases hxy1 : x = y1 <;> simp_all [hne.symm]
    simp [hsplit, Finset.sum_add_distrib]
  · simp [hy]

private theorem signedExpectMat_bind_not {t : ℕ} (ht : t < q) (μ : PMF (PairState q))
    (y y' : Fin q → Bool) :
    signedExpectMat (μ.bind (pairStepPMF q (.not t))) y y' =
      (ChannelOp.applyDM q (.not t) (signedExpectMat μ)) y y' := by
  simp only [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM]
  exact signedExpectMat_bind_ctrlNot ht [] (by simp [GateCode.WellFormed, ht]) μ
    (pairStepPMF q (.not t)) rfl (fun x => Function.update x ⟨t, ht⟩ (!x ⟨t, ht⟩))
    (fun x => by simp) (flipBit_involutive ⟨t, ht⟩) (fun x x' σ => by simp [pairStepPMF, ht]) y y'

/-- **One-step pair-of-paths matrix invariant:** for every well-formed `ChannelOp` (unitary,
mid-circuit measurement, reset, or classically controlled gate), advancing `μ` by `pairStepPMF`
applies `op.applyDM q` to `signedExpectMat μ`, scaled by `1 / 2` on branching gates and `1`
otherwise. -/
theorem signedExpectMat_bind_pairStepPMF {op : ChannelOp} (hwf : op.WellFormed q)
    (μ : PMF (PairState q)) :
    signedExpectMat (μ.bind (pairStepPMF q op)) =
      (if op.isBranching then (1 / 2 : ℂ) else 1) • op.applyDM q (signedExpectMat μ) := by
  have hpure_pres (i : Fin q) (x x' y y' : Fin q → Bool) (σ τ : Bool)
      (hne : y i ≠ x i ∨ y' i ≠ x' i) :
      PMF.pure (PairState.alive x x' σ) (.alive y y' τ) = 0 := by
    rw [PMF.pure_apply, ite_eq_right]
    rintro ⟨rfl, rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have hxor_inv (i : Fin q) (g : (Fin q → Bool) → Bool)
      (hg : ∀ x b, g (Function.update x i b) = g x) (x : Fin q → Bool) :
      Function.update (Function.update x i (x i ^^ g x)) i
          (Function.update x i (x i ^^ g x) i ^^ g (Function.update x i (x i ^^ g x))) = x :=
    funext fun j => by by_cases hj : j = i <;> simp [hj, hg, Function.update_of_ne]
  ext y y'
  simp only [Matrix.smul_apply, smul_eq_mul, ChannelOp.applyDM, ChannelOp.toRealChannelStep,
    RealChannelStep.applyDM, ChannelOp.isBranching]
  -- Dispatch on the channel operation: unitaries, measurement/reset, and controlled ops.
  cases op with
  | hadamard t =>
    simp only [↓reduceIte]
    rw [signedExpectMat_bind_apply μ (pairStepPMF q (.hadamard t)) rfl y y']
    exact signedExpectMat_hadamard_core hwf μ y y'
  | not t =>
    simpa [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM] using
      signedExpectMat_bind_not hwf μ y y'
  | cnot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact signedExpectMat_bind_ctrlNot ht [c]
      (by simp [GateCode.WellFormed, hc, ht, hne.symm]) μ (pairStepPMF q (.cnot c t)) rfl
      (fun x => Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ x ⟨c, hc⟩))
      (fun x => by simp [List.getD_eq_getElem?_getD, hc])
      (hxor_inv ⟨t, ht⟩ (fun x => x ⟨c, hc⟩) fun x b => by
        simp [Function.update_of_ne (show (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ from
          fun h => hne (congrArg Fin.val h))])
      (fun x x' σ => by simp [pairStepPMF, hc, ht]) y y'
  | toffoli c₁ c₂ t =>
    obtain ⟨hc1, hc2, ht, h12, h1t, h2t⟩ := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact signedExpectMat_bind_ctrlNot ht [c₁, c₂]
      (by simp [GateCode.WellFormed, hc1, hc2, ht, h12, h1t.symm, h2t.symm]) μ
      (pairStepPMF q (.toffoli c₁ c₂ t)) rfl
      (fun x => Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ (x ⟨c₁, hc1⟩ && x ⟨c₂, hc2⟩)))
      (fun x => by simp [List.getD_eq_getElem?_getD, hc1, hc2])
      (hxor_inv ⟨t, ht⟩ (fun x => x ⟨c₁, hc1⟩ && x ⟨c₂, hc2⟩) fun x b => by
        simp [Function.update_of_ne (show (⟨c₁, hc1⟩ : Fin q) ≠ ⟨t, ht⟩ from
            fun h => h1t (congrArg Fin.val h)),
          Function.update_of_ne (show (⟨c₂, hc2⟩ : Fin q) ≠ ⟨t, ht⟩ from
            fun h => h2t (congrArg Fin.val h))])
      (fun x x' σ => by simp [pairStepPMF, hc1, hc2, ht]) y y'
  | measure t =>
    have ht : t < q := hwf
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Matrix.add_apply,
      projBitMat_mul_mul_projBitMat ht]
    simpa only [PMF.bind_pure] using signedExpectMat_bind_controlled ⟨t, ht⟩ μ
      (pairStepPMF q (.measure t)) PMF.pure PMF.pure rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, ht]) (hpure_pres ⟨t, ht⟩) (hpure_pres ⟨t, ht⟩) y y'
  | reset t =>
    simpa [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM] using
      signedExpectMat_bind_reset hwf μ y y'
  | condNot c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hnot := signedExpectMat_bind_not ht μ y y'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ChannelOp.applyDM,
      ChannelOp.toRealChannelStep, RealChannelStep.applyDM, Matrix.add_apply,
      projBitMat_mul_mul_projBitMat hc, projBitMat_mul_conj_apply hc] at hnot ⊢
    simpa only [PMF.bind_pure, hnot] using signedExpectMat_bind_controlled ⟨c, hc⟩ μ
      (pairStepPMF q (.condNot c t)) PMF.pure (pairStepPMF q (.not t)) rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, hc, ht]) (hpure_pres ⟨c, hc⟩)
      (fun x x' y y' σ τ hne => by
        simp only [pairStepPMF, ht, ↓reduceDIte, PMF.pure_apply, PairState.alive.injEq]
        exact ite_eq_right fun ⟨h1, h2, _⟩ => hne.elim
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h1 ⟨c, hc⟩))
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h2 ⟨c, hc⟩))) y y'
  | condHadamard c t =>
    obtain ⟨hc, ht, hne⟩ := hwf
    have hct : (⟨c, hc⟩ : Fin q) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
    have hH := (signedExpectMat_bind_apply μ (pairStepPMF q (.hadamard t)) rfl y y').trans
      (signedExpectMat_hadamard_core ht μ y y')
    simp only [↓reduceIte, ChannelOp.applyDM, ChannelOp.toRealChannelStep,
      RealChannelStep.applyDM, Matrix.add_apply, projBitMat_mul_mul_projBitMat hc,
      projBitMat_mul_conj_apply hc] at hH ⊢
    rw [signedExpectMat_bind_controlled ⟨c, hc⟩ μ (pairStepPMF q (.condHadamard c t))
      coinKillPMF (pairStepPMF q (.hadamard t)) rfl rfl rfl
      (fun x x' σ => by simp [pairStepPMF, hc, ht, coinKillPMF])
      (fun x x' y y' σ τ hne => by
        simp only [coinKillPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool, ↓reduceIte,
          reduceCtorEq, Bool.false_eq_true, PairState.alive.injEq, zero_add]
        exact ite_eq_right fun ⟨h1, h2, _⟩ =>
          hne.elim (fun h => h (congrFun h1 _)) (fun h => h (congrFun h2 _)))
      (fun x x' y y' σ τ hne => by
        simp only [pairStepPMF, ht, ↓reduceDIte, PMF.map_apply, tsum_fintype, PairState.alive.injEq]
        refine Finset.sum_eq_zero fun bb _ => ite_eq_right fun ⟨h1, h2, _⟩ => hne.elim
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h1 ⟨c, hc⟩))
          (fun h => h (by simpa [Function.update_of_ne hct] using congrFun h2 ⟨c, hc⟩))) y y',
      signedExpectMat_bind_coinKill μ y y', hH]
    split_ifs <;> ring

private theorem applyDM_smul (op : ChannelOp) (c : ℂ)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    op.applyDM q (c • M) = c • op.applyDM q M := by
  cases op <;> simp [ChannelOp.applyDM, ChannelOp.toRealChannelStep, RealChannelStep.applyDM,
    smul_add]

private theorem runDM_smul (ops : List ChannelOp) (c : ℂ)
    (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    ChannelOp.runDM q ops (c • M) = c • ChannelOp.runDM q ops M := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    rw [ChannelOp.runDM_cons, ChannelOp.runDM_cons, applyDM_smul, ih]

/-- **Multi-step pair-of-paths matrix invariant:** running `ops` from `pairInit q` produces a
signed expectation matrix equal to `evalDM q ops` divided by `2 ^ ops.branchCount`. -/
theorem signedExpectMat_pairRunPMF {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    signedExpectMat (pairRunPMF q ops (pairInit q)) =
      ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops := by
  have hgen : ∀ (ops : List ChannelOp) (_hwf : ∀ op ∈ ops, op.WellFormed q)
      (μ : PMF (PairState q)),
      signedExpectMat (pairRunPMF q ops μ) =
        ((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.runDM q ops (signedExpectMat μ) := by
    intro ops
    induction ops with
    | nil =>
      intro _ μ
      simp [ChannelOp.branchCount]
    | cons op ops ih =>
      intro hwf μ
      rw [pairRunPMF_cons, ChannelOp.runDM_cons,
        ih (fun op' h => hwf op' (List.mem_cons_of_mem _ h)),
        signedExpectMat_bind_pairStepPMF (hwf op List.mem_cons_self),
        ChannelOp.branchCount_cons, runDM_smul, smul_smul]
      congr 1
      cases op.isBranching <;> simp [pow_succ, mul_comm]
  rw [hgen ops hwf (pairInit q), signedExpectMat_pairInit]
  rfl

end SignedExpect

/-! ### Two-branch acceptance distribution and bias identity -/

/-- Branch-0 final readout of a `PairState q`: if active with matching registers and qubit `0`
equal to `1`, emit `!sign`; otherwise emit a fair coin. -/
@[expose] noncomputable def pairReadoutPMF (q : ℕ) : PairState q → PMF Bool
  | .dead => fairCoin
  | .alive x x' σ =>
    if x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true then PMF.pure (!σ) else fairCoin

/-- Branch-1 threshold-shift distribution for `h` branching operations: with probability
`2 ^ (-(h + 1))` emit `false`, otherwise emit a fair coin. -/
@[expose] noncomputable def shiftBranchPMF : ℕ → PMF Bool
  | 0 => fairCoin.bind fun b => if b then fairCoin else PMF.pure false
  | h + 1 => fairCoin.bind fun b => if b then fairCoin else shiftBranchPMF h

/-- Full two-branch van Melkebeek–Watson acceptance distribution for `ops` on `q` qubits. -/
@[expose] noncomputable def vmwAcceptPMF (q : ℕ) (ops : List ChannelOp) : PMF Bool :=
  fairCoin.bind fun branch =>
    if branch then shiftBranchPMF (ChannelOp.branchCount ops)
    else (pairRunPMF q ops (pairInit q)).bind (pairReadoutPMF q)

private theorem shiftBranchPMF_true (h : ℕ) :
    ((shiftBranchPMF h) true).toReal = 1 / 2 - 1 / 2 ^ (h + 2) := by
  induction h with
  | zero =>
    rw [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  | succ h ih =>
    rw [shiftBranchPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ih]
    ring

private theorem pairReadoutPMF_true_toReal {q : ℕ} (hq : 0 < q) (μ : PMF (PairState q)) :
    ((μ.bind (pairReadoutPMF q)) true).toReal =
      1 / 2 + (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat μ y y).re) := by
  -- Compute the excess over `1 / 2` by subtracting `(1 / 2) * ∑ μ(st)` termwise.
  have hdiff :
      ((μ.bind (pairReadoutPMF q)) true).toReal -
        (1 / 2 : ℝ) * (∑ st : PairState q, (μ st).toReal) =
        (1 / 2 : ℝ) * (∑ y ∈ onesAt q [0], (signedExpectMat μ y y).re) := by
    rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum, ← Finset.sum_sub_distrib,
      sum_pairState]
    have hdead : (μ .dead).toReal * (pairReadoutPMF q .dead true).toReal -
        (1 / 2 : ℝ) * (μ .dead).toReal = 0 := by
      simp only [pairReadoutPMF, fairCoin_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [hdead, zero_add]
    -- Off-diagonal terms and states with `x_0 = 0` emit a fair coin and cancel to `0`.
    have hinner (x : Fin q → Bool) :
        (∑ x' : Fin q → Bool,
          (((μ (.alive x x' false)).toReal *
              (pairReadoutPMF q (.alive x x' false) true).toReal -
            (1 / 2 : ℝ) * (μ (.alive x x' false)).toReal) +
           ((μ (.alive x x' true)).toReal *
              (pairReadoutPMF q (.alive x x' true) true).toReal -
            (1 / 2 : ℝ) * (μ (.alive x x' true)).toReal))) =
          if x ∈ onesAt q [0] then (1 / 2 : ℝ) * (signedExpectMat μ x x).re else 0 := by
      have hx_mem : x ∈ onesAt q [0] ↔ x ⟨0, hq⟩ = true := by
        simp [onesAt, hq]
      by_cases hx : x ⟨0, hq⟩ = true
      · rw [ite_eq_left (hx_mem.mpr hx)]
        rw [Finset.sum_eq_single x]
        · have hcond : x = x ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true := ⟨rfl, hq, hx⟩
          rw [pairReadoutPMF, ite_eq_left hcond, pairReadoutPMF, ite_eq_left hcond]
          simp only [Bool.not_false, Bool.not_true, PMF.pure_apply, Bool.true_eq_false,
            ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero, signedExpectMat, of_apply,
            Complex.sub_re, Complex.ofReal_re]
          ring
        · intro x' _ hne
          have hno : ¬(x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true) := fun h => hne h.1.symm
          simp only [pairReadoutPMF, hno, ↓reduceIte, fairCoin_apply, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          ring
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (mt hx_mem.mp hx)]
        refine Finset.sum_eq_zero fun x' _ => ?_
        have hno : ¬(x = x' ∧ ∃ h0 : 0 < q, x ⟨0, h0⟩ = true) := fun ⟨_, _, hx'⟩ => hx hx'
        simp only [pairReadoutPMF, hno, ↓reduceIte, fairCoin_apply, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
  rw [mul_comm (1 / 2 : ℝ), Finset.sum_mul, Cslib.Probability.PMF.sum_toReal_mul_const] at hdiff
  exact sub_eq_iff_eq_add'.mp hdiff

/-- **Exact van Melkebeek–Watson acceptance probability identity:** for every well-formed channel
sequence `ops` on `q > 0` qubits, the two-branch pair-of-paths simulator accepts with probability
`1 / 2 + (acceptProb q ops - 1 / 2) / 2 ^ (branchCount ops + 2)`. -/
theorem vmwAcceptProb_eq {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    ((vmwAcceptPMF q ops) true).toReal =
      1 / 2 + (ChannelOp.acceptProb q ops - 1 / 2) / 2 ^ (ChannelOp.branchCount ops + 2) := by
  rw [vmwAcceptPMF, Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, fairCoin_apply, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, shiftBranchPMF_true, pairReadoutPMF_true_toReal hq,
    signedExpectMat_pairRunPMF hwf]
  have hsum :
      (∑ y ∈ onesAt q [0],
        ((((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ • ChannelOp.evalDM q ops) y y).re) =
      ChannelOp.acceptProb q ops / 2 ^ ChannelOp.branchCount ops := by
    rw [ChannelOp.acceptProb, RealChannelStep.acceptProb, RealChannelStep.onesProb, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ChannelOp.evalDM]
    have hinv : (((2 : ℂ) ^ ChannelOp.branchCount ops)⁻¹ : ℂ) =
        (((2 : ℝ) ^ ChannelOp.branchCount ops)⁻¹ : ℝ) := by
      push_cast
      rfl
    rw [hinv, Complex.re_ofReal_mul, div_eq_inv_mul]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (ChannelOp.branchCount ops + 2) =
      2 * 2 * 2 ^ ChannelOp.branchCount ops := by
    rw [pow_add]
    ring
  simp only [hpow, div_eq_mul_inv, mul_inv]
  ring

/-- **Strict-majority threshold preservation:** the pair-of-paths simulator accepts with
probability strictly greater than `1 / 2` iff the quantum channel circuit accepts with probability
strictly greater than `1 / 2`. -/
theorem half_lt_vmwAcceptProb_iff {q : ℕ} (hq : 0 < q) {ops : List ChannelOp}
    (hwf : ∀ op ∈ ops, op.WellFormed q) :
    (1 / 2 : ℝ) < ((vmwAcceptPMF q ops) true).toReal ↔
      (1 / 2 : ℝ) < ChannelOp.acceptProb q ops := by
  rw [vmwAcceptProb_eq hq hwf, lt_add_iff_pos_right,
    div_pos_iff_of_pos_right (pow_pos two_pos _), sub_pos]

end Cslib.Quantum
