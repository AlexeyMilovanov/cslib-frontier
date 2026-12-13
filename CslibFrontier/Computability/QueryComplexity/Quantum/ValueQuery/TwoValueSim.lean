/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery.Core
import CslibFrontier.Foundations.LinearAlgebra.UnitarySpectrum

/-!
# Two-valued quantum value-query simulation in the phase-oracle model

Restricting a value-query algorithm over `step : α → (ℂ^V ≃ₗᵢ[ℂ] ℂ^V)` to inputs taking values
in `{a₀, a₁}` along `e : ι ≃ Fin N` can be simulated in the Boolean phase-oracle model
(`Cslib.Quantum.run`) on `State N (V × W)`:

* When the relative step `(step a₀).symm.trans (step a₁)` is an involution (such as an XOR
  oracle), one binary phase query simulates each value query
  (`Cslib.Quantum.exists_sim_involution`).
* For an arbitrary unitary step, simultaneously diagonalizing the Hermitian and skew-Hermitian
  parts of `(step a₀).symm.trans (step a₁)`
  (`LinearIsometryEquiv.exists_orthonormalBasis_eigenvectors`) simulates each value query using
  two binary phase queries (`Cslib.Quantum.exists_sim_value`).

## Main definitions

* `Cslib.Quantum.embedOutcome`: embedding value-query outcomes into `Fin N × Bool × V × W`.

## Main results

* `Cslib.Quantum.exists_sim_involution`: simulating a two-valued restriction with an involutive
  difference by `T` binary phase queries.
* `Cslib.Quantum.exists_sim_value`: simulating an arbitrary two-valued restriction by `2 * T`
  binary phase queries.
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Simulating two-valued restrictions in the Boolean phase-oracle model -/

/-- The injective embedding of value-query computational basis outcomes `ι × V × W` into the
`ctrl = false` sector of `Fin N × Bool × V × W` along `e : ι ≃ Fin N`. -/
@[expose] def embedOutcome {ι V W : Type*} {N : ℕ} (e : ι ≃ Fin N) :
    (ι × V × W) ↪ (Fin N × Bool × V × W) where
  toFun p := (e p.1, false, p.2)
  inj' p₁ p₂ h := by
    obtain ⟨i₁, vw₁⟩ := p₁
    obtain ⟨i₂, vw₂⟩ := p₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) h.2.2

/-- Application formula for `embedOutcome`. -/
@[simp] theorem embedOutcome_apply {ι V W : Type*} {N : ℕ} (e : ι ≃ Fin N)
    (i : ι) (v : V) (w : W) :
    embedOutcome (V := V) (W := W) e (i, v, w) = (e i, false, v, w) :=
  rfl

section TwoValueSim

variable {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]

private def valSlice (ψ : ValueState ι V W) (i : ι) (w : W) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun v => ψ.ofLp (i, v, w)

omit [Fintype ι] [Fintype V] [Fintype W] in
@[simp] private theorem valSlice_apply (ψ : ValueState ι V W) (i : ι) (w : W) (v : V) :
    (valSlice ψ i w).ofLp v = ψ.ofLp (i, v, w) := rfl

private def valueStateEquiv {ι V W : Type*} {N : ℕ} (e : ι ≃ Fin N) :
    (Fin N × Bool × V × W) ≃ (Bool × (ι × V × W)) where
  toFun | (j, c, v, w) => (c, e.symm j, v, w)
  invFun | (c, i, v, w) => (e i, c, v, w)
  left_inv := fun ⟨_, _, _, _⟩ => by simp
  right_inv := fun ⟨_, _, _, _⟩ => by simp

/-- Embedding `ValueState ι V W` into the `ctrl = false` sector of `State N (V × W)` along
`e : ι ≃ Fin N`. -/
private noncomputable def embedState {N : ℕ} (e : ι ≃ Fin N) :
    ValueState ι V W →ₗᵢ[ℂ] State N (V × W) :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ (fiberEmb (valueStateEquiv e) false)

@[simp] private theorem embedState_apply {N : ℕ} (e : ι ≃ Fin N) (ψ : ValueState ι V W)
    (j : Fin N) (c : Bool) (v : V) (w : W) :
    (embedState e ψ).ofLp (j, c, v, w) = if c then 0 else ψ.ofLp (e.symm j, v, w) := by
  rw [embedState, piLpExtendByZero_fiberEmb_apply]
  cases c <;> simp [valueStateEquiv]

private theorem measureProb_embedState {N : ℕ} (e : ι ≃ Fin N) (ψ : ValueState ι V W)
    (S : Finset (ι × V × W)) :
    measureProb (embedState e ψ) (S.map (embedOutcome e)) = measureProb ψ S := by
  rw [measureProb, sum_map, measureProb]
  exact sum_congr rfl fun ⟨i, v, w⟩ _ => by simp

/-- Lifting any linear isometry `f : ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W` to
`State N (V × W)`, acting as `f` on the `ctrl = false` sector and the identity on `ctrl = true`. -/
private noncomputable def liftValueIso {N : ℕ} (e : ι ≃ Fin N)
    (f : ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    State N (V × W) →ₗᵢ[ℂ] State N (V × W) :=
  liftFiberIsoAt (valueStateEquiv e) false f

private theorem liftValueIso_embedState {N : ℕ} (e : ι ≃ Fin N)
    (f : ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ : ValueState ι V W) :
    liftValueIso e f (embedState e ψ) = embedState e (f ψ) :=
  liftFiberIsoAt_piLpExtendByZero (valueStateEquiv e) false f ψ

private def bvSlice {N : ℕ} (φ : State N (V × W)) (j : Fin N) (w : W) :
    EuclideanSpace ℂ (Bool × V) :=
  WithLp.toLp 2 fun ⟨c, v⟩ => φ.ofLp (j, c, v, w)

omit [Fintype ι] [Fintype V] [Fintype W] in
@[simp] private theorem bvSlice_apply {N : ℕ} (φ : State N (V × W)) (j : Fin N) (w : W)
    (c : Bool) (v : V) : (bvSlice φ j w).ofLp (c, v) = φ.ofLp (j, c, v, w) := rfl

private def bvFiberEquiv {N : ℕ} : (Fin N × Bool × V × W) ≃ ((Fin N × W) × (Bool × V)) where
  toFun | (j, c, v, w) => ((j, w), (c, v))
  invFun | ((j, w), (c, v)) => (j, c, v, w)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def liftBoolV {N : ℕ}
    (G : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V)) :
    State N (V × W) ≃ₗᵢ[ℂ] State N (V × W) :=
  conjFiberIso (bvFiberEquiv (N := N) (V := V) (W := W)) fun _ : Fin N × W => G

private theorem bvSlice_liftBoolV {N : ℕ}
    (G : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V))
    (φ : State N (V × W)) (j : Fin N) (w : W) :
    bvSlice (liftBoolV G φ) j w = G (bvSlice φ j w) := by
  ext ⟨c, v⟩
  simp [liftBoolV, bvFiberEquiv, bvSlice]

private theorem inv_sqrt_two_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  push_cast
  ring

private def boolSwapEquiv (B : Type*) : (Bool × B) ≃ (B × Bool) where
  toFun p := (p.2, p.1)
  invFun q := (q.2, q.1)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def liftBoolLeft {B : Type*} [Fintype B]
    (Q : B → (EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool)) :
    EuclideanSpace ℂ (Bool × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × B) :=
  conjFiberIso (boolSwapEquiv B) Q

@[simp] private theorem liftBoolLeft_apply {B : Type*} [Fintype B]
    (Q : B → (EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool))
    (φ : EuclideanSpace ℂ (Bool × B)) (c : Bool) (k : B) :
    (liftBoolLeft Q φ).ofLp (c, k) = (Q k (WithLp.toLp 2 fun b => φ.ofLp (b, k))).ofLp c := by
  simp [liftBoolLeft, boolSwapEquiv]

/-- Controlled `Z` on `Bool × B`: negates amplitudes with `c = true` when `flag = true`. -/
private noncomputable def ctrlZ {B : Type*} [Fintype B] (flag : Bool) :
    EuclideanSpace ℂ (Bool × B) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × B) :=
  liftBoolLeft fun _ => phaseStep flag

@[simp] private theorem ctrlZ_apply {B : Type*} [Fintype B] (flag : Bool)
    (φ : EuclideanSpace ℂ (Bool × B)) (c : Bool) (v : B) :
    (ctrlZ flag φ).ofLp (c, v) = (if c && flag then (-1 : ℂ) else 1) * φ.ofLp (c, v) := by
  simp [ctrlZ]

omit [Fintype ι] [Fintype W] in
private theorem bvSlice_phaseOracle {N : ℕ} (b : Fin N → Bool) (φ : State N (V × W))
    (j : Fin N) (w : W) :
    bvSlice (phaseOracle b φ) j w = ctrlZ (b j) (bvSlice φ j w) := by
  ext ⟨c, v⟩
  rcases hbj : b j with _ | _ <;> cases c <;> simp [phaseOracle_apply, hbj]

private def embedBoolFalse (φ : EuclideanSpace ℂ V) : EuclideanSpace ℂ (Bool × V) :=
  WithLp.toLp 2 fun ⟨c, v⟩ => if c then 0 else φ.ofLp v

private theorem bvSlice_embedState {N : ℕ} (e : ι ≃ Fin N) (ψ : ValueState ι V W)
    (j : Fin N) (w : W) :
    bvSlice (embedState e ψ) j w = embedBoolFalse (valSlice ψ (e.symm j) w) := by
  ext ⟨c, v⟩
  cases c <;> simp [embedBoolFalse]

private theorem eq_embedState_of_bvSlice {N : ℕ} (e : ι ≃ Fin N)
    (φ : State N (V × W)) (ψ : ValueState ι V W)
    (h : ∀ j w, bvSlice φ j w = embedBoolFalse (valSlice ψ (e.symm j) w)) :
    φ = embedState e ψ := by
  ext ⟨j, c, v, w⟩
  have hjw := congrArg (fun u => u.ofLp (c, v)) (h j w)
  cases c <;> simpa [embedBoolFalse] using hjw

/-! #### 1-query simulation for involutive relative step -/

/-- Real 2D rotation on `ℂ^Bool`: `[[c, -s], [s, c]]`. -/
private noncomputable def rotBool (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toFun ψ := WithLp.toLp 2 fun b => if b then (s : ℂ) * ψ.ofLp false + (c : ℂ) * ψ.ofLp true
    else (c : ℂ) * ψ.ofLp false - (s : ℂ) * ψ.ofLp true
  invFun ψ := WithLp.toLp 2 fun b => if b then -(s : ℂ) * ψ.ofLp false + (c : ℂ) * ψ.ofLp true
    else (c : ℂ) * ψ.ofLp false + (s : ℂ) * ψ.ofLp true
  map_add' ψ₁ ψ₂ := by
    ext b
    cases b <;> simp only [WithLp.ofLp_add, Pi.add_apply, ite_true,
      Bool.false_eq_true, ite_false] <;> ring
  map_smul' r ψ := by
    ext b
    cases b <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      ite_true, Bool.false_eq_true, ite_false] <;> ring
  left_inv ψ := by
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    ext b
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · linear_combination (ψ.ofLp false) * hcsC
    · linear_combination (ψ.ofLp true) * hcsC
  right_inv ψ := by
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    ext b
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · linear_combination (ψ.ofLp false) * hcsC
    · linear_combination (ψ.ofLp true) * hcsC
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun b : Bool =>
        if b then (s : ℂ) * ψ.ofLp false + (c : ℂ) * ψ.ofLp true
        else (c : ℂ) * ψ.ofLp false - (s : ℂ) * ψ.ofLp true :
        EuclideanSpace ℂ Bool)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, Complex.sq_norm, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination
        ((ψ.ofLp false).re ^ 2 + (ψ.ofLp false).im ^ 2 +
          (ψ.ofLp true).re ^ 2 + (ψ.ofLp true).im ^ 2) * hcs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem rotBool_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (ψ : EuclideanSpace ℂ Bool) (b : Bool) :
    (rotBool c s hcs ψ).ofLp b =
      if b then (s : ℂ) * ψ.ofLp false + (c : ℂ) * ψ.ofLp true
      else (c : ℂ) * ψ.ofLp false - (s : ℂ) * ψ.ofLp true :=
  rfl

private theorem inv_sqrt_two_real_sq : (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- 1-qubit Hadamard gate on `ℂ^Bool`. -/
private noncomputable def hadBool :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  (phaseStep true).trans (rotBool (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ inv_sqrt_two_real_sq)

private theorem hadBool_apply (ψ : EuclideanSpace ℂ Bool) (c : Bool) :
    (hadBool ψ).ofLp c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if c then ψ.ofLp false - ψ.ofLp true else ψ.ofLp false + ψ.ofLp true) := by
  cases c <;> simp [hadBool, rotBool_apply, phaseStep_apply] <;> ring

private theorem hadBool_self (ψ : EuclideanSpace ℂ Bool) : hadBool (hadBool ψ) = ψ := by
  ext c
  cases c <;> simp only [hadBool_apply, ite_true, Bool.false_eq_true, ite_false] <;>
    ring_nf <;> simp only [inv_sqrt_two_sq] <;> ring

private noncomputable def swapBool :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap false true)

@[simp] private theorem swapBool_apply (ψ : EuclideanSpace ℂ Bool) (c : Bool) :
    (swapBool ψ).ofLp c = ψ.ofLp (!c) := by
  cases c <;> rfl

private theorem hadBool_phaseStep_hadBool (flag : Bool) (ψ : EuclideanSpace ℂ Bool) :
    hadBool (phaseStep flag (hadBool ψ)) = if flag then swapBool ψ else ψ := by
  ext c
  cases flag <;> cases c <;>
    simp only [ite_true, hadBool_apply, phaseStep_apply, swapBool_apply, Bool.false_eq_true,
      ite_false, Bool.and_true, Bool.and_false, Bool.not_false, Bool.not_true] <;>
    ring_nf <;> simp only [inv_sqrt_two_sq] <;> ring

private noncomputable def ctrlUnit (R : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V) :=
  fiberIso fun c => if c then R else .refl ℂ (EuclideanSpace ℂ V)

/-- Unitary `G` on `ℂ^(Bool × V)` turning controlled `Z` into controlled `R` when `R² = 1`. -/
private noncomputable def invBoolV (R : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V) :=
  (liftBoolLeft fun _ => hadBool).trans ((ctrlUnit R).trans (liftBoolLeft fun _ => hadBool))

private theorem invBoolV_ctrlZ_invBoolV (R : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
    (hR : ∀ φ, R (R φ) = φ) (flag : Bool) (φ : EuclideanSpace ℂ V) :
    invBoolV R (ctrlZ flag (invBoolV R (embedBoolFalse φ))) =
      embedBoolFalse (if flag then R φ else φ) := by
  have hmid (x : EuclideanSpace ℂ (Bool × V)) :
      liftBoolLeft (fun _ => hadBool) (ctrlZ flag (liftBoolLeft (fun _ => hadBool) x)) =
        if flag then liftBoolLeft (fun _ => swapBool) x else x := by
    ext ⟨c, v⟩
    cases flag <;> simp only [ctrlZ, liftBoolLeft_apply, WithLp.toLp_ofLp,
      hadBool_phaseStep_hadBool, ite_true, Bool.false_eq_true, ite_false]
  have hH (x : EuclideanSpace ℂ (Bool × V)) :
      liftBoolLeft (fun _ => hadBool) (liftBoolLeft (fun _ => hadBool) x) = x := by
    ext ⟨c, v⟩
    simp [hadBool_self]
  simp only [invBoolV, LinearIsometryEquiv.trans_apply, hmid]
  cases flag
  · simp only [Bool.false_eq_true, ite_false]
    have hRR (x : EuclideanSpace ℂ (Bool × V)) : ctrlUnit R (ctrlUnit R x) = x := by
      ext ⟨c, v⟩
      cases c <;> simp [ctrlUnit, sliceSecond, hR]
    rw [hRR, hH]
  · simp only [ite_true]
    have hctrl (x : EuclideanSpace ℂ (Bool × V)) (c : Bool) :
        sliceSecond (ctrlUnit R x) c =
          if c then R (sliceSecond x true) else sliceSecond x false := by
      ext v
      cases c <;> simp [ctrlUnit, sliceSecond]
    have hemb (u : EuclideanSpace ℂ V) (c : Bool) :
        sliceSecond (liftBoolLeft (fun _ => hadBool) (embedBoolFalse u)) c =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u := by
      ext v
      cases c <;> simp [liftBoolLeft_apply, hadBool_apply, embedBoolFalse]
    have hswap : ctrlUnit R (liftBoolLeft (fun _ => swapBool)
        (ctrlUnit R (liftBoolLeft (fun _ => hadBool) (embedBoolFalse φ)))) =
        liftBoolLeft (fun _ => hadBool) (embedBoolFalse (R φ)) := by
      ext ⟨c, v⟩
      rw [← sliceSecond_apply, ← sliceSecond_apply]
      have hs (x : EuclideanSpace ℂ (Bool × V)) (b : Bool) :
          sliceSecond (liftBoolLeft (fun _ => swapBool) x) b = sliceSecond x (!b) := by
        ext u
        cases b <;> simp [liftBoolLeft_apply, swapBool_apply]
      cases c <;> simp only [hctrl, hs, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, hemb, map_smul]
    rw [hswap, hH]

private theorem bvSlice_liftValueIso_valueOracle {N : ℕ} {α : Type*} (e : ι ≃ Fin N)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (a₀ : α)
    (y : ValueState ι V W) (j : Fin N) (w : W) :
    bvSlice (liftValueIso e (valueOracle step fun _ => a₀).toLinearIsometry (embedState e y)) j
        w =
      embedBoolFalse (step a₀ (valSlice y (e.symm j) w)) := by
  rw [liftValueIso_embedState, bvSlice_embedState]
  congr 1
  ext v
  simp [valSlice]

private theorem step_rel_ite_apply {N : ℕ} {α : Type*} (e : ι ≃ Fin N)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (a₀ a₁ : α) (b : Fin N → Bool) (y : ValueState ι V W) (j : Fin N) (v : V) (w : W) :
    (if b j then ((step a₀).symm.trans (step a₁)) ((step a₀) (valSlice y (e.symm j) w))
      else (step a₀) (valSlice y (e.symm j) w)).ofLp v =
      (valueOracle step (fun i => if b (e i) then a₁ else a₀) y).ofLp (e.symm j, v, w) := by
  rw [valueOracle_apply, Equiv.apply_symm_apply]
  cases b j <;> simp only [valSlice, Bool.false_eq_true, ite_false, ite_true,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem exists_sim_stride {N : ℕ} {α : Type*} (e : ι ≃ Fin N)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (a₀ a₁ : α) (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (T stride : ℕ) (hstride : 0 < stride)
    (Gpre Gpost : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V))
    (Vmid : State N (V × W) →ₗᵢ[ℂ] State N (V × W))
    (hstep : ∀ (b : Fin N → Bool) (y : ValueState ι V W),
      liftBoolV Gpost (phaseOracle b (Nat.iterate (fun u => Vmid (phaseOracle b u))
        (stride - 1) (liftBoolV Gpre (liftValueIso e
          (valueOracle step fun _ => a₀).toLinearIsometry (embedState e y))))) =
        embedState e (valueOracle step (fun i => if b (e i) then a₁ else a₀) y)) :
    ∃ (Vsim : ℕ → State N (V × W) →ₗᵢ[ℂ] State N (V × W)) (φ₀ : State N (V × W)),
      ‖φ₀‖ = ‖ψ₀‖ ∧
        ∀ (b : Fin N → Bool) (S : Finset (ι × V × W)),
          measureProb (run Vsim φ₀ b (stride * T)) (S.map (embedOutcome e)) =
            measureProb (runValue step U ψ₀ (fun i => if b (e i) then a₁ else a₀) T) S := by
  classical
  let A0 : State N (V × W) →ₗᵢ[ℂ] State N (V × W) :=
    liftValueIso e (valueOracle step fun _ => a₀).toLinearIsometry
  let pre : State N (V × W) →ₗᵢ[ℂ] State N (V × W) := (liftBoolV Gpre).toLinearIsometry.comp A0
  let Vsim : ℕ → State N (V × W) →ₗᵢ[ℂ] State N (V × W) := fun q =>
    if q = 0 then
      if 0 < T then pre.comp (liftValueIso e (U 0)) else liftValueIso e (U 0)
    else if q % stride ≠ 0 then
      Vmid
    else
      let r := q / stride - 1
      if r + 1 < T then
        pre.comp ((liftValueIso e (U (r + 1))).comp (liftBoolV Gpost).toLinearIsometry)
      else if r + 1 = T then
        (liftValueIso e (U T)).comp (liftBoolV Gpost).toLinearIsometry
      else LinearIsometry.id
  refine ⟨Vsim, embedState e ψ₀, (embedState e).norm_map ψ₀, fun b S => ?_⟩
  let x : ι → α := fun i => if b (e i) then a₁ else a₀
  have hrun (t : ℕ) (ht : t ≤ T) :
      run Vsim (embedState e ψ₀) b (stride * t) =
        if t < T then pre (embedState e (runValue step U ψ₀ x t))
        else embedState e (runValue step U ψ₀ x T) := by
    induction t with
    | zero =>
      rcases Nat.eq_zero_or_pos T with rfl | hT <;>
        simp [run, Vsim, pre, liftValueIso_embedState, runValue, *]
    | succ t ih =>
      have hiter (k : ℕ) (hk : k < stride) :
          run Vsim (embedState e ψ₀) b (stride * t + k) =
            Nat.iterate (fun u => Vmid (phaseOracle b u)) k
              (pre (embedState e (runValue step U ψ₀ x t))) := by
        induction k with
        | zero => simpa [show t < T by omega] using ih (by omega)
        | succ k ihk =>
          have hmod : (stride * t + k + 1) % stride ≠ 0 := by
            rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
            omega
          rw [← add_assoc, run, show Vsim (stride * t + k + 1) = Vmid by simp [Vsim, hmod],
            ihk (by omega), Function.iterate_succ_apply']
      have hq : stride * (t + 1) = stride * t + (stride - 1) + 1 :=
        (Nat.mul_succ stride t).trans (by omega)
      have hVend : Vsim (stride * (t + 1)) =
          if t + 1 < T then
            pre.comp ((liftValueIso e (U (t + 1))).comp (liftBoolV Gpost).toLinearIsometry)
          else (liftValueIso e (U T)).comp (liftBoolV Gpost).toLinearIsometry := by
        simp only [Vsim, Nat.ne_of_gt (Nat.mul_pos hstride (Nat.succ_pos t)), ite_false,
          Nat.mul_mod_right, ne_eq, not_true_eq_false, Nat.mul_div_cancel_left _ hstride,
          Nat.add_sub_cancel]
        split_ifs <;> first | rfl | omega
      rw [hq, run, hiter (stride - 1) (by omega), ← hq, hVend]
      split_ifs with hlt <;> simp only [pre, A0, LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry]
      · rw [hstep, liftValueIso_embedState, ← runValue]
      · obtain rfl : T = t + 1 := by omega
        rw [hstep, liftValueIso_embedState, ← runValue]
  simpa only [lt_irrefl, ite_false, measureProb_embedState] using
    congrArg (measureProb · (S.map (embedOutcome e))) (hrun T le_rfl)

/-- **1-query simulation of an involutive two-valued oracle restriction**: if
`(step a₀).symm.trans (step a₁)` is an involution, any `T`-query value-query algorithm restricted
to `{a₀, a₁}` along `e : ι ≃ Fin N` can be simulated by `T` binary phase-oracle queries. -/
theorem exists_sim_involution {N : ℕ}
    {α : Type*} (e : ι ≃ Fin N)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (a₀ a₁ : α)
    (hR : ∀ φ, ((step a₀).symm.trans (step a₁)) (((step a₀).symm.trans (step a₁)) φ) = φ)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (T : ℕ) :
    ∃ (Vsim : ℕ → State N (V × W) →ₗᵢ[ℂ] State N (V × W)) (φ₀ : State N (V × W)),
      ‖φ₀‖ = ‖ψ₀‖ ∧
        ∀ (b : Fin N → Bool) (S : Finset (ι × V × W)),
          measureProb (run Vsim φ₀ b T) (S.map (embedOutcome e)) =
            measureProb (runValue step U ψ₀ (fun i => if b (e i) then a₁ else a₀) T) S := by
  classical
  let R := (step a₀).symm.trans (step a₁)
  let G := invBoolV R
  simpa only [one_mul] using exists_sim_stride e step a₀ a₁ U ψ₀ T 1 Nat.one_pos G G
    LinearIsometry.id fun b y => by
      refine eq_embedState_of_bvSlice e _ _ fun j w => ?_
      rw [Function.iterate_zero_apply, bvSlice_liftBoolV, bvSlice_phaseOracle, bvSlice_liftBoolV,
        bvSlice_liftValueIso_valueOracle, invBoolV_ctrlZ_invBoolV R hR]
      congr 1
      ext v
      exact step_rel_ite_apply e step a₀ a₁ b y j v w

/-! #### 2-query simulation for arbitrary unitary relative step -/

/-- Choosing `(c, s)` with `c² + s² = 1`, `c² - s² = μ`, and `2 c s = ν` for any point `(μ, ν)`
on the unit circle. -/
private theorem exists_half_angle (μ ν : ℝ) (h : μ ^ 2 + ν ^ 2 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = μ ∧ 2 * c * s = ν := by
  by_cases hm : μ = -1
  · refine ⟨0, 1, by norm_num, ?_, by nlinarith⟩
    norm_num [hm]
  · have hm_le : -1 ≤ μ := by nlinarith [sq_nonneg (μ + 1), sq_nonneg ν]
    have hpos : 0 < (1 + μ) / 2 := by linarith [lt_of_le_of_ne hm_le (Ne.symm hm)]
    let c := Real.sqrt ((1 + μ) / 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
    have hc2 : c ^ 2 = (1 + μ) / 2 := Real.sq_sqrt hpos.le
    let s := ν / (2 * c)
    have hs2 : s ^ 2 = (1 - μ) / 2 := by
      rw [div_pow, mul_pow, hc2]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + μ)]
      nlinarith
    exact ⟨c, s, by linarith, by linarith, mul_div_cancel₀ ν (mul_ne_zero two_ne_zero hc_pos.ne')⟩

private noncomputable def phaseSBool :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  diagBool (fun c => if c then Complex.I else 1) fun c => by cases c <;> simp

private theorem phaseSBool_symm_apply (ψ : EuclideanSpace ℂ Bool) (c : Bool) :
    (phaseSBool.symm ψ).ofLp c = (if c then -Complex.I else 1) * ψ.ofLp c := by
  change starRingEnd ℂ (if c then Complex.I else 1) * ψ.ofLp c = _
  cases c <;> simp

/-- 1-qubit preparation mapping `|false⟩ ↦ (|false⟩ + i |true⟩) / √2` and
`|true⟩ ↦ (|false⟩ - i |true⟩) / √2`. -/
private noncomputable def prepYBool :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  hadBool.trans phaseSBool

private theorem prepYBool_apply (ψ : EuclideanSpace ℂ Bool) (c : Bool) :
    (prepYBool ψ).ofLp c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if c then Complex.I * (ψ.ofLp false - ψ.ofLp true)
      else ψ.ofLp false + ψ.ofLp true) := by
  cases c <;> simp [prepYBool, phaseSBool, hadBool_apply]
  ring

private theorem prepYBool_symm_apply (ψ : EuclideanSpace ℂ Bool) (c : Bool) :
    (prepYBool.symm ψ).ofLp c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if c then ψ.ofLp false + Complex.I * ψ.ofLp true
      else ψ.ofLp false - Complex.I * ψ.ofLp true) := by
  have hsym : hadBool.symm = hadBool :=
    LinearIsometryEquiv.ext fun x => hadBool.symm_apply_eq.mpr (hadBool_self x).symm
  cases c <;> simp [prepYBool, hsym, hadBool_apply, phaseSBool_symm_apply]
  ring

private theorem prepY_rotBool_gadget (c s μ ν : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hmu : c ^ 2 - s ^ 2 = μ) (hnu : 2 * c * s = ν) (flag : Bool) (z : ℂ) :
    (rotBool c (-s) (by nlinarith)).trans prepYBool.symm
        (phaseStep flag (rotBool c s hcs (phaseStep flag (prepYBool (WithLp.toLp 2 fun b =>
          if b then 0 else z))))) =
      WithLp.toLp 2 fun b =>
        if b then 0 else (if flag then (μ : ℂ) + Complex.I * ν else 1) * z := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hmu' : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = μ := by exact_mod_cast hmu
  have hnu' : 2 * (c : ℂ) * s = ν := by exact_mod_cast hnu
  have hc2 : (c : ℂ) ^ 2 = (1 + (μ : ℂ)) / 2 := by linear_combination (hcs' + hmu') / 2
  have hs2 : (s : ℂ) ^ 2 = (1 - (μ : ℂ)) / 2 := by linear_combination (hcs' - hmu') / 2
  ext b
  cases flag <;> cases b <;>
    simp only [LinearIsometryEquiv.trans_apply, prepYBool_symm_apply, rotBool_apply,
      phaseStep_apply, prepYBool_apply, ite_true, Bool.false_eq_true, ite_false,
      Complex.ofReal_neg, Bool.and_self, Bool.and_false, Bool.false_and] <;>
    ring_nf <;> simp only [inv_sqrt_two_sq, Complex.I_sq, hc2, hs2]
  · ring
  · ring
  · linear_combination Complex.I * z * hnu'
  · ring

private noncomputable def liftBasis {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (U : EuclideanSpace ℂ B₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ B₂) :
    EuclideanSpace ℂ (Bool × B₁) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × B₂) :=
  fiberIso fun _ : Bool => U

private theorem liftBasis_ctrlZ {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (U : EuclideanSpace ℂ B₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ B₂) (flag : Bool)
    (φ : EuclideanSpace ℂ (Bool × B₁)) :
    liftBasis U (ctrlZ flag φ) = ctrlZ flag (liftBasis U φ) := by
  ext ⟨c, k⟩
  have hslice : sliceSecond (ctrlZ flag φ) c =
      (if c && flag then (-1 : ℂ) else 1) • sliceSecond φ c := by
    ext v
    cases flag <;> cases c <;> simp [sliceSecond]
  simp only [liftBasis, fiberIso_apply, ctrlZ_apply]
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]

private theorem liftBasis_embedBoolFalse {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (U : EuclideanSpace ℂ B₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ B₂) (x : EuclideanSpace ℂ B₁) :
    liftBasis U (embedBoolFalse x) = embedBoolFalse (U x) := by
  ext ⟨b, k⟩
  have hz : (WithLp.toLp 2 fun _ : B₁ => (0 : ℂ)) = 0 := rfl
  cases b <;> simp [liftBasis, embedBoolFalse, sliceSecond, hz]

/-- **2-query simulation of an arbitrary two-valued oracle restriction**: any `T`-query
value-query algorithm restricted to `{a₀, a₁}` along `e : ι ≃ Fin N` can be simulated by `2 * T`
binary phase-oracle queries. -/
theorem exists_sim_value {N : ℕ}
    {α : Type*} (e : ι ≃ Fin N)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (a₀ a₁ : α)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (T : ℕ) :
    ∃ (Vsim : ℕ → State N (V × W) →ₗᵢ[ℂ] State N (V × W)) (φ₀ : State N (V × W)),
      ‖φ₀‖ = ‖ψ₀‖ ∧
        ∀ (b : Fin N → Bool) (S : Finset (ι × V × W)),
          measureProb (run Vsim φ₀ b (2 * T)) (S.map (embedOutcome e)) =
            measureProb (runValue step U ψ₀ (fun i => if b (e i) then a₁ else a₀) T) S := by
  classical
  let R := (step a₀).symm.trans (step a₁)
  obtain ⟨bas, μ, ν, hunit, heig⟩ := LinearIsometryEquiv.exists_orthonormalBasis_eigenvectors R
  let d := Module.finrank ℂ (EuclideanSpace ℂ V)
  choose c s hcs hmu hnu using fun k : Fin d => exists_half_angle (μ k) (ν k) (hunit k)
  let Bchg : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d) :=
    liftBasis bas.repr
  let Qpre : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d) :=
    liftBoolLeft fun _ => prepYBool
  let Qmid : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d) :=
    liftBoolLeft fun k => rotBool (c k) (s k) (hcs k)
  let Qpost : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d) :=
    liftBoolLeft fun k => (rotBool (c k) (-s k) (by nlinarith [hcs k])).trans prepYBool.symm
  let Gpre : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V) :=
    Bchg.trans (Qpre.trans Bchg.symm)
  let Gmid : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V) :=
    Bchg.trans (Qmid.trans Bchg.symm)
  let Gpost : EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V) :=
    Bchg.trans (Qpost.trans Bchg.symm)
  have hgadget (flag : Bool) (φ : EuclideanSpace ℂ V) :
      Gpost (ctrlZ flag (Gmid (ctrlZ flag (Gpre (embedBoolFalse φ))))) =
        embedBoolFalse (if flag then R φ else φ) := by
    simp only [Gpost, Gmid, Gpre, Bchg, LinearIsometryEquiv.trans_apply, liftBasis_ctrlZ,
      LinearIsometryEquiv.apply_symm_apply, liftBasis_embedBoolFalse]
    have hQ : Qpost (ctrlZ flag (Qmid (ctrlZ flag (Qpre (embedBoolFalse (bas.repr φ)))))) =
        embedBoolFalse (WithLp.toLp 2 fun k =>
          (if flag then (μ k : ℂ) + Complex.I * ν k else 1) * (bas.repr φ).ofLp k) := by
      ext ⟨b, k⟩
      have hmid_k (x : EuclideanSpace ℂ (Bool × Fin d)) :
          (WithLp.toLp 2 fun b' => (ctrlZ flag x).ofLp (b', k)) =
            phaseStep flag (WithLp.toLp 2 fun b' => x.ofLp (b', k)) := by
        ext b'
        simp [ctrlZ_apply, phaseStep_apply]
      simp only [Qpost, Qmid, Qpre, liftBoolLeft_apply, hmid_k]
      exact congrArg (fun u => u.ofLp b)
        (prepY_rotBool_gadget (c k) (s k) (μ k) (ν k) (hcs k) (hmu k) (hnu k) flag
          ((bas.repr φ).ofLp k))
    have hRbas : (WithLp.toLp 2 fun k =>
        (if flag then (μ k : ℂ) + Complex.I * ν k else 1) * (bas.repr φ).ofLp k) =
        bas.repr (if flag then R φ else φ) := by
      cases flag
      · simp
      · simp only [ite_true]
        ext k
        conv_rhs => rw [← bas.sum_repr φ]
        simp only [map_sum, map_smul, heig, bas.repr_self, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        simp [mul_comm]
    rw [hQ, hRbas, ← liftBasis_embedBoolFalse bas.repr, LinearIsometryEquiv.symm_apply_apply]
  refine exists_sim_stride e step a₀ a₁ U ψ₀ T 2 (by omega) Gpre Gpost
    (liftBoolV Gmid).toLinearIsometry fun b y => ?_
  refine eq_embedState_of_bvSlice e _ _ fun j w => ?_
  simp only [Nat.reduceSub, Function.iterate_one, LinearIsometryEquiv.coe_toLinearIsometry,
    bvSlice_liftBoolV, bvSlice_phaseOracle]
  rw [bvSlice_liftValueIso_valueOracle, hgadget]
  congr 1
  ext v
  exact step_rel_ite_apply e step a₀ a₁ b y j v w

end TwoValueSim

end Cslib.Quantum
