/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search

/-!
# Core definitions and fibered unitaries for quantum value-query algorithms

This module defines the quantum value-query execution model over an arbitrary finite query index
type `ι`, finite value/answer register `V`, and finite workspace `W`, together with the fibered
linear isometry helpers used to lift and embed unitary steps across composite state spaces:

* `Cslib.Quantum.ValueState`: quantum states `EuclideanSpace ℂ (ι × V × W)`.
* `Cslib.Quantum.valueOracle`, `Cslib.Quantum.permStep`, `Cslib.Quantum.addStep`,
  `Cslib.Quantum.diagBool`, `Cslib.Quantum.phaseStep`: value-query oracle and canonical per-symbol
  unitaries.
* `Cslib.Quantum.runValue`: final state of a `T`-query value-query algorithm.
* `Cslib.Quantum.fiberEmb`, `Cslib.Quantum.piLpExtendByZero_fiberEmb_apply`,
  `Cslib.Quantum.liftFiberIsoAt`, `Cslib.Quantum.liftFiberIsoAt_apply`,
  `Cslib.Quantum.liftFiberIsoAt_piLpExtendByZero`: product-fiber embedding and sector-lifting
  primitives.

## Main definitions

* `Cslib.Quantum.ValueState`: quantum states over `ι × V × W`.
* `Cslib.Quantum.valueOracle`, `Cslib.Quantum.permStep`, `Cslib.Quantum.addStep`,
  `Cslib.Quantum.diagBool`, `Cslib.Quantum.phaseStep`: value-query oracle and unitary steps.
* `Cslib.Quantum.runValue`: final state of a `T`-query value-query algorithm.
* `Cslib.Quantum.fiberEmb`: embedding a product fiber into a composite index space.

## Main results

* `Cslib.Quantum.valueOracle_phaseStep`, `Cslib.Quantum.runValue_phaseStep`: `phaseStep`
  identifies `Cslib.Quantum.run` as a specialization of `runValue` on
  `State N W = ValueState (Fin N) Bool W`.
* `Cslib.Quantum.norm_runValue`: value-query algorithms preserve norms.
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Fibered unitary helpers -/

section FiberHelpers

/-- Restrict a vector on `A × B` to its `a`-fiber `ℂ^B`. -/
@[expose] def sliceSecond {A B : Type*} (ψ : EuclideanSpace ℂ (A × B)) (a : A) :
    EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => ψ.ofLp (a, b)

/-- Coordinate evaluation of `sliceSecond`. -/
@[simp] theorem sliceSecond_apply {A B : Type*} (ψ : EuclideanSpace ℂ (A × B))
    (a : A) (b : B) : (sliceSecond ψ a).ofLp b = ψ.ofLp (a, b) := rfl

private noncomputable def reindexProd {P Q : Type*} [Fintype P] [Fintype Q] (e : P ≃ Q) :
    EuclideanSpace ℂ P ≃ₗᵢ[ℂ] EuclideanSpace ℂ Q :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

@[simp] private theorem reindexProd_apply {P Q : Type*} [Fintype P] [Fintype Q] (e : P ≃ Q)
    (ψ : EuclideanSpace ℂ P) (q : Q) :
    (reindexProd e ψ).ofLp q = ψ.ofLp (e.symm q) :=
  rfl

@[simp] private theorem reindexProd_symm_apply {P Q : Type*} [Fintype P] [Fintype Q] (e : P ≃ Q)
    (ψ : EuclideanSpace ℂ Q) (p : P) :
    ((reindexProd e).symm ψ).ofLp p = ψ.ofLp (e p) := by
  simp [reindexProd]

private noncomputable def prodCurryIso (A B : Type*) [Fintype A] [Fintype B] :
    EuclideanSpace ℂ (A × B) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : A => EuclideanSpace ℂ B) :=
  (reindexProd (Equiv.sigmaEquivProd A B).symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 fun _ : A => fun _ : B => ℂ)

/-- Applying unitaries `F a : ℂ^B₁ ≃ₗᵢ[ℂ] ℂ^B₂` fiberwise over `a : A` using Mathlib's
`LinearIsometryEquiv.piLpCongrLeft`, `piLpCurry`, and `piLpCongrRight`. -/
noncomputable def fiberIso {A B₁ B₂ : Type*} [Fintype A] [Fintype B₁] [Fintype B₂]
    (F : A → (EuclideanSpace ℂ B₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ B₂)) :
    EuclideanSpace ℂ (A × B₁) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × B₂) :=
  (prodCurryIso A B₁).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 F).trans (prodCurryIso A B₂).symm)

/-- Coordinate evaluation of `fiberIso`. -/
@[simp] theorem fiberIso_apply {A B₁ B₂ : Type*} [Fintype A] [Fintype B₁] [Fintype B₂]
    (F : A → (EuclideanSpace ℂ B₁ ≃ₗᵢ[ℂ] EuclideanSpace ℂ B₂))
    (ψ : EuclideanSpace ℂ (A × B₁)) (a : A) (b : B₂) :
    (fiberIso F ψ).ofLp (a, b) = (F a (sliceSecond ψ a)).ofLp b := by
  rfl

/-- Conjugate a fiberwise unitary on `A × B` along a coordinate equivalence `e : P ≃ A × B`. -/
noncomputable def conjFiberIso {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    (e : P ≃ A × B) (F : A → (EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)) :
    EuclideanSpace ℂ P ≃ₗᵢ[ℂ] EuclideanSpace ℂ P :=
  (reindexProd e).trans ((fiberIso F).trans (reindexProd e).symm)

/-- Coordinate evaluation of `conjFiberIso`. -/
@[simp] theorem conjFiberIso_apply {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    (e : P ≃ A × B) (F : A → (EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (ψ : EuclideanSpace ℂ P) (p : P) :
    (conjFiberIso e F ψ).ofLp p =
      (F (e p).1 (WithLp.toLp 2 fun b => ψ.ofLp (e.symm ((e p).1, b)))).ofLp (e p).2 := by
  simpa only [conjFiberIso, LinearIsometryEquiv.trans_apply, reindexProd_symm_apply,
    sliceSecond, reindexProd_apply] using
    fiberIso_apply F (reindexProd e ψ) (e p).1 (e p).2

private noncomputable def piLpCongrRightLI {A B : Type*} [Fintype A] [Fintype B]
    (F : A → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)) :
    PiLp 2 (fun _ : A => EuclideanSpace ℂ B) →ₗᵢ[ℂ]
      PiLp 2 (fun _ : A => EuclideanSpace ℂ B) where
  toFun x := WithLp.toLp 2 fun a => F a (x a)
  map_add' x y := by
    ext a b
    simp [map_add]
  map_smul' r x := by
    ext a b
    simp [map_smul]
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 fun a => F a (x a) :
        PiLp 2 (fun _ : A => EuclideanSpace ℂ B))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, (F _).norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lifting a family of linear isometries `F : A → (ℂ^B →ₗᵢ[ℂ] ℂ^B)` along `e : P ≃ A × B`. -/
private noncomputable def liftFiberIso {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    (e : P ≃ A × B) (F : A → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)) :
    EuclideanSpace ℂ P →ₗᵢ[ℂ] EuclideanSpace ℂ P :=
  (reindexProd e).symm.toLinearIsometry.comp
    ((prodCurryIso A B).symm.toLinearIsometry.comp
      ((piLpCongrRightLI F).comp
        ((prodCurryIso A B).toLinearIsometry.comp (reindexProd e).toLinearIsometry)))

@[simp] private theorem liftFiberIso_apply {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    (e : P ≃ A × B) (F : A → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (φ : EuclideanSpace ℂ P) (p : P) :
    (liftFiberIso e F φ).ofLp p =
      (F (e p).1 (sliceSecond (reindexProd e φ) (e p).1)).ofLp (e p).2 := by
  simp only [liftFiberIso, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, reindexProd_symm_apply, prodCurryIso,
    piLpCongrRightLI]
  rfl

/-- Lift a single linear isometry `f : ℂ^B →ₗᵢ[ℂ] ℂ^B` to act on the `a₀`-fiber of `P ≃ A × B`
and as the identity on all other fibers. -/
noncomputable def liftFiberIsoAt {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    [DecidableEq A] (e : P ≃ A × B) (a₀ : A)
    (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) :
    EuclideanSpace ℂ P →ₗᵢ[ℂ] EuclideanSpace ℂ P :=
  liftFiberIso e fun a => if a = a₀ then f else .id

/-- Coordinate evaluation of `liftFiberIsoAt`. -/
@[simp] theorem liftFiberIsoAt_apply {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]
    [DecidableEq A] (e : P ≃ A × B) (a₀ : A)
    (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) (φ : EuclideanSpace ℂ P) (p : P) :
    (liftFiberIsoAt e a₀ f φ).ofLp p =
      if (e p).1 = a₀ then
        (f (WithLp.toLp 2 fun b => φ.ofLp (e.symm (a₀, b)))).ofLp (e p).2
      else φ.ofLp p := by
  rw [liftFiberIsoAt, liftFiberIso_apply]
  split_ifs with h
  · simp only [h, sliceSecond, reindexProd_apply]
  · simp only [LinearIsometry.id_apply, sliceSecond_apply, reindexProd_apply,
      Prod.mk.eta, Equiv.symm_apply_apply]

/-- Embed the `a₀`-fiber `B` into `P` along a product equivalence `e : P ≃ A × B`. -/
def fiberEmb {P A B : Type*} (e : P ≃ A × B) (a₀ : A) : B ↪ P where
  toFun b := e.symm (a₀, b)
  inj' _ _ h := (Prod.ext_iff.mp (e.symm.injective h)).2

/-- Evaluation formula for `fiberEmb`. -/
@[simp] theorem fiberEmb_apply {P A B : Type*} (e : P ≃ A × B) (a₀ : A) (b : B) :
    fiberEmb e a₀ b = e.symm (a₀, b) := by
  rfl

/-- Coordinate evaluation of extending a `ℂ^B` vector by zero into `ℂ^P` along the `a₀`-fiber
embedding `fiberEmb e a₀`. -/
theorem piLpExtendByZero_fiberEmb_apply {P A B : Type*} [Fintype P] [Fintype B]
    [DecidableEq A] (e : P ≃ A × B) (a₀ : A) (ψ : EuclideanSpace ℂ B) (p : P) :
    (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (fiberEmb e a₀) ψ).ofLp p =
      if (e p).1 = a₀ then ψ.ofLp (e p).2 else 0 := by
  split_ifs with h
  · have hp : p = fiberEmb e a₀ (e p).2 := by
      rw [fiberEmb_apply, ← (Prod.ext h rfl : e p = (a₀, (e p).2)), e.symm_apply_apply]
    conv_lhs => rw [hp]
    change Function.extend (fiberEmb e a₀) ψ.ofLp 0 (fiberEmb e a₀ (e p).2) = _
    exact (fiberEmb e a₀).injective.extend_apply ψ.ofLp 0 (e p).2
  · exact LinearIsometry.piLpExtendByZero_apply_eq_zero
      (fun ⟨b, hb⟩ => h (by simp [← hb])) ψ

/-- Applying `liftFiberIsoAt e a₀ f` to a vector extended by zero into the `a₀`-fiber applies
`f` directly inside that fiber. -/
theorem liftFiberIsoAt_piLpExtendByZero {P A B : Type*} [Fintype P] [Fintype A]
    [Fintype B] [DecidableEq A] (e : P ≃ A × B) (a₀ : A)
    (f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B) (ψ : EuclideanSpace ℂ B) :
    liftFiberIsoAt e a₀ f (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (fiberEmb e a₀) ψ) =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ (fiberEmb e a₀) (f ψ) := by
  ext p
  simp only [liftFiberIsoAt_apply, piLpExtendByZero_fiberEmb_apply]
  split_ifs with h
  · refine congrArg (fun u => (f u).ofLp (e p).2) ?_
    ext b
    simp [Equiv.apply_symm_apply]
  · rfl

end FiberHelpers

/-! ### Value-query model -/

/-- The quantum state space of a value-query algorithm with query index register `ι`, value
register `V`, and workspace `W`. -/
abbrev ValueState (ι V W : Type*) := EuclideanSpace ℂ (ι × V × W)

section ValueModel

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W]

private def valueFiberEquiv {ι V W : Type*} : (ι × V × W) ≃ ((ι × W) × V) where
  toFun | (i, v, w) => ((i, w), v)
  invFun | ((i, w), v) => (i, v, w)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Value oracle**: given per-symbol unitaries `step : α → (ℂ^V ≃ₗᵢ[ℂ] ℂ^V)` and an input
`x : ι → α`, applies `step (x i)` to the value register controlled by the query index `i`. -/
noncomputable def valueOracle
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (x : ι → α) :
    ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W :=
  conjFiberIso valueFiberEquiv fun p : ι × W => step (x p.1)

/-- Coordinate evaluation of `valueOracle step x ψ` at `(i, v, w)`. -/
@[simp] theorem valueOracle_apply (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (x : ι → α) (ψ : ValueState ι V W) (i : ι) (v : V) (w : W) :
    (valueOracle step x ψ).ofLp (i, v, w) =
      (step (x i) (WithLp.toLp 2 fun v' => ψ.ofLp (i, v', w))).ofLp v := by
  rfl

/-- Unitary step arising from a family of permutations `π : α → Equiv.Perm V`, acting as
`|v⟩ ↦ |π a v⟩`. -/
@[expose] noncomputable def permStep (π : α → Equiv.Perm V) (a : α) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (π a)

/-- Coordinate evaluation of `permStep π a φ`. -/
@[simp] theorem permStep_apply (π : α → Equiv.Perm V) (a : α) (φ : EuclideanSpace ℂ V) (v : V) :
    (permStep π a φ).ofLp v = φ.ofLp ((π a).symm v) :=
  rfl

/-- Unitary step for an additive group value register `V`: `|v⟩ ↦ |v + a⟩`. This covers modular
addition on `ZMod M` as well as bitwise XOR on `BitString m`. -/
@[expose] noncomputable def addStep [AddGroup V] (a : V) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  permStep (fun b => Equiv.addRight b) a

/-- Coordinate evaluation of `addStep a φ`. -/
@[simp] theorem addStep_apply [AddGroup V] (a : V) (φ : EuclideanSpace ℂ V) (v : V) :
    (addStep a φ).ofLp v = φ.ofLp (v - a) := by
  simp [addStep, sub_eq_add_neg]

/-- Coordinate evaluation of `(addStep a).symm φ`. -/
@[simp] theorem addStep_symm_apply [AddGroup V] (a : V) (φ : EuclideanSpace ℂ V) (v : V) :
    ((addStep a).symm φ).ofLp v = φ.ofLp (v + a) := by
  simp [addStep, permStep]

/-- Action of `addStep a` on computational-basis state `ket v`. -/
theorem addStep_ket [DecidableEq V] [AddGroup V] (a v : V) :
    addStep a (ket v) = ket (v + a) := by
  ext u
  simp only [addStep_apply, ket_apply, sub_eq_iff_eq_add]

/-- When every element of `V` has order dividing `2` (such as `BitString m`), the relative step
`(addStep a₀).symm.trans (addStep a₁)` is an involution. -/
theorem addStep_rel_involutive [AddGroup V] (h2 : ∀ v : V, v + v = 0) (a₀ a₁ : V)
    (φ : EuclideanSpace ℂ V) :
    ((addStep a₀).symm.trans (addStep a₁))
      (((addStep a₀).symm.trans (addStep a₁)) φ) = φ := by
  ext v
  simp only [LinearIsometryEquiv.trans_apply, addStep_apply, addStep_symm_apply]
  refine congrArg φ.ofLp ?_
  rw [sub_eq_add_neg, sub_eq_add_neg]
  calc
    v + -a₁ + a₀ + -a₁ + a₀ = v + ((-a₁ + a₀) + (-a₁ + a₀)) := by simp only [add_assoc]
    _ = v := by rw [h2 (-a₁ + a₀), add_zero]

/-- Diagonal unitary on `ℂ^Bool` scaling basis coordinate `b` by a unit complex scalar `d b`. -/
@[expose] noncomputable def diagBool (d : Bool → ℂ) (hd : ∀ b, ‖d b‖ = 1) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool where
  toFun ψ := WithLp.toLp 2 fun b => d b * ψ.ofLp b
  invFun ψ := WithLp.toLp 2 fun b => starRingEnd ℂ (d b) * ψ.ofLp b
  map_add' ψ₁ ψ₂ := by
    ext b
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' r ψ := by
    ext b
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv ψ := by
    ext b
    have hmul : starRingEnd ℂ (d b) * d b = 1 := by
      simpa only [Complex.normSq_eq_norm_sq, hd b, one_pow, Complex.ofReal_one] using
        Complex.conj_mul' (d b)
    simp only [← mul_assoc, hmul, one_mul]
  right_inv ψ := by
    ext b
    have hmul : d b * starRingEnd ℂ (d b) = 1 := by
      simpa only [Complex.normSq_eq_norm_sq, hd b, one_pow, Complex.ofReal_one] using
        Complex.mul_conj' (d b)
    simp only [← mul_assoc, hmul, one_mul]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun b => d b * ψ.ofLp b : EuclideanSpace ℂ Bool)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun b _ => ?_
      rw [norm_mul, hd b, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `diagBool d hd φ`. -/
@[simp] theorem diagBool_apply (d : Bool → ℂ) (hd : ∀ b, ‖d b‖ = 1)
    (φ : EuclideanSpace ℂ Bool) (b : Bool) :
    (diagBool d hd φ).ofLp b = d b * φ.ofLp b :=
  rfl

/-- Diagonal phase unitary on a `Bool` response qubit: `|b⟩ ↦ (-1)^{b && bit} |b⟩`.
Specializing `valueOracle` and `runValue` to `phaseStep` on `State N W = ValueState (Fin N) Bool W`
recovers `Cslib.Quantum.phaseOracle` and `Cslib.Quantum.run`. -/
@[expose] noncomputable def phaseStep (bit : Bool) :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  diagBool (fun b => if b && bit then (-1 : ℂ) else 1) fun b => by
    cases bit <;> cases b <;> simp

/-- Coordinate evaluation of `phaseStep bit φ`. -/
@[simp] theorem phaseStep_apply (bit : Bool) (φ : EuclideanSpace ℂ Bool) (b : Bool) :
    (phaseStep bit φ).ofLp b = (if b && bit then (-1 : ℂ) else 1) * φ.ofLp b :=
  rfl

/-- The state after `t` queries of a value-query algorithm `U` starting from `ψ₀` on input
`x : ι → α`. -/
@[expose] noncomputable def runValue
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x : ι → α) : ℕ → ValueState ι V W
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (valueOracle step x (runValue step U ψ₀ x t))

/-- Value-query algorithms preserve norms. -/
theorem norm_runValue (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (x : ι → α) (t : ℕ) :
    ‖runValue step U ψ₀ x t‖ = ‖ψ₀‖ := by
  induction t with
  | zero => exact (U 0).norm_map ψ₀
  | succ t ih => rw [runValue, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, ih]

/-- On `State N W = ValueState (Fin N) Bool W`, `valueOracle phaseStep` agrees with the controlled
phase oracle `phaseOracle`. -/
@[simp] theorem valueOracle_phaseStep {N : ℕ} (x : Fin N → Bool) (ψ : State N W) :
    valueOracle phaseStep x ψ = phaseOracle x ψ := by
  ext ⟨i, b, w⟩
  simp [valueOracle_apply, phaseStep_apply]

/-- On `State N W = ValueState (Fin N) Bool W`, `runValue phaseStep` agrees with the phase-query
execution `run`. -/
@[simp] theorem runValue_phaseStep {N : ℕ}
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : Fin N → Bool) (t : ℕ) :
    runValue phaseStep U ψ₀ x t = run U ψ₀ x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runValue, run, ih]

end ValueModel

end Cslib.Quantum
