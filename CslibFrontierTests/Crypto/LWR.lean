/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.LWR
public import CslibFrontier.Crypto.Computational.LWR.Concrete
public import CslibFrontier.Crypto.Computational.LWR.PRF
public import CslibFrontier.Crypto.Computational.LWR.Reduction
public import CslibFrontier.Crypto.Computational.LWR.RoundingBorder
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.PPT

/-!
# Concrete Witnesses and Non-Vacuity Tests for LWR, Reduction, and LWR PRFs

External-module witnesses and failing-instance refutations for
`CslibFrontier.Crypto.Computational.LWR`:

1. **Concrete parameter & arithmetic witness (`q = 16, p = 4, B = 1`)** (`witness_lwr_q16_p4_B1`):
   verifies `4 ∣ 16`, exact uniformity (`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and
   explicit almost key-homomorphic error vectors attaining both nonzero outcomes `-1` and `+1` in
   `{-1, 0, 1} ⊆ ZMod 4`.
2. **Joint satisfiability and theorem instantiation** (`lwr_reduction_params_satisfiable`,
   `lwr_ggm_params_satisfiable`, `lwr_romPRF_params_satisfiable`): verifies every non-hardness
   hypothesis of `decisionModuleLWR_of_decisionModuleLWE`,
   `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`, and
   `lwrRomWordPRF_secure_of_decisionModuleLWRWith` on explicit polynomial-time schedules and
   instantiates each theorem end-to-end.
3. **Failing-instance non-vacuity refutations**:
   - `not_decisionModuleLWRWith_zeroDim` & `not_decisionModuleLWR_zeroDim`: delegate to
     `ModuleLWR.not_decisionModuleLWRWith_of_zeroSample` at rank `d = 0`
     (`m = 1`, `n = 1`, `q = 2`, `p = 2`).
   - `not_fixedMatrixBinaryLWR_zero`: delegates to `not_fixedMatrixBinaryLWR_of_zeroMatrix` at zero
     matrix `A = 0` (`m = 1`, `q = 2`, `wp = 1`).
4. **Concrete bounds, finite-control transfers, and sharpness witnesses** (`LWR.Concrete`):
   verifies a concrete rounding-slack `< 1` regime (`q = 16, p = 4, B = 1`), finite-control
   `ModuleLWE → ModuleLWR` transfers and asymptotic recovery, LWR-GGM-PRF and LWR-ROM-PRF
   concrete bounds, `1`-query ROM-PRF refutations, and boundary tests at varying `m κ = κ`
   (including `m 0 = 0`).
-/

public section

namespace CslibFrontierTests.Crypto.LWR

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Matrix NNReal

/-! ### Concrete Arithmetic & Rounding Witness -/

/-- **Concrete non-vacuity witness** at `q = 16, p = 4, B = 1`: `4 ∣ 16`, exact uniformity
(`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and concrete almost key-homomorphic pairs
attaining nonzero errors `-1` and `+1` in `{-1, 0, 1} ⊆ ZMod 4`. -/
theorem witness_lwr_q16_p4_B1 :
    letI := Classical.decPred (IsRoundingBorder 16 4 1)
    4 ∣ 16 ∧
    dist ((PMF.uniformOfFintype (ZMod 16)).map (ZMod.modulusSwitch 4))
      (PMF.uniformOfFintype (ZMod 4)) = 0 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card ≤ 2 * 1 * 4 ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![1, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 1]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = -1 ∧ err ≠ 0) ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![2, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 15]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = 1 ∧ err ≠ 0) := by
  classical
  have hdvd : 4 ∣ 16 := by decide
  have hcard : (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 := by
    rw [show (Finset.univ : Finset (ZMod 16)).filter (IsRoundingBorder 16 4 1) =
        (Finset.univ : Finset (ZMod 16)).filter fun x =>
          lwrIsBorderBool 16 4 1 x.val = true from by
      ext x
      simp [lwrIsBorderBool_eq_true_iff (by omega : 0 < 4) (by omega : 4 ≤ 16)]]
    decide
  have hsw (k : ℤ) : ZMod.modulusSwitch 4 (k : ZMod 16) = (lwrRoundInt 16 4 k : ZMod 4) := by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    rfl
  let a : Fin 2 → ZMod 16 := ![1, 1]
  have hpair (s₁ s₂ : Fin 2 → ZMod 16) (k₁ k₂ k₃ : ℤ) (e : ZMod 4)
      (h1 : a ⬝ᵥ s₁ = k₁) (h2 : a ⬝ᵥ s₂ = k₂) (h3 : a ⬝ᵥ (s₁ + s₂) = k₃)
      (he : (lwrRoundInt 16 4 k₁ : ZMod 4) + (lwrRoundInt 16 4 k₂ : ZMod 4) -
        (lwrRoundInt 16 4 k₃ : ZMod 4) = e) (hne : e ≠ 0) :
      let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
      err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = e ∧ err ≠ 0 := by
    have herr : ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂)) = e := by
      rw [h1, h2, h3, hsw, hsw, hsw, he]
    exact ⟨lwr_almostKeyHomomorphic (by decide) s₁ s₂ a, herr, by rwa [herr]⟩
  exact ⟨hdvd, dist_modulusSwitch_uniform_eq_zero hdvd, hcard, by omega,
    hpair ![1, 0] ![0, 1] 1 1 2 (-1)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpair ![2, 0] ![0, 15] 2 15 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Joint Non-Vacuity of Reduction and GGM Side Hypotheses -/

/-- All non-hardness side conditions of `decisionModuleLWR_of_decisionModuleLWE` are jointly
satisfiable at `m κ = κ + 1`, `d κ = κ + 1`, `n κ = 1`, `p κ = 4`, `B κ = 1`, `q κ = 2 ^ (κ + 4)`,
with uniform `{-1, 0, 1}` error, and directly imply `DecisionModuleLWR m d n q p` from
`DecisionModuleLWE m d n q noise`. -/
theorem lwr_reduction_params_satisfiable :
    let m : ℕ → ℕ := fun κ => κ + 1
    let d : ℕ → ℕ := fun κ => κ + 1
    let n : ℕ → ℕ := fun _ => 1
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 4
    let B : ℕ → ℕ := fun _ => 1
    let noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)) :=
      fun κ => (PMF.uniformOfFintype (Fin 3)).map fun i : Fin 3 =>
        fun _ => ((i.val : ℤ) - 1 : ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    (∀ κ, p κ ≤ q κ) ∧
    (∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime p encUnary encNat ∧
    ComputableInPolyTime B encUnary encNat ∧
    Negligible (fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ) ∧
    Negligible (fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) ∧
    (DecisionModuleLWE m d n q noise → DecisionModuleLWR m d n q p) := by
  intro m d n q p B noise
  have hpow4 : ∀ κ, 16 ≤ 2 ^ (κ + 4) := fun κ => by
    calc (16 : ℕ) = 2 ^ 4 := by decide
      _ ≤ 2 ^ (κ + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpq : ∀ κ, p κ ≤ q κ := fun κ => by dsimp [p, q]; have := hpow4 κ; omega
  have hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ := by
    intro κ e he j
    simp only [noise, PMF.mem_support_map_iff] at he
    rcases he with ⟨i, _, rfl⟩
    have : NeZero (q κ) := ⟨by positivity⟩
    have hle := ZMod.abs_valMinAbs_intCast_le (q := q κ) ((i.val : ℤ) - 1)
    dsimp [B]
    fin_cases i <;> norm_num at hle ⊢ <;> exact le_trans hle (by decide)
  have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hq : ComputableInPolyTime q encUnary encNat := by
    have hadd : ComputableInPolyTime (fun κ => κ + 4) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (idUnary.prod (ComputableInPolyTime.const 4))
    simpa only [Function.comp_def, q] using ComputableInPolyTime.binary_two_pow.comp hadd
  have hdvd : ∀ κ, p κ ∣ q κ := fun κ => by
    dsimp [p, q]
    rw [show κ + 4 = 2 + (κ + 2) by omega, pow_add, show (2 ^ 2 : ℕ) = 4 by decide]
    exact dvd_mul_right 4 _
  have hborder : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ := by
    dsimp only [m, n, B, p, q]
    have hbase : Negligible fun κ => ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ :=
      PolynomiallyBounded.negligible_div_two_pow
        (PolynomiallyBounded.const 4 |>.mul ((PolynomiallyBounded.id).add (.const 1)))
    have hle : ∀ κ, (((κ + 1) * 1 : ℕ) : ℝ≥0) * ((1 * 4 : ℕ) : ℝ≥0) /
        ((2 ^ (κ + 4) : ℕ) : ℝ≥0) ≤ ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ := by
      intro κ
      have hpowle : (2 : ℝ≥0) ^ κ ≤ 2 ^ (κ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (((κ + 1) * 1 : ℕ) : ℝ≥0) * ((1 * 4 : ℕ) : ℝ≥0) / ((2 ^ (κ + 4) : ℕ) : ℝ≥0)
          = ((4 * (κ + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 4) := by push_cast; ring
        _ ≤ ((4 * (κ + 1) : ℕ) : ℝ≥0) / 2 ^ κ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle
    exact negligible_of_le hbase hle
  have hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := by
    have h0 : (fun κ => ((m κ * n κ : ℕ) : ℝ≥0) *
        (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) = 0 := by
      funext κ
      simp [hdvd κ]
    rw [h0]
    exact negligible_zero
  exact ⟨hpq, hbound, hq, ComputableInPolyTime.const 4, ComputableInPolyTime.const 1,
    hborder, hunif, fun hlwe => decisionModuleLWR_of_decisionModuleLWE hlwe hpq hbound
      hq (ComputableInPolyTime.const 4) (ComputableInPolyTime.const 1) hborder hunif⟩

/-- All non-hardness side conditions of `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`
hold for `m κ = κ`, `wp κ = 2`, `q κ = 16`, and the constant all-`1` matrix, yielding a
`PseudorandomFunction` under `FixedMatrixBinaryLWR m q wp A`. -/
theorem lwr_ggm_params_satisfiable :
    let m : ℕ → ℕ := id
    let wp : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun _ => 16
    let A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)) := fun _ _ _ => 1
    (∀ κ, m κ * wp κ = 2 * κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime wp encUnary encUnary ∧
    ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)) ∧
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits ∧
    (∀ seed : List Bool, (lwrPRG m q wp A seed).length = 2 * seed.length) ∧
    (FixedMatrixBinaryLWR m q wp A → PseudorandomFunction (GGM.eval (lwrPRG m q wp A))) := by
  intro m wp q A
  have hmwp : ∀ κ, m κ * wp κ = 2 * κ := fun κ => by dsimp [m, wp]; ring
  have hq : ComputableInPolyTime q encUnary encNat := ComputableInPolyTime.const 16
  have hwp : ComputableInPolyTime wp encUnary encUnary := ComputableInPolyTime.const 2
  have hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)) := by
    have hval : (fun κ : ℕ => List.ofFn fun _ : Fin (m κ) => List.ofFn fun _ : Fin κ => 1) =
        fun κ : ℕ => List.replicate κ (List.replicate κ 1) := by
      funext κ
      simp [m, List.ofFn_const]
    have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hinner : ComputableInPolyTime (fun κ => List.replicate κ 1) encUnary (encList encNat) :=
      ComputableInPolyTime.replicate idUnary (ComputableInPolyTime.const 1)
    have houter : ComputableInPolyTime (fun κ => List.replicate κ (List.replicate κ 1))
        encUnary (encList (encList encNat)) :=
      ComputableInPolyTime.replicate idUnary hinner
    exact houter.of_enc_eq fun κ => congrArg (encList (encList encNat)) (congrFun hval κ)
  exact ⟨hmwp, hq, hwp, hA, computableInPolyTime_lwrPRG A hq hwp hA, length_lwrPRG A hmwp,
    fun hprg => lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR A hq hwp hmwp hA hprg⟩

/-- The non-hardness input-length side condition `ComputableInPolyTime inLen encUnary encUnary`
of `lwrRomWordPRF_secure_of_decisionModuleLWRWith` holds at `inLen κ = κ + 1`, instantiating the
asymptotic ROM PRF security theorem end-to-end. -/
theorem lwr_romPRF_params_satisfiable :
    let d : ℕ → ℕ := fun κ => κ + 1
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 4
    let inLen : ℕ → ℕ := fun κ => κ + 1
    let secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)) :=
      fun κ => PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ComputableInPolyTime inLen encUnary encUnary ∧
    ((∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
        DecisionModuleLWRWith m d (fun _ => 1) q p
          (fun κ => (secretLaw κ).map fun s j _ => s j)) →
      Game.Indistinguishable
        (lwrRomWordRealGame d q p inLen secretLaw)
        (lwrRomWordIdealGame d q p inLen)
        (IsOraclePPT encBool)) := by
  intro d q p inLen secretLaw
  have idUnary : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinLen : ComputableInPolyTime inLen encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (idUnary.prod (ComputableInPolyTime.const 1))
  exact ⟨hinLen, fun hlwr => lwrRomWordPRF_secure_of_decisionModuleLWRWith hlwr hinLen⟩

/-! ### Failing-Instance Non-Vacuity Refutations -/

/-- **Non-vacuity refutation of `DecisionModuleLWRWith`**: at rank `d = 0` (`m = 1, n = 1,
q = 2, p = 2`), `ModuleLWR.firstCoordZeroDistinguisher` achieves constant advantage `1 / 2`. -/
theorem not_decisionModuleLWRWith_zeroDim
    (secret : (κ : ℕ) → PMF (Fin 0 → Fin 1 → ZMod 2)) :
    ¬ DecisionModuleLWRWith (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
        secret :=
  ModuleLWR.not_decisionModuleLWRWith_of_zeroSample secret
    (Filter.Frequently.of_forall fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one, le_rfl, Or.inl rfl⟩)

/-- **Non-vacuity refutation of `DecisionModuleLWR`**: uniform-secret rank `d = 0` fails
`DecisionModuleLWR`. -/
theorem not_decisionModuleLWR_zeroDim :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2) :=
  not_decisionModuleLWRWith_zeroDim _

/-- **Non-vacuity refutation of `FixedMatrixBinaryLWR`**: for the zero matrix `A = 0` (`m = 1`,
`q = 2`, `wp = 1`), `FixedMatrixBinaryLWR` fails via `not_fixedMatrixBinaryLWR_of_zeroMatrix`. -/
theorem not_fixedMatrixBinaryLWR_zero :
    ¬ FixedMatrixBinaryLWR (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) :=
  not_fixedMatrixBinaryLWR_of_zeroMatrix (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0)
    (Filter.Frequently.of_forall fun _ => ⟨Nat.zero_lt_one, le_rfl, rfl⟩)

/-! ### Concrete LWR Bounds, Finite-Control Transfers, and Sharpness -/

section LWRConcrete

example : (1 / 8 : ℝ≥0) + (1 / 8 : ℝ≥0) + ModuleLWR.roundingSlack 1 1 16 4 1 < 1 := by
  simp [ModuleLWR.roundingSlack]
  norm_num

example
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4))) κ =>
        ModuleLWE.realGame (PMF.uniformOfFintype _)
          (PMF.pi fun _ => (PMF.uniformOfFintype (Fin 3)).map fun i : Fin 3 =>
            fun _ => ((i.val : ℤ) - 1 : ZMod (2 ^ (κ + 4)))) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
        (fun κ => 2 ^ (κ + 4)))
      εLWE)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof) :
    DecisionModuleLWR (fun κ => κ + 1) (fun κ => κ + 1) (fun _ => 1)
      (fun κ => 2 ^ (κ + 4)) (fun _ => 4) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hpq, hbound, hq, hp, hB, hborder, hunif, _⟩ := lwr_reduction_params_satisfiable
  have ⟨_, _, _, _, _, _, _, _, hconc⟩ :=
    decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq
      (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j) hq hp hB
  let _ := hconc
  exact decisionModuleLWRWith_of_moduleLWEWith_controlWithin hLWE hneg hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

example
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    ComputationallyIndistinguishable
        (generatorEnsemble (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
        (fun κ => BitString.uniformList (2 * κ)) ∧
      PseudorandomFunction
        (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1))) := by
  obtain ⟨hmwp, hq, hwp, hA, _, _, _⟩ := lwr_ggm_params_satisfiable
  obtain ⟨_, _, _, _, _, _, hpack⟩ :=
    lwrPRG_controlWithin_of_fixedMatrixControlWithin (m := id) (q := fun _ => 16)
      (wp := fun _ => 2) (fun _ _ _ => 1) hwp hmwp hprg
  have hgen : ComputationallyIndistinguishable
      (generatorEnsemble (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
      (fun κ => BitString.uniformList (2 * κ)) :=
    indistinguishable_of_controlWithin hpack fun prof hprof =>
      hneg _ (ControlTime.polynomiallyBounded_prepareSteps hprof)
  have hfixed : FixedMatrixBinaryLWR id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) :=
    indistinguishable_of_controlWithin hprg hneg
  exact ⟨hgen, lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR (fun _ _ _ => 1) hq hwp hmwp hA
    hfixed⟩

example (adversary : OracleDistinguisher) (hadversary : IsOraclePPT encBool adversary) (κ : ℕ)
    (hqueries : (adversary κ []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval
        (prfRealGame id (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
          adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) =
      dyadicSize κ * dyadicSize 1 *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
              adversary (fun _ => 1) κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
              adversary (fun _ => 1) κ)) ∧
      Game.advantage (ProbComp.eval
          (prfRealGame id (GGM.eval (lwrPRG id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)))
            adversary κ))
          (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
        ∑ depth ∈ Finset.range κ, ∑ split ∈ Finset.range 1,
          Game.advantage
            (distinguishingGame
              ((lwrPRGOutputDist id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) κ).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
                adversary depth split 1 κ))
            (distinguishingGame
              ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
                adversary depth split 1 κ)) ∧
      IsPPT encBool
        (lwrGGMDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
          adversary (fun _ => 1)) ∧
      IsPPT encBool
        (lwrGGMSpliceDistinguisher id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1)
          adversary 0 0 1) := by
  obtain ⟨hmwp, hq, hwp, hA, _, _, _⟩ := lwr_ggm_params_satisfiable
  exact ⟨lwrGGM_advantage_eq (fun _ _ _ => 1) κ (hmwp κ) adversary (fun _ => 1) hqueries,
    lwrGGM_advantage_le_doubleHybrid (fun _ _ _ => 1) κ (hmwp κ) adversary 1 hqueries,
    isPPT_lwrGGMDistinguisher (fun _ _ _ => 1) hq hwp hA hadversary (ComputableInPolyTime.const 1),
    isPPT_lwrGGMSpliceDistinguisher (fun _ _ _ => 1) hq hwp hA hadversary 0 0 1⟩

example
    (secretLaw : (κ : ℕ) → PMF (Fin (κ + 1) → ZMod (2 ^ (κ + 4))))
    {κ q : ℕ} (errorLaw : PMF (Fin q → Fin 1 → ZMod (2 ^ (κ + 4))))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound 1 e)
    {A : LWRRomAdversary} (hA : (A κ []).IsQueryBounded q) :
    Game.advantage
        (lwrRomWordRealGame (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
          secretLaw A κ)
        (lwrRomWordIdealGame (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
          A κ) ≤
      ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.roundedDistinguisher 4
            (lwrRomWordDistinguisher (fun _ => q) (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4))
              (fun _ => 4) (fun κ => κ + 1) A κ)) +
        ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.borderDistinguisher 4 1) +
        ModuleLWR.roundingSlack q 1 (2 ^ (κ + 4)) 4 1 := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hpq, _, _, _, _, _, _, _⟩ := lwr_reduction_params_satisfiable
  exact lwrRomWordPRF_advantage_le_moduleLWE (fun _ => q) (fun κ => κ + 1) (fun κ => 2 ^ (κ + 4))
    (fun _ => 4) (fun κ => κ + 1) (fun _ => 1) secretLaw κ errorLaw (hpq κ) hB A hA

example :
    haveI : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
    ¬ Game.IndistinguishableWithin
      (lwrRomWordRealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1))
      (fun κ (_ : Unit) A => (A κ []).IsQueryBounded 1)
      (fun _ _ => 1 / 2) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  exact not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample (fun _ => 0)
    (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1) _ (κ := 0) (r := ())
    (isQueryBounded_lwrRomFirstZeroDistinguisher (fun κ => κ + 1) 0 [])
    (Or.inl rfl) (lt_tsub_iff_left.mpr (by norm_num))

example :
    ¬ Game.Indistinguishable
      (lwrRomWordRealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1))
      (IsOraclePPT encBool) := by
  obtain ⟨hinLen, _⟩ := lwr_romPRF_params_satisfiable
  exact not_lwrRomWordPRF_of_zeroSample (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
    _ hinLen (Filter.Frequently.of_forall fun _ => ⟨le_rfl, Or.inl rfl⟩)

-- Non-uniform-dimension (`m 0 = 0`, `0 < m κ` for `κ ≥ 1`) finite-control and asymptotic breaks,
-- plus varying-modulus (`q κ = κ + 3, wp κ = 2`) `FixedMatrixBinaryLWR` control refutation:
example :
    (ModuleLWR.firstCoordZeroDistinguisher id (fun _ => 0) (fun _ => 1) (fun _ => 2)
      (fun _ => 2)).IsPPT ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ModuleLWR.Distinguisher id (fun _ => 0) (fun _ => 1) (fun _ => 2)
          (fun _ => 2)) n => ModuleLWR.realGame 2 (PMF.uniformOfFintype _) (D n))
        (fun D n => ModuleLWR.randomGame 2 (D n))
        (ModuleLWR.WithinControl id (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2))
        (fun _ _ => 1 / 3) ∧
      ¬ DecisionModuleLWRWith id (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype _) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((lwrPRGOutputDist (fun κ => κ + 1) (fun κ => κ + 3) (fun _ => 2) (fun _ => 0) n).map
            fun v => encList encNat (List.ofFn fun i => (v i).val))
          (D n))
        (fun D n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (n + 1) → ZMod (2 ^ 2))).map
            fun v => encList encNat (List.ofFn fun i => (v i).val))
          (D n))
        WithinDistinguisherControl (fun _ _ => 1 / 2) := by
  refine ⟨ModuleLWR.isPPT_firstCoordZeroDistinguisher,
    ModuleLWR.not_controlWithin_of_zeroSample (m := id) (d := fun _ => 0) (n := fun _ => 1)
      (q := fun _ => 2) (p := fun _ => 2) (fun _ => PMF.uniformOfFintype _)
      (κ := 1) Nat.zero_lt_one Nat.zero_lt_one (Or.inl rfl)
      (fun _ _ => lt_tsub_iff_left.mpr (by norm_num)),
    ModuleLWR.not_decisionModuleLWRWith_of_zeroSample _
      ((Filter.eventually_atTop.mpr ⟨1, fun _ hκ =>
        ⟨hκ, Nat.zero_lt_one, le_rfl, Or.inl rfl⟩⟩).frequently),
    not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix (fun κ => κ + 1) (fun κ => κ + 3)
      (fun _ => 2) (fun _ => 0) (κ := 0) Nat.zero_lt_one rfl
      (fun _ _ => lt_tsub_iff_left.mpr (by norm_num))⟩

end LWRConcrete

end CslibFrontierTests.Crypto.LWR
