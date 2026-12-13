/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Crypto.Computational.MLDSA.ResponseBinding
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Tests for word-level ML-DSA response binding and `HermiteModuleSIS`

Exercises:
1. Nonvacuity of `HermiteModuleSIS` (both zero-rank and modulus-bound instances).
2. External `module` usability (without `import all`) of the exposed `ResponsePair.decode` on
   non-`encode` words (empty, malformed, out-of-range residues, and truncated lists).
3. Concrete closed input-reading witnesses on `growingFamily` for both
   `ResponseBindingFamily.Finder.IsPPT` (both via `Finder.ofWord` and directly as a typed
   matrix-reading finder using exposed `ResponsePair.encode`) and
   `ModuleSISParams.HermiteSolver.IsPPT` (via `isPPT_responseCollisionSolver`), plus headline
   nonvacuity on a zero-row family where response-collision finding succeeds with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLDSAResponseBinding

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Nonvacuity of `HermiteModuleSIS` -/

/-- Degenerate `ModuleSISParams` with zero rows (`d = 0, k = 1, n = 1, q = 5, β = 1`). -/
private def zeroRankParams : ModuleSISParams where
  n _ := 1
  d _ := 0
  k _ := 1
  q _ := 5
  β _ := 1
  hq _ := inferInstance

/-- Constant solver returning the all-ones vector for `zeroRankParams`. -/
private def zeroRankSolver : zeroRankParams.HermiteSolver := fun _ _ => pure 1

/-- With zero rows, `zeroRankSolver` wins `hermiteExperiment` with probability `1` in constant
time, witnessing that `HermiteModuleSIS` is not vacuous. -/
theorem not_hermiteModuleSIS_zeroRank : ¬HermiteModuleSIS zeroRankParams := fun h => by
  have hwin (κ : ℕ) : ModuleSIS.hermiteAdvantage (zeroRankParams.β κ) (zeroRankSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 1 1 :=
      ⟨by decide, by decide, funext fun i => i.elim0⟩
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment zeroRankSolver zeroRankParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h zeroRankSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const (ModuleSIS.encodeVec (1 : Fin 1 → Fin 1 → ℤ))).isPPTOn.congr
    fun _ => rfl

/-- Positive-rank `ModuleSISParams` whose norm bound equals the modulus
(`d = k = n = 1, q = β = 5`). -/
private def boundAtModulusParams : ModuleSISParams where
  n _ := 1
  d _ := 1
  k _ := 1
  q _ := 5
  β _ := 5
  hq _ := inferInstance

/-- Constant solver returning `(5, 0)`, in the kernel of `[I | A]` modulo `5` for every `A`. -/
private def modulusSolver : boundAtModulusParams.HermiteSolver :=
  fun _ _ => pure ![![5], ![0]]

/-- With `β = q = 5` and positive rank `d = 1`, `modulusSolver` always succeeds. -/
theorem not_hermiteModuleSIS_boundAtModulus : ¬HermiteModuleSIS boundAtModulusParams := fun h => by
  have hwin (κ : ℕ) :
      ModuleSIS.hermiteAdvantage (boundAtModulusParams.β κ) (modulusSolver κ) = 1 := by
    have hsol (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 5)) :
        ModuleSIS.IsSolution (ModuleSIS.hermiteMatrix A) 5 ![![5], ![0]] := by
      refine ⟨by decide, by decide, ?_⟩
      have hzero : (fun j s => ((![![5], ![0]] : Fin 2 → Fin 1 → ℤ) j s : ZMod 5)) = 0 := by
        funext a b; fin_cases a <;> fin_cases b <;> decide
      rw [hzero, moduleSISMap_zero]
    unfold ModuleSIS.hermiteAdvantage ModuleSIS.hermiteExperiment modulusSolver boundAtModulusParams
    dsimp only
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hsol, decide_true,
      PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  refine not_negligible_const one_ne_zero ((h modulusSolver ?_).congr hwin)
  exact (ComputableInPolyTime.const
    (ModuleSIS.encodeVec (![![5], ![0]] : Fin 2 → Fin 1 → ℤ))).isPPTOn.congr fun _ => rfl

/-! ### 2. Executable `ResponsePair.decode` checks on non-`encode` words -/

private abbrev decodeTestParams : Params where
  n := 2
  q := 17
  k := 1
  ℓ := 1
  η := 1
  γ₁ := 8
  γ₂ := 2
  τ := 1
  β := 1

-- Empty, malformed, and truncated/unreduced non-`encode` words decode totally without `import all`.
example :
    (ResponsePair.decode decodeTestParams []).t = 0 ∧
    (ResponsePair.decode decodeTestParams []).first.z = 0 ∧
    (ResponsePair.decode decodeTestParams []).first.h = (fun _ _ => false) ∧
    (ResponsePair.decode decodeTestParams []).first.c = 0 ∧
    (ResponsePair.decode decodeTestParams [true, false, true]).second.z = 0 := by
  decide +kernel

example :
    let w := encProd encPolyVecResidues encBits ([[19]], [])
    (ResponsePair.decode decodeTestParams w).t 0 0 = (2 : ZMod 17) ∧
    (ResponsePair.decode decodeTestParams w).t 0 1 = 0 ∧
    (ResponsePair.decode decodeTestParams w).first.h 0 0 = false := by
  decide +kernel

/-! ### 3. Growing-parameter input-reading PPT witnesses and headline nonvacuity -/

private abbrev growingParams (κ : ℕ) : Params where
  n := κ + 1
  q := 12 * (κ + 1) + 1
  k := κ + 1
  ℓ := κ + 1
  η := 1
  γ₁ := 8 * (κ + 1)
  γ₂ := 2
  τ := 1
  β := 1

/-- A growing-parameter family with `n = k = ℓ = κ + 1`, `q = 12 (κ + 1) + 1`, `γ₂ = 2`, `d = 2`. -/
private def growingFamily : ResponseBindingFamily where
  params := growingParams
  d _ := 2
  valid κ :=
    { one_lt_q := by dsimp [growingParams]; omega
      γ₂_pos := by dsimp [growingParams]; omega
      two_mul_γ₂_dvd := ⟨3 * (κ + 1), by dsimp [growingParams]; omega⟩
      τ_mul_η_le_β := by dsimp [growingParams]; omega
      two_mul_β_lt_q := by dsimp [growingParams]; omega }
  four_mul_γ₂_lt_q κ := by dsimp [growingParams]; omega

private theorem growingFamily_isPolyTime : growingFamily.IsPolyTime where
  n := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  k := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  ℓ := ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  q := by
    change ComputableInPolyTime (fun κ : ℕ => 12 * (κ + 1) + 1) encUnary encNat
    have hκ : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 12) hκ)
      (ComputableInPolyTime.const 1)
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

/-- Concrete input-reading word finder on `growingFamily` that echoes the encoded matrix word back
through `ResponsePair.decode`. -/
private def growingWordFinder : growingFamily.Finder :=
  ResponseBindingFamily.Finder.ofWord growingFamily fun _ w => pure w

/-- Concrete closed input-reading witness for `ResponseBindingFamily.Finder.IsPPT` across growing
parameters (`n = k = ℓ = κ + 1`, `q = 12 (κ + 1) + 1`). -/
theorem growingWordFinder_isPPT : growingWordFinder.IsPPT :=
  ResponseBindingFamily.Finder.isPPT_ofWord growingFamily_isPolyTime
    (ComputableInPolyTime.snd encUnary encBits).isPPTOn

/-- Concrete closed input-reading witness for `ModuleSISParams.HermiteSolver.IsPPT` across growing
parameters, certified through `isPPT_responseCollisionSolver`. -/
theorem growingHermiteSolver_isPPT :
    ModuleSISParams.HermiteSolver.IsPPT (M := growingFamily.msisParams)
      (fun κ => responseCollisionSolver (growingWordFinder κ) (growingFamily.d κ)) :=
  isPPT_responseCollisionSolver growingFamily_isPolyTime growingWordFinder_isPPT

/-- Concrete input-reading typed finder on `growingFamily`: copies column `0` of the challenge
matrix `A` into the public vector `t` across growing dimensions, constructed directly as a typed
`ResponsePair` without routing through `Finder.ofWord`. -/
private def growingTypedFinder : growingFamily.Finder := fun κ A =>
  pure
    { t := fun i => A i ⟨0, Nat.succ_pos κ⟩
      first := { z := 0, h := fun _ _ => false, c := 0 }
      second := { z := 0, h := fun _ _ => false, c := 0 } }

/-- External `module` clients without `import all` can directly certify `Finder.IsPPT` for a
non-constant matrix-reading typed finder across growing parameters using exposed
`ResponsePair.encode`. -/
theorem growingTypedFinder_isPPT : growingTypedFinder.IsPPT := by
  have hwords : ComputableInPolyTime (ModuleSISParams.Input.words (M := growingFamily.msisParams))
      growingFamily.msisParams.encInput (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hκ : ComputableInPolyTime (fun x : growingFamily.msisParams.Input => x.secParam + 1)
      growingFamily.msisParams.encInput encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.fst encUnary encBits).comp hwords)
      (ComputableInPolyTime.const 1)
  have hrows : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
          ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix)))
      growingFamily.msisParams.encInput (encList encPolyVecResidues) :=
    ComputableInPolyTime.entryResidues hκ hκ hκ
      ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp hwords))
  have ht : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        (ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
          ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix))).map
          fun row => row.getD 0 [])
      growingFamily.msisParams.encInput encPolyVecResidues :=
    ComputableInPolyTime.mapWithInput hrows
      (ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) [])
  have hzeroPoly : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input => List.replicate (x.secParam + 1) (0 : ℕ))
      growingFamily.msisParams.encInput (encList encNat) :=
    ComputableInPolyTime.replicate hκ (ComputableInPolyTime.const 0)
  have hzeroVec : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) (0 : ℕ)))
      growingFamily.msisParams.encInput encPolyVecResidues :=
    ComputableInPolyTime.replicate hκ hzeroPoly
  have hfalseHint : ComputableInPolyTime
      (fun x : growingFamily.msisParams.Input =>
        List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) false))
      growingFamily.msisParams.encInput ResponsePair.encHint :=
    ComputableInPolyTime.replicate hκ
      (ComputableInPolyTime.replicate hκ (ComputableInPolyTime.const false))
  have hsig := hzeroVec.prod (hfalseHint.prod hzeroPoly)
  refine (ht.prod (hsig.prod hsig)).encoding_comp.isPPTOn.congr fun x => ?_
  have hcol :
      (ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
        ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix))).map
        (fun row => row.getD 0 []) =
      polyVecResidues (fun i => x.matrix i ⟨0, Nat.succ_pos x.secParam⟩) := by
    have hent := ModuleLWE.entryResidues_encodeMatrix x.matrix
    change ModuleLWE.entryResidues (x.secParam + 1) (x.secParam + 1) (x.secParam + 1)
      ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix x.matrix)) = _
      at hent
    rw [hent, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    dsimp only [Function.comp_apply]
    simp [polyVecResidues, List.getD_eq_getElem?_getD, ResponseBindingFamily.msisParams,
      growingFamily]
  have hzp : List.replicate (x.secParam + 1) (0 : ℕ) =
      polyResidues (0 : Fin (x.secParam + 1) → ZMod (growingParams x.secParam).q) := by
    simp [polyResidues, List.replicate_succ]
  have hzv : List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) (0 : ℕ)) =
      polyVecResidues (0 : Fin (x.secParam + 1) → Fin (x.secParam + 1) →
        ZMod (growingParams x.secParam).q) := by
    rw [hzp]; simp [polyVecResidues, List.replicate_succ]
  have hfh : List.replicate (x.secParam + 1) (List.replicate (x.secParam + 1) false) =
      List.ofFn fun (_ : Fin (x.secParam + 1)) =>
        List.ofFn fun (_ : Fin (x.secParam + 1)) => false := by
    simp only [List.ofFn_const]
  simp only [growingTypedFinder, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
    ResponsePair.encode, Function.comp_apply]
  rw [hcol, hzv, hfh, hzp]
  rfl

private abbrev zeroRowParam : Params where
  n := 1
  q := 17
  k := 0
  ℓ := 1
  η := 1
  γ₁ := 4
  γ₂ := 2
  τ := 1
  β := 1

/-- Constant zero-row `ResponseBindingFamily` where every matrix admits a trivial collision. -/
private abbrev zeroRowFamily : ResponseBindingFamily where
  params _ := zeroRowParam
  d _ := 2
  valid _ := ⟨by decide, by decide, by decide, by decide, by decide⟩
  four_mul_γ₂_lt_q _ := by decide

private theorem zeroRowFamily_isPolyTime : zeroRowFamily.IsPolyTime where
  n := ComputableInPolyTime.const 1
  k := ComputableInPolyTime.const 0
  ℓ := ComputableInPolyTime.const 1
  q := ComputableInPolyTime.const 17
  γ₂ := ComputableInPolyTime.const 2
  d := ComputableInPolyTime.const 2

private def zeroRowPair : ResponsePair zeroRowParam where
  t := Fin.elim0
  first := { z := 0, h := Fin.elim0, c := 0 }
  second := { z := fun _ _ => 1, h := Fin.elim0, c := 0 }

private def zeroRowFinder : zeroRowFamily.Finder := fun _ _ => pure zeroRowPair

/-- The asymptotic headline refutes `HermiteModuleSIS zeroRowFamily.msisParams`, showing that both
the hypotheses of `negligible_responseCollisionGame_of_hermiteModuleSIS` and its conclusion are
non-vacuous. -/
theorem not_hermiteModuleSIS_zeroRowFamily : ¬HermiteModuleSIS zeroRowFamily.msisParams :=
  fun hMSIS => by
    have hwin (κ : ℕ) :
        (responseCollisionGame (zeroRowFinder κ) (zeroRowFamily.d κ)).succProbability = 1 := by
      have hcond (A : Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17)) :
          zeroRowPair.first ≠ zeroRowPair.second ∧
            zeroRowPair.first.c = zeroRowPair.second.c ∧
            zeroRowPair.first.recover 2 ⟨A, zeroRowPair.t⟩ =
              zeroRowPair.second.recover 2 ⟨A, zeroRowPair.t⟩ ∧
            ResponseShort zeroRowParam zeroRowPair.first.z ∧
            ResponseShort zeroRowParam zeroRowPair.second.z := by
        refine ⟨?_, rfl, funext fun i => i.elim0, ?_, ?_⟩
        · intro heq
          exact (by decide : (0 : ZMod 17) ≠ 1)
            (congrArg (fun σ : CompressedSignature zeroRowParam => σ.z 0 0) heq)
        · intro i j; fin_cases i; fin_cases j; decide
        · intro i j; fin_cases i; fin_cases j; decide
      simp only [responseCollisionGame, zeroRowFinder, ProbComp.eval_pure,
        PMF.map, PMF.pure_bind, Function.comp_apply, Game.succProbability]
      trans (((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (Fin 1 → ZMod 17))).bind
        fun _ => PMF.pure true) true).toNNReal
      · refine congrArg (fun g : PMF Bool => (g true).toNNReal) ?_
        refine congrArg ((PMF.uniformOfFintype _).bind) (funext fun A => ?_)
        refine congrArg PMF.pure ?_
        exact (fun {p} {s : Decidable p} => @decide_eq_true p s) (hcond A)
      · simp [PMF.bind_const]
    have hfind : zeroRowFinder.IsPPT :=
      (ComputableInPolyTime.const (ResponsePair.encode zeroRowPair)).isPPTOn.congr fun _ => rfl
    exact not_negligible_const one_ne_zero
      ((negligible_responseCollisionGame_of_hermiteModuleSIS zeroRowFamily_isPolyTime hMSIS
        hfind).congr hwin)

end CslibFrontierTests.Crypto.MLDSAResponseBinding
