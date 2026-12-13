/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.KZG
public import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.Negligible

/-!
# Tests and Non-Vacuity Witnesses for Computational KZG Security

Covers word-level KZG algorithms, algebraic bridges, and non-vacuity refutations for
`CslibFrontier.Crypto.Computational.KZG`:

1. **Concrete `ZMod 11` word-level check:** `kzgSetupWord` agreement with `kzgSRSToWord`.
2. **Non-vacuity refutations:** `not_tSDH_const` (`TSDH` fails on constant group parameters),
   `not_evalBindingSecure_brokenSRS` (`EvalBindingSecure` fails with probability `1` at
   `g1Tau = 0`), `not_evalBindingSecure_const` (`EvalBindingSecure` fails for `kzgHonestSetup`
   on fixed `d`), and `not_tSDH_testPairing` (`TSDH` fails on `testPairing` for every `setup` and
   `deg` via an input-reading adversary).
3. **Input-reading PPT witnesses and zero-advantage check:** `testPairingEvalBindingAdversary`
   reads `secParam`, `degree`, `groupParameters`, and `srs.g1Tau`, is certified as
   `EvalBindingAdversary.IsPPT`, and passes through `isPPT_evalBindingToTSDH`;
   `succProbability_evalBindingGame_trivialSameVal` checks zero win probability for a same-value
   adversary.
-/

public section

namespace CslibFrontierTests.Crypto.KZGSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open CslibFrontierTests.Crypto.KZG CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM Polynomial
open scoped ENNReal NNReal

section ConcreteZMod11

local instance : Fact (Nat.Prime 11) := ⟨d11.property⟩

example :
    kzgSetupWord testPairing d11 3 7 =
      ⟨([1, 7, 5, 2] : List ℕ).map Nat.bits, Nat.bits 7,
        ([1, 7, 5, 2] : List ℕ).map Nat.bits⟩ := by
  rw [kzgSetupWord_eq_toWord]
  simp only [kzgSRSToWord, KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator,
    primeFields, self, smul_eq_mul, mul_one, KZGSRSWord.mk.injEq]
  exact ⟨by decide, by decide, by decide⟩

end ConcreteZMod11

section NonVacuity

private def tsdhGuessOneAdversary (P : PairingGroupFamily) : P.TSDHAdversary :=
  fun _ d _ _ => pure ⟨0, P.G₀.generator d⟩

private theorem tsdhGuessOneAdversary_isPPT (P : PairingGroupFamily) :
    (tsdhGuessOneAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
      tsdhGuessOneAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => pure ⟨0, P.G₀.encode x.groupParameters
        (P.G₀.generator x.groupParameters)⟩ := by
    funext x
    simp [tsdhGuessOneAdversary, TSDHOutput.encode]
  rw [TSDHAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have hw := P.G₀.computableInPolyTime_encode_generator hd
  exact ((encTSDHOutputWord_mk_polyTime (.const 0) hw).of_enc_eq fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.TSDH` fails for every constant group setup `fun _ => PMF.pure d` because
guessing `τ = 1` wins with constant nonzero probability `1 / P.G₀.order d`. -/
theorem not_tSDH_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.TSDH (fun _ => PMF.pure d) (fun _ => deg) := by
  intro hTSDH
  have hneg := hTSDH (tsdhGuessOneAdversary P) (tsdhGuessOneAdversary_isPPT P)
  have hbound (n : ℕ) :
      ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) ≤
        (P.tsdhGame (fun _ => PMF.pure d) (fun _ => deg)
          (tsdhGuessOneAdversary P) n).succProbability := by
    have happly : (1 : ℝ≥0∞) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0∞) ≤
        (P.tsdhGame (fun _ => PMF.pure d) (fun _ => deg) (tsdhGuessOneAdversary P) n) true := by
      simp only [tsdhGame, tsdhGuessOneAdversary, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
        PMF.uniformOfFintype_apply]
      refine le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))
      simp [KZGSRS.setup, P.pair_generator, one_div]
    have hcard : Fintype.card (ZMod (P.G₀.order d)) = P.G₀.order d := by
      have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
      exact ZMod.card (P.G₀.order d)
    rw [hcard] at happly
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) happly
    change ((1 / (P.G₀.order d : ℝ≥0∞)).toNNReal : ℝ≥0) ≤ _ at hnn
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast] at hnn
    exact hnn
  have hnot : ¬ Negligible fun _ : ℕ => ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
    not_negligible_const
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
  exact hnot (by negligible using hbound)

private def brokenEquivAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 1, 0, 0, 1, P.G₀.generator d⟩

private theorem brokenEquivAdversary_isPPT (P : PairingGroupFamily) :
    (brokenEquivAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      brokenEquivAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput =>
        pure ⟨P.G₀.encode x.groupParameters 0, 1, 0, P.G₀.encode x.groupParameters 0,
          1, P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)⟩ := by
    funext x
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
    simp only [brokenEquivAdversary, map_pure, EvalEquivocation.encode, ZMod.val_zero, ZMod.val_one]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hg0 := P.G₀.computableInPolyTime_encode_generator hd
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 1) (.const 0) h0 (.const 1) hg0).of_enc_eq
    fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.EvalBindingSecure` fails with probability `1` on a degenerate SRS whose
trapdoor `G₁` point is `0` (`KZGSRS.setup P d deg 0`). -/
theorem not_evalBindingSecure_brokenSRS (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩ := by
  intro hSec
  have hneg := hSec (brokenEquivAdversary P) (brokenEquivAdversary_isPPT P)
  have hne : (0 : ZMod (P.G₀.order d)) ≠ 1 := by
    have : Fact (1 < P.G₀.order d) := ⟨(P.G₀.prime_order d).one_lt⟩
    exact zero_ne_one
  have hv1 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 0 0 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hv2 : kzgVerifySingle (KZGSRS.setup P d deg 0) 0 1 1 (P.G₀.generator d) = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp only [KZGSRS.setup, zero_smul, zero_sub, one_smul]
    calc P.pair d (-P.G₀.generator d) (P.G₁.generator d)
        = P.pair d ((-1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((1 : ZMod (P.G₀.order d)) • P.G₁.generator d) := by
          rw [neg_one_smul, one_smul]
      _ = ((-1 : ZMod (P.G₀.order d)) * 1) • P.GT.generator d :=
          P.pair_smul_generator_smul_generator _ _
      _ = ((1 : ZMod (P.G₀.order d)) * -1) • P.GT.generator d := by ring_nf
      _ = P.pair d ((1 : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((-1 : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
          (P.pair_smul_generator_smul_generator _ _).symm
      _ = P.pair d (P.G₀.generator d) (-P.G₁.generator d) := by rw [one_smul, neg_one_smul]
  have hsucc (n : ℕ) :
      (P.evalBindingGame (fun _ => PMF.pure ⟨d, deg, KZGSRS.setup P d deg 0⟩)
        (brokenEquivAdversary P) n).succProbability = 1 := by
    simp [evalBindingGame, brokenEquivAdversary, Game.succProbability, hv1, hv2]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

private def honestGuessOneAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ d _ _ => pure ⟨0, 0, 0, 0, 1, (-1 : ZMod (P.G₀.order d)) • P.G₀.generator d⟩

private theorem honestGuessOneAdversary_isPPT (P : PairingGroupFamily) :
    (honestGuessOneAdversary P).IsPPT := by
  have h : (fun x : P.TSDHInput => EvalEquivocation.encode x.groupParameters <$>
      honestGuessOneAdversary P x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput =>
        pure ⟨P.G₀.encode x.groupParameters 0, 0, 0, P.G₀.encode x.groupParameters 0,
          1, P.G₀.encode x.groupParameters (-P.G₀.generator x.groupParameters)⟩ := by
    funext x
    have : Fact (1 < P.G₀.order x.groupParameters) := ⟨(P.G₀.prime_order x.groupParameters).one_lt⟩
    simp only [honestGuessOneAdversary, map_pure, EvalEquivocation.encode, ZMod.val_zero,
      ZMod.val_one, neg_one_smul]
  rw [EvalBindingAdversary.IsPPT, h]
  have hd := encTSDHInput_groupParameters_polyTime P (ComputableInPolyTime.id')
  have h0 := P.G₀.computableInPolyTime_encode_zero hd
  have hnegG0 := P.G₀.computableInPolyTime_encode_neg hd
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact ((encEvalEquivocationWord_mk_polyTime h0 (.const 0) (.const 0) h0 (.const 1)
    hnegG0).of_enc_eq fun _ => rfl).isPPTOn

/-- `PairingGroupFamily.EvalBindingSecure` fails for `kzgHonestSetup` on any constant group `d`
since guessing `τ = 1` succeeds with probability `≥ 1 / P.G₀.order d - 1 / 2 ^ n`. -/
theorem not_evalBindingSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ) :
    ¬ P.EvalBindingSecure (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg)) := by
  intro hSec
  have hneg := hSec (honestGuessOneAdversary P) (honestGuessOneAdversary_isPPT P)
  have hne : (0 : ZMod (P.G₀.order d)) ≠ 1 := by
    have : Fact (1 < P.G₀.order d) := ⟨(P.G₀.prime_order d).one_lt⟩
    exact zero_ne_one
  have hv1 : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 0 0 = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hv2 : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 1
      ((-1 : ZMod (P.G₀.order d)) • P.G₀.generator d) = true := by
    rw [kzgVerifySingle_eq_true_iff]
    simp [KZGSRS.setup]
  have hideal (n : ℕ) :
      ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) ≤
        (P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n).succProbability + (1 / 2 ^ n : ℝ≥0) := by
    have hadv := P.evalBindingGame_honest_ideal_advantage_le (fun _ => PMF.pure d) (fun _ => deg)
      (honestGuessOneAdversary P) n
    let gHon := P.evalBindingGame (P.kzgHonestSetup (fun _ => PMF.pure d) (fun _ => deg))
      (honestGuessOneAdversary P) n
    let gId := P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
      (honestGuessOneAdversary P) n
    have htri : gId.succProbability ≤ gHon.succProbability + (1 / 2 ^ n : ℝ≥0) := by
      have h1 : gId.succProbability ≤ gHon.succProbability + Game.advantage gHon gId := by
        simpa only [Game.advantage_pure_false, Game.advantage_comm gId gHon, add_comm] using
          Game.advantage_triangle gId gHon (PMF.pure false)
      exact h1.trans (add_le_add le_rfl hadv)
    have hlow : (1 : ℝ≥0∞) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0∞) ≤
        (P.evalBindingGame (P.kzgIdealSetup (fun _ => PMF.pure d) (fun _ => deg))
          (honestGuessOneAdversary P) n) true := by
      simp only [evalBindingGame, kzgIdealSetup, honestGuessOneAdversary, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.bind_map, Function.comp_def, PMF.pure_bind,
        PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply]
      have hv2' : kzgVerifySingle (KZGSRS.setup P d deg 1) 0 0 1 (-P.G₀.generator d) = true := by
        simpa only [neg_one_smul] using hv2
      refine le_trans ?_ (le_tsum _ (1 : ZMod (P.G₀.order d)))
      simp [hne, hv1, hv2', one_div]
    have hcard : Fintype.card (ZMod (P.G₀.order d)) = P.G₀.order d := by
      have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
      exact ZMod.card (P.G₀.order d)
    rw [hcard] at hlow
    have hnn := ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) hlow
    change ((1 / (P.G₀.order d : ℝ≥0∞)).toNNReal : ℝ≥0) ≤ _ at hnn
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_natCast] at hnn
    exact hnn.trans htri
  have hnot : ¬ Negligible fun _ : ℕ => ((1 : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
    not_negligible_const
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
  exact hnot (by negligible using hideal)

end NonVacuity

section Positive

/-- Trivial same-value adversary used to witness zero advantage in
`succProbability_evalBindingGame_trivialSameVal`. -/
@[expose] def trivialSameValAdversary (P : PairingGroupFamily) : P.EvalBindingAdversary :=
  fun _ _ _ _ => pure ⟨0, 0, 0, 0, 0, 0⟩

theorem succProbability_evalBindingGame_trivialSameVal (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (n : ℕ) :
    (P.evalBindingGame srsSetup (trivialSameValAdversary P) n).succProbability = 0 := by
  simp [evalBindingGame, trivialSameValAdversary, Game.succProbability]

/-- Input-reading `EvalBindingAdversary` on `testPairing` that uses `secParam`, `degree`,
`groupParameters`, and `srs.g1Tau` to emit an accepting equivocation with probability `1`. -/
@[expose] def testPairingEvalBindingAdversary : testPairing.EvalBindingAdversary :=
  fun n d deg srs =>
    let c : ZMod d.val := (n + deg : ℕ)
    pure ⟨c, srs.g1Tau + 1, c, 0, c + 1, 1⟩

private theorem testPairingEvalBindingAdversary_isPPT :
    testPairingEvalBindingAdversary.IsPPT := by
  have h :
      (fun x : testPairing.TSDHInput =>
        EvalEquivocation.encode x.groupParameters <$>
          testPairingEvalBindingAdversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : testPairing.TSDHInput =>
        let q := x.groupParameters.val
        let c := (x.secParam + x.degree) % q
        let tau := Decoder.nat.decode
          (decodeKZGSRSWord (encKZGSRS testPairing x.groupParameters x.degree x.srs)).g1Tau
        let pt := (tau + 1) % q
        let v2 := (c + 1) % q
        pure ⟨c.bits, pt, c, (0 : ℕ).bits, v2, (1 % q).bits⟩ := by
    funext x
    have : Fact (1 < x.groupParameters.val) := ⟨x.groupParameters.property.one_lt⟩
    have htau : Decoder.nat.decode
        (decodeKZGSRSWord (encKZGSRS testPairing x.groupParameters x.degree x.srs)).g1Tau =
        x.srs.g1Tau.val := by
      simp only [decodeKZGSRSWord_encKZGSRS, kzgSRSToWord, testPairing,
        PairingGroupFamily.ofSmulGenerator, primeFields, self]
      exact ofBits_bits x.srs.g1Tau.val
    simp only [testPairingEvalBindingAdversary, map_pure, EvalEquivocation.encode, htau,
      testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, self, ZMod.val_natCast,
      ZMod.val_add, ZMod.val_zero, ZMod.val_one, Nat.mod_add_mod,
      Nat.mod_eq_of_lt x.groupParameters.property.one_lt]
  rw [EvalBindingAdversary.IsPPT, h]
  have hn := ComputableInPolyTime.unary_to_binary.comp
    (encTSDHInput_secParam_polyTime testPairing .id')
  have hdeg := ComputableInPolyTime.unary_to_binary.comp
    (encTSDHInput_degree_polyTime testPairing .id')
  have hd := encTSDHInput_groupParameters_polyTime testPairing .id'
  have hq := computableInPolyTime_val.comp hd
  have hc := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hn hdeg) hq
  have htau := Decoder.nat.computableInPolyTime.comp
    (encKZGSRSWord_g1Tau_polyTime
      (computableInPolyTime_decodeKZGSRSWord.comp (encTSDHInput_srs_polyTime testPairing .id')))
  have hpt := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' htau (.const 1)) hq
  have hv2 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hc (.const 1)) hq
  have hcomm := hc.encoding_comp
  have h0 : ComputableInPolyTime (fun _ : testPairing.TSDHInput => (0 : ℕ).bits)
      testPairing.encTSDHInput encBits := .const _
  have h1 := (ComputableInPolyTime.binary_mod' (.const 1) hq).encoding_comp
  exact ((encEvalEquivocationWord_mk_polyTime hcomm hpt hc h0 hv2 h1).of_enc_eq
    fun _ => rfl).isPPTOn

/-- Input-reading `TSDHAdversary.IsPPT` witness obtained by running `evalBindingToTSDH` on
`testPairingEvalBindingAdversary`. -/
theorem isPPT_evalBindingToTSDH_testPairing :
    (testPairing.evalBindingToTSDH testPairingEvalBindingAdversary).IsPPT :=
  isPPT_evalBindingToTSDH testPairing testPairingEvalBindingAdversary_isPPT

/-- `PairingGroupFamily.TSDH` fails on `testPairing` for every `setup` and `deg`, witnessed by the
`srs.g1Tau`-reading reduction `evalBindingToTSDH testPairing testPairingEvalBindingAdversary`. -/
theorem not_tSDH_testPairing (setup : ℕ → PMF testPairing.G₀.Desc) (deg : ℕ → ℕ) :
    ¬ testPairing.TSDH setup deg := by
  intro hTSDH
  have hneg := hTSDH _ isPPT_evalBindingToTSDH_testPairing
  have hsucc (n : ℕ) :
      (testPairing.tsdhGame setup deg
        (testPairing.evalBindingToTSDH testPairingEvalBindingAdversary) n).succProbability = 1 := by
    simp [tsdhGame, evalBindingToTSDH, testPairingEvalBindingAdversary, kzgExtractTrapdoor,
      KZGSRS.setup, testPairing, PairingGroupFamily.ofSmulGenerator, primeFields, self,
      Game.succProbability]
  simp only [hsucc] at hneg
  exact not_negligible_const one_ne_zero hneg

end Positive

end CslibFrontierTests.Crypto.KZGSecurity
