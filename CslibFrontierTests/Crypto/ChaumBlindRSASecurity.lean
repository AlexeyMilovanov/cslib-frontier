/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Security
import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind

set_option linter.privateModule false

/-!
# Tests and non-vacuity refutations for computational Chaum blind RSA

This module validates `CslibFrontier.Crypto.Computational.ChaumBlindRSA.{Scheme, Security}` and
`CslibFrontier.Crypto.Computational.ChaumBlindRSA.Concrete`:
* concrete word-level blinding, blind signing, unblinding, verification, and canonical unit
  word checks (`desc15`, `desc15EOne`, `desc77`), including negative rejections;
* unconditional non-vacuity refutations for both assumptions/goals:
  - `not_omrsaHard_const`: every fixed key descriptor fails `OMRSAHard` via an explicit
    uniform strict oracle-PPT 1-target, 0-inversion adversary `constInvertingOMRSA`;
  - `not_omrsaHard_const_eOne`: fixed `e = 1` key descriptor `desc15EOne` fails `OMRSAHard` via a
    trapdoor-free 1-target adversary `eOneIdentityOMRSA`;
  - `not_omufSecure_const`: every fixed key descriptor fails `OMUFSecure` via an explicit
    uniform strict oracle-PPT 0-sign, 1-RO-query adversary `constForgingOMUF`.
-/

namespace CslibFrontierTests.Crypto.ChaumBlindRSASecurity

open Cslib Cslib.Crypto Cslib.Crypto.ChaumBlindRSA Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete RSA descriptors -/

/-- Minimal valid RSA descriptor `(N = 15, e = 3, d = 3)`. -/
def desc15 : RSADesc :=
  ⟨3, 5, 3, 3, by decide, by decide, by decide, by decide, by decide⟩

/-- Degenerate valid RSA descriptor `(N = 15, e = 1, d = 1)`. -/
def desc15EOne : RSADesc :=
  ⟨3, 5, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

/-- Non-trivial RSA descriptor `(N = 77, e = 7, d = 43)`. -/
def desc77 : RSADesc :=
  ⟨7, 11, 7, 43, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Concrete scheme execution and canonical unit-word checks -/

private theorem unitResidue_unitOfCoprime (desc : RSADesc) {x : ℕ}
    (hx : x < desc.modulus) (hcop : Nat.Coprime x desc.modulus) :
    (desc.unitResidue (ZMod.unitOfCoprime x hcop) : ℕ) = x := by
  dsimp only [RSADesc.unitResidue]
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

example :
    verify desc15.publicKey 2
      (unblind desc15.publicKey 4
        (blindSign (signingKeyOfDesc desc15) (blind desc15.publicKey 2 4))) = true := by
  have hm : (desc15.unitResidue (ZMod.unitOfCoprime 2 (by decide)) : ℕ) = 2 :=
    unitResidue_unitOfCoprime desc15 (by decide) (by decide)
  have hr : (desc15.unitResidue (ZMod.unitOfCoprime 4 (by decide)) : ℕ) = 4 :=
    unitResidue_unitOfCoprime desc15 (by decide) (by decide)
  rw [← hm, ← hr]
  exact verify_unblind_blindSign_blind desc15 _ _

example :
    verify desc77.publicKey 5
      (unblind desc77.publicKey 9
        (blindSign (signingKeyOfDesc desc77) (blind desc77.publicKey 5 9))) = true := by
  have hm : (desc77.unitResidue (ZMod.unitOfCoprime 5 (by decide)) : ℕ) = 5 :=
    unitResidue_unitOfCoprime desc77 (by decide) (by decide)
  have hr : (desc77.unitResidue (ZMod.unitOfCoprime 9 (by decide)) : ℕ) = 9 :=
    unitResidue_unitOfCoprime desc77 (by decide) (by decide)
  rw [← hm, ← hr]
  exact verify_unblind_blindSign_blind desc77 _ _

example : verify desc15.publicKey 2 0 = false := by decide
example : verify desc15.publicKey 2 3 = false := by decide
example : verify desc15.publicKey 2 17 = false := by decide
example : verify desc15.publicKey 2 4 = false := by decide

example : isCanonicalUnitWord desc15.modulus (encNat 2) = true := by decide
example : isCanonicalUnitWord desc15.modulus (encNat 3) = false := by decide
example : isCanonicalUnitWord desc15.modulus (encNat 2 ++ [false]) = false := by decide

/-! ### Non-vacuity refutations for `OMRSAHard` and `OMUFSecure` -/

private theorem rsaInvert_verifies {desc : RSADesc} {y : ℕ}
    (hy : y < desc.modulus) (hcop : Nat.Coprime y desc.modulus) :
    verify desc.publicKey y (rsaInvert desc.modulus desc.d y) = true := by
  let u : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime y hcop
  have hu : (desc.unitResidue u : ℕ) = y := unitResidue_unitOfCoprime desc hy hcop
  have hinvEq : rsaInvert desc.modulus desc.d y =
      (desc.unitResidue (Protocols.ChaumBlindRSA.blindSign desc.d u) : ℕ) := by
    rw [← blindSign_eq_zmodUnits desc u, hu]
    rfl
  rw [hinvEq]
  refine decide_eq_true ⟨(desc.unitResidue _).isLt, ZMod.val_coe_unit_coprime _, ?_⟩
  rw [← hinvEq, powMod_of_ne_zero desc.modulus_pos.ne']
  exact rsaEval_rsaInvert desc hy

/-- Fixed-key OMRSA breaker making `1` target query (`false`), `0` inversion queries (`true`),
and returning `[⟨0, rsaInvert desc.modulus desc.d y⟩]`. -/
def constInvertingOMRSA (desc : RSADesc) : OMRSAAdversary := fun _ pkBits => do
  let yWord ← List.take pkBits.length <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [])
  let y := Decoder.nat.decode yWord
  pure [⟨0, blindSign (signingKeyOfDesc desc) y⟩]

theorem isOraclePPT_constInvertingOMRSA (desc : RSADesc) :
    IsOraclePPT (encList encOMRSAClaim) (constInvertingOMRSA desc) := by
  let encIn := encProd encUnary encBits
  have hlimit : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take (Operation := Bool) false (ComputableInPolyTime.const []) hlimit) ?_
  have hrep : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
      (encProd encIn encBits) encBits := ComputableInPolyTime.snd encIn encBits
  have hy : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => Decoder.nat.decode q.2)
      (encProd encIn encBits) encNat := Decoder.nat.computableInPolyTime.comp hrep
  have hsig : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        blindSign (signingKeyOfDesc desc) (Decoder.nat.decode q.2))
      (encProd encIn encBits) encNat :=
    computableInPolyTime_blindSign (ComputableInPolyTime.const (signingKeyOfDesc desc)) hy
      (fun _ => desc.modulus_pos)
  have hzero : ComputableInPolyTime
      (fun _ : (ℕ × List Bool) × List Bool => (0 : ℕ)) (encProd encIn encBits) encNat :=
    ComputableInPolyTime.const 0
  have hclaim : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (⟨0, blindSign (signingKeyOfDesc desc) (Decoder.nat.decode q.2)⟩ : OMRSAClaim))
      (encProd encIn encBits) encOMRSAClaim := by
    fun_prop
  have hlist : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        ([⟨0, blindSign (signingKeyOfDesc desc) (Decoder.nat.decode q.2)⟩] : List OMRSAClaim))
      (encProd encIn encBits) (encList encOMRSAClaim) :=
    ComputableInPolyTime.cons' hclaim (ComputableInPolyTime.const ([] : List OMRSAClaim))
  exact hlist.isOraclePPTOn

theorem succProbability_omrsaGame_constInvertingOMRSA (desc : RSADesc) (n : ℕ) :
    Game.succProbability (omrsaGame (fun _ => PMF.pure desc) (constInvertingOMRSA desc) n) = 1 := by
  have hprob : (omrsaGame (fun _ => PMF.pure desc) (constInvertingOMRSA desc) n) true = 1 := by
    simp only [omrsaGame, omrsaExperiment, constInvertingOMRSA, omrsaOracle,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.bind_bind,
      PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
    trans ((sampleUnitResidue desc).bind fun _ => PMF.pure true) true
    · congr 1
      refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      have hver : verify desc.publicKey y (blindSign (signingKeyOfDesc desc) y) = true :=
        rsaInvert_verifies hyB.1 hyB.2
      simp only [htake, Decoder.nat.decode_enc, omrsaAccept, List.nil_append, List.map_cons,
        List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_self, List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one, decide_true,
        List.all_cons, List.all_nil, List.getElem?_cons_zero, hver, Bool.and_true]
    · simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  simp only [Game.succProbability, hprob, ENNReal.toNNReal_one]

/-- **`OMRSAHard` fails for every fixed RSA descriptor**: `constInvertingOMRSA desc` wins with
constant probability `1`. -/
public theorem not_omrsaHard_const (desc : RSADesc) : ¬ OMRSAHard (fun _ => PMF.pure desc) := by
  intro h
  have hneg := h (constInvertingOMRSA desc) (isOraclePPT_constInvertingOMRSA desc)
  simp only [succProbability_omrsaGame_constInvertingOMRSA] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Trapdoor-free `e = 1` OMRSA breaker returning the raw unit target as its own `1`-st root. -/
def eOneIdentityOMRSA : OMRSAAdversary := fun _ pkBits => do
  let yWord ← List.take pkBits.length <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [])
  pure [⟨0, Decoder.nat.decode yWord⟩]

theorem isOraclePPT_eOneIdentityOMRSA :
    IsOraclePPT (encList encOMRSAClaim) eOneIdentityOMRSA := by
  let encIn := encProd encUnary encBits
  have hlimit : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take (Operation := Bool) false (ComputableInPolyTime.const []) hlimit) ?_
  have hrep : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
      (encProd encIn encBits) encBits := ComputableInPolyTime.snd encIn encBits
  have hy : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => Decoder.nat.decode q.2)
      (encProd encIn encBits) encNat := Decoder.nat.computableInPolyTime.comp hrep
  have hzero : ComputableInPolyTime
      (fun _ : (ℕ × List Bool) × List Bool => (0 : ℕ)) (encProd encIn encBits) encNat :=
    ComputableInPolyTime.const 0
  have hclaim : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => (⟨0, Decoder.nat.decode q.2⟩ : OMRSAClaim))
      (encProd encIn encBits) encOMRSAClaim := by
    fun_prop
  exact (ComputableInPolyTime.cons' hclaim
    (ComputableInPolyTime.const ([] : List OMRSAClaim))).isOraclePPTOn

/-- **`OMRSAHard` fails for the fixed `e = 1` descriptor `desc15EOne`** even without using `d`. -/
theorem not_omrsaHard_const_eOne : ¬ OMRSAHard (fun _ => PMF.pure desc15EOne) := by
  intro h
  have hneg := h eOneIdentityOMRSA isOraclePPT_eOneIdentityOMRSA
  have hone (n : ℕ) :
      Game.succProbability (omrsaGame (fun _ => PMF.pure desc15EOne) eOneIdentityOMRSA n) = 1 := by
    have hprob : (omrsaGame (fun _ => PMF.pure desc15EOne) eOneIdentityOMRSA n) true = 1 := by
      simp only [omrsaGame, omrsaExperiment, eOneIdentityOMRSA, omrsaOracle,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.bind_bind,
        PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
      trans ((sampleUnitResidue desc15EOne).bind fun _ => PMF.pure true) true
      · congr 1
        refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc15EOne) _ _
          fun y hy => ?_
        have hyB := mem_support_sampleUnitResidue hy
        have htake : (encNat y).take (encRSAPublicKey desc15EOne.publicKey).length = encNat y :=
          List.take_of_length_le (length_encNat_le_encRSAPublicKey desc15EOne.publicKey hyB.1)
        have hver : verify desc15EOne.publicKey y y = true := by
          refine decide_eq_true ⟨hyB.1, hyB.2, ?_⟩
          rw [powMod_of_ne_zero desc15EOne.modulus_pos.ne']
          simpa [desc15EOne, RSADesc.modulus, Nat.pow_one] using Nat.mod_eq_of_lt hyB.1
        simp only [htake, Decoder.nat.decode_enc, omrsaAccept, List.nil_append, List.map_cons,
          List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
          and_self, List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one, decide_true,
          List.all_cons, List.all_nil, List.getElem?_cons_zero, hver, Bool.and_true]
      · simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte]
    simp only [Game.succProbability, hprob, ENNReal.toNNReal_one]
  simp only [hone] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Fixed-key OMUF breaker making `0` blind-signing queries (`false`), querying the random oracle
on `[]` (`true`), and outputting a single forged claim on `[]`. -/
def constForgingOMUF (desc : RSADesc) : OMUFAdversary := fun _ pkBits => do
  let yWord ← List.take pkBits.length <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [])
  let y := Decoder.nat.decode yWord
  pure [⟨[], blindSign (signingKeyOfDesc desc) y⟩]

theorem isOraclePPT_constForgingOMUF (desc : RSADesc) :
    IsOraclePPT (encList encClaim) (constForgingOMUF desc) := by
  let encIn := encProd encUnary encBits
  have hlimit : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)
  refine IsOraclePPTOn.bind_with
    (IsOraclePPTOn.query_take (Operation := Bool) true (ComputableInPolyTime.const []) hlimit) ?_
  have hrep : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2)
      (encProd encIn encBits) encBits := ComputableInPolyTime.snd encIn encBits
  have hy : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => Decoder.nat.decode q.2)
      (encProd encIn encBits) encNat := Decoder.nat.computableInPolyTime.comp hrep
  have hsig : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        blindSign (signingKeyOfDesc desc) (Decoder.nat.decode q.2))
      (encProd encIn encBits) encNat :=
    computableInPolyTime_blindSign (ComputableInPolyTime.const (signingKeyOfDesc desc)) hy
      (fun _ => desc.modulus_pos)
  have hmsg : ComputableInPolyTime
      (fun _ : (ℕ × List Bool) × List Bool => ([] : List Bool)) (encProd encIn encBits) encBits :=
    ComputableInPolyTime.const []
  have hclaim : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (⟨[], blindSign (signingKeyOfDesc desc) (Decoder.nat.decode q.2)⟩ : Claim))
      (encProd encIn encBits) encClaim := by
    fun_prop
  exact (ComputableInPolyTime.cons' hclaim
    (ComputableInPolyTime.const ([] : List Claim))).isOraclePPTOn

theorem succProbability_omufGame_constForgingOMUF (desc : RSADesc) (n : ℕ) :
    Game.succProbability (omufGame (fun _ => PMF.pure desc) (constForgingOMUF desc) n) = 1 := by
  have hprob : (omufGame (fun _ => PMF.pure desc) (constForgingOMUF desc) n) true = 1 := by
    simp only [omufGame, omufExperiment, constForgingOMUF, omufOracle, memoize,
      List.lookup_nil, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, Prod.map_apply, id_eq,
      Function.comp_def]
    trans ((sampleUnitResidue desc).bind fun _ => PMF.pure true) true
    · congr 1
      refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
      have hyB := mem_support_sampleUnitResidue hy
      have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
        List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
      have hver : verify desc.publicKey y (blindSign (signingKeyOfDesc desc) y) = true :=
        rsaInvert_verifies hyB.1 hyB.2
      have hlook : ([([], y)] : List (List Bool × ℕ)).lookup [] = some y := by
        simp [List.lookup]
      rw [PMF.monad_pure_eq_pure, PMF.pure_bind, htake, Decoder.nat.decode_enc]
      simp [omufVerifyClaims, memoize, hlook, hver]
    · simp only [PMF.bind_const, PMF.pure_apply, ↓reduceIte]
  simp only [Game.succProbability, hprob, ENNReal.toNNReal_one]

/-- **`OMUFSecure` fails for every fixed RSA descriptor**: `constForgingOMUF desc` wins with
constant probability `1`. -/
public theorem not_omufSecure_const (desc : RSADesc) : ¬ OMUFSecure (fun _ => PMF.pure desc) := by
  intro h
  have hneg := h (constForgingOMUF desc) (isOraclePPT_constForgingOMUF desc)
  simp only [succProbability_omufGame_constForgingOMUF] at hneg
  exact not_negligible_const one_ne_zero hneg

/-! ### Concrete security bounds, sharpness, and `e = 1` separations -/

section ConcreteTests

private example :
    Game.IndistinguishableWithin
      (wordBlindnessGame (fun _ => PMF.pure desc15)
        (fun _ pk => PMF.pure ((), pk.1, pk.2))
        (fun _ => 1) (fun _ => -1) false)
      (wordBlindnessGame (fun _ => PMF.pure desc15)
        (fun _ pk => PMF.pure ((), pk.1, pk.2))
        (fun _ => 1) (fun _ => -1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  wordBlindness_indistinguishableWithin (fun _ => PMF.pure desc15)
    (fun _ pk => PMF.pure ((), pk.1, pk.2)) (fun _ => 1) (fun _ => -1)
    (fun (_ : ℕ) (_ : Unit) _ => True)

private theorem succProbability_zeroQueries_desc77_le (A : OMUFAdversary)
    (hq : ∀ pkBits : List Bool, (A 0 pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame (fun _ => PMF.pure desc77) A 0) ≤ (60 : ℝ≥0)⁻¹ :=
  succProbability_omufGame_zeroQueries_le_of_totient_ge (fun _ => PMF.pure desc77) A 0 60
    (by decide) (fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    hq

private theorem succProbability_zeroQueries_desc15_le (A : OMUFAdversary)
    (hq : ∀ pkBits : List Bool, (A 0 pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame (fun _ => PMF.pure desc15) A 0) ≤ (8 : ℝ≥0)⁻¹ :=
  succProbability_omufGame_zeroQueries_le_of_totient_ge (fun _ => PMF.pure desc15) A 0 8
    (by decide) (fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    hq

private theorem succProbability_trivialZeroQueryOMUF_desc15 :
    Game.succProbability (omufGame (fun _ => PMF.pure desc15) trivialZeroQueryOMUF 0) =
      (8 : ℝ≥0)⁻¹ := by
  rw [succProbability_omufGame_trivialZeroQueryOMUF]
  have htot : desc15.modulus.totient = 8 := by decide
  rw [tsum_eq_single desc15]
  · simp [htot, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  · intro desc hne
    simp [PMF.pure_apply, hne]

private theorem not_succWithin_desc15_lt_one_eighth :
    ¬ Game.SuccWithin (omufGame (fun _ => PMF.pure desc15)) Game.WithinAllQueries
        (fun _ _ => 1 / 9) :=
  not_succWithin_omufGame_zeroQuery_of_totient_le (Resource := ℕ) (fun _ => PMF.pure desc15)
    (n₀ := 0) (M := 8) (r := 0)
    (fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    (withinAllQueries_trivialZeroQueryOMUF 0 0) (by norm_num)

private theorem succProbability_eOneIdentityOMUF_desc15EOne :
    Game.succProbability (omufGame (fun _ => PMF.pure desc15EOne) eOneIdentityOMUF 0) = 1 :=
  succProbability_omufGame_eOneIdentityOMUF_eq_one fun desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl

private theorem not_succWithin_eOne_desc15EOne :
    ¬ Game.SuccWithin (omufGame (fun _ => PMF.pure desc15EOne))
        Game.WithinAllQueries (fun _ _ => 1 / 2) :=
  not_succWithin_omufGame_of_eOne (Resource := ℕ) (n₀ := 0) (r := 1)
    (fun desc hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      rfl)
    (withinAllQueries_eOneIdentityOMUF 0 le_rfl) (by norm_num)

private theorem not_omufSecure_desc15EOne : ¬ OMUFSecure (fun _ => PMF.pure desc15EOne) :=
  not_omufSecure_of_frequently_eOne (Filter.Frequently.of_forall fun _ desc hd => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    rfl)

end ConcreteTests

end CslibFrontierTests.Crypto.ChaumBlindRSASecurity
