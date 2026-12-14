/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChaumBlindRSA.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, sharpness, and separations for Chaum blind RSA

This module complements `CslibFrontier.Crypto.Computational.ChaumBlindRSA.{Scheme, Security}`
and `CslibFrontier.Crypto.Protocols.ChaumBlindRSA.Concrete` with concrete game-level security
guarantees and tightness / separation witnesses for word-level FDH-ROM Chaum blind RSA:

1. **Concrete malicious-signer blindness (`wordBlindnessGame` /
   `wordBlindness_indistinguishableWithin`):**
   Lifts `wordBlindnessView_eq` over any `gen : RSAGen` and key-aware stateful signer and
   distinguisher, giving exact `ε = 0` `Game.IndistinguishableWithin` security across arbitrary
   `(Resource, Within)`.
2. **Exact `0`-query `φ(N)⁻¹` information-theoretic bound and sharpness (`OMUF`):**
   - For any `0`-query `OMUF` adversary (regardless of runtime or description size),
     `succProbability_omufGame_zeroQueries_le` bounds `succProbability (omufGame gen A n)` by
     `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`
     (and `(M : ℝ≥0)⁻¹` when supported totients are at least `M`).
   - The uniform `IsOraclePPT` `0`-query constant adversary `trivialZeroQueryOMUF` (outputting
     `[⟨[], 1⟩]`) attains that exact probability (`succProbability_omufGame_trivialZeroQueryOMUF`),
     proving the `φ(N)⁻¹` bound tight and refuting `Game.SuccWithin` below `(M : ℝ≥0)⁻¹` when
     supported totients are at most `M`.
3. **Trapdoor-free `1`-RO-query `e = 1` concrete separation (`eOneIdentityOMUF`):**
   - `eOneIdentityOMUF` queries only the random oracle on `[]` (`1` RO query, `0` blind-signing
     queries, uniform `IsOraclePPT`), achieving exact probability `1` whenever every descriptor in
     `(gen n).support` has `desc.e = 1`, refuting concrete `Game.SuccWithin` below `1` and
     asymptotic `OMUFSecure` for randomized `e = 1` key generators.

## Main definitions

* `Cslib.Crypto.ChaumBlindRSA.wordBlindnessGame`: two-message malicious-signer word blindness
  game over `RSAGen`.
* `Cslib.Crypto.ChaumBlindRSA.trivialZeroQueryOMUF`: `0`-query uniform strict oracle-PPT
  guesser `[⟨[], 1⟩]`.
* `Cslib.Crypto.ChaumBlindRSA.eOneIdentityOMUF`: trapdoor-free `1`-RO-query, `0`-signing-query
  uniform strict oracle-PPT adversary breaking `e = 1`.

## Main results

* `Cslib.Crypto.ChaumBlindRSA.wordBlindness_indistinguishableWithin`: `ε = 0` concrete
  malicious-signer word blindness across arbitrary `(Resource, Within)`.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_zeroQueries_le`,
  `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_zeroQueries_le_of_totient_ge`,
  `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_trivialZeroQueryOMUF`,
  `Cslib.Crypto.ChaumBlindRSA.not_succWithin_omufGame_zeroQuery_of_totient_le`: exact `φ(N)⁻¹`
  `0`-query upper bound and matching tightness witness.
* `Cslib.Crypto.ChaumBlindRSA.succProbability_omufGame_eOneIdentityOMUF_eq_one`,
  `Cslib.Crypto.ChaumBlindRSA.not_succWithin_omufGame_of_eOne`,
  `Cslib.Crypto.ChaumBlindRSA.not_omufSecure_of_frequently_eOne`: randomized `e = 1` concrete and
  asymptotic `OMUFSecure` separations.

## References

* [PointchevalStern2000] D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures
  and Blind Signatures*, J. Cryptology 13(3), 2000.
* M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, *The One-More-RSA-Inversion Problems and
  the Security of Chaum's Blind Signature Scheme*, J. Cryptology 16(3), 2003 (FC 2001).
* [BonehShoup2023] D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
  Sections 3.1, 3.11, 4.1, 10.6.2, 13.1.
-/

public section

namespace Cslib.Crypto.ChaumBlindRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete game-level malicious-signer blindness -/

section ConcreteBlindness

/-- Two-message malicious-signer word blindness game over RSA key generator `gen` for challenge
bit `b`, key-aware stateful word signer `signer`, unit message pair `(m₀, m₁)`, and key-aware
distinguisher `distinguisher`. -/
@[expose] noncomputable def wordBlindnessGame {St : Type} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ) (b : Bool)
    (distinguisher : RSADesc → WordBlindnessView St → PMF Bool) (n : ℕ) : Game :=
  (gen n).bind fun desc =>
    (wordBlindnessView desc (signer desc) (m₀ desc) (m₁ desc) b).bind (distinguisher desc)

/-- For every `RSAGen`, stateful signer, unit digests, and distinguisher, `wordBlindnessGame` has
the exact same distribution for `b = false` and `b = true`. -/
theorem wordBlindnessGame_eq {St : Type} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ)
    (distinguisher : RSADesc → WordBlindnessView St → PMF Bool) (n : ℕ) :
    wordBlindnessGame gen signer m₀ m₁ false distinguisher n =
      wordBlindnessGame gen signer m₀ m₁ true distinguisher n := by
  simp only [wordBlindnessGame]
  congr 1
  funext desc
  rw [wordBlindnessView_eq]

/-- **Concrete `ε = 0` word-level malicious-signer blindness**: holds over any `(Resource, Within)`
predicate on key-aware distinguishers with exact advantage `0`. -/
theorem wordBlindness_indistinguishableWithin {St : Type} {Resource : Type*} (gen : RSAGen)
    (signer : RSADesc → List Bool × List Bool → PMF (St × List Bool × List Bool))
    (m₀ m₁ : ∀ desc : RSADesc, (ZMod desc.modulus)ˣ)
    (Within : ℕ → Resource → (RSADesc → WordBlindnessView St → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (wordBlindnessGame gen signer m₀ m₁ false)
      (wordBlindnessGame gen signer m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ distinguisher _
  rw [wordBlindnessGame_eq]
  simp

end ConcreteBlindness

/-! ### 2. Information-theoretic `0`-query `φ(N)⁻¹` bound and sharpness (`OMUF`) -/

section ZeroQuerySharpness

private theorem unitResidue_val_injective (desc : RSADesc) :
    Function.Injective fun u : (ZMod desc.modulus)ˣ => (desc.unitResidue u : ℕ) := by
  intro u₁ u₂ h
  have hval : (u₁ : ZMod desc.modulus).val = (u₂ : ZMod desc.modulus).val :=
    Fin.val_eq_of_eq (Fin.ext h)
  exact Units.ext (ZMod.val_injective desc.modulus hval)

private theorem sampleUnitResidue_apply_unitResidue (desc : RSADesc)
    (u₀ : (ZMod desc.modulus)ˣ) :
    sampleUnitResidue desc (desc.unitResidue u₀ : ℕ) = (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  rw [sampleUnitResidue, PMF.monad_map_eq_map, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single u₀]
  · simp [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]
  · intro u _ hne
    simp [(unitResidue_val_injective desc).ne hne.symm]
  · simp

private theorem sampleUnitResidue_apply_le (desc : RSADesc) (y : ℕ) :
    sampleUnitResidue desc y ≤ (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  by_cases hy : y ∈ (sampleUnitResidue desc).support
  · rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨u₀, -, rfl⟩
    exact (sampleUnitResidue_apply_unitResidue desc u₀).le
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

private theorem sampleUnitResidue_apply_one (desc : RSADesc) :
    sampleUnitResidue desc 1 = (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  have h1 : (desc.unitResidue 1 : ℕ) = 1 := by
    simp [RSADesc.unitResidue, @ZMod.val_one desc.modulus ⟨desc.modulus_gt_one⟩]
  exact h1 ▸ sampleUnitResidue_apply_unitResidue desc 1

private theorem verify_eq_true_iff_powMod (desc : RSADesc) (y sig : ℕ) :
    verify desc.publicKey y sig = true ↔
      sig < desc.modulus ∧ Nat.Coprime sig desc.modulus ∧
        powMod desc.modulus sig desc.e = y := by
  simp [verify]

private theorem omufVerifyClaims_cons_nil_apply_true_le (desc : RSADesc) (c : Claim)
    (cs : List Claim) :
    ((Prod.fst <$> omufVerifyClaims desc (c :: cs) []) : PMF Bool) true ≤
      (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  dsimp only [omufVerifyClaims, memoize, List.lookup_nil]
  rw [PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
    PMF.bind_bind, PMF.bind_apply]
  trans ∑' y : ℕ, sampleUnitResidue desc y *
      if y = powMod desc.modulus c.signature desc.e then (1 : ℝ≥0∞) else 0
  · refine Probability.PMF.tsum_mul_mono_support (sampleUnitResidue desc) fun y _ => ?_
    by_cases hv : verify desc.publicKey y c.signature = true
    · have hpow : y = powMod desc.modulus c.signature desc.e :=
        ((verify_eq_true_iff_powMod desc y c.signature).mp hv).2.2.symm
      simp only [hpow, ↓reduceIte]
      exact PMF.coe_le_one _ _
    · simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.monad_bind_eq_bind,
        PMF.map_bind, hv, Bool.false_and, PMF.pure_map, PMF.bind_apply, PMF.pure_apply]
      simp
  · rw [tsum_eq_single (powMod desc.modulus c.signature desc.e)]
    · simpa using sampleUnitResidue_apply_le desc (powMod desc.modulus c.signature desc.e)
    · intro y hy
      simp [hy]

private theorem omufExperiment_zeroQueries_apply_true_le (desc : RSADesc) (A : OMUFAdversary)
    (n : ℕ) (hq : (A n (encRSAPublicKey desc.publicKey)).IsQueryBounded 0) :
    (omufExperiment desc A n) true ≤ (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  let dummyOracle : Bool × List Bool → StateT (List (List Bool × ℕ) × ℕ) PMF (List Bool) :=
    fun _ st => PMF.pure ([], st)
  rw [omufExperiment, ProbOracleComp.runWith_of_isQueryBounded_zero (omufOracle desc)
    dummyOracle hq ([], 0)]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_support _ fun ⟨claims, cache, signCount⟩ hp => ?_
  have hst := ProbOracleComp.runWith_invariant dummyOracle (· = ([], 0))
    (fun _ _ hs _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2.trans hs)
    (A n (encRSAPublicKey desc.publicKey)) ([], 0) rfl claims (cache, signCount) hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
  cases claims with
  | nil => simp
  | cons c cs =>
    split_ifs with hcond
    · simpa using omufVerifyClaims_cons_nil_apply_true_le desc c cs
    · simp

private theorem sum_totient_inv_ne_top (gen : RSAGen) (n : ℕ) :
    (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt
    (Probability.PMF.tsum_mul_le_of_support (gen n) fun desc _ =>
      ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.totient_pos.mpr desc.modulus_pos))
    ENNReal.one_lt_top)

/-- **Information-theoretic `0`-query `φ(N)⁻¹` upper bound (`OMUF`)**: every adversary making `0`
oracle queries on all inputs (regardless of runtime or description size) succeeds in `omufGame gen`
at most at `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succProbability_omufGame_zeroQueries_le (gen : RSAGen) (A : OMUFAdversary) (n : ℕ)
    (hq : ∀ pkBits : List Bool, (A n pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame gen A n) ≤
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  refine ENNReal.toNNReal_mono (sum_totient_inv_ne_top gen n) ?_
  simp only [omufGame, PMF.bind_apply]
  exact tsum_le_tsum fun desc =>
    mul_le_mul_of_nonneg_left (omufExperiment_zeroQueries_apply_true_le desc A n
      (hq (encRSAPublicKey desc.publicKey))) zero_le

/-- Whenever every descriptor in `(gen n).support` has `M ≤ desc.modulus.totient` with `0 < M`,
every `0`-query `OMUF` adversary has success probability at most `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_omufGame_zeroQueries_le_of_totient_ge (gen : RSAGen) (A : OMUFAdversary)
    (n M : ℕ) (hM : 0 < M)
    (htot : ∀ desc ∈ (gen n).support, M ≤ desc.modulus.totient)
    (hq : ∀ pkBits : List Bool, (A n pkBits).IsQueryBounded 0) :
    Game.succProbability (omufGame gen A n) ≤ (M : ℝ≥0)⁻¹ := by
  refine (succProbability_omufGame_zeroQueries_le gen A n hq).trans
    (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_)
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM.ne'), ENNReal.coe_natCast]
  exact Probability.PMF.tsum_mul_le_of_support (gen n) fun desc hd =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (htot desc hd))

/-- Trivial `0`-query uniform strict oracle-PPT `OMUF` guesser outputting `[⟨[], 1⟩]`. -/
@[expose] def trivialZeroQueryOMUF : OMUFAdversary := fun _ _ => pure [⟨[], 1⟩]

/-- `trivialZeroQueryOMUF` makes at most `q` external queries on every input
(`Game.WithinAllQueries`). -/
theorem withinAllQueries_trivialZeroQueryOMUF (n q : ℕ) :
    Game.WithinAllQueries n q trivialZeroQueryOMUF :=
  fun _ => .pure _ q

/-- `trivialZeroQueryOMUF` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_trivialZeroQueryOMUF : IsOraclePPT (encList encClaim) trivialZeroQueryOMUF := by
  have hconst : ComputableInPolyTime
      (fun _ : ℕ × List Bool => ([⟨[], 1⟩] : List Claim))
      (encProd encUnary encBits) (encList encClaim) :=
    ComputableInPolyTime.const ([⟨[], 1⟩] : List Claim)
  exact hconst.isOraclePPTOn

private theorem verify_one_eq_true_iff (desc : RSADesc) {y : ℕ} :
    verify desc.publicKey y 1 = true ↔ y = 1 := by
  rw [verify_eq_true_iff_powMod desc y 1]
  have hpow : powMod desc.modulus 1 desc.e = 1 := by
    rw [powMod_of_ne_zero desc.modulus_pos.ne', one_pow, Nat.mod_eq_of_lt desc.modulus_gt_one]
  exact ⟨fun ⟨_, _, h⟩ => hpow ▸ h.symm,
    fun hy1 => ⟨desc.modulus_gt_one, Nat.coprime_one_left _, hpow.trans hy1.symm⟩⟩

private theorem omufExperiment_trivialZeroQueryOMUF (desc : RSADesc) (n : ℕ) :
    (omufExperiment desc trivialZeroQueryOMUF n) true = (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  simp only [omufExperiment, trivialZeroQueryOMUF, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind, List.map_cons, List.map_nil,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_one, and_true,
    omufVerifyClaims, memoize, List.lookup_nil, PMF.monad_map_eq_map, PMF.map_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind]
  split_ifs with hcond
  · rw [PMF.bind_apply]
    simp only [PMF.pure_map, PMF.pure_apply, Bool.and_true, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single (1 : ℕ)]
    · have h1 : verify desc.publicKey 1 1 = true := (verify_one_eq_true_iff desc).mpr rfl
      simp [h1, sampleUnitResidue_apply_one desc]
    · intro y hy
      have hne : verify desc.publicKey y 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, verify_one_eq_true_iff desc]
        exact hy
      simp [hne]
  · exact absurd (by decide) hcond

/-- **Exact `φ(N)⁻¹` sharpness witness**: `trivialZeroQueryOMUF` achieves exact success
probability `(∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal` in
`omufGame gen`. -/
theorem succProbability_omufGame_trivialZeroQueryOMUF (gen : RSAGen) (n : ℕ) :
    Game.succProbability (omufGame gen trivialZeroQueryOMUF n) =
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  have happly : (omufGame gen trivialZeroQueryOMUF n) true =
      ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
    simp only [omufGame, PMF.bind_apply]
    exact tsum_congr fun desc => by rw [omufExperiment_trivialZeroQueryOMUF desc n]
  rw [Game.succProbability, happly]

/-- Concrete `Game.SuccWithin` lower-bound refutation from `trivialZeroQueryOMUF`: whenever every
descriptor in `(gen n₀).support` has totient at most `M`, no adversary class `Within` admitting
`trivialZeroQueryOMUF` at `(n₀, r)` can achieve `Game.SuccWithin` strictly below `(M : ℝ≥0)⁻¹`. -/
theorem not_succWithin_omufGame_zeroQuery_of_totient_le {Resource : Type*} (gen : RSAGen)
    {Within : ℕ → Resource → OMUFAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ M : ℕ} {r : Resource}
    (htot : ∀ desc ∈ (gen n₀).support, desc.modulus.totient ≤ M)
    (hW : Within n₀ r trivialZeroQueryOMUF) (hε : ε n₀ r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (omufGame gen) Within ε := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp at hε
  refine Game.SuccWithin.not_of_lt n₀ r trivialZeroQueryOMUF hW ?_
  rw [succProbability_omufGame_trivialZeroQueryOMUF]
  refine lt_of_lt_of_le hε (ENNReal.coe_le_coe.mp ?_)
  rw [ENNReal.coe_toNNReal (sum_totient_inv_ne_top gen n₀),
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM), ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support (gen n₀) fun desc hd =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (htot desc hd))

end ZeroQuerySharpness

/-! ### 3. Trapdoor-free `1`-RO-query `e = 1` concrete and asymptotic separation (`OMUF`) -/

section EOneSeparation

/-- Trapdoor-free uniform strict oracle-PPT `OMUF` breaker for `e = 1`: makes `0` blind-signing
queries, queries the random oracle once on `[]` (reading up to `pkBits.length` bits), and returns
the decoded unit digest `[⟨[], y⟩]`. -/
@[expose] def eOneIdentityOMUF : OMUFAdversary := fun _ pkBits => do
  let yWord ← List.take pkBits.length <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [])
  pure [⟨[], Decoder.nat.decode yWord⟩]

/-- `eOneIdentityOMUF` makes at most `q` oracle queries on every input (`Game.WithinAllQueries`)
whenever `1 ≤ q`. -/
theorem withinAllQueries_eOneIdentityOMUF (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Game.WithinAllQueries n q eOneIdentityOMUF := by
  intro _
  simp only [eOneIdentityOMUF, bind_pure_comp]
  exact ((ProbOracleComp.IsQueryBounded.query (true, [])).bind fun _ => .pure _ 0).mono hq

/-- `eOneIdentityOMUF` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_eOneIdentityOMUF : IsOraclePPT (encList encClaim) eOneIdentityOMUF := by
  let encIn := encProd encUnary encBits
  have hy : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => Decoder.nat.decode q.2)
      (encProd encIn encBits) encNat :=
    Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encIn encBits)
  realize_ppt [eOneIdentityOMUF]

private theorem succProbability_omufExperiment_eOneIdentityOMUF {desc : RSADesc}
    (he : desc.e = 1) (n : ℕ) :
    (omufExperiment desc eOneIdentityOMUF n) true = 1 := by
  simp only [omufExperiment, eOneIdentityOMUF, omufOracle, memoize, List.lookup_nil,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind,
    Prod.map_apply, id_eq, Function.comp_def]
  trans ((sampleUnitResidue desc).bind fun _ => PMF.pure true) true
  · congr 1
    refine Probability.PMF.bind_congr_on_support (sampleUnitResidue desc) _ _ fun y hy => ?_
    have hyB := mem_support_sampleUnitResidue hy
    have htake : (encNat y).take (encRSAPublicKey desc.publicKey).length = encNat y :=
      List.take_of_length_le (length_encNat_le_encRSAPublicKey desc.publicKey hyB.1)
    have hver : verify desc.publicKey y y = true := by
      refine decide_eq_true ⟨hyB.1, hyB.2, ?_⟩
      rw [RSADesc.publicKey, he, powMod_of_ne_zero desc.modulus_pos.ne', pow_one,
        Nat.mod_eq_of_lt hyB.1]
    have hlook : ([([], y)] : List (List Bool × ℕ)).lookup [] = some y := by simp
    rw [PMF.monad_pure_eq_pure, PMF.pure_bind, htake, Decoder.nat.decode_enc]
    simp [omufVerifyClaims, memoize, hlook, hver]
  · simp

/-- **Exact `= 1` trapdoor-free break for any randomized `e = 1` RSA key generator**: whenever
every descriptor in `(gen n).support` has `desc.e = 1`, `eOneIdentityOMUF` makes `1` RO query, `0`
blind-signing queries, and wins `omufGame gen` with probability `1`. -/
theorem succProbability_omufGame_eOneIdentityOMUF_eq_one {gen : RSAGen} {n : ℕ}
    (he : ∀ desc ∈ (gen n).support, desc.e = 1) :
    Game.succProbability (omufGame gen eOneIdentityOMUF n) = 1 := by
  have hprob : (omufGame gen eOneIdentityOMUF n) true = 1 := by
    simp only [omufGame, PMF.bind_apply]
    exact Probability.PMF.tsum_mul_eq_const_of_support (gen n) fun desc hd =>
      succProbability_omufExperiment_eOneIdentityOMUF (he desc hd) n
  simp [Game.succProbability, hprob]

/-- Concrete `Game.SuccWithin` refutation for randomized `e = 1` key generators: any adversary
class `Within` admitting `eOneIdentityOMUF` at `(n₀, r)` fails `Game.SuccWithin` below `1`. -/
theorem not_succWithin_omufGame_of_eOne {Resource : Type*} {gen : RSAGen}
    {Within : ℕ → Resource → OMUFAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n₀ : ℕ} {r : Resource} (he : ∀ desc ∈ (gen n₀).support, desc.e = 1)
    (hW : Within n₀ r eOneIdentityOMUF) (hε : ε n₀ r < 1) :
    ¬ Game.SuccWithin (omufGame gen) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r eOneIdentityOMUF hW (by
    simpa [succProbability_omufGame_eOneIdentityOMUF_eq_one he] using hε)

/-- **Asymptotic `OMUFSecure` separation for randomized `e = 1` key generators**: whenever `gen`
frequently generates `e = 1` RSA keys, `OMUFSecure gen` fails unconditionally via the
trapdoor-free `1`-query adversary `eOneIdentityOMUF`. -/
theorem not_omufSecure_of_frequently_eOne {gen : RSAGen}
    (hfreq : ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e = 1) :
    ¬ OMUFSecure gen := by
  intro hsec
  have hneg := hsec eOneIdentityOMUF isOraclePPT_eOneIdentityOMUF
  exact not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n hn => by rw [succProbability_omufGame_eOneIdentityOMUF_eq_one hn]) hneg

end EOneSeparation

end Cslib.Crypto.ChaumBlindRSA
