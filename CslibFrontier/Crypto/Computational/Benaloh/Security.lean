/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Benaloh.KeyGen
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Security of Benaloh Encryption under Higher Residuosity

This file formalizes the decisional **Higher Residuosity** assumption (`HigherResiduosityHard`)
relative to a generator/law `setup : ℕ → PMF PrimeResiduosityDesc`, proves that it implies
modulus factoring hardness (`HigherResiduosityHard.modulusFactoringHard`), and reduces IND-CPA
security of the word-level Benaloh encryption scheme (`indcpaOn_benaloh_of_higherResiduosityHard`)
to `HigherResiduosityHard`.

## Main definitions

* `Cslib.Crypto.Benaloh.HRChallenge`, `Cslib.Crypto.Benaloh.encHRChallenge`,
  `Cslib.Crypto.Benaloh.encHRInput`: challenge triples `(N, r, z)` and binary encoding.
* `Cslib.Crypto.Benaloh.hrRealGame`, `Cslib.Crypto.Benaloh.hrIdealGame`,
  `Cslib.Crypto.Benaloh.HigherResiduosityHard`: decisional Higher Residuosity assumption
  (novel to this library).
* `Cslib.Crypto.Benaloh.hrEulerTest`, `Cslib.Crypto.Benaloh.factorToHR`: strict-PPT factoring
  reduction to Higher Residuosity.
* `Cslib.Crypto.Benaloh.hrDistinguisher`: strict-PPT IND-CPA-to-Higher-Residuosity reduction with
  `3 * Adv_HR` advantage scaling independent of `r`.

## Main results

* `Cslib.Crypto.Benaloh.HigherResiduosityHard.modulusFactoringHard`: Higher Residuosity hardness
  implies integer modulus factoring hardness.
* `Cslib.Crypto.Benaloh.advantage_benalohGameOn_le_higherResiduosity`: concrete
  `3 * Adv_HR + 17 / 2 ^ n` security bound.
* `Cslib.Crypto.Benaloh.indcpaOn_benaloh_of_higherResiduosityHard`: word-level IND-CPA security of
  `keyGen gen`, `encryptMsg`, `validMessages` under `HigherResiduosityHard`.
-/

namespace Cslib.Crypto.Benaloh

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

public section

/-! ### Higher Residuosity Assumption -/

/-- A challenge `(N, r, z)` for the Higher Residuosity problem. -/
structure HRChallenge where
  /-- The composite modulus `N = p * q`. -/
  modulus : ℕ
  /-- The prime block size `r` dividing `p - 1`. -/
  blockSize : ℕ
  /-- The challenge element `z ∈ (ZMod N)ˣ` represented in `{0, …, N - 1}`. -/
  challenge : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of an `HRChallenge` as `(N, (r, z))`. -/
enc_structure encHRChallenge : HRChallenge where
  modulus : encNat,
  blockSize : encNat,
  challenge : encNat

/-- Binary encoding of `(1ⁿ, ch)` inputs to Higher Residuosity distinguishers. -/
abbrev encHRInput : (ℕ × HRChallenge) ↪ List Bool :=
  encProd encUnary encHRChallenge

/-- The real Higher Residuosity game, where `z` is sampled uniformly from the `r`-th residues
modulo `N`. -/
@[expose] noncomputable def hrRealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← rthResidueDist d.modulus d.r
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The ideal Higher Residuosity game, where `z` is sampled uniformly from `(ZMod N)ˣ`. -/
@[expose] noncomputable def hrIdealGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (adversary : ℕ → HRChallenge → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let z ← PMF.uniformOfFintype (ZMod d.modulus)ˣ
  ProbComp.eval (adversary n ⟨d.modulus, d.r, z.val.val⟩)

/-- The decisional Higher Residuosity assumption relative to a descriptor law
`setup : ℕ → PMF PrimeResiduosityDesc`.

This formalization is novel to this library: no local cited source states this exact `(N, r, z)`
decisional `r`-th residuosity game over an arbitrary setup law `setup`. Every uniform strict-PPT
adversary given `(1^n, (N, r, z))` has negligible advantage in distinguishing uniform `r`-th
residues modulo `N` from uniform units in `(ZMod N)ˣ`. It implies integer factoring hardness for
`(setup k).map PrimeResiduosityDesc.modulus` (`HigherResiduosityHard.modulusFactoringHard`). -/
@[expose] def HigherResiduosityHard (setup : ℕ → PMF PrimeResiduosityDesc) : Prop :=
  Game.Indistinguishable (hrRealGame setup) (hrIdealGame setup)
    (fun adversary => IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => adversary n ch))

/-! ### Factoring Reduction -/

/-- Euler-type `r`-th residuosity test given candidate factors `(a, b)` of `N`. -/
@[expose] def hrEulerTest (N r z a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧ 0 < r ∧ powMod N z ((a - 1) * (b - 1) / r) = 1)

/-- Reduction from modulus factoring to Higher Residuosity using `hrEulerTest`. -/
@[expose] def factorToHR (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool := do
  let ab ← F n ch.modulus
  return hrEulerTest ch.modulus ch.blockSize ch.challenge ab.1 ab.2

attribute [local fun_prop]
  computableInPolyTime_powMod isPPTOn_sampleModNat computableInPolyTime_publicKey

/-- Any strict-PPT factoring algorithm yields a strict-PPT Higher Residuosity distinguisher. -/
theorem isPPTOn_factorToHR {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun ⟨n, nMod⟩ => F n nMod)) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => factorToHR F n ch) := by
  realize_ppt [factorToHR, hrEulerTest]

private lemma hrEulerTest_eq_decide (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ)
    (a b : ℕ) :
    hrEulerTest d.modulus d.r z.val.val a b =
      decide (1 < a ∧ 1 < b ∧ a * b = d.modulus ∧ z ^ d.decExp = 1) := by
  have : Fact (1 < d.modulus) := ⟨d.one_lt_modulus⟩
  simp only [hrEulerTest, powMod_of_ne_zero d.modulus_pos.ne', decide_eq_decide]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hab => ?_
  have htot : (a - 1) * (b - 1) = d.totient := by
    rcases mul_eq_mul_primes_cases d.prime_p d.prime_q ha hb hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  rw [htot, val_pow_mod_eq_one_iff]
  exact ⟨fun h => h.2, fun h => ⟨d.prime_r.pos, h⟩⟩

/-- The factoring success probability of `F` is at most twice the Higher Residuosity
distinguishing advantage of `factorToHR F`. -/
theorem succProbability_modulusFactoringGame_le_hr
    (setup : ℕ → PMF PrimeResiduosityDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n) ≤
      2 * Game.advantage
        (hrRealGame setup (factorToHR F) n)
        (hrIdealGame setup (factorToHR F) n) := by
  have hreal : hrRealGame setup (factorToHR F) n =
      modulusFactoringGame (fun k => (setup k).map PrimeResiduosityDesc.modulus) F n := by
    unfold hrRealGame modulusFactoringGame factorToHR rthResidueDist
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
    congr 1; funext d
    have hpow (u : (ZMod d.modulus)ˣ) : (u ^ d.r) ^ d.decExp = 1 := by
      rw [← pow_mul, d.r_mul_decExp, d.totient_eq, ← ZMod.card_units_eq_totient, pow_card_eq_one]
    simp only [hrEulerTest_eq_decide, hpow, and_true, PMF.bind_const]
  rw [hreal]
  refine Game.succProbability_le_two_mul_advantage ?_
  have hcard : ∀ d ∈ (setup n).support,
      2 * (Finset.univ.filter fun z : (ZMod d.modulus)ˣ => z ^ d.decExp = 1).card ≤
        Fintype.card (ZMod d.modulus)ˣ := fun d _ => by
    obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
    have hfilt : Finset.univ.filter (fun z : (ZMod d.modulus)ˣ => z ^ d.decExp = 1) =
        rthResidueFinset d.modulus d.r := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rthResidueFinset_iff]
      exact ((d.toBenalohParams y0 hy0).isRthResidue_iff_pow_decExp_eq_one z).symm
    have hcardR : (rthResidueFinset d.modulus d.r).card = d.decExp :=
      (d.toBenalohParams y0 hy0).card_rthResidueFinset
    rw [hfilt, hcardR, ZMod.card_units_eq_totient, ← d.totient_eq, ← d.r_mul_decExp]
    exact Nat.mul_le_mul_right d.decExp (by have := d.three_le_r; omega)
  have h2 := two_mul_succProbability_uniform_factorTest_le (α := fun d => (ZMod d.modulus)ˣ)
    setup PrimeResiduosityDesc.modulus F n
    (fun d z ab => hrEulerTest d.modulus d.r z.val.val ab.1 ab.2)
    (fun d z => z ^ d.decExp = 1)
    (fun d _ z ab => hrEulerTest_eq_decide d z ab.1 ab.2) hcard
  have hideal : hrIdealGame setup (factorToHR F) n =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun z =>
        (ProbComp.eval (F n d.modulus)).bind fun ab =>
          PMF.pure (hrEulerTest d.modulus d.r z.val.val ab.1 ab.2) := by
    unfold hrIdealGame factorToHR
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind]
  rwa [hideal]

/-- Step toward integer factoring security: `HigherResiduosityHard setup` implies hardness of
factoring moduli drawn from `(setup k).map PrimeResiduosityDesc.modulus`. -/
theorem HigherResiduosityHard.modulusFactoringHard
    {setup : ℕ → PMF PrimeResiduosityDesc}
    (hHR : HigherResiduosityHard setup) :
    ModulusFactoringHard (fun k => (setup k).map PrimeResiduosityDesc.modulus) := by
  intro F hF
  have hD := hHR (factorToHR F) (isPPTOn_factorToHR hF)
  negligible using succProbability_modulusFactoringGame_le_hr setup F

/-! ### IND-CPA Reduction -/

private noncomputable def hrDistinguisherBody (adversary : AdversaryOf ℕ)
    (x : ℕ × HRChallenge) (coin : ℕ) : ProbComp Bool :=
  if coin < 2 * x.2.blockSize then
    keyDistinguisherOn validMessages encryptMsg adversary x.1
      (publicKey x.2.modulus x.2.blockSize x.2.challenge)
  else
    ProbComp.uniform Bool

private lemma isPPTOn_hrDistinguisherBody {adversary : AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) :
    IsPPTOn (encProd encHRInput encNat) encBool
      (fun p => hrDistinguisherBody adversary p.1 p.2) := by
  have _ := (Encryption.isPPT_keyDistinguisherOn computableInPolyTime_validMessages
    isPPTOn_encryptMsg hadv).on
  realize_ppt [hrDistinguisherBody]

/-- Uniformly strict-PPT Higher Residuosity distinguisher built from a Benaloh IND-CPA adversary.
When `3 ≤ ch.blockSize`, it samples a coin `coin < 3 * (ch.blockSize - 1)` and invokes
`Encryption.keyDistinguisherOn validMessages encryptMsg adversary` with probability
`(2 * r) / (3 * (r - 1))`, canceling `(r - 1) / r` against `2 / 3` across all `r`. -/
noncomputable def hrDistinguisher (adversary : AdversaryOf ℕ) (n : ℕ) (ch : HRChallenge) :
    ProbComp Bool :=
  if 3 ≤ ch.blockSize then
    do
      let coin ← ProbComp.sampleModNat (n + (encNat (3 * (ch.blockSize - 1))).length)
        (3 * (ch.blockSize - 1))
      hrDistinguisherBody adversary (n, ch) coin
  else
    ProbComp.uniform Bool

/-- If `adversary` is uniformly strict-PPT, then `hrDistinguisher adversary` is uniformly
strict-PPT. -/
theorem isPPTOn_hrDistinguisher {adversary : AdversaryOf ℕ}
    (hadv : adversary.IsPPT encNat) :
    IsPPTOn encHRInput encBool (fun ⟨n, ch⟩ => hrDistinguisher adversary n ch) := by
  have _ := isPPTOn_hrDistinguisherBody hadv
  realize_ppt [hrDistinguisher]

private noncomputable def rthResiduePublicKeyLaw
    (setup : ℕ → PMF PrimeResiduosityDesc) (n : ℕ) : PMF (List Bool) := do
  let d ← setup n
  let y ← rthResidueDist d.modulus d.r
  return publicKey d.modulus d.r y.val.val

private noncomputable def hrCoinFinGame (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) : Game :=
  letI : NeZero (3 * (d.r - 1)) := ⟨by have := d.three_le_r; omega⟩
  do
    let coin ← PMF.uniformOfFintype (Fin (3 * (d.r - 1)))
    if coin.val < 2 * d.r then
      ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
        (publicKey d.modulus d.r z.val.val))
    else
      PMF.uniformOfFintype Bool

private noncomputable def hrFinGame (setup : ℕ → PMF PrimeResiduosityDesc)
    (dist : ∀ d : PrimeResiduosityDesc, PMF (ZMod d.modulus)ˣ)
    (adversary : AdversaryOf ℕ) (n : ℕ) : Game := do
  let d ← setup n
  let z ← dist d
  hrCoinFinGame adversary n d z

private lemma advantage_hrDistinguisher_fin_at (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    Game.advantage
      (ProbComp.eval (hrDistinguisher adversary n ⟨d.modulus, d.r, z.val.val⟩))
      (hrCoinFinGame adversary n d z) ≤ 1 / 2 ^ n := by
  have hr3 : 3 ≤ d.r := d.three_le_r
  have : NeZero (3 * (d.r - 1)) := ⟨by omega⟩
  let K (coin : ℕ) : Game :=
    if coin < 2 * d.r then
      ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
        (publicKey d.modulus d.r z.val.val))
    else PMF.uniformOfFintype Bool
  rw [hrDistinguisher, ite_eq_left hr3, ProbComp.eval_bind, hrCoinFinGame,
    PMF.monad_bind_eq_bind]
  change Game.advantage _ ((PMF.uniformOfFintype (Fin (3 * (d.r - 1)))).bind fun c => K c.val) ≤ _
  rw [PMF.uniformOfFintype_fin_bind]
  simpa only [hrDistinguisherBody, apply_ite ProbComp.eval, ProbComp.eval_uniform, K] using
    Game.advantage_sampleModNat_zmod_le (3 * (d.r - 1)) n K

private lemma hrCoinFinGame_sum_toReal (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    (hrCoinFinGame adversary n d z true).toReal =
      ((2 * d.r : ℝ) / (3 * (d.r - 1) : ℕ)) *
          (ProbComp.eval (keyDistinguisherOn validMessages encryptMsg adversary n
            (publicKey d.modulus d.r z.val.val)) true).toReal +
        ((((3 * (d.r - 1) - 2 * d.r : ℕ) : ℝ) / (3 * (d.r - 1) : ℕ)) * (1 / 2)) := by
  let b := 3 * (d.r - 1)
  have h2r_le : 2 * d.r ≤ b := by have := d.three_le_r; dsimp [b]; omega
  have : NeZero b := ⟨by have := d.three_le_r; dsimp [b]; omega⟩
  have hb_ne : ((3 * (d.r - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne b
  unfold hrCoinFinGame
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_bool,
    apply_ite (fun g : Game => g true)]
  ennreal_to_real
  simp only [mul_ite, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, not_lt]
  change ((Finset.univ.filter fun c : Fin b => (c : ℕ) < 2 * d.r).card : ℝ) * _ +
      ((Finset.univ.filter fun c : Fin b => 2 * d.r ≤ (c : ℕ)).card : ℝ) * _ = _
  rw [Fin.card_filter_val_lt_of_le h2r_le, Cslib.ForMathlib.Fin.card_filter_le_val]
  push_cast; ring

private lemma hrCoinFinGame_true_toReal (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) (z : (ZMod d.modulus)ˣ) :
    ((hrCoinFinGame adversary n d z) true).toReal =
      1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
        (((Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val))
            encryptMsg adversary false n true).toReal -
          (Encryption.publicKeyGameOn validMessages
            (PMF.pure (publicKey d.modulus d.r z.val.val))
            encryptMsg adversary true n true).toReal) /
          2) := by
  let b := 3 * (d.r - 1)
  have h2r_le : 2 * d.r ≤ b := by have := d.three_le_r; dsimp [b]; omega
  have hb_pos : (0 : ℝ) < b := by
    have := d.three_le_r; dsimp [b]; exact_mod_cast (by omega : 0 < 3 * (d.r - 1))
  have hkd_prob := Encryption.probability_keyDistinguisherOn validMessages
    (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary n
  simp only [distinguishingGame, Game.withSetup, PMF.pure_bind, Game.coe_succProbability]
    at hkd_prob
  have hb_real : (b : ℝ) = 3 * ((d.r : ℝ) - 1) := by
    have : 1 ≤ d.r := d.prime_r.one_le
    dsimp [b]; push_cast [this]; ring
  rw [hrCoinFinGame_sum_toReal, hkd_prob]
  change ((2 * d.r : ℝ) / b) * _ + (((b - 2 * d.r : ℕ) : ℝ) / b) * (1 / 2) = _
  rw [Nat.cast_sub h2r_le, ← hb_real]
  push_cast; field_simp [hb_pos.ne']; ring

private lemma rthResidueDist_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((rthResidueDist d.modulus d.r >>= g) true).toReal =
      ((rthResidueFinset d.modulus d.r).card : ℝ)⁻¹ *
        ∑ z ∈ rthResidueFinset d.modulus d.r, ((g z) true).toReal := by
  rw [rthResidueDist_eq_uniformOfFinset, PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype]
  ennreal_to_real
  simp only [PMF.uniformOfFinset_apply]
  ennreal_to_real
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

private lemma nonRthResidueFinset_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z => g z.val) true).toReal =
      ((nonRthResidueFinset d.modulus d.r).card : ℝ)⁻¹ *
        ∑ z ∈ nonRthResidueFinset d.modulus d.r, ((g z) true).toReal := by
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype]
  ennreal_to_real
  simp only [PMF.uniformOfFintype_apply, Fintype.card_coe]
  ennreal_to_real
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (nonRthResidueFinset d.modulus d.r) fun z => ((g z) true).toReal

private lemma uniformUnits_bind_toReal (d : PrimeResiduosityDesc)
    (g : (ZMod d.modulus)ˣ → Game) :
    ((PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= g) true).toReal =
      (Fintype.card (ZMod d.modulus)ˣ : ℝ)⁻¹ *
        ((∑ z ∈ rthResidueFinset d.modulus d.r, ((g z) true).toReal) +
          ∑ z ∈ nonRthResidueFinset d.modulus d.r, ((g z) true).toReal) := by
  let R := rthResidueFinset d.modulus d.r
  rw [PMF.monad_bind_eq_bind, PMF.bind_apply, tsum_fintype]
  ennreal_to_real
  simp only [PMF.uniformOfFintype_apply]
  ennreal_to_real
  rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ R)),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hS : Finset.univ.filter (· ∉ R) = nonRthResidueFinset d.modulus d.r := by
    ext z; simp [R, mem_rthResidueFinset_iff, mem_nonRthResidueFinset_iff]
  rw [hS]

private lemma sum_hrCoinFin_over (d : PrimeResiduosityDesc)
    (q : (ZMod d.modulus)ˣ → ℝ) (f : Bool → (ZMod d.modulus)ˣ → ℝ)
    (hq : ∀ z, q z = 1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2))
    (T : Finset (ZMod d.modulus)ˣ) :
    ∑ z ∈ T, q z =
      (T.card : ℝ) * (1 / 2) + ((d.r : ℝ) / (3 * ((d.r : ℝ) - 1))) *
        ((∑ z ∈ T, f false z) - ∑ z ∈ T, f true z) := by
  have h1 : ∑ z ∈ T, q z = ∑ z ∈ T, (1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2)) := Finset.sum_congr rfl fun z _ => hq z
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

private lemma benaloh_hr_real_algebra (d : PrimeResiduosityDesc)
    (q : (ZMod d.modulus)ˣ → ℝ) (f : Bool → (ZMod d.modulus)ˣ → ℝ)
    (hq : ∀ z, q z = 1 / 2 + ((2 * (d.r : ℝ)) / (3 * ((d.r : ℝ) - 1))) *
      ((f false z - f true z) / 2)) :
    let R := rthResidueFinset d.modulus d.r
    let S := nonRthResidueFinset d.modulus d.r
    3 * ((Fintype.card (ZMod d.modulus)ˣ : ℝ)⁻¹ * (∑ z ∈ R, q z + ∑ z ∈ S, q z)) +
        ((R.card : ℝ)⁻¹ * ∑ z ∈ R, f false z) + ((S.card : ℝ)⁻¹ * ∑ z ∈ S, f true z) =
      3 * ((R.card : ℝ)⁻¹ * ∑ z ∈ R, q z) + ((R.card : ℝ)⁻¹ * ∑ z ∈ R, f true z) +
        ((S.card : ℝ)⁻¹ * ∑ z ∈ S, f false z) := by
  obtain ⟨y0, hy0⟩ := d.exists_nonRthResidue
  let R := rthResidueFinset d.modulus d.r
  let S := nonRthResidueFinset d.modulus d.r
  have hcR : (R.card : ℝ) = d.decExp := by
    exact_mod_cast (d.toBenalohParams y0 hy0).card_rthResidueFinset
  have hcS : (S.card : ℝ) = ((d.r : ℝ) - 1) * d.decExp := by
    have : 1 ≤ d.r := d.prime_r.one_le
    rw [show S.card = (d.r - 1) * d.decExp from card_nonRthResidueFinset d]
    push_cast [this]; rfl
  have hcU : (Fintype.card (ZMod d.modulus)ˣ : ℝ) = d.r * d.decExp := by
    have : Fintype.card (ZMod d.modulus)ˣ = d.r * d.decExp := by
      rw [ZMod.card_units_eq_totient, ← d.totient_eq, d.r_mul_decExp]
    exact_mod_cast this
  have hr_sub : (d.r : ℝ) - 1 ≠ 0 := by have := d.three_le_r; cast_linarith
  have hd_pos : (d.decExp : ℝ) ≠ 0 := by exact_mod_cast d.decExp_pos.ne'
  have hr_pos : (d.r : ℝ) ≠ 0 := by exact_mod_cast d.prime_r.pos.ne'
  dsimp only
  rw [sum_hrCoinFin_over d q f hq R, sum_hrCoinFin_over d q f hq S, hcR, hcS, hcU]
  field_simp [hr_sub, hd_pos, hr_pos]
  ring

private lemma benaloh_hr_identity_at (adversary : AdversaryOf ℕ) (n : ℕ)
    (d : PrimeResiduosityDesc) :
    3 * ((PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= fun z =>
        hrCoinFinGame adversary n d z) true) +
      ((rthResidueDist d.modulus d.r >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary false n) true) +
      ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val.val)) encryptMsg adversary true n) true) =
    3 * ((rthResidueDist d.modulus d.r >>= fun z =>
        hrCoinFinGame adversary n d z) true) +
      ((rthResidueDist d.modulus d.r >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val)) encryptMsg adversary true n) true) +
      ((PMF.uniformOfFintype (nonRthResidueFinset d.modulus d.r) >>= fun z =>
        Encryption.publicKeyGameOn validMessages
          (PMF.pure (publicKey d.modulus d.r z.val.val.val))
          encryptMsg adversary false n) true) := by
  let gPubAt (bit : Bool) (u : (ZMod d.modulus)ˣ) : Game :=
    Encryption.publicKeyGameOn validMessages
      (PMF.pure (publicKey d.modulus d.r u.val.val)) encryptMsg adversary bit n
  ennreal_to_real
  change 3 * Pr[PMF.uniformOfFintype (ZMod d.modulus)ˣ >>= hrCoinFinGame adversary n d] +
      Pr[rthResidueDist d.modulus d.r >>= gPubAt false] +
      Pr[do let z ← PMF.uniformOfFintype ↥(nonRthResidueFinset d.modulus d.r); gPubAt true ↑z] =
    3 * Pr[rthResidueDist d.modulus d.r >>= hrCoinFinGame adversary n d] +
      Pr[rthResidueDist d.modulus d.r >>= gPubAt true] +
      Pr[do let z ← PMF.uniformOfFintype ↥(nonRthResidueFinset d.modulus d.r); gPubAt false ↑z]
  rw [uniformUnits_bind_toReal, rthResidueDist_bind_toReal, rthResidueDist_bind_toReal,
    rthResidueDist_bind_toReal, nonRthResidueFinset_bind_toReal, nonRthResidueFinset_bind_toReal]
  exact benaloh_hr_real_algebra d (fun z => (hrCoinFinGame adversary n d z true).toReal)
    (fun bit z => (gPubAt bit z true).toReal) (hrCoinFinGame_true_toReal adversary n d)

private lemma publicKey_hr_real_identity
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    3 * hrFinGame setup (fun d => PMF.uniformOfFintype (ZMod d.modulus)ˣ) adversary n true +
        Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary false n true +
        Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
          encryptMsg adversary true n true =
      3 * hrFinGame setup (fun d => rthResidueDist d.modulus d.r) adversary n true +
        Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary true n true +
        Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
          encryptMsg adversary false n true := by
  have hsplit (L : PMF (List Bool)) (bit : Bool) :
      Encryption.publicKeyGameOn validMessages L encryptMsg adversary bit n =
        L.bind fun pk => Encryption.publicKeyGameOn validMessages (PMF.pure pk)
          encryptMsg adversary bit n := by
    simp only [Encryption.publicKeyGameOn, PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [hsplit (rthResiduePublicKeyLaw setup n) false, hsplit (rthResiduePublicKeyLaw setup n) true,
    hsplit (publicKeyLaw setup n) false, hsplit (publicKeyLaw setup n) true]
  simp only [hrFinGame, publicKeyLaw, rthResiduePublicKeyLaw,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, PMF.bind_apply,
    PMF.bind_apply]
  simp only [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun d => ?_
  simpa only [mul_add, mul_left_comm, PMF.monad_bind_eq_bind] using
    congrArg (setup n d * ·) (benaloh_hr_identity_at adversary n d)

private lemma advantage_hrFin_diff_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    Game.advantage
        (hrFinGame setup (fun d => PMF.uniformOfFintype (ZMod d.modulus)ˣ) adversary n)
        (hrFinGame setup (fun d => rthResidueDist d.modulus d.r) adversary n) ≤
      Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) + 2 / 2 ^ n := by
  have hfin (dist : ∀ d : PrimeResiduosityDesc, PMF (ZMod d.modulus)ˣ) :
      Game.advantage
        ((setup n) >>= fun d => (dist d) >>= fun z =>
          ProbComp.eval (hrDistinguisher adversary n ⟨d.modulus, d.r, z.val.val⟩))
        (hrFinGame setup dist adversary n) ≤ 1 / 2 ^ n := by
    unfold hrFinGame
    peel_binds d z
    exact advantage_hrDistinguisher_fin_at adversary n d z
  game_trans
    [hrIdealGame setup (hrDistinguisher adversary) n,
     hrRealGame setup (hrDistinguisher adversary) n]
    using [show Game.advantage (hrIdealGame setup (hrDistinguisher adversary) n) _ ≤ _ from hfin _,
      le_rfl,
      show Game.advantage (hrRealGame setup (hrDistinguisher adversary) n) _ ≤ _ from hfin _]

private lemma advantage_publicKeyLaw_vs_rth_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary false n)
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary true n) ≤
      3 * Game.advantage
        (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) +
      Game.advantage
        (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary false n)
        (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
          encryptMsg adversary true n) +
      6 / 2 ^ n := by
  have hreal_id := publicKey_hr_real_identity setup adversary n
  ennreal_to_real at hreal_id
  have hfin_diff := advantage_hrFin_diff_le setup adversary n
  rw [← NNReal.coe_le_coe] at hfin_diff ⊢
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    Game.coe_advantage, Game.coe_succProbability] at hfin_diff ⊢
  rw [abs_le] at hfin_diff ⊢
  have hy := abs_le.mp (le_rfl :
    |Pr[Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary false n] -
      Pr[Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary true n]| ≤ _)
  have h6 : (6 : ℝ) / 2 ^ n = 3 * (2 / 2 ^ n) := by ring
  constructor <;> linarith

private noncomputable def idealRthEncrypt (d : PrimeResiduosityDesc) : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u => encNat (u ^ d.r).val.val

private lemma idealRthEncrypt_eq_shifted (d : PrimeResiduosityDesc) {y : (ZMod d.modulus)ˣ}
    (hy : IsRthResidue d.modulus d.r y) (m : ℕ) :
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map
        (fun u : (ZMod d.modulus)ˣ => encNat (y ^ m * u ^ d.r).val.val) =
      idealRthEncrypt d := by
  obtain ⟨w, hw⟩ := hy
  unfold idealRthEncrypt
  relabel_uniform (Equiv.mulLeft (w ^ m)) with u
  congr 1; congr 1
  simp only [Equiv.coe_mulLeft]
  rw [mul_pow, ← pow_mul, mul_comm m d.r, pow_mul, hw]

private lemma idealRthEncrypt_eq_unitOrOne (d : PrimeResiduosityDesc) {y : (ZMod d.modulus)ˣ}
    (hy : IsRthResidue d.modulus d.r y) (m : ℕ) :
    idealRthEncrypt d = (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map
        fun u : (ZMod d.modulus)ˣ => encNat (powMod d.modulus y.val.val m *
          powMod d.modulus (unitOrOne d.modulus u.val.val) d.r % d.modulus) := by
  rw [← idealRthEncrypt_eq_shifted d hy m]
  congr 1; funext u
  rw [unitOrOne_val_coe_unit u]
  have hz : ((y ^ m * u ^ d.r : (ZMod d.modulus)ˣ).val : ZMod d.modulus) =
      ((powMod d.modulus y.val.val m * powMod d.modulus u.val.val d.r %
        d.modulus : ℕ) : ZMod d.modulus) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.natCast_mod, Nat.cast_mul,
      natCast_powMod d.modulus_pos.ne', ZMod.natCast_zmod_val]
  simpa only [ZMod.val_natCast, Nat.mod_mod] using congrArg encNat (congrArg ZMod.val hz)

private noncomputable def idealRthPublicKeyGame
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ) : Game :=
  (setup n) >>= fun d => (rthResidueDist d.modulus d.r) >>= fun y =>
    (ProbComp.eval (adversary.choose n (publicKey d.modulus d.r y.val.val))) >>= fun choice =>
      if validMessages n (publicKey d.modulus d.r y.val.val)
          (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        (idealRthEncrypt d) >>= fun c =>
          ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)
      else
        PMF.pure false

private lemma advantage_rthPublicKeyGameOn_bit_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) (bit : Bool) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary bit n)
      (idealRthPublicKeyGame setup adversary n) ≤ 5 / 2 ^ n := by
  simp only [Encryption.publicKeyGameOn, rthResiduePublicKeyLaw, idealRthPublicKeyGame,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds d y choice
  by_cases hvalid : validMessages n (publicKey d.modulus d.r y.val.val)
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hvalid, ↓reduceIte]
    have hy_mem : y ∈ rthResidueFinset d.modulus d.r := by
      by_contra hnot
      have hy' := (rthResidueDist_eq_uniformOfFinset d.modulus d.r) ▸ y_mem
      rw [PMF.mem_support_iff, PMF.uniformOfFinset_apply] at hy'
      simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hy'
    have hy_res : IsRthResidue d.modulus d.r y :=
      (mem_rthResidueFinset_iff d.modulus d.r y).mp hy_mem
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let pk := publicKey d.modulus d.r y.val.val
    let K (u : ℕ) : Game := ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
      (encNat (powMod d.modulus y.val.val m *
        powMod d.modulus (unitOrOne d.modulus u) d.r % d.modulus)))
    have h1 : (ProbComp.eval (encryptMsg n pk m)).bind
        (fun c => ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)) =
        (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
          K := by
      rw [eval_encryptMsg]
      simp only [pk, pkModulus_publicKey, pkBlockSize_publicKey, pkBase_publicKey, PMF.bind_map, K]
      rfl
    have h2 : (idealRthEncrypt d).bind
        (fun c => ProbComp.eval (adversary.guess n (ChoiceOut.state choice) c)) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u => K u.val.val := by
      rw [idealRthEncrypt_eq_unitOrOne d hy_res m, PMF.bind_map]; rfl
    rw [h1, h2]
    exact Game.advantage_sampleModNat_units_le d.prime_p d.prime_q d.p_ne_q
      (hsize d d_mem).1 (hsize d d_mem).2 K
  · simp only [hvalid]
    exact (Game.advantage_self _).trans_le zero_le

private lemma advantage_rthPublicKeyGameOn_le
    (setup : ℕ → PMF PrimeResiduosityDesc) (adversary : AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    Game.advantage
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary false n)
      (Encryption.publicKeyGameOn validMessages (rthResiduePublicKeyLaw setup n)
        encryptMsg adversary true n) ≤ 10 / 2 ^ n := by
  game_trans [idealRthPublicKeyGame setup adversary n]
    using [advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize false,
      advantage_rthPublicKeyGameOn_bit_le setup adversary n hsize true]

/-- Concrete IND-CPA bound for Benaloh encryption: for any key generator `gen` whose support has
`n`-bit prime factors, the word-level IND-CPA advantage is at most
`3 * Adv_HR + 17 / 2 ^ n`. -/
theorem advantage_benalohGameOn_le_higherResiduosity
    {gen : ℕ → ProbComp PrimeResiduosityDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary) n ≤
      3 * Game.advantage
        (hrRealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n)
        (hrIdealGame (fun k => ProbComp.eval (gen k)) (hrDistinguisher adversary) n) +
      17 / 2 ^ n := by
  let setup := fun k => ProbComp.eval (gen k)
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.gameOn validMessages (keyGen gen) encryptMsg adversary bit n))
        (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
          encryptMsg adversary bit n) ≤
        1 / 2 ^ (n + 1) := by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn]
    exact Game.advantage_bind_le_of_closeTo (closeTo_keyGen_publicKeyLaw gen n) _
  have hpub : Game.advantage
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary false n)
      (Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n)
        encryptMsg adversary true n) ≤
      3 * Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
        (hrIdealGame setup (hrDistinguisher adversary) n) + 16 / 2 ^ n := by
    have h1 := advantage_publicKeyLaw_vs_rth_le setup adversary n
    have h2 := advantage_rthPublicKeyGameOn_le setup adversary n hsize
    calc _ ≤ 3 * Game.advantage (hrRealGame setup (hrDistinguisher adversary) n)
              (hrIdealGame setup (hrDistinguisher adversary) n) + 10 / 2 ^ n + 6 / 2 ^ n :=
          h1.trans (by gcongr)
      _ = _ := by ring
  have htwo : (1 : ℝ≥0) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by rw [pow_succ]; ring
  game_trans
    [Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n) encryptMsg adversary false n,
     Encryption.publicKeyGameOn validMessages (publicKeyLaw setup n) encryptMsg adversary true n]
    using [hhop false, hpub, hhop true]

/-- Step toward #5293: if Higher Residuosity is hard relative to `fun k => ProbComp.eval (gen k)`
and `gen n` eventually generates primes of bit-length at least `n`, then `(keyGen gen, encryptMsg)`
is `INDCPAOn validMessages encNat`-secure against all uniform strict-PPT adversaries. -/
theorem indcpaOn_benaloh_of_higherResiduosityHard
    {gen : ℕ → ProbComp PrimeResiduosityDesc}
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hHR : HigherResiduosityHard fun k => ProbComp.eval (gen k)) :
    Encryption.INDCPAOn validMessages encNat (keyGen gen) encryptMsg := by
  intro adversary hadv
  have _ := hHR (hrDistinguisher adversary) (isPPTOn_hrDistinguisher hadv)
  negligible eventually hsize.mono fun n hn =>
    advantage_benalohGameOn_le_higherResiduosity hn adversary

end

end Cslib.Crypto.Benaloh
