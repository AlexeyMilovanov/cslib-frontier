/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring
public import CslibFrontier.Crypto.Computational.NaccacheStern
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Decisional higher residuosity assumption

The asymptotic decisional higher-residuosity assumption (`HigherResiduosityHard`) over valid
Naccache–Stern key descriptors (`NaccacheStern.KeyDesc`), together with the reduction showing that
decisional higher residuosity hardness on keys with nontrivial message modulus (`1 < d.sigma`)
implies integer factoring hardness (`ModulusFactoringHard`).

## Main definitions

* `Cslib.Crypto.NaccacheStern.KeyDesc`: bundled valid Naccache–Stern key parameters
  `(p, q, s, gVal)` with `gVal < p * q` coprime to `p * q`.
* `Cslib.Crypto.NaccacheStern.encPK`: binary encoding of the public key `(N, σ, gVal)`.
* `Cslib.Crypto.encHigherResiduosityInput`: input encoding `(1^n, ((N, σ, gVal), y))`.
* `Cslib.Crypto.higherResiduosityRealGame`, `Cslib.Crypto.higherResiduosityRandomGame`,
  `Cslib.Crypto.HigherResiduosityHard`: the decisional higher-residuosity games and assumption.
* `Cslib.Crypto.factorToHigherResiduosity`: explicit PPT reduction from higher-residuosity
  distinguishing to integer factoring.

## Main results

* `Cslib.Crypto.HigherResiduosityHard.modulusFactoringHard`: `HigherResiduosityHard` over setups
  with `1 < d.sigma` implies `ModulusFactoringHard`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace NaccacheStern

/-- Bundled valid Naccache–Stern key parameters `(p, q, s, gVal)` with `gVal < p * q` coprime to
`p * q`. -/
structure KeyDesc where
  /-- First prime factor `p`. -/
  p : ℕ
  /-- Second prime factor `q`. -/
  q : ℕ
  /-- List of message-space prime factors `s`. -/
  s : List ℕ
  /-- Canonical natural representative of the public generator `g` in `0 .. p * q - 1`. -/
  gVal : ℕ
  /-- The canonical generator representative lies below `p * q`. -/
  g_lt : gVal < p * q
  /-- The generator representative is coprime to `p * q`. -/
  g_coprime : gVal.Coprime (p * q)
  /-- The parameters satisfy `NaccacheStern.ValidKey`. -/
  validKey : ValidKey p q s.length (listFactors s) (ZMod.unitOfCoprime gVal g_coprime)

namespace KeyDesc

/-- Public RSA modulus `N = p * q`. -/
abbrev modulus (d : KeyDesc) : ℕ := d.p * d.q

/-- Message modulus `σ = msgModulus (listFactors d.s)`. -/
abbrev sigma (d : KeyDesc) : ℕ := msgModulus (listFactors d.s)

/-- Computed totient `φ(N) = (p - 1) * (q - 1)`. -/
abbrev totient (d : KeyDesc) : ℕ := totientVal d.p d.q

/-- Public generator as a unit in `(ZMod d.modulus)ˣ`. -/
@[expose] def gen (d : KeyDesc) : (ZMod d.modulus)ˣ :=
  ZMod.unitOfCoprime d.gVal d.g_coprime

/-- The modulus is strictly greater than `1`. -/
theorem one_lt_modulus (d : KeyDesc) : 1 < d.modulus := by
  have hp := d.validKey.p_prime.one_lt
  have hq := d.validKey.q_prime.one_lt
  nlinarith

instance instNeZeroModulus (d : KeyDesc) : NeZero d.modulus :=
  ⟨by have := d.one_lt_modulus; omega⟩

instance instFactOneLtModulus (d : KeyDesc) : Fact (1 < d.modulus) :=
  ⟨d.one_lt_modulus⟩

/-- `d.totient` equals Euler's totient `d.modulus.totient`. -/
theorem totient_eq (d : KeyDesc) : d.totient = d.modulus.totient := by
  have hk := d.validKey
  rw [totient, totientVal, modulus,
    Nat.totient_mul ((Nat.coprime_primes hk.p_prime hk.q_prime).mpr hk.p_ne_q),
    Nat.totient_prime hk.p_prime, Nat.totient_prime hk.q_prime]

/-- `d.gen` has canonical natural value `d.gVal`. -/
theorem gen_val (d : KeyDesc) : (d.gen : ZMod d.modulus).val = d.gVal := by
  rw [gen, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt d.g_lt]

/-- `d.sigma` equals the list product `d.s.prod`. -/
theorem sigma_eq_prod (d : KeyDesc) : d.sigma = d.s.prod := by
  rw [sigma, msgModulus, ← List.ofFn_eq_map]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [listFactors]

/-- The data fields `(p, q, s, gVal)` of a key descriptor; the proof fields are determined by them.
-/
@[expose] def toTuple : KeyDesc ↪ ℕ × ℕ × List ℕ × ℕ :=
  ⟨fun d => (d.p, d.q, d.s, d.gVal), by
    rintro ⟨p, q, s, gVal, _, _, _⟩ ⟨p', q', s', gVal', _, _, _⟩ h
    cases h
    rfl⟩

end KeyDesc

/-- Encoding of a `KeyDesc` as `(p, q, s, gVal)` (`p`, `q`, `s` framed). -/
@[expose] def encKeyDesc : KeyDesc ↪ List Bool :=
  KeyDesc.toTuple.trans (encProd encNat (encProd encNat (encProd (encList encNat) encNat)))

/-- Binary encoding of a Naccache–Stern public key triple `(N, σ, gVal)` (`N`, `σ`, `gVal` in
binary, with `N` and `σ` framed). -/
abbrev encPK : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

end NaccacheStern

open NaccacheStern

/-- Higher-residuosity input `(1^n, ((N, σ, gVal), y))`: `n` in unary, `N`, `σ`, `gVal`, `y` in
binary, with `n`, the public-key triple, `N`, and `σ` framed. -/
abbrev encHigherResiduosityInput : (ℕ × (ℕ × ℕ × ℕ) × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encPK encNat)

/-- Real higher-residuosity experiment at descriptor `d`: sample a uniform unit `r` modulo
`d.modulus` and pass `r ^ d.sigma` to `D`. -/
@[expose] noncomputable def hrRealExperiment (d : KeyDesc) (D : (ZMod d.modulus)ˣ → Experiment) :
    Experiment := do
  let r ← ProbComp.uniform (ZMod d.modulus)ˣ
  D (r ^ d.sigma)

/-- Random higher-residuosity experiment at descriptor `d`: sample a uniform unit `y` modulo
`d.modulus` and pass `y` to `D`. -/
@[expose] noncomputable def hrRandomExperiment (d : KeyDesc) (D : (ZMod d.modulus)ˣ → Experiment) :
    Experiment := do
  let y ← ProbComp.uniform (ZMod d.modulus)ˣ
  D y

/-- The real decisional higher-residuosity game over setup `setup`. -/
@[expose] noncomputable def higherResiduosityRealGame (setup : ℕ → PMF KeyDesc)
    (distinguisher : ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => hrRealExperiment d fun y =>
    distinguisher n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)

/-- The random decisional higher-residuosity game over setup `setup`. -/
@[expose] noncomputable def higherResiduosityRandomGame (setup : ℕ → PMF KeyDesc)
    (distinguisher : ℕ → (ℕ × ℕ × ℕ) × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => hrRandomExperiment d fun y =>
    distinguisher n ((d.modulus, d.sigma, d.gVal), (y : ZMod d.modulus).val)

/-- The decisional higher-residuosity assumption relative to a key-descriptor law
`setup : ℕ → PMF KeyDesc`.

This assumption is novel to this library: no local cited source states this exact `(N, σ, gVal)`
higher-residuosity distinguishing game for Naccache–Stern keys drawn from an arbitrary setup law
`setup`. Every uniform strict PPT distinguisher given `(1^n, (N, σ, gVal), y)` has negligible
advantage in distinguishing a uniform `σ`-th residue `r ^ σ` modulo `N` from a uniform unit modulo
`N`. Over setups whose keys satisfy `1 < d.sigma`, `HigherResiduosityHard` implies
`ModulusFactoringHard` (`HigherResiduosityHard.modulusFactoringHard`). -/
@[expose] def HigherResiduosityHard (setup : ℕ → PMF KeyDesc) : Prop :=
  Game.Indistinguishable (higherResiduosityRealGame setup) (higherResiduosityRandomGame setup)
    fun distinguisher => IsPPTOn encHigherResiduosityInput encBool
      (fun input => distinguisher input.1 input.2)

/-! ### Higher-residuosity hardness implies integer factoring hardness -/

/-- Cofactor-exponentiation test for `σ`-th residuosity modulo `N` from candidate factors
`(a, b)` of `N`. -/
@[expose] def hrResidueTest (N σ y a b : ℕ) : Bool :=
  decide (1 < a ∧ 1 < b ∧ a * b = N ∧ 1 < σ ∧ (a - 1) * (b - 1) % σ = 0 ∧
    y ^ ((a - 1) * (b - 1) / σ) % (if N = 0 then 1 else N) = 1)

/-- Explicit PPT reduction from decisional higher-residuosity distinguishing to integer factoring:
run `F n N` to obtain candidate factors `(a, b)` and test `y ^ (φ(N) / σ) ≡ 1 [MOD N]`. -/
@[expose] def factorToHigherResiduosity (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (input : (ℕ × ℕ × ℕ) × ℕ) : ProbComp Bool := do
  let ((modulus, sigma, _), challenge) := input
  let ab ← F n modulus
  return hrResidueTest modulus sigma challenge ab.1 ab.2

/-- `hrResidueTest` is computable in polynomial time for polynomial-time arguments. -/
theorem computableInPolyTime_hrResidueTest {α : Type} {enc : α ↪ List Bool}
    {N σ y a b : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hσ : ComputableInPolyTime σ enc encNat)
    (hy : ComputableInPolyTime y enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => hrResidueTest (N x) (σ x) (y x) (a x) (b x)) enc encBool := by
  have _ : ComputableInPolyTime
      (fun x => y x ^ ((a x - 1) * (b x - 1) / σ x) % (if N x = 0 then 1 else N x))
      enc encNat :=
    ComputableInPolyTime.binary_powMod hy (by fun_prop) (by fun_prop) fun x => by
      split_ifs <;> omega
  realize_ppt [hrResidueTest]

/-- `factorToHigherResiduosity F` is uniform PPT whenever `F` is uniform PPT. -/
theorem isPPTOn_factorToHigherResiduosity {F : ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => F input.1 input.2)) :
    IsPPTOn encHigherResiduosityInput encBool
      (fun input => factorToHigherResiduosity F input.1 input.2) := by
  have _ := @computableInPolyTime_hrResidueTest
  realize_ppt [factorToHigherResiduosity]

/-- Every `d.sigma`-th power modulo `d.modulus` is killed by the cofactor `d.totient / d.sigma`.
-/
theorem pow_sigma_pow_cofactor (d : KeyDesc) (r : (ZMod d.modulus)ˣ) :
    (r ^ d.sigma) ^ (d.totient / d.sigma) = 1 := by
  have htot : (r : (ZMod d.modulus)ˣ) ^ d.totient = 1 := by
    rw [d.totient_eq, ← ZMod.card_units_eq_totient, pow_card_eq_one]
  rw [← pow_mul, Nat.mul_div_cancel' d.validKey.sigma_dvd_totient, htot]

/-- When `1 < d.sigma`, `hrResidueTest` accepts `(u : ZMod d.modulus).val` and `(a, b)` iff
`(a, b)` nontrivially factors `d.modulus` and `u ^ (d.totient / d.sigma) = 1`. -/
theorem hrResidueTest_eq_decide (d : KeyDesc) (hσ : 1 < d.sigma)
    (u : (ZMod d.modulus)ˣ) (a b : ℕ) :
    hrResidueTest d.modulus d.sigma (u : ZMod d.modulus).val a b =
      decide (1 < a ∧ 1 < b ∧ a * b = d.modulus ∧ u ^ (d.totient / d.sigma) = 1) := by
  have hk := d.validKey
  unfold hrResidueTest
  simp only [NeZero.ne d.modulus, ↓reduceIte, decide_eq_decide]
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun hab => ?_
  have htot : (a - 1) * (b - 1) = d.totient := by
    rcases mul_eq_mul_primes_cases hk.p_prime hk.q_prime ha hb hab with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  have hmod : d.totient % d.sigma = 0 := Nat.mod_eq_zero_of_dvd hk.sigma_dvd_totient
  rw [htot, hmod, val_pow_mod_eq_one_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨hσ, rfl, h⟩⟩

private theorem two_mul_card_filter_pow_cofactor_eq_one_le (d : KeyDesc) (hσ : 1 < d.sigma) :
    2 * (Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
      y ^ (d.totient / d.sigma) = 1)).card ≤ Fintype.card (ZMod d.modulus)ˣ := by
  set K : Subgroup (ZMod d.modulus)ˣ := (powMonoidHom (d.totient / d.sigma)).ker
  have hcard : (Finset.univ.filter (fun y : (ZMod d.modulus)ˣ =>
      y ^ (d.totient / d.sigma) = 1)).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype
      (Finset.univ.filter fun y : (ZMod d.modulus)ˣ => y ^ (d.totient / d.sigma) = 1)
      fun _ => by simp [K, MonoidHom.mem_ker, powMonoidHom_apply]).symm
  have hgen_nmem : d.gen ∉ K := by
    intro hmem
    have hord : orderOf (d.gen ^ (d.totient / d.sigma)) = d.sigma :=
      d.validKey.orderOf_gen_pow_cofactor
    rw [show d.gen ^ (d.totient / d.sigma) = 1 from hmem, orderOf_one] at hord
    omega
  have hne_one : K.index ≠ 1 := fun h1 => hgen_nmem ((Subgroup.index_eq_one.mp h1).symm ▸ trivial)
  have htwo_le : 2 ≤ K.index := by
    have hpos : 0 < K.index := Subgroup.index_pos
    omega
  rw [hcard, ← Nat.card_eq_fintype_card, ← K.card_mul_index]
  calc 2 * Nat.card K = Nat.card K * 2 := mul_comm _ _
    _ ≤ Nat.card K * K.index := Nat.mul_le_mul_left _ htwo_le

/-- In `higherResiduosityRealGame`, `factorToHigherResiduosity F` succeeds with the exact
distribution of `modulusFactoringGame` on `(setup k).map KeyDesc.modulus`. -/
theorem higherResiduosityRealGame_factorToHigherResiduosity (setup : ℕ → PMF KeyDesc)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    higherResiduosityRealGame setup (factorToHigherResiduosity F) n =
      modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n := by
  unfold higherResiduosityRealGame Game.withSetup hrRealExperiment
    modulusFactoringGame factorToHigherResiduosity
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  refine PMF.ext fun b => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun d => ?_
  by_cases h0 : setup n d = 0
  · simp [h0]
  · simp only [hrResidueTest_eq_decide d (hσ d h0), pow_sigma_pow_cofactor, and_true]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Twice the success probability of `factorToHigherResiduosity F` in `higherResiduosityRandomGame`
is at most the factoring success probability of `F`. -/
theorem two_mul_succProbability_hrRandomGame_factorToHigherResiduosity_le
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    2 * Game.succProbability (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) ≤
      Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n) := by
  unfold higherResiduosityRandomGame Game.withSetup hrRandomExperiment factorToHigherResiduosity
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact two_mul_succProbability_uniform_factorTest_le setup KeyDesc.modulus F n _
    (fun d a => a ^ (d.totient / d.sigma) = 1)
    (fun d hd a ab => hrResidueTest_eq_decide d (hσ d hd) a ab.1 ab.2)
    (fun d hd => two_mul_card_filter_pow_cofactor_eq_one_le d (hσ d hd))

/-- The factoring success probability of `F` is at most twice the higher-residuosity
distinguishing advantage of `factorToHigherResiduosity F`. -/
theorem succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame
    (setup : ℕ → PMF KeyDesc) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) (n : ℕ)
    (hσ : ∀ d ∈ (setup n).support, 1 < d.sigma) :
    Game.succProbability
        (modulusFactoringGame (fun k => (setup k).map KeyDesc.modulus) F n) ≤
      2 * Game.advantage (higherResiduosityRealGame setup (factorToHigherResiduosity F) n)
        (higherResiduosityRandomGame setup (factorToHigherResiduosity F) n) := by
  rw [higherResiduosityRealGame_factorToHigherResiduosity setup F n hσ]
  exact Game.succProbability_le_two_mul_advantage
    (two_mul_succProbability_hrRandomGame_factorToHigherResiduosity_le setup F n hσ)

/-- Integer factoring hardness under `HigherResiduosityHard` when every generated key has
nontrivial message modulus (`1 < d.sigma`). -/
theorem HigherResiduosityHard.modulusFactoringHard {setup : ℕ → PMF KeyDesc}
    (h : HigherResiduosityHard setup)
    (hσ : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, 1 < d.sigma) :
    ModulusFactoringHard (fun n => (setup n).map KeyDesc.modulus) := by
  intro F hF
  have _ := h (factorToHigherResiduosity F) (isPPTOn_factorToHigherResiduosity hF)
  negligible eventually hσ.mono fun n hn =>
    succProbability_modulusFactoringGame_le_two_mul_advantage_hrGame setup F n hn

end Cslib.Crypto
