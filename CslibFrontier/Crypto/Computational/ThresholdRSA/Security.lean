/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.RSAUnitInversion
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Scheme
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Static-corruption core EUF-CMA step for Shoup's `2Δ`-scaled threshold RSA

This module provides a computable, uniform strict PPT reduction
(`staticUnverifiedThreshRSAToUnitRSA`, certified by `isPPT_staticUnverifiedThreshRSAToUnitRSA`) and
a static-corruption unverified-share core EUF-CMA security step
(`RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma`,
`RSAOneWay.staticUnverifiedThreshRSA_eufCma`) for the word-level Shoup `2Δ`-scaled threshold RSA
scheme (`CslibFrontier/Crypto/Computational/ThresholdRSA/Scheme.lean`) in the random-oracle model
under the existing RSA inversion assumptions `RSAUnitOneWay` and `RSAOneWay`, as a step toward
`[Shoup2000Threshold]`, Theorem 1.

## Scope and remaining gaps vs. `[Shoup2000Threshold]` Theorem 1 (tracked under `#5293`)

This is a **static-corruption, unverified-share, per-message-freshness core EUF-CMA step**, not
the full Theorem 1 endpoint of `[Shoup2000Threshold]` (no `CslibFrontierResults/` registration is
claimed here; full Theorem 1 remains open under `#5293`):

* **Omitted robustness / verification layer (`#5293`):** formalizes the core `2Δ`-scaled partial
  signing, combination, and Bézout extraction protocol without Shoup's verification keys
  `v, VK_i = v^{Δ s_i} mod N` or Chaum–Pedersen NIZK proofs `(c, z)` of partial-signature
  correctness (both robustness and the adversary's view of `VK_i` and share proofs in the
  unforgeability game remain open).
* **Per-message freshness (`#5293`):** `realThresholdOracle` records `msg` as signed as soon as
  *any single* uncorrupted server is queried on `msg` (`!signed.contains out.1`), rather than
  tracking `< threshold - |rawC|` uncorrupted partial-signature queries per message. This matches
  Shoup's unforgeability condition when `|rawC| = threshold - 1` and is weaker when
  `|rawC| < threshold - 1`.
* **Stateless `corrupt → forge`, fixed `(parties, threshold)`, and unit ROM (`#5293`):**
  `ThresholdForger.corrupt` passes no auxiliary state to `ThresholdForger.forge`, `(parties,
  threshold)` are fixed constants independent of `n`, and `realHashLookup` maps directly into
  `(ZMod N)ˣ`.

## Main definitions

* `Cslib.Crypto.ThresholdRSA.safePrimeM`, `Cslib.Crypto.ThresholdRSA.SafePrimeRSAWitness`:
  safe-prime RSA witness `p = 2 * p' + 1`, `q = 2 * q' + 1` with Sophie Germain primes
  `p', q' > parties` and `1 ≤ threshold ≤ parties`.
* `Cslib.Crypto.ThresholdRSA.ThresholdForger`, `Cslib.Crypto.ThresholdRSA.ThresholdForger.IsPPT`,
  `Cslib.Crypto.ThresholdRSA.shamirPoly`, `Cslib.Crypto.ThresholdRSA.realHashLookup`,
  `Cslib.Crypto.ThresholdRSA.realThresholdOracle`,
  `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSAEufCmaGame`,
  `Cslib.Crypto.ThresholdRSA.StaticUnverifiedThreshRSAEUFCMA`: static-corruption ROM core
  unverified-share EUF-CMA game and security predicate against two-stage uniform PPT / oracle-PPT
  forgers.
* `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSAToUnitRSA`: strict PPT reduction from
  `ThresholdForger` to `RSAInverter` (`rsaUnitInversionGame`).
* `Cslib.Crypto.ThresholdRSA.threshForgeInputBound`: explicit encoded `(pk, corruptedShares)`
  input length bound for `ThresholdForger`.
* `Cslib.Crypto.ThresholdRSA.rsaTrapdoorForger`: explicit `1`-query uniform strict-PPT
  trapdoor-exponent `ThresholdForger`.

## Main results

* `Cslib.Crypto.ThresholdRSA.isPPT_staticUnverifiedThreshRSAToUnitRSA`: strict PPT certificate for
  the reduction `staticUnverifiedThreshRSAToUnitRSA`.
* `Cslib.Crypto.ThresholdRSA.succProbability_staticUnverifiedThreshRSAEufCmaGame_le`: concrete
  reduction bound relating `staticUnverifiedThreshRSAEufCmaGame` to `rsaUnitInversionGame` of
  `staticUnverifiedThreshRSAToUnitRSA`.
* `Cslib.Crypto.ThresholdRSA.RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma`,
  `Cslib.Crypto.ThresholdRSA.RSAOneWay.staticUnverifiedThreshRSA_eufCma`: static-corruption
  unverified-share core EUF-CMA security step under `RSAUnitOneWay` and `RSAOneWay` (a step toward
  `[Shoup2000Threshold]`, Theorem 1; `#5293`).
* `Cslib.Crypto.ThresholdRSA.isPPT_rsaTrapdoorForger`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaTrapdoorForger_ge`,
  `Cslib.Crypto.ThresholdRSA.not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key`:
  `1`-query trapdoor forgery lower bound and asymptotic `StaticUnverifiedThreshRSAEUFCMA`
  refutation.

## References

* [V. Shoup, *Practical Threshold Signatures*, EUROCRYPT 2000, §4.1–4.2][Shoup2000Threshold].
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Protocols.ThresholdRSA
open Cslib.Crypto.Protocols.Threshold
open scoped BigOperators ENNReal NNReal

/-! ### 1. Safe-prime RSA keys and group exponent `2 * p' * q'` -/

/-- Canonical safe-prime subgroup order `m = ((p - 1) / 2) * ((q - 1) / 2)` extracted from an
`RSADesc`. -/
@[expose] def safePrimeM (desc : RSADesc) : ℕ :=
  ((desc.p - 1) / 2) * ((desc.q - 1) / 2)

/-- Witness that `desc` is a safe-prime RSA key suitable for `parties`-party `threshold`-threshold
Shoup RSA unforgeability: `desc.p = 2 * p' + 1`, `desc.q = 2 * q' + 1` with Sophie Germain primes
`p', q' > parties` and `1 ≤ threshold ≤ parties`. -/
structure SafePrimeRSAWitness (parties threshold : ℕ) (desc : RSADesc) where
  /-- Half-totient Sophie Germain prime for `desc.p`. -/
  p' : ℕ
  /-- Half-totient Sophie Germain prime for `desc.q`. -/
  q' : ℕ
  /-- Primality of `p'`. -/
  hp' : Nat.Prime p'
  /-- Primality of `q'`. -/
  hq' : Nat.Prime q'
  /-- Safe-prime equation for `desc.p`. -/
  hp_eq : desc.p = 2 * p' + 1
  /-- Safe-prime equation for `desc.q`. -/
  hq_eq : desc.q = 2 * q' + 1
  /-- Lower bound `parties < p'`. -/
  hparties_lt_p' : parties < p'
  /-- Lower bound `parties < q'`. -/
  hparties_lt_q' : parties < q'
  /-- Positive signing threshold. -/
  hthreshold_pos : 0 < threshold
  /-- Threshold at most party count. -/
  hthreshold_le : threshold ≤ parties

namespace SafePrimeRSAWitness

variable {parties threshold : ℕ} {desc : RSADesc}

theorem m_eq (w : SafePrimeRSAWitness parties threshold desc) :
    safePrimeM desc = w.p' * w.q' := by
  rw [safePrimeM, w.hp_eq, w.hq_eq]
  simp

private theorem m_pos (w : SafePrimeRSAWitness parties threshold desc) : 0 < w.p' * w.q' :=
  Nat.mul_pos w.hp'.pos w.hq'.pos

private theorem totient_eq (w : SafePrimeRSAWitness parties threshold desc) :
    desc.totient = 4 * (w.p' * w.q') := by
  simp only [RSADesc.totient, w.hp_eq, w.hq_eq, Nat.add_sub_cancel]
  ring

private theorem ed_modEq_m (w : SafePrimeRSAWitness parties threshold desc) :
    desc.e * desc.d ≡ 1 [MOD w.p' * w.q'] := by
  have hed : desc.e * desc.d ≡ 1 [MOD desc.totient] := desc.hed
  rw [w.totient_eq] at hed
  exact hed.of_dvd (dvd_mul_left _ 4)

private theorem coprime_p'_q' (w : SafePrimeRSAWitness parties threshold desc) :
    Nat.Coprime w.p' w.q' :=
  (Nat.coprime_primes w.hp' w.hq').mpr fun h =>
    desc.hpq (by rw [w.hp_eq, w.hq_eq, h])

private theorem zmod_pow_eq_one_mod_prime {N p r E : ℕ} [NeZero N] (hp : Nat.Prime p)
    (hpN : p ∣ N) (hp_eq : p = 2 * r + 1) (hE : 2 * r ∣ E) (x : (ZMod N)ˣ) :
    ((x ^ E : (ZMod N)ˣ) : ZMod N).val ≡ 1 [MOD p] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let xp : (ZMod p)ˣ := Units.map (ZMod.castHom hpN (ZMod p) : ZMod N →* ZMod p) x
  have hflt : (xp : ZMod p) ^ (2 * r) = 1 := by
    rw [show 2 * r = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one xp.ne_zero
  rcases hE with ⟨k, rfl⟩
  have hpow : (xp : ZMod p) ^ (2 * r * k) = 1 := by rw [pow_mul, hflt, one_pow]
  have hv : ZMod.castHom hpN (ZMod p) ((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N) =
      (((((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N).val : ℕ) : ZMod p)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val ((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N), map_natCast]
  have hcast : (((((x ^ (2 * r * k) : (ZMod N)ˣ) : ZMod N).val : ℕ) : ZMod p)) = (1 : ZMod p) := by
    rw [← hv, Units.val_pow_eq_pow_val, map_pow]
    exact hpow
  rw [← Nat.cast_one (R := ZMod p)] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

private theorem units_pow_two_mul_eq_one (w : SafePrimeRSAWitness parties threshold desc)
    (x : (ZMod desc.modulus)ˣ) : x ^ (2 * (w.p' * w.q')) = 1 := by
  have hp := zmod_pow_eq_one_mod_prime desc.hp (dvd_mul_right _ _) w.hp_eq
    (⟨w.q', by ring⟩ : 2 * w.p' ∣ 2 * (w.p' * w.q')) x
  have hq := zmod_pow_eq_one_mod_prime desc.hq (dvd_mul_left _ _) w.hq_eq
    (⟨w.p', by ring⟩ : 2 * w.q' ∣ 2 * (w.p' * w.q')) x
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul
    ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq)).mp ⟨hp, hq⟩
  apply Units.ext
  rw [Units.val_one, ← ZMod.natCast_zmod_val ((x ^ (2 * (w.p' * w.q')) : (ZMod desc.modulus)ˣ) :
      ZMod desc.modulus), ← Nat.cast_one (R := ZMod desc.modulus)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

end SafePrimeRSAWitness

/-! ### 2. Private Shoup Lagrange simulator and exact integer interpolation -/

private def simLagrangeDenom0 (C : List ℕ) : ℤ :=
  (C.map fun c : ℕ => (c : ℤ) + 1).prod

private def simLagrangeNum0 (C : List ℕ) (i : ℕ) : ℤ :=
  (C.map fun c : ℕ => ((c : ℤ) + 1) - ((i : ℤ) + 1)).prod

private def simLagrangeDenomAt (C : List ℕ) (c : ℕ) : ℤ :=
  -((c : ℤ) + 1) *
    ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod

private def simLagrangeNumAt (C : List ℕ) (i c : ℕ) : ℤ :=
  -(((i : ℤ) + 1)) *
    ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (i : ℤ)).prod

private def simLagrangeInt0 (parties : ℕ) (C : List ℕ) (i : ℕ) : ℤ :=
  ((Nat.factorial parties : ℤ) / simLagrangeDenom0 C) * simLagrangeNum0 C i

private def simLagrangeIntAt (parties : ℕ) (C : List ℕ) (i c : ℕ) : ℤ :=
  ((Nat.factorial parties : ℤ) / simLagrangeDenomAt C c) * simLagrangeNumAt C i c

private theorem simLagrangeDenom0_ne_zero (C : List ℕ) : simLagrangeDenom0 C ≠ 0 := by
  unfold simLagrangeDenom0
  apply List.prod_ne_zero
  intro hx
  rcases List.mem_map.mp hx with ⟨c, _, hc⟩
  omega

private theorem simLagrangeDenom0_dvd_factorial {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) :
    simLagrangeDenom0 C ∣ (Nat.factorial parties : ℤ) := by
  unfold simLagrangeDenom0
  have hnat : (∏ c ∈ C.toFinset, (c + 1)) ∣ Nat.factorial parties :=
    prod_dvd_factorial_of_injOn (· + 1) (fun a _ b _ h => by dsimp only at h; omega)
      fun a ha => Finset.mem_Icc.mpr ⟨by omega, hbound a (List.mem_toFinset.mp ha)⟩
  have heq : (C.map fun c : ℕ => (c : ℤ) + 1).prod =
      ((∏ c ∈ C.toFinset, (c + 1) : ℕ) : ℤ) := by
    rw [← List.prod_toFinset (fun c : ℕ => (c : ℤ) + 1) hnodup, Nat.cast_prod]
    rfl
  rw [heq]
  exact Int.natCast_dvd_natCast.mpr hnat

private theorem simLagrangeDenomAt_ne_zero {C : List ℕ} {c : ℕ} :
    simLagrangeDenomAt C c ≠ 0 := by
  unfold simLagrangeDenomAt
  refine mul_ne_zero (by omega) (List.prod_ne_zero fun hx => ?_)
  rcases List.mem_map.mp hx with ⟨c', hc', h0⟩
  have hne := (List.mem_filter.mp hc').2
  simp only [bne_iff_ne, ne_eq] at hne
  omega

private theorem filter_ne_toFinset_eq_erase (C : List ℕ) (c : ℕ) :
    (C.filter fun c' => c' != c).toFinset = C.toFinset.erase c := by
  ext x
  simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, Finset.mem_erase]
  tauto

private theorem simLagrangeDenomAt_dvd_factorial {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ x ∈ C, x < parties) {c : ℕ} (hc : c ∈ C) :
    simLagrangeDenomAt C c ∣ (Nat.factorial parties : ℤ) := by
  set S := C.toFinset.erase c
  have hsplit : S.filter (· < c) ∪ S.filter (c < ·) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, S, Finset.mem_erase]
    exact ⟨by rintro (h | h) <;> exact h.1, fun hx =>
      (lt_trichotomy x c).elim (fun h => .inl ⟨hx, h⟩) fun h =>
        h.elim (absurd · hx.1) fun h => .inr ⟨hx, h⟩⟩
  have hdisj : Disjoint (S.filter (· < c)) (S.filter (c < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hdvd1 : (∏ x ∈ S.filter (· < c), (c - x)) ∣ Nat.factorial c :=
    prod_dvd_factorial_of_injOn (fun x => c - x)
      (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at h; omega)
      fun a ha => Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (Finset.mem_filter.mp ha).2,
        Nat.sub_le c a⟩
  have hc_lt : c < parties := hbound c hc
  have hdvd2 : (∏ x ∈ S.filter (c < ·), (x - c)) ∣ Nat.factorial (parties - (c + 1)) :=
    prod_dvd_factorial_of_injOn (fun x => x - c)
      (fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at h; omega)
      fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haS, ha'⟩
        have ham : a < parties := hbound a (List.mem_toFinset.mp (Finset.erase_subset _ _ haS))
        exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt ha', by omega⟩
  have hprod : ((C.filter fun c' => c' != c).map fun c' : ℕ => (c' : ℤ) - (c : ℤ)).prod =
      ∏ x ∈ S, ((x : ℤ) - (c : ℤ)) := by
    rw [show S = (C.filter fun c' => c' != c).toFinset from
      (filter_ne_toFinset_eq_erase C c).symm, List.prod_toFinset _ (hnodup.filter _)]
  have hnatAbs : (simLagrangeDenomAt C c).natAbs =
      (c + 1) * (∏ x ∈ S.filter (· < c), (c - x)) * (∏ x ∈ S.filter (c < ·), (x - c)) := by
    have hnat : (∏ x ∈ S, ((x : ℤ) - (c : ℤ))).natAbs =
        (∏ x ∈ S.filter (· < c), (c - x)) * (∏ x ∈ S.filter (c < ·), (x - c)) := by
      conv_lhs => rw [← hsplit, Finset.prod_union hdisj, Int.natAbs_mul]
      congr 1 <;> rw [Int.natAbs_prod] <;> refine Finset.prod_congr rfl fun x hx => ?_ <;>
        [have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hx).2] <;> omega
    rw [simLagrangeDenomAt, Int.natAbs_mul, show (-((c : ℤ) + 1)).natAbs = c + 1 by omega,
      hprod, hnat, mul_assoc]
  have hfac : (c + 1) * Nat.factorial c * Nat.factorial (parties - (c + 1)) ∣
      Nat.factorial parties := by
    rw [← Nat.factorial_succ c]
    exact ⟨Nat.choose parties (c + 1), by
      linarith [Nat.choose_mul_factorial_mul_factorial (by omega : c + 1 ≤ parties)]⟩
  rw [← Int.natAbs_dvd]
  exact Int.natCast_dvd_natCast.mpr
    (hnatAbs ▸ (mul_dvd_mul (mul_dvd_mul_left (c + 1) hdvd1) hdvd2).trans hfac)

private theorem ratCast_simLagrangeInt0_eq {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (i : ℕ) :
    ((simLagrangeInt0 parties C i : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) *
        (Lagrange.basis (insert 0 (C.toFinset.image (· + 1))) (fun k : ℕ => (k : ℚ)) 0).eval
          ((i : ℚ) + 1) := by
  have hdiv := simLagrangeDenom0_dvd_factorial hnodup hbound
  have hden0 : ((simLagrangeDenom0 C : ℤ) : ℚ) ≠ 0 := by exact_mod_cast simLagrangeDenom0_ne_zero C
  have hquo : (((Nat.factorial parties : ℤ) / simLagrangeDenom0 C : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) / (simLagrangeDenom0 C : ℚ) := by
    rw [eq_div_iff hden0, ← Int.cast_mul, Int.ediv_mul_cancel hdiv]
  have hnot0 : 0 ∉ C.toFinset.image (· + 1) := by simp
  have hbasis :
      (Lagrange.basis (insert 0 (C.toFinset.image (· + 1))) (fun k : ℕ => (k : ℚ)) 0).eval
        ((i : ℚ) + 1) = (simLagrangeNum0 C i : ℚ) / (simLagrangeDenom0 C : ℚ) := by
    rw [Lagrange.eval_basis, Finset.erase_insert hnot0,
      Finset.prod_image (fun _ _ _ _ h => by omega), simLagrangeNum0, simLagrangeDenom0,
      ← List.prod_toFinset _ hnodup, ← List.prod_toFinset _ hnodup,
      Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Int.cast_sub, Int.cast_add,
      Int.cast_natCast, Int.cast_one, zero_sub]
    rw [show ((i : ℚ) + 1) - ((c : ℚ) + 1) = -(((c : ℚ) + 1) - ((i : ℚ) + 1)) by ring,
      neg_div_neg_eq]
  rw [simLagrangeInt0, Int.cast_mul, hquo, hbasis]
  ring

private theorem ratCast_simLagrangeIntAt_eq {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (i : ℕ) {c : ℕ} (hc : c ∈ C) :
    ((simLagrangeIntAt parties C i c : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) *
        (Lagrange.basis (insert 0 (C.toFinset.image (· + 1))) (fun k : ℕ => (k : ℚ)) (c + 1)).eval
          ((i : ℚ) + 1) := by
  have hdiv := simLagrangeDenomAt_dvd_factorial hnodup hbound hc
  have hden0 : ((simLagrangeDenomAt C c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast simLagrangeDenomAt_ne_zero (C := C) (c := c)
  have hquo : (((Nat.factorial parties : ℤ) / simLagrangeDenomAt C c : ℤ) : ℚ) =
      ((Nat.factorial parties : ℤ) : ℚ) / (simLagrangeDenomAt C c : ℚ) := by
    rw [eq_div_iff hden0, ← Int.cast_mul, Int.ediv_mul_cancel hdiv]
  have herase : (insert 0 (C.toFinset.image (· + 1))).erase (c + 1) =
      insert 0 ((C.toFinset.erase c).image (· + 1)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hxne, rfl | ⟨a, ha, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ⟨fun h => hxne (by omega), ha⟩, rfl⟩
    · rintro (rfl | ⟨a, ⟨hane, ha⟩, rfl⟩)
      · exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr ⟨a, ha, rfl⟩⟩
  have hbasis :
      (Lagrange.basis (insert 0 (C.toFinset.image (· + 1))) (fun k : ℕ => (k : ℚ)) (c + 1)).eval
        ((i : ℚ) + 1) = (simLagrangeNumAt C i c : ℚ) / (simLagrangeDenomAt C c : ℚ) := by
    rw [Lagrange.eval_basis, herase, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h => by omega), simLagrangeNumAt, simLagrangeDenomAt,
      ← List.prod_toFinset _ (hnodup.filter _), ← List.prod_toFinset _ (hnodup.filter _),
      filter_ne_toFinset_eq_erase, Int.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_neg,
      Int.cast_prod, Int.cast_prod, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    · simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, Int.cast_add,
        Int.cast_natCast, Int.cast_one, neg_div_neg_eq]
    · refine Finset.prod_congr rfl fun c' _ => ?_
      simp only [Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
      rw [show ((i : ℚ) + 1) - ((c' : ℚ) + 1) = -((c' : ℚ) - (i : ℚ)) by ring,
        show ((c : ℚ) + 1) - ((c' : ℚ) + 1) = -((c' : ℚ) - (c : ℚ)) by ring, neg_div_neg_eq]
  rw [simLagrangeIntAt, Int.cast_mul, hquo, hbasis]
  ring

/-- Exact unconditional integer Lagrange evaluation identity over `ℤ` (proved directly over `ℚ`
without safe-prime hypotheses). -/
private theorem simLagrange_eval_eq {parties : ℕ} {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (f : Polynomial ℤ) (hf : f.degree < (C.length + 1 : ℕ))
    (i : ℕ) :
    (Nat.factorial parties : ℤ) * f.eval ((i : ℤ) + 1) =
      simLagrangeInt0 parties C i * f.eval 0 +
        (C.map fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1)).sum := by
  refine Int.cast_injective (α := ℚ) ?_
  let S : Finset ℕ := insert 0 (C.toFinset.image (· + 1))
  let v : ℕ → ℚ := fun k => (k : ℚ)
  have hv : Set.InjOn v S := fun _ _ _ _ h => Nat.cast_injective h
  have hnot0 : 0 ∉ C.toFinset.image (· + 1) := by simp
  have hScard : S.card = C.length + 1 := by
    rw [Finset.card_insert_of_notMem hnot0,
      Finset.card_image_of_injective _ (fun _ _ h => by omega),
      List.toFinset_card_of_nodup hnodup]
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hdeg : fq.degree < S.card := by
    rw [hScard]
    exact Polynomial.degree_map_le.trans_lt hf
  have heval := Lagrange.eval_eq_sum_eval_basis_mul_eval hv hdeg ((i : ℚ) + 1)
  have heval_int : ∀ z : ℤ, fq.eval (z : ℚ) = ((f.eval z : ℤ) : ℚ) := fun z => by
    change (f.map (Int.castRingHom ℚ)).eval (Int.castRingHom ℚ z) = Int.castRingHom ℚ (f.eval z)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [← List.sum_toFinset _ hnodup]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, ratCast_simLagrangeInt0_eq hnodup hbound i]
  have hsumc :
      ∑ c ∈ C.toFinset, ((simLagrangeIntAt parties C i c : ℤ) : ℚ) *
          ((f.eval ((c : ℤ) + 1) : ℤ) : ℚ) =
        ((Nat.factorial parties : ℤ) : ℚ) *
          ∑ c ∈ C.toFinset, (Lagrange.basis S v (c + 1)).eval ((i : ℚ) + 1) *
            fq.eval (v (c + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [ratCast_simLagrangeIntAt_eq hnodup hbound i (List.mem_toFinset.mp hc), mul_assoc]
    congr 2
    simpa [v] using (heval_int ((c : ℤ) + 1)).symm
  have heval0 : fq.eval 0 = ((f.eval 0 : ℤ) : ℚ) := by simpa using heval_int 0
  rw [hsumc, mul_assoc, ← mul_add, ← heval_int ((i : ℤ) + 1)]
  congr 1
  simpa [S, v, Finset.sum_insert hnot0, Finset.sum_image (fun _ _ _ _ h => by omega),
    heval0] using heval

private def thresholdSimPartialStep (pk : ThresholdRSAPublicKey) (C : List ℕ)
    (digest i acc : ℕ) (share : ThresholdKeyShare) : ℕ :=
  if pk.rsa.N = 0 then 0
  else acc * zpowMod pk.rsa.N digest
    (2 * share.share * simLagrangeIntAt pk.parties C i share.index) % pk.rsa.N

private def thresholdSimPartialWord (pk : ThresholdRSAPublicKey) (shares : List ThresholdKeyShare)
    (digest u i : ℕ) : ThresholdPartialSig :=
  let C := shares.map ThresholdKeyShare.index
  let base := zpowMod pk.rsa.N u (2 * simLagrangeInt0 pk.parties C i)
  ⟨i, shares.foldl (thresholdSimPartialStep pk C digest i)
    (if pk.rsa.N = 0 then 0 else base % pk.rsa.N)⟩

private theorem foldl_thresholdSimPartialStep_eq {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    (C : List ℕ) (x : (ZMod pk.rsa.N)ˣ) (i : ℕ) (l : List ThresholdKeyShare)
    (acc : (ZMod pk.rsa.N)ˣ) :
    l.foldl (thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i) (acc : ZMod pk.rsa.N).val =
      ((acc * (l.map fun s =>
        x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index)).prod :
        (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
  have hN0 : pk.rsa.N ≠ 0 := NeZero.ne pk.rsa.N
  induction l generalizing acc with
  | nil => simp
  | cons s tl ih =>
    have hstep : thresholdSimPartialStep pk C (x : ZMod pk.rsa.N).val i
          (acc : ZMod pk.rsa.N).val s =
        ((acc * x ^ (2 * s.share * simLagrangeIntAt pk.parties C i s.index) :
          (ZMod pk.rsa.N)ˣ) : ZMod pk.rsa.N).val := by
      unfold thresholdSimPartialStep
      rw [ite_eq_right hN0, zpowMod_unit, Units.val_mul, ← ZMod.val_natCast,
        Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp only [List.foldl_cons, hstep, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _

private theorem shares_zpow_prod_eq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (x : (ZMod desc.modulus)ˣ)
    {f : Polynomial ℤ} (shares : List ThresholdKeyShare)
    (hshares : ∀ s ∈ shares, s.share ≡ f.eval ((s.index : ℤ) + 1) [ZMOD (w.p' * w.q')])
    (i : ℕ) :
    let C := shares.map ThresholdKeyShare.index
    (shares.map fun s => x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod =
      (C.map fun c => x ^ (2 * simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))).prod := by
  intro C
  have hx2m : x ^ (2 * (w.p' * w.q')) = 1 := w.units_pow_two_mul_eq_one x
  dsimp only [C]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  apply zpow_eq_zpow_iff_modEq.mpr
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx2m))
  have hsh := hshares s hs
  rw [Int.modEq_iff_dvd] at hsh ⊢
  rcases hsh with ⟨k, hk⟩
  refine ⟨simLagrangeIntAt parties (shares.map ThresholdKeyShare.index) i s.index * k, ?_⟩
  push_cast
  linear_combination
    (2 * simLagrangeIntAt parties (shares.map ThresholdKeyShare.index) i s.index) * hk

private theorem thresholdSimPartialWord_eq_partialSigShoup {parties threshold eN thrN : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (u x : (ZMod desc.modulus)ˣ) (hu : u ^ desc.e = x) {f : Polynomial ℤ}
    (shares : List ThresholdKeyShare) (hnodup : (shares.map ThresholdKeyShare.index).Nodup)
    (hbound : ∀ c ∈ shares.map ThresholdKeyShare.index, c < parties)
    (hf : f.degree < ((shares.map ThresholdKeyShare.index).length + 1 : ℕ))
    (hsec : f.eval 0 ≡ (desc.d : ℤ) [ZMOD (w.p' * w.q')])
    (hshares : ∀ s ∈ shares, s.share ≡ f.eval ((s.index : ℤ) + 1) [ZMOD (w.p' * w.q')])
    (i : ℕ) :
    let pk : ThresholdRSAPublicKey := ⟨⟨desc.modulus, eN⟩, parties, thrN⟩
    (thresholdSimPartialWord pk shares (x : ZMod desc.modulus).val
        (u : ZMod desc.modulus).val i).value =
      ((partialSigShoup parties x (f.eval ((i : ℤ) + 1)) :
        (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
  dsimp only
  have hN0 : desc.modulus ≠ 0 := NeZero.ne desc.modulus
  let pk : ThresholdRSAPublicKey := ⟨⟨desc.modulus, eN⟩, parties, thrN⟩
  set C := shares.map ThresholdKeyShare.index
  have hbase : (if desc.modulus = 0 then 0 else zpowMod desc.modulus (u : ZMod desc.modulus).val
      (2 * simLagrangeInt0 parties C i) % desc.modulus) =
      ((u ^ (2 * simLagrangeInt0 parties C i) : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus).val := by
    rw [ite_eq_right hN0, zpowMod_unit, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hfold : (thresholdSimPartialWord pk shares (x : ZMod desc.modulus).val
        (u : ZMod desc.modulus).val i).value =
      ((u ^ (2 * simLagrangeInt0 parties C i) *
        (shares.map fun s =>
          x ^ (2 * s.share * simLagrangeIntAt parties C i s.index)).prod :
          (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
    unfold thresholdSimPartialWord
    dsimp only
    rw [hbase, foldl_thresholdSimPartialStep_eq]
  rw [hfold]
  congr 1
  congr 1
  have hu2 : u ^ (2 : ℤ) = x ^ (2 * f.eval 0) := by
    have hed2 : 2 * (desc.e : ℤ) * f.eval 0 ≡ 2 [ZMOD ((2 * (w.p' * w.q') : ℕ) : ℤ)] := by
      have h2 : (desc.e : ℤ) * f.eval 0 ≡ 1 [ZMOD (w.p' * w.q' : ℤ)] :=
        (hsec.mul_left (desc.e : ℤ)).trans (Int.natCast_modEq_iff.mpr w.ed_modEq_m)
      rw [Int.modEq_iff_dvd] at h2 ⊢
      rcases h2 with ⟨k, hk⟩
      exact ⟨k, by push_cast; linarith⟩
    have hu_eq : u ^ (2 * (desc.e : ℤ) * f.eval 0) = x ^ (2 * f.eval 0) := by
      rw [mul_comm (2 : ℤ) (desc.e : ℤ), mul_assoc, zpow_mul,
        show u ^ (desc.e : ℤ) = x by exact_mod_cast hu]
    rw [← hu_eq]
    exact (zpow_eq_zpow_iff_modEq.mpr
      (hed2.of_dvd (Int.natCast_dvd_natCast.mpr
        (orderOf_dvd_of_pow_eq_one (w.units_pow_two_mul_eq_one u))))).symm
  have hexp_sum : ∀ (l : List ℤ), (l.map fun e => x ^ e).prod = x ^ l.sum := fun l => by
    induction l with | nil => simp | cons e tl ih => simp [ih, zpow_add]
  have hmul2 : ∀ (l : List ℕ) (g : ℕ → ℤ), (l.map fun c => 2 * g c).sum = 2 * (l.map g).sum :=
    fun l g => by induction l with | nil => simp | cons a tl ih => simp [ih, mul_add]
  rw [zpow_mul, hu2, ← zpow_mul, shares_zpow_prod_eq w x shares hshares i]
  have hcomb_pow := hexp_sum (C.map fun c => 2 * simLagrangeIntAt parties C i c *
    f.eval ((c : ℤ) + 1))
  simp only [List.map_map, Function.comp_def] at hcomb_pow
  rw [hcomb_pow, ← zpow_add]
  unfold partialSigShoup
  congr 1
  have hs := hmul2 C (fun c => simLagrangeIntAt parties C i c * f.eval ((c : ℤ) + 1))
  simp only [mul_assoc] at hs ⊢
  rw [hs, mul_comm (f.eval 0), ← mul_add, ← simLagrange_eval_eq hnodup hbound f hf i]

attribute [local fun_prop] computableInPolyTime_powMod ComputableInPolyTime.binary_modInv'

@[local fun_prop]
private theorem computableInPolyTime_simLagrangeInt0 {α : Type} {enc : α ↪ List Bool}
    {parties i : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeInt0 (parties a) (C a) (i a)) enc encIntBin := by
  realize_ppt [simLagrangeInt0, simLagrangeDenom0, simLagrangeNum0]

@[local fun_prop]
private theorem computableInPolyTime_simLagrangeIntAt {α : Type} {enc : α ↪ List Bool}
    {parties i c : α → ℕ} {C : α → List ℕ}
    (hpar : ComputableInPolyTime parties enc encUnary)
    (hC : ComputableInPolyTime C enc (encList encUnary))
    (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun a => simLagrangeIntAt (parties a) (C a) (i a) (c a))
      enc encIntBin := by
  realize_ppt [simLagrangeIntAt, simLagrangeDenomAt, simLagrangeNumAt]

@[local fun_prop]
private theorem computableInPolyTime_thresholdSimPartialWord :
    ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ =>
        thresholdSimPartialWord p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encThresholdRSAPublicKey
        (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary))))
      encThresholdPartialSig := by
  let E := encProd encThresholdRSAPublicKey
    (encProd (encList encThresholdKeyShare) (encProd encNat (encProd encNat encUnary)))
  have hfold : ComputableInPolyTime
      (fun p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ =>
        p.2.1.foldl (thresholdSimPartialStep p.1 (p.2.1.map ThresholdKeyShare.index)
          p.2.2.1 p.2.2.2.2)
          (if p.1.rsa.N = 0 then 0
            else zpowMod p.1.rsa.N p.2.2.2.1
              (2 * simLagrangeInt0 p.1.parties (p.2.1.map ThresholdKeyShare.index) p.2.2.2.2) %
              p.1.rsa.N)) E encNat := by
    refine ComputableInPolyTime.foldlWith_nat_le (encP := E) (encA := encThresholdKeyShare)
      (par := id)
      (step := fun (p : ThresholdRSAPublicKey × List ThresholdKeyShare × ℕ × ℕ × ℕ) acc s =>
        thresholdSimPartialStep p.1 (p.2.1.map ThresholdKeyShare.index) p.2.2.1 p.2.2.2.2 acc s)
      (list := fun p => p.2.1)
      (init := fun p => if p.1.rsa.N = 0 then 0
        else zpowMod p.1.rsa.N p.2.2.2.1
          (2 * simLagrangeInt0 p.1.parties (p.2.1.map ThresholdKeyShare.index) p.2.2.2.2) %
          p.1.rsa.N)
      (bound := fun p => p.1.rsa.N)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt [thresholdSimPartialStep]) ?_ ?_
    · intro p
      split_ifs with h0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
    · intro p acc s _ _
      unfold thresholdSimPartialStep
      split_ifs with h0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
  exact (encThresholdPartialSig_mk_polyTime (by realize_ppt) hfold).of_enc_eq fun _ => rfl

/-! ### 3. Shamir bijection and statistical share/unit sampling bounds -/

/-- Integer Shamir polynomial `d + ∑ j, coeffs_j * X^(j + 1)` over `ZMod m`. -/
@[expose] noncomputable def shamirPoly {k : ℕ} (d : ℕ) {m : ℕ}
    (coeffs : Fin k → ZMod m) : Polynomial ℤ :=
  Polynomial.C (d : ℤ) +
    ∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) * Polynomial.X ^ (j.val + 1)

private theorem shamirPoly_degree_lt {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).degree < (k + 1 : ℕ) := by
  unfold shamirPoly
  have hsum : (∑ j : Fin k, Polynomial.C ((coeffs j).val : ℤ) *
        Polynomial.X ^ (j.val + 1)).degree ≤ (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
  have hC : (Polynomial.C (d : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
  exact (Polynomial.degree_add_le _ _).trans_lt
    (max_lt (hC.trans_lt (by norm_cast; omega))
      (lt_of_le_of_lt hsum (by exact_mod_cast Nat.lt_succ_self k)))

private theorem shamirPoly_eval_zero {k m : ℕ} (d : ℕ) (coeffs : Fin k → ZMod m) :
    (shamirPoly d coeffs).eval 0 ≡ (d : ℤ) [ZMOD m] := by
  have hev : (shamirPoly d coeffs).eval 0 = (d : ℤ) := by
    simp [shamirPoly, Polynomial.eval_finsetSum]
  rw [hev]

private noncomputable def shamirEvalMap {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C : List ℕ)
    (hlen : C.length = threshold - 1)
    (coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q')) :
    Fin (threshold - 1) → ZMod (w.p' * w.q') :=
  fun idx => (((shamirPoly desc.d coeffs).eval ((C[idx.val]'(by omega) : ℤ) + 1) : ℤ) :
    ZMod (w.p' * w.q'))

private theorem shamirEvalMap_vanish_prime {parties threshold P : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1)
    {c₁ c₂ : Fin (threshold - 1) → ZMod (w.p' * w.q')}
    (heq : shamirEvalMap w C hlen c₁ = shamirEvalMap w C hlen c₂)
    (hP : Nat.Prime P) (hnP : parties < P) (hPm : P ∣ w.p' * w.q') :
    ∀ j : Fin (threshold - 1), ((c₁ j).val : ZMod P) = ((c₂ j).val : ZMod P) := by
  have : Fact (Nat.Prime P) := ⟨hP⟩
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  have hpinj : Set.InjOn (fun c : ℕ => ((c + 1 : ℕ) : ZMod P)) C.toFinset := by
    intro a ha b hb hab
    have ha' := hbound a (List.mem_toFinset.mp ha)
    have hb' := hbound b (List.mem_toFinset.mp hb)
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  let pts : Finset (ZMod P) := insert 0 (C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P))
  have hpts_card : pts.card = threshold := by
    have hnot0 : (0 : ZMod P) ∉ C.toFinset.image fun c : ℕ => ((c + 1 : ℕ) : ZMod P) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro c hc h0
      have hc' := hbound c (List.mem_toFinset.mp hc)
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (c + 1) P).mp h0)
      omega
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn hpinj,
      List.toFinset_card_of_nodup hnodup, hlen]
    have := w.hthreshold_pos
    omega
  set g : Polynomial (ZMod P) :=
    (shamirPoly desc.d c₁ - shamirPoly desc.d c₂).map (Int.castRingHom (ZMod P))
  have hg0 : g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
      (@Subtype.val_injective (ZMod P) (· ∈ pts)) (fun z => ?_) ?_
    · rcases Finset.mem_insert.mp z.property with h0 | hz
      · simp [g, h0, shamirPoly, Polynomial.eval_finsetSum]
      · rcases Finset.mem_image.mp hz with ⟨c, hc, hcz⟩
        obtain ⟨idx, hidx, hci⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
        have hcong := congrArg (fun f => f ⟨idx, by omega⟩) heq
        simp only [shamirEvalMap, hci] at hcong
        have hmodP := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ P).mpr
          ((Int.natCast_dvd_natCast.mpr hPm).trans
            ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcong))
        dsimp only [g]
        rw [← hcz, show ((c + 1 : ℕ) : ZMod P) = Int.castRingHom (ZMod P) ((c : ℤ) + 1) by simp,
          Polynomial.eval_map_apply]
        simpa [Polynomial.eval_sub, Int.cast_sub, sub_eq_zero] using hmodP
    · rw [Fintype.card_coe, hpts_card]
      have hd1 := shamirPoly_degree_lt desc.d c₁
      have hd2 := shamirPoly_degree_lt desc.d c₂
      refine Polynomial.natDegree_map_le.trans_lt ?_
      by_cases h0 : shamirPoly desc.d c₁ - shamirPoly desc.d c₂ = 0
      · simp [h0, w.hthreshold_pos]
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          ((Polynomial.degree_sub_le _ _).trans_lt (max_lt
            (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using hd1)
            (by simpa [Nat.sub_add_cancel w.hthreshold_pos] using hd2)))
  intro j
  have hcoeff := congrArg (fun p : Polynomial (ZMod P) => p.coeff (j.val + 1)) hg0
  simp only [g, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_zero, shamirPoly,
    add_sub_add_left_eq_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Nat.add_right_cancel_iff, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Int.coe_castRingHom, Int.cast_sub, sub_eq_zero] at hcoeff
  exact_mod_cast hcoeff

private theorem shamirEvalMap_bijective {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) {C : List ℕ} (hnodup : C.Nodup)
    (hbound : ∀ c ∈ C, c < parties) (hlen : C.length = threshold - 1) :
    Function.Bijective (shamirEvalMap w C hlen) := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  refine Finite.injective_iff_bijective.mp fun c₁ c₂ heq => ?_
  have hp' := shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hp' w.hparties_lt_p'
    (dvd_mul_right _ _)
  have hq' := shamirEvalMap_vanish_prime w hnodup hbound hlen heq w.hq' w.hparties_lt_q'
    (dvd_mul_left _ _)
  funext j
  have hpmod : (c₁ j).val ≡ (c₂ j).val [MOD w.p'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hp' j)
  have hqmod : (c₁ j).val ≡ (c₂ j).val [MOD w.q'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hq' j)
  have hmmod : (c₁ j).val ≡ (c₂ j).val [MOD w.p' * w.q'] :=
    (Nat.modEq_and_modEq_iff_modEq_mul w.coprime_p'_q').mp ⟨hpmod, hqmod⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmmod
  simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod (w.p' * w.q'))) hmmod

private theorem closeTo_uniformZMod_m_div_four {parties threshold n : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    [NeZero (w.p' * w.q')] [NeZero (desc.modulus / 4)] :
    CloseTo ((PMF.uniformOfFintype (ZMod (w.p' * w.q'))).map ZMod.val)
      ((PMF.uniformOfFintype (ZMod (desc.modulus / 4))).map ZMod.val)
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  set m := w.p' * w.q'
  set M := desc.modulus / 4
  have hN_eq : desc.modulus = 4 * m + (2 * w.p' + 2 * w.q' + 1) := by
    rw [RSADesc.modulus, w.hp_eq, w.hq_eq]; ring
  have hm_le_M : m ≤ M := by simp only [M, hN_eq]; omega
  refine (Probability.PMF.closeTo_uniformOfFintype_zmod_map_val_le hm_le_M).mono ?_
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [ENNReal.div_le_iff hM0 (ENNReal.natCast_ne_top _), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))]
  have hbound_nat : (M - m) * 2 ^ n ≤ 2 * M := by
    have hsub : M - m ≤ w.p' + w.q' := by simp only [M, hN_eq]; omega
    calc (M - m) * 2 ^ n ≤ (w.p' + w.q') * 2 ^ n := Nat.mul_le_mul_right _ hsub
      _ = w.p' * 2 ^ n + w.q' * 2 ^ n := by ring
      _ ≤ w.p' * w.q' + w.q' * w.p' := by gcongr
      _ = 2 * m := by simp [m]; ring
      _ ≤ 2 * M := by gcongr
  exact_mod_cast hbound_nat

private theorem closeTo_uniform_replicate_sampleModNat {parties threshold n : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc)
    (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q') (k : ℕ) [NeZero (w.p' * w.q')] :
    CloseTo
      ((PMF.uniformOfFintype (Fin k → ZMod (w.p' * w.q'))).map
        fun g => List.ofFn fun j => (g j).val)
      (ProbComp.eval (OracleComp.replicate k
        (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length) (desc.modulus / 4))))
      ((k : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) := by
  have hM_pos : 0 < desc.modulus / 4 := by
    have hN : 4 * (w.p' * w.q') ≤ desc.modulus := by
      rw [RSADesc.modulus, w.hp_eq, w.hq_eq]
      nlinarith
    exact lt_of_lt_of_le w.m_pos (by omega)
  have : NeZero (desc.modulus / 4) := ⟨hM_pos.ne'⟩
  have hwidth : n + (encNat (desc.modulus / 4)).length = (desc.modulus / 4).size + n := by
    rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len, add_comm]
  have hstep2 : CloseTo ((PMF.uniformOfFintype (ZMod (desc.modulus / 4))).map ZMod.val)
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
        (desc.modulus / 4))) ((1 : ℝ≥0∞) / 2 ^ n) := by
    rw [hwidth, ProbComp.eval_sampleModNat_eq_map_val, ProbComp.eval_map]
    exact (closeTo_uniform_sampleModNat_residue (desc.modulus / 4) n).map ZMod.val
  have hstep : CloseTo ((PMF.uniformOfFintype (ZMod (w.p' * w.q'))).map ZMod.val)
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
        (desc.modulus / 4))) ((3 : ℝ≥0∞) / 2 ^ n) := by
    refine ((closeTo_uniformZMod_m_div_four w hp' hq').trans hstep2).mono ?_
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  have hiid := (hstep.iid k).map List.ofFn
  rw [Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp,
    ← ProbComp.eval_replicate_iid] at hiid
  exact hiid

/-! ### 4. Static-corruption ROM threshold EUF-CMA game -/

/-- Two-stage adversary against static-corruption threshold RSA in the random-oracle model:
stage 1 selects a corrupted subset `corrupt n pk` of `< threshold` parties, and stage 2 runs
against channel `true` (random oracle) and channel `false` (partial signing oracle) to output a
forged `(message, signature)` pair. -/
structure ThresholdForger where
  /-- Stage 1: statically choose corrupted party indices given `(n, pk)`. -/
  corrupt : ℕ → ThresholdRSAPublicKey → ProbComp ThresholdCoalition
  /-- Stage 2: adaptive signing (`false`) and hashing (`true`) oracle-machine forger. -/
  forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)

/-- Uniform PPT / oracle-PPT efficiency requirement on `ThresholdForger`. -/
@[expose] def ThresholdForger.IsPPT (A : ThresholdForger) : Prop :=
  IsPPTOn (encProd encUnary encThresholdRSAPublicKey) encThresholdCoalition
    (fun p => A.corrupt p.1 p.2) ∧
  IsOraclePPT (encProd encBits encThresholdRSASig) A.forge

private def signReqDecoder : Decoder (encProd encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

/-- Lazy random-oracle lookup on `(ZMod N)ˣ` cached in `cache`. -/
@[expose] noncomputable def realHashLookup {N : ℕ} [NeZero N] (msg : List Bool)
    (cache : List (List Bool × (ZMod N)ˣ)) :
    PMF ((ZMod N)ˣ × List (List Bool × (ZMod N)ˣ)) :=
  match cache.find? fun e => e.1 == msg with
  | some e => PMF.pure (e.2, cache)
  | none => do
    let d ← PMF.uniformOfFintype (ZMod N)ˣ
    return (d, (msg, d) :: cache)

/-- Real static-corruption ROM (`true`) and partial-signing (`false`) oracle handler for
`staticUnverifiedThreshRSAEufCmaGame`. -/
@[expose] noncomputable def realThresholdOracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × (ZMod pk.rsa.N)ˣ) × List (List Bool))) :=
  match req.1 with
  | true => do
    let (d, cache') ← realHashLookup req.2 st.1
    return (encNat (d : ZMod pk.rsa.N).val, (cache', st.2))
  | false =>
    let (i, msg) := (Decoder.pair Decoder.unary Decoder.bits).decode req.2
    if i < pk.parties then do
      let (d, cache') ← realHashLookup msg st.1
      let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
      let psig := thresholdPartialSignWord pk sk (d : ZMod pk.rsa.N).val
      let signed' := if rawC.contains i then st.2 else msg :: st.2
      return (encThresholdPartialSig psig, (cache', signed'))
    else
      PMF.pure ([], st)

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA game for the core
Shoup `2Δ`-scaled threshold RSA scheme (a step toward `[Shoup2000Threshold]`, Theorem 1; `#5293`):
draws `desc ← gen n`, runs `rawC ← A.corrupt n pk` (`rawC` valid with `< threshold` parties, no
auxiliary state passed to `A.forge`), deals Shamir shares modulo `safePrimeM desc`, runs `A.forge`
with adaptive `(ZMod N)ˣ`-valued ROM (`true`) and unverified partial-signing (`false`, omitting
verification keys `VK_i` and Chaum–Pedersen NIZK proofs) oracles, and accepts iff
`thresholdVerifyWord pk digest σ = true` on a message `msg` never submitted to any uncorrupted
server (`!signed.contains msg`). -/
@[expose] noncomputable def staticUnverifiedThreshRSAEufCmaGame (gen : RSAGen)
    (parties threshold : ℕ) (A : ThresholdForger) (n : ℕ) : Game := do
  let desc ← gen n
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let rawC ← ProbComp.eval (A.corrupt n pk)
  if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
      rawC.indices.length < threshold) then
    return false
  else
    let m := safePrimeM desc
    if hm0 : m = 0 then
      return false
    else
      have : NeZero m := ⟨hm0⟩
      let coeffs ← PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)
      let f := shamirPoly desc.d coeffs
      let corruptedShares : List ThresholdKeyShare :=
        rawC.indices.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩
      let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (pk, corruptedShares)
      let (out, (cache, signed)) ← ProbOracleComp.runWith
        (fun req st => realThresholdOracle pk rawC.indices f m req st)
        (A.forge n input) ([], [])
      let (digest, _) ← realHashLookup out.1 cache
      return thresholdVerifyWord pk (digest : ZMod desc.modulus).val out.2 &&
        !signed.contains out.1

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security predicate for
the core Shoup `2Δ`-scaled threshold RSA scheme (a step toward `[Shoup2000Threshold]`, Theorem 1;
omitted verification keys, NIZK proofs, threshold-quota freshness, stateful `corrupt → forge`, and
`n`-dependent `(parties, threshold)` remain open under `#5293`). -/
@[expose] def StaticUnverifiedThreshRSAEUFCMA (gen : RSAGen) (parties threshold : ℕ) : Prop :=
  ∀ A : ThresholdForger, A.IsPPT →
    Negligible fun n =>
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n)

/-! ### 5. PPT reduction `staticUnverifiedThreshRSAToUnitRSA` to `RSAUnitOneWay` -/

private structure SimLookupVal where
  idx : ℕ
  rand : ℕ
  digest : ℕ

private enc_structure encSimLookupVal : SimLookupVal where
  idx : encUnary, rand : encNat, digest : encNat

private structure SimEntry where
  msg : List Bool
  val : SimLookupVal

private enc_structure encSimEntry : SimEntry where
  msg : encBits, val : encSimLookupVal

private abbrev encSimEntryList : List SimEntry ↪ List Bool := encList encSimEntry

private structure SimOracleState where
  aborted : Bool
  table : List SimEntry

private enc_structure encSimOracleState : SimOracleState where
  aborted : encBool, table : encSimEntryList

private abbrev encKeyShareList : List ThresholdKeyShare ↪ List Bool :=
  encList encThresholdKeyShare

private structure SimOracleCtx where
  pk : ThresholdRSAPublicKey
  challenge : ℕ
  secParam : ℕ
  qBound : ℕ
  rawC : List ℕ
  simShares : List ThresholdKeyShare
  jStar : ℕ

private enc_structure encSimOracleCtx : SimOracleCtx where
  pk : encThresholdRSAPublicKey, challenge : encNat, secParam : encUnary, qBound : encUnary,
  rawC : encUnaryList, simShares : encKeyShareList, jStar : encUnary

private def findKeyShareVal (shares : List ThresholdKeyShare) (i : ℕ) : ℤ :=
  ((shares.find? fun s => s.index == i).map ThresholdKeyShare.share).getD 0

private noncomputable def simHashLookup (sampleUnit : ℕ → ℕ → ProbComp ℕ)
    (n N e y qBound jStar : ℕ) (msg : List Bool) (table : List SimEntry) :
    ProbComp (SimLookupVal × List SimEntry) :=
  match table.find? fun entry => entry.msg == msg with
  | some entry => pure (entry.val, table)
  | none =>
    if qBound ≤ table.length then
      pure (⟨0, 1 % N, 1 % N⟩, table)
    else do
      let idx := table.length
      let r0 ← sampleUnit n N
      let r := unitOrOne N r0
      let rPow := powMod N r e
      let d := if idx == jStar then rPow * y % N else rPow
      let val : SimLookupVal := ⟨idx, r, d⟩
      return (val, ⟨msg, val⟩ :: table)

private noncomputable def simThresholdHandler (sampleUnit : ℕ → ℕ → ProbComp ℕ)
    (ctx : SimOracleCtx) (req : Bool × List Bool) (st : SimOracleState) :
    ProbComp (List Bool × SimOracleState) :=
  if !(1 < ctx.pk.rsa.N) then pure ([], st)
  else if req.1 then do
    let (lk, tbl') ← simHashLookup sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e
      ctx.challenge ctx.qBound ctx.jStar req.2 st.table
    return (encNat lk.digest, ⟨st.aborted, tbl'⟩)
  else
    let (i, msg) := signReqDecoder.decode req.2
    if i < ctx.pk.parties then
      if st.aborted then pure ([], st)
      else do
        let (lk, tbl') ← simHashLookup sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e
          ctx.challenge ctx.qBound ctx.jStar msg st.table
        if ctx.rawC.contains i then
          let sk : ThresholdKeyShare := ⟨i, findKeyShareVal ctx.simShares i⟩
          return (encThresholdPartialSig (thresholdPartialSignWord ctx.pk sk lk.digest),
            ⟨false, tbl'⟩)
        else if lk.idx == ctx.jStar then
          return ([], ⟨true, tbl'⟩)
        else
          let psig := thresholdSimPartialWord ctx.pk ctx.simShares lk.digest lk.rand i
          return (encThresholdPartialSig psig, ⟨false, tbl'⟩)
    else pure ([], st)

private noncomputable def simOracleRun
    (forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (ctx : SimOracleCtx) : ProbComp ((List Bool × ThresholdRSASig) × SimOracleState) :=
  let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (ctx.pk, ctx.rawC.map fun c => ⟨c, findKeyShareVal ctx.simShares c⟩)
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) ctx))
    (forge ctx.secParam forgeInput)).run ⟨false, []⟩

private noncomputable def simRunAndExtract
    (forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (ctx : SimOracleCtx) : ProbComp ℕ := do
  let ((msgStar, sigStar), st) ← simOracleRun forge ctx
  if st.aborted then return 0
  else do
    let (lk, _) ← simHashLookup (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
      ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar msgStar st.table
    if thresholdVerifyWord ctx.pk lk.digest sigStar && lk.idx == ctx.jStar then
      return sigStar.value * BinaryGcd.modInv lk.rand ctx.pk.rsa.N % ctx.pk.rsa.N
    else return 0

private noncomputable def sampleSimCtx (parties threshold qC qD : ℕ)
    (x : RSAInput) (rawC : ThresholdCoalition) : ProbComp SimOracleCtx := do
  let pk : ThresholdRSAPublicKey := ⟨x.publicKey, parties, threshold⟩
  let C' := extendCorruptList parties (threshold - 1) rawC.indices
  let rawShares ← OracleComp.replicate (threshold - 1)
    (ProbComp.sampleModNat (x.secParam + (encNat (x.publicKey.N / 4)).length) (x.publicKey.N / 4))
  let simShares : List ThresholdKeyShare := (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩
  let corruptedShares : List ThresholdKeyShare :=
    rawC.indices.map fun c => ⟨c, findKeyShareVal simShares c⟩
  let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  let qBound := qC * (x.secParam + forgeInput.length + 2) ^ qD + 1
  let jStar ← ProbComp.sampleDyadicIndex qBound
  return ⟨pk, x.challenge.val, x.secParam, qBound, rawC.indices, simShares, jStar⟩

/-- Strict PPT reduction `staticUnverifiedThreshRSAToUnitRSA` from a static-corruption
`ThresholdForger` `A` to an `RSAInverter` solving `rsaUnitInversionGame`: given `(n, rsaPk, y)`,
guesses a target random oracle query `j*`, programs `h_{j*} = r^e * y` and `h_j = r^e`, answers
partial-signing queries on `j ≠ j*` via `thresholdSimPartialWord`, and extracts
`σ* * r_{j*}⁻¹ mod N` from `A`'s forgery. -/
noncomputable def staticUnverifiedThreshRSAToUnitRSA (parties threshold qC qD : ℕ)
    (A : ThresholdForger) : RSAInverter :=
  fun n rsaPk y => do
    if rsaPk.N ≤ 1 then
      return ⟨0, y.pos⟩
    else
      let rawC ← A.corrupt n ⟨rsaPk, parties, threshold⟩
      if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold) then
        return ⟨0, y.pos⟩
      else
        let ctx ← sampleSimCtx parties threshold qC qD ⟨n, rsaPk, y⟩ rawC
        let ans ← simRunAndExtract A.forge ctx
        return ⟨ans % rsaPk.N, Nat.mod_lt _ y.pos⟩

attribute [local fun_prop] computableInPolyTime_unitOrOne isPPTOn_sampleModNat
  isPPTOn_sampleDyadicIndex

@[local fun_prop]
private theorem computableInPolyTime_findKeyShareVal {α : Type} {enc : α ↪ List Bool}
    {shares : α → List ThresholdKeyShare} {i : α → ℕ}
    (hs : ComputableInPolyTime shares enc (encList encThresholdKeyShare))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => findKeyShareVal (shares a) (i a)) enc encIntBin := by
  realize_ppt [findKeyShareVal]

@[local fun_prop]
private theorem isPPTOn_simHashLookup {α : Type} {enc : α ↪ List Bool}
    {n N e y qBound jStar : α → ℕ} {msg : α → List Bool} {table : α → List SimEntry}
    (hn : ComputableInPolyTime n enc encUnary)
    (hN : ComputableInPolyTime N enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hy : ComputableInPolyTime y enc encNat)
    (hq : ComputableInPolyTime qBound enc encUnary)
    (hj : ComputableInPolyTime jStar enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (htbl : ComputableInPolyTime table enc (encList encSimEntry)) :
    IsPPTOn enc (encProd encSimLookupVal (encList encSimEntry))
      (fun a => simHashLookup (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
        (n a) (N a) (e a) (y a) (qBound a) (jStar a) (msg a) (table a)) := by
  realize_ppt [simHashLookup]

private theorem isPPTOn_simThresholdHandler :
    IsPPTOn (encHandlerCall encSimOracleCtx encBool encSimOracleState)
      (encProd encBits encSimOracleState)
      (fun ⟨ctx, req, st⟩ =>
        simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
          ctx req st) := by
  have hdec := signReqDecoder.computableInPolyTime
  realize_ppt [simThresholdHandler]

private theorem encSimEntry_length_le {N qB : ℕ} (e : SimEntry)
    (hq : e.val.idx ≤ qB) (hr : e.val.rand ≤ N) (hd : e.val.digest ≤ N) :
    (encSimEntry e).length ≤ 2 * e.msg.length + 4 * qB + 3 * (encNat N).length + 4 := by
  have h1 : (encNat e.val.rand).length ≤ (encNat N).length := length_encNat_mono hr
  have h2 : (encNat e.val.digest).length ≤ (encNat N).length := length_encNat_mono hd
  enc_len [encSimEntry_apply, encSimEntryFields, encSimLookupVal_apply, encSimLookupValFields]

private theorem simHashLookup_support_props {n N e y qBound jStar : ℕ} (hN : 1 < N)
    {msg : List Bool} {table : List SimEntry}
    (hinv : table.length ≤ qBound ∧
      ∀ ent ∈ table, ent.val.idx ≤ qBound ∧ ent.val.rand < N ∧ ent.val.digest < N)
    {res : SimLookupVal × List SimEntry}
    (hsupp : res ∈ (ProbComp.eval (simHashLookup (fun k N =>
      ProbComp.sampleModNat (k + (encNat N).length) N) n N e y qBound jStar msg table)).support) :
    res.1.idx ≤ qBound ∧ res.1.rand < N ∧ res.1.digest < N ∧
      (res.2 = table ∨ (res.2 = ⟨msg, res.1⟩ :: table ∧ res.2.length ≤ qBound ∧
        ∀ ent ∈ res.2, ent.val.idx ≤ qBound ∧ ent.val.rand < N ∧ ent.val.digest < N)) := by
  unfold simHashLookup at hsupp
  split at hsupp
  · next ent h =>
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    subst hsupp
    have hs := hinv.2 ent (List.mem_of_find?_eq_some h)
    exact ⟨hs.1, hs.2.1, hs.2.2, Or.inl rfl⟩
  · split_ifs at hsupp with hq
    · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      subst hsupp
      exact ⟨Nat.zero_le _, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Or.inl rfl⟩
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, Set.mem_iUnion,
        PMF.support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨r0, hr0, rfl⟩
      have hr0_lt : r0 < N := ProbComp.lt_of_mem_support_sampleModNat (by omega) hr0
      have hr_lt : unitOrOne N r0 < N := by
        unfold unitOrOne
        split_ifs <;> omega
      have hd_lt : (if table.length == jStar then powMod N (unitOrOne N r0) e * y % N
          else powMod N (unitOrOne N r0) e) < N := by
        split_ifs
        · exact Nat.mod_lt _ (by omega)
        · rw [powMod_of_ne_zero (by omega)]
          exact Nat.mod_lt _ (by omega)
      refine ⟨by dsimp only; omega, hr_lt, hd_lt, Or.inr ⟨rfl, by simp; omega, fun ent hent => ?_⟩⟩
      rcases List.mem_cons.mp hent with rfl | hmem
      · exact ⟨by dsimp only; omega, hr_lt, hd_lt⟩
      · exact hinv.2 ent hmem

private theorem simStateStep_length_le (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) {msg : List Bool} {b' : Bool} {lk : SimLookupVal} {tbl' : List SimEntry}
    (hmsg : msg.length ≤ req.2.length)
    (htbl : tbl' = st.table ∨ (tbl' = ⟨msg, lk⟩ :: st.table ∧ tbl'.length ≤ ctx.qBound ∧
      ∀ ent ∈ tbl', ent.val.idx ≤ ctx.qBound ∧ ent.val.rand < ctx.pk.rsa.N ∧
        ent.val.digest < ctx.pk.rsa.N))
    (hv : lk.idx ≤ ctx.qBound) (hr : lk.rand < ctx.pk.rsa.N) (hd : lk.digest < ctx.pk.rsa.N) :
    (encSimOracleState ⟨b', tbl'⟩).length ≤ (encSimOracleState st).length +
      (4 * req.2.length + 8 * ctx.qBound + 6 * (encNat ctx.pk.rsa.N).length +
        2 * ctx.pk.parties + 16) := by
  have hb1 : (encBool b').length = 1 := by cases b' <;> rfl
  have hbs : (encBool st.aborted).length = 1 := by cases st.aborted <;> rfl
  rcases htbl with rfl | ⟨rfl, _, _⟩
  · enc_len [encSimOracleState_apply, encSimOracleStateFields, encSimEntryList]
  · have he := encSimEntry_length_le ⟨msg, lk⟩ hv hr.le hd.le
    dsimp only at he
    enc_len [encSimOracleState_apply, encSimOracleStateFields, encSimEntryList]

private theorem simThresholdHandler_preserve (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState)
    (hinv : st.table.length ≤ ctx.qBound ∧ ∀ ent ∈ st.table, ent.val.idx ≤ ctx.qBound ∧
      ent.val.rand < ctx.pk.rsa.N ∧ ent.val.digest < ctx.pk.rsa.N)
    {res : List Bool × SimOracleState}
    (hsupp : res ∈ (ProbComp.eval (simThresholdHandler (fun k N =>
      ProbComp.sampleModNat (k + (encNat N).length) N) ctx req st)).support) :
    (res.2.table.length ≤ ctx.qBound ∧ ∀ ent ∈ res.2.table, ent.val.idx ≤ ctx.qBound ∧
        ent.val.rand < ctx.pk.rsa.N ∧ ent.val.digest < ctx.pk.rsa.N) ∧
      (encSimOracleState res.2).length ≤ (encSimOracleState st).length +
        (4 * req.2.length + 8 * ctx.qBound + 6 * (encNat ctx.pk.rsa.N).length +
          2 * ctx.pk.parties + 16) := by
  unfold simThresholdHandler at hsupp
  dsimp only at hsupp
  by_cases hN1 : 1 < ctx.pk.rsa.N
  · rw [ite_eq_right (by simp [hN1])] at hsupp
    cases hop : req.1 with
    | true =>
      simp only [hop, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
        Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff] at hsupp
      rcases hsupp with ⟨⟨lk, tbl'⟩, hlk, rfl⟩
      obtain ⟨hv, hr, hd, htbl⟩ := simHashLookup_support_props hN1 hinv hlk
      exact ⟨htbl.elim (fun h => h ▸ hinv) (fun h => ⟨h.2.1, h.2.2⟩),
        simStateStep_length_le ctx req st le_rfl htbl hv hr hd⟩
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at hsupp
      by_cases hpar : (signReqDecoder.decode req.2).1 < ctx.pk.parties
      · rw [ite_eq_left hpar] at hsupp
        by_cases hab : st.aborted
        · rw [ite_eq_left hab] at hsupp
          simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
          subst hsupp; exact ⟨hinv, Nat.le_add_right _ _⟩
        · rw [ite_eq_right hab] at hsupp
          simp only [ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hsupp
          rcases hsupp with ⟨⟨lk, tbl'⟩, hlk, hres⟩
          obtain ⟨hv, hr, hd, htbl⟩ := simHashLookup_support_props hN1 hinv hlk
          have hmsg : (signReqDecoder.decode req.2).2.length ≤ req.2.length :=
            (Nat.le_add_left _ _).trans (length_undelimit_add_dropDelimited_le req.2)
          have hinv' := htbl.elim (fun h => h ▸ hinv) (fun h => ⟨h.2.1, h.2.2⟩)
          split_ifs at hres <;>
            (simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
             rcases hres with rfl
             exact ⟨hinv', simStateStep_length_le ctx req st hmsg htbl hv hr hd⟩)
      · simp only [hpar, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hsupp
        subst hsupp; exact ⟨hinv, Nat.le_add_right _ _⟩
  · rw [ite_eq_left (by simp [hN1])] at hsupp
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
    subst hsupp; exact ⟨hinv, Nat.le_add_right _ _⟩

private theorem isPPTOn_simOracle_run
    {forge : ℕ → List Bool → FunctionOracleComp Bool (List Bool × ThresholdRSASig)}
    (hforge : IsOraclePPT (encProd encBits encThresholdRSASig) forge) :
    IsPPTOn encSimOracleCtx
      (encProd (encProd encBits encThresholdRSASig) encSimOracleState)
      (simOracleRun forge) := by
  let prepare : SimOracleCtx → ℕ × List Bool := fun ctx =>
    (ctx.secParam, encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (ctx.pk, ctx.rawC.map fun c => ⟨c, findKeyShareVal ctx.simShares c⟩))
  let inv : SimOracleCtx → SimOracleState → Prop := fun ctx st =>
    st.table.length ≤ ctx.qBound ∧ ∀ ent ∈ st.table,
      ent.val.idx ≤ ctx.qBound ∧ ent.val.rand < ctx.pk.rsa.N ∧ ent.val.digest < ctx.pk.rsa.N
  let growth : SimOracleCtx → List Bool → ℕ := fun ctx w =>
    4 * w.length + 8 * ctx.qBound + 6 * (encNat ctx.pk.rsa.N).length + 2 * ctx.pk.parties + 16
  exact hforge.run_interpret_preprocess_of_bounded_growth
    (operationEncoding := encBool) (prepare := prepare)
    (initial := fun _ => (⟨false, []⟩ : SimOracleState))
    (growth := growth) (by realize_ppt [prepare]) isPPTOn_simThresholdHandler
    (ComputableInPolyTime.const (⟨false, []⟩ : SimOracleState))
    inv (fun _ => by simp [inv]) (by realize_ppt [growth] : ComputableInPolyTime
      (fun p : SimOracleCtx × List Bool => growth p.1 p.2)
      (encProd encSimOracleCtx encBits) encUnary).polyBounded
    fun ctx req st hinv _ hsupp => simThresholdHandler_preserve ctx req st hinv hsupp

/-- `staticUnverifiedThreshRSAToUnitRSA` is a uniform strict PPT `RSAInverter` whenever `A`
is PPT. -/
theorem isPPT_staticUnverifiedThreshRSAToUnitRSA (parties threshold qC qD : ℕ)
    {A : ThresholdForger} (hA : A.IsPPT) :
    (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A).IsPPT := by
  have hcorr : IsPPTOn encRSAInput encThresholdCoalition
      (fun x : RSAInput => A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩) :=
    hA.1.preprocess (show ComputableInPolyTime
      (fun x : RSAInput => (x.secParam, (⟨x.publicKey, parties, threshold⟩ :
        ThresholdRSAPublicKey))) encRSAInput (encProd encUnary encThresholdRSAPublicKey) by
      realize_ppt)
  have hrun : IsPPTOn encSimOracleCtx encNat (simRunAndExtract A.forge) :=
    (isPPTOn_simOracle_run hA.2).bind_with (by realize_ppt)
  have hrunPost : IsPPTOn (encProd (encProd encRSAInput encThresholdCoalition) encSimOracleCtx)
      encNat (fun q => simRunAndExtract A.forge q.2 >>= fun ans =>
        pure (ans % q.1.1.publicKey.N)) :=
    (hrun.preprocess (show ComputableInPolyTime Prod.snd
        (encProd (encProd encRSAInput encThresholdCoalition) encSimOracleCtx)
        encSimOracleCtx by realize_ppt)).bind_with (by realize_ppt)
  have hbody : IsPPTOn (encProd encRSAInput encThresholdCoalition) encNat (fun p =>
      if !(p.2.indices.Nodup && p.2.indices.all (· < parties) &&
          p.2.indices.length < threshold) then pure 0
      else sampleSimCtx parties threshold qC qD p.1 p.2 >>= fun ctx =>
        simRunAndExtract A.forge ctx >>= fun ans => pure (ans % p.1.publicKey.N)) :=
    IsPPTOn.cond (by
        have _ := ComputableInPolyTime.decide_nodup (by realize_ppt : ComputableInPolyTime
          (fun p : RSAInput × ThresholdCoalition => p.2.indices)
          (encProd encRSAInput encThresholdCoalition) encUnaryList)
        realize_ppt)
      (ComputableInPolyTime.const 0).isPPTOn
      ((by realize_ppt [sampleSimCtx] : IsPPTOn (encProd encRSAInput encThresholdCoalition)
        encSimOracleCtx (fun p => sampleSimCtx parties threshold qC qD p.1 p.2)).bind_with
        hrunPost)
  have hmain : IsPPTOn encRSAInput encNat (fun x : RSAInput =>
      if decide (x.publicKey.N ≤ 1) then pure 0
      else A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩ >>= fun rawC =>
        if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
            rawC.indices.length < threshold) then pure 0
        else sampleSimCtx parties threshold qC qD x rawC >>= fun ctx =>
          simRunAndExtract A.forge ctx >>= fun ans => pure (ans % x.publicKey.N)) :=
    IsPPTOn.cond (ComputableInPolyTime.binary_le' (by realize_ppt) (.const 1))
      (ComputableInPolyTime.const 0).isPPTOn (hcorr.bind_with hbody)
  refine hmain.congr fun x => congrArg ProbComp.eval ?_
  unfold staticUnverifiedThreshRSAToUnitRSA
  by_cases hle : x.publicKey.N ≤ 1
  · simp [hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, map_bind]
    exact congrArg (A.corrupt x.secParam ⟨x.publicKey, parties, threshold⟩ >>= ·) <|
      funext fun _ => by split_ifs <;> simp [map_bind, map_pure]

/-! ### 6. Hybrid reductions and asymptotic security theorems -/

private theorem encRSAPublicKey_length_ge (rsa : RSAPublicKey) :
    2 * (encNat rsa.N).length + 1 + (encNat rsa.e).length ≤ (encRSAPublicKey rsa).length := by
  enc_len [encRSAPublicKey_apply, encRSAPublicKeyFields]

/-- Explicit upper bound on the encoded `(pk, corruptedShares)` input length for `ThresholdForger`
in terms of `parties`, `threshold`, and `keyBound`. -/
@[expose] def threshForgeInputBound (parties threshold keyBound : ℕ) : ℕ :=
  2 * (2 * keyBound + 2 * parties + threshold + 6) +
    threshold * (4 * parties + 2 * keyBound + 8) + 8

private theorem forgeInput_length_le (pk : ThresholdRSAPublicKey) (l : List ThresholdKeyShare)
    (keyBound parties threshold : ℕ)
    (hkey : (encRSAPublicKey pk.rsa).length ≤ keyBound)
    (hpar : pk.parties = parties) (hthr : pk.threshold = threshold)
    (hlen : l.length ≤ threshold)
    (hmem : ∀ s ∈ l, s.index < parties ∧ 0 ≤ s.share ∧ s.share.natAbs ≤ pk.rsa.N) :
    (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare) (pk, l)).length ≤
      threshForgeInputBound parties threshold keyBound := by
  have hN_len : (encNat pk.rsa.N).length ≤ keyBound :=
    le_trans (by omega) ((encRSAPublicKey_length_ge pk.rsa).trans hkey)
  have hlist : (encList encThresholdKeyShare l).length ≤
      l.length * (4 * parties + 2 * keyBound + 8) := by
    induction l with
    | nil => simp [Encoding.encList_nil]
    | cons a t ih =>
      simp only [Encoding.encList_cons, List.length_cons, List.length_append]
      have ha := hmem a (by simp)
      have ha_nat : a.share.natAbs.bits.length ≤ keyBound :=
        (length_encNat_mono ha.2.2).trans hN_len
      have h_item : (encThresholdKeyShare a).length ≤ 2 * parties + keyBound + 2 := by
        enc_len [encThresholdKeyShare_apply, encThresholdKeyShareFields, encIntBin_apply]
      have ha_len : (Encoding.delimit (encThresholdKeyShare a)).length ≤
          4 * parties + 2 * keyBound + 8 := by
        rw [Encoding.length_delimit]
        omega
      have iht := ih (by simp only [List.length_cons] at hlen; omega)
        (fun s hs => hmem s (by simp [hs]))
      calc (Encoding.delimit (encThresholdKeyShare a)).length +
            (encList encThresholdKeyShare t).length
          ≤ (4 * parties + 2 * keyBound + 8) + t.length * (4 * parties + 2 * keyBound + 8) :=
            Nat.add_le_add ha_len iht
        _ = (t.length + 1) * (4 * parties + 2 * keyBound + 8) := by ring
  have hl_mul : l.length * (4 * parties + 2 * keyBound + 8) ≤
      threshold * (4 * parties + 2 * keyBound + 8) := Nat.mul_le_mul_right _ hlen
  unfold threshForgeInputBound
  enc_len [encThresholdRSAPublicKey_apply, encThresholdRSAPublicKeyFields]

private theorem powMod_units_val {N e : ℕ} [NeZero N] (x : (ZMod N)ˣ) :
    powMod N (x : ZMod N).val e = ((x ^ e : (ZMod N)ˣ) : ZMod N).val := by
  rw [powMod_of_ne_zero (NeZero.ne N)]
  have hx : ((x : ZMod N).val ^ e) % N = (((x : ZMod N) ^ e : ZMod N).val) := by
    rw [← ZMod.val_natCast N ((x : ZMod N).val ^ e), Nat.cast_pow, ZMod.natCast_zmod_val]
  simpa [Units.val_pow_eq_pow_val] using hx

private theorem unitOrOne_lt {N r : ℕ} (hN : 1 < N) (hr : r < N) : unitOrOne N r < N := by
  unfold unitOrOne
  split_ifs <;> omega

private theorem safePrime_witness_facts {parties threshold n : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q') :
    4 * safePrimeM desc ≤ desc.modulus ∧ 1 < desc.modulus ∧ 0 < desc.modulus / 4 ∧
      n ≤ desc.p.size ∧ n ≤ desc.q.size ∧ 0 < desc.e := by
  have hm : 4 * safePrimeM desc ≤ desc.modulus := by
    rw [w.m_eq, RSADesc.modulus, w.hp_eq, w.hq_eq]
    nlinarith
  have hmpos := w.m_pos
  have hm_eq := w.m_eq
  have hN1 : 1 < desc.modulus := by omega
  have hM4 : 0 < desc.modulus / 4 := by omega
  have hps : n ≤ desc.p.size := Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hp_eq]; omega))
  have hqs : n ≤ desc.q.size := Nat.le_of_lt (Nat.lt_size.mpr (by rw [w.hq_eq]; omega))
  exact ⟨hm, hN1, hM4, hps, hqs, desc.e_pos⟩

private def simSharesOf (C' : List ℕ) (rawShares : List ℕ) : List ThresholdKeyShare :=
  (C'.zip rawShares).map fun p => ⟨p.1, (p.2 : ℤ)⟩

private noncomputable def shamirPolyOf {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1) : Polynomial ℤ :=
  let coeffs : Fin (threshold - 1) → ZMod (w.p' * w.q') :=
    fun j => (rawShares[j.val]'(by omega) : ZMod (w.p' * w.q'))
  shamirPoly desc.d
    ((Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).symm coeffs)

private theorem simSharesOf_map_index (C' : List ℕ) (rawShares : List ℕ)
    (hlen : C'.length = rawShares.length) :
    (simSharesOf C' rawShares).map ThresholdKeyShare.index = C' := by
  simp only [simSharesOf, List.map_map, Function.comp_def]
  induction C' generalizing rawShares with
  | nil => simp
  | cons c cs ih =>
    cases rawShares with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [List.zip_cons_cons, ih rs hlen]

private theorem simSharesOf_mem_modEq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1) :
    ∀ s ∈ simSharesOf C' rawShares,
      s.share ≡ (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((s.index : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  intro s hs
  simp only [simSharesOf, List.mem_map] at hs
  rcases hs with ⟨⟨c, z⟩, hcz, rfl⟩
  rw [List.mem_iff_getElem] at hcz
  rcases hcz with ⟨j, hj, hzip⟩
  have hj_len : j < rawShares.length := by simp at hj; omega
  simp only [List.getElem_zip, Prod.mk.injEq] at hzip
  rcases hzip with ⟨rfl, rfl⟩
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
  have heval : (((f.eval ((C'[j]'(by omega) : ℤ) + 1) : ℤ) : ZMod (w.p' * w.q'))) =
      ((rawShares[j]'hj_len : ℤ) : ZMod (w.p' * w.q')) := by
    have hmap :=
      (Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)).apply_symm_apply
        (fun idx : Fin (threshold - 1) => (rawShares[idx.val]'(by omega) : ZMod (w.p' * w.q')))
    simpa only [f, shamirPolyOf, shamirEvalMap, Equiv.ofBijective_apply, Int.cast_natCast] using
      congrFun hmap ⟨j, by omega⟩
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp heval).symm

private theorem simSharesOf_find?_some (C' rawShares : List ℕ)
    (hlen : C'.length = rawShares.length) {c : ℕ} (hc : c ∈ C') :
    ∃ s ∈ simSharesOf C' rawShares,
      (simSharesOf C' rawShares).find? (fun s => s.index == c) = some s ∧ s.index = c := by
  cases hfind : (simSharesOf C' rawShares).find? fun s => s.index == c with
  | none =>
    have hc_idx : c ∈ (simSharesOf C' rawShares).map ThresholdKeyShare.index := by
      rw [simSharesOf_map_index C' rawShares hlen]; exact hc
    rcases List.mem_map.mp hc_idx with ⟨s, hs, hsc⟩
    have := List.find?_eq_none.mp hfind s hs
    simp [hsc] at this
  | some s =>
    exact ⟨s, List.mem_of_find?_eq_some hfind, rfl, by simpa using List.find?_some hfind⟩

private theorem findKeyShareVal_mem_simSharesOf {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1) {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c ≡
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1)
        [ZMOD (w.p' * w.q' : ℕ)] := by
  obtain ⟨s, hmem, hfind, hsc⟩ := simSharesOf_find?_some C' rawShares (by omega) hc
  have hf : findKeyShareVal (simSharesOf C' rawShares) c = s.share := by
    simp [findKeyShareVal, hfind]
  simpa [hf, hsc] using simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs s hmem

private theorem findKeyShareVal_simSharesOf_eq_emod {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) (C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)
    (hr_bounds : ∀ r ∈ rawShares, r < w.p' * w.q') {c : ℕ} (hc : c ∈ C') :
    findKeyShareVal (simSharesOf C' rawShares) c =
      (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((c : ℤ) + 1) %
        ((w.p' * w.q' : ℕ) : ℤ) := by
  have hmod := findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen rawShares hrs hc
  obtain ⟨s, hmem, hfind, _⟩ := simSharesOf_find?_some C' rawShares (by omega) hc
  simp only [simSharesOf, List.mem_map] at hmem
  rcases hmem with ⟨⟨a, b⟩, hab, rfl⟩
  have hval : 0 ≤ findKeyShareVal (simSharesOf C' rawShares) c ∧
      findKeyShareVal (simSharesOf C' rawShares) c < (w.p' * w.q' : ℤ) := by
    simp only [findKeyShareVal, hfind, Option.map_some, Option.getD_some]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hr_bounds b (List.of_mem_zip hab).2⟩
  rw [← Int.emod_eq_of_lt hval.1 hval.2]
  exact hmod

private theorem partialSignWord_eq_of_modEq {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (i : ℕ) {s s' : ℤ} (hmod : s ≡ s' [ZMOD (w.p' * w.q' : ℕ)]) (d : (ZMod desc.modulus)ˣ) :
    thresholdPartialSignWord pk ⟨i, s⟩ (d : ZMod desc.modulus).val =
      thresholdPartialSignWord pk ⟨i, s'⟩ (d : ZMod desc.modulus).val := by
  have hval : (thresholdPartialSignWord pk ⟨i, s⟩ (d : ZMod desc.modulus).val).value =
      (thresholdPartialSignWord pk ⟨i, s'⟩ (d : ZMod desc.modulus).val).value := by
    rw [thresholdPartialSignWord_eq_partialSigShoup pk hN i s d,
      thresholdPartialSignWord_eq_partialSigShoup pk hN i s' d, hpar]
    congr 2
    exact partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d) hmod
  unfold thresholdPartialSignWord at hval ⊢
  exact congrArg (ThresholdPartialSig.mk i) hval

private theorem simPartialWord_eq_partialSignWord {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (pk : ThresholdRSAPublicKey) (hN : pk.rsa.N = desc.modulus) (hpar : pk.parties = parties)
    (C' : List ℕ) (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)
    (r d : (ZMod desc.modulus)ˣ) (hpow : r ^ desc.e = d) (i : ℕ) :
    thresholdSimPartialWord pk (simSharesOf C' rawShares) (d : ZMod desc.modulus).val
        (r : ZMod desc.modulus).val i =
      thresholdPartialSignWord pk
        ⟨i, (shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs).eval ((i : ℤ) + 1) %
          ((w.p' * w.q' : ℕ) : ℤ)⟩ (d : ZMod desc.modulus).val := by
  set simSh := simSharesOf C' rawShares
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
  have hC_idx : simSh.map ThresholdKeyShare.index = C' :=
    simSharesOf_map_index C' rawShares (by omega)
  have hdeg : f.degree < ((simSh.map ThresholdKeyShare.index).length + 1 : ℕ) := by
    rw [hC_idx, hlen]
    exact shamirPoly_degree_lt desc.d _
  have hsim := thresholdSimPartialWord_eq_partialSigShoup (eN := pk.rsa.e) (thrN := pk.threshold)
    w r d hpow simSh (by rw [hC_idx]; exact hC'_nodup) (by rw [hC_idx]; exact hC'_lt)
    hdeg (shamirPoly_eval_zero desc.d _)
    (simSharesOf_mem_modEq w C' hC'_nodup hC'_lt hlen rawShares hrs) i
  have hpk_eq : pk = ⟨⟨desc.modulus, pk.rsa.e⟩, parties, pk.threshold⟩ := by
    rcases pk with ⟨⟨N0, e0⟩, par, thr⟩
    dsimp only at hN hpar
    subst hN hpar
    rfl
  have hval : (thresholdSimPartialWord pk simSh (d : ZMod desc.modulus).val
        (r : ZMod desc.modulus).val i).value =
      (thresholdPartialSignWord pk
        ⟨i, f.eval ((i : ℤ) + 1) % ((w.p' * w.q' : ℕ) : ℤ)⟩ (d : ZMod desc.modulus).val).value := by
    rw [hpk_eq, hsim, ← hpk_eq, thresholdPartialSignWord_eq_partialSigShoup pk hN i _ d, hpar]
    congr 2
    exact (partialSigShoup_zmod_eq_of_modEq (w.units_pow_two_mul_eq_one d)
      (by simp [Int.ModEq])).symm
  unfold thresholdSimPartialWord thresholdPartialSignWord at hval ⊢
  exact congrArg (ThresholdPartialSig.mk i) hval

private noncomputable def realEufCmaBody (parties threshold : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith (fun req st => realThresholdOracle pk rawC f m req st)
      (A.forge n input) ([], [])).bind fun x =>
    (realHashLookup x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1)

private noncomputable def realSubGame (parties threshold : ℕ) (desc : RSADesc)
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) : Game :=
  let m := safePrimeM desc
  have : NeZero m := by rw [show m = w.p' * w.q' from w.m_eq]; exact ⟨w.m_pos.ne'⟩
  (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)).bind fun coeffs =>
    let f := shamirPoly desc.d coeffs
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩
    realEufCmaBody parties threshold desc A n rawC f corruptedShares

private noncomputable def rawSharesCont (parties threshold : ℕ) (desc : RSADesc)
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (rawShares : List ℕ) : Game :=
  if hrs : rawShares.length = threshold - 1 then
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let simShares := simSharesOf C' rawShares
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    realEufCmaBody parties threshold desc A n rawC f corruptedShares
  else PMF.pure false

private theorem realSubGame_eq_rawSharesCont {parties threshold : ℕ} {desc : RSADesc}
    (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    [NeZero (w.p' * w.q')]
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') :
    realSubGame parties threshold desc w A n rawC =
      ((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map
        fun g => List.ofFn fun j => (g j).val).bind
        (rawSharesCont parties threshold desc w A n rawC C' hC'_nodup hC'_lt hlen) := by
  let ev := Equiv.ofBijective _ (shamirEvalMap_bijective w hC'_nodup hC'_lt hlen)
  have hbij : (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map ev.symm =
      PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q')) :=
    PMF.uniformOfFintype_map_equiv ev.symm
  have hm_nz : NeZero (safePrimeM desc) := by rw [w.m_eq]; exact inferInstance
  let body (m : ℕ) [NeZero m] : PMF Bool :=
    (PMF.uniformOfFintype (Fin (threshold - 1) → ZMod m)).bind fun coeffs =>
      let f := shamirPoly desc.d coeffs
      realEufCmaBody parties threshold desc A n rawC f
        (rawC.map fun c => ⟨c, f.eval ((c : ℤ) + 1) % (m : ℤ)⟩)
  have hreal_rw : realSubGame parties threshold desc w A n rawC = body (w.p' * w.q') := by
    have hcast : ∀ (m : ℕ) [NeZero m], m = w.p' * w.q' → body m = body (w.p' * w.q') :=
      fun m _ hm => by subst hm; rfl
    exact hcast (safePrimeM desc) w.m_eq
  rw [hreal_rw, PMF.bind_map]
  dsimp only [body]
  conv_lhs => rw [← hbij, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun g _ => ?_
  dsimp only [Function.comp_def, rawSharesCont]
  have hrs : (List.ofFn fun j => (g j).val).length = threshold - 1 := List.length_ofFn
  simp only [hrs, ↓reduceDIte]
  have hcoeffs : (fun j : Fin (threshold - 1) =>
      ((List.ofFn fun i => (g i).val)[j.val]'(by omega) : ZMod (w.p' * w.q'))) = g := by
    funext j
    simp
  have hf_eq : shamirPolyOf w C' hC'_nodup hC'_lt hlen
      (List.ofFn fun j => (g j).val) hrs = shamirPoly desc.d (ev.symm g) := by
    simp only [shamirPolyOf, hcoeffs]
    rfl
  have hcorr_eq : (rawC.map fun c =>
      (⟨c, findKeyShareVal (simSharesOf C' (List.ofFn fun j => (g j).val)) c⟩ :
        ThresholdKeyShare)) =
      rawC.map fun c =>
        (⟨c, (shamirPoly desc.d (ev.symm g)).eval ((c : ℤ) + 1) % (w.p' * w.q' : ℕ)⟩ :
          ThresholdKeyShare) := by
    refine List.map_congr_left fun c hc => ?_
    congr 1
    rw [findKeyShareVal_simSharesOf_eq_emod w C' hC'_nodup hC'_lt hlen _ hrs
      (fun r hr => by
        rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩
        exact ZMod.val_lt _) (hsub c hc), hf_eq]
  rw [hf_eq, hcorr_eq]

private noncomputable def realHashLookupIdx (N : ℕ) [NeZero N] (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ))) :
    PMF ((ℕ × (ZMod N)ˣ) × List (List Bool × (ℕ × (ZMod N)ˣ))) :=
  match tbl.find? fun e => e.1 == msg with
  | some e => PMF.pure (e.2, tbl)
  | none => (PMF.uniformOfFintype (ZMod N)ˣ).bind fun d =>
      PMF.pure ((tbl.length, d), (msg, (tbl.length, d)) :: tbl)

private noncomputable def realThresholdOracleIdx (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ) (req : Bool × List Bool)
    (st : List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)) :
    PMF (List Bool × (List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ)) × List (List Bool))) :=
  match req.1 with
  | true => (realHashLookupIdx pk.rsa.N req.2 st.1).bind fun r =>
      PMF.pure (encNat (r.1.2 : ZMod pk.rsa.N).val, (r.2, st.2))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      (realHashLookupIdx pk.rsa.N msg st.1).bind fun r =>
        let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
        let psig := thresholdPartialSignWord pk sk (r.1.2 : ZMod pk.rsa.N).val
        let signed' := if rawC.contains i then st.2 else msg :: st.2
        PMF.pure (encThresholdPartialSig psig, (r.2, signed'))
    else PMF.pure ([], st)

private noncomputable def realIdxGame (parties threshold : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare) : PMF (Bool × ℕ) :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith (fun req st => realThresholdOracleIdx pk rawC f m req st)
      (A.forge n input) ([], [])).bind fun x =>
    (realHashLookupIdx desc.modulus x.1.1 x.2.1).bind fun y =>
      PMF.pure (thresholdVerifyWord pk (y.1.2 : ZMod desc.modulus).val x.1.2 &&
        !x.2.2.contains x.1.1, y.1.1)

private theorem realHashLookupIdx_to_real {N : ℕ} [NeZero N] (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ))) :
    (realHashLookupIdx N msg tbl).map
        (fun x => (x.1.2, x.2.map fun e => (e.1, e.2.2))) =
      realHashLookup msg (tbl.map fun e => (e.1, e.2.2)) := by
  unfold realHashLookupIdx realHashLookup
  rw [List.find?_map]
  dsimp only [Function.comp_def]
  cases tbl.find? fun e => e.1 == msg with
  | some e => simp
  | none => simp [PMF.map_bind]

private theorem realIdxGame_fst_eq_realEufCmaBody (parties threshold : ℕ)
    (desc : RSADesc) [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare) :
    (realIdxGame parties threshold desc A n rawC f corruptedShares).map Prod.fst =
      realEufCmaBody parties threshold desc A n rawC f corruptedShares := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let repTbl := List.map fun e : List Bool × (ℕ × (ZMod desc.modulus)ˣ) => (e.1, e.2.2)
  let rep := fun st : List (List Bool × (ℕ × (ZMod desc.modulus)ˣ)) × List (List Bool) =>
    (repTbl st.1, st.2)
  have hrun : (ProbOracleComp.runWith (realThresholdOracleIdx pk rawC f m)
        (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares))) ([], [])).map (fun x => (x.1, rep x.2)) =
      ProbOracleComp.runWith (realThresholdOracle pk rawC f m)
        (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares))) ([], []) := by
    refine ProbOracleComp.runWith_map_state _ _ rep (fun req st => ?_) _ ([], [])
    unfold realThresholdOracleIdx realThresholdOracle
    cases req.1 with
    | true =>
      simp only [PMF.map_bind, PMF.pure_map]
      change _ = (realHashLookup req.2 (repTbl st.1)).bind _
      rw [← realHashLookupIdx_to_real req.2 st.1, PMF.bind_map]
      rfl
    | false =>
      dsimp only [signReqDecoder]
      by_cases hi : ((Decoder.pair Decoder.unary Decoder.bits).decode req.2).1 < pk.parties
      · simp only [hi, ↓reduceIte, PMF.map_bind, PMF.pure_map]
        change _ = (realHashLookup ((Decoder.pair Decoder.unary Decoder.bits).decode req.2).2
          (repTbl st.1)).bind _
        rw [← realHashLookupIdx_to_real _ st.1, PMF.bind_map]
        rfl
      · simp [hi, rep, PMF.pure_map]
  unfold realIdxGame realEufCmaBody
  dsimp only [pk, m]
  rw [← hrun, PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  dsimp only [Function.comp_def, rep]
  rw [PMF.map_bind]
  change _ = (realHashLookup x.1.1 (repTbl x.2.1)).bind _
  rw [← realHashLookupIdx_to_real x.1.1 x.2.1, PMF.bind_map]
  simp only [PMF.pure_map]
  rfl

private theorem realHashLookupIdx_support_inv {N M : ℕ} [NeZero N]
    {msg : List Bool} {tbl : List (List Bool × (ℕ × (ZMod N)ˣ))} {rem : ℕ}
    (hlen : tbl.length + (rem + 1) ≤ M) (hall : ∀ ent ∈ tbl, ent.2.1 < M)
    {res : ℕ × (ZMod N)ˣ} {tbl' : List (List Bool × (ℕ × (ZMod N)ˣ))}
    (hmem : (res, tbl') ∈ (realHashLookupIdx N msg tbl).support) :
    res.1 < M ∧ tbl'.length + rem ≤ M ∧ ∀ ent ∈ tbl', ent.2.1 < M := by
  unfold realHashLookupIdx at hmem
  split at hmem
  · next e he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hall e (List.mem_of_find?_eq_some he), by omega, hall⟩
  · rw [PMF.support_bind] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨d, _, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    refine ⟨by dsimp only; omega, by simp; omega, fun ent hent => ?_⟩
    rcases List.mem_cons.mp hent with rfl | h0
    · dsimp only
      omega
    · exact hall ent h0

private theorem realIdxGame_idx_lt (parties threshold qBound : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    ∀ b idx, (b, idx) ∈
      (realIdxGame parties threshold desc A n rawC f corruptedShares).support → idx < qBound := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  have hinv := hb.run_interpret_invariant
    (fun req st => realThresholdOracleIdx pk rawC f m req st)
    (fun rem st => st.1.length + rem ≤ qBound - 1 ∧ ∀ ent ∈ st.1, ent.2.1 < qBound - 1)
    (fun r s hs => ⟨by have := hs.1; omega, hs.2⟩)
    (fun rem req s hs ans s' hsupp => by
      unfold realThresholdOracleIdx at hsupp
      cases hreq : req.1 with
      | true =>
        simp only [hreq, PMF.support_bind] at hsupp
        rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
        simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
        rcases hmem' with ⟨_, rfl⟩
        exact (realHashLookupIdx_support_inv hs.1 hs.2 hlk).2
      | false =>
        simp only [hreq] at hsupp
        by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
        · simp only [hi, ↓reduceIte, PMF.support_bind] at hsupp
          rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
          simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
          rcases hmem' with ⟨_, rfl⟩
          exact (realHashLookupIdx_support_inv hs.1 hs.2 hlk).2
        · simp only [hi, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hsupp
          rcases hsupp with ⟨_, rfl⟩
          exact ⟨by have := hs.1; omega, hs.2⟩)
    (s := ([], [])) ⟨by simp, by simp⟩
  intro b idx hmem
  unfold realIdxGame at hmem
  rw [PMF.support_bind] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨⟨out, st'⟩, hrun, hmem1⟩
  rw [ProbOracleComp.runWith_eq_run_interpret] at hrun
  have h0 := hinv out st' hrun
  rw [PMF.support_bind] at hmem1
  rcases Set.mem_iUnion₂.mp hmem1 with ⟨⟨res, tbl'⟩, hlk, hmem2⟩
  simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem2
  rcases hmem2 with ⟨_, rfl⟩
  exact (realHashLookupIdx_support_inv (M := qBound) (rem := 0)
    (by have := h0.1; omega) (fun ent hent => Nat.lt_of_lt_of_le (h0.2 ent hent) (by omega))
    hlk).1

private noncomputable def g1HashLookup (N e qBound jStar : ℕ) [NeZero N] (u : (ZMod N)ˣ)
    (msg : List Bool) (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) :
    PMF ((ℕ × (ZMod N)ˣ × (ZMod N)ˣ) × List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) :=
  match tbl.find? fun e => e.1 == msg with
  | some ent => PMF.pure (ent.2, tbl)
  | none =>
    if qBound ≤ tbl.length then PMF.pure ((0, 1, 1), tbl)
    else (PMF.uniformOfFintype (ZMod N)ˣ).bind fun r =>
      let idx := tbl.length
      let d := (if idx == jStar then r * u else r) ^ e
      PMF.pure ((idx, r, d), (msg, (idx, r, d)) :: tbl)

private noncomputable def g1Oracle (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (e qBound jStar : ℕ) (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    (req : Bool × List Bool)
    (st : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)) :
    PMF (List Bool × (Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))) :=
  match req.1 with
  | true => (g1HashLookup pk.rsa.N e qBound jStar u req.2 st.2.1).bind fun res =>
      PMF.pure (encNat (res.1.2.2 : ZMod pk.rsa.N).val, (st.1, res.2, st.2.2))
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < pk.parties then
      (g1HashLookup pk.rsa.N e qBound jStar u msg st.2.1).bind fun res =>
        let sk : ThresholdKeyShare := ⟨i, f.eval ((i : ℤ) + 1) % (m : ℤ)⟩
        let psig := thresholdPartialSignWord pk sk (res.1.2.2 : ZMod pk.rsa.N).val
        let ab' := st.1 || (!rawC.contains i && res.1.1 == jStar)
        let sg' := if rawC.contains i then st.2.2 else msg :: st.2.2
        PMF.pure (encThresholdPartialSig psig, (ab', res.2, sg'))
    else PMF.pure ([], st)

private def G1TblInv (N e jStar qBound : ℕ) (u : (ZMod N)ˣ) (rem : ℕ)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) : Prop :=
  tbl.length + rem ≤ qBound - 1 ∧
  (∀ ent ∈ tbl, ent.2.1 < tbl.length) ∧
  (∀ e₁ ∈ tbl, ∀ e₂ ∈ tbl, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1) ∧
  (∀ ent ∈ tbl, ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e)

private theorem g1HashLookup_support_inv {N e qBound jStar : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    {msg : List Bool} {tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))}
    (hlt : tbl.length < qBound)
    (h21 : ∀ ent ∈ tbl, ent.2.1 < tbl.length)
    (h221 : ∀ e₁ ∈ tbl, ∀ e₂ ∈ tbl, e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1)
    (h222 : ∀ ent ∈ tbl,
      ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e)
    {res : ℕ × (ZMod N)ˣ × (ZMod N)ˣ}
    {tbl' : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))}
    (hmem : (res, tbl') ∈ (g1HashLookup N e qBound jStar u msg tbl).support) :
    tbl'.length ≤ tbl.length + 1 ∧
      (∀ ent ∈ tbl', ent.2.1 < tbl'.length) ∧
      (∀ e₁ ∈ tbl', ∀ e₂ ∈ tbl', e₁.2.1 = e₂.2.1 → e₁.1 = e₂.1) ∧
      (∀ ent ∈ tbl',
        ent.2.2.2 = (if ent.2.1 == jStar then ent.2.2.1 * u else ent.2.2.1) ^ e) ∧
      (msg, res) ∈ tbl' ∧ (∀ ent ∈ tbl, ent ∈ tbl') ∧
      res.2.2 = (if res.1 == jStar then res.2.1 * u else res.2.1) ^ e := by
  unfold g1HashLookup at hmem
  split at hmem
  · next ent he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hme := List.mem_of_find?_eq_some he
    have hke : ent.1 = msg := by simpa using List.find?_some he
    exact ⟨by omega, h21, h221, h222, by rwa [← hke], fun _ h => h, h222 ent hme⟩
  · rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))] at hmem
    rw [PMF.support_bind] at hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨r, _, hmem'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    refine ⟨by simp, ?_, ?_, ?_, List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, rfl⟩
    · intro ent hent
      rcases List.mem_cons.mp hent with rfl | h0
      · simp
      · have := h21 ent h0
        simp
        omega
    · intro e₁ he₁ e₂ he₂ heq
      rcases List.mem_cons.mp he₁ with rfl | h1 <;> rcases List.mem_cons.mp he₂ with rfl | h2
      · rfl
      · exfalso
        have := h21 e₂ h2
        dsimp only at heq
        omega
      · exfalso
        have := h21 e₁ h1
        dsimp only at heq
        omega
      · exact h221 e₁ h1 e₂ h2 heq
    · intro ent hent
      rcases List.mem_cons.mp hent with rfl | h0
      · rfl
      · exact h222 ent h0

private noncomputable def g1Post (parties threshold qBound jStar : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ) (unabortedOnly : Bool)
    (out : List Bool × ThresholdRSASig)
    (st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool)) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  (g1HashLookup desc.modulus desc.e qBound jStar u out.1 st.2.1).bind fun res =>
    let cond := if unabortedOnly then !st.1 else !st.2.2.contains out.1
    PMF.pure (thresholdVerifyWord pk (res.1.2.2 : ZMod desc.modulus).val out.2 &&
      cond && decide (res.1.1 = jStar))

private noncomputable def g1Game (parties threshold qBound jStar : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ)
    (rawC : List ℕ) (f : Polynomial ℤ) (corruptedShares : List ThresholdKeyShare)
    (unabortedOnly : Bool) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  (ProbOracleComp.runWith
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f m req st)
    (A.forge n input) (false, [], [])).bind fun x =>
      g1Post parties threshold qBound jStar desc u unabortedOnly x.1 x.2

private noncomputable def unitHashEquiv (N e : ℕ)
    (hbij : Function.Bijective fun x : (ZMod N)ˣ => x ^ e) (u : (ZMod N)ˣ) (isTarget : Bool) :
    (ZMod N)ˣ ≃ (ZMod N)ˣ :=
  if isTarget then (Equiv.mulRight u).trans (Equiv.ofBijective _ hbij)
  else Equiv.ofBijective _ hbij

private theorem g1HashLookup_to_realIdx {N e qBound jStar : ℕ} [NeZero N]
    (hbij : Function.Bijective fun x : (ZMod N)ˣ => x ^ e) (u : (ZMod N)ˣ)
    (msg : List Bool) (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ)))
    (hlt : tbl.length < qBound) :
    (g1HashLookup N e qBound jStar u msg tbl).map
        (fun x => ((x.1.1, x.1.2.2),
          x.2.map fun a => (a.1, (a.2.1, a.2.2.2)))) =
      realHashLookupIdx N msg (tbl.map fun a => (a.1, (a.2.1, a.2.2.2))) := by
  unfold g1HashLookup realHashLookupIdx
  rw [List.find?_map]
  dsimp only [Function.comp_def]
  cases tbl.find? fun a => a.1 == msg with
  | some ent => simp
  | none =>
    rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))]
    simp only [PMF.map_bind, PMF.pure_map, List.map_cons, List.length_map]
    have hbij' : (PMF.uniformOfFintype (ZMod N)ˣ).map
        (fun r => (if tbl.length == jStar then r * u else r) ^ e) =
        PMF.uniformOfFintype (ZMod N)ˣ := by
      have heq : (fun r => (if tbl.length == jStar then r * u else r) ^ e) =
          unitHashEquiv N e hbij u (tbl.length == jStar) := by
        funext r
        cases (tbl.length == jStar) <;> simp [unitHashEquiv]
      rw [heq]
      exact PMF.uniformOfFintype_map_equiv _
    conv_rhs => rw [← hbij', PMF.bind_map]
    rfl

private theorem g1Oracle_support_inv {pk : ThresholdRSAPublicKey} [NeZero pk.rsa.N]
    {e qBound jStar : ℕ} (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    {rem : ℕ} {req : Bool × List Bool}
    {st : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hinv : G1TblInv pk.rsa.N e jStar qBound u (rem + 1) st.2.1)
    {ans : List Bool}
    {st' : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) × List (List Bool)}
    (hsupp : (ans, st') ∈ (g1Oracle pk e qBound jStar u rawC f m req st).support) :
    G1TblInv pk.rsa.N e jStar qBound u rem st'.2.1 ∧
      (st.1 = true → st'.1 = true) ∧
      ((st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1) →
        st'.1 = true → ∃ msg ∈ st'.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st'.2.1) := by
  have hlt : st.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle at hsupp
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, _, rfl⟩
    have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
    dsimp only
    refine ⟨⟨by have := hinv.1; have := hres.1; omega, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩, id,
      fun hab hs' => ?_⟩
    rcases hab hs' with ⟨msg, hm1, r0, d0, hm2⟩
    exact ⟨msg, hm1, r0, d0, hres.2.2.2.2.2.1 _ hm2⟩
  | false =>
    simp only [hq1] at hsupp
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨⟨⟨idx, r, d⟩, tbl'⟩, hlk, _, rfl⟩
      have hres := g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hlk
      dsimp only
      refine ⟨⟨by have := hinv.1; have := hres.1; omega, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩,
        fun hs => by simp [hs], fun hab hs' => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs'
      rcases hs' with hs | ⟨hnc, rfl⟩
      · rcases hab hs with ⟨msg, hm1, r0, d0, hm2⟩
        refine ⟨msg, ?_, r0, d0, hres.2.2.2.2.2.1 _ hm2⟩
        by_cases hct : (signReqDecoder.decode req.2).1 ∈ rawC <;> simp [hct, hm1]
      · have hnc' : (signReqDecoder.decode req.2).1 ∉ rawC := by
          simpa [List.contains_iff_mem] using hnc
        exact ⟨(signReqDecoder.decode req.2).2, by simp [hnc'], r, d, hres.2.2.2.2.1⟩
    · simp only [hi, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨_, rfl⟩
      exact ⟨⟨by have := hinv.1; omega, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩, id, id⟩

private theorem realIdxGame_hit_step (parties threshold : ℕ) {qBound jStar : ℕ}
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (rawC : List ℕ) (f : Polynomial ℤ) {rem : ℕ} (req : Bool × List Bool)
    (st₂ : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool))
    (hinv : G1TblInv desc.modulus desc.e jStar qBound u (rem + 1) st₂.2.1) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let strip : List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ) →
        List Bool × (ℕ × (ZMod desc.modulus)ˣ) := fun a => (a.1, (a.2.1, a.2.2.2))
    let rep := fun s : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
        List (List Bool) => (s.2.1.map strip, s.2.2)
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₂).map
        (fun x => (x.1, rep x.2)) =
      realThresholdOracleIdx pk rawC f (safePrimeM desc) req (rep st₂) := by
  intro pk strip rep
  have hlt : st₂.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle realThresholdOracleIdx
  cases req.1 with
  | true =>
    simp only [PMF.map_bind, PMF.pure_map]
    change _ = (realHashLookupIdx desc.modulus req.2 (st₂.2.1.map strip)).bind _
    rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar) req.2
      st₂.2.1 hlt, PMF.bind_map]
    rfl
  | false =>
    dsimp only
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.map_bind, PMF.pure_map]
      change _ = (realHashLookupIdx desc.modulus (signReqDecoder.decode req.2).2
        (st₂.2.1.map strip)).bind _
      rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar)
        (signReqDecoder.decode req.2).2 st₂.2.1 hlt, PMF.bind_map]
      rfl
    · simp [hi, rep, PMF.pure_map]

private theorem realIdxGame_hit_eq_g1Game (parties threshold qBound jStar : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    ((realIdxGame parties threshold desc A n rawC f corruptedShares).map
        fun x => x.1 && decide (x.2 = jStar)) =
      g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  let strip : List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ) →
      List Bool × (ℕ × (ZMod desc.modulus)ˣ) := fun a => (a.1, (a.2.1, a.2.2.2))
  let rep := fun st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool) => (st.2.1.map strip, st.2.2)
  have hcomm := hb.run_interpret_bind_comm_of_invariant
    (g1Oracle pk desc.e qBound jStar u rawC f m)
    (fun _ : Unit => realThresholdOracleIdx pk rawC f m)
    (fun _ => PMF.pure ()) rep
    (fun rem st => G1TblInv desc.modulus desc.e jStar qBound u rem st.2.1)
    (fun _ _ h => ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2⟩)
    (fun rem req st hinv => ⟨by
        have hst := congrArg (PMF.map fun p => ((), p.1, p.2))
          (realIdxGame_hit_step parties threshold desc u rawC f req st hinv)
        simp only [PMF.map_comp, Function.comp_def] at hst
        simpa only [PMF.pure_bind, PMF.pure_map, PMF.map, Function.comp_def] using hst,
      fun _ _ hsupp => (g1Oracle_support_inv (pk := pk) u rawC f m hinv hsupp).1⟩)
    (s := (false, [], [])) ⟨by simp, by simp, by simp, by simp⟩
  have hrun : (ProbOracleComp.runWith (g1Oracle pk desc.e qBound jStar u rawC f m)
        (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares))) (false, [], [])).map (fun x => (x.1, rep x.2)) =
      ProbOracleComp.runWith (realThresholdOracleIdx pk rawC f m)
        (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
          (pk, corruptedShares))) ([], []) := by
    have h1 := congrArg (PMF.map fun t => (t.2.1, t.2.2)) hcomm.1
    simp only [PMF.pure_bind, PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      ← ProbOracleComp.runWith_eq_run_interpret] at h1
    simpa only [PMF.map, Function.comp_def, List.map_nil, rep] using h1.trans (PMF.map_id _)
  unfold realIdxGame g1Game
  dsimp only [pk, m]
  rw [← hrun, PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rw [ProbOracleComp.runWith_eq_run_interpret] at hx
  have htbl := hcomm.2 x.1 x.2 hx
  have hlt : x.2.2.1.length < qBound := by have := htbl.1; omega
  dsimp only [Function.comp_def, rep]
  rw [PMF.map_bind]
  change (realHashLookupIdx desc.modulus x.1.1 (x.2.2.1.map strip)).bind _ = _
  rw [← g1HashLookup_to_realIdx (rsaEval_bijective_units desc) u (jStar := jStar) x.1.1
    x.2.2.1 hlt, PMF.bind_map]
  unfold g1Post
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
  rfl

private theorem g1Game_false_le_true (parties threshold qBound jStar : ℕ) (hq : 1 ≤ qBound)
    (desc : RSADesc) [NeZero desc.modulus] (u : (ZMod desc.modulus)ˣ)
    (A : ThresholdForger) (n : ℕ) (rawC : List ℕ) (f : Polynomial ℤ)
    (corruptedShares : List ThresholdKeyShare)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, corruptedShares))).IsQueryBounded (qBound - 1)) :
    (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares false) true ≤
      (g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares true) true := by
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let m := safePrimeM desc
  have hinv := hb.run_interpret_invariant
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f m req st)
    (fun rem st => G1TblInv desc.modulus desc.e jStar qBound u rem st.2.1 ∧
      (st.1 = true → ∃ msg ∈ st.2.2, ∃ r d, (msg, (jStar, r, d)) ∈ st.2.1))
    (fun r s hs => ⟨⟨by have := hs.1.1; omega, hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2⟩, hs.2⟩)
    (fun rem req s hs ans s' hsupp =>
      have hi := g1Oracle_support_inv (pk := pk) u rawC f m hs.1 hsupp
      ⟨hi.1, hi.2.2 hs.2⟩)
    (s := (false, [], [])) ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  unfold g1Game
  simp only [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_mono_support _ fun ⟨out, st'⟩ hmem => ?_
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  rcases hinv out st' hmem with ⟨htbl, hab⟩
  have hlt : st'.2.1.length < qBound := by have := htbl.1; omega
  unfold g1Post
  simp only [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_mono_support _ fun ⟨⟨idx, r, d⟩, tbl'⟩ hlk => ?_
  have hres := g1HashLookup_support_inv u hlt htbl.2.1 htbl.2.2.1 htbl.2.2.2 hlk
  cases hs1 : st'.1
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, PMF.pure_apply]
    cases thresholdVerifyWord pk (d : ZMod desc.modulus).val out.2 <;>
      cases st'.2.2.contains out.1 <;> cases decide (idx = jStar) <;> simp
  · rcases hab hs1 with ⟨msg, hm1, r0, d0, hm2⟩
    have hm2' := hres.2.2.2.2.2.1 _ hm2
    have hneq : (!st'.2.2.contains out.1 && decide (idx = jStar)) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have heq := hres.2.2.1 _ hres.2.2.2.2.1 _ hm2' (by simpa using hc.2)
      rw [heq] at hc
      simp [hm1] at hc
    simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.and_false, Bool.false_and]
    rw [Bool.and_assoc, hneq, Bool.and_false]

private noncomputable def simHashLookupPMF (sampleUnit : ℕ → ℕ → PMF ℕ)
    (n N e y qBound jStar : ℕ) (msg : List Bool) (table : List SimEntry) :
    PMF (SimLookupVal × List SimEntry) :=
  match table.find? fun entry => entry.msg == msg with
  | some entry => PMF.pure (entry.val, table)
  | none =>
    if qBound ≤ table.length then
      PMF.pure (⟨0, 1 % N, 1 % N⟩, table)
    else (sampleUnit n N).bind fun r0 =>
      let idx := table.length
      let r := unitOrOne N r0
      let rPow := powMod N r e
      let d := if idx == jStar then rPow * y % N else rPow
      let val : SimLookupVal := ⟨idx, r, d⟩
      PMF.pure (val, ⟨msg, val⟩ :: table)

private noncomputable def simThresholdHandlerPMF (sampleUnit : ℕ → ℕ → PMF ℕ)
    (ctx : SimOracleCtx) (req : Bool × List Bool) (st : SimOracleState) :
    PMF (List Bool × SimOracleState) :=
  if !(1 < ctx.pk.rsa.N) then PMF.pure ([], st)
  else match req.1 with
  | true => (simHashLookupPMF sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge
      ctx.qBound ctx.jStar req.2 st.table).bind fun res =>
      PMF.pure (encNat res.1.digest, ⟨st.aborted, res.2⟩)
  | false =>
    let (i, msg) := signReqDecoder.decode req.2
    if i < ctx.pk.parties then
      if st.aborted then PMF.pure ([], st)
      else (simHashLookupPMF sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge
          ctx.qBound ctx.jStar msg st.table).bind fun res =>
          if ctx.rawC.contains i then
            let sk : ThresholdKeyShare := ⟨i, findKeyShareVal ctx.simShares i⟩
            PMF.pure (encThresholdPartialSig (thresholdPartialSignWord ctx.pk sk res.1.digest),
              ⟨false, res.2⟩)
          else if res.1.idx == ctx.jStar then
            PMF.pure ([], ⟨true, res.2⟩)
          else
            let psig := thresholdSimPartialWord ctx.pk ctx.simShares res.1.digest res.1.rand i
            PMF.pure (encThresholdPartialSig psig, ⟨false, res.2⟩)
    else PMF.pure ([], st)

private noncomputable def simGamePMF (sampleUnit : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) : Game :=
  (ProbOracleComp.runWith (simThresholdHandlerPMF sampleUnit ctx) prog ⟨false, []⟩).bind fun x =>
    if x.2.aborted then PMF.pure false
    else (simHashLookupPMF sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge
      ctx.qBound ctx.jStar x.1.1 x.2.table).bind fun lk =>
      PMF.pure (thresholdVerifyWord ctx.pk lk.1.digest x.1.2 && lk.1.idx == ctx.jStar)

private noncomputable def idealUnitPMF (_ N : ℕ) : PMF ℕ :=
  if hN : 0 < N then
    have : NeZero N := ⟨hN.ne'⟩
    (PMF.uniformOfFintype (ZMod N)ˣ).map fun r : (ZMod N)ˣ => (r : ZMod N).val
  else PMF.pure 0

private noncomputable def realUnitPMF (k N : ℕ) : PMF ℕ :=
  ProbComp.eval (ProbComp.sampleModNat (k + (encNat N).length) N)

private theorem simHashLookup_eval_eq (n N e y qBound jStar : ℕ) (msg : List Bool)
    (table : List SimEntry) :
    ProbComp.eval (simHashLookup (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
      n N e y qBound jStar msg table) =
      simHashLookupPMF realUnitPMF n N e y qBound jStar msg table := by
  unfold simHashLookup simHashLookupPMF realUnitPMF
  cases table.find? fun entry => entry.msg == msg with
  | some _ => simp
  | none =>
    dsimp only
    by_cases hlen : qBound ≤ table.length
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      rw [ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]

private theorem simThresholdHandler_eval_eq (ctx : SimOracleCtx) (req : Bool × List Bool)
    (st : SimOracleState) :
    ProbComp.eval (simThresholdHandler
      (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) ctx req st) =
      simThresholdHandlerPMF realUnitPMF ctx req st := by
  unfold simThresholdHandler simThresholdHandlerPMF
  dsimp only
  by_cases hN : (!(1 < ctx.pk.rsa.N)) = true
  · simp [hN]
  · simp only [hN, Bool.false_eq_true, ↓reduceIte]
    cases req.1 with
    | true =>
      simp only [↓reduceIte, ProbComp.eval_bind, simHashLookup_eval_eq, ProbComp.eval_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi : (signReqDecoder.decode req.2).1 < ctx.pk.parties
      · simp only [hi, ↓reduceIte]
        cases hst : st.aborted
        · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
            simHashLookup_eval_eq]
          refine PMF.bind_congr_on_support _ _ _ fun res _ => ?_
          by_cases hc : ctx.rawC.contains (signReqDecoder.decode req.2).1
          · simp only [hc, ↓reduceIte, ProbComp.eval_pure]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            cases hidx : res.1.idx == ctx.jStar <;> simp [ProbComp.eval_pure]
        · simp
      · simp [hi]

private noncomputable def g1ToSimEntry {N : ℕ}
    (e : List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ)) : SimEntry :=
  ⟨e.1, ⟨e.2.1, (e.2.2.1 : ZMod N).val, (e.2.2.2 : ZMod N).val⟩⟩

private theorem g1HashLookup_to_idealSim {N e qBound jStar n : ℕ} [NeZero N] (hN : 0 < N)
    (u : (ZMod N)ˣ) (msg : List Bool)
    (tbl : List (List Bool × (ℕ × (ZMod N)ˣ × (ZMod N)ˣ))) (hlt : tbl.length < qBound) :
    (g1HashLookup N e qBound jStar u msg tbl).map
        (fun x => (⟨x.1.1, (x.1.2.1 : ZMod N).val, (x.1.2.2 : ZMod N).val⟩,
          x.2.map g1ToSimEntry)) =
      simHashLookupPMF idealUnitPMF n N e ((u ^ e : (ZMod N)ˣ) : ZMod N).val qBound jStar
        msg (tbl.map g1ToSimEntry) := by
  unfold g1HashLookup simHashLookupPMF
  rw [List.find?_map, show ((fun entry : SimEntry => entry.msg == msg) ∘ g1ToSimEntry) =
      (fun a => a.1 == msg) from rfl]
  cases tbl.find? fun a => a.1 == msg with
  | some ent => simp [g1ToSimEntry]
  | none =>
    simp only [List.length_map,
      ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h))]
    simp only [idealUnitPMF, hN, ↓reduceDIte, PMF.map_bind, PMF.pure_map, PMF.bind_map,
      Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hun : unitOrOne N (r : ZMod N).val = (r : ZMod N).val := unitOrOne_val_coe_unit r
    have hpow : powMod N (r : ZMod N).val e = ((r ^ e : (ZMod N)ˣ) : ZMod N).val :=
      powMod_units_val r
    cases hjd : tbl.length == jStar
    · simp [hun, hpow, g1ToSimEntry]
    · simp only [hun, hpow, ↓reduceIte, mul_pow]
      have hval : (((r ^ e : (ZMod N)ˣ) : ZMod N).val *
          ((u ^ e : (ZMod N)ˣ) : ZMod N).val) % N =
          (((r ^ e * u ^ e : (ZMod N)ˣ) : ZMod N).val) := by
        rw [← ZMod.val_natCast N (((r ^ e : (ZMod N)ˣ) : ZMod N).val *
          ((u ^ e : (ZMod N)ˣ) : ZMod N).val), Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        rfl
      rw [hval]
      simp only [List.map_cons, g1ToSimEntry]

private theorem g1Oracle_to_idealSim_step {parties threshold qBound jStar : ℕ}
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (u : (ZMod desc.modulus)ˣ) (n : ℕ) (rawC C' : List ℕ)
    (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties) (hlen : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)
    {rem : ℕ} (req : Bool × List Bool)
    (st₁ : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
      List (List Bool))
    (hinv : G1TblInv desc.modulus desc.e jStar qBound u (rem + 1) st₁.2.1) (hb1 : st₁.1 = false) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' rawShares
    let ctx : SimOracleCtx := ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val,
      n, qBound, rawC, simShares, jStar⟩
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let rep := fun s : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ × (ZMod desc.modulus)ˣ)) ×
        List (List Bool) => (⟨s.1, s.2.1.map g1ToSimEntry⟩ : SimOracleState)
    (g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₁).map
        (fun x => (if x.2.1 then [] else x.1, rep x.2)) =
      simThresholdHandlerPMF idealUnitPMF ctx req (rep st₁) := by
  intro pk simShares ctx f rep
  have hN0 : 0 < desc.modulus := by omega
  have hnotN1 : ¬ (!(1 < pk.rsa.N)) := by simp [pk]; omega
  have hlt : st₁.2.1.length < qBound := by have := hinv.1; omega
  unfold g1Oracle simThresholdHandlerPMF
  dsimp only [ctx]
  rw [ite_eq_right (fun h => False.elim (hnotN1 h))]
  cases req.1 with
  | true =>
    dsimp only [pk]
    simp only [PMF.map_bind, PMF.pure_map, hb1, Bool.false_eq_true, ↓reduceIte]
    change _ = (simHashLookupPMF idealUnitPMF n desc.modulus desc.e _ qBound jStar req.2
      (st₁.2.1.map g1ToSimEntry)).bind _
    rw [← g1HashLookup_to_idealSim hN0 u req.2 st₁.2.1 hlt, PMF.bind_map]
    simp only [Function.comp_def, rep, hb1]
  | false =>
    dsimp only
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, rep, hb1, Bool.false_eq_true, PMF.map_bind, PMF.pure_map]
      change _ = (simHashLookupPMF idealUnitPMF n desc.modulus desc.e _ qBound jStar
        (signReqDecoder.decode req.2).2 (st₁.2.1.map g1ToSimEntry)).bind _
      rw [← g1HashLookup_to_idealSim hN0 u (signReqDecoder.decode req.2).2 st₁.2.1 hlt,
        PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨idx, r, d⟩, tbl'⟩ hx => ?_
      simp only [Function.comp_def]
      have hd_eq := (g1HashLookup_support_inv u hlt hinv.2.1 hinv.2.2.1 hinv.2.2.2 hx).2.2.2.2.2.2
      dsimp only at hd_eq
      by_cases hc : rawC.contains (signReqDecoder.decode req.2).1
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and,
          Bool.false_or]
        congr 2
        congr 1
        rw [w.m_eq]
        exact partialSignWord_eq_of_modEq w pk rfl rfl (signReqDecoder.decode req.2).1
          ((Int.mod_modEq _ _).trans (findKeyShareVal_mem_simSharesOf w C' hC'_nodup hC'_lt hlen
            rawShares hrs (hsub _ (List.contains_iff_mem.mp hc))).symm) d
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false,
          Bool.true_and]
        by_cases hidx : idx = jStar
        · simp [hidx]
        · have hbeq : (idx == jStar) = false := beq_false_of_ne hidx
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          congr 2
          congr 1
          rw [w.m_eq]
          exact (simPartialWord_eq_partialSignWord w pk rfl rfl C' hC'_nodup hC'_lt hlen
            rawShares hrs r d (by simp [hd_eq, hbeq]) _).symm
    · simp [hi, rep, hb1]

private theorem simThresholdHandler_preserves_bad (N : ℕ) (hN : 1 < N) (ctx : SimOracleCtx)
    (hctxN : ctx.pk.rsa.N = N) (req : Bool × List Bool) (st₂ : SimOracleState)
    (hs : st₂.aborted = true) (x : List Bool × SimOracleState)
    (hx : x ∈ (simThresholdHandlerPMF idealUnitPMF ctx req st₂).support) :
    x.2.aborted = true := by
  have hnotN1 : (!decide (1 < ctx.pk.rsa.N)) = false := by simp [hctxN, hN]
  unfold simThresholdHandlerPMF at hx
  simp only [hnotN1, Bool.false_eq_true, ↓reduceIte] at hx
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, _, rfl⟩
    exact hs
  | false =>
    simp only [hq1] at hx
    split_ifs at hx <;>
      (simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
       subst hx
       exact hs)

private theorem g1Oracle_preserves_bad (pk : ThresholdRSAPublicKey) [NeZero pk.rsa.N]
    (e qBound jStar : ℕ) (u : (ZMod pk.rsa.N)ˣ) (rawC : List ℕ) (f : Polynomial ℤ) (m : ℕ)
    (req : Bool × List Bool)
    (st₁ : Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))
    (hs : st₁.1 = true)
    (x : List Bool × Bool × List (List Bool × (ℕ × (ZMod pk.rsa.N)ˣ × (ZMod pk.rsa.N)ˣ)) ×
      List (List Bool))
    (hx : x ∈ (g1Oracle pk e qBound jStar u rawC f m req st₁).support) :
    x.2.1 = true := by
  unfold g1Oracle at hx
  cases hq1 : req.1 with
  | true =>
    simp only [hq1, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, _, rfl⟩; exact hs
  | false =>
    simp only [hq1] at hx
    by_cases hi : (signReqDecoder.decode req.2).1 < pk.parties
    · simp only [hi, ↓reduceIte, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, _, rfl⟩; simp [hs]
    · simp only [hi, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact hs

private theorem g1Game_true_eq_simGame_ideal (parties threshold qBound jStar : ℕ) (hq : 1 ≤ qBound)
    {desc : RSADesc} (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (u : (ZMod desc.modulus)ˣ) (A : ThresholdForger) (n : ℕ)
    (rawC C' : List ℕ) (hC'_nodup : C'.Nodup) (hC'_lt : ∀ c ∈ C', c < parties)
    (hlen : C'.length = threshold - 1) (hsub : ∀ c ∈ rawC, c ∈ C')
    (rawShares : List ℕ) (hrs : rawShares.length = threshold - 1)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩,
        rawC.map fun c => ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩))).IsQueryBounded
      (qBound - 1)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' rawShares
    let ctx : SimOracleCtx := ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val,
      n, qBound, rawC, simShares, jStar⟩
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hlen rawShares hrs
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let input := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)
    g1Game parties threshold qBound jStar desc u A n rawC f corruptedShares true =
      simGamePMF idealUnitPMF ctx (A.forge n input) := by
  intro pk simShares ctx f corruptedShares input
  have hN0 : 0 < desc.modulus := by omega
  let rep := fun st : Bool × List (List Bool × (ℕ × (ZMod desc.modulus)ˣ ×
      (ZMod desc.modulus)ˣ)) × List (List Bool) =>
    (⟨st.1, st.2.1.map g1ToSimEntry⟩ : SimOracleState)
  refine ProbOracleComp.runWith_bisim_bind
    (fun req st => g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st)
    (simThresholdHandlerPMF idealUnitPMF ctx)
    (fun rem st₁ st₂ => st₁.1 = st₂.aborted ∧ (st₁.1 = false →
      G1TblInv desc.modulus desc.e jStar qBound u rem st₁.2.1 ∧
        st₂.table = st₁.2.1.map g1ToSimEntry))
    (fun r s₁ s₂ ⟨h1, h2⟩ => ⟨h1, fun hf => ⟨⟨by have := (h2 hf).1.1; omega,
      (h2 hf).1.2.1, (h2 hf).1.2.2.1, (h2 hf).1.2.2.2⟩, (h2 hf).2⟩⟩)
    Prod.fst SimOracleState.aborted (fun _ _ _ h => h.1)
    (g1Oracle_preserves_bad pk desc.e qBound jStar u rawC f _)
    (fun req st₂ hs x hx =>
      simThresholdHandler_preserves_bad desc.modulus hN1 ctx rfl req st₂ hs x hx)
    (fun rem req st₁ st₂ ⟨hst12, hinv⟩ hb1 _ => by
      rcases hinv hb1 with ⟨htbl, hrep⟩
      have hst2_eq : st₂ = rep st₁ := by
        cases st₂
        exact SimOracleState.mk.injEq .. |>.mpr ⟨hst12.symm, hrep⟩
      refine ⟨(g1Oracle pk desc.e qBound jStar u rawC f (safePrimeM desc) req st₁).map
          (fun x => (x, (if x.2.1 then [] else x.1, rep x.2))),
        by rw [PMF.map_comp]; exact PMF.map_id _,
        by
          rw [hst2_eq]
          simpa only [PMF.map_comp, Function.comp_def, rep] using
            g1Oracle_to_idealSim_step w hN1 u n rawC C' hC'_nodup hC'_lt hlen hsub rawShares hrs
              req st₁ htbl hb1,
        fun a₁ s₁' a₂ s₂' hx => by
          rw [PMF.support_map] at hx
          rcases hx with ⟨y, hy, heq⟩
          obtain ⟨rfl, hy2⟩ := Prod.mk.inj heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hy2
          subst h1 h2
          have hst := g1Oracle_support_inv (pk := pk) u rawC f (safePrimeM desc) htbl hy
          exact ⟨⟨rfl, fun _ => ⟨hst.1, rfl⟩⟩, fun h => by simp [h]⟩⟩)
    (k₁ := fun p => g1Post parties threshold qBound jStar desc u true p.1 p.2)
    (k₂ := fun x => if x.2.aborted then PMF.pure false else
      (simHashLookupPMF idealUnitPMF n desc.modulus desc.e
        ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val qBound jStar x.1.1
        x.2.table).bind fun lk =>
        PMF.pure (thresholdVerifyWord pk lk.1.digest x.1.2 && lk.1.idx == jStar))
    (err := PMF.pure false)
    (fun out st₁ h => by
      simp only [g1Post, h, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_and]
      exact PMF.bind_const _ _)
    (fun _ _ h => by simp [h])
    (fun out st₁ st₂ ⟨_, hinv⟩ hb1 hb2 => by
      rcases hinv hb1 with ⟨htbl, hrep⟩
      simp only [g1Post, hb1, ↓reduceIte, Bool.not_false, Bool.and_true, hb2, Bool.false_eq_true]
      rw [hrep, ← g1HashLookup_to_idealSim hN0 u out.1 st₁.2.1 (by have := htbl.1; omega),
        PMF.bind_map]
      rfl)
    hb ⟨rfl, fun _ => ⟨⟨by simp, by simp, by simp, by simp⟩, rfl⟩⟩

private theorem simHashLookupPMF_closeTo (u₁ u₂ : ℕ → ℕ → PMF ℕ)
    {n N e y qBound jStar : ℕ} {msg : List Bool} {tbl : List SimEntry} {ε : ℝ≥0∞}
    (hs : CloseTo (u₁ n N) (u₂ n N) ε) :
    CloseTo (simHashLookupPMF u₁ n N e y qBound jStar msg tbl)
      (simHashLookupPMF u₂ n N e y qBound jStar msg tbl) ε := by
  unfold simHashLookupPMF
  cases tbl.find? fun entry => entry.msg == msg with
  | some entry => exact (CloseTo.refl _).mono bot_le
  | none =>
    split_ifs
    · exact (CloseTo.refl _).mono bot_le
    · exact CloseTo.bind_left hs _

private theorem simThresholdHandlerPMF_closeTo (u₁ u₂ : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx)
    (req : Bool × List Bool) (st : SimOracleState) {ε : ℝ≥0∞}
    (hs : CloseTo (u₁ ctx.secParam ctx.pk.rsa.N) (u₂ ctx.secParam ctx.pk.rsa.N) ε) :
    CloseTo (simThresholdHandlerPMF u₁ ctx req st)
      (simThresholdHandlerPMF u₂ ctx req st) ε := by
  unfold simThresholdHandlerPMF
  by_cases hN : (!(1 < ctx.pk.rsa.N)) = true
  · simp only [hN, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le
  · simp only [hN, Bool.false_eq_true, ↓reduceIte]
    cases req.1 with
    | true =>
      exact CloseTo.bind_left (simHashLookupPMF_closeTo u₁ u₂ hs) _
    | false =>
      dsimp only
      by_cases hi : (signReqDecoder.decode req.2).1 < ctx.pk.parties
      · simp only [hi, ↓reduceIte]
        cases hst : st.aborted
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact CloseTo.bind_left (simHashLookupPMF_closeTo u₁ u₂ hs) _
        · simp only [↓reduceIte]
          exact (CloseTo.refl _).mono bot_le
      · simp only [hi, ↓reduceIte]
        exact (CloseTo.refl _).mono bot_le

private theorem simGamePMF_map_unitOrOne (sampleUnit : ℕ → ℕ → PMF ℕ) (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) :
    simGamePMF (fun k N => (sampleUnit k N).map (unitOrOne N)) ctx prog =
      simGamePMF sampleUnit ctx prog := by
  have hlk : ∀ msg tbl,
      simHashLookupPMF (fun k N => (sampleUnit k N).map (unitOrOne N)) ctx.secParam ctx.pk.rsa.N
          ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar msg tbl =
        simHashLookupPMF sampleUnit ctx.secParam ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge
          ctx.qBound ctx.jStar msg tbl := fun msg tbl => by
    unfold simHashLookupPMF
    cases tbl.find? fun entry => entry.msg == msg
    · dsimp only
      by_cases hlen : ctx.qBound ≤ tbl.length
      · simp [hlen]
      · simp only [hlen, ↓reduceIte, PMF.bind_map, Function.comp_def]
        exact PMF.bind_congr_on_support _ _ _ fun r0 _ => by
          simp [show unitOrOne ctx.pk.rsa.N (unitOrOne ctx.pk.rsa.N r0) =
              unitOrOne ctx.pk.rsa.N r0 from ite_eq_left (coprime_unitOrOne _ r0)]
    · rfl
  have hhand : simThresholdHandlerPMF (fun k N => (sampleUnit k N).map (unitOrOne N)) ctx =
      simThresholdHandlerPMF sampleUnit ctx := by
    funext req st
    unfold simThresholdHandlerPMF
    by_cases hN : !(1 < ctx.pk.rsa.N)
    · simp [hN]
    · simp only [hN, Bool.false_eq_true, ↓reduceIte]
      cases req.1 with
      | true => simp only [hlk]
      | false =>
        dsimp only
        split_ifs <;> simp [hlk]
  unfold simGamePMF
  rw [hhand]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  split_ifs <;> simp [hlk]

private theorem simGame_ideal_le_sample {n qBound : ℕ} (hq : 1 ≤ qBound) {desc : RSADesc}
    (hps : n ≤ desc.p.size) (hqs : n ≤ desc.q.size) (hN : 0 < desc.modulus)
    (ctx : SimOracleCtx) (hctxN : ctx.pk.rsa.N = desc.modulus) (hctxn : ctx.secParam = n)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig))
    (hb : prog.IsQueryBounded (qBound - 1)) :
    (simGamePMF idealUnitPMF ctx prog) true ≤
      (simGamePMF realUnitPMF ctx prog) true + ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have : NeZero desc.modulus := ⟨hN.ne'⟩
  let realUnitOrOne : ℕ → ℕ → PMF ℕ := fun k N => (realUnitPMF k N).map (unitOrOne N)
  have hunit : CloseTo (idealUnitPMF ctx.secParam ctx.pk.rsa.N)
      (realUnitOrOne ctx.secParam ctx.pk.rsa.N) ((5 : ℝ≥0∞) / 2 ^ n) := by
    rw [hctxn, hctxN]
    unfold idealUnitPMF realUnitOrOne realUnitPMF
    simp only [hN, ↓reduceDIte]
    have hcl := (closeTo_sampleModNat_unitOrOne desc.hp desc.hq desc.hpq hps hqs).symm
    have hcoe : ((((5 : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) = (5 : ℝ≥0∞) / 2 ^ n := by
      rw [ENNReal.coe_div (pow_ne_zero n (by norm_num))]
      simp
    exact hcoe ▸ hcl
  have hrun : CloseTo (ProbOracleComp.runWith (simThresholdHandlerPMF idealUnitPMF ctx) prog
        ⟨false, []⟩)
      (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitOrOne ctx) prog ⟨false, []⟩)
      (((qBound - 1 : ℕ) : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n)) := by
    refine OracleComp.IsCostBounded.closeTo_runWith hb (fun q st => ?_)
      (⟨false, []⟩ : SimOracleState)
    rcases q with m | req
    · simp only [Sum.elim_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    · simp only [Sum.elim_inr, Nat.cast_one, one_mul]
      exact simThresholdHandlerPMF_closeTo idealUnitPMF realUnitOrOne ctx req st hunit
  have hpost : ∀ x ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitOrOne ctx) prog
        ⟨false, []⟩).support,
      CloseTo
        (if x.2.aborted then PMF.pure false else (simHashLookupPMF idealUnitPMF ctx.secParam
          ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar x.1.1 x.2.table).bind
          fun lk => PMF.pure (thresholdVerifyWord ctx.pk lk.1.digest x.1.2 &&
            (lk.1.idx == ctx.jStar)))
        (if x.2.aborted then PMF.pure false else (simHashLookupPMF realUnitOrOne ctx.secParam
          ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar x.1.1 x.2.table).bind
          fun lk => PMF.pure (thresholdVerifyWord ctx.pk lk.1.digest x.1.2 &&
            (lk.1.idx == ctx.jStar)))
        ((5 : ℝ≥0∞) / 2 ^ n) := by
    intro x _
    split_ifs
    · exact (CloseTo.refl _).mono bot_le
    · exact CloseTo.bind_left (simHashLookupPMF_closeTo idealUnitPMF realUnitOrOne hunit) _
  have hgame : CloseTo (simGamePMF idealUnitPMF ctx prog)
      (simGamePMF realUnitOrOne ctx prog) (((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    refine (hrun.bind hpost).mono ?_
    have hqb : ((qBound - 1 : ℕ) : ℝ≥0∞) + 1 = qBound := by exact_mod_cast Nat.sub_add_cancel hq
    have hsum : ((qBound - 1 : ℕ) : ℝ≥0∞) * ((5 : ℝ≥0∞) / 2 ^ n) + (5 : ℝ≥0∞) / 2 ^ n =
        (((qBound - 1 : ℕ) : ℝ≥0∞) + 1) * ((5 : ℝ≥0∞) / 2 ^ n) := by
      rw [add_mul, one_mul]
    rw [hsum, hqb, Nat.cast_mul, mul_div_assoc]
    rfl
  rw [simGamePMF_map_unitOrOne] at hgame
  simpa using hgame {true}

private def SimTableInv (N e y qBound jStar : ℕ) (rem : ℕ) (st : SimOracleState) : Prop :=
  st.table.length + rem ≤ qBound - 1 ∧
  ∀ ent ∈ st.table, ent.val.idx < qBound ∧ ent.val.rand < N ∧ ent.val.rand.Coprime N ∧
    ent.val.digest = if ent.val.idx == jStar then powMod N ent.val.rand e * y % N
      else powMod N ent.val.rand e

private theorem simHashLookupPMF_real_inv {n N e y qBound jStar : ℕ} (hN : 1 < N)
    {msg : List Bool} {tbl : List SimEntry} (hlt : tbl.length < qBound)
    (hall : ∀ ent ∈ tbl, ent.val.idx < qBound ∧ ent.val.rand < N ∧ ent.val.rand.Coprime N ∧
      ent.val.digest = if ent.val.idx == jStar then powMod N ent.val.rand e * y % N
        else powMod N ent.val.rand e)
    {res : SimLookupVal} {tbl' : List SimEntry}
    (hsupp : (res, tbl') ∈ (simHashLookupPMF realUnitPMF n N e y qBound jStar msg tbl).support) :
    res.idx < qBound ∧ res.rand < N ∧ res.rand.Coprime N ∧
      res.digest = (if res.idx == jStar then powMod N res.rand e * y % N
        else powMod N res.rand e) ∧
      tbl'.length ≤ tbl.length + 1 ∧
      ∀ ent ∈ tbl', ent.val.idx < qBound ∧ ent.val.rand < N ∧ ent.val.rand.Coprime N ∧
        ent.val.digest =
          if ent.val.idx == jStar then powMod N ent.val.rand e * y % N
          else powMod N ent.val.rand e := by
  unfold simHashLookupPMF realUnitPMF at hsupp
  split at hsupp
  · next ent he =>
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
    rcases hsupp with ⟨rfl, rfl⟩
    have hs := hall ent (List.mem_of_find?_eq_some he)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, by omega, hall⟩
  · rw [ite_eq_right (fun h => False.elim ((by omega : ¬ qBound ≤ tbl.length) h)),
      PMF.support_bind] at hsupp
    rcases Set.mem_iUnion₂.mp hsupp with ⟨r0, hr0, hsupp'⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hsupp'
    rcases hsupp' with ⟨rfl, rfl⟩
    have hr0_lt : r0 < N := ProbComp.lt_of_mem_support_sampleModNat (by omega) hr0
    have hr_lt := unitOrOne_lt hN hr0_lt
    have hr_cop := coprime_unitOrOne N r0
    refine ⟨by dsimp only; omega, hr_lt, hr_cop, rfl, by simp, fun ent hent => ?_⟩
    rcases List.mem_cons.mp hent with rfl | h0
    · exact ⟨by dsimp only; omega, hr_lt, hr_cop, rfl⟩
    · exact hall ent h0

private theorem simThresholdHandler_real_inv (ctx : SimOracleCtx) (hN : 1 < ctx.pk.rsa.N) :
    ∀ {program : FunctionOracleComp Bool (List Bool × ThresholdRSASig)} {rem : ℕ},
      rem ≤ ctx.qBound - 1 → program.IsQueryBounded rem →
      ∀ a s', (a, s') ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx)
          program ⟨false, []⟩).support →
        SimTableInv ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar 0 s' := by
  have hstep : ∀ rem req s,
      SimTableInv ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar (rem + 1) s →
      ∀ ans s', (ans, s') ∈ (simThresholdHandlerPMF realUnitPMF ctx req s).support →
      SimTableInv ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar rem s' := by
    intro rem req s hs ans s' hsupp
    have hpure : ∀ w, (ans, s') ∈ (PMF.pure (w, s)).support →
        SimTableInv ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar rem s' := by
      intro w hw
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hw
      rcases hw with ⟨_, rfl⟩
      exact ⟨by have := hs.1; omega, hs.2⟩
    unfold simThresholdHandlerPMF at hsupp
    simp only [hN, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsupp
    cases hq1 : req.1 with
    | true =>
      simp only [hq1, PMF.support_bind] at hsupp
      rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, rfl⟩
      have hi := simHashLookupPMF_real_inv hN (by have := hs.1; omega) hs.2 hlk
      exact ⟨by dsimp only; have := hs.1; have := hi.2.2.2.2.1; omega, hi.2.2.2.2.2⟩
    | false =>
      simp only [hq1] at hsupp
      by_cases hi_lt : (signReqDecoder.decode req.2).1 < ctx.pk.parties
      · simp only [hi_lt, ↓reduceIte] at hsupp
        by_cases hs1 : s.aborted
        · simp only [hs1, ↓reduceIte] at hsupp
          exact hpure [] hsupp
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, PMF.support_bind] at hsupp
          rcases Set.mem_iUnion₂.mp hsupp with ⟨⟨res, tbl'⟩, hlk, hmem'⟩
          have hi := simHashLookupPMF_real_inv hN (by have := hs.1; omega) hs.2 hlk
          have hlen : tbl'.length + rem ≤ ctx.qBound - 1 := by
            have := hs.1
            have := hi.2.2.2.2.1
            omega
          split_ifs at hmem' <;>
            (simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
             rcases hmem' with ⟨_, rfl⟩
             exact ⟨hlen, hi.2.2.2.2.2⟩)
      · simp only [hi_lt, ↓reduceIte] at hsupp
        exact hpure [] hsupp
  intro program rem hrem hb a s' hsupp
  rw [ProbOracleComp.runWith_eq_run_interpret] at hsupp
  exact hb.run_interpret_invariant (simThresholdHandlerPMF realUnitPMF ctx)
    (SimTableInv ctx.pk.rsa.N ctx.pk.rsa.e ctx.challenge ctx.qBound ctx.jStar)
    (fun r s hs => ⟨by have := hs.1; omega, hs.2⟩) hstep
    (s := ⟨false, []⟩) ⟨by simpa, by simp⟩ a s' hsupp

private theorem verify_unit_inversion {desc : RSADesc} [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (he : 0 < desc.e) (rStar : ℕ) (hr_lt : rStar < desc.modulus)
    (hcop : rStar.Coprime desc.modulus) (u : (ZMod desc.modulus)ˣ)
    {dStar : ℕ} (hd : dStar = powMod desc.modulus rStar desc.e *
      ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val % desc.modulus)
    {par thr : ℕ} {sig : ThresholdRSASig}
    (hver : thresholdVerifyWord ⟨desc.publicKey, par, thr⟩ dStar sig = true) :
    (⟨sig.value * BinaryGcd.modInv rStar desc.modulus % desc.modulus,
      Nat.mod_lt _ (by omega)⟩ : Fin desc.modulus) = desc.unitResidue u := by
  have hN0 : desc.modulus ≠ 0 := by omega
  unfold thresholdVerifyWord rsaEval at hver
  simp only [decide_eq_true_eq] at hver
  rcases hver with ⟨_, hsig_lt, hsig_pow⟩
  let u_r : (ZMod desc.modulus)ˣ := ZMod.unitOfCoprime rStar hcop
  have hur_val : (u_r : ZMod desc.modulus).val = rStar := by
    change ((ZMod.unitOfCoprime rStar hcop : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val = rStar
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
  have hd_lt : dStar < desc.modulus := by rw [hd]; exact Nat.mod_lt _ (by omega)
  have hd_cast : (dStar : ZMod desc.modulus) =
      (((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
    have hpow_r : powMod desc.modulus rStar desc.e =
        ((u_r ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val := by
      rw [← hur_val]
      exact powMod_units_val u_r
    rw [hd, hpow_r, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← Units.val_mul, mul_pow]
  have hpow_zmod : (sig.value : ZMod desc.modulus) ^ desc.e =
      (((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus) := by
    have h1 : ((sig.value ^ desc.e % desc.modulus : ℕ) : ZMod desc.modulus) =
        ((dStar % desc.modulus : ℕ) : ZMod desc.modulus) := congrArg Nat.cast hsig_pow
    simpa [Nat.mod_eq_of_lt hd_lt, hd_cast] using h1
  have hu_sig : IsUnit (sig.value : ZMod desc.modulus) := by
    refine isUnit_iff_exists_inv.mpr ⟨(sig.value : ZMod desc.modulus) ^ (desc.e - 1) *
      ((((u_r * u) ^ desc.e : (ZMod desc.modulus)ˣ)⁻¹ : (ZMod desc.modulus)ˣ) :
        ZMod desc.modulus), ?_⟩
    rw [← mul_assoc, mul_pow_sub_one he.ne' _, hpow_zmod, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  let uSig : (ZMod desc.modulus)ˣ := hu_sig.unit
  have huSig_eq : uSig = u_r * u := (rsaEval_bijective_units desc).injective (by
    ext
    simpa [uSig, Units.val_pow_eq_pow_val] using hpow_zmod)
  have hinv_r : BinaryGcd.modInv rStar desc.modulus =
      ((u_r⁻¹ : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val :=
    BinaryGcd.modInv_eq_zmod_inv_val (by omega) hcop
  have huSig_val : (uSig : ZMod desc.modulus).val = sig.value := by
    change (sig.value : ZMod desc.modulus).val = sig.value
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsig_lt]
  apply Fin.ext
  dsimp only [RSADesc.unitResidue]
  rw [hinv_r, ← huSig_val, ← ZMod.val_natCast desc.modulus, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← Units.val_mul, huSig_eq, mul_right_comm, mul_inv_cancel, one_mul]

private noncomputable def unitInvAfterRawShares (parties threshold qC qD : ℕ) (desc : RSADesc)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ) (rawShares : List ℕ)
    (u : (ZMod desc.modulus)ˣ) : Game :=
  let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
  let simShares : List ThresholdKeyShare := simSharesOf C' rawShares
  let corruptedShares : List ThresholdKeyShare := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
  let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (pk, corruptedShares)
  let qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
  let yFin := desc.publicKey.eval (desc.unitResidue u)
  (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
    let ctx : SimOracleCtx := ⟨pk, yFin.val, n, qBound, rawC, simShares, jStar⟩
    ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N)
          ctx))
      (A.forge n forgeInput)).run ⟨false, []⟩).eval.bind fun x =>
      if x.2.aborted then PMF.pure (decide (⟨0, yFin.pos⟩ = desc.unitResidue u))
      else (ProbComp.eval (simHashLookup
          (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) n desc.modulus desc.e
          yFin.val qBound jStar x.1.1 x.2.table)).bind fun lk =>
        if thresholdVerifyWord pk lk.1.digest x.1.2 && lk.1.idx == jStar then
          PMF.pure (decide (⟨x.1.2.value * BinaryGcd.modInv lk.1.rand desc.modulus % desc.modulus,
            Nat.mod_lt _ yFin.pos⟩ = desc.unitResidue u))
        else PMF.pure (decide (⟨0, yFin.pos⟩ = desc.unitResidue u))

private theorem simGamePMF_eval_runWith (ctx : SimOracleCtx)
    (prog : FunctionOracleComp Bool (List Bool × ThresholdRSASig)) :
    ((OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (simThresholdHandler (fun k N => ProbComp.sampleModNat (k + (encNat N).length) N) ctx))
        prog).run ⟨false, []⟩).eval =
      ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx) prog ⟨false, []⟩ := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  congr 1
  funext req st
  exact simThresholdHandler_eval_eq ctx req st

private theorem simGame_real_le_unitInversion (parties threshold qC qD : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (hN1 : 1 < desc.modulus) (he : 0 < desc.e)
    (A : ThresholdForger) (n : ℕ) (rawC C' : List ℕ) (rawShares : List ℕ)
    (u : (ZMod desc.modulus)ˣ)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩, rawC.map fun c =>
        ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩))).IsQueryBounded
      (qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (⟨desc.publicKey, parties, threshold⟩, rawC.map fun c =>
          ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩)).length + 2) ^ qD)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares : List ThresholdKeyShare := simSharesOf C' rawShares
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)
    let qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
    let yVal := ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
    ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      simGamePMF realUnitPMF ⟨pk, yVal, n, qBound, rawC, simShares, jStar⟩
        (A.forge n forgeInput)) true ≤
      (unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true := by
  intro pk simShares corruptedShares forgeInput qBound yVal
  have hyFin : (desc.publicKey.eval (desc.unitResidue u)).val = yVal := by
    dsimp only [RSAPublicKey.eval, RSADesc.publicKey, rsaEval, RSADesc.unitResidue, yVal]
    rw [← ZMod.val_natCast desc.modulus _, Nat.cast_pow, ZMod.natCast_zmod_val,
      ← Units.val_pow_eq_pow_val]
  unfold unitInvAfterRawShares
  dsimp only
  rw [hyFin]
  simp only [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_mono_support _ fun jStar _ => ?_
  set ctx : SimOracleCtx := ⟨pk, yVal, n, qBound, rawC, simShares, jStar⟩
  have hinv := simThresholdHandler_real_inv ctx hN1 (by dsimp only [ctx, qBound]; exact le_rfl) hb
  unfold simGamePMF
  rw [← simGamePMF_eval_runWith ctx (A.forge n forgeInput)]
  simp only [PMF.bind_apply]
  refine Probability.PMF.tsum_mul_mono_support _ fun ⟨out, st⟩ hmem => ?_
  have hmem' : (out, st) ∈ (ProbOracleComp.runWith (simThresholdHandlerPMF realUnitPMF ctx)
      (A.forge n forgeInput) ⟨false, []⟩).support := by
    rwa [simGamePMF_eval_runWith ctx (A.forge n forgeInput)] at hmem
  have hst := hinv out st hmem'
  cases hst1 : st.aborted
  · simp only [Bool.false_eq_true, ↓reduceIte, simHashLookup_eval_eq, PMF.bind_apply]
    refine Probability.PMF.tsum_mul_mono_support _ fun ⟨lk, tbl'⟩ hlk => ?_
    have hq1 : 1 ≤ ctx.qBound := by dsimp only [ctx, qBound]; omega
    have hlk' := simHashLookupPMF_real_inv hN1 (by have := hst.1; omega) hst.2 hlk
    cases hvis : thresholdVerifyWord pk lk.digest out.2 && (lk.idx == jStar)
    · simp
    · simp only [↓reduceIte, PMF.pure_apply]
      have hidx : lk.idx = jStar := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hvis
        exact hvis.2
      have hdStar : lk.digest = powMod desc.modulus lk.rand desc.e * yVal % desc.modulus := by
        simpa [ctx, hidx] using hlk'.2.2.2.1
      have hva :
          thresholdVerifyWord ⟨desc.publicKey, parties, threshold⟩ lk.digest out.2 = true := by
        simp only [Bool.and_eq_true] at hvis
        exact hvis.1
      rw [verify_unit_inversion hN1 he lk.rand hlk'.2.1 hlk'.2.2.1 u hdStar hva]
      simp
  · simp

private theorem forgeInput_len_of_rawShares {parties threshold keyBound : ℕ}
    {desc : RSADesc} (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    {rawC C' : List ℕ} (hC_lt : ∀ c ∈ rawC, c < parties) (hC_len : rawC.length < threshold)
    {rawShares : List ℕ} (hrs : ∀ r ∈ rawShares, r < desc.modulus / 4) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares : List ThresholdKeyShare := simSharesOf C' rawShares
    let corruptedShares : List ThresholdKeyShare :=
      rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare) (pk, corruptedShares)).length ≤
      threshForgeInputBound parties threshold keyBound := by
  intro pk simShares corruptedShares
  refine forgeInput_length_le pk corruptedShares keyBound parties threshold hkey rfl rfl
    (by simp [corruptedShares]; omega) fun s hs => ?_
  simp only [corruptedShares, List.mem_map] at hs
  rcases hs with ⟨c, hc, rfl⟩
  refine ⟨hC_lt c hc, ?_, ?_⟩
  · unfold findKeyShareVal
    cases hfnd : simShares.find? fun x => x.index == c with
    | none => simp
    | some sh =>
      have hm := List.mem_of_find?_eq_some hfnd
      simp only [simShares, simSharesOf, List.mem_map] at hm
      rcases hm with ⟨⟨_, _⟩, _, rfl⟩
      exact Int.natCast_nonneg _
  · unfold findKeyShareVal
    cases hfnd : simShares.find? fun x => x.index == c with
    | none => simp
    | some sh =>
      have hm := List.mem_of_find?_eq_some hfnd
      simp only [simShares, simSharesOf, List.mem_map] at hm
      rcases hm with ⟨⟨_, b⟩, hab, rfl⟩
      exact le_of_lt (lt_of_lt_of_le (hrs b (List.of_mem_zip hab).2) (Nat.div_le_self _ _))

private theorem realIdxGame_le_unitInv_rawShares (parties threshold qC qD n : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (hN1 : 1 < desc.modulus) (hps : n ≤ desc.p.size) (hqs : n ≤ desc.q.size) (he : 0 < desc.e)
    (A : ThresholdForger) (rawC C' : List ℕ) (hC'_nodup : C'.Nodup)
    (hC'_lt : ∀ c ∈ C', c < parties) (hC'_len : C'.length = threshold - 1)
    (hsub : ∀ c ∈ rawC, c ∈ C') (rawShares : List ℕ)
    (hrs_len : rawShares.length = threshold - 1)
    (hb : (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (⟨desc.publicKey, parties, threshold⟩,
        rawC.map fun c =>
          ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩))).IsQueryBounded
      (qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
        (⟨desc.publicKey, parties, threshold⟩,
          rawC.map fun c =>
            ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩)).length + 2) ^ qD)) :
    let pk : ThresholdRSAPublicKey := ⟨desc.publicKey, parties, threshold⟩
    let simShares := simSharesOf C' rawShares
    let corruptedShares := rawC.map fun c => ⟨c, findKeyShareVal simShares c⟩
    let qBound := qC * (n + (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
      (pk, corruptedShares)).length + 2) ^ qD + 1
    let f := shamirPolyOf w C' hC'_nodup hC'_lt hC'_len rawShares hrs_len
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
      (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
        (realIdxGame parties threshold desc A n rawC f corruptedShares).map
          fun x => x.1 && decide (x.2 = jStar)) true ≤
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
        unitInvAfterRawShares parties threshold qC qD desc A n rawC C' rawShares u) true +
      ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro pk simShares corruptedShares qBound f
  have hqBound1 : 1 ≤ qBound := by omega
  simp only [PMF.bind_apply]
  conv_rhs => rw [← one_mul (∑' u, _), ← Probability.PMF.tsum_mul_affine _ _ 1]
  refine Probability.PMF.tsum_mul_mono_support _ fun u _ => ?_
  rw [one_mul]
  have hj_le : ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
      (realIdxGame parties threshold desc A n rawC f corruptedShares).map
        fun x => x.1 && decide (x.2 = jStar)) true ≤
      ((ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
        simGamePMF realUnitPMF ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) :
          ZMod desc.modulus).val, n, qBound, rawC, simShares, jStar⟩
          (A.forge n (encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
            (pk, corruptedShares)))) true + ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    simp only [PMF.bind_apply]
    conv_rhs => rw [← one_mul (∑' jStar, _), ← Probability.PMF.tsum_mul_affine _ _ 1]
    refine Probability.PMF.tsum_mul_mono_support _ fun jStar _ => ?_
    rw [one_mul, realIdxGame_hit_eq_g1Game parties threshold qBound jStar hqBound1 desc u A n
      rawC f corruptedShares hb]
    refine (g1Game_false_le_true parties threshold qBound jStar hqBound1 desc u A n rawC
      f corruptedShares hb).trans ?_
    rw [g1Game_true_eq_simGame_ideal parties threshold qBound jStar hqBound1 w hN1 u A n
      rawC C' hC'_nodup hC'_lt hC'_len hsub rawShares hrs_len hb]
    exact simGame_ideal_le_sample hqBound1 hps hqs (by omega)
      ⟨pk, ((u ^ desc.e : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val, n, qBound, rawC,
        simShares, jStar⟩ rfl rfl _ hb
  exact hj_le.trans (add_le_add
    (simGame_real_le_unitInversion parties threshold qC qD desc hN1 he A n rawC C' rawShares u hb)
    le_rfl)

private theorem rawSharesCont_le_unitInv (parties threshold qC qD : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (n keyBound : ℕ) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound) (A : ThresholdForger)
    (hq : ∀ input, (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD))
    (rawC : ThresholdCoalition)
    (hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold) (rawShares : List ℕ)
    (hrs_supp : rawShares ∈ (ProbComp.eval (OracleComp.replicate (threshold - 1)
      (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
        (desc.modulus / 4)))).support) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    let C' := extendCorruptList parties (threshold - 1) rawC.indices
    (rawSharesCont parties threshold desc w A n rawC.indices C'
      (extendCorruptList_nodup hval.1)
      (fun _ hj => extendCorruptList_lt hval.2.1 hj)
      (extendCorruptList_length (by have := w.hthreshold_le; omega) (by omega))
      rawShares) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
          true + ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax C'
  have ⟨_, hN1, hM4, hps, hqs, he⟩ := safePrime_witness_facts w hp' hq'
  have hC'_nodup : C'.Nodup := extendCorruptList_nodup hval.1
  have hC'_lt : ∀ c ∈ C', c < parties := fun _ hj => extendCorruptList_lt hval.2.1 hj
  have hC'_len : C'.length = threshold - 1 :=
    extendCorruptList_length (by have := w.hthreshold_le; omega) (by omega)
  obtain ⟨hrs_len, hrs_mem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hrs_supp
  dsimp only [rawSharesCont]
  simp only [hrs_len, ↓reduceDIte]
  set f := shamirPolyOf w C' hC'_nodup hC'_lt hC'_len rawShares hrs_len
  set corruptedShares : List ThresholdKeyShare :=
    rawC.indices.map fun c => ⟨c, findKeyShareVal (simSharesOf C' rawShares) c⟩
  set forgeInput := encProd encThresholdRSAPublicKey (encList encThresholdKeyShare)
    (⟨desc.publicKey, parties, threshold⟩, corruptedShares)
  set qBound := qC * (n + forgeInput.length + 2) ^ qD + 1
  have hqBound_le : qBound ≤ qMax := by
    have hlen_in := forgeInput_len_of_rawShares (C' := C') hkey hval.2.1 hval.2.2
      (fun r hr => ProbComp.lt_of_mem_support_sampleModNat hM4 (hrs_mem r hr))
    dsimp only [qBound, qMax]
    gcongr
  have hdy_le : (dyadicSize qBound : ℝ≥0∞) ≤ 2 * (qMax + 1) := by
    exact_mod_cast le_trans (dyadicSize_le qBound) (by gcongr)
  have : NeZero (dyadicSize qBound) := ⟨(dyadicSize_pos qBound).ne'⟩
  rw [← realIdxGame_fst_eq_realEufCmaBody parties threshold desc A n rawC.indices f
    corruptedShares, ProbComp.uniformFin_hit_factor (M := dyadicSize qBound) _ (fun b idx hx =>
    (realIdxGame_idx_lt parties threshold qBound (by omega) desc A n rawC.indices f corruptedShares
      (by simpa only [qBound, Nat.add_sub_cancel] using hq forgeInput) b idx hx).trans
      (lt_dyadicSize qBound))]
  have hdy_eq : ((PMF.uniformOfFintype (Fin (dyadicSize qBound))).bind fun j =>
      (realIdxGame parties threshold desc A n rawC.indices f corruptedShares).map
        fun x => x.1 && decide (x.2 = j.val)) true =
      ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun _ =>
        (ProbComp.eval (ProbComp.sampleDyadicIndex qBound)).bind fun jStar =>
          (realIdxGame parties threshold desc A n rawC.indices f corruptedShares).map
            fun x => x.1 && decide (x.2 = jStar)) true := by
    rw [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_const]
    rfl
  rw [hdy_eq]
  have hu_le := (realIdxGame_le_unitInv_rawShares parties threshold qC qD n desc w hN1 hps hqs he A
    rawC.indices C' hC'_nodup hC'_lt hC'_len (fun _ hi => List.mem_append_left _ hi)
    rawShares hrs_len (hq forgeInput)).trans
    (add_le_add le_rfl (show ((qBound * 5 : ℕ) : ℝ≥0∞) / 2 ^ n ≤
      ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n by gcongr))
  calc (dyadicSize qBound : ℝ≥0∞) * _
      ≤ (2 * (qMax + 1) : ℝ≥0∞) * (((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
            true + ((qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n) := mul_le_mul' hdy_le hu_le
    _ = (2 * (qMax + 1) : ℝ≥0∞) * ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
            true + ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
        rw [mul_add, ← mul_div_assoc]
        congr 2
        push_cast
        ring

private theorem succProbability_staticUnverifiedThreshRSAEufCmaGame_le_rawC
    (parties threshold qC qD : ℕ)
    (desc : RSADesc) (w : SafePrimeRSAWitness parties threshold desc) [NeZero desc.modulus]
    (n keyBound : ℕ) (hp' : 2 ^ n ≤ w.p') (hq' : 2 ^ n ≤ w.q')
    (hkey : (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (A : ThresholdForger)
    (hq : ∀ input, (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD))
    (rawC : ThresholdCoalition)
    (hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    let C' := extendCorruptList parties (threshold - 1) rawC.indices
    (realSubGame parties threshold desc w A n rawC.indices) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          (ProbComp.eval (OracleComp.replicate (threshold - 1)
            (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
              (desc.modulus / 4)))).bind fun rawShares =>
            unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
          true +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax C'
  have : NeZero (w.p' * w.q') := ⟨w.m_pos.ne'⟩
  have hC'_nodup : C'.Nodup := extendCorruptList_nodup hval.1
  have hC'_lt : ∀ c ∈ C', c < parties := fun _ hj => extendCorruptList_lt hval.2.1 hj
  have hC'_len : C'.length = threshold - 1 :=
    extendCorruptList_length (by have := w.hthreshold_le; omega) (by omega)
  rw [realSubGame_eq_rawSharesCont w A n rawC.indices C' hC'_nodup hC'_lt hC'_len
    fun _ hc => List.mem_append_left _ hc]
  have hcl_list := closeTo_uniform_replicate_sampleModNat w hp' hq' (threshold - 1)
  have hcl_game :
      (((PMF.uniformOfFintype (Fin (threshold - 1) → ZMod (w.p' * w.q'))).map
          fun g => List.ofFn fun j => (g j).val).bind
        (rawSharesCont parties threshold desc w A n rawC.indices C' hC'_nodup hC'_lt hC'_len))
        true ≤
      ((ProbComp.eval (OracleComp.replicate (threshold - 1)
          (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
            (desc.modulus / 4)))).bind
        (rawSharesCont parties threshold desc w A n rawC.indices C' hC'_nodup hC'_lt hC'_len))
        true + (((threshold - 1 : ℕ) : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) := by
    simpa using (hcl_list.bind_left
      (rawSharesCont parties threshold desc w A n rawC.indices C' hC'_nodup hC'_lt hC'_len)) {true}
  have hsum_rs :
      ((ProbComp.eval (OracleComp.replicate (threshold - 1)
          (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
            (desc.modulus / 4)))).bind
        (rawSharesCont parties threshold desc w A n rawC.indices C' hC'_nodup hC'_lt hC'_len))
        true ≤
      (2 * (qMax + 1) : ℝ≥0∞) *
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          (ProbComp.eval (OracleComp.replicate (threshold - 1)
            (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
              (desc.modulus / 4)))).bind fun rawShares =>
            unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices C' rawShares u)
          true + ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [PMF.bind_comm]
    simp only [PMF.bind_apply]
    rw [← Probability.PMF.tsum_mul_affine]
    exact Probability.PMF.tsum_mul_mono_support _ fun rawShares hrs =>
      rawSharesCont_le_unitInv parties threshold qC qD desc w n keyBound hp' hq' hkey A hq rawC
        hval rawShares hrs
  have herr_eq : ((2 * (qMax + 1) * qMax * 5 : ℕ) : ℝ≥0∞) / 2 ^ n +
      (((threshold - 1 : ℕ) : ℝ≥0∞) * ((3 : ℝ≥0∞) / 2 ^ n)) =
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [← mul_div_assoc, ← ENNReal.add_div]
    congr 1
    rw [show (3 : ℝ≥0∞) = ((3 : ℕ) : ℝ≥0∞) from Nat.cast_ofNat.symm, ← Nat.cast_mul, ← Nat.cast_add]
  exact hcl_game.trans ((add_le_add hsum_rs le_rfl).trans (by rw [add_assoc, herr_eq]))

private theorem rsaUnitInversionGame_threshold_eq (parties threshold qC qD : ℕ) (desc : RSADesc)
    [NeZero desc.modulus] (hnot_N1 : ¬ desc.publicKey.N ≤ 1) (A : ThresholdForger) (n : ℕ) :
    (do let u ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
        let x' ← ProbComp.eval (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A n
          desc.publicKey (desc.publicKey.eval (desc.unitResidue u)))
        pure (decide (x' = desc.unitResidue u))) =
      (ProbComp.eval (A.corrupt n ⟨desc.publicKey, parties, threshold⟩)).bind fun rawC =>
        (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun u =>
          if !(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
              rawC.indices.length < threshold) then
            PMF.pure (decide (⟨0, (desc.publicKey.eval (desc.unitResidue u)).pos⟩ =
              desc.unitResidue u))
          else (ProbComp.eval (OracleComp.replicate (threshold - 1)
              (ProbComp.sampleModNat (n + (encNat (desc.modulus / 4)).length)
                (desc.modulus / 4)))).bind fun rawShares =>
              unitInvAfterRawShares parties threshold qC qD desc A n rawC.indices
                (extendCorruptList parties (threshold - 1) rawC.indices) rawShares u := by
  dsimp only [Bind.bind, Pure.pure]
  rw [← PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
  unfold staticUnverifiedThreshRSAToUnitRSA
  rw [ite_eq_right (fun h => False.elim (hnot_N1 h)), ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun rawC _ => ?_
  split_ifs
  · simp only [ProbComp.eval_pure, PMF.pure_bind]
  · simp only [sampleSimCtx, simRunAndExtract, simOracleRun, unitInvAfterRawShares, simSharesOf,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun rawShares _ =>
      PMF.bind_congr_on_support _ _ _ fun jStar _ =>
        PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    cases hx1 : x.2.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun lk _ => ?_
      split_ifs
      · simp [ProbComp.eval_pure, PMF.pure_bind]
      · simp only [ProbComp.eval_pure, PMF.pure_bind, Nat.zero_mod]
        rfl
    · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Nat.zero_mod]
      rfl

private theorem staticUnverifiedThreshRSAEufCmaGame_true_le (gen : RSAGen)
    (parties threshold qC qD : ℕ) (A : ThresholdForger) (n keyBound : ℕ)
    (hw : ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (hq : ∀ input,
      (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) true ≤
      (2 * (qMax + 1) : ℝ≥0∞) * (rsaUnitInversionGame gen
        (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) n) true +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  intro qMax
  unfold staticUnverifiedThreshRSAEufCmaGame
  rw [rsaUnitInversionGame_eq]
  change ((gen n).bind _) true ≤
    (2 * (qMax + 1) : ℝ≥0∞) * ((gen n).bind _) true + _
  rw [PMF.bind_apply, PMF.bind_apply, ← Probability.PMF.tsum_mul_affine]
  refine Probability.PMF.tsum_mul_mono_support (gen n) fun desc hdesc => ?_
  rcases hw desc hdesc with ⟨w, hp', hq'⟩
  have ⟨_, hN1, _, _, _, _⟩ := safePrime_witness_facts w hp' hq'
  have hnot_N1 : ¬ (desc.publicKey.N ≤ 1) := by change ¬ desc.modulus ≤ 1; omega
  have hm0 : safePrimeM desc ≠ 0 := by rw [w.m_eq]; exact w.m_pos.ne'
  rw [rsaUnitInversionGame_threshold_eq parties threshold qC qD desc hnot_N1 A n]
  change ((ProbComp.eval _).bind _) true ≤
    (2 * (qMax + 1) : ℝ≥0∞) * ((ProbComp.eval _).bind _) true + _
  rw [PMF.bind_apply, PMF.bind_apply, ← Probability.PMF.tsum_mul_affine]
  refine Probability.PMF.tsum_mul_mono_support _ fun rawC _ => ?_
  by_cases hval : rawC.indices.Nodup ∧ (∀ c ∈ rawC.indices, c < parties) ∧
      rawC.indices.length < threshold
  · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
        rawC.indices.length < threshold)) = false := by
      rw [Bool.not_eq_false', Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      simp only [decide_eq_true_eq]
      exact ⟨⟨hval.1, hval.2.1⟩, hval.2.2⟩
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hm0, ↓reduceDIte]
    exact succProbability_staticUnverifiedThreshRSAEufCmaGame_le_rawC parties threshold qC qD
      desc w n keyBound hp' hq' (hkey desc hdesc) A hq rawC hval
  · have hcond : (!(rawC.indices.Nodup && rawC.indices.all (· < parties) &&
        rawC.indices.length < threshold)) = true := by
      rw [Bool.not_eq_true']
      cases hb : rawC.indices.Nodup && rawC.indices.all (· < parties) &&
          rawC.indices.length < threshold
      · rfl
      · exfalso
        rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hb
        simp only [decide_eq_true_eq] at hb
        exact hval ⟨hb.1.1, hb.1.2, hb.2⟩
    simp [hcond]

/-- Pointwise security reduction from `staticUnverifiedThreshRSAEufCmaGame` to
`rsaUnitInversionGame` of `staticUnverifiedThreshRSAToUnitRSA`. -/
theorem succProbability_staticUnverifiedThreshRSAEufCmaGame_le (gen : RSAGen)
    (parties threshold qC qD : ℕ) (A : ThresholdForger) (n keyBound : ℕ)
    (hw : ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ keyBound)
    (hq : ∀ input,
      (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) :
    let qMax := qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
      (2 * (qMax + 1) : ℝ≥0) *
        Game.succProbability (rsaUnitInversionGame gen
          (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) n) +
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
  intro qMax
  have htrue := staticUnverifiedThreshRSAEufCmaGame_true_le gen parties threshold qC qD A n
    keyBound hw hkey hq
  dsimp only at htrue
  have hcast_mul : (((2 * (qMax + 1) : ℝ≥0) : ℝ≥0∞)) = (2 * (qMax + 1) : ℝ≥0∞) := by
    push_cast
    rfl
  have hcast_err : ((((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) /
      (2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0∞) / 2 ^ n := by
    rw [ENNReal.coe_div (pow_ne_zero n (by norm_num))]
    simp
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal, hcast_mul, hcast_err]
  exact htrue

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security step for the
core Shoup `2Δ`-scaled threshold RSA scheme under `RSAUnitOneWay` whenever `gen` eventually emits
safe-prime RSA moduli with primes `≥ 2 ^ n` and polynomially bounded public-key bit lengths
(a step toward `[Shoup2000Threshold]`, Theorem 1; omitted verification keys, Chaum–Pedersen NIZK
proofs, threshold-quota freshness, stateful `corrupt → forge`, and `n`-dependent
`(parties, threshold)` remain open under `#5293`). -/
theorem RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma {gen : RSAGen}
    {parties threshold : ℕ} (hunit : RSAUnitOneWay gen)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro A hA
  rcases hkey with ⟨cK, dK, hk⟩
  rcases IsOraclePPT.query_bounds hA.2 with ⟨qC, qD, hq⟩
  have hR_neg : Negligible (fun n => Game.succProbability (rsaUnitInversionGame gen
      (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) n)) :=
    hunit _ (isPPT_staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD hA)
  have hle : ∀ᶠ n in Filter.atTop,
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
        let qMax := qC * (n +
          threshForgeInputBound parties threshold (cK * (n + 1) ^ dK) + 2) ^ qD + 1
        (2 * (qMax + 1) : ℝ≥0) * Game.succProbability (rsaUnitInversionGame gen
            (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) n) +
          ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
    filter_upwards [hw, hk] with n hwn hkn
    exact succProbability_staticUnverifiedThreshRSAEufCmaGame_le gen parties threshold qC qD A n
      (cK * (n + 1) ^ dK) hwn hkn (fun input => (hq n input).1)
  dsimp only [threshForgeInputBound] at hle
  negligible eventually hle

/-- Static-corruption, unverified-share, per-message-freshness ROM EUF-CMA security step for the
core Shoup `2Δ`-scaled threshold RSA scheme under the standard `RSAOneWay` assumption (a step
toward `[Shoup2000Threshold]`, Theorem 1; remaining gaps tracked under `#5293`). -/
theorem RSAOneWay.staticUnverifiedThreshRSA_eufCma {gen : RSAGen}
    {parties threshold : ℕ} (hrsa : RSAOneWay gen)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold :=
  RSAUnitOneWay.staticUnverifiedThreshRSA_eufCma hrsa.rsaUnitOneWay hw hkey

/-! ### 7. Explicit `1`-query trapdoor forgery witness and concrete checks (`N = 253`) -/

/-- Explicit `1`-ROM-query trapdoor-exponent `ThresholdForger`: corrupts no party, queries the
random oracle on `[]` to read up to `digestBits` bits of the `(ZMod N)ˣ` challenge, and forges
`powMod N (Decoder.nat.decode bits) dPriv` on `[]`. -/
@[expose] noncomputable def rsaTrapdoorForger (N dPriv digestBits : ℕ) : ThresholdForger where
  corrupt _ _ := pure ⟨[]⟩
  forge _ _ := do
    let bits ← List.take digestBits <$> ProbOracleComp.query (true, ([] : List Bool))
    return ([], ⟨powMod N (Decoder.nat.decode bits) dPriv⟩)

section
attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod
  encThresholdRSASig_mk_polyTime

/-- For all `(N, dPriv, digestBits)`, `rsaTrapdoorForger N dPriv digestBits` is uniformly strict
PPT. -/
theorem isPPT_rsaTrapdoorForger (N dPriv digestBits : ℕ) :
    (rsaTrapdoorForger N dPriv digestBits).IsPPT := by
  refine ⟨by realize_ppt [rsaTrapdoorForger], by realize_ppt [rsaTrapdoorForger]⟩

end

private theorem eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor
    (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
      (rsaTrapdoorForger desc.modulus desc.d digestBits) n = PMF.pure true := by
  simp only [staticUnverifiedThreshRSAEufCmaGame, rsaTrapdoorForger, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, List.nodup_nil,
    List.all_nil, List.length_nil]
  rw [ite_eq_right (by simpa using hth.ne'), dite_eq_right hm0]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun coeffs _ => ?_).trans
    (PMF.bind_const _ _)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, realThresholdOracle,
    realHashLookup, List.find?_nil, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d _ => ?_).trans
    (PMF.bind_const _ _)
  have hlen : (encNat (d : ZMod desc.modulus).val).length ≤ digestBits :=
    length_encNat_le_of_lt_two_pow ((ZMod.val_lt _).trans hbits)
  dsimp only [Function.comp_apply, Prod.map, id]
  rw [List.take_of_length_le hlen, Decoder.nat.decode_enc]
  simp only [PMF.pure_bind, List.find?_cons, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.and_true]
  refine congrArg PMF.pure ?_
  unfold thresholdVerifyWord rsaEval
  rw [decide_eq_true_eq]
  refine ⟨desc.modulus_pos,
    by rw [powMod_of_ne_zero desc.modulus_pos.ne']; exact Nat.mod_lt _ desc.modulus_pos, ?_⟩
  rw [powMod_of_ne_zero desc.modulus_pos.ne']
  change ((d : ZMod desc.modulus).val ^ desc.d % desc.modulus) ^ desc.e % desc.modulus =
    (d : ZMod desc.modulus).val % desc.modulus
  rw [← Nat.pow_mod, ← pow_mul, mul_comm desc.d desc.e]
  exact rsa_pow_mul_modEq desc (d : ZMod desc.modulus).val

/-- **Concrete `1`-query trapdoor forgery lower bound:** whenever `gen n` puts mass on a key
`desc` with `safePrimeM desc ≠ 0`, `0 < threshold`, and `desc.modulus < 2 ^ digestBits`,
`rsaTrapdoorForger desc.modulus desc.d digestBits` succeeds in
`staticUnverifiedThreshRSAEufCmaGame` with probability at least `(gen n desc).toNNReal`. -/
theorem succProbability_rsaTrapdoorForger_ge
    (gen : RSAGen) (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    (gen n desc).toNNReal ≤
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold
        (rsaTrapdoorForger desc.modulus desc.d digestBits) n) := by
  have heval := eval_staticUnverifiedThreshRSAEufCmaGame_pure_trapdoor parties threshold
    digestBits n desc hth hm0 hbits
  have hinner :
      (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
        (rsaTrapdoorForger desc.modulus desc.d digestBits) n) true = 1 := by
    simp [heval]
  have hbind :
      staticUnverifiedThreshRSAEufCmaGame gen parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true =
        ∑' d0 : RSADesc, gen n d0 *
          staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure d0) parties threshold
            (rsaTrapdoorForger desc.modulus desc.d digestBits) n true := by
    refine tsum_congr fun d0 => ?_
    simp [staticUnverifiedThreshRSAEufCmaGame]
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [hbind, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  calc
    gen n desc = gen n desc *
        staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc) parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true := by
      rw [hinner, mul_one]
    _ ≤ _ := le_tsum (fun d0 => gen n d0 *
        staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure d0) parties threshold
          (rsaTrapdoorForger desc.modulus desc.d digestBits) n true) desc

/-- **Asymptotic `StaticUnverifiedThreshRSAEUFCMA` refutation:** if `gen` puts non-negligible mass
on a fixed key `desc` with `0 < threshold` and `safePrimeM desc ≠ 0` (in particular any
constant-key generator `fun _ => PMF.pure desc`), `StaticUnverifiedThreshRSAEUFCMA gen parties
threshold` fails. -/
theorem not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key (gen : RSAGen)
    (parties threshold : ℕ) (desc : RSADesc) (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0)
    (hnonneg : ¬ Negligible fun n => (gen n desc).toNNReal) :
    ¬ StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro hsec
  have hneg := hsec _ (isPPT_rsaTrapdoorForger desc.modulus desc.d desc.modulus.size)
  exact hnonneg (negligible_of_le hneg fun n =>
    succProbability_rsaTrapdoorForger_ge gen parties threshold
      desc.modulus.size n desc hth hm0 (Nat.lt_size_self _))

private def desc253 : RSADesc where
  p := 11
  q := 23
  e := 7
  d := 63
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

private def pk253 : ThresholdRSAPublicKey :=
  ⟨desc253.publicKey, 3, 2⟩

-- Executable round-trip, simulator congruence, and negative boundaries on `(ZMod 253)ˣ`.
private example :
    let x : (ZMod 253)ˣ := ⟨2, 127, by decide, by decide⟩
    let xVal : ℕ := (x : ZMod 253).val
    let partials := [
      thresholdPartialSignWord pk253 ⟨0, 80⟩ xVal,
      thresholdPartialSignWord pk253 ⟨1, 97⟩ xVal,
      thresholdPartialSignWord pk253 ⟨2, 114⟩ xVal
    ]
    let sig := thresholdExtractSigWord pk253
      (thresholdCombineWord pk253 ⟨[0, 2]⟩ partials) xVal
    let bad2 : ThresholdPartialSig := ⟨2, (thresholdPartialSignWord pk253 ⟨2, 114⟩ xVal).value + 1⟩
    let sigBad := thresholdExtractSigWord pk253
      (thresholdCombineWord pk253 ⟨[0, 2]⟩ [thresholdPartialSignWord pk253 ⟨0, 80⟩ xVal, bad2]) xVal
    let pkBadE : ThresholdRSAPublicKey := ⟨⟨253, 3⟩, 3, 2⟩
    let sigBadE := thresholdExtractSigWord pkBadE (powMod 253 xVal 144) xVal
    let sim := thresholdSimPartialWord pk253 [⟨0, 25⟩] ((x ^ 7 : (ZMod 253)ˣ) : ZMod 253).val
      xVal 1
    let real := thresholdPartialSignWord pk253 ⟨1, 42⟩ ((x ^ 7 : (ZMod 253)ˣ) : ZMod 253).val
    safePrimeM desc253 = 55 ∧
      thresholdVerifyWord pk253 xVal sig = true ∧
      sig.value = ((x ^ 63 : (ZMod 253)ˣ) : ZMod 253).val ∧
      thresholdVerifyWord pk253 xVal sigBad = false ∧
      thresholdVerifyWord pkBadE xVal sigBadE = false ∧
      sim.index = real.index ∧
      sim.value = real.value ∧
      extendCorruptList 3 1 [] = [0] ∧
      extendCorruptList 3 1 [0] = [0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- Negative parameter boundaries on `SafePrimeRSAWitness`.
private example :
    IsEmpty (SafePrimeRSAWitness 3 0 desc253) ∧
      IsEmpty (SafePrimeRSAWitness 3 4 desc253) ∧
      IsEmpty (SafePrimeRSAWitness 5 2 desc253) :=
  ⟨⟨fun w => Nat.not_lt_zero _ w.hthreshold_pos⟩,
    ⟨fun w => by have := w.hthreshold_le; omega⟩,
    ⟨fun w => by
      have hp := w.hp_eq
      have hlt := w.hparties_lt_p'
      change 11 = 2 * w.p' + 1 at hp
      omega⟩⟩

-- Non-vacuity: fixed-key `desc253` violates `StaticUnverifiedThreshRSAEUFCMA` despite
-- `SafePrimeRSAWitness`.
private example : ¬ StaticUnverifiedThreshRSAEUFCMA (fun _ => PMF.pure desc253) 3 2 :=
  not_staticUnverifiedThreshRSA_eufCma_of_nonNegligible_key
    (fun _ => PMF.pure desc253) 3 2 desc253 (by decide) (by decide) fun hneg =>
    not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (by simpa using hneg)

end Cslib.Crypto.ThresholdRSA
