/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Labrador.RingChallenge
public import CslibFrontier.Crypto.Protocols.Labrador.RingParams
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import Mathlib.Data.ZMod.QuotientRing
import CslibFrontier.Crypto.Computational.RLWE.CRT
import CslibFrontier.Crypto.Protocols.Labrador.RingLs18
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized CRT–LS18 Splitting Ring Foundation

Generalizes the fixed-dimension (`d = 64`, 4-slot) `Lab-62` and `Lab-93` cyclotomic ring layer to
an arbitrary finite product `Q = ∏ i : Fin m, qᵢ` (`m ≥ 1`) of pairwise-coprime splitting primes
`qᵢ ≡ 9 (mod 16)`. Over every such prime `q`, the multiplicative order of `q` modulo `128` is `16`
and `ZMod q` contains a primitive 8th root `g₈` with `g₈⁴ = -1` (via
`Cslib.Crypto.RLWE.exists_negacyclic_root`), so `X⁶⁴ + 1` splits into four irreducible degree-16
factors and the fixed-dimension (`d = 64`, 4-slot) Lyubashevsky–Seiler short-element invertibility
bound `(4 · B²)² < q` applies without hand-supplied root witnesses.

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.SplittingRingSpec`: specification of `m ≥ 1` pairwise-coprime
  primes `qᵢ ≡ 9 (mod 16)` with `4096 < qᵢ`, together with `SplittingRingSpec.modulus`,
  `SplittingRingSpec.Ring`, and `SplittingRingSpec.ofIntPoly`.
* `Cslib.Crypto.Protocols.Labrador.splittingRingCrtEquiv`: general CRT ring equivalence
  `Negacyclic (ZMod spec.modulus) 64 ≃+* ∀ i, Negacyclic (ZMod (spec.primes i)) 64` built directly
  from `ZMod.prodEquivPi` and `Cslib.Negacyclic.piRingEquiv`.
* `Cslib.Crypto.Protocols.Labrador.lab62SplittingSpec`,
  `Cslib.Crypto.Protocols.Labrador.lab93SplittingSpec`: concrete `m = 2` and `m = 3`
  instantiations for `Lab-62` and `Lab-93`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.ord128_eq_16_of_mod16_eq_9`: every `q ≡ 9 (mod 16)` has
  multiplicative order `16` in `(ZMod 128)ˣ`.
* `Cslib.Crypto.Protocols.Labrador.ls18_isUnit_of_prime_mod16_eq_9`: prime-level `d = 64`
  short-element invertibility from `q % 16 = 9` alone.
* `Cslib.Crypto.Protocols.Labrador.crt_isUnit_of_small`,
  `Cslib.Crypto.Protocols.Labrador.splittingRing_isUnit_of_small`,
  `Cslib.Crypto.Protocols.Labrador.splittingRing_isUnit_linf_le_four`: composite CRT short-element
  invertibility for nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` and `(4 * B ^ 2) ^ 2 < qᵢ`.
* `Cslib.Crypto.Protocols.Labrador.splittingRing_challengeC193114_diff_isUnit`: invertibility of
  every distinct difference `spec.ofIntPoly c₁ - spec.ofIntPoly c₂` from `challengeC193114` in any
  `SplittingRingSpec.Ring`.

## References

* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings*][LyubashevskySeiler2018], EUROCRYPT 2018 (locator not verified).
* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib
open scoped BigOperators

/-! ## 1. Automatic Splitting Properties for Primes `q ≡ 9 (mod 16)` -/

private theorem coprime_128_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) : Nat.Coprime q 128 := by
  rw [show (128 : ℕ) = 2 ^ 7 by decide]
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 7

private theorem zmod128_pow_eight_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) :
    (q : ZMod 128) ^ 8 = 65 := by
  have hq : q = 16 * (q / 16) + 9 := by omega
  set k : ZMod 128 := ((q / 16 : ℕ) : ZMod 128)
  have h128 : (128 : ZMod 128) = 0 := by decide
  have h2 : (16 * k + 9) ^ 2 = 32 * k + 81 := by
    calc (16 * k + 9) ^ 2 = (128 : ZMod 128) * (2 * k ^ 2 + 2 * k) + (32 * k + 81) := by ring
      _ = 32 * k + 81 := by rw [h128, zero_mul, zero_add]
  have h4 : (32 * k + 81) ^ 2 = 64 * k + 33 := by
    calc (32 * k + 81) ^ 2 = (128 : ZMod 128) * (8 * k ^ 2 + 40 * k + 51) + (64 * k + 33) := by ring
      _ = 64 * k + 33 := by rw [h128, zero_mul, zero_add]
  have h8 : (64 * k + 33) ^ 2 = 65 := by
    calc (64 * k + 33) ^ 2 = (128 : ZMod 128) * (32 * k ^ 2 + 33 * k + 8) + 65 := by ring
      _ = 65 := by rw [h128, zero_mul, zero_add]
  rw [hq]
  push_cast
  calc (16 * k + 9) ^ 8 = (((16 * k + 9) ^ 2) ^ 2) ^ 2 := by ring
    _ = 65 := by rw [h2, h4, h8]

/-- Every `q ≡ 9 (mod 16)` has multiplicative order exactly `16` in `(ZMod 128)ˣ`. -/
theorem ord128_eq_16_of_mod16_eq_9 {q : ℕ} (hmod : q % 16 = 9) (hcop : Nat.Coprime q 128) :
    orderOf (ZMod.unitOfCoprime q hcop : (ZMod 128)ˣ) = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set u : (ZMod 128)ˣ := ZMod.unitOfCoprime q hcop
  have hu8_val : (u : ZMod 128) ^ 8 = 65 := by
    rw [ZMod.coe_unitOfCoprime]
    exact zmod128_pow_eight_of_mod16_eq_9 hmod
  have hu16 : u ^ 2 ^ 4 = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (2 ^ 4 : ℕ) = 8 * 2 from rfl, pow_mul,
      hu8_val]
    decide
  have hu8_ne : u ^ 2 ^ 3 ≠ 1 := fun h => by
    have hv := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, Units.val_one, show (2 ^ 3 : ℕ) = 8 from rfl, hu8_val] at hv
    exact absurd hv (by decide)
  exact orderOf_eq_prime_pow hu8_ne hu16

/-- Fixed-dimension (`d = 64`, 4-slot) prime-level LS18 invertibility specialization after
`[LyubashevskySeiler2018]` (locator not verified; unregistered intermediate step): for any prime `q`
with `q % 16 = 9` and any nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` and `(4 * B²)² < q`, the
reduction of `f` is a unit in `Negacyclic (ZMod q) 64`. -/
theorem ls18_isUnit_of_prime_mod16_eq_9 {q B : ℕ} (hq : Nat.Prime q) (hmod : q % 16 = 9)
    (hBq : (4 * B ^ 2) ^ 2 < q) {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (Negacyclic.castPoly (Negacyclic.ofCoeffs f) : Negacyclic (ZMod q) 64) := by
  have : Fact q.Prime := ⟨hq⟩
  have h8 : 2 * 2 ^ 2 ∣ q - 1 := by omega
  obtain ⟨g8, _, hg8⟩ := Cslib.Crypto.RLWE.exists_negacyclic_root (m := 2) (q := q) h8
  have hqn : ¬ q ∣ 128 := fun hdvd => by
    have hg : Nat.gcd q 128 = q := Nat.gcd_eq_left hdvd
    have hc : Nat.gcd q 128 = 1 := coprime_128_of_mod16_eq_9 hmod
    omega
  have hord : orderOf (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqn) : (ZMod 128)ˣ) = 16 :=
    ord128_eq_16_of_mod16_eq_9 hmod _
  exact ls18_isUnit_prime hg8 (slotPoly_irreducible hqn hord hg8) hBq hf_ne hf_bd

/-- Fixed-dimension (`d = 64`, 4-slot) parametric CRT–LS18 invertibility specialization (without
requiring `4096 < ps i`; after `[LyubashevskySeiler2018]`, locator not verified): for any finite
pairwise-coprime family of primes `ps : ι → ℕ` with `ps i % 16 = 9` and `(4 * B²)² < ps i`, every
nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` reduces to a unit in `Negacyclic (ZMod (∏ i, ps i)) 64`.
-/
theorem crt_isUnit_of_small {ι : Type*} [Fintype ι] {B : ℕ} (ps : ι → ℕ)
    (hPrime : ∀ i, Nat.Prime (ps i))
    (hCop : Pairwise fun i j => Nat.Coprime (ps i) (ps j))
    (hSplit : ∀ i, ps i % 16 = 9)
    (hBq : ∀ i, (4 * B ^ 2) ^ 2 < ps i)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (Negacyclic.castPoly (Negacyclic.ofCoeffs f) : Negacyclic (ZMod (∏ i, ps i)) 64) := by
  let e := (Negacyclic.mapPolyEquiv (ZMod.prodEquivPi ps hCop) (d := 64)).trans
    (Negacyclic.piRingEquiv (fun i => ZMod (ps i)) 64)
  rw [← MulEquiv.isUnit_map e.toMulEquiv, Pi.isUnit_iff]
  intro i
  have heq : e (Negacyclic.castPoly (Negacyclic.ofCoeffs f)) i =
      Negacyclic.castPoly (Negacyclic.ofCoeffs f) := by
    ext k
    simp [e, ZMod.prodEquivPi_apply]
  change IsUnit (e (Negacyclic.castPoly (Negacyclic.ofCoeffs f)) i)
  rw [heq]
  exact ls18_isUnit_of_prime_mod16_eq_9 (hPrime i) (hSplit i) (hBq i) hf_ne hf_bd

/-! ## 2. `SplittingRingSpec` and Composite Ring API -/

/-- Specification of a composite LaBRADOR cyclotomic ring `R_Q = ℤ_Q[X] / (X⁶⁴ + 1)` where
`Q = ∏ i : Fin m, qᵢ` is a product of `m ≥ 1` pairwise-coprime primes `qᵢ ≡ 9 (mod 16)` with
`4096 = (4 · 4²)² < qᵢ`. -/
structure SplittingRingSpec where
  /-- Number of prime CRT factors `m`. -/
  numPrimes : ℕ
  /-- At least one prime factor (`m ≥ 1`). -/
  hPos : 1 ≤ numPrimes
  /-- Indexed family of prime factors `q₀, …, q_{m-1}`. -/
  primes : Fin numPrimes → ℕ
  /-- Each factor `qᵢ` is prime. -/
  hPrime : ∀ i, Nat.Prime (primes i)
  /-- Distinct factors are pairwise coprime. -/
  hCoprime : Pairwise fun i j => Nat.Coprime (primes i) (primes j)
  /-- Each factor satisfies `qᵢ ≡ 9 (mod 16)` (giving 4 irreducible degree-16 factors of
  `X⁶⁴ + 1` over `ZMod qᵢ`). -/
  hSplit : ∀ i, primes i % 16 = 9
  /-- Base LS18 threshold `4096 = (4 · 4²)² < qᵢ` for `‖f‖_∞ ≤ 4` invertibility. -/
  hLs18 : ∀ i, 4096 < primes i

namespace SplittingRingSpec

/-- Construct a `SplittingRingSpec` from an injective family of primes (pairwise coprimality is
derived automatically from distinctness of primes). -/
@[expose] def ofDistinct (numPrimes : ℕ) (hPos : 1 ≤ numPrimes) (primes : Fin numPrimes → ℕ)
    (hPrime : ∀ i, Nat.Prime (primes i)) (hInj : Function.Injective primes)
    (hSplit : ∀ i, primes i % 16 = 9) (hLs18 : ∀ i, 4096 < primes i) : SplittingRingSpec where
  numPrimes := numPrimes
  hPos := hPos
  primes := primes
  hPrime := hPrime
  hCoprime := fun i j hne =>
    (Nat.coprime_primes (hPrime i) (hPrime j)).mpr fun heq => hne (hInj heq)
  hSplit := hSplit
  hLs18 := hLs18

/-- Composite modulus `Q = ∏ i : Fin spec.numPrimes, spec.primes i`. -/
@[expose] def modulus (spec : SplittingRingSpec) : ℕ :=
  ∏ i : Fin spec.numPrimes, spec.primes i

/-- The composite degree-64 negacyclic ring `R_Q = ℤ_Q[X] / (X⁶⁴ + 1)`. -/
abbrev Ring (spec : SplittingRingSpec) : Type :=
  Negacyclic (ZMod spec.modulus) 64

/-- Every factor `spec.primes i` is a `Fact`-registered prime. -/
instance instFactPrime (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    Fact (spec.primes i).Prime :=
  ⟨spec.hPrime i⟩

/-- Every factor `spec.primes i` divides `spec.modulus`. -/
theorem prime_dvd_modulus (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    spec.primes i ∣ spec.modulus :=
  Finset.dvd_prod_of_mem spec.primes (Finset.mem_univ i)

/-- The composite modulus is strictly positive. -/
theorem modulus_pos (spec : SplittingRingSpec) : 0 < spec.modulus :=
  Finset.prod_pos fun i _ => (spec.hPrime i).pos

/-- Every factor `spec.primes i` is at most `spec.modulus`. -/
theorem prime_le_modulus (spec : SplittingRingSpec) (i : Fin spec.numPrimes) :
    spec.primes i ≤ spec.modulus :=
  Nat.le_of_dvd spec.modulus_pos (spec.prime_dvd_modulus i)

/-- Since `m ≥ 1` and each `qᵢ > 4096`, the composite modulus satisfies `4096 < Q`. -/
theorem modulus_gt_4096 (spec : SplittingRingSpec) : 4096 < spec.modulus :=
  let i₀ : Fin spec.numPrimes := ⟨0, spec.hPos⟩
  lt_of_lt_of_le (spec.hLs18 i₀) (spec.prime_le_modulus i₀)

/-- `spec.modulus` is strictly greater than `1`. -/
theorem one_lt_modulus (spec : SplittingRingSpec) : 1 < spec.modulus :=
  lt_trans (by decide : 1 < 4096) spec.modulus_gt_4096

/-- `NeZero` instance for `spec.modulus` (enables `Fintype (ZMod spec.modulus)`). -/
instance instNeZeroModulus (spec : SplittingRingSpec) : NeZero spec.modulus :=
  ⟨spec.modulus_pos.ne'⟩

/-- `Fact (1 < spec.modulus)` instance (enables `Nontrivial (ZMod spec.modulus)`). -/
instance instFactOneLtModulus (spec : SplittingRingSpec) : Fact (1 < spec.modulus) :=
  ⟨spec.one_lt_modulus⟩

/-- `spec.Ring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialRing (spec : SplittingRingSpec) : Nontrivial spec.Ring :=
  ⟨⟨0, 1, fun h => (zero_ne_one (α := ZMod spec.modulus))
    (by simpa using congrArg (fun a : spec.Ring => a.coeffs 0) h)⟩⟩

/-- Distinct prime indices carry distinct prime values. -/
theorem primes_injective (spec : SplittingRingSpec) : Function.Injective spec.primes := by
  intro i j heq
  by_contra hne
  have hc : Nat.Coprime (spec.primes i) (spec.primes j) := spec.hCoprime hne
  rw [heq, Nat.coprime_self] at hc
  exact (spec.hPrime j).ne_one hc

/-- Reduce an integer polynomial `f : Fin 64 → ℤ` into `spec.Ring` via `Negacyclic.castPoly`. -/
@[expose] def ofIntPoly (spec : SplittingRingSpec) (f : Fin 64 → ℤ) : spec.Ring :=
  Negacyclic.castPoly (Negacyclic.ofCoeffs f)

/-- `ofIntPoly` sends `0` to `0`. -/
@[simp] theorem ofIntPoly_zero (spec : SplittingRingSpec) : spec.ofIntPoly 0 = 0 :=
  map_zero _

/-- `ofIntPoly` preserves addition. -/
theorem ofIntPoly_add (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (a + b) = spec.ofIntPoly a + spec.ofIntPoly b :=
  map_add _ (Negacyclic.ofCoeffs a) (Negacyclic.ofCoeffs b)

/-- `ofIntPoly` preserves subtraction. -/
theorem ofIntPoly_sub (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (a - b) = spec.ofIntPoly a - spec.ofIntPoly b :=
  map_sub _ (Negacyclic.ofCoeffs a) (Negacyclic.ofCoeffs b)

/-- `ofIntPoly` preserves negation. -/
theorem ofIntPoly_neg (spec : SplittingRingSpec) (a : Fin 64 → ℤ) :
    spec.ofIntPoly (-a) = -spec.ofIntPoly a :=
  map_neg _ (Negacyclic.ofCoeffs a)

/-- `ofIntPoly` maps integer negacyclic multiplication to multiplication in `spec.Ring`. -/
theorem ofIntPoly_mul (spec : SplittingRingSpec) (a b : Fin 64 → ℤ) :
    spec.ofIntPoly (negacyclicMul a b) = spec.ofIntPoly a * spec.ofIntPoly b :=
  map_mul _ (Negacyclic.ofCoeffs a) (Negacyclic.ofCoeffs b)

/-- No-wraparound injectivity: if `|f k| < spec.modulus` for all `k`, then `ofIntPoly f = 0` iff
`f = 0` over `ℤ`. -/
theorem ofIntPoly_eq_zero_iff_of_abs_lt (spec : SplittingRingSpec) {f : Fin 64 → ℤ}
    (hbd : ∀ k, |f k| < (spec.modulus : ℤ)) :
    spec.ofIntPoly f = 0 ↔ f = 0 := by
  constructor
  · intro hz
    funext k
    have hk := congrArg (fun a : spec.Ring => a.coeffs k) hz
    simp only [ofIntPoly, Negacyclic.coeffs_mapPoly, Int.coe_castRingHom,
      Negacyclic.coeffs_zero, Pi.zero_apply] at hk
    exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk) (hbd k)
  · intro h
    subst h
    exact spec.ofIntPoly_zero

end SplittingRingSpec

/-! ## 3. General CRT Equivalence, LS18 Invertibility, and Challenge Differences -/

/-- General CRT ring equivalence decomposing `spec.Ring = Negacyclic (ZMod (∏ i, qᵢ)) 64` into
the product of prime-modulus rings `∀ i : Fin m, Negacyclic (ZMod qᵢ) 64`. -/
@[expose] noncomputable def splittingRingCrtEquiv (spec : SplittingRingSpec) :
    spec.Ring ≃+* ∀ i : Fin spec.numPrimes, Negacyclic (ZMod (spec.primes i)) 64 :=
  (Negacyclic.mapPolyEquiv (ZMod.prodEquivPi spec.primes spec.hCoprime) (d := 64)).trans
    (Negacyclic.piRingEquiv (fun i => ZMod (spec.primes i)) 64)

/-- Coefficientwise action of `splittingRingCrtEquiv` on arbitrary elements of `spec.Ring`. -/
@[simp] theorem coeffs_splittingRingCrtEquiv (spec : SplittingRingSpec) (a : spec.Ring)
    (i : Fin spec.numPrimes) (k : Fin 64) :
    (splittingRingCrtEquiv spec a i).coeffs k =
      ZMod.castHom (spec.prime_dvd_modulus i) _ (a.coeffs k) :=
  ZMod.prodEquivPi_apply spec.primes spec.hCoprime (a.coeffs k) i

/-- Componentwise action of `splittingRingCrtEquiv` on `spec.ofIntPoly f`. -/
@[simp] theorem splittingRingCrtEquiv_ofIntPoly (spec : SplittingRingSpec)
    (f : Fin 64 → ℤ) (i : Fin spec.numPrimes) :
    splittingRingCrtEquiv spec (spec.ofIntPoly f) i =
      Negacyclic.castPoly (Negacyclic.ofCoeffs f) := by
  ext k
  simp [SplittingRingSpec.ofIntPoly]

/-- An element of `spec.Ring` is a unit iff every CRT component modulo `spec.primes i` is a unit. -/
theorem splittingRing_isUnit_iff_forall (spec : SplittingRingSpec) (a : spec.Ring) :
    IsUnit a ↔ ∀ i : Fin spec.numPrimes, IsUnit (splittingRingCrtEquiv spec a i) := by
  rw [← MulEquiv.isUnit_map (splittingRingCrtEquiv spec).toMulEquiv, Pi.isUnit_iff]
  rfl

/-- Fixed-dimension (`d = 64`, 4-slot) composite LS18 invertibility specialization after
`[LyubashevskySeiler2018]` (locator not verified; unregistered intermediate step): for any
`SplittingRingSpec` and bound `B : ℕ` with `(4 * B²)² < spec.primes i` for every `i`, every
nonzero integer polynomial `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ B` satisfies
`IsUnit (spec.ofIntPoly f)`. -/
theorem splittingRing_isUnit_of_small (spec : SplittingRingSpec) {B : ℕ}
    (hBq : ∀ i : Fin spec.numPrimes, (4 * B ^ 2) ^ 2 < spec.primes i)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ B) :
    IsUnit (spec.ofIntPoly f) :=
  crt_isUnit_of_small spec.primes spec.hPrime spec.hCoprime spec.hSplit hBq hf_ne hf_bd

/-- Every nonzero `f : Fin 64 → ℤ` with `‖f‖_∞ ≤ 4` satisfies `IsUnit (spec.ofIntPoly f)` (via
`spec.hLs18`). -/
theorem splittingRing_isUnit_linf_le_four (spec : SplittingRingSpec)
    {f : Fin 64 → ℤ} (hf_ne : f ≠ 0) (hf_bd : ∀ k, |f k| ≤ 4) :
    IsUnit (spec.ofIntPoly f) :=
  splittingRing_isUnit_of_small spec (B := 4)
    (fun i => by
      rw [show (4 * 4 ^ 2) ^ 2 = 4096 by decide]
      exact spec.hLs18 i)
    hf_ne hf_bd

/-- In any `SplittingRingSpec`, for any two distinct challenges `c₁ ≠ c₂` in `challengeC193114`, the
difference `spec.ofIntPoly c₁ - spec.ofIntPoly c₂` is a unit in `spec.Ring`. -/
theorem splittingRing_challengeC193114_diff_isUnit (spec : SplittingRingSpec)
    {c₁ c₂ : Fin 64 → ℤ} (hc₁ : c₁ ∈ challengeC193114) (hc₂ : c₂ ∈ challengeC193114)
    (hne : c₁ ≠ c₂) :
    IsUnit (spec.ofIntPoly c₁ - spec.ofIntPoly c₂) := by
  rw [← spec.ofIntPoly_sub]
  refine splittingRing_isUnit_linf_le_four spec (sub_ne_zero.mpr hne) fun k => ?_
  obtain ⟨_, _, h1bd⟩ := challengeC193114_norms hc₁
  obtain ⟨_, _, h2bd⟩ := challengeC193114_norms hc₂
  rw [Pi.sub_apply]
  exact (abs_sub (c₁ k) (c₂ k)).trans (by linarith [h1bd k, h2bd k])

/-! ## 4. Concrete Instantiations: `Lab-62` (`m = 2`) and `Lab-93` (`m = 3`) -/

/-- Concrete `SplittingRingSpec` for `Lab-62` (`m = 2`, primes `[labQ1, labQ2]`). -/
@[expose] def lab62SplittingSpec : SplittingRingSpec :=
  SplittingRingSpec.ofDistinct 2 (by decide) ![labQ1, labQ2]
    (fun i => by fin_cases i <;> first | exact labQ1_prime | exact labQ2_prime)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd h (by decide)))
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)

/-- The composite modulus of `lab62SplittingSpec` equals `lab62Q = labQ1 * labQ2`. -/
@[simp] theorem lab62SplittingSpec_modulus : lab62SplittingSpec.modulus = lab62Q := by
  change (∏ i : Fin 2, ![labQ1, labQ2] i) = labQ1 * labQ2
  rw [Fin.prod_univ_two]
  rfl

/-- Concrete `SplittingRingSpec` for `Lab-93` (`m = 3`, primes `[labQ1, labQ2, labQ3]`). -/
@[expose] def lab93SplittingSpec : SplittingRingSpec :=
  SplittingRingSpec.ofDistinct 3 (by decide) ![labQ1, labQ2, labQ3]
    (fun i => by
      fin_cases i
      · exact labQ1_prime
      · exact labQ2_prime
      · exact labQ3_prime)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd h (by decide)))
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)

/-- The composite modulus of `lab93SplittingSpec` equals `lab93Q = labQ1 * labQ2 * labQ3`. -/
@[simp] theorem lab93SplittingSpec_modulus : lab93SplittingSpec.modulus = lab93Q := by
  change (∏ i : Fin 3, ![labQ1, labQ2, labQ3] i) = labQ1 * labQ2 * labQ3
  rw [Fin.prod_univ_three]
  rfl

-- Non-vacuous `Lab-62` and `Lab-93` instantiations exercising `splittingRing_isUnit_linf_le_four`
-- and `ofIntPoly_eq_zero_iff_of_abs_lt` on the nonzero polynomial `X + 2`.
private example :
    let f : Fin 64 → ℤ := fun k => if k.val = 0 then 2 else if k.val = 1 then 1 else 0
    IsUnit (lab62SplittingSpec.ofIntPoly f) ∧ IsUnit (lab93SplittingSpec.ofIntPoly f) ∧
      lab62SplittingSpec.ofIntPoly f ≠ 0 ∧ lab93SplittingSpec.ofIntPoly f ≠ 0 := by
  intro f
  have hne : f ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [f, Fin.val_zero, ↓reduceIte, Pi.zero_apply] at h0
    norm_num at h0
  have hbd : ∀ k : Fin 64, |f k| ≤ (4 : ℕ) := fun k => by
    simp only [f, Nat.cast_ofNat]
    split_ifs <;> norm_num
  have hlt62 : ∀ k : Fin 64, |f k| < (lab62SplittingSpec.modulus : ℤ) := fun k =>
    (hbd k).trans_lt (by have := lab62SplittingSpec.modulus_gt_4096; omega)
  have hlt93 : ∀ k : Fin 64, |f k| < (lab93SplittingSpec.modulus : ℤ) := fun k =>
    (hbd k).trans_lt (by have := lab93SplittingSpec.modulus_gt_4096; omega)
  exact ⟨splittingRing_isUnit_linf_le_four lab62SplittingSpec hne hbd,
    splittingRing_isUnit_linf_le_four lab93SplittingSpec hne hbd,
    mt (lab62SplittingSpec.ofIntPoly_eq_zero_iff_of_abs_lt hlt62).mp hne,
    mt (lab93SplittingSpec.ofIntPoly_eq_zero_iff_of_abs_lt hlt93).mp hne⟩

end Cslib.Crypto.Protocols.Labrador
