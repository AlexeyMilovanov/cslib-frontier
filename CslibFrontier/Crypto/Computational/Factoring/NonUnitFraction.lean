/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Factoring
public import Mathlib.Data.Nat.Totient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# The expected non-unit fraction is negligible under integer factoring hardness

If a composite-modulus distribution `modGen : ℕ → PMF ℕ` satisfies `ModulusFactoringHard`, then the
expected non-unit fraction `n ↦ E_{N ← modGen n}[(N - φ(N)) / N]` is negligible, with no separate
lower-bound hypothesis on the prime-factor bit lengths.

For any composite modulus `N` (`1 < N` and `¬ N.Prime`), both `0` and `N.minFac` are distinct
non-units modulo `N`, so at least half of the `N - φ(N)` non-units in `ZMod N` are nonzero. Every
nonzero non-unit `r ∈ {1, …, N - 1}` yields a nontrivial factor `g = Nat.gcd r N` (`1 < g < N`),
so the uniform strict-PPT algorithm drawing `r ← ProbComp.sampleModNat (n + |N|) N` and outputting
`(Nat.gcd r N, N / Nat.gcd r N)` factors `N` with probability at least
`(N - φ(N)) / (2 * N) - 1 / 2 ^ n`. Averaging over `modGen n` bounds `expectedNonUnitFraction` by
twice the factoring success probability plus `2 / 2 ^ n`.

The composite-support hypothesis is necessary: `ModulusFactoringHard (fun _ => PMF.pure 2)` holds
vacuously because `2` has no nontrivial factorization, while `nonUnitFraction 2 = 1 / 2`.

## Main definitions

* `Cslib.Crypto.nonUnitFraction`: the fraction `(N - φ(N)) / N` of non-units in `ZMod N`.
* `Cslib.Crypto.expectedNonUnitFraction`: the expected non-unit fraction
  `E_{N ← modGen}[(N - φ(N)) / N]`.

## Main results

* `Cslib.Crypto.nonUnitFraction_le_one`, `Cslib.Crypto.coe_expectedNonUnitFraction`,
  `Cslib.Crypto.expectedNonUnitFraction_map`, `Cslib.Crypto.expectedNonUnitFraction_le_of_support`:
  basic properties and pushforward/support bounds for `nonUnitFraction` and
  `expectedNonUnitFraction`.
* `Cslib.Crypto.advantage_bind_le_add_mul_expectedNonUnitFraction`: averaging a pointwise
  `a + b * nonUnitFraction (modulus d)` advantage bound over `setup`.
* `Cslib.Crypto.ModulusFactoringHard.negligible_expectedNonUnitFraction`,
  `Cslib.Crypto.ModulusFactoringHard.negligible_nonUnitFraction`: `ModulusFactoringHard` on
  composite moduli implies that the expected (and deterministic-schedule) non-unit fraction is
  negligible.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Non-unit fraction and expectation helpers -/

/-- The fraction `(N - φ(N)) / N` of non-units in `ZMod N` (with value `0` at `N = 0`). -/
@[expose] noncomputable def nonUnitFraction (N : ℕ) : ℝ≥0 :=
  ((N - N.totient : ℕ) : ℝ≥0) / N

/-- The non-unit fraction of any natural number is at most `1`. -/
theorem nonUnitFraction_le_one (N : ℕ) : nonUnitFraction N ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.sub_le N N.totient)) zero_le

/-- The expected non-unit fraction `E_{N ← modGen}[(N - φ(N)) / N]` of a modulus law `modGen`. -/
@[expose] noncomputable def expectedNonUnitFraction (modGen : PMF ℕ) : ℝ≥0 :=
  (∑' N, modGen N * (nonUnitFraction N : ℝ≥0∞)).toNNReal

private theorem tsum_mul_nonUnitFraction_ne_top (modGen : PMF ℕ) :
    ∑' N, modGen N * (nonUnitFraction N : ℝ≥0∞) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp)
    (tsum_le_tsum fun N => mul_le_of_le_one_right zero_le
      (ENNReal.coe_le_one_iff.mpr (nonUnitFraction_le_one N)))

/-- Coercing `expectedNonUnitFraction modGen` to `ℝ≥0∞` recovers the underlying `tsum`. -/
theorem coe_expectedNonUnitFraction (modGen : PMF ℕ) :
    (expectedNonUnitFraction modGen : ℝ≥0∞) = ∑' N, modGen N * (nonUnitFraction N : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (tsum_mul_nonUnitFraction_ne_top modGen)

/-- Pushforward formula for `expectedNonUnitFraction` along `PMF.map`. -/
theorem expectedNonUnitFraction_map {α : Type*} (setup : PMF α) (f : α → ℕ) :
    expectedNonUnitFraction (setup.map f) =
      (∑' d, setup d * (nonUnitFraction (f d) : ℝ≥0∞)).toNNReal :=
  congrArg ENNReal.toNNReal
    (Probability.PMF.tsum_map_mul setup f fun N => (nonUnitFraction N : ℝ≥0∞))

/-- A pointwise upper bound on `nonUnitFraction` over `modGen.support` bounds
`expectedNonUnitFraction modGen`. -/
theorem expectedNonUnitFraction_le_of_support {modGen : PMF ℕ} {c : ℝ≥0}
    (h : ∀ N ∈ modGen.support, nonUnitFraction N ≤ c) :
    expectedNonUnitFraction modGen ≤ c := by
  rw [← ENNReal.coe_le_coe, coe_expectedNonUnitFraction]
  exact Probability.PMF.tsum_mul_le_of_support modGen fun N hN =>
    ENNReal.coe_le_coe.mpr (h N hN)

/-- If `Game.advantage (f d) (g d) ≤ a + b * nonUnitFraction (modulus d)` on every supported
parameter `d`, then averaging over `setup` yields advantage at most
`a + b * expectedNonUnitFraction (setup.map modulus)`. -/
theorem advantage_bind_le_add_mul_expectedNonUnitFraction {α : Type*} (setup : PMF α)
    (modulus : α → ℕ) (a b : ℝ≥0) (f g : α → Game)
    (h : ∀ d ∈ setup.support, Game.advantage (f d) (g d) ≤ a + b * nonUnitFraction (modulus d)) :
    Game.advantage (setup.bind f) (setup.bind g) ≤
      a + b * expectedNonUnitFraction (setup.map modulus) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_mul, coe_expectedNonUnitFraction,
    Probability.PMF.tsum_map_mul]
  exact Game.coe_advantage_bind_le_affine_tsum setup f g fun d hd => by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr (h d hd)

/-! ### Uniform strict-PPT GCD factoring reduction -/

/-- Uniform strict-PPT factoring adversary: draw `r ← ProbComp.sampleModNat (n + |N|) N`, set
`g = Nat.gcd r N`, and output `(g, N / g)`. -/
private noncomputable def gcdFactorAdversary (n N : ℕ) : ProbComp (ℕ × ℕ) := do
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  let g := Nat.gcd r N
  return (g, N / g)

private theorem isPPTOn_gcdFactorAdversary :
    IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => gcdFactorAdversary input.1 input.2) := by
  have _ := @isPPTOn_sampleModNat
  have _ := @ComputableInPolyTime.binary_gcd'
  have _ := @ComputableInPolyTime.binary_div'
  realize_ppt [gcdFactorAdversary]

private theorem factorCheck_of_nonzero_not_coprime {N r : ℕ} (hr0 : 0 < r) (hrN : r < N)
    (hnc : ¬ r.Coprime N) :
    1 < Nat.gcd r N ∧ 1 < N / Nat.gcd r N ∧ Nat.gcd r N * (N / Nat.gcd r N) = N := by
  set g := Nat.gcd r N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N hr0
  have hg_ne1 : g ≠ 1 := hnc
  have hg_le : g ≤ r := Nat.gcd_le_left N hr0
  have hmul : g * (N / g) = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right r N)
  refine ⟨by omega, ?_, hmul⟩
  by_contra hle
  have : N / g ≤ 1 := by omega
  nlinarith

/-- For any composite modulus `N` (`1 < N` and `¬ N.Prime`), at least half of the `N - φ(N)`
non-units in `ZMod N` are nonzero. -/
private theorem le_two_mul_card_nonzeroNonUnits {N : ℕ} [NeZero N] (hN : 1 < N) (hnp : ¬ N.Prime) :
    N - N.totient ≤
      2 * (Finset.univ.filter fun x : ZMod N => x ≠ 0 ∧ ¬ x.val.Coprime N).card := by
  classical
  let U : Finset (ZMod N) := Finset.univ.filter fun x => x.val.Coprime N
  let NonU : Finset (ZMod N) := Finset.univ.filter fun x => ¬ x.val.Coprime N
  let e : (ZMod N)ˣ ≃ U := ZMod.unitsEquivCoprime.trans
    (Equiv.subtypeEquivRight fun x => by simp [U])
  have hU : U.card = N.totient := by
    rw [← Fintype.card_coe U, ← Fintype.card_congr e, ZMod.card_units_eq_totient]
  have hNonU : NonU.card = N - N.totient := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      fun x : ZMod N => x.val.Coprime N
    rw [Finset.card_univ, ZMod.card] at h
    change U.card + NonU.card = N at h
    omega
  have h0mem : (0 : ZMod N) ∈ NonU := by
    simp only [NonU, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_zero,
      Nat.coprime_zero_left]
    omega
  have hS_eq :
      (Finset.univ.filter fun x : ZMod N => x ≠ 0 ∧ ¬ x.val.Coprime N) = NonU.erase 0 := by
    ext x
    simp [NonU]
  have hS_card :
      (Finset.univ.filter fun x : ZMod N => x ≠ 0 ∧ ¬ x.val.Coprime N).card = NonU.card - 1 := by
    rw [hS_eq, Finset.card_erase_of_mem h0mem]
  have hd_prime : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_lt : N.minFac < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.minFac_dvd N))
    fun heq => hnp (heq ▸ hd_prime)
  have hd_mem : (N.minFac : ZMod N) ∈
      Finset.univ.filter fun x : ZMod N => x ≠ 0 ∧ ¬ x.val.Coprime N := by
    have hval : (N.minFac : ZMod N).val = N.minFac := ZMod.val_natCast_of_lt hd_lt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h0 => hd_prime.ne_zero (by simpa [hval] using congrArg ZMod.val h0), ?_⟩
    rw [hval, Nat.Coprime, Nat.gcd_eq_left (Nat.minFac_dvd N)]
    exact hd_prime.ne_one
  have hS_pos := Finset.one_le_card.mpr ⟨_, hd_mem⟩
  omega

private theorem nonUnitFraction_le_two_mul_perMod {N n : ℕ} (hN : 1 < N) (hnp : ¬ N.Prime) :
    (nonUnitFraction N : ℝ≥0∞) ≤
      2 * ((ProbComp.eval (gcdFactorAdversary n N)).bind fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N))) true +
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let check (r : ℕ) : Bool :=
    decide (1 < Nat.gcd r N ∧ 1 < N / Nat.gcd r N ∧ Nat.gcd r N * (N / Nat.gcd r N) = N)
  let realG : Game :=
    (ProbComp.eval (ProbComp.sampleModNat (n + (encNat N).length) N)).bind fun r =>
      PMF.pure (check r)
  let idealG : Game := (PMF.uniformOfFintype (ZMod N)).bind fun x => PMF.pure (check x.val)
  let S := Finset.univ.filter fun x : ZMod N => x ≠ 0 ∧ ¬ x.val.Coprime N
  have hreal_eq :
      ((ProbComp.eval (gcdFactorAdversary n N)).bind fun ab =>
        PMF.pure (decide (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N))) = realG := by
    simp only [gcdFactorAdversary, realG, check, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
  have hsum : (S.card : ℝ≥0∞) / N ≤ idealG true := by
    simp only [idealG, PMF.bind_apply, tsum_fintype]
    calc (S.card : ℝ≥0∞) / N
        = ∑ _x ∈ S, (N : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ x ∈ S, PMF.uniformOfFintype (ZMod N) x * PMF.pure (check x.val) true := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx0, hnc⟩ := (Finset.mem_filter.mp hx).2
          simp [check, PMF.uniformOfFintype_apply, ZMod.card,
            factorCheck_of_nonzero_not_coprime
              (Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx0)) x.val_lt hnc]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hadv_enn : idealG true ≤ realG true + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h := Game.advantage_sampleModNat_zmod_le N n fun r => PMF.pure (check r)
    rw [Game.advantage_comm, Game.advantage, NNReal.nnDist_eq] at h
    simpa only [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using
      ENNReal.coe_le_coe.mpr (tsub_le_iff_left.mp ((le_max_left _ _).trans h))
  rw [hreal_eq]
  calc (nonUnitFraction N : ℝ≥0∞)
      = ((N - N.totient : ℕ) : ℝ≥0∞) / N := by
          rw [nonUnitFraction, ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega)),
            ENNReal.coe_natCast, ENNReal.coe_natCast]
    _ ≤ ((2 * S.card : ℕ) : ℝ≥0∞) / N :=
        ENNReal.div_le_div_right (by exact_mod_cast le_two_mul_card_nonzeroNonUnits hN hnp) _
    _ = 2 * ((S.card : ℝ≥0∞) / N) := by rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    _ ≤ 2 * (realG true + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hadv_enn) zero_le
    _ = 2 * realG true + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
          show (2 : ℝ≥0) * (1 / 2 ^ n) = 2 / 2 ^ n by ring]

private theorem expectedNonUnitFraction_le_two_mul_succProbability {modGen : ℕ → PMF ℕ} {n : ℕ}
    (hcomp : ∀ N ∈ (modGen n).support, 1 < N ∧ ¬ N.Prime) :
    expectedNonUnitFraction (modGen n) ≤
      2 * Game.succProbability (modulusFactoringGame modGen gcdFactorAdversary n) + 2 / 2 ^ n := by
  rw [← ENNReal.coe_le_coe, coe_expectedNonUnitFraction, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_ofNat, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  refine (Probability.PMF.tsum_mul_mono_support (modGen n) fun N hN =>
    nonUnitFraction_le_two_mul_perMod (n := n) (hcomp N hN).1 (hcomp N hN).2).trans_eq ?_
  exact Probability.PMF.tsum_mul_affine (modGen n) _ 2 ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)

/-- **Expected non-unit fraction is negligible under `ModulusFactoringHard`**: if `modGen` is
supported on composite moduli (`1 < N` and `¬ N.Prime`) and satisfies `ModulusFactoringHard`, then
`n ↦ expectedNonUnitFraction (modGen n)` is negligible, with no separate lower-bound hypothesis on
the prime factors. -/
theorem ModulusFactoringHard.negligible_expectedNonUnitFraction {modGen : ℕ → PMF ℕ}
    (hcomp : ∀ n, ∀ N ∈ (modGen n).support, 1 < N ∧ ¬ N.Prime)
    (hfac : ModulusFactoringHard modGen) :
    Negligible fun n => expectedNonUnitFraction (modGen n) := by
  have hA := hfac gcdFactorAdversary isPPTOn_gcdFactorAdversary
  negligible using fun n => expectedNonUnitFraction_le_two_mul_succProbability (hcomp n)

/-- Deterministic-schedule corollary of `ModulusFactoringHard.negligible_expectedNonUnitFraction`:
if `ModulusFactoringHard (fun n => PMF.pure (N n))` holds for a sequence of composite moduli `N n`,
then `n ↦ nonUnitFraction (N n)` is negligible. -/
theorem ModulusFactoringHard.negligible_nonUnitFraction {N : ℕ → ℕ}
    (hcomp : ∀ n, 1 < N n ∧ ¬ (N n).Prime)
    (hfac : ModulusFactoringHard fun n => PMF.pure (N n)) :
    Negligible fun n => nonUnitFraction (N n) := by
  refine (hfac.negligible_expectedNonUnitFraction fun n M hM => ?_).congr fun n => ?_
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hM
    exact hM ▸ hcomp n
  · simp [expectedNonUnitFraction, PMF.pure_apply]

/-! ### Boundary check: necessity of composite support -/

private example :
    ModulusFactoringHard (fun _ => PMF.pure 2) ∧
      expectedNonUnitFraction (PMF.pure 2) = 1 / 2 := by
  refine ⟨fun A _ => ?_, ?_⟩
  · have hzero : ∀ n,
        Game.succProbability (modulusFactoringGame (fun _ => PMF.pure 2) A n) = 0 := by
      intro n
      have hfalse : ∀ ab : ℕ × ℕ, ¬ (1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = 2) := by
        rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
        nlinarith
      simp [modulusFactoringGame, hfalse, Game.succProbability]
    exact negligible_zero.congr fun n => (hzero n).symm
  · rw [expectedNonUnitFraction]
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq, ENNReal.toNNReal_coe,
      nonUnitFraction, Nat.totient_two]
    norm_num

end Cslib.Crypto
