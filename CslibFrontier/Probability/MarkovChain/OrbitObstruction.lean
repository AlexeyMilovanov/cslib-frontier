/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.OrbitEntropy
public import CslibFrontier.Probability.MarkovChain.ObservableEntropySymm
public import CslibFrontier.Probability.MarkovChain.MetricSmoothing
import CslibFrontier.Probability.MarkovChain.PairLaw

/-!
# Placements of rotation orbits with a large Poincaré ratio

**[OpenAI2026HamiltonianPermanent, proof of Lemma 6.3].** Let `G` be a regular multigraph of degree
`D` on an alphabet of `n` letters, and consider the walk on rotation orbits of words of length `p`.
Suppose that in a family of Hadamard spaces without ports, every placement `g` of the orbits had
independent pair energy at most `b` times its walk energy. Smoothing the walk over `2 ⌈b⌉` lazy
steps gives an absolute comparison constant
(`Cslib.Probability.MarkovChain.energy_comparison_lazy_average`), and a step of the smoothed
walk has entropy at most `2⌈b⌉ + p + 2⌈b⌉ log₂ (D + 1)`
(`Cslib.RotationOrbit.entropy_cesaro_le`). Theorem 5.1 then bounds the entropy of an independent
orbit, which is at least `p log₂ n - log₂ p` (`Cslib.RotationOrbit.entropy_orbitLaw_ge`). For `n`
large this fails when `b` is a small multiple of `p log₂ n / log₂ (D + 1)`, so some placement has
a larger ratio (`Cslib.RotationOrbit.exists_large_ratio`).

## Main definitions

* `Cslib.RotationOrbit.indepEnergy`, `Cslib.RotationOrbit.walkEnergy`.

## Main results

* `Cslib.RotationOrbit.exists_large_ratio`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability Cslib.Probability.MarkovChain

namespace Cslib.RotationOrbit

variable {p : ℕ} [NeZero p] {A : Type} [Fintype A] [Nonempty A]
  {Dg : Type} [Fintype Dg] [Nonempty Dg] (G : RotationMap A Dg)

/-- The mean squared distance of two independent orbits of uniform words. -/
@[expose] noncomputable def indepEnergy {Y : Type*} [MetricSpace Y] (g : Orbit p A → Y) : ℝ :=
  ∑ v, ∑ w, ((orbitLaw p A) v).toReal * ((orbitLaw p A) w).toReal * dist (g v) (g w) ^ 2

/-- The mean squared distance along a stationary step of the walk on orbits. -/
@[expose] noncomputable def walkEnergy {Y : Type*} [MetricSpace Y] (g : Orbit p A → Y) : ℝ :=
  ∑ v, ∑ w, ((orbitLaw p A) v).toReal * (orbitWalk p G v w).toReal * dist (g v) (g w) ^ 2

/-- The constant of Theorem 5.1 times the smoothing constant. -/
abbrev C₂ : ℝ := 6 * 10 ^ 13 * 96

/-- The orbit walk preserves the law induced by a uniform word. -/
theorem orbitWalk_isStationary : (orbitWalk p G).IsStationary (orbitLaw p A) := by
  classical
  exact (orbitWalk_mk G).isStationary (RotationMap.isStationary_uniform_randomWalk (G := wordRot G))

/-- **A placement with a large ratio** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]: if
`log₂ n ≥ 16 C₂ (2 + log₂ (D + 1))`, some placement of the orbits in a member of a family without
ports has independent pair energy larger than `b` times its walk energy, where
`b = p log₂ n / (8 C₂ (1 + log₂ (D + 1)))`. -/
theorem exists_large_ratio {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteCAT0Space (X i)] (hno : ¬RotationMap.HasPorts X)
    (hn : 16 * C₂ * (2 + Real.logb 2 (Fintype.card Dg + 1)) ≤ Real.logb 2 (Fintype.card A)) :
    ∃ (k : ι) (g : Orbit p A → X k),
      (p * Real.logb 2 (Fintype.card A) / (8 * C₂ * (1 + Real.logb 2 (Fintype.card Dg + 1)))) *
        walkEnergy G g < indepEnergy g := by
  classical
  set L := Real.logb 2 (Fintype.card Dg + 1) with hL
  set ℓ := Real.logb 2 (Fintype.card A) with hℓ
  set b := p * ℓ / (8 * C₂ * (1 + L)) with hb
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    have : (1 : ℝ) ≤ Fintype.card Dg := by exact_mod_cast Fintype.card_pos
    linarith
  have hC₂ : (0 : ℝ) < C₂ := by norm_num
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hℓ0 : 0 < ℓ := by nlinarith
  have hb0 : 0 < b := by positivity
  by_contra hcon
  push Not at hcon
  -- the smoothing horizon
  set s := ⌈b⌉₊ with hs
  have hs0 : 0 < s := Nat.ceil_pos.2 hb0
  have hbs : b ≤ s := Nat.le_ceil b
  have hsb : (s : ℝ) < b + 1 := Nat.ceil_lt_add_one hb0.le
  have : NeZero (s + s) := ⟨by omega⟩
  set ρ := orbitLaw p A
  set W := orbitWalk p G
  set D' : MarkovChain (Orbit p A) := ⟨fun _ => ρ⟩
  have hDst : D'.IsStationary ρ := PMF.bind_const ρ ρ
  have hWst : W.IsStationary ρ := orbitWalk_isStationary G
  set P := cesaro W.lazy (s + s)
  have hPst : P.IsStationary ρ := hWst.lazy.cesaro (s + s)
  -- the comparison against the smoothed walk
  have hcomp : ∀ k (g : Orbit p A → X k),
      ∑ x, ∑ y, (ρ x).toReal * ((fun _ => ρ) x y).toReal * dist (g x) (g y) ^ 2 ≤
        96 * ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2 := by
    intro k g
    have h1 := energy_comparison_lazy_average hWst hDst (β := b) (fun y => by
      rw [crossEnergy_eq_sum, crossEnergy_eq_sum]
      exact hcon k y) hs0 g
    have hmax : max 2 (b / (2 * s)) = 2 := by
      refine max_eq_left ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [hmax, crossEnergy_eq_sum] at h1
    have h2 : (∑ j ∈ range (s + s), crossEnergy ρ (W.lazy ^ (j + 1)) g g) / (2 * s) =
        ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2 := by
      simp only [crossEnergy_eq_sum, P, cesaro_apply]
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ v, ∑ w, (ρ v).toReal *
        ((W.lazy ^ (j + 1)) v w).toReal * dist (g v) (g w) ^ 2), Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, Nat.cast_add]
      field_simp
      ring
    rw [h2] at h1
    change ∑ x, ∑ y, (ρ x).toReal * (ρ y).toReal * dist (g x) (g y) ^ 2 ≤ _
    linarith
  -- the entropy rate of the smoothed walk
  set a : ℝ := ((s + s : ℕ) + p) + (s + s : ℕ) * L
  have hrate : ∀ n, blockEntropy ρ P (fun v => v) n ≤
      a * n + Real.logb 2 (Fintype.card (Orbit p A)) := fun n => by
      refine (blockEntropy_le ρ P hPst _ n).trans ?_
      have : ∑ v, (ρ v).toReal * PMF.entropy (P v) ≤ a := by
        exact PMF.sum_mul_le ρ (fun v => PMF.entropy (P v)) a (entropy_cesaro_le G (s + s))
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hthm := conditionalEntropy_le_of_stationary_of_blockEntropy_le hno ρ P (fun _ => ρ) hPst hDst
    (by norm_num : (1 : ℝ) ≤ 96) hcomp (fun v => v) hrate
  have hleft : PMF.entropy ρ =
      PMF.conditionalEntropy (labelStep ρ (fun _ => ρ) fun v => v) := by
    unfold labelStep
    rw [PMF.conditionalEntropy_bind_pair ρ fun _ => ρ, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hlow := entropy_orbitLaw_ge (p := p) (A := A)
  rw [hleft] at hlow
  have hlogp : Real.logb 2 p ≤ p := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self.le
  -- arithmetic
  have hsL : ((s + s : ℕ) : ℝ) * (1 + L) ≤ 2 * (b + 1) * (1 + L) := by
    push_cast; nlinarith
  have hbL : (6 * 10 ^ 13 * 96 : ℝ) * (2 * b * (1 + L)) = p * ℓ / 4 := by
    rw [hb]; field_simp; ring
  have e1 := mul_le_mul_of_nonneg_left hsL (by norm_num : (0 : ℝ) ≤ 6 * 10 ^ 13 * 96)
  have e3 := mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ p)
  have e4 : L ≤ p * L := by nlinarith
  have hexp : (6 * 10 ^ 13 * 96 : ℝ) * (1 + a) = (6 * 10 ^ 13 * 96) * (1 + p) +
      (6 * 10 ^ 13 * 96) * (((s + s : ℕ) : ℝ) * (1 + L)) := by
    simp only [a]; ring
  have e2 : (6 * 10 ^ 13 * 96 : ℝ) * (2 * (b + 1) * (1 + L)) =
      p * ℓ / 4 + (6 * 10 ^ 13 * 96) * (2 * (1 + L)) := by
    rw [← hbL]; ring
  have e5 : p * (16 * C₂ * (2 + L)) = 16 * (6 * 10 ^ 13 * 96) * (2 * p + p * L) := by
    simp only [C₂]; ring
  linarith

end Cslib.RotationOrbit
