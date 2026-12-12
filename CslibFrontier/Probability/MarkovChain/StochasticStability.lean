/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import CslibFrontier.Probability.MarkovChain.HittingTime
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic stability of regularly perturbed finite Markov chains

This module develops an intermediate step for `#8639` (pending primary-source locator verification
and `register_result`) toward **stochastic stability** for regularly perturbed finite Markov
chains ([Young1993], [Ellison2000]), completely independent of any game-theoretic or oligopoly
model.

Given an unperturbed chain `P0 : MarkovChain S` on a finite state space `S`, a family
`P : ℝ → MarkovChain S` satisfies `IsRegularPerturbation P P0 cost` with integer-valued step
resistance `cost : S → S → ℕ∞` if:

* `P ε x y → P0 x y` as `ε → 0⁺`;
* `cost x y = 0 ↔ P0 x y ≠ 0`;
* for finite `cost x y = k`, `(P ε x y).toReal / ε ^ k` converges to a positive limit as `ε → 0⁺`,
  while transitions with `cost x y = ⊤` vanish for all sufficiently small `ε > 0`.

**Scope restrictions:** `IsRegularPerturbation` restricts resistances to integer values `ℕ∞` (rather
than general extended reals `[0, ∞]` in [Young1993] and [Ellison2000]) and does not require
irreducibility or ergodicity of `P ε` itself. Moreover,
`tendsto_stationary_one_of_coradius_lt_radius`
and `isStochasticallyStable_iff_eq_of_coradius_lt_radius` formalize only the **absorbing-singleton**
limit-set case (`Ω = {w}` with `∀ y ≠ w, P0 w y = 0`), leaving general limit sets `Ω` open for
`#8639`.

Using `List.getLastD` for path endpoints, Ellison's **radius** (`radius cost B w`) and
**coradius** (`coradius cost w`), Kac's formula (`IsStationary.mul_returnTime_eq_one`), and direct
induction on expected hitting times `(hittingTime (P ε) w x).toReal` along radius-level sets,
`tendsto_stationary_one_of_coradius_lt_radius` proves that whenever `w` is `P0`-absorbing, every
state in `B` reaches `w` along a zero-resistance path inside `B`, and
`coradius cost w < radius cost B w`, the stationary mass on `w` converges to `1` as `ε → 0⁺`, so
`w` is the unique stochastically stable state.

## Main definitions

* `Cslib.Probability.MarkovChain.pathResistance`: total resistance of a finite transition path.
* `Cslib.Probability.MarkovChain.minResistance`: minimum path resistance between two states.
* `Cslib.Probability.MarkovChain.coradius`, `Cslib.Probability.MarkovChain.radius`:
  Ellison's coradius and basin exit radius ([Ellison2000]).
* `Cslib.Probability.MarkovChain.IsRegularPerturbation`: integer-resistance regular perturbation of
  a Markov chain ([Young1993]; [Ellison2000]).
* `Cslib.Probability.MarkovChain.IsStochasticallyStable`: positive limiting stationary
  probability as `ε → 0⁺` ([Young1993]; [Ellison2000]).
* `Cslib.Probability.MarkovChain.IsMinimalClosedClass`: nonempty closed subsets with no proper
  nonempty closed subset (corresponding to recurrent communicating classes on finite state spaces).

## Main results

* `Cslib.Probability.MarkovChain.exists_isStationary`,
  `Cslib.Probability.MarkovChain.exists_unique_isStationary_of_pow_pos`: every finite nonempty
  Markov chain has a stationary distribution, which is unique whenever some power `P ^ K` is
  strictly positive everywhere.
* `Cslib.Probability.MarkovChain.tendsto_stationary_one_of_coradius_lt_radius`,
  `Cslib.Probability.MarkovChain.tendsto_stationary_zero_of_ne`,
  `Cslib.Probability.MarkovChain.isStochasticallyStable_iff_eq_of_coradius_lt_radius`:
  absorbing-singleton specialization of Ellison's Radius–Coradius Theorem ([Ellison2000];
  intermediate step for `#8639`, primary-source locators unverified).

## References

* [G. Ellison, *Basins of Attraction, Long-Run Stochastic Stability, and the Speed of Step-by-Step
  Evolution*][Ellison2000]
* [H. P. Young, *The Evolution of Conventions*][Young1993]
-/

public section

namespace Cslib.Probability.MarkovChain

open Finset Filter
open scoped ENNReal Topology Cslib.Probability.PMF

/-! ### Path resistance, radius, and coradius -/

section Resistance

variable {S : Type*}

/-- Total resistance of traversing the path from `x` through `xs` under edge resistance
`cost`. -/
@[expose] def pathResistance (cost : S → S → ℕ∞) (x : S) : List S → ℕ∞
  | [] => 0
  | y :: ys => cost x y + pathResistance cost y ys

@[simp] theorem pathResistance_nil (cost : S → S → ℕ∞) (x : S) :
    pathResistance cost x [] = 0 := rfl

@[simp] theorem pathResistance_cons (cost : S → S → ℕ∞) (x y : S) (ys : List S) :
    pathResistance cost x (y :: ys) = cost x y + pathResistance cost y ys := rfl

theorem pathResistance_append (cost : S → S → ℕ∞) (x : S) (xs ys : List S) :
    pathResistance cost x (xs ++ ys) =
      pathResistance cost x xs + pathResistance cost (xs.getLastD x) ys := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    simp only [List.cons_append, pathResistance_cons, List.getLastD_cons, ih, add_assoc]

/-- Minimum path resistance from `x` to `y` under `cost`. -/
noncomputable def minResistance (cost : S → S → ℕ∞) (x y : S) : ℕ∞ :=
  ⨅ (xs : List S) (_ : xs.getLastD x = y), pathResistance cost x xs

theorem minResistance_le_of_path {cost : S → S → ℕ∞} {x y : S} {xs : List S}
    (h : xs.getLastD x = y) : minResistance cost x y ≤ pathResistance cost x xs :=
  iInf₂_le xs h

theorem le_minResistance_iff {cost : S → S → ℕ∞} {x y : S} {r : ℕ∞} :
    r ≤ minResistance cost x y ↔
      ∀ xs : List S, xs.getLastD x = y → r ≤ pathResistance cost x xs :=
  le_iInf₂_iff

@[simp] theorem minResistance_self (cost : S → S → ℕ∞) (x : S) : minResistance cost x x = 0 :=
  le_antisymm ((minResistance_le_of_path List.getLastD_nil).trans_eq (pathResistance_nil cost x))
    zero_le

theorem minResistance_le_cost (cost : S → S → ℕ∞) (x y : S) :
    minResistance cost x y ≤ cost x y := by
  refine (minResistance_le_of_path (xs := [y]) (by simp)).trans_eq ?_
  simp

theorem minResistance_triangle (cost : S → S → ℕ∞) (x y z : S) :
    minResistance cost x z ≤ minResistance cost x y + minResistance cost y z := by
  simp only [minResistance, ENat.iInf₂_add, ENat.add_iInf₂]
  refine le_iInf₂ fun ys hys => le_iInf₂ fun xs hxs => ?_
  refine (iInf₂_le (xs ++ ys) (by rw [List.getLastD_append, hxs, hys])).trans_eq ?_
  rw [pathResistance_append, hxs]

/-- Ellison's **coradius** of state `w`: the worst-case minimum resistance from any state `x` to
`w` ([Ellison2000]). -/
noncomputable def coradius (cost : S → S → ℕ∞) (w : S) : ℕ∞ :=
  ⨆ x : S, minResistance cost x w

theorem minResistance_le_coradius (cost : S → S → ℕ∞) (x w : S) :
    minResistance cost x w ≤ coradius cost w :=
  le_iSup (fun y => minResistance cost y w) x

theorem coradius_le_iff {cost : S → S → ℕ∞} {w : S} {r : ℕ∞} :
    coradius cost w ≤ r ↔ ∀ x : S, minResistance cost x w ≤ r :=
  iSup_le_iff

/-- Minimum resistance of any path starting at `x` and ending outside `B`; when `x = w ∈ B`, this
is Ellison's **radius** of the basin `B` ([Ellison2000]). -/
noncomputable def radius (cost : S → S → ℕ∞) (B : Set S) (x : S) : ℕ∞ :=
  ⨅ (xs : List S) (_ : xs.getLastD x ∉ B), pathResistance cost x xs

theorem radius_le_of_path {cost : S → S → ℕ∞} {B : Set S} {x : S} {xs : List S}
    (h : xs.getLastD x ∉ B) : radius cost B x ≤ pathResistance cost x xs :=
  iInf₂_le xs h

theorem le_radius_iff {cost : S → S → ℕ∞} {B : Set S} {x : S} {r : ℕ∞} :
    r ≤ radius cost B x ↔ ∀ xs : List S, xs.getLastD x ∉ B → r ≤ pathResistance cost x xs :=
  le_iInf₂_iff

theorem radius_le_cost_of_notMem {cost : S → S → ℕ∞} {B : Set S} {x y : S} (hy : y ∉ B) :
    radius cost B x ≤ cost x y := by
  refine (radius_le_of_path (xs := [y]) (by simpa using hy)).trans_eq ?_
  simp

theorem radius_le_add_radius (cost : S → S → ℕ∞) (B : Set S) (x : S) (xs : List S) :
    radius cost B x ≤ pathResistance cost x xs + radius cost B (xs.getLastD x) := by
  simp only [radius, ENat.add_iInf₂]
  refine le_iInf₂ fun ys hys => ?_
  refine (iInf₂_le (xs ++ ys) (by
    rw [List.getLastD_append]
    exact hys)).trans_eq ?_
  rw [pathResistance_append]

theorem radius_le_cost_add_radius (cost : S → S → ℕ∞) (B : Set S) (x y : S) :
    radius cost B x ≤ cost x y + radius cost B y := by
  simpa using radius_le_add_radius cost B x [y]

end Resistance

/-! ### Regular perturbations and stochastic stability -/

section Definitions

variable {S : Type*}

/-- A family of Markov chains `P ε` is an integer-resistance **regular perturbation** of `P0` with
transition resistance `cost : S → S → ℕ∞` ([Young1993]; [Ellison2000]) if `P ε → P0` as `ε → 0⁺`,
`cost x y = 0 ↔ P0 x y ≠ 0`, each finite-resistance transition scales as `Θ(ε ^ k)`, and
infinite-resistance transitions vanish for all sufficiently small `ε > 0`. This specialization
restricts resistances to `ℕ∞` (rather than `[0, ∞]`) and does not require irreducibility of
`P ε`. -/
structure IsRegularPerturbation (P : ℝ → MarkovChain S) (P0 : MarkovChain S)
    (cost : S → S → ℕ∞) : Prop where
  /-- Transition probabilities converge to `P0` as `ε → 0⁺`. -/
  tendsto_zero : ∀ x y, Tendsto (fun ε => (P ε x y).toReal) (𝓝[>] 0) (𝓝 (P0 x y).toReal)
  /-- Unperturbed positive-probability transitions are precisely those of resistance `0`. -/
  cost_zero_iff : ∀ x y, cost x y = 0 ↔ P0 x y ≠ 0
  /-- Finite-resistance transitions scale asymptotically as `L * ε ^ k` with `L > 0`. -/
  scaling_finite : ∀ x y (k : ℕ), cost x y = k →
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun ε => (P ε x y).toReal / ε ^ k) (𝓝[>] 0) (𝓝 L)
  /-- Infinite-resistance transitions have probability `0` near `0⁺`. -/
  scaling_top : ∀ x y, cost x y = ⊤ → ∀ᶠ ε in 𝓝[>] 0, P ε x y = 0

/-- A state `x` is **stochastically stable** under stationary distributions `π ε` if its
stationary mass converges to a strictly positive limit as `ε → 0⁺` ([Young1993]; [Ellison2000]). -/
@[expose] def IsStochasticallyStable (π : ℝ → PMF S) (x : S) : Prop :=
  ∃ p : ℝ, 0 < p ∧ Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 p)

theorem IsStochasticallyStable.not_tendsto_zero {π : ℝ → PMF S} {x : S}
    (h : IsStochasticallyStable π x) :
    ¬ Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 0) := by
  rintro h0
  obtain ⟨p, hp, hp_tend⟩ := h
  exact hp.ne' (tendsto_nhds_unique hp_tend h0)

/-- A nonempty subset of states `C` is a **minimal closed class** of a Markov chain `P` if `C` is
closed under positive-probability transitions and contains no proper nonempty closed subset. On
finite state spaces, minimal closed classes coincide with recurrent communicating classes
(whereas on
infinite spaces such as the simple random walk on `ℤ³`, `Set.univ` is minimal closed yet
transient). -/
@[expose] def IsMinimalClosedClass (P : MarkovChain S) (C : Set S) : Prop :=
  (C.Nonempty ∧ ∀ x ∈ C, ∀ y, P x y ≠ 0 → y ∈ C) ∧
    ∀ C' : Set S, (C'.Nonempty ∧ ∀ x ∈ C', ∀ y, P x y ≠ 0 → y ∈ C') → C' ⊆ C → C' = C

end Definitions

/-! ### Existence and uniqueness of stationary distributions -/

section StationaryExistence

open Cslib.Probability.PMF

/-- Every Markov chain on a nonempty finite state space admits a stationary distribution. -/
theorem exists_isStationary {S : Type*} [Finite S] [Nonempty S] (P : MarkovChain S) :
    ∃ π : PMF S, P.IsStationary π := by
  classical
  let _ := Fintype.ofFinite S
  let M : Matrix S S ℝ := Matrix.of fun x y => (P x y).toReal
  have hM : M ∈ Matrix.rowStochastic ℝ S :=
    Matrix.mem_rowStochastic_iff_sum.2
      ⟨fun _ _ => ENNReal.toReal_nonneg, fun x => sum_toReal (P x)⟩
  obtain ⟨p, hp0, hp1, hp_fix⟩ := Matrix.exists_vecMul_eq_self_of_mem_rowStochastic hM
  refine ⟨ofRealWeights ⟨hp0, hp1⟩, ?_⟩
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp ?_
  rw [bind_apply_toReal, ofRealWeights_toReal]
  simpa only [ofRealWeights_toReal, Matrix.vecMul, dotProduct, M, Matrix.of_apply] using
    congrFun hp_fix y

/-- **Existence and uniqueness of a stationary distribution**: if some power `P ^ K` of a Markov
chain on a nonempty finite state space has strictly positive entries everywhere, then `P` has a
unique stationary distribution. -/
theorem exists_unique_isStationary_of_pow_pos {S : Type*} [Finite S] [Nonempty S]
    (P : MarkovChain S) {K : ℕ} (hpos : ∀ x y : S, 0 < (P ^ K) x y) :
    ∃! π : PMF S, P.IsStationary π := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨π, hπ⟩ := exists_isStationary P
  let Q : MarkovChain S := P ^ K
  have hdist_lt (x₁ x₂ : S) : dist (Q x₁) (Q x₂) < 1 := by
    obtain ⟨y₀⟩ := ‹Nonempty S›
    have hlt_y₀ : |(Q x₁ y₀).toReal - (Q x₂ y₀).toReal| <
        (Q x₁ y₀).toReal + (Q x₂ y₀).toReal := by
      have h1 : 0 < (Q x₁ y₀).toReal := ENNReal.toReal_pos (hpos x₁ y₀).ne' (PMF.apply_ne_top _ _)
      have h2 : 0 < (Q x₂ y₀).toReal := ENNReal.toReal_pos (hpos x₂ y₀).ne' (PMF.apply_ne_top _ _)
      rcases le_total (Q x₁ y₀).toReal (Q x₂ y₀).toReal with h | h
      · rw [abs_of_nonpos (sub_nonpos.2 h)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        linarith
    have hsum_lt : ∑ y : S, |(Q x₁ y).toReal - (Q x₂ y).toReal| <
        ∑ y : S, ((Q x₁ y).toReal + (Q x₂ y).toReal) :=
      Finset.sum_lt_sum
        (fun y _ => (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
        ⟨y₀, Finset.mem_univ y₀, hlt_y₀⟩
    rw [Finset.sum_add_distrib, sum_toReal, sum_toReal] at hsum_lt
    rw [dist_eq]
    linarith
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : S × S => dist (Q p.1) (Q p.2))
  have hc_lt : c < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun p _ => hdist_lt p.1 p.2
  refine ⟨π, hπ, fun π' hπ' => ?_⟩
  have hle : dist π' π ≤ c * dist π' π := by
    have hc_bound (x₁ x₂ : S) : dist (Q x₁) (Q x₂) ≤ c :=
      Finset.le_sup' (fun p : S × S => dist (Q p.1) (Q p.2)) (Finset.mem_univ (x₁, x₂))
    have hbind := dist_bind_le_mul π' π Q hc_bound
    simpa only [show π'.bind Q = π' from hπ'.bind_pow K,
      show π.bind Q = π from hπ.bind_pow K, mul_comm] using hbind
  exact eq_of_dist_eq_zero (by nlinarith [dist_nonneg (x := π') (y := π)])

end StationaryExistence

/-! ### Absorbing-singleton Radius–Coradius Theorem via hitting-time induction -/

section RadiusCoradius

section Helpers

open Cslib.Probability.PMF

variable {S : Type*}

private theorem radius_sub_le_of_cost_eq {cost : S → S → ℕ∞} {B : Set S} {y z : S}
    {R d : ℕ} (hyR : (R : ℕ∞) ≤ radius cost B y) (hd : cost y z = d) (hdR : d < R) :
    ((R - d : ℕ) : ℕ∞) ≤ radius cost B z := by
  have htri := (hyR.trans (radius_le_cost_add_radius cost B y z)).trans_eq (by rw [hd])
  have hR_eq : (R : ℕ∞) = d + ((R - d : ℕ) : ℕ∞) := by
    norm_cast
    omega
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top d)).mp (hR_eq ▸ htri)

private noncomputable def pathProbReal (P : MarkovChain S) : S → List S → ℝ
  | _, [] => 1
  | x, y :: ys => (P x y).toReal * pathProbReal P y ys

private theorem pathProbReal_nonneg (P : MarkovChain S) (x : S) (xs : List S) :
    0 ≤ pathProbReal P x xs := by
  induction xs generalizing x with
  | nil => exact zero_le_one
  | cons y ys ih => exact mul_nonneg ENNReal.toReal_nonneg (ih y)

private theorem pathProbReal_le_one (P : MarkovChain S) (x : S) (xs : List S) :
    pathProbReal P x xs ≤ 1 := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons y ys ih =>
    exact (mul_le_mul (toReal_apply_le_one (P x) y) (ih y)
      (pathProbReal_nonneg P y ys) zero_le_one).trans_eq (one_mul 1)

private theorem pathProbReal_ge_of_bounds {P : MarkovChain S} {cost : S → S → ℕ∞}
    {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlow : ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P x y).toReal)
    {x : S} (xs : List S) {d : ℕ} (hd : pathResistance cost x xs ≤ d) :
    a₀ ^ xs.length * ε ^ d ≤ pathProbReal P x xs := by
  induction xs generalizing x d with
  | nil => simpa [pathProbReal] using pow_le_one₀ hε0 hε1
  | cons y ys ih =>
    simp only [pathResistance_cons] at hd
    have hxy_ne : cost x y ≠ ⊤ := fun htop => by simp [htop] at hd
    have hys_ne : pathResistance cost y ys ≠ ⊤ := fun htop => by simp [htop] at hd
    let k := (cost x y).toNat
    let d' := (pathResistance cost y ys).toNat
    have hk : cost x y = k := (ENat.natCast_toNat hxy_ne).symm
    have hd' : pathResistance cost y ys = d' := (ENat.natCast_toNat hys_ne).symm
    have hsum : k + d' ≤ d := ENat.natCast_le_natCast.mp
      (by simpa [ENat.natCast_add, hk, hd'] using hd)
    have hstep : a₀ * ε ^ k ≤ (P x y).toReal := hlow x y k hk
    have htail : a₀ ^ ys.length * ε ^ d' ≤ pathProbReal P y ys := ih hd'.le
    calc a₀ ^ (y :: ys).length * ε ^ d
        ≤ a₀ ^ (y :: ys).length * ε ^ (k + d') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 hε1 hsum) (pow_nonneg ha₀.le _)
      _ = (a₀ * ε ^ k) * (a₀ ^ ys.length * ε ^ d') := by
          simp only [List.length_cons, pow_succ', pow_add]
          ring
      _ ≤ (P x y).toReal * pathProbReal P y ys :=
          mul_le_mul hstep htail (mul_nonneg (pow_nonneg ha₀.le _) (pow_nonneg hε0 d'))
            ENNReal.toReal_nonneg

private theorem exists_reach_path_le (cost : S → S → ℕ∞) (w : S) {r : ℕ}
    (hcor_le : coradius cost w ≤ r) (x : S) :
    ∃ xs : List S, xs.getLastD x = w ∧ pathResistance cost x xs ≤ r := by
  have hlt_R : minResistance cost x w < (r + 1 : ℕ∞) :=
    ((minResistance_le_coradius cost x w).trans hcor_le).trans_lt
      (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self r))
  unfold minResistance at hlt_R
  rw [iInf_lt_iff] at hlt_R
  obtain ⟨xs, hres⟩ := hlt_R
  rw [iInf_lt_iff] at hres
  exact ⟨xs, hres.1, ENat.lt_natCast_add_one_iff.1 hres.2⟩

private theorem pow_mul_div_pow {ε C : ℝ} (hε : 0 < ε) {a b c : ℕ} (hab : a + b = c) :
    ε ^ a * (C / ε ^ c) = C / ε ^ b := by
  subst hab
  rw [pow_add, mul_div_assoc', mul_comm (ε ^ a) C, mul_comm (ε ^ a) (ε ^ b),
    mul_div_mul_right _ _ (pow_pos hε a).ne']

private theorem hittingTime_toReal_step_le [Fintype S] [DecidableEq S] (P : MarkovChain S)
    {w u : S} (huw : u ≠ w) (hfin : ∀ v : S, hittingTime P w v ≠ ⊤)
    (Q : Set S) [DecidablePred (· ∈ Q)] {M A : ℝ}
    (hbound : ∀ z ∈ Q, (hittingTime P w z).toReal ≤ M)
    (houtside : 1 + ∑ z : S, (if z ∈ Q then 0 else (P u z).toReal * (hittingTime P w z).toReal) ≤ A)
    {v : S} (hvQ : v ∈ Q) :
    (hittingTime P w u).toReal ≤
      (P u v).toReal * (hittingTime P w v).toReal + (1 - (P u v).toReal) * M + A := by
  have hsum_ne : (∑ z : S, P u z * hittingTime P w z) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun z _ =>
      ENNReal.mul_lt_top (PMF.apply_ne_top _ z).lt_top (hfin z).lt_top).ne
  have heq : (hittingTime P w u).toReal =
      1 + ∑ z : S, (P u z).toReal * (hittingTime P w z).toReal := by
    rw [hittingTime_eq_of_ne huw, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
      ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ z) (hfin z)]
    simp_rw [ENNReal.toReal_mul]
  have hterm (z : S) : (P u z).toReal * (hittingTime P w z).toReal ≤
      (if z ∈ Q then (P u z).toReal * M else 0) +
        (if z ∈ Q then 0 else (P u z).toReal * (hittingTime P w z).toReal) := by
    by_cases hz : z ∈ Q
    · simp only [hz, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hbound z hz) ENNReal.toReal_nonneg
    · simp [hz]
  have hsum_Q : ∑ z ∈ univ.erase v, (if z ∈ Q then (P u z).toReal * M else 0) ≤
      (1 - (P u v).toReal) * M := by
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hbound v hvQ)
    calc ∑ z ∈ univ.erase v, (if z ∈ Q then (P u z).toReal * M else 0)
        ≤ ∑ z ∈ univ.erase v, (P u z).toReal * M := sum_le_sum fun z _ => by
            split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg hM0]
      _ = (∑ z ∈ univ.erase v, (P u z).toReal) * M := (sum_mul _ _ _).symm
      _ = (1 - (P u v).toReal) * M := by
          have hsum := sum_toReal (P u)
          rw [← add_sum_erase _ _ (mem_univ v)] at hsum
          rw [show ∑ z ∈ univ.erase v, (P u z).toReal = 1 - (P u v).toReal by linarith]
  have hsum_out : ∑ z ∈ univ.erase v,
      (if z ∈ Q then 0 else (P u z).toReal * (hittingTime P w z).toReal) ≤
      ∑ z : S, (if z ∈ Q then 0 else (P u z).toReal * (hittingTime P w z).toReal) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [heq, ← add_sum_erase _ _ (mem_univ v)]
  have hle_split := sum_le_sum fun z (_ : z ∈ univ.erase v) => hterm z
  rw [sum_add_distrib] at hle_split
  linarith

private theorem hit_le_one_sub_mul_max_add (H : S → ℝ) (P : MarkovChain S) (Q : Set S)
    {w : S} (hw : H w = 0) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hstep : ∀ u ∈ Q, u ≠ w → ∀ v ∈ Q,
      H u ≤ (P u v).toReal * H v + (1 - (P u v).toReal) * M + A)
    (x : S) (hxQ : x ∈ Q) (xs : List S) (hxsQ : ∀ z ∈ xs, z ∈ Q) (hlast : xs.getLastD x = w) :
    H x ≤ (1 - pathProbReal P x xs) * M + (xs.length : ℝ) * A := by
  induction xs generalizing x with
  | nil =>
    have hx : x = w := by simpa using hlast
    simp [hx, hw, pathProbReal]
  | cons y ys ih =>
    have hyQ : y ∈ Q := hxsQ y List.mem_cons_self
    have hysQ : ∀ z ∈ ys, z ∈ Q := fun z hz => hxsQ z (List.mem_cons_of_mem y hz)
    rcases eq_or_ne x w with rfl | hxw
    · have h1 : 0 ≤ 1 - pathProbReal P x (y :: ys) := sub_nonneg.2 (pathProbReal_le_one P x _)
      rw [hw]
      positivity
    · have hIH := ih y hyQ hysQ (by simpa only [List.getLastD_cons] using hlast)
      have hxy0 : 0 ≤ (P x y).toReal := ENNReal.toReal_nonneg
      have hxy1 : (P x y).toReal ≤ 1 := toReal_apply_le_one (P x) y
      calc H x ≤ (P x y).toReal * H y + (1 - (P x y).toReal) * M + A := hstep x hxQ hxw y hyQ
        _ ≤ (P x y).toReal * ((1 - pathProbReal P y ys) * M + (ys.length : ℝ) * A) +
              (1 - (P x y).toReal) * M + A := by
            gcongr
        _ = (1 - pathProbReal P x (y :: ys)) * M + ((P x y).toReal * ys.length + 1) * A := by
            simp only [pathProbReal]
            ring
        _ ≤ (1 - pathProbReal P x (y :: ys)) * M + ((y :: ys).length : ℝ) * A := by
            have hlen_le : (P x y).toReal * ys.length + 1 ≤ ((y :: ys).length : ℝ) := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              nlinarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen_le hA)

private theorem max_hittingTime_toReal_le_of_paths [Fintype S] [DecidableEq S] (P : MarkovChain S)
    {w : S} (hfin : ∀ v : S, hittingTime P w v ≠ ⊤) (Q : Set S) [DecidablePred (· ∈ Q)]
    (hwQ : w ∈ Q) {K : ℕ} {p_min A : ℝ} (hp_pos : 0 < p_min) (hA : 0 ≤ A)
    (hpaths : ∀ x ∈ Q, ∃ xs : List S, xs.getLastD x = w ∧ xs.length ≤ K ∧
      p_min ≤ pathProbReal P x xs ∧ ∀ z ∈ xs, z ∈ Q)
    (houtside : ∀ u ∈ Q, u ≠ w →
      1 + ∑ z : S, (if z ∈ Q then 0 else (P u z).toReal * (hittingTime P w z).toReal) ≤ A) :
    ∀ x ∈ Q, (hittingTime P w x).toReal ≤ (K : ℝ) * A / p_min := by
  have : Nonempty S := ⟨w⟩
  let H (x : S) : ℝ := (hittingTime P w x).toReal
  have hHw : H w = 0 := by simp [H, hittingTime_self]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun u : S => if u ∈ Q then H u else 0
  have hbound (z : S) (hz : z ∈ Q) : H z ≤ M := by
    simpa [hz] using Finset.le_sup' (f := fun u : S => if u ∈ Q then H u else 0) (mem_univ z)
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hbound w hwQ)
  obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun u : S => if u ∈ Q then H u else 0
  have hM_le : M ≤ (K : ℝ) * A / p_min := by
    by_cases huQ : u ∈ Q
    · have hMu : M = H u := by simpa [huQ] using hu_eq
      obtain ⟨xs, hlast, hlen, hp, hxsQ⟩ := hpaths u huQ
      have hstep : ∀ z ∈ Q, z ≠ w → ∀ v ∈ Q,
          H z ≤ (P z v).toReal * H v + (1 - (P z v).toReal) * M + A :=
        fun z hz hzw v hv => hittingTime_toReal_step_le P hzw hfin Q hbound (houtside z hz hzw) hv
      have hhit := hit_le_one_sub_mul_max_add H P Q hHw hM0 hA hstep u huQ xs hxsQ hlast
      rw [← hMu] at hhit
      have hpM : M ≤ (1 - p_min) * M + (K : ℝ) * A :=
        hhit.trans (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) hM0)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hA))
      exact (le_div_iff₀ hp_pos).2 (by linarith)
    · have hM0' : M = 0 := by simpa [huQ] using hu_eq
      rw [hM0']
      positivity
  exact fun x hx => (hbound x hx).trans hM_le

private theorem exists_regular_bounds [Finite S] [Nonempty S] {P : ℝ → MarkovChain S}
    {P0 : MarkovChain S} {cost : S → S → ℕ∞} (hreg : IsRegularPerturbation P P0 cost) :
    ∃ a₀ b₀ δ₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y : S,
        (cost x y = ⊤ → P ε x y = 0) ∧
        (∀ k : ℕ, cost x y = k →
          a₀ * ε ^ k ≤ (P ε x y).toReal ∧ (P ε x y).toReal ≤ b₀ * ε ^ k) := by
  classical
  let _ := Fintype.ofFinite S
  have hpair : ∀ p : S × S, ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧
      ∀ᶠ ε in 𝓝[>] 0,
        (cost p.1 p.2 = ⊤ → P ε p.1 p.2 = 0) ∧
        (∀ k : ℕ, cost p.1 p.2 = k →
          a * ε ^ k ≤ (P ε p.1 p.2).toReal ∧ (P ε p.1 p.2).toReal ≤ b * ε ^ k) := by
    intro ⟨x, y⟩
    rcases eq_or_ne (cost x y) ⊤ with htop | hne
    · refine ⟨1, 1, one_pos, le_rfl, ?_⟩
      filter_upwards [hreg.scaling_top x y htop] with ε h0
      exact ⟨fun _ => h0, fun k hk => absurd (htop.symm.trans hk) (ENat.natCast_ne_top k).symm⟩
    · let k₀ := (cost x y).toNat
      have hk₀ : cost x y = k₀ := (ENat.natCast_toNat hne).symm
      obtain ⟨L, hL, hL_tend⟩ := hreg.scaling_finite x y k₀ hk₀
      refine ⟨L / 2, max 1 (2 * L), half_pos hL, le_max_left _ _, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        hL_tend.eventually (Ioo_mem_nhds (a := L / 2) (b := 2 * L)
          (half_lt_self hL) (by linarith))] with ε (hε : 0 < ε) hIoo
      refine ⟨fun htop => absurd htop hne, fun k hk => ?_⟩
      have hpow : 0 < ε ^ k₀ := pow_pos hε k₀
      rw [ENat.natCast_inj.mp (hk.symm.trans hk₀)]
      exact ⟨(le_div_iff₀ hpow).mp hIoo.1.le,
        ((div_le_iff₀ hpow).mp hIoo.2.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * L)) hpow.le)⟩
  choose a b ha hb hev using hpair
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ :=
    (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mp (eventually_all.2 hev)
  let a₀ := min 1 (Finset.univ.inf' Finset.univ_nonempty a)
  let b₀ := max 1 (Finset.univ.sup' Finset.univ_nonempty b)
  refine ⟨a₀, b₀, δ₀,
    lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => ha p),
    min_le_left _ _, le_max_left _ _, hδ₀.1, hδ₀.2, fun ε hε x y => ?_⟩
  have hxy := hδ₀_sub hε (x, y)
  refine ⟨hxy.1, fun k hk => ?_⟩
  have ha_le : a₀ ≤ a (x, y) := (min_le_right _ _).trans (Finset.inf'_le a (mem_univ (x, y)))
  have hb_le : b (x, y) ≤ b₀ := (le_sup' b (mem_univ (x, y))).trans (le_max_right _ _)
  exact ⟨(mul_le_mul_of_nonneg_right ha_le (pow_nonneg hε.1.le k)).trans (hxy.2 k hk).1,
    (hxy.2 k hk).2.trans (mul_le_mul_of_nonneg_right hb_le (pow_nonneg hε.1.le k))⟩

private theorem exists_global_hittingTime_bound [Fintype S] [DecidableEq S]
    {P : ℝ → MarkovChain S} {cost : S → S → ℕ∞} (w : S) {a₀ δ₀ : ℝ}
    (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1) (hδ₀_le : δ₀ ≤ 1)
    (hlow : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P ε x y).toReal)
    {r : ℕ} (hcor_le : coradius cost w ≤ r) :
    ∃ C_hit : ℝ, 0 < C_hit ∧ ∀ ε ∈ Set.Ioo 0 δ₀,
      (∀ x : S, hittingTime (P ε) w x ≠ ⊤) ∧
      (∀ x : S, (hittingTime (P ε) w x).toReal ≤ C_hit / ε ^ r) := by
  choose xs_reach hxs_last hxs_res using exists_reach_path_le cost w hcor_le
  let K : ℕ := Finset.univ.sup fun x : S => (xs_reach x).length
  let C_hit : ℝ := ((K + 1 : ℕ) : ℝ) / a₀ ^ K
  have hreach_of_res {ε : ℝ} (hε : ε ∈ Set.Ioo 0 δ₀) (x : S) (xs : List S)
      (hlast : xs.getLastD x = w) (hres : pathResistance cost x xs ≠ ⊤) :
      Relation.ReflTransGen (fun a b => P ε a b ≠ 0) x w := by
    induction xs generalizing x with
    | nil => exact (by simpa using hlast : x = w) ▸ Relation.ReflTransGen.refl
    | cons y ys ih =>
      simp only [pathResistance_cons] at hres
      have hxy : cost x y ≠ ⊤ := (WithTop.add_ne_top.1 hres).1
      have hpos : 0 < (P ε x y).toReal :=
        (mul_pos ha₀_pos (pow_pos hε.1 _)).trans_le
          (hlow ε hε x y (cost x y).toNat (ENat.natCast_toNat hxy).symm)
      have hne0 : P ε x y ≠ 0 := fun h0 => by simp [h0] at hpos
      exact Relation.ReflTransGen.head hne0 (ih y (by simpa only [List.getLastD_cons] using hlast)
        (WithTop.add_ne_top.1 hres).2)
  refine ⟨C_hit, by positivity, fun ε hε => ?_⟩
  have hfin (x : S) : hittingTime (P ε) w x ≠ ⊤ :=
    hittingTime_ne_top (S := Set.univ) (by simp)
      (fun y _ => hreach_of_res hε y (xs_reach y) (hxs_last y)
        (ne_top_of_le_ne_top (ENat.natCast_ne_top r) (hxs_res y)))
      (Set.mem_univ x)
  have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀_le
  have hp_pos : 0 < a₀ ^ K * ε ^ r := mul_pos (pow_pos ha₀_pos K) (pow_pos hε.1 r)
  have hpaths (x : S) (_ : x ∈ Set.univ) : ∃ xs : List S, xs.getLastD x = w ∧
      xs.length ≤ K + 1 ∧ a₀ ^ K * ε ^ r ≤ pathProbReal (P ε) x xs ∧ ∀ z ∈ xs, z ∈ Set.univ := by
    have hlen : (xs_reach x).length ≤ K :=
      Finset.le_sup (f := fun y : S => (xs_reach y).length) (mem_univ x)
    have hprob := pathProbReal_ge_of_bounds ha₀_pos hε.1.le hε1 (hlow ε hε) (xs_reach x) (hxs_res x)
    have ha_le : a₀ ^ K ≤ a₀ ^ (xs_reach x).length := pow_le_pow_of_le_one ha₀_pos.le ha₀_le hlen
    exact ⟨xs_reach x, hxs_last x, hlen.trans (Nat.le_succ K),
      (mul_le_mul_of_nonneg_right ha_le (pow_nonneg hε.1.le r)).trans hprob, fun _ _ => trivial⟩
  have hbound := max_hittingTime_toReal_le_of_paths (P ε) hfin Set.univ trivial hp_pos zero_le_one
    hpaths (fun _ _ _ => by simp)
  refine ⟨hfin, fun x => (hbound x trivial).trans_eq ?_⟩
  simp only [C_hit, mul_one]
  rw [div_mul_eq_div_div]

private theorem zero_path_mem_radius_level {cost : S → S → ℕ∞} {B : Set S} {k : ℕ} {u₀ : S}
    (hu₀ : (k : ℕ∞) ≤ radius cost B u₀) {xs : List S} (hres : pathResistance cost u₀ xs = 0)
    (hB : ∀ z ∈ xs, z ∈ B) : ∀ z ∈ xs, z ∈ B ∧ (k : ℕ∞) ≤ radius cost B z := by
  intro z hz
  induction xs generalizing u₀ with
  | nil => simp at hz
  | cons y ys ih =>
    simp only [pathResistance_cons, add_eq_zero] at hres
    have hyB : y ∈ B := hB y List.mem_cons_self
    have hyR : (k : ℕ∞) ≤ radius cost B y :=
      hu₀.trans ((radius_le_cost_add_radius cost B u₀ y).trans_eq (by rw [hres.1, zero_add]))
    rcases List.mem_cons.1 hz with rfl | hzs
    · exact ⟨hyB, hyR⟩
    · exact ih hyR hres.2 (fun z' hz' => hB z' (List.mem_cons_of_mem y hz')) hzs

private theorem basin_outside_term_le [Fintype S] [DecidableEq S]
    {P : MarkovChain S} {cost : S → S → ℕ∞} (B : Set S) (w : S)
    {b₀ ε C_hit C_exit : ℝ} (hb₀_nonneg : 0 ≤ b₀) (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hC_hit_pos : 0 < C_hit)
    (hup : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ d : ℕ, cost x y = d → (P x y).toReal ≤ b₀ * ε ^ d))
    {r k : ℕ} (hglob : ∀ x : S, (hittingTime P w x).toReal ≤ C_hit / ε ^ r)
    (hk_pos : 0 < k) (hkr : k ≤ r) (C_d : ℕ → ℝ)
    (hC_fn : ∀ d < k, ∀ u ∈ B, (d : ℕ∞) ≤ radius cost B u →
      (hittingTime P w u).toReal ≤ C_d d / ε ^ (r - d))
    (hC_exit_hit : b₀ * C_hit ≤ C_exit)
    (hC_exit_d : ∀ d < k, b₀ * C_d d ≤ C_exit)
    {x z : S} (hxR : (k : ℕ∞) ≤ radius cost B x)
    (hzQ : ¬ (z ∈ B ∧ (k : ℕ∞) ≤ radius cost B z)) :
    (P x z).toReal * (hittingTime P w z).toReal ≤ C_exit / ε ^ (r - k) := by
  have hC_exit0 : 0 ≤ C_exit := (mul_nonneg hb₀_nonneg hC_hit_pos.le).trans hC_exit_hit
  rcases eq_or_ne (cost x z) ⊤ with htop | hne
  · simp only [(hup x z).1 htop, ENNReal.toReal_zero, zero_mul]
    positivity
  · let d := (cost x z).toNat
    have hd : cost x z = d := (ENat.natCast_toNat hne).symm
    by_cases hkd : k ≤ d
    · have hP : (P x z).toReal ≤ b₀ * ε ^ k := ((hup x z).2 d hd).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε_pos.le hε1 hkd) hb₀_nonneg)
      calc (P x z).toReal * (hittingTime P w z).toReal
          ≤ (b₀ * ε ^ k) * (C_hit / ε ^ r) :=
            mul_le_mul hP (hglob z) ENNReal.toReal_nonneg
              (mul_nonneg hb₀_nonneg (pow_nonneg hε_pos.le k))
        _ = (b₀ * C_hit) / ε ^ (r - k) := by
            rw [mul_assoc, pow_mul_div_pow hε_pos (Nat.add_sub_cancel' hkr), mul_div_assoc']
        _ ≤ C_exit / ε ^ (r - k) := div_le_div_of_nonneg_right hC_exit_hit (pow_nonneg hε_pos.le _)
    · have hdk : d < k := lt_of_not_ge hkd
      have hzB : z ∈ B := by
        by_contra hnot
        exact hkd (ENat.natCast_le_natCast.mp
          (hxR.trans ((radius_le_cost_of_notMem hnot).trans_eq hd)))
      have hc0 : cost x z ≠ 0 := fun h0 => hzQ ⟨hzB, hxR.trans
        ((radius_le_cost_add_radius cost B x z).trans_eq (by rw [h0, zero_add]))⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => hc0 (by simpa [h0] using hd)
      have hsub_lt : k - d < k := Nat.sub_lt hk_pos hd_pos
      have hzR : ((k - d : ℕ) : ℕ∞) ≤ radius cost B z := radius_sub_le_of_cost_eq hxR hd hdk
      calc (P x z).toReal * (hittingTime P w z).toReal
          ≤ (b₀ * ε ^ d) * (C_d (k - d) / ε ^ (r - (k - d))) :=
            mul_le_mul ((hup x z).2 d hd) (hC_fn (k - d) hsub_lt z hzB hzR) ENNReal.toReal_nonneg
              (mul_nonneg hb₀_nonneg (pow_nonneg hε_pos.le d))
        _ = (b₀ * C_d (k - d)) / ε ^ (r - k) := by
            rw [mul_assoc, pow_mul_div_pow hε_pos (show d + (r - k) = r - (k - d) by omega),
              mul_div_assoc']
        _ ≤ C_exit / ε ^ (r - k) :=
            div_le_div_of_nonneg_right (hC_exit_d (k - d) hsub_lt) (pow_nonneg hε_pos.le _)

private theorem basin_outside_sum_le [Fintype S] [DecidableEq S]
    {P : MarkovChain S} {cost : S → S → ℕ∞}
    (B : Set S) (w : S) {b₀ ε C_hit C_exit : ℝ} (hb₀_nonneg : 0 ≤ b₀) (hε_pos : 0 < ε)
    (hε1 : ε ≤ 1) (hC_hit_pos : 0 < C_hit)
    (hup : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ d : ℕ, cost x y = d → (P x y).toReal ≤ b₀ * ε ^ d))
    {r k : ℕ} (hglob : ∀ x : S, (hittingTime P w x).toReal ≤ C_hit / ε ^ r)
    (hk_pos : 0 < k) (hkr : k ≤ r) (C_d : ℕ → ℝ)
    (hC_fn : ∀ d < k, ∀ u ∈ B, (d : ℕ∞) ≤ radius cost B u →
      (hittingTime P w u).toReal ≤ C_d d / ε ^ (r - d))
    (hC_exit_hit : b₀ * C_hit ≤ C_exit) (hC_exit_d : ∀ d < k, b₀ * C_d d ≤ C_exit)
    (Q : Set S) [DecidablePred (· ∈ Q)] (hQ : ∀ z, z ∈ Q ↔ z ∈ B ∧ (k : ℕ∞) ≤ radius cost B z)
    {x : S} (hxR : (k : ℕ∞) ≤ radius cost B x) :
    1 + ∑ z : S, (if z ∈ Q then 0 else (P x z).toReal * (hittingTime P w z).toReal) ≤
      (1 + (Fintype.card S : ℝ) * C_exit) / ε ^ (r - k) := by
  have hC_exit0 : 0 ≤ C_exit := (mul_nonneg hb₀_nonneg hC_hit_pos.le).trans hC_exit_hit
  have hterm (z : S) : (if z ∈ Q then 0 else (P x z).toReal * (hittingTime P w z).toReal) ≤
      C_exit / ε ^ (r - k) := by
    by_cases hzQ : z ∈ Q
    · simp only [hzQ, ↓reduceIte]
      positivity
    · simp only [hzQ, ↓reduceIte]
      exact basin_outside_term_le B w hb₀_nonneg hε_pos hε1 hC_hit_pos hup hglob hk_pos hkr C_d
        hC_fn hC_exit_hit hC_exit_d hxR ((hQ z).not.1 hzQ)
  have h1_le : 1 ≤ 1 / ε ^ (r - k) :=
    (one_le_div (pow_pos hε_pos (r - k))).2 (pow_le_one₀ hε_pos.le hε1)
  calc 1 + ∑ z : S, (if z ∈ Q then 0 else (P x z).toReal * (hittingTime P w z).toReal)
      ≤ 1 / ε ^ (r - k) + ∑ _z : S, C_exit / ε ^ (r - k) :=
        add_le_add h1_le (sum_le_sum fun z _ => hterm z)
    _ = (1 + (Fintype.card S : ℝ) * C_exit) / ε ^ (r - k) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc', ← add_div]

private theorem exists_basin_hittingTime_bound [Fintype S] [DecidableEq S]
    {P : ℝ → MarkovChain S} {cost : S → S → ℕ∞} (B : Set S) (w : S) (hwB : w ∈ B)
    {a₀ b₀ δ₀ C_hit : ℝ} (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 1) (hb₀_nonneg : 0 ≤ b₀)
    (hδ₀_le : δ₀ ≤ 1) (hC_hit_pos : 0 < C_hit)
    (hlow : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y (k : ℕ), cost x y = k → a₀ * ε ^ k ≤ (P ε x y).toReal)
    (hup : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x y : S, (cost x y = ⊤ → P ε x y = 0) ∧
      (∀ k : ℕ, cost x y = k → (P ε x y).toReal ≤ b₀ * ε ^ k))
    (hbasin : ∀ y ∈ B, ∃ xs : List S, xs.getLastD y = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    {r : ℕ} (hwR : (r : ℕ∞) ≤ radius cost B w)
    (hfin : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x : S, hittingTime (P ε) w x ≠ ⊤)
    (hglob : ∀ ε ∈ Set.Ioo 0 δ₀, ∀ x : S, (hittingTime (P ε) w x).toReal ≤ C_hit / ε ^ r) :
    ∀ k : ℕ, k ≤ r → ∃ C_k : ℝ, 0 < C_k ∧ ∀ ε ∈ Set.Ioo 0 δ₀, ∀ u ∈ B,
      (k : ℕ∞) ≤ radius cost B u → (hittingTime (P ε) w u).toReal ≤ C_k / ε ^ (r - k) := by
  classical
  have hbasin_fn : ∀ y : S, ∃ ys : List S,
      (y ∈ B → ys.getLastD y = w ∧ pathResistance cost y ys = 0 ∧ ∀ z ∈ ys, z ∈ B) := fun y =>
    if hy : y ∈ B then (hbasin y hy).imp fun _ h _ => h else ⟨[], fun h => absurd h hy⟩
  choose ys_basin hys_basin using hbasin_fn
  let K₀ : ℕ := Finset.univ.sup fun y : S => if y ∈ B then (ys_basin y).length else 0
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkr
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨C_hit, hC_hit_pos, fun ε hε u _ _ => hglob ε hε u⟩
    · choose C_fn hC_fn using fun (d : ℕ) (hd : d < k) => ih d hd (hd.le.trans hkr)
      let C_d : ℕ → ℝ := fun d => if h : d < k then C_fn d h else C_hit
      have hC_d_pos (d : ℕ) : 0 < C_d d := by
        dsimp only [C_d]
        split_ifs with h <;> [exact (hC_fn d h).1; exact hC_hit_pos]
      let C_exit : ℝ := b₀ * (C_hit + ∑ d ∈ range k, C_d d)
      let C_num : ℝ := 1 + (Fintype.card S : ℝ) * C_exit
      let C_k : ℝ := ((K₀ + 1 : ℕ) : ℝ) * C_num / a₀ ^ K₀
      have hC_exit_hit : b₀ * C_hit ≤ C_exit := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sum_nonneg fun d _ => (hC_d_pos d).le)) hb₀_nonneg
      have hC_exit_d (d : ℕ) (hd : d < k) : b₀ * C_d d ≤ C_exit := mul_le_mul_of_nonneg_left
        ((single_le_sum (fun d' _ => (hC_d_pos d').le) (mem_range.2 hd)).trans
          (le_add_of_nonneg_left hC_hit_pos.le)) hb₀_nonneg
      have hC_num_pos : 0 < C_num := by
        have := (mul_nonneg hb₀_nonneg hC_hit_pos.le).trans hC_exit_hit
        positivity
      refine ⟨C_k, by positivity, fun ε hε u huB huR => ?_⟩
      have hε1 : ε ≤ 1 := hε.2.le.trans hδ₀_le
      let Q : Set S := {v : S | v ∈ B ∧ (k : ℕ∞) ≤ radius cost B v}
      have hpaths (x : S) (hxQ : x ∈ Q) : ∃ xs : List S, xs.getLastD x = w ∧
          xs.length ≤ K₀ + 1 ∧ a₀ ^ K₀ ≤ pathProbReal (P ε) x xs ∧ ∀ z ∈ xs, z ∈ Q := by
        obtain ⟨hlast, hres0, hmemB⟩ := hys_basin x hxQ.1
        have hlen : (ys_basin x).length ≤ K₀ := by
          simpa only [hxQ.1, ↓reduceIte] using
            Finset.le_sup (f := fun z : S => if z ∈ B then (ys_basin z).length else 0) (mem_univ x)
        have hprob' : a₀ ^ (ys_basin x).length ≤ pathProbReal (P ε) x (ys_basin x) := by
          simpa only [pow_zero, mul_one] using pathProbReal_ge_of_bounds (d := 0) ha₀_pos
            hε.1.le hε1 (hlow ε hε) (ys_basin x) hres0.le
        exact ⟨ys_basin x, hlast, hlen.trans (Nat.le_succ K₀),
          (pow_le_pow_of_le_one ha₀_pos.le ha₀_le hlen).trans hprob',
          zero_path_mem_radius_level hxQ.2 hres0 hmemB⟩
      have hbound := max_hittingTime_toReal_le_of_paths (P ε) (hfin ε hε) Q
        ⟨hwB, (Nat.cast_le.2 hkr).trans hwR⟩ (pow_pos ha₀_pos K₀)
        (div_nonneg hC_num_pos.le (pow_nonneg hε.1.le (r - k))) hpaths
        (fun x hxQ _ => basin_outside_sum_le B w hb₀_nonneg hε.1 hε1 hC_hit_pos (hup ε hε)
          (hglob ε hε) hk_pos hkr C_d (fun d hd v hv hvR => by
            simpa only [C_d, hd, ↓reduceDIte] using (hC_fn d hd).2 ε hε v hv hvR)
          hC_exit_hit hC_exit_d Q (fun _ => Iff.rfl) hxQ.2)
        u ⟨huB, huR⟩
      refine hbound.trans_eq ?_
      dsimp only [C_k]
      ring

private theorem returnTime_term_le [Fintype S] [DecidableEq S]
    {P : MarkovChain S} {cost : S → S → ℕ∞} {w : S}
    (hcost0 : ∀ y ≠ w, cost w y ≠ 0) {B : Set S} {r : ℕ}
    (hR_le : ((r + 1 : ℕ) : ℕ∞) ≤ radius cost B w)
    {b₀ ε C_hit C_term : ℝ} (hb₀_nonneg : 0 ≤ b₀) (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hC_hit_pos : 0 < C_hit)
    (hup : ∀ x y : S, (cost x y = ⊤ → P x y = 0) ∧
      (∀ d : ℕ, cost x y = d → (P x y).toReal ≤ b₀ * ε ^ d))
    (hglob : ∀ x : S, (hittingTime P w x).toReal ≤ C_hit / ε ^ r)
    (C_fn : (d : ℕ) → d ≤ r → ℝ) (hC_fn : ∀ d (hd : d ≤ r), 0 < C_fn d hd ∧
      ∀ v ∈ B, (d : ℕ∞) ≤ radius cost B v → (hittingTime P w v).toReal ≤ C_fn d hd / ε ^ (r - d))
    (hC_hit : b₀ * C_hit ≤ C_term) (hC_d : ∀ d (hd : d ≤ r), b₀ * C_fn d hd ≤ C_term) (y : S) :
    (P w y).toReal * (hittingTime P w y).toReal ≤ C_term * ε := by
  have hC_term_nonneg : 0 ≤ C_term := (mul_nonneg hb₀_nonneg hC_hit_pos.le).trans hC_hit
  rcases eq_or_ne y w with rfl | hyw
  · simp only [hittingTime_self, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg hC_term_nonneg hε_pos.le
  · rcases eq_or_ne (cost w y) ⊤ with htop | hne
    · simp only [(hup w y).1 htop, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg hC_term_nonneg hε_pos.le
    · let d := (cost w y).toNat
      have hd : cost w y = d := (ENat.natCast_toNat hne).symm
      have hd_pos : 1 ≤ d :=
        Nat.pos_of_ne_zero fun h0 => hcost0 y hyw (by simpa [h0] using hd)
      by_cases hRd : r + 1 ≤ d
      · have hP : (P w y).toReal ≤ b₀ * ε ^ (r + 1) := ((hup w y).2 d hd).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε_pos.le hε1 hRd) hb₀_nonneg)
        calc (P w y).toReal * (hittingTime P w y).toReal
            ≤ (b₀ * ε ^ (r + 1)) * (C_hit / ε ^ r) :=
              mul_le_mul hP (hglob y) ENNReal.toReal_nonneg
                (mul_nonneg hb₀_nonneg (pow_nonneg hε_pos.le _))
          _ = (b₀ * C_hit) * ε := by
              rw [pow_succ', mul_assoc, mul_assoc, pow_mul_div_pow hε_pos (Nat.add_zero r)]
              ring
          _ ≤ C_term * ε := mul_le_mul_of_nonneg_right hC_hit hε_pos.le
      · have hdR : d < r + 1 := lt_of_not_ge hRd
        have hyB : y ∈ B := by
          by_contra hnot
          exact hRd (ENat.natCast_le_natCast.mp
            (hR_le.trans ((radius_le_cost_of_notMem hnot).trans_eq hd)))
        have hk_le : r + 1 - d ≤ r := by omega
        have hHy := (hC_fn (r + 1 - d) hk_le).2 y hyB (radius_sub_le_of_cost_eq hR_le hd hdR)
        rw [show r - (r + 1 - d) = d - 1 by omega] at hHy
        calc (P w y).toReal * (hittingTime P w y).toReal
            ≤ (b₀ * ε ^ d) * (C_fn (r + 1 - d) hk_le / ε ^ (d - 1)) :=
              mul_le_mul ((hup w y).2 d hd) hHy ENNReal.toReal_nonneg
                (mul_nonneg hb₀_nonneg (pow_nonneg hε_pos.le d))
          _ = (b₀ * C_fn (r + 1 - d) hk_le) * ε := by
              have hd_eq : ε ^ d = ε ^ (d - 1) * ε := by
                rw [← pow_succ, Nat.sub_add_cancel hd_pos]
              rw [hd_eq, mul_assoc, mul_comm (ε ^ (d - 1)) ε, mul_assoc,
                pow_mul_div_pow hε_pos (Nat.add_zero (d - 1))]
              ring
          _ ≤ C_term * ε := mul_le_mul_of_nonneg_right (hC_d (r + 1 - d) hk_le) hε_pos.le

end Helpers

private theorem mem_of_coradius_lt_radius {S : Type*} {cost : S → S → ℕ∞} {B : Set S} {w : S}
    (hlt : coradius cost w < radius cost B w) : w ∈ B := by
  by_contra hwB
  have hrad : radius cost B w ≤ 0 :=
    (radius_le_of_path (xs := ([] : List S)) hwB).trans_eq (pathResistance_nil cost w)
  exact not_lt_of_ge zero_le (hlt.trans_le hrad)

private theorem tendsto_inv_one_add_mul (C : ℝ) :
    Tendsto (fun ε => (1 + C * ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun ε : ℝ => (1 + C * ε)⁻¹) 0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀ (by norm_num)
  simpa only [mul_zero, add_zero, inv_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Intermediate step for `#8639` (after [Ellison2000], absorbing-singleton case, primary-source
locators unverified): if `P ε` is an integer-resistance regular perturbation of `P0`, `w` is
`P0`-absorbing (`∀ y ≠ w, P0 w y = 0`), every state in `B` reaches `w` along a zero-resistance path
inside `B`, and `coradius cost w < radius cost B w`, then for any family `π ε` eventually
stationary for `P ε`, `(π ε w).toReal → 1` as `ε → 0⁺`. -/
theorem tendsto_stationary_one_of_coradius_lt_radius {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S}
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, xs.getLastD y = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) :
    Tendsto (fun ε => (π ε w).toReal) (𝓝[>] 0) (𝓝 1) := by
  classical
  let _ := Fintype.ofFinite S
  have : Nonempty S := ⟨w⟩
  obtain ⟨a₀, b₀, δ₀, ha₀_pos, ha₀_le, hb₀_ge, hδ₀_pos, hδ₀_le, hbounds⟩ :=
    exists_regular_bounds hreg
  have hb₀_nonneg : 0 ≤ b₀ := zero_le_one.trans hb₀_ge
  let r : ℕ := (coradius cost w).toNat
  have hr : coradius cost w = r :=
    (ENat.natCast_toNat (lt_top_iff_ne_top.1 (hlt.trans_le le_top))).symm
  have hR_le : ((r + 1 : ℕ) : ℕ∞) ≤ radius cost B w := ENat.natCast_add_one_le_iff.2 (hr ▸ hlt)
  obtain ⟨C_hit, hC_hit_pos, hglob⟩ := exists_global_hittingTime_bound w ha₀_pos ha₀_le hδ₀_le
    (fun ε hε x y k hk => ((hbounds ε hε x y).2 k hk).1) hr.le
  choose C_fn hC_fn using exists_basin_hittingTime_bound B w (mem_of_coradius_lt_radius hlt)
    ha₀_pos ha₀_le hb₀_nonneg hδ₀_le hC_hit_pos
    (fun ε hε x y k hk => ((hbounds ε hε x y).2 k hk).1)
    (fun ε hε x y => ⟨(hbounds ε hε x y).1, fun k hk => ((hbounds ε hε x y).2 k hk).2⟩) hbasin
    ((ENat.natCast_le_natCast.2 (Nat.le_succ r)).trans hR_le)
    (fun ε hε => (hglob ε hε).1) (fun ε hε => (hglob ε hε).2)
  let C_term : ℝ := b₀ * (C_hit + ∑ d ∈ range (r + 1), if h : d ≤ r then C_fn d h else 0)
  let C_ret : ℝ := (Fintype.card S : ℝ) * C_term
  have hfn_nn : ∀ d ∈ range (r + 1), 0 ≤ if h : d ≤ r then C_fn d h else 0 := fun d _ => by
    split_ifs with h <;> [exact (hC_fn d h).1.le; exact le_rfl]
  have hC_hit : b₀ * C_hit ≤ C_term :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg hfn_nn)) hb₀_nonneg
  have hC_d (d : ℕ) (hd : d ≤ r) : b₀ * C_fn d hd ≤ C_term := by
    have hsing := single_le_sum hfn_nn (mem_range.2 (Nat.lt_succ_of_le hd))
    simp only [hd, ↓reduceDIte] at hsing
    exact mul_le_mul_of_nonneg_left (hsing.trans (le_add_of_nonneg_left hC_hit_pos.le)) hb₀_nonneg
  have hpi_bounds : ∀ᶠ ε in 𝓝[>] 0,
      (1 + C_ret * ε)⁻¹ ≤ (π ε w).toReal ∧ (π ε w).toReal ≤ 1 := by
    filter_upwards [hstat, (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mpr
      ⟨δ₀, ⟨hδ₀_pos, hδ₀_le⟩, Set.Subset.rfl⟩] with ε hπ_stat hε
    have hfin := (hglob ε hε).1
    have hsum_ne : (∑ y : S, P ε w y * hittingTime (P ε) w y) ≠ ⊤ := (ENNReal.sum_lt_top.2
      fun y _ => ENNReal.mul_lt_top (PMF.apply_ne_top _ y).lt_top (hfin y).lt_top).ne
    have hterm (y : S) : (P ε w y).toReal * (hittingTime (P ε) w y).toReal ≤ C_term * ε :=
      returnTime_term_le (fun y hyw h0 => (hreg.cost_zero_iff w y).1 h0 (habs y hyw))
        hR_le hb₀_nonneg hε.1 (hε.2.le.trans hδ₀_le) hC_hit_pos
        (fun x y => ⟨(hbounds ε hε x y).1, fun d hd => ((hbounds ε hε x y).2 d hd).2⟩)
        (hglob ε hε).2 C_fn (fun d hd => ⟨(hC_fn d hd).1, (hC_fn d hd).2 ε hε⟩)
        hC_hit hC_d y
    have hret_toReal : (returnTime (P ε) w).toReal ≤ 1 + C_ret * ε := by
      rw [returnTime_eq, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
        ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (hfin y)]
      simp_rw [ENNReal.toReal_mul]
      calc 1 + ∑ y : S, (P ε w y).toReal * (hittingTime (P ε) w y).toReal
          ≤ 1 + ∑ _y : S, C_term * ε := add_le_add_right (sum_le_sum fun y _ => hterm y) 1
        _ = 1 + C_ret * ε := by simp [C_ret, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    have hmul_toReal : (π ε w).toReal * (returnTime (P ε) w).toReal = 1 := by
      rw [← ENNReal.toReal_mul, hπ_stat.mul_returnTime_eq_one w fun x _ => hfin x,
        ENNReal.toReal_one]
    have hret_pos : 0 < (returnTime (P ε) w).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => by simp [← h0] at hmul_toReal
    refine ⟨(eq_inv_of_mul_eq_one_left hmul_toReal) ▸ inv_anti₀ hret_pos hret_toReal,
      Cslib.Probability.PMF.toReal_apply_le_one (π ε) w⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_inv_one_add_mul C_ret)
    tendsto_const_nhds (hpi_bounds.mono fun _ h => h.1) (hpi_bounds.mono fun _ h => h.2)

/-- If a family of distributions `π ε` on a finite state space puts mass converging to `1` on `w`
as `ε → 0⁺`, then every state `x ≠ w` has vanishing mass as `ε → 0⁺`. -/
theorem tendsto_stationary_zero_of_ne {S : Type*} [Finite S] {π : ℝ → PMF S} {w : S}
    (hw : Tendsto (fun ε => (π ε w).toReal) (𝓝[>] 0) (𝓝 1)) {x : S} (hxw : x ≠ w) :
    Tendsto (fun ε => (π ε x).toReal) (𝓝[>] 0) (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite S
  have hupper : Tendsto (fun ε => 1 - (π ε w).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hw
  have hle (ε : ℝ) : (π ε x).toReal ≤ 1 - (π ε w).toReal := by
    have hsum : (π ε x).toReal + (π ε w).toReal ≤ ∑ z : S, (π ε z).toReal := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      have h2 := single_le_sum (f := fun z : S => (π ε z).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (mem_erase.2 ⟨hxw.symm, mem_univ w⟩)
      linarith
    linarith [Cslib.Probability.PMF.sum_toReal (π ε)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => ENNReal.toReal_nonneg) hle

/-- Intermediate step for `#8639` (after [Ellison2000], absorbing-singleton case, primary-source
locators unverified): under the absorbing-singleton Radius–Coradius hypotheses for `w`, `w` is the
unique stochastically stable state. -/
theorem isStochasticallyStable_iff_eq_of_coradius_lt_radius {S : Type*} [Finite S]
    {P : ℝ → MarkovChain S} {P0 : MarkovChain S} {cost : S → S → ℕ∞}
    (hreg : IsRegularPerturbation P P0 cost) {π : ℝ → PMF S}
    (hstat : ∀ᶠ ε in 𝓝[>] 0, (P ε).IsStationary (π ε)) {w : S} {B : Set S}
    (habs : ∀ y ≠ w, P0 w y = 0)
    (hbasin : ∀ y ∈ B, ∃ xs : List S, xs.getLastD y = w ∧ pathResistance cost y xs = 0 ∧
      ∀ z ∈ xs, z ∈ B)
    (hlt : coradius cost w < radius cost B w) (x : S) :
    IsStochasticallyStable π x ↔ x = w := by
  have hone := tendsto_stationary_one_of_coradius_lt_radius hreg hstat habs hbasin hlt
  refine ⟨fun hx => ?_, fun hxw => hxw ▸ ⟨1, one_pos, hone⟩⟩
  by_contra hne
  exact hx.not_tendsto_zero (tendsto_stationary_zero_of_ne hone hne)

end RadiusCoradius

end Cslib.Probability.MarkovChain
