/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.PathLaw
public import CslibFrontier.Probability.MarkovChain.PortObstruction
import CslibFrontier.Probability.MarkovChain.LampTranslation
import CslibFrontier.Probability.MarkovChain.LampEntropy
import CslibFrontier.Probability.HashSpread
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional label entropy for a reversible demand step

This is the reversible case with an affine block bound in the proof of
[OpenAI2026HamiltonianPermanent, Theorem 5.1]. The source treats stationary demand
and the limiting entropy rate. Symmetrization and passage to that rate are separate
steps in #8623. Here `blockEntropy ρ P L n` counts `n + 1` labels, including the start.

We hash independent copies of a demand step using `PMF.exists_hash_pi`. The energy
comparison in a family without ports forces the lamp translation to have large entropy.
The physical label blocks give an upper bound on this entropy. Taking sufficiently many
lamps and reservoir cells removes the additive constant in the block estimate.

## Main definitions

* `labelStep` records the start and the label at the end of a step.

## Main results

* `conditionalEntropy_le_of_reversible_of_blockEntropy_le` bounds the conditional
  entropy in bits by `3 * 10 ^ 13 * β * (1 + a)`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, 24 November 2026,
  entropy.tex, lines 193–213][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.MarkovChain

open Lamp Cslib.Probability.PMF

section Cesaro

variable {V A : Type} [Fintype V] [Finite A] [AddCommGroup A] {r m : ℕ}

/-- A tag for the uniform time costs at most `log₂ (2T)` extra bits. -/
private theorem entropy_cesaroZ_le [NeZero r] [NeZero m] (ρ : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {T : ℕ} (hT : 0 < T) {bound : ℝ}
    (hbound : ∀ j < T + T,
      entropy (zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk (m := m) P hash).lazy ^ (j + 1))) ≤
        bound) :
    entropy (cesaroZ (m := m) ρ P hash hT) ≤ logb 2 (T + T : ℕ) + bound := by
  let := Fintype.ofFinite A
  have : NeZero (T + T) := ⟨by omega⟩
  set q := PMF.uniformOfFintype (Fin (T + T))
  set k : Fin (T + T) → PMF (Fin m → A) := fun j =>
    zLaw (PMF.pi fun _ : Fin r => ρ) ((physWalk (m := m) P hash).lazy ^ (j.val + 1))
  change entropy (q.bind k) ≤ _
  rw [← map_snd_bind_pair q k]
  refine (entropy_map_le _ _).trans ?_
  rw [entropy_bind_pair, entropy_uniform, Fintype.card_fin]
  exact add_le_add_right (sum_mul_le q (fun j => entropy (k j)) bound fun j =>
    hbound j.val j.isLt) _

end Cesaro

section Hash

variable {V Lab : Type*}

/-- The joint law of the start of a `D`-step and the label of its end. -/
@[expose] noncomputable def labelStep (ρ : PMF V) (D : V → PMF V) (L : V → Lab) : PMF (V × Lab) :=
  ρ.bind fun x => (D x).map fun y => (x, L y)

variable [Finite V] [Finite Lab]

/-- `r` independent labeled steps, as starts and labels. -/
private theorem map_unzip_pi_labelStep (ρ : PMF V) (D : V → PMF V) (L : V → Lab) (r : ℕ) :
    (PMF.pi fun _ : Fin r => labelStep ρ D L).map
        (fun o => (fun i => (o i).1, fun i => (o i).2)) =
      (PMF.pi fun _ : Fin r => ρ).bind fun u =>
        ((PMF.pi fun i => D (u i)).map fun y i => L (y i)).map (u, ·) := by
  rw [labelStep, pi_bind (fun _ : Fin r => ρ) (fun _ x => (D x).map fun y => (x, L y)),
    PMF.map_bind]
  congr 1
  funext u
  rw [pi_map (fun i => D (u i)) (fun i y => (u i, L (y))), PMF.map_comp, PMF.map_comp]
  rfl

/-- The mass of the good starts. -/
private theorem hash_mass {V : Type} [Finite V] (ρ : PMF V) (D : V → PMF V) (L : V → Lab)
    {r : ℕ} (B : Finset (Fin r → V))
    {δ ε : ℝ} (hδ : δ + ε ≤ 1 / 2)
    (hmass : 1 - δ - ε ≤ ∑ s ∈ B, ((((PMF.pi fun _ : Fin r => labelStep ρ D L).map
      (fun o => (fun i => (o i).1, fun i => (o i).2))).map Prod.fst) s).toReal) :
    1 / 2 ≤ ∑ u ∈ B.filter (fun u => (PMF.pi (fun _ : Fin r => ρ) u).toReal ≠ 0),
      LampComparison.πr (fun a => (ρ a).toReal) u := by
  rw [map_unzip_pi_labelStep, map_fst_bind_pair] at hmass
  simp only [LampComparison.πr, pi_apply, ENNReal.toReal_prod] at hmass ⊢
  rw [sum_filter_ne_zero]
  linarith

end Hash

/-! ### Arithmetic -/

/-- Compare the logarithm of the lamp count with the Cesàro entropy upper bound.
Multiplying through by `r * m` absorbs the rounding errors and the block constant. -/
private theorem observable_arith {H a β Hc M₀ : ℝ} {k m r T c N : ℕ} (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hm : 1 ≤ m) (hmr : m ≤ r) (hcm : c ≤ m) (hM₀ : M₀ ≤ m) (ht : 0 < T)
    (hk : r * H / 4 < k + 1) (hT : (T : ℝ) ≤ 30 * r * m * β + 1)
    (hHc : Hc ≤ logb 2 (T + T : ℕ) + (3 * (T + T : ℕ) + (T + T : ℕ) * (c + r) / (2 * r) + r +
      a * (T + T : ℕ) + r * M₀)) (h0 : 0 ≤ Hc)
    (hcard : ((2 ^ (k * m) : ℕ) : ℝ) < (16 * (2 ^ (8 * 192 * (Hc + 1)) + 1)) ^ (2 * N))
    (hN : (N : ℝ) = 5383000) :
    H ≤ 3 * 10 ^ 13 * β * (1 + a) := by
  let E := 8 * 192 * (Hc + 1)
  have hbase : 16 * ((2 : ℝ) ^ E + 1) ≤ 2 ^ (E + 5) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]
    linarith only [Real.one_le_rpow (one_lt_two.le : (1 : ℝ) ≤ 2) (show 0 ≤ E by positivity)]
  have hkm := hcard.trans_le (pow_le_pow_left₀ (by positivity) hbase _)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ (E + 5) : ℝ),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_lt_rpow_left_iff one_lt_two] at hkm
  simp only [Nat.cast_mul, Nat.cast_ofNat, hN, E] at hkm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hm.trans hmr
  have hlog : logb 2 (T + T : ℕ) ≤ (T + T : ℕ) := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self.le
  have hcr : ((T + T : ℕ) : ℝ) * (c + r) / (2 * r) ≤ (T + T : ℕ) := by
    rw [div_le_iff₀ (by positivity), two_mul]
    gcongr
    exact hcm.trans hmr
  push_cast at hlog hcr hHc
  have hU : Hc ≤ 10 * T * (1 + a) + 2 * (r * m) := by
    linarith only [hlog, hcr, hHc, mul_nonneg ha (Nat.cast_nonneg T),
      mul_le_mul_of_nonneg_left hM₀ (Nat.cast_nonneg r),
      le_mul_of_one_le_right (Nat.cast_nonneg r) hm1]
  have hrm := one_le_mul_of_one_le_of_one_le hr1 hm1
  have hT' : (T : ℝ) ≤ 31 * (r * m * β) := by
    linarith only [hT, one_le_mul_of_one_le_of_one_le hrm hβ]
  have hβa := one_le_mul_of_one_le_of_one_le hβ (le_add_of_nonneg_right ha)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hrm)
  linarith only [hkm, hU, mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hT' (show 0 ≤ 1 + a by positivity), hrm,
    le_mul_of_one_le_left (Nat.cast_nonneg m) hr1,
    le_mul_of_one_le_right (show 0 ≤ (r : ℝ) * m by positivity) hβa]

/-! ### Choosing the parameters -/

private theorem exists_atom_bound {α : Type*} [Finite α] (J : PMF α) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ J.support, (2 : ℝ) ^ (-b) ≤ (J x).toReal := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun x => logb 2 (J x).toReal).bddBelow
  refine ⟨max 1 (-b), by positivity, fun x hx => ?_⟩
  have hx0 := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)
  exact (Real.le_logb_iff_rpow_le one_lt_two hx0).mp
    ((neg_le.mp (le_max_right 1 (-b))).trans (hb (Set.mem_range_self x)))

private theorem tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r : ℕ => Real.exp (-(c * r))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

/-- For sufficiently many cells the concentration error is below `1/2`. -/
private theorem eventually_cells {H b : ℝ} (hH : 0 < H) (hb : 0 < b) (m : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop, 2 ≤ r ∧ m ≤ r ∧ 1 ≤ r * H / 4 ∧
      2 * Real.exp (-(r * H ^ 2) / (8 * b ^ 2)) + 8 * (2 : ℝ) ^ (-(r * H / 4)) < 1 / 2 := by
  have h1 := tendsto_exp_neg_mul (c := H ^ 2 / (8 * b ^ 2)) (by positivity)
  have h2 := tendsto_exp_neg_mul (c := Real.log 2 * (H / 4)) (by positivity)
  have h3 := (h1.const_mul 2).add (h2.const_mul 8)
  rw [mul_zero, mul_zero, add_zero] at h3
  have hev := h3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hw := (tendsto_natCast_atTop_atTop.atTop_mul_const hH).atTop_div_const
    (by norm_num : (0 : ℝ) < 4)
  filter_upwards [Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop m,
    hw.eventually (Filter.eventually_ge_atTop 1), hev] with r hr hm hrH hfin
  refine ⟨hr, hm, hrH, ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num)]
  convert hfin using 3 <;> congr 1 <;> ring

section Spread

variable {V Lab : Type} [Fintype V] [Fintype Lab]

/-- The hash hypotheses of `Cslib.Probability.MarkovChain.Lamp.card_lt_of_lamps`, from
`Cslib.Probability.PMF.exists_hash_pi`. -/
private theorem hash_spread (ρ : PMF V) (D : V → PMF V) (L : V → Lab) {r k : ℕ}
    (hash' : (Fin r → Lab) → (Fin k → Bool)) (B : Finset (Fin r → V))
    (hspread : ∀ s ∈ B, ∀ a, 1 / (4 * 2 ^ k) ≤ ∑ t ∈ univ.filter (fun t => hash' t = a),
      (conditionalSnd ((PMF.pi fun _ : Fin r => labelStep ρ D L).map
        (fun o => (fun i => (o i).1, fun i => (o i).2))) s t).toReal) :
    ∀ u ∈ B.filter (fun u => (PMF.pi (fun _ : Fin r => ρ) u).toReal ≠ 0), ∀ z : Fin k → Bool,
      1 / (4 * Fintype.card (Fin k → Bool)) ≤ ∑ u' : Fin r → V, (∏ i, (D (u i) (u' i)).toReal) *
        (if hash' (fun c => L (u' c)) = z then 1 else 0) := by
  intro u hu z
  obtain ⟨hu, hu0⟩ := mem_filter.mp hu
  have hu0 : PMF.pi (fun _ : Fin r => ρ) u ≠ 0 := (ENNReal.toReal_ne_zero.mp hu0).1
  have h := hspread u hu z
  rw [map_unzip_pi_labelStep, conditionalSnd_bind_pair _ _ u
    ((PMF.mem_support_iff _ _).mpr hu0), sum_filter] at h
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine h.trans_eq ?_
  simpa [pi_apply, ENNReal.toReal_prod, mul_ite] using
    sum_map_mul (PMF.pi fun i => D (u i)) (fun y i => L (y i))
      (fun t => if hash' t = z then (1 : ℝ) else 0)

end Spread

section Main

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompleteCAT0Space (X i)]
  {V Lab : Type} [Fintype V] [Finite Lab]

/-- A step toward the observable entropy bound (#8623). Assume detailed balance
for the demand kernel and an affine upper bound on blocks of `n + 1` physical labels.
The uniform energy comparison then bounds the label entropy of one demand step
conditioned on its starting state. -/
theorem conditionalEntropy_le_of_reversible_of_blockEntropy_le
    (hno : ¬RotationMap.HasPorts X) (ρ : PMF V) (P D : V → PMF V)
    (hPstat : ρ.bind P = ρ)
    (hDsym : ∀ x y, (ρ x).toReal * (D x y).toReal = (ρ y).toReal * (D y x).toReal)
    {β : ℝ} (hβ : 1 ≤ β)
    (hcomp : ∀ k (g : V → X k),
      ∑ x, ∑ y, (ρ x).toReal * (D x y).toReal * dist (g x) (g y) ^ 2 ≤
        β * ∑ x, ∑ y, (ρ x).toReal * (P x y).toReal * dist (g x) (g y) ^ 2)
    (L : V → Lab) {a M₀ : ℝ} (hrate : ∀ n, blockEntropy ρ P L n ≤ a * n + M₀) :
    conditionalEntropy (labelStep ρ D L) ≤ 3 * 10 ^ 13 * β * (1 + a) := by
  classical
  let := Fintype.ofFinite Lab
  have ha : 0 ≤ a := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr h) M₀
    rw [nsmul_eq_mul] at hn
    linarith [(entropy_nonneg _).trans (hrate n)]
  set H := conditionalEntropy (labelStep ρ D L)
  rcases le_or_gt H 0 with hH0 | hH0
  · exact hH0.trans (by positivity)
  obtain ⟨b, hb, hatoms⟩ := exists_atom_bound (labelStep ρ D L)
  -- The number of lamps.
  let m := max 1 ⌈M₀⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hM₀ : M₀ ≤ m := (Nat.le_ceil M₀).trans (by exact_mod_cast le_max_right _ _)
  -- The number of cells.
  obtain ⟨r, hr2, hmr, hrH, hconc⟩ := (eventually_cells hH0 hb m).exists
  have : NeZero r := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  let k := ⌊r * H / 4⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff _).mpr hrH
  obtain ⟨hash', B, hmass, hspread⟩ := exists_hash_pi (labelStep ρ D L) hb hatoms r k (by omega)
    (Nat.floor_le (by positivity))
  -- The lower bound from the lamps.
  have hcardeq : Fintype.card (Fin m → Fin k → Bool) = 2 ^ (k * m) := by simp [← pow_mul]
  have hcard := card_lt_of_lamps (A := Fin k → Bool) hno
    (fun z => funext fun i => Bool.xor_self (z i)) ρ P hPstat (fun x y => (D x y).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun x => sum_toReal (D x)) hDsym hβ hcomp hr2
    (fun u => hash' (fun c => L (u c))) _ (hash_spread ρ D L hash' B hspread)
    (hash_mass ρ D L B hconc.le hmass) ((Nat.le_self_pow (by positivity) 2).trans_eq hcardeq.symm)
  rw [hcardeq] at hcard
  -- The upper bound from coding.
  let T := ⌈30 * r * m * β⌉₊
  have hTpos : 0 < T := Nat.ceil_pos.mpr (by positivity)
  refine observable_arith (k := k) ha hβ hm1 hmr (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    hM₀ hTpos (Nat.lt_floor_add_one _) (Nat.ceil_lt_add_one (by positivity)).le ?_
    (entropy_nonneg _) hcard (by norm_num)
  refine entropy_cesaroZ_le ρ P _ hTpos fun j hj => ?_
  exact (entropy_zLaw_le_of_rate (m := m) ρ P L hash' hrate (j + 1)).trans
    (by gcongr 3 * ?_ + ?_ * _ / _ + _ + _ * ?_ + _ <;> exact_mod_cast Nat.succ_le_of_lt hj)

end Main

end Cslib.Probability.MarkovChain
