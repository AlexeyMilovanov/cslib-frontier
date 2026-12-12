/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A finite integer grid for finite wire demands

For an arbitrary demand, divide all widths into the same number of blocks and round each
block up to the next integer. The grid is fixed before choosing the tensor power. Its size
controls the squared-energy cost of both the padding and the selector header.
This variant of [OpenAI2026EuclideanSpectrum, `build/compressor.tex`, lines 65–109]
uses integer division followed by adding one, even for exact multiples and zero.

## Main definitions

* `copies` and `direction` round the number and width of blocks. The function
  `energy` measures the weighted sum of squared widths.

## Main results

* `exists_grid_of_energy_slack` chooses a uniform grid size before the tensor power.
  The block count `copies` and rounded `direction` cover the demand with bounded `energy`.
-/

@[expose] public section

namespace Cslib.WireEnergyGrid

open Finset

/-- Number of base blocks to use with grid size `B` and tensor power `n`. -/
def copies (M B n : ℕ) : ℕ := M / (n * B) + 1

/-- The integral demand direction to use in each copy of the powered base. -/
def direction (width M B n : ℕ) : ℕ := width / (copies M B n * n) + 1

variable {T S : Type*} [Fintype T] [Fintype S]

/-- Sum of squared widths with the specified inverse wire masses. -/
def energy (c : T → ℝ) (w : T → ℕ) : ℝ := ∑ e, c e * (w e : ℝ) ^ 2

omit [Fintype T] in
private theorem grid_bounds (b : T → ℕ) (M : ℕ) (hm : ∀ e, b e ≤ M)
    {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    let t := copies M B n * n
    (∀ e, direction (b e) M B n ≤ B) ∧ (∀ e, b e ≤ t * direction (b e) M B n) ∧
      (∀ e, t * direction (b e) M B n ≤ b e + t) ∧
      t * B ≤ M + n * B := by
  let t := copies M B n * n
  change (∀ e, direction (b e) M B n ≤ B) ∧ (∀ e, b e ≤ t * direction (b e) M B n) ∧
    (∀ e, t * direction (b e) M B n ≤ b e + t) ∧ t * B ≤ M + n * B
  have ht : 0 < t := Nat.mul_pos (Nat.succ_pos _) hn
  have hstep : 0 < n * B := Nat.mul_pos hn hB
  have hfloor : M < t * B := by
    simpa [t, copies, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.lt_mul_div_succ M hstep
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · have he := hm e
    exact (Nat.div_lt_iff_lt_mul ht).mpr (by simpa [Nat.mul_comm] using he.trans_lt hfloor)
  · exact (Nat.lt_mul_div_succ (b e) ht).le
  · change t * (b e / t + 1) ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  · change (M / (n * B) + 1) * n * B ≤ _
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

private theorem add_sq_slack (x y : ℝ) {η : ℝ} (hη : 0 < η) :
    (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 := by
  apply (mul_le_mul_iff_of_pos_right hη).mp
  field_simp
  nlinarith [sq_nonneg (η * x - y)]

private theorem header_energy (c : S → ℝ) (hc : ∀ e, 0 ≤ c e) (w : S → ℕ)
    (t : ℕ) {η : ℝ} (hη : 0 < η) :
    energy c (fun e => t + w e) ≤ (1 + η) * energy c w +
      (1 + 1 / η) * (∑ e, c e) * (t : ℝ) ^ 2 := by
  unfold energy
  simp only [Nat.cast_add, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have he := mul_le_mul_of_nonneg_left (add_sq_slack (w e) t hη) (hc e)
  convert he using 1 <;> ring

private theorem padded_energy (c : T → ℝ) (hc : ∀ e, 0 ≤ c e) (b z : T → ℕ)
    (t : ℕ) {η : ℝ} (hη : 0 < η) (hz : ∀ e, t * z e ≤ b e + t) :
    (t : ℝ) ^ 2 * energy c z ≤ (1 + η) * energy c b +
      (∑ e, c e) * (1 + 1 / η) * (t : ℝ) ^ 2 := by
  unfold energy
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hle : (t : ℝ) * z e ≤ b e + t := by exact_mod_cast hz e
  have he := (pow_le_pow_left₀ (by positivity) hle 2).trans (add_sq_slack (b e) t hη)
  convert mul_le_mul_of_nonneg_left he (hc e) using 1 <;> ring

/-- The grid bound includes padding to whole tensor powers and copying an `n`-bit selector on
every edge of every block. A grid chosen once works for any later fixed power `n`, with an
additive constant independent of both the demand and its selected supply payload. -/
theorem exists_grid_of_energy_slack (a : T → ℝ) (c : S → ℝ)
    (hc : ∀ e, 0 ≤ c e) (maximum : (T → ℕ) → ℕ)
    (hm : ∀ b e, b e ≤ maximum b) (henergy : ∀ b, (maximum b : ℝ) ^ 2 ≤ energy a b)
    {h H C : ℝ} (hH : h < H) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ A : ℝ, 0 ≤ A ∧ ∀ b : T → ℕ,
      let u := copies (maximum b) B n
      let z := fun e => direction (b e) (maximum b) B n
      (∀ e, z e ≤ B) ∧ (∀ e, b e ≤ u * (n * z e)) ∧
      ∀ w : S → ℕ,
        energy c w ≤ ((u * n : ℕ) : ℝ) ^ 2 * (h * energy a z + C) →
        energy c (fun e => u * n + w e) ≤ H * energy a b + A := by
  classical
  have ha (e : T) : 0 ≤ a e := by
    have he := henergy (fun i => if i = e then 1 else 0)
    simpa [energy] using (sq_nonneg _).trans he
  -- Only the positive part of h can increase the cost of rounding upwards.
  let g := max h 0
  have hg : 0 ≤ g := le_max_right _ _
  let η := min 1 ((H - h) / (6 * (g + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (sub_pos.mpr hH) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (6 * (g + 1)) ≤ H - h :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let r := (1 + η) * (h + η * g)
  have hr : r < H := by
    have hηsq := mul_le_mul_of_nonneg_left hη1 hη.le
    have hle : h ≤ g := le_max_left _ _
    dsimp [r]
    nlinarith only [hη, hη2, mul_nonneg hη.le hg, mul_le_mul_of_nonneg_right hηsq hg,
      mul_le_mul_of_nonneg_left hle hη.le]
  let Q := ∑ e, c e
  have hQ : 0 ≤ Q := sum_nonneg fun e _ => hc e
  have htotal : 0 ≤ ∑ e, a e := sum_nonneg fun e _ => ha e
  let L := (1 + η) * (g * ((∑ e, a e) * (1 + 1 / η)) + max C 0) + (1 + 1 / η) * Q
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (2 * L / (H - r)))
  have hB1 : (1 : ℝ) ≤ B := ((le_max_left _ _).trans hB.le)
  have hBpos : 0 < B := by exact_mod_cast (zero_lt_one.trans_le hB1)
  have hB2 : 2 * L ≤ (H - r) * (B : ℝ) ^ 2 := by
    have hlin := (div_le_iff₀ (sub_pos.mpr hr)).mp ((le_max_right _ _).trans hB.le)
    have hsq := le_self_pow₀ hB1 (by decide : 2 ≠ 0)
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_pos.mpr hr).le]
  refine ⟨B, hBpos, fun n hn => ⟨2 * L * (n : ℝ) ^ 2, by positivity, fun b => ?_⟩⟩
  let t := copies (maximum b) B n * n
  let z := fun e => direction (b e) (maximum b) B n
  obtain ⟨hdir, hfit, hpad, hscale⟩ := grid_bounds b (maximum b) (hm b) hBpos hn
  refine ⟨hdir, fun e => by simpa only [Nat.mul_assoc] using hfit e, fun w hw => ?_⟩
  have hp := padded_energy a ha b z t hη hpad
  have hlo : energy a b ≤ (t : ℝ) ^ 2 * energy a z := by
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    have he : (b e : ℝ) ≤ t * (z e : ℝ) := by exact_mod_cast hfit e
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (ha e)
  have hdiff := mul_le_mul_of_nonneg_left
    (show h ≤ g from le_max_left _ _) (sub_nonneg.mpr hlo)
  have hs := header_energy c hc w t hη
  change energy c w ≤ (t : ℝ) ^ 2 * (h * energy a z + C) at hw
  change energy c (fun e => t + w e) ≤ _
  have hmain : energy c (fun e => t + w e) ≤ r * energy a b + L * (t : ℝ) ^ 2 := by
    dsimp only [r, L]
    change _ ≤ _ + (1 + 1 / η) * Q * _ at hs
    nlinarith only [hs, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1 + η),
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1 + η) * g),
      mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 + η),
      mul_le_mul_of_nonneg_left (le_max_left C 0) (by positivity : 0 ≤ (1 + η) * (t : ℝ) ^ 2)]
  let M := maximum b
  have hM := henergy b
  have hscale' : (t : ℝ) * B ≤ M + (n : ℝ) * B := by exact_mod_cast hscale
  have ht2 : ((t : ℝ) * B) ^ 2 ≤ 2 * energy a b + 2 * ((n : ℝ) * B) ^ 2 := by
    have hc := pow_le_pow_left₀ (by positivity) hscale' 2
    nlinarith only [hc, hM, sq_nonneg ((M : ℝ) - (n : ℝ) * B)]
  refine hmain.trans ?_
  apply (mul_le_mul_iff_of_pos_right (show 0 < (B : ℝ) ^ 2 by positivity)).mp
  have hE : 0 ≤ energy a b := sum_nonneg fun e _ => mul_nonneg (ha e) (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left ht2 hL, mul_le_mul_of_nonneg_right hB2 hE]

end Cslib.WireEnergyGrid
