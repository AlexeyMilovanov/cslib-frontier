/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Lyapunov
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected Euler discretization and uniqueness for projected orthant dynamics

This module provides:

1. **Monotonicity and uniqueness**: `sub_mul_projDrift_sub_le` and
   `eqOn_of_monotone_projDrift_traj` prove global uniqueness on `[0, ∞)` for Carathéodory
   projected-orthant trajectories with monotone unprojected drift.
2. **Projected Euler scheme and Lipschitz bounds**: `projEulerSeq`, `projEulerInterp`,
   grid-point evaluation (`projEulerInterp_zero`, `projEulerInterp_nat_mul`), nonnegativity
   (`projEulerInterp_nonneg`), and global Lipschitz estimates (`abs_projEulerInterp_sub_le`).

## Main definitions

* `Cslib.GameTheory.projEulerSeq`: explicit projected Euler sequence on the nonnegative orthant.
* `Cslib.GameTheory.projEulerInterp`: piecewise-linear interpolant of an Euler sequence.

## Main results

* `Cslib.GameTheory.sub_mul_projDrift_sub_le`
* `Cslib.GameTheory.eqOn_of_monotone_projDrift_traj`
* `Cslib.GameTheory.abs_projEulerInterp_sub_le`
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Monotonicity of `projDrift` and global uniqueness -/

/-- Two-point monotonicity inequality for the orthant projection `projDrift`: for `0 ≤ p` and
`0 ≤ q`, `(p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b)`. -/
theorem sub_mul_projDrift_sub_le {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p - q) * (projDrift a p - projDrift b q) ≤ (p - q) * (a - b) := by
  have h1 : (p - q) * projDrift a p ≤ (p - q) * a := mul_projDrift_le hp hq
  have h2 : (q - p) * projDrift b q ≤ (q - p) * b := mul_projDrift_le hq hp
  linarith

/-- Global uniqueness of Carathéodory projected-orthant trajectories under a monotone unprojected
drift: if `p₁ 0 = p₂ 0` and `∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0` for all `s ≥ 0`, then
`p₁ t = p₂ t` for all `t ≥ 0`. -/
theorem eqOn_of_monotone_projDrift_traj {L : Type*} [Fintype L]
    {p₁ p₂ F₁ F₂ : ℝ → L → ℝ}
    (hp₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₁ t l)
    (hp₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p₂ t l)
    (hp₁ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₁ s l) (p₁ s l)) volume 0 t ∧
        p₁ t l = p₁ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₁ s l) (p₁ s l))
    (hp₂ : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => projDrift (F₂ s l) (p₂ s l)) volume 0 t ∧
        p₂ t l = p₂ 0 l + ∫ s in (0 : ℝ)..t, projDrift (F₂ s l) (p₂ s l))
    (hinit : p₁ 0 = p₂ 0)
    (hmono : ∀ s ∈ Ici (0 : ℝ), ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := by
  let q : ℝ → L → ℝ := fun t l => p₁ t l - p₂ t l
  let dq : ℝ → L → ℝ := fun s l => projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)
  have hq_traj : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun s => dq s l) volume 0 t ∧
        q t l = q 0 l + ∫ s in (0 : ℝ)..t, dq s l := fun l t ht => by
    refine ⟨(hp₁ l t ht).1.sub (hp₂ l t ht).1, ?_⟩
    rw [intervalIntegral.integral_sub (hp₁ l t ht).1 (hp₂ l t ht).1]
    dsimp only [q]
    linarith [(hp₁ l t ht).2, (hp₂ l t ht).2]
  intro t ht
  obtain ⟨hint, heq⟩ := lyapunov_sub_eq_integral (pStar := (0 : L → ℝ)) hq_traj le_rfl ht
  simp only [Pi.zero_apply] at heq hint
  have hq0_eq : q 0 = 0 := funext fun l => by simp [q, hinit]
  have hV0 : lyapunov (0 : L → ℝ) (q 0) = 0 := by rw [hq0_eq, lyapunov_eq_zero_iff]
  have hint_nonpos : ∫ s in (0 : ℝ)..t, ∑ l, (q s l - 0) * dq s l ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun s hs => by
      have hs0 : s ∈ Ici (0 : ℝ) := hs.1
      calc ∑ l, (q s l - 0) * dq s l
          = ∑ l, (p₁ s l - p₂ s l) * (projDrift (F₁ s l) (p₁ s l) - projDrift (F₂ s l) (p₂ s l)) :=
            Finset.sum_congr rfl fun l _ => by simp [q, dq]
        _ ≤ ∑ l, (p₁ s l - p₂ s l) * (F₁ s l - F₂ s l) :=
            Finset.sum_le_sum fun l _ => sub_mul_projDrift_sub_le (hp₁0 s hs0 l) (hp₂0 s hs0 l)
        _ ≤ 0 := hmono s hs0
    rwa [intervalIntegral.integral_zero] at hle
  have hVt0 : lyapunov (0 : L → ℝ) (q t) = 0 :=
    le_antisymm (by linarith) (lyapunov_nonneg 0 (q t))
  have hqt0 : q t = 0 := lyapunov_eq_zero_iff.mp hVt0
  funext l
  have hl := congrFun hqt0 l
  simp only [q, Pi.zero_apply, sub_eq_zero] at hl
  exact hl

/-! ### Explicit projected Euler discretization and grid estimates -/

/-- Explicit projected Euler sequence with step size `h` on the nonnegative orthant:
`p_{k + 1, l} = max 0 (p_{k, l} + h * (g (p_k) l - (c₀ l + svc (sel p_k) l)))`. -/
@[expose] noncomputable def projEulerSeq {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) (p₀ : L → ℝ) (h : ℝ) : ℕ → L → ℝ
  | 0 => p₀
  | k + 1 => fun l =>
      let pk := projEulerSeq g c₀ svc sel p₀ h k
      max 0 (pk l + h * (g pk l - (c₀ l + svc (sel pk) l)))

/-- Piecewise-linear interpolation of an Euler sequence `seq` with uniform step size `h > 0`,
extended constantly by `seq 0` for `t ≤ 0`. -/
@[expose] noncomputable def projEulerInterp {L : Type*}
    (seq : ℕ → L → ℝ) (h t : ℝ) (l : L) : ℝ :=
  if t ≤ 0 then seq 0 l
  else
    let k : ℕ := Nat.floor (t / h)
    let θ : ℝ := t / h - (k : ℝ)
    (1 - θ) * seq k l + θ * seq (k + 1) l

theorem projEulerSeq_nonneg {L S : Type*}
    (g : (L → ℝ) → L → ℝ) (c₀ : L → ℝ) (svc : (S → ℝ) →ₗ[ℝ] (L → ℝ))
    (sel : (L → ℝ) → (S → ℝ)) {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) (h : ℝ) :
    ∀ k l, 0 ≤ projEulerSeq g c₀ svc sel p₀ h k l
  | 0, l => hp₀ l
  | _ + 1, _ => le_max_left 0 _

theorem projEulerInterp_zero {L : Type*} (seq : ℕ → L → ℝ) (h : ℝ) :
    projEulerInterp seq h 0 = seq 0 := by
  funext l
  simp [projEulerInterp]

/-- `projEulerInterp` agrees with `seq k` at every grid point `k * h` (`h > 0`). -/
theorem projEulerInterp_nat_mul {L : Type*} (seq : ℕ → L → ℝ) {h : ℝ} (hh : 0 < h)
    (k : ℕ) (l : L) : projEulerInterp seq h ((k : ℝ) * h) l = seq k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [projEulerInterp]
  · have hpos : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr hk) hh
    simp only [projEulerInterp, not_le.mpr hpos, ↓reduceIte, mul_div_cancel_right₀ _ hh.ne',
      Nat.floor_natCast, sub_self, sub_zero, one_mul, zero_mul, add_zero]

theorem projEulerInterp_nonneg {L : Type*} {seq : ℕ → L → ℝ}
    (hseq : ∀ k l, 0 ≤ seq k l) {h t : ℝ} (hh : 0 < h) (l : L) :
    0 ≤ projEulerInterp seq h t l := by
  unfold projEulerInterp
  split_ifs with hle
  · exact hseq 0 l
  · have hdiv : 0 ≤ t / h := div_nonneg (not_le.mp hle).le hh.le
    have hθ0 : 0 ≤ t / h - (Nat.floor (t / h) : ℝ) := sub_nonneg.mpr (Nat.floor_le hdiv)
    have hθ1 : t / h - (Nat.floor (t / h) : ℝ) ≤ 1 := by
      linarith [Nat.lt_floor_add_one (t / h)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (hseq _ l)) (mul_nonneg hθ0 (hseq _ l))

private theorem abs_projEulerInterp_sub_le_of_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * (t - s) := by
  have hformula : ∀ u : ℝ, 0 ≤ u →
      projEulerInterp seq h u l =
        (1 - (u / h - (Nat.floor (u / h) : ℝ))) * seq (Nat.floor (u / h)) l +
        (u / h - (Nat.floor (u / h) : ℝ)) * seq (Nat.floor (u / h) + 1) l := fun u hu => by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp [projEulerInterp]
    · simp [projEulerInterp, not_le.mpr hpos]
  have hcell : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      b ≤ ((Nat.floor (a / h) + 1 : ℕ) : ℝ) * h →
      |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤ B * (b - a) := by
    intro a b ha hab hb_le
    set k := Nat.floor (a / h)
    have hfa := hformula a ha
    have hfb : projEulerInterp seq h b l =
        (1 - (b / h - (k : ℝ))) * seq k l + (b / h - (k : ℝ)) * seq (k + 1) l := by
      rcases eq_or_lt_of_le hb_le with rfl | hb_lt
      · rw [projEulerInterp_nat_mul seq hh (k + 1) l, mul_div_cancel_right₀ _ hh.ne']
        push_cast
        ring
      · have hkb : Nat.floor (b / h) = k :=
          le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg (ha.trans hab) hh.le)).mpr
            ((div_lt_iff₀ hh).mpr hb_lt)))
            (Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le))
        rw [hformula b (ha.trans hab), hkb]
    rw [hfb, hfa]
    have hdiff : ((1 - (b / h - (k : ℝ))) * seq k l + (b / h - (k : ℝ)) * seq (k + 1) l) -
        ((1 - (a / h - (k : ℝ))) * seq k l + (a / h - (k : ℝ)) * seq (k + 1) l) =
        ((b - a) / h) * (seq (k + 1) l - seq k l) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le)]
    calc (b - a) / h * |seq (k + 1) l - seq k l|
        ≤ (b - a) / h * (h * B) :=
          mul_le_mul_of_nonneg_left (hstep k l) (div_nonneg (sub_nonneg.mpr hab) hh.le)
      _ = B * (b - a) := by field_simp [hh.ne']
  have hind : ∀ n : ℕ, ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      Nat.floor (b / h) - Nat.floor (a / h) = n →
      |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤ B * (b - a) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hsub
      have hfloor_eq : Nat.floor (b / h) = Nat.floor (a / h) :=
        le_antisymm (Nat.sub_eq_zero_iff_le.mp hsub)
          (Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le))
      refine hcell ha hab ?_
      have hlt : b / h < (Nat.floor (a / h) : ℝ) + 1 := hfloor_eq ▸ Nat.lt_floor_add_one (b / h)
      push_cast
      exact ((div_lt_iff₀ hh).mp hlt).le
    | succ n ih =>
      intro a b ha hab hsub
      set k := Nat.floor (a / h)
      set u : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hau : a ≤ u := by
        have hlt : a / h < ((k + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one (a / h)
        exact ((div_lt_iff₀ hh).mp hlt).le
      have hub : u ≤ b := by
        have hk1 : k + 1 ≤ Nat.floor (b / h) := by omega
        exact (le_div_iff₀ hh).mp ((Nat.cast_le.mpr hk1).trans
          (Nat.floor_le (div_nonneg (ha.trans hab) hh.le)))
      have hfu : Nat.floor (u / h) = k + 1 := by
        rw [mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
      have h1 := hcell ha hau le_rfl
      have h2 := ih (ha.trans hau) hub (by rw [hfu]; omega)
      have htri : |projEulerInterp seq h b l - projEulerInterp seq h a l| ≤
          |projEulerInterp seq h b l - projEulerInterp seq h u l| +
          |projEulerInterp seq h u l - projEulerInterp seq h a l| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (projEulerInterp seq h b l - projEulerInterp seq h u l)
          (projEulerInterp seq h u l - projEulerInterp seq h a l)
      linarith
  exact hind _ hs hst rfl

/-- Global `B`-Lipschitz estimate for `projEulerInterp` on `[0, ∞)`. -/
theorem abs_projEulerInterp_sub_le {L : Type*} {seq : ℕ → L → ℝ} {h B : ℝ}
    (hh : 0 < h) (hstep : ∀ k l, |seq (k + 1) l - seq k l| ≤ h * B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (l : L) :
    |projEulerInterp seq h t l - projEulerInterp seq h s l| ≤ B * |t - s| := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep hs hst l
  · rw [abs_sub_comm (projEulerInterp seq h t l), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_projEulerInterp_sub_le_of_le hh hstep ht hts l

end Cslib.GameTheory
