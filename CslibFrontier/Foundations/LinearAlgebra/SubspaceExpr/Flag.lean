/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
import Mathlib.Tactic.Ring

/-!
# Finite flags and their pair weights

A finite flag has nondecreasing levels and a decreasing filtration indexed by the level
positions. Repeated levels are allowed [OpenAI2026HamiltonianPermanent, Section 9.3].
The modular law gives nonnegative cell weights for two flags. Summing over the second
index recovers the corresponding weight of the first flag. The dimension of the whole
space need not be one.

## Main definitions

* `Cslib.SubspaceExpr.Flag`, `Cslib.SubspaceExpr.Flag.thr`, `Cslib.SubspaceExpr.Flag.mass`.
* `Cslib.SubspaceExpr.Flag.pairMass`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} {J : Type*} [Field K]

/-- A *finite flag*: nondecreasing levels and universally decreasing thresholds, the
first being all of `X`. -/
structure Flag (K : Type u) (J : Type*) [Field K] where
  /-- The number of levels. -/
  n : ℕ
  /-- The levels, increasing. -/
  a : Fin n → ℝ
  /-- The threshold at index `k`. -/
  T : Fin n → PPExpr K J Unit
  a_mono : Monotone a
  T_anti : ∀ k l, k ≤ l → (T l).Le (T k)
  pos : 0 < n
  T_zero : PPExpr.top.Le (T ⟨0, pos⟩)

namespace Flag

variable (F G : Flag K J)

/-- The thresholds, with zero beyond the last level. -/
@[expose] def thr (k : ℕ) : PPExpr K J Unit :=
  if h : k < F.n then F.T ⟨k, h⟩ else PPExpr.zero Unit

theorem thr_of_lt {k : ℕ} (hk : k < F.n) : F.thr k = F.T ⟨k, hk⟩ := by
  simp [thr, hk]

theorem thr_of_le {k : ℕ} (hk : F.n ≤ k) : F.thr k = PPExpr.zero Unit := by
  simp [thr, not_lt.mpr hk]

theorem eval_thr_zero {M : Type u} [AddCommGroup M] [Module K M] (S : J → Submodule K M) :
    (F.thr 0).eval S = ⊤ := by
  rw [F.thr_of_lt F.pos]
  refine eq_top_iff.mpr ?_
  have := F.T_zero M S
  rwa [PPExpr.eval_top] at this

theorem thr_anti {k l : ℕ} (hkl : k ≤ l) : (F.thr l).Le (F.thr k) := by
  by_cases hl : l < F.n
  · rw [F.thr_of_lt hl, F.thr_of_lt (by omega)]
    exact F.T_anti _ _ (Fin.mk_le_mk.mpr hkl)
  · rw [F.thr_of_le (not_lt.mp hl)]
    intro N _ _ S
    rw [PPExpr.eval_zero]
    exact bot_le

variable (D : DimCalculus K J)

/-- The mass of level `k`: `dim_*(T k) - dim_*(T (k + 1))`. -/
@[expose] noncomputable def mass (k : ℕ) : ℝ := D.dim (F.thr k) - D.dim (F.thr (k + 1))

theorem mass_nonneg (k : ℕ) : 0 ≤ F.mass D k := by
  rw [mass, sub_nonneg]
  exact D.dim_mono (F.thr_anti (Nat.le_succ k))

/-- The dimension of the intersection of two thresholds. -/
@[expose] noncomputable def pairDim (k l : ℕ) : ℝ := D.dim ((F.thr k).inf (G.thr l))

/-- The mass of the grid cell `(k, l)` of the pair weights. -/
@[expose] noncomputable def pairMass (k l : ℕ) : ℝ :=
  F.pairDim G D k l - F.pairDim G D (k + 1) l - F.pairDim G D k (l + 1) +
    F.pairDim G D (k + 1) (l + 1)

/-- The pair weights are nonnegative. -/
theorem pairMass_nonneg (k l : ℕ) : 0 ≤ F.pairMass G D k l :=
  D.dim_cell_nonneg (F.thr_anti (Nat.le_succ k)) (G.thr_anti (Nat.le_succ l))

theorem pairDim_right_of_le {k l : ℕ} (hl : G.n ≤ l) : F.pairDim G D k l = 0 := by
  refine le_antisymm ?_ (D.dim_nonneg _)
  calc F.pairDim G D k l ≤ D.dim (PPExpr.zero Unit : PPExpr K J Unit) := by
        apply D.dim_mono
        intro N _ _ S
        rw [PPExpr.eval_inf, G.thr_of_le hl, PPExpr.eval_zero]
        exact inf_le_right
    _ = 0 := D.dim_zero_expr Unit

theorem pairDim_zero_right (k : ℕ) : F.pairDim G D k 0 = D.dim (F.thr k) := by
  refine D.dim_eq_of_le (fun N _ _ S => ?_) (fun N _ _ S => ?_)
  · rw [PPExpr.eval_inf]; exact inf_le_left
  · rw [PPExpr.eval_inf, G.eval_thr_zero]
    exact le_inf le_rfl le_top

/-- Summing over the second flag gives the weights of the first. -/
theorem sum_pairMass_right (k : ℕ) :
    ∑ l ∈ range G.n, F.pairMass G D k l = F.mass D k := by
  let f (l) := F.pairDim G D k l - F.pairDim G D (k + 1) l
  have h (l : ℕ) : F.pairMass G D k l = f l - f (l + 1) := by
    unfold pairMass f
    ring
  simp_rw [h]
  rw [Finset.sum_range_sub']
  unfold f
  rw [F.pairDim_right_of_le G D le_rfl, F.pairDim_right_of_le G D le_rfl,
    pairDim_zero_right, pairDim_zero_right, mass]
  ring

end Flag

end Cslib.SubspaceExpr
