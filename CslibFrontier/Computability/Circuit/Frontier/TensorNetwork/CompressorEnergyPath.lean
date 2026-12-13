/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorBlockEnergy

/-!
# Energy along finite term histories

A branch of a finite block expansion records its initial and final position count
and energy. Extending the branch with zero positions and energy after its last
step lets the uniform square-root estimate apply at its exact terminal depth.
`exists_path_sqrt_bound` uses the positive part of the charge to cover all `EnergyPath`s,
including those with a negative quadratic term.
-/

public section

namespace Cslib.Circuits.Frontier.Compressor

/-- A finite history of physical quarter-contractions, indexed by its two endpoints. -/
inductive EnergyPath (κ c : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | nil {P E} (hp : 0 ≤ P) (he : 0 ≤ E) : EnergyPath κ c 0 P E P E
  | cons {t P E Q F R G} (hp : 0 ≤ P) (he : 0 ≤ E)
      (positions : Q ≤ P / κ) (energy : F ≤ E / 4 + c * P ^ 2)
      (tail : EnergyPath κ c t Q F R G) : EnergyPath κ c (t + 1) P E R G

private theorem EnergyPath.extend {κ c P E R G : ℝ} {t : ℕ} (path : EnergyPath κ c t P E R G)
    (hk : 0 ≤ κ) :
    ∃ p e : ℕ → ℝ, p 0 = P ∧ e 0 = E ∧ p t = R ∧ e t = G ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ e i) ∧ (∀ i, p (i + 1) ≤ p i / κ) ∧
      ∀ i, e (i + 1) ≤ e i / 4 + max c 0 * p i ^ 2 := by
  induction path with
  | @nil P E hp he =>
    refine ⟨(fun i => Nat.casesOn i P (fun _ => 0)),
      (fun i => Nat.casesOn i E (fun _ => 0)), rfl, rfl,
      rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro i; cases i <;> first | exact hp | exact le_rfl
    · intro i; cases i <;> first | exact he | exact le_rfl
    · intro i; cases i <;> exact div_nonneg (by first | assumption | exact le_rfl) hk
    · intro i; cases i <;> exact add_nonneg (div_nonneg (by first | assumption | exact le_rfl)
        (by norm_num)) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
  | @cons t P E Q F R G hp he positions energy tail ih =>
    obtain ⟨p, e, p₀, e₀, pt, et, ppos, epos, pstep, estep⟩ := ih
    refine ⟨(fun i => Nat.casesOn i P p), (fun i => Nat.casesOn i E e),
      rfl, rfl, pt, et, ?_, ?_, ?_, ?_⟩
    · intro i; cases i with | zero => exact hp | succ i => exact ppos i
    · intro i; cases i with | zero => exact he | succ i => exact epos i
    · intro i; cases i with
      | zero => exact p₀.trans_le positions
      | succ i => exact pstep i
    · intro i; cases i with
      | zero => exact e₀.trans_le (energy.trans
          (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left c 0) (sq_nonneg P)) _))
      | succ i => exact estep i

/-- One square-root constant works simultaneously for all finite histories and depths. -/
theorem exists_path_sqrt_bound {κ c : ℝ} (hk : 2 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t P E R G}, EnergyPath κ c t P E R G →
      (2 : ℝ) ^ t * √G ≤ √E + C * P := by
  obtain ⟨C, hC, bound⟩ := exists_sqrt_energy_bound hk (le_max_right c 0)
  refine ⟨C, hC, fun {t P E R G} path => ?_⟩
  obtain ⟨p, e, p₀, e₀, _, et, ppos, epos, pstep, estep⟩ :=
    path.extend (le_trans (by norm_num) hk.le)
  simpa only [et, e₀, p₀] using bound p e ppos epos pstep estep t

end Cslib.Circuits.Frontier.Compressor
