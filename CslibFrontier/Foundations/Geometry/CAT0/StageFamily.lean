/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
public import CslibFrontier.Foundations.Geometry.CAT0.Quadrilateral

/-!
# Interpolating grid coordinates along geodesics

This is the interpolation step of [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2].
Consider points
`P(w, t)` of a complete CAT(0) space, indexed by a label `w` and parameters `t : Fin n → ℝ`, whose
squared distances have the quadratic form
`R(w, w') + ∑ⱼ κⱼ (tⱼ - t'ⱼ)² + ‖Ψ₀ w' - Ψ₀ w + ∑ⱼ (t'ⱼ - tⱼ) yⱼ‖²`
(`Cslib.CAT0.StageFamily.form`) for vectors `Ψ₀ w`, `yⱼ` of a real inner product space, as long as
the parameters before the stage `k` lie in `[0, 1]` and the others in `{0, 1}`
(`Cslib.CAT0.StageFamily.Holds`). Replace the coordinate `k` by its geodesic interval: the point at
`tₖ` on the geodesic from `P(w, t with tₖ = 0)` to `P(w, t with tₖ = 1)`
(`Cslib.CAT0.StageFamily.step`). The two copies of an interval bound a quadrilateral of defect zero
by the parallelogram law, so its points have Euclidean distances
(`Cslib.CAT0.dist_sq_of_quadDefect_eq_zero`), and the formula holds at the next stage
(`Cslib.CAT0.StageFamily.holds_step`). Iterating over all coordinates gives the formula for all
parameters in `[0, 1]` (`Cslib.CAT0.StageFamily.holds_iter`).

## Main definitions

* `Cslib.CAT0.StageFamily.form`, `Cslib.CAT0.StageFamily.Holds`, `Cslib.CAT0.StageFamily.iter`.

## Main results

* `Cslib.CAT0.StageFamily.holds_step`, `Cslib.CAT0.StageFamily.holds_iter`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.StageFamily

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : Type*} {n : ℕ}
  (R : W → W → ℝ) (κ : Fin n → ℝ) (Ψ₀ : W → H) (y : Fin n → H)

/-- The quadratic form of the squared distances. -/
@[expose] noncomputable def form (w w' : W) (t t' : Fin n → ℝ) : ℝ :=
  R w w' + ∑ j, κ j * (t j - t' j) ^ 2 + ‖Ψ₀ w' - Ψ₀ w + ∑ j, (t' j - t j) • y j‖ ^ 2

/-- Admissible parameters at the stage `k`: in `[0, 1]` before `k`, in `{0, 1}` from `k` on. -/
@[expose] def Adm (k : ℕ) (t : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, ((j : ℕ) < k → 0 ≤ t j ∧ t j ≤ 1) ∧ (k ≤ j → t j = 0 ∨ t j = 1)

/-- The formula holds at the stage `k`. -/
@[expose] def Holds (k : ℕ) (P : W → (Fin n → ℝ) → Y) : Prop :=
  ∀ w w' t t', Adm k t → Adm k t' → dist (P w t) (P w' t') ^ 2 = form R κ Ψ₀ y w w' t t'

/-- Replace the coordinate `k` by its geodesic interval. -/
@[expose] noncomputable def step (k : Fin n) (P : W → (Fin n → ℝ) → Y) :
    W → (Fin n → ℝ) → Y :=
  fun w t => geod (P w (Function.update t k 0)) (P w (Function.update t k 1)) (t k)

/-- The form with the coordinate `k` set to `α` and `β`, split off the other coordinates. -/
private theorem form_update (w w' : W) (t t' : Fin n → ℝ) (k : Fin n) (α β : ℝ) :
    form R κ Ψ₀ y w w' (Function.update t k α) (Function.update t' k β) =
      (R w w' + ∑ j ∈ univ.erase k, κ j * (t j - t' j) ^ 2) + κ k * (α - β) ^ 2 +
        ‖(Ψ₀ w' - Ψ₀ w + ∑ j ∈ univ.erase k, (t' j - t j) • y j) + (β - α) • y k‖ ^ 2 := by
  unfold form
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k)]
  simp only [Function.update_self]
  have h1 : ∑ j ∈ univ.erase k, κ j * (Function.update t k α j - Function.update t' k β j) ^ 2 =
      ∑ j ∈ univ.erase k, κ j * (t j - t' j) ^ 2 :=
    sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.1 hj).1, Function.update_of_ne (mem_erase.1 hj).1]
  have h2 : ∑ j ∈ univ.erase k, (Function.update t' k β j - Function.update t k α j) • y j =
      ∑ j ∈ univ.erase k, (t' j - t j) • y j :=
    sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.1 hj).1, Function.update_of_ne (mem_erase.1 hj).1]
  rw [h1, h2]
  congr 1
  · ring
  · congr 1
    abel_nf

private theorem adm_update {k : ℕ} {t : Fin n → ℝ} (ht : Adm (k + 1) t)
    (j₀ : Fin n) (hk : (j₀ : ℕ) = k)
    {α : ℝ} (hα : α = 0 ∨ α = 1) : Adm k (Function.update t j₀ α) := fun j => by
  by_cases hj : j = j₀
  · subst hj
    refine ⟨fun h => absurd h (by omega), fun _ => by simpa using hα⟩
  · rw [Function.update_of_ne hj]
    refine ⟨fun h => (ht j).1 (by omega), fun h => (ht j).2 ?_⟩
    have : (j : ℕ) ≠ k := fun h' => hj (Fin.ext (h'.trans hk.symm))
    omega

variable {R κ Ψ₀ y}

/-- **One interpolation step** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2]: if the
formula holds at the stage `k`, it holds after replacing the coordinate `k` by its geodesic
interval. -/
theorem holds_step (k : Fin n)
    {P : W → (Fin n → ℝ) → Y} (hP : Holds R κ Ψ₀ y k P) :
    Holds R κ Ψ₀ y (k + 1) (step k P) := by
  intro w w' t t' ht ht'
  have hR0 (v : W) : R v v = 0 := by
    have hz : Adm k (fun _ : Fin n => 0) := fun _ =>
      ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => Or.inl rfl⟩
    simpa [form, eq_comm] using hP v v _ _ hz hz
  -- the four corners
  set a := P w (Function.update t k 0)
  set b := P w (Function.update t k 1)
  set c := P w' (Function.update t' k 0)
  set e := P w' (Function.update t' k 1)
  have hA : ∀ {u : Fin n → ℝ}, Adm (k + 1) u → ∀ α : ℝ, (α = 0 ∨ α = 1) →
      Adm k (Function.update u k α) := fun hu α hα => adm_update hu k rfl hα
  obtain ⟨r, hr⟩ : ∃ r, R w w' + ∑ j ∈ univ.erase k, κ j * (t j - t' j) ^ 2 = r := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, Ψ₀ w' - Ψ₀ w + ∑ j ∈ univ.erase k, (t' j - t j) • y j = X := ⟨_, rfl⟩
  have hself : ∀ (v : W) (u : Fin n → ℝ),
      form R κ Ψ₀ y v v (Function.update u k 0) (Function.update u k 1) = κ k + ‖y k‖ ^ 2 := by
    intro v u
    rw [form_update, hR0]
    simp
  have hab : dist a b ^ 2 = κ k + ‖y k‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht 0 (Or.inl rfl)) (hA ht 1 (Or.inr rfl)), hself]
  have hce : dist c e ^ 2 = κ k + ‖y k‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht' 0 (Or.inl rfl)) (hA ht' 1 (Or.inr rfl)), hself]
  have hac : dist a c ^ 2 = r + ‖X‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht 0 (Or.inl rfl)) (hA ht' 0 (Or.inl rfl)), form_update, hr, hX]
    simp
  have hbe : dist b e ^ 2 = r + ‖X‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht 1 (Or.inr rfl)) (hA ht' 1 (Or.inr rfl)), form_update, hr, hX]
    simp
  have hae : dist a e ^ 2 = r + κ k + ‖X + y k‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht 0 (Or.inl rfl)) (hA ht' 1 (Or.inr rfl)), form_update, hr, hX]
    simp
  have hbc : dist b c ^ 2 = r + κ k + ‖X - y k‖ ^ 2 := by
    rw [hP _ _ _ _ (hA ht 1 (Or.inr rfl)) (hA ht' 0 (Or.inl rfl)), form_update, hr, hX]
    simp [sub_eq_add_neg]
  have hdef : quadDefect a b e c = 0 := by
    unfold quadDefect
    rw [dist_comm e c, dist_comm c a, hab, hbe, hce, hac, hae, hbc, norm_add_sq_real,
      norm_sub_sq_real]
    ring
  have hs := (ht k).1 (by omega)
  have hs' := (ht' k).1 (by omega)
  have key := dist_sq_of_quadDefect_eq_zero hdef hs.1 hs.2 hs'.1 hs'.2
    (isPointAt_geod a b hs.1 hs.2) (isPointAt_geod c e hs'.1 hs'.2)
  change dist (geod a b (t k)) (geod c e (t' k)) ^ 2 = _
  rw [key, hac, hab, hae, hbc]
  -- the target form
  have ht0 : t = Function.update t k (t k) := (Function.update_eq_self k t).symm
  have ht0' : t' = Function.update t' k (t' k) := (Function.update_eq_self k t').symm
  rw [ht0, ht0', form_update, Function.update_eq_self, Function.update_eq_self, hr, hX]
  rw [norm_add_sq_real, norm_add_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The stages: interpolate the coordinates `0, 1, …, k - 1` in turn. -/
@[expose] noncomputable def iter (P : W → (Fin n → ℝ) → Y) : ℕ → W → (Fin n → ℝ) → Y
  | 0 => P
  | k + 1 => if h : k < n then step ⟨k, h⟩ (iter P k) else iter P k

/-- **All coordinates interpolated**: the formula holds for all parameters in `[0, 1]`. -/
theorem holds_iter
    {P : W → (Fin n → ℝ) → Y} (hP : Holds R κ Ψ₀ y 0 P) :
    ∀ k ≤ n, Holds R κ Ψ₀ y k (iter P k) := by
  intro k
  induction k with
  | zero => exact fun _ => hP
  | succ k ih =>
    intro hk
    have h : k < n := by omega
    simp only [iter, h, ↓reduceDIte]
    exact holds_step ⟨k, h⟩ (ih (by omega))

end Cslib.CAT0.StageFamily
