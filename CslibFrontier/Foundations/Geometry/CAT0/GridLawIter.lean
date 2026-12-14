/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLawProfile
import CslibFrontier.Foundations.Geometry.CAT0.GridLawDisplacement

/-!
# Averaging random grids until small squares are nearly flat

This is a finite version of the averaging argument in the proof of Lemma 6.3.
Whenever a defect at scales between one and $m$ is at least $η$, average slices of the
offending block size. Equation (6.1) reduces the sum of the first $m$ pair variances
by at least $η / 4$. The sum is nonnegative, so an initial budget below $r η / 4$
forces the process to finish within $r$ steps.

Each step removes at most $m$ active coordinates. It preserves the upper bounds on
convex profile functionals and on the first variance. The displacement estimate
also controls the cumulative loss in root mean square distance at a larger scale.

## Main results

* `Cslib.CAT0.GridLaw.exists_flat`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {M : HadamardClass} {ι : Type*} {A : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype A] [Nonempty A]

omit [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] in
theorem E_nonneg (L : GridLaw M ι A) {F : L.Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ L.E F :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (L.p_nonneg ω) (hF ω)

omit [Nonempty A] in
theorem pv_nonneg {Y : Type*} [MetricSpace Y] (g : (ι → A) → Y) (S : Finset ι) : 0 ≤ pv g S :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

omit [Nonempty A] in
theorem V_nonneg (L : GridLaw M ι A) (k : ℕ) : 0 ≤ L.V k :=
  L.E_nonneg fun _ => Finset.expect_nonneg fun _ _ => pv_nonneg _ _

omit [Nonempty A] in
private theorem defect_nonneg (L : GridLaw M ι A) (j k : ℕ) : 0 ≤ L.defect j k :=
  L.E_nonneg fun _ => Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => quadDefect_nonneg _ _ _ _

/-- **Averaging until small squares are nearly flat** [OpenAI2026HamiltonianPermanent, proof of
Lemma 6.3, finitary form]. Let `m ≤ l` and `V_1(L) ≤ C`. If the active sets have at least
`l + m r` coordinates and the potential `∑_{1 ≤ k ≤ m} V_k(L)` is below `r η / 4`, iterated
averaging reaches a grid law `L'` whose defects `Def_{j,k}` with `1 ≤ j, k ≤ m` are all below `η`.
Its active sets retain at least `l` coordinates. Convex profile averages do not increase,
the first variance stays bounded by `C`, and `√V_l(L) ≤ √V_l(L') + r √(m C)`. -/
theorem exists_flat {m l : ℕ} (hml : m ≤ l) {η C : ℝ} :
    ∀ (r : ℕ) (L : GridLaw M ι A), (∀ ω, l + m * r ≤ (L.act ω).card) → L.V 1 ≤ C →
      ∑ k ∈ Icc 1 m, L.V k < r * η / 4 →
      ∃ L' : GridLaw M ι A, (∀ ω, l ≤ (L'.act ω).card) ∧
        (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, L'.defect j k < η) ∧
        (∀ Φ, ProfConvex Φ → L'.profE Φ ≤ L.profE Φ) ∧ L'.V 1 ≤ C ∧
        √(L.V l) ≤ √(L'.V l) + r * √(m * C) := by
  intro r
  induction r with
  | zero =>
    intro L _ _ hpot
    exfalso
    have := Finset.sum_nonneg fun k (_ : k ∈ Icc 1 m) => L.V_nonneg k
    simp only [Nat.cast_zero, zero_mul, zero_div] at hpot
    linarith
  | succ r ih =>
    intro L hact hC hpot
    by_cases hflat : ∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, L.defect j k < η
    · refine ⟨L, fun ω => le_trans (Nat.le_add_right _ _) (hact ω), hflat, fun _ _ => le_rfl,
        hC, ?_⟩
      have : 0 ≤ ((r + 1 : ℕ) : ℝ) * √(m * C) := by positivity
      linarith
    push Not at hflat
    obtain ⟨j, hj, k, hk, hd⟩ := hflat
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj
    have hcard : ∀ ω, l + m + m * r ≤ (L.act ω).card := fun ω => by
      simpa only [Nat.mul_succ, add_assoc, add_comm m (m * r)] using hact ω
    have hjc : ∀ ω, j ≤ (L.act ω).card := fun ω => by have := hcard ω; omega
    have hact1 : ∀ ω, l + m * r ≤ ((L.avgStep j hjc).act ω).card := fun ω => by
      rw [card_act_avgStep]
      have := hcard ω.1
      omega
    have hdrop : ∀ k' ∈ Icc 1 m,
        (L.avgStep j hjc).V k' ≤ L.V k' - L.defect j k' / 4 := fun k' hk' =>
      L.V_avgStep_le j k' fun ω => by
        have := hcard ω
        have := (Finset.mem_Icc.1 hk').2
        omega
    have hpot1 : ∑ k' ∈ Icc 1 m, (L.avgStep j hjc).V k' < r * η / 4 := by
      have h1 : ∑ k' ∈ Icc 1 m, (L.avgStep j hjc).V k' ≤
          ∑ k' ∈ Icc 1 m, L.V k' - ∑ k' ∈ Icc 1 m, L.defect j k' / 4 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum hdrop
      have h2 : L.defect j k / 4 ≤ ∑ k' ∈ Icc 1 m, L.defect j k' / 4 :=
        Finset.single_le_sum (f := fun k' => L.defect j k' / 4)
          (fun k' _ => div_nonneg (L.defect_nonneg j k') (by norm_num)) hk
      rw [Nat.cast_succ] at hpot
      linarith
    have hm1 : 1 ∈ Icc 1 m := Finset.mem_Icc.2 ⟨le_rfl, hj1.trans hjm⟩
    have hC1 : (L.avgStep j hjc).V 1 ≤ C :=
      (hdrop 1 hm1).trans
        ((sub_le_self _ (div_nonneg (L.defect_nonneg j 1) (by norm_num))).trans hC)
    obtain ⟨L', h1, h2, h3, h4, h5⟩ := ih (L.avgStep j hjc) hact1 hC1 hpot1
    refine ⟨L', h1, h2, fun Φ hΦ => ?_, h4, ?_⟩
    · refine (h3 Φ hΦ).trans ?_
      exact L.profE_avgStep_le j (fun ω => by have := hcard ω; omega) hΦ
    · have hstep := L.sqrt_V_le_avgStep j l fun ω => by have := hcard ω; omega
      have hVj : L.V j ≤ m * C :=
        (L.V_le_mul_V_one j).trans
          (mul_le_mul (by exact_mod_cast hjm) hC (L.V_nonneg 1) (by positivity))
      have hsj : √(L.V j) ≤ √(m * C) := Real.sqrt_le_sqrt hVj
      rw [Nat.cast_succ]
      linarith

end Cslib.CAT0.GridLaw
