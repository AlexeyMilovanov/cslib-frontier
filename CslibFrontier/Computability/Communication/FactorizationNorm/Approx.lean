/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linial–Shraibman Approximate Factorization Norm (`γ₂^α`) and Randomized Lower Bounds

This module defines the Linial–Shraibman `α`-approximate factorization norm `gamma2Approx`
(`γ₂^α`, valued in `ℝ≥0∞`) and proves its structural properties, `R_ε(f) ≥ Ω(log γ₂^α(f))` lower
bounds for public-coin protocols, and dual spectral lower bounds [LinialShraibman2009].

## Main definitions

* `Cslib.Communication.IsGamma2Approx`: `α`-approximate factorization witness `γ₂(M) ≤ B` with
  `1 ≤ A x y * M x y ≤ α`.
* `Cslib.Communication.gamma2Approx`: the Linial–Shraibman approximate factorization norm
  `γ₂^α(A)` valued in `ℝ≥0∞` (`⊤` when infeasible).

## Main results

* `Cslib.Communication.gamma2Approx_one_eq_gamma2Norm`,
  `Cslib.Communication.marginComplexity_le_gamma2Approx`,
  `Cslib.Communication.gamma2Approx_comp_le`: structural properties of `γ₂^α`.
* `Cslib.Communication.PublicCoin.Solves.gamma2Approx_le`,
  `Cslib.Communication.PublicCoin.gamma2Approx_le_of_ecomplexityFun_le`,
  `Cslib.Communication.PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le`:
  `R_ε(f) ≥ Ω(log γ₂^α(f))` lower bounds on canonical `PublicCoin`.
* `Cslib.Communication.IsGamma2Approx.dual_l2_opNorm_lower_bound`,
  `Cslib.Communication.gamma2Approx_dual_l2_opNorm_lower_bound`: dual spectral lower bounds for
  `IsGamma2Approx` and `gamma2Approx`.

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

/-- `α`-approximate factorization witness: `M` has `γ₂(M) ≤ B` and satisfies
`1 ≤ A x y * M x y ≤ α` at every entry `(x, y)` [LinialShraibman2009]. -/
@[expose] def IsGamma2Approx {X Y : Type*} (α B : ℝ) (A : Matrix X Y ℝ) : Prop :=
  ∃ M : Matrix X Y ℝ, HasFactorNorm B M ∧
    ∀ x y, 1 ≤ A x y * M x y ∧ A x y * M x y ≤ α

/-- The **Linial–Shraibman approximate factorization norm `γ₂^α(A)`**: the infimum in `ℝ≥0∞` of
`ENNReal.ofReal B` over all matrices `M` with `γ₂(M) ≤ B` and `1 ≤ A x y * M x y ≤ α` everywhere
(equaling `⊤` when no `α`-approximate factorization exists, e.g. for `α < 1` or when `A` has a zero
entry) [LinialShraibman2009]. -/
@[expose] noncomputable def gamma2Approx {X Y : Type*} (α : ℝ) (A : Matrix X Y ℝ) : ℝ≥0∞ :=
  ⨅ (B : ℝ) (_ : IsGamma2Approx α B A), ENNReal.ofReal B

theorem gamma2Approx_le {X Y : Type*} {α B : ℝ} {A : Matrix X Y ℝ}
    (h : IsGamma2Approx α B A) : gamma2Approx α A ≤ ENNReal.ofReal B :=
  iInf₂_le B h

theorem le_gamma2Approx {X Y : Type*} {α : ℝ} {C : ℝ≥0∞} {A : Matrix X Y ℝ}
    (hC : ∀ B, IsGamma2Approx α B A → C ≤ ENNReal.ofReal B) :
    C ≤ gamma2Approx α A :=
  le_iInf₂ hC

/-- `gamma2Approx α A = ⊤` if and only if no `α`-approximate factorization of `A` exists. -/
theorem gamma2Approx_eq_top_iff {X Y : Type*} {α : ℝ} {A : Matrix X Y ℝ} :
    gamma2Approx α A = ⊤ ↔ ¬ ∃ B, IsGamma2Approx α B A := by
  simp [gamma2Approx, ENNReal.ofReal_ne_top]

/-- For any finite `±1` matrix `A` (`∀ x y, A x y ^ 2 = 1`) and `1 ≤ α`, the set of
`α`-approximate factorization bounds is nonempty (witnessed by `M = A`). -/
theorem exists_isGamma2Approx_of_sq_eq_one {X Y : Type*} [Finite X] [Finite Y]
    {α : ℝ} (hα : 1 ≤ α) {A : Matrix X Y ℝ} (hA : ∀ x y, A x y ^ 2 = 1) :
    ∃ B, IsGamma2Approx α B A := by
  obtain ⟨B, hB⟩ := exists_hasFactorNorm A
  exact ⟨B, A, hB, fun x y => by rw [← sq, hA x y]; exact ⟨le_rfl, hα⟩⟩

/-- `γ₂^α(A)` is nonincreasing in `α` for every matrix `A` (with infeasible `α` equal to `⊤`). -/
theorem gamma2Approx_anti {X Y : Type*} {α₁ α₂ : ℝ} {A : Matrix X Y ℝ}
    (hα : α₁ ≤ α₂) :
    gamma2Approx α₂ A ≤ gamma2Approx α₁ A :=
  le_gamma2Approx fun _ ⟨M, hM, hbd⟩ =>
    gamma2Approx_le ⟨M, hM, fun x y => ⟨(hbd x y).1, (hbd x y).2.trans hα⟩⟩

/-- At `α = 1`, `γ₂^1(A) = ENNReal.ofReal (γ₂(A))` for every finite `±1` matrix `A`
(`∀ x y, A x y ^ 2 = 1`). -/
theorem gamma2Approx_one_eq_gamma2Norm {X Y : Type*} [Finite X] [Finite Y] {A : Matrix X Y ℝ}
    (hA : ∀ x y, A x y ^ 2 = 1) :
    gamma2Approx 1 A = ENNReal.ofReal (gamma2Norm A) := by
  have hiff : ∀ B, IsGamma2Approx 1 B A ↔ HasFactorNorm B A := fun B => by
    constructor
    · rintro ⟨M, hM, hbd⟩
      have hMA : M = A := by
        ext x y
        have h1 : A x y * M x y = 1 := le_antisymm (hbd x y).2 (hbd x y).1
        calc M x y = A x y ^ 2 * M x y := by rw [hA x y, one_mul]
          _ = A x y * (A x y * M x y) := by ring
          _ = A x y := by rw [h1, mul_one]
      exact hMA ▸ hM
    · intro hB
      exact ⟨A, hB, fun x y => by rw [← sq, hA x y]; exact ⟨le_rfl, le_rfl⟩⟩
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨B, hB, hBlt⟩ := exists_lt_of_csInf_lt
      (show {B : ℝ | HasFactorNorm B A}.Nonempty from exists_hasFactorNorm A)
      (lt_add_of_pos_right (gamma2Norm A) (NNReal.coe_pos.mpr hε))
    calc gamma2Approx 1 A
        ≤ ENNReal.ofReal B := gamma2Approx_le ((hiff B).mpr hB)
      _ ≤ ENNReal.ofReal (gamma2Norm A + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hBlt.le
      _ = ENNReal.ofReal (gamma2Norm A) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (gamma2Norm_nonneg A) (NNReal.coe_nonneg ε),
            ENNReal.ofReal_coe_nnreal]
  · exact le_gamma2Approx fun B hB => ENNReal.ofReal_le_ofReal (gamma2Norm_le ((hiff B).mp hB))

/-- Margin complexity `mc(f) = γ₂^∞(signMatrix ℝ f)` is at most `γ₂^α(signMatrix ℝ f)` for every
finite `f` and `α : ℝ`. -/
theorem marginComplexity_le_gamma2Approx {X Y : Type*} [Finite X] [Finite Y]
    (α : ℝ) (f : X → Y → Bool) :
    ENNReal.ofReal (marginComplexity f) ≤ gamma2Approx α (signMatrix ℝ f) :=
  le_gamma2Approx fun _ ⟨_, hM, hbd⟩ =>
    ENNReal.ofReal_le_ofReal (marginComplexity_le hM fun x y => by rw [mul_comm]; exact (hbd x y).1)

/-- Pullback / submatrix monotonicity for `γ₂^α`: restricting inputs cannot increase `γ₂^α`. -/
theorem gamma2Approx_comp_le {X Y X' Y' : Type*} {α : ℝ} {A : Matrix X Y ℝ}
    (φ : X' → X) (ψ : Y' → Y) :
    gamma2Approx α (A.submatrix φ ψ) ≤ gamma2Approx α A :=
  le_gamma2Approx fun _ ⟨M, hM, hbd⟩ =>
    gamma2Approx_le ⟨M.submatrix φ ψ, hM.submatrix φ ψ, fun x y => hbd (φ x) (ψ y)⟩

/-- Transposition invariance of `γ₂^α`. -/
theorem gamma2Approx_transpose {X Y : Type*} (α : ℝ) (A : Matrix X Y ℝ) :
    gamma2Approx α Aᵀ = gamma2Approx α A := by
  apply le_antisymm <;> refine le_gamma2Approx fun _ ⟨M, hM, hbd⟩ => gamma2Approx_le ?_
  · exact ⟨Mᵀ, hM.transpose, fun x y => hbd y x⟩
  · exact ⟨Mᵀ, hM.transpose, fun y x => hbd x y⟩

private theorem isGamma2Approx_smul_inv {X Y : Type*} {A F : Matrix X Y ℝ} {B lo hi : ℝ}
    (hlo : 0 < lo) (hF : HasFactorNorm B F)
    (hbd : ∀ x y, lo ≤ A x y * F x y ∧ A x y * F x y ≤ hi) :
    IsGamma2Approx (hi / lo) (B / lo) A := by
  refine ⟨lo⁻¹ • F, ?_, fun x y => ?_⟩
  · have hsm := hF.smul lo⁻¹
    rwa [abs_of_pos (inv_pos.mpr hlo), inv_mul_eq_div] at hsm
  · have heq : A x y * (lo⁻¹ • F) x y = (A x y * F x y) / lo := by
      simp only [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [heq]
    exact ⟨(one_le_div hlo).mpr (hbd x y).1, div_le_div_of_nonneg_right (hbd x y).2 hlo.le⟩

/-- Equivalence with `ℓ^∞` `ε`-approximation: if `HasFactorNorm B F` and
`|F x y - A x y| ≤ ε` (`0 ≤ ε < 1`) for a `±1` matrix `A`, then
`gamma2Approx ((1 + ε) / (1 - ε)) A ≤ ENNReal.ofReal (B / (1 - ε))`. -/
theorem gamma2Approx_le_div_of_abs_sub_le {X Y : Type*} {A F : Matrix X Y ℝ} {B ε : ℝ}
    (hA : ∀ x y, A x y = 1 ∨ A x y = -1) (hε : ε < 1)
    (hF : HasFactorNorm B F) (happrox : ∀ x y, |F x y - A x y| ≤ ε) :
    gamma2Approx ((1 + ε) / (1 - ε)) A ≤ ENNReal.ofReal (B / (1 - ε)) := by
  have hpos : 0 < 1 - ε := by linarith
  refine gamma2Approx_le (isGamma2Approx_smul_inv hpos hF fun x y => ?_)
  have habs : |A x y * F x y - 1| ≤ ε := by
    have hsq : A x y * A x y = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    have hmul : A x y * F x y - 1 = A x y * (F x y - A x y) := by
      linarith [mul_sub (A x y) (F x y) (A x y)]
    rw [hmul, abs_mul]
    have ha1 : |A x y| = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    rw [ha1, one_mul]
    exact happrox x y
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

private theorem hasFactorNorm_expected_signMatrix {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {μ : PublicCoin X Y Bool} {c : ℕ} (hdepth : μ.depth ≤ c) :
    HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c))
      (Matrix.of fun x y =>
        ∑ g : X → Y → Bool, ((PMF.map Protocol.run μ g).toReal) * signMatrix ℝ g x y) := by
  classical
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  let w : (X → Y → Bool) → ℝ := fun g => (ν g).toReal
  have hw_nn : ∀ g, 0 ≤ w g := fun _ => ENNReal.toReal_nonneg
  let F : Matrix X Y ℝ := Matrix.of fun x y => ∑ g : X → Y → Bool, w g * signMatrix ℝ g x y
  have hfin := HasFactorNorm.finset_sum (univ : Finset (X → Y → Bool))
    (F := fun g => w g • signMatrix ℝ g)
    (B := fun g => w g * Real.sqrt ((2 : ℝ) ^ c)) fun g _ => ?_
  · have hF_eq : ∑ g : X → Y → Bool, w g • signMatrix ℝ g = F := by
      ext x y
      simp [F, Matrix.sum_apply, Matrix.smul_apply]
    rwa [Probability.PMF.sum_toReal_mul_const ν, hF_eq] at hfin
  · by_cases hg0 : w g = 0
    · rw [hg0, zero_smul, zero_mul]
      exact HasFactorNorm.zero
    · have hg_supp : g ∈ ν.support := by
        rw [PMF.mem_support_iff]
        intro h0
        exact hg0 (by simp [w, h0])
      obtain ⟨p, hp_supp, hp_run⟩ := (PMF.mem_support_map_iff Protocol.run μ g).mp hg_supp
      have hp_depth : p.depth ≤ c :=
        Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hdepth)
      have hpg : HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) (signMatrix ℝ g) := by
        rw [← hp_run]
        exact (Protocol.hasFactorNorm_sqrt_two_pow_depth p).mono
          (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hp_depth))
      simpa [abs_of_nonneg (hw_nn g)] using hpg.smul (w g)

/-- Every depth-`≤ c` public-coin protocol solving `f : X → Y → Bool` with error `ε < 1 / 2`
produces an `α = 1 / (1 - 2 ε)` approximate factorization witness of norm at most
`√(2 ^ c) / (1 - 2 ε)` [LinialShraibman2009]. -/
theorem PublicCoin.Solves.exists_isGamma2Approx {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {ε : ℝ} {c : ℕ}
    (hε : ε < 1 / 2)
    (hsolves : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    IsGamma2Approx (1 / (1 - 2 * ε)) (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε))
      (signMatrix ℝ f) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hγ_pos : 0 < 1 - 2 * ε := by linarith
  let ν : PMF (X → Y → Bool) := PMF.map Protocol.run μ
  let w : (X → Y → Bool) → ℝ := fun g => (ν g).toReal
  have hw_sum : ∑ g : X → Y → Bool, w g = 1 := Probability.PMF.sum_toReal ν
  let F : Matrix X Y ℝ := Matrix.of fun x y => ∑ g : X → Y → Bool, w g * signMatrix ℝ g x y
  have hF_norm : HasFactorNorm (Real.sqrt ((2 : ℝ) ^ c)) F :=
    hasFactorNorm_expected_signMatrix hdepth
  have hF_bd (x : X) (y : Y) :
      1 - 2 * ε ≤ signMatrix ℝ f x y * F x y ∧ signMatrix ℝ f x y * F x y ≤ 1 := by
    have hsign_prod (g : X → Y → Bool) :
        signMatrix ℝ f x y * signMatrix ℝ g x y = if f x y = g x y then (1 : ℝ) else -1 := by
      simp only [signMatrix_apply_eq_signVal]
      cases f x y <;> cases g x y <;> norm_num [signVal]
    have hsplit :
        signMatrix ℝ f x y * F x y =
          1 - 2 * ∑ g : X → Y → Bool, if f x y ≠ g x y then w g else 0 := by
      dsimp only [F, Matrix.of_apply]
      rw [mul_sum]
      have hterm (g : X → Y → Bool) :
          signMatrix ℝ f x y * (w g * signMatrix ℝ g x y) =
            w g - if f x y ≠ g x y then 2 * w g else 0 := by
        rw [mul_left_comm, hsign_prod g]
        by_cases hfg : f x y = g x y
        · simp [hfg]
        · simp [hfg]
          ring
      simp_rw [hterm, sum_sub_distrib, hw_sum]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun g _ => by split_ifs <;> ring
    have herr_eq :
        (∑ g : X → Y → Bool, if f x y ≠ g x y then w g else 0) =
          μ.errorProb (fun x y b => f x y = b) x y := by
      unfold PublicCoin.errorProb PMF.errorProb
      have hpre : Protocol.run ⁻¹' {g : X → Y → Bool | f x y ≠ g x y} =
          {p : Protocol X Y Bool | ¬f x y = p.run x y} := by
        ext p
        simp
      rw [← hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum (fun g _ => by
          by_cases h : g ∈ {g : X → Y → Bool | f x y ≠ g x y}
          · rw [Set.indicator_of_mem h]
            exact PMF.apply_ne_top _ g
          · rw [Set.indicator_of_notMem h]
            exact ENNReal.zero_ne_top)]
      refine sum_congr rfl fun g _ => ?_
      by_cases h : f x y ≠ g x y <;> simp [w, ν, h]
    rw [hsplit, herr_eq]
    have herr_le : μ.errorProb (fun x y b => f x y = b) x y ≤ ε := hsolves x trivial y trivial
    have herr_nn : 0 ≤ μ.errorProb (fun x y b => f x y = b) x y := PublicCoin.errorProb_nonneg
    exact ⟨by linarith, by linarith⟩
  exact isGamma2Approx_smul_inv hγ_pos hF_norm hF_bd

/-- **Linial–Shraibman randomized communication lower bound (`R_ε(f) ≥ Ω(log γ₂^α(f))`)**
[LinialShraibman2009]: every depth-`≤ c` public-coin protocol solving `f` with error `ε < 1 / 2`
satisfies `(1 - 2 ε) * γ₂^{1 / (1 - 2 ε)}(signMatrix ℝ f) ≤ √(2 ^ c)`. -/
theorem PublicCoin.Solves.gamma2Approx_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {μ : PublicCoin X Y Bool} {ε : ℝ} {c : ℕ}
    (hε : ε < 1 / 2)
    (hsolves : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by
  have hpos : 0 < 1 - 2 * ε := by linarith
  have hle := _root_.Cslib.Communication.gamma2Approx_le (hsolves.exists_isGamma2Approx hε hdepth)
  calc ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f)
      ≤ ENNReal.ofReal (1 - 2 * ε) * ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε)) :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal ((1 - 2 * ε) * (Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * ε))) :=
        (ENNReal.ofReal_mul hpos.le).symm
    _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by rw [mul_div_cancel₀ _ hpos.ne']

/-- Communication-complexity form of `PublicCoin.Solves.gamma2Approx_le`. -/
theorem PublicCoin.gamma2Approx_le_of_ecomplexityFun_le {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {ε : ℝ} {c : ℕ} (hε : ε < 1 / 2)
    (hc : PublicCoin.ecomplexityFun ε f ≤ c) :
    ENNReal.ofReal (1 - 2 * ε) * gamma2Approx (1 / (1 - 2 * ε)) (signMatrix ℝ f) ≤
      ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ c)) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  exact hsol.gamma2Approx_le hε hdepth

/-- Bounded-error `ε = 1 / 3` specialization: `γ₂^3(signMatrix ℝ f) ≤ 3 * √(2 ^ c)`. -/
theorem PublicCoin.gamma2Approx_three_le_of_ecomplexityFun_one_third_le
    {X Y : Type*} [Finite X] [Finite Y] {f : X → Y → Bool} {c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) f ≤ c) :
    gamma2Approx 3 (signMatrix ℝ f) ≤ ENNReal.ofReal (3 * Real.sqrt ((2 : ℝ) ^ c)) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  have h := _root_.Cslib.Communication.gamma2Approx_le
    (hsol.exists_isGamma2Approx (by norm_num : (1 / 3 : ℝ) < 1 / 2) hdepth)
  have h1 : (1 : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = 3 := by norm_num
  have h2 : Real.sqrt ((2 : ℝ) ^ c) / (1 - 2 * (1 / 3 : ℝ)) = 3 * Real.sqrt ((2 : ℝ) ^ c) := by
    ring
  rwa [h1, h2] at h

/-- **Dual spectral lower bound for `IsGamma2Approx`**: for any `±1` matrix `A`, any dual matrix
`Ψ : Matrix X Y ℝ`, and any `IsGamma2Approx α B A`,
`((α + 1) / 2) ⟨A, Ψ⟩ - ((α - 1) / 2) ‖Ψ‖₁ ≤ B * √(|X| * |Y|) * ‖Ψ‖`. -/
theorem IsGamma2Approx.dual_l2_opNorm_lower_bound
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α B : ℝ} {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (happrox : IsGamma2Approx α B A) (Ψ : Matrix X Y ℝ) :
    ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖ := by
  rcases happrox with ⟨M, hM, hbd⟩
  have hdiff_pt (x : X) (y : Y) :
      |M x y - ((α + 1) / 2) * A x y| ≤ (α - 1) / 2 := by
    have hsq : A x y * A x y = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    have ha1 : |A x y| = 1 := by rcases hA x y with h | h <;> rw [h] <;> norm_num
    have hmul : A x y * (M x y - ((α + 1) / 2) * A x y) = A x y * M x y - (α + 1) / 2 := by
      rw [mul_sub, mul_left_comm, hsq, mul_one]
    have habs : |A x y * M x y - (α + 1) / 2| ≤ (α - 1) / 2 := by
      rw [abs_le]
      exact ⟨by linarith [(hbd x y).1], by linarith [(hbd x y).2]⟩
    calc |M x y - ((α + 1) / 2) * A x y|
        = |A x y| * |M x y - ((α + 1) / 2) * A x y| := by rw [ha1, one_mul]
      _ = |A x y * (M x y - ((α + 1) / 2) * A x y)| := (abs_mul _ _).symm
      _ = |A x y * M x y - (α + 1) / 2| := by rw [hmul]
      _ ≤ (α - 1) / 2 := habs
  have hdiff_sum :
      |∑ x : X, ∑ y : Y, M x y * Ψ x y -
        ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y)| ≤
      ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) := by
    have hrew :
        ∑ x : X, ∑ y : Y, M x y * Ψ x y - ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) =
        ∑ x : X, ∑ y : Y, (M x y - ((α + 1) / 2) * A x y) * Ψ x y := by
      sum_ring
    rw [hrew, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hdiff_pt x y) (abs_nonneg _)
  have hlo :
      ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) ≤
      ∑ x : X, ∑ y : Y, M x y * Ψ x y := by
    linarith [(abs_le.mp hdiff_sum).1]
  exact hlo.trans ((le_abs_self _).trans (hM.abs_sum_mul_le_l2_opNorm))

/-- **Dual spectral lower bound for `gamma2Approx`** [LinialShraibman2009]: for any `±1` matrix
`A`, `α : ℝ`, and dual matrix `Ψ`,
`ENNReal.ofReal (((α + 1) / 2) ⟨A, Ψ⟩ - ((α - 1) / 2) ‖Ψ‖₁) ≤ γ₂^α(A) · √(|X| · |Y|) · ‖Ψ‖`. -/
theorem gamma2Approx_dual_l2_opNorm_lower_bound
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α : ℝ} {A : Matrix X Y ℝ} (hA : ∀ x y, A x y = 1 ∨ A x y = -1)
    (Ψ : Matrix X Y ℝ) :
    ENNReal.ofReal (((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|)) ≤
      gamma2Approx α A *
        ENNReal.ofReal (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖) := by
  set C := Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖Ψ‖
  have hC_nn : 0 ≤ C := by positivity
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · have hlhs0 : ((α + 1) / 2) * (∑ x : X, ∑ y : Y, A x y * Ψ x y) -
        ((α - 1) / 2) * (∑ x : X, ∑ y : Y, |Ψ x y|) = 0 := by
      rcases mul_eq_zero.mp hC0.symm with hsqrt | hnorm
      · have hprod : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0 := by
          have := congrArg (· ^ 2) hsqrt
          simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y)]
            using this
        rcases mul_eq_zero.mp hprod with hX | hY
        · have : IsEmpty X := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hX)
          simp
        · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hY)
          simp
      · have hΨ : Ψ = 0 := norm_eq_zero.mp hnorm
        simp [hΨ]
    rw [hlhs0, ENNReal.ofReal_zero]
    exact zero_le
  · have hC_ne0 : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC_pos
    rw [← ENNReal.div_le_iff hC_ne0 ENNReal.ofReal_ne_top]
    refine le_gamma2Approx fun B hB => ?_
    have hB_nn : 0 ≤ B := let ⟨_, hM, _⟩ := hB; hM.nonneg
    rw [ENNReal.div_le_iff hC_ne0 ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hB_nn]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [C, mul_assoc] using hB.dual_l2_opNorm_lower_bound hA Ψ)

end Cslib.Communication
