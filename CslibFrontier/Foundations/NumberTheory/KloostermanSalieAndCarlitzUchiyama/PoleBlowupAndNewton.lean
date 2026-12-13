/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pole-Blowup Amplification and Newton–Vieta Power-Sum Identities

This module develops the purely algebraic and analytic tools used to convert coarse Stepanov
extension bounds into sharp Weil eigenvalue bounds:

* **Finite geometric-sum pole-blowup amplification (`pole_blowup_norm_le`):** if a power sum
  `∑ j, α j ^ m` satisfies `‖∑ j, α j ^ m‖ ≤ C * R ^ m` for all sufficiently large `m`, then every
  eigenvalue satisfies `‖α j‖ ≤ R`.
* **Linear factorization and universal Newton–Girard identities:** linear splitting over any
  algebraically closed field, the universal Newton–Vieta recurrence over arbitrary commutative
  rings, power-sum recovery from multiplicative recurrences, top-coefficient isolation for root
  power sums, and Vieta formulas for sums and reciprocal sums of multiset roots.

## Main results

* `Cslib.NumberTheory.pole_blowup_norm_le`: elementary pole-blowup amplification for complex power
  sums.
* `Cslib.NumberTheory.exists_frobenius_roots_of_finite_L_poly`: factors a terminating degree-`D`
  Carlitz `L`-polynomial and recovers its reciprocal root power sums.
* `Cslib.NumberTheory.power_sum_top_isolation`: isolates the dependence of the `d`-th root power
  sum on the `(n - d)`-th polynomial coefficient.
* `Cslib.NumberTheory.multiset_prod_roots_sum_and_inv_sum`: Vieta formulas for the sum and
  reciprocal sum of a multiset of roots.

## Implementation notes

The reversed-index coefficient helper (`rootProdRevCoeff`), linear factorization over
`[IsAlgClosed K]` (`exists_algClosed_linear_factors`), universal Newton–Girard identity
(`newton_vieta_identity`), and recurrence-to-power-sum recovery (`power_sums_eq_of_recurrence`)
are kept `private` inside this module as the shared internal engine for
`exists_frobenius_roots_of_finite_L_poly`, `power_sum_top_isolation`, and
`multiset_prod_roots_sum_and_inv_sum`. Lightweight polynomial degree utilities
(`natDegree_mul_le_of_le`, `natDegree_sum_lt`) are placed here so both the Stepanov and
Carlitz–Frobenius submodules can import them without cyclic dependencies.

## References

* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

/-! ### Lightweight polynomial degree utilities -/

section PolyUtils

variable {R ι : Type*} [Semiring R]

/-- Bound on the `natDegree` of a product from bounds on the factors. -/
theorem natDegree_mul_le_of_le {A B : R[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add hA hB)

/-- Strict `natDegree` bound for a finite sum of polynomials. -/
theorem natDegree_sum_lt (s : Finset ι) (f : ι → R[X])
    {b : ℕ} (hb : 0 < b) (hf : ∀ i ∈ s, (f i).natDegree < b) :
    (∑ i ∈ s, f i).natDegree < b := by
  have hle : (∑ i ∈ s, f i).natDegree ≤ b - 1 :=
    natDegree_sum_le_of_forall_le s f fun i hi => Nat.le_sub_one_of_lt (hf i hi)
  omega

end PolyUtils

/-! ### Pole-blowup amplification for complex power sums -/

/-- Elementary finite-geometric-sum pole-blowup amplification: if `‖∑ j, α j ^ m‖ ≤ C * R ^ m` for
all `m ≥ m₀` with `R > 0`, then `‖α j₀‖ ≤ R` for every `j₀`. -/
theorem pole_blowup_norm_le {k : ℕ} (α : Fin k → ℂ) {C R : ℝ}
    (hR : 0 < R) {m₀ : ℕ}
    (hpow : ∀ m : ℕ, m₀ ≤ m → ‖∑ j : Fin k, α j ^ m‖ ≤ C * R ^ m) :
    ∀ j₀ : Fin k, ‖α j₀‖ ≤ R := by
  classical
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hpow m₀ le_rfl)) (pow_pos hR m₀)
  intro j₀
  by_contra! hgt
  -- Phase 1: normalize by a maximal-modulus root `β = α j_max` of modulus `ρ > R`.
  let ρ : ℝ := univ.sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  have hρ_ge_j₀ : ‖α j₀‖ ≤ ρ := le_sup' (fun j => ‖α j‖) (mem_univ j₀)
  have hR_lt_ρ : R < ρ := hgt.trans_le hρ_ge_j₀
  have hρ_pos : 0 < ρ := hR.trans hR_lt_ρ
  obtain ⟨j_max, _, hj_max⟩ := exists_mem_eq_sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  let β : ℂ := α j_max
  have hβ_norm : ‖β‖ = ρ := hj_max.symm
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hβ_norm
    linarith
  let w : Fin k → ℂ := fun j => α j * β⁻¹
  have hw_norm_le : ∀ j : Fin k, ‖w j‖ ≤ 1 := by
    intro j
    have hj_le : ‖α j‖ ≤ ρ := le_sup' (fun i => ‖α i‖) (mem_univ j)
    rw [norm_mul, norm_inv, hβ_norm]
    exact (mul_le_mul_of_nonneg_right hj_le (inv_nonneg.mpr hρ_pos.le)).trans_eq
      (mul_inv_cancel₀ hρ_pos.ne')
  let S_eq : Finset (Fin k) := univ.filter fun j => w j = 1
  let S_ne : Finset (Fin k) := univ.filter fun j => w j ≠ 1
  have hj_max_mem : j_max ∈ S_eq := by
    rw [mem_filter]
    exact ⟨mem_univ _, mul_inv_cancel₀ hβ_ne⟩
  have hS_eq_pos : 1 ≤ #S_eq := card_pos.mpr ⟨j_max, hj_max_mem⟩
  let q_rat : ℝ := R / ρ
  have hq_nn : 0 ≤ q_rat := div_nonneg hR.le hρ_pos.le
  have hq_lt1 : q_rat < 1 := (div_lt_one hρ_pos).mpr hR_lt_ρ
  have h1_sub_pos : 0 < 1 - q_rat := sub_pos.mpr hq_lt1
  -- Phase 2: uniform geometric-series bounds for off-peak `w j ≠ 1` and the tail ratio `q_rat`.
  have hgeom_ne : ∀ (z : ℂ) (N : ℕ), ‖z‖ ≤ 1 → z ≠ 1 →
      ‖∑ m ∈ range N, z ^ (m + 1)‖ ≤ 2 / ‖1 - z‖ := by
    intro z N hz1 hzne
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.symm)
    have htele : (1 - z) * (∑ m ∈ range N, z ^ (m + 1)) = z - z ^ (N + 1) := by
      simp_rw [pow_succ']
      rw [← mul_sum, mul_left_comm, mul_comm (1 - z), geom_sum_mul_neg, mul_sub, mul_one,
        ← pow_succ']
    have hprod_norm : ‖1 - z‖ * ‖∑ m ∈ range N, z ^ (m + 1)‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖z - z ^ (N + 1)‖
          ≤ ‖z‖ + ‖z ^ (N + 1)‖ := norm_sub_le _ _
        _ = ‖z‖ + ‖z‖ ^ (N + 1) := by rw [norm_pow]
        _ ≤ 1 + 1 := add_le_add hz1 (pow_le_one₀ (norm_nonneg z) hz1)
        _ = 2 := by norm_num
    exact (le_div_iff₀' h1z_pos).mpr hprod_norm
  have hgeom_real : ∀ N : ℕ, (∑ m ∈ range N, q_rat ^ (m + 1)) ≤ 1 / (1 - q_rat) := by
    intro N
    have htele : (1 - q_rat) * (∑ m ∈ range N, q_rat ^ (m + 1)) =
        q_rat - q_rat ^ (N + 1) := by
      simp_rw [pow_succ']
      rw [← mul_sum, mul_left_comm, mul_comm (1 - q_rat), geom_sum_mul_neg, mul_sub, mul_one,
        ← pow_succ']
    have hle1 : (1 - q_rat) * (∑ m ∈ range N, q_rat ^ (m + 1)) ≤ 1 := by
      rw [htele]
      have hpow_nn : 0 ≤ q_rat ^ (N + 1) := pow_nonneg hq_nn _
      linarith only [hq_lt1, hpow_nn]
    exact (le_div_iff₀' h1_sub_pos).mpr hle1
  -- Phase 3: compare linear growth `#S_eq * N` against the uniform upper bound on `F_N`.
  let B_const : ℝ := (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) +
    ∑ j ∈ S_ne, 2 / ‖1 - w j‖
  have hN_le_B : ∀ N : ℕ, (N : ℝ) ≤ B_const := by
    intro N
    let F_N : ℂ := ∑ m ∈ range N, ∑ j : Fin k, (w j) ^ (m + 1)
    have hsplit_FN : F_N = (#S_eq : ℂ) * (N : ℂ) +
        ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1) := by
      dsimp only [F_N]
      rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun j : Fin k => w j = 1)]
      congr 1
      have heq_part : ∀ j ∈ S_eq, (∑ m ∈ range N, (w j) ^ (m + 1)) = (N : ℂ) := by
        intro j hj
        rw [(mem_filter.mp hj).2]
        simp
      rw [sum_congr rfl heq_part, sum_const, nsmul_eq_mul]
    have hSeq_norm : (#S_eq : ℝ) * (N : ℝ) ≤ ‖F_N‖ + ∑ j ∈ S_ne, 2 / ‖1 - w j‖ := by
      have hsub_eq : ((#S_eq : ℂ) * (N : ℂ)) =
          F_N - ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1) := eq_sub_of_add_eq hsplit_FN.symm
      have hn1 : ‖(#S_eq : ℂ) * (N : ℂ)‖ = (#S_eq : ℝ) * (N : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      rw [← hn1, hsub_eq]
      calc ‖F_N - ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1)‖
          ≤ ‖F_N‖ + ‖∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1)‖ := norm_sub_le _ _
        _ ≤ ‖F_N‖ + ∑ j ∈ S_ne, ‖∑ m ∈ range N, (w j) ^ (m + 1)‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ ‖F_N‖ + ∑ j ∈ S_ne, 2 / ‖1 - w j‖ :=
            add_le_add le_rfl
              (sum_le_sum fun j hj => hgeom_ne (w j) N (hw_norm_le j) (mem_filter.mp hj).2)
    have hFN_upper : ‖F_N‖ ≤ (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) := by
      calc ‖F_N‖
          ≤ ∑ m ∈ range N, ‖∑ j : Fin k, (w j) ^ (m + 1)‖ := norm_sum_le _ _
        _ = (∑ m ∈ (range N).filter (fun m => m + 1 < m₀),
              ‖∑ j : Fin k, (w j) ^ (m + 1)‖) +
            ∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
              ‖∑ j : Fin k, (w j) ^ (m + 1)‖ :=
            (sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) := by
            refine add_le_add ?_ ?_
            · have hsmall : ∀ m ∈ (range N).filter (fun m => m + 1 < m₀),
                  ‖∑ j : Fin k, (w j) ^ (m + 1)‖ ≤ (k : ℝ) := by
                intro m _
                calc ‖∑ j : Fin k, (w j) ^ (m + 1)‖
                    ≤ ∑ j : Fin k, ‖(w j) ^ (m + 1)‖ := norm_sum_le _ _
                  _ ≤ ∑ _j : Fin k, (1 : ℝ) := sum_le_sum fun j _ => by
                      rw [norm_pow]
                      exact pow_le_one₀ (norm_nonneg _) (hw_norm_le j)
                  _ = (k : ℝ) := by simp
              have hcard_le : #((range N).filter fun m => m + 1 < m₀) ≤ m₀ := by
                have hsub : ((range N).filter fun m => m + 1 < m₀) ⊆ range m₀ := by
                  intro m hm
                  rw [mem_range]
                  have := (mem_filter.mp hm).2
                  omega
                exact (card_le_card hsub).trans_eq (card_range m₀)
              calc (∑ m ∈ (range N).filter (fun m => m + 1 < m₀),
                      ‖∑ j : Fin k, (w j) ^ (m + 1)‖)
                  ≤ ∑ _m ∈ (range N).filter (fun m => m + 1 < m₀), (k : ℝ) :=
                    sum_le_sum hsmall
                _ = (#((range N).filter fun m => m + 1 < m₀) : ℝ) * (k : ℝ) := by
                    rw [sum_const, nsmul_eq_mul]
                _ ≤ (m₀ : ℝ) * (k : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg k)
            · have hlarge : ∀ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                  ‖∑ j : Fin k, (w j) ^ (m + 1)‖ ≤ C * q_rat ^ (m + 1) := by
                intro m hm
                have hm_ge : m₀ ≤ m + 1 := Nat.not_lt.mp (mem_filter.mp hm).2
                have hfac : (∑ j : Fin k, (w j) ^ (m + 1)) =
                    (∑ j : Fin k, α j ^ (m + 1)) * (β⁻¹) ^ (m + 1) := by
                  rw [sum_mul]
                  exact sum_congr rfl fun j _ => mul_pow (α j) β⁻¹ (m + 1)
                rw [hfac, norm_mul, norm_pow, norm_inv, hβ_norm]
                calc ‖∑ j : Fin k, α j ^ (m + 1)‖ * ρ⁻¹ ^ (m + 1)
                    ≤ (C * R ^ (m + 1)) * ρ⁻¹ ^ (m + 1) :=
                      mul_le_mul_of_nonneg_right (hpow (m + 1) hm_ge) (by positivity)
                  _ = C * q_rat ^ (m + 1) := by
                      dsimp only [q_rat]
                      rw [div_eq_mul_inv, mul_pow, mul_assoc]
              calc (∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                      ‖∑ j : Fin k, (w j) ^ (m + 1)‖)
                  ≤ ∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                      C * q_rat ^ (m + 1) := sum_le_sum hlarge
                _ ≤ ∑ m ∈ range N, C * q_rat ^ (m + 1) :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                      (fun _ _ _ => mul_nonneg hC (pow_nonneg hq_nn _))
                _ = C * ∑ m ∈ range N, q_rat ^ (m + 1) := (mul_sum _ _ C).symm
                _ ≤ C * (1 / (1 - q_rat)) := mul_le_mul_of_nonneg_left (hgeom_real N) hC
    have h1_le_Seq : (1 : ℝ) ≤ (#S_eq : ℝ) := by exact_mod_cast hS_eq_pos
    have hN_le_Seq : (N : ℝ) ≤ (#S_eq : ℝ) * (N : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_Seq (Nat.cast_nonneg N)
    dsimp only [B_const]
    linarith only [hN_le_Seq, hSeq_norm, hFN_upper]
  let N_bad : ℕ := Nat.floor (max 0 B_const) + 1
  have hlt : B_const < (N_bad : ℝ) := by
    dsimp only [N_bad]
    push_cast
    exact (le_max_right 0 B_const).trans_lt (Nat.lt_floor_add_one (max 0 B_const))
  exact not_lt_of_ge (hN_le_B N_bad) hlt

/-! ### Linear factorization, Newton–Girard identities, and Vieta formulas -/

private noncomputable def rootProdRevCoeff {R : Type*} [CommRing R] {D : ℕ}
    (α : Fin D → R) (k : ℕ) : R :=
  if k ≤ D then (∏ i : Fin D, (X - C (α i))).coeff (D - k) else 0

private theorem exists_algClosed_linear_factors {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (D : ℕ) (P : K[X]), P.Monic → P.natDegree = D →
      ∃ α : Fin D → K, P = ∏ i : Fin D, (X - C (α i)) ∧
        ∀ m : ℕ, (P.roots.map (· ^ m)).sum = ∑ i : Fin D, (α i) ^ m
  | 0, P, hmon, hdeg => by
    have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hmon hdeg
    refine ⟨Fin.elim0, by rw [hP1, Fin.prod_univ_zero], fun m => ?_⟩
    simp [hP1]
  | D + 1, P, hmon, hdeg => by
    have hdeg_ne : P.degree ≠ 0 := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr
    have hX_mon : (X - C r : K[X]).Monic := monic_X_sub_C r
    have hQ_ne : Q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hPQ
      exact hmon.ne_zero hPQ
    have hQ_mon : Q.Monic := by
      rw [Monic]
      have hlc : (X - C r).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hPQ]
      simpa only [hX_mon.leadingCoeff, one_mul, hmon.leadingCoeff] using hlc
    have hQ_deg : Q.natDegree = D := by
      have hd := congrArg natDegree hPQ
      rw [natDegree_mul hX_mon.ne_zero hQ_ne, natDegree_X_sub_C, hdeg] at hd
      omega
    obtain ⟨α', hQ_eq, hQ_sum⟩ := exists_algClosed_linear_factors D Q hQ_mon hQ_deg
    refine ⟨@Fin.cons D (fun _ => K) r α', ?_, fun m => ?_⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      have htail :
          (∏ i : Fin D, (X - C ((@Fin.cons D (fun _ => K) r α') i.succ))) =
            ∏ i : Fin D, (X - C (α' i)) :=
        prod_congr rfl fun i _ => by rw [Fin.cons_succ]
      rw [htail, ← hQ_eq]
      exact hPQ
    · rw [hPQ, roots_mul (mul_ne_zero hX_mon.ne_zero hQ_ne), roots_X_sub_C,
        Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        hQ_sum m, Fin.sum_univ_succ, Fin.cons_zero]
      congr 1

private theorem newton_vieta_identity {R : Type*} [CommRing R] :
    ∀ (D : ℕ) (α : Fin D → R) (n : ℕ), 1 ≤ n →
      (n : R) * rootProdRevCoeff α n +
        ∑ m ∈ Ico 1 (n + 1), (∑ i : Fin D, (α i) ^ m) * rootProdRevCoeff α (n - m) = 0
  | 0, α, n, hn1 => by
    have hn_not : ¬ (n ≤ 0) := by omega
    simp only [rootProdRevCoeff, hn_not, ↓reduceIte, mul_zero, zero_add]
    refine sum_eq_zero fun m _ => ?_
    simp
  | D + 1, α, n, hn1 => by
    by_cases hnt : Nontrivial R
    swap
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim _ _
    have : Nontrivial R := hnt
    -- Phase 1: peel off the first root `β = α 0` and relate `c k` to `c' k`.
    let β : R := α 0
    let α' : Fin D → R := fun i => α i.succ
    let P : R[X] := ∏ i : Fin (D + 1), (X - C (α i))
    let P' : R[X] := ∏ i : Fin D, (X - C (α' i))
    let c := rootProdRevCoeff α
    let c' := rootProdRevCoeff α'
    have hP_eq : P = (X - C β) * P' := Fin.prod_univ_succ _
    have hP'_mon : P'.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α' i)
    have hP'_deg : P'.natDegree = D := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α' i)]
      simp_rw [natDegree_X_sub_C]
      simp
    have hc'_0 : c' 0 = 1 := by
      dsimp only [c', rootProdRevCoeff]
      rw [ite_eq_left (Nat.zero_le D), Nat.sub_zero]
      change P'.coeff D = 1
      exact hP'_deg ▸ hP'_mon.coeff_natDegree
    have hc_rec : ∀ k : ℕ, c k = c' k - if 1 ≤ k then β * c' (k - 1) else 0 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        dsimp only [c, rootProdRevCoeff]
        have hP_mon : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
        have hP_deg : P.natDegree = D + 1 := by
          rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
          simp_rw [natDegree_X_sub_C]
          simp
        have hP_top : P.coeff (D + 1) = 1 := hP_deg ▸ hP_mon.coeff_natDegree
        rw [ite_eq_left (Nat.zero_le (D + 1)), Nat.sub_zero]
        change P.coeff (D + 1) = c' 0 - _
        rw [hP_top, hc'_0]
        norm_num
      · have hk1 : 1 ≤ k := by omega
        rw [ite_eq_left hk1]
        by_cases hk_le : k ≤ D + 1
        · dsimp only [c, c', rootProdRevCoeff]
          rw [ite_eq_left hk_le]
          by_cases hk_top : k = D + 1
          · subst hk_top
            have hnotD : ¬ (D + 1 ≤ D) := by omega
            have hleD : D + 1 - 1 ≤ D := by omega
            rw [ite_eq_right hnotD, ite_eq_left hleD, Nat.sub_self, Nat.add_sub_cancel,
              Nat.sub_self]
            change P.coeff 0 = 0 - β * P'.coeff 0
            rw [hP_eq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
          · have hkD : k ≤ D := by omega
            have hk1D : k - 1 ≤ D := by omega
            rw [ite_eq_left hkD, ite_eq_left hk1D]
            change P.coeff (D + 1 - k) = P'.coeff (D - k) - β * P'.coeff (D - (k - 1))
            rw [hP_eq, sub_mul, coeff_sub, coeff_C_mul]
            have hsub1 : D + 1 - k = (D - k) + 1 := by omega
            have hsub2 : D + 1 - k = D - (k - 1) := by omega
            rw [hsub1, coeff_X_mul, ← hsub1, hsub2]
        · have hnot1 : ¬ (k ≤ D) := by omega
          have hnot2 : ¬ (k - 1 ≤ D) := by omega
          dsimp only [c, c', rootProdRevCoeff]
          simp only [hk_le, hnot1, hnot2, ↓reduceIte, mul_zero, sub_self]
    -- Phase 2: expand the sum using the induction hypothesis on `α'` and telescope in `β`.
    have ih : ∀ r : ℕ, 1 ≤ r →
        (r : R) * c' r + ∑ m ∈ Ico 1 (r + 1), (∑ i : Fin D, (α' i) ^ m) * c' (r - m) = 0 :=
      fun r hr => newton_vieta_identity D α' r hr
    have hpow_split : ∀ m : ℕ, (∑ i : Fin (D + 1), (α i) ^ m) = β ^ m + ∑ i : Fin D, (α' i) ^ m :=
      fun m => Fin.sum_univ_succ _
    change (n : R) * c n + ∑ m ∈ Ico 1 (n + 1), (∑ i : Fin (D + 1), (α i) ^ m) * c (n - m) = 0
    simp_rw [hpow_split]
    have hIco_split : Ico 1 (n + 1) = insert n (Ico 1 n) := by
      ext m
      simp only [mem_Ico, mem_insert]
      omega
    have hn_not_mem : n ∉ Ico 1 n := by simp
    rw [hIco_split, sum_insert hn_not_mem, Nat.sub_self]
    have hc_0 : c 0 = 1 := by
      rw [hc_rec 0, hc'_0]
      norm_num
    rw [hc_0, mul_one, hc_rec n, ite_eq_left hn1]
    have hrest :
        (∑ x ∈ Ico 1 n, (β ^ x + ∑ i : Fin D, (α' i) ^ x) * c (n - x)) =
          (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - x)) -
            β * (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) +
            (∑ x ∈ Ico 1 n, β ^ x * c' (n - x)) -
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) := by
      have hcongr : ∀ x ∈ Ico 1 n,
          (β ^ x + ∑ i : Fin D, (α' i) ^ x) * c (n - x) =
            (∑ i : Fin D, (α' i) ^ x) * c' (n - x) -
              β * ((∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) +
              β ^ x * c' (n - x) -
              β ^ (x + 1) * c' (n - 1 - x) := by
        intro x hx
        have hx_lt : x < n := (mem_Ico.mp hx).2
        have hnx1 : 1 ≤ n - x := by omega
        have hsub_eq : n - x - 1 = n - 1 - x := by omega
        rw [hc_rec (n - x), ite_eq_left hnx1, hsub_eq, pow_succ]
        ring
      rw [sum_congr rfl hcongr, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [hrest]
    have hsum1 :
        (∑ i : Fin D, (α' i) ^ n) + (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - x)) =
          -(n : R) * c' n := by
      have h := ih n hn1
      rw [hIco_split, sum_insert hn_not_mem, Nat.sub_self, hc'_0, mul_one] at h
      linear_combination h
    have hsum2 :
        (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) =
          -(((n - 1 : ℕ) : R) * c' (n - 1)) := by
      by_cases hn2 : 2 ≤ n
      · have h := ih (n - 1) (by omega)
        have htop : n - 1 + 1 = n := by omega
        rw [htop] at h
        linear_combination h
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp
    have htele :
        β ^ n + (∑ x ∈ Ico 1 n, β ^ x * c' (n - x)) -
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) =
          β * c' (n - 1) := by
      by_cases hn2 : 2 ≤ n
      · have hshift :
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) =
              ∑ y ∈ Ico 2 (n + 1), β ^ y * c' (n - y) := by
          refine sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx
            rw [mem_Ico] at hx ⊢
            omega
          · intro x₁ _ x₂ _ h
            omega
          · intro y hy
            rw [mem_Ico] at hy
            exact ⟨y - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro x _
            have hsub : n - 1 - x = n - (x + 1) := by omega
            rw [hsub]
        have h1_split : Ico 1 n = insert 1 (Ico 2 n) := by
          ext x
          simp only [mem_Ico, mem_insert]
          omega
        have h2_split : Ico 2 (n + 1) = insert n (Ico 2 n) := by
          ext y
          simp only [mem_Ico, mem_insert]
          omega
        have h1_not : (1 : ℕ) ∉ Ico 2 n := by simp
        have hn_not2 : n ∉ Ico 2 n := by simp
        rw [hshift, h1_split, sum_insert h1_not, h2_split, sum_insert hn_not2,
          pow_one, Nat.sub_self, hc'_0, mul_one]
        ring
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp [hc'_0]
    have hcast_n1 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast_n1] at hsum2
    linear_combination hsum1 - β * hsum2 + htele

private theorem power_sums_eq_of_recurrence {R : Type*} [CommRing R] {D : ℕ}
    (M_seq S_seq : ℕ → R) (α : Fin D → R) (hM0 : M_seq 0 = 1)
    (hc_match : ∀ k : ℕ, M_seq k = rootProdRevCoeff α k)
    (hrec : ∀ n : ℕ, 1 ≤ n → (n : R) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)) :
    ∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin D, (α i) ^ m := by
  intro m₀ hm₀
  induction m₀ using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := hrec n hm₀
    have h2 := newton_vieta_identity D α n hm₀
    simp_rw [← hc_match] at h2
    have hsplit : Ico 1 (n + 1) = insert n (Ico 1 n) := by
      ext m
      simp only [mem_Ico, mem_insert]
      omega
    have hnot : n ∉ Ico 1 n := by simp
    rw [hsplit, sum_insert hnot, Nat.sub_self, hM0, mul_one] at h1 h2
    have htail_eq :
        (∑ m ∈ Ico 1 n, S_seq m * M_seq (n - m)) =
          -(∑ m ∈ Ico 1 n, (∑ i : Fin D, (α i) ^ m) * M_seq (n - m)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
      have hmlt : m < n := (mem_Ico.mp hm).2
      rw [ih m hmlt hm1, neg_mul]
    rw [htail_eq] at h1
    linear_combination -h1 + h2

/-- Given `(M_seq, S_seq)` over an algebraically closed field `K` satisfying the Carlitz–Newton
recurrence with `M_seq 0 = 1` and `M_seq n = 0` for all `n > D`, factors the degree-`D`
`L`-polynomial `X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)` into linear factors
`∏ i : Fin D, (X - C (α i))` and recovers `S_seq m = -∑ i : Fin D, (α i) ^ m` for every
`m ≥ 1`. -/
theorem exists_frobenius_roots_of_finite_L_poly {K : Type*} [Field K] [IsAlgClosed K]
    {D : ℕ} (M_seq S_seq : ℕ → K)
    (hM0 : M_seq 0 = 1) (hM_vanish : ∀ n : ℕ, D < n → M_seq n = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : K) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)) :
    ∃ α : Fin D → K,
      X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k) = ∏ i : Fin D, (X - C (α i)) ∧
      (∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin D, (α i) ^ m) := by
  let P_L : K[X] := X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)
  have hPL_mon_deg : P_L.Monic ∧ P_L.natDegree = D := by
    by_cases hD0 : D = 0
    · subst hD0
      simp [P_L]
    · have hrest_lt : (∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)).natDegree < D :=
        natDegree_sum_lt (Ico 1 (D + 1)) _ (by omega) fun k hk =>
          (natDegree_C_mul_X_pow_le _ _).trans_lt (by
            have := (mem_Ico.mp hk).1
            omega)
      refine ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hrest_lt)), ?_⟩
      have hlt : (∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)).natDegree <
          ((X : K[X]) ^ D).natDegree := by
        rwa [natDegree_X_pow]
      exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow D)
  obtain ⟨hPL_mon, hPL_deg⟩ := hPL_mon_deg
  obtain ⟨α, hPL_fac, _⟩ := exists_algClosed_linear_factors D P_L hPL_mon hPL_deg
  have hc_match : ∀ k : ℕ, M_seq k = rootProdRevCoeff α k := by
    intro k
    dsimp only [rootProdRevCoeff]
    rw [← hPL_fac]
    by_cases hkD : k ≤ D
    · rw [ite_eq_left hkD]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.sub_zero, hM0, ← hPL_deg, hPL_mon.coeff_natDegree]
      · dsimp only [P_L]
        rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
          sum_eq_single k]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j hj hjk
          have hne_sub : D - k ≠ D - j := by
            have := (mem_Ico.mp hj).2
            omega
          simp [coeff_C_mul, coeff_X_pow, hne_sub]
        · intro hnot
          exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    · rw [ite_eq_right hkD]
      exact hM_vanish k (by omega)
  exact ⟨α, hPL_fac, power_sums_eq_of_recurrence M_seq S_seq α hM0 hc_match hrec⟩

/-- For a monic polynomial `P : K[X]` of degree `n` (`d ≤ n`) over `[IsAlgClosed K]`, the `d`-th
root power sum minus `-(d : K) * P.coeff (n - d)` depends only on the top `d - 1` coefficients
`P.coeff (n - 1), …, P.coeff (n - (d - 1))`. -/
theorem power_sum_top_isolation {K : Type*} [Field K] [IsAlgClosed K]
    {n d : ℕ} (hdn : d ≤ n) {P₁ P₂ : K[X]}
    (hm₁ : P₁.Monic) (hdeg₁ : P₁.natDegree = n)
    (hm₂ : P₂.Monic) (hdeg₂ : P₂.natDegree = n)
    (htop : ∀ j : ℕ, 1 ≤ j → j < d → P₁.coeff (n - j) = P₂.coeff (n - j)) :
    (∀ m : ℕ, 1 ≤ m → m < d →
      (P₁.roots.map (· ^ m)).sum = (P₂.roots.map (· ^ m)).sum) ∧
    ((P₁.roots.map (· ^ d)).sum + (d : K) * P₁.coeff (n - d) =
      (P₂.roots.map (· ^ d)).sum + (d : K) * P₂.coeff (n - d)) := by
  obtain ⟨α₁, hfac₁, hsum₁⟩ := exists_algClosed_linear_factors n P₁ hm₁ hdeg₁
  obtain ⟨α₂, hfac₂, hsum₂⟩ := exists_algClosed_linear_factors n P₂ hm₂ hdeg₂
  have htop₁ : P₁.coeff n = 1 := hdeg₁ ▸ hm₁.coeff_natDegree
  have htop₂ : P₂.coeff n = 1 := hdeg₂ ▸ hm₂.coeff_natDegree
  have hiso : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      (∀ x : ℕ, 1 ≤ x → x < m → (∑ i : Fin n, (α₁ i) ^ x) = ∑ i : Fin n, (α₂ i) ^ x) →
      (∑ i : Fin n, (α₁ i) ^ m) + (m : K) * P₁.coeff (n - m) =
        (∑ i : Fin n, (α₂ i) ^ m) + (m : K) * P₂.coeff (n - m) := by
    intro m hm1 hmd hprev
    have hn1 := newton_vieta_identity n α₁ m hm1
    have hn2 := newton_vieta_identity n α₂ m hm1
    dsimp only [rootProdRevCoeff] at hn1 hn2
    rw [← hfac₁] at hn1
    rw [← hfac₂] at hn2
    have hsplit : Ico 1 (m + 1) = insert m (Ico 1 m) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    have hnot : m ∉ Ico 1 m := by simp
    have hmn : m ≤ n := hmd.trans hdn
    rw [hsplit, sum_insert hnot, Nat.sub_self, ite_eq_left (Nat.zero_le n), ite_eq_left hmn,
      Nat.sub_zero, htop₁, mul_one] at hn1
    rw [hsplit, sum_insert hnot, Nat.sub_self, ite_eq_left (Nat.zero_le n), ite_eq_left hmn,
      Nat.sub_zero, htop₂, mul_one] at hn2
    have htail_eq :
        (∑ x ∈ Ico 1 m, (∑ i : Fin n, (α₁ i) ^ x) *
            (if m - x ≤ n then P₁.coeff (n - (m - x)) else 0)) =
          ∑ x ∈ Ico 1 m, (∑ i : Fin n, (α₂ i) ^ x) *
            (if m - x ≤ n then P₂.coeff (n - (m - x)) else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hx1 : 1 ≤ x := (mem_Ico.mp hx).1
      have hxm : x < m := (mem_Ico.mp hx).2
      have hmx_le : m - x ≤ n := by omega
      rw [hprev x hx1 hxm, ite_eq_left hmx_le, ite_eq_left hmx_le,
        htop (m - x) (by omega) (by omega)]
    rw [htail_eq] at hn1
    linear_combination hn1 - hn2
  have hlow : ∀ m : ℕ, 1 ≤ m → m < d →
      (∑ i : Fin n, (α₁ i) ^ m) = ∑ i : Fin n, (α₂ i) ^ m := by
    intro m₀ hm₀1 hm₀d
    induction m₀ using Nat.strong_induction_on with
    | ind m ih =>
      have h1 := hiso m hm₀1 hm₀d.le fun x hx1 hxm => ih x hxm hx1 (hxm.trans hm₀d)
      rw [htop m hm₀1 hm₀d] at h1
      exact add_right_cancel h1
  refine ⟨fun m hm1 hmd => by rw [hsum₁ m, hsum₂ m, hlow m hm1 hmd], ?_⟩
  rw [hsum₁ d, hsum₂ d]
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · simp
  · exact hiso d hd1 le_rfl hlow

/-- Vieta formulas for the sum and reciprocal sum of a multiset of roots of a monic polynomial. -/
theorem multiset_prod_roots_sum_and_inv_sum {K : Type*} [Field K] :
    ∀ (m : Multiset K), 1 ≤ m.card →
      ((m.map fun z => X - C z).prod).coeff (m.card - 1) = -m.sum ∧
        ((∀ z ∈ m, z ≠ 0) →
          -((m.map fun z => X - C z).prod).coeff 1 *
            (((m.map fun z => X - C z).prod).coeff 0)⁻¹ =
            (m.map Inv.inv).sum) := by
  intro m hm_pos
  induction m using Multiset.induction_on with
  | empty => simp at hm_pos
  | cons a s ih =>
    let P : K[X] := ((a ::ₘ s).map fun z => X - C z).prod
    let Ps : K[X] := (s.map fun z => X - C z).prod
    have hP_def : P = (X - C a) * Ps := by
      dsimp only [P, Ps]
      rw [Multiset.map_cons, Multiset.prod_cons]
    have hPs_mon : Ps.Monic := monic_multisetProd_X_sub_C s
    have hPs_deg : Ps.natDegree = s.card := by
      have hgen : ∀ t : Multiset K,
          ((t.map fun z => X - C z : Multiset K[X]).prod).natDegree = t.card := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          rw [Multiset.map_cons, Multiset.prod_cons,
            natDegree_mul (X_sub_C_ne_zero b) (monic_multisetProd_X_sub_C t).ne_zero,
            natDegree_X_sub_C, iht, Multiset.card_cons, add_comm]
      exact hgen s
    change P.coeff ((a ::ₘ s).card - 1) = -(a ::ₘ s).sum ∧
      ((∀ z ∈ a ::ₘ s, z ≠ 0) → -P.coeff 1 * (P.coeff 0)⁻¹ = ((a ::ₘ s).map Inv.inv).sum)
    by_cases hs0 : s.card = 0
    · have hs_emp : s = 0 := Multiset.card_eq_zero.mp hs0
      subst hs_emp
      have hP_lin : P = X - C a := by simp [hP_def, Ps]
      constructor
      · simp [hP_lin]
      · intro hnz
        have ha_ne : a ≠ 0 := hnz a (Multiset.mem_cons_self a 0)
        rw [hP_lin, sub_eq_add_neg, coeff_add, coeff_X_one, coeff_neg,
          coeff_C_of_ne_zero one_ne_zero,
          neg_zero, add_zero, coeff_add, coeff_X_zero, zero_add, coeff_neg, coeff_C_zero,
          Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
        field_simp [ha_ne]
    · have hs1 : 1 ≤ s.card := by omega
      obtain ⟨ih_sum, ih_inv⟩ := ih hs1
      change Ps.coeff (s.card - 1) = -s.sum at ih_sum
      constructor
      · rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons, hP_def]
        have hsub : s.card = (s.card - 1) + 1 := by omega
        rw [sub_mul, coeff_sub, coeff_C_mul, ← hPs_deg, hPs_mon.coeff_natDegree, mul_one]
        conv_lhs =>
          arg 1
          rw [hPs_deg, hsub, coeff_X_mul]
        rw [ih_sum]
        ring
      · intro hnz
        have ha_ne : a ≠ 0 := hnz a (Multiset.mem_cons_self a s)
        have hs_nz : ∀ z ∈ s, z ≠ 0 := fun z hz => hnz z (Multiset.mem_cons_of_mem hz)
        have hPs_c0_ne : Ps.coeff 0 ≠ 0 := by
          rw [coeff_zero_eq_eval_zero]
          dsimp only [Ps]
          have hev : ∀ t : Multiset K, (∀ z ∈ t, z ≠ 0) →
              (t.map fun z => X - C z : Multiset K[X]).prod.eval 0 ≠ 0 := by
            intro t
            induction t using Multiset.induction_on with
            | empty =>
              intro _
              simp
            | cons b t iht =>
              intro hbt
              rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
                zero_sub]
              exact mul_ne_zero (neg_ne_zero.mpr (hbt b (Multiset.mem_cons_self b t)))
                (iht fun z hz => hbt z (Multiset.mem_cons_of_mem hz))
          exact hev s hs_nz
        have hinv_s : -Ps.coeff 1 * (Ps.coeff 0)⁻¹ = (s.map Inv.inv).sum := ih_inv hs_nz
        rw [Multiset.map_cons, Multiset.sum_cons, ← hinv_s, hP_def]
        have hc0 : ((X - C a) * Ps).coeff 0 = -a * Ps.coeff 0 := by
          rw [sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, coeff_C_mul, neg_mul]
        have hc1 : ((X - C a) * Ps).coeff 1 = Ps.coeff 0 - a * Ps.coeff 1 := by
          rw [sub_mul, coeff_sub, coeff_X_mul (n := 0), coeff_C_mul]
        rw [hc0, hc1]
        field_simp [ha_ne, hPs_c0_ne]
        ring

end Cslib.NumberTheory
