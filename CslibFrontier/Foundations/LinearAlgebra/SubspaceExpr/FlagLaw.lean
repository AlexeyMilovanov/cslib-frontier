/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagMetric
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Insertion

/-!
# Flag expectations and insertion of a single event

The mass of a level is the drop in dimension across that threshold.
The first marginal of the pair weights therefore computes expectations on a single flag.
For integer levels, insertion of an indicator adds one to the corresponding grid cells.
When the last threshold is zero, truncating at the old length affects only cells of mass zero.

## Main definitions

* `Flag.expect` weights a function of the levels by their masses.
* `Flag.intFlag` and `Flag.indFlag` encode a shifted integer count and a shifted indicator.

## Main results

* `Flag.expect_sq` identifies the second moment with the self-pairing.
* `Flag.sqDist_ins_intFlag` identifies insertion with the threshold update up to distance zero.

## References

* [OpenAI2026HamiltonianPermanent], Sections 9.3, 9.4 and 10.3.
-/

public section

open Finset Cslib.Order

namespace Cslib.SubspaceExpr

universe u
variable {K : Type u} {J : Type*} [Field K]

namespace Flag

/-- **The expectation** `𝔼 φ(F) = Σ_k mass_k φ(a_k)` under the law of a flag. -/
@[expose] noncomputable def expect (F : Flag K J) (D : DimCalculus K J) (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ range F.n, F.mass D k * φ (F.lev k)

variable {D : DimCalculus K J}

/-- **The law of `F` is the marginal of the grid weights.** -/
private theorem expect_eq_sum_grid (F G : Flag K J) (φ : ℝ → ℝ) :
    F.expect D φ = ∑ p : Fin F.n × Fin G.n, F.pairMass G D p.1 p.2 * φ (F.a p.1) := by
  rw [Fintype.sum_prod_type, expect, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp only
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun l => F.pairMass G D k l),
    sum_pairMass_right, F.lev_of_lt k.isLt]

theorem expect_sq (F : Flag K J) : F.expect D (fun x => x ^ 2) = F.pairing F D := by
  rw [expect_eq_sum_grid F F, (pairing_eq_sum_rows_cols (D := D) F F).1]
  exact sum_congr rfl fun p _ => by ring

theorem expect_mono (F : Flag K J) {φ ψ : ℝ → ℝ} (h : ∀ x, φ x ≤ ψ x) :
    F.expect D φ ≤ F.expect D ψ :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _) (F.mass_nonneg D k)

/-! ### Integer flags -/

/-- The threshold at level `k` of the integer flag: `X` at `k = 0`, otherwise `L (k - 1)`. -/
@[expose] def intThr {m : ℕ} (L : Fin m → PPExpr K J Unit) (k : ℕ) (hk : k < m + 1) :
    PPExpr K J Unit :=
  if h : k = 0 then PPExpr.top else L ⟨k - 1, by omega⟩

private theorem intThr_eq_prevThr {m : ℕ} (L : Fin m → PPExpr K J Unit) (k : Fin m) :
    intThr L k (by omega) = prevThr L k := by
  simp only [intThr, prevThr]

/-- **The integer flag** of nested thresholds `L 0 ⊇ L 1 ⊇ ⋯ ⊇ L (m-1)`: levels `k - c` for
`k = 0, …, m`, with thresholds `X, L 0, …, L (m-1)`. -/
@[expose] def intFlag {m : ℕ} (L : Fin m → PPExpr K J Unit) (hL : Nested L) (c : ℝ) :
    Flag K J where
  n := m + 1
  a k := (k : ℝ) - c
  T k := intThr L k k.isLt
  a_mono i j h := by
    simp only [sub_le_sub_iff_right, Nat.cast_le]
    exact h
  T_anti k l hkl := by
    unfold intThr
    by_cases hl : (l : ℕ) = 0
    · have hk : (k : ℕ) = 0 := by have := Fin.le_def.mp hkl; omega
      simp only [hl, hk, ↓reduceDIte]
      exact PPExpr.Le.refl _
    · by_cases hk : (k : ℕ) = 0
      · simp only [hl, hk, ↓reduceDIte]
        intro N _ _ S
        rw [PPExpr.eval_top]
        exact le_top
      · simp only [hl, hk, ↓reduceDIte]
        exact hL.le (Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hkl; omega))
  pos := Nat.succ_pos m
  T_zero := by
    simp only [intThr, ↓reduceDIte]
    exact PPExpr.Le.refl _

/-- The indicator flag of an event `H`, shifted by `-c`: levels `-c` and `1 - c`. -/
@[expose] def indFlag (H : PPExpr K J Unit) (c : ℝ) : Flag K J :=
  intFlag (fun _ : Fin 1 => H) (fun j => by
    intro N _ _ S
    rw [eval_prevThr_zero _ j (by omega)]
    exact le_top) c

theorem intFlag_thr {m : ℕ} (L : Fin m → PPExpr K J Unit) (hL : Nested L) (c : ℝ) {k : ℕ}
    (hk : k < m + 1) : (intFlag L hL c).thr k = intThr L k hk :=
  thr_of_lt _ hk

variable {m : ℕ} (L : Fin m → PPExpr K J Unit) (hL : Nested L) (H : PPExpr K J Unit)

/-- The upper sets `{p | j ≤ p₁ + p₂}` of a grid. -/
private def sumSet {a b : ℕ} (j : ℕ) : Finset (Fin a × Fin b) :=
  univ.filter fun p => j ≤ (p.1 : ℕ) + (p.2 : ℕ)

private theorem isUpperSet_sumSet {a b : ℕ} (j : ℕ) :
    IsUpperSet ((sumSet j : Finset (Fin a × Fin b)) : Set (Fin a × Fin b)) := by
  intro p q hpq hp
  rw [mem_coe, sumSet, mem_filter] at hp ⊢
  exact ⟨mem_univ _, le_trans hp.2 (add_le_add (Fin.le_def.mp hpq.1) (Fin.le_def.mp hpq.2))⟩

private theorem eval_intThr_anti (hL : Nested L) {M : Type u} [AddCommGroup M] [Module K M]
    (S : J → Submodule K M) {k l : ℕ} (hk : k < m + 1) (hl : l < m + 1) (hkl : k ≤ l) :
    (intThr L l hl).eval S ≤ (intThr L k hk).eval S :=
  (intFlag L hL 0).T_anti ⟨k, hk⟩ ⟨l, hl⟩ (Fin.mk_le_mk.mpr hkl) M S

/-- **Inserting an indicator is the threshold update** [OpenAI2026HamiltonianPermanent,
Equation (9.6)]: the updated integer flag is represented on the grid of the integer flag and the
indicator by the upper sets `{p₁ + p₂ ≥ j}`. -/
private theorem represents_insertStep (c c' : ℝ) :
    Represents (intFlag L hL c) (indFlag H c') (intFlag (insertStep L H) (nested_insertStep hL H)
      (c + c')) sumSet where
  upper j _ := isUpperSet_sumSet j
  zero := by ext p; simp [sumSet]
  eval_eq j hj N _ _ S := by
    rw [intFlag_thr _ _ _ hj, eval_gridExpr (isUpperSet_sumSet j)]
    have hX : ∀ k (hk : k < m + 1), ((intFlag L hL c).thr k).eval S = (intThr L k hk).eval S :=
      fun k hk => by rw [intFlag_thr _ _ _ hk]
    have hY0 : ((indFlag H c').thr 0).eval S = ⊤ := (indFlag H c').eval_thr_zero S
    have hY1 : ((indFlag H c').thr 1).eval S = H.eval S := rfl
    by_cases hj0 : j = 0
    · subst hj0
      have : (sumSet 0 : Finset (Fin (intFlag L hL c).n × Fin (indFlag H c').n)) = univ := by
        ext p; simp [sumSet]
      rw [this, ← eval_gridExpr (by rw [coe_univ]; exact isUpperSet_univ), eval_gridExpr_univ]
      simp [intThr, PPExpr.eval_top]
    · have hjm : j - 1 < m := by
        have : j < m + 1 := hj
        omega
      have hthr : (intThr (insertStep L H) j hj).eval S =
          (L ⟨j - 1, hjm⟩).eval S ⊔ (H.eval S ⊓ (prevThr L ⟨j - 1, hjm⟩).eval S) := by
        simp only [intThr, hj0, ↓reduceDIte]
        exact eval_insertStep L H ⟨j - 1, hjm⟩ S
      rw [hthr]
      refine le_antisymm (sup_le ?_ ?_) (Finset.sup_le fun p hp => ?_)
      · refine le_sup_of_le (b := (⟨j, hj⟩, ⟨0, (indFlag H c').pos⟩)) (by simp [sumSet]) ?_
        change _ ≤ ((intFlag L hL c).thr j).eval S ⊓ ((indFlag H c').thr 0).eval S
        rw [hX j hj, hY0, inf_top_eq]
        simp [intThr, hj0]
      · refine le_sup_of_le (b := (⟨j - 1, show j - 1 < m + 1 by omega⟩,
          ⟨1, by simp [indFlag, intFlag]⟩))
          (by simp only [sumSet, mem_filter, mem_univ, true_and]; omega) ?_
        change _ ≤ ((intFlag L hL c).thr (j - 1)).eval S ⊓ ((indFlag H c').thr 1).eval S
        rw [hX (j - 1) (by omega), hY1, intThr_eq_prevThr L ⟨j - 1, hjm⟩, inf_comm]
      · simp only [sumSet, mem_filter, mem_univ, true_and] at hp
        have hp1 : (p.1 : ℕ) < m + 1 := p.1.isLt
        rw [hX p.1 hp1]
        have hp2 : (p.2 : ℕ) < 2 := p.2.isLt
        rcases (show (p.2 : ℕ) = 0 ∨ (p.2 : ℕ) = 1 by omega) with h2 | h2
        · have hY : ((indFlag H c').thr (p.2 : ℕ)).eval S = ⊤ := by rw [h2]; exact hY0
          rw [hY, inf_top_eq]
          refine le_sup_of_le_left ((eval_intThr_anti L hL S hj hp1 (by omega)).trans
            (le_of_eq ?_))
          simp [intThr, hj0]
        · have hY : ((indFlag H c').thr (p.2 : ℕ)).eval S = H.eval S := by rw [h2]; exact hY1
          rw [hY, inf_comm, ← intThr_eq_prevThr L ⟨j - 1, hjm⟩]
          exact le_sup_of_le_right (inf_le_inf_left _
            (eval_intThr_anti L hL S (by dsimp only; omega) hp1
              (by dsimp only; omega)))

private theorem chainFun_sumSet (c c' : ℝ) (p : Fin (intFlag L hL c).n × Fin (indFlag H c').n) :
    chainFun (intFlag (insertStep L H) (nested_insertStep hL H) (c + c')).n
      (intFlag (insertStep L H) (nested_insertStep hL H) (c + c')).lev sumSet p =
        (min ((p.1 : ℕ) + (p.2 : ℕ)) m : ℕ) - (c + c') := by
  have hmin : min ((p.1 : ℕ) + (p.2 : ℕ)) m < (intFlag (insertStep L H)
      (nested_insertStep hL H) (c + c')).n := by
    change _ < m + 1
    omega
  have hlev : (intFlag (insertStep L H) (nested_insertStep hL H) (c + c')).lev
      (min ((p.1 : ℕ) + (p.2 : ℕ)) m) = (min ((p.1 : ℕ) + (p.2 : ℕ)) m : ℕ) - (c + c') := by
    rw [lev_of_lt _ hmin]
    rfl
  rw [chainFun, ← hlev, ← sum_delta_mul_ite_le
    (intFlag (insertStep L H) (nested_insertStep hL H) (c + c')).lev hmin]
  · refine sum_congr rfl fun j hj => ?_
    congr 1
    simp only [sumSet, mem_filter, mem_univ, true_and]
    rw [mem_range] at hj
    have : j < m + 1 := hj
    by_cases h : j ≤ (p.1 : ℕ) + (p.2 : ℕ)
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **The insertion sum is the integer flag of the updated thresholds** (up to distance zero),
when the top threshold is zero. -/
theorem sqDist_ins_intFlag (D : DimCalculus K J) (hm : 0 < m)
    (htop : (L ⟨m - 1, by omega⟩).Le (PPExpr.zero Unit)) (c c' : ℝ) :
    (ins (intFlag L hL c) (indFlag H c')).sqDist
      (intFlag (insertStep L H) (nested_insertStep hL H) (c + c')) D = 0 := by
  rw [ins, sqDist_eq_sum (represents_comb _ _ _ _) (represents_insertStep L hL H c c')]
  refine sum_eq_zero fun p _ => ?_
  rw [chainFun_comb, chainFun_sumSet, combFun]
  have hrow : ∀ l : Fin (indFlag H c').n, (intFlag L hL c).pairMass (indFlag H c') D m l = 0 := by
    intro l
    have hsum := (intFlag L hL c).sum_pairMass_right (indFlag H c') D m
    have hmass : (intFlag L hL c).mass D m = 0 := by
      refine le_antisymm ?_ ((intFlag L hL c).mass_nonneg D m)
      rw [mass, intFlag_thr _ _ _ (by omega), (intFlag L hL c).thr_of_le (by simp [intFlag])]
      have h1 : D.dim (intThr L m (by omega)) ≤ D.dim (PPExpr.zero Unit : PPExpr K J Unit) := by
        refine D.dim_mono ?_
        simpa [intThr, show m ≠ 0 by omega] using htop
      rw [D.dim_zero_expr] at h1 ⊢
      linarith [D.dim_nonneg (intThr L m (by omega))]
    rw [hmass] at hsum
    exact (sum_eq_zero_iff_of_nonneg fun l _ => pairMass_nonneg _ _ _ _ _).mp hsum l
      (mem_range.mpr l.isLt)
  by_cases hp : (p.1 : ℕ) + (p.2 : ℕ) ≤ m
  · rw [min_eq_left hp]
    simp only [intFlag, indFlag, one_mul]
    push_cast
    ring_nf
  · have hp1 : p.1 = ⟨m, by simp [intFlag]⟩ := Fin.ext (by
      have := p.1.isLt
      have := p.2.isLt
      simp only [intFlag, indFlag] at *
      omega)
    rw [show p = (p.1, p.2) from rfl, hp1]
    simp only [hrow, zero_mul]

end Flag

end Cslib.SubspaceExpr
