/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.DigitalImage
public import CslibFrontier.Computability.Automata.Weighted.Hankel
public import CslibFrontier.Computability.Languages.Picture.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial WFAs, minimal Hankel-rank digital images, and picture bridges

This module extends `Cslib.Automata.Weighted.DigitalImage` with three results from the
automata-theoretic treatment of digital images [CulikKari1997] (Handbook of Formal Languages,
Vol. 3, Ch. 10, pp. 599–616) and its bridges to Hankel-rank minimization and Handbook III.4
picture languages [GiammarresiRestivo1997]:

1. **Arbitrary-degree bivariate polynomial WFAs (`polyRep`, `monomialRep`):** for any total degree
   `d : ℕ` over a field `K` of characteristic zero (`[Field K] [CharZero K]`), constructs an
   explicit average-preserving WFA on the `(d + 1) * (d + 2) / 2`-state space `PolyState d`
   (equivalent to `{(i, j) : ℕ × ℕ // i + j ≤ d}`) whose rendering at every resolution `k` and
   pixel `(x, y)` equals the exact dyadic subsquare average integral
   `∑ c (i, j) * ((x+1)^(i+1) - x^(i+1)) / ((i+1) * 2^(k*i))`
   `* ((y+1)^(j+1) - y^(j+1)) / ((j+1) * 2^(k*j))`.
   Specializations recover `rampX` and `rampY` at degree `1`, constants at degree `0`, and explicit
   closed forms for bilinear (`x * y`) and quadratic (`x²`, `y²`) multiresolution images.
2. **Minimal Hankel-rank average-preserving WFA realization:** connects `DigitalImage.gridSeries`
   to `Cslib.Automata.Weighted.Hankel`, showing that the Hankel row space of `gridSeries k P`
   coincides with the span of its quadtree subblock shifts, so every finite `2 ^ k × 2 ^ k` picture
   admits an average-preserving WFA of minimal state count equal to its exact Hankel rank (bounded
   by `Fintype.card (GridState k)` and strictly smaller for constant grids at `k ≥ 1`), and proves
   exact Hankel ranks `1` for nonzero constants and `2` for `rampX` / `rampY`.
3. **Bridge to `Cslib.Picture` (Handbook III.4):** establishes the exact bijection
   `squarePictureEquivGrid` between `2 ^ k × 2 ^ k` downward-row pictures (`Picture Γ`) and
   southwest-indexed digital-image grids (compatible with `WangTile.Rectangle.toPicture`), defines
   weight and symbol-indicator WFAs (`pictureRep`, `pictureIndicatorRep`), and proves exact
   pixel-by-pixel recovery and vertical-flip coordinate alignment (`render_pictureRep_flipV`).

## Main definitions

* `Cslib.Automata.Weighted.DigitalImage.PolyState`, `PolyState.equivSubtype`,
  `PolyState.equivSigma`: total-degree `≤ d` bivariate monomial state space of cardinality
  `(d + 1) * (d + 2) / 2` and its subtype and triangular sigma equivalences.
* `Cslib.Automata.Weighted.DigitalImage.monomialAvg`: exact 1D dyadic monomial average.
* `Cslib.Automata.Weighted.DigitalImage.polyRep`, `monomialRep`: Culik–Kari arbitrary-degree
  bivariate polynomial and monomial WFAs.
* `Cslib.Automata.Weighted.DigitalImage.quadtreeSubblockShift`: left shift of `gridSeries k P` to a
  quadtree node `s : GridState k`.
* `Cslib.Automata.Weighted.DigitalImage.gridOfPicture`, `pictureOfGrid`, `squarePictureEquivGrid`,
  `pictureRep`, `pictureIndicatorRep`: exact bridge from `2 ^ k × 2 ^ k` `Cslib.Picture` arrays to
  digital-image WFAs (average-preserving when `char(K) ≠ 2`).

## Main results

* `card_polyState`: `Fintype.card (PolyState d) = (d + 1) * (d + 2) / 2`.
* `polyRep_isAveragePreserving`, `polyRep_series`, `render_polyRep`: average-preservation and exact
  dyadic average-integral rendering for arbitrary total-degree `d` bivariate polynomials.
* `render_monomialRep`, `render_monomialRep_const`, `render_monomialRep_x_eq_render_rampX`,
  `render_monomialRep_y_eq_render_rampY`, `render_monomialRep_xy`, `render_monomialRep_xSq`,
  `render_monomialRep_ySq`: exact degree-0, linear-ramp, bilinear, and quadratic closed forms.
* `exists_minimal_averagePreserving_rep`: every finite-Hankel-rank average-preserving series admits
  a minimal-state average-preserving WFA achieving its exact Hankel rank.
* `hankelRowSpace_gridSeries`, `hankelRank_gridSeries_eq_finrank_subblocks`,
  `exists_minimal_averagePreserving_rep_grid`: exact Hankel-rank characterization and minimal-state
  average-preserving WFA realization of finite `2 ^ k × 2 ^ k` pictures.
* `hankelRank_polyRep_le`, `hankelRank_gridSeries_const_le`, `hankelRank_gridSeries_const_eq_one`,
  `hankelRank_rampX`, `hankelRank_rampY`, `card_gridState`: sharp Hankel-rank bounds and exact
  computations separating minimal WFAs from the full quadtree automaton `repOfGrid`.
* `gridOfPicture_rectangleToPicture`, `pictureRep_isAveragePreserving`, `render_pictureRep_self`,
  `render_pictureIndicatorRep_self`, `pictureOfGrid_render_pictureRep`, `render_pictureRep_flipV`,
  `pictureRep_series_eq_sum_indicator`: exact recovery and coordinate correspondence with
  `Cslib.Picture` and `Cslib.WangTile.Rectangle`.

## References

* [K. Culik II and J. Kari, *Digital Images and Formal Languages*][CulikKari1997],
  Vol. 3, Ch. 10, pp. 599–616.
* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §2.
* [M. Fliess, *Matrices de Hankel*][Fliess1974], *Journal de Mathématiques Pures et Appliquées*,
  Neuvième Série, 53 (1974), 197–222.
* [N. Fijalkow, G. Lagarde and P. Ohlmann, *Tight bounds using Hankel matrix for arithmetic
  circuits with unique parse trees*][FijalkowLagardeOhlmann2018], §2, Theorem 7.
-/

public section

namespace Cslib.Automata.Weighted.DigitalImage

open Finset Matrix

section PolynomialWFA

/-- Bivariate monomial exponent state `(xDeg, yDeg)` of total degree `xDeg + yDeg ≤ d`. -/
structure PolyState (d : ℕ) where
  /-- Degree in the horizontal variable `x`. -/
  xDeg : ℕ
  /-- Degree in the vertical variable `y`. -/
  yDeg : ℕ
  /-- Total-degree bound `xDeg + yDeg ≤ d`. -/
  total_le : xDeg + yDeg ≤ d
  deriving DecidableEq, Repr

namespace PolyState

/-- Equivalence between `PolyState d` and the subtype `{p : ℕ × ℕ // p.1 + p.2 ≤ d}`. -/
@[expose] def equivSubtype (d : ℕ) : PolyState d ≃ {p : ℕ × ℕ // p.1 + p.2 ≤ d} where
  toFun s := ⟨(s.xDeg, s.yDeg), s.total_le⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Triangular sigma decomposition of `PolyState d` into horizontal degree `i ≤ d` and vertical
degree `j ≤ d - i`. -/
@[expose] def equivSigma (d : ℕ) : PolyState d ≃ Σ i : Fin (d + 1), Fin (d + 1 - i.val) where
  toFun s :=
    ⟨⟨s.xDeg, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) s.total_le)⟩,
     ⟨s.yDeg, Nat.lt_sub_of_add_lt (Nat.lt_succ_of_le (Nat.add_comm s.xDeg s.yDeg ▸ s.total_le))⟩⟩
  invFun p := ⟨p.1.val, p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (d : ℕ) : Fintype (PolyState d) :=
  Fintype.ofEquiv _ (equivSigma d).symm

end PolyState

/-- The total-degree `≤ d` bivariate monomial state space has cardinality
`(d + 1) * (d + 2) / 2`. -/
theorem card_polyState (d : ℕ) : Fintype.card (PolyState d) = (d + 1) * (d + 2) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ range (n + 1), (n + 1 - i) = (n + 1) * (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ]
      linarith
  have hcard : Fintype.card (PolyState d) = ∑ i ∈ range (d + 1), (d + 1 - i) := by
    rw [Fintype.card_congr (PolyState.equivSigma d), Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun i => d + 1 - i) (d + 1)
  have h2 := hsum d
  omega

variable {K : Type*} [Field K]

/-- Exact 1D dyadic monomial average `2 ^ k * ∫_{x/2^k}^{(x+1)/2^k} u ^ i du`. -/
@[expose] def monomialAvg (i k x : ℕ) : K :=
  ((x + 1 : K) ^ (i + 1) - (x : K) ^ (i + 1)) / (((i + 1 : ℕ) : K) * (2 : K) ^ (k * i))

/-- One-dimensional binomial scaling coefficient from degree `i` to degree `p` along
half-bit `b`. -/
private def polyStepCoeff (b : Bool) (i p : ℕ) : K :=
  if p ≤ i then (Nat.choose i p : K) * (b.toNat : K) ^ (i - p) * ((2 : K) ^ i)⁻¹ else 0

/-- **Culik–Kari bivariate polynomial WFA** ([CulikKari1997]): realizes the exact multiresolution
dyadic subsquare averages of the polynomial `∑ s : PolyState d, c s * x ^ s.xDeg * y ^ s.yDeg`
using `(d + 1) * (d + 2) / 2` states. -/
def polyRep (d : ℕ) (c : PolyState d → K) : Rep K Quadrant (PolyState d) where
  lam := c
  mu q := Matrix.of fun s s' =>
    polyStepCoeff q.xBit s.xDeg s'.xDeg * polyStepCoeff q.yBit s.yDeg s'.yDeg
  gam s := ((s.xDeg + 1 : ℕ) : K)⁻¹ * ((s.yDeg + 1 : ℕ) : K)⁻¹

/-- Culik–Kari WFA for a single bivariate monomial `x ^ i * y ^ j` of total degree `i + j ≤ d`. -/
@[expose] def monomialRep (d i j : ℕ) (hij : i + j ≤ d) : Rep K Quadrant (PolyState d) :=
  polyRep d (fun s => if s = ⟨i, j, hij⟩ then 1 else 0)

/-- Homogeneous binomial-antiderivative identity
`∑_{p=0}^i C(i, p) * y^(p+1) * a^(i-p) / (p+1) = ((a + y)^(i+1) - a^(i+1)) / (i+1)`. -/
private theorem sum_choose_div_succ [CharZero K] (i : ℕ) (a y : K) :
    ∑ p ∈ range (i + 1),
        (Nat.choose i p : K) * y ^ (p + 1) * a ^ (i - p) / ((p + 1 : ℕ) : K) =
      ((a + y) ^ (i + 1) - a ^ (i + 1)) / ((i + 1 : ℕ) : K) := by
  have hi : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  apply mul_left_cancel₀ hi
  rw [mul_div_cancel₀ _ hi, Finset.mul_sum]
  have hterm : ∀ p ∈ range (i + 1),
      ((i + 1 : ℕ) : K) *
        ((Nat.choose i p : K) * y ^ (p + 1) * a ^ (i - p) / ((p + 1 : ℕ) : K)) =
      y ^ (p + 1) * a ^ (i + 1 - (p + 1)) * (Nat.choose (i + 1) (p + 1) : K) := fun p _ => by
    have hp : ((p + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    have hch : ((i + 1 : ℕ) : K) * (Nat.choose i p : K) =
        (Nat.choose (i + 1) (p + 1) : K) * ((p + 1 : ℕ) : K) := by
      exact_mod_cast Nat.add_one_mul_choose_eq i p
    have hsub : i + 1 - (p + 1) = i - p := Nat.succ_sub_succ i p
    rw [hsub]
    field_simp [hp]
    rw [hch]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hpow := add_pow y a (i + 1)
  rw [Finset.sum_range_succ'] at hpow
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at hpow
  rw [add_comm a y, hpow]
  ring

/-- One-dimensional subdivision recurrence for `monomialAvg` under `polyStepCoeff`. -/
private theorem sum_polyStepCoeff_mul_monomialAvg [CharZero K] (b : Bool) (i k x : ℕ) :
    ∑ p ∈ range (i + 1), polyStepCoeff (K := K) b i p * monomialAvg p k x =
      monomialAvg i (k + 1) (b.toNat * 2 ^ k + x) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hi : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  cases b with
  | false =>
    rw [Finset.sum_eq_single i]
    · simp only [polyStepCoeff, le_refl, ↓reduceIte, Bool.toNat_false, Nat.cast_zero, Nat.sub_self,
        pow_zero, Nat.choose_self, Nat.cast_one, one_mul, zero_mul, zero_add, monomialAvg]
      have hpow : (2 : K) ^ ((k + 1) * i) = (2 : K) ^ i * (2 : K) ^ (k * i) := by
        rw [add_mul, one_mul, pow_add, mul_comm]
      rw [hpow]
      field_simp [h2, hi]
    · intro p hp hne
      have hlt : p < i := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hne
      have hpos : i - p ≠ 0 := by omega
      simp [polyStepCoeff, le_of_lt hlt, zero_pow hpos]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  | true =>
    have hdiff := congrArg₂ (· - ·)
      (sum_choose_div_succ (K := K) i ((2 : K) ^ k) (x + 1 : K))
      (sum_choose_div_succ (K := K) i ((2 : K) ^ k) (x : K))
    rw [← Finset.sum_sub_distrib] at hdiff
    have hlhs :
        (∑ p ∈ range (i + 1), polyStepCoeff (K := K) true i p * monomialAvg p k x) =
          ((2 : K) ^ ((k + 1) * i))⁻¹ *
            ∑ p ∈ range (i + 1),
              ((Nat.choose i p : K) * (x + 1 : K) ^ (p + 1) * ((2 : K) ^ k) ^ (i - p) /
                  ((p + 1 : ℕ) : K) -
                (Nat.choose i p : K) * (x : K) ^ (p + 1) * ((2 : K) ^ k) ^ (i - p) /
                  ((p + 1 : ℕ) : K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hple : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hpne : ((p + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
      have hpow : (2 : K) ^ ((k + 1) * i) =
          (2 : K) ^ i * (2 : K) ^ (k * p) * ((2 : K) ^ k) ^ (i - p) := by
        have hexp : (k + 1) * i = i + k * p + k * (i - p) := by
          have hk : k * p + k * (i - p) = k * i := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hple]
          linarith
        rw [hexp, pow_add, pow_add, pow_mul, pow_mul]
      simp only [polyStepCoeff, hple, ↓reduceIte, Bool.toNat_true, Nat.cast_one, one_pow, mul_one,
        monomialAvg]
      rw [hpow]
      field_simp [h2, hpne]
    rw [hlhs, hdiff]
    simp only [Bool.toNat_true, one_mul, monomialAvg, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hadd : ((2 : K) ^ k + (x : K) + 1) = (2 : K) ^ k + ((x : K) + 1) := by ring
    rw [hadd]
    field_simp [h2, hi]
    ring

/-- Factor a matrix-vector step of `polyRep` over `PolyState d` into a product of two 1D sums. -/
private theorem sum_polyRep_step (d : ℕ) (q : Quadrant) (s : PolyState d) (fx fy : ℕ → K) :
    ∑ s' : PolyState d,
        polyStepCoeff q.xBit s.xDeg s'.xDeg * polyStepCoeff q.yBit s.yDeg s'.yDeg *
          (fx s'.xDeg * fy s'.yDeg) =
      (∑ p ∈ range (s.xDeg + 1), polyStepCoeff q.xBit s.xDeg p * fx p) *
        (∑ r ∈ range (s.yDeg + 1), polyStepCoeff q.yBit s.yDeg r * fy r) := by
  let S : Finset (PolyState d) := Finset.univ.filter fun s' => s'.xDeg ≤ s.xDeg ∧ s'.yDeg ≤ s.yDeg
  have hfilter :
      (∑ s' : PolyState d,
          polyStepCoeff q.xBit s.xDeg s'.xDeg * polyStepCoeff q.yBit s.yDeg s'.yDeg *
            (fx s'.xDeg * fy s'.yDeg)) =
        ∑ s' ∈ S,
          (polyStepCoeff q.xBit s.xDeg s'.xDeg * fx s'.xDeg) *
            (polyStepCoeff q.yBit s.yDeg s'.yDeg * fy s'.yDeg) := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s' : PolyState d => s'.xDeg ≤ s.xDeg ∧ s'.yDeg ≤ s.yDeg)
        Finset.univ)]
    · refine Finset.sum_congr rfl fun s' _ => by ring
    · intro s' _ hs'
      have hnot : ¬ (s'.xDeg ≤ s.xDeg ∧ s'.yDeg ≤ s.yDeg) := by simpa [S] using hs'
      rcases not_and_or.mp hnot with hx | hy
      · simp [polyStepCoeff, hx]
      · simp [polyStepCoeff, hy]
  rw [hfilter, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun pr hpr =>
      (⟨pr.1, pr.2, by
        have h1 : pr.1 ≤ s.xDeg :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).1)
        have h2 : pr.2 ≤ s.yDeg :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).2)
        have := s.total_le
        omega⟩ : PolyState d))
    (fun pr hpr => by
      have h1 : pr.1 ≤ s.xDeg :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).1)
      have h2 : pr.2 ≤ s.yDeg :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).2)
      simp [S, h1, h2])
    (fun a _ b _ hab => by
      cases a
      cases b
      simp only [PolyState.mk.injEq] at hab
      exact Prod.ext hab.1 hab.2)
    (fun s' hs' => by
      have hle : s'.xDeg ≤ s.xDeg ∧ s'.yDeg ≤ s.yDeg := (Finset.mem_filter.mp hs').2
      refine ⟨(s'.xDeg, s'.yDeg), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1),
         Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2)⟩, ?_⟩
      cases s'
      rfl)
    (fun _ _ => rfl)

/-- Every Culik–Kari bivariate polynomial WFA is average-preserving over any characteristic-zero
field. -/
theorem polyRep_isAveragePreserving [CharZero K] (d : ℕ) (c : PolyState d → K) :
    (polyRep d c).IsAveragePreserving := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h1d : ∀ i : ℕ,
      ∑ b : Bool, ∑ p ∈ range (i + 1),
          polyStepCoeff (K := K) b i p * ((p + 1 : ℕ) : K)⁻¹ =
        2 * ((i + 1 : ℕ) : K)⁻¹ := fun i => by
    have h0 : ∀ p : ℕ, ((p + 1 : ℕ) : K)⁻¹ = monomialAvg p 0 0 := fun p => by
      simp [monomialAvg]
    simp_rw [h0, sum_polyStepCoeff_mul_monomialAvg]
    have hi : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    simp only [Fintype.sum_bool, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero,
      pow_zero, monomialAvg, zero_add, one_mul, Nat.cast_zero, Nat.cast_one]
    field_simp [h2, hi]
    ring
  ext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Quadrant.card_quadrant,
    Matrix.mulVec, dotProduct, polyRep, Matrix.of_apply]
  have hstep : ∀ q : Quadrant,
      (∑ s' : PolyState d,
          polyStepCoeff q.xBit s.xDeg s'.xDeg * polyStepCoeff q.yBit s.yDeg s'.yDeg *
            (((s'.xDeg + 1 : ℕ) : K)⁻¹ * ((s'.yDeg + 1 : ℕ) : K)⁻¹)) =
        (∑ p ∈ range (s.xDeg + 1), polyStepCoeff q.xBit s.xDeg p * ((p + 1 : ℕ) : K)⁻¹) *
          (∑ r ∈ range (s.yDeg + 1), polyStepCoeff q.yBit s.yDeg r * ((r + 1 : ℕ) : K)⁻¹) :=
    fun q => sum_polyRep_step d q s (fun p => ((p + 1 : ℕ) : K)⁻¹)
      (fun r => ((r + 1 : ℕ) : K)⁻¹)
  simp_rw [hstep]
  have hquad := Fintype.sum_equiv Quadrant.equivBoolProd
    (fun q : Quadrant =>
      (∑ p ∈ range (s.xDeg + 1), polyStepCoeff (K := K) q.xBit s.xDeg p * ((p + 1 : ℕ) : K)⁻¹) *
        (∑ r ∈ range (s.yDeg + 1), polyStepCoeff (K := K) q.yBit s.yDeg r * ((r + 1 : ℕ) : K)⁻¹))
    (fun ab : Bool × Bool =>
      (∑ p ∈ range (s.xDeg + 1), polyStepCoeff (K := K) ab.1 s.xDeg p * ((p + 1 : ℕ) : K)⁻¹) *
        (∑ r ∈ range (s.yDeg + 1), polyStepCoeff (K := K) ab.2 s.yDeg r * ((r + 1 : ℕ) : K)⁻¹))
    (fun _ => rfl)
  rw [hquad, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, h1d s.xDeg, h1d s.yDeg]
  norm_num
  ring

/-- Every Culik–Kari bivariate monomial WFA is average-preserving. -/
theorem monomialRep_isAveragePreserving [CharZero K] (d i j : ℕ) (hij : i + j ≤ d) :
    (monomialRep (K := K) d i j hij).IsAveragePreserving :=
  polyRep_isAveragePreserving d _

/-- Exact suffix-vector invariant for `polyRep`: state `(i, j)` evaluates the product of the 1D
dyadic monomial averages at `w`. -/
private theorem polyRep_tail [CharZero K] (d : ℕ) (c : PolyState d → K)
    (w : List Quadrant) (s : PolyState d) :
    (polyRep d c).tail w s =
      monomialAvg s.xDeg w.length (decodeX w) * monomialAvg s.yDeg w.length (decodeY w) := by
  induction w generalizing s with
  | nil =>
    simp [Rep.tail, polyRep, monomialAvg]
  | cons q w ih =>
    rw [Rep.tail]
    simp only [Matrix.mulVec, dotProduct, ih]
    simp only [polyRep, Matrix.of_apply]
    rw [sum_polyRep_step d q s (fun p => monomialAvg p w.length (decodeX w))
      (fun r => monomialAvg r w.length (decodeY w))]
    rw [sum_polyStepCoeff_mul_monomialAvg, sum_polyStepCoeff_mul_monomialAvg]
    simp only [List.length_cons, decodeX_cons, decodeY_cons]

/-- Exact multiresolution series realized by `polyRep d c` on every quadtree word `w`. -/
theorem polyRep_series [CharZero K] (d : ℕ) (c : PolyState d → K) (w : List Quadrant) :
    (polyRep d c).series w =
      ∑ s : PolyState d,
        c s *
          (monomialAvg s.xDeg w.length (decodeX w) * monomialAvg s.yDeg w.length (decodeY w)) := by
  rw [Rep.series]
  simp only [dotProduct, polyRep_tail]
  rfl

/-- **Culik–Kari bivariate polynomial WFA rendering theorem** ([CulikKari1997]): at every
resolution `k` and pixel `(x, y)`, `polyRep d c` renders the exact dyadic subsquare average
integral of `∑ s : PolyState d, c s * u ^ s.xDeg * v ^ s.yDeg`. -/
theorem render_polyRep [CharZero K] (d : ℕ) (c : PolyState d → K) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (polyRep d c).series k x y =
      ∑ s : PolyState d,
        c s * (monomialAvg s.xDeg k x.val * monomialAvg s.yDeg k y.val) := by
  rw [render, polyRep_series, length_pixelAddress, decodeX_pixelAddress, decodeY_pixelAddress]

/-- Exact multiresolution rendering of a single bivariate monomial `x ^ i * y ^ j`. -/
theorem render_monomialRep [CharZero K] (d i j : ℕ) (hij : i + j ≤ d)
    (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) d i j hij).series k x y =
      monomialAvg i k x.val * monomialAvg j k y.val := by
  rw [monomialRep, render_polyRep]
  simp

/-- Degree-0 constant specialization of `polyRep`. -/
theorem render_monomialRep_const [CharZero K] (c : K) (k : ℕ) (x y : Fin (2 ^ k)) :
    render (polyRep 0 (fun _ => c)).series k x y = c := by
  rw [render_polyRep]
  have huniq : ∀ s : PolyState 0, s = ⟨0, 0, le_rfl⟩ := fun ⟨i, j, h⟩ => by
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi
    subst hj
    rfl
  rw [Finset.sum_eq_single ⟨0, 0, le_rfl⟩]
  · simp [monomialAvg]
  · intro s _ hne
    exact absurd (huniq s) hne
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Degree-1 horizontal monomial `x` agrees at every resolution with `rampX`. -/
theorem render_monomialRep_x_eq_render_rampX [CharZero K] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) 1 1 0 (by decide)).series k x y =
      render (rampX (K := K)).series k x y := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  rw [render_monomialRep, render_rampX]
  simp only [monomialAvg, mul_one, mul_zero, pow_zero, Nat.cast_one, Nat.cast_add, zero_add,
    one_mul, add_sub_cancel_left, div_one, pow_succ]
  field_simp [h2]
  ring

/-- Degree-1 vertical monomial `y` agrees at every resolution with `rampY`. -/
theorem render_monomialRep_y_eq_render_rampY [CharZero K] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) 1 0 1 (by decide)).series k x y =
      render (rampY (K := K)).series k x y := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  rw [render_monomialRep, render_rampY]
  simp only [monomialAvg, mul_one, mul_zero, pow_zero, Nat.cast_one, Nat.cast_add, zero_add,
    one_mul, add_sub_cancel_left, div_one, pow_succ]
  field_simp [h2]
  ring

/-- Closed-form multiresolution rendering of the degree-2 bilinear image `x * y`. -/
theorem render_monomialRep_xy [CharZero K] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) 2 1 1 (by decide)).series k x y =
      (2 * (x.val : K) + 1) * (2 * (y.val : K) + 1) / (4 : K) ^ (k + 1) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ^ (k + 1) = (2 : K) ^ (k + 1) * (2 : K) ^ (k + 1) := by
    rw [← mul_pow]
    norm_num
  rw [render_monomialRep, h4]
  simp only [monomialAvg, mul_one, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [h2]
  ring

/-- Closed-form multiresolution rendering of the degree-2 quadratic image `x²`. -/
theorem render_monomialRep_xSq [CharZero K] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) 2 2 0 (by decide)).series k x y =
      (3 * (x.val : K) ^ 2 + 3 * (x.val : K) + 1) / (3 * (4 : K) ^ k) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ^ k = (2 : K) ^ (k * 2) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [render_monomialRep, h4]
  simp only [monomialAvg, mul_zero, pow_zero, Nat.cast_add, Nat.cast_one, zero_add, pow_one,
    add_sub_cancel_left, div_one, mul_one]
  field_simp [h2, h3]
  ring

/-- Closed-form multiresolution rendering of the degree-2 quadratic image `y²`. -/
theorem render_monomialRep_ySq [CharZero K] (k : ℕ) (x y : Fin (2 ^ k)) :
    render (monomialRep (K := K) 2 0 2 (by decide)).series k x y =
      (3 * (y.val : K) ^ 2 + 3 * (y.val : K) + 1) / (3 * (4 : K) ^ k) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ^ k = (2 : K) ^ (k * 2) := by
    rw [mul_comm, pow_mul]
    norm_num
  rw [render_monomialRep, h4]
  simp only [monomialAvg, mul_zero, pow_zero, Nat.cast_add, Nat.cast_one, zero_add, pow_one,
    add_sub_cancel_left, div_one, one_mul]
  field_simp [h2, h3]
  ring

/-- Every degree-`d` bivariate polynomial image has Hankel rank at most `(d + 1) * (d + 2) / 2`. -/
theorem hankelRank_polyRep_le (d : ℕ) (c : PolyState d → K) :
    (polyRep d c).series.hankelRank ≤ (((d + 1) * (d + 2) / 2 : ℕ) : ℕ∞) := by
  simpa [card_polyState] using (polyRep d c).hankelRank_le

end PolynomialWFA

section MinimalHankelImage

variable {K : Type*} [Field K]

/-- Every series in the Hankel row space of an average-preserving series is itself
average-preserving. -/
private theorem isAveragePreserving_of_mem_hankelRowSpace {Ω : Type*} [Fintype Ω]
    {f g : Series K Ω} (hf : f.IsAveragePreserving) (hg : g ∈ f.hankelRowSpace) :
    g.IsAveragePreserving := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    exact hf.shift u
  · exact Series.IsAveragePreserving.zero
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro c x _ hx
    exact hx.smul c

/-- **Minimal average-preserving WFA realization**: any average-preserving series `f : Series K Ω`
over a field `K` with finite Hankel rank `n` is realized by an `n`-state average-preserving WFA,
which is state-minimal among all finite-state linear representations of `f`. -/
theorem exists_minimal_averagePreserving_rep {Ω : Type*} [Fintype Ω] {f : Series K Ω} {n : ℕ}
    (hf : f.IsAveragePreserving) (hrank : f.hankelRank = n) :
    ∃ r : Rep K Ω (Fin n),
      r.IsAveragePreserving ∧
      r.series = f ∧
      ∀ (Q : Type*) [Fintype Q] (r' : Rep K Ω Q), r'.series = f → n ≤ Fintype.card Q := by
  obtain ⟨r, hr, htail, hmin⟩ := Series.exists_minimal_rep hrank
  exact ⟨r, Rep.IsAveragePreserving.of_tail fun i =>
    isAveragePreserving_of_mem_hankelRowSpace hf (htail i), hr, hmin⟩

/-- The left-shift (quadtree subblock image) of `gridSeries k P` at node `s : GridState k`. -/
@[expose] def quadtreeSubblockShift (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K)
    (s : GridState k) : Series K Quadrant :=
  match s with
  | ⟨j, (x, y)⟩ => fun w => gridSeries k P (pixelAddress j.val x y ++ w)

/-- The Hankel row space of `gridSeries k P` equals the span of its quadtree subblock shifts
indexed by `GridState k`. -/
theorem hankelRowSpace_gridSeries (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (gridSeries k P).hankelRowSpace = Submodule.span K (Set.range (quadtreeSubblockShift k P)) := by
  rw [Series.hankelRowSpace]
  congr 1
  ext g
  constructor
  · rintro ⟨u, rfl⟩
    by_cases hu : u.length ≤ k
    · refine ⟨⟨⟨u.length, Nat.lt_succ_of_le hu⟩, (⟨decodeX u, decodeX_lt u⟩,
        ⟨decodeY u, decodeY_lt u⟩)⟩, ?_⟩
      funext w
      simp [quadtreeSubblockShift, pixelAddress_decode]
    · have hk : k ≤ u.length := by omega
      let uk := u.take k
      have hlen : uk.length = k := List.length_take_of_le hk
      have hx : decodeX uk < 2 ^ k := hlen ▸ decodeX_lt uk
      have hy : decodeY uk < 2 ^ k := hlen ▸ decodeY_lt uk
      refine ⟨⟨⟨k, Nat.lt_succ_self k⟩, (⟨decodeX uk, hx⟩, ⟨decodeY uk, hy⟩)⟩, ?_⟩
      funext w
      have haddr : pixelAddress k ⟨decodeX uk, hx⟩ ⟨decodeY uk, hy⟩ = uk :=
        (pixelAddress_eq_of_decode_eq hlen rfl rfl).symm
      change gridSeries k P (pixelAddress k _ _ ++ w) = gridSeries k P (u ++ w)
      rw [haddr, gridSeries_of_le_length k P (by simp [hlen]),
        gridSeries_of_le_length k P (by
          simp only [List.length_append]
          omega)]
      have htk : (uk ++ w).take k = uk := by
        rw [List.take_append_of_le_length (le_of_eq hlen.symm),
          List.take_of_length_le (le_of_eq hlen)]
      have htu : (u ++ w).take k = uk := List.take_append_of_le_length hk
      simp only [htk, htu]
  · rintro ⟨⟨j, x, y⟩, rfl⟩
    exact ⟨pixelAddress j.val x y, rfl⟩

/-- Exact Hankel rank of `gridSeries k P`: equals the dimension of the span of its quadtree
subblock shifts. -/
theorem hankelRank_gridSeries_eq_finrank_subblocks (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (gridSeries k P).hankelRank =
      (Module.finrank K (Submodule.span K (Set.range (quadtreeSubblockShift k P))) : ℕ∞) := by
  have hle : (gridSeries k P).hankelRank ≤ Fintype.card (GridState k) := by
    rw [← funext (repOfGrid_series k P)]
    exact (repOfGrid k P).hankelRank_le
  have hfin : (gridSeries k P).hankelRank ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  rw [(Series.hankelRank_eq_finrank_hankelRowSpace hfin).2, hankelRowSpace_gridSeries]

/-- The Hankel rank of `gridSeries k P` is bounded by the size of the full depth-`k` quadtree. -/
theorem hankelRank_gridSeries_le_card_gridState (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    (gridSeries k P).hankelRank ≤ Fintype.card (GridState k) := by
  rw [← funext (repOfGrid_series k P)]
  exact (repOfGrid k P).hankelRank_le

/-- **Minimal-state average-preserving WFA for finite digital images**: every `2 ^ k × 2 ^ k`
picture `P` over a field `K` with `(2 : K) ≠ 0` admits an average-preserving WFA of exact minimal
state count `n = (gridSeries k P).hankelRank.toNat ≤ Fintype.card (GridState k)` realizing
`gridSeries k P` (and therefore rendering `P` at resolution `k`). -/
theorem exists_minimal_averagePreserving_rep_grid [NeZero (2 : K)]
    (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → K) :
    let n := (gridSeries k P).hankelRank.toNat
    (n : ℕ∞) = (gridSeries k P).hankelRank ∧
      n ≤ Fintype.card (GridState k) ∧
      ∃ r : Rep K Quadrant (Fin n),
        r.IsAveragePreserving ∧
        r.series = gridSeries k P ∧
        render r.series k = P ∧
        ∀ (Q : Type*) [Fintype Q] (r' : Rep K Quadrant Q),
          r'.series = gridSeries k P → n ≤ Fintype.card Q := by
  intro n
  have hle : (gridSeries k P).hankelRank ≤ Fintype.card (GridState k) :=
    hankelRank_gridSeries_le_card_gridState k P
  have hfin : (gridSeries k P).hankelRank ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hcoe : (n : ℕ∞) = (gridSeries k P).hankelRank := ENat.natCast_toNat hfin
  have hcard : n ≤ Fintype.card (GridState k) := Nat.cast_le.mp (hcoe.trans_le hle)
  obtain ⟨r, hap, hser, hmin⟩ := exists_minimal_averagePreserving_rep
    (gridSeries_isAveragePreserving k P) hcoe.symm
  refine ⟨hcoe, hcard, r, hap, hser, ?_, hmin⟩
  have hself := render_repOfGrid_self k P
  rwa [show (repOfGrid k P).series = gridSeries k P from funext (repOfGrid_series k P), ← hser]
    at hself

/-- Exact cardinality of the naive depth-`k` quadtree state space `GridState k`. -/
theorem card_gridState (k : ℕ) :
    Fintype.card (GridState k) = ∑ j ∈ range (k + 1), 4 ^ j := by
  simp only [GridState, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * 2 ^ j) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_pow]
  norm_num

/-- `gridSeries` of a constant `2 ^ k × 2 ^ k` grid is identically that constant on all words. -/
theorem gridSeries_const [NeZero (2 : K)] (k : ℕ) (c : K) (w : List Quadrant) :
    gridSeries k (fun _ _ => c) w = c := by
  by_cases hw : k ≤ w.length
  · rw [gridSeries_of_le_length k _ hw]
  · have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have h4pow : (4 : K) ^ (k - w.length) ≠ 0 := pow_ne_zero _ h4
    rw [gridSeries_of_length_le k _ (by omega)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Quadrant.card_quadrant,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_mul_cancel₀ h4pow, one_mul]

/-- Every constant `2 ^ k × 2 ^ k` image has Hankel rank at most `1`, regardless of
resolution `k`. -/
theorem hankelRank_gridSeries_const_le [NeZero (2 : K)] (k : ℕ) (c : K) :
    (gridSeries k (fun _ _ => c)).hankelRank ≤ 1 := by
  let r : Rep K Quadrant Unit := ⟨fun _ => c, fun _ => 1, fun _ => 1⟩
  have htail : ∀ w : List Quadrant, r.tail w () = 1 := fun w => by
    induction w with
    | nil => rfl
    | cons _ _ ih =>
      rw [Rep.tail]
      simp [r, Matrix.mulVec, dotProduct, ih]
  have hser : r.series = gridSeries k (fun _ _ => c) := funext fun w => by
    rw [gridSeries_const, Rep.series]
    simp [r, dotProduct, htail]
  simpa [hser] using r.hankelRank_le

/-- Every nonzero constant `2 ^ k × 2 ^ k` image has exact Hankel rank `1`. -/
theorem hankelRank_gridSeries_const_eq_one [NeZero (2 : K)] (k : ℕ) {c : K} (hc : c ≠ 0) :
    (gridSeries k (fun _ _ => c)).hankelRank = 1 := by
  apply le_antisymm (hankelRank_gridSeries_const_le k c)
  let M : Matrix (Fin 1) (Fin 1) K :=
    (gridSeries k (fun _ _ => c)).hankelMatrix.submatrix (fun _ => []) (fun _ => [])
  have hdet : M.det ≠ 0 := by
    simpa [M, Matrix.det_fin_one, Series.hankelMatrix, gridSeries_const] using hc
  have hrank : M.rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hdet
  have he : M.eRank = 1 := by
    have hfin : M.eRank ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 1) (by simpa using M.eRank_le_card_width)
    rw [← ENat.natCast_toNat hfin, Matrix.eRank_toNat_eq_rank, hrank]
    rfl
  exact he ▸ Matrix.eRank_submatrix_le _ _ _

/-- The 2-state horizontal linear gradient `rampX` has exact Hankel rank `2` over every field of
characteristic `≠ 2`. -/
theorem hankelRank_rampX [NeZero (2 : K)] :
    (rampX (K := K)).series.hankelRank = 2 := by
  apply le_antisymm (by simpa using (rampX (K := K)).hankelRank_le)
  let rows : Fin 2 → List Quadrant := ![ [], [Quadrant.se] ]
  let cols : Fin 2 → List Quadrant := ![ [], [Quadrant.sw] ]
  let M : Matrix (Fin 2) (Fin 2) K := (rampX (K := K)).series.hankelMatrix.submatrix rows cols
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hval : ∀ w : List Quadrant,
      (rampX (K := K)).series w =
        (2 * (decodeX w : K) + 1) / (2 : K) ^ (w.length + 1) := fun w => by
    have h := render_rampX (K := K) w.length ⟨decodeX w, decodeX_lt w⟩ ⟨decodeY w, decodeY_lt w⟩
    simpa [render, pixelAddress_decode] using h
  have hd0 : decodeX ([] : List Quadrant) = 0 := rfl
  have hdsw : decodeX [Quadrant.sw] = 0 := by decide
  have hdse : decodeX [Quadrant.se] = 1 := by decide
  have hdsesw : decodeX [Quadrant.se, Quadrant.sw] = 2 := by decide
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 * (2 * 2) by norm_num]
    exact mul_ne_zero h2 (mul_ne_zero h2 h2)
  have hdet : M.det = ((8 : K))⁻¹ := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.submatrix_apply, Series.hankelMatrix, Matrix.of_apply, rows, cols,
      Matrix.cons_val_zero, Matrix.cons_val_one, List.nil_append, List.append_nil,
      List.cons_append, hval, hd0, hdsw, hdse, hdsesw, List.length_nil, List.length_cons,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp [h2, h8]
    ring
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    exact inv_ne_zero h8
  have hrank : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet_ne
  have he : M.eRank = 2 := by
    have hfin : M.eRank ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top 2) (by simpa using M.eRank_le_card_width)
    rw [← ENat.natCast_toNat hfin, Matrix.eRank_toNat_eq_rank, hrank]
    rfl
  exact he ▸ Matrix.eRank_submatrix_le _ _ _

/-- The 2-state vertical linear gradient `rampY` has exact Hankel rank `2` over every field of
characteristic `≠ 2`. -/
theorem hankelRank_rampY [NeZero (2 : K)] :
    (rampY (K := K)).series.hankelRank = 2 := by
  have hser : (rampY (K := K)).series =
      fun w => (rampX (K := K)).series (w.map Quadrant.transpose) :=
    funext (Rep.comap_series Quadrant.transpose (rampX (K := K)))
  rw [hser, Series.hankelRank_comp_map_equiv Quadrant.transpose, hankelRank_rampX]

end MinimalHankelImage

section PictureBridge

variable {Γ K : Type*}

/-- View a `2 ^ k × 2 ^ k` `Cslib.Picture Γ` (downward row index `r`, rightward column index `c`)
as a southwest-origin digital-image pixel grid `(x, y) ↦ p.entry (2 ^ k - 1 - y, x)`. -/
@[expose] def gridOfPicture {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) :
    Fin (2 ^ k) → Fin (2 ^ k) → Γ :=
  fun x y =>
    p.entry (Fin.cast hrows.symm ⟨2 ^ k - 1 - y.val, decode_sub_lt y⟩) (Fin.cast hcols.symm x)

/-- View a southwest-origin `2 ^ k × 2 ^ k` digital-image pixel grid `P` as a `Cslib.Picture Γ`
with downward row index `r ↦ 2 ^ k - 1 - r` and rightward column index `c`. -/
@[expose] def pictureOfGrid (k : ℕ) (P : Fin (2 ^ k) → Fin (2 ^ k) → Γ) : Picture Γ where
  rows := 2 ^ k
  cols := 2 ^ k
  empty_iff := Iff.rfl
  entry r c := P c ⟨2 ^ k - 1 - r.val, decode_sub_lt r⟩

/-- Exact bijection between `2 ^ k × 2 ^ k` `Cslib.Picture Γ` arrays and southwest-indexed
`Fin (2 ^ k) → Fin (2 ^ k) → Γ` pixel grids. -/
@[expose] def squarePictureEquivGrid (Γ : Type*) (k : ℕ) :
    {p : Picture Γ // p.rows = 2 ^ k ∧ p.cols = 2 ^ k} ≃ (Fin (2 ^ k) → Fin (2 ^ k) → Γ) where
  toFun p := gridOfPicture p.val p.property.1 p.property.2
  invFun P := ⟨pictureOfGrid k P, rfl, rfl⟩
  left_inv := fun ⟨p, hr, hc⟩ => by
    apply Subtype.ext
    refine Picture.ext hr.symm hc.symm fun r c => ?_
    have hrlt : r.val < 2 ^ k := r.isLt
    dsimp only [pictureOfGrid, gridOfPicture]
    congr 1
    exact Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hrlt))
  right_inv P := by
    funext x y
    have hylt : y.val < 2 ^ k := y.isLt
    dsimp only [gridOfPicture, pictureOfGrid]
    congr 1
    exact Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hylt))

/-- Compatibility with `Cslib.WangTile.Rectangle.toPicture`: converting a `2 ^ k × 2 ^ k` Wang-tile
rectangle to a `Picture` and back to a southwest grid recovers `R.tile` identically. -/
theorem gridOfPicture_rectangleToPicture {τ : List WangTile} {k : ℕ}
    (R : WangTile.Rectangle τ (2 ^ k) (2 ^ k)) :
    gridOfPicture (R.toPicture Iff.rfl) rfl rfl = R.tile := by
  funext x y
  have hylt : y.val < 2 ^ k := y.isLt
  dsimp only [gridOfPicture, WangTile.Rectangle.toPicture]
  congr 1
  exact Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hylt))

/-- Quadtree WFA realizing a `2 ^ k × 2 ^ k` `Cslib.Picture Γ` under scalar pixel weights
`w : Γ → K` (average-preserving when `char(K) ≠ 2`). -/
@[expose] def pictureRep [Field K] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) :
    Rep K Quadrant (GridState k) :=
  repOfGrid k (fun x y => w (gridOfPicture p hrows hcols x y))

/-- `{0, 1}` indicator WFA marking all pixels of a `2 ^ k × 2 ^ k` `Cslib.Picture Γ` carrying
symbol `a : Γ` (average-preserving when `char(K) ≠ 2`). -/
@[expose] def pictureIndicatorRep [Field K] [DecidableEq Γ] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (a : Γ) :
    Rep K Quadrant (GridState k) :=
  pictureRep p hrows hcols (fun g => if g = a then 1 else 0)

/-- `pictureRep` is average-preserving over every field of characteristic `≠ 2`. -/
theorem pictureRep_isAveragePreserving [Field K] [NeZero (2 : K)] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) :
    (pictureRep p hrows hcols w).IsAveragePreserving :=
  repOfGrid_isAveragePreserving k _

/-- `pictureIndicatorRep` is average-preserving over every field of characteristic `≠ 2`. -/
theorem pictureIndicatorRep_isAveragePreserving [Field K] [NeZero (2 : K)] [DecidableEq Γ]
    {k : ℕ} (p : Picture Γ) (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (a : Γ) :
    (pictureIndicatorRep (K := K) p hrows hcols a).IsAveragePreserving :=
  pictureRep_isAveragePreserving p hrows hcols _

/-- Exact southwest-pixel rendering of `pictureRep` at resolution `k`. -/
theorem render_pictureRep_self [Field K] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) (x y : Fin (2 ^ k)) :
    render (pictureRep p hrows hcols w).series k x y =
      w (p.entry (Fin.cast hrows.symm ⟨2 ^ k - 1 - y.val, decode_sub_lt y⟩)
        (Fin.cast hcols.symm x)) := by
  exact congrFun (congrFun (render_repOfGrid_self k _) x) y

/-- Exact southwest-pixel indicator rendering of `pictureIndicatorRep` at resolution `k`. -/
theorem render_pictureIndicatorRep_self [Field K] [DecidableEq Γ] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (a : Γ) (x y : Fin (2 ^ k)) :
    render (pictureIndicatorRep (K := K) p hrows hcols a).series k x y =
      if p.entry (Fin.cast hrows.symm ⟨2 ^ k - 1 - y.val, decode_sub_lt y⟩)
          (Fin.cast hcols.symm x) = a
      then 1 else 0 :=
  render_pictureRep_self p hrows hcols _ x y

/-- Exact pixel-by-pixel picture recovery: converting the resolution-`k` rendering of `pictureRep`
back to a `Cslib.Picture` reproduces `p.map w` identically. -/
theorem pictureOfGrid_render_pictureRep [Field K] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) :
    pictureOfGrid k (render (pictureRep p hrows hcols w).series k) = p.map w := by
  refine Picture.ext hrows.symm hcols.symm fun r c => ?_
  let r' : Fin (2 ^ k) := r
  let c' : Fin (2 ^ k) := c
  have hrlt : r'.val < 2 ^ k := r'.isLt
  change render (pictureRep p hrows hcols w).series k c' ⟨2 ^ k - 1 - r'.val, decode_sub_lt r'⟩ =
    w (p.entry (Fin.cast hrows.symm r') (Fin.cast hcols.symm c'))
  rw [render_pictureRep_self]
  congr 3
  exact Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hrlt))

/-- Vertical-flip coordinate correspondence: applying `Quadrant.flipV` to `pictureRep` aligns
southwest quadtree coordinates directly with top-down matrix coordinates `(r, c)`. -/
theorem render_pictureRep_flipV [Field K] {k : ℕ} (p : Picture Γ)
    (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) (r c : Fin (2 ^ k)) :
    render ((pictureRep p hrows hcols w).comap Quadrant.flipV).series k c r =
      w (p.entry (Fin.cast hrows.symm r) (Fin.cast hcols.symm c)) := by
  rw [render_flipV, render_pictureRep_self]
  have hrlt : r.val < 2 ^ k := r.isLt
  congr 2
  exact Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt hrlt))

/-- One-hot linear decomposition of `pictureRep` into symbol-indicator WFAs over a finite
alphabet. -/
theorem pictureRep_series_eq_sum_indicator [Field K] [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    (p : Picture Γ) (hrows : p.rows = 2 ^ k) (hcols : p.cols = 2 ^ k) (w : Γ → K) :
    (pictureRep p hrows hcols w).series =
      ∑ a : Γ, w a • (pictureIndicatorRep (K := K) p hrows hcols a).series := by
  funext u
  simp only [pictureRep, pictureIndicatorRep, repOfGrid_series, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hu : k ≤ u.length
  · simp only [gridSeries_of_le_length k _ hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · have hle : u.length ≤ k := by omega
    simp only [gridSeries_of_length_le k _ hle]
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, mul_comm (w _), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end PictureBridge

/-! ### Concrete checks, Hankel-rank separations, and coordinate-convention witnesses -/

/-- Degree-2 state count and exact `2 × 2` (`k = 1`) rendering of quadratic `x²` and bilinear
`x * y` images over `ℚ`. -/
private example :
    Fintype.card (PolyState 2) = 6 ∧
      render (monomialRep (K := ℚ) 2 2 0 (by decide)).series 1 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        1 / 12 ∧
      render (monomialRep (K := ℚ) 2 2 0 (by decide)).series 1 ⟨1, by decide⟩ ⟨0, by decide⟩ =
        7 / 12 ∧
      render (monomialRep (K := ℚ) 2 1 1 (by decide)).series 1 ⟨0, by decide⟩ ⟨0, by decide⟩ =
        1 / 16 ∧
      render (monomialRep (K := ℚ) 2 1 1 (by decide)).series 1 ⟨1, by decide⟩ ⟨1, by decide⟩ =
        9 / 16 := by
  refine ⟨by rw [card_polyState], ?_, ?_, ?_, ?_⟩
  · rw [render_monomialRep_xSq]
    norm_num
  · rw [render_monomialRep_xSq]
    norm_num
  · rw [render_monomialRep_xy]
    norm_num
  · rw [render_monomialRep_xy]
    norm_num

/-- Multi-term degree-2 bivariate polynomial `1 + 2x + 3xy + 4y²` over `ℚ`: average-preserving
with exact global integral `1 + 1 + 3/4 + 4/3 = 49/12` at resolution `k = 0`. -/
private example :
    let c : PolyState 2 → ℚ := fun s =>
      if s.xDeg = 0 ∧ s.yDeg = 0 then 1
      else if s.xDeg = 1 ∧ s.yDeg = 0 then 2
      else if s.xDeg = 1 ∧ s.yDeg = 1 then 3
      else if s.xDeg = 0 ∧ s.yDeg = 2 then 4
      else 0
    (polyRep 2 c).IsAveragePreserving ∧
      render (polyRep 2 c).series 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 49 / 12 := by
  intro c
  refine ⟨polyRep_isAveragePreserving 2 c, ?_⟩
  let f : ℕ → ℕ → ℚ := fun i j =>
    (if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 0 then 2
      else if i = 1 ∧ j = 1 then 3
      else if i = 0 ∧ j = 2 then 4
      else 0) * (monomialAvg i 0 0 * monomialAvg j 0 0)
  rw [render_polyRep]
  dsimp only
  have hsum := Fintype.sum_equiv (PolyState.equivSigma 2)
    (fun s : PolyState 2 => c s * (monomialAvg s.xDeg 0 0 * monomialAvg s.yDeg 0 0))
    (fun p : Σ i : Fin 3, Fin (3 - i.val) => f p.1.val p.2.val)
    (fun _ => rfl)
  rw [hsum, Fintype.sum_sigma]
  simp_rw [Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_three]
  norm_num [Finset.sum_range_succ, f, monomialAvg]

/-- Strict Hankel-rank separation at resolution `k = 2`: `GridState 2` has `21` states, whereas
the constant-`1` grid has exact Hankel rank `1` and `rampX` has exact Hankel rank `2`. -/
private example :
    Fintype.card (GridState 2) = 21 ∧
      (gridSeries 2 (fun _ _ => (1 : ℚ))).hankelRank = 1 ∧
      (rampX (K := ℚ)).series.hankelRank = 2 := by
  refine ⟨?_, hankelRank_gridSeries_const_eq_one 2 one_ne_zero, hankelRank_rampX⟩
  rw [card_gridState]
  decide

/-- Asymmetric `2 × 2` `Picture Bool` witness checking row/column vs southwest `(x, y)` indexing:
top-left `(r=0, c=0)` maps to northwest `(x=0, y=1)`, while bottom-right `(r=1, c=1)` maps to
southeast `(x=1, y=0)`, catching any vertical-axis inversion. -/
private example :
    let p : Picture Bool :=
      { rows := 2
        cols := 2
        empty_iff := by decide
        entry := fun r c => r.val = 0 ∧ c.val = 0 }
    render (pictureIndicatorRep (K := ℚ) (k := 1) p rfl rfl true).series 1
        ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
      render (pictureIndicatorRep (K := ℚ) (k := 1) p rfl rfl true).series 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      render (pictureIndicatorRep (K := ℚ) (k := 1) p rfl rfl true).series 1
        ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      pictureOfGrid 1 (render (pictureIndicatorRep (K := ℚ) (k := 1) p rfl rfl true).series 1) =
        p.map (fun b => if b = true then (1 : ℚ) else 0) := by
  intro p
  refine ⟨?_, ?_, ?_, pictureOfGrid_render_pictureRep (k := 1) p rfl rfl _⟩
  · rw [render_pictureIndicatorRep_self]
    simp [p]
  · rw [render_pictureIndicatorRep_self]
    simp [p]
  · rw [render_pictureIndicatorRep_self]
    simp [p]

end Cslib.Automata.Weighted.DigitalImage
