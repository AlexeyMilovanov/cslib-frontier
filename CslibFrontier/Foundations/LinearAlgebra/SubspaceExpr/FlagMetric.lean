/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagPairing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A pseudometric on flags

For normalized dimension, the squared distance of two finite flags is
`d(F, G)² = 𝔼[(F - G)²]` under their pair law
(`Cslib.SubspaceExpr.Flag.sqDist`) [OpenAI2026HamiltonianPermanent, Section 9.3]. It is the sum of
`(a - b)²` against the nonnegative weights of their grid, hence nonnegative.

**The comparison inequality** [OpenAI2026HamiltonianPermanent, proof of Proposition 9.3]. For the
grid combination `H_t = (1 - t) F + t G` and every third flag `Q`,
`d(Q, H_t)² ≤ (1 - t) d(Q, F)² + t d(Q, G)² - t (1 - t) d(F, G)²`
(`Cslib.SubspaceExpr.Flag.sqDist_comb_le_cn`), and the distances along `t ↦ H_t` are
`d(H_s, H_t) = |s - t| d(F, G)` (`Cslib.SubspaceExpr.Flag.sqDist_comb_comb_line`). The inequality
gives the triangle inequality, so flags form a pseudometric space
(`Cslib.SubspaceExpr.FlagSpace`), with geodesics `t ↦ H_t` satisfying the CAT(0) comparison.
Positive dilation is a homothety (`Cslib.SubspaceExpr.Flag.sqDist_dilate`).

**Insertion.** The grid combination `F ⊕ G = F + G` is `1`-Lipschitz in each argument
(`Cslib.SubspaceExpr.Flag.sqDist_ins_left_le`, `Cslib.SubspaceExpr.Flag.sqDist_ins_right_le`),
`‖F ⊕ G‖² = ‖F‖² + ‖G‖² + 2 ⟨F, G⟩` (`Cslib.SubspaceExpr.Flag.sqDist_ins_zero`) and `0 ⊕ F` is at
distance zero from `F`. Pairing with a fixed `Q` is `‖Q‖`-Lipschitz
(`Cslib.SubspaceExpr.Flag.abs_pairing_sub_le`), by the triangle inequality against large dilations
of `Q`.

## Main definitions

* `Cslib.SubspaceExpr.Flag.zeroFlag`, `Cslib.SubspaceExpr.Flag.dilate`,
  `Cslib.SubspaceExpr.Flag.sqDist`, `Cslib.SubspaceExpr.FlagSpace`.

## Main results

* `Cslib.SubspaceExpr.Flag.sqDist_comb_le_cn`, `Cslib.SubspaceExpr.Flag.sqDist_comb_comb_line`.
* `Cslib.SubspaceExpr.FlagSpace.instPseudoMetricSpace`.
* `Cslib.SubspaceExpr.Flag.abs_pairing_sub_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Proposition 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Order

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K]

namespace Flag

/-- The zero flag: one level `0`, with threshold `X`. -/
@[expose] def zeroFlag : Flag K J where
  n := 1
  a _ := 0
  T _ := PPExpr.top
  a_mono _ _ _ := le_rfl
  T_anti _ _ _ := PPExpr.Le.refl _
  pos := one_pos
  T_zero := PPExpr.Le.refl _

variable (D : DimCalculus K J)

theorem pairing_zeroFlag (F : Flag K J) : F.pairing zeroFlag D = 0 := by
  rw [pairing]
  refine sum_eq_zero fun k _ => ?_
  rw [show (zeroFlag : Flag K J).n = 1 from rfl, sum_range_one]
  simp [delta, lev, zeroFlag]

theorem zeroFlag_pairing (F : Flag K J) : zeroFlag.pairing F D = 0 := by
  rw [pairing_comm, pairing_zeroFlag]

/-- The dilation `c F` of a flag by `c ≥ 0`: the levels are multiplied by `c`. -/
@[expose] def dilate (F : Flag K J) {c : ℝ} (hc : 0 ≤ c) : Flag K J where
  n := F.n
  a k := c * F.a k
  T := F.T
  a_mono _ _ h := mul_le_mul_of_nonneg_left (F.a_mono h) hc
  T_anti := F.T_anti
  pos := F.pos
  T_zero := F.T_zero

private theorem delta_mul (c : ℝ) (h : ℕ → ℝ) (j : ℕ) :
    delta (fun k => c * h k) j = c * delta h j := by
  cases j <;> simp [delta, mul_sub]

theorem pairing_dilate_left (F G : Flag K J) {c : ℝ} (hc : 0 ≤ c) :
    (F.dilate hc).pairing G D = c * F.pairing G D := by
  have hlev : (F.dilate hc).lev = fun k => c * F.lev k := funext fun k => by
    by_cases hk : k < F.n <;> simp [lev, dilate, hk]
  rw [pairing, pairing, hlev, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [delta_mul, mul_assoc c, mul_assoc c]
  rfl

theorem pairing_dilate_right (F G : Flag K J) {c : ℝ} (hc : 0 ≤ c) :
    F.pairing (G.dilate hc) D = c * F.pairing G D := by
  rw [pairing_comm, pairing_dilate_left, pairing_comm]

/-- The weighted sum of squared differences. For normalized dimension this equals the
expectation of the squared difference under the pair law. -/
@[expose] noncomputable def sqDist (F G : Flag K J) (D : DimCalculus K J) : ℝ :=
  F.pairing F D + G.pairing G D - 2 * F.pairing G D

variable {D}

theorem sqDist_comm (F G : Flag K J) : F.sqDist G D = G.sqDist F D := by
  rw [sqDist, sqDist, pairing_comm F G]
  ring

theorem sqDist_self (F : Flag K J) : F.sqDist F D = 0 := by
  rw [sqDist]
  ring

theorem sqDist_zeroFlag (F : Flag K J) : F.sqDist zeroFlag D = F.pairing F D := by
  rw [sqDist, pairing_zeroFlag, pairing_zeroFlag]
  ring

variable {X Y P P' : Flag K J} {S S' : ℕ → Finset (Fin X.n × Fin Y.n)}

/-- The squared distance of two flags represented on one grid. -/
theorem sqDist_eq_sum (hP : Represents X Y P S) (hP' : Represents X Y P' S') :
    P.sqDist P' D =
      ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 *
        (chainFun P.n P.lev S p - chainFun P'.n P'.lev S' p) ^ 2 := by
  rw [sqDist, pairing_eq_sum D hP hP, pairing_eq_sum D hP' hP', pairing_eq_sum D hP hP', mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by ring

variable (X Y)

theorem pairing_eq_sum_rows_cols :
    X.pairing X D = ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 * (X.a p.1 * X.a p.1) ∧
      X.pairing Y D = ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 * (X.a p.1 * Y.a p.2) ∧
      Y.pairing Y D = ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 * (Y.a p.2 * Y.a p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pairing_eq_sum D (represents_rows X Y) (represents_rows X Y)]
    simp only [chainFun_rows]
  · rw [pairing_eq_sum D (represents_rows X Y) (represents_cols X Y)]
    simp only [chainFun_rows, chainFun_cols]
  · rw [pairing_eq_sum D (represents_cols X Y) (represents_cols X Y)]
    simp only [chainFun_cols]

theorem sqDist_nonneg : 0 ≤ X.sqDist Y D := by
  rw [sqDist_eq_sum (represents_rows X Y) (represents_cols X Y)]
  exact sum_nonneg fun p _ => mul_nonneg (pairMass_nonneg X Y D p.1 p.2) (sq_nonneg _)

variable {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)

private theorem sum_combFun_sq :
    ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 * combFun X Y α β p ^ 2 =
      α ^ 2 * X.pairing X D + 2 * α * β * X.pairing Y D + β ^ 2 * Y.pairing Y D := by
  obtain ⟨h1, h2, h3⟩ := pairing_eq_sum_rows_cols (D := D) X Y
  rw [h1, h2, h3, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by rw [combFun]; ring

theorem pairing_comb_self :
    (comb X Y hα hβ).pairing (comb X Y hα hβ) D =
      α ^ 2 * X.pairing X D + 2 * α * β * X.pairing Y D + β ^ 2 * Y.pairing Y D := by
  rw [pairing_eq_sum D (represents_comb X Y hα hβ) (represents_comb X Y hα hβ), ← sum_combFun_sq]
  exact sum_congr rfl fun p _ => by rw [chainFun_comb]; ring

/-- The comparison of a third flag with a grid combination. -/
theorem sqDist_comb_le (Q : Flag K J) :
    Q.sqDist (comb X Y hα hβ) D ≤ Q.pairing Q D + α ^ 2 * X.pairing X D +
      2 * α * β * X.pairing Y D + β ^ 2 * Y.pairing Y D - 2 * α * Q.pairing X D -
        2 * β * Q.pairing Y D := by
  have h := pairing_comb_ge (D := D) X Y hα hβ Q
  rw [sqDist, pairing_comb_self]
  linarith

/-- **The CAT(0) comparison** [OpenAI2026HamiltonianPermanent, Proposition 9.3]: for
`H_t = (1 - t) F + t G` and every flag `Q`,
`d(Q, H_t)² ≤ (1 - t) d(Q, F)² + t d(Q, G)² - t (1 - t) d(F, G)²`. -/
theorem sqDist_comb_le_cn (Q : Flag K J) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Q.sqDist (comb X Y (sub_nonneg.mpr ht1) ht0) D ≤
      (1 - t) * Q.sqDist X D + t * Q.sqDist Y D - t * (1 - t) * X.sqDist Y D := by
  refine (sqDist_comb_le (D := D) X Y (sub_nonneg.mpr ht1) ht0 Q).trans (le_of_eq ?_)
  simp only [sqDist]
  ring

/-- The squared distance between two grid combinations of the same flags. -/
theorem sqDist_comb_comb {α' β' : ℝ} (hα' : 0 ≤ α') (hβ' : 0 ≤ β') :
    (comb X Y hα hβ).sqDist (comb X Y hα' hβ') D =
      ∑ p : Fin X.n × Fin Y.n, X.pairMass Y D p.1 p.2 *
        ((α - α') * X.a p.1 + (β - β') * Y.a p.2) ^ 2 := by
  rw [sqDist_eq_sum (represents_comb X Y hα hβ) (represents_comb X Y hα' hβ')]
  exact sum_congr rfl fun p _ => by rw [chainFun_comb, chainFun_comb, combFun, combFun]; ring

/-- **Distances along the geodesic**: `d(H_s, H_t)² = (s - t)² d(F, G)²`. -/
theorem sqDist_comb_comb_line {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (comb X Y (sub_nonneg.mpr hs1) hs0).sqDist (comb X Y (sub_nonneg.mpr ht1) ht0) D =
      (s - t) ^ 2 * X.sqDist Y D := by
  rw [sqDist_comb_comb, sqDist_eq_sum (represents_rows X Y) (represents_cols X Y), mul_sum]
  exact sum_congr rfl fun p _ => by rw [chainFun_rows, chainFun_cols]; ring

/-- The geodesic starts at `F`: `d(F, H_t)² = t² d(F, G)²`. -/
theorem sqDist_comb_left {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    X.sqDist (comb X Y (sub_nonneg.mpr ht1) ht0) D = t ^ 2 * X.sqDist Y D := by
  rw [sqDist_eq_sum (represents_rows X Y) (represents_comb X Y _ _),
    sqDist_eq_sum (represents_rows X Y) (represents_cols X Y), mul_sum]
  exact sum_congr rfl fun p _ => by
    rw [chainFun_rows, chainFun_comb, chainFun_cols, combFun]; ring

/-- The geodesic ends at `G`: `d(H_t, G)² = (1 - t)² d(F, G)²`. -/
theorem sqDist_comb_right {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (comb X Y (sub_nonneg.mpr ht1) ht0).sqDist Y D = (1 - t) ^ 2 * X.sqDist Y D := by
  rw [sqDist_eq_sum (represents_comb X Y _ _) (represents_cols X Y),
    sqDist_eq_sum (represents_rows X Y) (represents_cols X Y), mul_sum]
  exact sum_congr rfl fun p _ => by
    rw [chainFun_rows, chainFun_comb, chainFun_cols, combFun]; ring

/-- **Positive dilation is a homothety.** -/
theorem sqDist_dilate {c : ℝ} (hc : 0 ≤ c) :
    (X.dilate hc).sqDist (Y.dilate hc) D = c ^ 2 * X.sqDist Y D := by
  simp only [sqDist, pairing_dilate_left, pairing_dilate_right]
  ring

/-! ### The triangle inequality -/

private theorem le_add_of_forall {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (1 - t) * d ^ 2 ≤ (1 - t) * x ^ 2 + t * y ^ 2) :
    d ≤ x + y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set a := x + ε / 2 with ha_def
  set b := y + ε / 2 with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hs : 0 < a + b := by positivity
  have h1 := h (a / (a + b)) (by positivity) (by rw [div_le_one hs]; linarith)
  have h1t : 1 - a / (a + b) = b / (a + b) := by
    field_simp
    ring
  rw [h1t] at h1
  have hle : b / (a + b) * x ^ 2 + a / (a + b) * y ^ 2 ≤
      b / (a + b) * a ^ 2 + a / (a + b) * b ^ 2 := by
    gcongr <;> linarith
  have heq : b / (a + b) * a ^ 2 + a / (a + b) * b ^ 2 = a * b := by
    field_simp
  have key := mul_le_mul_of_nonneg_right ((h1.trans hle).trans_eq heq) (sq_nonneg (a + b))
  rw [show a / (a + b) * (b / (a + b)) * d ^ 2 * (a + b) ^ 2 = a * b * d ^ 2 by
    field_simp] at key
  have h4 : d ^ 2 ≤ (a + b) ^ 2 := le_of_mul_le_mul_left key (by positivity)
  have h5 : d ≤ a + b := by nlinarith [h4]
  linarith

theorem sqrt_sqDist_triangle (F Q G : Flag K J) :
    √(F.sqDist G D) ≤ √(F.sqDist Q D) + √(Q.sqDist G D) := by
  refine le_add_of_forall (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    fun t ht0 ht1 => ?_
  rw [Real.sq_sqrt (sqDist_nonneg F G), Real.sq_sqrt (sqDist_nonneg F Q),
    Real.sq_sqrt (sqDist_nonneg Q G), sqDist_comm F Q]
  have h := sqDist_comb_le_cn (D := D) F G Q ht0 ht1
  have h0 := sqDist_nonneg (D := D) Q (comb F G (sub_nonneg.mpr ht1) ht0)
  linarith

end Flag

/-- Finite flags with distance given by the pair weights of a dimension calculus `D`. -/
structure FlagSpace (K J : Type*) [Field K] (D : DimCalculus K J) where
  /-- The underlying flag. -/
  toFlag : Flag K J

namespace FlagSpace

variable (D : DimCalculus K J)

/-- The pseudometric induced by the pair weights. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (FlagSpace K J D) where
  dist F G := √(F.toFlag.sqDist G.toFlag D)
  dist_self F := by simp [Flag.sqDist_self]
  dist_comm F G := by rw [Flag.sqDist_comm]
  dist_triangle F Q G := Flag.sqrt_sqDist_triangle F.toFlag Q.toFlag G.toFlag

variable {D}

theorem dist_def (F G : FlagSpace K J D) : dist F G = √(F.toFlag.sqDist G.toFlag D) := rfl

end FlagSpace

namespace Flag

variable {D : DimCalculus K J}

/-! ### Insertion -/

variable (x y z w : Flag K J)

/-- Insertion `x ⊕ y = x + y`, the grid combination with both weights `1`. -/
@[expose] noncomputable def ins : Flag K J := comb x y zero_le_one zero_le_one

/-- The comparison of two insertions. -/
theorem sqDist_ins_ins_le :
    (ins x z).sqDist (ins y w) D ≤ x.sqDist y D + z.sqDist w D +
      2 * (x.pairing z D + y.pairing w D - x.pairing w D - y.pairing z D) := by
  have h1 := sqDist_comb_le (D := D) x z zero_le_one zero_le_one (ins y w)
  have h2 := pairing_comb_ge (D := D) y w zero_le_one zero_le_one x
  have h3 := pairing_comb_ge (D := D) y w zero_le_one zero_le_one z
  have h4 := pairing_comb_self (D := D) y w zero_le_one zero_le_one
  have c1 := pairing_comm (D := D) (ins y w) x
  have c2 := pairing_comm (D := D) (ins y w) z
  have c3 := pairing_comm (D := D) z y
  have c4 := sqDist_comm (D := D) (ins x z) (ins y w)
  unfold ins at *
  simp only [sqDist, one_pow, one_mul, mul_one] at *
  linarith

/-- **Insertion is `1`-Lipschitz in its first argument.** -/
theorem sqDist_ins_left_le : (ins x z).sqDist (ins y z) D ≤ x.sqDist y D := by
  have := sqDist_ins_ins_le (D := D) x y z z
  rw [sqDist_self] at this
  linarith

/-- **Insertion is `1`-Lipschitz in its second argument.** -/
theorem sqDist_ins_right_le : (ins x z).sqDist (ins x w) D ≤ z.sqDist w D := by
  have := sqDist_ins_ins_le (D := D) x x z w
  rw [sqDist_self] at this
  linarith

/-- **The squared norm of an insertion**: `‖x ⊕ y‖² = ‖x‖² + ‖y‖² + 2 ⟨x, y⟩`. -/
theorem sqDist_ins_zero :
    (ins x y).sqDist zeroFlag D =
      x.sqDist zeroFlag D + y.sqDist zeroFlag D + 2 * x.pairing y D := by
  rw [sqDist_zeroFlag, sqDist_zeroFlag, sqDist_zeroFlag, ins, pairing_comb_self]
  ring

/-- Inserting into the zero flag does nothing, up to distance zero. -/
theorem sqDist_zeroFlag_ins : (ins zeroFlag x).sqDist x D = 0 := by
  rw [ins, sqDist_eq_sum (represents_comb _ _ _ _) (represents_cols zeroFlag x)]
  refine sum_eq_zero fun p _ => ?_
  rw [chainFun_comb, chainFun_cols, combFun]
  simp [zeroFlag]

/-! ### Pairing is Lipschitz -/

private theorem le_of_forall_pos_div {Δ A M : ℝ} (h : ∀ c : ℝ, 0 < c → Δ ≤ A + M / c) :
    Δ ≤ A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (|M| + 1) / ε := by positivity
  have h1 := h _ hc
  have h2 : M / ((|M| + 1) / ε) ≤ ε := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self M, abs_nonneg M]
  linarith

/-- One side of the Lipschitz bound, by the triangle inequality against `c z` for large `c`. -/
private theorem pairing_sub_le :
    y.pairing z D - x.pairing z D ≤ √(z.sqDist zeroFlag D) * √(x.sqDist y D) := by
  set d := √(x.sqDist y D)
  set Nx := √(x.sqDist zeroFlag D)
  set Ny := √(y.sqDist zeroFlag D)
  set Nz := √(z.sqDist zeroFlag D)
  refine le_of_forall_pos_div (M := (d * (Nx + Ny) + y.pairing y D - x.pairing x D) / 2)
    fun c hc => ?_
  have hc0 := hc.le
  set zc := z.dilate hc0
  set u := √(x.sqDist zc D)
  set v := √(y.sqDist zc D)
  have hu2 : u ^ 2 = x.pairing x D + c ^ 2 * z.pairing z D - 2 * c * x.pairing z D := by
    rw [Real.sq_sqrt (sqDist_nonneg _ _), sqDist, pairing_dilate_left, pairing_dilate_right,
      pairing_dilate_right]
    ring
  have hv2 : v ^ 2 = y.pairing y D + c ^ 2 * z.pairing z D - 2 * c * y.pairing z D := by
    rw [Real.sq_sqrt (sqDist_nonneg _ _), sqDist, pairing_dilate_left, pairing_dilate_right,
      pairing_dilate_right]
    ring
  have hzc : √(zeroFlag.sqDist zc D) = c * Nz := by
    rw [sqDist_comm, sqDist_zeroFlag, pairing_dilate_left, pairing_dilate_right, ← mul_assoc,
      ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0, ← sqDist_zeroFlag]
  have huv : u ≤ d + v := sqrt_sqDist_triangle x y zc
  have hu : u ≤ Nx + c * Nz := (sqrt_sqDist_triangle x zeroFlag zc).trans_eq (by rw [hzc])
  have hv : v ≤ Ny + c * Nz := (sqrt_sqDist_triangle y zeroFlag zc).trans_eq (by rw [hzc])
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hmain : u ^ 2 - v ^ 2 ≤ d * (Nx + Ny + 2 * c * Nz) := by nlinarith
  rw [hu2, hv2] at hmain
  have key : (y.pairing z D - x.pairing z D - Nz * d) * (2 * c) ≤
      d * (Nx + Ny) + y.pairing y D - x.pairing x D := by nlinarith [hmain]
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mpr key
  rw [div_div]
  linarith

/-- **Pairing with a fixed flag is Lipschitz** with constant its norm
[OpenAI2026HamiltonianPermanent, Proposition 9.3]. -/
theorem abs_pairing_sub_le :
    |x.pairing z D - y.pairing z D| ≤ √(z.sqDist zeroFlag D) * √(x.sqDist y D) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, pairing_sub_le x y z⟩
  have := pairing_sub_le (D := D) y x z
  rwa [sqDist_comm y x] at this

end Flag

end Cslib.SubspaceExpr
