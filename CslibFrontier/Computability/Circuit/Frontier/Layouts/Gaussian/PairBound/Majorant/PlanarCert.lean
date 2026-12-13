/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.Box
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.PlanarModels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of planar certificate stages 4–5 and `chkPlanar_sound`

This module completes the planar leaf verifier soundness proof by combining the stage 1–3 and
exterior/interior model bounds from `PlanarModels.lean` with:

* Stage 4 (`planarStage4_sound`): weighted AM-GM elimination of `√(K00 * K11)` and bilinear
  midpoint expansion of the rational residual contribution `(ck0 * K00 + ck1 * K11) / (4 * π * √D)`.
* Stage 5 (`planarStage5_sound`): Schur Lagrange penalties, quadratic Taylor expansions of the six
  `arccos` majorants around box midpoints, and six independent one-dimensional quadratic maxima via
  `bound1dIv_sound`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.chkPlanar_sound`: any box accepted by
  `Cert.chkPlanar` satisfies `BoxValid`.

## Implementation notes

The scalar inputs to the bilinear midpoint expansion are bundled in `RectExpandCtx`, avoiding
`let`-bindings in the statement of `planarStage4_rect_expand`. The two symmetric per-endpoint
remainder bounds (`stage4_endpoint_rem`) and the six quadratic `arccos` Taylor bounds
(`quad_taylor_le`) are factored as private lemmas shared across their call sites.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Stage 4: weighted AM-GM and bilinear midpoint expansion -/

private structure PlanarS4Valid (u : Fin 4 → E) (b : Cert.BoxI)
    (s3 : Cert.PlanarS3) (md : Cert.PlanarModel) (s4 : Cert.PlanarS4) : Prop where
  hm : ∃ ck0 ck1 rectM_r cD_r cSKK_r invM_r gM_r cEx_sl1 cEx_sl2 cEx_curv bK0_sl bK1_sl W : ℝ,
    MemI ck0 s4.ck0 ∧ MemI ck1 s4.ck1 ∧
    MemI rectM_r s4.rectM ∧ MemI cD_r s4.cD ∧
    MemI invM_r s3.invM ∧ MemI gM_r s3.gM ∧
    MemI bK0_sl md.bK0Sl ∧ MemI bK1_sl md.bK1Sl ∧
    MemI cEx_sl1 md.cExSl1 ∧ MemI cEx_sl2 md.cExSl2 ∧
    MemI cEx_curv md.cExCurv ∧
    MemI cSKK_r s4.cSKKHi ∧ MemI W s4.cSKKIv ∧
    pairCost u 0 ≤
      planarAngleSum u +
      rectM_r + valI s4.remBilin +
      (-((ck0 * invM_r + (ck0 * (boxMid b.o10 b.o11) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.b0 b.b1) / 2) / 2)) * (pairSab u - boxMid b.a0 b.a1) +
      (-((ck1 * invM_r + (ck1 * (boxMid b.o20 b.o21) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.a0 b.a1) / 2) / 2)) * (pairScd u - boxMid b.b0 b.b1) +
      (-(2 * (cD_r * boxMid b.r0 b.r1))) * (pairRb u - boxMid b.r0 b.r1) -
      cD_r * (pairRb u - boxMid b.r0 b.r1) ^ 2 +
      (-(2 * (ck0 * (boxMid b.o10 b.o11 * (((1 + boxMid b.a0 b.a1) / 2) * gM_r)))) /
          (4 * π) + (bK1_sl + cEx_sl1 * W)) * (pairO1 u - boxMid b.o10 b.o11) +
      (-(2 * (ck1 * (boxMid b.o20 b.o21 * (((1 + boxMid b.b0 b.b1) / 2) * gM_r)))) /
          (4 * π) + (bK0_sl + cEx_sl2 * W)) * (pairO2 u - boxMid b.o20 b.o21) +
      cEx_curv * cSKK_r *
        ((pairO1 u - boxMid b.o10 b.o11) ^ 2 + (pairO2 u - boxMid b.o20 b.o21) ^ 2)

private noncomputable abbrev stage4Rem (δ cInv dD P f g gM Q q : ℝ) : ℝ :=
  (-δ / 2) * (-cInv * dD) + -(P - f) * (g - gM) + -(Q - q) * (δ / 2) * gM

/-- One endpoint's second-order remainder in `planarStage4_sound`, bounded term by term. -/
private theorem remainder_le {δ c e P f g gM Q q dHi dL fVar gVar qVar : ℝ}
    (hδ : |δ| ≤ dHi) (he : |c * e| ≤ dL) (hP : |P - f| ≤ fVar) (hg : |g - gM| ≤ gVar)
    (hQ : |Q - q| ≤ qVar) (hgM : 0 ≤ gM) :
    stage4Rem δ c e P f g gM Q q ≤
      dHi / 2 * dL + (fVar * gVar + (dHi / 2 * qVar) * gM) := by
  have hδ2 : |δ| / 2 ≤ dHi / 2 := div_le_div_of_nonneg_right hδ zero_le_two
  have hd2 : 0 ≤ dHi / 2 := (div_nonneg (abs_nonneg δ) zero_le_two).trans hδ2
  have t1 : (-δ / 2) * (-c * e) ≤ dHi / 2 * dL := calc
    (-δ / 2) * (-c * e) = δ / 2 * (c * e) := by ring
    _ ≤ |δ / 2 * (c * e)| := le_abs_self _
    _ = |δ| / 2 * |c * e| := by rw [abs_mul, abs_div, abs_two]
    _ ≤ dHi / 2 * dL := mul_le_mul hδ2 he (abs_nonneg _) hd2
  have t2 : -(P - f) * (g - gM) ≤ fVar * gVar := calc
    _ ≤ |-(P - f) * (g - gM)| := le_abs_self _
    _ = |P - f| * |g - gM| := by rw [abs_mul, abs_neg]
    _ ≤ fVar * gVar := mul_le_mul hP hg (abs_nonneg _) ((abs_nonneg _).trans hP)
  have t3 : -(Q - q) * (δ / 2) ≤ dHi / 2 * qVar := calc
    _ ≤ |-(Q - q) * (δ / 2)| := le_abs_self _
    _ = |δ| / 2 * |Q - q| := by rw [abs_mul, abs_neg, abs_div, abs_two, mul_comm]
    _ ≤ dHi / 2 * qVar := mul_le_mul hδ2 hQ (abs_nonneg _) hd2
  dsimp only [stage4Rem]
  linarith only [t1, t2, mul_le_mul_of_nonneg_right t3 hgM]

/-- Scalar context for the bilinear midpoint expansion in `planarStage4_rect_expand`. -/
private structure RectExpandCtx where
  ck0 : ℝ
  ck1 : ℝ
  a_m : ℝ
  b_m : ℝ
  r_m : ℝ
  o1_m : ℝ
  o2_m : ℝ
  sab : ℝ
  scd : ℝ
  rb : ℝ
  o1 : ℝ
  o2 : ℝ
  invM_r : ℝ
  cInv_r : ℝ
  gM_r : ℝ
  gSl_r : ℝ

private noncomputable abbrev RectExpandCtx.vx_m (c : RectExpandCtx) : ℝ := (1 + c.a_m) / 2
private noncomputable abbrev RectExpandCtx.vy_m (c : RectExpandCtx) : ℝ := (1 + c.b_m) / 2
private noncomputable abbrev RectExpandCtx.D (c : RectExpandCtx) : ℝ :=
  (1 + c.sab) / 2 * ((1 + c.scd) / 2) - c.rb ^ 2
private noncomputable abbrev RectExpandCtx.D_m (c : RectExpandCtx) : ℝ :=
  c.vx_m * c.vy_m - c.r_m ^ 2
private noncomputable abbrev RectExpandCtx.N (c : RectExpandCtx) : ℝ :=
  c.ck0 * ((1 - c.sab) / 2) + c.ck1 * ((1 - c.scd) / 2)
private noncomputable abbrev RectExpandCtx.F (c : RectExpandCtx) : ℝ :=
  c.ck0 * (c.o1 ^ 2 * ((1 + c.sab) / 2)) + c.ck1 * (c.o2 ^ 2 * ((1 + c.scd) / 2))
private noncomputable abbrev RectExpandCtx.N_m (c : RectExpandCtx) : ℝ :=
  c.ck0 * ((1 - c.a_m) / 2) + c.ck1 * ((1 - c.b_m) / 2)
private noncomputable abbrev RectExpandCtx.F_m (c : RectExpandCtx) : ℝ :=
  c.ck0 * (c.o1_m ^ 2 * c.vx_m) + c.ck1 * (c.o2_m ^ 2 * c.vy_m)
private noncomputable abbrev RectExpandCtx.rectM (c : RectExpandCtx) : ℝ :=
  (c.N_m * c.invM_r - c.F_m * c.gM_r) / (4 * π)
private noncomputable abbrev RectExpandCtx.cD (c : RectExpandCtx) : ℝ :=
  (c.F_m * c.gSl_r - c.N_m * c.cInv_r) / (4 * π)

private theorem planarStage4_rect_expand (c : RectExpandCtx) {rem0 rem1 vRemD vRemB : ℝ}
    (hck0_nn : 0 ≤ c.ck0) (hck1_nn : 0 ≤ c.ck1)
    (hN_nn : 0 ≤ c.N) (hFm_nn : 0 ≤ c.F_m) (hgM_nn : 0 ≤ c.gM_r)
    (hvxM_nn : 0 ≤ c.vx_m) (hvyM_nn : 0 ≤ c.vy_m)
    (hsec_ineq : 1 / √c.D ≤ c.invM_r - c.cInv_r * (c.D - c.D_m))
    (htan_ineq : c.gM_r - c.gSl_r * (c.D - c.D_m) ≤ 1 / (c.D * √c.D))
    (hrem0 : stage4Rem (c.sab - c.a_m) c.cInv_r (c.D - c.D_m)
      (c.o1 ^ 2 * ((1 + c.sab) / 2)) (c.o1_m ^ 2 * c.vx_m)
      (1 / (c.D * √c.D)) c.gM_r (c.o1 ^ 2) (c.o1_m ^ 2) ≤ rem0)
    (hrem1 : stage4Rem (c.scd - c.b_m) c.cInv_r (c.D - c.D_m)
      (c.o2 ^ 2 * ((1 + c.scd) / 2)) (c.o2_m ^ 2 * c.vy_m)
      (1 / (c.D * √c.D)) c.gM_r (c.o2 ^ 2) (c.o2_m ^ 2) ≤ rem1)
    (hremDiv : (c.ck0 * rem0 + c.ck1 * rem1) / (4 * π) ≤ vRemD)
    (hcD_bilin : c.cD * ((c.sab - c.a_m) * (c.scd - c.b_m) / 4) ≤ vRemB) :
    (c.N * (1 / √c.D) - c.F * (1 / (c.D * √c.D))) / (4 * π) ≤
      c.rectM +
      (-((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vy_m / 2)) * (c.sab - c.a_m) +
      (-((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vx_m / 2)) * (c.scd - c.b_m) +
      (-(2 * (c.cD * c.r_m))) * (c.rb - c.r_m) - c.cD * (c.rb - c.r_m) ^ 2 +
      (-(2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) / (4 * π)) * (c.o1 - c.o1_m) +
      (-(2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) / (4 * π)) * (c.o2 - c.o2_m) +
      vRemD + vRemB := by
  set δ_a := c.sab - c.a_m
  set δ_b := c.scd - c.b_m
  set δ_r := c.rb - c.r_m
  set δ_1 := c.o1 - c.o1_m
  set δ_2 := c.o2 - c.o2_m
  set R0 := stage4Rem δ_a c.cInv_r (c.D - c.D_m) (c.o1 ^ 2 * ((1 + c.sab) / 2))
    (c.o1_m ^ 2 * c.vx_m) (1 / (c.D * √c.D)) c.gM_r (c.o1 ^ 2) (c.o1_m ^ 2)
  set R1 := stage4Rem δ_b c.cInv_r (c.D - c.D_m) (c.o2 ^ 2 * ((1 + c.scd) / 2))
    (c.o2_m ^ 2 * c.vy_m) (1 / (c.D * √c.D)) c.gM_r (c.o2 ^ 2) (c.o2_m ^ 2)
  have hD_diff : c.D - c.D_m =
      c.vy_m / 2 * δ_a + c.vx_m / 2 * δ_b - 2 * (c.r_m * δ_r) - δ_r ^ 2 + δ_a * δ_b / 4 := by
    dsimp only [RectExpandCtx.D, RectExpandCtx.D_m, RectExpandCtx.vx_m, RectExpandCtx.vy_m,
      δ_a, δ_b, δ_r]
    ring
  have hN_le : c.N * (1 / √c.D) ≤ c.N * (c.invM_r - c.cInv_r * (c.D - c.D_m)) :=
    mul_le_mul_of_nonneg_left hsec_ineq hN_nn
  have hFm_le : -c.F_m * (1 / (c.D * √c.D)) ≤ -c.F_m * (c.gM_r - c.gSl_r * (c.D - c.D_m)) := by
    have h : c.F_m * (c.gM_r - c.gSl_r * (c.D - c.D_m)) ≤ c.F_m * (1 / (c.D * √c.D)) :=
      mul_le_mul_of_nonneg_left htan_ineq hFm_nn
    linarith only [h]
  have hdrop1 : 0 ≤ c.ck0 * c.vx_m * c.gM_r * δ_1 ^ 2 := by positivity
  have hdrop2 : 0 ≤ c.ck1 * c.vy_m * c.gM_r * δ_2 ^ 2 := by positivity
  have hid : c.N * (c.invM_r - c.cInv_r * (c.D - c.D_m)) +
      (-c.F_m * (c.gM_r - c.gSl_r * (c.D - c.D_m)) - (c.F - c.F_m) * c.gM_r -
        (c.F - c.F_m) * (1 / (c.D * √c.D) - c.gM_r)) =
      (c.N_m * c.invM_r - c.F_m * c.gM_r) + (c.F_m * c.gSl_r - c.N_m * c.cInv_r) * (c.D - c.D_m) -
      ((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) * δ_a -
      ((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) * δ_b -
      (2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) * δ_1 -
      (2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) * δ_2 -
      c.ck0 * c.vx_m * c.gM_r * δ_1 ^ 2 - c.ck1 * c.vy_m * c.gM_r * δ_2 ^ 2 +
      (c.ck0 * R0 + c.ck1 * R1) := by
    dsimp only [R0, R1, stage4Rem, δ_a, δ_b, δ_1, δ_2]
    dsimp only [RectExpandCtx.N, RectExpandCtx.N_m, RectExpandCtx.F, RectExpandCtx.F_m]
    dsimp only [RectExpandCtx.vx_m, RectExpandCtx.vy_m]
    ring
  have hrem_div : (c.ck0 * R0 + c.ck1 * R1) / (4 * π) ≤ vRemD :=
    (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hrem0 hck0_nn)
        (mul_le_mul_of_nonneg_left hrem1 hck1_nn)) (by positivity)).trans hremDiv
  have hF_split : -c.F * (1 / (c.D * √c.D)) =
      -c.F_m * (1 / (c.D * √c.D)) - (c.F - c.F_m) * c.gM_r -
      (c.F - c.F_m) * (1 / (c.D * √c.D) - c.gM_r) := by
    ring
  have hdiv_step := div_le_div_of_nonneg_right
    (show c.N * (1 / √c.D) - c.F * (1 / (c.D * √c.D)) ≤
        (c.N_m * c.invM_r - c.F_m * c.gM_r) +
          (c.F_m * c.gSl_r - c.N_m * c.cInv_r) * (c.D - c.D_m) -
        ((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) * δ_a -
        ((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) * δ_b -
        (2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) * δ_1 -
        (2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) * δ_2 + (c.ck0 * R0 + c.ck1 * R1) by
      linarith only [hN_le, hFm_le, hF_split, hid, hdrop1, hdrop2])
    (by positivity : 0 ≤ 4 * π)
  have hrew_div : ((c.N_m * c.invM_r - c.F_m * c.gM_r) +
        (c.F_m * c.gSl_r - c.N_m * c.cInv_r) * (c.D - c.D_m) -
      ((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) * δ_a -
      ((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) * δ_b -
      (2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) * δ_1 -
      (2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) * δ_2 + (c.ck0 * R0 + c.ck1 * R1)) / (4 * π) =
      c.rectM +
      (-((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vy_m / 2)) * δ_a +
      (-((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vx_m / 2)) * δ_b +
      (-(2 * (c.cD * c.r_m))) * δ_r - c.cD * δ_r ^ 2 +
      (-(2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) / (4 * π)) * δ_1 +
      (-(2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) / (4 * π)) * δ_2 +
      c.cD * (δ_a * δ_b / 4) + (c.ck0 * R0 + c.ck1 * R1) / (4 * π) := by
    rw [hD_diff]
    dsimp only [RectExpandCtx.rectM, RectExpandCtx.cD]
    ring
  linarith only [hdiv_step, hrew_div, hrem_div, hcD_bilin]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Interval enclosure of one endpoint's second-order remainder `stage4Rem` (reused for both
endpoints `0` and `1` in `planarStage4_sound`). -/
private theorem stage4_endpoint_rem {u : Fin 4 → E} {b : Cert.BoxI} {s3 : Cert.PlanarS3}
    {cInv_r gM_r s s_m o o_m v v_m : ℝ} {dHi : Int} {oIv oMIv vIv fMIv : Cert.Ival}
    (hdLMax_le : |cInv_r * (pairD u - boxMidD b)| ≤ valI s3.dLMax)
    (hgVar_le : |1 / (pairD u * √(pairD u)) - gM_r| ≤ valI s3.gVarMax)
    (hgM_nn : 0 ≤ gM_r) (hgM_m : MemI gM_r s3.gM)
    (hδ : |s - s_m| ≤ valI dHi) (ho : MemI o oIv) (hoM : MemI o_m oMIv)
    (hv : MemI v vIv) (hfM : MemI (o_m ^ 2 * v_m) fMIv) :
    ∃ r : ℝ,
      MemI r (Cert.ivAdd
        (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2) (Cert.ivConst s3.dLMax))
        (Cert.ivAdd
          (Cert.ivMul (Cert.ivConst (Cert.ivAbs (Cert.ivSub (Cert.ivMul (Cert.ivSq oIv) vIv)
            fMIv)).hi) (Cert.ivConst s3.gVarMax))
          (Cert.ivMul (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2)
            (Cert.ivConst (Cert.ivAbs (Cert.ivSub (Cert.ivSq oIv) (Cert.ivSq oMIv))).hi))
            s3.gM))) ∧
      stage4Rem (s - s_m) cInv_r (pairD u - boxMidD b)
        (o ^ 2 * v) (o_m ^ 2 * v_m) (1 / (pairD u * √(pairD u))) gM_r (o ^ 2) (o_m ^ 2) ≤ r := by
  have hfVar : |o ^ 2 * v - o_m ^ 2 * v_m| ≤
      valI (Cert.ivAbs (Cert.ivSub (Cert.ivMul (Cert.ivSq oIv) vIv) fMIv)).hi :=
    (by memI_auto : MemI _ _).le_hi
  have hoSqVar : |o ^ 2 - o_m ^ 2| ≤
      valI (Cert.ivAbs (Cert.ivSub (Cert.ivSq oIv) (Cert.ivSq oMIv))).hi :=
    (by memI_auto : MemI _ _).le_hi
  exact ⟨_, by memI_auto, remainder_le hδ hdLMax_le hfVar hgVar_le hoSqVar hgM_nn⟩

omit [BorelSpace E] in
private theorem planarStage4_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs4 : Cert.planarStage4 b st s1 s3 md = some s4)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hvmd : PlanarModelValid u b st md) :
    PlanarS4Valid u b s3 md s4 := by
  -- Step 1: Unpack `planarStage4`, `planarStage4a`, and the stage-3/model witnesses.
  unfold Cert.planarStage4 at hs4
  split at hs4
  · cases hs4
  rename_i s4a hs4a
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hs4
  subst hs4
  rcases s4a with ⟨invRxyIv, ck0Iv, ck1Iv, f1MIv, f2MIv, rectMIv, cDIv⟩
  unfold Cert.planarStage4a at hs4a
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS4a.mk.injEq] at hs4a
  obtain ⟨hinvRxyIv, hck0Iv, hck1Iv, hf1MIv, hf2MIv, hrectMIv, hcDIv⟩ := hs4a
  obtain ⟨cInv_r, invM_r, gM_r, gSl_r, hcInv_nn, hcInv_m, hinvM_m, hgM_nn, hgM_m, hgSl_m,
    hsec_ineq, hdLMax_le, htan_ineq, hgVar_le⟩ := hv3.hsec
  obtain ⟨bK0_m, bK1_m, bK0_sl, bK1_sl, cEx_sl1, cEx_sl2, cEx_curv,
    hbK0_nn, hbK0_m, hbK1_nn, hbK1_m, hcExM_nn,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_nn, hcEx_curv_m, hpc_md⟩ :=
    hvmd.hm
  set a_m := boxMid b.a0 b.a1
  set b_m := boxMid b.b0 b.b1
  set r_m := boxMid b.r0 b.r1
  set o1_m := boxMid b.o10 b.o11
  set o2_m := boxMid b.o20 b.o21
  set δ_a := pairSab u - a_m
  set δ_b := pairScd u - b_m
  set δ_r := pairRb u - r_m
  set δ_1 := pairO1 u - o1_m
  set δ_2 := pairO2 u - o2_m
  set vx_m := (1 + a_m) / 2
  set vy_m := (1 + b_m) / 2
  set W := planarWeight u st
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have hsD : 0 < √(pairD u) := sqrt_pos.mpr hv1.hD_pos
  -- Step 2: Weighted AM-GM on `√(K00 * K11)` to obtain `ck0`, `ck1`, and `cSKK_i`.
  have hinvRxy_m : MemI (valI invRxyIv.hi) invRxyIv := hinvRxyIv ▸ memI_const _
  have hinvRxy_hi : (Cert.ivDivPos (Cert.ivConst Cert.certScale) (Cert.ivConst st.rxy)).hi =
      invRxyIv.hi := by
    simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hinvRxyIv
  have hinvRxy_ge : 1 / valI st.rxy ≤ valI invRxyIv.hi :=
    hinvRxy_hi ▸ (by memI_auto [hv1.hrxy_i] : MemI (1 / valI st.rxy) _).le_hi
  have hinvRxy_nn : 0 ≤ valI invRxyIv.hi :=
    (div_nonneg zero_le_one hv1.hrxy.le).trans hinvRxy_ge
  have hamgm_KK : √(pairK00 u * pairK11 u) ≤
      (valI st.rxy * pairK00 u + valI invRxyIv.hi * pairK11 u) / 2 := by
    have hprod : 1 ≤ valI st.rxy * valI invRxyIv.hi := by
      simpa only [mul_one_div_cancel hv1.hrxy.ne'] using
        mul_le_mul_of_nonneg_left hinvRxy_ge hv1.hrxy.le
    have h1 : √(pairK00 u * pairK11 u) ≤
        √(valI st.rxy * pairK00 u) * √(valI invRxyIv.hi * pairK11 u) := by
      rw [← sqrt_mul (mul_nonneg hv1.hrxy.le hK00_nn)]
      exact sqrt_le_sqrt (by nlinarith only [hprod, mul_nonneg hK00_nn hK11_nn])
    have h2 := two_mul_le_add_sq (√(valI st.rxy * pairK00 u)) (√(valI invRxyIv.hi * pairK11 u))
    rw [sq_sqrt (mul_nonneg hv1.hrxy.le hK00_nn), sq_sqrt (mul_nonneg hinvRxy_nn hK11_nn)] at h2
    linarith only [h1, h2]
  set cExP_i := (Cert.ivMul (Cert.ivConst md.cExM.hi) (Cert.ivConst st.expectation.upper)).hi
  have hcExP_ge : valI md.cExM.hi * valI st.expectation.upper ≤ valI cExP_i :=
    (memI_mul (memI_const md.cExM.hi) (memI_const st.expectation.upper)).le_hi
  have hcExP_nn : 0 ≤ valI cExP_i := (mul_nonneg hcExM_nn hv1.hcex).trans hcExP_ge
  have hck0_m : MemI (valI ck0Iv.hi) ck0Iv := hck0Iv ▸ memI_const _
  have hck1_m : MemI (valI ck1Iv.hi) ck1Iv := hck1Iv ▸ memI_const _
  have hck0_hi : (Cert.ivAdd md.bK0M
      (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i) (Cert.ivConst st.rxy)) 2)).hi =
      ck0Iv.hi := by
    simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hck0Iv
  have hck1_hi : (Cert.ivAdd md.bK1M
      (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i) invRxyIv) 2)).hi =
      ck1Iv.hi := by
    have h : (Cert.ivAdd md.bK1M
        (Cert.ivDivInt (Cert.ivMul (Cert.ivConst cExP_i)
          (Cert.ivConst (Cert.ivDivPos (Cert.ivConst Cert.certScale)
            (Cert.ivConst st.rxy)).hi)) 2)).hi = ck1Iv.hi := by
      simpa only [Cert.ivConst] using congrArg Cert.Ival.hi hck1Iv
    rwa [hinvRxyIv] at h
  have hck0_ge : bK0_m + valI cExP_i * valI st.rxy / 2 ≤ valI ck0Iv.hi :=
    hck0_hi ▸ (by memI_auto : MemI (bK0_m + valI cExP_i * valI st.rxy / 2) _).le_hi
  have hck1_ge : bK1_m + valI cExP_i * valI invRxyIv.hi / 2 ≤ valI ck1Iv.hi :=
    hck1_hi ▸ (by memI_auto : MemI (bK1_m + valI cExP_i * valI invRxyIv.hi / 2) _).le_hi
  have hck0_nn : 0 ≤ valI ck0Iv.hi :=
    (add_nonneg hbK0_nn (div_nonneg (mul_nonneg hcExP_nn hv1.hrxy.le) zero_le_two)).trans hck0_ge
  have hck1_nn : 0 ≤ valI ck1Iv.hi :=
    (add_nonneg hbK1_nn (div_nonneg (mul_nonneg hcExP_nn hinvRxy_nn) zero_le_two)).trans hck1_ge
  have hck_comb : bK0_m * pairK00 u + bK1_m * pairK11 u +
      valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) ≤
      valI ck0Iv.hi * pairK00 u + valI ck1Iv.hi * pairK11 u := by
    have h1 : valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) ≤
        valI cExP_i * ((valI st.rxy * pairK00 u + valI invRxyIv.hi * pairK11 u) / 2) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hcExP_ge (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hamgm_KK hcExP_nn)
    linarith only [h1, mul_le_mul_of_nonneg_right hck0_ge hK00_nn,
      mul_le_mul_of_nonneg_right hck1_ge hK11_nn]
  -- Enclosure of `W` in `⟨0, cSKK_i⟩`:
  set sKKHi_i := (Cert.ivDivInt (Cert.ivAdd
    (Cert.ivMul (Cert.ivConst st.rxy) (Cert.ivConst s1.k00.hi))
    (Cert.ivMul invRxyIv (Cert.ivConst s1.k11.hi))) 2).hi
  have hsKK_ge : √(pairK00 u * pairK11 u) ≤ valI sKKHi_i :=
    hamgm_KK.trans ((div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hv1.hk00_m.le_hi hv1.hrxy.le)
        (mul_le_mul_of_nonneg_left hv1.hk11_m.le_hi hinvRxy_nn)) zero_le_two).trans
      (by memI_auto : MemI ((valI st.rxy * valI s1.k00.hi +
        valI invRxyIv.hi * valI s1.k11.hi) / 2) _).le_hi)
  set cSKK_i := (Cert.ivDivPos
    (Cert.ivMul (Cert.ivConst st.expectation.upper) (Cert.ivConst sKKHi_i))
    (Cert.ivMul Cert.ivFourPi (Cert.ivConst st.slo))).hi
  have hW_mem : MemI W ⟨0, cSKK_i⟩ := by
    refine ⟨valI_zero.symm ▸ div_nonneg (mul_nonneg hv1.hcex (sqrt_nonneg _)) (by positivity), ?_⟩
    refine (div_le_div₀ (mul_nonneg hv1.hcex ((sqrt_nonneg _).trans hsKK_ge))
      (mul_le_mul_of_nonneg_left hsKK_ge hv1.hcex)
      (mul_pos (mul_pos zero_lt_four pi_pos) hv1.hslo)
      (mul_le_mul_of_nonneg_left hv1.hslo_sD (by positivity))).trans ?_
    dsimp only [cSKK_i]
    exact (by memI_auto [four_pi_mul_const_lo_pos hv1.hslo_i] :
      MemI (valI st.expectation.upper * valI sKKHi_i / (4 * π * valI st.slo)) _).le_hi
  -- Step 3: Bilinear expansion of `(ck0 * K00 + ck1 * K11) / (4 * π * √D)` around the box midpoint.
  let ctx : RectExpandCtx :=
    ⟨valI ck0Iv.hi, valI ck1Iv.hi, a_m, b_m, r_m, o1_m, o2_m,
      pairSab u, pairScd u, pairRb u, pairO1 u, pairO2 u, invM_r, cInv_r, gM_r, gSl_r⟩
  have hf1M_m : MemI (o1_m ^ 2 * vx_m) f1MIv := hf1MIv ▸ by memI_auto [hv3.ho1M, hv3.hvxM]
  have hf2M_m : MemI (o2_m ^ 2 * vy_m) f2MIv := hf2MIv ▸ by memI_auto [hv3.ho2M, hv3.hvyM]
  have hrectM_m : MemI ctx.rectM rectMIv := hrectMIv ▸ by
    rw [hck0Iv, hck1Iv, hf1MIv, hf2MIv]
    memI_auto [hv3.haM, hv3.hbM]
  have hcD_m : MemI ctx.cD cDIv := hcDIv ▸ by
    rw [hck0Iv, hck1Iv, hf1MIv, hf2MIv]
    memI_auto [hv3.haM, hv3.hbM]
  have hvxM_nn := half_one_add_boxMid_nonneg hv1.ha0 hm.sab.lo_le_hi
  have hvyM_nn := half_one_add_boxMid_nonneg hv1.hb0 hm.scd.lo_le_hi
  have hFm_nn : 0 ≤ ctx.F_m :=
    add_nonneg (mul_nonneg hck0_nn (mul_nonneg (sq_nonneg _) hvxM_nn))
      (mul_nonneg hck1_nn (mul_nonneg (sq_nonneg _) hvyM_nn))
  have hN_nn : 0 ≤ ctx.N :=
    add_nonneg (mul_nonneg hck0_nn (by linarith only [pairSab_le_one hadm]))
      (mul_nonneg hck1_nn (by linarith only [pairScd_le_one hadm]))
  have hKK_eq : (ctx.ck0 * pairK00 u + ctx.ck1 * pairK11 u) / (4 * π * √(pairD u)) =
      (ctx.N * (1 / √ctx.D) - ctx.F * (1 / (ctx.D * √ctx.D))) / (4 * π) := by
    dsimp only [ctx, pairK00, pairK11, pairVx, pairVy, pairD]
    dsimp only [RectExpandCtx.N, RectExpandCtx.F, RectExpandCtx.D]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨r0, hrem0_m, hrem0_real⟩ := stage4_endpoint_rem hdLMax_le hgVar_le hgM_nn hgM_m
    hv3.hda.1 hm.o1 hv3.ho1M hv1.hvx_m hf1M_m
  obtain ⟨r1, hrem1_m, hrem1_real⟩ := stage4_endpoint_rem hdLMax_le hgVar_le hgM_nn hgM_m
    hv3.hdb.1 hm.o2 hv3.ho2M hv1.hvy_m hf2M_m
  have hbilin_m := memI_mul (memI_abs hcD_m)
    (memI_div_ofNat 4 (memI_mul (memI_const s3.daHi) (memI_const s3.dbHi)))
  have hremDiv_m := memI_divPos (memI_add (memI_mul hck0_m hrem0_m) (memI_mul hck1_m hrem1_m))
    memI_fourPi four_pi_lo_pos
  have hcD_bilin : ctx.cD * (δ_a * δ_b / 4) ≤ _ := (calc
    ctx.cD * (δ_a * δ_b / 4) ≤ |ctx.cD * (δ_a * δ_b / 4)| := le_abs_self _
    _ = |ctx.cD| * (|δ_a| * |δ_b| / 4) := by
      rw [abs_mul ctx.cD, abs_div (δ_a * δ_b), abs_mul δ_a,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ |ctx.cD| * ((valI s3.daHi * valI s3.dbHi) / 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul hv3.hda.1 hv3.hdb.1 (abs_nonneg _) ((abs_nonneg _).trans hv3.hda.1))
        (by norm_num)) (abs_nonneg _)).trans hbilin_m.le_hi
  have hrect_expand := planarStage4_rect_expand ctx hck0_nn hck1_nn hN_nn hFm_nn hgM_nn
    hvxM_nn hvyM_nn hsec_ineq htan_ineq hrem0_real hrem1_real hremDiv_m.le_hi hcD_bilin
  have hcurv_W : cEx_curv * W * (δ_1 ^ 2 + δ_2 ^ 2) ≤
      cEx_curv * valI cSKK_i * (δ_1 ^ 2 + δ_2 ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_mem.le_hi hcEx_curv_nn)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin12 : (-(2 * (ctx.ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π)) * δ_1 +
        (bK1_sl + cEx_sl1 * W) * δ_1 +
        (-(2 * (ctx.ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π)) * δ_2 +
        (bK0_sl + cEx_sl2 * W) * δ_2 =
      (-(2 * (ctx.ck0 * (o1_m * (vx_m * gM_r)))) / (4 * π) + (bK1_sl + cEx_sl1 * W)) * δ_1 +
        (-(2 * (ctx.ck1 * (o2_m * (vy_m * gM_r)))) / (4 * π) + (bK0_sl + cEx_sl2 * W)) * δ_2 := by
    ring
  have hrect_le :=
    (div_le_div_of_nonneg_right hck_comb (by positivity : 0 ≤ 4 * π * √(pairD u))).trans
      (hKK_eq.trans_le hrect_expand)
  refine ⟨⟨ctx.ck0, ctx.ck1, ctx.rectM, ctx.cD, valI cSKK_i, invM_r, gM_r, cEx_sl1, cEx_sl2,
    cEx_curv, bK0_sl, bK1_sl, W,
    hck0_m, hck1_m, hrectM_m, hcD_m, hinvM_m, hgM_m,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_m,
    memI_const cSKK_i, hW_mem, ?_⟩⟩
  rw [valI_add, valI_add, valI_add]
  dsimp only [ctx, RectExpandCtx.vx_m, RectExpandCtx.vy_m,
      W, vx_m, vy_m, δ_a, δ_b, δ_r, δ_1, δ_2, a_m, b_m, r_m, o1_m, o2_m]
    at hpc_md hrect_le hcurv_W hlin12 ⊢
  linarith only [hpc_md, hrect_le, hcurv_W, hlin12]

/-! ### Stage 5: Schur penalties, `arccos` Taylor expansions, and 6-coordinate maximization -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schurPenalty_nonneg {u : Fin 4 → E} {b : Cert.BoxI} {s3 : Cert.PlanarS3}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b) (hv3 : PlanarS3Valid u b s3)
    {sig : Int} (hsig : sig = 1 ∨ sig = -1) {lam : Int} (hlam_nn : 0 ≤ valI lam)
    (hsr_of_pos : 0 < lam → 0 ≤ Cert.calcSchurRhsHi b sig) :
    0 ≤ (if Cert.iblt 0 lam then
        valI (Cert.ivMul (Cert.ivConst lam)
          (Cert.ivAdd (Cert.ivSub (Cert.ivAdd (Cert.ivDivInt (Cert.ivAdd s3.aM s3.bM) 2)
            (Cert.ivAdd (Cert.ivDivInt (Cert.ivScaleInt 3 s3.rM) 7)
              (Cert.ivDivInt (Cert.ivScaleInt (sig * 16) s3.tM) 35)))
            (Cert.ivConst Cert.c2I))
            (Cert.ivConst (if Cert.iblt 0 lam then Cert.calcSchurRhsHi b sig else 0)))).hi
        else 0) +
      valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
        (pairScd u - boxMid b.b0 b.b1) / 2 +
        3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
        (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
  by_cases hl : Cert.iblt 0 lam = true
  · rw [ite_eq_left hl, ite_eq_left hl]
    have hmul := mul_nonneg hlam_nn
      (calcSchurRhsHi_sound hadm hm hsig (hsr_of_pos ((iblt_iff 0 lam).mp hl)))
    have hsplit : valI lam * ((pairSab u + pairScd u) / 2 + 3 / 7 * pairRb u +
        (sig : ℝ) * (16 / 35) * pairTau u - 1322905 / 1000000 +
        valI (Cert.calcSchurRhsHi b sig)) =
        valI lam * ((((boxMid b.a0 b.a1 + boxMid b.b0 b.b1) / 2 +
          (3 * boxMid b.r0 b.r1 / 7 + ((sig * 16 : Int) : ℝ) * boxMid b.t0 b.t1 / 35)) -
          valI Cert.c2I) + valI (Cert.calcSchurRhsHi b sig)) +
        valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
          (pairScd u - boxMid b.b0 b.b1) / 2 +
          3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
          (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
      rw [valI_c2I]
      push_cast
      ring
    refine (hmul.trans_eq hsplit).trans (add_le_add ?_ le_rfl)
    exact (by memI_auto [hv3.haM, hv3.hbM, hv3.hrM, hv3.htM] : MemI _ _).le_hi
  · rw [ite_eq_right hl]
    rw [Bool.not_eq_true, iblt_false_iff] at hl
    have hlam0 : valI lam = 0 := le_antisymm ((valI_mono hl).trans_eq valI_zero) hlam_nn
    rw [hlam0]
    ring_nf
    exact le_rfl

/-- Midpoint quadratic Taylor upper bound for `arccos` from a valid `Cert.QuadI` entry (reused
across the two star edges and four cross edges in `planarStage5_sound`). -/
private theorem quad_taylor_le {q : Cert.QuadI} {c2b : Int} {x : ℝ} (m : ℝ)
    (hq : arccos x ≤ quadEval q x) (hc : c2b ≤ q.c2) :
    arccos x ≤ quadEval q m - quadSlope q m * (x - m) - valI c2b * (x - m) ^ 2 := by
  have ht := hq.trans_eq (quadEval_taylor q x m)
  have hsq := mul_le_mul_of_nonneg_right (valI_mono hc) (sq_nonneg (x - m))
  unfold valI at hsq ⊢
  linarith only [ht, hsq]

omit [BorelSpace E] in
private theorem planarStage5_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs5 : Cert.planarStage5 b st s1 s3 md s4 = true)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hv4 : PlanarS4Valid u b s3 md s4) :
    pairCost u 0 ≤ 27735 / 100000 := by
  -- Step 1: Unpack `planarStage5`, `planarStage5a`, `planarStage5b`, `planarStage5b1`, and `5c`.
  unfold Cert.planarStage5 at hs5
  split at hs5
  · cases hs5
  rename_i s5a hs5a
  split at hs5
  · cases hs5
  rename_i s5b hs5b
  split at hs5
  · cases hs5
  rename_i s5c hs5c
  simp only [bindIval_eq, bindInt_eq, ible_iff] at hs5
  rcases s5a with ⟨schPenHi, starMHi, saM, sbM⟩
  unfold Cert.planarStage5a at hs5a
  simp only [bindIval_eq, bindInt_eq] at hs5a
  have g_sch : ((Cert.iblt 0 st.lam &&
      Cert.iblt (if Cert.iblt 0 st.lam then Cert.calcSchurRhsHi b 1 else 0) 0) ||
    (Cert.iblt 0 st.lamM &&
      Cert.iblt (if Cert.iblt 0 st.lamM then Cert.calcSchurRhsHi b (-1) else 0) 0)) = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    rw [ite_eq_left h] at hs5a
    cases hs5a
  simp only [g_sch, Bool.false_eq_true, ↓reduceIte] at hs5a
  simp only [Option.some.injEq, Cert.PlanarS5a.mk.injEq] at hs5a
  obtain ⟨hschPenHi, hstarMHi, hsaM, hsbM⟩ := hs5a
  rcases s5b with ⟨crossMHi, c2Min, slc0, slc1, slc2, slc3⟩
  unfold Cert.planarStage5b at hs5b
  split at hs5b
  · cases hs5b
  rename_i sb1 hsb1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS5b.mk.injEq] at hs5b
  obtain ⟨hcrossMHi, hc2Min, hslc0, hslc1, hslc2, hslc3⟩ := hs5b
  rcases sb1 with ⟨sacM, sbdM, sadM, sbcM, crossMHi'⟩
  unfold Cert.planarStage5b1 at hsb1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS5b1.mk.injEq] at hsb1
  obtain ⟨hsacM, hsbdM, hsadM, hsbcM, hcrossMHi'⟩ := hsb1
  rcases s5c with ⟨slA, slB, slR, slO1, slO2, slT⟩
  unfold Cert.planarStage5c at hs5c
  simp only [bindIval_eq, Option.some.injEq, Cert.PlanarS5c.mk.injEq] at hs5c
  obtain ⟨hslA, hslB, hslR, hslO1, hslO2, hslT⟩ := hs5c
  dsimp only at hs5
  obtain ⟨ck0, ck1, rectM_r, cD_r, cSKK_r, invM_r, gM_r, cEx_sl1, cEx_sl2, cEx_curv,
    bK0_sl, bK1_sl, W, hck0_m, hck1_m, hrectM_m, hcD_m, hinvM_m, hgM_m,
    hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m, hcEx_sl2_m, hcEx_curv_m,
    hcSKKHi_m, hW_mem, hpc_s4⟩ := hv4.hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he02, he13, he03, he12, _⟩ :=
    admissiblePair_root_bounds hadm ho1 ho12
  set a_m := boxMid b.a0 b.a1
  set b_m := boxMid b.b0 b.b1
  set r_m := boxMid b.r0 b.r1
  set o1_m := boxMid b.o10 b.o11
  set o2_m := boxMid b.o20 b.o21
  set t_m := boxMid b.t0 b.t1
  set δ_a := pairSab u - a_m
  set δ_b := pairScd u - b_m
  set δ_r := pairRb u - r_m
  set δ_1 := pairO1 u - o1_m
  set δ_2 := pairO2 u - o2_m
  set δ_t := pairTau u - t_m
  let vx_m := (1 + a_m) / 2
  let vy_m := (1 + b_m) / 2
  -- Step 2: Nonnegative Schur Lagrange penalties `schP` and `schM`.
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, iblt_iff, iblt_false_iff] at g_sch
  have hschP := schurPenalty_nonneg hadm hm hv3 (Or.inl rfl) hv1.hlam
    (fun h => by simpa only [h, ↓reduceIte] using g_sch.1 h)
  have hschM := schurPenalty_nonneg hadm hm hv3 (Or.inr rfl) hv1.hlamM
    (fun h => by simpa only [h, ↓reduceIte] using g_sch.2 h)
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hschP hschM
  have hsch_nn : 0 ≤ valI schPenHi +
      valI st.lam * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + 16 / 35 * δ_t) +
      valI st.lamM * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + -(16 / 35 * δ_t)) := by
    rw [← hschPenHi, valI_add, valI_ite, valI_ite]
    dsimp only [δ_a, δ_b, δ_r, δ_t, a_m, b_m, r_m, t_m]
    linarith only [hschP, hschM]
  -- Step 3: Star and cross midpoint Taylor expansions.
  have hstar_hi : (quadEval s1.qa a_m + quadEval s1.qb b_m) / (2 * π) ≤ valI starMHi :=
    hstarMHi ▸ (by memI_auto [hv3.haM, hv3.hbM] : MemI _ _).le_hi
  have hstar_exp : (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) ≤
      valI starMHi +
      (-quadSlope s1.qa a_m / (2 * π)) * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2 +
      (-quadSlope s1.qb b_m / (2 * π)) * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2 := by
    have hsum : arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫ ≤
        (quadEval s1.qa a_m - quadSlope s1.qa a_m * δ_a - valI s1.qa.c2 * δ_a ^ 2) +
        (quadEval s1.qb b_m - quadSlope s1.qb b_m * δ_b - valI s1.qb.c2 * δ_b ^ 2) :=
      add_le_add (quad_taylor_le a_m hv1.hqa.2 le_rfl) (quad_taylor_le b_m hv1.hqb.2 le_rfl)
    have hdiv := (div_le_div_of_nonneg_right hsum (mul_nonneg zero_le_two pi_pos.le)).trans_eq
      (show _ = (quadEval s1.qa a_m + quadEval s1.qb b_m) / (2 * π) +
        (-quadSlope s1.qa a_m / (2 * π)) * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2 +
        (-quadSlope s1.qb b_m / (2 * π)) * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2 by ring)
    linarith only [hdiv, hstar_hi]
  let sac_m := (r_m + o1_m) + (o2_m + t_m)
  let sbd_m := (r_m - o1_m) + (t_m - o2_m)
  let sad_m := (r_m + o1_m) - (o2_m + t_m)
  let sbc_m := (r_m - o1_m) - (t_m - o2_m)
  have hsacM_m : MemI sac_m sacM := hsacM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsbdM_m : MemI sbd_m sbdM := hsbdM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsadM_m : MemI sad_m sadM := hsadM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hsbcM_m : MemI sbc_m sbcM := hsbcM ▸ by memI_auto [hv3.hrM, hv3.ho1M, hv3.ho2M, hv3.htM]
  have hcross_hi : ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
      (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) / (4 * π) ≤ valI crossMHi :=
    hcrossMHi ▸ hcrossMHi' ▸ (by
      rw [hsacM, hsbdM, hsadM, hsbcM]
      memI_auto : MemI _ _).le_hi
  obtain ⟨hc2_0, hc2_1, hc2_2, hc2_3⟩ := hc2Min ▸ imin4_le s1.qc0.c2 s1.qc1.c2 s1.qc2.c2 s1.qc3.c2
  let sl0 := quadSlope s1.qc0 sac_m
  let sl1 := quadSlope s1.qc1 sbd_m
  let sl2 := quadSlope s1.qc2 sad_m
  let sl3 := quadSlope s1.qc3 sbc_m
  let cR := ((sl0 + sl1) + (sl2 + sl3)) / (4 * π)
  let cO1 := ((sl0 - sl1) + (sl2 - sl3)) / (4 * π)
  let cO2 := ((sl0 - sl1) - (sl2 - sl3)) / (4 * π)
  let cT := ((sl0 + sl1) - (sl2 + sl3)) / (4 * π)
  have hcross_exp : (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ +
      arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π) ≤
      valI crossMHi + (-cR) * δ_r + (-cO1) * δ_1 + (-cO2) * δ_2 + (-cT) * δ_t -
      (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2) := by
    have hsum_le : arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ +
        arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫ ≤
        ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
          (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) -
        sl0 * (⟪u 0, u 2⟫ - sac_m) - sl1 * (⟪u 1, u 3⟫ - sbd_m) -
        sl2 * (⟪u 0, u 3⟫ - sad_m) - sl3 * (⟪u 1, u 2⟫ - sbc_m) -
        valI c2Min * ((⟪u 0, u 2⟫ - sac_m) ^ 2 + (⟪u 1, u 3⟫ - sbd_m) ^ 2 +
          (⟪u 0, u 3⟫ - sad_m) ^ 2 + (⟪u 1, u 2⟫ - sbc_m) ^ 2) := by
      linarith only [quad_taylor_le sac_m hv1.hqc0.2 hc2_0, quad_taylor_le sbd_m hv1.hqc1.2 hc2_1,
        quad_taylor_le sad_m hv1.hqc2.2 hc2_2, quad_taylor_le sbc_m hv1.hqc3.2 hc2_3]
    have hdiv := (div_le_div_of_nonneg_right hsum_le (mul_nonneg zero_le_four pi_pos.le)).trans_eq
      (show _ = ((quadEval s1.qc0 sac_m + quadEval s1.qc1 sbd_m) +
            (quadEval s1.qc2 sad_m + quadEval s1.qc3 sbc_m)) / (4 * π) +
          (-cR) * δ_r + (-cO1) * δ_1 + (-cO2) * δ_2 + (-cT) * δ_t -
          (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2) by
        rw [he02, he13, he03, he12]
        dsimp only [cR, cO1, cO2, cT, sac_m, sbd_m, sad_m, sbc_m, δ_r, δ_1, δ_2, δ_t]
        simp only [div_eq_mul_inv, mul_inv]
        ring)
    linarith only [hdiv, hcross_hi]
  -- Step 4: Six independent 1D quadratic bounds via `bound1dIv_sound` and final summation.
  have hsaM_m : MemI (quadSlope s1.qa a_m) saM := hsaM ▸ memI_qslope s1.qa hv3.haM
  have hsbM_m : MemI (quadSlope s1.qb b_m) sbM := hsbM ▸ memI_qslope s1.qb hv3.hbM
  have hsl0_m : MemI sl0 slc0 := hslc0 ▸ memI_qslope s1.qc0 hsacM_m
  have hsl1_m : MemI sl1 slc1 := hslc1 ▸ memI_qslope s1.qc1 hsbdM_m
  have hsl2_m : MemI sl2 slc2 := hslc2 ▸ memI_qslope s1.qc2 hsadM_m
  have hsl3_m : MemI sl3 slc3 := hslc3 ▸ memI_qslope s1.qc3 hsbcM_m
  have hlamSum_m : MemI (valI st.lam + valI st.lamM) (Cert.ivConst (st.lam + st.lamM)) := by
    simpa only [valI_add] using memI_const (st.lam + st.lamM)
  have hlamDiff_m : MemI (valI st.lam - valI st.lamM) (Cert.ivConst (st.lam - st.lamM)) := by
    simpa only [valI_sub] using memI_const (st.lam - st.lamM)
  let sA := (ck0 * invM_r + (ck0 * o1_m ^ 2) * gM_r) / 2 / (4 * π)
  let sB := (ck1 * invM_r + (ck1 * o2_m ^ 2) * gM_r) / 2 / (4 * π)
  let sO1 := 2 * (ck0 * (o1_m * (vx_m * gM_r))) / (4 * π)
  let sO2 := 2 * (ck1 * (o2_m * (vy_m * gM_r))) / (4 * π)
  let slA_r := -(quadSlope s1.qa a_m / (2 * π)) +
    (-sA + (cD_r * (vy_m / 2) + (valI st.lam + valI st.lamM) / 2))
  let slB_r := -(quadSlope s1.qb b_m / (2 * π)) +
    (-sB + (cD_r * (vx_m / 2) + (valI st.lam + valI st.lamM) / 2))
  let slR_r := -cR - 2 * (cD_r * r_m) + 3 * (valI st.lam + valI st.lamM) / 7
  let slO1_r := -cO1 - sO1 + (bK1_sl + cEx_sl1 * W)
  let slO2_r := -cO2 - sO2 + (bK0_sl + cEx_sl2 * W)
  let slT_r := -cT + 16 * (valI st.lam - valI st.lamM) / 35
  have hc2Pi_m := memI_divPos (memI_const c2Min) memI_pi pi_lo_pos
  have haO_m := memI_sub hc2Pi_m (memI_mul hcEx_curv_m hcSKKHi_m)
  have hmDa := bound1dIv_sound (hslA ▸ by memI_auto [hv3.ho1M, hv3.hvyM] : MemI slA_r slA)
    (memI_divPos (memI_const s1.qa.c2) memI_twoPi two_pi_lo_pos) hv3.hda.1 hv3.hda.2
  have hmDb := bound1dIv_sound (hslB ▸ by memI_auto [hv3.ho2M, hv3.hvxM] : MemI slB_r slB)
    (memI_divPos (memI_const s1.qb.c2) memI_twoPi two_pi_lo_pos) hv3.hdb.1 hv3.hdb.2
  have hmDr := bound1dIv_sound (hslR ▸ by memI_auto [hv3.hrM] : MemI slR_r slR)
    (memI_add hc2Pi_m hcD_m) hv3.hdr.1 hv3.hdr.2
  have hmDo1 := bound1dIv_sound (hslO1 ▸ by memI_auto [hv3.ho1M, hv3.hvxM] : MemI slO1_r slO1)
    haO_m hv3.hdo1.1 hv3.hdo1.2
  have hmDo2 := bound1dIv_sound (hslO2 ▸ by memI_auto [hv3.ho2M, hv3.hvyM] : MemI slO2_r slO2)
    haO_m hv3.hdo2.1 hv3.hdo2.2
  have hmDt := bound1dIv_sound (hslT ▸ by memI_auto : MemI slT_r slT)
    hc2Pi_m hv3.hdt.1 hv3.hdt.2
  have htot_le := (valI_mono hs5).trans_eq valI_targetI
  repeat rw [valI_add] at htot_le
  have hcomb :
      ((-quadSlope s1.qa a_m / (2 * π) * δ_a - valI s1.qa.c2 / (2 * π) * δ_a ^ 2 +
          -quadSlope s1.qb b_m / (2 * π) * δ_b - valI s1.qb.c2 / (2 * π) * δ_b ^ 2) +
        (-cR * δ_r + -cO1 * δ_1 + -cO2 * δ_2 + -cT * δ_t -
          (valI c2Min / π) * (δ_r ^ 2 + δ_1 ^ 2 + δ_2 ^ 2 + δ_t ^ 2)) +
        ((-sA + cD_r * (vy_m / 2)) * δ_a + (-sB + cD_r * (vx_m / 2)) * δ_b +
          (-(2 * (cD_r * r_m))) * δ_r - cD_r * δ_r ^ 2 +
          (-sO1 + (bK1_sl + cEx_sl1 * W)) * δ_1 + (-sO2 + (bK0_sl + cEx_sl2 * W)) * δ_2 +
          cEx_curv * cSKK_r * (δ_1 ^ 2 + δ_2 ^ 2)) +
        valI st.lam * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + 16 / 35 * δ_t) +
        valI st.lamM * (δ_a / 2 + δ_b / 2 + 3 / 7 * δ_r + -(16 / 35 * δ_t))) =
      (slA_r * δ_a - (valI s1.qa.c2 / (2 * π)) * δ_a ^ 2) +
      (slB_r * δ_b - (valI s1.qb.c2 / (2 * π)) * δ_b ^ 2) +
      (slR_r * δ_r - (valI c2Min / π + cD_r) * δ_r ^ 2) +
      (slO1_r * δ_1 - (valI c2Min / π - cEx_curv * cSKK_r) * δ_1 ^ 2) +
      (slO2_r * δ_2 - (valI c2Min / π - cEx_curv * cSKK_r) * δ_2 ^ 2) +
      (slT_r * δ_t - (valI c2Min / π) * δ_t ^ 2) := by
    dsimp only [slA_r, slB_r, slR_r, slO1_r, slO2_r, slT_r]
    ring
  simp only [neg_div] at hpc_s4
  dsimp only [sA, sB, sO1, sO2, vx_m, vy_m, δ_a, δ_b, δ_r, δ_1, δ_2, δ_t,
      a_m, b_m, r_m, o1_m, o2_m, t_m]
    at hstar_exp hcross_exp hsch_nn hmDa hmDb hmDr hmDo1 hmDo2 hmDt hcomb
  linarith only [hpc_s4, hstar_exp, hcross_exp, hrectM_m.le_hi, hsch_nn,
    hmDa, hmDb, hmDr, hmDo1, hmDo2, hmDt, htot_le, hcomb]

theorem chkPlanar_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    (hok : Cert.chkPlanar b st = true) : BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  unfold Cert.chkPlanar at hok
  split at hok
  · cases hok
  rename_i s1 hs1
  split at hok
  · cases hok
  rename_i s2 hs2
  split at hok
  · cases hok
  rename_i s3 hs3
  split at hok
  · cases hok
  rename_i md hmd
  split at hok
  · cases hok
  rename_i s4 hs4
  have hv1 := planarStage1_sound hs1 hadm ho1 ho12 hm
  have hv2 := planarStage2_sound hs2 hadm ho1 ho12 hm hv1
  have hv3 := planarStage3_sound hs3 hm hv1
  have hvmd := planarStageModel_sound hmd hadm ho1 ho12 hm hv1 hv2 hv3
  have hv4 := planarStage4_sound hs4 hadm hm hv1 hv3 hvmd
  exact planarStage5_sound hok hadm ho1 ho12 hm hv1 hv3 hv4

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
